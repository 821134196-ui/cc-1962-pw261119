//! 端到端演示：云渲染租户调度的完整生命周期。
//!
//! 场景：6 个租户、3 个渲染节点，演示
//! 1) 按已购权重的份额分化；2) 老化让长期等待者前移；3) 权重归零冻结/恢复；
//! 4) 节点失联 5 秒内回收并重新分配；5) 同分 FIFO。
//!
//! 用法：`pointwise-demo`

use pointwise::time::{Clock, ManualClock, DEAD_NODE_THRESHOLD_MS};
use pointwise::Scheduler;

fn main() {
    let mut clk = ManualClock::new();
    let mut s = Scheduler::new(6, 4_096, 3);
    for n in 0..3 {
        s.register_node(n, clk.now_ms());
    }

    // ---- 1. 已购权重：1/2/4/8/1/0（最后一个暂未购买）----------------------
    let weights = [1u32, 2, 4, 8, 1, 0];
    for (t, &w) in weights.iter().enumerate() {
        s.set_weight(t as u32, w);
    }
    println!("== 已购权重 ==");
    for t in 0..6 {
        println!("  tenant {t}: weight={}", s.weight(t));
    }

    // 用一个独立的小调度器演示份额：双方持续有积压，统计 4,000 次决策。
    let mut share = Scheduler::new(5, 32_768, 3);
    for n in 0..3 {
        share.register_node(n, 0);
    }
    let weights5 = [1u32, 2, 4, 8, 1];
    for (t, &w) in weights5.iter().enumerate() {
        share.set_weight(t as u32, w);
        for _ in 0..4_000 {
            share.enqueue(t as u32, 0).unwrap();
        }
    }
    let mut served = [0u64; 5];
    for _ in 0..4_000 {
        let a = share.pick(0).unwrap();
        served[a.tenant as usize] += 1;
    }
    // 4,000 次决策中最高权重租户至多消耗约 2,000，4,000 深度保证全程有积压。
    for t in 0..5u32 {
        assert!(share.ready_depth(t) > 0, "统计窗口内租户 {t} 应持续有积压");
    }
    println!("\n== 加权份额（4,000 次决策，权重 1:2:4:8:1）==");
    for t in 0..5 {
        let expect_pct = weights5[t] as f64 * 100.0 / 16.0;
        let actual_pct = served[t] as f64 / 40.0;
        println!("  tenant {t}: served={:4}  实际 {actual_pct:5.2}%  期望 {expect_pct:5.2}%", served[t]);
    }
    println!("  堆/链不变量: {}", share.verify_heap() && share.verify_queues());

    // ---- 2. 老化反饥饿：tenant 5 权重极小且长期等待 ------------------------
    println!("\n== 老化反饥饿 ==");
    // 先让权重 8 的大户建立 pass 优势与序号领先，受害者后入队，
    // 强制其依赖老化档位前移而非同分 FIFO 立即被服务。
    for _ in 0..300 {
        s.enqueue(3, clk.now_ms()).unwrap();
    }
    for _ in 0..40 {
        s.pick(clk.now_ms());
    }
    s.set_weight(5, 1);
    let victim_enq = clk.now_ms();
    s.enqueue(5, victim_enq).unwrap();
    let mut victim_at = None;
    for _ in 0..120 {
        clk.advance(50);
        s.maintain(clk.now_ms());
        if let Some(a) = s.pick(clk.now_ms()) {
            if a.tenant == 5 {
                victim_at = Some(clk.now_ms());
                break;
            }
        }
    }
    match victim_at {
        Some(t) => {
            assert!(t - victim_enq >= 100, "未真正经历老化等待");
            println!("  tenant 5 在等待 {}ms 后被服务（老化档位机制生效）", t - victim_enq);
        }
        None => panic!("反饥饿失败"),
    }

    // ---- 3. 权重归零与恢复 ------------------------------------------------
    println!("\n== 权重归零/恢复 ==");
    s.enqueue(1, clk.now_ms()).unwrap();
    s.set_weight(1, 0);
    println!("  tenant 1 归零后 in_heap={}（应为 false），积压={}", s.snapshot(1).in_heap, s.ready_depth(1));
    let before = s.snapshot(1).pass;
    s.set_weight(1, 2);
    println!("  恢复后 in_heap={}，pass {} -> {}（门槛抬升，不插队）",
        s.snapshot(1).in_heap, before, s.snapshot(1).pass);

    // ---- 4. 节点失联，5 秒内回收 ------------------------------------------
    println!("\n== 故障恢复（阈值 {}ms）==", DEAD_NODE_THRESHOLD_MS);
    for t in 0..6u32 {
        if s.weight(t) > 0 {
            for _ in 0..10 {
                s.enqueue(t, clk.now_ms()).unwrap();
            }
        }
    }
    for _ in 0..60 {
        s.pick(clk.now_ms());
    }
    let on0 = s.inflight_on(0);
    println!("  节点 0 在途任务: {on0}，停止心跳；节点 1、2 继续心跳");
    clk.advance(DEAD_NODE_THRESHOLD_MS + 1);
    s.heartbeat(1, clk.now_ms());
    s.heartbeat(2, clk.now_ms());
    s.maintain(clk.now_ms());
    println!("  超时收割后: live={} 在途={} 回收任务累计={}",
        s.is_node_live(0), s.inflight_on(0), s.requeued_after_failure);
    s.node_online(0, clk.now_ms());
    let mut recovered = 0;
    while s.pick(clk.now_ms()).is_some() {
        recovered += 1;
    }
    println!("  节点 0 重新上线，剩余就绪任务全部重新分配: {recovered} 个");
    println!("  堆/链不变量: {}", s.verify_heap() && s.verify_queues());

    // ---- 5. 内存账 --------------------------------------------------------
    let big = Scheduler::new(4_000, 4_000 * 1_000, 256);
    let mib = big.memory_bytes() as f64 / (1024.0 * 1024.0);
    println!("\n== 内存（4,000 租户 / 400 万任务槽位）== {mib:.2} MiB，预算 170 MiB");
}
