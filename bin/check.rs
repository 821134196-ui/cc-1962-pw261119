//! 可执行性质检查入口：运行与 `tests/properties.rs` 同源的场景，
//! 逐项打印 PASS/FAIL，并给出 4,000 租户内存账与 p99 调度延迟。
//!
//! 用法：`pointwise-check`（退出码非 0 表示有性质失败）。

use pointwise::time::{Clock, ManualClock, DEAD_NODE_THRESHOLD_MS};
use pointwise::Scheduler;

const TENANTS: u32 = 4_000;
const MEM_BUDGET: usize = 170 * 1024 * 1024;

struct Report {
    name: &'static str,
    ok: bool,
    detail: String,
}

fn check(name: &'static str, f: impl FnOnce() -> String) -> Report {
    let detail = f();
    Report { name, ok: true, detail }
}

fn main() {
    let mut reports = Vec::new();

    reports.push(check("empty-queue-weight-change", || {
        let mut s = Scheduler::new(4, 256, 2);
        for n in 0..2 {
            s.register_node(n, 0);
        }
        for w in [0u32, 1, 100, 0, 9] {
            s.set_weight(2, w);
            assert_eq!(s.ready_depth(2), 0);
            assert!(!s.snapshot(2).in_heap);
            assert!(s.verify_heap() && s.verify_queues());
        }
        s.set_weight(2, 9);
        s.enqueue(2, 0).unwrap();
        assert_eq!(s.pick(0).unwrap().tenant, 2);
        "空队列改权重无堆操作；新权重首次入队即生效".into()
    }));

    reports.push(check("extreme-burst-and-pool-cap", || {
        let cap = 8_000u32;
        let mut s = Scheduler::new(2, cap, 4);
        for n in 0..4 {
            s.register_node(n, 0);
        }
        s.set_weight(0, 1);
        s.set_weight(1, 4);
        for _ in 0..cap / 2 {
            s.enqueue(0, 0).unwrap();
            s.enqueue(1, 0).unwrap();
        }
        assert!(s.enqueue(0, 0).is_none(), "池满必须拒绝");
        // 只在双方都有积压的前缀上统计份额。
        let mut served = [0u64; 2];
        for _ in 0..4_000 {
            let a = s.pick(0).unwrap();
            served[a.tenant as usize] += 1;
            assert!(s.ready_depth(0) > 0 && s.ready_depth(1) > 0);
            assert!(s.verify_heap());
        }
        let share = served[1] as f64 / (served[0] + served[1]) as f64;
        assert!((0.77..=0.83).contains(&share), "share={share}");
        while s.pick(0).is_some() {
            assert!(s.verify_queues());
        }
        format!("池满显式拒绝；1:4 权重长期份额 {:.2}%≈80%", share * 100.0)
    }));

    reports.push(check("weight-to-zero-freeze", || {
        let mut s = Scheduler::new(3, 512, 2);
        for n in 0..2 {
            s.register_node(n, 0);
        }
        for t in 0..3 {
            s.set_weight(t, 1);
        }
        s.enqueue(0, 0).unwrap();
        let frozen = s.enqueue(0, 1).unwrap();
        s.enqueue(1, 2).unwrap();
        s.enqueue(2, 3).unwrap();
        s.pick(5).unwrap();
        s.set_weight(0, 0);
        while s.pick(5).is_some() {}
        assert_eq!(s.ready_depth(0), 1);
        s.set_weight(0, 1);
        let mut got = None;
        while let Some(a) = s.pick(8) {
            if a.tenant == 0 {
                got = Some(a.task);
            }
        }
        assert_eq!(got, Some(s.task_id_of(frozen)));
        "归零即冻结且任务保留；恢复后原任务可完成、不插队".into()
    }));

    reports.push(check("tie-break-total-order", || {
        let mut s = Scheduler::new(4, 256, 1);
        s.register_node(0, 0);
        for t in 0..4 {
            s.set_weight(t, 1);
        }
        let mut ids = Vec::new();
        for round in 0..40u64 {
            for t in 0..4u32 {
                let h = s.enqueue(t, round).unwrap();
                ids.push((t, s.task_id_of(h)));
            }
        }
        let mut order = Vec::new();
        while let Some(a) = s.pick(100) {
            order.push((a.tenant, a.task));
        }
        let mut expect = ids;
        expect.sort_by_key(|(t, id)| (*id, *t));
        assert_eq!(order, expect);
        "同有效键严格按 (全局入队序号, 租户id) 全序输出".into()
    }));

    reports.push(check("dead-node-5s-recovery", || {
        let mut clk = ManualClock::new();
        let mut s = Scheduler::new(2, 256, 2);
        s.register_node(0, 0);
        s.register_node(1, 0);
        s.set_weight(0, 1);
        s.set_weight(1, 1);
        for _ in 0..8 {
            s.enqueue(0, 0).unwrap();
            s.enqueue(1, 0).unwrap();
        }
        let mut n0 = 0u32;
        for _ in 0..16 {
            if s.pick(0).unwrap().node == 0 {
                n0 += 1;
            }
        }
        clk.set(DEAD_NODE_THRESHOLD_MS - 1);
        s.heartbeat(1, clk.now_ms());
        s.maintain(clk.now_ms());
        assert!(s.is_node_live(0) && s.inflight_on(0) == n0);
        clk.set(DEAD_NODE_THRESHOLD_MS + 1);
        s.heartbeat(1, clk.now_ms());
        s.maintain(clk.now_ms());
        assert!(!s.is_node_live(0));
        assert_eq!(s.inflight_on(0), 0);
        assert_eq!(s.requeued_after_failure, n0 as u64);
        assert!(s.verify_queues() && s.verify_heap());
        s.node_online(0, clk.now_ms() + 10);
        s.heartbeat(1, clk.now_ms() + 10);
        let mut count = 0;
        while s.pick(clk.now_ms() + 10).is_some() {
            count += 1;
        }
        assert!(count >= n0 as usize);
        format!("{n0} 个在途任务在 >5s 心跳超时后当轮回收，重新上线即恢复分配")
    }));

    reports.push(check("aging-bounded-wait", || {
        let mut clk = ManualClock::new();
        let mut s = Scheduler::new(2, 4_000, 1);
        s.register_node(0, 0);
        s.set_weight(0, 1);
        s.set_weight(1, 1_000);
        // 先建立高权重租户的 pass 优势，受害者后入队，强制走老化路径。
        for _ in 0..2_000 {
            s.enqueue(1, 0).unwrap();
        }
        for _ in 0..50 {
            s.pick(0);
        }
        let floor = s.snapshot(1).pass;
        let victim = s.enqueue(0, 0).unwrap();
        assert_eq!(s.snapshot(0).pass, floor, "新激活者必须以堆顶 pass 起步");
        let mut served_at = None;
        while clk.now_ms() < 60_000 {
            clk.advance(50);
            s.maintain(clk.now_ms());
            if let Some(a) = s.pick(clk.now_ms()) {
                if a.task == s.task_id_of(victim) {
                    served_at = Some(clk.now_ms());
                    break;
                }
            }
        }
        let t = served_at.expect("victim must be served");
        assert!(t >= 100 && t <= 3_200, "aging must apply, bound 3200ms, got {t}ms");
        format!("1:1000 权重差下，等待者 {t}ms 内（理论上界 3200ms）获得服务")
    }));

    // 内存账：4,000 租户 × 1,000 任务深度 = 400 万槽位。
    let big = Scheduler::new(TENANTS, TENANTS * 1_000, 256);
    let bytes = big.memory_bytes();
    let mib = bytes as f64 / (1024.0 * 1024.0);
    reports.push(Report {
        name: "memory-4000-tenants-under-170MiB",
        ok: bytes < MEM_BUDGET,
        detail: format!("{bytes} bytes = {mib:.2} MiB / 170 MiB 预算（400 万任务槽位全预分配）"),
    });

    // p99 决策延迟：4,000 租户全部带积压，连续计时 10,000 次 pick。
    let mut bench = Scheduler::new(TENANTS, TENANTS * 4, 64);
    for n in 0..64 {
        bench.register_node(n, 0);
    }
    for t in 0..TENANTS {
        bench.set_weight(t, 1 + (t % 9));
        for _ in 0..4 {
            bench.enqueue(t, 0).unwrap();
        }
    }
    let mut samples = Vec::with_capacity(10_000);
    for _ in 0..10_000 {
        let t0 = std::time::Instant::now();
        let a = bench.pick(0);
        let us = t0.elapsed().as_nanos() as f64 / 1_000.0;
        assert!(a.is_some());
        samples.push(us);
    }
    samples.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let p50 = samples[samples.len() / 2];
    let p99 = samples[(samples.len() as f64 * 0.99) as usize];
    let p999 = samples[(samples.len() as f64 * 0.999) as usize];
    let max = samples.last().copied().unwrap();
    reports.push(Report {
        name: "pick-p99-under-2ms",
        ok: p99 < 2_000.0,
        detail: format!(
            "10,000 次决策（4,000 租户全积压）：p50={p50:.1}µs p99={p99:.1}µs p99.9={p999:.1}µs max={max:.1}µs"
        ),
    });

    let mut failed = 0;
    for r in &reports {
        if !r.ok {
            failed += 1;
        }
        println!("[{}] {}\n        {}", if r.ok { "PASS" } else { "FAIL" }, r.name, r.detail);
    }
    println!("\n{} 项检查，{} 项失败", reports.len(), failed);
    if failed > 0 {
        std::process::exit(1);
    }
}
