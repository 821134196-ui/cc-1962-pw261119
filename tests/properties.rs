//! 可执行性质检查。
//!
//! 覆盖需求点名的四类边界，并附加结构不变量、反饥饿与恢复时限检查：
//!
//! 1. [`empty_queue_weight_change`]：空队列权重修改不触碰队列/堆，且随后按新权重服务；
//! 2. [`extreme_burst`]：池满拒绝 + 极端突发下份额比例与 FIFO 不破坏；
//! 3. [`weight_to_zero`]：权重归零立即冻结、任务保留、恢复后不插队；
//! 4. [`tie_break_total_order`]：同有效键按全局入队序号 FIFO、再按租户 id 的全序；
//! 5. [`dead_node_recovers_within_five_seconds`]：>5s 心跳超时即回收，5s 内不提前回收；
//! 6. [`no_starvation_under_aging`]：长期等待者老化后必然在有界时间内被服务；
//! 7. [`fuzz_invariants`]：随机混合操作下全部结构不变量恒成立。

mod common;

use common::{assert_invariants, build, Rng, ServeLog};
use pointwise::time::DEAD_NODE_THRESHOLD_MS;
use pointwise::Assignment;

const TENANTS: u32 = 4_000;
const MEM_BUDGET: usize = 170 * 1024 * 1024;

/// 1. 空队列权重修改。
#[test]
fn empty_queue_weight_change() {
    let mut s = build(4, 2, 256);
    // 队列全空时反复改权重，包括 0 -> 正、正 -> 0、调大调小。
    for w in [0u32, 1, 100, 0, 7, 7, 0, 9] {
        s.set_weight(2, w);
        assert_invariants(&s);
        assert_eq!(s.ready_depth(2), 0);
        assert!(!s.snapshot(2).in_heap);
    }
    // 空队列期间改权重不应产生任何任务。
    assert_eq!(s.tasks_len(), 0);

    // 以新权重 9 入队：立即参与调度。
    s.set_weight(2, 9);
    let h = s.enqueue(2, 0).unwrap();
    assert!(s.snapshot(2).in_heap);
    let a = s.pick(0).unwrap();
    assert_eq!(a.tenant, 2);
    assert!(s.complete(h));
    assert_invariants(&s);

    // 空队列归零后再入队：任务静默排队、不进堆，直到权重恢复。
    s.set_weight(2, 0);
    s.enqueue(2, 10).unwrap();
    assert!(!s.snapshot(2).in_heap);
    assert!(s.pick(10).is_none());
    s.set_weight(2, 3);
    assert!(s.snapshot(2).in_heap);
    assert_eq!(s.pick(10).unwrap().tenant, 2);
    assert_invariants(&s);
}

/// 2. 极端突发：灌满任务池、再持续突发，份额与 FIFO 保持。
#[test]
fn extreme_burst() {
    let task_cap = 8_000u32;
    let mut s = build(2, 4, task_cap);
    s.set_weight(0, 1);
    s.set_weight(1, 4);

    // 突发 A：一次性把池子灌满（两个租户各一半）。
    let cap_per = task_cap / 2;
    for _ in 0..cap_per {
        assert!(s.enqueue(0, 0).is_some());
        assert!(s.enqueue(1, 0).is_some());
    }
    assert_eq!(s.tasks_len(), task_cap);
    // 池满必须显式拒绝而不是 panic / 超配内存。
    assert!(s.enqueue(0, 0).is_none());
    assert_invariants(&s);

    // 突发 B：双方持续有积压的前缀上统计份额（排空阶段不反映调度比例），
    // 过程中继续突发注入并反复校验不变量与池满拒绝。
    let mut rng = Rng::new(20261212);
    let mut log = ServeLog::new(2);
    let measure_picks = 4_000u32;
    let mut measured = 0u32;
    while measured < measure_picks {
        for _ in 0..rng.below(64) {
            // 池子可能满也可能有空位：两种结果都必须保持不变量。
            if s.enqueue(rng.below(2) as u32, 0).is_some() && s.tasks_len() == task_cap {
                assert!(s.enqueue(0, 0).is_none());
            }
        }
        let Assignment { tenant, task, .. } = s.pick(0).expect("backlog remains");
        log.record(tenant, task);
        measured += 1;
        assert!(s.ready_depth(0) > 0 && s.ready_depth(1) > 0, "both stay backlogged");
        assert_invariants(&s);
    }
    // 再把剩余任务排空，确认全程无结构损坏。
    let mut drained = measured;
    while s.pick(0).is_some() {
        drained += 1;
        assert_invariants(&s);
    }
    assert!(drained >= task_cap);
    log.assert_fifo();

    // 长期份额：权重 1:4，租户 1 应拿到约 80%（突发注入有随机偏差，放宽到 ±6%）。
    let n0 = log.per_tenant[0].len() as f64;
    let n1 = log.per_tenant[1].len() as f64;
    let share1 = n1 / (n0 + n1);
    assert!((0.74..=0.86).contains(&share1), "share1={share1}");
}

/// 3. 权重归零：冻结、保留、恢复、不插队。
#[test]
fn weight_to_zero() {
    let mut s = build(3, 2, 512);
    s.set_weight(0, 1);
    s.set_weight(1, 1);
    s.set_weight(2, 1);

    // 租户 0 入两个任务，服务一个后归零。
    let _h0a = s.enqueue(0, 0).unwrap();
    let h0b = s.enqueue(0, 1).unwrap();
    s.enqueue(1, 2).unwrap();
    s.enqueue(2, 3).unwrap();
    let first = s.pick(5).unwrap();
    assert_eq!(first.tenant, 0);
    s.set_weight(0, 0);
    assert!(!s.snapshot(0).in_heap);
    assert_eq!(s.ready_depth(0), 1, "frozen task must be retained");

    // 归零期间其他租户被服务完，冻结任务绝不泄露。
    let mut served = vec![];
    while let Some(a) = s.pick(5) {
        served.push(a.tenant);
    }
    assert!(!served.contains(&0));
    assert_eq!(s.ready_depth(0), 1);
    assert!(s.pick(5).is_none());
    assert_invariants(&s);

    // 恢复时以当前堆顶 pass 为门槛：构造一个高 pass 的活跃租户，
    // 恢复者不得用陈旧低 pass 抢到它前面。
    s.set_weight(1, 1);
    for _ in 0..100 {
        s.enqueue(1, 6).unwrap();
    }
    for _ in 0..50 {
        s.pick(6);
    }
    let floor_pass = s.snapshot(1).pass;
    s.set_weight(0, 1);
    assert!(s.snapshot(0).pass >= floor_pass, "reactivated tenant must not jump the queue");
    // 冻结的任务仍然在，且可以被服务、可以正常完成。
    let a = loop {
        let a = s.pick(7).expect("frozen task eventually served");
        if a.tenant == 0 {
            break a;
        }
    };
    assert_eq!(a.task, s.task_id_of(h0b));
    assert_invariants(&s);
}

/// 4. 同分排序：有效键全序，严格 FIFO + 租户 id 决胜。
#[test]
fn tie_break_total_order() {
    let mut s = build(4, 1, 256);
    for t in 0..4 {
        s.set_weight(t, 1);
    }
    // 交替入队，构造大量同 pass 时刻：每轮 4 个租户各 1 个任务。
    let mut expected: Vec<(u32, u64)> = Vec::new();
    for round in 0..40u64 {
        for t in 0..4u32 {
            let h = s.enqueue(t, round).unwrap();
            expected.push((t, s.task_id_of(h)));
        }
    }
    let mut order: Vec<(u32, u64)> = Vec::new();
    while let Some(a) = s.pick(100) {
        order.push((a.tenant, a.task));
    }
    // 同轮内（有效键相同）必须严格按租户 id；整体按 (轮, 租户) 全序。
    let mut sorted = order.clone();
    sorted.sort_by_key(|(t, id)| (*id, *t));
    assert_eq!(order, sorted, "tie-break must be the total (seq, tenant) order");
    // 每个租户拿到的数量完全相等（同权重同分，无偏袒）。
    let counts = |t: u32| order.iter().filter(|(x, _)| *x == t).count();
    assert_eq!(counts(0), counts(1));
    assert_eq!(counts(1), counts(2));
    assert_eq!(counts(2), counts(3));
    assert_invariants(&s);
}

/// 5. 失联恢复时限：5 秒边界语义。
#[test]
fn dead_node_recovers_within_five_seconds() {
    let mut s = build(2, 2, 256);
    s.set_weight(0, 1);
    s.set_weight(1, 1);
    for _ in 0..8 {
        s.enqueue(0, 0).unwrap();
        s.enqueue(1, 0).unwrap();
    }
    // 节点 0、1 各拿到一批在途任务。
    let mut on_node0 = 0u32;
    for _ in 0..16 {
        let a = s.pick(0).unwrap();
        if a.node == 0 {
            on_node0 += 1;
        }
    }
    assert!(on_node0 > 0);
    let before = s.inflight_on(0);
    assert_eq!(before, on_node0);

    // 4.999s：阈值是严格大于 5s，此时不得回收。节点 1 保持心跳。
    s.heartbeat(1, DEAD_NODE_THRESHOLD_MS - 1);
    s.maintain(DEAD_NODE_THRESHOLD_MS - 1);
    assert!(s.is_node_live(0));
    assert_eq!(s.inflight_on(0), before);

    // 5.001s：立即回收，任务全部回到就绪队列，节点标记失联。
    s.heartbeat(1, DEAD_NODE_THRESHOLD_MS + 1);
    s.maintain(DEAD_NODE_THRESHOLD_MS + 1);
    assert!(!s.is_node_live(0));
    assert_eq!(s.inflight_on(0), 0);
    assert_eq!(s.requeued_after_failure, before as u64);
    assert_invariants(&s);

    // 节点 0 失联期间，所有新分配只能落在存活的节点 1 上。
    s.heartbeat(1, DEAD_NODE_THRESHOLD_MS + 5);
    for _ in 0..4 {
        let a = s.pick(DEAD_NODE_THRESHOLD_MS + 5).expect("node 1 still serves");
        assert_eq!(a.node, 1);
    }
    s.node_online(0, DEAD_NODE_THRESHOLD_MS + 10);
    s.heartbeat(1, DEAD_NODE_THRESHOLD_MS + 10);
    let mut log = ServeLog::new(2);
    let mut n = 0;
    while let Some(a) = s.pick(DEAD_NODE_THRESHOLD_MS + 10) {
        log.record(a.tenant, a.task);
        n += 1;
    }
    // 任务守恒：初始 16 个任务，此前已服务 (16-before)+4 个，
    // 剩下的全部在恢复后被重新分配（pick 不回收槽位，全部转为在途）。
    assert_eq!(n as u32, before - 4);
    assert_eq!(s.tasks_len(), 16);
    assert_eq!(s.total_ready(), 0);
    log.assert_fifo();
    assert_invariants(&s);
}

/// 6. 老化反饥饿：低权重长期等待者在有界等待后必然被服务。
#[test]
fn no_starvation_under_aging() {
    let mut s = build(2, 1, 4_000);
    // 租户 1 权重是租户 0 的 1000 倍。
    s.set_weight(0, 1);
    s.set_weight(1, 1_000);
    // 先让高权重租户建立 pass 优势与序号领先，受害者随后才入队，
    // 因此不可能靠"同分 FIFO"在第一拍被服务，必须真正依赖老化前移。
    for _ in 0..2_000 {
        s.enqueue(1, 0).unwrap();
    }
    for _ in 0..50 {
        s.pick(0);
    }
    let dominant_pass = s.snapshot(1).pass;
    assert!(dominant_pass > 0);
    let victim = s.enqueue(0, 0).unwrap();
    // 激活门槛保证受害者的 pass 从当前堆顶起步，而不是 0 插队。
    assert_eq!(s.snapshot(0).pass, dominant_pass);

    let mut now = 0u64;
    let mut victim_served = false;
    let mut served_at = 0u64;
    let mut rounds = 0;
    while now < 60_000 {
        now += 50;
        s.maintain(now);
        if let Some(a) = s.pick(now) {
            if a.task == s.task_id_of(victim) {
                victim_served = true;
                served_at = now;
                // 必须确实经历了老化等待（至少一个 100ms 桶），
                // 而不是入队当拍即被服务。
                assert!(now >= 100, "victim served before aging could apply: {now}ms");
                break;
            }
        }
        rounds += 1;
        assert!(rounds < 1_000, "loop guard");
    }
    assert!(victim_served, "low-weight tenant starved despite aging");
    // 理论上界：攒满 MAX_AGE_LEVEL 档（32 × 100ms = 3.2s）必被服务。
    assert!(served_at <= 3_200, "starvation bound violated: served at {served_at}ms");
    assert_invariants(&s);
}

/// 7. 随机模糊：混合入队/服务/完成/改权重/心跳/故障，不变量恒成立。
#[test]
fn fuzz_invariants() {
    let mut s = build(8, 3, 2_000);
    let mut rng = Rng::new(777);
    let mut handles = Vec::new();
    let mut now = 0u64;
    for t in 0..8 {
        s.set_weight(t, 1 + (rng.below(50) as u32));
    }
    for step in 0..20_000u64 {
        now += rng.below(30);
        match rng.below(10) {
            0..=4 => {
                let t = rng.below(8) as u32;
                if let Some(h) = s.enqueue(t, now) {
                    handles.push(h);
                }
            }
            5..=7 => {
                if let Some(a) = s.pick(now) {
                    let _ = a;
                }
            }
            8 => {
                // 随机完成一个在途任务：句柄失效也必须安全返回 false。
                if !handles.is_empty() {
                    let i = rng.below(handles.len() as u64) as usize;
                    let h = handles.swap_remove(i);
                    let _ = s.complete(h);
                }
            }
            _ => {
                let t = rng.below(8) as u32;
                let w = rng.below(20) as u32; // 含 0：反复冻结/恢复
                s.set_weight(t, w);
            }
        }
        // 周期性心跳与维护，偶发节点失联/上线。
        for n in 0..3u32 {
            if rng.below(20) == 0 {
                // 停跳一个节点，等待收割。
                continue;
            }
            if s.is_node_live(n) {
                s.heartbeat(n, now);
            } else if rng.below(10) == 0 {
                s.node_online(n, now);
            }
        }
        s.maintain(now);
        if step % 500 == 0 {
            assert_invariants(&s);
        }
    }
    assert_invariants(&s);
}

/// 8. 内存预算：4,000 租户规模的后备内存必须低于 170 MiB。
#[test]
fn memory_budget_for_4000_tenants() {
    // 每租户 1,000 任务深度，共 400 万槽位。
    let s = build(TENANTS, 256, TENANTS * 1_000);
    let bytes = s.memory_bytes();
    eprintln!(
        "scheduler backing memory: {} bytes = {:.2} MiB (budget 170 MiB)",
        bytes,
        bytes as f64 / (1024.0 * 1024.0)
    );
    assert!(bytes < MEM_BUDGET, "memory {} exceeds 170 MiB", bytes);
}
