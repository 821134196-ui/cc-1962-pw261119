#![allow(dead_code)]
//! 性质检查公共工具：确定性伪随机、不变量断言、场景构造器。

use pointwise::{Scheduler, TaskId, TenantId};

/// 确定性 xorshift64，保证所有性质检查可复现。
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Self(seed.max(1))
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    pub fn below(&mut self, bound: u64) -> u64 {
        self.next_u64() % bound
    }
}

/// 全量结构不变量：堆序、位置映射、所有 FIFO/在途链、任务计数守恒。
pub fn assert_invariants(s: &Scheduler) {
    assert!(s.verify_heap(), "heap invariant violated");
    assert!(s.verify_queues(), "queue invariant violated");
    let tracked = s.total_ready() + s.total_inflight();
    assert_eq!(tracked, s.tasks_len(), "task conservation violated");
}

/// 记录每个租户被服务任务的 id 序列，用于 FIFO/份额断言。
pub struct ServeLog {
    pub per_tenant: Vec<Vec<TaskId>>,
}

impl ServeLog {
    pub fn new(tenants: usize) -> Self {
        Self { per_tenant: vec![Vec::new(); tenants] }
    }

    pub fn record(&mut self, tenant: TenantId, task: TaskId) {
        self.per_tenant[tenant as usize].push(task);
    }

    /// 每个租户内部必须严格按入队 id 递增（FIFO）。
    pub fn assert_fifo(&self) {
        for v in &self.per_tenant {
            for w in v.windows(2) {
                assert!(w[0] < w[1], "FIFO violated within tenant: {:?}", w);
            }
        }
    }
}

pub fn build(tenants: u32, nodes: u32, task_cap: u32) -> Scheduler {
    let mut s = Scheduler::new(tenants, task_cap, nodes);
    for n in 0..nodes {
        s.register_node(n, 0);
    }
    s
}
