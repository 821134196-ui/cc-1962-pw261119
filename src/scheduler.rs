//! 核心调度器：加权步长（stride）公平 + 老化反饥饿 + 故障恢复。
//!
//! ## 调度键（全序）
//!
//! 每个租户维护虚拟完成时间 `pass`，每被服务一次增加 `stride = STRIDE_MAX / weight`。
//! 就绪堆按 `(pass - age_credit, 队首入队序号, 租户 id)` 排序：
//!
//! - 权重越大 stride 越小、pass 增长越慢，赢得最小键的长期频率正比于已购权重；
//! - 等待时间每跨一个 [`crate::aging::AGING_BUCKET_MS`] 桶，老化档位 +1，键单调
//!   下调一档，长期等待者逐步前移；信用封顶为一个 `STRIDE_MAX`，而步长调度的在场
//!   租户 pass 之差不超过 `STRIDE_MAX`，故攒满信用的等待者必然下一个被服务，从
//!   机制上排除饥饿（形式化见 `lean/`）；
//! - 键并列按队首任务的全局入队序号 FIFO，再并列按租户 id，构成全序，同分排序
//!   完全确定。
//!
//! ## 内存
//!
//! 任务全部常驻定容 [`SlotPool`]，队列只存 `u32` 索引；恢复与扫描使用构造时
//! 预分配的 scratch 缓冲，稳态零堆分配。[`Scheduler::memory_bytes`] 给出精确
//! 后备字节数。

use crate::aging::{effective_key, level_for_wait, stride_for, AGING_BUCKET_MS};
use crate::heap::{HeapIndex, MinHeap};
use crate::slab::{Handle, SlotPool, NONE};
use crate::time::{Ms, DEAD_NODE_THRESHOLD_MS};

pub type TenantId = u32;
pub type NodeId = u32;
pub type TaskId = u64;
pub type Weight = u32;

/// 任务当前不在任何节点上（就绪态）。
const NO_NODE: NodeId = NodeId::MAX;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Assignment {
    pub task: TaskId,
    pub tenant: TenantId,
    pub node: NodeId,
}

/// 32 字节/任务，无判别式填充；`node == NO_NODE` 即就绪，否则在途。
#[derive(Debug)]
struct Task {
    /// 全局入队序号（u32 模 2^32 回绕，FIFO 比较用模序），同时作为对外任务 id。
    enqueue_seq: u32,
    enqueue_ms: Ms,
    tenant: TenantId,
    node: NodeId,
    /// 租户就绪 FIFO 后继。
    q_next: u32,
    /// 节点在途双向链（支持 O(1) 完成摘除）。
    n_next: u32,
    n_prev: u32,
}

/// 模 2^32 的序号先后：两个并存任务的入队间隔不可能超过 2^31，
/// 因此有符号差值的符号位给出正确的 FIFO 序，回绕也安全。
fn seq_less(a: u32, b: u32) -> bool {
    (a.wrapping_sub(b)) >> 31 == 1
}

#[derive(Debug)]
struct Tenant {
    id: TenantId,
    weight: Weight,
    stride: u64,
    pass: u64,
    age_level: u32,
    ready_head: u32,
    ready_tail: u32,
    ready_count: u32,
    /// 在堆中的位置，`usize::MAX` 表示不在堆（空队列或权重归零冻结）。
    heap_pos: usize,
    enqueued_total: u64,
    assigned_total: u64,
}

impl Tenant {
    fn effective_key(&self) -> u64 {
        effective_key(self.pass, self.age_level)
    }
}

#[derive(Debug)]
struct NodeInfo {
    id: NodeId,
    live: bool,
    last_heartbeat_ms: Ms,
    inflight_head: u32,
    inflight_tail: u32,
    inflight_count: u32,
}

/// 租户可观测快照。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TenantSnapshot {
    pub id: TenantId,
    pub weight: Weight,
    pub ready: u32,
    pub in_heap: bool,
    pub age_level: u32,
    pub pass: u64,
    pub assigned_total: u64,
    pub enqueued_total: u64,
}

/// 堆上下文（可变）：租户数组的可变引用 + 任务池的只读引用，字段不相交。
struct HeapView<'a> {
    tenants: &'a mut [Tenant],
    tasks: &'a SlotPool<Task>,
}

impl HeapIndex for HeapView<'_> {
    fn less(&self, a: u32, b: u32) -> bool {
        heap_less(self.tenants, self.tasks, a, b)
    }

    fn set_pos(&mut self, idx: u32, pos: usize) {
        self.tenants[idx as usize].heap_pos = pos;
    }

    fn pos_of(&self, idx: u32) -> usize {
        self.tenants[idx as usize].heap_pos
    }
}

/// 只读堆视图，用于不变量自检，全程共享引用、无 unsafe。
struct HeapViewRef<'a> {
    tenants: &'a [Tenant],
    tasks: &'a SlotPool<Task>,
}

impl HeapIndex for HeapViewRef<'_> {
    fn less(&self, a: u32, b: u32) -> bool {
        heap_less(self.tenants, self.tasks, a, b)
    }

    fn set_pos(&mut self, _idx: u32, _pos: usize) {
        // 校验路径只读。
    }

    fn pos_of(&self, idx: u32) -> usize {
        self.tenants[idx as usize].heap_pos
    }
}

fn heap_less(tenants: &[Tenant], tasks: &SlotPool<Task>, a: u32, b: u32) -> bool {
    let ta = &tenants[a as usize];
    let tb = &tenants[b as usize];
    match ta.effective_key().cmp(&tb.effective_key()) {
        std::cmp::Ordering::Less => true,
        std::cmp::Ordering::Greater => false,
        std::cmp::Ordering::Equal => {
            let sa = tasks.get_index(ta.ready_head).enqueue_seq;
            let sb = tasks.get_index(tb.ready_head).enqueue_seq;
            seq_less(sa, sb) || (sa == sb && ta.id < tb.id)
        }
    }
}

pub struct Scheduler {
    tenants: Vec<Tenant>,
    nodes: Vec<NodeInfo>,
    tasks: SlotPool<Task>,
    heap: MinHeap,
    next_seq: u32,
    next_age_scan_ms: Ms,
    // 预分配 scratch：保证维护路径不产生临时堆分配。
    scan_ids: Vec<u32>,
    dead_nodes: Vec<u32>,
    recover_slots: Vec<u32>,
    /// 累计失联回收的任务数。
    pub requeued_after_failure: u64,
}

impl Scheduler {
    /// `task_capacity` 是同时存在（就绪+在途）任务的硬上限，构造后不再申请内存。
    pub fn new(tenant_capacity: u32, task_capacity: u32, node_capacity: u32) -> Self {
        let mut tenants = Vec::with_capacity(tenant_capacity as usize);
        for id in 0..tenant_capacity {
            tenants.push(Tenant {
                id,
                weight: 0,
                stride: 0,
                pass: 0,
                age_level: 0,
                ready_head: NONE,
                ready_tail: NONE,
                ready_count: 0,
                heap_pos: usize::MAX,
                enqueued_total: 0,
                assigned_total: 0,
            });
        }
        let mut nodes = Vec::with_capacity(node_capacity as usize);
        for id in 0..node_capacity {
            nodes.push(NodeInfo {
                id,
                live: false,
                last_heartbeat_ms: 0,
                inflight_head: NONE,
                inflight_tail: NONE,
                inflight_count: 0,
            });
        }
        Self {
            tenants,
            nodes,
            tasks: SlotPool::with_capacity(task_capacity),
            heap: MinHeap::with_capacity(tenant_capacity as usize),
            next_seq: 0,
            next_age_scan_ms: AGING_BUCKET_MS,
            scan_ids: Vec::with_capacity(tenant_capacity as usize),
            dead_nodes: Vec::with_capacity(node_capacity as usize),
            recover_slots: Vec::with_capacity(1024),
            requeued_after_failure: 0,
        }
    }

    // ---- 注册与心跳 -----------------------------------------------------

    pub fn tenant_capacity(&self) -> usize {
        self.tenants.len()
    }

    pub fn task_capacity(&self) -> u32 {
        self.tasks.capacity()
    }

    /// 当前存活任务数（就绪 + 在途）。
    pub fn tasks_len(&self) -> u32 {
        self.tasks.len()
    }

    /// 句柄对应任务的对外 id（入队序号，u32 回绕空间内唯一）。
    pub fn task_id_of(&self, handle: Handle) -> TaskId {
        self.tasks.get(handle).expect("live handle").enqueue_seq as TaskId
    }

    pub fn register_node(&mut self, node: NodeId, now: Ms) {
        let n = &mut self.nodes[node as usize];
        n.live = true;
        n.last_heartbeat_ms = now;
    }

    pub fn heartbeat(&mut self, node: NodeId, now: Ms) {
        let n = &mut self.nodes[node as usize];
        if n.live {
            n.last_heartbeat_ms = now;
        }
    }

    /// 失联节点重新上线（其上在途任务已由 [`maintain`](Self::maintain) 回收）。
    pub fn node_online(&mut self, node: NodeId, now: Ms) {
        self.register_node(node, now);
    }

    pub fn is_node_live(&self, node: NodeId) -> bool {
        self.nodes[node as usize].live
    }

    // ---- 权重管理 -------------------------------------------------------

    /// 修改已购权重。
    ///
    /// - 空队列：仅更新 `weight/stride`，不触碰堆（性质检查覆盖的场景）；
    /// - 非空且新权重为 0：立即移出就绪堆，任务保留在 FIFO 中冻结；
    /// - 冻结中权重重置为正：以当前堆顶 pass 为门槛重新激活，杜绝陈旧低 pass 插队；
    /// - 非空且保持正权重：pass 不变、有效键不变，堆序天然保持，新 stride 只影响
    ///   后续增量——因此对满负载租户改权重同样是无堆修复的 O(1) 操作。
    pub fn set_weight(&mut self, tenant: TenantId, weight: Weight) {
        let stride = stride_for(weight).unwrap_or(0);
        let t = &mut self.tenants[tenant as usize];
        let was_active = t.heap_pos != usize::MAX;
        let has_backlog = t.ready_count > 0;
        t.weight = weight;
        t.stride = stride;

        if !has_backlog {
            return;
        }
        if weight == 0 && was_active {
            let pos = t.heap_pos;
            t.heap_pos = usize::MAX;
            self.heap_remove(pos);
        } else if weight > 0 && !was_active {
            self.activate_tenant(tenant, 0);
        }
    }

    pub fn weight(&self, tenant: TenantId) -> Weight {
        self.tenants[tenant as usize].weight
    }

    // ---- 入队 -----------------------------------------------------------

    /// 任务入队；池满返回 `None`。返回句柄可用于完成/取消。
    pub fn enqueue(&mut self, tenant: TenantId, now: Ms) -> Option<Handle> {
        let seq = self.next_seq;
        self.next_seq = self.next_seq.wrapping_add(1);
        let handle = self.tasks.insert(Task {
            enqueue_seq: seq,
            enqueue_ms: now,
            tenant,
            node: NO_NODE,
            q_next: NONE,
            n_next: NONE,
            n_prev: NONE,
        })?;
        let slot = handle.idx;
        let t = &mut self.tenants[tenant as usize];
        t.enqueued_total += 1;
        t.ready_count += 1;
        if t.ready_tail == NONE {
            t.ready_head = slot;
            t.ready_tail = slot;
        } else {
            let tail = t.ready_tail;
            self.tasks.get_index_mut(tail).q_next = slot;
            t.ready_tail = slot;
        }
        if t.heap_pos == usize::MAX && t.weight > 0 {
            let id = t.id;
            self.activate_tenant(id, now);
        }
        Some(handle)
    }

    /// 空/冻结租户重新进入就绪堆，pass 抬到当前堆顶门槛，老化档位按队首实际等待计算。
    fn activate_tenant(&mut self, tenant: TenantId, now: Ms) {
        let floor = self
            .heap
            .peek()
            .map(|top| self.tenants[top as usize].pass)
            .unwrap_or(0);
        let t = &mut self.tenants[tenant as usize];
        if t.ready_count == 0 || t.weight == 0 || t.heap_pos != usize::MAX {
            return;
        }
        t.pass = t.pass.max(floor);
        let head_enq = self.tasks.get_index(t.ready_head).enqueue_ms;
        t.age_level = level_for_wait(now.saturating_sub(head_enq));
        let id = t.id;
        self.heap_push(id);
    }

    // ---- 调度决策 -------------------------------------------------------

    /// 选一个任务分配给在途任务最少的存活节点；无就绪任务或无存活节点返回 `None`。
    pub fn pick(&mut self, now: Ms) -> Option<Assignment> {
        self.run_aging_scan(now);
        if self.heap.is_empty() || !self.nodes.iter().any(|n| n.live) {
            return None;
        }
        let node = self.pick_node()?;
        let tenant_id = self.heap_pop();

        let slot;
        let task_id;
        {
            let t = &mut self.tenants[tenant_id as usize];
            slot = t.ready_head;
            debug_assert!(slot != NONE);
            t.ready_head = self.tasks.get_index(slot).q_next;
            t.ready_count -= 1;
            if t.ready_head == NONE {
                t.ready_tail = NONE;
            }
            t.assigned_total += 1;
            t.pass = t.pass.saturating_add(t.stride);
            let task = self.tasks.get_index_mut(slot);
            task.node = node;
            task_id = task.enqueue_seq as TaskId;
        }
        self.attach_inflight(node, slot);

        if self.tenants[tenant_id as usize].ready_count > 0 {
            let head = self.tenants[tenant_id as usize].ready_head;
            let head_enq = self.tasks.get_index(head).enqueue_ms;
            self.tenants[tenant_id as usize].age_level =
                level_for_wait(now.saturating_sub(head_enq));
            self.heap_push(tenant_id);
        }
        Some(Assignment { task: task_id, tenant: tenant_id, node })
    }

    fn pick_node(&self) -> Option<NodeId> {
        self.nodes
            .iter()
            .filter(|n| n.live)
            .min_by(|a, b| {
                a.inflight_count
                    .cmp(&b.inflight_count)
                    .then_with(|| a.id.cmp(&b.id))
            })
            .map(|n| n.id)
    }

    /// 任务完成，O(1) 摘除并回收槽位；失效句柄或非在途任务返回 `false`。
    pub fn complete(&mut self, handle: Handle) -> bool {
        let Some(task) = self.tasks.get(handle) else { return false };
        if task.node == NO_NODE {
            return false;
        }
        let (slot, node, prev, next) = {
            let t = task;
            (handle.idx, t.node, t.n_prev, t.n_next)
        };
        self.detach_inflight(node, slot, prev, next);
        self.tasks.remove(handle);
        true
    }

    // ---- 老化与故障回收 -------------------------------------------------

    /// 周期维护（建议 100ms 一次）：推进老化档位、回收失联节点在途任务。
    pub fn maintain(&mut self, now: Ms) {
        self.run_aging_scan(now);
        self.reap_dead_nodes(now);
    }

    fn run_aging_scan(&mut self, now: Ms) {
        if now < self.next_age_scan_ms {
            return;
        }
        self.next_age_scan_ms = now + AGING_BUCKET_MS - now % AGING_BUCKET_MS;

        // 先快照堆内租户，再逐个更新并按需上浮（上浮仅交换，快照集合不变）。
        self.scan_ids.clear();
        for pos in 0..self.heap.len() {
            self.scan_ids.push(self.heap.index_at(pos));
        }
        for i in 0..self.scan_ids.len() {
            let tenant_id = self.scan_ids[i];
            let head = self.tenants[tenant_id as usize].ready_head;
            let head_enq = self.tasks.get_index(head).enqueue_ms;
            let new_level = level_for_wait(now.saturating_sub(head_enq));
            let old_level = self.tenants[tenant_id as usize].age_level;
            if new_level != old_level {
                self.tenants[tenant_id as usize].age_level = new_level;
                let pos = self.tenants[tenant_id as usize].heap_pos;
                self.heap_sift_up(pos);
            }
        }
    }

    fn reap_dead_nodes(&mut self, now: Ms) {
        self.dead_nodes.clear();
        for n in self.nodes.iter() {
            if n.live && now.saturating_sub(n.last_heartbeat_ms) > DEAD_NODE_THRESHOLD_MS {
                self.dead_nodes.push(n.id);
            }
        }
        // 先复制出 id 列表，避免与下面的可变借用冲突。
        let dead = std::mem::take(&mut self.dead_nodes);
        for &node in dead.iter() {
            self.recover_node(node, now);
        }
        self.dead_nodes = dead;
    }

    /// 回收失联节点：在途任务按原入队顺序回到所属租户就绪 FIFO 队首，涉及租户
    /// 重新激活。O(k + t log T)，k 为该节点在途任务数、t 为涉及租户数。
    fn recover_node(&mut self, node: NodeId, now: Ms) {
        self.recover_slots.clear();
        {
            let n = &mut self.nodes[node as usize];
            n.live = false;
            let mut cur = n.inflight_head;
            while cur != NONE {
                let next = self.tasks.get_index(cur).n_next;
                self.recover_slots.push(cur);
                cur = next;
            }
            n.inflight_head = NONE;
            n.inflight_tail = NONE;
            n.inflight_count = 0;
        }

        // 逆序头插，保持任务间原有入队先后。recover_slots 存槽位、
        // scan_ids 复用为受影响租户去重列表（老化扫描与恢复不会嵌套），
        // 恢复路径不产生任何临时分配。
        let slots = std::mem::take(&mut self.recover_slots);
        self.scan_ids.clear();
        for &slot in slots.iter().rev() {
            let tenant = self.tasks.get_index(slot).tenant;
            {
                let task = self.tasks.get_index_mut(slot);
                task.node = NO_NODE;
                task.n_next = NONE;
                task.n_prev = NONE;
                task.q_next = NONE;
            }
            let was_empty;
            let was_in_heap;
            {
                let t = &mut self.tenants[tenant as usize];
                let old_head = t.ready_head;
                was_empty = t.ready_tail == NONE;
                was_in_heap = t.heap_pos != usize::MAX;
                self.tasks.get_index_mut(slot).q_next = old_head;
                t.ready_head = slot;
                if was_empty {
                    t.ready_tail = slot;
                }
                t.ready_count += 1;
            }
            self.requeued_after_failure += 1;
            if !was_in_heap && self.tenants[tenant as usize].weight > 0 {
                // 冻结/空队列租户：全新入堆。
                self.activate_tenant(tenant, now);
            } else if was_in_heap && !self.scan_ids.contains(&tenant) {
                // 已在堆：队首换成更早入队的任务，tie 键只减不增，上浮修复即可。
                self.scan_ids.push(tenant);
            }
        }
        let candidates = std::mem::take(&mut self.scan_ids);
        for tenant in candidates.iter().copied() {
            let pos = self.tenants[tenant as usize].heap_pos;
            self.heap_sift_up(pos);
        }
        self.scan_ids = candidates;
        self.scan_ids.clear();
        self.recover_slots = slots;
        self.recover_slots.clear();
    }

    // ---- 观测 -----------------------------------------------------------

    pub fn ready_depth(&self, tenant: TenantId) -> u32 {
        self.tenants[tenant as usize].ready_count
    }

    pub fn total_ready(&self) -> u32 {
        self.tenants.iter().map(|t| t.ready_count).sum()
    }

    pub fn total_inflight(&self) -> u32 {
        self.nodes.iter().map(|n| n.inflight_count).sum()
    }

    pub fn live_nodes(&self) -> usize {
        self.nodes.iter().filter(|n| n.live).count()
    }

    pub fn inflight_on(&self, node: NodeId) -> u32 {
        self.nodes[node as usize].inflight_count
    }

    pub fn snapshot(&self, tenant: TenantId) -> TenantSnapshot {
        let t = &self.tenants[tenant as usize];
        TenantSnapshot {
            id: t.id,
            weight: t.weight,
            ready: t.ready_count,
            in_heap: t.heap_pos != usize::MAX,
            age_level: t.age_level,
            pass: t.pass,
            assigned_total: t.assigned_total,
            enqueued_total: t.enqueued_total,
        }
    }

    /// 后备内存精确字节数（含预分配但未使用的槽位）。
    pub fn memory_bytes(&self) -> usize {
        self.tasks.memory_bytes()
            + self.tenants.capacity() * std::mem::size_of::<Tenant>()
            + self.nodes.capacity() * std::mem::size_of::<NodeInfo>()
            + self.heap.memory_bytes()
            + (self.scan_ids.capacity()
                + self.dead_nodes.capacity()
                + self.recover_slots.capacity())
                * std::mem::size_of::<u32>()
    }

    /// 堆不变量自检：堆序 + 位置映射一致。
    pub fn verify_heap(&self) -> bool {
        let mut view = HeapViewRef { tenants: &self.tenants, tasks: &self.tasks };
        self.heap.verify(&mut view)
    }

    /// FIFO 链一致性自检（性质检查使用）。
    pub fn verify_queues(&self) -> bool {
        for t in self.tenants.iter() {
            if t.ready_count == 0 {
                if t.ready_head != NONE || t.ready_tail != NONE {
                    return false;
                }
                continue;
            }
            if t.ready_head == NONE || t.ready_tail == NONE {
                return false;
            }
            let mut count = 0u32;
            let mut cur = t.ready_head;
            let mut last = NONE;
            while cur != NONE {
                let task = self.tasks.get_index(cur);
                if task.tenant != t.id || task.node != NO_NODE {
                    return false;
                }
                last = cur;
                cur = task.q_next;
                count += 1;
            }
            if last != t.ready_tail || count != t.ready_count {
                return false;
            }
        }
        for n in self.nodes.iter() {
            let mut count = 0u32;
            let mut cur = n.inflight_head;
            let mut last = NONE;
            while cur != NONE {
                let task = self.tasks.get_index(cur);
                if task.node != n.id {
                    return false;
                }
                last = cur;
                cur = task.n_next;
                count += 1;
            }
            if count != n.inflight_count {
                return false;
            }
            if count == 0 {
                if n.inflight_head != NONE || n.inflight_tail != NONE {
                    return false;
                }
            } else if last != n.inflight_tail {
                return false;
            }
        }
        true
    }

    // ---- 堆操作薄封装 ---------------------------------------------------
    //
    // 全部通过字段解构拿到 (heap, tenants, tasks) 的不相交借用，
    // 避免方法级 `&mut self` 与视图借用冲突。

    fn heap_push(&mut self, tenant: TenantId) {
        let Scheduler { heap, tenants, tasks, .. } = self;
        let mut v = HeapView { tenants, tasks };
        heap.push(tenant, &mut v);
    }

    fn heap_pop(&mut self) -> TenantId {
        let Scheduler { heap, tenants, tasks, .. } = self;
        let mut v = HeapView { tenants, tasks };
        heap.pop(&mut v).expect("heap must be nonempty")
    }

    fn heap_remove(&mut self, pos: usize) {
        let Scheduler { heap, tenants, tasks, .. } = self;
        let mut v = HeapView { tenants, tasks };
        heap.remove_at(pos, &mut v).expect("valid heap position");
    }

    fn heap_sift_up(&mut self, pos: usize) {
        let Scheduler { heap, tenants, tasks, .. } = self;
        let mut v = HeapView { tenants, tasks };
        heap.sift_up(pos, &mut v);
    }

    // ---- 在途链 ---------------------------------------------------------

    fn attach_inflight(&mut self, node: NodeId, slot: u32) {
        let n = &mut self.nodes[node as usize];
        let old_tail = n.inflight_tail;
        n.inflight_tail = slot;
        if old_tail == NONE {
            n.inflight_head = slot;
        } else {
            self.tasks.get_index_mut(old_tail).n_next = slot;
            self.tasks.get_index_mut(slot).n_prev = old_tail;
        }
        n.inflight_count += 1;
    }

    fn detach_inflight(&mut self, node: NodeId, slot: u32, prev: u32, next: u32) {
        let n = &mut self.nodes[node as usize];
        if prev == NONE {
            n.inflight_head = next;
        } else {
            self.tasks.get_index_mut(prev).n_next = next;
        }
        if next == NONE {
            n.inflight_tail = prev;
        } else {
            self.tasks.get_index_mut(next).n_prev = prev;
        }
        n.inflight_count -= 1;
        let task = self.tasks.get_index_mut(slot);
        task.n_next = NONE;
        task.n_prev = NONE;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sched(tenants: u32, nodes: u32, tasks: u32) -> Scheduler {
        let mut s = Scheduler::new(tenants, tasks, nodes);
        for n in 0..nodes {
            s.register_node(n, 0);
        }
        s
    }

    #[test]
    fn weight_share_is_proportional() {
        let mut s = sched(2, 4, 10_000);
        s.set_weight(0, 1);
        s.set_weight(1, 3);
        for _ in 0..4_000 {
            s.enqueue(0, 0).unwrap();
            s.enqueue(1, 0).unwrap();
        }
        // 只统计双方都有积压的前缀：等高队列下高权重租户会先耗尽，
        // 排空阶段的份额不再反映调度比例。
        let measured = 4_000;
        for _ in 0..measured {
            assert!(s.pick(0).is_some());
            assert!(s.ready_depth(0) > 0 && s.ready_depth(1) > 0, "both must stay backlogged");
        }
        let a = s.snapshot(0).assigned_total as f64;
        let b = s.snapshot(1).assigned_total as f64;
        let ratio = b / a;
        assert!((2.94..=3.06).contains(&ratio), "ratio={ratio}");
    }

    #[test]
    fn zero_weight_freezes_and_resumes() {
        let mut s = sched(1, 1, 100);
        s.set_weight(0, 1);
        s.enqueue(0, 0).unwrap();
        s.enqueue(0, 0).unwrap();
        assert!(s.pick(0).is_some());
        s.set_weight(0, 0);
        assert!(s.pick(0).is_none());
        assert_eq!(s.ready_depth(0), 1);
        s.set_weight(0, 2);
        assert!(s.pick(0).is_some());
        assert_eq!(s.ready_depth(0), 0);
    }

    #[test]
    fn tie_break_is_fifo() {
        let mut s = sched(3, 2, 100);
        for t in 0..3 {
            s.set_weight(t, 1);
        }
        let h0 = s.enqueue(0, 0).unwrap();
        let h1 = s.enqueue(1, 0).unwrap();
        let h2 = s.enqueue(2, 0).unwrap();
        let a1 = s.pick(0).unwrap();
        let a2 = s.pick(0).unwrap();
        let a3 = s.pick(0).unwrap();
        assert_eq!(a1.task, s.task_id_of(h0));
        assert_eq!(a2.task, s.task_id_of(h1));
        assert_eq!(a3.task, s.task_id_of(h2));
    }
}
