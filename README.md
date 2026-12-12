# pointwise — 云渲染多租户调度器

按租户**已购权重**比例分配算力，对**长期等待者逐档提升优先级**（反饥饿），
并在节点失联后 **5 秒内恢复分配**的确定性调度器。所有热路径零外部依赖、
零动态分配；核心服务进展保证另有一套 **Lean 4 形式化证明**。

## 需求与交付对照

| 需求 | 实现 | 验证 |
| --- | --- | --- |
| 按已购权重比例分配算力 | stride / 虚拟完成时间调度 | `extreme_burst`、demo 实测份额 6.25/12.5/25/50/6.25% |
| 长期等待者逐步获得更高优先级 | 老化轮（aging wheel）信用扣减 | `no_starvation_under_aging`、`Aging.lean` |
| 有限到达率下的服务进展保证 | 次临界负载积压排空定理 | `lean/Pointwise/Service.lean` |
| 4,000 租户队列常驻 < 170 MiB | 定长侵入式槽位池，队列只存 `u32` 索引 | `memory_budget_for_4000_tenants`：**152.88 MiB** |
| 调度决策 p99 < 2 ms | 二叉最小堆，热路径 O(log n) 无分配 | `pick-p99-under-2ms`：**p99 = 0.4 µs** |
| 节点失联 5 秒内恢复 | 心跳超时（严格 > 5000 ms）+ 零分配回收 | `dead_node_recovers_within_five_seconds` |
| 空队列权重修改 | 空/冻结租户不触碰堆，首次入队生效 | `empty_queue_weight_change` |
| 极端突发 | 槽位池满显式拒绝（返回 `None`），不 OOM | `extreme_burst` |
| 权重归零 | 立即移出堆冻结，任务保留，恢复不插队 | `weight_to_zero` |
| 同分任务排序 | 全序键 `(有效键, 全局入队序号, 租户 id)` | `tie_break_total_order` |

## 目录结构

```
src/
  slab.rs       定长侵入式槽位池（generation 句柄，裸 u32 索引队列）
  heap.rs       外部比较器的二叉最小堆（MinHeap<u32>）
  aging.rs      步长、老化档位、信用、有效键的纯函数与常量
  scheduler.rs  核心调度器：入队/挑选/完成/老化/故障回收
  time.rs       单调时钟抽象（SystemClock / 可注入 ManualClock）
bin/
  check.rs      8 项可执行检查（含 p99 基准），失败时退出码非零
  demo.rs       完整生命周期演示
tests/
  properties.rs 8 个确定性性质测试 + 20,000 步模糊不变量测试
  common/       xorshift64 RNG、不变量断言、FIFO 服务日志
lean/
  Pointwise/Fairness.lean  加权步长调度的确定性份额偏差界
  Pointwise/Aging.lean     老化机制的有界等待（反饥饿）证明
  Pointwise/Guarantee.lean 顶层保证汇总
  Pointwise/Service.lean   有限到达率（次临界）下的积压排空与进展
```

## 核心算法

### 1. 加权公平（stride scheduling）

- 虚拟键空间总量纲 `STRIDE_MAX = 2^32`；
- 正权重租户的步长 `stride(w) = STRIDE_MAX / w`，权重越大步长越小、被选中越频繁；
- 每次只服务当前 `pass` 最小的租户，服务后其 `pass += stride`；
- 权重为 0 的租户不产生步长，被移出就绪堆冻结，其任务原样保留。

### 2. 老化反饥饿（aging wheel）

- 等待时间按 `AGING_BUCKET_MS = 100 ms` 分桶，每跨一个桶老化档位 +1（封顶 32 档）；
- 每档从调度键扣减固定信用 `AGE_STEP = STRIDE_MAX / 32`，满档累计扣减一个完整
  `STRIDE_MAX`，对应等待 3.2 秒；
- 有效键 `effective_key = pass.saturating_sub(credit)`，信用只属于**等待者**：
  租户被服务后按新队首的入队时间重算档位（`scheduler.rs` 的 `pick`）；
- 全序排序键 `(effective_key, head 入队序号, 租户 id)`，任何情况下都无歧义。

### 3. 有界内存

- 所有任务驻留在一个**启动即定长预分配**的 `SlotPool<Task>` 中，带 generation 校验
  的 `Handle` 防止 ABA；就绪队列、每节点在途双向链表、每租户 FIFO 全部只存裸
  `u32` 槽位索引，不做任何逐任务 `Box`/`Vec` 分配；
- 池满时 `enqueue` 返回 `None`（背压），绝不 OOM；
- 4,000 租户 × 1,000 深度 = 400 万任务槽位全预分配时实测
  **160,301,312 字节 = 152.88 MiB < 170 MiB**。

### 4. 故障检测与恢复

- `maintain(now)` 每轮推进老化并收割心跳超时节点，判定条件是
  `now - last_heartbeat > 5000 ms`（严格大于，4999 ms 不触发、5001 ms 触发）；
- 回收把死节点在途链表逐摘下、头插回各租户就绪队列，复用预分配的 scratch
  缓冲做去重，**恢复路径零分配**；
- 被回收任务重新参与老化排序，节点重新上线后立即恢复分配。

## Rust ↔ Lean 保证对应

Lean 模型只用核心库（无 Mathlib），与 Rust 常量、语义一一对应：

| Rust 机制 | Lean 定理 | 内容 |
| --- | --- | --- |
| stride + 最小键挑选 | `Fairness.throughput_deviation` | 持续有积压时 `|n_i·w_j − n_j·w_i| ≤ w_i·w_j`，长期份额以 O(1) 绝对偏差逼近权重比 |
| pass 差不超过一个量纲 | `Fairness.pass_spread_le` | 任意两活跃租户 `pass` 双向差界，归纳证明 |
| 老化信用扣减 | `Aging.aged_key_le_raw_pass` | 满档租户有效键不高于任何租户的原始 pass |
| 反饥饿 | `Aging.blocker_cannot_last` | 剩余阻塞者原始 pass 必更低，且至多再被服务 `w_j` 次即被追过——有界步数内必被服务 |
| 有限到达率 | `Service.backlog_drains` | 次临界 `A < C` 下，初始积压 B 在 `B/(C−A)+1` 个桶内排空 |
| 加权进展 | `Service.weighted_progress` | 份额偏差界在有限到达窗口内依然成立 |

`Aging.lean` 末尾的 `#eval` 是可执行检查，输出与 `src/aging.rs` 常量逐一吻合
（桶 100ms、32 档、步长 134217728、满档信用 4294967296）。

## 构建与运行

### Rust（musl 自包含工具链，无需系统 cc）

`.cargo/config.toml` 已固定 `x86_64-unknown-linux-musl` 目标与 `rust-lld` 链接器：

```bash
cargo test                                  # 14 个测试（6 单元 + 8 性质）
cargo run --release --bin pointwise-check   # 8 项可执行检查，任一失败退出码非零
cargo run --release --bin pointwise-demo    # 生命周期演示
```

### Lean 4 形式化

```bash
cd lean
lake build Pointwise.Guarantee   # 零警告零错误构建整条保证链
```

## 实测结果（release，本机）

```
[PASS] memory-4000-tenants-under-170MiB
        160301312 bytes = 152.88 MiB / 170 MiB（400 万任务槽位全预分配）
[PASS] pick-p99-under-2ms
        10,000 次决策（4,000 租户全积压）：p50=0.2µs p99=0.4µs p99.9=0.8µs max=20.1µs
[PASS] dead-node-5s-recovery
        在途任务在 >5s 心跳超时后当轮回收，重新上线即恢复分配
[PASS] aging-bounded-wait
        1:1000 权重差下，等待者 100ms 内（理论上界 3200ms）获得服务
```

调度 p99 0.4 µs 相对 2 ms 预算有约 5,000 倍余量；内存余量约 17 MiB。
