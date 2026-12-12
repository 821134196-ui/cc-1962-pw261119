//! pointwise — 云渲染租户调度器
//!
//! # 设计概览
//!
//! - [`scheduler`]：核心调度器。按租户**已购权重**做加权公平（stride/虚拟完成时间），
//!   长期等待者通过 [`aging`] 机制逐档提升有效优先级（反饥饿），同有效键按入队序号
//!   FIFO 决胜（同分确定性）。
//! - [`heap`]：二叉最小堆，比较键为 `(effective_key, enqueue_seq)`。
//! - [`slab`]：任务的全局侵入式槽位池，所有队列（就绪/在途/自由链）都只存 `u32` 索引，
//!   4,000 租户 × 任意队列深度的常驻内存有硬上界。
//! - [`time`]：单调毫秒时钟抽象（可注入），故障判定与恢复计时都基于它。
//! - [`aging`]：等待时长分桶（aging wheel），每跨越一个档位获得一次固定的 key 下调；
//!   老化推进只在 [`scheduler::Scheduler::maintain`] 里发生，出队热路径保持 O(log n)。
//!
//! 可执行性质检查见 `tests/properties.rs`；有限到达率下的服务进展保证的数学模型
//! 与 Lean 4 形式化见仓库 `lean/` 目录。

pub mod aging;
pub mod heap;
pub mod slab;
pub mod scheduler;
pub mod time;

pub use scheduler::{Assignment, NodeId, Scheduler, TaskId, TenantId, Weight};
pub use slab::Handle;
