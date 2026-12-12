//! 老化（anti-starvation）机制的纯函数部分。
//!
//! # 模型
//!
//! 任务在就绪队列中每等待一个时间桶（[`AGING_BUCKET_MS`]），其所属租户获得一档
//! 老化信用 `AGE_STEP`，从调度键 `pass` 中扣减。信用上限为 `STRIDE_MAX`：
//! 而 stride 调度不变量保证任意两个在场租户的 `pass` 之差不超过最大步长
//! `STRIDE_MAX`，因此攒满信用的长期等待者必然取得全局最小键、下一个被调度，
//! 饥饿不可能发生。该结论的形式化陈述见 `lean/`。
//!
//! 键只随等待时间单调下降，所以堆修复只需要上浮。

use crate::scheduler::Weight;

/// 一个老化桶的时长（毫秒）。
pub const AGING_BUCKET_MS: u64 = 100;

/// 虚拟键空间的总量纲；租户步长 = `STRIDE_MAX / weight`。
pub const STRIDE_MAX: u64 = 1 << 32;

/// 老化档位数；攒满后信用恰好覆盖一个最大步长。
pub const MAX_AGE_LEVEL: u32 = 32;

/// 每档信用。
pub const AGE_STEP: u64 = STRIDE_MAX / MAX_AGE_LEVEL as u64;

/// 权重 → 步长。权重为 0 时返回 `None`（不参与调度）。
///
/// 权重越大步长越小，`pass` 增长越慢，因而越频繁地赢得最小键——
/// 长期分配比例正比于已购权重。
pub fn stride_for(weight: Weight) -> Option<u64> {
    if weight == 0 {
        None
    } else {
        Some(STRIDE_MAX / weight as u64)
    }
}

/// 等待时长 → 老化档位（封顶 [`MAX_AGE_LEVEL`]）。
pub fn level_for_wait(wait_ms: u64) -> u32 {
    let level = wait_ms / AGING_BUCKET_MS;
    level.min(MAX_AGE_LEVEL as u64) as u32
}

/// 档位 → 信用键值。
pub fn credit_for_level(level: u32) -> u64 {
    level.min(MAX_AGE_LEVEL) as u64 * AGE_STEP
}

/// 租户当前有效调度键：`pass - 老化信用`（饱和减法）。
pub fn effective_key(pass: u64, level: u32) -> u64 {
    pass.saturating_sub(credit_for_level(level))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stride_is_inverse_of_weight() {
        let s1 = stride_for(1).unwrap();
        let s4 = stride_for(4).unwrap();
        assert_eq!(s1, 4 * s4);
        assert_eq!(stride_for(0), None);
    }

    #[test]
    fn level_monotone_and_capped() {
        assert_eq!(level_for_wait(0), 0);
        assert_eq!(level_for_wait(99), 0);
        assert_eq!(level_for_wait(100), 1);
        assert_eq!(level_for_wait(3_199), 31);
        assert_eq!(level_for_wait(100_000), MAX_AGE_LEVEL);
    }

    #[test]
    fn full_credit_covers_one_max_stride() {
        assert_eq!(credit_for_level(MAX_AGE_LEVEL), STRIDE_MAX);
        assert_eq!(effective_key(STRIDE_MAX, MAX_AGE_LEVEL), 0);
    }
}
