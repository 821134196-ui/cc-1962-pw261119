//! 单调毫秒时钟抽象。
//!
//! 生产代码用 [`SystemClock`]（基于 `Instant`，不受墙钟回调影响）；
//! 性质检查注入 [`ManualClock`]，可以精确制造"节点失联 5 秒""长期等待"等场景。

use std::time::Instant;

/// 毫秒时间戳。调度器内部一切超时判断都以此类型表达。
pub type Ms = u64;

/// 心跳超过该阈值未刷新的节点判定为失联。
pub const DEAD_NODE_THRESHOLD_MS: Ms = 5_000;

pub trait Clock {
    fn now_ms(&self) -> Ms;
}

/// 生产时钟：进程启动为零点的单调时钟。
#[derive(Debug)]
pub struct SystemClock {
    epoch: Instant,
}

impl Default for SystemClock {
    fn default() -> Self {
        Self { epoch: Instant::now() }
    }
}

impl SystemClock {
    pub fn new() -> Self {
        Self::default()
    }
}

impl Clock for SystemClock {
    fn now_ms(&self) -> Ms {
        self.epoch.elapsed().as_millis() as Ms
    }
}

/// 测试时钟：外部显式拨时间，保证性质检查完全确定可复现。
#[derive(Debug, Default, Clone)]
pub struct ManualClock {
    now: Ms,
}

impl ManualClock {
    pub fn new() -> Self {
        Self { now: 0 }
    }

    pub fn advance(&mut self, delta: Ms) {
        self.now = self.now.saturating_add(delta);
    }

    pub fn set(&mut self, now: Ms) {
        self.now = now;
    }
}

impl Clock for ManualClock {
    fn now_ms(&self) -> Ms {
        self.now
    }
}
