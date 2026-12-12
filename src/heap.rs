//! 二叉最小堆，存储外部对象的 `u32` 索引。
//!
//! 键不存放在堆内：比较与堆位置回写都通过 [`HeapIndex`] 上下文实时访问对象数组。
//! 上下文由调用方以**不相交字段视图**实现（同时持有租户数组的 `&mut` 与任务池的
//! `&`），因此租户有效键变化后只需对受影响元素做一次上浮，无需重建堆，也不存在
//! 闭包对同一数组的冲突借用。

use std::cmp::Ordering;

/// 堆索引的访问上下文。
pub trait HeapIndex {
    /// a 的键是否严格小于 b（键为全序，无并列）。
    fn less(&self, a: u32, b: u32) -> bool;
    /// 回写对象在堆中的位置；`usize::MAX` 表示已出堆。
    fn set_pos(&mut self, idx: u32, pos: usize);
    /// 读取对象当前记录的堆位置。
    fn pos_of(&self, idx: u32) -> usize;

    fn cmp(&self, a: u32, b: u32) -> Ordering {
        if self.less(a, b) {
            Ordering::Less
        } else if self.less(b, a) {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

#[derive(Debug)]
pub struct MinHeap {
    v: Vec<u32>,
}

impl MinHeap {
    pub fn with_capacity(cap: usize) -> Self {
        Self { v: Vec::with_capacity(cap) }
    }

    pub fn len(&self) -> usize {
        self.v.len()
    }

    pub fn is_empty(&self) -> bool {
        self.v.is_empty()
    }

    pub fn peek(&self) -> Option<u32> {
        self.v.first().copied()
    }

    pub fn index_at(&self, pos: usize) -> u32 {
        self.v[pos]
    }

    pub fn push<H: HeapIndex>(&mut self, idx: u32, h: &mut H) {
        let pos = self.v.len();
        self.v.push(idx);
        h.set_pos(idx, pos);
        self.sift_up(pos, h);
    }

    pub fn pop<H: HeapIndex>(&mut self, h: &mut H) -> Option<u32> {
        if self.v.is_empty() {
            return None;
        }
        let top = self.v[0];
        h.set_pos(top, usize::MAX);
        let last = self.v.pop().unwrap();
        if !self.v.is_empty() {
            self.v[0] = last;
            h.set_pos(last, 0);
            self.sift_down(0, h);
        }
        Some(top)
    }

    pub fn remove_at<H: HeapIndex>(&mut self, pos: usize, h: &mut H) -> Option<u32> {
        if pos >= self.v.len() {
            return None;
        }
        let removed = self.v[pos];
        h.set_pos(removed, usize::MAX);
        let last = self.v.pop().unwrap();
        if pos < self.v.len() {
            self.v[pos] = last;
            h.set_pos(last, pos);
            if !self.sift_up(pos, h) {
                self.sift_down(pos, h);
            }
        }
        Some(removed)
    }

    /// 键只可能减小后的上浮修复；返回是否发生了移动。
    pub fn sift_up<H: HeapIndex>(&mut self, mut pos: usize, h: &mut H) -> bool {
        let idx = self.v[pos];
        let mut moved = false;
        while pos > 0 {
            let parent = (pos - 1) / 2;
            if h.less(idx, self.v[parent]) {
                let p = self.v[parent];
                self.v[pos] = p;
                h.set_pos(p, pos);
                pos = parent;
                moved = true;
            } else {
                break;
            }
        }
        if moved {
            self.v[pos] = idx;
            h.set_pos(idx, pos);
        }
        moved
    }

    fn sift_down<H: HeapIndex>(&mut self, mut pos: usize, h: &mut H) {
        let n = self.v.len();
        let idx = self.v[pos];
        loop {
            let left = pos * 2 + 1;
            if left >= n {
                break;
            }
            let right = left + 1;
            let child = if right < n && h.less(self.v[right], self.v[left]) {
                right
            } else {
                left
            };
            if h.less(self.v[child], idx) {
                let c = self.v[child];
                self.v[pos] = c;
                h.set_pos(c, pos);
                pos = child;
            } else {
                break;
            }
        }
        self.v[pos] = idx;
        h.set_pos(idx, pos);
    }

    /// 不变量自检：位置映射一致 + 堆序。
    pub fn verify<H: HeapIndex>(&self, h: &H) -> bool {
        for (pos, &idx) in self.v.iter().enumerate() {
            if h.pos_of(idx) != pos {
                return false;
            }
            if pos > 0 && h.less(idx, self.v[(pos - 1) / 2]) {
                return false;
            }
        }
        true
    }

    pub fn memory_bytes(&self) -> usize {
        self.v.capacity() * std::mem::size_of::<u32>()
    }
}
