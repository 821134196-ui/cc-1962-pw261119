//! 定容侵入式槽位池。
//!
//! 所有任务对象常驻在一段连续的 `Vec` 里，队列结构（就绪堆、租户链、老化轮、
//! 节点在途链）只保存 `u32` 槽位索引，不做任何单任务堆分配。
//!
//! 槽位带代数（generation）：偶数表示空闲、奇数表示占用，句柄同时记录代数，
//! 失效句柄（任务已完成/取消后槽位被复用）会被拒绝，避免 ABA 误操作。

/// 空链/空槽位哨兵。
pub const NONE: u32 = u32::MAX;

struct Slot<T> {
    value: std::mem::MaybeUninit<T>,
    /// 偶数 = 空闲，奇数 = 占用；每次分配翻转一次。
    gen: u32,
    /// 空闲链后继，仅在空闲时有效。
    next_free: u32,
}

/// 槽位句柄：索引 + 分配代数。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Handle {
    pub idx: u32,
    gen: u32,
}

impl Handle {
    pub fn index(self) -> usize {
        self.idx as usize
    }
}

/// 固定上限的对象池。
pub struct SlotPool<T> {
    slots: Vec<Slot<T>>,
    free_head: u32,
    len: u32,
}

impl<T> SlotPool<T> {
    /// 预分配 `capacity` 个槽位；之后不再向分配器申请内存。
    pub fn with_capacity(capacity: u32) -> Self {
        let mut slots = Vec::with_capacity(capacity as usize);
        for i in 0..capacity {
            slots.push(Slot {
                value: std::mem::MaybeUninit::uninit(),
                gen: 0,
                next_free: if i + 1 < capacity { i + 1 } else { NONE },
            });
        }
        Self { slots, free_head: 0, len: 0 }
    }

    pub fn capacity(&self) -> u32 {
        self.slots.len() as u32
    }

    pub fn len(&self) -> u32 {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// 池满返回 `None`，调用方应在容量规划阶段保证上限。
    pub fn insert(&mut self, value: T) -> Option<Handle> {
        let idx = self.free_head;
        if idx == NONE {
            return None;
        }
        let slot = &mut self.slots[idx as usize];
        slot.value.write(value);
        slot.gen |= 1; // 偶数 -> 奇数
        self.free_head = slot.next_free;
        slot.next_free = NONE;
        self.len += 1;
        Some(Handle { idx, gen: slot.gen })
    }

    fn slot_of(&self, h: Handle) -> Option<&Slot<T>> {
        let slot = self.slots.get(h.idx as usize)?;
        if slot.gen != h.gen || slot.gen & 1 == 0 {
            return None;
        }
        Some(slot)
    }

    pub fn get(&self, h: Handle) -> Option<&T> {
        self.slot_of(h).map(|s| unsafe { s.value.assume_init_ref() })
    }

    pub fn get_mut(&mut self, h: Handle) -> Option<&mut T> {
        let valid = self.slot_of(h).is_some();
        if !valid {
            return None;
        }
        Some(unsafe { self.slots[h.idx as usize].value.assume_init_mut() })
    }

    /// 按裸索引访问占用槽位（仅返回值，不做代数校验）。
    /// 调用方必须保证 `idx < capacity` 且槽位当前占用。
    pub fn get_index(&self, idx: u32) -> &T {
        debug_assert!(idx != NONE && (idx as usize) < self.slots.len() && self.slots[idx as usize].gen & 1 == 1);
        unsafe { self.slots[idx as usize].value.assume_init_ref() }
    }

    pub fn get_index_mut(&mut self, idx: u32) -> &mut T {
        debug_assert!(idx != NONE && (idx as usize) < self.slots.len() && self.slots[idx as usize].gen & 1 == 1);
        unsafe { self.slots[idx as usize].value.assume_init_mut() }
    }

    pub fn is_live(&self, h: Handle) -> bool {
        self.slot_of(h).is_some()
    }

    /// 释放句柄并返回对象；失效句柄返回 `None`。
    pub fn remove(&mut self, h: Handle) -> Option<T> {
        let valid = self.slot_of(h).is_some();
        if !valid {
            return None;
        }
        let slot = &mut self.slots[h.idx as usize];
        let value = unsafe { slot.value.assume_init_read() };
        slot.gen = slot.gen.wrapping_add(1); // 奇数 -> 偶数
        slot.next_free = self.free_head;
        self.free_head = h.idx;
        self.len -= 1;
        Some(value)
    }

    /// 当前后备内存的精确字节数（按 Vec 容量计，含未用槽位）。
    pub fn memory_bytes(&self) -> usize {
        self.slots.capacity() * std::mem::size_of::<Slot<T>>()
    }
}

impl<T> Drop for SlotPool<T> {
    fn drop(&mut self) {
        for slot in self.slots.iter_mut() {
            if slot.gen & 1 == 1 {
                unsafe { slot.value.assume_init_drop() };
            }
        }
    }
}
