/-! # 加权步长（stride）调度的份额模型与确定性偏差界

不依赖 Mathlib，仅用 Lean 核心库。模型与 Rust 实现 `src/aging.rs`、
`src/scheduler.rs` 一一对应：

- 虚拟键空间总量纲 `S = STRIDE_MAX = 2^32`；
- 正权重租户的步长 `stride w = S / w`（部署时取 `S` 为所有权重的公倍数）；
- 每次调度只提升当前最小 `pass` 租户的 `pass`；
- 主结论 `throughput_deviation`：任意两个持续有积压的租户 i、j，在 N 次
  决策中被服务次数 `n_i, n_j` 满足
  `|n_i * w_j - n_j * w_i| <= w_i * w_j`，
  即长期份额以 O(1) 绝对偏差逼近权重比 `w_i : w_j`。
-/

namespace Pointwise.Fairness

/-- 乘法交换结合的通用重排：`a * (c * b) = (a * c) * b`。 -/
theorem mul_rotate (a b c : Nat) : a * (c * b) = (a * c) * b := by
  simp [Nat.mul_comm, Nat.mul_left_comm]

/-- 四项重排：`a * b * (c * d) = (a * c) * (b * d)`。 -/
theorem mul4 (a b c d : Nat) : a * b * (c * d) = (a * c) * (b * d) := by
  simp [Nat.mul_comm, Nat.mul_left_comm]

/-- 份额证明专用：`b * (s * a) = s * (a * b)`。 -/
theorem swap3 (a b s : Nat) : b * (s * a) = s * (a * b) := by
  simp [Nat.mul_comm, Nat.mul_left_comm]

/-- 虚拟键空间总量纲，对应 Rust `aging::STRIDE_MAX`。 -/
def STRIDE_MAX : Nat := 2 ^ 32

/-- 正权重租户的步长。 -/
def stride (w : Nat) (_hdiv : w ∣ STRIDE_MAX) : Nat := STRIDE_MAX / w

/-- 步长不超过总量纲（权重大于等于 1）。 -/
theorem stride_le_MAX (w : Nat) (_hw : 0 < w) (hdiv : w ∣ STRIDE_MAX) :
    stride w hdiv ≤ STRIDE_MAX := by
  unfold stride
  exact Nat.div_le_self _ _

/-- 调度状态：n 个租户各自的虚拟完成时间 pass。 -/
abbrev State (n : Nat) := Fin n → Nat

/-- 权重表：活跃租户权重大于 0。 -/
abbrev Weights (n : Nat) := Fin n → Nat

/-- 一步决策：i 必须是当前 pass 最小的活跃租户（同分者由全序 tie-break 裁决）。 -/
def IsMinPick {n : Nat} (g : State n) (active : Fin n → Prop) (i : Fin n) : Prop :=
  active i ∧ ∀ j, active j → g i ≤ g j

/-- 决策后状态：只有 i 的 pass 增加一个步长。 -/
def step {n : Nat} (g : State n) (w : Weights n)
    (hdiv : ∀ i, w i ∣ STRIDE_MAX) (i : Fin n) : State n :=
  fun j => if j = i then g j + stride (w i) (hdiv i) else g j

/-- 可达状态：全零初始状态，经若干次合法最小键决策得到。 -/
inductive Reachable {n : Nat} (w : Weights n)
    (hdiv : ∀ i, w i ∣ STRIDE_MAX) (active : Fin n → Prop) :
    State n → Prop where
  | zero : Reachable w hdiv active (fun _ => 0)
  | succ {g i} (h : Reachable w hdiv active g) (hpick : IsMinPick g active i) :
      Reachable w hdiv active (step g w hdiv i)

/-- 主不变量：任意两个活跃租户的 pass 之差不超过 S（两个方向都成立）。 -/
theorem pass_spread_le {n : Nat} {w : Weights n}
    (hdiv : ∀ i, w i ∣ STRIDE_MAX) {active : Fin n → Prop}
    {g : State n} (hr : Reachable w hdiv active g) (i j : Fin n)
    (hi : active i) (hj : active j) :
    g i ≤ g j + STRIDE_MAX ∧ g j ≤ g i + STRIDE_MAX := by
  induction hr
  case zero =>
    have h0 : (0 : Nat) ≤ (0 : Nat) + STRIDE_MAX := Nat.zero_le _
    exact ⟨h0, h0⟩
  case succ g k hrec hpick ih =>
    have hk : active k := hpick.1
    have Spos : 0 < STRIDE_MAX := by decide
    have wpos : 0 < w k := Nat.pos_of_dvd_of_pos (hdiv k) Spos
    have sk : stride (w k) (hdiv k) ≤ STRIDE_MAX :=
      stride_le_MAX (w k) wpos (hdiv k)
    have hmin : ∀ x, active x → g k ≤ g x := hpick.2
    have ih1 := ih.1
    have ih2 := ih.2
    have goal1 : (if i = k then g i + stride (w k) (hdiv k) else g i) ≤
                 (if j = k then g j + stride (w k) (hdiv k) else g j) + STRIDE_MAX := by
      by_cases hik : i = k
      · rw [ite_eq_left hik]
        by_cases hjk : j = k
        · rw [ite_eq_left hjk]; omega
        · rw [ite_eq_right hjk]; have hm := hmin j hj; rw [hik] at *; omega
      · rw [ite_eq_right hik]
        by_cases hjk : j = k
        · rw [ite_eq_left hjk]; omega
        · rw [ite_eq_right hjk]; exact ih1
    have goal2 : (if j = k then g j + stride (w k) (hdiv k) else g j) ≤
                 (if i = k then g i + stride (w k) (hdiv k) else g i) + STRIDE_MAX := by
      by_cases hjk : j = k
      · rw [ite_eq_left hjk]
        by_cases hik : i = k
        · rw [ite_eq_left hik]; omega
        · rw [ite_eq_right hik]; have hm := hmin i hi; rw [hjk] at *; omega
      · rw [ite_eq_right hjk]
        by_cases hik : i = k
        · rw [ite_eq_left hik]; omega
        · rw [ite_eq_right hik]; exact ih2
    exact ⟨goal1, goal2⟩

/-- 份额偏差界：持续有积压时，服务次数之比与权重比的绝对偏差被 w_i*w_j 夹住。

证明路径：`pass = n * S / w`，配合 `pass_spread_le`，两边乘 `w_i*w_j`
后用 `s_i*w_i = S = s_j*w_j` 消去除法，再约去正数 S。 -/
theorem throughput_deviation {n : Nat} {w : Weights n}
    (hdiv : ∀ i, w i ∣ STRIDE_MAX) {active : Fin n → Prop}
    {g : State n} (hr : Reachable w hdiv active g)
    (counts : Fin n → Nat)
    (hcount : ∀ j, g j = counts j * stride (w j) (hdiv j))
    (i j : Fin n) (hi : active i) (hj : active j) :
    counts i * w j ≤ counts j * w i + w i * w j ∧
    counts j * w i ≤ counts i * w j + w i * w j := by
  let wi := w i
  let wj := w j
  let s_i := stride wi (hdiv i)
  let s_j := stride wj (hdiv j)
  have ssi : s_i * wi = STRIDE_MAX := by
    unfold s_i stride; exact Nat.div_mul_cancel (hdiv i)
  have ssj : s_j * wj = STRIDE_MAX := by
    unfold s_j stride; exact Nat.div_mul_cancel (hdiv j)
  have Spos : 0 < STRIDE_MAX := by decide
  have wipos : 0 < wi := Nat.pos_of_dvd_of_pos (hdiv i) Spos
  have wjpos : 0 < wj := Nat.pos_of_dvd_of_pos (hdiv j) Spos
  have wwpos : 0 < wi * wj := Nat.mul_pos wipos wjpos
  have pi : g i = counts i * s_i := hcount i
  have pj : g j = counts j * s_j := hcount j
  have spread := pass_spread_le hdiv hr i j hi hj
  -- (n_i * w_j) * S = (n_i * s_i) * (w_i * w_j)
  have e1a : (counts i * wj) * STRIDE_MAX =
             (counts i * s_i) * (wi * wj) := by
    calc
      (counts i * wj) * STRIDE_MAX
        = counts i * (wj * STRIDE_MAX) := by rw [Nat.mul_assoc]
      _ = counts i * (wj * (s_i * wi)) := by rw [← ssi]
      _ = counts i * (s_i * (wi * wj)) := by rw [swap3 wi wj s_i]
      _ = counts i * s_i * (wi * wj) := by rw [Nat.mul_assoc]
  -- (n_j * w_i) * S = (n_j * s_j) * (w_i * w_j)
  have e1b : (counts j * wi) * STRIDE_MAX =
             (counts j * s_j) * (wi * wj) := by
    calc
      (counts j * wi) * STRIDE_MAX
        = counts j * (wi * STRIDE_MAX) := by rw [Nat.mul_assoc]
      _ = counts j * (wi * (s_j * wj)) := by rw [← ssj]
      _ = counts j * (s_j * (wj * wi)) := by rw [swap3 wj wi s_j]
      _ = counts j * s_j * (wj * wi) := by rw [Nat.mul_assoc]
      _ = (counts j * s_j) * (wi * wj) := by rw [Nat.mul_comm wj wi]
  have h1 : counts i * s_i ≤ counts j * s_j + STRIDE_MAX := by
    rw [← pi, ← pj]; exact spread.1
  have e2a : (counts j * wi + wi * wj) * STRIDE_MAX =
             (counts j * s_j + STRIDE_MAX) * (wi * wj) := by
    have dist : (counts j * wi + wi * wj) * STRIDE_MAX =
        (counts j * wi) * STRIDE_MAX + (wi * wj) * STRIDE_MAX := Nat.add_mul _ _ _
    rw [dist, e1b]
    have flip : (wi * wj) * STRIDE_MAX = STRIDE_MAX * (wi * wj) := Nat.mul_comm _ _
    rw [flip, ← Nat.add_mul]
  have main1 : (counts i * wj) * STRIDE_MAX ≤
               (counts j * wi + wi * wj) * STRIDE_MAX := by
    rw [e1a, e2a]; exact Nat.mul_le_mul_right (wi * wj) h1
  have h2 : counts j * s_j ≤ counts i * s_i + STRIDE_MAX := by
    rw [← pj, ← pi]; exact spread.2
  have e2b : (counts i * wj + wi * wj) * STRIDE_MAX =
             (counts i * s_i + STRIDE_MAX) * (wi * wj) := by
    have dist : (counts i * wj + wi * wj) * STRIDE_MAX =
        (counts i * wj) * STRIDE_MAX + (wi * wj) * STRIDE_MAX := Nat.add_mul _ _ _
    rw [dist, e1a]
    have flip : (wi * wj) * STRIDE_MAX = STRIDE_MAX * (wi * wj) := Nat.mul_comm _ _
    rw [flip, ← Nat.add_mul]
  have main2 : (counts j * wi) * STRIDE_MAX ≤
               (counts i * wj + wi * wj) * STRIDE_MAX := by
    rw [e1b, e2b]; exact Nat.mul_le_mul_right (wi * wj) h2
  have cancel : ∀ a b c : Nat, 0 < c → a * c ≤ b * c → a ≤ b := by
    intro a b c hc h
    exact Nat.le_of_mul_le_mul_right h hc
  exact ⟨cancel _ _ _ Spos main1, cancel _ _ _ Spos main2⟩

end Pointwise.Fairness
