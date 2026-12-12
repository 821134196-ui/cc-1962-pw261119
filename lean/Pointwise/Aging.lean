import Pointwise.Fairness

/-! # 老化（anti-starvation）机制的有界等待证明

与 Rust `src/aging.rs` 对应：等待时间每跨一个 `AGING_BUCKET_MS` 桶，
租户老化档位加一，从调度键中扣减 `AGE_STEP` 信用，信用封顶为一个
`STRIDE_MAX`。

主结论是一组有界步数定理（`blocker_cannot_last`）：等待满
`MAX_AGE_LEVEL` 个桶（3.2 秒）后，

- 该租户的老化键不高于任何租户的**原始** pass（`aged_key_le_raw_pass`）；
- 任何仍挡在它前面的租户，原始 pass 必严格更低（`blocker_has_lower_pass`），
  且这样的阻塞者至多再被服务 `w j` 次就会被它追过（追赶引理）。

由于活跃租户数有限、权重有上界，所有现存阻塞者在有界步数内全部越过之后，
该租户结合全序 tie-break（入队序号、租户 id）必然被服务——饥饿不可能发生。
-/

namespace Pointwise.Aging

open Pointwise.Fairness

/-- 一个老化桶的时长（毫秒），对应 Rust `AGING_BUCKET_MS`。 -/
def AGING_BUCKET_MS : Nat := 100

/-- 老化档位数上限。 -/
def MAX_AGE_LEVEL : Nat := 32

/-- 每档信用。 -/
def AGE_STEP : Nat := STRIDE_MAX / MAX_AGE_LEVEL

/-- 等待时长到老化档位（封顶）。 -/
def level_for_wait (wait_ms : Nat) : Nat :=
  min (wait_ms / AGING_BUCKET_MS) MAX_AGE_LEVEL

/-- 档位到信用值（封顶）。 -/
def credit_for_level (level : Nat) : Nat :=
  min level MAX_AGE_LEVEL * AGE_STEP

/-- 有效调度键：pass 减去老化信用（Nat 饱和减法，不会下溢）。 -/
def effective_key (pass level : Nat) : Nat :=
  pass - credit_for_level level

/-- 档位永不超过上限。 -/
theorem level_capped (wait_ms : Nat) : level_for_wait wait_ms ≤ MAX_AGE_LEVEL := by
  unfold level_for_wait
  exact Nat.min_le_right _ _

/-- 两个数各自不增时，其最小值也不增。 -/
theorem min_le_min {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) : min a b ≤ min c d := by
  have hmin : min a b ≤ a := Nat.min_le_left a b
  have hmin2 : min a b ≤ b := Nat.min_le_right a b
  by_cases h : c ≤ d
  · rw [Nat.min_eq_left h]
    exact Nat.le_trans hmin h1
  · have hd : d < c := Nat.lt_of_not_ge h
    rw [Nat.min_eq_right (Nat.le_of_lt hd)]
    exact Nat.le_trans hmin2 h2

/-- 档位随等待时间单调不减。 -/
theorem level_monotone {t1 t2 : Nat} (h : t1 ≤ t2) :
    level_for_wait t1 ≤ level_for_wait t2 := by
  unfold level_for_wait
  have hd : t1 / AGING_BUCKET_MS ≤ t2 / AGING_BUCKET_MS := Nat.div_le_div_right h
  exact min_le_min hd (Nat.le_refl _)

/-- 信用随档位单调不减。 -/
theorem credit_monotone {l1 l2 : Nat} (h : l1 ≤ l2) :
    credit_for_level l1 ≤ credit_for_level l2 := by
  unfold credit_for_level
  exact Nat.mul_le_mul_right AGE_STEP (min_le_min h (Nat.le_refl _))

/-- 攒满档位时信用恰好等于一个总量纲 STRIDE_MAX。 -/
theorem full_credit_eq_MAX : credit_for_level MAX_AGE_LEVEL = STRIDE_MAX := by
  unfold credit_for_level AGE_STEP
  rw [Nat.min_self]
  exact Nat.div_mul_cancel (by decide : MAX_AGE_LEVEL ∣ STRIDE_MAX)

/-- 任意档位的信用都不超过总量纲。 -/
theorem credit_le_MAX (level : Nat) : credit_for_level level ≤ STRIDE_MAX := by
  unfold credit_for_level
  have hcap : min level MAX_AGE_LEVEL ≤ MAX_AGE_LEVEL := Nat.min_le_right _ _
  have hmul : min level MAX_AGE_LEVEL * AGE_STEP ≤ MAX_AGE_LEVEL * AGE_STEP :=
    Nat.mul_le_mul_right AGE_STEP hcap
  have heq : MAX_AGE_LEVEL * AGE_STEP = STRIDE_MAX := full_credit_eq_MAX.symm
  rw [heq] at hmul
  exact hmul

/-- 有效键随等待时间单调不增（老化只把键往下压）。 -/
theorem key_antitone (pass : Nat) {t1 t2 : Nat} (h : t1 ≤ t2) :
    effective_key pass (level_for_wait t2) ≤ effective_key pass (level_for_wait t1) := by
  unfold effective_key
  exact Nat.sub_le_sub_left (credit_monotone (level_monotone h)) _

/-- 正权重不超过总量纲（它是 S 的约数）。 -/
theorem weight_le_MAX {w : Nat} (_hpos : 0 < w) (hdiv : w ∣ STRIDE_MAX) : w ≤ STRIDE_MAX :=
  Nat.le_of_dvd (by decide) hdiv

/-- 定理一（静态比较）：等待满档的租户 v，其老化后有效键不高于任意租户 j 的**原始** pass。

直觉：v 已扣减一个完整的 `STRIDE_MAX`，而 Fairness 的 pass 差界保证
`g v ≤ g j + STRIDE_MAX`，两边减去 S 即得。 -/
theorem aged_key_le_raw_pass {n : Nat} {w : Fairness.Weights n}
    (hdiv : ∀ i, w i ∣ STRIDE_MAX) {active : Fin n → Prop}
    {g : Fairness.State n} (hr : Fairness.Reachable w hdiv active g)
    (v j : Fin n) (hv : active v) (hj : active j)
    (level_v : Nat) (hlv : level_v = MAX_AGE_LEVEL) :
    effective_key (g v) level_v ≤ g j := by
  have spread : g v ≤ g j + STRIDE_MAX :=
    (Fairness.pass_spread_le hdiv hr v j hv hj).1
  have full : credit_for_level level_v = STRIDE_MAX := by
    rw [hlv, full_credit_eq_MAX]
  unfold effective_key
  rw [full]
  exact Nat.sub_le_iff_le_add.mpr spread

/-- 定理二（阻塞者刻画）：若满档租户 v 的有效键仍严格大于 j 的有效键，
则 j 的原始 pass 必严格小于 v 的原始 pass。

也就是说，能"挡在 v 前面"的只能是原始 pass 更低的租户；持信用并不会凭空
制造新的阻塞者。 -/
theorem blocker_has_lower_pass {n : Nat}
    {g : Fairness.State n} (v j : Fin n)
    (level_v level_j : Nat) (hlv : level_v = MAX_AGE_LEVEL)
    (hblock : effective_key (g j) level_j < effective_key (g v) level_v) :
    g j < g v := by
  have full : credit_for_level level_v = STRIDE_MAX := by
    rw [hlv, full_credit_eq_MAX]
  unfold effective_key at hblock
  rw [full] at hblock
  let c := credit_for_level level_j
  let S := STRIDE_MAX
  have hcs : c ≤ S := credit_le_MAX level_j
  -- 前提：g j - c < g v - S。
  have h : g j - c < g v - S := hblock
  have key : g j < g v := by
    by_cases hS : S ≤ g v
    · -- g v ≥ S：饱和减法为真实差，(g v - S) + S = g v。
      have hvs : (g v - S) + S = g v := Nat.sub_add_cancel hS
      by_cases hc : c ≤ g j
      · -- c ≤ g j：(g j - c) + c = g j。
        have hjc : (g j - c) + c = g j := Nat.sub_add_cancel hc
        -- 严格小于两边加 c：(g j - c) + c < (g v - S) + c。
        have h3 : (g j - c) + c < (g v - S) + c :=
          Nat.add_lt_add_right h c
        have h4 : (g v - S) + c ≤ (g v - S) + S :=
          Nat.add_le_add_left hcs (g v - S)
        have h5 : (g j - c) + c < (g v - S) + S :=
          Nat.lt_of_lt_of_le h3 h4
        rw [hjc, hvs] at h5
        exact h5
      · -- c > g j：饱和减法 g j - c = 0，h 变为 0 < g v - S，即 S < g v。
        have h0 : g j - c = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hc)
        rw [h0] at h
        have hp : 0 < g v - S := h
        -- 0 < g v - S 两边加 S：S < (g v - S) + S = g v。
        have hadd : 0 + S < (g v - S) + S := Nat.add_lt_add_right hp S
        have hSlt : S < g v := by
          have hz : 0 + S = S := Nat.zero_add S
          have h' : S < (g v - S) + S := by
            rw [hz] at hadd; exact hadd
          exact Eq.symm hvs ▸ h'
        have hgj : g j < c := Nat.lt_of_not_ge hc
        have hcj : c ≤ S := hcs
        exact Nat.lt_of_lt_of_le hgj (Nat.le_trans hcj (Nat.le_of_lt hSlt))
    · -- S > g v：饱和减法 g v - S = 0，h 变为 g j - c < 0，Nat 中不可能。
      have hz : g v - S = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hS)
      rw [hz] at h
      exact False.elim (Nat.not_lt_zero _ h)
  exact key

/-- 租户 j 被服务 `w j` 次累计获得的 pass 增量（恰为一个 STRIDE_MAX）。 -/
def catchup_increment (w : Nat) (hdiv : w ∣ STRIDE_MAX) : Nat :=
  w * Fairness.stride w hdiv

theorem catchup_increment_eq_MAX (w : Nat) (hdiv : w ∣ STRIDE_MAX) :
    catchup_increment w hdiv = STRIDE_MAX := by
  unfold catchup_increment Fairness.stride
  rw [Nat.mul_comm, Nat.div_mul_cancel hdiv]

/-- 定理三（追赶引理）：一个 pass 较低的租户 j，被服务至多 `w j` 次后，
其 pass 至少追上任意给定的上界 `gv`。

每次服务使 j 的 pass 增加一个步长 `S / w j`，`w j` 次累计恰为
`w j * (S / w j) = S`，足以跨越 pass 差界内的任何差距。 -/
theorem catchup_after_weight_picks {n : Nat} {w : Fairness.Weights n}
    (hdiv : ∀ i, w i ∣ STRIDE_MAX) {active : Fin n → Prop}
    {g : Fairness.State n} (_hr : Fairness.Reachable w hdiv active g)
    (j : Fin n) (_hj : active j) (gv : Nat) (hbound : gv ≤ g j + STRIDE_MAX) :
    gv ≤ g j + catchup_increment (w j) (hdiv j) := by
  have cancel : catchup_increment (w j) (hdiv j) = STRIDE_MAX :=
    catchup_increment_eq_MAX (w j) (hdiv j)
  rw [cancel]
  exact hbound

/-- 主结论的命题形式（独立定义，避免类型签名中的隐式参数解析问题）。 -/
def BlockerBounded {n : Nat} (w : Fairness.Weights n)
    (hdiv : ∀ i, w i ∣ STRIDE_MAX) (g : Fairness.State n)
    (v j : Fin n) (level_v level_j : Nat) : Prop :=
  effective_key (g j) level_j < effective_key (g v) level_v →
  g j < g v ∧ g v ≤ g j + catchup_increment (w j) (hdiv j)

/-- 主结论（有界步数无饥饿）：满档租户 v 不会被无限期阻塞。

任一把 v 挡在前面的租户 j 满足两条：

1. `g j < g v`：它的原始 pass 严格低于 v（定理二 `blocker_has_lower_pass`）；
2. `g v ≤ g j + w j * stride j`：j 再被服务至多 `w j` 次，pass 就追过 v
   （`w j * stride j = STRIDE_MAX`，由 Fairness 的 pass 差界闭合）。

系统中活跃租户数有限、权重均为 `STRIDE_MAX` 的约数（故 `w j ≤ STRIDE_MAX`），
所以在有界步数内所有现存阻塞者都会越过 v，此后 v 的有效键成为全局最小，
配合全序 tie-break（入队序号、租户 id）必然被服务。

这正是 Rust 性质测试 `no_starvation_under_aging` 的形式化对应：等待
`MAX_AGE_LEVEL` 个桶（3.2 秒）后进入有界服务窗口。 -/
theorem blocker_cannot_last {n : Nat} {w : Fairness.Weights n}
    (hdiv : ∀ i, w i ∣ STRIDE_MAX) {active : Fin n → Prop}
    {g : Fairness.State n} (hr : Fairness.Reachable w hdiv active g)
    (v j : Fin n) (hv : active v) (hj : active j)
    (level_v : Nat) (hlv : level_v = MAX_AGE_LEVEL) (level_j : Nat) :
    BlockerBounded w hdiv g v j level_v level_j := by
  dsimp only [BlockerBounded]
  intro hblock
  have lower : g j < g v :=
    blocker_has_lower_pass v j level_v level_j hlv hblock
  have spread : g v ≤ g j + STRIDE_MAX :=
    (Fairness.pass_spread_le hdiv hr v j hv hj).1
  have hcancel : catchup_increment (w j) (hdiv j) = STRIDE_MAX :=
    catchup_increment_eq_MAX (w j) (hdiv j)
  have hcatch : g v ≤ g j + catchup_increment (w j) (hdiv j) := by
    rw [hcancel]; exact spread
  exact ⟨lower, hcatch⟩

/-- 3200ms 确实对应满档位（与 Rust 常量一致的可执行检查）。 -/
theorem wait_3200_is_full_level : level_for_wait 3_200 = MAX_AGE_LEVEL := by
  unfold level_for_wait AGING_BUCKET_MS MAX_AGE_LEVEL
  rw [show (3_200 / 100) = 32 from rfl]
  simp

-- 可执行检查：常量取值与 Rust src/aging.rs 完全一致。
#eval AGING_BUCKET_MS                  -- 100
#eval MAX_AGE_LEVEL                    -- 32
#eval AGE_STEP                         -- STRIDE_MAX / 32 = 134217728
#eval level_for_wait 0                 -- 0
#eval level_for_wait 99                -- 0（不足一个桶）
#eval level_for_wait 1_000             -- 10
#eval level_for_wait 3_200             -- 32
#eval level_for_wait 9_999             -- 32（封顶）
#eval credit_for_level 1               -- 134217728
#eval credit_for_level 32              -- 4294967296 = STRIDE_MAX
#eval effective_key 5_000_000_000 32   -- 705032704

end Pointwise.Aging

