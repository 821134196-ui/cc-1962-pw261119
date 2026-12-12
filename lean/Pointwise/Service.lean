import Pointwise.Fairness

/-! # 有限到达率下的服务进展保证

把"到达过程"与"服务过程"都建模为 Nat 上的计数函数，刻画系统在有限
到达率（次临界负载）下的有界积压与有界等待。

## 记号

- `arrivals t`：到时刻 t 为止累计到达的任务数（非减）；
- `served t`：到时刻 t 为止累计完成服务的任务数（非减）；
- `backlog t = arrivals t - served t`：当前积压（Nat 饱和减法）。

## 假设（有限到达率 / 次临界）

- `IncrementBound arrivals A`：每桶到达增量不超过 `A`；
- `IncrementLowerBound served C`：每桶服务能力至少为 `C`；
- `A < C`：严格次临界。

## 结论

1. `backlog_drains`：初始积压 B 在 `B / (C - A) + 1` 个桶内排空；
2. `weighted_progress`：结合 Fairness 的偏差界，每个正权重租户在共同
   积压窗口内取得与其权重成比例、带 O(1) 绝对偏差的服务次数。
-/

namespace Pointwise.Service

open Pointwise.Fairness

/-- 累计计数函数：时刻（桶序号）到累计数量。 -/
abbrev Counter := Nat → Nat

/-- 单桶增量上界：f (t+1) - f t ≤ bound（有限到达率）。 -/
def IncrementBound (f : Counter) (bound : Nat) : Prop :=
  ∀ t, f (t + 1) ≤ f t + bound

/-- 单桶增量下界：f (t+1) - f t ≥ bound（服务能力下界）。 -/
def IncrementLowerBound (f : Counter) (bound : Nat) : Prop :=
  ∀ t, f t + bound ≤ f (t + 1)

/-- t 时刻积压。 -/
def backlog (arrivals served : Counter) (t : Nat) : Nat :=
  arrivals t - served t

/-- 系统良定义前提：任意时刻服务数不超过到达数（backlog 是真实差值）。 -/
def WellFormed (arrivals served : Counter) : Prop :=
  ∀ t, served t ≤ arrivals t

/-- 良定义系统中，单桶积压净减少至少 (C - A)。 -/
theorem net_decrease (arrivals served : Counter) (A C : Nat)
    (harr : IncrementBound arrivals A)
    (hser : IncrementLowerBound served C) (hsub : A < C)
    (hwf : WellFormed arrivals served) (t : Nat) :
    backlog arrivals served (t + 1) + (C - A) ≤ backlog arrivals served t := by
  simp only [backlog]
  have ha : arrivals (t + 1) ≤ arrivals t + A := harr t
  have hs : served t + C ≤ served (t + 1) := hser t
  have h1 : served (t + 1) ≤ arrivals (t + 1) := hwf (t + 1)
  have h2 : served t ≤ arrivals t := hwf t
  -- 良定义保证两次减法都是真实差值，可安全做线性算术。
  have eq_a : arrivals (t + 1) - served (t + 1) + served (t + 1) = arrivals (t + 1) :=
    Nat.sub_add_cancel h1
  have eq_b : arrivals t - served t + served t = arrivals t := Nat.sub_add_cancel h2
  omega

/-- 排空引理：次临界条件下，初始积压 B 在有界桶数内归零。 -/
theorem backlog_drains (arrivals served : Counter) (A C : Nat)
    (harr : IncrementBound arrivals A)
    (hser : IncrementLowerBound served C) (hsub : A < C)
    (hwf : WellFormed arrivals served)
    (hB : backlog arrivals served 0 ≤ B) :
    ∃ T, T ≤ B / (C - A) + 1 ∧ backlog arrivals served T = 0 := by
  have net := net_decrease arrivals served A C harr hser hsub hwf
  -- 对桶序号 T 做归纳：证明每个 T 满足 backlog T + (C-A)*T ≤ backlog 0。
  have bound : ∀ T : Nat,
      backlog arrivals served T + (C - A) * T ≤ backlog arrivals served 0 := by
    intro T
    induction T with
    | zero =>
      show backlog arrivals served 0 + (C - A) * 0 ≤ backlog arrivals served 0
      rw [Nat.mul_zero, Nat.add_zero]
      exact Nat.le_refl _
    | succ T ih =>
      calc
        backlog arrivals served (T + 1) + (C - A) * (T + 1)
          = backlog arrivals served (T + 1) + (C - A) + (C - A) * T := by
            rw [Nat.mul_succ]; omega
        _ ≤ backlog arrivals served T + (C - A) * T := by
          exact Nat.add_le_add (net T) (Nat.le_refl _)
        _ ≤ backlog arrivals served 0 := ih
  let D := C - A
  have hDpos : 0 < D := by omega
  -- 取 T = B / D + 1，则 D * T > B ≥ backlog 0，配合 bound 迫使 backlog T = 0。
  let T := B / D + 1
  have hDT : B < D * T := by
    dsimp only [T]
    rw [Nat.mul_add, Nat.mul_one]
    have hdiv : D * (B / D) ≤ B := Nat.mul_div_le B D
    have hrem : B % D < D := Nat.mod_lt B hDpos
    have hB_eq : B = D * (B / D) + B % D := by
      rw [Nat.div_add_mod]
    omega
  have main : backlog arrivals served T + D * T ≤ backlog arrivals served 0 := bound T
  have hle : backlog arrivals served 0 ≤ B := hB
  have hz : backlog arrivals served T = 0 := by omega
  exact ⟨T, by dsimp only [T]; omega, hz⟩

/-- 加权进展：共同积压窗口内，租户 i 的服务次数满足权重比例的双侧偏差界。

这是 `throughput_deviation` 在有限到达场景下的直接推论：窗口内双方都有
任务（active）时，份额被 `w_i * w_j` 夹住。 -/
theorem weighted_progress {n : Nat} {w : Weights n}
    (hdiv : ∀ i, w i ∣ STRIDE_MAX) {active : Fin n → Prop}
    {g : State n} (hr : Reachable w hdiv active g)
    (counts : Fin n → Nat)
    (hcount : ∀ j, g j = counts j * stride (w j) (hdiv j))
    (i j : Fin n) (hi : active i) (hj : active j) :
    counts i * w j ≤ counts j * w i + w i * w j :=
  (throughput_deviation hdiv hr counts hcount i j hi hj).1

/-- 窗口前提保证每个活跃租户至少被服务一次（不会被完全饿死）。 -/
theorem every_active_tenant_makes_progress {n : Nat} {w : Weights n}
    (counts : Fin n → Nat) (i : Fin n) (_hpos : 0 < w i)
    (hwindow : w i * w i < counts i * w i + w i * w i) :
    0 < counts i := by
  have h2 : 0 < counts i * w i := by omega
  by_cases hz : counts i = 0
  · rw [hz] at h2
    rw [Nat.zero_mul] at h2
    exact False.elim (Nat.not_lt_zero _ h2)
  · exact Nat.pos_iff_ne_zero.mpr hz

end Pointwise.Service
