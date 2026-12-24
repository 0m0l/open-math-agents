import Mathlib

/-!
LeftToSolve brand-mafia-one-mafioso-one-detective-asymptotics
Source: https://arxiv.org/abs/2611.16496
Credit: @asieke
-/

namespace OMA.S_brand_mafia_one_mafioso_one_detective_asymptotics

open Filter Topology

/-- The recursion `P^0(v,u)`, with integer arguments so that no subtraction is truncated. -/
noncomputable def P0 (v u : ℤ) : ℝ :=
  if v ≤ 1 then 1
  else if u ≤ 1 then 0
  else ((u : ℝ) - 1) / u *
    (((u : ℝ) - 2) / ((v : ℝ) - 1) * P0 (v - 2) (u - 2) +
      ((v : ℝ) + 1 - u) / ((v : ℝ) - 1) * P0 (v - 2) (u - 1))
termination_by v.toNat
decreasing_by all_goals omega

/-- The recursion `P^1(v,u)`, with integer arguments so that no subtraction is truncated. -/
noncomputable def P1 (v u : ℤ) : ℝ :=
  if v ≤ 0 then 1
  else if u ≤ 1 then 0
  else if v ≤ 2 then ((u : ℝ) - 1) / u
  else ((u : ℝ) - 1) / u *
    (max ((u : ℝ) - 3) 0 / v * P1 (v - 2) (u - 3) +
      ((v : ℝ) + 1 - u) / v * (((u : ℝ) - 2) / ((u : ℝ) - 1)) * P1 (v - 2) (u - 2) +
      1 / (v : ℝ) * P0 (v - 1) (u - 1))
termination_by v.toNat
decreasing_by all_goals omega

/-- The Mafia's optimal winning probability `P_n = P^1(n-2,n-1)`. -/
noncomputable def mafiaWin (n : ℕ) : ℝ := P1 ((n : ℤ) - 2) ((n : ℤ) - 1)

/-- `n P_n → 1` through odd `n`, and `n P_n → 3/2` through even `n`. -/
theorem main :
    Tendsto (fun n : ℕ => (n : ℝ) * mafiaWin n) (atTop ⊓ 𝓟 {n : ℕ | Odd n}) (𝓝 1) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * mafiaWin n) (atTop ⊓ 𝓟 {n : ℕ | Even n}) (𝓝 (3 / 2)) := by
  sorry

end OMA.S_brand_mafia_one_mafioso_one_detective_asymptotics
