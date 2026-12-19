import Mathlib

open scoped BigOperators

namespace OMA.S_oeis_a328549

/-- Divisor power sum for real exponents. -/
noncomputable def divisorPowerSum (n : ℕ) (k : ℝ) : ℝ :=
  ∑ d ∈ n.divisors, Real.rpow (d : ℝ) k

/-- Superior highly composite, per A002201. -/
def Superior (n : ℕ) : Prop :=
  1 < n ∧ ∃ e : ℝ, 0 < e ∧ ∀ m : ℕ, 1 < m →
    divisorPowerSum m 0 / Real.rpow m e ≤ divisorPowerSum n 0 / Real.rpow n e

/-- Colossally abundant, per A004490. -/
def Colossal (n : ℕ) : Prop :=
  1 < n ∧ ∃ e : ℝ, 0 < e ∧ ∀ m : ℕ, 1 < m →
    divisorPowerSum m 1 / Real.rpow m (1 + e) ≤
      divisorPowerSum n 1 / Real.rpow n (1 + e)

/-- Deeply composite, per A095848. -/
def Deep (n : ℕ) : Prop :=
  0 < n ∧ ∃ K : ℝ, K ≤ 0 ∧
    ∀ k : ℝ, k < K → ∀ m : ℕ, 0 < m → m < n →
      divisorPowerSum m k < divisorPowerSum n k

/-- A miserable average divisor number, per A263572. -/
def Miserable (n : ℕ) : Prop :=
  0 < n ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, 0 < m →
    divisorPowerSum n 1 / (Real.rpow n (1 - δ) * divisorPowerSum n 0) ≤
      divisorPowerSum m 1 / (Real.rpow m (1 - δ) * divisorPowerSum m 0)

/-- The conjecture that A328549 contains no terms beyond the listed ones. -/
theorem main : ∀ n : ℕ,
    (n = 1 ∨ Superior n ∧ Colossal n ∧ Deep n ∧ Miserable n) ↔
      n ∈ ([1, 2, 6, 12, 60, 120, 360, 2520, 5040, 55440, 720720, 1441440] : List ℕ) := by
  sorry

end OMA.S_oeis_a328549
