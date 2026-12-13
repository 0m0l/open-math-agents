import Mathlib

open Filter Topology

namespace OMA.S_mo_426472

private def goldbach : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n

/-- The least radius of a pair of primes symmetric about n.
Goldbach's conjecture makes the defining set nonempty for n ≥ 2. -/
private noncomputable def primalityRadius (n : ℕ) : ℕ :=
  sInf {r : ℕ | r ≤ n ∧ (n - r).Prime ∧ (n + r).Prime}

private noncomputable def exceptionalProportion (ε C : ℝ) (N : ℕ) : ℝ :=
  by
    classical
    exact ((Finset.Icc 2 N).filter fun n : ℕ =>
      C * Real.log (n : ℝ) ^ (2 + ε) < (primalityRadius n : ℝ)).card / (N : ℝ)

/-- MathOverflow 426472. Under the Riemann hypothesis and Goldbach's
conjecture, does the logarithmic radius bound hold on a set of density one? -/
theorem main : RiemannHypothesis → goldbach →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      Tendsto (exceptionalProportion ε C) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_426472
