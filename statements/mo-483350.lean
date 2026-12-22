import Mathlib

/-!
# Twin-prime visits of a biased random walk

The first MathOverflow comment asks about the twin-prime indicator along a
nearest-neighbor walk on the integers with an upward step probability strictly
between 1/2 and 1. Its almost-sure behavior is open. We state the direction
predicted by the infinitude of twin primes: the indicator is one infinitely
often almost surely.

Source: https://mathoverflow.net/questions/483350
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_483350

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Position at time `n` of the walk started at zero. -/
def position {Ω : Type*} (step : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℤ :=
  ∑ j ∈ Finset.range n, step j ω

theorem main :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (step : ℕ → Ω → ℤ) (p : ℝ≥0∞),
      1 / 2 < p → p < 1 →
      (∀ j, Measurable (step j)) → iIndepFun step μ →
      (∀ j, ∀ᵐ ω ∂μ, step j ω = 1 ∨ step j ω = -1) →
      (∀ j, μ {ω | step j ω = 1} = p) →
      ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ n ≥ N,
        Nat.Prime (position step n ω).toNat ∧ Nat.Prime (position step n ω + 2).toNat := by
  sorry

end OMA.S_mo_483350
