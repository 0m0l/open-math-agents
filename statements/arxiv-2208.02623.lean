import Mathlib

/-!
# The Legendre Approximation and Arithmetic Bias

Source: https://arxiv.org/html/2208.02623#S2.Thmtheorem1
Credit: @shingokmg

Ghaith Hiary and Megan Paasche, Proposition 2.1. The mathematical criterion
discussed in the abstract is the vanishing of the prime-averaged error in
equation (7). The subtraction of 1 accounts for Legendre counting 1 as prime.
-/

namespace OMA.S_arxiv_2208_02623

open scoped BigOperators

def samplePrimes : Finset ℕ :=
  (Finset.Icc 3 (10 ^ 6)).filter Nat.Prime

noncomputable def meanError (B : ℝ) : ℝ :=
  (∑ p ∈ samplePrimes, ((p : ℝ) / (Real.log p - B) - Nat.primeCounting p - 1)) /
    (samplePrimes.card : ℝ)

/-- The unique zero below `log 3` is in the interval from Proposition 2.1. -/
theorem main :
    ∃ B₀ : ℝ,
      B₀ < Real.log 3 ∧ meanError B₀ = 0 ∧
      B₀ ∈ Set.Icc (1.0825 : ℝ) 1.0850 ∧
      ∀ B : ℝ, B < Real.log 3 → meanError B = 0 → B = B₀ := by
  sorry

end OMA.S_arxiv_2208_02623
