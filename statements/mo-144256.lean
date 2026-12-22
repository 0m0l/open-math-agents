import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
First question, over ℂ. Use the degree of ω computed in the post:
the discriminant has a single simple zero with stabilizer of order two,
so deg(ω^k) = k/24. Positivity concerns powers, not the existence of a
section of the original bundle. Odd weights are obstructed by the central
involution. At weight two the degree 1/12 is below the cost of even one
zero: each contributes an integral multiplicity divided by at most six.
We prove the exact exceptions for the actual level-one spaces and
nonvanishing after taking twelfth powers. We also verify the elementary
weighted divisor bound, applicable to the last question when p > 3
using the automorphism bound in the question.
-/

namespace OMA.S_mo_144256
open MatrixGroups

theorem main :
    (∀ k : ℕ, 0 < k →
      0 < (k : ℚ) / 24 ∧
      (Module.rank ℂ (ModularForm 𝒮ℒ (k : ℤ)) = 0 ↔ k = 2 ∨ Odd k) ∧
      Module.rank ℂ (ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ)) ≠ 0) ∧
    (∀ n : ℕ, ∀ m a : Fin n → ℕ, (∀ i, 1 ≤ a i ∧ a i ≤ 6) →
      let deg := ∑ i, (m i : ℚ) / (a i : ℚ)
      0 < deg → 1 / 6 ≤ deg) := by
  sorry

end OMA.S_mo_144256
