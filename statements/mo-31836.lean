import Mathlib

/-!
# Making a character small at a reciprocal

Source: https://mathoverflow.net/questions/31836

For a character of the additive rationals and a positive error tolerance,
the question asks for a much smaller bound on the denominator of a reciprocal
where the character is within that tolerance of one. The source gives a
factorial bound. The bound in `main` is exponential in the inverse tolerance.

Formalization notes:
* `AddChar ℚ Circle` is a homomorphism from the additive group of rationals
  to the multiplicative complex unit circle, with no continuity assumption.
* The value at the reciprocal is viewed in the complex numbers. Its distance
  to one is the complex norm of their difference.
* The denominator is a strictly positive natural number. The error is
  strictly less than the given positive real tolerance.
-/

namespace OMA.S_mo_31836

theorem main : ∀ (χ : AddChar ℚ Circle) (ε : ℝ), 0 < ε →
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((Real.log 4 + 4) * (2 * Real.pi / ε + 1)) ∧
      ‖(χ (n : ℚ)⁻¹ : ℂ) - 1‖ < ε := by
  sorry

end OMA.S_mo_31836
