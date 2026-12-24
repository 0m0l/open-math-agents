import Mathlib

namespace OMA.S_mo_290311

noncomputable def kloosterman (p : ℕ) [NeZero p] (a b : ZMod p) : ℂ :=
  ∑ r : ZMod p,
    if r = 0 then 0
    else Complex.exp (2 * Real.pi * Complex.I * ((a * r + b * r⁻¹).val : ℂ) / (p : ℂ))

theorem main :
    ∀ (P Q : Polynomial ℤ), Q ≠ 0 →
      ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime] (b : ZMod p), b ≠ 0 →
        ‖∑ t : ZMod p,
          if Polynomial.aeval t Q = 0 then (0 : ℂ)
          else kloosterman p (Polynomial.aeval t P * (Polynomial.aeval t Q)⁻¹) b‖ ≤ C * (p : ℝ) := by
  sorry

end OMA.S_mo_290311
