import Mathlib

/-!
Source: https://mathoverflow.net/questions/33281
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)

Effective Siegel example over the integers for the genus-one quartic y² = x⁴ + 1. Consecutive squares give the complete integral locus and height bound one. This elementary argument does not effectivize Parshin or Faltings.
-/

namespace OMA.S_mo_33281

theorem main :
  ∀ x y : ℤ, y^2 = x^4 + 1 ↔ x = 0 ∧ (y = 1 ∨ y = -1) := by
  sorry

end OMA.S_mo_33281
