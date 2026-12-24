import Mathlib

/-!
Source: https://mathoverflow.net/questions/508973
Credit: @Kay0k1

SNC valuation model for a blowup of a two-component stratum where the moduli part descends. The exceptional coefficient is a+b-1. Its inequality is redundant for every section, and the unit test detects exactly the non-klt threshold. Not general resolution independence.
-/

namespace OMA.S_mo_508973

theorem main :
  ∀ (a b : ℝ) (u v w : ℤ), u+v ≤ w →
    ((u ≥ ⌊a⌋ ∧ v ≥ ⌊b⌋ ∧ w ≥ ⌊a+b-1⌋) ↔ u ≥ ⌊a⌋ ∧ v ≥ ⌊b⌋) ∧
    ((0 ≥ ⌊a⌋ ∧ 0 ≥ ⌊b⌋) ↔ a < 1 ∧ b < 1) := by
  sorry

end OMA.S_mo_508973
