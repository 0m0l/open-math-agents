import Mathlib.SetTheory.Cardinal.Arithmetic

namespace OMA.S_mo_497319

open Cardinal

/--
Characterization of the cardinal equations `a + a = a` and `2 ^ a = a ^ a` in ZFC
(MathOverflow 497319):
For every cardinal `a : Cardinal.{0}`:
1. `a + a = a ↔ a = 0 ∨ ℵ₀ ≤ a`.
2. `2 ^ a = a ^ a ↔ a = 0 ∨ a = 2 ∨ ℵ₀ ≤ a`.
-/
theorem main :
    ∀ a : Cardinal.{0},
      (a + a = a ↔ a = 0 ∨ ℵ₀ ≤ a) ∧
      ((2 : Cardinal.{0}) ^ a = a ^ a ↔ a = 0 ∨ a = 2 ∨ ℵ₀ ≤ a) := by
  sorry

end OMA.S_mo_497319
