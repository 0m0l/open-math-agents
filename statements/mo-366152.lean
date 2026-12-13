import Mathlib

/-!
# The class group of a number field is finite

The question relates solubility of `x² - dy² = -1` to the `2^k`-torsion of the class group and the
narrow class group of `ℚ(√d)`, using the finiteness of the class group. Formalized here: that
finiteness, for the ring of integers of any number field.

Source: https://mathoverflow.net/questions/366152
-/

namespace OMA.S_mo_366152

theorem main : ∀ (K : Type) [Field K] [NumberField K], Finite (ClassGroup (NumberField.RingOfIntegers K)) := by
  sorry

end OMA.S_mo_366152
