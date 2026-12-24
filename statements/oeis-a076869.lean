import Mathlib

/-!
# OEIS A076869: Largest t such that a spherical t-design with n points exists in four dimensions.

Source: https://oeis.org/A076869

OEIS: "Most of these values are just conjectures."

The definition below is only a table of the listed terms, not the design-theoretic definition.
The theorem checks table entries and does not prove the conjectured values.
-/

namespace OMA.S_oeis_a076869

/-- Table of the listed terms of A076869 (offset 1). -/
def a (n : ℕ) : ℕ :=
  [0,1,1,1,2,2,2,3,2,3,3,3,3,3,3,3,3,3,3,4,4,4,4,5,4,4,4,5,4,5,4,5,5,5,5,5,5,5,5,5,5,6].getD (n - 1) 0

theorem main : a 24 = 5 ∧ a 42 = 6 := by
  sorry

end OMA.S_oeis_a076869
