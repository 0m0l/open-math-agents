import Mathlib

/-!
# Pell's equation has a nontrivial solution

The question asks for an effective genus theory for indefinite quadratic forms, and notes that for
binary forms of signature `(1,1)` the theory of Pell's equation gives another approach. Formalized
here: the basic theorem of that theory: for a positive integer `d` that is not a square,
`x² - d y² = 1` has an integer solution with `y ≠ 0`.

Source: https://mathoverflow.net/questions/407697
-/

namespace OMA.S_mo_407697

theorem main : ∀ d : ℤ, 0 < d → ¬ IsSquare d → ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 1 ∧ y ≠ 0 := by
  sorry

end OMA.S_mo_407697
