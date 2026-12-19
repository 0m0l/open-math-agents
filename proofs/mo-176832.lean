import OMAStatements.S_mo_176832
open OMA.S_mo_176832 MvPolynomial

-- Apply the invariance to p = X 0, q = X 1: simp turns it into P (a/c) + P 1 = P (a/c), so P 1 = 0.
theorem OMA.solution : type_of% @OMA.S_mo_176832.main := fun ⟨P, hP, h⟩ => by
  simpa [moved, coord, add_div, hP] using h (X 0) (X 1)
