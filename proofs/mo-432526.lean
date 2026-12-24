import OMAStatements.S_mo_432526

/-!
Source: https://mathoverflow.net/questions/432526
Credit: @Kay0k1

Nodal curve normalization model: the index of an operator with matching conditions imposed at nodes equals the original index minus the number of independent jumps. Finite-dimensional reduction with surjective jump map; does not construct an analytic KK cycle.
-/

theorem OMA.solution : type_of% @OMA.S_mo_432526.main := by
  intro E F _ _ _ _ _ _ n D J hj T
  have h := J.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hj, finrank_top] at h
  simp at h
  have a := D.finrank_range_add_finrank_ker
  have b := T.finrank_range_add_finrank_ker
  omega
