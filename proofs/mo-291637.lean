import OMAStatements.S_mo_291637

/-!
Source: https://mathoverflow.net/questions/291637
Credit: @Kay0k1

Degreewise strictness criterion for tautological restriction: if source dimension exceeds target plus the dimension available for multiples of lambda, a kernel class outside those multiples exists. No moduli dimension computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_291637.main := by
  intro A _ _ _ B _ _ _ C _ _ _ r m h
  by_contra! hn
  have le : LinearMap.ker r ≤ LinearMap.range m := fun x hx => hn x hx
  have a := Submodule.finrank_mono le
  have b := r.finrank_range_le
  have c := m.finrank_range_le
  have e := r.finrank_range_add_finrank_ker
  have f := Submodule.finrank_le (LinearMap.range r)
  omega
