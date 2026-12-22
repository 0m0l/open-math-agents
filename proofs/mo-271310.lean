import OMAStatements.S_mo_271310
open MvPolynomial

-- Pick n not a variable of p. If i were a variable, renaming by the swap (i n) fixes p, so
-- mem_vars_rename makes n a variable of p. Hence p has no variables, so it is constant.
theorem OMA.solution : type_of% @OMA.S_mo_271310.main := fun k _ p hp =>
  let ⟨n, hn⟩ := Infinite.exists_notMem_finset p.vars
  ⟨_, vars_eq_empty_iff_eq_C.1 (Finset.eq_empty_of_forall_notMem fun i hi => by
    have := mem_vars_rename (Equiv.swap i n) p (by rwa [hp]); aesop)⟩
