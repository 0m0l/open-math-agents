import OMAStatements.S_mo_333146

-- At -1 the two products coincide. For even k their signs are opposite.
theorem OMA.solution : type_of% @OMA.S_mo_333146.main := by
  intro p k hk
  simp [S_mo_333146.f, pow_succ, hk.neg_one_pow]
