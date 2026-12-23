import OMAStatements.S_mo_173520

theorem OMA.solution : type_of% @OMA.S_mo_173520.main := by
  intro a b hcop ha hb
  simpa only [AddSubmonoid.mem_closure_pair, Nat.nsmul_eq_mul, eq_comm] using
    (frobeniusNumber_iff.mp (frobeniusNumber_pair hcop ha hb))
