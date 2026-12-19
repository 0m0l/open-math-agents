import OMAStatements.S_mo_219262

theorem OMA.solution : type_of% @OMA.S_mo_219262.main := by
  intro N d ζ hN hd
  have h1 : (ζ^d)^N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hN, one_pow]
  simp_rw [pow_mul]
  rw [geom_sum_eq hd, h1, sub_self, zero_div]
