import OMAStatements.S_mo_417267

-- (r u)^2 = u^2 gives r u = u or r u = -u; the first makes the trace of u * r u equal to
-- -(finrank * d) < 0, contradicting positivity, and the second gives the formula by simp.
theorem OMA.solution : type_of% @OMA.S_mo_417267.main := by
  refine ⟨fun r => r.commutes, fun K _ _ u d hd hu _ r pos a b => ?_⟩
  obtain h | h := mul_self_eq_mul_self_iff.1 (by rw [← map_mul, hu, map_neg, r.commutes] : r u * r u = u * u)
  · have := pos u (left_ne_zero_of_mul (hu ▸ neg_ne_zero.2 ((map_ne_zero _).2 hd.ne')))
    rw [h, hu, map_neg, Algebra.trace_algebraMap, nsmul_eq_mul, neg_pos] at this
    exact (not_le.2 this (by positivity)).elim
  · simp [h, sub_eq_add_neg]
