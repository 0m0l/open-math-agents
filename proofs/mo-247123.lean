import OMAStatements.S_mo_247123

-- P and Q are found by unification from the rfl proofs (with c = 0); grind kills the empty sum,
-- and simp_all does the geometric series and the nonvanishing.
theorem OMA.solution : type_of% @OMA.S_mo_247123.main := fun α hα =>
  ⟨_, _, fun k => ⟨⟨hα, 0, fun _ _ => rfl⟩, by simpa, 0, fun _ _ => rfl⟩,
    fun k R ⟨_, _, h⟩ => by ext; grind [Finset.sum_eq_zero],
    by simp_all [-abs_mul, ← mul_pow, mul_assoc, hasSum_geometric_of_abs_lt_one]⟩
