import OMAStatements.S_oeis_a268554

theorem OMA.solution : type_of% @OMA.S_oeis_a268554.main := by
  rintro (_ | m) hn
  · omega
  rw [Nat.add_sub_cancel]
  unfold OMA.S_oeis_a268554.a
  simp only [Nat.mul_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring
