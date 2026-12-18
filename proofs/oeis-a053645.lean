import OMAStatements.S_oeis_a053645

open OMA.S_oeis_a053645 in
theorem OMA.solution : type_of% @OMA.S_oeis_a053645.main := by
  refine ⟨by simp [a], ?_⟩
  rintro (_|n) hn
  · omega
  simp only [a,a036987,Nat.add_sub_cancel_right]
  split_ifs with h
  · obtain ⟨k,_,hk⟩ := h
    simp [hk,Nat.log_pow one_lt_two]
  · have := @Nat.lt_two_pow_self (Nat.log 2 (n+1))
    rw [← (Nat.log_eq_log_succ_iff one_lt_two (by omega)).2
      (fun e => h ⟨_,by omega,e.symm⟩)]
    have := Nat.pow_log_le_self 2 (by omega : n≠0)
    omega
