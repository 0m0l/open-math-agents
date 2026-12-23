import OMAReductions.R_oeis_a082615_R1

theorem OMA.solution : OMA.R_oeis_a082615_R1.H1 := by
  intro x _ _ _ hx i
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hlt, _, hprime⟩ := OMA.A082615.next_spec ih
    exact OMA.A082615.hasNext_of_factor (lt_of_le_of_lt (Nat.zero_le _) hlt)
      ⟨_, hprime, Nat.gcd_dvd_right _ _⟩
