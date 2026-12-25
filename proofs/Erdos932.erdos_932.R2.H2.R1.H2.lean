import OMAReductions.R_Erdos932_erdos_932_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos932_erdos_932_R2_H2_R1.H2 := by
  intro a b ha _ hc
  change Nat.count Nat.Prime (b + 1) ≤ Nat.count Nat.Prime a at hc
  have hinf := Nat.infinite_setOfPred_prime
  have hpos : 0 < Nat.count Nat.Prime a := by
    apply lt_of_not_ge
    intro h
    have hle := (Nat.count_le_iff_le_nth hinf).mp h
    rw [Nat.nth_prime_zero_eq_two] at hle
    exact ha.not_ge hle
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  refine ⟨r, Nat.nth_lt_of_lt_count ?_, ?_⟩
  · rw [hr]
    exact Nat.lt_succ_self r
  · exact (Nat.count_le_iff_le_nth hinf).mp (hc.trans_eq hr)
