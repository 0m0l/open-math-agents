import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2_H2_R3.H2 := by
  intro P e
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P h ih =>
    rw [Finset.filter_insert, Finset.prod_insert h, Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.2 fun _ _ => by positivity), Finsupp.add_apply]
    split_ifs with k
    · have : 3 ∣ 1 + a ^ e a := (by omega : 3 ∣ a + 1).trans (by rw [add_comm 1]; simpa using Odd.nat_add_dvd_pow_add_pow a 1 k.2)
      have := (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).1 this
      rw [Finset.card_insert_of_notMem (by simp [h])]
      omega
    · omega
