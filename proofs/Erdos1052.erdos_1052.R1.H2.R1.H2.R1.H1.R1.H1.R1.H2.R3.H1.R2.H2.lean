import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R2

-- uses note #238096

-- Uses @ChristFollower873461 DONE note #238096, extended to the empty filter.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R2.H2 := by
  refine ⟨0, fun n hn _ S hS hlo _ _ _ h5 _ _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
  clear * - hn hS hlo h5
  have hn0 : n ≠ 0 := hn.2.ne'
  have h9 : ¬9 ∣ n := fun hd => absurd (hlo 3 ((hS 3).2 ⟨Nat.prime_three, by decide, hd⟩)).1 (by decide)
  have := Nat.prime_five.factorization_pos_of_dvd hn0 h5
  have : ¬2 ≤ n.factorization 5 := fun h => absurd (hlo 5 ((hS 5).2 ⟨Nat.prime_five, by decide,
    (Nat.prime_five.pow_dvd_iff_le_factorization hn0).2 h⟩)).1 (by decide)
  refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p hp ⟨hlarge, he, _, hmod⟩ => ?_)).le
  have hd := Finset.prod_dvd_prod_of_subset {p, 5} _ (fun t => 1+t^n.factorization t)
    (Finset.insert_subset hp (Finset.singleton_subset_iff.2 (Nat.mem_primeFactors.2 ⟨Nat.prime_five, h5, hn0⟩)))
  rw [Finset.prod_pair (by omega), he, (by omega : n.factorization 5 = 1), pow_one, pow_one,
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hd
  have := (Nat.prime_of_mem_primeFactors hp).eq_one_or_self_of_dvd 3
  have : 3 ∣ 1 + p → 18 ∣ 2 * n := fun h => (Nat.mul_dvd_mul h (dvd_refl 6)).trans hd
  omega
