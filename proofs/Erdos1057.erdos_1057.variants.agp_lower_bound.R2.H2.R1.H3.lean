import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R2_H2_R1.H3 := by
  intro T L two hT hmod
  let N := ∏ p ∈ T, p
  have pos : 0 < N := Finset.prod_pos fun p hp => (hT p hp).1.pos
  have factors : N.primeFactors = T := Nat.primeFactors_prod fun p hp => (hT p hp).1
  have composite : ¬ N.Prime := by
    intro hn
    rw [← factors, hn.primeFactors, Finset.card_singleton] at two
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have big : 1 < N := (hT p hp).1.one_lt.trans_le
    (Nat.le_of_dvd pos (Finset.dvd_prod_of_mem _ hp))
  have hL : L ∣ N - 1 := (Nat.modEq_iff_dvd' pos).mp hmod.symm
  intro b hb cop
  refine ⟨?_, composite, big⟩
  unfold Nat.ProbablePrime
  apply Finset.prod_primes_dvd _ (fun r hr => (hT r hr).1.prime)
  intro r hr
  have dr : r ∣ N := Finset.dvd_prod_of_mem _ hr
  have hcop : b.Coprime r := cop.symm.of_dvd_right dr
  obtain ⟨k, hk⟩ := (hT r hr).2.trans hL
  change r ∣ b ^ (N - 1) - 1
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hb)).mp
  rw [hk, pow_mul]
  simpa using ((Nat.ModEq.pow_card_sub_one_eq_one (hT r hr).1 hcop).pow k).symm
