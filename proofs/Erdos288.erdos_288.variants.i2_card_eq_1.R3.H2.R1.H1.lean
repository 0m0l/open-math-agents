import OMAReductions.R_Erdos288_erdos_288_variants_i2_card_eq_1_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R3_H2_R1.H1 := by
  intro b
  let I := Finset.Icc 1 (b : ℕ)
  let L := I.lcm id
  let S := (Finset.Ioc ((b : ℕ) / 2) (b : ℕ)).filter Nat.Prime
  let P := ∏ p ∈ S, p
  change Nat.ModEq P (∑ j ∈ I, L / j) ((L / P) * ∑ p ∈ S, P / p)
  have prime : ∀ p ∈ S, Nat.Prime p := fun _ hp => (Finset.mem_filter.mp hp).2
  have sub : S ⊆ I := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(prime p hp).pos,
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩
  have divides : ∀ j ∈ I, j ∣ L := fun j hj => Finset.dvd_lcm hj
  have hP : P ∣ L :=
    Finset.prod_primes_dvd L (fun p hp => (prime p hp).prime) (fun p hp => divides p (sub hp))
  have rest : P ∣ ∑ j ∈ I \ S, L / j := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨hi, hs⟩ := Finset.mem_sdiff.mp hj
    apply Finset.prod_primes_dvd _ (fun p hp => (prime p hp).prime)
    intro p hp
    have hd : p ∣ j * (L / j) := by
      rw [Nat.mul_div_cancel' (divides j hi)]
      exact divides p (sub hp)
    refine ((prime p hp).dvd_mul.mp hd).resolve_left ?_
    rintro ⟨k, hk⟩
    have hjb := Finset.mem_Icc.mp hi
    have hpb := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hk1 : k = 1 := by
      by_contra h
      have hk2 : 2 ≤ k := by
        have : k ≠ 0 := by rintro rfl; simp at hk; omega
        omega
      have := Nat.mul_le_mul_left p hk2
      omega
    rw [hk1, mul_one] at hk
    exact hs (hk.symm ▸ hp)
  have parts : (L / P) * (∑ p ∈ S, P / p) = ∑ p ∈ S, L / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hd : p ∣ P := Finset.dvd_prod_of_mem (fun q => q) hp
    rw [← Nat.mul_div_assoc _ hd, Nat.div_mul_cancel hP]
  rw [parts, ← Finset.sum_sdiff sub]
  exact (Nat.modEq_zero_iff_dvd.mpr rest).add (Nat.ModEq.refl _) |>.trans
    (by rw [zero_add])
