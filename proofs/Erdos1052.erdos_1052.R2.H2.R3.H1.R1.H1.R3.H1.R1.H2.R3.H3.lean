import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R1_H2_R3.H3 := by
  intro c a S hc ha hS heq
  have hSo : ∀ p ∈ S, p % 2 = 1 := fun p hp => by
    obtain ⟨hp1, hp2⟩ := hS p hp
    refine hp1.eq_two_or_odd.resolve_left fun h => hp2 ?_
    rw [h]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c
  have hQ : ¬ 2 ∣ ∏ p ∈ S, p := fun h => by
    obtain ⟨p, hp, h⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
    have := hSo p hp
    omega
  have hnd : ¬ 2 ∣ c * ∏ p ∈ S, p := fun h => by
    rcases Nat.prime_two.dvd_mul.mp h with h | h
    · obtain ⟨k, rfl⟩ := hc; omega
    · exact hQ h
  have h1 : 2 ^ ∑ p ∈ S, (1 + if p % 4 = 3 then 1 else 0) ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp => by
      have := hSo p hp
      split_ifs <;> norm_num <;> omega
  have h2 := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp
    ((Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.2 hnd)).dvd_of_dvd_mul_right
      (by rw [show 2 ^ (a + 1) * (c * ∏ p ∈ S, p) = 2 * (2 ^ a * c) * ∏ p ∈ S, p by ring, ← heq]
          exact h1.mul_left _))
  simp [Finset.sum_add_distrib] at h2
  omega
