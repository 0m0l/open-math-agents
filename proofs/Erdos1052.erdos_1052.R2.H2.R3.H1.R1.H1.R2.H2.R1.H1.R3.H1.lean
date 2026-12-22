import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R1_H1_R3.H1 := by
  intro c a S hc ha hS heq
  have h2 (p) (hp : p ∈ S) : Odd p :=
    (hS p hp).1.odd_of_ne_two fun h => (hS p hp).2 (h ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c)
  have h := (Finset.prod_dvd_prod_of_dvd (fun _ => 2) _ fun p hp => even_iff_two_dvd.1 (odd_one.add_odd (h2 p hp))).mul_left
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p))
  rw [heq, Finset.prod_const, show 2 * (2 ^ a * c) * _ = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) by ring] at h
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 ((Nat.Coprime.pow_left _ (hc.coprime_two_left.mul_right
    (Nat.coprime_prod_right_iff.2 fun p hp => (h2 p hp).coprime_two_left))).dvd_of_dvd_mul_right h)
