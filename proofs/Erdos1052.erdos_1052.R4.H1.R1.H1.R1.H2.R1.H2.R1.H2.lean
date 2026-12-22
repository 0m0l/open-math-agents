import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H2_R1

theorem OMA.aux_main : ∀ k d : ℕ, 0 < k → 0 < d → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ orderOf (2 : ZMod p) = d ∧ 2 ^ d < p ^ k) →
    S.card ≤ k := by
  intro k d hk hd S hS
  have h2d : 1 < 2 ^ d := Nat.one_lt_two_pow (by omega)
  have hdvd : ∀ p ∈ S, p ∣ 2 ^ d - 1 := by
    intro p hp
    obtain ⟨hpp, ho, _⟩ := hS p hp
    have h1 : (2 : ZMod p) ^ d = 1 := by rw [← ho]; exact pow_orderOf_eq_one _
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h2d.le]
    push_cast
    rw [h1, sub_self]
  have hprod : ∏ p ∈ S, p ∣ 2 ^ d - 1 :=
    Finset.prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (hS p hp).1) hdvd
  have hle : ∏ p ∈ S, p ≤ 2 ^ d - 1 := Nat.le_of_dvd (by omega) hprod
  have h1 : (2 ^ d) ^ S.card ≤ ∏ p ∈ S, p ^ k :=
    Finset.pow_card_le_prod S (fun p => p ^ k) (2 ^ d) (fun p hp => (hS p hp).2.2.le)
  rw [Finset.prod_pow] at h1
  have h2 : (∏ p ∈ S, p) ^ k ≤ (2 ^ d - 1) ^ k := Nat.pow_le_pow_left hle k
  have h3 : (2 ^ d - 1) ^ k < (2 ^ d) ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
  by_contra hc
  have h4 : (2 ^ d) ^ k ≤ (2 ^ d) ^ S.card := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H2_R1.H2 := OMA.aux_main
