import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R2_H3_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R2_H3_R3.H1 := by
  intro c a S hc ha hS heq
  have h2dvd : ∀ p ∈ S, 2 ∣ 1 + p := by
    intro p hp
    obtain ⟨hp_prime, hp_ndvd⟩ := hS p hp
    have hp_ne_two : p ≠ 2 := by
      rintro rfl
      apply hp_ndvd
      have ha1 : 1 ≤ a := by omega
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
    rcases hp_prime.eq_two_or_odd with rfl | hp_odd
    · exact absurd rfl hp_ne_two
    · exact ⟨(1 + p) / 2, by omega⟩
  have hdvd_prod_aux : ∀ T : Finset ℕ, (∀ p ∈ T, 2 ∣ 1 + p) → 2 ^ T.card ∣ ∏ p ∈ T, (1 + p) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x s hxs ih =>
      rw [Finset.card_insert_of_notMem hxs, Finset.prod_insert hxs, pow_succ']
      exact mul_dvd_mul (hT x (Finset.mem_insert_self x s))
        (ih (fun p hp => hT p (Finset.mem_insert_of_mem hp)))
  have hdvd_prod : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p) := hdvd_prod_aux S h2dvd
  have hdvd_rhs : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have h1 : 2 ^ S.card ∣ (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) :=
      dvd_mul_of_dvd_right hdvd_prod _
    rw [heq] at h1
    have hring : (2 * (2 ^ a * c)) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by ring
    rwa [hring] at h1
  have hcop_c : Nat.Coprime 2 c := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    obtain ⟨k, rfl⟩ := hc
    omega
  have hcop_S : Nat.Coprime 2 (∏ p ∈ S, p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨hp_prime, hp_ndvd⟩ := hS p hp
    have hp_ne_two : p ≠ 2 := by
      rintro rfl
      apply hp_ndvd
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
    exact (Nat.coprime_primes Nat.prime_two hp_prime).mpr hp_ne_two.symm
  have hcop : Nat.Coprime (2 ^ S.card) (c * ∏ p ∈ S, p) :=
    (hcop_c.mul_right hcop_S).pow_left S.card
  have hdvd_pow : 2 ^ S.card ∣ 2 ^ (a + 1) := hcop.dvd_of_dvd_mul_right hdvd_rhs
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp hdvd_pow
