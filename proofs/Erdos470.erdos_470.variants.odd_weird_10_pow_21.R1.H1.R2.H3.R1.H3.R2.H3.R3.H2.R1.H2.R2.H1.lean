import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2

open Finset Nat ArithmeticFunction

namespace OMA_Erdos470_H3_R2_H3_R3_H2_R1_H2_R2_H1

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero] at h
  omega

private lemma sigma_1155 : sigma 1 1155 = 2304 := by
  have hfac : (1155 : ℕ) = 3 * (5 * (7 * 11)) := rfl
  rw [hfac]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [sigma_one_prime (by decide), sigma_one_prime (by decide),
      sigma_one_prime (by decide), sigma_one_prime (by decide)]; rfl

private lemma coprime_1155_of_gt11 {p : ℕ} (hp : p.Prime) (h11 : 11 < p) :
    Nat.Coprime 1155 p := by
  have hfac : (1155 : ℕ) = 3 * (5 * (7 * 11)) := rfl
  rw [hfac]
  exact ((Nat.coprime_primes (by decide) hp).2 (by omega)).mul_left
    (((Nat.coprime_primes (by decide) hp).2 (by omega)).mul_left
      (((Nat.coprime_primes (by decide) hp).2 (by omega)).mul_left
        ((Nat.coprime_primes (by decide) hp).2 (by omega))))

private lemma deficient_sigma_lt {d : ℕ} (hdef : d.Deficient) : sigma 1 d < 2 * d := by
  have hsum : ∑ x ∈ d.properDivisors, x < d := hdef
  have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
  rw [ArithmeticFunction.sigma_one_apply]
  omega

private lemma close_small_p5 {p5 p6 p7 p8 e5 e6 e7 e8 : ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (h13 : 13 ≤ p5) (h389 : p5 < 389) (hodd : Odd p5)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hprim : ∀ d ∈ (1155 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8)))).properDivisors, d.Deficient) :
    False := by
  have hp5_le : p5 ≤ 383 := by
    by_contra hgt
    rcases hodd with ⟨k, hk⟩
    have hcases : p5 = 385 ∨ p5 = 387 := by omega
    rcases hcases with rfl | rfl
    · rcases (Nat.dvd_prime hp5).mp (⟨77, rfl⟩ : 5 ∣ 385) with h | h <;> omega
    · rcases (Nat.dvd_prime hp5).mp (⟨129, rfl⟩ : 3 ∣ 387) with h | h <;> omega
  rcases dvd_pow_self p5 (by omega : e5 ≠ 0) with ⟨c5, hc5⟩
  have hdvd : 1155 * p5 ∣ 1155 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8))) := by
    rw [hc5]
    exact ⟨c5 * (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8)), by ring⟩
  have hlt : 1155 * p5 < 1155 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8))) := by
    have hle1 : 1155 * p5 ≤ 1155 * p5 ^ e5 := Nat.mul_le_mul_left 1155 (Nat.le_self_pow (by omega) p5)
    have hgt1 : 1 < p6 ^ e6 * (p7 ^ e7 * p8 ^ e8) := by
      have a6 : 1 < p6 ^ e6 := one_lt_pow₀ hp6.one_lt (by omega)
      have a78 : 1 ≤ p7 ^ e7 * p8 ^ e8 := Nat.mul_pos (Nat.one_le_pow _ _ hp7.pos) (Nat.one_le_pow _ _ hp8.pos)
      exact lt_of_lt_of_le a6 (Nat.le_mul_of_pos_right _ a78)
    calc 1155 * p5 ≤ 1155 * p5 ^ e5 := hle1
      _ < 1155 * p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8)) :=
          lt_mul_of_one_lt_right (Nat.mul_pos (by decide) (pow_pos hp5.pos _)) hgt1
      _ = 1155 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8))) := by ring
  have hsig := deficient_sigma_lt (hprim (1155 * p5) (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (coprime_1155_of_gt11 hp5 (by omega)),
      sigma_1155, sigma_one_prime hp5] at hsig
  omega

end OMA_Erdos470_H3_R2_H3_R3_H2_R1_H2_R2_H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2.H1 := by
  intro xs ys hup ⟨hfa, hfold, hlen⟩ _ n _ _ hprim
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩
  · cases hfa
  · cases hfa with | cons _ hfa => cases hfa
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
  · rcases hfa with _ | ⟨h0, hfa⟩
    rcases hfa with _ | ⟨h1, hfa⟩
    rcases hfa with _ | ⟨h2, hfa⟩
    rcases hfa with _ | ⟨h3, _⟩
    rcases x0 with ⟨a0, b0⟩; rcases x1 with ⟨a1, b1⟩; rcases x2 with ⟨a2, b2⟩; rcases x3 with ⟨a3, b3⟩
    have ha0 : a0 = 3 := h0.2.1.symm; have hb0 : b0 = 1 := (h0.2.2.2 rfl).symm
    have ha1 : a1 = 5 := h1.2.1.symm; have hb1 : b1 = 1 := (h1.2.2.2 rfl).symm
    have ha2 : a2 = 7 := h2.2.1.symm; have hb2 : b2 = 1 := (h2.2.2.2 rfl).symm
    have ha3 : a3 = 11 := h3.2.1.symm; have hb3 : b3 = 1 := (h3.2.2.2 rfl).symm
    subst ha0; subst hb0; subst ha1; subst hb1; subst ha2; subst hb2; subst ha3; subst hb3
    rcases ys with _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | ⟨y8, _ | _⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · rcases y5 with ⟨p5, e5⟩; rcases y6 with ⟨p6, e6⟩; rcases y7 with ⟨p7, e7⟩; rcases y8 with ⟨p8, e8⟩
      simp only [List.foldr_cons, List.foldr_nil] at hfold
      rcases hfold with ⟨h13, _, hp5, hodd5, he5, _, _, hp6, _, he6, _, _, hp7, _, he7,
        _, _, hp8, _, he8, _⟩
      have hp5_lt : p5 < 389 := by
        rcases hup with h0 | hup
        · omega
        · exact hup (p5, e5) (by simp)
      have hprod_eq : n = 1155 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8))) := by
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, pow_one, mul_one]
        ring
      rw [hprod_eq] at hprim
      exact OMA_Erdos470_H3_R2_H3_R3_H2_R1_H2_R2_H1.close_small_p5 hp5 hp6 hp7 hp8
        h13 hp5_lt hodd5 he5 he6 he7 he8 hprim
    · simp at hlen
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
