import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2

open Finset Nat ArithmeticFunction

namespace OMA_Erdos470_H3_R2_H3_R3_H2_R1_H2_R2_H4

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

private lemma sigma_prime_pow_bound {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ e * p := by
  have hp2 : 2 ≤ p := hp.two_le
  induction e with
  | zero => simp; omega
  | succ e ih =>
    have hrec : sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,
          ArithmeticFunction.sigma_one_apply_prime_pow hp,
          Finset.sum_range_succ', pow_zero, Finset.sum_mul]
      simp_rw [pow_succ]
    rw [hrec, pow_succ]
    have h1 := congrArg (fun x => x * p) ih
    have hp1 : p - 1 + 1 = p := by omega
    nlinarith only [h1, hp1]

private lemma coprime_1155_of_gt11 {p : ℕ} (hp : p.Prime) (h11 : 11 < p) :
    Nat.Coprime 1155 p := by
  have hfac : (1155 : ℕ) = 3 * (5 * (7 * 11)) := rfl
  rw [hfac]
  exact ((Nat.coprime_primes (by decide) hp).2 (by omega)).mul_left
    (((Nat.coprime_primes (by decide) hp).2 (by omega)).mul_left
      (((Nat.coprime_primes (by decide) hp).2 (by omega)).mul_left
        ((Nat.coprime_primes (by decide) hp).2 (by omega))))

private lemma ratio_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have hb : 1 ≤ b := by omega
  zify [ha, hb]
  nlinarith

private lemma ge_1531_of_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) (h : 1525 ≤ p) : 1531 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨k, hk⟩
  have hc : p = 1525 ∨ p = 1527 ∨ p = 1529 := by omega
  rcases hc with rfl | rfl | rfl
  · rcases (Nat.dvd_prime hp).mp (⟨305, rfl⟩ : 5 ∣ 1525) with h1 | h1 <;> omega
  · rcases (Nat.dvd_prime hp).mp (⟨509, rfl⟩ : 3 ∣ 1527) with h1 | h1 <;> omega
  · rcases (Nat.dvd_prime hp).mp (⟨139, rfl⟩ : 11 ∣ 1529) with h1 | h1 <;> omega

private lemma ge_1543_of_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) (h : 1533 ≤ p) : 1543 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨k, hk⟩
  have hc : p = 1533 ∨ p = 1535 ∨ p = 1537 ∨ p = 1539 ∨ p = 1541 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · rcases (Nat.dvd_prime hp).mp (⟨511, rfl⟩ : 3 ∣ 1533) with h1 | h1 <;> omega
  · rcases (Nat.dvd_prime hp).mp (⟨307, rfl⟩ : 5 ∣ 1535) with h1 | h1 <;> omega
  · rcases (Nat.dvd_prime hp).mp (⟨53, rfl⟩ : 29 ∣ 1537) with h1 | h1 <;> omega
  · rcases (Nat.dvd_prime hp).mp (⟨513, rfl⟩ : 3 ∣ 1539) with h1 | h1 <;> omega
  · rcases (Nat.dvd_prime hp).mp (⟨67, rfl⟩ : 23 ∣ 1541) with h1 | h1 <;> omega

private lemma close_large_p5 {p5 p6 p7 p8 e5 e6 e7 e8 : ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hodd5 : Odd p5) (hodd6 : Odd p6)
    (h1525 : 1525 ≤ p5) (h56 : p5 + 2 ≤ p6) (h67 : p6 + 2 ≤ p7) (h78 : p7 + 2 ≤ p8)
    (hab : (1155 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8)))).Abundant) :
    False := by
  have hp5_ge : 1531 ≤ p5 := ge_1531_of_prime hp5 hodd5 h1525
  have hp6_ge : 1543 ≤ p6 := ge_1543_of_prime hp6 hodd6 (by omega)
  have hp7_ge : 1545 ≤ p7 := by omega
  have hp8_ge : 1547 ≤ p8 := by omega
  have hsig_gt : 2 * (1155 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8)))) <
      sigma 1 (1155 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8)))) := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hab
  have c5 : Nat.Coprime 1155 (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8))) :=
    ((coprime_1155_of_gt11 hp5 (by omega)).pow_right _).mul_right
      (((coprime_1155_of_gt11 hp6 (by omega)).pow_right _).mul_right
        (((coprime_1155_of_gt11 hp7 (by omega)).pow_right _).mul_right
          ((coprime_1155_of_gt11 hp8 (by omega)).pow_right _)))
  have cp (a b ea eb : ℕ) (ha : a.Prime) (hb : b.Prime) (hlt : a < b) :
      Nat.Coprime (a ^ ea) (b ^ eb) := ((Nat.coprime_primes ha hb).2 (by omega)).pow _ _
  have c56 : Nat.Coprime (p5 ^ e5) (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8)) :=
    (cp p5 p6 e5 e6 hp5 hp6 (by omega)).mul_right ((cp p5 p7 e5 e7 hp5 hp7 (by omega)).mul_right
      (cp p5 p8 e5 e8 hp5 hp8 (by omega)))
  have c67 : Nat.Coprime (p6 ^ e6) (p7 ^ e7 * p8 ^ e8) :=
    (cp p6 p7 e6 e7 hp6 hp7 (by omega)).mul_right (cp p6 p8 e6 e8 hp6 hp8 (by omega))
  have c78 : Nat.Coprime (p7 ^ e7) (p8 ^ e8) := cp p7 p8 e7 e8 hp7 hp8 (by omega)
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c5,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c56,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c67,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c78, sigma_1155] at hsig_gt
  have b5 : sigma 1 (p5 ^ e5) * (p5 - 1) < p5 ^ e5 * p5 := by have := sigma_prime_pow_bound hp5 e5; omega
  have b6 : sigma 1 (p6 ^ e6) * (p6 - 1) < p6 ^ e6 * p6 := by have := sigma_prime_pow_bound hp6 e6; omega
  have b7 : sigma 1 (p7 ^ e7) * (p7 - 1) < p7 ^ e7 * p7 := by have := sigma_prime_pow_bound hp7 e7; omega
  have b8 : sigma 1 (p8 ^ e8) * (p8 - 1) < p8 ^ e8 * p8 := by have := sigma_prime_pow_bound hp8 e8; omega
  have hP := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt b5 b6) (Nat.mul_lt_mul_of_lt_of_lt b7 b8)
  set M := p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8))
  set D := (p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1)
  have hDpos : 0 < D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have h1 : 385 * M * D < 384 * M * (p5 * p6 * p7 * p8) := by
    have hmul : 6 * (385 * M) < 6 * (384 * (sigma 1 (p5 ^ e5) * (sigma 1 (p6 ^ e6) *
        (sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8))))) := by
      calc 6 * (385 * M) = 2 * (1155 * M) := by ring
        _ < 2304 * (sigma 1 (p5 ^ e5) * (sigma 1 (p6 ^ e6) * (sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8)))) := hsig_gt
        _ = _ := by ring
    have hlt1 := Nat.lt_of_mul_lt_mul_left hmul
    have hlt2 := Nat.mul_lt_mul_of_pos_right hlt1 hDpos
    have hlt3 := Nat.mul_lt_mul_of_pos_left hP (by decide : 0 < 384)
    calc 385 * M * D < 384 * (sigma 1 (p5 ^ e5) * (sigma 1 (p6 ^ e6) *
            (sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8)))) * D := hlt2
      _ = 384 * (sigma 1 (p5 ^ e5) * (p5 - 1) * (sigma 1 (p6 ^ e6) * (p6 - 1)) *
            (sigma 1 (p7 ^ e7) * (p7 - 1) * (sigma 1 (p8 ^ e8) * (p8 - 1)))) := by
          dsimp only [D]; ring
      _ < 384 * (p5 ^ e5 * p5 * (p6 ^ e6 * p6) * (p7 ^ e7 * p7 * (p8 ^ e8 * p8))) := hlt3
      _ = 384 * M * (p5 * p6 * p7 * p8) := by dsimp only [M]; ring
  have h2 : 385 * D < 384 * (p5 * p6 * p7 * p8) := by
    have h1' : M * (385 * D) < M * (384 * (p5 * p6 * p7 * p8)) := by
      calc M * (385 * D) = 385 * M * D := by ring
        _ < 384 * M * (p5 * p6 * p7 * p8) := h1
        _ = M * (384 * (p5 * p6 * p7 * p8)) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1'
  have r5 : p5 * 1530 ≤ 1531 * (p5 - 1) := ratio_mono (a := 1531) (by decide) hp5_ge
  have r6 : p6 * 1542 ≤ 1543 * (p6 - 1) := ratio_mono (a := 1543) (by decide) hp6_ge
  have r7 : p7 * 1544 ≤ 1545 * (p7 - 1) := ratio_mono (a := 1545) (by decide) hp7_ge
  have r8 : p8 * 1546 ≤ 1547 * (p8 - 1) := ratio_mono (a := 1547) (by decide) hp8_ge
  have hR := Nat.mul_le_mul (Nat.mul_le_mul r5 r6) (Nat.mul_le_mul r7 r8)
  have hnum : 384 * (1531 * 1543 * 1545 * 1547) ≤ 385 * (1530 * 1542 * 1544 * 1546) := by decide
  have hcontr : (p5 * p6 * p7 * p8) * (385 * (1530 * 1542 * 1544 * 1546)) <
      (p5 * p6 * p7 * p8) * (384 * (1531 * 1543 * 1545 * 1547)) := by
    calc (p5 * p6 * p7 * p8) * (385 * (1530 * 1542 * 1544 * 1546))
        = 385 * (p5 * 1530 * (p6 * 1542) * (p7 * 1544 * (p8 * 1546))) := by ring
      _ ≤ 385 * (1531 * (p5 - 1) * (1543 * (p6 - 1)) * (1545 * (p7 - 1) * (1547 * (p8 - 1)))) :=
          Nat.mul_le_mul_left 385 hR
      _ = (1531 * 1543 * 1545 * 1547) * (385 * D) := by dsimp only [D]; ring
      _ < (1531 * 1543 * 1545 * 1547) * (384 * (p5 * p6 * p7 * p8)) :=
          Nat.mul_lt_mul_of_pos_left h2 (by decide)
      _ = (p5 * p6 * p7 * p8) * (384 * (1531 * 1543 * 1545 * 1547)) := by ring
  exact Nat.not_lt.mpr hnum (Nat.lt_of_mul_lt_mul_left hcontr)

end OMA_Erdos470_H3_R2_H3_R3_H2_R1_H2_R2_H4

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2.H4 := by
  intro xs ys ⟨hfa, hfold, hlen⟩ _ n _ hweird _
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
      rcases hfold with ⟨h1525, _, hp5, hodd5, _, h56, _, hp6, hodd6, _, h67, _, hp7, _, _,
        h78, _, hp8, _, _, _⟩
      have hprod_eq : n = 1155 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8))) := by
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, pow_one, mul_one]
        ring
      rw [hprod_eq] at hweird
      exact OMA_Erdos470_H3_R2_H3_R3_H2_R1_H2_R2_H4.close_large_p5 hp5 hp6 hp7 hp8
        hodd5 hodd6 h1525 h56 h67 h78 hweird.1
    · simp at hlen
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
