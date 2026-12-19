import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2

open Finset Nat ArithmeticFunction

namespace OMA_Erdos470_H4_R2_H3_R2_H1

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero] at h
  omega

private lemma sigma_one_prime_sq {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) hp
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one] at h
  omega

private lemma deficient_sigma_lt {d : ℕ} (hdef : d.Deficient) : sigma 1 d < 2 * d := by
  have hsum : ∑ x ∈ d.properDivisors, x < d := hdef
  have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
  rw [ArithmeticFunction.sigma_one_apply]
  omega

private lemma am_gm_3 (a b c : ℕ) : 27 * a * b * c ≤ (a + b + c) ^ 3 := by
  zify
  have h1 : 0 ≤ ((a : ℤ) + b + c) * (((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2) :=
    mul_nonneg (by positivity) (by positivity)
  have h2 : 0 ≤ (a : ℤ) * ((b : ℤ) - c) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have h3 : 0 ≤ (b : ℤ) * ((c : ℤ) - a) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have h4 : 0 ≤ (c : ℤ) * ((a : ℤ) - b) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  nlinarith

private lemma sigma_1155 : sigma 1 1155 = 2304 := by
  have hfac : (1155 : ℕ) = 3 * (5 * (7 * 11)) := rfl
  rw [hfac]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [sigma_one_prime (by decide), sigma_one_prime (by decide),
      sigma_one_prime (by decide), sigma_one_prime (by decide)]; rfl

private lemma sigma_5775 : sigma 1 5775 = 11904 := by
  have hfac : (5775 : ℕ) = 3 * (5 ^ 2 * (7 * 11)) := rfl
  rw [hfac]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [sigma_one_prime (by decide), sigma_one_prime_sq (by decide),
      sigma_one_prime (by decide), sigma_one_prime (by decide)]; rfl

private lemma sigma_8085 : sigma 1 8085 = 16416 := by
  have hfac : (8085 : ℕ) = 3 * (5 * (7 ^ 2 * 11)) := rfl
  rw [hfac]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [sigma_one_prime (by decide), sigma_one_prime (by decide),
      sigma_one_prime_sq (by decide), sigma_one_prime (by decide)]; rfl

private lemma sigma_12705 : sigma 1 12705 = 25536 := by
  have hfac : (12705 : ℕ) = 3 * (5 * (7 * 11 ^ 2)) := rfl
  rw [hfac]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [sigma_one_prime (by decide), sigma_one_prime (by decide),
      sigma_one_prime (by decide), sigma_one_prime_sq (by decide)]; rfl

private lemma coprime_1155_of_gt11 {p : ℕ} (hp : p.Prime) (h11 : 11 < p) :
    Nat.Coprime 1155 p := by
  have hfac : (1155 : ℕ) = 3 * (5 * (7 * 11)) := rfl
  rw [hfac]
  have c3 : Nat.Coprime 3 p := (Nat.coprime_primes (by decide) hp).2 (by omega)
  have c5 : Nat.Coprime 5 p := (Nat.coprime_primes (by decide) hp).2 (by omega)
  have c7 : Nat.Coprime 7 p := (Nat.coprime_primes (by decide) hp).2 (by omega)
  have c11 : Nat.Coprime 11 p := (Nat.coprime_primes (by decide) hp).2 (by omega)
  exact c3.mul_left (c5.mul_left (c7.mul_left c11))

private lemma p5_ge_385 {p5 : ℕ} (hp5 : p5.Prime) (h11 : 11 < p5)
    (hdef : (1155 * p5).Deficient) : 385 ≤ p5 := by
  have hlt := deficient_sigma_lt hdef
  have hcop := coprime_1155_of_gt11 hp5 h11
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_1155, sigma_one_prime hp5] at hlt
  omega

private lemma p5_ge_441 {p5 p6 p7 p8 p9 : ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (h11 : 11 < p5) (h56 : p5 < p6) (h67 : p6 < p7) (h78 : p7 < p8) (h89 : p8 < p9)
    (h385 : 385 ≤ p5)
    (hdef : (1155 * p5 * p6 * p7 * p8).Deficient)
    (hprod_lt : 1155 * p5 * p6 * p7 * p8 * p9 < 10 ^ 21) :
    441 ≤ p5 := by
  by_contra hlt441
  have h440 : p5 ≤ 440 := by omega
  have hsig_lt := deficient_sigma_lt hdef
  have c5 : Nat.Coprime 1155 p5 := coprime_1155_of_gt11 hp5 h11
  have c6 : Nat.Coprime (1155 * p5) p6 :=
    (coprime_1155_of_gt11 hp6 (by omega)).mul_left ((Nat.coprime_primes hp5 hp6).2 (by omega))
  have c7 : Nat.Coprime (1155 * p5 * p6) p7 :=
    ((coprime_1155_of_gt11 hp7 (by omega)).mul_left ((Nat.coprime_primes hp5 hp7).2 (by omega))).mul_left
      ((Nat.coprime_primes hp6 hp7).2 (by omega))
  have c8 : Nat.Coprime (1155 * p5 * p6 * p7) p8 :=
    (((coprime_1155_of_gt11 hp8 (by omega)).mul_left ((Nat.coprime_primes hp5 hp8).2 (by omega))).mul_left
      ((Nat.coprime_primes hp6 hp8).2 (by omega))).mul_left ((Nat.coprime_primes hp7 hp8).2 (by omega))
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c8,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c7,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c6,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c5,
      sigma_1155, sigma_one_prime hp5, sigma_one_prime hp6,
      sigma_one_prime hp7, sigma_one_prime hp8] at hsig_lt
  set X := p6 * p7 * p8
  set S := p6 * p7 + p6 * p8 + p7 * p8
  have hXpos : 0 < X := by
    have := hp6.pos; have := hp7.pos; have := hp8.pos; positivity
  have hexp : X + S ≤ (p6 + 1) * (p7 + 1) * (p8 + 1) := by
    dsimp only [X, S]; linarith [Nat.zero_le (p6 + p7 + p8 + 1)]
  have h1 : 384 * (p5 + 1) * S < (p5 - 384) * X := by
    have hmul : 384 * (p5 + 1) * (X + S) < 385 * p5 * X := by
      have ha : 384 * (p5 + 1) * (X + S) ≤ 384 * (p5 + 1) * ((p6 + 1) * (p7 + 1) * (p8 + 1)) :=
        Nat.mul_le_mul_left _ hexp
      have hb : 6 * (384 * (p5 + 1) * ((p6 + 1) * (p7 + 1) * (p8 + 1))) < 6 * (385 * p5 * X) := by
        dsimp only [X]; linarith
      have hc : 384 * (p5 + 1) * ((p6 + 1) * (p7 + 1) * (p8 + 1)) < 385 * p5 * X :=
        Nat.lt_of_mul_lt_mul_left hb
      exact lt_of_le_of_lt ha hc
    zify [show 384 ≤ p5 by omega] at hmul ⊢
    nlinarith
  have h2 : 148224 * S < 56 * X := by
    have ha : 148224 * S ≤ 384 * (p5 + 1) * S := Nat.mul_le_mul_right S (by omega)
    have hb : (p5 - 384) * X ≤ 56 * X := Nat.mul_le_mul_right X (by omega)
    exact lt_of_le_of_lt ha (lt_of_lt_of_le h1 hb)
  have ham : 27 * X ^ 2 ≤ S ^ 3 := by
    have h := am_gm_3 (p6 * p7) (p6 * p8) (p7 * p8)
    have heq : 27 * (p6 * p7) * (p6 * p8) * (p7 * p8) = 27 * X ^ 2 := by dsimp only [X]; ring
    rw [← heq]; exact h
  have h3 : 27 * 148224 ^ 3 < 56 ^ 3 * X := by
    have hpow : (148224 * S) ^ 3 < (56 * X) ^ 3 := Nat.pow_lt_pow_left h2 (by omega)
    have hcomb : 27 * 148224 ^ 3 * X ^ 2 < (56 ^ 3 * X) * X ^ 2 := by
      calc 27 * 148224 ^ 3 * X ^ 2 = 148224 ^ 3 * (27 * X ^ 2) := by ring
        _ ≤ 148224 ^ 3 * S ^ 3 := Nat.mul_le_mul_left _ ham
        _ = (148224 * S) ^ 3 := by ring
        _ < (56 * X) ^ 3 := hpow
        _ = (56 ^ 3 * X) * X ^ 2 := by ring
    exact Nat.lt_of_mul_lt_mul_right hcomb
  have hXlt : X < p9 ^ 3 := by
    calc X = p6 * p7 * p8 := rfl
      _ < p9 * p9 * p9 := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)) (by omega)
      _ = p9 ^ 3 := by ring
  have hX4 : X ^ 4 < (X * p9) ^ 3 := by
    calc X ^ 4 = X ^ 3 * X := by ring
      _ < X ^ 3 * p9 ^ 3 := Nat.mul_lt_mul_of_pos_left hXlt (Nat.pow_pos hXpos)
      _ = (X * p9) ^ 3 := by ring
  have hMlt : 1155 * 385 * (X * p9) < 10 ^ 21 := by
    have hle : 1155 * 385 * (X * p9) ≤ 1155 * p5 * p6 * p7 * p8 * p9 := by
      have h5 : 1155 * 385 ≤ 1155 * p5 := Nat.mul_le_mul_left 1155 h385
      have hm := Nat.mul_le_mul_right (X * p9) h5
      have heq : 1155 * p5 * (X * p9) = 1155 * p5 * p6 * p7 * p8 * p9 := by dsimp only [X]; ring
      rwa [heq] at hm
    exact lt_of_le_of_lt hle hprod_lt
  have hfin : (1155 * 385) ^ 3 * (27 * 148224 ^ 3) ^ 4 < 56 ^ 12 * (10 ^ 21) ^ 3 := by
    have h3_4 : (27 * 148224 ^ 3) ^ 4 < (56 ^ 3 * X) ^ 4 := Nat.pow_lt_pow_left h3 (by omega)
    have hM3 : (1155 * 385 * (X * p9)) ^ 3 < (10 ^ 21) ^ 3 := Nat.pow_lt_pow_left hMlt (by omega)
    have hp1 : 0 < (1155 * 385) ^ 3 := by decide
    have hp2 : 0 < 56 ^ 12 := by decide
    calc (1155 * 385) ^ 3 * (27 * 148224 ^ 3) ^ 4
        < (1155 * 385) ^ 3 * (56 ^ 3 * X) ^ 4 := Nat.mul_lt_mul_of_pos_left h3_4 hp1
      _ = (1155 * 385) ^ 3 * (56 ^ 12 * X ^ 4) := by rw [mul_pow (56 ^ 3) X, ← pow_mul]
      _ < (1155 * 385) ^ 3 * (56 ^ 12 * (X * p9) ^ 3) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hX4 hp2) hp1
      _ = 56 ^ 12 * (1155 * 385 * (X * p9)) ^ 3 := by rw [mul_pow]; ring
      _ < 56 ^ 12 * (10 ^ 21) ^ 3 := Nat.mul_lt_mul_of_pos_left hM3 hp2
  have hge : 56 ^ 12 * (10 ^ 21) ^ 3 ≤ (1155 * 385) ^ 3 * (27 * 148224 ^ 3) ^ 4 := by decide
  exact Nat.not_lt.mpr hge hfin

private lemma contra_of_abundant_factor (d : ℕ) {n A T : ℕ}
    (hn0 : 0 < n) (hprim : ∀ x ∈ n.properDivisors, x.Deficient)
    (hAT : A * T = n) (hT : 1 < T) (hdA : d ∣ A)
    (hab : 2 * d ≤ sigma 1 d) : False := by
  have hdvd : d ∣ n := dvd_trans hdA ⟨T, hAT.symm⟩
  have hApos : 0 < A := Nat.pos_of_mul_pos_right (by rw [hAT]; exact hn0)
  have hlt : d < n := by
    calc d ≤ A := Nat.le_of_dvd hApos hdA
      _ < A * T := lt_mul_of_one_lt_right hApos hT
      _ = n := hAT
  have hdef := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  omega

private lemma finish_from_1155 {n p4 p5 p6 p7 p8 e4 e5 e6 e7 e8 : ℕ}
    (hn0 : 0 < n) (hn_lt : n < 10 ^ 21) (hab : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (h34 : 11 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7) (h78 : p7 < p8)
    (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hprod_eq : 3 * (5 * (7 * (11 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8))))))) = n)
    (hcloses : ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 441) ∧ ys.length = 5 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let m := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      m < 10 ^ 21 → m.Weird → (∀ d ∈ m.properDivisors, d.Deficient) → False) :
    n.Pseudoperfect := by
  rcases dvd_pow_self p4 (by omega : e4 ≠ 0) with ⟨c4, hc4⟩
  rcases dvd_pow_self p5 (by omega : e5 ≠ 0) with ⟨c5, hc5⟩
  rcases dvd_pow_self p6 (by omega : e6 ≠ 0) with ⟨c6, hc6⟩
  rcases dvd_pow_self p7 (by omega : e7 ≠ 0) with ⟨c7, hc7⟩
  rcases dvd_pow_self p8 (by omega : e8 ≠ 0) with ⟨c8, hc8⟩
  have h1155p4_dvd : 1155 * p4 ∣ n := by
    rw [← hprod_eq, hc4]
    exact ⟨c4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8))), by ring⟩
  have h1155p4_lt : 1155 * p4 < n := by
    have hle1 : 1155 * p4 ≤ 1155 * p4 ^ e4 := Nat.mul_le_mul_left 1155 (Nat.le_self_pow (by omega) p4)
    have hgt1 : 1 < p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8)) := by
      have a5 : 1 < p5 ^ e5 := one_lt_pow₀ hp5.one_lt (by omega)
      have a68 : 1 ≤ p6 ^ e6 * (p7 ^ e7 * p8 ^ e8) :=
        Nat.mul_pos (Nat.one_le_pow _ _ hp6.pos) (Nat.mul_pos (Nat.one_le_pow _ _ hp7.pos) (Nat.one_le_pow _ _ hp8.pos))
      exact lt_of_lt_of_le a5 (Nat.le_mul_of_pos_right _ a68)
    rw [← hprod_eq]
    calc 1155 * p4 ≤ 1155 * p4 ^ e4 := hle1
      _ < 1155 * p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8))) :=
        lt_mul_of_one_lt_right (Nat.mul_pos (by omega) (Nat.pow_pos hp4.pos)) hgt1
      _ = _ := by ring
  have h385 : 385 ≤ p4 :=
    p5_ge_385 hp4 h34 (hprim _ (Nat.mem_properDivisors.mpr ⟨h1155p4_dvd, h1155p4_lt⟩))
  have h4p_dvd : 1155 * p4 * p5 * p6 * p7 ∣ n := by
    rw [← hprod_eq, hc4, hc5, hc6, hc7]
    exact ⟨c4 * c5 * c6 * c7 * p8 ^ e8, by ring⟩
  have h4p_lt : 1155 * p4 * p5 * p6 * p7 < n := by
    have hle4 : 1155 * p4 * p5 * p6 * p7 ≤ 1155 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * p7 ^ e7))) := by
      have l47 := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.le_self_pow (by omega : e4 ≠ 0) p4) (Nat.le_self_pow (by omega : e5 ≠ 0) p5))
        (Nat.mul_le_mul (Nat.le_self_pow (by omega : e6 ≠ 0) p6) (Nat.le_self_pow (by omega : e7 ≠ 0) p7))
      calc 1155 * p4 * p5 * p6 * p7 = 1155 * (p4 * p5 * (p6 * p7)) := by ring
        _ ≤ 1155 * (p4 ^ e4 * p5 ^ e5 * (p6 ^ e6 * p7 ^ e7)) := Nat.mul_le_mul_left 1155 l47
        _ = 1155 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * p7 ^ e7))) := by ring
    have hpos4 : 0 < 1155 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * p7 ^ e7))) :=
      Nat.mul_pos (by omega) (Nat.mul_pos (Nat.pow_pos hp4.pos)
        (Nat.mul_pos (Nat.pow_pos hp5.pos) (Nat.mul_pos (Nat.pow_pos hp6.pos) (Nat.pow_pos hp7.pos))))
    rw [← hprod_eq]
    calc 1155 * p4 * p5 * p6 * p7
        ≤ 1155 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * p7 ^ e7))) := hle4
      _ < 1155 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * p7 ^ e7))) * p8 ^ e8 :=
        lt_mul_of_one_lt_right hpos4 (one_lt_pow₀ hp8.one_lt (by omega))
      _ = _ := by ring
  have h5p_le : 1155 * p4 * p5 * p6 * p7 * p8 ≤ n := by
    refine Nat.le_of_dvd hn0 ?_
    rw [← hprod_eq, hc4, hc5, hc6, hc7, hc8]
    exact ⟨c4 * c5 * c6 * c7 * c8, by ring⟩
  have h441 : 441 ≤ p4 :=
    p5_ge_441 hp4 hp5 hp6 hp7 h34 h45 h56 h67 h78 h385
      (hprim _ (Nat.mem_properDivisors.mpr ⟨h4p_dvd, h4p_lt⟩)) (lt_of_le_of_lt h5p_le hn_lt)
  by_contra hnp
  have o4 : Odd p4 := hp4.odd_of_ne_two (by omega)
  have o5 : Odd p5 := hp5.odd_of_ne_two (by omega)
  have o6 : Odd p6 := hp6.odd_of_ne_two (by omega)
  have o7 : Odd p7 := hp7.odd_of_ne_two (by omega)
  have o8 : Odd p8 := hp8.odd_of_ne_two (by omega)
  have gap45 : p4 + 2 ≤ p5 := by rcases o4 with ⟨a, ha⟩; rcases o5 with ⟨b, hb⟩; omega
  have gap56 : p5 + 2 ≤ p6 := by rcases o5 with ⟨a, ha⟩; rcases o6 with ⟨b, hb⟩; omega
  have gap67 : p6 + 2 ≤ p7 := by rcases o6 with ⟨a, ha⟩; rcases o7 with ⟨b, hb⟩; omega
  have gap78 : p7 + 2 ≤ p8 := by rcases o7 with ⟨a, ha⟩; rcases o8 with ⟨b, hb⟩; omega
  set xs : List (ℕ × ℕ) := [(3, 1), (5, 1), (7, 1), (11, 1)]
  set ys : List (ℕ × ℕ) := [(p4, e4), (p5, e5), (p6, e6), (p7, e7), (p8, e8)]
  have hprod_xy : ((xs ++ ys).map fun (p, e) => p ^ e).prod = n := by
    simp only [xs, ys, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, pow_one, mul_one]
    exact hprod_eq
  refine hcloses xs ys ⟨?_, ?_, rfl⟩ ⟨?_, ?_⟩ (by rw [hprod_xy]; exact hn_lt)
    (by rw [hprod_xy]; exact ⟨hab, hnp⟩) (by rw [hprod_xy]; exact hprim)
  · exact List.Forall₂.cons ⟨by decide, rfl, le_refl _, fun _ => rfl⟩
      (List.Forall₂.cons ⟨by decide, rfl, le_refl _, fun _ => rfl⟩
        (List.Forall₂.cons ⟨by decide, rfl, le_refl _, fun _ => rfl⟩
          (List.Forall₂.cons ⟨by decide, rfl, le_refl _, fun _ => rfl⟩ List.Forall₂.nil)))
  · simp only [ys, List.foldr_cons, List.foldr_nil]
    exact ⟨h441, by omega, hp4, o4, he4,
      gap45, by omega, hp5, o5, he5,
      gap56, by omega, hp6, o6, he6,
      gap67, by omega, hp7, o7, he7,
      gap78, by omega, hp8, o8, he8, trivial⟩
  · intro x hx
    simp only [xs, ys, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · exact hp4
    · exact hp5
    · exact hp6
    · exact hp7
    · exact hp8
  · simp [xs, ys]
    repeat' (first | apply And.intro | trivial | omega)

end OMA_Erdos470_H4_R2_H3_R2_H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2.H1 := by
  intro hcloses n hn_lt hodd hab hprim h3dvd hcard hv3 h1155
  have hn0 : 0 < n := by rcases hodd with ⟨k, rfl⟩; omega
  have hne0 : n ≠ 0 := by omega
  set l := n.primeFactors.sort (· ≤ ·)
  have hlen : l.length = 9 := by rw [Finset.length_sort]; exact hcard
  have hpw_le : l.Pairwise (· ≤ ·) := Finset.pairwise_sort n.primeFactors (· ≤ ·)
  have hnd : l.Nodup := n.primeFactors.sort_nodup (· ≤ ·)
  have hpw : l.Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hpw_le i j hi hj hij)
        (List.pairwise_iff_getElem.mp hnd i j hi hj hij)
  have hl9 : ∃ p0 p1 p2 p3 p4 p5 p6 p7 p8, l = [p0, p1, p2, p3, p4, p5, p6, p7, p8] := by
    rcases l with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp_all
  rcases hl9 with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, hl_eq⟩
  rw [hl_eq] at hpw
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hpw
  have h01 : p0 < p1 := hpw.1.1
  have h12 : p1 < p2 := hpw.2.1.1
  have h23 : p2 < p3 := hpw.2.2.1.1
  have h34 : p3 < p4 := hpw.2.2.2.1.1
  have h45 : p4 < p5 := hpw.2.2.2.2.1.1
  have h56 : p5 < p6 := hpw.2.2.2.2.2.1.1
  have h67 : p6 < p7 := hpw.2.2.2.2.2.2.1.1
  have h78 : p7 < p8 := hpw.2.2.2.2.2.2.2.1
  have hpf : n.primeFactors = {p0, p1, p2, p3, p4, p5, p6, p7, p8} := by
    ext x
    rw [← Finset.mem_sort (r := (· ≤ ·))]
    change x ∈ l ↔ _
    rw [hl_eq]; simp
  have hmem_p : ∀ p ∈ ({p0, p1, p2, p3, p4, p5, p6, p7, p8} : Finset ℕ), p.Prime ∧ p ∣ n := by
    intro p hp; rw [← hpf] at hp
    have hmp := Nat.mem_primeFactors.mp hp
    exact ⟨hmp.1, hmp.2.1⟩
  have h5dvd : 5 ∣ n := dvd_trans (by decide : 5 ∣ 1155) h1155
  have h7dvd : 7 ∣ n := dvd_trans (by decide : 7 ∣ 1155) h1155
  have h11dvd : 11 ∣ n := dvd_trans (by decide : 11 ∣ 1155) h1155
  have hm3 : 3 ∈ ({p0, p1, p2, p3, p4, p5, p6, p7, p8} : Finset ℕ) :=
    hpf ▸ Nat.mem_primeFactors.mpr ⟨by decide, h3dvd, hne0⟩
  have hm5 : 5 ∈ ({p0, p1, p2, p3, p4, p5, p6, p7, p8} : Finset ℕ) :=
    hpf ▸ Nat.mem_primeFactors.mpr ⟨by decide, h5dvd, hne0⟩
  have hm7 : 7 ∈ ({p0, p1, p2, p3, p4, p5, p6, p7, p8} : Finset ℕ) :=
    hpf ▸ Nat.mem_primeFactors.mpr ⟨by decide, h7dvd, hne0⟩
  have hm11 : 11 ∈ ({p0, p1, p2, p3, p4, p5, p6, p7, p8} : Finset ℕ) :=
    hpf ▸ Nat.mem_primeFactors.mpr ⟨by decide, h11dvd, hne0⟩
  have hp0_eq : p0 = 3 := by
    have h3ge : p0 ≤ 3 := by simp at hm3; omega
    have h2ne : p0 ≠ 2 := by
      intro h2; subst h2; have := (hmem_p 2 (by simp)).2; rcases hodd with ⟨k, rfl⟩; omega
    have := (hmem_p p0 (by simp)).1.two_le; omega
  subst hp0_eq
  have hp1_eq : p1 = 5 := by
    have h5ge : p1 ≤ 5 := by simp at hm5; omega
    have h4ne : p1 ≠ 4 := fun h4 => by have := (hmem_p p1 (by simp)).1; rw [h4] at this; exact (by decide : ¬ Nat.Prime 4) this
    omega
  subst hp1_eq
  have hp2_eq : p2 = 7 := by
    have h7ge : p2 ≤ 7 := by simp at hm7; omega
    have h6ne : p2 ≠ 6 := fun h6 => by have := (hmem_p p2 (by simp)).1; rw [h6] at this; exact (by decide : ¬ Nat.Prime 6) this
    omega
  subst hp2_eq
  have hp3_eq : p3 = 11 := by
    have h11ge : p3 ≤ 11 := by simp at hm11; omega
    have hp3_pr : p3.Prime := (hmem_p p3 (by simp)).1
    have : p3 ≠ 8 ∧ p3 ≠ 9 ∧ p3 ≠ 10 := by
      refine ⟨?_, ?_, ?_⟩ <;> (intro h; rw [h] at hp3_pr; revert hp3_pr; decide)
    omega
  subst hp3_eq
  have hp4 : p4.Prime := (hmem_p p4 (by simp)).1
  have hp5 : p5.Prime := (hmem_p p5 (by simp)).1
  have hp6 : p6.Prime := (hmem_p p6 (by simp)).1
  have hp7 : p7.Prime := (hmem_p p7 (by simp)).1
  have hp8 : p8.Prime := (hmem_p p8 (by simp)).1
  have hf_pos : ∀ p ∈ ({3, 5, 7, 11, p4, p5, p6, p7, p8} : Finset ℕ), 1 ≤ n.factorization p := by
    intro p hp; rw [← hpf] at hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
  have hprod_eq : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hne0
  rw [hpf] at hprod_eq
  have hn0' : (3 : ℕ) ∉ ({5, 7, 11, p4, p5, p6, p7, p8} : Finset ℕ) := by simp; omega
  have hn1' : (5 : ℕ) ∉ ({7, 11, p4, p5, p6, p7, p8} : Finset ℕ) := by simp; omega
  have hn2' : (7 : ℕ) ∉ ({11, p4, p5, p6, p7, p8} : Finset ℕ) := by simp; omega
  have hn3' : (11 : ℕ) ∉ ({p4, p5, p6, p7, p8} : Finset ℕ) := by simp; omega
  have hn4' : p4 ∉ ({p5, p6, p7, p8} : Finset ℕ) := by simp; omega
  have hn5' : p5 ∉ ({p6, p7, p8} : Finset ℕ) := by simp; omega
  have hn6' : p6 ∉ ({p7, p8} : Finset ℕ) := by simp; omega
  have hn7' : p7 ∉ ({p8} : Finset ℕ) := by simp; omega
  rw [Finset.prod_insert hn0', Finset.prod_insert hn1', Finset.prod_insert hn2',
      Finset.prod_insert hn3', Finset.prod_insert hn4', Finset.prod_insert hn5',
      Finset.prod_insert hn6', Finset.prod_insert hn7', Finset.prod_singleton, hv3, pow_one] at hprod_eq
  have he5 : 1 ≤ n.factorization 5 := hf_pos 5 (by simp)
  have he7 : 1 ≤ n.factorization 7 := hf_pos 7 (by simp)
  have he11 : 1 ≤ n.factorization 11 := hf_pos 11 (by simp)
  have he4' : 1 ≤ n.factorization p4 := hf_pos p4 (by simp)
  have he5' : 1 ≤ n.factorization p5 := hf_pos p5 (by simp)
  have he6' : 1 ≤ n.factorization p6 := hf_pos p6 (by simp)
  have he7' : 1 ≤ n.factorization p7 := hf_pos p7 (by simp)
  have he8' : 1 ≤ n.factorization p8 := hf_pos p8 (by simp)
  set T := p4 ^ n.factorization p4 * (p5 ^ n.factorization p5 *
      (p6 ^ n.factorization p6 * (p7 ^ n.factorization p7 * p8 ^ n.factorization p8)))
  have hTail_gt1 : 1 < T := by
    have a4 : 1 < p4 ^ n.factorization p4 := one_lt_pow₀ hp4.one_lt (by omega)
    have a5 : 1 ≤ p5 ^ n.factorization p5 := Nat.one_le_pow _ _ hp5.pos
    have a6 : 1 ≤ p6 ^ n.factorization p6 := Nat.one_le_pow _ _ hp6.pos
    have a7 : 1 ≤ p7 ^ n.factorization p7 := Nat.one_le_pow _ _ hp7.pos
    have a8 : 1 ≤ p8 ^ n.factorization p8 := Nat.one_le_pow _ _ hp8.pos
    have a78 : 1 ≤ p7 ^ n.factorization p7 * p8 ^ n.factorization p8 := Nat.mul_pos a7 a8
    have a68 : 1 ≤ p6 ^ n.factorization p6 * (p7 ^ n.factorization p7 * p8 ^ n.factorization p8) := Nat.mul_pos a6 a78
    have a58 : 1 ≤ p5 ^ n.factorization p5 * (p6 ^ n.factorization p6 * (p7 ^ n.factorization p7 * p8 ^ n.factorization p8)) := Nat.mul_pos a5 a68
    exact lt_of_lt_of_le a4 (Nat.le_mul_of_pos_right _ a58)
  have hprod_AT : 3 * (5 ^ n.factorization 5 * (7 ^ n.factorization 7 * 11 ^ n.factorization 11)) * T = n := by
    calc 3 * (5 ^ n.factorization 5 * (7 ^ n.factorization 7 * 11 ^ n.factorization 11)) * T
        = 3 * (5 ^ n.factorization 5 * (7 ^ n.factorization 7 * (11 ^ n.factorization 11 * T))) := by ring
      _ = n := hprod_eq
  have hv5 : n.factorization 5 = 1 := by
    by_contra hne
    have h5d : 5 ^ 2 ∣ 5 ^ n.factorization 5 := Nat.pow_dvd_pow 5 (by omega)
    have h7d : 7 ∣ 7 ^ n.factorization 7 := dvd_pow_self 7 (by omega)
    have h11d : 11 ∣ 11 ^ n.factorization 11 := dvd_pow_self 11 (by omega)
    rcases h5d with ⟨a, ha⟩; rcases h7d with ⟨b, hb⟩; rcases h11d with ⟨c, hc⟩
    exact OMA_Erdos470_H4_R2_H3_R2_H1.contra_of_abundant_factor 5775 hn0 hprim hprod_AT hTail_gt1
      ⟨a * b * c, by rw [ha, hb, hc]; ring⟩
      (by rw [OMA_Erdos470_H4_R2_H3_R2_H1.sigma_5775]; omega)
  rw [hv5, pow_one] at hprod_eq hprod_AT
  have hv7 : n.factorization 7 = 1 := by
    by_contra hne
    have h7d : 7 ^ 2 ∣ 7 ^ n.factorization 7 := Nat.pow_dvd_pow 7 (by omega)
    have h11d : 11 ∣ 11 ^ n.factorization 11 := dvd_pow_self 11 (by omega)
    rcases h7d with ⟨b, hb⟩; rcases h11d with ⟨c, hc⟩
    exact OMA_Erdos470_H4_R2_H3_R2_H1.contra_of_abundant_factor 8085 hn0 hprim hprod_AT hTail_gt1
      ⟨b * c, by rw [hb, hc]; ring⟩
      (by rw [OMA_Erdos470_H4_R2_H3_R2_H1.sigma_8085]; omega)
  rw [hv7, pow_one] at hprod_eq hprod_AT
  have hv11 : n.factorization 11 = 1 := by
    by_contra hne
    have h11d : 11 ^ 2 ∣ 11 ^ n.factorization 11 := Nat.pow_dvd_pow 11 (by omega)
    rcases h11d with ⟨c, hc⟩
    exact OMA_Erdos470_H4_R2_H3_R2_H1.contra_of_abundant_factor 12705 hn0 hprim hprod_AT hTail_gt1
      ⟨c, by rw [hc]; ring⟩
      (by rw [OMA_Erdos470_H4_R2_H3_R2_H1.sigma_12705]; omega)
  rw [hv11, pow_one] at hprod_eq
  exact OMA_Erdos470_H4_R2_H3_R2_H1.finish_from_1155 hn0 hn_lt hab hprim hp4 hp5 hp6 hp7 hp8
    h34 h45 h56 h67 h78 he4' he5' he6' he7' he8' hprod_eq hcloses
