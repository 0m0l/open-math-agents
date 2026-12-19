import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2

open Finset Nat ArithmeticFunction

namespace OMA_Erdos470_R2_H2

private lemma sigma_prime_pow_mul_pred_lt {p e : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  have h1 : 1 ≤ p := hp.one_lt.le
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have hsum : (∑ i ∈ range (e + 1), p ^ i) * (p - 1) + 1 = p ^ (e + 1) := by
    induction e with
    | zero =>
      simp only [zero_add, range_one, sum_singleton, pow_zero, one_mul, pow_one]
      omega
    | succ k ih =>
      rw [sum_range_succ, add_mul]
      have hsub : p ^ (k + 1) * (p - 1) = p ^ (k + 1 + 1) - p ^ (k + 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
      have hle : p ^ (k + 1) ≤ p ^ (k + 1 + 1) := Nat.pow_le_pow_right hp.pos (Nat.le_succ _)
      have hpos : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
      omega
  rw [pow_succ] at hsum
  omega

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero] at h
  omega

private lemma prod_mono_step {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have hb : 1 ≤ b := le_trans ha.le hab
  zify [ha.le, hb]
  nlinarith

private lemma prod_mono_mul {A B C D : ℕ} (h1 : A * D ≤ B * C) {x y : ℕ}
    (hx : 1 < x) (hxy : x ≤ y) :
    (A * y) * (D * (x - 1)) ≤ (B * x) * (C * (y - 1)) := by
  have h2 := prod_mono_step hx hxy
  calc (A * y) * (D * (x - 1))
      = (A * D) * (y * (x - 1)) := by ring
    _ ≤ (B * C) * (x * (y - 1)) := Nat.mul_le_mul h1 h2
    _ = (B * x) * (C * (y - 1)) := by ring

private lemma prod8_ineq {a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 : ℕ}
    (ha1 : 1 < a1) (ha2 : 1 < a2) (ha3 : 1 < a3) (ha4 : 1 < a4)
    (ha5 : 1 < a5) (ha6 : 1 < a6) (ha7 : 1 < a7) (ha8 : 1 < a8)
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4)
    (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) (h7 : a7 ≤ b7) (h8 : a8 ≤ b8)
    (hcut : 2 * (a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8) ≤
            3 * ((a1 - 1) * (a2 - 1) * (a3 - 1) * (a4 - 1) *
                 (a5 - 1) * (a6 - 1) * (a7 - 1) * (a8 - 1))) :
    2 * (b1 * b2 * b3 * b4 * b5 * b6 * b7 * b8) ≤
    3 * ((b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) *
         (b5 - 1) * (b6 - 1) * (b7 - 1) * (b8 - 1)) := by
  have m1 : b1 * (a1 - 1) ≤ a1 * (b1 - 1) := prod_mono_step ha1 h1
  have m2 := prod_mono_mul m1 ha2 h2
  have m3 := prod_mono_mul m2 ha3 h3
  have m4 := prod_mono_mul m3 ha4 h4
  have m5 := prod_mono_mul m4 ha5 h5
  have m6 := prod_mono_mul m5 ha6 h6
  have m7 := prod_mono_mul m6 ha7 h7
  have m8 := prod_mono_mul m7 ha8 h8
  set A := a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8
  set DA := (a1 - 1) * (a2 - 1) * (a3 - 1) * (a4 - 1) *
            (a5 - 1) * (a6 - 1) * (a7 - 1) * (a8 - 1)
  set B := b1 * b2 * b3 * b4 * b5 * b6 * b7 * b8
  set DB := (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) *
            (b5 - 1) * (b6 - 1) * (b7 - 1) * (b8 - 1)
  have hm8 : B * DA ≤ A * DB := m8
  have hposA : 0 < A := by positivity
  have hposDA : 0 < DA := by
    have : 0 < a1 - 1 := by omega
    have : 0 < a2 - 1 := by omega
    have : 0 < a3 - 1 := by omega
    have : 0 < a4 - 1 := by omega
    have : 0 < a5 - 1 := by omega
    have : 0 < a6 - 1 := by omega
    have : 0 < a7 - 1 := by omega
    have : 0 < a8 - 1 := by omega
    positivity
  have hcomb : 2 * B * A * DA ≤ 3 * DB * A * DA := by
    calc 2 * B * A * DA = (2 * A) * (B * DA) := by ring
      _ ≤ (3 * DA) * (A * DB) := Nat.mul_le_mul hcut hm8
      _ = 3 * DB * A * DA := by ring
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hcomb hposDA) hposA

private lemma prime_mod_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hgt : q < p) :
    p % q ≠ 0 := by
  intro h
  have hd : q ∣ p := Nat.dvd_of_mod_eq_zero h
  rcases hp.eq_one_or_self_of_dvd q hd with h1 | h2
  · exact hq.ne_one h1
  · omega

private lemma prime_ge_of_composite_gap {p a b : ℕ} (hp : p.Prime) (hgt : a < p) (ha : 7 ≤ a)
    (hgap : ∀ k, a < k → k < b → k % 2 = 0 ∨ k % 3 = 0 ∨ k % 5 = 0 ∨ k % 7 = 0) :
    b ≤ p := by
  by_contra hlt
  have hlt' : p < b := by omega
  have h7 : 7 < p := by omega
  have h2 := prime_mod_ne_zero hp (by decide : Nat.Prime 2) (by omega)
  have h3 := prime_mod_ne_zero hp (by decide : Nat.Prime 3) (by omega)
  have h5 := prime_mod_ne_zero hp (by decide : Nat.Prime 5) (by omega)
  have h7m := prime_mod_ne_zero hp (by decide : Nat.Prime 7) h7
  rcases hgap p hgt hlt' with c | c | c | c <;> contradiction

private lemma prime_ge_step {p a b : ℕ} (hp : p.Prime) (hgt : a < p) (ha : 7 ≤ a)
    (hgap : ∀ k, a < k → k < b → ¬ (k % 2 ≠ 0 ∧ k % 3 ≠ 0 ∧ k % 5 ≠ 0 ∧ k % 7 ≠ 0)) :
    b ≤ p := by
  apply prime_ge_of_composite_gap hp hgt ha
  intro k h1 h2
  have h := hgap k h1 h2
  by_cases c2 : k % 2 = 0
  · exact Or.inl c2
  · by_cases c3 : k % 3 = 0
    · exact Or.inr (Or.inl c3)
    · by_cases c5 : k % 5 = 0
      · exact Or.inr (Or.inr (Or.inl c5))
      · by_cases c7 : k % 7 = 0
        · exact Or.inr (Or.inr (Or.inr c7))
        · exfalso; exact h ⟨c2, c3, c5, c7⟩

private lemma abundant_sigma_gt {n : ℕ} (hab : n.Abundant) : 2 * n < sigma 1 n := by
  have hpos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    unfold Nat.Abundant at hab
    simp at hab
  have hsum : ∑ d ∈ n.properDivisors, d > n := hab
  have hdiv : ∑ d ∈ n.divisors, d = ∑ d ∈ n.properDivisors, d + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  rw [ArithmeticFunction.sigma_one_apply]
  omega

private lemma sigma_prod_coprime {s : Finset ℕ} {f : ℕ → ℕ}
    (hpw : (s : Set ℕ).Pairwise (fun a b => Nat.Coprime (f a) (f b))) :
    sigma 1 (∏ p ∈ s, f p) = ∏ p ∈ s, sigma 1 (f p) :=
  ArithmeticFunction.isMultiplicative_sigma.map_prod f s hpw

private lemma nine_prime_ineq {n p1 p2 p3 p4 p5 p6 p7 p8 : ℕ}
    (hn0 : n ≠ 0) (hab : n.Abundant) (hv3 : n.factorization 3 = 1)
    (hpf : n.primeFactors = {3, p1, p2, p3, p4, p5, p6, p7, p8})
    (h01 : 3 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7) (h78 : p7 < p8) :
    3 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) *
         (p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1)) <
    2 * (p1 * p2 * p3 * p4 * p5 * p6 * p7 * p8) := by
  have hp_mem : ∀ p ∈ ({3, p1, p2, p3, p4, p5, p6, p7, p8} : Finset ℕ), p.Prime := by
    intro p hp; rw [← hpf] at hp; exact Nat.prime_of_mem_primeFactors hp
  have hprod_eq : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
  have hcop : (n.primeFactors : Set ℕ).Pairwise
      (fun a b => Nat.Coprime (a ^ n.factorization a) (b ^ n.factorization b)) := by
    intro a ha b hb hab_ne
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
      (Nat.prime_of_mem_primeFactors hb)).2 hab_ne).pow _ _
  have hsig_eq : sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
    conv_lhs => rw [← hprod_eq]
    exact sigma_prod_coprime hcop
  have hgt : 2 * (∏ p ∈ n.primeFactors, p ^ n.factorization p) <
      ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
    rw [hprod_eq, ← hsig_eq]; exact abundant_sigma_gt hab
  rw [hpf] at hgt
  have hne0 : (3 : ℕ) ∉ ({p1, p2, p3, p4, p5, p6, p7, p8} : Finset ℕ) := by simp; omega
  have hne1 : p1 ∉ ({p2, p3, p4, p5, p6, p7, p8} : Finset ℕ) := by simp; omega
  have hne2 : p2 ∉ ({p3, p4, p5, p6, p7, p8} : Finset ℕ) := by simp; omega
  have hne3 : p3 ∉ ({p4, p5, p6, p7, p8} : Finset ℕ) := by simp; omega
  have hne4 : p4 ∉ ({p5, p6, p7, p8} : Finset ℕ) := by simp; omega
  have hne5 : p5 ∉ ({p6, p7, p8} : Finset ℕ) := by simp; omega
  have hne6 : p6 ∉ ({p7, p8} : Finset ℕ) := by simp; omega
  have hne7 : p7 ∉ ({p8} : Finset ℕ) := by simp; omega
  rw [prod_insert hne0, prod_insert hne1, prod_insert hne2, prod_insert hne3,
      prod_insert hne4, prod_insert hne5, prod_insert hne6, prod_insert hne7, prod_singleton,
      prod_insert hne0, prod_insert hne1, prod_insert hne2, prod_insert hne3,
      prod_insert hne4, prod_insert hne5, prod_insert hne6, prod_insert hne7, prod_singleton,
      hv3, pow_one] at hgt
  have hs3 : sigma 1 3 = 4 := by rw [sigma_one_prime (by decide)]
  rw [hs3] at hgt
  have hp1 : p1.Prime := hp_mem p1 (by simp)
  have hp2 : p2.Prime := hp_mem p2 (by simp)
  have hp3 : p3.Prime := hp_mem p3 (by simp)
  have hp4 : p4.Prime := hp_mem p4 (by simp)
  have hp5 : p5.Prime := hp_mem p5 (by simp)
  have hp6 : p6.Prime := hp_mem p6 (by simp)
  have hp7 : p7.Prime := hp_mem p7 (by simp)
  have hp8 : p8.Prime := hp_mem p8 (by simp)
  set q1 := p1 ^ n.factorization p1; set q2 := p2 ^ n.factorization p2
  set q3 := p3 ^ n.factorization p3; set q4 := p4 ^ n.factorization p4
  set q5 := p5 ^ n.factorization p5; set q6 := p6 ^ n.factorization p6
  set q7 := p7 ^ n.factorization p7; set q8 := p8 ^ n.factorization p8
  set s1 := sigma 1 q1; set s2 := sigma 1 q2; set s3 := sigma 1 q3; set s4 := sigma 1 q4
  set s5 := sigma 1 q5; set s6 := sigma 1 q6; set s7 := sigma 1 q7; set s8 := sigma 1 q8
  have l1 : s1 * (p1 - 1) < q1 * p1 := sigma_prime_pow_mul_pred_lt hp1
  have l2 : s2 * (p2 - 1) < q2 * p2 := sigma_prime_pow_mul_pred_lt hp2
  have l3 : s3 * (p3 - 1) < q3 * p3 := sigma_prime_pow_mul_pred_lt hp3
  have l4 : s4 * (p4 - 1) < q4 * p4 := sigma_prime_pow_mul_pred_lt hp4
  have l5 : s5 * (p5 - 1) < q5 * p5 := sigma_prime_pow_mul_pred_lt hp5
  have l6 : s6 * (p6 - 1) < q6 * p6 := sigma_prime_pow_mul_pred_lt hp6
  have l7 : s7 * (p7 - 1) < q7 * p7 := sigma_prime_pow_mul_pred_lt hp7
  have l8 : s8 * (p8 - 1) < q8 * p8 := sigma_prime_pow_mul_pred_lt hp8
  have mul_lt : ∀ {a b c d : ℕ}, a < b → c < d → a * c < b * d :=
    fun h1 h2 => Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have l12 := mul_lt l1 l2
  have l34 := mul_lt l3 l4
  have l56 := mul_lt l5 l6
  have l78 := mul_lt l7 l8
  have l14 := mul_lt l12 l34
  have l58 := mul_lt l56 l78
  have l18 := mul_lt l14 l58
  set Q := q1 * (q2 * (q3 * (q4 * (q5 * (q6 * (q7 * q8))))))
  set S := s1 * (s2 * (s3 * (s4 * (s5 * (s6 * (s7 * s8))))))
  set D := (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1)
  set P := p1 * p2 * p3 * p4 * p5 * p6 * p7 * p8
  have hSD : S * D < Q * P := by
    have stepM : ∀ a b c d : ℕ, (a * b) * (c * d) = (a * c) * (b * d) := fun _ _ _ _ => by ring
    have inter8 : ∀ a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 : ℕ,
        (((a1 * a2) * (a3 * a4)) * ((a5 * a6) * (a7 * a8))) *
        (((b1 * b2) * (b3 * b4)) * ((b5 * b6) * (b7 * b8))) =
        (a1 * b1 * (a2 * b2) * (a3 * b3 * (a4 * b4))) *
        (a5 * b5 * (a6 * b6) * (a7 * b7 * (a8 * b8))) := by
      intro a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8
      rw [stepM, stepM (a1 * a2), stepM (a5 * a6), stepM a1, stepM a3, stepM a5, stepM a7]
    have hL : S * D = (s1 * (p1 - 1) * (s2 * (p2 - 1)) * (s3 * (p3 - 1) * (s4 * (p4 - 1)))) *
        (s5 * (p5 - 1) * (s6 * (p6 - 1)) * (s7 * (p7 - 1) * (s8 * (p8 - 1)))) := by
      set d1 := p1 - 1; set d2 := p2 - 1; set d3 := p3 - 1; set d4 := p4 - 1
      set d5 := p5 - 1; set d6 := p6 - 1; set d7 := p7 - 1; set d8 := p8 - 1
      have hS : S = ((s1 * s2) * (s3 * s4)) * ((s5 * s6) * (s7 * s8)) := by simp only [S]; ring
      have hD : D = ((d1 * d2) * (d3 * d4)) * ((d5 * d6) * (d7 * d8)) := by simp only [D, d1, d2, d3, d4, d5, d6, d7, d8]; ring
      rw [hS, hD]; exact inter8 s1 s2 s3 s4 s5 s6 s7 s8 d1 d2 d3 d4 d5 d6 d7 d8
    have hR : Q * P = (q1 * p1 * (q2 * p2) * (q3 * p3 * (q4 * p4))) *
        (q5 * p5 * (q6 * p6) * (q7 * p7 * (q8 * p8))) := by
      have hQ : Q = ((q1 * q2) * (q3 * q4)) * ((q5 * q6) * (q7 * q8)) := by simp only [Q]; ring
      have hP : P = ((p1 * p2) * (p3 * p4)) * ((p5 * p6) * (p7 * p8)) := by simp only [P]; ring
      rw [hQ, hP]; exact inter8 q1 q2 q3 q4 q5 q6 q7 q8 p1 p2 p3 p4 p5 p6 p7 p8
    rw [hL, hR]; exact l18
  have hDpos : 0 < D := by
    have h1 : 0 < p1 - 1 := by omega
    have h2 : 0 < p2 - 1 := by omega
    have h3 : 0 < p3 - 1 := by omega
    have h4 : 0 < p4 - 1 := by omega
    have h5 : 0 < p5 - 1 := by omega
    have h6 : 0 < p6 - 1 := by omega
    have h7 : 0 < p7 - 1 := by omega
    have h8 : 0 < p8 - 1 := by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4) h5) h6) h7) h8
  have hgt' : 2 * (3 * Q) < 4 * S := hgt
  have hcomb : 2 * (3 * D) * Q < 2 * (2 * P) * Q := by
    calc 2 * (3 * D) * Q = 2 * (3 * Q) * D := by ring
      _ < (4 * S) * D := Nat.mul_lt_mul_of_pos_right hgt' hDpos
      _ = 4 * (S * D) := by ring
      _ < 4 * (Q * P) := Nat.mul_lt_mul_of_pos_left hSD (by omega)
      _ = 2 * (2 * P) * Q := by ring
  have hlt1 : 2 * (3 * D) < 2 * (2 * P) := Nat.lt_of_mul_lt_mul_right hcomb
  have hlt2 : 3 * D < 2 * P := Nat.lt_of_mul_lt_mul_left hlt1
  exact hlt2

private lemma pin_primes {p1 p2 p3 p4 p5 p6 p7 p8 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (h11 : 11 ≤ p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7) (h78 : p7 < p8)
    (hineq : 3 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) *
                  (p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1)) <
             2 * (p1 * p2 * p3 * p4 * p5 * p6 * p7 * p8)) :
    p1 = 11 ∧ p2 = 13 ∧ p3 = 17 ∧ p4 = 19 ∧ p8 ≤ 324 ∧
    ((p5 = 23 ∧ p6 = 29 ∧ p7 = 31 ∧ 37 ≤ p8) ∨
     (p5 = 23 ∧ p6 = 29 ∧ p7 = 37 ∧ 41 ≤ p8) ∨
     (p5 = 23 ∧ p6 = 29 ∧ p7 = 41 ∧ 43 ≤ p8) ∨
     (p5 = 23 ∧ p6 = 29 ∧ p7 = 43 ∧ 47 ≤ p8) ∨
     (p5 = 23 ∧ p6 = 29 ∧ p7 = 47 ∧ 53 ≤ p8) ∨
     (p5 = 23 ∧ p6 = 29 ∧ p7 = 53 ∧ 59 ≤ p8) ∨
     (p5 = 23 ∧ p6 = 31 ∧ p7 = 37 ∧ 41 ≤ p8) ∨
     (p5 = 23 ∧ p6 = 31 ∧ p7 = 41 ∧ 43 ≤ p8) ∨
     (p5 = 23 ∧ p6 = 31 ∧ p7 = 43 ∧ 47 ≤ p8) ∨
     (p5 = 23 ∧ p6 = 31 ∧ p7 = 47 ∧ 53 ≤ p8) ∨
     (p5 = 23 ∧ p6 = 37 ∧ p7 = 41 ∧ 43 ≤ p8) ∨
     (p5 = 23 ∧ p6 = 37 ∧ p7 = 43 ∧ 47 ≤ p8) ∨
     (p5 = 29 ∧ p6 = 31 ∧ p7 = 37 ∧ 41 ≤ p8) ∨
     (p5 = 29 ∧ p6 = 31 ∧ p7 = 41 ∧ 43 ≤ p8)) := by
  have step : ∀ (a : ℕ) {p b : ℕ}, p.Prime → a < p → 7 ≤ a →
      (∀ k, a < k → k < b → ¬ (k % 2 ≠ 0 ∧ k % 3 ≠ 0 ∧ k % 5 ≠ 0 ∧ k % 7 ≠ 0)) → b ≤ p :=
    fun _ {_ _} hp hgt ha hgap => prime_ge_step hp hgt ha hgap
  have elim : ∀ a1 a2 a3 a4 a5 a6 a7 a8 : ℕ,
      1 < a1 → 1 < a2 → 1 < a3 → 1 < a4 → 1 < a5 → 1 < a6 → 1 < a7 → 1 < a8 →
      a1 ≤ p1 → a2 ≤ p2 → a3 ≤ p3 → a4 ≤ p4 → a5 ≤ p5 → a6 ≤ p6 → a7 ≤ p7 → a8 ≤ p8 →
      2 * (a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8) ≤
      3 * ((a1 - 1) * (a2 - 1) * (a3 - 1) * (a4 - 1) *
           (a5 - 1) * (a6 - 1) * (a7 - 1) * (a8 - 1)) → False := by
    intro a1 a2 a3 a4 a5 a6 a7 a8 o1 o2 o3 o4 o5 o6 o7 o8 l1 l2 l3 l4 l5 l6 l7 l8 hcut
    have := prod8_ineq o1 o2 o3 o4 o5 o6 o7 o8 l1 l2 l3 l4 l5 l6 l7 l8 hcut
    omega
  have hp1_eq : p1 = 11 := by
    by_contra hne
    have g1 : 13 ≤ p1 := step 11 hp1 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g2 : 17 ≤ p2 := step 13 hp2 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g3 : 19 ≤ p3 := step 17 hp3 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g4 : 23 ≤ p4 := step 19 hp4 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g5 : 29 ≤ p5 := step 23 hp5 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g6 : 31 ≤ p6 := step 29 hp6 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g7 : 37 ≤ p7 := step 31 hp7 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g8 : 41 ≤ p8 := step 37 hp8 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    exact elim 13 17 19 23 29 31 37 41 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) g1 g2 g3 g4 g5 g6 g7 g8 (by norm_num)
  have g2_13 : 13 ≤ p2 := step 11 hp2 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
  have hp2_eq : p2 = 13 := by
    by_contra hne
    have g2 : 17 ≤ p2 := step 13 hp2 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g3 : 19 ≤ p3 := step 17 hp3 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g4 : 23 ≤ p4 := step 19 hp4 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g5 : 29 ≤ p5 := step 23 hp5 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g6 : 31 ≤ p6 := step 29 hp6 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g7 : 37 ≤ p7 := step 31 hp7 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g8 : 41 ≤ p8 := step 37 hp8 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    exact elim 11 17 19 23 29 31 37 41 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) g2 g3 g4 g5 g6 g7 g8 (by norm_num)
  have g3_17 : 17 ≤ p3 := step 13 hp3 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
  have hp3_eq : p3 = 17 := by
    by_contra hne
    have g3 : 19 ≤ p3 := step 17 hp3 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g4 : 23 ≤ p4 := step 19 hp4 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g5 : 29 ≤ p5 := step 23 hp5 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g6 : 31 ≤ p6 := step 29 hp6 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g7 : 37 ≤ p7 := step 31 hp7 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g8 : 41 ≤ p8 := step 37 hp8 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    exact elim 11 13 19 23 29 31 37 41 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) g3 g4 g5 g6 g7 g8 (by norm_num)
  have g4_19 : 19 ≤ p4 := step 17 hp4 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
  have hp4_eq : p4 = 19 := by
    by_contra hne
    have g4 : 23 ≤ p4 := step 19 hp4 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g5 : 29 ≤ p5 := step 23 hp5 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g6 : 31 ≤ p6 := step 29 hp6 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g7 : 37 ≤ p7 := step 31 hp7 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g8 : 41 ≤ p8 := step 37 hp8 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    exact elim 11 13 17 23 29 31 37 41 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) g4 g5 g6 g7 g8 (by norm_num)
  have g5_23 : 23 ≤ p5 := step 19 hp5 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
  have g6_29 : 29 ≤ p6 := step 23 hp6 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
  have g7_31 : 31 ≤ p7 := step 29 hp7 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
  have hp8_le : p8 ≤ 324 := by
    by_contra hgt
    exact elim 11 13 17 19 23 29 31 325 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      g5_23 g6_29 g7_31 (by omega) (by norm_num)
  refine ⟨hp1_eq, hp2_eq, hp3_eq, hp4_eq, hp8_le, ?_⟩
  have hp5_lt : p5 < 31 := by
    by_contra hge
    have g6 : 37 ≤ p6 := step 31 hp6 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g7 : 41 ≤ p7 := step 37 hp7 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    have g8 : 43 ≤ p8 := step 41 hp8 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
    exact elim 11 13 17 19 31 37 41 43 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) g6 g7 g8 (by norm_num)
  have hp5_cases : p5 = 23 ∨ p5 = 29 := by
    have h2 := prime_mod_ne_zero hp5 (by decide : Nat.Prime 2) (by omega)
    have h3 := prime_mod_ne_zero hp5 (by decide : Nat.Prime 3) (by omega)
    have h5 := prime_mod_ne_zero hp5 (by decide : Nat.Prime 5) (by omega)
    interval_cases p5 <;> omega
  rcases hp5_cases with rfl | rfl
  · have hp6_lt : p6 < 41 := by
      by_contra hge
      have g7 : 43 ≤ p7 := step 41 hp7 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
      have g8 : 47 ≤ p8 := step 43 hp8 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
      exact elim 11 13 17 19 23 41 43 47 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) g7 g8 (by norm_num)
    have hp6_cases : p6 = 29 ∨ p6 = 31 ∨ p6 = 37 := by
      have h2 := prime_mod_ne_zero hp6 (by decide : Nat.Prime 2) (by omega)
      have h3 := prime_mod_ne_zero hp6 (by decide : Nat.Prime 3) (by omega)
      have h5 := prime_mod_ne_zero hp6 (by decide : Nat.Prime 5) (by omega)
      interval_cases p6 <;> omega
    rcases hp6_cases with rfl | rfl | rfl
    · have hp7_lt : p7 < 59 := by
        by_contra hge
        have g8 : 61 ≤ p8 := step 59 hp8 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
        exact elim 11 13 17 19 23 29 59 61 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) g8 (by norm_num)
      have hp7_cases : p7 = 31 ∨ p7 = 37 ∨ p7 = 41 ∨ p7 = 43 ∨ p7 = 47 ∨ p7 = 53 := by
        have h2 := prime_mod_ne_zero hp7 (by decide : Nat.Prime 2) (by omega)
        have h3 := prime_mod_ne_zero hp7 (by decide : Nat.Prime 3) (by omega)
        have h5 := prime_mod_ne_zero hp7 (by decide : Nat.Prime 5) (by omega)
        have h7 := prime_mod_ne_zero hp7 (by decide : Nat.Prime 7) (by omega)
        interval_cases p7 <;> omega
      rcases hp7_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl, rfl, step 31 hp8 h78 (by omega) (fun k _ _ => by interval_cases k <;> omega)⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, step 37 hp8 h78 (by omega) (fun k _ _ => by interval_cases k <;> omega)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, step 41 hp8 h78 (by omega) (fun k _ _ => by interval_cases k <;> omega)⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, step 43 hp8 h78 (by omega) (fun k _ _ => by interval_cases k <;> omega)⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, step 47 hp8 h78 (by omega) (fun k _ _ => by interval_cases k <;> omega)⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, step 53 hp8 h78 (by omega) (fun k _ _ => by interval_cases k <;> omega)⟩)))))
    · have hp7_lt : p7 < 53 := by
        by_contra hge
        have g8 : 59 ≤ p8 := step 53 hp8 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
        exact elim 11 13 17 19 23 31 53 59 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) g8 (by norm_num)
      have hp7_cases : p7 = 37 ∨ p7 = 41 ∨ p7 = 43 ∨ p7 = 47 := by
        have h2 := prime_mod_ne_zero hp7 (by decide : Nat.Prime 2) (by omega)
        have h3 := prime_mod_ne_zero hp7 (by decide : Nat.Prime 3) (by omega)
        have h5 := prime_mod_ne_zero hp7 (by decide : Nat.Prime 5) (by omega)
        have h7 := prime_mod_ne_zero hp7 (by decide : Nat.Prime 7) (by omega)
        interval_cases p7 <;> omega
      rcases hp7_cases with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, step 37 hp8 h78 (by omega) (fun k _ _ => by interval_cases k <;> omega)⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, step 41 hp8 h78 (by omega) (fun k _ _ => by interval_cases k <;> omega)⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, step 43 hp8 h78 (by omega) (fun k _ _ => by interval_cases k <;> omega)⟩))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, step 47 hp8 h78 (by omega) (fun k _ _ => by interval_cases k <;> omega)⟩)))))))))
    · have hp7_lt : p7 < 47 := by
        by_contra hge
        have g8 : 53 ≤ p8 := step 47 hp8 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
        exact elim 11 13 17 19 23 37 47 53 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) g8 (by norm_num)
      have hp7_cases : p7 = 41 ∨ p7 = 43 := by
        have h2 := prime_mod_ne_zero hp7 (by decide : Nat.Prime 2) (by omega)
        have h3 := prime_mod_ne_zero hp7 (by decide : Nat.Prime 3) (by omega)
        have h5 := prime_mod_ne_zero hp7 (by decide : Nat.Prime 5) (by omega)
        interval_cases p7 <;> omega
      rcases hp7_cases with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, step 41 hp8 h78 (by omega) (fun k _ _ => by interval_cases k <;> omega)⟩))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, step 43 hp8 h78 (by omega) (fun k _ _ => by interval_cases k <;> omega)⟩)))))))))))
  · have hp6_lt : p6 < 37 := by
      by_contra hge
      have g7 : 41 ≤ p7 := step 37 hp7 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
      have g8 : 43 ≤ p8 := step 41 hp8 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
      exact elim 11 13 17 19 29 37 41 43 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) g7 g8 (by norm_num)
    have hp6_eq : p6 = 31 := by
      have h2 := prime_mod_ne_zero hp6 (by decide : Nat.Prime 2) (by omega)
      have h3 := prime_mod_ne_zero hp6 (by decide : Nat.Prime 3) (by omega)
      have h5 := prime_mod_ne_zero hp6 (by decide : Nat.Prime 5) (by omega)
      interval_cases p6 <;> omega
    subst hp6_eq
    have hp7_lt : p7 < 43 := by
      by_contra hge
      have g8 : 47 ≤ p8 := step 43 hp8 (by omega) (by omega) (fun k _ _ => by interval_cases k <;> omega)
      exact elim 11 13 17 19 29 31 43 47 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) g8 (by norm_num)
    have hp7_cases : p7 = 37 ∨ p7 = 41 := by
      have h2 := prime_mod_ne_zero hp7 (by decide : Nat.Prime 2) (by omega)
      have h3 := prime_mod_ne_zero hp7 (by decide : Nat.Prime 3) (by omega)
      have h5 := prime_mod_ne_zero hp7 (by decide : Nat.Prime 5) (by omega)
      interval_cases p7 <;> omega
    rcases hp7_cases with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, step 37 hp8 h78 (by omega) (fun k _ _ => by interval_cases k <;> omega)⟩))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, step 41 hp8 h78 (by omega) (fun k _ _ => by interval_cases k <;> omega)⟩))))))))))))

private def Covers (A : Finset ℕ) (L R : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ R → ∃ T ⊆ A, ∑ x ∈ T, x = t

private lemma covers_insert {A : Finset ℕ} {L R d : ℕ}
    (hc : Covers A L R) (hd : d ∉ A) (hle : d ≤ R - L + 1) (hLR : L ≤ R) :
    Covers (insert d A) L (R + d) := by
  intro t htL htR
  by_cases hleR : t ≤ R
  · rcases hc t htL hleR with ⟨T, hTA, hTsum⟩
    exact ⟨T, hTA.trans (subset_insert d A), hTsum⟩
  · have htdL : L ≤ t - d := by omega
    have htdR : t - d ≤ R := by omega
    rcases hc (t - d) htdL htdR with ⟨T, hTA, hTsum⟩
    have hdT : d ∉ T := fun h => hd (hTA h)
    refine ⟨insert d T, insert_subset_insert d hTA, ?_⟩
    rw [sum_insert hdT, hTsum]
    omega

private def mVal : ℕ := 138567

private def mInitList : List ℕ := [1, 3, 11, 13, 17, 19, 33, 39]

private def mTailList : List ℕ :=
  [51, 57, 143, 187, 209, 221, 247, 323, 429, 561, 627, 663, 741, 969,
   2431, 2717, 3553, 4199, 7293, 8151, 10659, 12597, 46189]

private def mPropList : List ℕ := mInitList ++ mTailList

private def canSum : List ℕ → ℕ → Bool
  | [], t => Nat.beq t 0
  | x :: xs, t =>
      if Nat.ble x t then
        canSum xs (t - x) || canSum xs t
      else
        canSum xs t

private lemma canSum_sound : ∀ (l : List ℕ) (t : ℕ),
    l.Nodup → canSum l t = true →
    ∃ T ⊆ l.toFinset, ∑ x ∈ T, x = t
  | [], t, _, h => by
    simp only [canSum, Nat.beq_eq] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | x :: xs, t, hnd, h => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hxns, hnd_xs⟩
    simp only [canSum] at h
    by_cases hxt : x ≤ t
    · have hble : Nat.ble x t = true := Nat.ble_eq.mpr hxt
      rw [hble, if_pos rfl, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · rcases canSum_sound xs (t - x) hnd_xs h1 with ⟨T, hTsub, hTsum⟩
        have hxT : x ∉ T := fun hm => hxns (List.mem_toFinset.mp (hTsub hm))
        refine ⟨insert x T, ?_, ?_⟩
        · rw [List.toFinset_cons]; exact insert_subset_insert x hTsub
        · rw [sum_insert hxT, hTsum]; omega
      · rcases canSum_sound xs t hnd_xs h2 with ⟨T, hTsub, hTsum⟩
        refine ⟨T, ?_, hTsum⟩
        rw [List.toFinset_cons]; exact hTsub.trans (subset_insert x _)
    · have hble : Nat.ble x t = false := by
        cases hc : Nat.ble x t
        · rfl
        · exfalso; exact hxt (Nat.ble_eq.mp hc)
      rw [hble] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases canSum_sound xs t hnd_xs h with ⟨T, hTsub, hTsum⟩
      refine ⟨T, ?_, hTsum⟩
      rw [List.toFinset_cons]; exact hTsub.trans (subset_insert x _)

private def checkCanSumRange (l : List ℕ) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => canSum l (start + k) && checkCanSumRange l start k

private lemma checkCanSumRange_sound (l : List ℕ) (start : ℕ) :
    ∀ k, checkCanSumRange l start k = true →
      ∀ t, start ≤ t → t < start + k → canSum l t = true
  | 0, _, _, h1, h2 => by omega
  | k + 1, h, t, h1, h2 => by
    simp only [checkCanSumRange, Bool.and_eq_true] at h
    by_cases heq : t = start + k
    · subst heq; exact h.1
    · exact checkCanSumRange_sound l start k h.2 t h1 (by omega)

private lemma covers_mInit : Covers mInitList.toFinset 39 97 := by
  have hchk : checkCanSumRange mInitList 39 59 = true := rfl
  have hnd : mInitList.Nodup := by decide
  intro t ht1 ht2
  exact canSum_sound mInitList t hnd (checkCanSumRange_sound mInitList 39 59 hchk t ht1 (by omega))

private def checkTailStep (R : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => Nat.ble d (R - 39 + 1) && checkTailStep (R + d) ds

private lemma covers_append_tail (A : Finset ℕ) (R : ℕ) :
    ∀ (l : List ℕ), Covers A 39 R → 39 ≤ R → l.Nodup →
      (∀ x ∈ l, x ∉ A) → checkTailStep R l = true →
      Covers (A ∪ l.toFinset) 39 (R + l.sum)
  | [], hc, _, _, _, _ => by simpa using hc
  | d :: ds, hc, hR, hnd, hdisj, hchk => by
    rw [List.nodup_cons] at hnd
    simp only [checkTailStep, Bool.and_eq_true, Nat.ble_eq] at hchk
    have hdA : d ∉ A := hdisj d (List.mem_cons_self ..)
    have hc1 : Covers (insert d A) 39 (R + d) := covers_insert hc hdA hchk.1 hR
    have hdisj1 : ∀ x ∈ ds, x ∉ insert d A := by
      intro x hx hm
      rw [mem_insert] at hm
      rcases hm with rfl | hxA
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem d hx) hxA
    have ih := covers_append_tail (insert d A) (R + d) ds hc1 (by omega) hnd.2 hdisj1 hchk.2
    have hunion : insert d A ∪ ds.toFinset = A ∪ (d :: ds).toFinset := by
      ext x; simp [_root_.or_left_comm]
    rw [hunion] at ih
    simpa [List.sum_cons, Nat.add_assoc] using ih

private def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictSorted (b :: rest)

private lemma isStrictSorted_pairwise :
    ∀ l : List ℕ, isStrictSorted l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictSorted, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := isStrictSorted_pairwise (b :: rest) h.2
    rw [List.pairwise_cons]
    refine ⟨fun x hx => ?_, ih⟩
    rw [List.mem_cons] at hx
    rcases hx with rfl | hrest
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hrest)

private lemma nodup_of_strictSorted {l : List ℕ} (h : isStrictSorted l = true) : l.Nodup :=
  (isStrictSorted_pairwise l h).imp (fun hlt => Nat.ne_of_lt hlt)

private def checkAllDvdLt (m : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => Nat.beq (m % x) 0 && Nat.blt x m && checkAllDvdLt m xs

private lemma checkAllDvdLt_sound (m : ℕ) :
    ∀ l : List ℕ, checkAllDvdLt m l = true → ∀ x ∈ l, x ∣ m ∧ x < m
  | [], _, _, h => by simp at h
  | a :: as, h, x, hx => by
    simp only [checkAllDvdLt, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    rw [List.mem_cons] at hx
    rcases hx with rfl | hrest
    · exact ⟨Nat.dvd_of_mod_eq_zero h.1.1, h.1.2⟩
    · exact checkAllDvdLt_sound m as h.2 x hrest

private lemma mPropList_nodup : mPropList.Nodup := nodup_of_strictSorted (by rfl)

private lemma mPropList_eq_properDivisors_aux {m : ℕ} (hm : m = mVal) :
    mPropList.toFinset = m.properDivisors := by
  have hsub : mPropList.toFinset ⊆ m.properDivisors := by
    intro d hd
    rw [List.mem_toFinset] at hd
    rw [Nat.mem_properDivisors, hm]
    exact checkAllDvdLt_sound mVal mPropList rfl d hd
  have hsum_m : ∑ d ∈ m.properDivisors, d = 103353 := by
    have hfac : m = 3 * (11 * (13 * (17 * 19))) := hm.trans rfl
    have hsig : sigma 1 m = 4 * 12 * 14 * 18 * 20 := by
      rw [hfac]
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
      have s3 : sigma 1 3 = 4 := by rw [sigma_one_prime (by decide)]
      have s11 : sigma 1 11 = 12 := by rw [sigma_one_prime (by decide)]
      have s13 : sigma 1 13 = 14 := by rw [sigma_one_prime (by decide)]
      have s17 : sigma 1 17 = 18 := by rw [sigma_one_prime (by decide)]
      have s19 : sigma 1 19 = 20 := by rw [sigma_one_prime (by decide)]
      rw [s3, s11, s13, s17, s19]; ring
    have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m)
    rw [ArithmeticFunction.sigma_one_apply] at hsig
    have hm_val : m = 138567 := hm
    omega
  have hsum_list : ∑ d ∈ mPropList.toFinset, d = 103353 := by
    rw [List.sum_toFinset _ mPropList_nodup]; rfl
  have hdiff : ∑ d ∈ m.properDivisors \ mPropList.toFinset, d = 0 := by
    have hs := Finset.sum_sdiff hsub (f := fun d : ℕ => d)
    omega
  apply Finset.Subset.antisymm hsub
  intro d hd
  by_contra hnd
  have hmem : d ∈ m.properDivisors \ mPropList.toFinset := mem_sdiff.mpr ⟨hd, hnd⟩
  have hle : d ≤ ∑ x ∈ m.properDivisors \ mPropList.toFinset, x :=
    Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hmem
  have hm_pos : 0 < m := by rw [hm]; decide
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd).1 hm_pos
  omega

private lemma mPropList_eq_properDivisors : mPropList.toFinset = mVal.properDivisors :=
  mPropList_eq_properDivisors_aux rfl

private lemma covers_mVal : Covers mVal.properDivisors 39 103314 := by
  have hchk : checkTailStep 97 mTailList = true := rfl
  have hnd : mTailList.Nodup := nodup_of_strictSorted (by rfl)
  have hdisj : ∀ x ∈ mTailList, x ∉ mInitList.toFinset := by
    intro x hx hm
    rw [List.mem_toFinset] at hm
    have hge : 51 ≤ x := by
      have h1 : mTailList.Pairwise (· < ·) := isStrictSorted_pairwise mTailList rfl
      cases hx with
      | head => exact le_refl 51
      | tail _ hrest => exact le_of_lt ((List.pairwise_cons.mp h1).1 x hrest)
    have hle : x ≤ 39 := by
      have h2 : ∀ y ∈ mInitList, y ≤ 39 := by decide
      exact h2 x hm
    omega
  have hc := covers_append_tail mInitList.toFinset 97 mTailList covers_mInit (by omega) hnd hdisj hchk
  have heq : mInitList.toFinset ∪ mTailList.toFinset = mVal.properDivisors := by
    rw [← mPropList_eq_properDivisors]
    ext x; simp [mPropList]
  have hsum : mTailList.sum = 103217 := rfl
  rw [heq, hsum] at hc
  exact hc

private def checkPrefixGap (lo psum hi : ℕ) : List ℕ → Bool
  | [] => if Nat.ble lo hi then Nat.ble (hi + 26) psum else true
  | d :: ds =>
      let ok :=
        if Nat.ble lo hi then
          let top := if Nat.ble d hi then d else hi
          Nat.ble (top + 26) psum
        else true
      ok && checkPrefixGap (d + 1) (psum + d) hi ds

private lemma checkPrefixGap_sound (hi : ℕ) :
    ∀ (ds : List ℕ) (lo psum : ℕ) (pref : List ℕ),
      (∀ y ∈ pref, y < lo) → pref.sum = psum →
      (∀ x ∈ pref, ∀ y ∈ ds, x < y) → ds.Pairwise (· < ·) →
      checkPrefixGap lo psum hi ds = true →
      ∀ x, lo ≤ x → x ≤ hi →
        x + 26 ≤ ((pref ++ ds).filter (· < x)).sum
  | [], lo, psum, pref, hlt, hsum, _, _, hchk, x, hlo, hhi => by
    simp only [checkPrefixGap, Nat.ble_eq.mpr (le_trans hlo hhi), ↓reduceIte, Nat.ble_eq] at hchk
    have hfilt : (pref ++ []).filter (· < x) = pref := by
      rw [List.append_nil, List.filter_eq_self]
      intro y hy; exact decide_eq_true (lt_of_lt_of_le (hlt y hy) hlo)
    rw [hfilt, hsum]; omega
  | d :: ds, lo, psum, pref, hlt, hsum, hsep, hpw, hchk, x, hlo, hhi => by
    simp only [checkPrefixGap, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    rw [List.pairwise_cons] at hpw
    by_cases hxd : x ≤ d
    · have hle_lh : Nat.ble lo hi = true := Nat.ble_eq.mpr (le_trans hlo hhi)
      rw [hle_lh] at hok; simp only [↓reduceIte] at hok
      have htop_ge : x ≤ if Nat.ble d hi then d else hi := by
        split_ifs with hdhi
        · exact hxd
        · exact hhi
      have hok' : (if Nat.ble d hi then d else hi) + 26 ≤ psum := Nat.ble_eq.mp hok
      have hsub : pref.Sublist ((pref ++ d :: ds).filter (· < x)) := by
        have h1 : pref.filter (· < x) = pref := by
          rw [List.filter_eq_self]
          intro y hy; exact decide_eq_true (lt_of_lt_of_le (hlt y hy) hlo)
        rw [List.filter_append, h1]
        exact List.sublist_append_left _ _
      have hsum_le : pref.sum ≤ ((pref ++ d :: ds).filter (· < x)).sum :=
        List.Sublist.sum_le_sum hsub (fun _ _ => Nat.zero_le _)
      omega
    · have hlo' : d + 1 ≤ x := by omega
      have hlt' : ∀ y ∈ pref ++ [d], y < d + 1 := by
        intro y hy
        rw [List.mem_append, List.mem_singleton] at hy
        rcases hy with hp | rfl
        · exact lt_trans (hsep y hp d (List.mem_cons_self ..)) (Nat.lt_succ_self d)
        · exact Nat.lt_succ_self y
      have hsep' : ∀ a ∈ pref ++ [d], ∀ b ∈ ds, a < b := by
        intro a ha b hb
        rw [List.mem_append, List.mem_singleton] at ha
        rcases ha with hp | rfl
        · exact hsep a hp b (List.mem_cons_of_mem d hb)
        · exact hpw.1 b hb
      have ih := checkPrefixGap_sound hi ds (d + 1) (psum + d) (pref ++ [d])
        hlt' (by simp [hsum]) hsep' hpw.2 hrec x hlo' hhi
      simpa [List.append_assoc] using ih

private lemma mProp_gap_up_to (x : ℕ) (h19 : 19 ≤ x) (hhi : x ≤ 46189) :
    x + 26 ≤ ∑ y ∈ mVal.properDivisors.filter (· < x), y := by
  set tail26 : List ℕ :=
    [19, 33, 39, 51, 57, 143, 187, 209, 221, 247, 323, 429, 561, 627, 663, 741, 969,
     2431, 2717, 3553, 4199, 7293, 8151, 10659, 12597, 46189]
  have hchk : checkPrefixGap 18 45 46189 tail26 = true := rfl
  have hpw : tail26.Pairwise (· < ·) := isStrictSorted_pairwise tail26 rfl
  have hsep : ∀ a ∈ ([1, 3, 11, 13, 17] : List ℕ), ∀ b ∈ tail26, a < b := by
    intro a ha b hb
    have ha_le : a ≤ 17 := by
      have : ∀ y ∈ ([1, 3, 11, 13, 17] : List ℕ), y ≤ 17 := by decide
      exact this a ha
    have hb_ge : 19 ≤ b := by
      have hb' : b ∈ 19 :: [33, 39, 51, 57, 143, 187, 209, 221, 247, 323, 429, 561, 627, 663, 741, 969,
          2431, 2717, 3553, 4199, 7293, 8151, 10659, 12597, 46189] := hb
      rw [List.mem_cons] at hb'
      rcases hb' with rfl | hrest
      · exact le_refl 19
      · exact le_of_lt ((List.pairwise_cons.mp hpw).1 b hrest)
    omega
  have hbound := checkPrefixGap_sound 46189 tail26 18 45 [1, 3, 11, 13, 17]
    (by decide) rfl hsep hpw hchk x (by omega) hhi
  have heq_list : [1, 3, 11, 13, 17] ++ tail26 = mPropList := rfl
  rw [heq_list] at hbound
  have hsum_eq : (mPropList.filter (· < x)).sum =
      ∑ y ∈ mVal.properDivisors.filter (· < x), y := by
    have hfilt_eq : (mPropList.filter (· < x)).toFinset = mVal.properDivisors.filter (· < x) := by
      rw [← mPropList_eq_properDivisors]; ext y; simp
    rw [← hfilt_eq, List.sum_toFinset _ (mPropList_nodup.filter _)]
    simp
  omega

private lemma mProp_all_gap (d : ℕ) (hd : d ∈ mVal.properDivisors) (h19 : 19 ≤ d) :
    d + 26 ≤ ∑ y ∈ mVal.properDivisors.filter (· < d), y := by
  have hle : d ≤ 46189 := by
    rw [Nat.mem_properDivisors] at hd
    rcases hd.1 with ⟨t, ht⟩
    have hm : mVal = 138567 := rfl
    have h3 : 3 ≤ t := by
      have hne0 : t ≠ 0 := fun h0 => by rw [h0, mul_zero] at ht; omega
      have hne1 : t ≠ 1 := fun h1 => by rw [h1, mul_one] at ht; omega
      have hne2 : t ≠ 2 := fun h2 => by rw [h2] at ht; omega
      omega
    nlinarith
  exact mProp_gap_up_to d h19 hle

private lemma covers_insert_list (S : Finset ℕ) :
    ∀ (l : List ℕ) (B : Finset ℕ),
      l.Pairwise (· < ·) →
      (∀ x ∈ l, x ∉ B) →
      (∀ x ∈ l, ∀ y ∈ S, y < x → y ∈ B ∨ y ∈ l) →
      (∀ x ∈ l, x + 77 ≤ ∑ y ∈ (B ∪ l.toFinset).filter (· < x), y ∨
                x + 77 ≤ ∑ y ∈ B, y) →
      Covers B 39 ((∑ y ∈ B, y) - 39) →
      78 ≤ ∑ y ∈ B, y →
      Covers (B ∪ l.toFinset) 39 ((∑ y ∈ B ∪ l.toFinset, y) - 39)
  | [], B, _, _, _, _, hc, _ => by simpa using hc
  | x :: xs, B, hpw, hdisj, hclosed, hgap, hc, hBsum => by
    rw [List.pairwise_cons] at hpw
    have hxB : x ∉ B := hdisj x (List.mem_cons_self ..)
    have hx_le : x ≤ ((∑ y ∈ B, y) - 39) - 39 + 1 := by
      rcases hgap x (List.mem_cons_self ..) with h1 | h2
      · have hsub : (B ∪ (x :: xs).toFinset).filter (· < x) ⊆ B := by
          intro y hy
          rw [mem_filter, mem_union, List.mem_toFinset, List.mem_cons] at hy
          rcases hy.1 with hyB | rfl | hyxs
          · exact hyB
          · omega
          · exfalso; have := hpw.1 y hyxs; omega
        have hle := Finset.sum_le_sum_of_subset hsub (f := fun z : ℕ => z)
        omega
      · omega
    have hc1 : Covers (insert x B) 39 (((∑ y ∈ B, y) - 39) + x) :=
      covers_insert hc hxB hx_le (by omega)
    have hsum1 : ∑ y ∈ insert x B, y = (∑ y ∈ B, y) + x := by
      rw [sum_insert hxB, Nat.add_comm]
    have hc1' : Covers (insert x B) 39 ((∑ y ∈ insert x B, y) - 39) := by
      rw [hsum1]; convert hc1 using 1; omega
    have hdisj' : ∀ z ∈ xs, z ∉ insert x B := by
      intro z hz hm
      rw [mem_insert] at hm
      rcases hm with rfl | hzB
      · exact Nat.ne_of_lt (hpw.1 z hz) rfl
      · exact hdisj z (List.mem_cons_of_mem x hz) hzB
    have hclosed' : ∀ z ∈ xs, ∀ y ∈ S, y < z → y ∈ insert x B ∨ y ∈ xs := by
      intro z hz y hyS hyz
      rcases hclosed z (List.mem_cons_of_mem x hz) y hyS hyz with hB | hmem
      · exact Or.inl (mem_insert_of_mem hB)
      · rw [List.mem_cons] at hmem
        rcases hmem with rfl | hxs
        · exact Or.inl (mem_insert_self y B)
        · exact Or.inr hxs
    have hunion : insert x B ∪ xs.toFinset = B ∪ (x :: xs).toFinset := by
      ext z; simp [_root_.or_left_comm]
    have hgap' : ∀ z ∈ xs, z + 77 ≤ ∑ y ∈ (insert x B ∪ xs.toFinset).filter (· < z), y ∨
        z + 77 ≤ ∑ y ∈ insert x B, y := by
      intro z hz
      rw [hunion]
      rcases hgap z (List.mem_cons_of_mem x hz) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by rw [hsum1]; omega)
    have ih := covers_insert_list S xs (insert x B) hpw.2 hdisj' hclosed' hgap' hc1' (by omega)
    rwa [hunion] at ih

private structure Good (k : ℕ) : Prop where
  hm : mVal ∣ k
  hcov : Covers k.properDivisors 39 ((∑ d ∈ k.properDivisors, d) - 39)
  hgap : ∀ d ∈ k.properDivisors, 19 ≤ d → d + 26 ≤ ∑ y ∈ k.properDivisors.filter (· < d), y

private lemma good_mVal : Good mVal := by
  refine ⟨dvd_refl mVal, ?_, mProp_all_gap⟩
  have hsum_m : ∑ d ∈ mVal.properDivisors, d = 103353 := by
    rw [← mPropList_eq_properDivisors, List.sum_toFinset _ mPropList_nodup]; rfl
  rw [hsum_m]
  exact covers_mVal

private lemma sum_properDivisors_ge_of_dvd {k : ℕ} (hk0 : 0 < k) (hm : mVal ∣ k) :
    103353 * (k / mVal) ≤ ∑ d ∈ k.properDivisors, d := by
  set r := k / mVal with hr_def
  have hkr : mVal * r = k := Nat.mul_div_cancel' hm
  have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hk0 hm) (by decide)
  have hsub : mVal.properDivisors.image (· * r) ⊆ k.properDivisors := by
    intro x hx
    rw [mem_image] at hx
    rcases hx with ⟨d, hd, rfl⟩
    rw [Nat.mem_properDivisors] at hd ⊢
    refine ⟨?_, ?_⟩
    · rcases hd.1 with ⟨t, ht⟩
      exact ⟨t, by rw [← hkr, ht]; ring⟩
    · rw [← hkr]; exact Nat.mul_lt_mul_of_pos_right hd.2 hr_pos
  have hinj : Set.InjOn (· * r) (mVal.properDivisors : Set ℕ) :=
    fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hr_pos h
  have hsum_img : ∑ x ∈ mVal.properDivisors.image (· * r), x =
      (∑ d ∈ mVal.properDivisors, d) * r := by
    rw [Finset.sum_image hinj, Finset.sum_mul]
  have hsum_m : ∑ d ∈ mVal.properDivisors, d = 103353 := by
    rw [← mPropList_eq_properDivisors, List.sum_toFinset _ mPropList_nodup]; rfl
  have hle := Finset.sum_le_sum_of_subset hsub (f := fun x : ℕ => x)
  rw [hsum_img, hsum_m] at hle
  exact hle

private lemma extra_bound_at_k {k q base : ℕ} {L : List ℕ}
    (hk0 : 0 < k) (hq : q.Prime) (hm : mVal ∣ k)
    (hLnd : L.Nodup) (hbase_pos : 0 < base)
    (hdvd_u : base ∣ k / q ^ k.factorization q)
    (hLc : ∀ c ∈ L, c ∣ base ∧ q * c < base)
    (hineq : (k + 77) * base * mVal ≤
      103353 * (k / mVal) * base * mVal + k * q * L.sum * mVal) :
    k + 77 ≤ ∑ y ∈ (k * q).properDivisors.filter (· < k), y := by
  set a := k.factorization q
  set u := k / q ^ a
  have hqa_dvd : q ^ a ∣ k := Nat.ordProj_dvd k q
  have hku : q ^ a * u = k := Nat.mul_div_cancel' hqa_dvd
  have hndvd_q : ¬ q ^ (a + 1) ∣ k := Nat.pow_succ_factorization_not_dvd (by omega) hq
  set r := u / base
  have hur : base * r = u := Nat.mul_div_cancel' hdvd_u
  have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd hk0 hqa_dvd) (Nat.pow_pos hq.pos)
  have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hu_pos hdvd_u) hbase_pos
  have hf_pos : 0 < q ^ (a + 1) * r := by
    have := hq.pos; positivity
  set E := L.toFinset.image (fun c => q ^ (a + 1) * r * c)
  have hE_sub : E ⊆ (k * q).properDivisors.filter (· < k) := by
    intro y hy
    rw [mem_image] at hy
    rcases hy with ⟨c, hc, rfl⟩
    rw [List.mem_toFinset] at hc
    rcases hLc c hc with ⟨hc_dvd, hc_lt⟩
    rw [mem_filter, Nat.mem_properDivisors]
    have hlt_k : q ^ (a + 1) * r * c < k := by
      rw [← hku, ← hur, pow_succ]
      calc q ^ a * q * r * c = (q ^ a * r) * (q * c) := by ring
        _ < (q ^ a * r) * base := Nat.mul_lt_mul_of_pos_left hc_lt (by have := hq.pos; positivity)
        _ = q ^ a * (base * r) := by ring
    refine ⟨⟨?_, lt_trans hlt_k (lt_mul_of_one_lt_right hk0 hq.one_lt)⟩, hlt_k⟩
    rcases hc_dvd with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    calc k * q = q ^ a * (base * r) * q := by rw [← hku, ← hur]
      _ = q ^ a * (c * t * r) * q := by rw [ht]
      _ = q ^ (a + 1) * r * c * t := by rw [pow_succ]; ring
  have hA_sub : k.properDivisors ⊆ (k * q).properDivisors.filter (· < k) := by
    intro y hy
    rw [mem_filter, Nat.mem_properDivisors]
    rw [Nat.mem_properDivisors] at hy
    exact ⟨⟨dvd_mul_of_dvd_left hy.1 q,
      lt_trans hy.2 (lt_mul_of_one_lt_right hk0 hq.one_lt)⟩, hy.2⟩
  have hdisj : Disjoint k.properDivisors E := by
    rw [Finset.disjoint_left]
    intro y hyA hyE
    rw [mem_image] at hyE
    rcases hyE with ⟨c, _, rfl⟩
    rw [Nat.mem_properDivisors] at hyA
    exact hndvd_q (dvd_trans ⟨r * c, by ring⟩ hyA.1)
  have hsum_union : ∑ y ∈ k.properDivisors ∪ E, y ≤
      ∑ y ∈ (k * q).properDivisors.filter (· < k), y :=
    Finset.sum_le_sum_of_subset (union_subset hA_sub hE_sub)
  rw [Finset.sum_union hdisj] at hsum_union
  have hsumE : ∑ y ∈ E, y = q ^ (a + 1) * r * L.sum := by
    rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hf_pos h),
        ← Finset.mul_sum, List.sum_toFinset _ hLnd]
    simp
  have hsumE_base : (∑ y ∈ E, y) * base = k * q * L.sum := by
    rw [hsumE, ← hku, ← hur, pow_succ]; ring
  have hsumA := sum_properDivisors_ge_of_dvd hk0 hm
  have hbm_pos : 0 < base * mVal := Nat.mul_pos hbase_pos (by decide : 0 < mVal)
  have hfinal : (k + 77) * (base * mVal) ≤
      (∑ y ∈ (k * q).properDivisors.filter (· < k), y) * (base * mVal) := by
    calc (k + 77) * (base * mVal)
        = (k + 77) * base * mVal := by ring
      _ ≤ 103353 * (k / mVal) * base * mVal + k * q * L.sum * mVal := hineq
      _ = 103353 * (k / mVal) * base * mVal + (∑ y ∈ E, y) * base * mVal := by rw [hsumE_base]
      _ ≤ (∑ y ∈ k.properDivisors, y) * base * mVal + (∑ y ∈ E, y) * base * mVal := by
          have := Nat.mul_le_mul_right (base * mVal) hsumA
          linarith
      _ = ((∑ y ∈ k.properDivisors, y) + ∑ y ∈ E, y) * (base * mVal) := by ring
      _ ≤ (∑ y ∈ (k * q).properDivisors.filter (· < k), y) * (base * mVal) :=
          Nat.mul_le_mul_right _ hsum_union
  exact Nat.le_of_mul_le_mul_right hfinal hbm_pos

private lemma dvd_div_pow_factorization_of_coprime {k q b : ℕ}
    (hb : b ∣ k) (hcop : Nat.Coprime b q) :
    b ∣ k / q ^ k.factorization q := by
  have hqa : q ^ k.factorization q ∣ k := Nat.ordProj_dvd k q
  have hcop_pow : Nat.Coprime b (q ^ k.factorization q) := hcop.pow_right _
  have hmul : b * q ^ k.factorization q ∣ k := hcop_pow.mul_dvd_of_dvd_of_dvd hb hqa
  rcases hmul with ⟨t, ht⟩
  have hpos : 0 < q ^ k.factorization q := by
    by_cases hq0 : q = 0
    · subst hq0; simp
    · exact Nat.pow_pos (Nat.pos_of_ne_zero hq0)
  refine ⟨t, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc q ^ k.factorization q * (k / q ^ k.factorization q)
      = k := Nat.mul_div_cancel' hqa
    _ = b * q ^ k.factorization q * t := ht
    _ = q ^ k.factorization q * (b * t) := by ring

private def checkAllDvdMulLt (base mult : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => Nat.beq (base % x) 0 && Nat.blt (mult * x) base && checkAllDvdMulLt base mult xs

private lemma checkAllDvdMulLt_sound (base mult : ℕ) :
    ∀ l : List ℕ, checkAllDvdMulLt base mult l = true → ∀ x ∈ l, x ∣ base ∧ mult * x < base
  | [], _, _, h => by simp at h
  | a :: as, h, x, hx => by
    simp only [checkAllDvdMulLt, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    rw [List.mem_cons] at hx
    rcases hx with rfl | hrest
    · exact ⟨Nat.dvd_of_mod_eq_zero h.1.1, h.1.2⟩
    · exact checkAllDvdMulLt_sound base mult as h.2 x hrest

private lemma bound_at_k {k q : ℕ} (hk0 : 0 < k) (hm : mVal ∣ k)
    (hq : q.Prime) (hq11 : 11 ≤ q) (hq324 : q ≤ 324) :
    k + 77 ≤ ∑ y ∈ (k * q).properDivisors.filter (· < k), y := by
  have hk_ge : 138567 ≤ k := Nat.le_of_dvd hk0 hm
  have hkr : 138567 * (k / mVal) = k := Nat.mul_div_cancel' hm
  by_cases h11 : q = 11
  · subst h11
    refine extra_bound_at_k hk0 hq hm
      (nodup_of_strictSorted (l := [1, 3, 13, 17, 19, 39, 51, 57, 221, 247, 323, 663, 741, 969]) rfl)
      (by omega : 0 < 12597)
      (dvd_div_pow_factorization_of_coprime (dvd_trans (by decide : 12597 ∣ mVal) hm) (by decide))
      (checkAllDvdMulLt_sound 12597 11 _ rfl) ?_
    have hsumL : [1, 3, 13, 17, 19, 39, 51, 57, 221, 247, 323, 663, 741, 969].sum = 3364 := rfl
    have hm_eq : mVal = 138567 := rfl
    rw [hsumL, hm_eq] at *; omega
  · by_cases h13 : q = 13
    · subst h13
      refine extra_bound_at_k hk0 hq hm
        (nodup_of_strictSorted (l := [1, 3, 11, 17, 19, 33, 51, 57, 187, 209, 323, 561, 627]) rfl)
        (by omega : 0 < 10659)
        (dvd_div_pow_factorization_of_coprime (dvd_trans (by decide : 10659 ∣ mVal) hm) (by decide))
        (checkAllDvdMulLt_sound 10659 13 _ rfl) ?_
      have hsumL : [1, 3, 11, 17, 19, 33, 51, 57, 187, 209, 323, 561, 627].sum = 2099 := rfl
      have hm_eq : mVal = 138567 := rfl
      rw [hsumL, hm_eq] at *; omega
    · by_cases h17 : q = 17
      · subst h17
        refine extra_bound_at_k hk0 hq hm
          (nodup_of_strictSorted (l := [1, 3, 11, 13, 19, 33, 39, 57, 143, 209, 247, 429]) rfl)
          (by omega : 0 < 8151)
          (dvd_div_pow_factorization_of_coprime (dvd_trans (by decide : 8151 ∣ mVal) hm) (by decide))
          (checkAllDvdMulLt_sound 8151 17 _ rfl) ?_
        have hsumL : [1, 3, 11, 13, 19, 33, 39, 57, 143, 209, 247, 429].sum = 1204 := rfl
        have hm_eq : mVal = 138567 := rfl
        rw [hsumL, hm_eq] at *; omega
      · by_cases h19 : q = 19
        · subst h19
          refine extra_bound_at_k hk0 hq hm
            (nodup_of_strictSorted (l := [1, 3, 11, 13, 17, 33, 39, 51, 143, 187, 221]) rfl)
            (by omega : 0 < 7293)
            (dvd_div_pow_factorization_of_coprime (dvd_trans (by decide : 7293 ∣ mVal) hm) (by decide))
            (checkAllDvdMulLt_sound 7293 19 _ rfl) ?_
          have hsumL : [1, 3, 11, 13, 17, 33, 39, 51, 143, 187, 221].sum = 719 := rfl
          have hm_eq : mVal = 138567 := rfl
          rw [hsumL, hm_eq] at *; omega
        · have hq23 : 23 ≤ q := by
            by_contra hlt
            have hlt' : q < 23 := by omega
            have h2 := prime_mod_ne_zero hq (by decide : Nat.Prime 2) (by omega)
            have h3 := prime_mod_ne_zero hq (by decide : Nat.Prime 3) (by omega)
            have h5 := prime_mod_ne_zero hq (by decide : Nat.Prime 5) (by omega)
            have h7 := prime_mod_ne_zero hq (by decide : Nat.Prime 7) (by omega)
            interval_cases q <;> omega
          have hcop_m : Nat.Coprime mVal q := by
            have hfac : mVal = 3 * (11 * (13 * (17 * 19))) := rfl
            rw [hfac]
            have c3 : Nat.Coprime 3 q := (Nat.coprime_primes (by decide) hq).2 (by omega)
            have c11 : Nat.Coprime 11 q := (Nat.coprime_primes (by decide) hq).2 (by omega)
            have c13 : Nat.Coprime 13 q := (Nat.coprime_primes (by decide) hq).2 (by omega)
            have c17 : Nat.Coprime 17 q := (Nat.coprime_primes (by decide) hq).2 (by omega)
            have c19 : Nat.Coprime 19 q := (Nat.coprime_primes (by decide) hq).2 (by omega)
            exact c3.mul_left (c11.mul_left (c13.mul_left (c17.mul_left c19)))
          set Lbig : List ℕ := [1, 3, 11, 13, 17, 19, 33, 39, 51, 57, 143, 187, 209, 221, 247, 323]
          refine extra_bound_at_k hk0 hq hm (nodup_of_strictSorted (l := Lbig) rfl) (by decide : 0 < mVal)
            (dvd_div_pow_factorization_of_coprime hm hcop_m) ?_ ?_
          · intro c hc
            rcases checkAllDvdMulLt_sound mVal 324 Lbig rfl c hc with ⟨hdvd, hlt⟩
            exact ⟨hdvd, lt_of_le_of_lt (Nat.mul_le_mul_right c hq324) hlt⟩
          · have hsumL : Lbig.sum = 1574 := rfl
            have hm_eq : mVal = 138567 := rfl
            have hkq : k * 23 ≤ k * q := Nat.mul_le_mul_left k hq23
            rw [hsumL, hm_eq] at *; omega

private lemma good_mul_prime {k q : ℕ} (hk : Good k) (hk0 : 0 < k)
    (hq : q.Prime) (hq11 : 11 ≤ q) (hq324 : q ≤ 324) : Good (k * q) := by
  have hsubA : k.properDivisors ⊆ (k * q).properDivisors := by
    intro d hd
    rw [Nat.mem_properDivisors] at hd ⊢
    exact ⟨dvd_mul_of_dvd_left hd.1 q, lt_trans hd.2 (lt_mul_of_one_lt_right hk0 hq.one_lt)⟩
  have hsumA_ge : 103353 ≤ ∑ y ∈ k.properDivisors, y := by
    have h1 := sum_properDivisors_ge_of_dvd hk0 hk.hm
    have hge : 1 ≤ k / mVal := Nat.div_pos (Nat.le_of_dvd hk0 hk.hm) (by decide)
    nlinarith
  have hnew_gap : ∀ x ∈ (k * q).properDivisors \ k.properDivisors,
      (x + 77 ≤ ∑ y ∈ (k * q).properDivisors.filter (· < x), y ∨
       x + 77 ≤ ∑ y ∈ k.properDivisors, y) ∧
      (19 ≤ x → x + 26 ≤ ∑ y ∈ (k * q).properDivisors.filter (· < x), y) := by
    intro x hx
    rw [mem_sdiff, Nat.mem_properDivisors] at hx
    rcases hx with ⟨⟨hdvd, hlt⟩, hnotA⟩
    by_cases hqx : q ∣ x
    · rcases hqx with ⟨d, rfl⟩
      have hdk : d ∈ k.properDivisors := by
        rw [Nat.mem_properDivisors]
        refine ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa [mul_comm] using hdvd), ?_⟩
        exact Nat.lt_of_mul_lt_mul_left (a := q) (by rwa [mul_comm k q] at hlt)
      by_cases hd19 : 19 ≤ d
      · have himg_sub : (k.properDivisors.filter (· < d)).image (q * ·) ⊆
            (k * q).properDivisors.filter (· < q * d) := by
          intro z hz
          rw [mem_image] at hz; rcases hz with ⟨y, hy, rfl⟩
          rw [mem_filter, Nat.mem_properDivisors] at hy ⊢
          refine ⟨⟨?_, ?_⟩, Nat.mul_lt_mul_of_pos_left hy.2 hq.pos⟩
          · rcases hy.1.1 with ⟨t, ht⟩
            exact ⟨t, by rw [ht]; ring⟩
          · rw [mul_comm k q]; exact Nat.mul_lt_mul_of_pos_left hy.1.2 hq.pos
        have hinj : Set.InjOn (q * ·) ((k.properDivisors.filter (· < d)) : Set ℕ) :=
          fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h
        have hsum_img : ∑ z ∈ (k.properDivisors.filter (· < d)).image (q * ·), z =
            q * ∑ y ∈ k.properDivisors.filter (· < d), y := by
          rw [Finset.sum_image hinj, ← Finset.mul_sum]
        have hle := Finset.sum_le_sum_of_subset himg_sub (f := fun z : ℕ => z)
        rw [hsum_img] at hle
        have hg := hk.hgap d hdk hd19
        have hbound : q * d + 77 ≤ ∑ y ∈ (k * q).properDivisors.filter (· < q * d), y := by
          have : q * (d + 26) ≤ q * ∑ y ∈ k.properDivisors.filter (· < d), y :=
            Nat.mul_le_mul_left q hg
          nlinarith
        exact ⟨Or.inl hbound, fun _ => by omega⟩
      · have hle_x : q * d ≤ 5832 := by nlinarith
        refine ⟨Or.inr (by omega), fun h19 => ?_⟩
        have hm_sub : mVal.properDivisors.filter (· < q * d) ⊆
            (k * q).properDivisors.filter (· < q * d) := by
          intro y hy
          rw [mem_filter, Nat.mem_properDivisors] at hy ⊢
          have hk_le : mVal ≤ k := Nat.le_of_dvd hk0 hk.hm
          exact ⟨⟨dvd_mul_of_dvd_left (dvd_trans hy.1.1 hk.hm) q,
            lt_of_lt_of_le hy.1.2 (le_trans hk_le (Nat.le_mul_of_pos_right k hq.pos))⟩, hy.2⟩
        have hle := Finset.sum_le_sum_of_subset hm_sub (f := fun z : ℕ => z)
        have hmg := mProp_gap_up_to (q * d) h19 (by omega)
        omega
    · have hcop : Nat.Coprime x q := (hq.coprime_iff_not_dvd.mpr hqx).symm
      have hxk : x ∣ k := hcop.dvd_of_dvd_mul_right hdvd
      have hx_eq : x = k := by
        have hle : x ≤ k := Nat.le_of_dvd hk0 hxk
        by_contra hne
        exact hnotA (Nat.mem_properDivisors.mpr ⟨hxk, lt_of_le_of_ne hle hne⟩)
      subst hx_eq
      have hbk := bound_at_k hk0 hk.hm hq hq11 hq324
      exact ⟨Or.inl hbk, fun _ => by omega⟩
  refine ⟨dvd_mul_of_dvd_left hk.hm q, ?_, ?_⟩
  · set S := (k * q).properDivisors \ k.properDivisors
    set l := S.sort (· ≤ ·)
    have hl_toFinset : l.toFinset = S := by
      ext z; simp [l, Finset.mem_sort]
    have hA_union : k.properDivisors ∪ l.toFinset = (k * q).properDivisors := by
      rw [hl_toFinset, Finset.union_sdiff_of_subset hsubA]
    have hpw : l.Pairwise (· < ·) := by
      have h1 : l.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
      have h2 : l.Nodup := S.sort_nodup (· ≤ ·)
      exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
        lt_of_le_of_ne (List.pairwise_iff_getElem.mp h1 i j hi hj hij)
          (List.pairwise_iff_getElem.mp h2 i j hi hj hij))
    have hcov := covers_insert_list (k * q).properDivisors l k.properDivisors hpw
      (fun x hx => by
        rw [← List.mem_toFinset, hl_toFinset, mem_sdiff] at hx; exact hx.2)
      (fun x _ y hy _ => by
        by_cases hyA : y ∈ k.properDivisors
        · exact Or.inl hyA
        · exact Or.inr (by rw [← List.mem_toFinset, hl_toFinset, mem_sdiff]; exact ⟨hy, hyA⟩))
      (fun x hx => by
        rw [hA_union]
        rw [← List.mem_toFinset, hl_toFinset] at hx
        exact (hnew_gap x hx).1)
      hk.hcov (by omega)
    rwa [hA_union] at hcov
  · intro d hd h19
    by_cases hdA : d ∈ k.properDivisors
    · have hfsub : k.properDivisors.filter (· < d) ⊆ (k * q).properDivisors.filter (· < d) :=
        Finset.filter_subset_filter _ hsubA
      exact le_trans (hk.hgap d hdA h19) (Finset.sum_le_sum_of_subset hfsub)
    · exact (hnew_gap d (mem_sdiff.mpr ⟨hd, hdA⟩)).2 h19

private lemma good_mul_factor : ∀ r : ℕ, 0 < r →
    (∀ q, q.Prime → q ∣ r → 11 ≤ q ∧ q ≤ 324) → Good (mVal * r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr hpr
    by_cases hr1 : r = 1
    · subst hr1; simpa using good_mVal
    · have hge2 : 2 ≤ r := by omega
      let q := r.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqdvd : q ∣ r := Nat.minFac_dvd r
      rcases hpr q hq hqdvd with ⟨hq11, hq324⟩
      set r' := r / q
      have hrr' : r' * q = r := by rw [mul_comm]; exact Nat.mul_div_cancel' hqdvd
      have hr'_pos : 0 < r' := Nat.div_pos (Nat.le_of_dvd hr hqdvd) hq.pos
      have hr'_lt : r' < r := Nat.div_lt_self hr hq.one_lt
      have hgood' : Good (mVal * r') :=
        ih r' hr'_lt hr'_pos (fun p hp hpd => hpr p hp (dvd_trans hpd ⟨q, hrr'.symm⟩))
      have hm_pos : 0 < mVal * r' := Nat.mul_pos (by decide : 0 < mVal) hr'_pos
      have hstep := good_mul_prime hgood' hm_pos hq hq11 hq324
      rwa [mul_assoc, hrr'] at hstep

private lemma pseudoperfect_of_good_excess {n : ℕ} (hn0 : 0 < n) (hg : Good n)
    (hE : 39 ≤ sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [← ArithmeticFunction.sigma_one_apply] at hdiv
  have hle_R : n ≤ (∑ d ∈ n.properDivisors, d) - 39 := by omega
  have h39_le : 39 ≤ n := by
    have : 138567 ≤ n := Nat.le_of_dvd hn0 hg.hm
    omega
  rcases hg.hcov n h39_le hle_R with ⟨T, hTsub, hTsum⟩
  exact ⟨hn0, T, hTsub, hTsum⟩

private lemma pseudoperfect_of_excess_subset {n : ℕ} (hn0 : 0 < n) (hab : n.Abundant)
    (T : Finset ℕ) (hTsub : T ⊆ n.properDivisors) (hTsum : ∑ d ∈ T, d = sigma 1 n - 2 * n) :
    n.Pseudoperfect := by
  have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [← ArithmeticFunction.sigma_one_apply] at hdiv
  have hgt : 2 * n < sigma 1 n := abundant_sigma_gt hab
  refine ⟨hn0, n.properDivisors \ T, sdiff_subset, ?_⟩
  have hsd := Finset.sum_sdiff hTsub (f := fun d : ℕ => d)
  omega

private lemma excess_mod_four {n : ℕ} (hodd : Odd n) (hv3 : n.factorization 3 = 1)
    (hab : n.Abundant) : (sigma 1 n - 2 * n) % 4 = 2 := by
  have hgt := abundant_sigma_gt hab
  have h3dvd : 3 ∣ n := by
    have h1 : 3 ^ 1 ∣ n := by rw [← hv3]; exact Nat.ordProj_dvd n 3
    simpa using h1
  set u := n / 3
  have hnu : 3 * u = n := Nat.mul_div_cancel' h3dvd
  have hcop : Nat.Coprime 3 u := by
    have hndvd : ¬ 3 ^ 2 ∣ n := by
      have hne : n ≠ 0 := by rcases hodd with ⟨k, rfl⟩; omega
      simpa [hv3] using Nat.pow_succ_factorization_not_dvd hne (by decide : Nat.Prime 3)
    refine (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).2 ?_
    intro h3u
    rcases h3u with ⟨t, ht⟩
    exact hndvd ⟨t, by rw [← hnu, ht]; ring⟩
  have hsig : sigma 1 n = 4 * sigma 1 u := by
    rw [← hnu, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
    have s3 : sigma 1 3 = 4 := by rw [sigma_one_prime (by decide)]
    rw [s3]
  rcases hodd with ⟨k, hk⟩
  omega

private def limit21 : ℕ := 10 ^ 21

private def checkE8 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, b, sb, E, p8, q8, sq8 =>
      let n := b * q8
      if Nat.ble limit21 n then true
      else
        if Nat.beq (sb * sq8) (2 * n + E) then false
        else checkE8 fuel b sb E p8 (q8 * p8) (sq8 * p8 + 1)

private def isCandPrime (p : ℕ) : Bool :=
  !Nat.beq (p % 2) 0 && !Nat.beq (p % 3) 0 && !Nat.beq (p % 5) 0 && !Nat.beq (p % 7) 0

private def checkP8Loop (b sb E : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | steps + 1, p8 =>
      let ok := if isCandPrime p8 then checkE8 20 b sb E p8 p8 (p8 + 1) else true
      ok && checkP8Loop b sb E steps (p8 + 1)

private def hasBad (sq : ℕ) : List ℕ → Bool
  | [] => false
  | q :: qs => Nat.beq (sq % q) 0 || hasBad sq qs

private def makeBad (E : ℕ) : List ℕ → List ℕ
  | [] => []
  | q :: qs => if Nat.beq (E % q) 0 then makeBad E qs else q :: makeBad E qs

private def checkLeaf (E p8min b sb : ℕ) : Bool :=
  if Nat.ble (2 * b) sb then true
  else
    let D := 2 * b - sb
    if Nat.ble (2 * b) (D * p8min) then true
    else
      let hi0 := (2 * b - 1) / D
      let hi := if Nat.ble hi0 324 then hi0 else 324
      let lo0 := if Nat.ble sb E then p8min else (sb - E + D - 1) / D
      let lo := if Nat.ble p8min lo0 then lo0 else p8min
      if Nat.blt hi lo then true
      else checkP8Loop b sb E (hi - lo + 1) lo

private def checkExp (p remMin : ℕ) (bad : List ℕ) (cont : ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, b, sb, q, sq =>
      let b' := b * q
      if Nat.ble limit21 (b' * remMin) then true
      else
        let ok :=
          if hasBad sq bad then true
          else
            let sb' := sb * sq
            if Nat.ble (2 * b') sb' then true
            else cont b' sb'
        ok && checkExp p remMin bad cont fuel b sb (q * p) (sq * p + 1)

private def prodList : List ℕ → ℕ
  | [] => 1
  | p :: ps => p * prodList ps

private def prodPred : List ℕ → ℕ
  | [] => 1
  | p :: ps => (p - 1) * prodPred ps

private def checkDFS (E p8min : ℕ) (bad : List ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], b, sb => checkLeaf E p8min b sb
  | p :: ps, b, sb =>
      let remN := prodList (p :: ps) * p8min
      let remD := prodPred (p :: ps) * (p8min - 1)
      if Nat.ble (sb * remN) (2 * b * remD) then true
      else
        let remMin := prodList ps * p8min
        checkExp p remMin bad (checkDFS E p8min bad ps) 25 b sb p (p + 1)

private def smallCases : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(2, 23, 29, 31, 37), (2, 23, 29, 37, 41), (2, 23, 29, 41, 43), (2, 23, 29, 43, 47),
   (2, 23, 29, 47, 53), (2, 23, 29, 53, 59), (2, 23, 31, 37, 41), (2, 23, 31, 41, 43),
   (2, 23, 31, 43, 47), (2, 23, 31, 47, 53), (2, 23, 37, 41, 43), (2, 23, 37, 43, 47),
   (2, 29, 31, 37, 41), (2, 29, 31, 41, 43),
   (6, 23, 29, 31, 37), (6, 23, 29, 37, 41), (6, 23, 29, 41, 43), (6, 23, 29, 43, 47),
   (6, 23, 29, 47, 53), (6, 23, 29, 53, 59), (6, 23, 31, 37, 41), (6, 23, 31, 41, 43),
   (6, 23, 31, 43, 47), (6, 23, 31, 47, 53), (6, 23, 37, 41, 43), (6, 23, 37, 43, 47),
   (6, 29, 31, 37, 41), (6, 29, 31, 41, 43),
   (10, 23, 29, 31, 37), (10, 23, 29, 37, 41), (10, 23, 29, 41, 43), (10, 23, 29, 43, 47),
   (10, 23, 29, 47, 53), (10, 23, 29, 53, 59), (10, 23, 31, 37, 41), (10, 23, 31, 41, 43),
   (10, 23, 31, 43, 47), (10, 23, 31, 47, 53), (10, 23, 37, 41, 43), (10, 23, 37, 43, 47),
   (10, 29, 31, 37, 41), (10, 29, 31, 41, 43),
   (26, 29, 31, 37, 41), (26, 29, 31, 41, 43),
   (38, 29, 31, 37, 41), (38, 29, 31, 41, 43)]

private def checkAllSmallCases : List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (E, p5, p6, p7, p8min) :: rest =>
      let bad := makeBad E [3, 11, 13, 17, 19, p5, p6, p7]
      checkDFS E p8min bad [11, 13, 17, 19, p5, p6, p7] 3 4 && checkAllSmallCases rest

private lemma checkAllSmallCases_ok : checkAllSmallCases smallCases = true := rfl

private lemma sigma_prime_pow_succ {p k : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ (k + 1)) = sigma 1 (p ^ k) * p + 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,
      ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, _root_.pow_succ', ← Finset.mul_sum]
  ring

private lemma sigma_prime_pow_ge_two_terms {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p ^ e + p ^ (e - 1) ≤ sigma 1 (p ^ e) := by
  cases e with
  | zero => omega
  | succ k =>
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    simp only [Nat.add_sub_cancel]
    have hsub : ({k, k + 1} : Finset ℕ) ⊆ range (k + 1 + 1) := by
      intro x hx
      simp only [mem_insert, mem_singleton, mem_range] at hx ⊢
      omega
    have hle := Finset.sum_le_sum_of_subset hsub (f := fun i => p ^ i)
    have hne : k ≠ k + 1 := by omega
    rw [sum_pair hne] at hle
    omega

private lemma checkE8_sound {b sb E p8 : ℕ} (hp8 : p8.Prime) :
    ∀ (fuel k : ℕ), checkE8 fuel b sb E p8 (p8 ^ k) (sigma 1 (p8 ^ k)) = true →
      ∀ e, k ≤ e → b * p8 ^ e < limit21 →
        sb * sigma 1 (p8 ^ e) ≠ 2 * (b * p8 ^ e) + E
  | 0, _, h, _, _, _ => by simp [checkE8] at h
  | fuel + 1, k, h, e, hke, hlt => by
    simp only [checkE8] at h
    by_cases hlim : limit21 ≤ b * p8 ^ k
    · have hpow : p8 ^ k ≤ p8 ^ e := Nat.pow_le_pow_right hp8.pos hke
      have hge : b * p8 ^ k ≤ b * p8 ^ e := Nat.mul_le_mul_left b hpow
      omega
    · have hble : Nat.ble limit21 (b * p8 ^ k) = false := by
        cases hc : Nat.ble limit21 (b * p8 ^ k)
        · rfl
        · exfalso; exact hlim (Nat.ble_eq.mp hc)
      rw [hble] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hbeq : sb * sigma 1 (p8 ^ k) = 2 * (b * p8 ^ k) + E
      · rw [Nat.beq_eq.mpr hbeq] at h; simp at h
      · have hbf : Nat.beq (sb * sigma 1 (p8 ^ k)) (2 * (b * p8 ^ k) + E) = false := by
          cases hc : Nat.beq (sb * sigma 1 (p8 ^ k)) (2 * (b * p8 ^ k) + E)
          · rfl
          · exfalso; exact hbeq (Nat.beq_eq.mp hc)
        rw [hbf] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases hek : e = k
        · subst hek; exact hbeq
        · have hrec : checkE8 fuel b sb E p8 (p8 ^ (k + 1)) (sigma 1 (p8 ^ (k + 1))) = true := by
            rw [sigma_prime_pow_succ hp8, pow_succ]; exact h
          exact checkE8_sound hp8 fuel (k + 1) hrec e (by omega) hlt

private lemma checkP8Loop_sound {b sb E : ℕ} :
    ∀ (steps start : ℕ), checkP8Loop b sb E steps start = true →
      ∀ p8, start ≤ p8 → p8 < start + steps → p8.Prime → 11 ≤ p8 →
        ∀ e, 1 ≤ e → b * p8 ^ e < limit21 →
          sb * sigma 1 (p8 ^ e) ≠ 2 * (b * p8 ^ e) + E
  | 0, _, _, _, h1, h2, _, _, _, _, _ => by omega
  | steps + 1, start, h, p8, h1, h2, hp8, hp8_11, e, he, hlt => by
    simp only [checkP8Loop, Bool.and_eq_true] at h
    by_cases heq : p8 = start
    · subst heq
      have hcand : isCandPrime p8 = true := by
        have h2m := prime_mod_ne_zero hp8 (by decide : Nat.Prime 2) (by omega)
        have h3m := prime_mod_ne_zero hp8 (by decide : Nat.Prime 3) (by omega)
        have h5m := prime_mod_ne_zero hp8 (by decide : Nat.Prime 5) (by omega)
        have h7m := prime_mod_ne_zero hp8 (by decide : Nat.Prime 7) (by omega)
        have hne_b : ∀ a : ℕ, a ≠ 0 → (!Nat.beq a 0) = true := by
          intro a ha
          cases hc : Nat.beq a 0
          · rfl
          · exfalso; exact ha (Nat.beq_eq.mp hc)
        simp only [isCandPrime, Bool.and_eq_true]
        exact ⟨⟨⟨hne_b _ h2m, hne_b _ h3m⟩, hne_b _ h5m⟩, hne_b _ h7m⟩
      have h1' := h.1
      rw [hcand, if_pos rfl] at h1'
      have hsig1 : sigma 1 (p8 ^ 1) = p8 + 1 := by
        rw [pow_one, sigma_one_prime hp8]
      have hchk : checkE8 20 b sb E p8 (p8 ^ 1) (sigma 1 (p8 ^ 1)) = true := by
        rw [hsig1, pow_one]; exact h1'
      exact checkE8_sound hp8 20 1 hchk e he hlt
    · exact checkP8Loop_sound steps (start + 1) h.2 p8 (by omega) (by omega) hp8 hp8_11 e he hlt

private lemma hasBad_eq_true_iff (sq : ℕ) :
    ∀ bad : List ℕ, hasBad sq bad = true ↔ ∃ q ∈ bad, q ∣ sq
  | [] => by simp [hasBad]
  | q :: qs => by
    simp only [hasBad, Bool.or_eq_true, Nat.beq_eq, List.mem_cons, exists_eq_or_imp]
    rw [hasBad_eq_true_iff sq qs]
    exact ⟨fun h => h.imp Nat.dvd_of_mod_eq_zero id, fun h => h.imp Nat.mod_eq_zero_of_dvd id⟩

private lemma makeBad_mem {E q : ℕ} :
    ∀ l : List ℕ, q ∈ makeBad E l → q ∈ l ∧ ¬ (q ∣ E)
  | [] => by simp [makeBad]
  | x :: xs => by
    simp only [makeBad]
    split_ifs with h
    · intro hq
      have ih := makeBad_mem xs hq
      exact ⟨List.mem_cons_of_mem x ih.1, ih.2⟩
    · intro hq
      rw [List.mem_cons] at hq
      rcases hq with rfl | hrest
      · refine ⟨List.mem_cons_self .., fun hdvd => h (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))⟩
      · have ih := makeBad_mem xs hrest
        exact ⟨List.mem_cons_of_mem x ih.1, ih.2⟩

private lemma checkLeaf_sound {E p8min b sb p8 e : ℕ}
    (hchk : checkLeaf E p8min b sb = true)
    (hsb_lt : sb < 2 * b) (hp8 : p8.Prime) (hp8_min : p8min ≤ p8) (hp8_11 : 11 ≤ p8)
    (hp8_max : p8 ≤ 324) (he : 1 ≤ e) (hlt : b * p8 ^ e < limit21) :
    sb * sigma 1 (p8 ^ e) ≠ 2 * (b * p8 ^ e) + E := by
  intro heq
  simp only [checkLeaf] at hchk
  have hble1 : Nat.ble (2 * b) sb = false := by
    cases hc : Nat.ble (2 * b) sb
    · rfl
    · exfalso; have := Nat.ble_eq.mp hc; omega
  rw [hble1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set D := 2 * b - sb
  have hD_pos : 0 < D := by omega
  have hDp8_lt : D * p8 < 2 * b := by
    have hsig_lt := sigma_prime_pow_mul_pred_lt (e := e) hp8
    have hmul : (2 * (b * p8 ^ e) + E) * (p8 - 1) < sb * (p8 ^ e * p8) := by
      rw [← heq]
      have hsb_pos : 0 < sb := by
        by_contra h0; have : sb = 0 := by omega
        rw [this, zero_mul] at heq
        have : 0 < b := by omega
        have : 0 < p8 ^ e := Nat.pow_pos hp8.pos
        nlinarith
      calc sb * sigma 1 (p8 ^ e) * (p8 - 1)
          = sb * (sigma 1 (p8 ^ e) * (p8 - 1)) := by ring
        _ < sb * (p8 ^ e * p8) := Nat.mul_lt_mul_of_pos_left hsig_lt hsb_pos
    have hp8_ge1 : 1 ≤ p8 := hp8.one_lt.le
    have hpow_pos : 0 < p8 ^ e := Nat.pow_pos hp8.pos
    have hlin : (2 * b * (p8 - 1)) * p8 ^ e < (sb * p8) * p8 ^ e := by
      have : E * (p8 - 1) ≥ 0 := Nat.zero_le _
      nlinarith
    have hlin2 : 2 * b * (p8 - 1) < sb * p8 := Nat.lt_of_mul_lt_mul_right hlin
    dsimp only [D]
    zify [hp8_ge1, hsb_lt.le] at hlin2 ⊢
    nlinarith
  have hDp8m_lt : D * p8min < 2 * b := lt_of_le_of_lt (Nat.mul_le_mul_left D hp8_min) hDp8_lt
  have hble_d : Nat.ble (2 * b) (D * p8min) = false := by
    cases hc : Nat.ble (2 * b) (D * p8min)
    · rfl
    · exfalso; have := Nat.ble_eq.mp hc; omega
  rw [hble_d] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hsb_le : sb ≤ D * p8 + E := by
    have h2t := sigma_prime_pow_ge_two_terms hp8 he
    have hmul : sb * (p8 ^ e + p8 ^ (e - 1)) ≤ 2 * (b * p8 ^ e) + E := by
      rw [← heq]; exact Nat.mul_le_mul_left sb h2t
    have hpow_eq : p8 ^ e = p8 * p8 ^ (e - 1) := by
      cases e with
      | zero => omega
      | succ k => simp [_root_.pow_succ']
    have hpos : 0 < p8 ^ (e - 1) := Nat.pow_pos hp8.pos
    have h1 : sb * p8 ^ (e - 1) ≤ (D * p8 + E) * p8 ^ (e - 1) := by
      have hE_le : E ≤ E * p8 ^ (e - 1) := Nat.le_mul_of_pos_right E hpos
      dsimp only [D]
      zify [hsb_lt.le] at hmul hpow_eq hE_le ⊢
      nlinarith
    exact Nat.le_of_mul_le_mul_right h1 hpos
  have hp8_le_hi0 : p8 ≤ (2 * b - 1) / D :=
    (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; omega)
  have hp8_le_hi : p8 ≤ if Nat.ble ((2 * b - 1) / D) 324 then (2 * b - 1) / D else 324 := by
    split_ifs <;> omega
  set lo0 := if Nat.ble sb E then p8min else (sb - E + D - 1) / D
  have hp8_ge_lo0 : lo0 ≤ p8 := by
    dsimp only [lo0]
    split_ifs with hse
    · exact hp8_min
    · have hse' : E < sb := by
        by_contra hle; exact hse (Nat.ble_eq.mpr (by omega))
      exact (Nat.div_le_iff_le_mul_add_pred hD_pos).mpr (by omega)
  have hp8_ge_lo : (if Nat.ble p8min lo0 then lo0 else p8min) ≤ p8 := by
    split_ifs
    · exact hp8_ge_lo0
    · exact hp8_min
  set hi := if Nat.ble ((2 * b - 1) / D) 324 then (2 * b - 1) / D else 324
  set lo := if Nat.ble p8min lo0 then lo0 else p8min
  have hblt : Nat.blt hi lo = false := by
    cases hc : Nat.blt hi lo
    · rfl
    · exfalso; have : hi < lo := Nat.blt_eq.mp hc; omega
  rw [hblt] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  exact checkP8Loop_sound (hi - lo + 1) lo hchk p8 hp8_ge_lo (by omega) hp8 hp8_11 e he hlt heq

private lemma checkExp_sound {p remMin : ℕ} {bad : List ℕ} {cont : ℕ → ℕ → Bool} (hp : p.Prime) :
    ∀ (fuel k b sb : ℕ), checkExp p remMin bad cont fuel b sb (p ^ k) (sigma 1 (p ^ k)) = true →
      ∀ e, k ≤ e → b * p ^ e * remMin < limit21 →
        sb * sigma 1 (p ^ e) < 2 * (b * p ^ e) →
        hasBad (sigma 1 (p ^ e)) bad = false →
        cont (b * p ^ e) (sb * sigma 1 (p ^ e)) = true
  | 0, _, _, _, h, _, _, _, _, _ => by simp [checkExp] at h
  | fuel + 1, k, b, sb, h, e, hke, hlim, hdef, hnbad => by
    simp only [checkExp] at h
    by_cases hcut : limit21 ≤ b * p ^ k * remMin
    · have hpow : p ^ k ≤ p ^ e := Nat.pow_le_pow_right hp.pos hke
      have hle : b * p ^ k * remMin ≤ b * p ^ e * remMin :=
        Nat.mul_le_mul_right remMin (Nat.mul_le_mul_left b hpow)
      omega
    · have hble1 : Nat.ble limit21 (b * p ^ k * remMin) = false := by
        cases hc : Nat.ble limit21 (b * p ^ k * remMin)
        · rfl
        · exfalso; exact hcut (Nat.ble_eq.mp hc)
      rw [hble1] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      by_cases hek : e = k
      · subst hek
        have h1 := h.1
        rw [hnbad] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        have hble2 : Nat.ble (2 * (b * p ^ e)) (sb * sigma 1 (p ^ e)) = false := by
          cases hc : Nat.ble (2 * (b * p ^ e)) (sb * sigma 1 (p ^ e))
          · rfl
          · exfalso; have := Nat.ble_eq.mp hc; omega
        rw [hble2] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        exact h1
      · have hrec : checkExp p remMin bad cont fuel b sb (p ^ (k + 1)) (sigma 1 (p ^ (k + 1))) = true := by
          rw [sigma_prime_pow_succ hp, pow_succ]; exact h.2
        exact checkExp_sound hp fuel (k + 1) b sb hrec e (by omega) hlim hdef hnbad

private def powProd (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 1
  | p :: ps => p ^ f p * powProd f ps

private def sigProd (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 1
  | p :: ps => sigma 1 (p ^ f p) * sigProd f ps

private lemma powProd_ge_prodList (f : ℕ → ℕ) :
    ∀ ps : List ℕ, (∀ p ∈ ps, 1 ≤ f p) → prodList ps ≤ powProd f ps
  | [], _ => le_refl 1
  | p :: ps, hf => by
    simp only [prodList, powProd]
    have h1 : p ≤ p ^ f p := Nat.le_self_pow (by have := hf p (List.mem_cons_self ..); omega) p
    have h2 := powProd_ge_prodList f ps (fun q hq => hf q (List.mem_cons_of_mem p hq))
    exact Nat.mul_le_mul h1 h2

private lemma deficient_sigma_lt {d : ℕ} (_hd0 : 0 < d) (hdef : d.Deficient) :
    sigma 1 d < 2 * d := by
  have hsum : ∑ x ∈ d.properDivisors, x < d := hdef
  have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
  rw [ArithmeticFunction.sigma_one_apply]
  omega

private lemma sigProd_mul_prodPred_le (f : ℕ → ℕ) :
    ∀ ps : List ℕ, (∀ p ∈ ps, p.Prime) →
      sigProd f ps * prodPred ps ≤ powProd f ps * prodList ps
  | [], _ => le_refl 1
  | p :: ps, hpr => by
    simp only [sigProd, prodPred, powProd, prodList]
    have hp : p.Prime := hpr p (List.mem_cons_self ..)
    have h1 : sigma 1 (p ^ f p) * (p - 1) ≤ p ^ f p * p := (sigma_prime_pow_mul_pred_lt hp).le
    have h2 := sigProd_mul_prodPred_le f ps (fun q hq => hpr q (List.mem_cons_of_mem p hq))
    calc sigma 1 (p ^ f p) * sigProd f ps * ((p - 1) * prodPred ps)
        = (sigma 1 (p ^ f p) * (p - 1)) * (sigProd f ps * prodPred ps) := by ring
      _ ≤ (p ^ f p * p) * (powProd f ps * prodList ps) := Nat.mul_le_mul h1 h2
      _ = p ^ f p * powProd f ps * (p * prodList ps) := by ring

private lemma sigma_p8_mul_pred_min_lt {p8min p8 e8 : ℕ} (hp8 : p8.Prime)
    (hmin_gt1 : 1 < p8min) (hmin_le : p8min ≤ p8) :
    sigma 1 (p8 ^ e8) * (p8min - 1) < p8 ^ e8 * p8min := by
  have h1 := sigma_prime_pow_mul_pred_lt (e := e8) hp8
  have h2 := prod_mono_step hmin_gt1 hmin_le
  have hm_pos : 0 < p8min - 1 := by omega
  have h3 : sigma 1 (p8 ^ e8) * (p8min - 1) * (p8 - 1) < p8 ^ e8 * p8min * (p8 - 1) := by
    calc sigma 1 (p8 ^ e8) * (p8min - 1) * (p8 - 1)
        = (sigma 1 (p8 ^ e8) * (p8 - 1)) * (p8min - 1) := by ring
      _ < (p8 ^ e8 * p8) * (p8min - 1) := Nat.mul_lt_mul_of_pos_right h1 hm_pos
      _ = p8 ^ e8 * (p8 * (p8min - 1)) := by ring
      _ ≤ p8 ^ e8 * (p8min * (p8 - 1)) := Nat.mul_le_mul_left _ h2
      _ = p8 ^ e8 * p8min * (p8 - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma prodList_pos : ∀ ps : List ℕ, (∀ p ∈ ps, 0 < p) → 0 < prodList ps
  | [], _ => by simp [prodList]
  | x :: xs, h => Nat.mul_pos (h x (List.mem_cons_self ..))
      (prodList_pos xs (fun q hq => h q (List.mem_cons_of_mem x hq)))

private lemma prodPred_pos : ∀ ps : List ℕ, (∀ p ∈ ps, 1 < p) → 0 < prodPred ps
  | [], _ => by simp [prodPred]
  | x :: xs, h => Nat.mul_pos (by have := h x (List.mem_cons_self ..); omega)
      (prodPred_pos xs (fun q hq => h q (List.mem_cons_of_mem x hq)))

private lemma sigProd_pos (f : ℕ → ℕ) : ∀ ps : List ℕ, (∀ p ∈ ps, p.Prime) → 0 < sigProd f ps
  | [], _ => by simp [sigProd]
  | x :: xs, h => by
    have hx : 0 < sigma 1 (x ^ f x) := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow (h x (List.mem_cons_self ..))]
      have hmem : 0 ∈ range (f x + 1) := by simp
      have := Finset.single_le_sum (f := fun i => x ^ i) (fun _ _ => Nat.zero_le _) hmem
      simp only [pow_zero] at this; omega
    exact Nat.mul_pos hx (sigProd_pos f xs (fun q hq => h q (List.mem_cons_of_mem x hq)))

private lemma checkDFS_sound {E p8min p8 e8 : ℕ} {bad : List ℕ} {f : ℕ → ℕ}
    (hp8 : p8.Prime) (hp8_min : p8min ≤ p8) (hmin_gt1 : 1 < p8min) (hp8_11 : 11 ≤ p8)
    (hp8_max : p8 ≤ 324) (he8 : 1 ≤ e8) :
    ∀ (ps : List ℕ) (b sb : ℕ),
      checkDFS E p8min bad ps b sb = true →
      (∀ p ∈ ps, p.Prime ∧ 1 ≤ f p ∧ hasBad (sigma 1 (p ^ f p)) bad = false) →
      (∀ (b' sb' : ℕ), b' ∣ b * powProd f ps → b' * p8 ^ e8 ≤ b * powProd f ps * p8 ^ e8 →
        sigma 1 b' = sb' → sb' < 2 * b') →
      sigma 1 b = sb → 0 < sb →
      (∀ p ∈ ps, Nat.Coprime b (p ^ f p)) →
      ps.Pairwise (fun a c => Nat.Coprime (a ^ f a) (c ^ f c)) →
      b * powProd f ps * p8 ^ e8 < limit21 →
      sb * sigProd f ps * sigma 1 (p8 ^ e8) ≠ 2 * (b * powProd f ps * p8 ^ e8) + E
  | [], b, sb, hchk, _, hdef, hsb, _, _, _, hlim => by
    simp only [checkDFS, powProd, sigProd, mul_one] at hchk hdef hlim ⊢
    have hsb_lt : sb < 2 * b := hdef b sb (dvd_refl b) (le_refl _) hsb
    exact checkLeaf_sound hchk hsb_lt hp8 hp8_min hp8_11 hp8_max he8 hlim
  | p :: ps, b, sb, hchk, hpr, hdef, hsb, hsb_pos, hcop_b, hcop_ps, hlim => by
    simp only [checkDFS] at hchk
    by_cases hrem : sb * (prodList (p :: ps) * p8min) ≤ 2 * b * (prodPred (p :: ps) * (p8min - 1))
    · intro heq
      have hsp := sigProd_mul_prodPred_le f (p :: ps) (fun q hq => (hpr q hq).1)
      have hp8_lt := sigma_p8_mul_pred_min_lt (e8 := e8) hp8 hmin_gt1 hp8_min
      have hremD_pos : 0 < prodPred (p :: ps) * (p8min - 1) :=
        Nat.mul_pos (prodPred_pos (p :: ps) (fun q hq => (hpr q hq).1.one_lt)) (by omega)
      have hsp_pos : 0 < sigProd f (p :: ps) * prodPred (p :: ps) :=
        Nat.mul_pos (sigProd_pos f (p :: ps) (fun q hq => (hpr q hq).1))
          (Nat.pos_of_mul_pos_right hremD_pos)
      have hcomb_lt :
          sigProd f (p :: ps) * sigma 1 (p8 ^ e8) * (prodPred (p :: ps) * (p8min - 1)) <
          powProd f (p :: ps) * p8 ^ e8 * (prodList (p :: ps) * p8min) := by
        have hmul1 :
            (sigProd f (p :: ps) * prodPred (p :: ps)) * (sigma 1 (p8 ^ e8) * (p8min - 1)) <
            (powProd f (p :: ps) * prodList (p :: ps)) * (p8 ^ e8 * p8min) := by
          calc (sigProd f (p :: ps) * prodPred (p :: ps)) * (sigma 1 (p8 ^ e8) * (p8min - 1))
              < (sigProd f (p :: ps) * prodPred (p :: ps)) * (p8 ^ e8 * p8min) :=
                Nat.mul_lt_mul_of_pos_left hp8_lt hsp_pos
            _ ≤ (powProd f (p :: ps) * prodList (p :: ps)) * (p8 ^ e8 * p8min) :=
                Nat.mul_le_mul_right _ hsp
        calc sigProd f (p :: ps) * sigma 1 (p8 ^ e8) * (prodPred (p :: ps) * (p8min - 1))
            = (sigProd f (p :: ps) * prodPred (p :: ps)) * (sigma 1 (p8 ^ e8) * (p8min - 1)) := by ring
          _ < (powProd f (p :: ps) * prodList (p :: ps)) * (p8 ^ e8 * p8min) := hmul1
          _ = powProd f (p :: ps) * p8 ^ e8 * (prodList (p :: ps) * p8min) := by ring
      have hfinal :
          sb * sigProd f (p :: ps) * sigma 1 (p8 ^ e8) * (prodPred (p :: ps) * (p8min - 1)) <
          2 * (b * powProd f (p :: ps) * p8 ^ e8) * (prodPred (p :: ps) * (p8min - 1)) := by
        calc sb * sigProd f (p :: ps) * sigma 1 (p8 ^ e8) * (prodPred (p :: ps) * (p8min - 1))
            = sb * (sigProd f (p :: ps) * sigma 1 (p8 ^ e8) * (prodPred (p :: ps) * (p8min - 1))) := by ring
          _ < sb * (powProd f (p :: ps) * p8 ^ e8 * (prodList (p :: ps) * p8min)) :=
              Nat.mul_lt_mul_of_pos_left hcomb_lt hsb_pos
          _ = (sb * (prodList (p :: ps) * p8min)) * (powProd f (p :: ps) * p8 ^ e8) := by ring
          _ ≤ (2 * b * (prodPred (p :: ps) * (p8min - 1))) * (powProd f (p :: ps) * p8 ^ e8) :=
              Nat.mul_le_mul_right _ hrem
          _ = 2 * (b * powProd f (p :: ps) * p8 ^ e8) * (prodPred (p :: ps) * (p8min - 1)) := by ring
      have hlt2 := Nat.lt_of_mul_lt_mul_right hfinal
      omega
    · have hble_rem : Nat.ble (sb * (prodList (p :: ps) * p8min))
          (2 * b * (prodPred (p :: ps) * (p8min - 1))) = false := by
        cases hc : Nat.ble (sb * (prodList (p :: ps) * p8min))
            (2 * b * (prodPred (p :: ps) * (p8min - 1)))
        · rfl
        · exfalso; exact hrem (Nat.ble_eq.mp hc)
      rw [hble_rem] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      rw [List.pairwise_cons] at hcop_ps
      have hp : p.Prime := (hpr p (List.mem_cons_self ..)).1
      have hfp : 1 ≤ f p := (hpr p (List.mem_cons_self ..)).2.1
      have hnbad_p : hasBad (sigma 1 (p ^ f p)) bad = false := (hpr p (List.mem_cons_self ..)).2.2
      have hpr_ps : ∀ q ∈ ps, q.Prime ∧ 1 ≤ f q ∧ hasBad (sigma 1 (q ^ f q)) bad = false :=
        fun q hq => hpr q (List.mem_cons_of_mem p hq)
      have hrem_le : prodList ps * p8min ≤ powProd f ps * p8 ^ e8 := by
        have h1 := powProd_ge_prodList f ps (fun q hq => (hpr_ps q hq).2.1)
        have h2 : p8min ≤ p8 ^ e8 := le_trans hp8_min (Nat.le_self_pow (by omega) p8)
        exact Nat.mul_le_mul h1 h2
      have hlim_step : b * p ^ f p * (prodList ps * p8min) < limit21 := by
        have hmul : b * p ^ f p * (prodList ps * p8min) ≤ b * (p ^ f p * powProd f ps) * p8 ^ e8 := by
          calc b * p ^ f p * (prodList ps * p8min)
              ≤ b * p ^ f p * (powProd f ps * p8 ^ e8) := Nat.mul_le_mul_left _ hrem_le
            _ = b * (p ^ f p * powProd f ps) * p8 ^ e8 := by ring
        simpa [powProd] using lt_of_le_of_lt hmul hlim
      have hsb_new : sigma 1 (b * p ^ f p) = sb * sigma 1 (p ^ f p) := by
        rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop_b p (List.mem_cons_self ..)), hsb]
      have hdef_step : sb * sigma 1 (p ^ f p) < 2 * (b * p ^ f p) := by
        refine hdef (b * p ^ f p) (sb * sigma 1 (p ^ f p)) ?_ ?_ hsb_new
        · exact ⟨powProd f ps, by simp [powProd]; ring⟩
        · have hpos : 1 ≤ powProd f ps := by
            have := powProd_ge_prodList f ps (fun q hq => (hpr_ps q hq).2.1)
            have hpl : 0 < prodList ps := prodList_pos ps (fun q hq => (hpr_ps q hq).1.pos)
            omega
          simp only [powProd]
          calc b * p ^ f p * p8 ^ e8 = b * p ^ f p * 1 * p8 ^ e8 := by ring
            _ ≤ b * p ^ f p * powProd f ps * p8 ^ e8 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpos)
            _ = b * (p ^ f p * powProd f ps) * p8 ^ e8 := by ring
      have hsig1 : sigma 1 (p ^ 1) = p + 1 := by
        rw [pow_one, sigma_one_prime hp]
      have hchk1 : checkExp p (prodList ps * p8min) bad (checkDFS E p8min bad ps) 25 b sb
          (p ^ 1) (sigma 1 (p ^ 1)) = true := by
        rw [hsig1, pow_one]; exact hchk
      have hnext := checkExp_sound hp 25 1 b sb hchk1 (f p) hfp hlim_step hdef_step hnbad_p
      have hcop_b' : ∀ q ∈ ps, Nat.Coprime (b * p ^ f p) (q ^ f q) := fun q hq =>
        (hcop_b q (List.mem_cons_of_mem p hq)).mul_left (hcop_ps.1 q hq)
      have hdef' : ∀ (b' sb' : ℕ), b' ∣ b * p ^ f p * powProd f ps →
          b' * p8 ^ e8 ≤ b * p ^ f p * powProd f ps * p8 ^ e8 →
          sigma 1 b' = sb' → sb' < 2 * b' := fun b' sb' hd hle hs =>
        hdef b' sb' (by simpa [powProd, mul_assoc] using hd) (by simpa [powProd, mul_assoc] using hle) hs
      have hsig_p_pos : 0 < sigma 1 (p ^ f p) := by
        rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
        have hmem : 0 ∈ range (f p + 1) := by simp
        have := Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _) hmem
        simp only [pow_zero] at this; omega
      have hrec := checkDFS_sound hp8 hp8_min hmin_gt1 hp8_11 hp8_max he8 ps (b * p ^ f p)
        (sb * sigma 1 (p ^ f p)) hnext hpr_ps hdef' hsb_new (Nat.mul_pos hsb_pos hsig_p_pos)
        hcop_b' hcop_ps.2 (by simpa [powProd, mul_assoc] using hlim)
      simpa [powProd, sigProd, mul_assoc] using hrec

private lemma checkAllSmallCases_mem :
    ∀ (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)), checkAllSmallCases l = true →
      ∀ E p5 p6 p7 p8min, (E, p5, p6, p7, p8min) ∈ l →
        checkDFS E p8min (makeBad E [3, 11, 13, 17, 19, p5, p6, p7])
          [11, 13, 17, 19, p5, p6, p7] 3 4 = true
  | [], _, _, _, _, _, _, h => by simp at h
  | (E', a5, a6, a7, a8) :: rest, h, E, p5, p6, p7, p8min, hmem => by
    simp only [checkAllSmallCases, Bool.and_eq_true] at h
    rw [List.mem_cons] at hmem
    rcases hmem with heq | hrest
    · rcases Prod.mk.inj heq with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
      rcases Prod.mk.inj h3 with ⟨rfl, h4⟩
      rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩
      exact h.1
    · exact checkAllSmallCases_mem rest h.2 E p5 p6 p7 p8min hrest

private lemma small_case_contra {n p5 p6 p7 p8 p8min : ℕ}
    (hn0 : 0 < n) (hn_lt : n < 10 ^ 21) (hab : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hv3 : n.factorization 3 = 1)
    (hpf : n.primeFactors = {3, 11, 13, 17, 19, p5, p6, p7, p8})
    (h45 : 19 < p5) (h56 : p5 < p6) (h67 : p6 < p7) (h78 : p7 < p8)
    (hp8_min : p8min ≤ p8) (hp8_max : p8 ≤ 324)
    (hmem : (sigma 1 n - 2 * n, p5, p6, p7, p8min) ∈ smallCases) : False := by
  set E := sigma 1 n - 2 * n
  have hchk := checkAllSmallCases_mem smallCases checkAllSmallCases_ok E p5 p6 p7 p8min hmem
  have hne0 : n ≠ 0 := by omega
  have hp_mem : ∀ p ∈ ({3, 11, 13, 17, 19, p5, p6, p7, p8} : Finset ℕ), p.Prime := by
    intro p hp; rw [← hpf] at hp; exact Nat.prime_of_mem_primeFactors hp
  have hf_pos : ∀ p ∈ ({3, 11, 13, 17, 19, p5, p6, p7, p8} : Finset ℕ), 1 ≤ n.factorization p := by
    intro p hp; rw [← hpf] at hp
    have := Nat.mem_primeFactors.mp hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
  have hprod_eq : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hne0
  have hcop_pf : (n.primeFactors : Set ℕ).Pairwise
      (fun a b => Nat.Coprime (a ^ n.factorization a) (b ^ n.factorization b)) := by
    intro a ha b hb hab_ne
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
      (Nat.prime_of_mem_primeFactors hb)).2 hab_ne).pow _ _
  have hsig_eq : sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
    conv_lhs => rw [← hprod_eq]
    exact sigma_prod_coprime hcop_pf
  rw [hpf] at hprod_eq hsig_eq
  have hn0' : (3 : ℕ) ∉ ({11, 13, 17, 19, p5, p6, p7, p8} : Finset ℕ) := by simp; omega
  have hn1' : (11 : ℕ) ∉ ({13, 17, 19, p5, p6, p7, p8} : Finset ℕ) := by simp; omega
  have hn2' : (13 : ℕ) ∉ ({17, 19, p5, p6, p7, p8} : Finset ℕ) := by simp; omega
  have hn3' : (17 : ℕ) ∉ ({19, p5, p6, p7, p8} : Finset ℕ) := by simp; omega
  have hn4' : (19 : ℕ) ∉ ({p5, p6, p7, p8} : Finset ℕ) := by simp; omega
  have hn5' : p5 ∉ ({p6, p7, p8} : Finset ℕ) := by simp; omega
  have hn6' : p6 ∉ ({p7, p8} : Finset ℕ) := by simp; omega
  have hn7' : p7 ∉ ({p8} : Finset ℕ) := by simp; omega
  rw [prod_insert hn0', prod_insert hn1', prod_insert hn2', prod_insert hn3',
      prod_insert hn4', prod_insert hn5', prod_insert hn6', prod_insert hn7', prod_singleton,
      hv3, pow_one] at hprod_eq hsig_eq
  have hs3 : sigma 1 3 = 4 := by rw [sigma_one_prime (by decide)]
  rw [hs3] at hsig_eq
  set ps : List ℕ := [11, 13, 17, 19, p5, p6, p7]
  set bad := makeBad E [3, 11, 13, 17, 19, p5, p6, p7]
  have hn_form : 3 * powProd n.factorization ps * p8 ^ n.factorization p8 = n := by
    calc 3 * powProd n.factorization ps * p8 ^ n.factorization p8
        = 3 * (11 ^ n.factorization 11 * (13 ^ n.factorization 13 * (17 ^ n.factorization 17 *
          (19 ^ n.factorization 19 * (p5 ^ n.factorization p5 * (p6 ^ n.factorization p6 *
          (p7 ^ n.factorization p7 * p8 ^ n.factorization p8))))))) := by
            simp only [ps, powProd, mul_one]; ring
      _ = n := hprod_eq
  have hsig_form : 4 * sigProd n.factorization ps * sigma 1 (p8 ^ n.factorization p8) = sigma 1 n := by
    calc 4 * sigProd n.factorization ps * sigma 1 (p8 ^ n.factorization p8)
        = 4 * (sigma 1 (11 ^ n.factorization 11) * (sigma 1 (13 ^ n.factorization 13) *
          (sigma 1 (17 ^ n.factorization 17) * (sigma 1 (19 ^ n.factorization 19) *
          (sigma 1 (p5 ^ n.factorization p5) * (sigma 1 (p6 ^ n.factorization p6) *
          (sigma 1 (p7 ^ n.factorization p7) * sigma 1 (p8 ^ n.factorization p8)))))))) := by
            simp only [ps, sigProd, mul_one]; ring
      _ = sigma 1 n := hsig_eq.symm
  have hp8 : p8.Prime := hp_mem p8 (by simp)
  have he8 : 1 ≤ n.factorization p8 := hf_pos p8 (by simp)
  have hgt_ab := abundant_sigma_gt hab
  have hpr_ps : ∀ p ∈ ps, p.Prime ∧ 1 ≤ n.factorization p ∧
      hasBad (sigma 1 (p ^ n.factorization p)) bad = false := by
    intro p hp
    have hmem_pf : p ∈ ({3, 11, 13, 17, 19, p5, p6, p7, p8} : Finset ℕ) := by
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine ⟨hp_mem p hmem_pf, hf_pos p hmem_pf, ?_⟩
    cases hb : hasBad (sigma 1 (p ^ n.factorization p)) bad
    · rfl
    · exfalso
      rcases (hasBad_eq_true_iff _ _).mp hb with ⟨q, hq_bad, hq_dvd_sigp⟩
      rcases makeBad_mem _ hq_bad with ⟨hq_in, hq_ndvd_E⟩
      have hq_pf : q ∈ n.primeFactors := by
        rw [hpf]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_in
        rcases hq_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have hq_dvd_n : q ∣ n := (Nat.mem_primeFactors.mp hq_pf).2.1
      have hsigp_dvd : sigma 1 (p ^ n.factorization p) ∣ sigma 1 n := by
        rw [← hsig_form]
        have hsub_dvd : sigma 1 (p ^ n.factorization p) ∣ sigProd n.factorization ps := by
          simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
          simp only [ps, sigProd, mul_one]
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact dvd_mul_right _ _
          · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
          · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
          · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _) _
          · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _) _) _
          · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _) _) _) _
          · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hsub_dvd 4) _
      have hq_dvd_sig : q ∣ sigma 1 n := dvd_trans hq_dvd_sigp hsigp_dvd
      have hq_dvd_2n : q ∣ 2 * n := dvd_mul_of_dvd_right hq_dvd_n 2
      have hq_dvd_E : q ∣ E := by
        have hadd : 2 * n + E = sigma 1 n := by omega
        exact (Nat.dvd_add_right hq_dvd_2n).mp (hadd.symm ▸ hq_dvd_sig)
      exact hq_ndvd_E hq_dvd_E
  have hcop3 : ∀ p ∈ ps, Nat.Coprime 3 (p ^ n.factorization p) := by
    intro p hp
    have hpp := (hpr_ps p hp).1
    have hgt3 : 3 < p := by
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp; omega
    exact ((Nat.coprime_primes (by decide) hpp).2 (by omega)).pow_right _
  have hpw_ps : ps.Pairwise (fun a c => Nat.Coprime (a ^ n.factorization a) (c ^ n.factorization c)) := by
    have hlt : ps.Pairwise (· < ·) := by simp [ps]; omega
    exact hlt.imp_of_mem fun {a c} ha hc hac =>
      ((Nat.coprime_primes (hpr_ps a ha).1 (hpr_ps c hc).1).2 (Nat.ne_of_lt hac)).pow _ _
  have hdef : ∀ (b' sb' : ℕ), b' ∣ 3 * powProd n.factorization ps →
      b' * p8 ^ n.factorization p8 ≤ 3 * powProd n.factorization ps * p8 ^ n.factorization p8 →
      sigma 1 b' = sb' → sb' < 2 * b' := by
    intro b' sb' hdvd _ hsb'
    have hdvd_n : b' ∣ n := by
      rw [← hn_form]; exact dvd_mul_of_dvd_left hdvd _
    have hlt_n : b' < n := by
      have hpos : 0 < 3 * powProd n.factorization ps :=
        Nat.pos_of_mul_pos_right (by rw [hn_form]; exact hn0)
      have hb_le : b' ≤ 3 * powProd n.factorization ps := Nat.le_of_dvd hpos hdvd
      have h1lt : 1 < p8 ^ n.factorization p8 :=
        one_lt_pow₀ hp8.one_lt (by omega)
      rw [← hn_form]
      exact lt_of_le_of_lt hb_le (lt_mul_of_one_lt_right hpos h1lt)
    rw [← hsb']
    exact deficient_sigma_lt (Nat.pos_of_dvd_of_pos hdvd_n hn0)
      (hprim b' (Nat.mem_properDivisors.mpr ⟨hdvd_n, hlt_n⟩))
  have hmin_gt1 : 1 < p8min := by
    have h37 : ∀ t ∈ smallCases, 1 < t.2.2.2.2 := by decide
    exact h37 _ hmem
  have hne := checkDFS_sound hp8 hp8_min hmin_gt1 (by omega) hp8_max he8 ps 3 4 hchk hpr_ps hdef
    (by rw [sigma_one_prime (by decide)]) (by omega) hcop3 hpw_ps (by rw [hn_form]; exact hn_lt)
  rw [hn_form, hsig_form] at hne
  exact hne (by omega)

private lemma mem_propDiv_of_dvd_le {n d : ℕ} (hn_ge : 138567 ≤ n) (hd : d ∣ n) (hlt : d < 138567) :
    d ∈ n.properDivisors :=
  Nat.mem_properDivisors.mpr ⟨hd, lt_of_lt_of_le hlt hn_ge⟩

private lemma solve_small_E {n p5 p6 p7 p8 p8min : ℕ}
    (hn0 : 0 < n) (hn_lt : n < 10 ^ 21) (hodd : Odd n) (hab : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hv3 : n.factorization 3 = 1) (hm : mVal ∣ n)
    (hpf : n.primeFactors = {3, 11, 13, 17, 19, p5, p6, p7, p8})
    (h45 : 19 < p5) (h56 : p5 < p6) (h67 : p6 < p7) (h78 : p7 < p8)
    (hp8_min : p8min ≤ p8) (hp8_max : p8 ≤ 324)
    (hE_lt : sigma 1 n - 2 * n < 39)
    (hcase : (p5 = 23 ∧ (2, p5, p6, p7, p8min) ∈ smallCases ∧
              (6, p5, p6, p7, p8min) ∈ smallCases ∧ (10, p5, p6, p7, p8min) ∈ smallCases) ∨
             (p5 = 29 ∧ (2, p5, p6, p7, p8min) ∈ smallCases ∧
              (6, p5, p6, p7, p8min) ∈ smallCases ∧ (10, p5, p6, p7, p8min) ∈ smallCases ∧
              (26, p5, p6, p7, p8min) ∈ smallCases ∧ (38, p5, p6, p7, p8min) ∈ smallCases)) :
    n.Pseudoperfect := by
  have hn_ge : 138567 ≤ n := Nat.le_of_dvd hn0 hm
  have h1d : 1 ∈ n.properDivisors := mem_propDiv_of_dvd_le hn_ge (one_dvd n) (by omega)
  have h3d : 3 ∈ n.properDivisors := mem_propDiv_of_dvd_le hn_ge (dvd_trans (by decide : 3 ∣ mVal) hm) (by omega)
  have h11d : 11 ∈ n.properDivisors := mem_propDiv_of_dvd_le hn_ge (dvd_trans (by decide : 11 ∣ mVal) hm) (by omega)
  have h13d : 13 ∈ n.properDivisors := mem_propDiv_of_dvd_le hn_ge (dvd_trans (by decide : 13 ∣ mVal) hm) (by omega)
  have h17d : 17 ∈ n.properDivisors := mem_propDiv_of_dvd_le hn_ge (dvd_trans (by decide : 17 ∣ mVal) hm) (by omega)
  have h19d : 19 ∈ n.properDivisors := mem_propDiv_of_dvd_le hn_ge (dvd_trans (by decide : 19 ∣ mVal) hm) (by omega)
  have hmod := excess_mod_four hodd hv3 hab
  set E := sigma 1 n - 2 * n with hE_def
  have hE_cases : E = 2 ∨ E = 6 ∨ E = 10 ∨ E = 14 ∨ E = 18 ∨ E = 22 ∨ E = 26 ∨ E = 30 ∨ E = 34 ∨ E = 38 := by omega
  rcases hE_cases with hE | hE | hE | hE | hE | hE | hE | hE | hE | hE
  · exfalso
    have hmem : (E, p5, p6, p7, p8min) ∈ smallCases := by
      rw [hE]; rcases hcase with ⟨_, h2, _, _⟩ | ⟨_, h2, _, _, _, _⟩ <;> exact h2
    exact small_case_contra hn0 hn_lt hab hprim hv3 hpf h45 h56 h67 h78 hp8_min hp8_max hmem
  · exfalso
    have hmem : (E, p5, p6, p7, p8min) ∈ smallCases := by
      rw [hE]; rcases hcase with ⟨_, _, h6, _⟩ | ⟨_, _, h6, _, _, _⟩ <;> exact h6
    exact small_case_contra hn0 hn_lt hab hprim hv3 hpf h45 h56 h67 h78 hp8_min hp8_max hmem
  · exfalso
    have hmem : (E, p5, p6, p7, p8min) ∈ smallCases := by
      rw [hE]; rcases hcase with ⟨_, _, _, h10⟩ | ⟨_, _, _, h10, _, _⟩ <;> exact h10
    exact small_case_contra hn0 hn_lt hab hprim hv3 hpf h45 h56 h67 h78 hp8_min hp8_max hmem
  · exact pseudoperfect_of_excess_subset hn0 hab {1, 13}
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) (by rw [← hE_def, hE]; decide)
  · exact pseudoperfect_of_excess_subset hn0 hab {1, 17}
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) (by rw [← hE_def, hE]; decide)
  · exact pseudoperfect_of_excess_subset hn0 hab {3, 19}
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) (by rw [← hE_def, hE]; decide)
  · rcases hcase with ⟨hp5_23, _, _, _⟩ | ⟨_, _, _, _, h26, _⟩
    · have h23d : 23 ∈ n.properDivisors := by
        have hd23 : 23 ∣ n := (Nat.mem_primeFactors.mp (by rw [hpf, hp5_23]; simp)).2.1
        exact mem_propDiv_of_dvd_le hn_ge hd23 (by omega)
      exact pseudoperfect_of_excess_subset hn0 hab {3, 23}
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) (by rw [← hE_def, hE]; decide)
    · exfalso
      exact small_case_contra hn0 hn_lt hab hprim hv3 hpf h45 h56 h67 h78 hp8_min hp8_max (by rw [← hE_def, hE]; exact h26)
  · exact pseudoperfect_of_excess_subset hn0 hab {11, 19}
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) (by rw [← hE_def, hE]; decide)
  · exact pseudoperfect_of_excess_subset hn0 hab {1, 3, 11, 19}
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption) (by rw [← hE_def, hE]; decide)
  · rcases hcase with ⟨hp5_23, _, _, _⟩ | ⟨_, _, _, _, _, h38⟩
    · have h23d : 23 ∈ n.properDivisors := by
        have hd23 : 23 ∣ n := (Nat.mem_primeFactors.mp (by rw [hpf, hp5_23]; simp)).2.1
        exact mem_propDiv_of_dvd_le hn_ge hd23 (by omega)
      exact pseudoperfect_of_excess_subset hn0 hab {1, 3, 11, 23}
        (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption) (by rw [← hE_def, hE]; decide)
    · exfalso
      exact small_case_contra hn0 hn_lt hab hprim hv3 hpf h45 h56 h67 h78 hp8_min hp8_max (by rw [← hE_def, hE]; exact h38)

end OMA_Erdos470_R2_H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2.H2 := by
  intro n hn_lt hodd hab hprim h3dvd hcard hv3 h5ndvd h7ndvd
  have hn0 : 0 < n := by
    rcases hodd with ⟨k, rfl⟩; omega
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
    rw [hl_eq]
    simp
  have hmem_p : ∀ p ∈ ({p0, p1, p2, p3, p4, p5, p6, p7, p8} : Finset ℕ), p.Prime ∧ p ∣ n := by
    intro p hp; rw [← hpf] at hp
    have hmp := Nat.mem_primeFactors.mp hp
    exact ⟨hmp.1, hmp.2.1⟩
  have hp0_eq : p0 = 3 := by
    have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3dvd, hne0⟩
    rw [hpf] at h3mem
    have h3ge : p0 ≤ 3 := by simp at h3mem; omega
    have hp0_pr : p0.Prime := (hmem_p p0 (by simp)).1
    have hp0_ne2 : p0 ≠ 2 := by
      intro h2; subst h2
      have h2dvd := (hmem_p 2 (by simp)).2
      rcases hodd with ⟨k, rfl⟩; omega
    have := hp0_pr.two_le
    omega
  subst hp0_eq
  have hp1 : p1.Prime := (hmem_p p1 (by simp)).1
  have hp2 : p2.Prime := (hmem_p p2 (by simp)).1
  have hp3 : p3.Prime := (hmem_p p3 (by simp)).1
  have hp4 : p4.Prime := (hmem_p p4 (by simp)).1
  have hp5 : p5.Prime := (hmem_p p5 (by simp)).1
  have hp6 : p6.Prime := (hmem_p p6 (by simp)).1
  have hp7 : p7.Prime := (hmem_p p7 (by simp)).1
  have hp8 : p8.Prime := (hmem_p p8 (by simp)).1
  have h11 : 11 ≤ p1 := by
    by_contra hlt
    have hlt' : p1 < 11 := by omega
    have hne5 : p1 ≠ 5 := fun h => h5ndvd (h ▸ (hmem_p p1 (by simp)).2)
    have hne7 : p1 ≠ 7 := fun h => h7ndvd (h ▸ (hmem_p p1 (by simp)).2)
    have h2m := OMA_Erdos470_R2_H2.prime_mod_ne_zero hp1 (by decide : Nat.Prime 2) (by omega)
    have h3m := OMA_Erdos470_R2_H2.prime_mod_ne_zero hp1 (by decide : Nat.Prime 3) (by omega)
    interval_cases p1 <;> omega
  have hineq := OMA_Erdos470_R2_H2.nine_prime_ineq hne0 hab hv3 hpf h01 h12 h23 h34 h45 h56 h67 h78
  rcases OMA_Erdos470_R2_H2.pin_primes hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 h11 h12 h23 h34 h45 h56 h67 h78 hineq with
    ⟨rfl, rfl, rfl, rfl, hp8_max, h14⟩
  have hm_dvd : OMA_Erdos470_R2_H2.mVal ∣ n := by
    have d3 : 3 ∣ n := h3dvd
    have d11 : 11 ∣ n := (hmem_p 11 (by simp)).2
    have d13 : 13 ∣ n := (hmem_p 13 (by simp)).2
    have d17 : 17 ∣ n := (hmem_p 17 (by simp)).2
    have d19 : 19 ∣ n := (hmem_p 19 (by simp)).2
    have hfac : OMA_Erdos470_R2_H2.mVal = 3 * (11 * (13 * (17 * 19))) := rfl
    rw [hfac]
    exact (by decide : Nat.Coprime 3 (11 * (13 * (17 * 19)))).mul_dvd_of_dvd_of_dvd d3
      ((by decide : Nat.Coprime 11 (13 * (17 * 19))).mul_dvd_of_dvd_of_dvd d11
        ((by decide : Nat.Coprime 13 (17 * 19)).mul_dvd_of_dvd_of_dvd d13
          ((by decide : Nat.Coprime 17 19).mul_dvd_of_dvd_of_dvd d17 d19)))
  set r := n / OMA_Erdos470_R2_H2.mVal
  have hmr : OMA_Erdos470_R2_H2.mVal * r = n := Nat.mul_div_cancel' hm_dvd
  have hr0 : 0 < r := Nat.div_pos (Nat.le_of_dvd hn0 hm_dvd) (by decide)
  have hgood : OMA_Erdos470_R2_H2.Good n := by
    rw [← hmr]
    refine OMA_Erdos470_R2_H2.good_mul_factor r hr0 fun q hq hqr => ?_
    have hqn : q ∣ n := dvd_trans hqr ⟨OMA_Erdos470_R2_H2.mVal, by rw [mul_comm, hmr]⟩
    have hq_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hne0⟩
    have hq_ne3 : q ≠ 3 := by
      intro h3; subst h3
      have h9 : 3 ^ 2 ∣ n := by
        rcases hqr with ⟨t, ht⟩
        have h3m : 3 ∣ OMA_Erdos470_R2_H2.mVal := by decide
        rcases h3m with ⟨s, hs⟩
        exact ⟨s * t, by rw [← hmr, hs, ht]; ring⟩
      have hndvd := Nat.pow_succ_factorization_not_dvd hne0 (by decide : Nat.Prime 3)
      rw [hv3] at hndvd; exact hndvd h9
    rw [hpf] at hq_mem
    simp at hq_mem
    omega
  by_cases hE39 : 39 ≤ ArithmeticFunction.sigma 1 n - 2 * n
  · exact OMA_Erdos470_R2_H2.pseudoperfect_of_good_excess hn0 hgood hE39
  · have hE_lt : ArithmeticFunction.sigma 1 n - 2 * n < 39 := by omega
    rcases h14 with
      ⟨rfl, rfl, rfl, hm8⟩ | ⟨rfl, rfl, rfl, hm8⟩ | ⟨rfl, rfl, rfl, hm8⟩ | ⟨rfl, rfl, rfl, hm8⟩ |
      ⟨rfl, rfl, rfl, hm8⟩ | ⟨rfl, rfl, rfl, hm8⟩ | ⟨rfl, rfl, rfl, hm8⟩ | ⟨rfl, rfl, rfl, hm8⟩ |
      ⟨rfl, rfl, rfl, hm8⟩ | ⟨rfl, rfl, rfl, hm8⟩ | ⟨rfl, rfl, rfl, hm8⟩ | ⟨rfl, rfl, rfl, hm8⟩ |
      ⟨rfl, rfl, rfl, hm8⟩ | ⟨rfl, rfl, rfl, hm8⟩
    · exact OMA_Erdos470_R2_H2.solve_small_E hn0 hn_lt hodd hab hprim hv3 hm_dvd hpf h45 h56 h67 h78 hm8 hp8_max hE_lt (Or.inl ⟨rfl, by decide, by decide, by decide⟩)
    · exact OMA_Erdos470_R2_H2.solve_small_E hn0 hn_lt hodd hab hprim hv3 hm_dvd hpf h45 h56 h67 h78 hm8 hp8_max hE_lt (Or.inl ⟨rfl, by decide, by decide, by decide⟩)
    · exact OMA_Erdos470_R2_H2.solve_small_E hn0 hn_lt hodd hab hprim hv3 hm_dvd hpf h45 h56 h67 h78 hm8 hp8_max hE_lt (Or.inl ⟨rfl, by decide, by decide, by decide⟩)
    · exact OMA_Erdos470_R2_H2.solve_small_E hn0 hn_lt hodd hab hprim hv3 hm_dvd hpf h45 h56 h67 h78 hm8 hp8_max hE_lt (Or.inl ⟨rfl, by decide, by decide, by decide⟩)
    · exact OMA_Erdos470_R2_H2.solve_small_E hn0 hn_lt hodd hab hprim hv3 hm_dvd hpf h45 h56 h67 h78 hm8 hp8_max hE_lt (Or.inl ⟨rfl, by decide, by decide, by decide⟩)
    · exact OMA_Erdos470_R2_H2.solve_small_E hn0 hn_lt hodd hab hprim hv3 hm_dvd hpf h45 h56 h67 h78 hm8 hp8_max hE_lt (Or.inl ⟨rfl, by decide, by decide, by decide⟩)
    · exact OMA_Erdos470_R2_H2.solve_small_E hn0 hn_lt hodd hab hprim hv3 hm_dvd hpf h45 h56 h67 h78 hm8 hp8_max hE_lt (Or.inl ⟨rfl, by decide, by decide, by decide⟩)
    · exact OMA_Erdos470_R2_H2.solve_small_E hn0 hn_lt hodd hab hprim hv3 hm_dvd hpf h45 h56 h67 h78 hm8 hp8_max hE_lt (Or.inl ⟨rfl, by decide, by decide, by decide⟩)
    · exact OMA_Erdos470_R2_H2.solve_small_E hn0 hn_lt hodd hab hprim hv3 hm_dvd hpf h45 h56 h67 h78 hm8 hp8_max hE_lt (Or.inl ⟨rfl, by decide, by decide, by decide⟩)
    · exact OMA_Erdos470_R2_H2.solve_small_E hn0 hn_lt hodd hab hprim hv3 hm_dvd hpf h45 h56 h67 h78 hm8 hp8_max hE_lt (Or.inl ⟨rfl, by decide, by decide, by decide⟩)
    · exact OMA_Erdos470_R2_H2.solve_small_E hn0 hn_lt hodd hab hprim hv3 hm_dvd hpf h45 h56 h67 h78 hm8 hp8_max hE_lt (Or.inl ⟨rfl, by decide, by decide, by decide⟩)
    · exact OMA_Erdos470_R2_H2.solve_small_E hn0 hn_lt hodd hab hprim hv3 hm_dvd hpf h45 h56 h67 h78 hm8 hp8_max hE_lt (Or.inl ⟨rfl, by decide, by decide, by decide⟩)
    · exact OMA_Erdos470_R2_H2.solve_small_E hn0 hn_lt hodd hab hprim hv3 hm_dvd hpf h45 h56 h67 h78 hm8 hp8_max hE_lt (Or.inr ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩)
    · exact OMA_Erdos470_R2_H2.solve_small_E hn0 hn_lt hodd hab hprim hv3 hm_dvd hpf h45 h56 h67 h78 hm8 hp8_max hE_lt (Or.inr ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩)
