import OMAReductions.R_oeis_a228947_R2
import Mathlib

namespace OMA.P_oeis_a228947_R2_H1

open ArithmeticFunction

lemma geom_mul_pred (p : ℕ) (hp : 1 ≤ p) : ∀ k : ℕ,
    (p - 1) * (∑ i ∈ Finset.range k, p ^ i) + 1 = p ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, mul_add]
    have ih := geom_mul_pred p hp k
    have hstep : (p - 1) * p ^ k + p ^ k = p ^ (k + 1) := by
      rw [pow_succ']
      zify [hp]
      ring
    omega

lemma sigma_prime_pow_lt {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * sigma 1 (p ^ (2 * a)) < p * p ^ (2 * a) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_mul_pred p (by have := hp.two_le; omega) (2 * a + 1)
  rw [pow_succ'] at h
  omega

lemma sigma_prime_pow_ge_one {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : 1 ≤ a) :
    (p ^ 2 + p + 1) * p ^ (2 * a) ≤ p ^ 2 * sigma 1 (p ^ (2 * a)) := by
  rw [sigma_one_apply_prime_pow hp]
  have hsplit : 2 * a + 1 = (2 * a - 2) + 1 + 1 + 1 := by omega
  rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have e2 : p ^ (2 * a) = p ^ 2 * p ^ (2 * a - 2) := by
    conv_lhs => rw [show 2 * a = 2 + (2 * a - 2) by omega]
    rw [pow_add]
  have e1 : p ^ (2 * a - 2 + 1) = p * p ^ (2 * a - 2) := by
    rw [pow_succ']
  have e0 : p ^ (2 * a - 2 + 1 + 1) = p ^ 2 * p ^ (2 * a - 2) := by
    rw [show 2 * a - 2 + 1 + 1 = 2 + (2 * a - 2) by omega, pow_add]
  nlinarith [Nat.zero_le (∑ i ∈ Finset.range (2 * a - 2), p ^ i)]

lemma sigma_three_pow_ge_two {a : ℕ} (ha : 2 ≤ a) :
    121 * 3 ^ (2 * a) ≤ 81 * sigma 1 (3 ^ (2 * a)) := by
  rw [sigma_one_apply_prime_pow Nat.prime_three]
  have hsplit : 2 * a + 1 = (2 * a - 4) + 1 + 1 + 1 + 1 + 1 := by omega
  rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ]
  have h0 : 3 ^ (2 * a) = 81 * 3 ^ (2 * a - 4) := by
    rw [show 2 * a = 4 + (2 * a - 4) by omega, pow_add]; norm_num
  have h1 : 3 ^ (2 * a - 4 + 1) = 3 * 3 ^ (2 * a - 4) := by rw [pow_succ']
  have h2 : 3 ^ (2 * a - 4 + 1 + 1) = 9 * 3 ^ (2 * a - 4) := by
    rw [show 2 * a - 4 + 1 + 1 = 2 + (2 * a - 4) by omega, pow_add]; norm_num
  have h3 : 3 ^ (2 * a - 4 + 1 + 1 + 1) = 27 * 3 ^ (2 * a - 4) := by
    rw [show 2 * a - 4 + 1 + 1 + 1 = 3 + (2 * a - 4) by omega, pow_add]; norm_num
  have h4 : 3 ^ (2 * a - 4 + 1 + 1 + 1 + 1) = 81 * 3 ^ (2 * a - 4) := by
    rw [show 2 * a - 4 + 1 + 1 + 1 + 1 = 4 + (2 * a - 4) by omega, pow_add]; norm_num
  nlinarith [Nat.zero_le (∑ i ∈ Finset.range (2 * a - 4), (3 : ℕ) ^ i)]

lemma decomp_two_odd_primes {m : ℕ} (hodd : Odd m) (hcard : m.primeFactors.card = 2) :
    ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ 1 ≤ a ∧ 1 ≤ b ∧ m = p ^ a * q ^ b := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ Odd (0 : ℕ)) hodd
  obtain ⟨r, s, hrs, hset⟩ := Finset.card_eq_two.mp hcard
  have hprod : m = r ^ (m.factorization r) * s ^ (m.factorization s) := by
    have h := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization, hset, Finset.prod_pair hrs] at h
    exact h.symm
  have hr_mem : r ∈ m.primeFactors := by rw [hset]; simp
  have hs_mem : s ∈ m.primeFactors := by rw [hset]; simp
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hsp : s.Prime := Nat.prime_of_mem_primeFactors hs_mem
  have hra : 1 ≤ m.factorization r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have hsb : 1 ≤ m.factorization s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have hr3 : 3 ≤ r := by
    have h2 := hrp.two_le
    have hne2 : r ≠ 2 := by
      rintro rfl
      have hdvd : 2 ∣ m := Nat.dvd_of_mem_primeFactors hr_mem
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
    omega
  have hs3 : 3 ≤ s := by
    have h2 := hsp.two_le
    have hne2 : s ≠ 2 := by
      rintro rfl
      have hdvd : 2 ∣ m := Nat.dvd_of_mem_primeFactors hs_mem
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
    omega
  rcases lt_or_gt_of_ne hrs with hlt | hgt
  · exact ⟨r, s, m.factorization r, m.factorization s, hrp, hsp, hr3, hlt, hra, hsb, hprod⟩
  · refine ⟨s, r, m.factorization s, m.factorization r, hsp, hrp, hs3, hgt, hsb, hra, ?_⟩
    rw [mul_comm]; exact hprod

lemma totient_two_prime_sq {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    p * q * Nat.totient ((p ^ a * q ^ b) ^ 2) = (p - 1) * (q - 1) * (p ^ a * q ^ b) ^ 2 := by
  have hsq : (p ^ a * q ^ b) ^ 2 = p ^ (2 * a) * q ^ (2 * b) := by ring
  rw [hsq]
  have hcop : Nat.Coprime (p ^ (2 * a)) (q ^ (2 * b)) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow _ _
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hq (by omega)]
  have hp1 : p * p ^ (2 * a - 1) = p ^ (2 * a) := by
    rw [← pow_succ', show 2 * a - 1 + 1 = 2 * a by omega]
  have hq1 : q * q ^ (2 * b - 1) = q ^ (2 * b) := by
    rw [← pow_succ', show 2 * b - 1 + 1 = 2 * b by omega]
  calc p * q * (p ^ (2 * a - 1) * (p - 1) * (q ^ (2 * b - 1) * (q - 1)))
      = (p * p ^ (2 * a - 1)) * (q * q ^ (2 * b - 1)) * ((p - 1) * (q - 1)) := by ring
    _ = p ^ (2 * a) * q ^ (2 * b) * ((p - 1) * (q - 1)) := by rw [hp1, hq1]
    _ = (p - 1) * (q - 1) * (p ^ (2 * a) * q ^ (2 * b)) := by ring

end OMA.P_oeis_a228947_R2_H1

open ArithmeticFunction OMA.P_oeis_a228947_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a228947_R2.H1 := by
  intro m hodd hcard heq
  obtain ⟨p, q, a, b, hp, hq, hp3, hpq, ha, hb, rfl⟩ := decomp_two_odd_primes hodd hcard
  have hpq_ne : p ≠ q := ne_of_lt hpq
  have hp0 : 0 < p := hp.pos
  have hq0 : 0 < q := hq.pos
  have hm2 : (p ^ a * q ^ b) ^ 2 = p ^ (2 * a) * q ^ (2 * b) := by ring
  have hcop : Nat.Coprime (p ^ (2 * a)) (q ^ (2 * b)) :=
    ((Nat.coprime_primes hp hq).mpr hpq_ne).pow _ _
  have hsig : sigma 1 ((p ^ a * q ^ b) ^ 2) = sigma 1 (p ^ (2 * a)) * sigma 1 (q ^ (2 * b)) := by
    rw [hm2]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop
  have htot := totient_two_prime_sq hp hq hpq_ne ha hb
  have hmain : p * q * (sigma 1 (p ^ (2 * a)) * sigma 1 (q ^ (2 * b))) =
      (p * q + (p - 1) * (q - 1)) * (p ^ (2 * a) * q ^ (2 * b)) := by
    rw [← hm2, ← hsig, heq, mul_add, htot]
    ring
  have hup_p := sigma_prime_pow_lt hp a
  have hup_q := sigma_prime_pow_lt hq b
  have hup_prod : (p - 1) * (q - 1) * (sigma 1 (p ^ (2 * a)) * sigma 1 (q ^ (2 * b))) <
      p * q * (p ^ (2 * a) * q ^ (2 * b)) := by
    have hmul : ((p - 1) * sigma 1 (p ^ (2 * a))) * ((q - 1) * sigma 1 (q ^ (2 * b))) <
        (p * p ^ (2 * a)) * (q * q ^ (2 * b)) :=
      Nat.mul_lt_mul'' hup_p hup_q
    linarith
  have hupper : (p - 1) * (q - 1) * (p * q + (p - 1) * (q - 1)) < (p * q) ^ 2 := by
    have hmul : p * q * ((p - 1) * (q - 1) * (sigma 1 (p ^ (2 * a)) * sigma 1 (q ^ (2 * b)))) <
        p * q * (p * q * (p ^ (2 * a) * q ^ (2 * b))) :=
      Nat.mul_lt_mul_of_pos_left hup_prod (by positivity)
    have hre : p * q * ((p - 1) * (q - 1) * (sigma 1 (p ^ (2 * a)) * sigma 1 (q ^ (2 * b)))) =
        (p - 1) * (q - 1) * (p * q + (p - 1) * (q - 1)) * (p ^ (2 * a) * q ^ (2 * b)) := by
      calc p * q * ((p - 1) * (q - 1) * (sigma 1 (p ^ (2 * a)) * sigma 1 (q ^ (2 * b))))
          = (p - 1) * (q - 1) * (p * q * (sigma 1 (p ^ (2 * a)) * sigma 1 (q ^ (2 * b)))) := by ring
        _ = (p - 1) * (q - 1) * ((p * q + (p - 1) * (q - 1)) * (p ^ (2 * a) * q ^ (2 * b))) := by rw [hmain]
        _ = _ := by ring
    rw [hre] at hmul
    have hre2 : p * q * (p * q * (p ^ (2 * a) * q ^ (2 * b))) =
        (p * q) ^ 2 * (p ^ (2 * a) * q ^ (2 * b)) := by ring
    rw [hre2] at hmul
    exact Nat.lt_of_mul_lt_mul_right hmul
  by_cases hp5 : 5 ≤ p
  · have hq7 : 7 ≤ q := by
      have : q ≠ 6 := by rintro rfl; exact absurd hq (by decide)
      omega
    have hz : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hzq : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    have hupZ : ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) *
        ((p : ℤ) * (q : ℤ) + ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ)) < ((p : ℤ) * (q : ℤ)) ^ 2 := by
      exact_mod_cast hupper
    rw [hz, hzq] at hupZ
    have hpZ : (5 : ℤ) ≤ p := by exact_mod_cast hp5
    have hqZ : (7 : ℤ) ≤ q := by exact_mod_cast hq7
    nlinarith [mul_nonneg (sub_nonneg.mpr hpZ) (sub_nonneg.mpr hqZ),
      sq_nonneg ((p : ℤ) - 5), sq_nonneg ((q : ℤ) - 7),
      mul_nonneg (sub_nonneg.mpr hpZ) (sq_nonneg ((q : ℤ) - 7)),
      mul_nonneg (sq_nonneg ((p : ℤ) - 5)) (sub_nonneg.mpr hqZ),
      mul_nonneg (sq_nonneg ((p : ℤ) - 5)) (sq_nonneg ((q : ℤ) - 7))]
  · have hp_eq : p = 3 := by
      have : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
      omega
    subst hp_eq
    by_cases hq17 : 17 ≤ q
    · have hzq : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      have hupZ : (2 : ℤ) * ((q - 1 : ℕ) : ℤ) *
          (3 * (q : ℤ) + 2 * ((q - 1 : ℕ) : ℤ)) < (3 * (q : ℤ)) ^ 2 := by
        exact_mod_cast hupper
      rw [hzq] at hupZ
      have hqZ : (17 : ℤ) ≤ q := by exact_mod_cast hq17
      nlinarith
    · have hq_cases : q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
        interval_cases q <;> first | exact absurd hq (by decide) | tauto
      have hlow3 := sigma_prime_pow_ge_one Nat.prime_three ha
      have hlowq := sigma_prime_pow_ge_one hq hb
      have hpos : 0 < 3 ^ (2 * a) * q ^ (2 * b) := by positivity
      rcases hq_cases with rfl | rfl | rfl | rfl
      · -- q = 5: 13*31 / (9*25) = 403/225 > 23/15
        have h1 : 403 * (3 ^ (2 * a) * 5 ^ (2 * b)) ≤
            225 * (sigma 1 (3 ^ (2 * a)) * sigma 1 (5 ^ (2 * b))) := by
          have := Nat.mul_le_mul hlow3 hlowq
          linarith only [this]
        have h2 : 15 * (sigma 1 (3 ^ (2 * a)) * sigma 1 (5 ^ (2 * b))) =
            23 * (3 ^ (2 * a) * 5 ^ (2 * b)) := hmain
        linarith only [h1, h2, hpos]
      · -- q = 7: 13*57 / (9*49) = 741/441 > 33/21
        have h1 : 741 * (3 ^ (2 * a) * 7 ^ (2 * b)) ≤
            441 * (sigma 1 (3 ^ (2 * a)) * sigma 1 (7 ^ (2 * b))) := by
          have := Nat.mul_le_mul hlow3 hlowq
          linarith only [this]
        have h2 : 21 * (sigma 1 (3 ^ (2 * a)) * sigma 1 (7 ^ (2 * b))) =
            33 * (3 ^ (2 * a) * 7 ^ (2 * b)) := hmain
        linarith only [h1, h2, hpos]
      · -- q = 11
        have h2 : 33 * (sigma 1 (3 ^ (2 * a)) * sigma 1 (11 ^ (2 * b))) =
            53 * (3 ^ (2 * a) * 11 ^ (2 * b)) := hmain
        rcases eq_or_lt_of_le ha with rfl | ha2
        · -- a = 1: sigma(3^2) = 13, 13*11/(9*10) = 143/90 < 53/33
          have hs3 : sigma 1 (3 ^ (2 * 1)) = 13 := by decide
          have h3sq : 3 ^ (2 * 1) = 9 := by decide
          rw [hs3, h3sq] at h2
          have hqlt : 10 * sigma 1 (11 ^ (2 * b)) < 11 * 11 ^ (2 * b) := hup_q
          linarith only [h2, hqlt]
        · -- a >= 2: 121*133 / (81*121) = 133/81 > 53/33
          have hlow3' := sigma_three_pow_ge_two (by omega : 2 ≤ a)
          have h1 : 16093 * (3 ^ (2 * a) * 11 ^ (2 * b)) ≤
              9801 * (sigma 1 (3 ^ (2 * a)) * sigma 1 (11 ^ (2 * b))) := by
            have := Nat.mul_le_mul hlow3' hlowq
            linarith only [this]
          linarith only [h1, h2, hpos]
      · -- q = 13
        have h2 : 39 * (sigma 1 (3 ^ (2 * a)) * sigma 1 (13 ^ (2 * b))) =
            63 * (3 ^ (2 * a) * 13 ^ (2 * b)) := hmain
        rcases eq_or_lt_of_le ha with rfl | ha2
        · -- a = 1: sigma(3^2) = 13, 13*13/(9*12) = 169/108 < 63/39
          have hs3 : sigma 1 (3 ^ (2 * 1)) = 13 := by decide
          have h3sq : 3 ^ (2 * 1) = 9 := by decide
          rw [hs3, h3sq] at h2
          have hqlt : 12 * sigma 1 (13 ^ (2 * b)) < 13 * 13 ^ (2 * b) := hup_q
          linarith only [h2, hqlt]
        · -- a >= 2: 121*183 / (81*169) = 22143/13689 > 21/13 = 22113/13689
          have hlow3' := sigma_three_pow_ge_two (by omega : 2 ≤ a)
          have h1 : 22143 * (3 ^ (2 * a) * 13 ^ (2 * b)) ≤
              13689 * (sigma 1 (3 ^ (2 * a)) * sigma 1 (13 ^ (2 * b))) := by
            have := Nat.mul_le_mul hlow3' hlowq
            linarith only [this]
          linarith only [h1, h2, hpos]
