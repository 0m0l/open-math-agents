import OMAReductions.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction mo-342609.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1 of step
-- mo-342609.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @bigdegenenergy
-- The case with exactly four prime factors {3, 17, p, q} (p, q at least 59) is closed here.
-- Write u = 3^4 17^a p^b q^c with a at least 8 (17 = 1 mod 4 gives a = 0 mod 8) and b, c at least 2.
-- Upper bound (r - 1) sigma(r^k) < r^(k+1) and lower bound sigma(r^(k+2)) at least r^k (1 + r + r^2)
-- turn sigma(u) = u + phi(u) into two polynomial inequalities in p, q (lemma core4).
-- No pair of primes at least 59 satisfies both (lemma no4: p, q at least 113 by the upper bound,
-- else one table lemma per prime p below 113). Left: five prime factors (H1), six or more (H2).

namespace OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

open ArithmeticFunction Finset

/-- Exactly five prime factors: 3, 17 and three primes at least 59. -/
def H1 : Prop := ∀ u : ℕ, Odd u → IsSquare u → 4 ≤ u.primeFactors.card → 3 ∣ u → ¬ 5 ∣ u →
  ¬ 7 ∣ u → (∃ p ∈ u.primeFactors, p % 3 = 1) →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  (∃ p ∈ u.primeFactors, ∃ q ∈ u.primeFactors, p ≠ q ∧ p % 3 = 1 ∧ q % 3 = 1 ∧
    u.factorization p % 3 = 2 ∧ u.factorization q % 3 = 2) →
  (∀ p ∈ u.primeFactors, p % 4 = 1 → u.factorization p % 4 ≠ 2) →
  (∀ p ∈ u.primeFactors, ¬ ((p % 8 = 3 ∧ u.factorization p % 4 = 2) ∨
    (p % 4 = 1 ∧ u.factorization p % 8 = 4))) →
  27 ∣ u → ¬ 11 ∣ u → ¬ 13 ∣ u → u.factorization 3 = 4 →
  (∀ p ∈ u.primeFactors, p % 11 ≠ 1) →
  17 ∣ u → (∀ p ∈ u.primeFactors, p = 3 ∨ p = 17 ∨ 59 ≤ p) →
  u.primeFactors.card = 5 → sigma 1 u ≠ u + u.totient

/-- At least six prime factors. -/
def H2 : Prop := ∀ u : ℕ, Odd u → IsSquare u → 4 ≤ u.primeFactors.card → 3 ∣ u → ¬ 5 ∣ u →
  ¬ 7 ∣ u → (∃ p ∈ u.primeFactors, p % 3 = 1) →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  (∃ p ∈ u.primeFactors, ∃ q ∈ u.primeFactors, p ≠ q ∧ p % 3 = 1 ∧ q % 3 = 1 ∧
    u.factorization p % 3 = 2 ∧ u.factorization q % 3 = 2) →
  (∀ p ∈ u.primeFactors, p % 4 = 1 → u.factorization p % 4 ≠ 2) →
  (∀ p ∈ u.primeFactors, ¬ ((p % 8 = 3 ∧ u.factorization p % 4 = 2) ∨
    (p % 4 = 1 ∧ u.factorization p % 8 = 4))) →
  27 ∣ u → ¬ 11 ∣ u → ¬ 13 ∣ u → u.factorization 3 = 4 →
  (∀ p ∈ u.primeFactors, p % 11 ≠ 1) →
  17 ∣ u → (∀ p ∈ u.primeFactors, p = 3 ∨ p = 17 ∨ 59 ≤ p) →
  6 ≤ u.primeFactors.card → sigma 1 u ≠ u + u.totient

lemma c59 (n : ℕ) (hn : 58 ≤ n) (hqr : (n + 1).Prime)
    (hU : 16 * (58 * n) * (1377 * ((58 + 1) * (n + 1)) + 864 * (58 * n)) <
      34969 * ((58 + 1) * (n + 1)) * ((58 + 1) * (n + 1)))
    (hL : 121 * 7411742281 * ((1 + (58 + 1) + (58 + 1) ^ 2) * (1 + (n + 1) + (n + 1) ^ 2)) ≤
      410338673 * ((58 + 1) * (n + 1)) * (1377 * ((58 + 1) * (n + 1)) + 864 * (58 * n))) :
    False := by
  by_cases h1 : 988 ≤ n
  · nlinarith [Nat.mul_le_mul h1 h1]
  · by_cases h2 : n ≤ 983
    · nlinarith
    · have h3 : 984 ≤ n := by omega
      interval_cases n <;> norm_num at hqr

lemma c61 (n : ℕ) (hn : 58 ≤ n) (hqr : (n + 1).Prime)
    (hU : 16 * (60 * n) * (1377 * ((60 + 1) * (n + 1)) + 864 * (60 * n)) <
      34969 * ((60 + 1) * (n + 1)) * ((60 + 1) * (n + 1)))
    (hL : 121 * 7411742281 * ((1 + (60 + 1) + (60 + 1) ^ 2) * (1 + (n + 1) + (n + 1) ^ 2)) ≤
      410338673 * ((60 + 1) * (n + 1)) * (1377 * ((60 + 1) * (n + 1)) + 864 * (60 * n))) :
    False := by
  by_cases h1 : 634 ≤ n
  · nlinarith [Nat.mul_le_mul h1 h1]
  · by_cases h2 : n ≤ 632
    · nlinarith
    · have h3 : 633 ≤ n := by omega
      interval_cases n <;> norm_num at hqr

lemma c67 (n : ℕ) (hn : 58 ≤ n) (hqr : (n + 1).Prime)
    (hU : 16 * (66 * n) * (1377 * ((66 + 1) * (n + 1)) + 864 * (66 * n)) <
      34969 * ((66 + 1) * (n + 1)) * ((66 + 1) * (n + 1)))
    (hL : 121 * 7411742281 * ((1 + (66 + 1) + (66 + 1) ^ 2) * (1 + (n + 1) + (n + 1) ^ 2)) ≤
      410338673 * ((66 + 1) * (n + 1)) * (1377 * ((66 + 1) * (n + 1)) + 864 * (66 * n))) :
    False := by
  by_cases h1 : 326 ≤ n
  · nlinarith [Nat.mul_le_mul h1 h1]
  · by_cases h2 : n ≤ 325
    · nlinarith
    · omega

lemma c71 (n : ℕ) (hn : 58 ≤ n) (hqr : (n + 1).Prime)
    (hU : 16 * (70 * n) * (1377 * ((70 + 1) * (n + 1)) + 864 * (70 * n)) <
      34969 * ((70 + 1) * (n + 1)) * ((70 + 1) * (n + 1)))
    (hL : 121 * 7411742281 * ((1 + (70 + 1) + (70 + 1) ^ 2) * (1 + (n + 1) + (n + 1) ^ 2)) ≤
      410338673 * ((70 + 1) * (n + 1)) * (1377 * ((70 + 1) * (n + 1)) + 864 * (70 * n))) :
    False := by
  by_cases h1 : 255 ≤ n
  · nlinarith [Nat.mul_le_mul h1 h1]
  · by_cases h2 : n ≤ 254
    · nlinarith
    · omega

lemma c73 (n : ℕ) (hn : 58 ≤ n) (hqr : (n + 1).Prime)
    (hU : 16 * (72 * n) * (1377 * ((72 + 1) * (n + 1)) + 864 * (72 * n)) <
      34969 * ((72 + 1) * (n + 1)) * ((72 + 1) * (n + 1)))
    (hL : 121 * 7411742281 * ((1 + (72 + 1) + (72 + 1) ^ 2) * (1 + (n + 1) + (n + 1) ^ 2)) ≤
      410338673 * ((72 + 1) * (n + 1)) * (1377 * ((72 + 1) * (n + 1)) + 864 * (72 * n))) :
    False := by
  by_cases h1 : 232 ≤ n
  · nlinarith [Nat.mul_le_mul h1 h1]
  · by_cases h2 : n ≤ 231
    · nlinarith
    · omega

lemma c79 (n : ℕ) (hn : 58 ≤ n) (hqr : (n + 1).Prime)
    (hU : 16 * (78 * n) * (1377 * ((78 + 1) * (n + 1)) + 864 * (78 * n)) <
      34969 * ((78 + 1) * (n + 1)) * ((78 + 1) * (n + 1)))
    (hL : 121 * 7411742281 * ((1 + (78 + 1) + (78 + 1) ^ 2) * (1 + (n + 1) + (n + 1) ^ 2)) ≤
      410338673 * ((78 + 1) * (n + 1)) * (1377 * ((78 + 1) * (n + 1)) + 864 * (78 * n))) :
    False := by
  by_cases h1 : 186 ≤ n
  · nlinarith [Nat.mul_le_mul h1 h1]
  · by_cases h2 : n ≤ 185
    · nlinarith
    · omega

lemma c83 (n : ℕ) (hn : 58 ≤ n) (hqr : (n + 1).Prime)
    (hU : 16 * (82 * n) * (1377 * ((82 + 1) * (n + 1)) + 864 * (82 * n)) <
      34969 * ((82 + 1) * (n + 1)) * ((82 + 1) * (n + 1)))
    (hL : 121 * 7411742281 * ((1 + (82 + 1) + (82 + 1) ^ 2) * (1 + (n + 1) + (n + 1) ^ 2)) ≤
      410338673 * ((82 + 1) * (n + 1)) * (1377 * ((82 + 1) * (n + 1)) + 864 * (82 * n))) :
    False := by
  by_cases h1 : 167 ≤ n
  · nlinarith [Nat.mul_le_mul h1 h1]
  · by_cases h2 : n ≤ 166
    · nlinarith
    · omega

lemma c89 (n : ℕ) (hn : 58 ≤ n) (hqr : (n + 1).Prime)
    (hU : 16 * (88 * n) * (1377 * ((88 + 1) * (n + 1)) + 864 * (88 * n)) <
      34969 * ((88 + 1) * (n + 1)) * ((88 + 1) * (n + 1)))
    (hL : 121 * 7411742281 * ((1 + (88 + 1) + (88 + 1) ^ 2) * (1 + (n + 1) + (n + 1) ^ 2)) ≤
      410338673 * ((88 + 1) * (n + 1)) * (1377 * ((88 + 1) * (n + 1)) + 864 * (88 * n))) :
    False := by
  by_cases h1 : 147 ≤ n
  · nlinarith [Nat.mul_le_mul h1 h1]
  · by_cases h2 : n ≤ 146
    · nlinarith
    · omega

lemma c97 (n : ℕ) (hn : 58 ≤ n) (hqr : (n + 1).Prime)
    (hU : 16 * (96 * n) * (1377 * ((96 + 1) * (n + 1)) + 864 * (96 * n)) <
      34969 * ((96 + 1) * (n + 1)) * ((96 + 1) * (n + 1)))
    (hL : 121 * 7411742281 * ((1 + (96 + 1) + (96 + 1) ^ 2) * (1 + (n + 1) + (n + 1) ^ 2)) ≤
      410338673 * ((96 + 1) * (n + 1)) * (1377 * ((96 + 1) * (n + 1)) + 864 * (96 * n))) :
    False := by
  by_cases h1 : 129 ≤ n
  · nlinarith [Nat.mul_le_mul h1 h1]
  · by_cases h2 : n ≤ 128
    · nlinarith
    · omega

lemma c101 (n : ℕ) (hn : 58 ≤ n) (hqr : (n + 1).Prime)
    (hU : 16 * (100 * n) * (1377 * ((100 + 1) * (n + 1)) + 864 * (100 * n)) <
      34969 * ((100 + 1) * (n + 1)) * ((100 + 1) * (n + 1)))
    (hL : 121 * 7411742281 * ((1 + (100 + 1) + (100 + 1) ^ 2) * (1 + (n + 1) + (n + 1) ^ 2)) ≤
      410338673 * ((100 + 1) * (n + 1)) * (1377 * ((100 + 1) * (n + 1)) + 864 * (100 * n))) :
    False := by
  by_cases h1 : 123 ≤ n
  · nlinarith [Nat.mul_le_mul h1 h1]
  · by_cases h2 : n ≤ 122
    · nlinarith
    · omega

lemma c103 (n : ℕ) (hn : 58 ≤ n) (hqr : (n + 1).Prime)
    (hU : 16 * (102 * n) * (1377 * ((102 + 1) * (n + 1)) + 864 * (102 * n)) <
      34969 * ((102 + 1) * (n + 1)) * ((102 + 1) * (n + 1)))
    (hL : 121 * 7411742281 * ((1 + (102 + 1) + (102 + 1) ^ 2) * (1 + (n + 1) + (n + 1) ^ 2)) ≤
      410338673 * ((102 + 1) * (n + 1)) * (1377 * ((102 + 1) * (n + 1)) + 864 * (102 * n))) :
    False := by
  by_cases h1 : 120 ≤ n
  · nlinarith [Nat.mul_le_mul h1 h1]
  · by_cases h2 : n ≤ 119
    · nlinarith
    · omega

lemma c107 (n : ℕ) (hn : 58 ≤ n) (hqr : (n + 1).Prime)
    (hU : 16 * (106 * n) * (1377 * ((106 + 1) * (n + 1)) + 864 * (106 * n)) <
      34969 * ((106 + 1) * (n + 1)) * ((106 + 1) * (n + 1)))
    (hL : 121 * 7411742281 * ((1 + (106 + 1) + (106 + 1) ^ 2) * (1 + (n + 1) + (n + 1) ^ 2)) ≤
      410338673 * ((106 + 1) * (n + 1)) * (1377 * ((106 + 1) * (n + 1)) + 864 * (106 * n))) :
    False := by
  by_cases h1 : 115 ≤ n
  · nlinarith [Nat.mul_le_mul h1 h1]
  · by_cases h2 : n ≤ 114
    · nlinarith
    · omega

lemma c109 (n : ℕ) (hn : 58 ≤ n) (hqr : (n + 1).Prime)
    (hU : 16 * (108 * n) * (1377 * ((108 + 1) * (n + 1)) + 864 * (108 * n)) <
      34969 * ((108 + 1) * (n + 1)) * ((108 + 1) * (n + 1)))
    (hL : 121 * 7411742281 * ((1 + (108 + 1) + (108 + 1) ^ 2) * (1 + (n + 1) + (n + 1) ^ 2)) ≤
      410338673 * ((108 + 1) * (n + 1)) * (1377 * ((108 + 1) * (n + 1)) + 864 * (108 * n))) :
    False := by
  by_cases h1 : 112 ≤ n
  · nlinarith [Nat.mul_le_mul h1 h1]
  · by_cases h2 : n ≤ 111
    · nlinarith
    · omega

lemma big (m n : ℕ) (hm : 112 ≤ m) (hn : 112 ≤ n)
    (hU : 16 * (m * n) * (1377 * ((m + 1) * (n + 1)) + 864 * (m * n)) <
      34969 * ((m + 1) * (n + 1)) * ((m + 1) * (n + 1))) : False := by
  have hc : 12544 * ((m + 1) * (n + 1)) ≤ 12769 * (m * n) := by
    have h1 : 112 * (m + 1) ≤ 113 * m := by omega
    have h2 : 112 * (n + 1) ≤ 113 * n := by omega
    have := Nat.mul_le_mul h1 h2
    nlinarith
  generalize (m + 1) * (n + 1) = N at hU hc
  generalize m * n = M at hU hc
  nlinarith [Nat.mul_le_mul hc hc, Nat.mul_le_mul_left N hc]

lemma mid (m n : ℕ) (hm : 58 ≤ m) (hm2 : m < 112) (hn : 58 ≤ n) (hpr : (m + 1).Prime)
    (hqr : (n + 1).Prime)
    (hU : 16 * (m * n) * (1377 * ((m + 1) * (n + 1)) + 864 * (m * n)) <
      34969 * ((m + 1) * (n + 1)) * ((m + 1) * (n + 1)))
    (hL : 121 * 7411742281 * ((1 + (m + 1) + (m + 1) ^ 2) * (1 + (n + 1) + (n + 1) ^ 2)) ≤
      410338673 * ((m + 1) * (n + 1)) * (1377 * ((m + 1) * (n + 1)) + 864 * (m * n))) :
    False := by
  interval_cases m
  all_goals first
    | (norm_num at hpr; done)
    | exact c59 n hn hqr hU hL | exact c61 n hn hqr hU hL | exact c67 n hn hqr hU hL
    | exact c71 n hn hqr hU hL | exact c73 n hn hqr hU hL | exact c79 n hn hqr hU hL
    | exact c83 n hn hqr hU hL | exact c89 n hn hqr hU hL | exact c97 n hn hqr hU hL
    | exact c101 n hn hqr hU hL | exact c103 n hn hqr hU hL | exact c107 n hn hqr hU hL
    | exact c109 n hn hqr hU hL

lemma no4 (m n : ℕ) (hm : 58 ≤ m) (hn : 58 ≤ n) (hpr : (m + 1).Prime) (hqr : (n + 1).Prime)
    (hU : 16 * (m * n) * (1377 * ((m + 1) * (n + 1)) + 864 * (m * n)) <
      34969 * ((m + 1) * (n + 1)) * ((m + 1) * (n + 1)))
    (hL : 121 * 7411742281 * ((1 + (m + 1) + (m + 1) ^ 2) * (1 + (n + 1) + (n + 1) ^ 2)) ≤
      410338673 * ((m + 1) * (n + 1)) * (1377 * ((m + 1) * (n + 1)) + 864 * (m * n))) :
    False := by
  rcases Nat.lt_or_ge m 112 with h1 | h1
  · exact mid m n hm h1 hn hpr hqr hU hL
  rcases Nat.lt_or_ge n 112 with h2 | h2
  · apply mid n m hn h2 hm hqr hpr
    · have e1 : n * m = m * n := Nat.mul_comm n m
      have e2 : (n + 1) * (m + 1) = (m + 1) * (n + 1) := Nat.mul_comm _ _
      rw [e1, e2]; exact hU
    · have e1 : n * m = m * n := Nat.mul_comm n m
      have e2 : (n + 1) * (m + 1) = (m + 1) * (n + 1) := Nat.mul_comm _ _
      have e3 : (1 + (n + 1) + (n + 1) ^ 2) * (1 + (m + 1) + (m + 1) ^ 2) =
          (1 + (m + 1) + (m + 1) ^ 2) * (1 + (n + 1) + (n + 1) ^ 2) := Nat.mul_comm _ _
      rw [e1, e2, e3]; exact hL
  · exact big m n h1 h2 hU

lemma geo_mul (r k : ℕ) (hr : 1 ≤ r) : (r - 1) * (∑ j ∈ range k, r ^ j) + 1 = r ^ k := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    nlinarith [ih]

lemma sig_up {r : ℕ} (hr : r.Prime) (k : ℕ) : (r - 1) * sigma 1 (r ^ k) < r ^ (k + 1) := by
  rw [sigma_one_apply_prime_pow hr]
  have := geo_mul r (k + 1) hr.one_lt.le
  omega

lemma siglo' {p : ℕ} (hp : p.Prime) (c k : ℕ) :
    p ^ c * (∑ j ∈ range (k + 1), p ^ j) ≤ sigma 1 (p ^ (c + k)) := by
  rw [sigma_one_apply_prime_pow hp, show c + k + 1 = c + (k + 1) by omega,
    Finset.sum_range_add (fun j => p ^ j) c (k + 1), Finset.mul_sum]
  simp only [pow_add]
  exact Nat.le_add_left _ _

lemma core4 {p q a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hp59 : 59 ≤ p) (hq59 : 59 ≤ q)
    (hpq : p ≠ q) (ha : 8 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    sigma 1 (3 ^ 4 * (17 ^ a * (p ^ b * q ^ c))) ≠
      3 ^ 4 * (17 ^ a * (p ^ b * q ^ c)) + (3 ^ 4 * (17 ^ a * (p ^ b * q ^ c))).totient := by
  have p17 : (17 : ℕ).Prime := by norm_num
  have c3p : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
  have c3q : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).mpr (by omega)
  have c17p : Nat.Coprime 17 p := (Nat.coprime_primes p17 hp).mpr (by omega)
  have c17q : Nat.Coprime 17 q := (Nat.coprime_primes p17 hq).mpr (by omega)
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have k1 : Nat.Coprime (3 ^ 4) (17 ^ a * (p ^ b * q ^ c)) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num))
      (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ c3p) (Nat.Coprime.pow_right _ c3q)))
  have k2 : Nat.Coprime (17 ^ a) (p ^ b * q ^ c) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ c17p)
      (Nat.Coprime.pow_right _ c17q))
  have k3 : Nat.Coprime (p ^ b) (q ^ c) := Nat.Coprime.pow _ _ cpq
  rw [isMultiplicative_sigma.map_mul_of_coprime k1, isMultiplicative_sigma.map_mul_of_coprime k2,
    isMultiplicative_sigma.map_mul_of_coprime k3, Nat.totient_mul k1, Nat.totient_mul k2,
    Nat.totient_mul k3, Nat.totient_prime_pow Nat.prime_three (by norm_num),
    Nat.totient_prime_pow p17 (by omega), Nat.totient_prime_pow hp (by omega),
    Nat.totient_prime_pow hq (by omega)]
  have s3 : sigma 1 (3 ^ 4) = 121 := by
    rw [sigma_one_apply_prime_pow Nat.prime_three]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [s3]
  have u17 := sig_up p17 a
  have up := sig_up hp b
  have uq := sig_up hq c
  obtain ⟨d, rfl⟩ : ∃ d, a = d + 8 := ⟨a - 8, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, b = e + 2 := ⟨b - 2, by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, c = f + 2 := ⟨c - 2, by omega⟩
  have l17 := siglo' p17 d 8
  have lp := siglo' hp e 2
  have lq := siglo' hq f 2
  have e17 : ∑ j ∈ range (8 + 1), (17 : ℕ) ^ j = 7411742281 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have g2 (r : ℕ) : ∑ j ∈ range (2 + 1), r ^ j = 1 + r + r ^ 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [e17] at l17
  rw [g2] at lp lq
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at u17 up uq ⊢
  have r1 : d + 8 - 1 = d + 7 := by omega
  have r2 : e + 2 - 1 = e + 1 := by omega
  have r3 : f + 2 - 1 = f + 1 := by omega
  rw [r1, r2, r3]
  generalize sigma 1 (17 ^ (d + 8)) = S1 at u17 l17 ⊢
  generalize sigma 1 ((m + 1) ^ (e + 2)) = S2 at up lp ⊢
  generalize sigma 1 ((n + 1) ^ (f + 2)) = S3 at uq lq ⊢
  intro h
  have hA : (17 : ℕ) ^ (d + 8) = 17 ^ d * 17 ^ 8 := pow_add _ _ _
  have hA' : (17 : ℕ) ^ (d + 7) = 17 ^ d * 17 ^ 7 := pow_add _ _ _
  have hA'' : (17 : ℕ) ^ (d + 8 + 1) = 17 ^ d * 17 ^ 9 := by rw [pow_add, pow_add]; ring
  have hB : (m + 1) ^ (e + 2) = (m + 1) ^ e * (m + 1) ^ 2 := pow_add _ _ _
  have hB' : (m + 1) ^ (e + 1) = (m + 1) ^ e * (m + 1) := pow_succ _ _
  have hB'' : (m + 1) ^ (e + 2 + 1) = (m + 1) ^ e * (m + 1) ^ 3 := by rw [pow_add, pow_add]; ring
  have hC : (n + 1) ^ (f + 2) = (n + 1) ^ f * (n + 1) ^ 2 := pow_add _ _ _
  have hC' : (n + 1) ^ (f + 1) = (n + 1) ^ f * (n + 1) := pow_succ _ _
  have hC'' : (n + 1) ^ (f + 2 + 1) = (n + 1) ^ f * (n + 1) ^ 3 := by rw [pow_add, pow_add]; ring
  rw [hA, hA', hB, hB', hC, hC'] at h
  rw [hA''] at u17
  rw [hB''] at up
  rw [hC''] at uq
  have pA : 0 < (17 : ℕ) ^ d := by positivity
  have pB : 0 < (m + 1) ^ e := by positivity
  have pC : 0 < (n + 1) ^ f := by positivity
  generalize (17 : ℕ) ^ d = A at pA h u17 l17
  generalize (m + 1) ^ e = B at pB h up lp
  generalize (n + 1) ^ f = C at pC h uq lq
  have hm : 58 ≤ m := by omega
  have hn : 58 ≤ n := by omega
  simp only [Nat.reduceSub, Nat.reducePow, Nat.reduceMul] at h u17
  apply no4 m n hm hn hp hq
  · -- upper
    refine lt_of_mul_lt_mul_left (a := 410338673 * ((m + 1) * (n + 1)) * (A * B * C)) ?_
      (Nat.zero_le _)
    have t1 := mul_lt_mul'' u17 up (Nat.zero_le _) (Nat.zero_le _)
    have t2 := mul_lt_mul'' t1 uq (Nat.zero_le _) (Nat.zero_le _)
    have t3 := Nat.mul_lt_mul_of_pos_left t2 (show 0 < 121 by norm_num)
    have e1 : 121 * (16 * S1 * (m * S2) * (n * S3)) = 16 * (m * n) * (121 * (S1 * (S2 * S3))) := by
      ring
    rw [h] at e1
    rw [e1] at t3
    refine Eq.trans_lt ?_ (t3.trans_eq ?_) <;> ring
  · -- lower
    refine le_of_mul_le_mul_left (a := A * B * C) ?_ (by positivity)
    have t1 := Nat.mul_le_mul l17 (Nat.mul_le_mul lp lq)
    have t3 := Nat.mul_le_mul_left 121 t1
    rw [h] at t3
    refine Eq.trans_le ?_ (t3.trans_eq ?_) <;> ring

lemma card4 {u : ℕ} (hu0 : u ≠ 0) (hsq : IsSquare u) (h3d : 3 ∣ u) (h4 : u.factorization 3 = 4)
    (h17 : 17 ∣ u) (hk : ∀ p ∈ u.primeFactors, p % 4 = 1 → u.factorization p % 4 ≠ 2)
    (hj : ∀ p ∈ u.primeFactors, ¬ ((p % 8 = 3 ∧ u.factorization p % 4 = 2) ∨
      (p % 4 = 1 ∧ u.factorization p % 8 = 4)))
    (hall : ∀ p ∈ u.primeFactors, p = 3 ∨ p = 17 ∨ 59 ≤ p) (hc : u.primeFactors.card = 4) :
    sigma 1 u ≠ u + u.totient := by
  have m3 : 3 ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3d, hu0⟩
  have m17 : 17 ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h17, hu0⟩
  have hs : ((u.primeFactors.erase 3).erase 17).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by norm_num, m17⟩),
      Finset.card_erase_of_mem m3, hc]
  obtain ⟨p, q, hpq, hpqs⟩ := Finset.card_eq_two.mp hs
  have hpm : p ∈ (u.primeFactors.erase 3).erase 17 := by rw [hpqs]; simp
  have hqm : q ∈ (u.primeFactors.erase 3).erase 17 := by rw [hpqs]; simp
  simp only [Finset.mem_erase] at hpm hqm
  obtain ⟨hp17, hp3, hpu⟩ := hpm
  obtain ⟨hq17, hq3, hqu⟩ := hqm
  have hS : u.primeFactors = {3, 17, p, q} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases a3 : x = 3
      · exact Or.inl a3
      by_cases a17 : x = 17
      · exact Or.inr (Or.inl a17)
      have hx2 : x ∈ (u.primeFactors.erase 3).erase 17 := by
        simp only [Finset.mem_erase]; exact ⟨a17, a3, hx⟩
      rw [hpqs] at hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      tauto
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  have hp59 : 59 ≤ p := by rcases hall p hpu with h | h | h <;> omega
  have hq59 : 59 ≤ q := by rcases hall q hqu with h | h | h <;> omega
  obtain ⟨hpr, hpd, -⟩ := Nat.mem_primeFactors.mp hpu
  obtain ⟨hqr, hqd, -⟩ := Nat.mem_primeFactors.mp hqu
  have hkey : u = 3 ^ 4 * (17 ^ u.factorization 17 * (p ^ u.factorization p *
      q ^ u.factorization q)) := by
    have e := Nat.prod_primeFactors_pow_factorization hu0
    rw [hS, Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_pair hpq, h4] at e
    exact e
  obtain ⟨k, hk'⟩ := hsq
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk'; exact hu0 hk'
  have ev : ∀ x, u.factorization x = 2 * k.factorization x := by
    intro x
    rw [hk', Nat.factorization_mul hk0 hk0]
    simp only [Finsupp.coe_add, Pi.add_apply]
    ring
  have one : ∀ x, x.Prime → x ∣ u → 1 ≤ u.factorization x := fun x hx hd =>
    (hx.dvd_iff_one_le_factorization hu0).mp hd
  have ha : 8 ≤ u.factorization 17 := by
    have t1 := hk 17 m17 (by norm_num)
    have t2 := hj 17 m17
    have t3 := one 17 (by norm_num) h17
    have t4 := ev 17
    omega
  have hb : 2 ≤ u.factorization p := by
    have := one p hpr hpd; have := ev p; omega
  have hc' : 2 ≤ u.factorization q := by
    have := one q hqr hqd; have := ev q; omega
  rw [hkey]
  exact core4 hpr hqr hp59 hq59 hpq ha hb hc'

theorem main : H1 → H2 →
    OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 u hodd hsq hc4 h3d h5 h7 hex hup hlow hA hk hj h27 h11 h13 h4 h1m h17 hall
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  rcases (show u.primeFactors.card = 4 ∨ u.primeFactors.card = 5 ∨
      6 ≤ u.primeFactors.card by omega) with hc | hc | hc
  · exact card4 hu0 hsq h3d h4 h17 hk hj hall hc
  · exact h1 u hodd hsq hc4 h3d h5 h7 hex hup hlow hA hk hj h27 h11 h13 h4 h1m h17 hall hc
  · exact h2 u hodd hsq hc4 h3d h5 h7 hex hup hlow hA hk hj h27 h11 h13 h4 h1m h17 hall hc

end OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
