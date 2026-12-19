import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R2.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R2.H3
-- Credit: @q1003107576-commits

/-!
Orthogonal 4-way reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R2.H3.R1`.

Splits the 2-adic valuation of `n.factorization 257` (`2 | n.factorization 257`) into four
exhaustive branches (`e % 4 = 2`, `e % 8 = 4`, `e % 16 = 8`, `16 | e`):
- Branch H1 (`e % 4 = 2`): forces `5 ∈ S` and `1321 ∣ n`, cascades `1321 → 661 → 331 → 83 ∈ S`
  to upgrade `5 ≤ S.card` unconditionally, and proves `¬ 5 ∣ 2^a + 1` and `¬ 5 ∣ 1 + 65537^e65`.
- Branch H2 (`e % 8 = 4`): forces `17, 128307953 ∈ S` (upgrading `5 ≤ S.card`), proves
  `¬ 17 ∣ 2^a + 1` and `¬ 17 ∣ 1 + 65537^e65`, derives an LTE second-supplier witness for `17`,
  and proves LTE 257-adic valuation excess `≥ 3`.
- Branch H3 (`e % 16 = 8`): forces `1601, 15377 ∈ S` (upgrading `5 ≤ S.card`), `193, 12097, 165553 ∣ n`,
  and LTE 257-adic valuation excess `≥ 7`.
- Branch H4 (`16 ∣ e`): forces `25409 ∈ S`, `97, 5857 ∣ n`, and `5 ≤ S.card` (via the sharpened
  Graham sparse-kernel bound) on `e % 32 = 16`, forces `80897 ∈ S` and `5 ≤ S.card` on `e % 64 = 32`,
  produces an infinite 2-adic companion prime `r ∣ 257^(2^t) + 1` with `2^(t+1) ∣ r - 1` for all
  `t ≥ 4`, and proves LTE 257-adic valuation excess `≥ 15`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2_H3_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2
  (lucas_ne_one factorization_two_mul_sum factorization_one_add_pow_self_zero
   dvd_pow_add_one_lift dvd_pow_add_one_of_zmod not_sq_dvd_pow_add_one_of_zmod)
open Erdos1052FermatFour (fermat_four_prime)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 5 ≤ S.card →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → ¬ 65537 ∣ padicValNat 2 n → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q ∧
      (65537 ^ 7 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r)) →
    n.factorization 65537 % 16 = 8 →
    257 ∈ S ∧ 311537 ∈ S ∧ 2 ∣ n.factorization 257 ∧ ¬ 257 ∣ 2 ^ padicValNat 2 n + 1 →
    (¬ 257 ∣ n.factorization 65537 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 257 ∧ r ≠ 65537 ∧ 257 ∣ 1 + r ^ n.factorization r) →
    n.factorization 257 % 4 = 2 →
    5 ∈ S ∧ 1321 ∣ n ∧ 2 ∣ n.factorization 5 ∧
      ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 ∧ ¬ 5 ∣ 1 + 65537 ^ n.factorization 65537 →
    (1321 ∈ S ∨ (n.factorization 1321 = 1 ∧ 661 ∣ n ∧
      (661 ∈ S ∨ (n.factorization 661 = 1 ∧ 331 ∣ n ∧
        (331 ∈ S ∨ (n.factorization 331 = 1 ∧ 83 ∈ S)))))) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 5 ≤ S.card →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → ¬ 65537 ∣ padicValNat 2 n → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q ∧
      (65537 ^ 7 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r)) →
    n.factorization 65537 % 16 = 8 →
    257 ∈ S ∧ 311537 ∈ S ∧ 2 ∣ n.factorization 257 ∧ ¬ 257 ∣ 2 ^ padicValNat 2 n + 1 →
    (¬ 257 ∣ n.factorization 65537 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 257 ∧ r ≠ 65537 ∧ 257 ∣ 1 + r ^ n.factorization r) →
    n.factorization 257 % 8 = 4 →
    17 ∈ S ∧ 128307953 ∈ S ∧ 2 ∣ n.factorization 17 ∧
      ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 ∧ ¬ 17 ∣ 1 + 65537 ^ n.factorization 65537 →
    (¬ 17 ∣ n.factorization 257 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 17 ∧ r ≠ 257 ∧ r ≠ 65537 ∧ 17 ∣ 1 + r ^ n.factorization r) →
    (¬ 257 ∣ n.factorization 65537 →
      3 ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 257,
        (1 + r ^ n.factorization r).factorization 257) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 5 ≤ S.card →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → ¬ 65537 ∣ padicValNat 2 n → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q ∧
      (65537 ^ 7 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r)) →
    n.factorization 65537 % 16 = 8 →
    257 ∈ S ∧ 311537 ∈ S ∧ 2 ∣ n.factorization 257 ∧ ¬ 257 ∣ 2 ^ padicValNat 2 n + 1 →
    (¬ 257 ∣ n.factorization 65537 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 257 ∧ r ≠ 65537 ∧ 257 ∣ 1 + r ^ n.factorization r) →
    n.factorization 257 % 16 = 8 →
    1601 ∈ S ∧ 15377 ∈ S ∧ 193 ∣ n ∧ 12097 ∣ n ∧ 165553 ∣ n →
    (¬ 257 ∣ n.factorization 65537 →
      7 ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 257,
        (1 + r ^ n.factorization r).factorization 257) →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 4 ≤ S.card →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → ¬ 65537 ∣ padicValNat 2 n → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q ∧
      (65537 ^ 7 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r)) →
    n.factorization 65537 % 16 = 8 →
    257 ∈ S ∧ 311537 ∈ S ∧ 2 ∣ n.factorization 257 ∧ ¬ 257 ∣ 2 ^ padicValNat 2 n + 1 →
    (¬ 257 ∣ n.factorization 65537 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 257 ∧ r ≠ 65537 ∧ 257 ∣ 1 + r ^ n.factorization r) →
    16 ∣ n.factorization 257 →
    (n.factorization 257 % 32 = 16 → 25409 ∈ S ∧ 97 ∣ n ∧ 5857 ∣ n ∧ 5 ≤ S.card) →
    (n.factorization 257 % 64 = 32 → 80897 ∈ S ∧ 5 ≤ S.card) →
    (∀ t u, 4 ≤ t → Odd u → n.factorization 257 = 2 ^ t * u →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 257 ∧ r ∣ 257 ^ (2 ^ t) + 1 ∧ 2 ^ (t + 1) ∣ r - 1) →
    (¬ 257 ∣ n.factorization 65537 →
      15 ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 257,
        (1 + r ^ n.factorization r).factorization 257) →
    padicValNat 2 n ≤ A

-- Section 1. Lucas primality certificates.

lemma lprime_1321 : Nat.Prime 1321 := by
  apply lucas_primality 1321 (13 : ZMod 1321) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (1321 - 1 : ℕ) = 2 ^ 3 * 3 * 5 * 11 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · rcases hq.dvd_mul.mp h1a with h1a1 | h1a2
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a1)
        subst this
        exact lucas_ne_one (c := 1320) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1a2
        subst this
        exact lucas_ne_one (c := 297) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 133) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 925) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_8513 : Nat.Prime 8513 := by
  apply lucas_primality 8513 (5 : ZMod 8513) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (8513 - 1 : ℕ) = 2 ^ 6 * 7 * 19 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a)
      subst this
      exact lucas_ne_one (c := 8512) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 4528) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 2522) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_8019247 : Nat.Prime 8019247 := by
  apply lucas_primality 8019247 (5 : ZMod 8019247) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (8019247 - 1 : ℕ) = 2 * 3 * 157 * 8513 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · rcases hq.dvd_mul.mp h1a with h1a1 | h1a2
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1a1
        subst this
        exact lucas_ne_one (c := 8019246) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1a2
        subst this
        exact lucas_ne_one (c := 7918607) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 1491230) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq lprime_8513).mp h2
    subst this
    exact lucas_ne_one (c := 1708339) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_128307953 : Nat.Prime 128307953 := by
  apply lucas_primality 128307953 (3 : ZMod 128307953) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (128307953 - 1 : ℕ) = 2 ^ 4 * 8019247 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)
    subst this
    exact lucas_ne_one (c := 128307952) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq lprime_8019247).mp h2
    subst this
    exact lucas_ne_one (c := 43046721) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_1601 : Nat.Prime 1601 := by
  apply lucas_primality 1601 (3 : ZMod 1601) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (1601 - 1 : ℕ) = 2 ^ 6 * 5 ^ 2 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)
    subst this
    exact lucas_ne_one (c := 1600) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)
    subst this
    exact lucas_ne_one (c := 442) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_12097 : Nat.Prime 12097 := by
  apply lucas_primality 12097 (5 : ZMod 12097) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (12097 - 1 : ℕ) = 2 ^ 6 * 3 ^ 3 * 7 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a)
      subst this
      exact lucas_ne_one (c := 12096) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h1b)
      subst this
      exact lucas_ne_one (c := 190) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 7943) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_15377 : Nat.Prime 15377 := by
  apply lucas_primality 15377 (3 : ZMod 15377) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (15377 - 1 : ℕ) = 2 ^ 4 * 31 ^ 2 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)
    subst this
    exact lucas_ne_one (c := 15376) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)
    subst this
    exact lucas_ne_one (c := 3974) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_3449 : Nat.Prime 3449 := by
  apply lucas_primality 3449 (3 : ZMod 3449) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (3449 - 1 : ℕ) = 2 ^ 3 * 431 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)
    subst this
    exact lucas_ne_one (c := 3448) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 3112) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_165553 : Nat.Prime 165553 := by
  apply lucas_primality 165553 (5 : ZMod 165553) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (165553 - 1 : ℕ) = 2 ^ 4 * 3 * 3449 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a)
      subst this
      exact lucas_ne_one (c := 165552) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 99116) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq lprime_3449).mp h2
    subst this
    exact lucas_ne_one (c := 155012) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_5857 : Nat.Prime 5857 := by
  apply lucas_primality 5857 (7 : ZMod 5857) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (5857 - 1 : ℕ) = 2 ^ 5 * 3 * 61 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a)
      subst this
      exact lucas_ne_one (c := 5856) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 4592) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 1262) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_25409 : Nat.Prime 25409 := by
  apply lucas_primality 25409 (3 : ZMod 25409) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (25409 - 1 : ℕ) = 2 ^ 6 * 397 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)
    subst this
    exact lucas_ne_one (c := 25408) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 2613) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_80897 : Nat.Prime 80897 := by
  apply lucas_primality 80897 (3 : ZMod 80897) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (80897 - 1 : ℕ) = 2 ^ 10 * 79 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)
    subst this
    exact lucas_ne_one (c := 80896) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 62064) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

-- Section 2. Helper lemmas for 257-adic forcing, LTE suppliers, excess, cardinality, and companions.

lemma mem_S_from_257_pow {n p d : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (h257pf : 257 ∈ n.primeFactors)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2)
    (hd0 : 0 < d) (he_mod : n.factorization 257 % (2 * d) = d)
    (hpow : (257 : ZMod p) ^ d + 1 = 0) : p ∈ S := by
  have hdp : p ∣ 1 + 257 ^ n.factorization 257 := by
    rw [add_comm]
    exact dvd_pow_add_one_lift hd0 he_mod hpow
  have hdn : p ∣ n := dvd_of_dvd_two_mul (cop2 hp hp2) (dvd_two_mul_of_src h h257pf hdp)
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdn, h.2.ne'⟩
  have hpos := fact_pos hpf
  have hev := hEven p hpf hp3
  exact (hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩

lemma dvd_n_from_257_pow {n p d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h257pf : 257 ∈ n.primeFactors)
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hd0 : 0 < d) (he_mod : n.factorization 257 % (2 * d) = d)
    (hpow : (257 : ZMod p) ^ d + 1 = 0) : p ∣ n := by
  have hdp : p ∣ 1 + 257 ^ n.factorization 257 := by
    rw [add_comm]
    exact dvd_pow_add_one_lift hd0 he_mod hpow
  exact dvd_of_dvd_two_mul (cop2 hp hp2) (dvd_two_mul_of_src h h257pf hdp)

lemma not_dvd_pow_add_one_mod {b e p d : ℕ} (hd : d ∣ e)
    (hpow : (b : ZMod p) ^ d = 1) (hp2 : p ≠ 2) (hp : p.Prime) :
    ¬ p ∣ b ^ e + 1 := by
  intro hdiv
  obtain ⟨k, rfl⟩ := hd
  have h0 : ((b ^ (d * k) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast at h0
  rw [pow_mul, hpow, one_pow] at h0
  have h2z : ((2 : ℕ) : ZMod p) = 0 := by
    calc ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 := by norm_num
      _ = 0 := h0
  have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2d)

lemma second_supplier_17_from_257 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (h2pf : 2 ∈ n.primeFactors) (h65pf : 65537 ∈ n.primeFactors)
    (h257pf : 257 ∈ n.primeFactors) (h17pf : 17 ∈ n.primeFactors)
    (h17_ge2 : 2 ≤ n.factorization 17)
    (hnot2 : ¬ 17 ∣ 2 ^ padicValNat 2 n + 1)
    (hnot65 : ¬ 17 ∣ 1 + 65537 ^ n.factorization 65537)
    (he_mod : n.factorization 257 % 8 = 4)
    (hnd : ¬ 17 ∣ n.factorization 257) :
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 17 ∧ r ≠ 257 ∧ r ≠ 65537 ∧ 17 ∣ 1 + r ^ n.factorization r := by
  let : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  set k := n.factorization 257 / 4
  have hodd_k : Odd k := ⟨n.factorization 257 / 8, by omega⟩
  have he_eq : n.factorization 257 = 4 * k := by dsimp only [k]; omega
  have hnot_17k : ¬ 17 ∣ k := fun hpk => hnd (he_eq ▸ dvd_mul_of_dvd_right hpk 4)
  have hd1 : 17 ∣ 257 ^ 4 + 1 := dvd_pow_add_one_of_zmod (by reduce_mod_char)
  have hnot2d : ¬ 17 ^ 2 ∣ 257 ^ 4 + 1 :=
    not_sq_dvd_pow_add_one_of_zmod (q := 289) (c := 85) (by norm_num) (by norm_num) (by norm_num)
      (by reduce_mod_char)
  have hnot_base : ¬ 17 ∣ 257 ^ 4 := fun hpb => by
    have h17eq := (Nat.prime_dvd_prime_iff_eq (by norm_num) (by norm_num : Nat.Prime 257)).mp
      ((by norm_num : Nat.Prime 17).dvd_of_dvd_pow hpb)
    omega
  have hlte := padicValNat.pow_add_pow (x := 257 ^ 4) (y := 1)
    (by norm_num) hd1 hnot_base hodd_k
  rw [one_pow, ← pow_mul, ← he_eq] at hlte
  have hv_base : padicValNat 17 (257 ^ 4 + 1) = 1 := by
    have hge1 : 1 ≤ padicValNat 17 (257 ^ 4 + 1) :=
      (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mp ((pow_one 17).symm ▸ hd1)
    have hlt2 : ¬ 2 ≤ padicValNat 17 (257 ^ 4 + 1) := fun h2' =>
      hnot2d ((padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mpr h2')
    omega
  have hv_k : padicValNat 17 k = 0 := padicValNat.eq_zero_of_not_dvd hnot_17k
  have h257term : (1 + 257 ^ n.factorization 257).factorization 17 = 1 := by
    rw [Nat.factorization_def _ (by norm_num), add_comm, hlte, hv_base, hv_k, add_zero]
  have h2term : (1 + 2 ^ n.factorization 2).factorization 17 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [Nat.factorization_def n Nat.prime_two, add_comm]
    exact hnot2
  have h65term : (1 + 65537 ^ n.factorization 65537).factorization 17 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hnot65
  have h17term : (1 + 17 ^ n.factorization 17).factorization 17 = 0 :=
    factorization_one_add_pow_self_zero (by norm_num) (fact_pos h17pf)
  have hsum := factorization_two_mul_sum (p := 17) h (by norm_num) (by norm_num)
  have h65_in1 : 65537 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h65pf⟩
  have h257_in2 : 257 ∈ (n.primeFactors.erase 2).erase 65537 :=
    Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_erase.mpr ⟨by norm_num, h257pf⟩⟩
  have h17_in3 : 17 ∈ ((n.primeFactors.erase 2).erase 65537).erase 257 :=
    Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_erase.mpr ⟨by norm_num, h17pf⟩⟩⟩
  rw [← Finset.add_sum_erase _ _ h2pf, ← Finset.add_sum_erase _ _ h65_in1,
    ← Finset.add_sum_erase _ _ h257_in2, ← Finset.add_sum_erase _ _ h17_in3] at hsum
  rw [h2term, h65term, h257term, h17term, zero_add, zero_add, zero_add] at hsum
  set rem := (((n.primeFactors.erase 2).erase 65537).erase 257).erase 17
  have hrem_ne : ∑ r ∈ rem, (1 + r ^ n.factorization r).factorization 17 ≠ 0 := by omega
  obtain ⟨r, hr, hrpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrem_ne
  have hr_17 : r ≠ 17 := Finset.ne_of_mem_erase hr
  have hr3 := Finset.mem_of_mem_erase hr
  have hr_257 : r ≠ 257 := Finset.ne_of_mem_erase hr3
  have hr2 := Finset.mem_of_mem_erase hr3
  have hr_65 : r ≠ 65537 := Finset.ne_of_mem_erase hr2
  have hr1 := Finset.mem_of_mem_erase hr2
  have hr_2 : r ≠ 2 := Finset.ne_of_mem_erase hr1
  have hrpf : r ∈ n.primeFactors := Finset.mem_of_mem_erase hr1
  exact ⟨r, hrpf, hr_2, hr_17, hr_257, hr_65, Nat.dvd_of_factorization_pos hrpos⟩

lemma two57_excess {n m : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (h2pf : 2 ∈ n.primeFactors) (h65pf : 65537 ∈ n.primeFactors) (h257pf : 257 ∈ n.primeFactors)
    (h257not2 : ¬ 257 ∣ 2 ^ padicValNat 2 n + 1)
    (he65_mod : n.factorization 65537 % 16 = 8)
    (hm : m + 1 ≤ n.factorization 257)
    (hnd257 : ¬ 257 ∣ n.factorization 65537) :
    m ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 257,
      (1 + r ^ n.factorization r).factorization 257 := by
  let : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  set k := n.factorization 65537 / 8
  have hodd_k : Odd k := ⟨n.factorization 65537 / 16, by omega⟩
  have he_eq : n.factorization 65537 = 8 * k := by dsimp only [k]; omega
  have hnot_257k : ¬ 257 ∣ k := fun hpk => hnd257 (he_eq ▸ dvd_mul_of_dvd_right hpk 8)
  have hd1 : 257 ∣ 65537 ^ 8 + 1 := dvd_pow_add_one_of_zmod (by reduce_mod_char)
  have hnot2d : ¬ 257 ^ 2 ∣ 65537 ^ 8 + 1 :=
    not_sq_dvd_pow_add_one_of_zmod (q := 66049) (c := 2313) (by norm_num) (by norm_num) (by norm_num)
      (by reduce_mod_char)
  have hnot_base : ¬ 257 ∣ 65537 ^ 8 := fun hpb => by
    have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num) fermat_four_prime).mp
      ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow hpb)
    omega
  have hlte := padicValNat.pow_add_pow (x := 65537 ^ 8) (y := 1)
    (by norm_num) hd1 hnot_base hodd_k
  rw [one_pow, ← pow_mul, ← he_eq] at hlte
  have hv_base : padicValNat 257 (65537 ^ 8 + 1) = 1 := by
    have hge1 : 1 ≤ padicValNat 257 (65537 ^ 8 + 1) :=
      (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mp ((pow_one 257).symm ▸ hd1)
    have hlt2 : ¬ 2 ≤ padicValNat 257 (65537 ^ 8 + 1) := fun h2' =>
      hnot2d ((padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mpr h2')
    omega
  have hv_k : padicValNat 257 k = 0 := padicValNat.eq_zero_of_not_dvd hnot_257k
  have h65term : (1 + 65537 ^ n.factorization 65537).factorization 257 = 1 := by
    rw [Nat.factorization_def _ (by norm_num), add_comm, hlte, hv_base, hv_k, add_zero]
  have h2term : (1 + 2 ^ n.factorization 2).factorization 257 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [Nat.factorization_def n Nat.prime_two, add_comm]
    exact h257not2
  have h257term : (1 + 257 ^ n.factorization 257).factorization 257 = 0 :=
    factorization_one_add_pow_self_zero (by norm_num) (fact_pos h257pf)
  have hsum := factorization_two_mul_sum (p := 257) h (by norm_num) (by norm_num)
  have h65_in1 : 65537 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h65pf⟩
  have h257_in2 : 257 ∈ (n.primeFactors.erase 2).erase 65537 :=
    Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_erase.mpr ⟨by norm_num, h257pf⟩⟩
  rw [← Finset.add_sum_erase _ _ h2pf, ← Finset.add_sum_erase _ _ h65_in1,
    ← Finset.add_sum_erase _ _ h257_in2] at hsum
  rw [h2term, h65term, h257term, zero_add, zero_add] at hsum
  omega

lemma companion_257_pow_two {n t u : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h257pf : 257 ∈ n.primeFactors)
    (_ht : 4 ≤ t) (hu : Odd u) (he : n.factorization 257 = 2 ^ t * u) :
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 257 ∧ r ∣ 257 ^ (2 ^ t) + 1 ∧ 2 ^ (t + 1) ∣ r - 1 := by
  have hmod4 : (257 ^ (2 ^ t) + 1) % 4 = 2 := by
    rw [Nat.add_mod, Nat.pow_mod]
    norm_num
  set M := (257 ^ (2 ^ t) + 1) / 2
  have h2M : 2 * M = 257 ^ (2 ^ t) + 1 := by omega
  have hModd : M % 2 = 1 := by omega
  have hMgt1 : 1 < M := by
    have h1 : 257 ^ 1 ≤ 257 ^ (2 ^ t) :=
      Nat.pow_le_pow_right (by norm_num) (pow_pos (by norm_num : 0 < 2) t)
    omega
  set r := M.minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrM : r ∣ M := Nat.minFac_dvd M
  have hr2 : r ≠ 2 := fun h2r => by
    have : 2 ∣ M := h2r ▸ hrM
    omega
  have hrd : r ∣ 257 ^ (2 ^ t) + 1 := hrM.trans ⟨2, by rw [mul_comm, h2M]⟩
  have hr257 : r ≠ 257 := fun h257r => by
    have hpow : 257 ∣ 257 ^ (2 ^ t) := dvd_pow_self 257 (pow_ne_zero t (by norm_num))
    exact (by norm_num : Nat.Prime 257).not_dvd_one ((Nat.dvd_add_iff_right hpow).mpr (h257r ▸ hrd))
  have hlift : 257 ^ (2 ^ t) + 1 ∣ 1 + 257 ^ n.factorization 257 := by
    have hl := hu.nat_add_dvd_pow_add_pow (257 ^ (2 ^ t)) 1
    rw [one_pow, ← pow_mul, ← he, add_comm (257 ^ n.factorization 257) 1] at hl
    exact hl
  have hrn : r ∣ n := dvd_of_dvd_two_mul (cop2 hrp hr2) (dvd_two_mul_of_src h h257pf (hrd.trans hlift))
  have hrpf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrn, h.2.ne'⟩
  let : Fact r.Prime := ⟨hrp⟩
  have hz0 : ((257 ^ (2 ^ t) + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hrd
  push_cast at hz0
  have hneg : (257 : ZMod r) ^ (2 ^ t) = -1 := eq_neg_of_add_eq_zero_left hz0
  have hF : (257 : ZMod r) ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg, neg_one_sq]
  have hB : (257 : ZMod r) ^ (2 ^ t) ≠ 1 := by
    rw [hneg]
    intro hbad
    have h2z : ((2 : ℕ) : ZMod r) = 0 := by
      calc ((2 : ℕ) : ZMod r) = (1 : ZMod r) + 1 := by norm_num
        _ = (1 : ZMod r) + (-1 : ZMod r) := congrArg ((1 : ZMod r) + ·) hbad.symm
        _ = 0 := by ring
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp h2z))
  have hnz : (257 : ZMod r) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (pow_ne_zero _ (by norm_num))] at hF
    exact zero_ne_one hF
  have ho : orderOf (257 : ZMod r) = 2 ^ (t + 1) := orderOf_eq_prime_pow hB hF
  have hord : 2 ^ (t + 1) ∣ r - 1 := by
    simpa only [ho] using ZMod.orderOf_dvd_card_sub_one hnz
  exact ⟨r, hrpf, hr2, hr257, hrd, hord⟩

lemma fact_eq_one_of_not_mem_S {n p : ℕ} {S : Finset ℕ} (hn0 : n ≠ 0)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hppf : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hpS : p ∉ S) :
    n.factorization p = 1 := by
  have hp := Nat.prime_of_mem_primeFactors hppf
  have hpos := fact_pos hppf
  have hnot2 : ¬ 2 ≤ n.factorization p := fun he =>
    hpS ((hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
  omega

lemma dvd_n_of_simple_dvd {n p q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hppf : p ∈ n.primeFactors) (hp1 : n.factorization p = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : q ∣ 1 + p) : q ∣ n := by
  have hd : q ∣ 1 + p ^ n.factorization p := by simpa [hp1] using hdvd
  exact dvd_of_dvd_two_mul (cop2 hq hq2) (dvd_two_mul_of_src h hppf hd)

lemma mem_S_of_simple_dvd_mod3 {n p q : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (hppf : p ∈ n.primeFactors) (hp1 : n.factorization p = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q % 3 = 2) (hdvd : q ∣ 1 + p) : q ∈ S := by
  have hdn : q ∣ n := dvd_n_of_simple_dvd h hppf hp1 hq hq2 hdvd
  have hqpf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdn, h.2.ne'⟩
  have hpos := fact_pos hqpf
  have hev := hEven q hqpf hq3
  exact (hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩

lemma card_ge_five_of_mem {S : Finset ℕ} {a b c d e : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) : 5 ≤ S.card := by
  have hsub : ({a, b, c, d, e} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c, d, e} : Finset ℕ).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      Finset.card_insert_of_notMem (by simp [hcd, hce]),
      Finset.card_pair hde]
  simpa [hcard] using Finset.card_le_card hsub

lemma card_ge_five_of_four_large {S : Finset ℕ} {a b c d : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha7 : 7 ≤ a) (hb7 : 7 ≤ b) (hc7 : 7 ≤ c) (hd7 : 7 ≤ d)
    (hprod : (((a : ℚ) ^ 2 + 1) / ((a : ℚ) * ((a : ℚ) - 6))) *
      ((((b : ℚ) ^ 2 + 1) / ((b : ℚ) * ((b : ℚ) - 6))) *
      ((((c : ℚ) ^ 2 + 1) / ((c : ℚ) * ((c : ℚ) - 6))) *
      (((d : ℚ) ^ 2 + 1) / ((d : ℚ) * ((d : ℚ) - 6))))) ≤ 69 / 50)
    (hnot : ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50)) :
    5 ≤ S.card := by
  have hsub : ({a, b, c, d} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({a, b, c, d} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_pair hcd]
  have h4 : 4 ≤ S.card := by
    have := Finset.card_le_card hsub
    rwa [hcard4] at this
  by_contra hlt
  have hc4 : S.card = 4 := by omega
  have hSeq : S = {a, b, c, d} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hc4, hcard4])).symm
  apply hnot
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [hSeq] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> omega
  · rw [hc4, hSeq, Finset.prod_insert (by simp [hab, hac, had]),
      Finset.prod_insert (by simp [hbc, hbd]), Finset.prod_pair hcd]
    have h1 : (a : ℚ) - 2 - (4 : ℕ) = (a : ℚ) - 6 := by push_cast; ring
    have h2' : (b : ℚ) - 2 - (4 : ℕ) = (b : ℚ) - 6 := by push_cast; ring
    have h3' : (c : ℚ) - 2 - (4 : ℕ) = (c : ℚ) - 6 := by push_cast; ring
    have h4' : (d : ℚ) - 2 - (4 : ℕ) = (d : ℚ) - 6 := by push_cast; ring
    rw [h1, h2', h3', h4']
    exact hprod

-- Section 3. Main theorem combining all four 2-adic branches of n.factorization 257.

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4),
    fun n h S hS hCard hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65 h257 h257sup => ?_⟩
  rcases h257 with ⟨h257S, h311S, h257even, h257not2⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (dvd_iff_padicValNat_ne_zero hn0).mpr (by omega), hn0⟩
  have h65pf : 65537 ∈ n.primeFactors := by
    obtain ⟨hp, _, hsq⟩ := (hS 65537).mp hFer
    exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 65537 (by norm_num)).trans hsq, hn0⟩
  have h257pf : 257 ∈ n.primeFactors := by
    obtain ⟨hp, _, hsq⟩ := (hS 257).mp h257S
    exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 257 (by norm_num)).trans hsq, hn0⟩
  have he_pos : 1 ≤ n.factorization 257 := fact_pos h257pf
  have ha4 : 4 ∣ padicValNat 2 n := by omega
  have ha8 : 8 ∣ padicValNat 2 n := by omega
  have he65_4 : 4 ∣ n.factorization 65537 := by omega
  have he65_8 : 8 ∣ n.factorization 65537 := by omega
  have h4cases : n.factorization 257 % 4 = 2 ∨ n.factorization 257 % 8 = 4 ∨
      n.factorization 257 % 16 = 8 ∨ 16 ∣ n.factorization 257 := by omega
  rcases h4cases with hc1 | hc2 | hc3 | hc4
  · -- Branch H1: e257 % 4 = 2
    have h5S : 5 ∈ S := mem_S_from_257_pow (d := 2) h hS hEven h257pf (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hc1 (by reduce_mod_char)
    have h1321n : 1321 ∣ n := dvd_n_from_257_pow (d := 2) h h257pf lprime_1321 (by norm_num)
      (by norm_num) hc1 (by reduce_mod_char)
    have h5pf : 5 ∈ n.primeFactors := by
      obtain ⟨hp, _, hsq⟩ := (hS 5).mp h5S
      exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 5 (by norm_num)).trans hsq, hn0⟩
    have h5even : 2 ∣ n.factorization 5 := Nat.dvd_of_mod_eq_zero (hEven 5 h5pf (by norm_num))
    have h5not2 : ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 :=
      not_dvd_pow_add_one_mod ha4 (by reduce_mod_char) (by norm_num) (by norm_num)
    have h5not65 : ¬ 5 ∣ 1 + 65537 ^ n.factorization 65537 := by
      rw [add_comm]
      exact not_dvd_pow_add_one_mod he65_4 (by reduce_mod_char) (by norm_num) (by norm_num)
    have h1321pf : 1321 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨lprime_1321, h1321n, hn0⟩
    by_cases h1321S : 1321 ∈ S
    · have hcard5 : 5 ≤ S.card :=
        card_ge_five_of_mem h5S h257S h1321S hFer h311S
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      exact (h1 n h S hS hcard5 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65
        ⟨h257S, h311S, h257even, h257not2⟩ h257sup hc1
        ⟨h5S, h1321n, h5even, h5not2, h5not65⟩ (Or.inl h1321S)).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · have h1321_1 : n.factorization 1321 = 1 :=
        fact_eq_one_of_not_mem_S hn0 hS h1321pf (by norm_num) h1321S
      have h661n : 661 ∣ n := dvd_n_of_simple_dvd h h1321pf h1321_1 (by norm_num) (by norm_num) (by norm_num)
      have h661pf : 661 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h661n, hn0⟩
      by_cases h661S : 661 ∈ S
      · have hcard5 : 5 ≤ S.card :=
          card_ge_five_of_mem h5S h257S h661S hFer h311S
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
        exact (h1 n h S hS hcard5 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65
          ⟨h257S, h311S, h257even, h257not2⟩ h257sup hc1
          ⟨h5S, h1321n, h5even, h5not2, h5not65⟩ (Or.inr ⟨h1321_1, h661n, Or.inl h661S⟩)).trans
          ((le_max_left _ _).trans (le_max_left _ _))
      · have h661_1 : n.factorization 661 = 1 :=
          fact_eq_one_of_not_mem_S hn0 hS h661pf (by norm_num) h661S
        have h331n : 331 ∣ n := dvd_n_of_simple_dvd h h661pf h661_1 (by norm_num) (by norm_num) (by norm_num)
        have h331pf : 331 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h331n, hn0⟩
        by_cases h331S : 331 ∈ S
        · have hcard5 : 5 ≤ S.card :=
            card_ge_five_of_mem h5S h257S h331S hFer h311S
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num)
          exact (h1 n h S hS hcard5 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65
            ⟨h257S, h311S, h257even, h257not2⟩ h257sup hc1
            ⟨h5S, h1321n, h5even, h5not2, h5not65⟩
            (Or.inr ⟨h1321_1, h661n, Or.inr ⟨h661_1, h331n, Or.inl h331S⟩⟩)).trans
            ((le_max_left _ _).trans (le_max_left _ _))
        · have h331_1 : n.factorization 331 = 1 :=
            fact_eq_one_of_not_mem_S hn0 hS h331pf (by norm_num) h331S
          have h83S : 83 ∈ S := mem_S_of_simple_dvd_mod3 h hS hEven h331pf h331_1
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hcard5 : 5 ≤ S.card :=
            card_ge_five_of_mem h5S h83S h257S hFer h311S
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num)
          exact (h1 n h S hS hcard5 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65
            ⟨h257S, h311S, h257even, h257not2⟩ h257sup hc1
            ⟨h5S, h1321n, h5even, h5not2, h5not65⟩
            (Or.inr ⟨h1321_1, h661n, Or.inr ⟨h661_1, h331n, Or.inr ⟨h331_1, h83S⟩⟩⟩)).trans
            ((le_max_left _ _).trans (le_max_left _ _))
  · -- Branch H2: e257 % 8 = 4
    have h17S : 17 ∈ S := mem_S_from_257_pow (d := 4) h hS hEven h257pf (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hc2 (by reduce_mod_char)
    have h128S : 128307953 ∈ S := mem_S_from_257_pow (d := 4) h hS hEven h257pf lprime_128307953
      (by norm_num) (by norm_num) (by norm_num) hc2 (by reduce_mod_char)
    have hcard5 : 5 ≤ S.card :=
      card_ge_five_of_mem h17S h257S hFer h311S h128S
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    have h17pf : 17 ∈ n.primeFactors := by
      obtain ⟨hp, _, hsq⟩ := (hS 17).mp h17S
      exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 17 (by norm_num)).trans hsq, hn0⟩
    have h17even : 2 ∣ n.factorization 17 := Nat.dvd_of_mod_eq_zero (hEven 17 h17pf (by norm_num))
    have h17not2 : ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 :=
      not_dvd_pow_add_one_mod ha8 (by reduce_mod_char) (by norm_num) (by norm_num)
    have h17not65 : ¬ 17 ∣ 1 + 65537 ^ n.factorization 65537 := by
      rw [add_comm]
      exact not_dvd_pow_add_one_mod he65_8 (by reduce_mod_char) (by norm_num) (by norm_num)
    have h17sup : ¬ 17 ∣ n.factorization 257 →
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 17 ∧ r ≠ 257 ∧ r ≠ 65537 ∧ 17 ∣ 1 + r ^ n.factorization r :=
      second_supplier_17_from_257 h h2pf h65pf h257pf h17pf
        (((by norm_num : Nat.Prime 17).pow_dvd_iff_le_factorization hn0).mp ((hS 17).mp h17S).2.2)
        h17not2 h17not65 hc2
    have hex : ¬ 257 ∣ n.factorization 65537 →
        3 ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 257,
          (1 + r ^ n.factorization r).factorization 257 := fun hnd =>
      two57_excess h h2pf h65pf h257pf h257not2 he65 (by omega) hnd
    exact (h2 n h S hS hcard5 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65
      ⟨h257S, h311S, h257even, h257not2⟩ h257sup hc2
      ⟨h17S, h128S, h17even, h17not2, h17not65⟩ h17sup hex).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · -- Branch H3: e257 % 16 = 8
    have h1601S : 1601 ∈ S := mem_S_from_257_pow (d := 8) h hS hEven h257pf lprime_1601 (by norm_num)
      (by norm_num) (by norm_num) hc3 (by reduce_mod_char)
    have h15377S : 15377 ∈ S := mem_S_from_257_pow (d := 8) h hS hEven h257pf lprime_15377 (by norm_num)
      (by norm_num) (by norm_num) hc3 (by reduce_mod_char)
    have h193n : 193 ∣ n := dvd_n_from_257_pow (d := 8) h h257pf (by norm_num) (by norm_num)
      (by norm_num) hc3 (by reduce_mod_char)
    have h12097n : 12097 ∣ n := dvd_n_from_257_pow (d := 8) h h257pf lprime_12097 (by norm_num)
      (by norm_num) hc3 (by reduce_mod_char)
    have h165553n : 165553 ∣ n := dvd_n_from_257_pow (d := 8) h h257pf lprime_165553 (by norm_num)
      (by norm_num) hc3 (by reduce_mod_char)
    have hcard5 : 5 ≤ S.card :=
      card_ge_five_of_mem h257S h1601S h15377S hFer h311S
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    have hex : ¬ 257 ∣ n.factorization 65537 →
        7 ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 257,
          (1 + r ^ n.factorization r).factorization 257 := fun hnd =>
      two57_excess h h2pf h65pf h257pf h257not2 he65 (by omega) hnd
    exact (h3 n h S hS hcard5 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65
      ⟨h257S, h311S, h257even, h257not2⟩ h257sup hc3
      ⟨h1601S, h15377S, h193n, h12097n, h165553n⟩ hex).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · -- Branch H4: 16 | e257
    have he16 : 16 ≤ n.factorization 257 := Nat.le_of_dvd he_pos hc4
    have hmod16 : n.factorization 257 % 32 = 16 →
        25409 ∈ S ∧ 97 ∣ n ∧ 5857 ∣ n ∧ 5 ≤ S.card := fun hm16 => by
      have h25409S : 25409 ∈ S := mem_S_from_257_pow (d := 16) h hS hEven h257pf lprime_25409
        (by norm_num) (by norm_num) (by norm_num) hm16 (by reduce_mod_char)
      have h97n : 97 ∣ n := dvd_n_from_257_pow (d := 16) h h257pf (by norm_num) (by norm_num)
        (by norm_num) hm16 (by reduce_mod_char)
      have h5857n : 5857 ∣ n := dvd_n_from_257_pow (d := 16) h h257pf lprime_5857 (by norm_num)
        (by norm_num) hm16 (by reduce_mod_char)
      have hcard5 : 5 ≤ S.card :=
        card_ge_five_of_four_large h257S h25409S hFer h311S
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsp
      exact ⟨h25409S, h97n, h5857n, hcard5⟩
    have hmod32 : n.factorization 257 % 64 = 32 → 80897 ∈ S ∧ 5 ≤ S.card := fun hm32 => by
      have h80897S : 80897 ∈ S := mem_S_from_257_pow (d := 32) h hS hEven h257pf lprime_80897
        (by norm_num) (by norm_num) (by norm_num) hm32 (by reduce_mod_char)
      have hcard5 : 5 ≤ S.card :=
        card_ge_five_of_four_large h257S hFer h80897S h311S
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsp
      exact ⟨h80897S, hcard5⟩
    have hcomp : ∀ t u, 4 ≤ t → Odd u → n.factorization 257 = 2 ^ t * u →
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 257 ∧ r ∣ 257 ^ (2 ^ t) + 1 ∧ 2 ^ (t + 1) ∣ r - 1 :=
      fun t u ht hu he => companion_257_pow_two h h257pf ht hu he
    have hex : ¬ 257 ∣ n.factorization 65537 →
        15 ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 257,
          (1 + r ^ n.factorization r).factorization 257 := fun hnd =>
      two57_excess h h2pf h65pf h257pf h257not2 he65 (by omega) hnd
    exact (h4 n h S hS hCard hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65
      ⟨h257S, h311S, h257even, h257not2⟩ h257sup hc4 hmod16 hmod32 hcomp hex).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2_H3_R1
