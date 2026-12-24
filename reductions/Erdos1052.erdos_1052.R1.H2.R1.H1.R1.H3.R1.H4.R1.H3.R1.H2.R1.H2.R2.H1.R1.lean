import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R2.H1
-- Credit: @q1003107576-commits

/-!
Orthogonal 4-way reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R2.H1.R1`.

Extracts the unconditional `49477` cascade (`49477 ∈ S` or `1 + 49477 = 2*11*13*173` forcing
`11, 173 ∈ S`, `13 ∣ n`, and `5 ≤ S.card`), upgrading `4 ≤ S.card` globally, and splits the 2-adic
valuation of `n.factorization 5` (`2 | n.factorization 5`) into four exhaustive branches:
- Branch H1 (`e5 % 4 = 2`): forces `13 ∣ n` and cascades `1 + 13 = 2*7` (`7 ∣ n`) when `13 ∉ S`.
- Branch H2 (`e5 % 8 = 4`): forces `313 ∣ n`, cascades `313 → 157 → 79 ∣ n`, and proves
  LTE 5-adic valuation excess `≥ 3` from `n.factorization 65537 % 4 = 2`.
- Branch H3 (`e5 % 16 = 8`): forces `17, 11489 ∈ S` (upgrading `6 ≤ S.card`), proves
  `¬ 17 ∣ 2^a + 1` and `¬ 17 ∣ 1 + 65537^e65`, derives an LTE second-supplier witness for `17`,
  and proves LTE 5-adic valuation excess `≥ 7`.
- Branch H4 (`16 ∣ e5`): forces `2593, 29423041 ∣ n`, `11 ∈ S` when `29423041 ∉ S`, and
  `5 ≤ S.card` on `e5 % 32 = 16`; `641 ∈ S` and `5 ≤ S.card` on `e5 % 64 = 32`; an infinite 2-adic
  companion prime `r ∣ 5^(2^t) + 1` with `2^(t+1) ∣ r - 1` for all `t ≥ 4`; plus LTE 5-adic
  valuation excess `≥ 15`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2
  (lucas_ne_one lprime_49477 factorization_two_mul_sum factorization_one_add_pow_self_zero
   dvd_pow_add_one_lift dvd_pow_add_one_of_zmod not_sq_dvd_pow_add_one_of_zmod)
open Erdos1052FermatFour (fermat_four_prime)

def H1 : Prop :=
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
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q) →
    n.factorization 65537 % 4 = 2 →
    5 ∈ S ∧ 8681 ∈ S ∧ 49477 ∣ n ∧ 2 ∣ n.factorization 5 ∧ ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (¬ 5 ∣ n.factorization 65537 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ 65537 ∧ 5 ∣ 1 + r ^ n.factorization r) →
    (49477 ∈ S ∨ (n.factorization 49477 = 1 ∧ 11 ∈ S ∧ 13 ∣ n ∧ 173 ∈ S ∧ 5 ≤ S.card)) →
    n.factorization 5 % 4 = 2 →
    13 ∣ n ∧ (13 ∈ S ∨ (n.factorization 13 = 1 ∧ 7 ∣ n)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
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
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q) →
    n.factorization 65537 % 4 = 2 →
    5 ∈ S ∧ 8681 ∈ S ∧ 49477 ∣ n ∧ 2 ∣ n.factorization 5 ∧ ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (¬ 5 ∣ n.factorization 65537 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ 65537 ∧ 5 ∣ 1 + r ^ n.factorization r) →
    (49477 ∈ S ∨ (n.factorization 49477 = 1 ∧ 11 ∈ S ∧ 13 ∣ n ∧ 173 ∈ S ∧ 5 ≤ S.card)) →
    n.factorization 5 % 8 = 4 →
    313 ∣ n ∧ (313 ∈ S ∨ (n.factorization 313 = 1 ∧ 157 ∣ n ∧
      (157 ∈ S ∨ (n.factorization 157 = 1 ∧ 79 ∣ n)))) →
    (¬ 5 ∣ n.factorization 65537 →
      3 ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 5,
        (1 + r ^ n.factorization r).factorization 5) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 6 ≤ S.card →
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
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q) →
    n.factorization 65537 % 4 = 2 →
    5 ∈ S ∧ 8681 ∈ S ∧ 49477 ∣ n ∧ 2 ∣ n.factorization 5 ∧ ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (¬ 5 ∣ n.factorization 65537 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ 65537 ∧ 5 ∣ 1 + r ^ n.factorization r) →
    (49477 ∈ S ∨ (n.factorization 49477 = 1 ∧ 11 ∈ S ∧ 13 ∣ n ∧ 173 ∈ S ∧ 5 ≤ S.card)) →
    n.factorization 5 % 16 = 8 →
    17 ∈ S ∧ 11489 ∈ S ∧ 2 ∣ n.factorization 17 ∧
      ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 ∧ ¬ 17 ∣ 1 + 65537 ^ n.factorization 65537 →
    (¬ 17 ∣ n.factorization 5 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 17 ∧ r ≠ 5 ∧ r ≠ 65537 ∧ 17 ∣ 1 + r ^ n.factorization r) →
    (¬ 5 ∣ n.factorization 65537 →
      7 ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 5,
        (1 + r ^ n.factorization r).factorization 5) →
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
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q) →
    n.factorization 65537 % 4 = 2 →
    5 ∈ S ∧ 8681 ∈ S ∧ 49477 ∣ n ∧ 2 ∣ n.factorization 5 ∧ ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (¬ 5 ∣ n.factorization 65537 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ 65537 ∧ 5 ∣ 1 + r ^ n.factorization r) →
    (49477 ∈ S ∨ (n.factorization 49477 = 1 ∧ 11 ∈ S ∧ 13 ∣ n ∧ 173 ∈ S ∧ 5 ≤ S.card)) →
    16 ∣ n.factorization 5 →
    (n.factorization 5 % 32 = 16 →
      2593 ∣ n ∧ 29423041 ∣ n ∧ (29423041 ∈ S ∨ (n.factorization 29423041 = 1 ∧ 11 ∈ S)) ∧ 5 ≤ S.card) →
    (n.factorization 5 % 64 = 32 → 641 ∈ S ∧ 5 ≤ S.card) →
    (∀ t u, 4 ≤ t → Odd u → n.factorization 5 = 2 ^ t * u →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ∣ 5 ^ (2 ^ t) + 1 ∧ 2 ^ (t + 1) ∣ r - 1) →
    (¬ 5 ∣ n.factorization 65537 →
      15 ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 5,
        (1 + r ^ n.factorization r).factorization 5) →
    padicValNat 2 n ≤ A

-- Section 1. Lucas primality certificates.

lemma lprime_11489 : Nat.Prime 11489 := by
  apply lucas_primality 11489 (3 : ZMod 11489) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (11489 - 1 : ℕ) = 2 ^ 5 * 359 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)
    subst this
    exact lucas_ne_one (c := 11488) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 3625) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_2593 : Nat.Prime 2593 := by
  apply lucas_primality 2593 (7 : ZMod 2593) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (2593 - 1 : ℕ) = 2 ^ 5 * 3 ^ 4 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)
    subst this
    exact lucas_ne_one (c := 2592) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)
    subst this
    exact lucas_ne_one (c := 1137) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_1277 : Nat.Prime 1277 := by
  apply lucas_primality 1277 (2 : ZMod 1277) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (1277 - 1 : ℕ) = 2 ^ 2 * 11 * 29 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a)
      subst this
      exact lucas_ne_one (c := 1276) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 135) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 964) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_30649 : Nat.Prime 30649 := by
  apply lucas_primality 30649 (7 : ZMod 30649) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (30649 - 1 : ℕ) = 2 ^ 3 * 3 * 1277 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a)
      subst this
      exact lucas_ne_one (c := 30648) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 14750) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq lprime_1277).mp h2
    subst this
    exact lucas_ne_one (c := 13399) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_29423041 : Nat.Prime 29423041 := by
  apply lucas_primality 29423041 (11 : ZMod 29423041) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (29423041 - 1 : ℕ) = 2 ^ 6 * 3 * 5 * 30649 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · rcases hq.dvd_mul.mp h1a with h1a1 | h1a2
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a1)
        subst this
        exact lucas_ne_one (c := 29423040) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1a2
        subst this
        exact lucas_ne_one (c := 4924276) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 27948881) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq lprime_30649).mp h2
    subst this
    exact lucas_ne_one (c := 12180620) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

-- Section 2. Helper lemmas for 5-adic forcing, LTE suppliers, excess, cardinality, and companions.

lemma mem_S_from_5_pow {n p d : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (h5pf : 5 ∈ n.primeFactors)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2)
    (hd0 : 0 < d) (he_mod : n.factorization 5 % (2 * d) = d)
    (hpow : (5 : ZMod p) ^ d + 1 = 0) : p ∈ S := by
  have hdp : p ∣ 1 + 5 ^ n.factorization 5 := by
    rw [add_comm]
    exact dvd_pow_add_one_lift hd0 he_mod hpow
  have hdn : p ∣ n := dvd_of_dvd_two_mul (cop2 hp hp2) (dvd_two_mul_of_src h h5pf hdp)
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdn, h.2.ne'⟩
  have hpos := fact_pos hpf
  have hev := hEven p hpf hp3
  exact (hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩

lemma dvd_n_from_5_pow {n p d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h5pf : 5 ∈ n.primeFactors)
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hd0 : 0 < d) (he_mod : n.factorization 5 % (2 * d) = d)
    (hpow : (5 : ZMod p) ^ d + 1 = 0) : p ∣ n := by
  have hdp : p ∣ 1 + 5 ^ n.factorization 5 := by
    rw [add_comm]
    exact dvd_pow_add_one_lift hd0 he_mod hpow
  exact dvd_of_dvd_two_mul (cop2 hp hp2) (dvd_two_mul_of_src h h5pf hdp)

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

lemma not_dvd_65537_17_of_mod4_eq_2 {e : ℕ} (he : e % 4 = 2) :
    ¬ 17 ∣ 1 + 65537 ^ e := by
  intro hdiv
  have h0 : ((1 + 65537 ^ e : ℕ) : ZMod 17) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast at h0
  rw [add_comm] at h0
  have hneg : (65537 : ZMod 17) ^ e = -1 := eq_neg_of_add_eq_zero_left h0
  have hlhs : (65537 : ZMod 17) ^ (2 * e) = 1 := by
    rw [mul_comm, pow_mul, hneg, neg_one_sq]
  have h8 : (65537 : ZMod 17) ^ 8 = 1 := by reduce_mod_char
  have h4 : (65537 : ZMod 17) ^ 4 = -1 := by reduce_mod_char
  have heq : 2 * e = 8 * (e / 4) + 4 := by omega
  have hrhs : (65537 : ZMod 17) ^ (2 * e) = -1 := by
    rw [heq, pow_add, pow_mul, h8, one_pow, one_mul, h4]
  have h1neg : (1 : ZMod 17) = -1 := hlhs.symm.trans hrhs
  have h2z : ((2 : ℕ) : ZMod 17) = 0 := by
    calc ((2 : ℕ) : ZMod 17) = (1 : ZMod 17) + 1 := by norm_num
      _ = -1 + 1 := congrArg (· + (1 : ZMod 17)) h1neg
      _ = 0 := by ring
  have h2d : 17 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 17).mp h2z
  exact (by norm_num : ¬ 17 ∣ 2) h2d

lemma second_supplier_17_from_5 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (h2pf : 2 ∈ n.primeFactors) (h65pf : 65537 ∈ n.primeFactors)
    (h5pf : 5 ∈ n.primeFactors) (h17pf : 17 ∈ n.primeFactors)
    (h17_ge2 : 2 ≤ n.factorization 17)
    (hnot2 : ¬ 17 ∣ 2 ^ padicValNat 2 n + 1)
    (hnot65 : ¬ 17 ∣ 1 + 65537 ^ n.factorization 65537)
    (he_mod : n.factorization 5 % 16 = 8)
    (hnd : ¬ 17 ∣ n.factorization 5) :
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 17 ∧ r ≠ 5 ∧ r ≠ 65537 ∧ 17 ∣ 1 + r ^ n.factorization r := by
  let : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  set k := n.factorization 5 / 8
  have hodd_k : Odd k := ⟨n.factorization 5 / 16, by omega⟩
  have he_eq : n.factorization 5 = 8 * k := by dsimp only [k]; omega
  have hnot_17k : ¬ 17 ∣ k := fun hpk => hnd (he_eq ▸ dvd_mul_of_dvd_right hpk 8)
  have hd1 : 17 ∣ 5 ^ 8 + 1 := dvd_pow_add_one_of_zmod (by reduce_mod_char)
  have hnot2d : ¬ 17 ^ 2 ∣ 5 ^ 8 + 1 :=
    not_sq_dvd_pow_add_one_of_zmod (q := 289) (c := 187) (by norm_num) (by norm_num) (by norm_num)
      (by reduce_mod_char)
  have hnot_base : ¬ 17 ∣ 5 ^ 8 := fun hpb => by
    have h17eq := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_five).mp
      ((by norm_num : Nat.Prime 17).dvd_of_dvd_pow hpb)
    omega
  have hlte := padicValNat.pow_add_pow (x := 5 ^ 8) (y := 1)
    (by norm_num) hd1 hnot_base hodd_k
  rw [one_pow, ← pow_mul, ← he_eq] at hlte
  have hv_base : padicValNat 17 (5 ^ 8 + 1) = 1 := by
    have hge1 : 1 ≤ padicValNat 17 (5 ^ 8 + 1) :=
      (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mp ((pow_one 17).symm ▸ hd1)
    have hlt2 : ¬ 2 ≤ padicValNat 17 (5 ^ 8 + 1) := fun h2' =>
      hnot2d ((padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mpr h2')
    omega
  have hv_k : padicValNat 17 k = 0 := padicValNat.eq_zero_of_not_dvd hnot_17k
  have h5term : (1 + 5 ^ n.factorization 5).factorization 17 = 1 := by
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
  have h5_in2 : 5 ∈ (n.primeFactors.erase 2).erase 65537 :=
    Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_erase.mpr ⟨by norm_num, h5pf⟩⟩
  have h17_in3 : 17 ∈ ((n.primeFactors.erase 2).erase 65537).erase 5 :=
    Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_erase.mpr ⟨by norm_num, h17pf⟩⟩⟩
  rw [← Finset.add_sum_erase _ _ h2pf, ← Finset.add_sum_erase _ _ h65_in1,
    ← Finset.add_sum_erase _ _ h5_in2, ← Finset.add_sum_erase _ _ h17_in3] at hsum
  rw [h2term, h65term, h5term, h17term, zero_add, zero_add, zero_add] at hsum
  set rem := (((n.primeFactors.erase 2).erase 65537).erase 5).erase 17
  have hrem_ne : ∑ r ∈ rem, (1 + r ^ n.factorization r).factorization 17 ≠ 0 := by omega
  obtain ⟨r, hr, hrpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrem_ne
  have hr_17 : r ≠ 17 := Finset.ne_of_mem_erase hr
  have hr3 := Finset.mem_of_mem_erase hr
  have hr_5 : r ≠ 5 := Finset.ne_of_mem_erase hr3
  have hr2 := Finset.mem_of_mem_erase hr3
  have hr_65 : r ≠ 65537 := Finset.ne_of_mem_erase hr2
  have hr1 := Finset.mem_of_mem_erase hr2
  have hr_2 : r ≠ 2 := Finset.ne_of_mem_erase hr1
  have hrpf : r ∈ n.primeFactors := Finset.mem_of_mem_erase hr1
  exact ⟨r, hrpf, hr_2, hr_17, hr_5, hr_65, Nat.dvd_of_factorization_pos hrpos⟩

lemma five_excess {n m : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (h2pf : 2 ∈ n.primeFactors) (h65pf : 65537 ∈ n.primeFactors) (h5pf : 5 ∈ n.primeFactors)
    (h5not2 : ¬ 5 ∣ 2 ^ padicValNat 2 n + 1)
    (he65_mod : n.factorization 65537 % 4 = 2)
    (hm : m + 1 ≤ n.factorization 5)
    (hnd5 : ¬ 5 ∣ n.factorization 65537) :
    m ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 5,
      (1 + r ^ n.factorization r).factorization 5 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  set k := n.factorization 65537 / 2
  have hodd_k : Odd k := ⟨n.factorization 65537 / 4, by omega⟩
  have he_eq : n.factorization 65537 = 2 * k := by dsimp only [k]; omega
  have hnot_5k : ¬ 5 ∣ k := fun hpk => hnd5 (he_eq ▸ dvd_mul_of_dvd_right hpk 2)
  have hd1 : 5 ∣ 65537 ^ 2 + 1 := dvd_pow_add_one_of_zmod (by reduce_mod_char)
  have hnot2d : ¬ 5 ^ 2 ∣ 65537 ^ 2 + 1 :=
    not_sq_dvd_pow_add_one_of_zmod (q := 25) (c := 20) (by norm_num) (by norm_num) (by norm_num)
      (by reduce_mod_char)
  have hnot_base : ¬ 5 ∣ 65537 ^ 2 := fun hpb => by
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_five fermat_four_prime).mp
      (Nat.prime_five.dvd_of_dvd_pow hpb)
    omega
  have hlte := padicValNat.pow_add_pow (x := 65537 ^ 2) (y := 1)
    (by norm_num) hd1 hnot_base hodd_k
  rw [one_pow, ← pow_mul, ← he_eq] at hlte
  have hv_base : padicValNat 5 (65537 ^ 2 + 1) = 1 := by
    have hge1 : 1 ≤ padicValNat 5 (65537 ^ 2 + 1) :=
      (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mp ((pow_one 5).symm ▸ hd1)
    have hlt2 : ¬ 2 ≤ padicValNat 5 (65537 ^ 2 + 1) := fun h2' =>
      hnot2d ((padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mpr h2')
    omega
  have hv_k : padicValNat 5 k = 0 := padicValNat.eq_zero_of_not_dvd hnot_5k
  have h65term : (1 + 65537 ^ n.factorization 65537).factorization 5 = 1 := by
    rw [Nat.factorization_def _ Nat.prime_five, add_comm, hlte, hv_base, hv_k, add_zero]
  have h2term : (1 + 2 ^ n.factorization 2).factorization 5 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [Nat.factorization_def n Nat.prime_two, add_comm]
    exact h5not2
  have h5term : (1 + 5 ^ n.factorization 5).factorization 5 = 0 :=
    factorization_one_add_pow_self_zero Nat.prime_five (fact_pos h5pf)
  have hsum := factorization_two_mul_sum (p := 5) h Nat.prime_five (by norm_num)
  have h65_in1 : 65537 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h65pf⟩
  have h5_in2 : 5 ∈ (n.primeFactors.erase 2).erase 65537 :=
    Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_erase.mpr ⟨by norm_num, h5pf⟩⟩
  rw [← Finset.add_sum_erase _ _ h2pf, ← Finset.add_sum_erase _ _ h65_in1,
    ← Finset.add_sum_erase _ _ h5_in2] at hsum
  rw [h2term, h65term, h5term, zero_add, zero_add] at hsum
  omega

lemma companion_5_pow_two {n t u : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h5pf : 5 ∈ n.primeFactors)
    (_ht : 4 ≤ t) (hu : Odd u) (he : n.factorization 5 = 2 ^ t * u) :
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ∣ 5 ^ (2 ^ t) + 1 ∧ 2 ^ (t + 1) ∣ r - 1 := by
  have hmod4 : (5 ^ (2 ^ t) + 1) % 4 = 2 := by
    rw [Nat.add_mod, Nat.pow_mod]
    norm_num
  set M := (5 ^ (2 ^ t) + 1) / 2
  have h2M : 2 * M = 5 ^ (2 ^ t) + 1 := by omega
  have hModd : M % 2 = 1 := by omega
  have hMgt1 : 1 < M := by
    have h1 : 5 ^ 1 ≤ 5 ^ (2 ^ t) :=
      Nat.pow_le_pow_right (by norm_num) (pow_pos (by norm_num : 0 < 2) t)
    omega
  set r := M.minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrM : r ∣ M := Nat.minFac_dvd M
  have hr2 : r ≠ 2 := fun h2r => by
    have : 2 ∣ M := h2r ▸ hrM
    omega
  have hrd : r ∣ 5 ^ (2 ^ t) + 1 := hrM.trans ⟨2, by rw [mul_comm, h2M]⟩
  have hr5 : r ≠ 5 := fun h5r => by
    have hpow : 5 ∣ 5 ^ (2 ^ t) := dvd_pow_self 5 (pow_ne_zero t (by norm_num))
    exact Nat.prime_five.not_dvd_one ((Nat.dvd_add_iff_right hpow).mpr (h5r ▸ hrd))
  have hlift : 5 ^ (2 ^ t) + 1 ∣ 1 + 5 ^ n.factorization 5 := by
    have hl := hu.nat_add_dvd_pow_add_pow (5 ^ (2 ^ t)) 1
    rw [one_pow, ← pow_mul, ← he, add_comm (5 ^ n.factorization 5) 1] at hl
    exact hl
  have hrn : r ∣ n := dvd_of_dvd_two_mul (cop2 hrp hr2) (dvd_two_mul_of_src h h5pf (hrd.trans hlift))
  have hrpf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrn, h.2.ne'⟩
  let : Fact r.Prime := ⟨hrp⟩
  have hz0 : ((5 ^ (2 ^ t) + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hrd
  push_cast at hz0
  have hneg : (5 : ZMod r) ^ (2 ^ t) = -1 := eq_neg_of_add_eq_zero_left hz0
  have hF : (5 : ZMod r) ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg, neg_one_sq]
  have hB : (5 : ZMod r) ^ (2 ^ t) ≠ 1 := by
    rw [hneg]
    intro hbad
    have h2z : ((2 : ℕ) : ZMod r) = 0 := by
      calc ((2 : ℕ) : ZMod r) = (1 : ZMod r) + 1 := by norm_num
        _ = (1 : ZMod r) + (-1 : ZMod r) := congrArg ((1 : ZMod r) + ·) hbad.symm
        _ = 0 := by ring
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp h2z))
  have hnz : (5 : ZMod r) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (pow_ne_zero _ (by norm_num))] at hF
    exact zero_ne_one hF
  have ho : orderOf (5 : ZMod r) = 2 ^ (t + 1) := orderOf_eq_prime_pow hB hF
  have hord : 2 ^ (t + 1) ∣ r - 1 := by
    simpa only [ho] using ZMod.orderOf_dvd_card_sub_one hnz
  exact ⟨r, hrpf, hr2, hr5, hrd, hord⟩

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

lemma card_ge_four_of_mem {S : Finset ℕ} {a b c d : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : 4 ≤ S.card := by
  have hsub : ({a, b, c, d} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c, d} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_pair hcd]
  simpa [hcard] using Finset.card_le_card hsub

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

lemma card_ge_six_of_mem {S : Finset ℕ} {a b c d e f : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) (hf : f ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) : 6 ≤ S.card := by
  have hsub : ({a, b, c, d, e, f} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c, d, e, f} : Finset ℕ).card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae, haf]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe, hbf]),
      Finset.card_insert_of_notMem (by simp [hcd, hce, hcf]),
      Finset.card_insert_of_notMem (by simp [hde, hdf]),
      Finset.card_pair hef]
  simpa [hcard] using Finset.card_le_card hsub

-- Section 3. Main theorem combining global 49477 cascade and 4-way 2-adic split on n.factorization 5.

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4),
    fun n h S hS hCard hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65 h5info h5sup => ?_⟩
  rcases h5info with ⟨h5S, h8681S, h49n, h5even, h5not2⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (dvd_iff_padicValNat_ne_zero hn0).mpr (by omega), hn0⟩
  have h65pf : 65537 ∈ n.primeFactors := by
    obtain ⟨hp, _, hsq⟩ := (hS 65537).mp hFer
    exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 65537 (by norm_num)).trans hsq, hn0⟩
  have h5pf : 5 ∈ n.primeFactors := by
    obtain ⟨hp, _, hsq⟩ := (hS 5).mp h5S
    exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 5 (by norm_num)).trans hsq, hn0⟩
  have he_pos : 1 ≤ n.factorization 5 := fact_pos h5pf
  have ha8 : 8 ∣ padicValNat 2 n := by omega
  have h49pf : 49477 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨lprime_49477, h49n, hn0⟩
  have h49_cases : 49477 ∈ S ∨ (n.factorization 49477 = 1 ∧ 11 ∈ S ∧ 13 ∣ n ∧ 173 ∈ S ∧ 5 ≤ S.card) := by
    by_cases h49S : 49477 ∈ S
    · exact Or.inl h49S
    · have h49_1 : n.factorization 49477 = 1 :=
        fact_eq_one_of_not_mem_S hn0 hS h49pf (by norm_num) h49S
      have h11S : 11 ∈ S := mem_S_of_simple_dvd_mod3 h hS hEven h49pf h49_1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h13n : 13 ∣ n := dvd_n_of_simple_dvd h h49pf h49_1 (by norm_num) (by norm_num) (by norm_num)
      have h173S : 173 ∈ S := mem_S_of_simple_dvd_mod3 h hS hEven h49pf h49_1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hcard5 : 5 ≤ S.card :=
        card_ge_five_of_mem h5S h11S h173S h8681S hFer
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      exact Or.inr ⟨h49_1, h11S, h13n, h173S, hcard5⟩
  have hcard4 : 4 ≤ S.card := by
    rcases h49_cases with h49S | ⟨_, _, _, _, hcard5⟩
    · exact card_ge_four_of_mem h5S h8681S h49S hFer
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · omega
  have h4cases : n.factorization 5 % 4 = 2 ∨ n.factorization 5 % 8 = 4 ∨
      n.factorization 5 % 16 = 8 ∨ 16 ∣ n.factorization 5 := by omega
  rcases h4cases with hc1 | hc2 | hc3 | hc4
  · -- Branch H1: e5 % 4 = 2
    have h13n : 13 ∣ n := dvd_n_from_5_pow (d := 2) h h5pf (by norm_num) (by norm_num)
      (by norm_num) hc1 (by reduce_mod_char)
    have h13pf : 13 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h13n, hn0⟩
    have h13_cases : 13 ∈ S ∨ (n.factorization 13 = 1 ∧ 7 ∣ n) := by
      by_cases h13S : 13 ∈ S
      · exact Or.inl h13S
      · have h13_1 : n.factorization 13 = 1 :=
          fact_eq_one_of_not_mem_S hn0 hS h13pf (by norm_num) h13S
        have h7n : 7 ∣ n := dvd_n_of_simple_dvd h h13pf h13_1 (by norm_num) (by norm_num) (by norm_num)
        exact Or.inr ⟨h13_1, h7n⟩
    exact (h1 n h S hS hcard4 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65
      ⟨h5S, h8681S, h49n, h5even, h5not2⟩ h5sup h49_cases hc1 ⟨h13n, h13_cases⟩).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · -- Branch H2: e5 % 8 = 4
    have h313n : 313 ∣ n := dvd_n_from_5_pow (d := 4) h h5pf (by norm_num) (by norm_num)
      (by norm_num) hc2 (by reduce_mod_char)
    have h313pf : 313 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h313n, hn0⟩
    have h313_cases : 313 ∈ S ∨ (n.factorization 313 = 1 ∧ 157 ∣ n ∧
        (157 ∈ S ∨ (n.factorization 157 = 1 ∧ 79 ∣ n))) := by
      by_cases h313S : 313 ∈ S
      · exact Or.inl h313S
      · have h313_1 : n.factorization 313 = 1 :=
          fact_eq_one_of_not_mem_S hn0 hS h313pf (by norm_num) h313S
        have h157n : 157 ∣ n := dvd_n_of_simple_dvd h h313pf h313_1 (by norm_num) (by norm_num) (by norm_num)
        have h157pf : 157 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h157n, hn0⟩
        by_cases h157S : 157 ∈ S
        · exact Or.inr ⟨h313_1, h157n, Or.inl h157S⟩
        · have h157_1 : n.factorization 157 = 1 :=
            fact_eq_one_of_not_mem_S hn0 hS h157pf (by norm_num) h157S
          have h79n : 79 ∣ n := dvd_n_of_simple_dvd h h157pf h157_1 (by norm_num) (by norm_num) (by norm_num)
          exact Or.inr ⟨h313_1, h157n, Or.inr ⟨h157_1, h79n⟩⟩
    have hex : ¬ 5 ∣ n.factorization 65537 →
        3 ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 5,
          (1 + r ^ n.factorization r).factorization 5 := fun hnd =>
      five_excess h h2pf h65pf h5pf h5not2 he65 (by omega) hnd
    exact (h2 n h S hS hcard4 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65
      ⟨h5S, h8681S, h49n, h5even, h5not2⟩ h5sup h49_cases hc2 ⟨h313n, h313_cases⟩ hex).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · -- Branch H3: e5 % 16 = 8
    have h17S : 17 ∈ S := mem_S_from_5_pow (d := 8) h hS hEven h5pf (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hc3 (by reduce_mod_char)
    have h11489S : 11489 ∈ S := mem_S_from_5_pow (d := 8) h hS hEven h5pf lprime_11489 (by norm_num)
      (by norm_num) (by norm_num) hc3 (by reduce_mod_char)
    have hcard6 : 6 ≤ S.card := by
      rcases h49_cases with h49S | ⟨_, h11S, _, h173S, _⟩
      · exact card_ge_six_of_mem h5S h17S h8681S h11489S h49S hFer
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      · exact card_ge_six_of_mem h5S h11S h17S h173S h8681S h11489S
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
    have h17pf : 17 ∈ n.primeFactors := by
      obtain ⟨hp, _, hsq⟩ := (hS 17).mp h17S
      exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 17 (by norm_num)).trans hsq, hn0⟩
    have h17even : 2 ∣ n.factorization 17 := Nat.dvd_of_mod_eq_zero (hEven 17 h17pf (by norm_num))
    have h17not2 : ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 :=
      not_dvd_pow_add_one_mod ha8 (by reduce_mod_char) (by norm_num) (by norm_num)
    have h17not65 : ¬ 17 ∣ 1 + 65537 ^ n.factorization 65537 :=
      not_dvd_65537_17_of_mod4_eq_2 he65
    have h17sup : ¬ 17 ∣ n.factorization 5 →
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 17 ∧ r ≠ 5 ∧ r ≠ 65537 ∧ 17 ∣ 1 + r ^ n.factorization r :=
      second_supplier_17_from_5 h h2pf h65pf h5pf h17pf
        (((by norm_num : Nat.Prime 17).pow_dvd_iff_le_factorization hn0).mp ((hS 17).mp h17S).2.2)
        h17not2 h17not65 hc3
    have hex : ¬ 5 ∣ n.factorization 65537 →
        7 ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 5,
          (1 + r ^ n.factorization r).factorization 5 := fun hnd =>
      five_excess h h2pf h65pf h5pf h5not2 he65 (by omega) hnd
    exact (h3 n h S hS hcard6 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65
      ⟨h5S, h8681S, h49n, h5even, h5not2⟩ h5sup h49_cases hc3
      ⟨h17S, h11489S, h17even, h17not2, h17not65⟩ h17sup hex).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · -- Branch H4: 16 | e5
    have he16 : 16 ≤ n.factorization 5 := Nat.le_of_dvd he_pos hc4
    have hmod16 : n.factorization 5 % 32 = 16 →
        2593 ∣ n ∧ 29423041 ∣ n ∧ (29423041 ∈ S ∨ (n.factorization 29423041 = 1 ∧ 11 ∈ S)) ∧ 5 ≤ S.card :=
      fun hm16 => by
        have h2593n : 2593 ∣ n := dvd_n_from_5_pow (d := 16) h h5pf lprime_2593 (by norm_num)
          (by norm_num) hm16 (by reduce_mod_char)
        have h294n : 29423041 ∣ n := dvd_n_from_5_pow (d := 16) h h5pf lprime_29423041 (by norm_num)
          (by norm_num) hm16 (by reduce_mod_char)
        have h294pf : 29423041 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨lprime_29423041, h294n, hn0⟩
        by_cases h294S : 29423041 ∈ S
        · have hcard5 : 5 ≤ S.card := by
            rcases h49_cases with h49S | ⟨_, _, _, _, h5c⟩
            · exact card_ge_five_of_mem h5S h8681S h49S hFer h294S
                (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num) (by norm_num) (by norm_num)
                (by norm_num) (by norm_num) (by norm_num)
            · exact h5c
          exact ⟨h2593n, h294n, Or.inl h294S, hcard5⟩
        · have h294_1 : n.factorization 29423041 = 1 :=
            fact_eq_one_of_not_mem_S hn0 hS h294pf (by norm_num) h294S
          have h11S : 11 ∈ S := mem_S_of_simple_dvd_mod3 h hS hEven h294pf h294_1
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hcard5 : 5 ≤ S.card := by
            rcases h49_cases with h49S | ⟨_, _, _, _, h5c⟩
            · exact card_ge_five_of_mem h5S h11S h8681S h49S hFer
                (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num) (by norm_num) (by norm_num)
                (by norm_num) (by norm_num) (by norm_num)
            · exact h5c
          exact ⟨h2593n, h294n, Or.inr ⟨h294_1, h11S⟩, hcard5⟩
    have hmod32 : n.factorization 5 % 64 = 32 → 641 ∈ S ∧ 5 ≤ S.card := fun hm32 => by
      have h641S : 641 ∈ S := mem_S_from_5_pow (d := 32) h hS hEven h5pf (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm32 (by reduce_mod_char)
      have hcard5 : 5 ≤ S.card := by
        rcases h49_cases with h49S | ⟨_, _, _, _, h5c⟩
        · exact card_ge_five_of_mem h5S h641S h8681S h49S hFer
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
        · exact h5c
      exact ⟨h641S, hcard5⟩
    have hcomp : ∀ t u, 4 ≤ t → Odd u → n.factorization 5 = 2 ^ t * u →
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ∣ 5 ^ (2 ^ t) + 1 ∧ 2 ^ (t + 1) ∣ r - 1 :=
      fun t u ht hu he => companion_5_pow_two h h5pf ht hu he
    have hex : ¬ 5 ∣ n.factorization 65537 →
        15 ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 5,
          (1 + r ^ n.factorization r).factorization 5 := fun hnd =>
      five_excess h h2pf h65pf h5pf h5not2 he65 (by omega) hnd
    exact (h4 n h S hS hcard4 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65
      ⟨h5S, h8681S, h49n, h5even, h5not2⟩ h5sup h49_cases hc4 hmod16 hmod32 hcomp hex).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2_H1_R1
