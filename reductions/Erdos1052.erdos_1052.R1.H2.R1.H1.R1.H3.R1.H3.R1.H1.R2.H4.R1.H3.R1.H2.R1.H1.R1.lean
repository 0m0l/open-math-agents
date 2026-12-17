import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H3_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H4.R1.H3.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H4.R1.H3.R1.H2.R1.H1
-- Credit: @vidinsky

/-!
Splits the dyadic condition 64 ∣ padicValNat 2 n into padicValNat 2 n % 128 = 64 (H1)
and 128 ∣ padicValNat 2 n (H2).
In H1, 2 ^ 64 + 1 = 274177 * 67280421310721 divides 2 ^ a + 1. We certify via Lucas
primality (base 3) that 67280421310721 is prime; since 67280421310721 ≡ 2 (mod 3)
and 67280421310721 ≡ 8 (mod 9) while q % 9 ≠ 8, the seed-supplier clause forces
67280421310721 ∈ S (i.e. 67280421310721 ^ 2 ∣ n), alongside 274177 ∣ n and 256 ∣ q - 1.
In H2, 128 ∣ padicValNat 2 n yields 13313 ≤ q and 512 ∣ q - 1 via binary_seed_orders.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H3_R1_H2_R1_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H3_R1_H2_R1 (binary_seed_orders)

/-- Exact dyadic level v₂(n) ≡ 64 (mod 128): both F₆ prime factors enter n, with 67280421310721 ∈ S. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    56 / 55 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      q ∣ 2 ^ padicValNat 2 n + 1 ∧ 11777 ≤ q ∧ 256 ∣ q - 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 128 = 64 → 274177 ∣ n → 67280421310721 ∈ S →
    padicValNat 2 n ≤ A

/-- Higher dyadic level 128 ∣ v₂(n): the simple three-supplier satisfies 13313 ≤ q and 512 ∣ q - 1. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    56 / 55 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      q ∣ 2 ^ padicValNat 2 n + 1 ∧ 13313 ≤ q ∧ 512 ∣ q - 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    128 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

theorem prime_f6_large : Nat.Prime 67280421310721 := by
  apply lucas_primality 67280421310721 3
  · reduce_mod_char
  · intro q hq hd
    have hfac : (67280421310721 - 1 : ℕ) = 2 ^ 8 * 5 * 47 * 373 * 2998279 := by norm_num
    rw [hfac] at hd
    have hq_mem : q = 2 ∨ q = 5 ∨ q = 47 ∨ q = 373 ∨ q = 2998279 := by
      rcases hq.dvd_mul.mp hd with h1 | h5
      · rcases hq.dvd_mul.mp h1 with h2 | h4
        · rcases hq.dvd_mul.mp h2 with h3 | h3'
          · rcases hq.dvd_mul.mp h3 with h2pow | h5'
            · left
              exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2pow)
            · right; left
              exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5'
          · right; right; left
            exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3'
        · right; right; right; left
          exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h4
      · right; right; right; right
        exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5
    rcases hq_mem with rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem f6_large_dvd_seed {a : ℕ} (ha : a % 128 = 64) :
    67280421310721 ∣ 2 ^ a + 1 := by
  have heq : a = 64 * (2 * (a / 128) + 1) := by omega
  rw [heq, pow_mul]
  have hodd : Odd (2 * (a / 128) + 1) := ⟨a / 128, rfl⟩
  have h1 := Odd.nat_add_dvd_pow_add_pow (2 ^ 64) 1 hodd
  rw [one_pow] at h1
  have h2 : 67280421310721 ∣ 2 ^ 64 + 1 := ⟨274177, by norm_num⟩
  exact h2.trans h1

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H3_R1_H2_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn S hS hcard hlarge hrange hthree heven hq hsup hphase hphase' ha64 hF6
  obtain ⟨q, hqmem, hq3, hq9, hq1, hquniq, hcex, hcall, hpar, hqnd, hqseed, hq11777, hq13313⟩ := hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  have hq2 : 2 < q := by omega
  have hsplit : padicValNat 2 n % 128 = 64 ∨ 128 ∣ padicValNat 2 n := by omega
  rcases hsplit with h64 | h128
  · have h256 : 256 ∣ q - 1 :=
      (binary_seed_orders (s := 6) hqp hq2 (by decide) ha64 hqseed).2
    have hF6_big : 67280421310721 ∈ S := by
      have hdiv := f6_large_dvd_seed h64
      rcases hcall 67280421310721 prime_f6_large (by decide) hdiv with heq | hmem
      · exfalso
        rw [← heq] at hq9
        exact hq9 (by decide)
      · exact hmem
    have hq' : ∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
        (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
        (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
        (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
        (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
        (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
        q ∣ 2 ^ padicValNat 2 n + 1 ∧ 11777 ≤ q ∧ 256 ∣ q - 1 :=
      ⟨q, hqmem, hq3, hq9, hq1, hquniq, hcex, hcall, hpar, hqnd, hqseed, hq11777, h256⟩
    exact (hA1 n hn S hS hcard hlarge hrange hthree heven hq' hsup hphase hphase'
      h64 (hF6 h64) hF6_big).trans (le_max_left A1 A2)
  · have h512 : 512 ∣ q - 1 :=
      (binary_seed_orders (s := 7) hqp hq2 (by decide) h128 hqseed).2
    have hq' : ∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
        (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
        (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
        (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
        (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
        (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
        q ∣ 2 ^ padicValNat 2 n + 1 ∧ 13313 ≤ q ∧ 512 ∣ q - 1 :=
      ⟨q, hqmem, hq3, hq9, hq1, hquniq, hcex, hcall, hpar, hqnd, hqseed, hq13313 h128, h512⟩
    exact (hA2 n hn S hS hcard hlarge hrange hthree heven hq' hsup hphase hphase'
      h128).trans (le_max_right A1 A2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H3_R1_H2_R1_H1_R1
