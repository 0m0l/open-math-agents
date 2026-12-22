import OMAStatements.S_oeis_a291615
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

-- Reduction oeis-a291615.R1 of A291615: for every odd prime p there is a prime q < p that is a
-- primitive root modulo p and also modulo prime(q).
-- Credit: @vmancier
-- Proves eligibility (IsPrimitiveRootMod q (nthPrime q)) for q in {2, 3, 7, 11, 13}, then
-- eliminates all 24 odd primes in (2, 100] with explicit witnesses, all Fermat primes
-- p = 2^a + 1 > 100 via q = 3 and quadratic reciprocity, and all safe primes p = 2r + 1 > 100
-- lying in p = 3 (mod 8), p in {1,2,4} (mod 7), p in {1,3,4,5,9} (mod 11), or
-- p in {2,5,6,7,8,11} (mod 13) via q in {2, 7, 11, 13} and quadratic reciprocity.
-- Leaves H1 (remaining p = 1 (mod 4) > 100) and H2 (remaining p = 3 (mod 4) > 100).

namespace OMA.R_oeis_a291615_R1

open OMA.S_oeis_a291615

/-- Remaining primes p > 100 with p = 1 (mod 4) that are not Fermat primes. -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 100 < p → p % 4 = 1 → (¬ ∃ a : ℕ, p = 2 ^ a + 1) →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ OMA.S_oeis_a291615.IsPrimitiveRootMod q p ∧
      OMA.S_oeis_a291615.IsPrimitiveRootMod q (OMA.S_oeis_a291615.nthPrime q)

/-- Remaining primes p > 100 with p = 3 (mod 4) outside the eliminated safe-prime classes. -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 100 < p → p % 4 = 3 →
    (¬ (Nat.Prime ((p - 1) / 2) ∧
      (p % 8 = 3 ∨
       p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 ∨
       p % 11 = 1 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9 ∨
       p % 13 = 2 ∨ p % 13 = 5 ∨ p % 13 = 6 ∨ p % 13 = 7 ∨ p % 13 = 8 ∨ p % 13 = 11))) →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ OMA.S_oeis_a291615.IsPrimitiveRootMod q p ∧
      OMA.S_oeis_a291615.IsPrimitiveRootMod q (OMA.S_oeis_a291615.nthPrime q)

section Helpers

private theorem natCast_ne_zero_of_pos_lt {p g : ℕ} (h0 : 0 < g) (hlt : g < p) :
    (g : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ g := (ZMod.natCast_eq_zero_iff g p).mp h
  exact absurd (Nat.le_of_dvd h0 hdvd) (not_le_of_gt hlt)

private theorem neg_one_ne_one_zmod {p : ℕ} (hp2 : 2 < p) : (-1 : ZMod p) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod p) = 0 := by
    have : (1 : ZMod p) + 1 = 0 := by
      have h' := congrArg (fun x => x + 1) h
      simpa using h'.symm
    exact_mod_cast this
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  exact absurd (Nat.le_of_dvd (by decide) hdvd) (not_le_of_gt hp2)

private theorem orderOf_eq_of_max_divisors {p g : ℕ} (hp : p.Prime)
    (hg0 : 0 < g) (hgp : g < p) (qs : List ℕ)
    (hcov : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∈ qs)
    (hpow : ∀ q ∈ qs, g ^ ((p - 1) / q) % p ≠ 1) :
    IsPrimitiveRootMod g p := by
  have : Fact p.Prime := ⟨hp⟩
  have hg : (g : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt hg0 hgp
  have hdvd : orderOf (g : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hg)
  have hpos : 0 < p - 1 := by
    have := hp.two_le
    omega
  have hle : orderOf (g : ZMod p) ≤ p - 1 := Nat.le_of_dvd hpos hdvd
  by_contra hne
  have hlt : orderOf (g : ZMod p) < p - 1 := lt_of_le_of_ne hle hne
  obtain ⟨k, hk⟩ := hdvd
  have hk_ne_zero : k ≠ 0 := by
    intro h0
    simp [h0] at hk
    omega
  have hk_ne_one : k ≠ 1 := by
    intro h1
    simp [h1] at hk
    omega
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk_ne_one
  have hqp : q ∣ p - 1 := hqk.trans ⟨orderOf (g : ZMod p), by rw [hk, mul_comm]⟩
  have hdvd_div : orderOf (g : ZMod p) ∣ (p - 1) / q := by
    obtain ⟨m, hm⟩ := hqk
    refine ⟨m, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    rw [Nat.mul_div_cancel' hqp, hk, hm]
    ring
  have h1 : (g : ZMod p) ^ ((p - 1) / q) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp hdvd_div
  have hmod : g ^ ((p - 1) / q) % p = 1 % p := by
    apply (ZMod.natCast_eq_natCast_iff' (g ^ ((p - 1) / q)) 1 p).mp
    simpa [Nat.cast_pow] using h1
  rw [Nat.mod_eq_of_lt hp.one_lt] at hmod
  exact hpow q (hcov q hq hqp) hmod

private theorem prime_eq_of_dvd_prime {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (h : q ∣ r) :
    q = r :=
  (Nat.prime_dvd_prime_iff_eq hq hr).mp h

private theorem nthPrime_eq_of_count {k p : ℕ} (hp : p.Prime)
    (hcnt : Nat.count Nat.Prime p = k - 1) : nthPrime k = p := by
  unfold nthPrime
  rw [← hcnt]
  exact Nat.nth_count hp

private theorem count_primes_2 : Nat.count Nat.Prime 3 = 1 := by
  decide

private theorem count_primes_3 : Nat.count Nat.Prime 5 = 2 := by
  decide

private theorem count_primes_7 : Nat.count Nat.Prime 17 = 6 := by
  decide

private theorem count_primes_11 : Nat.count Nat.Prime 31 = 10 := by
  decide

private theorem count_primes_13 : Nat.count Nat.Prime 41 = 12 := by
  decide

private theorem elig_2 : IsPrimitiveRootMod 2 (nthPrime 2) := by
  rw [nthPrime_eq_of_count (by norm_num) count_primes_2]
  refine orderOf_eq_of_max_divisors (by norm_num) (by norm_num) (by norm_num) [2] ?_ ?_
  · intro q hq hd
    have := prime_eq_of_dvd_prime hq (by norm_num) hd; simp [this]
  · intro q hq; simp at hq; subst hq; norm_num

private theorem elig_3 : IsPrimitiveRootMod 3 (nthPrime 3) := by
  rw [nthPrime_eq_of_count (by norm_num) count_primes_3]
  refine orderOf_eq_of_max_divisors (by norm_num) (by norm_num) (by norm_num) [2] ?_ ?_
  · intro q hq hd
    have hd' : q ∣ 2 ^ 2 := hd
    have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow hd'); simp [this]
  · intro q hq; simp at hq; subst hq; norm_num

private theorem elig_7 : IsPrimitiveRootMod 7 (nthPrime 7) := by
  rw [nthPrime_eq_of_count (by norm_num) count_primes_7]
  refine orderOf_eq_of_max_divisors (by norm_num) (by norm_num) (by norm_num) [2] ?_ ?_
  · intro q hq hd
    have hd' : q ∣ 2 ^ 4 := hd
    have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow hd'); simp [this]
  · intro q hq; simp at hq; subst hq; norm_num

private theorem elig_11 : IsPrimitiveRootMod 11 (nthPrime 11) := by
  rw [nthPrime_eq_of_count (by norm_num) count_primes_11]
  refine orderOf_eq_of_max_divisors (by norm_num) (by norm_num) (by norm_num) [2, 3, 5] ?_ ?_
  · intro q hq hd
    have hd' : q ∣ 2 * 3 * 5 := hd
    rcases hq.dvd_mul.mp hd' with h | h
    · rcases hq.dvd_mul.mp h with h1 | h2
      · have := prime_eq_of_dvd_prime hq (by norm_num) h1; simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) h2; simp [this]
    · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
  · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> norm_num

private theorem elig_13 : IsPrimitiveRootMod 13 (nthPrime 13) := by
  rw [nthPrime_eq_of_count (by norm_num) count_primes_13]
  refine orderOf_eq_of_max_divisors (by norm_num) (by norm_num) (by norm_num) [2, 5] ?_ ?_
  · intro q hq hd
    have hd' : q ∣ 2 ^ 3 * 5 := hd
    rcases hq.dvd_mul.mp hd' with h | h
    · have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow h); simp [this]
    · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
  · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num

private theorem small_prime_case (p : ℕ) (hp : p.Prime) (h2 : 2 < p) (h100 : p ≤ 100) :
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsPrimitiveRootMod q p ∧ IsPrimitiveRootMod q (nthPrime q) := by
  interval_cases p
  · refine ⟨2, by norm_num, by norm_num, ?_, elig_2⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2] ?_ ?_
    · intro q hq hd; have := prime_eq_of_dvd_prime hq (by norm_num) hd; simp [this]
    · intro q hq; simp at hq; subst hq; norm_num
  · norm_num at hp
  · refine ⟨2, by norm_num, by norm_num, ?_, elig_2⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 ^ 2 := hd
      have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow hd'); simp [this]
    · intro q hq; simp at hq; subst hq; norm_num
  · norm_num at hp
  · refine ⟨3, by norm_num, by norm_num, ?_, elig_3⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 3] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 * 3 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨2, by norm_num, by norm_num, ?_, elig_2⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 5] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 * 5 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num
  · norm_num at hp
  · refine ⟨2, by norm_num, by norm_num, ?_, elig_2⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 3] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 ^ 2 * 3 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow h); simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨3, by norm_num, by norm_num, ?_, elig_3⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 ^ 4 := hd
      have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow hd'); simp [this]
    · intro q hq; simp at hq; subst hq; norm_num
  · norm_num at hp
  · refine ⟨2, by norm_num, by norm_num, ?_, elig_2⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 3] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 * 3 ^ 2 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow h); simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨7, by norm_num, by norm_num, ?_, elig_7⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 11] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 * 11 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨2, by norm_num, by norm_num, ?_, elig_2⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 7] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 ^ 2 * 7 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow h); simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num
  · norm_num at hp
  · refine ⟨3, by norm_num, by norm_num, ?_, elig_3⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 3, 5] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 * 3 * 5 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · rcases hq.dvd_mul.mp h with h1 | h2
        · have := prime_eq_of_dvd_prime hq (by norm_num) h1; simp [this]
        · have := prime_eq_of_dvd_prime hq (by norm_num) h2; simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨2, by norm_num, by norm_num, ?_, elig_2⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 3] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 ^ 2 * 3 ^ 2 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow h); simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow h); simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨7, by norm_num, by norm_num, ?_, elig_7⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 5] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 ^ 3 * 5 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow h); simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num
  · norm_num at hp
  · refine ⟨3, by norm_num, by norm_num, ?_, elig_3⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 3, 7] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 * 3 * 7 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · rcases hq.dvd_mul.mp h with h1 | h2
        · have := prime_eq_of_dvd_prime hq (by norm_num) h1; simp [this]
        · have := prime_eq_of_dvd_prime hq (by norm_num) h2; simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨11, by norm_num, by norm_num, ?_, elig_11⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 23] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 * 23 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨2, by norm_num, by norm_num, ?_, elig_2⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 13] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 ^ 2 * 13 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow h); simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨2, by norm_num, by norm_num, ?_, elig_2⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 29] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 * 29 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num
  · norm_num at hp
  · refine ⟨2, by norm_num, by norm_num, ?_, elig_2⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 3, 5] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 ^ 2 * 3 * 5 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · rcases hq.dvd_mul.mp h with h1 | h2
        · have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow h1); simp [this]
        · have := prime_eq_of_dvd_prime hq (by norm_num) h2; simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨2, by norm_num, by norm_num, ?_, elig_2⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 3, 11] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 * 3 * 11 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · rcases hq.dvd_mul.mp h with h1 | h2
        · have := prime_eq_of_dvd_prime hq (by norm_num) h1; simp [this]
        · have := prime_eq_of_dvd_prime hq (by norm_num) h2; simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨7, by norm_num, by norm_num, ?_, elig_7⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 5, 7] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 * 5 * 7 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · rcases hq.dvd_mul.mp h with h1 | h2
        · have := prime_eq_of_dvd_prime hq (by norm_num) h1; simp [this]
        · have := prime_eq_of_dvd_prime hq (by norm_num) h2; simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> norm_num
  · norm_num at hp
  · refine ⟨11, by norm_num, by norm_num, ?_, elig_11⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 3] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 ^ 3 * 3 ^ 2 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow h); simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow h); simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨3, by norm_num, by norm_num, ?_, elig_3⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 3, 13] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 * 3 * 13 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · rcases hq.dvd_mul.mp h with h1 | h2
        · have := prime_eq_of_dvd_prime hq (by norm_num) h1; simp [this]
        · have := prime_eq_of_dvd_prime hq (by norm_num) h2; simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨2, by norm_num, by norm_num, ?_, elig_2⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 41] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 * 41 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨3, by norm_num, by norm_num, ?_, elig_3⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 11] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 ^ 3 * 11 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow h); simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨7, by norm_num, by norm_num, ?_, elig_7⟩
    refine orderOf_eq_of_max_divisors hp (by norm_num) (by norm_num) [2, 3] ?_ ?_
    · intro q hq hd
      have hd' : q ∣ 2 ^ 5 * 3 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow h); simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp

private theorem two_pow_two_mul_mod_three (t : ℕ) : 2 ^ (2 * t) % 3 = 1 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have h : 2 ^ (2 * (t + 1)) = 2 ^ (2 * t) * 4 := by ring
    omega

private theorem legendre_two_eq_of_mod_eight {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (p % 8 = 1 ∨ p % 8 = 7 → legendreSym p 2 = 1) ∧
    (p % 8 = 3 ∨ p % 8 = 5 → legendreSym p 2 = -1) := by
  have h1 := legendreSym.at_two hp2
  have hmod : (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := by
    rw [ZMod.natCast_mod]
  constructor
  · intro h
    rw [h1, hmod]
    rcases h with h | h <;> simp [h]
  · intro h
    rw [h1, hmod]
    rcases h with h | h <;> simp [h]

private theorem leg_val {q a : ℕ} [Fact q.Prime] (hq3 : 2 < q) (ha : ¬ q ∣ a)
    {c : ℤ} (hc : c = 1 ∨ c = -1)
    (hpow : (a ^ (q / 2)) % q = if c = 1 then 1 else q - 1) :
    legendreSym q (a : ℤ) = c := by
  have h1 := legendreSym.eq_pow q (a : ℤ)
  have hpowZ : ((a : ℤ) : ZMod q) ^ (q / 2) = (c : ZMod q) := by
    rw [show ((a : ℤ) : ZMod q) ^ (q / 2) = ((a ^ (q / 2) : ℕ) : ZMod q) by push_cast; rfl]
    rcases hc with rfl | rfl
    · simp only [↓reduceIte] at hpow
      rw [← ZMod.natCast_mod, hpow, Nat.cast_one, Int.cast_one]
    · simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte] at hpow
      rw [← ZMod.natCast_mod, hpow, Int.cast_neg, Int.cast_one]
      have : ((q - 1 : ℕ) : ZMod q) = -1 := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
      exact this
  rw [hpowZ] at h1
  have hnzZ : ((a : ℤ) : ZMod q) ≠ 0 := by
    intro hz
    exact ha (Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (a : ℤ) q).mp hz))
  have htr : legendreSym q (a : ℤ) = 1 ∨ legendreSym q (a : ℤ) = -1 :=
    legendreSym.eq_one_or_neg_one q hnzZ
  rcases hc with rfl | rfl <;> rcases htr with ht | ht <;> rw [ht] at h1 ⊢
  · exfalso; exact neg_one_ne_one_zmod hq3 (by simpa using h1)
  · exfalso; exact neg_one_ne_one_zmod hq3 (by simpa using h1.symm)

private theorem legendre_small_prime_mod_one {p : ℕ} (q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) (hq4 : q % 4 = 1)
    {c : ℤ} (hc : c = 1 ∨ c = -1) (hval : legendreSym q ((p % q : ℕ) : ℤ) = c) :
    legendreSym p (q : ℤ) = c := by
  have hr := legendreSym.quadratic_reciprocity hp2 hq2 hpq
  have hsq : (-1 : ℤ) ^ (p / 2 * (q / 2)) = 1 := by
    have he : Even (q / 2) := ⟨q / 4, by omega⟩
    exact Even.neg_one_pow (he.mul_left _)
  rw [hsq] at hr
  have hmod : legendreSym q (p : ℤ) = c := by
    rw [legendreSym.mod q (p : ℤ), show (p : ℤ) % q = (p % q : ℕ) by omega, hval]
  rw [hmod] at hr
  rcases hc with rfl | rfl <;> omega

private theorem legendre_small_prime_mod_three {p : ℕ} (q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) (hp4 : p % 4 = 3) (hq4 : q % 4 = 3)
    {c : ℤ} (hc : c = 1 ∨ c = -1) (hval : legendreSym q ((p % q : ℕ) : ℤ) = c) :
    legendreSym p (q : ℤ) = -c := by
  have hr := legendreSym.quadratic_reciprocity hp2 hq2 hpq
  have ho : Odd (p / 2 * (q / 2)) :=
    Odd.mul ⟨p / 4, by omega⟩ ⟨q / 4, by omega⟩
  rw [Odd.neg_one_pow ho] at hr
  have hmod : legendreSym q (p : ℤ) = c := by
    rw [legendreSym.mod q (p : ℤ), show (p : ℤ) % q = (p % q : ℕ) by omega, hval]
  rw [hmod] at hr
  rcases hc with rfl | rfl <;> omega

private theorem fermat_prime_case {p a : ℕ} (hp : p.Prime) (h100 : 100 < p) (ha : p = 2 ^ a + 1) :
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsPrimitiveRootMod q p ∧ IsPrimitiveRootMod q (nthPrime q) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ha4 : 4 ≤ a := by
    by_contra hlt
    have : a ≤ 3 := by omega
    interval_cases a <;> omega
  have ha_even : Even a := by
    by_contra hnot
    obtain ⟨t, rfl⟩ := Nat.not_even_iff_odd.mp hnot
    have hpow : 2 ^ (2 * t + 1) = 2 * 2 ^ (2 * t) := by ring
    have hmod := two_pow_two_mul_mod_three t
    have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by rw [ha, hpow]; omega)
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h3
    omega
  obtain ⟨t, rfl⟩ := ha_even
  have hp3 : p % 3 = 2 := by
    have hmod := two_pow_two_mul_mod_three t
    have h2t : t + t = 2 * t := by ring
    rw [ha, h2t]
    omega
  have hp4 : p % 4 = 1 := by
    have h4 : 4 ∣ 2 ^ (t + t) := by
      have : 2 ≤ t + t := by omega
      simpa using Nat.pow_dvd_pow 2 this
    omega
  have hp2 : p ≠ 2 := by omega
  have hp3ne : p ≠ 3 := by omega
  have hl3 : legendreSym p 3 = -1 := by
    have hr := legendreSym.quadratic_reciprocity hp2 (by decide : 3 ≠ 2) hp3ne
    have he : Even (p / 2) := ⟨p / 4, by omega⟩
    rw [Even.neg_one_pow (he.mul_right _)] at hr
    have hmod : legendreSym 3 (p : ℤ) = -1 := by
      rw [legendreSym.mod 3 (p : ℤ), show (p : ℤ) % (3 : ℕ) = ((2 : ℕ) : ℤ) by omega]
      exact leg_val (by decide) (by decide) (Or.inr rfl) (by norm_num)
    rw [hmod] at hr
    change (-1 : ℤ) * legendreSym p 3 = 1 at hr
    omega
  have hpow_neg : (3 : ZMod p) ^ (p / 2) ≠ 1 := by
    have heq := legendreSym.eq_pow p (3 : ℤ)
    rw [hl3] at heq
    have hcast : ((3 : ZMod p) ^ (p / 2)) = (-1 : ZMod p) := by
      simpa using heq.symm
    rw [hcast]
    exact neg_one_ne_one_zmod (by omega)
  refine ⟨3, by norm_num, by clear * - h100; omega, ?_, elig_3⟩
  change orderOf (3 : ZMod p) = p - 1
  have h3ne : (3 : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (g := 3) (by decide) (by omega)
  have hsub : p - 1 = 2 ^ (t + t) := by omega
  have hdiv : p / 2 = 2 ^ (t + t - 1) := by
    have h1 : 2 ^ (t + t) = 2 * 2 ^ (t + t - 1) := by
      conv_lhs => rw [show t + t = (t + t - 1) + 1 by omega, pow_succ']
    omega
  have hdvd : orderOf (3 : ZMod p) ∣ 2 ^ (t + t) := by
    rw [← hsub]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h3ne)
  obtain ⟨r, hrle, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  by_contra hne
  have hrlt : r < t + t := by
    by_contra hge
    have : r = t + t := by omega
    subst this
    exact hne (by rw [hord, hsub])
  have hrsub : r ≤ t + t - 1 := by omega
  have hdvd2 : orderOf (3 : ZMod p) ∣ p / 2 := by
    rw [hord, hdiv]
    exact Nat.pow_dvd_pow 2 hrsub
  exact hpow_neg (orderOf_dvd_iff_pow_eq_one.mp hdvd2)

private theorem orderOf_eq_of_safe_prime {p r g : ℕ} [Fact p.Prime] (hr : r.Prime)
    (hpr : p = 2 * r + 1) (hg1 : 1 < g) (hgp : g + 1 < p) (hleg : legendreSym p g = -1) :
    IsPrimitiveRootMod g p := by
  have hp : p.Prime := Fact.out
  have hgne : (g : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hdvd : orderOf (g : ZMod p) ∣ 2 * r := by
    have hsub : p - 1 = 2 * r := by omega
    rw [← hsub]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hgne)
  have no_pow_two : (g : ZMod p) ^ 2 ≠ 1 := by
    intro h2
    have hzero : ((g ^ 2 - 1 : ℕ) : ZMod p) = 0 := by
      have hg2 : 1 ≤ g ^ 2 := Nat.one_le_pow 2 g (by omega)
      rw [Nat.cast_sub hg2, Nat.cast_pow, Nat.cast_one, h2, sub_self]
    have hpdiv : p ∣ (g - 1) * (g + 1) := by
      have hf : g ^ 2 - 1 = (g - 1) * (g + 1) := by
        zify [show 1 ≤ g by omega, show 1 ≤ g ^ 2 by nlinarith]
        ring
      rw [← hf]
      exact (ZMod.natCast_eq_zero_iff (g ^ 2 - 1) p).mp hzero
    rcases hp.dvd_mul.mp hpdiv with h | h
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have no_pow_r : (g : ZMod p) ^ r ≠ 1 := by
    have hdiv : p / 2 = r := by omega
    have heq := legendreSym.eq_pow p (g : ℤ)
    rw [hleg, hdiv] at heq
    have hcast : ((g : ZMod p) ^ r) = (-1 : ZMod p) := by
      simpa using heq.symm
    rw [hcast]
    exact neg_one_ne_one_zmod (by omega)
  obtain ⟨a, b, ha, hb, heq⟩ := Nat.dvd_mul.mp hdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl <;>
  rcases (Nat.dvd_prime hr).mp hb with rfl | rfl
  · exfalso
    have h := pow_orderOf_eq_one (g : ZMod p)
    rw [← heq] at h
    simp only [mul_one, pow_one] at h
    exact no_pow_two (by rw [pow_two, h, mul_one])
  · exfalso
    have h := pow_orderOf_eq_one (g : ZMod p)
    rw [← heq] at h
    exact no_pow_r (by simpa using h)
  · exfalso
    have h := pow_orderOf_eq_one (g : ZMod p)
    rw [← heq] at h
    exact no_pow_two (by simpa using h)
  · change orderOf (g : ZMod p) = p - 1
    omega

private theorem safe_prime_case {p : ℕ} (hp : p.Prime) (h100 : 100 < p) (hp4 : p % 4 = 3)
    (hr : Nat.Prime ((p - 1) / 2))
    (hres : p % 8 = 3 ∨
      p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 ∨
      p % 11 = 1 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9 ∨
      p % 13 = 2 ∨ p % 13 = 5 ∨ p % 13 = 6 ∨ p % 13 = 7 ∨ p % 13 = 8 ∨ p % 13 = 11) :
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsPrimitiveRootMod q p ∧ IsPrimitiveRootMod q (nthPrime q) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  set r := (p - 1) / 2
  have hpr : p = 2 * r + 1 := by omega
  have hp2 : p ≠ 2 := by omega
  have case2 : p % 8 = 3 →
      ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsPrimitiveRootMod q p ∧ IsPrimitiveRootMod q (nthPrime q) := by
    intro h8
    have hl2 : legendreSym p 2 = -1 := (legendre_two_eq_of_mod_eight hp2).2 (Or.inl h8)
    exact ⟨2, by norm_num, by omega,
      orderOf_eq_of_safe_prime hr hpr (by decide) (by omega) hl2, elig_2⟩
  have case7 : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 →
      ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsPrimitiveRootMod q p ∧ IsPrimitiveRootMod q (nthPrime q) := by
    intro h7
    have hl7 : legendreSym p 7 = -1 := by
      apply legendre_small_prime_mod_three 7 hp2 (by decide) (by omega) hp4 (by decide) (Or.inl rfl)
      rcases h7 with h7 | h7 | h7 <;> rw [h7] <;>
        exact leg_val (by decide) (by decide) (Or.inl rfl) (by norm_num)
    exact ⟨7, by norm_num, by omega,
      orderOf_eq_of_safe_prime hr hpr (by decide) (by omega) hl7, elig_7⟩
  have case11 : p % 11 = 1 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9 →
      ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsPrimitiveRootMod q p ∧ IsPrimitiveRootMod q (nthPrime q) := by
    intro h11
    have hl11 : legendreSym p 11 = -1 := by
      apply legendre_small_prime_mod_three 11 hp2 (by decide) (by omega) hp4 (by decide) (Or.inl rfl)
      rcases h11 with h11 | h11 | h11 | h11 | h11 <;> rw [h11] <;>
        exact leg_val (by decide) (by decide) (Or.inl rfl) (by norm_num)
    exact ⟨11, by norm_num, by omega,
      orderOf_eq_of_safe_prime hr hpr (by decide) (by omega) hl11, elig_11⟩
  have case13 : p % 13 = 2 ∨ p % 13 = 5 ∨ p % 13 = 6 ∨ p % 13 = 7 ∨ p % 13 = 8 ∨ p % 13 = 11 →
      ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsPrimitiveRootMod q p ∧ IsPrimitiveRootMod q (nthPrime q) := by
    intro h13
    have hl13 : legendreSym p 13 = -1 := by
      apply legendre_small_prime_mod_one 13 hp2 (by decide) (by omega) (by decide) (Or.inr rfl)
      rcases h13 with h13 | h13 | h13 | h13 | h13 | h13 <;> rw [h13] <;>
        exact leg_val (by decide) (by decide) (Or.inr rfl) (by norm_num)
    exact ⟨13, by norm_num, by omega,
      orderOf_eq_of_safe_prime hr hpr (by decide) (by omega) hl13, elig_13⟩
  rcases hres with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact case2 h
  · exact case7 (Or.inl h)
  · exact case7 (Or.inr (Or.inl h))
  · exact case7 (Or.inr (Or.inr h))
  · exact case11 (Or.inl h)
  · exact case11 (Or.inr (Or.inl h))
  · exact case11 (Or.inr (Or.inr (Or.inl h)))
  · exact case11 (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact case11 (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact case13 (Or.inl h)
  · exact case13 (Or.inr (Or.inl h))
  · exact case13 (Or.inr (Or.inr (Or.inl h)))
  · exact case13 (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact case13 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact case13 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a291615.main := by
  intro h1 h2 p hp h2lt
  by_cases h100 : p ≤ 100
  · exact small_prime_case p hp h2lt h100
  have hgt : 100 < p := Nat.lt_of_not_ge h100
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h4 with hp4 | hp4
  · by_cases hf : ∃ a : ℕ, p = 2 ^ a + 1
    · obtain ⟨a, ha⟩ := hf
      exact fermat_prime_case hp hgt ha
    · exact h1 p hp hgt hp4 hf
  · by_cases hs : Nat.Prime ((p - 1) / 2) ∧
        (p % 8 = 3 ∨
         p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 ∨
         p % 11 = 1 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9 ∨
         p % 13 = 2 ∨ p % 13 = 5 ∨ p % 13 = 6 ∨ p % 13 = 7 ∨ p % 13 = 8 ∨ p % 13 = 11)
    · exact safe_prime_case hp hgt hp4 hs.1 hs.2
    · exact h2 p hp hgt hp4 hs

end OMA.R_oeis_a291615_R1
