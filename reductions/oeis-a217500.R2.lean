import OMAStatements.S_oeis_a217500
import Mathlib

/-!
# Reduction of A217500 (R2): finite range plus the Mersenne core split by p mod 8

For `p = f n = 2n^2 + 74n + 35`:

* `f n` is always `3 mod 4` (so `n(n+1)` is even), and a prime `f n` is never `1 mod 3`
  (`f n = 2(n^2+n+1) mod 3` takes only the values `0` and `2`).
* If `p = f n` is prime and `2p + 1` is prime, then `2p + 1 = 7 mod 8` divides `2^p - 1`
  by Euler's criterion (this is the argument of the merged reduction `oeis-a217500.R1`,
  credit @loopstudioapp; the lemmas below are copied from it).
* This file proves the whole statement for `n < 51` with explicit divisors of `2 ^ (f n) - 1`
  (kernel `decide` on `ZMod` powers), so only `n ≥ 51` remains.
* On `n ≥ 51` and `f n` prime, the value `f n` is `3` or `7 mod 8` (proved here); the two
  hypotheses are the remaining Mersenne-compositeness statement for those two classes.

Every hypothesis is needed: `H1` covers `f n = 3 mod 8`, `H2` covers `f n = 7 mod 8`.
-/

namespace OMA.R_oeis_a217500_R2

open OMA.S_oeis_a217500

/-- The open core for `f n = 3 mod 8`, `n ≥ 51`: `2 ^ (f n) - 1` is composite. -/
def H1 : Prop :=
  ∀ n : ℕ, 51 ≤ n → (f n).Prime → f n % 3 = 2 → ¬ (2 * f n + 1).Prime → f n % 8 = 3 →
    ¬ (2 ^ f n - 1).Prime

/-- The open core for `f n = 7 mod 8`, `n ≥ 51`: `2 ^ (f n) - 1` is composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 51 ≤ n → (f n).Prime → f n % 3 = 2 → ¬ (2 * f n + 1).Prime → f n % 8 = 7 →
    ¬ (2 ^ f n - 1).Prime

/-! ### Lemmas copied from the merged reduction `oeis-a217500.R1` (credit @loopstudioapp) -/

lemma two_pow_gt {p : ℕ} (h5 : 5 ≤ p) : 2 * p + 2 < 2 ^ p := by
  induction p, h5 using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    rw [pow_succ]
    omega

lemma euler_mersenne {p : ℕ} (h4 : p % 4 = 3) (hq : (2 * p + 1).Prime) (h5 : 5 ≤ p) :
    ¬ (2 ^ p - 1).Prime := by
  intro hM
  haveI := Fact.mk hq
  have hsq : IsSquare (2 : ZMod (2 * p + 1)) :=
    (ZMod.exists_sq_eq_two_iff (show 2 * p + 1 ≠ 2 by omega)).2 (Or.inr (by omega))
  have h20 : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (2 * p + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hpow := (ZMod.euler_criterion (2 * p + 1) h20).1 hsq
  rw [show (2 * p + 1) / 2 = p by omega] at hpow
  have hdvd : 2 * p + 1 ∣ 2 ^ p - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, hpow, Nat.cast_one, sub_self]
  rcases hM.eq_one_or_self_of_dvd _ hdvd with h | h
  · omega
  · have := two_pow_gt h5
    omega

lemma f_mod_four (n : ℕ) : f n % 4 = 3 := by
  have hA : (n ^ 2 + n) % 2 = 0 := by
    rw [show n ^ 2 + n = n * (n + 1) by ring]
    exact Nat.even_iff.1 (Nat.even_mul_succ_self n)
  unfold f
  omega

/-! ### The finite range `n < 51` -/

/-- An explicit proper divisor of `2 ^ p - 1` makes it composite. -/
lemma not_prime_of_dvd {p q : ℕ} (hq1 : 1 < q) (hq2 : q < 2 ^ p - 1)
    (h : (2 : ZMod q) ^ p = 1) : ¬ (2 ^ p - 1).Prime := by
  intro hp
  have hdvd : q ∣ 2 ^ p - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, h, Nat.cast_one, sub_self]
  rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h1
  · omega
  · exact absurd hq2 (not_lt_of_ge (le_of_eq h1.symm))

/-- A number below `2 ^ 60` is a proper divisor bound for `2 ^ p - 1` once `p ≥ 61`. -/
lemma lt_two_pow_sub_one {p q : ℕ} (hp : 61 ≤ p) (hq : q < 2 ^ 60) : q < 2 ^ p - 1 := by
  have h1 : (1 : ℕ) ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have h2 : 2 ^ 60 ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (p - 1) < 2 ^ p :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

lemma c2 : ¬ (2 ^ f 2 - 1).Prime := by
  have h2 : f 2 = 191 := by norm_num [f]
  rw [h2]
  exact not_prime_of_dvd (p := 191) (q := 383) (by norm_num)
    (lt_two_pow_sub_one (by norm_num) (by norm_num)) (by decide +kernel)

lemma c9 : ¬ (2 ^ f 9 - 1).Prime := by
  have h2 : f 9 = 863 := by norm_num [f]
  rw [h2]
  exact not_prime_of_dvd (p := 863) (q := 8258911) (by norm_num)
    (lt_two_pow_sub_one (by norm_num) (by norm_num)) (by decide +kernel)

lemma c11 : ¬ (2 ^ f 11 - 1).Prime := by
  have h2 : f 11 = 1091 := by norm_num [f]
  rw [h2]
  exact not_prime_of_dvd (p := 1091) (q := 87281) (by norm_num)
    (lt_two_pow_sub_one (by norm_num) (by norm_num)) (by decide +kernel)

lemma c17 : ¬ (2 ^ f 17 - 1).Prime := by
  have h2 : f 17 = 1871 := by norm_num [f]
  rw [h2]
  exact not_prime_of_dvd (p := 1871) (q := 14969) (by norm_num)
    (lt_two_pow_sub_one (by norm_num) (by norm_num)) (by decide +kernel)

lemma c24 : ¬ (2 ^ f 24 - 1).Prime := by
  have h2 : f 24 = 2963 := by norm_num [f]
  rw [h2]
  exact not_prime_of_dvd (p := 2963) (q := 5927) (by norm_num)
    (lt_two_pow_sub_one (by norm_num) (by norm_num)) (by decide +kernel)

lemma c27 : ¬ (2 ^ f 27 - 1).Prime := by
  have h2 : f 27 = 3491 := by norm_num [f]
  rw [h2]
  exact not_prime_of_dvd (p := 3491) (q := 6983) (by norm_num)
    (lt_two_pow_sub_one (by norm_num) (by norm_num)) (by decide +kernel)

lemma c29 : ¬ (2 ^ f 29 - 1).Prime := by
  have h2 : f 29 = 3863 := by norm_num [f]
  rw [h2]
  exact not_prime_of_dvd (p := 3863) (q := 7727) (by norm_num)
    (lt_two_pow_sub_one (by norm_num) (by norm_num)) (by decide +kernel)

lemma c32 : ¬ (2 ^ f 32 - 1).Prime := by
  have h2 : f 32 = 4451 := by norm_num [f]
  rw [h2]
  have hpw : (2 : ZMod 196315807) ^ 4451 = 1 := by
    rw [show (4451 : ℕ) = 256 * 17 + 99 by norm_num, pow_add, pow_mul]
    decide +kernel
  exact not_prime_of_dvd (p := 4451) (q := 196315807) (by norm_num)
    (lt_two_pow_sub_one (by norm_num) (by norm_num)) hpw

/-- A prime value `f n` is `3` or `7 mod 8`. -/
lemma f_mod_eight (n : ℕ) : f n % 8 = 3 ∨ f n % 8 = 7 := by
  have h : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨
      n % 8 = 6 ∨ n % 8 = 7 := by omega
  unfold f
  rcases h with h | h | h | h | h | h | h | h <;>
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217500.main := by
  intro h1 h2 n hp
  have h4 := f_mod_four n
  have h5 : 5 ≤ f n := by unfold f; omega
  have h3 : f n % 3 = 1 ∨ f n % 3 = 2 := by
    by_contra hc
    have h0 : f n % 3 = 0 := by omega
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  rcases h3 with h3 | h3
  · exfalso
    have hm : (2 * n ^ 2 + 74 * n + 35) % 3 ≠ 1 := by
      have hn3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hn3 with h | h | h <;> simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
    exact hm (by simpa [f] using h3)
  · by_cases hq : (2 * f n + 1).Prime
    · exact euler_mersenne h4 hq h5
    · by_cases hn : 51 ≤ n
      · rcases f_mod_eight n with h8 | h8
        · exact h1 n hn hp h3 hq h8
        · exact h2 n hn hp h3 hq h8
      · have hn50 : n ≤ 50 := by omega
        interval_cases n
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact c2
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact c9
        · exact absurd hp (by norm_num [f])
        · exact c11
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact c17
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact c24
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact c27
        · exact absurd hp (by norm_num [f])
        · exact c29
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact c32
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])
        · exact absurd hp (by norm_num [f])

end OMA.R_oeis_a217500_R2
