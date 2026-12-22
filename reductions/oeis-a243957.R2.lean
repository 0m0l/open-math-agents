import OMAStatements.S_oeis_a243957
import Mathlib

-- Reduction oeis-a243957.R2 of A243957: Primes of the form 2*n^2+66*n+31.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A243957: the two residues n = 0 and n = 3 mod 6 above 36

Write `f n = 2*n^2 + 66*n + 31`, and let `p = f n` with `n >= 1`.

1. `p` is never divisible by 3 when `3` does not divide `n`, because
   `f n = 2*n^2 + 1 = 2 + 1 = 0 (mod 3)` then; since `f n >= 99 > 3` this contradicts primality.
   Hence **every prime value `f n` has `n` divisible by 3** (so `p = 31 = 4 mod 9` and `p` is
   `31 mod 36`; in particular the classical Euler certificate `q = 2p + 1` can never help here,
   because `2p + 1` is then divisible by 9).

2. The range `1 <= n <= 36` is verified inside this file: each composite `f n` is decided by
   `norm_num`, and for the seven prime values `499, 787, 1471, 1867, 2767, 3271, 4999` an explicit
   prime divisor `q` of `2^p - 1` (with `q < 2^60`) is given, proved by kernel computation in
   `ZMod q`. No finite range is left as a hypothesis.

So only the tail `n > 36` with `n = 0 mod 6` (H1) and `n = 3 mod 6` (H2) remains. Both are
infinite sub-progressions of the original statement; the file proves everything else.
-/

namespace OMA.R_oeis_a243957_R2

open OMA.S_oeis_a243957

/-- The tail of the statement on the residue class `n = 0 mod 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 36 < n → n % 6 = 0 → (f n).Prime → ¬ (2 ^ f n - 1).Prime

/-- The tail of the statement on the residue class `n = 3 mod 6`. -/
def H2 : Prop :=
  ∀ n : ℕ, 36 < n → n % 6 = 3 → (f n).Prime → ¬ (2 ^ f n - 1).Prime

/-- A prime divisor `q < 2^60` of `2^p - 1` (with `p >= 60`) witnesses that `2^p - 1` is composite. -/
lemma ndvd_prime {p q : ℕ} (hq2 : 2 ≤ q) (hp : 61 ≤ p) (hq : q < 2 ^ 60)
    (hpow : (2 : ZMod q) ^ p = 1) : ¬ (2 ^ p - 1).Prime := by
  have hdvd : q ∣ 2 ^ p - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, hpow, Nat.cast_one, sub_self]
  intro hM
  rcases hM.eq_one_or_self_of_dvd q hdvd with h | h
  · omega
  · have hlt : q < 2 ^ p - 1 := by
      have hA : (2 : ℕ) ^ 60 < 2 ^ p := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hqle : q ≤ 2 ^ 60 - 1 := by omega
      omega
    omega

/-- If `3` does not divide `n` then `3` divides `f n`. -/
lemma f_mod_three (n : ℕ) (h : n % 3 ≠ 0) : (2 * n ^ 2 + 66 * n + 31) % 3 = 0 := by
  have hp := Nat.pow_mod n 2 3
  have hlt := Nat.mod_lt n (by norm_num : 0 < 3)
  have hcase : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hcase with h3 | h3 <;> rw [h3] at hp <;> norm_num at hp <;> omega

/-- Every prime value `f n` with `n >= 1` has `3 ∣ n`. -/
lemma three_dvd_of_prime {n : ℕ} (hn : 1 ≤ n) (hp : (f n).Prime) : 3 ∣ n := by
  by_contra h3
  have hn0 : n % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have hf0 : f n % 3 = 0 := by
    unfold f
    exact f_mod_three n hn0
  have hdvd : 3 ∣ f n := Nat.dvd_of_mod_eq_zero hf0
  rcases hp.eq_one_or_self_of_dvd 3 hdvd with h | h
  · omega
  · have hfge : 66 * n + 31 ≤ f n := by
      unfold f
      have hnn : 0 ≤ 2 * n ^ 2 := by positivity
      omega
    omega

/- The base range `1 <= n <= 36`, proved here: composite `f n` by `norm_num`, and the seven prime
values by an explicit prime divisor of the corresponding `2^p - 1`. -/
set_option maxRecDepth 100000 in
lemma finite : ∀ n : ℕ, 1 ≤ n → n ≤ 36 → (f n).Prime → ¬ (2 ^ f n - 1).Prime := by
  intro n hn hn36 hp
  interval_cases n
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬ (2 ^ 499 - 1).Prime
    exact ndvd_prime (p := 499) (q := 20959) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬ (2 ^ 787 - 1).Prime
    exact ndvd_prime (p := 787) (q := 9951597611230279) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬ (2 ^ 1471 - 1).Prime
    exact ndvd_prime (p := 1471) (q := 652662073639) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬ (2 ^ 1867 - 1).Prime
    exact ndvd_prime (p := 1867) (q := 597702354293770769) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬ (2 ^ 2767 - 1).Prime
    exact ndvd_prime (p := 2767) (q := 625343) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬ (2 ^ 3271 - 1).Prime
    exact ndvd_prime (p := 3271) (q := 48583927489) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬ (2 ^ 4999 - 1).Prime
    exact ndvd_prime (p := 4999) (q := 209959) (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a243957.main := by
  intro h1 h2 n hn hp
  have h3 : 3 ∣ n := three_dvd_of_prime hn hp
  by_cases hle : n ≤ 36
  · exact finite n hn hle hp
  · have h36 : 36 < n := by omega
    have hn3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
    by_cases hm : n % 6 = 0
    · exact h1 n h36 hm hp
    · have hm3 : n % 6 = 3 := by omega
      exact h2 n h36 hm3 hp

end OMA.R_oeis_a243957_R2
