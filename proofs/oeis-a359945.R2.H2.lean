import OMAReductions.R_oeis_a359945_R2
import Mathlib

/-!
# `n! = k! (k+1)!` only for `n = 10` (consecutive case of Surányi's problem)

Suppose `n! = k! (k+1)!` with `k + 1 < n`.

* Bertrand: a prime `p` with `k + 1 < p ≤ 2k + 2` divides `n!` if `p ≤ n`, but not `k! (k+1)!`;
  hence `n ≤ 2k + 1`.  Put `r = 2k + 1 - n`.
* `(2k+1)! = n! (n+1)⋯(2k+1) = C(2k+1,k) k! (k+1)!`, so `(n+1)⋯(2k+1) = C(2k+1,k)`.
* `2 ^ (r/2) ∣ r! ∣ (n+1)⋯(2k+1)`, while the power of `2` in a binomial coefficient `C(N,k)` is at
  most `N`: so `2 ^ (r/2) ≤ 2k+1`, i.e. `r ≤ 2L+1` with `L = log₂ (2k+1)`.
* `4^k ≤ (2k+1) C(2k,k) ≤ (2k+1) C(2k+1,k) ≤ (2k+1)^(r+1) < 2^((L+1)(2L+2))`, so
  `2^L ≤ 2k+1 ≤ (L+1)(2L+2)`, which forces `L ≤ 7`: `k ≤ 127` and `r ≤ 15`.
* The remaining `128 * 16` pairs are checked by kernel computation.
-/

namespace OMA.A359945Consecutive

theorem two_pow_dvd (j : ℕ) : 2 ^ j ∣ Nat.factorial (2 * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have : Nat.factorial (2 * (j + 1))
        = (2 * j + 2) * ((2 * j + 1) * Nat.factorial (2 * j)) := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    rw [this, pow_succ]
    obtain ⟨t, ht⟩ := ih
    exact ⟨(j + 1) * (2 * j + 1) * t, by rw [ht]; ring⟩

theorem big : ∀ L : ℕ, 8 ≤ L → (L + 1) * (2 * L + 2) < 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

theorem small : ∀ k < 128, ∀ r < 16,
    Nat.factorial (2 * k + 1 - r) = Nat.factorial k * Nat.factorial (k + 1) →
      2 * k + 1 - r ≤ k + 1 ∨ 2 * k + 1 - r = 10 := by
  decide +kernel

theorem bounds (n k : ℕ) (hkn : k + 1 < n)
    (h : Nat.factorial n = Nat.factorial k * Nat.factorial (k + 1)) :
    k < 128 ∧ n ≤ 2 * k + 1 ∧ 2 * k + 1 - n < 16 := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (k + 1) (by omega)
  have hn : n < p := by
    by_contra hc
    push Not at hc
    have h1 : p ∣ Nat.factorial n := hp.dvd_factorial.mpr hc
    rw [h] at h1
    rcases hp.dvd_mul.mp h1 with h2 | h2
    · have := hp.dvd_factorial.mp h2; omega
    · have := hp.dvd_factorial.mp h2; omega
  have hn2 : n ≤ 2 * k + 1 := by omega
  obtain ⟨r, hr⟩ : ∃ r, 2 * k + 1 = n + r := ⟨2 * k + 1 - n, by omega⟩
  have hP : (n + 1).ascFactorial r = (2 * k + 1).choose k := by
    have h1 := Nat.factorial_mul_ascFactorial n r
    have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + 1 by omega)
    rw [show 2 * k + 1 - k = k + 1 by omega] at h2
    rw [← hr, ← h2, h] at h1
    have hpos : 0 < Nat.factorial k * Nat.factorial (k + 1) :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    exact Nat.eq_of_mul_eq_mul_left hpos (by rw [h1]; ring)
  have hCpos : (2 * k + 1).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hdiv : 2 ^ (r / 2) ∣ (2 * k + 1).choose k := by
    rw [← hP]
    exact (two_pow_dvd (r / 2)).trans
      ((Nat.factorial_dvd_factorial (Nat.mul_div_le r 2)).trans
        (Nat.factorial_dvd_ascFactorial _ _))
  have h2r : 2 ^ (r / 2) ≤ 2 * k + 1 := by
    have h1 : r / 2 ≤ ((2 * k + 1).choose k).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hCpos).mp hdiv
    have h2 : 2 ^ ((2 * k + 1).choose k).factorization 2 ≤ 2 * k + 1 :=
      Nat.pow_factorization_choose_le (by omega)
    exact (Nat.pow_le_pow_right (by norm_num) h1).trans h2
  have h4 : 4 ^ k ≤ (2 * k + 1) ^ (r + 1) := by
    have h1 := Nat.four_pow_le_two_mul_add_one_mul_central_binom k
    have h2 : (2 * k).choose k ≤ (2 * k + 1).choose k := Nat.choose_le_succ _ _
    have h3 : (2 * k + 1).choose k ≤ (2 * k + 1) ^ r := by
      rw [← hP, hr]; exact Nat.ascFactorial_le_pow_add n r
    calc 4 ^ k ≤ (2 * k + 1) * (2 * k).choose k := h1
      _ ≤ (2 * k + 1) * (2 * k + 1) ^ r := Nat.mul_le_mul_left _ (h2.trans h3)
      _ = (2 * k + 1) ^ (r + 1) := by ring
  obtain ⟨L, hLdef⟩ : ∃ L, L = Nat.log 2 (2 * k + 1) := ⟨_, rfl⟩
  have hL1 : 2 ^ L ≤ 2 * k + 1 := by rw [hLdef]; exact Nat.pow_log_le_self 2 (by omega)
  have hL2 : 2 * k + 1 < 2 ^ (L + 1) := by
    rw [hLdef]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hrL : r / 2 ≤ L := by
    have h1 : 2 ^ (r / 2) < 2 ^ (L + 1) := lt_of_le_of_lt h2r hL2
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1
    omega
  have hk2 : 2 * k < (L + 1) * (2 * L + 2) := by
    have h5 : (2 * k + 1) ^ (r + 1) ≤ (2 * k + 1) ^ (2 * L + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h6 : (2 * k + 1) ^ (2 * L + 2) < (2 ^ (L + 1)) ^ (2 * L + 2) :=
      Nat.pow_lt_pow_left hL2 (by omega)
    have h7 : (2 : ℕ) ^ (2 * k) < 2 ^ ((L + 1) * (2 * L + 2)) := by
      calc (2 : ℕ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
        _ ≤ (2 * k + 1) ^ (r + 1) := h4
        _ ≤ (2 * k + 1) ^ (2 * L + 2) := h5
        _ < (2 ^ (L + 1)) ^ (2 * L + 2) := h6
        _ = 2 ^ ((L + 1) * (2 * L + 2)) := by rw [← pow_mul]
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h7
  have hL8 : L < 8 := by
    by_contra hc
    push Not at hc
    have := big L hc
    omega
  have h8 : 2 ^ (L + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at h8
  refine ⟨by omega, hn2, by omega⟩

end OMA.A359945Consecutive

open OMA.A359945Consecutive in
theorem OMA.solution : OMA.R_oeis_a359945_R2.H2 := by
  intro n k _ hkn hn10 _ h
  obtain ⟨hk, hn2, hr⟩ := bounds n k hkn h
  have := small k hk (2 * k + 1 - n) hr
  rw [show 2 * k + 1 - (2 * k + 1 - n) = n by omega] at this
  rcases this h with h1 | h1 <;> omega
