import OMAStatements.S_oeis_a217495
import Mathlib

/-!
Reduction of oeis-a217495: `2 ^ f n - 1` is never prime for prime `f n = 2*n^2 + 46*n + 21`.

What is proved here:
* if `n % 3 ≠ 2` then `3 ∣ f n` and `f n > 3`, so `f n` is not prime: two of the three
  residue classes of `n` are settled for all `n`;
* the finite range `n ≤ 20` with `n % 3 = 2` (that is `n ∈ {2,5,8,11,14,17,20}`): for
  `n = 2,5,8,14` the number `f n` is composite, and for `n = 11,17,20` explicit divisors of
  `2 ^ f n - 1` are exhibited.

What is left (hypotheses):
* `H1`/`H2`: the case `n > 20`, `n % 3 = 2`, split into even and odd `n`.
-/
-- Credit: @hafidh561

namespace OMA.R_oeis_a217495_R2

open OMA.S_oeis_a217495

def H1 : Prop := ∀ n : ℕ, 20 < n → n % 3 = 2 → Even n → (f n).Prime → ¬ (2 ^ f n - 1).Prime

def H2 : Prop := ∀ n : ℕ, 20 < n → n % 3 = 2 → Odd n → (f n).Prime → ¬ (2 ^ f n - 1).Prime

lemma three_dvd {n : ℕ} (h : n % 3 ≠ 2) : 3 ∣ f n := by
  have h0 : n % 3 = 0 ∨ n % 3 = 1 := by omega
  rcases h0 with h0 | h0
  · have hn : n = 3 * (n / 3) := by omega
    rw [hn]
    unfold f
    exact ⟨6 * (n / 3) ^ 2 + 46 * (n / 3) + 7, by ring⟩
  · have hn : n = 3 * (n / 3) + 1 := by omega
    rw [hn]
    unfold f
    exact ⟨6 * (n / 3) ^ 2 + 50 * (n / 3) + 23, by ring⟩

lemma not_prime_of_dvd_bound {M d : ℕ} (hd : d ∣ M) (h1 : 1 < d)
    (h32 : d ≤ 2 ^ 32) (hM : 2 ^ 32 < M) : ¬ M.Prime := by
  intro hP
  have := hP.eq_one_or_self_of_dvd d hd
  omega

set_option maxRecDepth 200000 in
lemma dvd_11 : (1591805393 : ℕ) ∣ 2 ^ f 11 - 1 := by
  have h : (2 : ZMod 1591805393) ^ (f 11) = 1 := by decide
  have hz : ((2 ^ f 11 - 1 : ℕ) : ZMod 1591805393) = 0 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt (pow_pos (by norm_num : (0 : ℕ) < 2) (f 11)))]
    push_cast
    rw [h]
    ring
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

set_option maxRecDepth 200000 in
lemma dvd_17 : (8287 : ℕ) ∣ 2 ^ f 17 - 1 := by
  have h : (2 : ZMod 8287) ^ (f 17) = 1 := by decide
  have hz : ((2 ^ f 17 - 1 : ℕ) : ZMod 8287) = 0 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt (pow_pos (by norm_num : (0 : ℕ) < 2) (f 17)))]
    push_cast
    rw [h]
    ring
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

set_option maxRecDepth 200000 in
lemma dvd_20 : (1002817 : ℕ) ∣ 2 ^ f 20 - 1 := by
  have h : (2 : ZMod 1002817) ^ (f 20) = 1 := by decide
  have hz : ((2 ^ f 20 - 1 : ℕ) : ZMod 1002817) = 0 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt (pow_pos (by norm_num : (0 : ℕ) < 2) (f 20)))]
    push_cast
    rw [h]
    ring
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

lemma not_prime_11 : ¬ (2 ^ f 11 - 1).Prime := by
  refine not_prime_of_dvd_bound dvd_11 (by norm_num) (by norm_num) ?_
  have h1 : (2 : ℕ) ^ 32 + 1 ≤ 2 ^ 33 := by norm_num
  have h2 : (2 : ℕ) ^ 33 ≤ 2 ^ f 11 := Nat.pow_le_pow_right (by norm_num) (by norm_num [f])
  omega

lemma not_prime_17 : ¬ (2 ^ f 17 - 1).Prime := by
  refine not_prime_of_dvd_bound dvd_17 (by norm_num) (by norm_num) ?_
  have h1 : (2 : ℕ) ^ 32 + 1 ≤ 2 ^ 33 := by norm_num
  have h2 : (2 : ℕ) ^ 33 ≤ 2 ^ f 17 := Nat.pow_le_pow_right (by norm_num) (by norm_num [f])
  omega

lemma not_prime_20 : ¬ (2 ^ f 20 - 1).Prime := by
  refine not_prime_of_dvd_bound dvd_20 (by norm_num) (by norm_num) ?_
  have h1 : (2 : ℕ) ^ 32 + 1 ≤ 2 ^ 33 := by norm_num
  have h2 : (2 : ℕ) ^ 33 ≤ 2 ^ f 20 := Nat.pow_le_pow_right (by norm_num) (by norm_num [f])
  omega

lemma finite_part : ∀ n : ℕ, n ≤ 20 → n % 3 = 2 → (f n).Prime → ¬ (2 ^ f n - 1).Prime := by
  intro n hn hr hp
  have hn7 : n = 2 ∨ n = 5 ∨ n = 8 ∨ n = 11 ∨ n = 14 ∨ n = 17 ∨ n = 20 := by omega
  rcases hn7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · exact not_prime_11
  · norm_num [f] at hp
  · exact not_prime_17
  · exact not_prime_20

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217495.main := by
  intro h1 h2 n hp
  by_cases hr : n % 3 = 2
  · by_cases hn : n ≤ 20
    · exact finite_part n hn hr hp
    · rcases Nat.even_or_odd n with he | ho
      · exact h1 n (not_le.mp hn) hr he hp
      · exact h2 n (not_le.mp hn) hr ho hp
  · have hd : 3 ∣ f n := three_dvd hr
    have hgt : 3 < f n := by
      unfold f
      exact Nat.lt_of_lt_of_le (by norm_num : 3 < 21)
        (Nat.le_add_left 21 (2 * n ^ 2 + 46 * n))
    intro hM
    have h3 := hp.eq_one_or_self_of_dvd 3 hd
    clear hM hp hd
    omega

end OMA.R_oeis_a217495_R2
