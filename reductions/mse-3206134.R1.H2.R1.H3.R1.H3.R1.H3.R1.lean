import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
Sub-reduction of the residual narrow-step palindrome problem `mse-3206134.R1.H2.R1.H3.R1.H3.R1.H3`

Write `c = 2 * a + (n - 1) * d`. Pairing the terms `a + i * d` and `a + (n - 1 - i) * d` gives
`4 ^ n * P ^ 2 = ∏ (c ^ 2 - ((n - 1 - 2 * i) * d) ^ 2)`. The product inequality and the inequality
of arithmetic and geometric means then give the second-order bracket (`H2`)
`c ^ (2 * n - 2) * (3 * c ^ 2 - n * (n ^ 2 - 1) * d ^ 2) ≤ 3 * 4 ^ n * P ^ 2` and
`12 ^ n * P ^ 2 ≤ (3 * c ^ 2 - (n ^ 2 - 1) * d ^ 2) ^ n`.
Its relative width is of order `(n / c) ^ 2`. The parent used the first-order bracket, of relative
width `n / c`, so the new bracket pins about twice as many leading digits. We remove the products
in `[10 ^ 28, 10 ^ 30)` (`H1`) and every progression in which a leading block pinned by the
second-order bracket disagrees with the reversed trailing block. The residual hypothesis (`H3`)
assumes that all blocks pinned by either bracket agree. It is still open.

Source: https://math.stackexchange.com/questions/3206134
-- Credit: @bigdegenenergy
-/

namespace OMA.R_mse_3206134_R1_H2_R1_H3_R1_H3_R1_H3_R1

open Finset OMA.S_mse_3206134

/-- No narrow odd-step progression has a palindromic product in `[10 ^ 28, 10 ^ 30)`. -/
def H1 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 1 ≤ a → 1 ≤ d → d % 10 = 5 → a % 5 ≠ 0 →
    ((n - 1) * d - 1) ^ 2 < 4 * a →
    let P := ∏ i ∈ range n, (a + i * d)
    10 ^ 28 ≤ P → P < 10 ^ 30 → ¬ IsPalindrome P

/-- Second-order center bracket for the product of an arithmetic progression. -/
def H2 : Prop :=
  ∀ n a d : ℕ, 2 ≤ n → 1 ≤ a →
    let P := ∏ i ∈ range n, (a + i * d)
    (2 * a + (n - 1) * d) ^ (2 * n - 2) *
        (3 * (2 * a + (n - 1) * d) ^ 2 - n * (n ^ 2 - 1) * d ^ 2) ≤ 3 * 4 ^ n * P ^ 2 ∧
      12 ^ n * P ^ 2 ≤ (3 * (2 * a + (n - 1) * d) ^ 2 - (n ^ 2 - 1) * d ^ 2) ^ n

/-- Residual narrow branch: at least 31 digits, and every leading block pinned by the first-order
or the second-order center bracket already matches the reversed trailing block. -/
def H3 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 1 ≤ a → 1 ≤ d → d % 10 = 5 → a % 5 ≠ 0 →
    ((n - 1) * d - 1) ^ 2 < 4 * a →
    let P := ∏ i ∈ range n, (a + i * d)
    10 ^ 30 ≤ P →
    (∀ j k u : ℕ, 10 ^ j ≤ u → u < 10 ^ (j + 1) →
      2 ^ n * u * 10 ^ k ≤ (2 * a + (n - 1) * d - 1) ^ n →
      (2 * a + (n - 1) * d) ^ n ≤ 2 ^ n * (u + 1) * 10 ^ k →
      P % 10 ^ (j + 1) = Nat.ofDigits 10 (Nat.digits 10 u).reverse) →
    (∀ j k u : ℕ, 10 ^ j ≤ u ∧ u < 10 ^ (j + 1) ∧
      3 * 4 ^ n * (u * 10 ^ k) ^ 2 ≤
        (2 * a + (n - 1) * d) ^ (2 * n - 2) *
          (3 * (2 * a + (n - 1) * d) ^ 2 - n * (n ^ 2 - 1) * d ^ 2) ∧
      (3 * (2 * a + (n - 1) * d) ^ 2 - (n ^ 2 - 1) * d ^ 2) ^ n <
        12 ^ n * ((u + 1) * 10 ^ k) ^ 2 →
      P % 10 ^ (j + 1) = Nat.ofDigits 10 (Nat.digits 10 u).reverse) →
    (2 * a + (n - 1) * d - 1) ^ n < 2 ^ n * P →
    2 ^ n * P < (2 * a + (n - 1) * d) ^ n →
    2 ^ (∑ m ∈ range n, n / 2 ^ (m + 1)) ∣ P →
    16 ∣ P →
    P % 5 = a ^ n % 5 →
    (2 ∣ n → P % 10 = 4 ∨ P % 10 = 6) →
    (4 ∣ n → P % 10 = 6) →
    (5 ∣ n → P % 25 = a ^ n % 25) →
    (20 ∣ n → P % 100 = 76) →
    (∀ k : ℕ, Nat.ofDigits 10 ((Nat.digits 10 P).reverse.take k) = P % 10 ^ k) →
    (Even (Nat.digits 10 P).length → ∃ i < min n 11, 11 ∣ a + i * d) →
    ¬ IsPalindrome P

/-- The leading `j + 1` digits `u` of a palindrome, reversed, are its trailing `j + 1` digits. -/
theorem mod_eq_of_leading {P j k u : ℕ} (hpal : IsPalindrome P) (hu1 : 10 ^ j ≤ u)
    (hu2 : u < 10 ^ (j + 1)) (hlo : u * 10 ^ k ≤ P) (hhi : P < (u + 1) * 10 ^ k) :
    P % 10 ^ (j + 1) = Nat.ofDigits 10 (Nat.digits 10 u).reverse := by
  have hdiv : P / 10 ^ k = u :=
    Nat.div_eq_of_lt_le hlo hhi
  have hlen : (Nat.digits 10 u).length = j + 1 := by
    have u1 := (Nat.digits_length_le_iff (by decide : 1 < 10) u (k := j + 1)).2 hu2
    have u2 := (Nat.lt_digits_length_iff (by decide : 1 < 10) u (k := j)).2 hu1
    omega
  have hdrop : (Nat.digits 10 P).drop k = Nat.digits 10 u := by
    rw [← hdiv, Nat.self_div_pow_eq_ofDigits_drop k P (by decide)]
    refine (Nat.digits_ofDigits 10 (by decide) _
      (fun x hx => Nat.digits_lt_base (by decide) (List.mem_of_mem_drop hx)) ?_).symm
    intro hne
    rw [List.getLast_drop]
    refine Nat.getLast_digit_ne_zero 10 ?_
    rintro rfl
    simp at hne
  have htake : (Nat.digits 10 P).take (j + 1) = (Nat.digits 10 u).reverse := by
    unfold IsPalindrome at hpal
    rw [← hdrop, List.reverse_drop, hpal]
    congr 1
    rw [← hlen, ← hdrop, List.length_drop]
  rw [← htake]
  exact Nat.self_mod_pow_eq_ofDigits_take (j + 1) P (by decide)

theorem main : H1 → H2 → H3 → OMA.R_mse_3206134_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 n a d hn ha hd hd10 ha5 hnar P hge hpin hlo hhi hleg h16 hp5 hm2 hm4 hm5 hm20
    hpref h11 hpal
  by_cases hsmall : P < 10 ^ 30
  · exact h1 n a d hn ha hd hd10 ha5 hnar hge hsmall hpal
  refine h3 n a d hn ha hd hd10 ha5 hnar (not_lt.mp hsmall) hpin ?_ hlo hhi hleg h16 hp5 hm2 hm4
    hm5 hm20 hpref h11 hpal
  rintro j k u ⟨hu1, hu2, hq1, hq2⟩
  obtain ⟨hb1, hb2⟩ := h2 n a d (by omega) ha
  refine mod_eq_of_leading (k := k) hpal hu1 hu2 ?_ ?_
  · have h := Nat.le_of_mul_le_mul_left (hq1.trans hb1) (by positivity)
    exact (Nat.pow_le_pow_iff_left (by decide)).mp h
  · have h := Nat.lt_of_mul_lt_mul_left (hb2.trans_lt hq2)
    exact (Nat.pow_lt_pow_iff_left (by decide)).mp h

end OMA.R_mse_3206134_R1_H2_R1_H3_R1_H3_R1_H3_R1
