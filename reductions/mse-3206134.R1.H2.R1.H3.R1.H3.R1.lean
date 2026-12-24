import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1
import Mathlib

/-!
Sub-reduction of the narrow-step five-coprime palindrome problem `mse-3206134.R1.H2.R1.H3.R1.H3`

In the narrow branch the center `c = 2 * a + (n - 1) * d` satisfies
`(c - 1) ^ n < 2 ^ n * P < c ^ n`, so `c` alone fixes a leading block of decimal digits of the
product `P`. We remove the products below `10 ^ 28` (`H1`) and the infinite family in which a
leading block pinned by `c`, of any length, disagrees with the reversed trailing block (`H2`).
The residual hypothesis (`H3`) assumes that all pinned blocks agree. It is still open.

Source: https://math.stackexchange.com/questions/3206134
-- Credit: @bigdegenenergy
-/

namespace OMA.R_mse_3206134_R1_H2_R1_H3_R1_H3_R1

open Finset OMA.S_mse_3206134

/-- No narrow odd-step progression has a palindromic product in `[10 ^ 16, 10 ^ 28)`. -/
def H1 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 1 ≤ a → 1 ≤ d → d % 10 = 5 → a % 5 ≠ 0 →
    ((n - 1) * d - 1) ^ 2 < 4 * a →
    let P := ∏ i ∈ range n, (a + i * d)
    10 ^ 16 ≤ P → P < 10 ^ 28 → ¬ IsPalindrome P

/-- If the center bracket pins the leading `j + 1` digits to `u`, for any `j`, and the reversal
of `u` is not the residue of the product modulo `10 ^ (j + 1)`, the product is not a palindrome. -/
def H2 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 1 ≤ a → 1 ≤ d → d % 10 = 5 → a % 5 ≠ 0 →
    ((n - 1) * d - 1) ^ 2 < 4 * a →
    let P := ∏ i ∈ range n, (a + i * d)
    (∃ j k u : ℕ, 10 ^ j ≤ u ∧ u < 10 ^ (j + 1) ∧
      2 ^ n * u * 10 ^ k ≤ (2 * a + (n - 1) * d - 1) ^ n ∧
      (2 * a + (n - 1) * d) ^ n ≤ 2 ^ n * (u + 1) * 10 ^ k ∧
      P % 10 ^ (j + 1) ≠ Nat.ofDigits 10 (Nat.digits 10 u).reverse) →
    ¬ IsPalindrome P

/-- Residual narrow branch: at least 29 digits, and every leading block pinned by the center
`2 * a + (n - 1) * d` already matches the reversed trailing block. -/
def H3 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 1 ≤ a → 1 ≤ d → d % 10 = 5 → a % 5 ≠ 0 →
    ((n - 1) * d - 1) ^ 2 < 4 * a →
    let P := ∏ i ∈ range n, (a + i * d)
    10 ^ 28 ≤ P →
    (∀ j k u : ℕ, 10 ^ j ≤ u → u < 10 ^ (j + 1) →
      2 ^ n * u * 10 ^ k ≤ (2 * a + (n - 1) * d - 1) ^ n →
      (2 * a + (n - 1) * d) ^ n ≤ 2 ^ n * (u + 1) * 10 ^ k →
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

theorem main : H1 → H2 → H3 → OMA.R_mse_3206134_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 n a d hn ha hd hd10 ha5 hnar P hge _ hlo hhi hleg h16 _ hp5 hm2 hm4 hm5 hm20
    hpref h11 hpal
  by_cases hsmall : P < 10 ^ 28
  · exact h1 n a d hn ha hd hd10 ha5 hnar hge hsmall hpal
  by_cases hpin : ∃ j k u : ℕ, 10 ^ j ≤ u ∧ u < 10 ^ (j + 1) ∧
      2 ^ n * u * 10 ^ k ≤ (2 * a + (n - 1) * d - 1) ^ n ∧
      (2 * a + (n - 1) * d) ^ n ≤ 2 ^ n * (u + 1) * 10 ^ k ∧
      P % 10 ^ (j + 1) ≠ Nat.ofDigits 10 (Nat.digits 10 u).reverse
  · exact h2 n a d hn ha hd hd10 ha5 hnar hpin hpal
  · refine h3 n a d hn ha hd hd10 ha5 hnar (not_lt.mp hsmall) ?_ hlo hhi hleg h16 hp5 hm2 hm4 hm5
      hm20 hpref h11 hpal
    intro j k u h1 h2 h3 h4
    by_contra hne
    exact hpin ⟨j, k, u, h1, h2, h3, h4, hne⟩

end OMA.R_mse_3206134_R1_H2_R1_H3_R1_H3_R1
