import OMAReductions.R_mse_3206134_R2_H1_R2_H3_R1
import Mathlib

/-!
Sub-reduction of `mse-3206134.R2.H1.R2.H3.R1.H3` (odd `5`-multiple narrow products with an even
number `2 * k` of digits and leading digit `5`).

We split by the half digit count `k`: the finite band `10 ≤ k ≤ 16` (products below `10 ^ 32`,
`H1`, closed by a kernel sweep over the centre window fixed by the leading digit) and the
residual band `17 ≤ k` (`H2`).

Source: https://math.stackexchange.com/questions/3206134
-- Credit: @bigdegenenergy
-/

namespace OMA.R_mse_3206134_R2_H1_R2_H3_R1_H3_R1

open Finset OMA.S_mse_3206134

/-- Finite band `10 ≤ k ≤ 16`. -/
def H1 : Prop :=
  ∀ n a d k : ℕ, 6 ≤ n → 300 < a → 0 < d →
    ((n - 1) * d - 1) ^ 2 < 4 * a → 10 ≤ k → k ≤ 16 →
    (∀ e : ℕ, 2 * a + (n - 1) * d ≠ 2 * 10 ^ e) →
    a % 2 = 1 → d % 2 = 0 → (d % 5 ≠ 0 ∨ a % 5 = 0) →
    let p := ∏ i ∈ range n, (a + i * d)
    let c := 2 * a + (n - 1) * d
    10 ^ (2 * k - 1) ≤ p → p < 10 ^ (2 * k) →
    p % 10 = 5 → p % 11 = 0 → n < k →
    ((c - 1) ^ n < 2 ^ n * p ∧ 2 ^ n * p < c ^ n) →
    (2 ^ n * 5 * 10 ^ (2 * k - 1) < c ^ n ∧ (c - 1) ^ n < 2 ^ n * 6 * 10 ^ (2 * k - 1)) →
    (∃ i < min n 11, 11 ∣ a + i * d) →
    ¬ IsPalindrome p

/-- Residual band `17 ≤ k`. -/
def H2 : Prop :=
  ∀ n a d k : ℕ, 6 ≤ n → 300 < a → 0 < d →
    ((n - 1) * d - 1) ^ 2 < 4 * a → 17 ≤ k →
    (∀ e : ℕ, 2 * a + (n - 1) * d ≠ 2 * 10 ^ e) →
    a % 2 = 1 → d % 2 = 0 → (d % 5 ≠ 0 ∨ a % 5 = 0) →
    let p := ∏ i ∈ range n, (a + i * d)
    let c := 2 * a + (n - 1) * d
    10 ^ (2 * k - 1) ≤ p → p < 10 ^ (2 * k) →
    p % 10 = 5 → p % 11 = 0 → n < k →
    ((c - 1) ^ n < 2 ^ n * p ∧ 2 ^ n * p < c ^ n) →
    (2 ^ n * 5 * 10 ^ (2 * k - 1) < c ^ n ∧ (c - 1) ^ n < 2 ^ n * 6 * 10 ^ (2 * k - 1)) →
    (∃ i < min n 11, 11 ∣ a + i * d) →
    ¬ IsPalindrome p

theorem main : H1 → H2 → OMA.R_mse_3206134_R2_H1_R2_H3_R1.H3 := by
  intro h1 h2 n a d k hn ha hd narrow hk
  by_cases hk16 : k ≤ 16
  · exact h1 n a d k hn ha hd narrow hk hk16
  · exact h2 n a d k hn ha hd narrow (by omega)

end OMA.R_mse_3206134_R2_H1_R2_H3_R1_H3_R1
