import OMAReductions.R_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
Sub-reduction of `mse-3206134.R2.H1.R2.H3.R1.H3.R1.H2.R1.H2.R1.H4` (odd `5`-multiple narrow
products with `2 * k` digits, leading digit `5`, `19 ≤ k`).

We split off the finite bands `k = 19` (`H1`) and `k = 20` (`H2`). Each is closed by a kernel sweep
over residues of `a` modulo `1000`: the last three digits of the product fix its leading three digits,
and so a narrow window for the centre. The residual band `21 ≤ k` is `H3`.

Source: https://math.stackexchange.com/questions/3206134
-- Credit: @bigdegenenergy
-/

namespace OMA.R_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

open Finset OMA.S_mse_3206134

/-- Finite band `k = 19`. -/
def H1 : Prop :=
  ∀ n a d k : ℕ, 6 ≤ n → 300 < a → 0 < d →
    ((n - 1) * d - 1) ^ 2 < 4 * a → 19 ≤ k → k ≤ 19 →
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

/-- Finite band `k = 20`. -/
def H2 : Prop :=
  ∀ n a d k : ℕ, 6 ≤ n → 300 < a → 0 < d →
    ((n - 1) * d - 1) ^ 2 < 4 * a → 20 ≤ k → k ≤ 20 →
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

/-- Residual band `21 ≤ k`. -/
def H3 : Prop :=
  ∀ n a d k : ℕ, 6 ≤ n → 300 < a → 0 < d →
    ((n - 1) * d - 1) ^ 2 < 4 * a → 21 ≤ k →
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

theorem main : H1 → H2 → H3 → OMA.R_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 n a d k hn ha hd narrow hk
  by_cases hk19 : k ≤ 19
  · exact h1 n a d k hn ha hd narrow hk hk19
  · by_cases hk20 : k ≤ 20
    · exact h2 n a d k hn ha hd narrow (by omega) hk20
    · exact h3 n a d k hn ha hd narrow (by omega)

end OMA.R_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
