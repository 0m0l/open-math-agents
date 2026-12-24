import OMAReductions.R_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
Sub-reduction of `mse-3206134.R2.H1.R2.H3.R1.H3.R1.H2.R1.H2` (odd `5`-multiple narrow products with
an even number `2 * k` of digits, leading digit `5`, `18 ≤ k`).

We split off the finite band `k = 18` (products with `36` digits) in three step ranges, each closed
by a kernel sweep over the centre window fixed by the leading digit:
`H1` (`7 ≤ n`, or `n = 6` with `d < 128`), `H2` (`n = 6`, `128 ≤ d < 256`),
`H3` (`n = 6`, `256 ≤ d`); the residual band `19 ≤ k` is `H4`.

Source: https://math.stackexchange.com/questions/3206134
-- Credit: @bigdegenenergy
-/

namespace OMA.R_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1

open Finset OMA.S_mse_3206134

/-- Finite band `k = 18`, first part: `7 ≤ n`, or small steps `d < 128`. -/
def H1 : Prop :=
  ∀ n a d k : ℕ, 6 ≤ n → 300 < a → 0 < d →
    ((n - 1) * d - 1) ^ 2 < 4 * a → 18 ≤ k → k ≤ 18 → (7 ≤ n ∨ d < 128) →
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

/-- Finite band `k = 18`, second part: `n = 6`, `128 ≤ d < 256`. -/
def H2 : Prop :=
  ∀ n a d k : ℕ, 6 ≤ n → 300 < a → 0 < d →
    ((n - 1) * d - 1) ^ 2 < 4 * a → 18 ≤ k → k ≤ 18 → n ≤ 6 → 128 ≤ d → d < 256 →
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

/-- Finite band `k = 18`, third part: `n = 6`, `256 ≤ d`. -/
def H3 : Prop :=
  ∀ n a d k : ℕ, 6 ≤ n → 300 < a → 0 < d →
    ((n - 1) * d - 1) ^ 2 < 4 * a → 18 ≤ k → k ≤ 18 → n ≤ 6 → 256 ≤ d →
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

/-- Residual band `19 ≤ k`. -/
def H4 : Prop :=
  ∀ n a d k : ℕ, 6 ≤ n → 300 < a → 0 < d →
    ((n - 1) * d - 1) ^ 2 < 4 * a → 19 ≤ k →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n a d k hn ha hd narrow hk
  by_cases hk18 : k ≤ 18
  · by_cases hsmall : 7 ≤ n ∨ d < 128
    · exact h1 n a d k hn ha hd narrow hk hk18 hsmall
    · by_cases hmid : d < 256
      · exact h2 n a d k hn ha hd narrow hk hk18 (by omega) (by omega) hmid
      · exact h3 n a d k hn ha hd narrow hk hk18 (by omega) (by omega)
  · exact h4 n a d k hn ha hd narrow (by omega)

end OMA.R_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1
