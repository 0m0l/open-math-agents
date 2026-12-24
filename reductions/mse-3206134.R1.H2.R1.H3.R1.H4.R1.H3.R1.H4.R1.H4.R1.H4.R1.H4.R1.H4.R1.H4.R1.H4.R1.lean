import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
Sub-reduction of the residual wide-step palindrome problem
`mse-3206134.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4`

`H1`, `H2` and `H3` are finite checks: the band `[10 ^ 30, 10 ^ 31)` for six terms, the band
`[10 ^ 35, 10 ^ 36)` for seven terms, and the band `[10 ^ 39, 10 ^ 40)` for at least eight terms.
The residual hypothesis (`H4`) keeps all inherited invariants. It is still open: it has no bound on
`(n, a, d)`, so the finite checks do not make the unbounded part of the problem easier.

Source: https://math.stackexchange.com/questions/3206134
-- Credit: @bigdegenenergy
-/

namespace OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

open Finset OMA.S_mse_3206134

/-- No wide odd-step six-term progression has a palindromic product in `[10 ^ 30, 10 ^ 31)`. -/
def H1 : Prop :=
  ∀ a d : ℕ, 1 ≤ a → d % 10 = 5 → a % 5 ≠ 0 →
    4 * a ≤ ((6 - 1) * d - 1) ^ 2 →
    let P := ∏ i ∈ range 6, (a + i * d)
    10 ^ 30 ≤ P → P < 10 ^ 31 → ¬ IsPalindrome P

/-- No wide odd-step seven-term progression has a palindromic product in `[10 ^ 35, 10 ^ 36)`. -/
def H2 : Prop :=
  ∀ a d : ℕ, 1 ≤ a → d % 10 = 5 → a % 5 ≠ 0 →
    4 * a ≤ ((7 - 1) * d - 1) ^ 2 →
    let P := ∏ i ∈ range 7, (a + i * d)
    10 ^ 35 ≤ P → P < 10 ^ 36 → ¬ IsPalindrome P

/-- No wide odd-step progression of at least eight terms has a palindromic product in
`[10 ^ 39, 10 ^ 40)`. -/
def H3 : Prop :=
  ∀ n a d : ℕ, 8 ≤ n → 1 ≤ a → d % 10 = 5 → a % 5 ≠ 0 →
    4 * a ≤ ((n - 1) * d - 1) ^ 2 →
    let P := ∏ i ∈ range n, (a + i * d)
    10 ^ 39 ≤ P → P < 10 ^ 40 → ¬ IsPalindrome P

/-- Residual wide branch: at least 32 digits for six terms, 37 for seven, 41 for eight or more. -/
def H4 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 1 ≤ a → 1 ≤ d → d % 10 = 5 → a % 5 ≠ 0 →
    4 * a ≤ ((n - 1) * d - 1) ^ 2 →
    let P := ∏ i ∈ range n, (a + i * d)
    10 ^ 31 ≤ P →
    (7 ≤ n → 10 ^ 36 ≤ P) →
    (8 ≤ n → 10 ^ 40 ≤ P) →
    (d % 3 ≠ 0 → 9 ∣ P) →
    P / 10 ^ ((Nat.digits 10 P).length - 1) = P % 10 →
    (P % 10 = 2 ∨ P % 10 = 4 ∨ P % 10 = 6 ∨ P % 10 = 8) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 n a d hn ha hd hd10 ha5 hwide P h28 h34 h37 h9 hlead hlast hleg h16 hp5 hm2
    hm4 hm5 hm20 hpref h11 hpal
  have h39 : 8 ≤ n → 10 ^ 40 ≤ P := by
    intro h8
    by_contra hc
    exact h3 n a d h8 ha hd10 ha5 hwide (h37 h8) (not_le.mp hc) hpal
  have h35 : 7 ≤ n → 10 ^ 36 ≤ P := by
    intro h7
    by_cases h8 : 8 ≤ n
    · exact le_trans (by norm_num) (h39 h8)
    · obtain rfl : n = 7 := by omega
      by_contra hc
      exact h2 a d ha hd10 ha5 hwide (h34 h7) (not_le.mp hc) hpal
  have h30 : 10 ^ 31 ≤ P := by
    by_cases h7 : 7 ≤ n
    · exact le_trans (by norm_num) (h35 h7)
    · obtain rfl : n = 6 := by omega
      by_contra hc
      exact h1 a d ha hd10 ha5 hwide h28 (not_le.mp hc) hpal
  exact h4 n a d hn ha hd hd10 ha5 hwide h30 h35 h39 h9 hlead hlast hleg h16 hp5 hm2 hm4 hm5 hm20
    hpref h11 hpal

end OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
