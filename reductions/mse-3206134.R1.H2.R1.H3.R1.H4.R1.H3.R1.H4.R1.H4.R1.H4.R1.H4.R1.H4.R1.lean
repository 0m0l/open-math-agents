import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
Sub-reduction of the residual wide-step palindrome problem
`mse-3206134.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4`

The parent residual keeps the products of at least eight terms at or above `10 ^ 35`. `H1`, `H2`
and `H3` are finite checks: the band `[10 ^ 35, 10 ^ 36)` for at least eight terms, and the band
`[10 ^ 36, 10 ^ 37)` for eight terms and for at least nine terms. The residual hypothesis (`H4`)
keeps all inherited invariants and the other size bounds. It is still open: it has no bound on
`(n, a, d)`, so the finite checks do not make the unbounded part of the problem easier.

Source: https://math.stackexchange.com/questions/3206134
-- Credit: @bigdegenenergy
-/

namespace OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

open Finset OMA.S_mse_3206134

/-- No wide odd-step progression of at least eight terms has a palindromic product in
`[10 ^ 35, 10 ^ 36)`. -/
def H1 : Prop :=
  ∀ n a d : ℕ, 8 ≤ n → 1 ≤ a → d % 10 = 5 → a % 5 ≠ 0 →
    4 * a ≤ ((n - 1) * d - 1) ^ 2 →
    let P := ∏ i ∈ range n, (a + i * d)
    10 ^ 35 ≤ P → P < 10 ^ 36 → ¬ IsPalindrome P

/-- No wide odd-step eight-term progression has a palindromic product in `[10 ^ 36, 10 ^ 37)`. -/
def H2 : Prop :=
  ∀ a d : ℕ, 1 ≤ a → d % 10 = 5 → a % 5 ≠ 0 →
    4 * a ≤ ((8 - 1) * d - 1) ^ 2 →
    let P := ∏ i ∈ range 8, (a + i * d)
    10 ^ 36 ≤ P → P < 10 ^ 37 → ¬ IsPalindrome P

/-- No wide odd-step progression of at least nine terms has a palindromic product in
`[10 ^ 36, 10 ^ 37)`. -/
def H3 : Prop :=
  ∀ n a d : ℕ, 9 ≤ n → 1 ≤ a → d % 10 = 5 → a % 5 ≠ 0 →
    4 * a ≤ ((n - 1) * d - 1) ^ 2 →
    let P := ∏ i ∈ range n, (a + i * d)
    10 ^ 36 ≤ P → P < 10 ^ 37 → ¬ IsPalindrome P

/-- Residual wide branch: at least 29 digits for six terms, 35 for seven, 38 for eight or more. -/
def H4 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 1 ≤ a → 1 ≤ d → d % 10 = 5 → a % 5 ≠ 0 →
    4 * a ≤ ((n - 1) * d - 1) ^ 2 →
    let P := ∏ i ∈ range n, (a + i * d)
    10 ^ 28 ≤ P →
    (7 ≤ n → 10 ^ 34 ≤ P) →
    (8 ≤ n → 10 ^ 37 ≤ P) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 n a d hn ha hd hd10 ha5 hwide P h28 h34 h35 h9 hlead hlast hleg h16 hp5 hm2
    hm4 hm5 hm20 hpref h11 hpal
  have h37 : 8 ≤ n → 10 ^ 37 ≤ P := by
    intro h8
    have h36 : 10 ^ 36 ≤ P := by
      by_contra hc
      exact h1 n a d h8 ha hd10 ha5 hwide (h35 h8) (not_le.mp hc) hpal
    by_contra hc
    by_cases h9n : 9 ≤ n
    · exact h3 n a d h9n ha hd10 ha5 hwide h36 (not_le.mp hc) hpal
    · obtain rfl : n = 8 := by omega
      exact h2 a d ha hd10 ha5 hwide h36 (not_le.mp hc) hpal
  exact h4 n a d hn ha hd hd10 ha5 hwide h28 h34 h37 h9 hlead hlast hleg h16 hp5 hm2 hm4 hm5 hm20
    hpref h11 hpal

end OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
