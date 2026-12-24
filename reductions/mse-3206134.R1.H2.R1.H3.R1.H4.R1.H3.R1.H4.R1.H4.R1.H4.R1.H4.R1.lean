import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
Sub-reduction of the residual wide-step palindrome problem
`mse-3206134.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4`

The parent residual keeps the seven-term products at or above `10 ^ 33`. `H1`, `H2` and `H3` are
finite checks: the seven-term band `[10 ^ 33, 10 ^ 34)`, split at the steps `11205` and `40005`. The
residual hypothesis (`H4`) keeps all inherited invariants and the other size bounds. It is still
open: it has no bound on `(n, a, d)`, so the finite checks do not make the unbounded part of the
problem easier.

Source: https://math.stackexchange.com/questions/3206134
-- Credit: @bigdegenenergy
-/

namespace OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1

open Finset OMA.S_mse_3206134

/-- No wide odd-step seven-term progression with `d < 11205` has a palindromic product in
`[10 ^ 33, 10 ^ 34)`. -/
def H1 : Prop :=
  ∀ a d : ℕ, 1 ≤ a → d % 10 = 5 → a % 5 ≠ 0 →
    4 * a ≤ ((7 - 1) * d - 1) ^ 2 → d < 11205 →
    let P := ∏ i ∈ range 7, (a + i * d)
    10 ^ 33 ≤ P → P < 10 ^ 34 → ¬ IsPalindrome P

/-- No wide odd-step seven-term progression with `11205 ≤ d < 40005` has a palindromic product in
`[10 ^ 33, 10 ^ 34)`. -/
def H2 : Prop :=
  ∀ a d : ℕ, 1 ≤ a → d % 10 = 5 → a % 5 ≠ 0 →
    4 * a ≤ ((7 - 1) * d - 1) ^ 2 → 11205 ≤ d → d < 40005 →
    let P := ∏ i ∈ range 7, (a + i * d)
    10 ^ 33 ≤ P → P < 10 ^ 34 → ¬ IsPalindrome P

/-- No wide odd-step seven-term progression with `40005 ≤ d` has a palindromic product in
`[10 ^ 33, 10 ^ 34)`. -/
def H3 : Prop :=
  ∀ a d : ℕ, 1 ≤ a → d % 10 = 5 → a % 5 ≠ 0 →
    4 * a ≤ ((7 - 1) * d - 1) ^ 2 → 40005 ≤ d →
    let P := ∏ i ∈ range 7, (a + i * d)
    10 ^ 33 ≤ P → P < 10 ^ 34 → ¬ IsPalindrome P

/-- Residual wide branch: at least 29 digits for six terms, 35 for seven, 36 for eight or more. -/
def H4 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 1 ≤ a → 1 ≤ d → d % 10 = 5 → a % 5 ≠ 0 →
    4 * a ≤ ((n - 1) * d - 1) ^ 2 →
    let P := ∏ i ∈ range n, (a + i * d)
    10 ^ 28 ≤ P →
    (7 ≤ n → 10 ^ 34 ≤ P) →
    (8 ≤ n → 10 ^ 35 ≤ P) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 n a d hn ha hd hd10 ha5 hwide P h28 h33 h35 h9 hlead hlast hleg h16 hp5 hm2
    hm4 hm5 hm20 hpref h11 hpal
  have h34 : 7 ≤ n → 10 ^ 34 ≤ P := by
    intro h7
    by_cases h8 : 8 ≤ n
    · exact le_trans (by norm_num) (h35 h8)
    · obtain rfl : n = 7 := by omega
      by_contra hc
      by_cases hs : d < 11205
      · exact h1 a d ha hd10 ha5 hwide hs (h33 h7) (not_le.mp hc) hpal
      · by_cases ht : d < 40005
        · exact h2 a d ha hd10 ha5 hwide (not_lt.mp hs) ht (h33 h7) (not_le.mp hc) hpal
        · exact h3 a d ha hd10 ha5 hwide (not_lt.mp ht) (h33 h7) (not_le.mp hc) hpal
  exact h4 n a d hn ha hd hd10 ha5 hwide h28 h34 h35 h9 hlead hlast hleg h16 hp5 hm2 hm4 hm5 hm20
    hpref h11 hpal

end OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
