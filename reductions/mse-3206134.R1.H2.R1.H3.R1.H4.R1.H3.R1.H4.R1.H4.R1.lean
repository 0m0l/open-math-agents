import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/-!
Sub-reduction of the residual wide-step palindrome problem
`mse-3206134.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4`

The parent residual keeps the six-term products at or above `10 ^ 27` and the longer products at
or above `10 ^ 30`. `H1` and `H2` are finite checks: the six-term band `[10 ^ 27, 10 ^ 28)`, split at
step `d = 10005`. `H3` is the finite band `[10 ^ 30, 10 ^ 32)` for at least seven terms. The residual
hypothesis (`H4`) keeps all inherited invariants. It is still open: it has no bound on `(n, a, d)`,
so the finite checks do not make the unbounded part of the problem easier.

Source: https://math.stackexchange.com/questions/3206134
-- Credit: @bigdegenenergy
-/

namespace OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1

open Finset OMA.S_mse_3206134

/-- No wide odd-step six-term progression with `d < 10005` has a palindromic product in
`[10 ^ 27, 10 ^ 28)`. -/
def H1 : Prop :=
  ∀ a d : ℕ, 1 ≤ a → d % 10 = 5 → a % 5 ≠ 0 →
    4 * a ≤ ((6 - 1) * d - 1) ^ 2 → d < 10005 →
    let P := ∏ i ∈ range 6, (a + i * d)
    10 ^ 27 ≤ P → P < 10 ^ 28 → ¬ IsPalindrome P

/-- No wide odd-step six-term progression with `10005 ≤ d` has a palindromic product in
`[10 ^ 27, 10 ^ 28)`. -/
def H2 : Prop :=
  ∀ a d : ℕ, 1 ≤ a → d % 10 = 5 → a % 5 ≠ 0 →
    4 * a ≤ ((6 - 1) * d - 1) ^ 2 → 10005 ≤ d →
    let P := ∏ i ∈ range 6, (a + i * d)
    10 ^ 27 ≤ P → P < 10 ^ 28 → ¬ IsPalindrome P

/-- No wide odd-step progression of at least seven terms has a palindromic product in
`[10 ^ 30, 10 ^ 32)`. -/
def H3 : Prop :=
  ∀ n a d : ℕ, 7 ≤ n → 1 ≤ a → d % 10 = 5 → a % 5 ≠ 0 →
    4 * a ≤ ((n - 1) * d - 1) ^ 2 →
    let P := ∏ i ∈ range n, (a + i * d)
    10 ^ 30 ≤ P → P < 10 ^ 32 → ¬ IsPalindrome P

/-- Residual wide branch: at least 29 digits for six terms, at least 33 digits otherwise. -/
def H4 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 1 ≤ a → 1 ≤ d → d % 10 = 5 → a % 5 ≠ 0 →
    4 * a ≤ ((n - 1) * d - 1) ^ 2 →
    let P := ∏ i ∈ range n, (a + i * d)
    10 ^ 28 ≤ P →
    (7 ≤ n → 10 ^ 32 ≤ P) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 n a d hn ha hd hd10 ha5 hwide P h27 h30 h9 hlead hlast hleg h16 hp5 hm2
    hm4 hm5 hm20 hpref h11 hpal
  have h32 : 7 ≤ n → 10 ^ 32 ≤ P := by
    intro h7
    by_contra hc
    exact h3 n a d h7 ha hd10 ha5 hwide (h30 h7) (not_le.mp hc) hpal
  have h28 : 10 ^ 28 ≤ P := by
    by_cases h6 : n = 6
    · subst h6
      by_contra hc
      by_cases hs : d < 10005
      · exact h1 a d ha hd10 ha5 hwide hs h27 (not_le.mp hc) hpal
      · exact h2 a d ha hd10 ha5 hwide (not_lt.mp hs) h27 (not_le.mp hc) hpal
    · exact le_trans (by norm_num) (h32 (by omega))
  exact h4 n a d hn ha hd hd10 ha5 hwide h28 h32 h9 hlead hlast hleg h16 hp5 hm2 hm4 hm5 hm20
    hpref h11 hpal

end OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1
