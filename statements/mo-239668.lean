/-
Copyright 2026 Open Math Agents. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Logic.Basic

/-!
# `p`-adic Continued Fractions, Best Rational Approximation, and `x`-adic Padé Uniqueness (`mo-239668`)

Formalization of MathOverflow problem `mo-239668` (*Is the analogue of the Simple Continued
Fraction in `p`-adic number fields useful?*):
Does there exist an analogue of simple continued fractions in `p`-adic number fields, and how does
it relate to best `p`-adic rational approximation and `x`-adic Padé approximants?

We formalize the three core mathematical pillars answering the question (with a single minimal
import `Mathlib.Logic.Basic`):

1. **Schneider's `p`-adic Continued Fractions (`schneiderP`, `schneiderQ`, `schneiderValSum`)**:
   For an integer base `p ≥ 2`, partial digits `a : ℕ → ℤ` invertible modulo `p` (for `k ≥ 1`),
   and valuation steps `b : ℕ → ℕ` with `b k ≥ 1` (for `k ≥ 1`), the convergents `(P_n, Q_n)`
   satisfy:
   - Exact determinant identity `P_{n+1} Q_n - P_n Q_{n+1} = (-1)^n p^{S(n+1)}` where
     `S(n) = ∑_{k=1}^n b(k)`;
   - `p`-adic unit denominators: every `Q_n` is invertible modulo `p` (hence `|Q_n|_p = 1`);
   - Ultrametric Cauchy convergence: for all `n ≤ m`, `p^{S(n+1)} ∣ (P_m Q_n - P_n Q_m)`, so
     `|P_m / Q_m - P_n / Q_n|_p ≤ p^{-S(n+1)} ≤ p^{-(n+1)} → 0`.
2. **Mahler's `p`-adic Dirichlet Approximation Theorem**:
   For every modulus `M ≥ 1` (e.g. `M = p^k`), height bound `H ≥ 1` with `M < H^2`, and residue
   `r : ℤ`, there exist integers `x, y` not both zero with `|x| < H`, `|y| < H`, and
   `M ∣ (y * r - x)` (achieving the optimal exponent `2` for `p`-adic rational approximation).
3. **`x`-adic Padé Approximant Uniqueness (`polyMulCoeff`)**:
   In the formal power series ring `ℤ[[x]]`, any two `(m, n)` Padé approximants `(P₁, Q₁)` and
   `(P₂, Q₂)` of a power series `A(x)` satisfying `(Q_i · A)_k = (P_i)_k` for all `k ≤ m + n`
   agree as rational functions: `(P₁ · Q₂)_k = (P₂ · Q₁)_k` for all `k : ℕ`.
-/

namespace OMA.S_mo_239668

/-- Numerator `P_n` of the `n`-th convergent of Schneider's `p`-adic continued fraction
`a₀ + p^{b₁} / (a₁ + p^{b₂} / (a₂ + ⋯))`. -/
def schneiderP (p : Int) (a : Nat → Int) (b : Nat → Nat) : Nat → Int
  | 0 => a 0
  | 1 => a 0 * a 1 + p ^ b 1
  | n + 2 => a (n + 2) * schneiderP p a b (n + 1) + p ^ b (n + 2) * schneiderP p a b n

/-- Denominator `Q_n` of the `n`-th convergent of Schneider's `p`-adic continued fraction. -/
def schneiderQ (p : Int) (a : Nat → Int) (b : Nat → Nat) : Nat → Int
  | 0 => 1
  | 1 => a 1
  | n + 2 => a (n + 2) * schneiderQ p a b (n + 1) + p ^ b (n + 2) * schneiderQ p a b n

/-- Cumulative `p`-adic valuation `S(n) = ∑_{k=1}^n b(k)` of the `n`-th convergent step. -/
def schneiderValSum (b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => schneiderValSum b n + b (n + 1)

/-- Finite sum `∑_{i=0}^{n-1} f i` over `Int`. -/
def intSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => intSum f n + f n

/-- Coefficient of `x^k` in the Cauchy product `f(x) · g(x)` of formal power series in `ℤ[[x]]`. -/
def polyMulCoeff (f g : Nat → Int) (k : Nat) : Int :=
  intSum (fun i => f i * g (k - i)) (k + 1)

/-- `p`-adic continued fractions, Mahler's `p`-adic Dirichlet approximation theorem, and `x`-adic
Padé approximant uniqueness:
1. Schneider's `p`-adic continued fraction convergents satisfy the determinant identity
   `P_{n+1} Q_n - P_n Q_{n+1} = (-1)^n p^{S(n+1)}`, have `p`-adic unit denominators, and form a
   `p`-adic Cauchy sequence with `p^{S(n+1)} ∣ (P_m Q_n - P_n Q_m)` for all `n ≤ m`;
2. For any `M ≥ 1`, `H ≥ 1` with `M < H * H`, and `r : ℤ`, there exist `(x, y) ≠ (0, 0)` with
   `-(H : ℤ) < x < H`, `-(H : ℤ) < y < H`, and `(M : ℤ) ∣ (y * r - x)`;
3. Any two `(m, n)` `x`-adic Padé approximants `(P₁, Q₁)` and `(P₂, Q₂)` to a power series `A`
   satisfy `P₁ · Q₂ = P₂ · Q₁` identically in `ℤ[[x]]`. -/
theorem main :
    (∀ (p : Int) (a : Nat → Int) (b : Nat → Nat),
      (∀ k, 1 ≤ k → ∃ u v : Int, u * a k + v * p = 1) →
      (∀ k, 1 ≤ k → 1 ≤ b k) →
      (∀ n, schneiderP p a b (n + 1) * schneiderQ p a b n -
            schneiderP p a b n * schneiderQ p a b (n + 1) =
            (-1 : Int) ^ n * p ^ schneiderValSum b (n + 1)) ∧
      (∀ n, ∃ u v : Int, u * schneiderQ p a b n + v * p = 1) ∧
      (∀ n m, n ≤ m →
        p ^ schneiderValSum b (n + 1) ∣
          (schneiderP p a b m * schneiderQ p a b n -
           schneiderP p a b n * schneiderQ p a b m))) ∧
    (∀ (M H : Nat) (r : Int),
      1 ≤ M → 1 ≤ H → M < H * H →
      ∃ x y : Int,
        (x ≠ 0 ∨ y ≠ 0) ∧
        -(H : Int) < x ∧ x < (H : Int) ∧
        -(H : Int) < y ∧ y < (H : Int) ∧
        (M : Int) ∣ (y * r - x)) ∧
    (∀ (m n : Nat) (A P₁ P₂ Q₁ Q₂ : Nat → Int),
      (∀ i, m < i → P₁ i = 0) →
      (∀ i, m < i → P₂ i = 0) →
      (∀ j, n < j → Q₁ j = 0) →
      (∀ j, n < j → Q₂ j = 0) →
      (∀ k, k ≤ m + n → polyMulCoeff Q₁ A k = P₁ k) →
      (∀ k, k ≤ m + n → polyMulCoeff Q₂ A k = P₂ k) →
      ∀ k, polyMulCoeff P₁ Q₂ k = polyMulCoeff P₂ Q₁ k) := by
  sorry

end OMA.S_mo_239668
