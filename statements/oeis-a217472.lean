import Mathlib

/-!
# A217472: Melham's conjecture on odd Fibonacci power sums
Source: https://oeis.org/A217472

The entry refers to the original Melham conjecture, equation (2.7), on sums of
odd powers of even-index Fibonacci numbers. For each m≥1 the sum through
index 2n, multiplied by the product of the odd Lucas numbers through L₂ₘ₊₁,
equals (F₂ₙ₊₁−1)² times an integer polynomial of degree 2m−1 evaluated at
F₂ₙ₊₁. This is true. The differences of odd powers of adjacent odd-index
Fibonacci values give a triangular polynomial family with odd Lucas leading
coefficients. Inverting that family and telescoping gives the claimed formula.

The scale is the product pL from the original Melham identity, as also used
in the worked fifth-power identity in A217471. For each m the statement uses
one polynomial for every n≥0, without selecting coefficients separately for
each n. It settles the referenced identity. Sun, Xie, and Yang gave a published
proof, available at https://arxiv.org/abs/1502.03294.
-/

namespace OMA.S_oeis_a217472

def lucas : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas n + lucas (n + 1)

def scale (m : ℕ) : ℤ :=
  ∏ j ∈ Finset.range (m + 1), lucas (2 * j + 1)

theorem main : ∀ m : ℕ, 1 ≤ m → ∃ P : Polynomial ℤ,
    P.natDegree = 2 * m - 1 ∧ ∀ n : ℕ,
      scale m * (∑ k ∈ Finset.range (n + 1), (Nat.fib (2 * k) : ℤ) ^ (2 * m + 1)) =
        ((Nat.fib (2 * n + 1) : ℤ) - 1) ^ 2 * P.eval (Nat.fib (2 * n + 1) : ℤ) := by
  sorry

end OMA.S_oeis_a217472
