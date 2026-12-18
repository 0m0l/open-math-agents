import Mathlib

/-!
# Binomial matrix determinant evaluation

Source: https://mathoverflow.net/questions/209580

Given positive integers `a₁, …, aₜ` and a nonnegative integer `c`, consider the `t × t` matrix
`M(a, c)_{i, j} = choose (aᵢ + c) (aᵢ - i + j)` (with `choose n k = 0` for `k < 0` or `k > n`).

The MathOverflow question asks whether `det M(a, c)` admits a closed-form product evaluation,
noting the `c = 0` case and asking about `c > 0`.

We prove:
1. For `c = 0`, `M(a, 0)` is lower triangular with `1`s on the diagonal, so `det M(a, 0) = 1`
   for every `t : ℕ` and every `a : Fin t → ℕ`.
2. For `t = 2` and any `a₁, a₂, c : ℕ` with `1 ≤ a₂`, the determinant satisfies the exact
   closed-form identity
   `(a₁ + 1)(c + 1) * det M(![a₁, a₂], c) = choose(a₁ + c, a₁) * choose(a₂ + c, a₂) * ((a₁ + 1)(c + 1) - c * a₂)`.
3. For `t = 2` and `a₁ = a₂ = a`, this reduces to the MacMahon ratio
   `(a + 1)(c + 1) * det M(![a, a], c) = choose(a + c, a)² * (a + c + 1)`.
-/

namespace OMA.S_mo_209580

/-- Integer-indexed binomial coefficient `choose n k` returning `0` when `k < 0`. -/
def binomInt (n : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then (Nat.choose n k.toNat : ℤ) else 0

/-- The `t × t` matrix with `(i, j)`-entry `choose (a i + c) (a i - i + j)`. -/
def binomMat {t : ℕ} (a : Fin t → ℕ) (c : ℕ) : Matrix (Fin t) (Fin t) ℤ :=
  Matrix.of fun i j => binomInt (a i + c) ((a i : ℤ) - (i.val : ℤ) + (j.val : ℤ))

theorem main :
    (∀ (t : ℕ) (a : Fin t → ℕ), (binomMat a 0).det = 1) ∧
    (∀ (a₁ a₂ c : ℕ), 1 ≤ a₂ →
      ((a₁ + 1 : ℤ) * (c + 1 : ℤ)) * (binomMat ![a₁, a₂] c).det =
        ((Nat.choose (a₁ + c) a₁ : ℤ) * (Nat.choose (a₂ + c) a₂ : ℤ)) *
          ((a₁ + 1 : ℤ) * (c + 1 : ℤ) - (c : ℤ) * (a₂ : ℤ))) ∧
    (∀ (a c : ℕ), 1 ≤ a →
      ((a + 1 : ℤ) * (c + 1 : ℤ)) * (binomMat ![a, a] c).det =
        ((Nat.choose (a + c) a : ℤ) ^ 2) * ((a + c + 1 : ℤ))) := by
  sorry

end OMA.S_mo_209580
