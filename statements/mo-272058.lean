import Mathlib

/-!
# Slope Semistability, Ramanathan Degree Inequality, and Unipotent Automorphisms

Source: https://mathoverflow.net/questions/272058 (question body recalling
Ramanathan's semistability `deg(E_P ×_P A^1_χ) ≤ 0` and its agreement with
slope semistability for `GL_n`, plus comment on unipotent automorphisms).

This statement formalizes three exact algebraic cores:
1. **Agreement of slope semistability and determinant-character degree:**
   for any `d₁, d₂ : ℤ` and `r₁, r₂ : ℕ` with `0 < r₁` and `0 < r₂`,
   `(d₁ : ℚ) / r₁ ≤ (d₁ + d₂ : ℚ) / (r₁ + r₂) ↔ (r₂ : ℤ) * d₁ - (r₁ : ℤ) * d₂ ≤ 0`
   (and equivalently `(d₁ + d₂ : ℚ) / (r₁ + r₂) ≤ (d₂ : ℚ) / r₂`).
2. **Unipotent matrix invariants (`(A - 1)^n = 0` → `det A = 1`, `tr A = n`):**
   for any field `K` and `A : Matrix (Fin 2) (Fin 2) K`, `A.charpoly = (X - 1)^2`
   iff `A.trace = 2 ∧ A.det = 1`, and in that case `(A - 1)^2 = 0` (Cayley-Hamilton).
3. **Multiplicative stability of unipotent `2 × 2` matrices with trivial reduction:**
   for any commutative ring `R`, the upper-triangular unipotent matrices
   `U(b) = !![1, b; 0, 1]` satisfy `U(b₁) * U(b₂) = U(b₁ + b₂)`, `det (U b) = 1`,
   and `(U b - 1)^2 = 0`.

What is not formalized: semistable `G`-bundles on smooth projective curves in
positive characteristic or Langer's boundedness theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_272058

theorem main : (∀ (d₁ d₂ : ℤ) (r₁ r₂ : ℕ), 0 < r₁ → 0 < r₂ → ((d₁ : ℚ) / (r₁ : ℚ) ≤ ((d₁ + d₂ : ℤ) : ℚ) / ((r₁ + r₂ : ℕ) : ℚ) ↔ (r₂ : ℤ) * d₁ - (r₁ : ℤ) * d₂ ≤ 0) ∧ (((d₁ + d₂ : ℤ) : ℚ) / ((r₁ + r₂ : ℕ) : ℚ) ≤ (d₂ : ℚ) / (r₂ : ℚ) ↔ (r₂ : ℤ) * d₁ - (r₁ : ℤ) * d₂ ≤ 0)) ∧ (∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K), (A.charpoly = (Polynomial.X - 1) ^ 2 ↔ A.trace = 2 ∧ A.det = 1) ∧ (A.trace = 2 → A.det = 1 → (A - 1) ^ 2 = 0)) ∧ (∀ (R : Type) [CommRing R] (b₁ b₂ : R), (!![1, b₁; 0, 1] : Matrix (Fin 2) (Fin 2) R) * !![1, b₂; 0, 1] = !![1, b₁ + b₂; 0, 1] ∧ ((!![1, b₁; 0, 1] : Matrix (Fin 2) (Fin 2) R) - 1) ^ 2 = 0) := by sorry

end OMA.S_mo_272058
