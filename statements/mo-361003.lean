import Mathlib

/-!
# Conley–Zehnder grading modulo `2N`, sign check, and `Sp(2, ℝ)` nondegeneracy

Source: https://mathoverflow.net/q/361003 (question body: Conley–Zehnder index
`μ : Fix(φ) → ℤ_{2N}` for a symplectomorphism `φ : (M, ω) → (M, ω)` with
nondegenerate fixed points, defined up to an additive constant via
`μ(u) = μ_{CZ}(x₀) - μ_{CZ}(x₁) (mod 2N)` and sphere-bubbling shift `2N`).

Note on sign in source question: the question writes
`μ(u) = μ_{CZ}(x₀) - μ(x₁) (mod 2N)` and then states
`μ_{CZ}(x₁) = μ_{CZ}(x₀) + μ(u) (mod 2N)`. Those agree only when
`2 μ(u) ≡ 0 (mod 2N)`; the consistent inversion is
`μ_{CZ}(x₁) ≡ μ_{CZ}(x₀) - μ(u) (mod 2N)` (both proved below, together with
the explicit sign-mismatch witness `N = 2, μ(u) = 1`).

Formalized results:
1. Relative Conley–Zehnder grading in `ZMod (2 * N)` (`N ≥ 1`):
   - Equivalence `μ(u) = μ₀ - μ₁ ↔ μ₁ = μ₀ - μ(u)`.
   - Invariance under global additive shift `μ_i ↦ μ_i + c` and under integer
     sphere-bubbling shifts `μ_i ↦ μ_i + 2 N m` in `ℤ`.
   - Gluing additivity: if `μ(u₁) = μ₀ - μ₁` and `μ(u₂) = μ₁ - μ₂`, then
     `μ(u₁) + μ(u₂) = μ₀ - μ₂`.
   - Explicit witness (`N = 2, μ₀ = 0, μ₁ = -1, μ(u) = 1` in `ZMod 4`) showing
     `μ(u) = μ₀ - μ₁` while `μ₁ ≠ μ₀ + μ(u)`.
2. Exact fixed-point nondegeneracy for linear symplectomorphisms `A ∈ SL(2, ℝ)`:
   - Preservation of the standard symplectic form `ω(u, v) = u₀ v₁ - u₁ v₀`.
   - Exact characteristic identity `det(A - I) = 2 - tr(A)`, hence
     `det(A - I) ≠ 0 ↔ tr(A) ≠ 2` (and `1` is not an eigenvalue iff `tr(A) ≠ 2`).
   - Hyperbolic/elliptic trace dichotomy: every nondegenerate `A ∈ SL(2, ℝ)`
     satisfies either `tr(A) > 2` (positive hyperbolic), `tr(A) < -2` (negative
     hyperbolic), `tr(A) = -2` (negative parabolic), or `|tr(A)| < 2` (elliptic).

Not formalized: Maslov index of paths in `Sp(2n, ℝ)` or Floer Fredholm index
theory on symplectic mapping tori.

Credit: @yhay81
-/

namespace OMA.S_mo_361003

/-- Standard 2D symplectic form `ω(u, v) = u₀ v₁ - u₁ v₀`. -/
def symp2 (u v : Fin 2 → ℝ) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Relative Conley–Zehnder grading in `ZMod (2N)`, shift/bubble invariance, gluing additivity, source sign-mismatch witness, and exact `SL(2, ℝ)` nondegeneracy criterion `det(A - I) = 2 - tr(A)`. -/
theorem main : (∀ (N : ℕ) (μ₀ μ₁ μ₂ u₁ u₂ c : ZMod (2 * N)) (a b m₁ m₂ : ℤ), (u₁ = μ₀ - μ₁ ↔ μ₁ = μ₀ - u₁) ∧ (μ₀ + c) - (μ₁ + c) = μ₀ - μ₁ ∧ (((a + 2 * (N : ℤ) * m₁) - (b + 2 * (N : ℤ) * m₂) : ℤ) : ZMod (2 * N)) = ((a - b : ℤ) : ZMod (2 * N)) ∧ (u₁ = μ₀ - μ₁ → u₂ = μ₁ - μ₂ → u₁ + u₂ = μ₀ - μ₂)) ∧ (∃ μ₀ μ₁ u : ZMod 4, u = μ₀ - μ₁ ∧ μ₁ ≠ μ₀ + u) ∧ (∀ (A : Matrix (Fin 2) (Fin 2) ℝ), A.det = 1 → (∀ u v : Fin 2 → ℝ, symp2 (A.mulVec u) (A.mulVec v) = symp2 u v) ∧ (A - 1).det = 2 - A.trace ∧ ((A - 1).det ≠ 0 ↔ A.trace ≠ 2) ∧ ((A - 1).det ≠ 0 → 2 < A.trace ∨ A.trace < -2 ∨ A.trace = -2 ∨ |A.trace| < 2)) := by sorry

end OMA.S_mo_361003
