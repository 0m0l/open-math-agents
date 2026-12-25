import Mathlib

/-!
# Triple Product `GL₂ × GL₂ × GL₂ → GL₈`: Trace, Determinant, and Local Euler Factor

Source: https://mathoverflow.net/questions/165975 (question body asking whether
`L(s, f × g × h)` comes from an automorphic form on `GL_8`, and comments citing
Cogdell-Piatetski-Shapiro converse theorem bounds).

This statement formalizes three exact algebraic identities for the `8`-dimensional
triple tensor product representation `A ⊗ B ⊗ C` of `2 × 2` matrices:
1. **Triple Kronecker product trace & Euler factor linear coefficient:**
   for any commutative ring `R` and `A, B, C : Matrix (Fin 2) (Fin 2) R`,
   `(Matrix.kroneckerMap (· * ·) (Matrix.kroneckerMap (· * ·) A B) C).trace = A.trace * B.trace * C.trace`,
   and for eigenvalues `α, β, γ : Fin 2 → R`,
   `∑ i, ∑ j, ∑ k, α i * β j * γ k = (∑ i, α i) * (∑ j, β j) * (∑ k, γ k)`.
2. **Triple Kronecker determinant (`det (A ⊗ B ⊗ C) = det(A)^4 * det(B)^4 * det(C)^4`):**
   for every commutative ring `R` and `A, B, C : Matrix (Fin 2) (Fin 2) R`,
   `(Matrix.kroneckerMap (· * ·) (Matrix.kroneckerMap (· * ·) A B) C).det = A.det ^ 4 * B.det ^ 4 * C.det ^ 4`.
3. **Dimension and converse-theorem twist threshold:**
   `Fintype.card ((Fin 2 × Fin 2) × Fin 2) = 8` and `8 - 2 = 6` (matching
   Cogdell-Piatetski-Shapiro's `n - 2` sufficiency threshold in comment 3).

What is not formalized: automorphy of `f × g × h` on `GL_8` or the
Cogdell-Piatetski-Shapiro converse theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_165975

theorem main : (∀ (R : Type) [CommRing R] (A B C : Matrix (Fin 2) (Fin 2) R) (α β γ : Fin 2 → R), (Matrix.kroneckerMap (· * ·) (Matrix.kroneckerMap (· * ·) A B) C).trace = A.trace * B.trace * C.trace ∧ (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, α i * β j * γ k) = (∑ i, α i) * (∑ j, β j) * (∑ k, γ k)) ∧ (∀ (R : Type) [CommRing R] (A B C : Matrix (Fin 2) (Fin 2) R), (Matrix.kroneckerMap (· * ·) (Matrix.kroneckerMap (· * ·) A B) C).det = A.det ^ 4 * B.det ^ 4 * C.det ^ 4) ∧ (Fintype.card ((Fin 2 × Fin 2) × Fin 2) = 8 ∧ (8 : ℕ) - 2 = 6) := by sorry

end OMA.S_mo_165975
