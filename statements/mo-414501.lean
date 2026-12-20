import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Symmetric square homomorphism Sym² : GL(2, R) → GL(3, R) and its determinant

Source: https://mathoverflow.net/questions/414501 (question body: "a
symmetric square map Sym² : GL(2, ℂ) → GL(3, ℂ)").

For any commutative ring `R`, define `sym2Mat : Matrix (Fin 2) (Fin 2) R →
Matrix (Fin 3) (Fin 3) R` sending `A = !![a, b; c, d]` to the matrix of the
symmetric square action on `(x², x y, y²)`:
`!![a², 2ab, b²; ac, ad + bc, bd; c², 2cd, d²]`. We prove:
1. `sym2Mat 1 = 1` and `sym2Mat (A * B) = sym2Mat A * sym2Mat B`;
2. `(sym2Mat A).det = A.det ^ 3`;
3. `sym2Mat` lifts to a group homomorphism `φ : Matrix.GeneralLinearGroup (Fin 2) R →*
   Matrix.GeneralLinearGroup (Fin 3) R` with `(φ g : Matrix (Fin 3) (Fin 3) R) = sym2Mat g.1`.

Credit: @yhay81

Not stated: Gelbart-Jacquet functoriality, Maass forms, or Ramakrishnan's
converse theorem for self-dual `GL(3)` automorphic representations.
-/

namespace OMA.S_mo_414501

/-- The explicit `3 × 3` symmetric square matrix of a `2 × 2` matrix `A`. -/
def sym2Mat {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 3) (Fin 3) R :=
  !![A 0 0 ^ 2, 2 * A 0 0 * A 0 1, A 0 1 ^ 2;
     A 0 0 * A 1 0, A 0 0 * A 1 1 + A 0 1 * A 1 0, A 0 1 * A 1 1;
     A 1 0 ^ 2, 2 * A 1 0 * A 1 1, A 1 1 ^ 2]

/-- `sym2Mat` is multiplicative, satisfies `det (sym2Mat A) = (det A)^3`, and
lifts to a group homomorphism `GL(2, R) →* GL(3, R)`. -/
theorem main :
    ∀ (R : Type) [CommRing R],
      sym2Mat (1 : Matrix (Fin 2) (Fin 2) R) = 1 ∧
      (∀ A B : Matrix (Fin 2) (Fin 2) R, sym2Mat (A * B) = sym2Mat A * sym2Mat B) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) R, (sym2Mat A).det = A.det ^ 3) ∧
      ∃ φ : Matrix.GeneralLinearGroup (Fin 2) R →* Matrix.GeneralLinearGroup (Fin 3) R,
        ∀ g : Matrix.GeneralLinearGroup (Fin 2) R,
          (φ g : Matrix (Fin 3) (Fin 3) R) = sym2Mat (g : Matrix (Fin 2) (Fin 2) R) := by
  sorry

end OMA.S_mo_414501
