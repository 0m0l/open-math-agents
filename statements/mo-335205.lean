import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Exact.Basic

/-!
# Square presentation matrix with nonzero determinant gives a short exact sequence

Source: https://mathoverflow.net/questions/335205 (question body).

The question considers a square presentation matrix `A` with `det A ≠ 0` over an integral domain
`R` (specifically `ℤ[t, t⁻¹]`) giving a short exact sequence `0 → R^n →[A] R^n → M → 0`.
Here `R` is a commutative integral domain (`CommRing R`, `IsDomain R`), `A : Matrix (Fin n) (Fin n) R`
satisfies `A.det ≠ 0`, and we show that `Matrix.mulVecLin A` is injective and forms a short exact
sequence with the quotient map `Submodule.mkQ (LinearMap.range (Matrix.mulVecLin A))`.

Credit: @yhay81

Not stated: the main question asking for an algorithm to find a square presentation matrix of
minimal dimension for a module over `ℤ[t, t⁻¹]`.
-/

namespace OMA.S_mo_335205

/-- Over a commutative integral domain `R`, multiplication by a square matrix `A` with nonzero
determinant is injective and yields a short exact sequence with its cokernel. -/
theorem main :
    ∀ {R : Type} [CommRing R] [IsDomain R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R),
      A.det ≠ 0 →
      let f := Matrix.mulVecLin A
      let q := (LinearMap.range f).mkQ
      Function.Injective f ∧ Function.Exact f q ∧ Function.Surjective q := by
  sorry

end OMA.S_mo_335205
