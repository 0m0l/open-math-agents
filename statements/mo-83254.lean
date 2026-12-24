import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.FreeProduct.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Linear factorization of generalized matrix polynomials in an extension

Source: https://mathoverflow.net/questions/83254/algebra-decomposition-of-a-matrix-polynomial
See also the author's comment specifying the two-sided form of a linear factor:
https://mathoverflow.net/posts/83254/comments

We answer the existence question for every positive matrix size. The variable
belongs to the standard algebra free product with the scalar polynomial algebra,
so coefficients can occur on both sides of it. We read the coefficient commutation
condition as referring to the center of the extension algebra. The extension
constructed here in fact factors every element of its own generalized polynomial
algebra, including the canonical image of every original nonconstant polynomial.
-/

namespace MO83254
open LinearAlgebra

/-- The two algebras comprising the free product over the scalar field. -/
abbrev Factors (E : Type) : Bool → Type
  | false => E
  | true => Polynomial ℂ

noncomputable instance {E : Type} [Ring E] (i : Bool) : Ring (Factors E i) := by
  cases i <;> unfold Factors <;> infer_instance

noncomputable instance {E : Type} [Ring E] [Algebra ℂ E] (i : Bool) : Algebra ℂ (Factors E i) := by
  cases i <;> unfold Factors <;> infer_instance

/-- The free product of the coefficient algebra and the scalar polynomial algebra over ℂ. -/
abbrev GP (E : Type) [Ring E] [Algebra ℂ E] :=
  FreeProduct ℂ (Factors E)

/-- The copy of the coefficient algebra inside its generalized polynomial algebra. -/
noncomputable def coeff (E : Type) [Ring E] [Algebra ℂ E] :
    E →ₐ[ℂ] GP E :=
  FreeProduct.ι ℂ (Factors E) false

/-- The copy of the scalar polynomial algebra. -/
noncomputable def scalarPoly (E : Type) [Ring E] [Algebra ℂ E] :
    Polynomial ℂ →ₐ[ℂ] GP E :=
  FreeProduct.ι ℂ (Factors E) true

/-- The distinguished indeterminate used to form words with coefficients. -/
noncomputable def x (E : Type) [Ring E] [Algebra ℂ E] : GP E :=
  scalarPoly E Polynomial.X

variable {E : Type} {B : Type*} [Ring E] [Algebra ℂ E] [Semiring B] [Algebra ℂ B]

noncomputable def factorMaps (f : E →ₐ[ℂ] B) (t : B) :
    {i : Bool} → Factors E i →ₐ[ℂ] B
  | false => f
  | true => Polynomial.aeval t

/-- Substitution of an element of an arbitrary target algebra for the indeterminate. -/
noncomputable def gpLift (f : E →ₐ[ℂ] B) (t : B) : GP E →ₐ[ℂ] B :=
  FreeProduct.lift ℂ (Factors E) (factorMaps f t)

/-- Coefficient extension, preserving the distinguished indeterminate. -/
noncomputable def gpMap {E' : Type} [Ring E'] [Algebra ℂ E'] (f : E →ₐ[ℂ] E') :
    GP E →ₐ[ℂ] GP E' :=
  gpLift ((coeff E').comp f) (x E')

/-- For a fixed coefficient algebra, evaluate the variable at any one of its elements. -/
noncomputable def eval (t : E) : GP E →ₐ[ℂ] E :=
  gpLift (AlgHom.id ℂ E) t

/-- The matrix algebra in the original problem, with positive matrix size. -/
abbrev Mat (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

/-- The extension acts on sequences of original generalized polynomials. -/
abbrev CoeffEnd (n : ℕ) := Module.End ℂ (ℕ → GP (Mat n))

end MO83254

namespace OMA.S_mo_83254

open MO83254

theorem main :
    ∀ n : ℕ, ∃ ι : Mat n →ₐ[ℂ] CoeffEnd n,
      Function.Injective ι ∧
      Function.Injective (gpMap (E := Mat n) (E' := CoeffEnd n) ι) ∧
      (∀ a : CoeffEnd n,
        Commute (coeff (CoeffEnd n) a) (x (CoeffEnd n)) ↔ a ∈ Subring.center (CoeffEnd n)) ∧
      ∀ f : GP (CoeffEnd n), ∃ fs : List (GP (CoeffEnd n)),
        fs.prod = f ∧ ∀ g ∈ fs, ∃ a b c : CoeffEnd n,
          b ≠ 0 ∧ c ≠ 0 ∧
          g = coeff (CoeffEnd n) a + coeff (CoeffEnd n) b * x (CoeffEnd n) * coeff (CoeffEnd n) c ∧
          ∀ d : CoeffEnd n, g ≠ coeff (CoeffEnd n) d := by
  sorry

end OMA.S_mo_83254
