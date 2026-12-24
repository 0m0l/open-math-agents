import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# A determinant test for the whole Fitting subscheme

Source: https://mathoverflow.net/questions/437123

A sheaf passes the test at index `n` if, on every affine open, every
endomorphism of a finite free cover of rank at least `n` has zero determinant
whenever its composite to the sheaf factors through a free module of rank `n`.
The test uses ordinary determinants over the full section ring, including its nilpotents.
-/

namespace OMA.S_mo_437123

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

section Algebra

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

/-- The standard ideal of minors, using all tuples of relations of a free cover.
Multilinearity gives the same generators if the relations are selected from a
generating family for the kernel. This description also allows empty minors. -/
def minorIdeal {k n : ℕ} (q : (Fin (k + n) → R) →ₗ[R] M) : Ideal R :=
  Ideal.span {z | ∃ (r : Fin k ↪ Fin (k + n)) (v : Fin k → Fin (k + n) → R),
    (∀ j, q (v j) = 0) ∧ z = Matrix.det (fun i j => v j (r i))}

/-- The full determinant test only refers to lifts of maps with images contained
in an `n`-generated submodule, for every finite free cover of rank at least `n`. -/
def DeterminantTest (R : Type u) (M : Type u) [CommRing R] [AddCommGroup M]
    [Module R M] (n : ℕ) : Prop :=
  ∀ (k : ℕ) (q : (Fin (k + n) → R) →ₗ[R] M), Function.Surjective q →
    ∀ (B : Matrix (Fin (k + n)) (Fin (k + n)) R) (y : Fin n → M),
      (∀ j, q (fun i => B i j) ∈ Submodule.span R (Set.range y)) → B.det = 0

end Algebra

section Geometry

variable {S : Scheme.{u}}

/-- The local meaning of the Fitting ideal sheaf supplied by the problem,
including its compatibility with pullback (Stacks Project, Lemma 31.9.1).
On each affine open of each test scheme, the pulled back ideal is computed
by the standard minors of any free cover of the pulled back module of sections. Covers can be padded
with redundant generators to have at least `n` generators. -/
def IsFittingData (F : S.Modules) (n : ℕ) (I : S.IdealSheafData) : Prop :=
  ∀ (T : Scheme.{u}) (f : T ⟶ S) (U : T.affineOpens),
    let M := Γ((Scheme.Modules.pullback f).obj F, U.1)
    (∃ (k : ℕ) (q : (Fin (k + n) → Γ(T, U.1)) →ₗ[Γ(T, U.1)] M),
      Function.Surjective q) ∧
    ∀ (k : ℕ) (q : (Fin (k + n) → Γ(T, U.1)) →ₗ[Γ(T, U.1)] M),
      Function.Surjective q → (I.comap f).ideal U = minorIdeal q

/-- A condition on a module sheaf itself, checked on all affine opens. -/
def HasDeterminantTest {T : Scheme.{u}} (M : T.Modules) (n : ℕ) : Prop :=
  ∀ U : T.affineOpens, DeterminantTest Γ(T, U.1) Γ(M, U.1) n

/-- Over any test scheme, the determinant test holds exactly when the
structure morphism factors uniquely through the whole Fitting subscheme. -/
theorem main :
    ∀ {S : Scheme.{u}} (F : S.Modules) (n : ℕ) (I : S.IdealSheafData),
      IsFittingData F n I → ∀ (T : Scheme.{u}) (f : T ⟶ S),
      HasDeterminantTest ((Scheme.Modules.pullback f).obj F) n ↔
        ∃! g : T ⟶ I.subscheme, g ≫ I.subschemeι = f := by sorry

end Geometry

end OMA.S_mo_437123
