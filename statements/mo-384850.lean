import Mathlib

/-!
# Covering abelian varieties over finite fields with the product of curves

Source: https://mathoverflow.net/questions/384850
Credit: @chenyangsu

Given an n-dimensional abelian variety X over a finite field k, is it possible
to find smooth projective curves C_1, ..., C_n over k such that there exists a
finite regular map C_1 ×_k ... ×_k C_n → X?

An abelian variety over k is formalized as a proper, geometrically integral
group scheme over Spec k (following `Mathlib.AlgebraicGeometry.Group.Abelian`),
with dimension given by `topologicalKrullDim X.left`. Smoothness over k and
commutativity of the group law follow automatically in Mathlib.

A smooth projective curve over k is formalized as a smooth, projective,
geometrically integral scheme over Spec k of Krull dimension 1. Requiring
geometric integrality matches the standard arithmetic-geometry convention for
curves over a finite field and prevents passing to a finite field extension.
Projectivity over k is defined as admitting a closed immersion over Spec k
into finite-dimensional projective space `Proj k[x_0, ..., x_N]`.

The n-fold fiber product over Spec k is defined recursively using the Cartesian
monoidal structure on `Over (Spec (CommRingCat.of k))` (with the empty product
for n = 0 given by the terminal object `Spec k`). A finite k-morphism from this
n-dimensional geometrically integral product to the n-dimensional abelian
variety X is automatically surjective, matching the covering formulation in the
question title and edit.
-/

namespace OMA.S_mo_384850

open AlgebraicGeometry CategoryTheory MonoidalCategory

noncomputable section

/-- The standard grading on the polynomial ring in `N + 1` variables over `k`. -/
abbrev projectiveGrading (k : Type) [Field k] (N : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k

/-- Projective `N`-space over a field `k`. -/
def projectiveSpace (k : Type) [Field k] (N : ℕ) : Scheme :=
  letI : GradedAlgebra (projectiveGrading k N) := MvPolynomial.gradedAlgebra
  Proj (projectiveGrading k N)

/-- Inclusion of scalars into degree-zero homogeneous polynomials. -/
def constantPolynomial (k : Type) [Field k] (N : ℕ) :
    k →+* projectiveGrading k N 0 where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin (N + 1)) c⟩
  map_one' := Subtype.ext MvPolynomial.C_1
  map_mul' _ _ := Subtype.ext (map_mul MvPolynomial.C _ _)
  map_zero' := Subtype.ext MvPolynomial.C_0
  map_add' _ _ := Subtype.ext (map_add MvPolynomial.C _ _)

/-- The structure morphism from projective `N`-space to `Spec k`. -/
def projectiveSpaceMap (k : Type) [Field k] (N : ℕ) :
    projectiveSpace k N ⟶ Spec (CommRingCat.of k) :=
  letI : GradedAlgebra (projectiveGrading k N) := MvPolynomial.gradedAlgebra
  Proj.toSpecZero (projectiveGrading k N) ≫
    Spec.map (CommRingCat.ofHom (constantPolynomial k N))

/-- A scheme over `Spec k` is projective if it admits a closed immersion into
some finite-dimensional projective space over `k`. -/
def ProjectiveOver {k : Type} [Field k] (Y : Over (Spec (CommRingCat.of k))) : Prop :=
  ∃ (N : ℕ) (j : Y.left ⟶ projectiveSpace k N),
    IsClosedImmersion j ∧ j ≫ projectiveSpaceMap k N = Y.hom

/-- A smooth projective curve over `k` is a smooth, projective, geometrically
integral `k`-scheme of Krull dimension 1. -/
def IsSmoothProjectiveCurve {k : Type} [Field k]
    (C : Over (Spec (CommRingCat.of k))) : Prop :=
  Smooth C.hom ∧ ProjectiveOver C ∧ GeometricallyIntegral C.hom ∧
    topologicalKrullDim C.left = (1 : WithBot ℕ∞)

/-- The `n`-fold fiber product of a family of `S`-schemes, formed via the
Cartesian monoidal structure on `Over S`. -/
def prodOver {S : Scheme} : {n : ℕ} → (Fin n → Over S) → Over S
  | 0, _ => 𝟙_ (Over S)
  | _ + 1, C => C 0 ⊗ prodOver (fun i => C i.succ)

/-- Every `n`-dimensional abelian variety over a finite field admits a finite
surjective morphism from a product of `n` smooth projective curves over the
same finite field. -/
theorem main :
    ∀ (k : Type) [Field k] [Finite k] (n : ℕ)
      (X : Over (Spec (CommRingCat.of k)))
      [IsProper X.hom] [GeometricallyIntegral X.hom] [GrpObj X],
      topologicalKrullDim X.left = (n : WithBot ℕ∞) →
      ∃ (C : Fin n → Over (Spec (CommRingCat.of k))),
        (∀ i, IsSmoothProjectiveCurve (C i)) ∧
        ∃ f : prodOver C ⟶ X, IsFinite f.left ∧ AlgebraicGeometry.Surjective f.left := by
  sorry

end

end OMA.S_mo_384850
