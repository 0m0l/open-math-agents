import Mathlib

/-!
# Infinite Dimensional Weil Restriction and Ind-scheme

Source: https://mathoverflow.net/questions/172414
Asked by david. Lean statement credit: @evnsnclr.
-/

namespace OMA.S_mo_172414

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

abbrev primeField (p : ℕ) : Type u := ULift.{u} (ZMod p)

noncomputable def fieldExtension (p : ℕ) (k : Type u) [Field k] [Algebra (ZMod p) k] :
    Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (primeField p)) :=
  Spec.map (CommRingCat.ofHom ((algebraMap (ZMod p) k).comp ULift.ringEquiv.toRingHom))

noncomputable def projectiveLine (k : Type u) [Field k] :
    Over (Spec (CommRingCat.of k)) := by
  let grading := MvPolynomial.homogeneousSubmodule (Fin 2) k
  letI : GradedAlgebra grading := MvPolynomial.gradedAlgebra
  exact Over.mk (Proj.toSpecZero grading ≫
    Spec.map (CommRingCat.ofHom ((GradedRing.projZeroRingHom' grading).comp MvPolynomial.C)))

abbrev affineOver (S : Scheme.{u}) : ObjectProperty (Over S) :=
  fun T => IsAffine T.left

noncomputable def affinePoints (S : Scheme.{u}) :
    Over S ⥤ (affineOver S).FullSubcategoryᵒᵖ ⥤ Type (u + 1) :=
  uliftYoneda.{u + 1} ⋙ (Functor.whiskeringLeft _ _ _).obj (affineOver S).ι.op

noncomputable def weilRestriction {S S' : Scheme.{u}} (f : S' ⟶ S) (X : Over S') :
    (affineOver S).FullSubcategoryᵒᵖ ⥤ Type (u + 1) :=
  ((affineOver S).ι ⋙ Over.pullback f).op ⋙ uliftYoneda.{u + 1}.obj X

def isIndScheme {S : Scheme.{u}} (F : (affineOver S).FullSubcategoryᵒᵖ ⥤ Type (u + 1)) : Prop :=
  ∃ (J : Type (u + 1)) (_category : Category.{u} J) (_ : IsFiltered J) (X : J ⥤ Over S),
    (∀ ⦃i j : J⦄ (f : i ⟶ j), IsClosedImmersion (X.map f).left) ∧
      Nonempty (colimit (X ⋙ affinePoints S) ≅ F)

/--
For every prime p and perfect field k over F_p, the Weil restriction of the
projective line over k to F_p is represented by an ind-scheme.

The opening sentence allows arbitrary perfect extensions of F_p, including finite
and transcendental extensions. The typeclass for the field extension supplies
the canonical F_p-algebra structure. The universe lift keeps both spectra in
the same category of schemes. The point sets are lifted to a universe that
contains the indexing category. In the central question, P¹ uses Proj of the
polynomial ring on two degree-one variables with its canonical map to Spec k.
On an affine F_p-scheme T, the Weil restriction assigns the set of k-morphisms
from the base change of T to k into P¹ over k. For ind-scheme in the central
question, we use the convention of a filtered colimit of schemes along closed
immersions in the category of presheaves on affine test schemes.

Not stated here: the broader projective-scheme discussion and the proposed
gluing and quotient constructions motivate the specific projective-line question.

Controls: enumerating nonzero coordinate pairs modulo scalar multiplication
gave 3 points over F₂ for the identity extension and 5 F₂-points of the
restriction from F₄. The product of two copies over the splitting field F₄
gave 25 F₄-points, as predicted by the finite-extension answer.
-/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [Algebra (ZMod p) k]
      [PerfectRing k p],
      isIndScheme (weilRestriction (fieldExtension p k) (projectiveLine k)) := by
  sorry

end OMA.S_mo_172414
