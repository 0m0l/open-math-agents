import Mathlib

/-!
# Comparing locally ringed spaces and presheaves on affine schemes

Source: https://mathoverflow.net/questions/153474

Q1 asks whether a locally ringed space that is not isomorphic to any scheme can have the
same affine functor of points as a scheme. The answer is yes. Our example uses the constant
sheaf of the field with two elements on an uncountable cocountable space. Its affine points
agree with those of the disjoint union of field spectra indexed by the underlying set.

Q2 asks whether every set-valued presheaf on affine schemes arises this way from a locally
ringed space. The answer is no. In the comments on the question, user76758 points out the
Zariski sheaf obstruction. The everywhere-empty presheaf already fails at the empty affine
scheme. There is no posted answer on the question page.

The definition `affinePoints` restricts Yoneda for locally ringed spaces to the opposite of
the category of affine schemes. The first conjunct of `main` answers Q1 by excluding every
locally ringed space isomorphism to a scheme and asserting an isomorphism of presheaves with
the points of a scheme. The second conjunct answers Q2 by negating essential surjectivity.
-/

namespace OMA.S_mo_153474

open AlgebraicGeometry CategoryTheory

universe u

/-- The functor of points of a locally ringed space on affine schemes. -/
noncomputable def affinePoints : LocallyRingedSpace.{u} ⥤ (AffineScheme.{u}ᵒᵖ ⥤ Type u) :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj
    ((AffineScheme.forgetToScheme ⋙ Scheme.forgetToLocallyRingedSpace).op)

theorem main :
    (∃ (X : LocallyRingedSpace.{u}) (Y : Scheme.{u}),
      (∀ Z : Scheme.{u}, ¬ Nonempty (X ≅ Scheme.forgetToLocallyRingedSpace.obj Z)) ∧
      Nonempty (affinePoints.obj X ≅
        affinePoints.obj (Scheme.forgetToLocallyRingedSpace.obj Y))) ∧
    ¬ affinePoints.{u}.EssSurj := by
  sorry

end OMA.S_mo_153474
