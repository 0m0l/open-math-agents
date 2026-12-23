import Mathlib

/-!
Source: https://mathoverflow.net/questions/306777

The false premise in the argument is that affine-line localization of presheaves of spaces
on smooth schemes over a base is left exact. For every nonempty base scheme, the zero
and one sections of the affine line give a counterexample.

We specify the counterexample in discrete presheaves on the actual smooth site. The pullback
of the two sections there is also their pullback in presheaves of spaces, since discrete
spaces are closed under limits. The zero section becomes invertible under affine-line
localization because it is a section of an inverted projection. The pullback of the zero
section along the one section fails even the test for equivalence given by discrete
affine-line-local presheaves. This test suffices to refute preservation of the pullback,
since every such discrete presheaf is also local as a presheaf of spaces. No Nisnevich
localization is involved in the false premise.
-/

namespace OMA.S_mo_306777

open AlgebraicGeometry CategoryTheory Limits

universe u

noncomputable section

def smoothProperty (S : Scheme.{u}) : ObjectProperty (Over S) :=
  fun X => Smooth X.hom

abbrev SmoothOver (S : Scheme.{u}) := (smoothProperty S).FullSubcategory

abbrev Presheaf (S : Scheme.{u}) := (SmoothOver S)ᵒᵖ ⥤ Type u

/-- Yoneda over the base, restricted to the smooth site. -/
def restrictedYoneda (S : Scheme.{u}) : Over S ⥤ Presheaf S :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj
    (smoothProperty S).ι.op

def base (S : Scheme.{u}) : Over S := Over.mk (𝟙 S)

/-- The relative affine line over an object of the slice. -/
def affineLine {S : Scheme.{u}} (X : Over S) : Over S :=
  Over.mk ((AffineSpace PUnit.{u + 1} X.left ↘ X.left) ≫ X.hom)

def projection {S : Scheme.{u}} (X : Over S) : affineLine X ⟶ X :=
  Over.homMk (AffineSpace PUnit.{u + 1} X.left ↘ X.left) rfl

def sectionAt {S : Scheme.{u}} (X : Over S) (n : ℕ) : X ⟶ affineLine X :=
  Over.homMk (AffineSpace.homOfVector (𝟙 X.left) (fun _ => n)) (by
    simp [affineLine])

/-- A discrete presheaf is local when it is right orthogonal to all affine-line projections
over smooth objects. The restricted representables of these objects and their affine lines
are the representables on the smooth site. -/
def affineLineLocal (S : Scheme.{u}) : ObjectProperty (Presheaf S) :=
  fun F => ∀ X : SmoothOver S,
    let X' := (smoothProperty S).ι.obj X
    Function.Bijective (fun g : (restrictedYoneda S).obj X' ⟶ F =>
      (restrictedYoneda S).map (projection X') ≫ g)

def endpoint (S : Scheme.{u}) (n : ℕ) :
    (restrictedYoneda S).obj (base S) ⟶ (restrictedYoneda S).obj (affineLine (base S)) :=
  (restrictedYoneda S).map (sectionAt (base S) n)

theorem main : ∀ (S : Scheme.{u}), Nonempty S →
    (affineLineLocal S).isLocal (endpoint S 0) ∧
      ¬ (affineLineLocal S).isLocal (pullback.snd (endpoint S 0) (endpoint S 1)) := by sorry

end

end OMA.S_mo_306777
