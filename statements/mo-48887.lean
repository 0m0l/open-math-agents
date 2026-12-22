import Mathlib

namespace OMA.S_mo_48887

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- A geometric point of a scheme in the algebraic-geometric sense. -/
structure AlgebraicGeometricPoint (S : Scheme.{u}) where
  K : Type u
  field : Field K
  algClosed : @IsAlgClosed K field
  hom : Spec (@CommRingCat.of K field.toCommRing) ⟶ S

/-- The image of the unique point of the spectrum of the field. -/
noncomputable def AlgebraicGeometricPoint.image {S : Scheme.{u}}
    (p : AlgebraicGeometricPoint S) : S :=
  letI := p.field
  p.hom (IsLocalRing.closedPoint p.K)

/-- Set-valued sheaves on the small Zariski site of the scheme. -/
abbrev ZariskiSheaves (S : Scheme.{u}) :=
  TopCat.Sheaf (Type u) S.carrier

/-- The stalk on set-valued sheaves at a point of the underlying space. -/
noncomputable def zariskiStalk {S : Scheme.{u}} (x : S) :
    ZariskiSheaves S ⥤ Type u :=
  TopCat.Sheaf.forget (Type u) S.carrier ⋙ TopCat.Presheaf.stalkFunctor (Type u) x

/--
Source: https://mathoverflow.net/questions/48887, asked by Harry Gindi.
Credit: @evnsnclr

An inverse-image functor of a geometric point of the small Zariski topos
of a scheme is, up to natural isomorphism, the stalk functor at the image of
an algebraically closed field point. The image point is uniquely determined.

The question describes a geometric morphism from Set. Its inverse-image
functor goes from the topos to sets, preserves finite limits, and has a right
adjoint. The question's map from an algebraically closed field means a
scheme morphism from its spectrum. Gindi's comment specifies the site over
the scheme, here the site of its open subsets. BCnrd's comment gives the
stalk description, including uniqueness of the underlying point, and
identifies the stalk with pullback along the field point after identifying
the source spectrum's Zariski topos with Set. Schemes, field carriers, and
the values of the sheaves are taken in a common universe.

Not stated here: the separate comparison for the étale topos, since the
title asks about the Zariski topos.

As finite checks, enumerated the frame maps from the opens to the two-element
frame for the spectrum of a field, a product of two fields, and a discrete
valuation ring. The maps matched the open-membership functions of the one,
two, and two underlying points, respectively.
-/
theorem main : ∀ (S : Scheme.{u}) (F : ZariskiSheaves S ⥤ Type u),
    (F.IsLeftAdjoint ∧ PreservesFiniteLimits F) ↔
      ∃! x : S, ∃ p : AlgebraicGeometricPoint S,
        p.image = x ∧ Nonempty (F ≅ zariskiStalk x) := by
  sorry

end OMA.S_mo_48887
