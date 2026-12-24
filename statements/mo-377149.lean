import Mathlib

/-!
# Étale-local infinitesimal lifting

Source: https://mathoverflow.net/questions/377149 (prochet, 2020-11-22; CC BY-SA).
Credit: @Toolbloxindex

For every morphism of quasi-compact quasi-separated schemes, global lifting
against all affine square-zero thickenings is equivalent to lifting against
those thickenings after an affine étale cover of the base of each lifting
diagram. The question asks, "Do we get an equivalent notion?"

Conventions: Schemes and commutative rings live in the same arbitrary universe.
Quasi-compactness and quasi-separatedness are properties of the underlying
spaces, expressed by `CompactSpace` and `QuasiSeparatedSpace`. For an ideal
`I` of `R`, the thickening is Mathlib's `Spec` applied contravariantly to
the quotient map `R → R/I`, with `I^2 = 0` expressed as equality to the
bottom ideal. An `R`-point is a scheme morphism from
`Spec R`. An affine étale cover is a surjective étale morphism from
the spectrum of a commutative ring, using Mathlib's `Surjective` and `Etale`.
The original point over the quotient is restricted to that cover by the
scheme pullback of the quotient immersion.

Not stated here: The suggested variant for the fppf topology.
-/

namespace OMA.S_mo_377149

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

/-- The morphism of affine schemes induced by the quotient of a ring by an ideal. -/
noncomputable def quotientImmersion (R : CommRingCat.{u}) (I : Ideal R) :
    Spec (CommRingCat.of (R ⧸ I)) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))

/-- Every square-zero lifting diagram with affine base has a global lift. -/
def GlobalSquareZeroLifting {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (R : CommRingCat.{u}) (I : Ideal R), (I ^ 2 = ⊥ →
    ∀ (y : Spec R ⟶ Y) (x : Spec (CommRingCat.of (R ⧸ I)) ⟶ X),
      (x ≫ f = quotientImmersion R I ≫ y →
        ∃ z : Spec R ⟶ X, z ≫ f = y ∧ quotientImmersion R I ≫ z = x))

/-- Every square-zero lifting diagram with affine base has a lift after an affine étale cover. -/
def EtaleLocalSquareZeroLifting {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (R : CommRingCat.{u}) (I : Ideal R), (I ^ 2 = ⊥ →
    let i := quotientImmersion R I
    ∀ (y : Spec R ⟶ Y) (x : Spec (CommRingCat.of (R ⧸ I)) ⟶ X),
      (x ≫ f = i ≫ y →
        ∃ (R' : CommRingCat.{u}) (e : Spec R' ⟶ Spec R),
          Etale e ∧ Surjective e ∧
            ∃ z : Spec R' ⟶ X,
              z ≫ f = e ≫ y ∧ pullback.fst e i ≫ z = pullback.snd e i ≫ x))

theorem main : ∀ (X Y : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y] (f : X ⟶ Y),
    (GlobalSquareZeroLifting f ↔ EtaleLocalSquareZeroLifting f) := by
  sorry

end OMA.S_mo_377149
