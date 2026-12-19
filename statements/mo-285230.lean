import Mathlib

/-!
# Finiteness of Brauer groups of flat proper arithmetic schemes

Source: https://mathoverflow.net/questions/285230

This is Artin's finiteness conjecture for flat proper arithmetic schemes
of dimension greater than one. The cohomological Brauer group is the
torsion subgroup of the second étale cohomology group with coefficients
in the sheaf of units.
-/
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_285230

open CategoryTheory AlgebraicGeometry

/-- Global units as an additive presheaf on schemes. -/
def unitsPresheaf : Scheme.{0}ᵒᵖ ⥤ AddCommGrpCat.{0} :=
  Scheme.Γ ⋙ forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙
    CommGrpCat.toAddCommGrp

/-- On the small étale site take the units of the ring of global sections.
The universe lift permits sheafification. -/
noncomputable def unitsSheaf (X : Scheme.{0}) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{1} :=
  (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{1}).obj
    (((Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ unitsPresheaf) ⋙
      AddCommGrpCat.uliftFunctor.{1, 0})

local instance (X : Scheme.{0}) :
    IsGrothendieckAbelian.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) := by
  have : EssentiallySmall.{1} X.Etale := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall X.smallEtaleTopology AddCommGrpCat.{1}

/-- The degree two étale cohomology with coefficients in the units. -/
noncomputable abbrev brauerCohomology (X : Scheme.{0}) : Type 1 :=
  (unitsSheaf X).H 2

theorem main :
    ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of ℤ)),
      IsProper f → Flat f → 1 < topologicalKrullDim X →
      Finite (AddCommGroup.torsion (brauerCohomology X)) := by
  sorry

end OMA.S_mo_285230
