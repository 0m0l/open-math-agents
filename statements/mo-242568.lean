import Mathlib

/-!
# Schemification of locally ringed spaces
Source: https://mathoverflow.net/questions/242568
Credit: @asieke
-/

namespace OMA.S_mo_242568

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
universe u v w

abbrev U := Scheme.forgetToLocallyRingedSpace.{u}

def Universal {X : LocallyRingedSpace.{u}} {Y : Scheme.{u}} (η : X ⟶ U.obj Y) : Prop :=
  ∀ (T : Scheme.{u}) (f : X ⟶ U.obj T), ∃! g : Y ⟶ T, η ≫ U.map g = f

def Schemifiable (X : LocallyRingedSpace.{u}) : Prop :=
  ∃ (Y : Scheme.{u}) (η : X ⟶ U.obj Y), Universal η

/-- The canonical diagram of all the scheme targets of X, in locally ringed spaces. -/
abbrev tests (X : LocallyRingedSpace.{u}) := StructuredArrow.proj X U ⋙ U

/-- There is a point having no proper open neighbourhood. -/
def LocalSpace (X : LocallyRingedSpace.{u}) : Prop :=
  ∃ x : X, ∀ y : X, y ⤳ x

/-- The spectrum of global sections, as a scheme. -/
noncomputable abbrev A := LocallyRingedSpace.Γ.rightOp ⋙ Scheme.Spec.{u}

noncomputable abbrev unit (X : LocallyRingedSpace.{u}) : X ⟶ U.obj (A.obj X) :=
  X.toΓSpec

/-- The canonical limit criterion applies to arbitrary X. The second part gives
an explicit construction on local spaces. More generally, for any presentation
as a colimit of local spaces, the test becomes existence of an ordinary scheme
colimit, and any such colimit gives the schemification by the displayed map. -/
theorem main :
    (∀ X : LocallyRingedSpace.{u}, Schemifiable X ↔
      ∃ c : Cone (tests X), Nonempty (IsLimit c) ∧
        ∃ S : Scheme.{u}, Nonempty (c.pt ≅ U.obj S)) ∧
    (∀ X : LocallyRingedSpace.{u}, LocalSpace X → Universal (unit X)) ∧
    (∀ {J : Type w} [Category.{v} J] (D : J ⥤ LocallyRingedSpace.{u})
      (c : Cocone D), IsColimit c → (∀ j, LocalSpace (D.obj j)) →
      (Schemifiable c.pt ↔ HasColimit (D ⋙ A)) ∧
      ∀ d : Cocone (D ⋙ A), IsColimit d →
        ∃ η : c.pt ⟶ U.obj d.pt, Universal η ∧
          ∀ j, c.ι.app j ≫ η = unit (D.obj j) ≫ U.map (d.ι.app j)) := by
  sorry

end OMA.S_mo_242568
