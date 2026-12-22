import Mathlib

/-!
# Surface with $\Omega_X$ globally generated and singular Albanese image

Source: https://mathoverflow.net/questions/431327
Credit: @qadmium
Conventions: The Albanese property is unpointed. Global generation is unramifiedness of a
(Polizzi and Roulleau, arXiv:2212.02412, Example 1.8). The Gauss map records translated
tangent planes via dual numbers. Its Plücker bundle pulls back to the canonical bundle,
so general type is equivalent here to having a nonempty finite Gauss fiber.
-/

namespace OMA.S_mo_431327

open CategoryTheory AlgebraicGeometry

noncomputable section

abbrev Base := Spec (CommRingCat.of ℂ)
abbrev Space := Over Base
abbrev Point : Space := Over.mk (𝟙 Base)

def IsAbelianVariety (A : CommGrp Space) : Prop :=
  IsIntegral A.X.left ∧ Smooth A.X.hom ∧ IsProper A.X.hom

def IsAlbanese {X : Space} (A : CommGrp Space) (a : X ⟶ A.X) : Prop :=
  IsAbelianVariety A ∧
    ∀ B : CommGrp Space, IsAbelianVariety B →
      ∀ f : X ⟶ B.X, ∃! u : A.X ⟶ B.X, a ≫ u = f

def DualPoint : Space :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))))

def origin : Base ⟶ DualPoint.left :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)

def projection : DualPoint ⟶ Point :=
  Over.homMk DualPoint.hom (by exact Category.comp_id _)

def gauss {X : Space} (A : CommGrp Space) (a : X ⟶ A.X)
    (x : Point ⟶ X) : Set (DualPoint ⟶ A.X) :=
  {w | ∃ v : DualPoint ⟶ X, origin ≫ v.left = x.left ∧
    w = CartesianMonoidalCategory.lift (v ≫ a)
      (projection ≫ x ≫ a ≫ GrpObj.inv) ≫ MonObj.mul}

def GeneralTypeForImmersion {X : Space} (A : CommGrp Space) (a : X ⟶ A.X) : Prop :=
  ∃ x : Point ⟶ X, {y : Point ⟶ X | gauss A a y = gauss A a x}.Finite

theorem main :
    ∃ (X : Space) (A : CommGrp Space) (a : X ⟶ A.X),
      IsIntegral X.left ∧ Smooth X.hom ∧ IsProper X.hom ∧
      topologicalKrullDim X.left = 2 ∧
      IsAlbanese A a ∧ FormallyUnramified a.left ∧
      GeneralTypeForImmersion A a ∧ ¬ Smooth (a.left.imageι ≫ A.X.hom) := by
  sorry

end

end OMA.S_mo_431327
