import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monad.Monadicity

namespace OMA.S_mo_259996

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]

structure GBundle (G : C) [GrpObj G] (B : C) where
  obj : Over B
  mod : ModObj G obj.left
  smul_hom : mod.smul ≫ obj.hom = snd G obj.left ≫ obj.hom

noncomputable def GBundle.pullback {G : C} [GrpObj G] {U B : C} (p : U ⟶ B)
    (E : GBundle G B) : GBundle G U where
  obj := (Over.pullback p).obj E.obj
  mod :=
    letI := E.mod
    { smul := Limits.pullback.lift ((G ◁ Limits.pullback.fst E.obj.hom p) ≫ γ[G, E.obj.left])
        (snd G _ ≫ Limits.pullback.snd E.obj.hom p) (by simp [E.smul_hom, Limits.pullback.condition])
      one_smul := by
        dsimp; apply Limits.pullback.hom_ext
        · simp only [Category.assoc, Limits.pullback.lift_fst]; rw [← whisker_exchange_assoc]
          have h1 := ModObj.one_smul (M := G) E.obj.left; dsimp at h1; rw [h1, leftUnitor_naturality]
        · simp [Category.assoc, Limits.pullback.lift_snd, CartesianMonoidalCategory.leftUnitor_hom]
      mul_smul := by
        dsimp; apply Limits.pullback.hom_ext
        · simp only [Category.assoc, Limits.pullback.lift_fst]; rw [← whisker_exchange_assoc]
          have h2 := ModObj.mul_smul (M := G) E.obj.left; dsimp at h2
          rw [h2, ← whiskerLeft_comp_assoc, Limits.pullback.lift_fst, whiskerLeft_comp_assoc,
            associator_naturality_right_assoc]
        · simp [Category.assoc, Limits.pullback.lift_snd] }
  smul_hom := Limits.pullback.lift_snd _ _ _

def GBundle.IsTrivial {G : C} [GrpObj G] {B : C} (E : GBundle G B) : Prop :=
  ∃ e : E.obj ≅ Over.mk (snd G B),
    (G ◁ e.hom.left) ≫ (α_ G G B).inv ≫ (μ[G] ▷ B) = E.mod.smul ≫ e.hom.left

noncomputable def GBundle.canonicalMap {G : C} [GrpObj G] {B : C} (E : GBundle G B) :
    G ⊗ E.obj.left ⟶ Limits.pullback E.obj.hom E.obj.hom :=
  Limits.pullback.lift E.mod.smul (snd G E.obj.left) E.smul_hom

theorem main : ∀ {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
    (G : C) [GrpObj G] {B : C} (E : GBundle G B),
    (∃ (U : C) (p : U ⟶ B), Nonempty (MonadicRightAdjoint (Over.pullback p)) ∧
      (E.pullback p).IsTrivial) ↔
    (∃ (U : C) (p : U ⟶ B), Nonempty (MonadicRightAdjoint (Over.pullback p)) ∧
      (∃ s : U ⟶ (E.pullback p).obj.left, s ≫ (E.pullback p).obj.hom = 𝟙 U) ∧
      IsIso E.canonicalMap) := by
  sorry

end OMA.S_mo_259996
