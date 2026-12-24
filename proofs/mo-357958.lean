import OMAStatements.S_mo_357958
import Mathlib

namespace OMA_H_S
open CategoryTheory MonoidalCategory BraidedCategory Opposite Functor
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]

def toOp (F : C ⥤ D) (h : F.OplaxMonoidal) : F.op.LaxMonoidal where
  ε := (OplaxMonoidal.η F).op
  μ X Y := (OplaxMonoidal.δ F X.unop Y.unop).op
  μ_natural_left f X' := Quiver.Hom.unop_inj (OplaxMonoidal.δ_natural_left (F := F) f.unop X'.unop)
  μ_natural_right X' f := Quiver.Hom.unop_inj (OplaxMonoidal.δ_natural_right (F := F) X'.unop f.unop)
  associativity X Y Z := Quiver.Hom.unop_inj (by
    simp only [Functor.op_obj, Functor.op_map, unop_comp, Quiver.Hom.unop_op, unop_op, unop_tensorObj, unop_tensorUnit, unop_whiskerRight, unop_whiskerLeft, unop_hom_associator, unop_inv_associator, unop_hom_leftUnitor, unop_inv_leftUnitor, unop_hom_rightUnitor, unop_inv_rightUnitor, Iso.op_hom, Category.assoc]
    rw [← cancel_mono (α_ _ _ _).hom]
    simp [OplaxMonoidal.associativity, ← F.map_comp_assoc])
  left_unitality X := Quiver.Hom.unop_inj (by
    simp only [Functor.op_obj, Functor.op_map, unop_comp, Quiver.Hom.unop_op, unop_op, unop_tensorObj, unop_tensorUnit, unop_whiskerRight, unop_whiskerLeft, unop_hom_associator, unop_inv_associator, unop_hom_leftUnitor, unop_inv_leftUnitor, unop_hom_rightUnitor, unop_inv_rightUnitor, Iso.op_hom, Category.assoc]
    simpa using OplaxMonoidal.left_unitality F X.unop)
  right_unitality X := Quiver.Hom.unop_inj (by
    simp only [Functor.op_obj, Functor.op_map, unop_comp, Quiver.Hom.unop_op, unop_op, unop_tensorObj, unop_tensorUnit, unop_whiskerRight, unop_whiskerLeft, unop_hom_associator, unop_inv_associator, unop_hom_leftUnitor, unop_inv_leftUnitor, unop_hom_rightUnitor, unop_inv_rightUnitor, Iso.op_hom, Category.assoc]
    simpa using OplaxMonoidal.right_unitality F X.unop)

def ofOp (F : C ⥤ D) (h : F.op.LaxMonoidal) : F.OplaxMonoidal where
  η := (LaxMonoidal.ε F.op).unop
  δ X Y := (LaxMonoidal.μ F.op (op X) (op Y)).unop
  δ_natural_left f X' := Quiver.Hom.op_inj (LaxMonoidal.μ_natural_left (F := F.op) f.op (op X'))
  δ_natural_right X' f := Quiver.Hom.op_inj (LaxMonoidal.μ_natural_right (F := F.op) (op X') f.op)
  oplax_associativity X Y Z := by
    have h := congrArg Quiver.Hom.unop (LaxMonoidal.associativity F.op (op X) (op Y) (op Z))
    simp only [Functor.op_obj, Functor.op_map, unop_comp, Quiver.Hom.unop_op, unop_op, unop_tensorObj, unop_tensorUnit, unop_whiskerRight, unop_whiskerLeft, unop_hom_associator, unop_inv_associator, unop_hom_leftUnitor, unop_inv_leftUnitor, unop_hom_rightUnitor, unop_inv_rightUnitor, Iso.op_hom, Category.assoc] at h
    simp only [op_tensorObj] at h ⊢
    rw [← cancel_epi (F.map (α_ X Y Z).inv), reassoc_of% h]
    simp [← F.map_comp_assoc]
  oplax_left_unitality X := Quiver.Hom.op_inj (by
    simpa using LaxMonoidal.left_unitality F.op (op X))
  oplax_right_unitality X := Quiver.Hom.op_inj (by
    simpa using LaxMonoidal.right_unitality F.op (op X))

def toOpO (F : C ⥤ D) (h : F.LaxMonoidal) : F.op.OplaxMonoidal where
  η := (LaxMonoidal.ε F).op
  δ X Y := (LaxMonoidal.μ F X.unop Y.unop).op
  δ_natural_left f X' := Quiver.Hom.unop_inj (LaxMonoidal.μ_natural_left (F := F) f.unop X'.unop)
  δ_natural_right X' f := Quiver.Hom.unop_inj (LaxMonoidal.μ_natural_right (F := F) X'.unop f.unop)
  oplax_associativity X Y Z := Quiver.Hom.unop_inj (by
    simp only [Functor.op_obj, Functor.op_map, unop_comp, Quiver.Hom.unop_op, unop_op, unop_tensorObj, unop_tensorUnit, unop_whiskerRight, unop_whiskerLeft, unop_hom_associator, unop_inv_associator, unop_hom_leftUnitor, unop_inv_leftUnitor, unop_hom_rightUnitor, unop_inv_rightUnitor, Iso.op_hom, Category.assoc]
    rw [← cancel_epi (α_ _ _ _).hom]
    simp [← LaxMonoidal.associativity_assoc, ← F.map_comp])
  oplax_left_unitality X := Quiver.Hom.unop_inj (by
    simp only [Functor.op_obj, Functor.op_map, unop_comp, Quiver.Hom.unop_op, unop_op, unop_tensorObj, unop_tensorUnit, unop_whiskerRight, unop_whiskerLeft, unop_hom_associator, unop_inv_associator, unop_hom_leftUnitor, unop_inv_leftUnitor, unop_hom_rightUnitor, unop_inv_rightUnitor, Iso.op_hom, Category.assoc]
    exact LaxMonoidal.left_unitality F X.unop)
  oplax_right_unitality X := Quiver.Hom.unop_inj (by
    simp only [Functor.op_obj, Functor.op_map, unop_comp, Quiver.Hom.unop_op, unop_op, unop_tensorObj, unop_tensorUnit, unop_whiskerRight, unop_whiskerLeft, unop_hom_associator, unop_inv_associator, unop_hom_leftUnitor, unop_inv_leftUnitor, unop_hom_rightUnitor, unop_inv_rightUnitor, Iso.op_hom, Category.assoc]
    exact LaxMonoidal.right_unitality F X.unop)

def ofOpO (F : C ⥤ D) (h : F.op.OplaxMonoidal) : F.LaxMonoidal where
  ε := (OplaxMonoidal.η F.op).unop
  μ X Y := (OplaxMonoidal.δ F.op (op X) (op Y)).unop
  μ_natural_left f X' := Quiver.Hom.op_inj (OplaxMonoidal.δ_natural_left (F := F.op) f.op (op X'))
  μ_natural_right X' f := Quiver.Hom.op_inj (OplaxMonoidal.δ_natural_right (F := F.op) (op X') f.op)
  associativity X Y Z := by
    have h := congrArg Quiver.Hom.unop (OplaxMonoidal.associativity F.op (op X) (op Y) (op Z))
    simp only [Functor.op_obj, Functor.op_map, unop_comp, Quiver.Hom.unop_op, unop_op, unop_tensorObj, unop_tensorUnit, unop_whiskerRight, unop_whiskerLeft, unop_hom_associator, unop_inv_associator, unop_hom_leftUnitor, unop_inv_leftUnitor, unop_hom_rightUnitor, unop_inv_rightUnitor, Iso.op_hom, Category.assoc] at h
    simp only [op_tensorObj] at h ⊢
    rw [← cancel_epi (α_ _ _ _).inv, reassoc_of% h]
    simp [← F.map_comp]
  left_unitality X := Quiver.Hom.op_inj (by
    simpa using OplaxMonoidal.left_unitality F.op (op X))
  right_unitality X := Quiver.Hom.op_inj (by
    simpa using OplaxMonoidal.right_unitality F.op (op X))

def monOp (F : C ⥤ D) (m : F.Monoidal) : F.op.Monoidal :=
  { toOp F m.toOplaxMonoidal, toOpO F m.toLaxMonoidal with
    ε_η := Quiver.Hom.unop_inj (Functor.Monoidal.ε_η F)
    η_ε := Quiver.Hom.unop_inj (Functor.Monoidal.η_ε F)
    μ_δ := fun X Y => Quiver.Hom.unop_inj (Functor.Monoidal.μ_δ F X.unop Y.unop)
    δ_μ := fun X Y => Quiver.Hom.unop_inj (Functor.Monoidal.δ_μ F X.unop Y.unop) }

def monUnop (F : C ⥤ D) (m : F.op.Monoidal) : F.Monoidal :=
  { ofOp F m.toLaxMonoidal, ofOpO F m.toOplaxMonoidal with
    ε_η := Quiver.Hom.op_inj (Functor.Monoidal.ε_η F.op)
    η_ε := Quiver.Hom.op_inj (Functor.Monoidal.η_ε F.op)
    μ_δ := fun X Y => Quiver.Hom.op_inj (Functor.Monoidal.μ_δ F.op (op X) (op Y))
    δ_μ := fun X Y => Quiver.Hom.op_inj (Functor.Monoidal.δ_μ F.op (op X) (op Y)) }

end OMA_H_S

open CategoryTheory MonoidalCategory BraidedCategory Opposite Functor in
theorem OMA.solution : type_of% @OMA.S_mo_357958.main := by
  intro C _ _ D _ _ F
  refine ⟨⟨⟨OMA_H_S.toOp F, OMA_H_S.ofOp F, fun _ => rfl, fun _ => rfl⟩,
    fun h => ⟨rfl, fun _ _ => rfl⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro h
    refine ⟨⟨?_, ?_⟩, fun m₁ m₂ h1 h2 => Functor.Monoidal.toLaxMonoidal_injective F (h1.trans h2.symm)⟩
    · rintro ⟨m, rfl⟩
      exact ⟨inferInstanceAs (IsIso (LaxMonoidal.ε F)),
        fun X Y => inferInstanceAs (IsIso (LaxMonoidal.μ F X Y))⟩
    · rintro ⟨h1, h2⟩
      letI := h
      exact ⟨Functor.Monoidal.ofLaxMonoidal F, rfl⟩
  · intro h
    refine ⟨⟨?_, ?_⟩, fun m₁ m₂ h1 h2 => Functor.Monoidal.toOplaxMonoidal_injective F (h1.trans h2.symm)⟩
    · rintro ⟨m, rfl⟩
      exact ⟨inferInstanceAs (IsIso (OplaxMonoidal.η F)),
        fun X Y => inferInstanceAs (IsIso (OplaxMonoidal.δ F X Y))⟩
    · rintro ⟨h1, h2⟩
      letI := h
      exact ⟨Functor.Monoidal.ofOplaxMonoidal F, rfl⟩
  · exact ⟨⟨OMA_H_S.monOp F, OMA_H_S.monUnop F, fun _ => Functor.Monoidal.toLaxMonoidal_injective F rfl,
      fun _ => Functor.Monoidal.toLaxMonoidal_injective F.op rfl⟩, fun _ => rfl⟩
  · intro _ _ h
    constructor
    · intro H X Y
      exact Quiver.Hom.unop_inj (H Y X)
    · intro H X Y
      exact Quiver.Hom.op_inj (H Y X)
  · intro _ X Y
    exact Quiver.Hom.unop_inj (SymmetricCategory.symmetry _ _)
  · intro C₁ _ _ C₂ _ _
    exact ⟨prodOpEquiv C₁, ⟨Functor.CoreMonoidal.toMonoidal
      { εIso := Iso.refl _
        μIso := fun _ _ => Iso.refl _
        μIso_hom_natural_left := by intros; simp
        μIso_hom_natural_right := by intros; simp
        associativity := by
          intros
          apply Prod.hom_ext <;> apply Quiver.Hom.unop_inj <;> simp [prodOpEquiv]
        left_unitality := by
          intros
          apply Prod.hom_ext <;> apply Quiver.Hom.unop_inj <;> simp [prodOpEquiv]
        right_unitality := by
          intros
          apply Prod.hom_ext <;> apply Quiver.Hom.unop_inj <;> simp [prodOpEquiv] }⟩⟩
  · intro L R adj
    refine ⟨⟨adj.laxMonoidalEquivOplaxMonoidal, fun hR => ⟨rfl, fun _ _ => rfl⟩⟩, ?_, ?_, ?_⟩
    · constructor
      · rintro ⟨h⟩
        exact ⟨OMA_H_S.toOp L (adj.laxMonoidalEquivOplaxMonoidal (OMA_H_S.ofOpO R h))⟩
      · rintro ⟨h⟩
        exact ⟨OMA_H_S.toOpO R (adj.laxMonoidalEquivOplaxMonoidal.symm (OMA_H_S.ofOp L h))⟩
    · intro _ _
      exact ⟨adj.rightAdjointLaxMonoidal⟩
    · intro _ _
      exact ⟨adj.leftAdjointOplaxMonoidal⟩
