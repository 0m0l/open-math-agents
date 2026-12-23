import OMAStatements.S_mo_415675
import Mathlib

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_415675.main := by
  intro C₀ C _ _ D _ E _ Q F _ _
  have hc : ∀ X : C₀ ⥤ D, (OMA.S_mo_415675.comparison Q F).app X =
      ((Q.lanAdjunction E).homEquiv _ _).symm
        (whiskerRight (Q.leftKanExtensionUnit X) F ≫ (Functor.associator _ _ _).hom) := by
    intro X
    rw [Adjunction.homEquiv_counit]
    simp [OMA.S_mo_415675.comparison, mateEquiv, OMA.S_mo_415675.rightSquare]
    rfl
  have part1 : IsIso (OMA.S_mo_415675.comparison Q F) ↔ ∀ X : C₀ ⥤ D,
      (Q.leftKanExtension X ⋙ F).IsLeftKanExtension
        (whiskerRight (Q.leftKanExtensionUnit X) F ≫ (Functor.associator _ _ _).hom) := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine forall_congr' fun X => ?_
    rw [hc]
    exact isIso_lanAdjunction_homEquiv_symm_iff _ _
  refine ⟨part1, fun h1 h2 => part1.2 fun X => ?_⟩
  haveI := h1 X
  haveI := fun c => h2 X c
  exact PreservesLeftKanExtension.preserves (G := F) (F := X) (L := Q) _ _
