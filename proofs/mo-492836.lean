import OMAStatements.S_mo_492836
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_492836.main := by
  intro C _ J
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    let adjR := (Over.forget X).sheafAdjunctionCocontinuous (Type _) (J.over X) J
    let adjL := (Over.forget X).sheafAdjunctionContinuous (Type _) (J.over X) J
    exact ⟨(Over.forget X).sheafPushforwardCocontinuous (Type _) (J.over X) J,
      ⟨adjR⟩, adjL.rightAdjoint_preservesLimits, adjR.leftAdjoint_preservesColimits⟩
  · intro F G f
    constructor
    · intro hf X; have := hf; infer_instance
    · intro h
      have hnat : IsIso f.hom := by
        rw [NatTrans.isIso_iff_isIso_app]
        intro oY
        have hY := h oY.unop
        have := hY
        have hhom : IsIso ((J.overPullback (Type _) oY.unop).map f).hom := inferInstance
        have happ : IsIso (((J.overPullback (Type _) oY.unop).map f).hom.app
            (Opposite.op (Over.mk (𝟙 oY.unop)))) := inferInstance
        exact happ
      exact ⟨⟨inv f.hom⟩, by apply Sheaf.hom_ext; simp, by apply Sheaf.hom_ext; simp⟩
  · intro X
    let adjR := (Over.forget X).sheafAdjunctionCocontinuous AddCommGrpCat (J.over X) J
    let adjL := (Over.forget X).sheafAdjunctionContinuous AddCommGrpCat (J.over X) J
    exact ⟨(Over.forget X).sheafPushforwardCocontinuous AddCommGrpCat (J.over X) J,
      ⟨adjR⟩, adjL.rightAdjoint_preservesLimits, adjR.leftAdjoint_preservesColimits⟩
  · intro F G f
    constructor
    · intro hf X; have := hf; infer_instance
    · intro h
      have hnat : IsIso f.hom := by
        rw [NatTrans.isIso_iff_isIso_app]
        intro oY
        have hY := h oY.unop
        have := hY
        have hhom : IsIso ((J.overPullback AddCommGrpCat oY.unop).map f).hom := inferInstance
        have happ : IsIso (((J.overPullback AddCommGrpCat oY.unop).map f).hom.app
            (Opposite.op (Over.mk (𝟙 oY.unop)))) := inferInstance
        exact happ
      exact ⟨⟨inv f.hom⟩, by apply Sheaf.hom_ext; simp, by apply Sheaf.hom_ext; simp⟩
