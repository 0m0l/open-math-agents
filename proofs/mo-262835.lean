import OMAStatements.S_mo_262835
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262835.main := by
  intro R C _ _ _
  refine ⟨fun B _ _ => (Equiv.mk (fun χ => (Units.coeHom B).comp χ) MonoidHom.toHomUnits
      (fun χ => by ext; simp) (fun χ => by ext; simp)).trans (MonoidAlgebra.lift R B C), ?_⟩
  intro B D _ _ _ _ f χ
  ext x
  simp [MonoidAlgebra.lift_single]
