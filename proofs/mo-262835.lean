import OMAStatements.S_mo_262835
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262835.main := by
  intro R C _ _ _
  refine ⟨fun B _ _ =>
    { toFun := fun χ => MonoidAlgebra.lift R B C ((Units.coeHom B).comp χ)
      invFun := fun φ => ((MonoidAlgebra.lift R B C).symm φ).toHomUnits
      left_inv := ?_
      right_inv := ?_ }, ?_⟩
  · intro χ
    ext g
    simp
  · intro φ
    refine MonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
    simp
  · intro B D _ _ _ _ f χ
    refine MonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
    simp
