import OMAStatements.S_mo_273665
import Mathlib

open CategoryTheory CategoryTheory.Limits in
open scoped ZeroObject in
theorem OMA.solution : type_of% @OMA.S_mo_273665.main := by
  intro A B _ _ _ _ _ _ F _ _ M i
  cases i with
  | zero => exact ⟨M, ⟨F.rightDerivedZeroIsoSelf.app M⟩⟩
  | succ n =>
    exact ⟨0, ⟨(F.isZero_rightDerived_obj_injective_succ n M).iso (F.map_isZero (isZero_zero A))⟩⟩
