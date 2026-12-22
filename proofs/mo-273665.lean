import OMAStatements.S_mo_273665

open CategoryTheory CategoryTheory.Limits ZeroObject

theorem OMA.solution : type_of% @OMA.S_mo_273665.main := by
  intro A B _ _ _ _ _ _ F _ _ M i
  cases i with
  | zero => exact ⟨M, ⟨F.rightDerivedZeroIsoSelf.app M⟩⟩
  | succ k =>
    exact ⟨(0 : A), ⟨(F.isZero_rightDerived_obj_injective_succ k M).iso
      (F.map_isZero (isZero_zero A))⟩⟩
