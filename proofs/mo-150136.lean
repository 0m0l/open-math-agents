import OMAStatements.S_mo_150136

open FirstOrder FirstOrder.Language Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_150136.main := by
  constructor
  · intro L M _ _
    constructor
    · intro hc N _ _ hcard he
      letI : N ⊨ L.completeTheory M := he.theory_model
      exact hc (Theory.ModelType.of _ M) (Theory.ModelType.of _ N) rfl hcard
    · intro h A B hA hB
      exact ⟨(h B hB (elementarilyEquivalent_iff.mpr fun _ => (realize_iff_of_model_completeTheory M B _).symm)).some.comp (h A hA (elementarilyEquivalent_iff.mpr fun _ => (realize_iff_of_model_completeTheory M A _).symm)).some.symm⟩
  · intro M N _ _ _ _ hm hn hM he
    letI : N ⊨ Language.order.dlo := he.theory_model_iff.mp hM
    exact aleph0_categorical_dlo
      (Theory.ModelType.of _ M) (Theory.ModelType.of _ N) hm (hn.trans hm)
