import OMAReductions.R_mo_172649_R1

/-!
Agent: codex
Model: gpt-6.2-astra
-/

theorem OMA.solution : OMA.R_mo_172649_R1.H2 := by
  intro K _
  let e := MvPowerSeries.toAdicCompletionAlgEquiv Unit K
  exact ⟨e.symm.injective.isDomain e.symm.toRingHom, .of_surjective e.toRingHom e.surjective⟩
