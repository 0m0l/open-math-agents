import OMAStatements.S_mo_364779

theorem OMA.solution : type_of% @OMA.S_mo_364779.main := by
  intro S F
  constructor
  · rintro ⟨T, hT⟩ f hf
    refine (hT f).2 ((@continuous_def ℝ S _ T f).2 fun U hU => ?_)
    exact hf U (fun g hg => ((hT g).1 hg).isOpen_preimage U hU)
  · intro h
    let T : TopologicalSpace S := ⨆ g ∈ F, TopologicalSpace.coinduced g inferInstance
    refine ⟨T, fun f => ⟨fun hf => ?_, fun hf => h f ?_⟩⟩
    · exact continuous_iff_coinduced_le.2
        (le_iSup₂ (f := fun g (_ : g ∈ F) => TopologicalSpace.coinduced g inferInstance) f hf)
    · intro U hU
      have hUo : @IsOpen S T U := by
        simp only [T, isOpen_iSup_iff, isOpen_coinduced]
        exact hU
      exact (@continuous_def ℝ S _ T f).1 hf U hUo
