import OMAStatements.S_mo_187194

open OMA.S_mo_187194

theorem OMA.solution : type_of% @OMA.S_mo_187194.main := by
  intro ι R _
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro M N h
    funext i
    have := LinearMap.congr_fun h (Finsupp.single i 1)
    simpa [rowAction, Finsupp.linearCombination_single] using this
  · intro f
    refine ⟨fun i => f (Finsupp.single i 1), ?_⟩
    apply Finsupp.lhom_ext
    intro i b
    rw [rowAction, Finsupp.linearCombination_single, ← map_smul, Finsupp.smul_single_one]
  · intro M N
    apply Finsupp.lhom_ext
    intro i b
    simp [rowAction, Finsupp.linearCombination_single, smul_add]
  · intro M N
    apply Finsupp.lhom_ext
    intro i b
    simp [rowAction, rowProduct, Finsupp.linearCombination_single]
  · apply Finsupp.lhom_ext
    intro i b
    simp [rowAction, Finsupp.linearCombination_single]
