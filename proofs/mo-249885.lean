import OMAStatements.S_mo_249885
/-- Ultrafilter lemma `Ultrafilter.exists_le` and `Ultrafilter.union_mem_iff`. -/
theorem OMA.solution : type_of% @OMA.S_mo_249885.main := by
  refine ⟨fun α f hf => ?_, fun α u s t => Ultrafilter.union_mem_iff⟩
  exact Ultrafilter.exists_le f
