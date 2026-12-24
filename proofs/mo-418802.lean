import OMAStatements.S_mo_418802

theorem OMA.solution : type_of% @OMA.S_mo_418802.main := by
  intro α F hF
  exact Ultrafilter.exists_le F
