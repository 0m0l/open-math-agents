import OMAStatements.S_mo_200554

section

theorem OMA.solution : type_of% @OMA.S_mo_200554.main := by
  intro X Sol SolClosed T_star u hT hSol hExt hCont hMax M
  by_contra h
  push_neg at h
  have hClosed : SolClosed T_star u := hExt T_star u hT hSol ⟨M, h⟩
  exact hMax (hCont T_star u hT hClosed)

end
