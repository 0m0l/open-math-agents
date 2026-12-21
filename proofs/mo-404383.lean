-- Credit: @zhibuzhibu
import OMAStatements.S_mo_404383

theorem OMA.solution : type_of% @OMA.S_mo_404383.main := by
  refine ⟨![0, 0, 2], ![1, 1, 2], id, id, ?_⟩
  unfold GaloisConnection
  decide
