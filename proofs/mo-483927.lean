import OMAStatements.S_mo_483927

open OMA.S_mo_483927

theorem OMA.solution : type_of% @OMA.S_mo_483927.main := by
  intro f hf
  have hc : Continuous f.toRingHom := hf
  rcases Complex.ringHom_eq_id_or_conj_of_continuous hc with h | h
  · left
    intro z
    exact DFunLike.congr_fun h z
  · right
    intro z
    exact DFunLike.congr_fun h z
