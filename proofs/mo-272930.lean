import OMAStatements.S_mo_272930

open OMA.S_mo_272930

theorem OMA.solution : type_of% @OMA.S_mo_272930.main := by
  intro G _ _ _ μ _ f hf hcomp p
  exact hf.memLp_of_hasCompactSupport hcomp
