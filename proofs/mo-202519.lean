import OMAStatements.S_mo_202519
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_202519.main := by
  intro X Y _ _ f hc ho S
  exact (ho.preimage_frontier_eq_frontier_preimage hc S).symm
