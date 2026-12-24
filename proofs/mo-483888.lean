import OMAStatements.S_mo_483888
import Mathlib

-- Problem: mo-483888
-- Upstream: https://mathoverflow.net/questions/483888
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_483888.main := by
  intro G _ _ g hg
  apply (eq_top_or_exists_le_coatom (Subgroup.centralizer ({g} : Set G))).resolve_left
  intro h
  exact hg (Subgroup.centralizer_eq_top_iff_subset.mp h (Set.mem_singleton g))
