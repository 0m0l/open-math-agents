import OMAStatements.S_mo_249845
import Mathlib

-- Problem: mo-249845
-- Upstream: https://mathoverflow.net/questions/249845
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249845.main) := by
  intro h
  rw [Module.finrank_fintype_fun_eq_card] at h
  revert h
  decide +kernel
