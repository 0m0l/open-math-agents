import OMAStatements.S_mo_414606
import Mathlib

-- Problem: mo-414606
-- Upstream: https://mathoverflow.net/questions/414606
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_414606

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414606.main) := by
  intro h
  specialize h [[2], [1], [1]] (by decide) (by decide) 2 (fun _ => 1)
  revert h
  decide +kernel
