import OMAStatements.S_mo_510933
import Mathlib

-- Problem: mo-510933
-- Upstream: https://mathoverflow.net/questions/510933
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_510933.main := by
  refine ⟨3, 5, by decide, by decide, ![14068, 6237, 5027], ![14132, 220], ?_⟩
  unfold OMA.S_mo_510933.NontrivialSolution
  decide
