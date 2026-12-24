import OMAStatements.S_mo_76583
import Mathlib

-- Problem: mo-76583
-- Upstream: https://mathoverflow.net/questions/76583
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_76583.main := by
  intro PreY PreX QY QX QCohY QCohX _ _ _ _ _ _ D
  exact ⟨_, rfl, fun M => ⟨D.hH0colocal M⟩⟩
