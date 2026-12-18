import OMAStatements.S_mo_209549
import Mathlib

-- Problem: mo-209549
-- Upstream: https://mathoverflow.net/questions/209549
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_209549.main := by
  intro G X _ _ _ pi hmul h1
  refine ⟨fun g v => (pi g).norm_map v, fun g a u v => by simp,
    fun g v => ?_, fun g u v h => (pi g).injective h⟩
  rw [← hmul, inv_mul_cancel, h1]
