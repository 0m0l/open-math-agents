import OMAStatements.S_mo_180750
import Mathlib

-- Problem: mo-180750
-- Upstream: https://mathoverflow.net/questions/180750
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_180750.main := by
  intro V _ _ d u w φ
  let : FiniteDimensional ℂ V := Module.Finite.of_basis u.toBasis
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  let x := (InnerProductSpace.toDual ℂ V).symm φ.toContinuousLinearMap
  simpa only [x, InnerProductSpace.toDual_symm_apply] using!
    (u.sum_sq_norm_inner_left x).trans (w.sum_sq_norm_inner_left x).symm
