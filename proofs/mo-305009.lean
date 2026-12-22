import OMAStatements.S_mo_305009
import Mathlib

-- Problem: mo-305009
-- Upstream: https://mathoverflow.net/questions/305009
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_305009.main := by
  intro A inst
  refine ⟨NonUnitalStarSubalgebra.center ℂ A, ?_, ?_, ?_⟩
  · rw [NonUnitalStarSubalgebra.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  · intro x _ y hy
    exact NonUnitalStarSubalgebra.mem_center_iff.mp hy x
  · refine ⟨pure (1 : A), Filter.IsApproximateUnit.pure_one A, ?_⟩
    change (1 : A) ∈ NonUnitalStarSubalgebra.center ℂ A
    exact NonUnitalStarSubalgebra.mem_center_iff.mpr fun b => by rw [mul_one, one_mul]
