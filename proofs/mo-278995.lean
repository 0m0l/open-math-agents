import OMAStatements.S_mo_278995
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_278995.main := by
  intro K _ V _ _ d curv hc
  refine ⟨?_, ?_, ?_⟩
  · intro k x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hc] at hx ⊢
    simp only [LinearMap.comp_apply] at hx ⊢
    rw [hx, map_zero]
  · intro k x hx
    rw [LinearMap.mem_ker, hc] at hx
    simpa using hx
  · intro S _ h2 k x hx
    rw [LinearMap.mem_ker, hc]
    simpa using h2 k x hx
