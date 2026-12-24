import OMAStatements.S_mo_486070
import Mathlib

-- Problem: mo-486070
-- Upstream: https://mathoverflow.net/questions/486070
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_486070.main := by
  intro H h
  apply top_unique
  intro x _
  have hn : (H.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h
  have hx := H.nsmul_index_mem (x / H.index)
  rwa [nsmul_eq_mul, mul_div_cancel₀ _ hn] at hx
