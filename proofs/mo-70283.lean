import OMAStatements.S_mo_70283
import Mathlib

-- Problem: mo-70283
-- Upstream: https://mathoverflow.net/questions/70283
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_70283 in
theorem OMA.solution : type_of% @OMA.S_mo_70283.main := by
  intro K _ D t f ht hf hDt
  have hg : G1 D t ≠ 0 := div_ne_zero hDt ht
  unfold Dt p1 p2 G2
  rw [D.leibniz_div, D.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring
