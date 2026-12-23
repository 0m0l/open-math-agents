import OMAStatements.S_mo_337425
import Mathlib

-- Problem: mo-337425, the double integral of sin^2 x over the square [-pi, pi]^2 is 2 pi^2 > 1
-- Upstream: formal-conjectures statements/mo-337425.lean:0 (declaration OMA.S_mo_337425.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_337425.main := by
  constructor
  · simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, integral_sin_sq]
    simp
    ring
  · nlinarith [Real.pi_gt_three]
