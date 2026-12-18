import OMAStatements.S_mo_484810
import Mathlib

-- Problem: Can we write this function as a convolution product?
-- Upstream: formal-conjectures statements/mo-484810.lean:0 (declaration OMA.S_mo_484810.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem OMA.solution : type_of% @OMA.S_mo_484810.main := by
  intro f hf
  refine ⟨(ζ : ArithmeticFunction ℂ), (μ : ArithmeticFunction ℂ) * f, ?_, ?_, rfl, ?_, ?_⟩
  · exact isMultiplicative_zeta.natCast
  · exact isMultiplicative_moebius.intCast.mul hf
  · rw [← mul_assoc, coe_zeta_mul_coe_moebius, one_mul]
  · intro n
    rw [mul_apply]
    simp

