import OMAStatements.S_mo_132221
import Mathlib

-- Problem: mo-132221
-- Upstream: https://mathoverflow.net/questions/132221
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_132221.main := by
  intro G X m P hP act
  unfold OMA.S_mo_132221.transferOp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c x
    simp
  · intro f hf x
    exact MeasureTheory.integral_nonneg (fun g => hf (act g x))
  · intro f C _ hf x
    have h : ∀ᵐ g ∂P, ‖f (act g x)‖ ≤ C :=
      Filter.Eventually.of_forall fun g => by simpa using hf (act g x)
    simpa using MeasureTheory.norm_integral_le_of_norm_le_const h
  · intro f₁ f₂ a b x h₁ h₂
    rw [MeasureTheory.integral_add (h₁.const_mul a) (h₂.const_mul b),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
