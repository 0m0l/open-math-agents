import OMAStatements.S_mo_168435
import Mathlib

-- Problem: mo-168435
-- Upstream: https://mathoverflow.net/questions/168435
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.helper168435 {Ω : Type} (y : NNReal → ℝ → Ω → ℝ) (t x : ℝ) (h : 0 ≤ t + x ^ 2) :
    (fun r : NNReal => OMA.S_mo_168435.shear y (OMA.S_mo_168435.flowTime t x r) (x + r)) =
      fun r => y ((t + x ^ 2).toNNReal + r) (x + r) := by
  funext r
  unfold OMA.S_mo_168435.shear OMA.S_mo_168435.flowTime
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by nlinarith [r.2]), NNReal.coe_add, Real.coe_toNNReal _ h]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_168435.main := by
  intro Ω m P _ F B _ _ _ y
  constructor
  · intro hy t x h
    rw [OMA.helper168435 y t x h]
    exact hy _ x
  · intro hv s x
    have h : 0 ≤ ((s : ℝ) - x ^ 2) + x ^ 2 := by simp
    have := hv ((s : ℝ) - x ^ 2) x h
    rw [OMA.helper168435 y _ x h] at this
    have e : ((s : ℝ) - x ^ 2 + x ^ 2).toNNReal = s := by simp
    rw [e] at this
    exact this
