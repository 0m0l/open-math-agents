import OMAStatements.S_mo_168435
import Mathlib

namespace OMA.W3007

open scoped NNReal

theorem flow_eq {Ω : Type} (y : ℝ≥0 → ℝ → Ω → ℝ) (t x : ℝ) (h : 0 ≤ t + x ^ 2) :
    (fun r : ℝ≥0 => OMA.S_mo_168435.shear y (OMA.S_mo_168435.flowTime t x r) (x + r)) =
      (fun r : ℝ≥0 => y ((t + x ^ 2).toNNReal + r) (x + r)) := by
  funext r
  unfold OMA.S_mo_168435.shear OMA.S_mo_168435.flowTime
  congr 1
  have hr : (0 : ℝ) ≤ r := r.2
  have e1 : t + ↑r - 2 * x * ↑r - ↑r ^ 2 + (x + ↑r) ^ 2 = (t + x ^ 2) + r := by ring
  rw [e1]
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by linarith), NNReal.coe_add, Real.coe_toNNReal _ h]

end OMA.W3007

open MeasureTheory ProbabilityTheory Filter in
open scoped NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_168435.main := by
  intro Ω m P _ F B _ _ _ y
  constructor
  · intro hy t x htx
    rw [OMA.W3007.flow_eq y t x htx]
    exact hy _ x
  · intro hy s x
    have h0 : 0 ≤ ((s : ℝ) - x ^ 2) + x ^ 2 := by simp
    have := hy ((s : ℝ) - x ^ 2) x h0
    rw [OMA.W3007.flow_eq y _ x h0] at this
    have hs : (((s : ℝ) - x ^ 2) + x ^ 2).toNNReal = s := by simp
    rw [hs] at this
    exact this
