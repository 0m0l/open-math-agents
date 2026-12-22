import OMAStatements.S_mo_395759
import Mathlib

open scoped Interval

theorem OMA.solution : type_of% @OMA.S_mo_395759.main := by
  intro a b hab f hf
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv' 
  have hg : ContDiff ℝ 1 (fun y => Real.arctan (deriv f y)) := Real.contDiff_arctan.comp hd
  have hc := hg.continuous_deriv (by decide)
  have hs : Continuous (fun x => Real.sqrt (1 + (deriv f x)^2)) := by
    apply Real.continuous_sqrt.comp
    exact continuous_const.add (hd.continuous.pow 2)
  have hp : 0 < ∫ x in a..b, Real.sqrt (1 + (deriv f x)^2) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos (hs.intervalIntegrable _ _) _ hab
    intro x
    exact Real.sqrt_pos.2 (by positivity)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (by exact (continuous_const.mul hs).intervalIntegrable _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub (fun x _ => (hg.differentiable (by decide)).differentiableAt) (hc.intervalIntegrable _ _), div_mul_cancel₀ _ hp.ne', sub_self]
