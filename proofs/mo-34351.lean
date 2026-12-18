import OMAStatements.S_mo_34351
import Mathlib
open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_34351.main) := by
  intro H
  have := H Bool (PMF.uniformOfFintype Bool).toMeasure (fun b => if b then 1 else 0) (fun b => if b then 1 else 0) 1 (measurable_of_finite _) (measurable_of_finite _) .of_finite .of_finite .of_finite
  simp [integral_fintype, measureReal_def, Real.exp_add] at this
  nlinarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
