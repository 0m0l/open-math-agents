import OMAStatements.S_mo_121964
import Mathlib
open MeasureTheory ProbabilityTheory
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_121964.main) := by
  intro h
  have := congrArg (· {0}) (h ((gaussianReal 0 1).map fun x => (x, x)) ((gaussianReal 0 1).map fun x => (x, -x)) (Measure.isProbabilityMeasure_map (by fun_prop)) (Measure.isProbabilityMeasure_map (by fun_prop)) ?_ ?_ ?_ ?_)
  all_goals simp (disch := fun_prop) [Measure.map_map, Function.comp_def, gaussianReal_map_neg] at *
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)] at this
  rw [show (fun x : ℝ => x + x) ⁻¹' {0} = {0} by ext; simp, gaussianReal_apply 0 one_ne_zero] at this
  simp at this
