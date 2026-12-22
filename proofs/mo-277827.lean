import OMAStatements.S_mo_277827
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_277827.main := by
  intro t c ht
  have e : (fun x : ℝ => Real.exp (-t * (x ^ 2 + c))) = fun x => Real.exp (-t * c) * Real.exp (-t * x ^ 2) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e, MeasureTheory.integral_const_mul, integral_gaussian]
