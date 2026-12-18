import OMAStatements.S_mo_283646
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_283646.main := by
  intro t x
  have h1 : deriv (fun s : ℝ => x ^ 2 - s) t = -1 := by simp
  have h2 : deriv (deriv (fun y : ℝ => y ^ 2 - t)) x = 2 := by
    have e : deriv (fun y : ℝ => y ^ 2 - t) = fun y => 2 * y := by
      funext y
      simp
    rw [e]
    simp
  rw [h1, h2]
  norm_num
