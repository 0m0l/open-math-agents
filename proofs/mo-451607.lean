import OMAStatements.S_mo_451607
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_451607.main := by
  refine ⟨fun y => min (2 * Real.sqrt y) 2, by fun_prop, fun y => ⟨?_, min_le_right _ _⟩,
    fun _ => 0, fun t => t ^ 2, by simp, by norm_num, ?_, ?_⟩
  · exact le_min (by positivity) (by norm_num)
  · intro t _
    simpa using hasDerivAt_const t (0:ℝ)
  · intro t ht
    have h1 : Real.sqrt (t ^ 2) = t := Real.sqrt_sq ht.1
    have h2 : min (2 * Real.sqrt (t ^ 2)) 2 = 2 * t := by
      rw [h1]; exact min_eq_left (by linarith [ht.2])
    show HasDerivAt (fun t : ℝ => t ^ 2) (min (2 * Real.sqrt (t ^ 2)) 2) t
    rw [h2]
    simpa [mul_comm] using hasDerivAt_pow 2 t
