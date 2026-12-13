import OMAStatements.S_mo_382553
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_382553.main := by
  intro r hr
  have hz : (r:ℂ) ∈ Metric.sphere (0:ℂ) r := by simp [abs_of_pos hr]
  have hw : (-(r:ℂ)) ∈ Metric.sphere (0:ℂ) r := by simp [abs_of_pos hr]
  refine ⟨by simpa using hr, r, -r, ?_, hz, hw, fun u hu => ?_, fun u hu => ?_⟩
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  · rw [dist_comm 0 (r:ℂ), dist_comm 0 u, Metric.mem_sphere.mp hz, Metric.mem_sphere.mp hu]
  · rw [dist_comm 0 (-(r:ℂ)), dist_comm 0 u, Metric.mem_sphere.mp hw, Metric.mem_sphere.mp hu]
