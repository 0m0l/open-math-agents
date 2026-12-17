import OMAStatements.S_mo_382553
import Mathlib

open OMA.S_mo_382553


theorem OMA.solution : type_of% @OMA.S_mo_382553.main := by
  intro r hr
  refine ⟨Metric.mem_ball_self hr, (r:ℂ), -(r:ℂ), ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · simp [abs_of_pos hr]
  · simp [abs_of_pos hr]
  · intro u hu; rw [Metric.mem_sphere] at hu; rw [dist_comm (0:ℂ) u, hu]; simp [abs_of_pos hr]
  · intro u hu; rw [Metric.mem_sphere] at hu; rw [dist_comm (0:ℂ) u, hu]; simp [abs_of_pos hr]
