import OMAStatements.S_mo_108903
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_108903.main := by
  intro L _ hφ d hd ⟨α, hα⟩
  obtain ⟨φ⟩ := hφ
  have h := congrArg φ hα
  rw [map_pow, map_neg, map_ratCast] at h
  have h1 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  nlinarith [sq_nonneg (φ α)]
