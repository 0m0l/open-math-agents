import OMAStatements.S_mo_418885
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_418885.main := by
  intro r d hd hdr
  have hr : 0 < r := by linarith
  have hpi := Real.pi_pos
  have h := (((hasDerivAt_id' r).div_const d).log (by positivity)).div_const (2 * Real.pi)
  have e : 1 / (2 * Real.pi * r) = 1 / d / (r / d) / (2 * Real.pi) := by
    field_simp
  rw [e]
  exact h
