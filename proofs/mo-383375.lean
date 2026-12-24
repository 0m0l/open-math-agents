import OMAStatements.S_mo_383375
import Mathlib

/-- Counterexample: the sine function is real-analytic and bounded by 1 but not constant. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383375.main) := by
  intro h
  obtain ⟨c, hc⟩ := h Real.sin Real.analyticOnNhd_sin ⟨1, Real.abs_sin_le_one⟩
  have h0 := hc 0
  have h1 := hc (Real.pi / 2)
  rw [Real.sin_zero] at h0
  rw [Real.sin_pi_div_two] at h1
  linarith
