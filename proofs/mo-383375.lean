import OMAStatements.S_mo_383375
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383375.main) := by
  intro h
  obtain ⟨c, hc⟩ := h Real.sin Real.analyticOnNhd_sin ⟨1, fun x => Real.abs_sin_le_one x⟩
  have heq := (hc 0).trans (hc (Real.pi / 2)).symm
  rw [Real.sin_zero, Real.sin_pi_div_two] at heq
  exact zero_ne_one heq
