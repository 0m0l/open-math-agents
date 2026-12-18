import OMAStatements.S_mo_450199
import Mathlib

open OMA.S_mo_450199

theorem v_eq_450199 : v 1 0 0 2 = fun s : ℝ => 1 / 2 - 1 / 2 * (s - 1) ^ 2 := by
  funext s
  unfold v
  ring

theorem d1_450199 : deriv (v 1 0 0 2) = fun s : ℝ => -(s - 1) := by
  funext s
  rw [v_eq_450199]
  simp

theorem d2_450199 (s : ℝ) : deriv (deriv (v 1 0 0 2)) s = -1 := by
  rw [d1_450199]
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450199.main) := by
  intro h
  have := h 1 0 0 2 (by norm_num) (le_refl _) (by norm_num) 1 ⟨by norm_num, by norm_num⟩
  rw [d2_450199, v_eq_450199] at this
  norm_num at this
