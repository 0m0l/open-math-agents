import OMAStatements.S_wp_bellman_s_lost_in_a_forest_problem
import Mathlib

open OMA.S_wp_bellman_s_lost_in_a_forest_problem in
theorem OMA.solution : type_of% @OMA.S_wp_bellman_s_lost_in_a_forest_problem.main := by
  refine ⟨(-√3 / 3, 0), (0, 1), (√3 / 3, 0), by norm_num [length, div_pow]; ring, fun a b l hab => ?_⟩
  by_contra! hcon
  have hp := hcon (-√3 / 3, 0) (by simp)
  have hq := hcon (0, 1) (by simp)
  have hr := hcon (√3 / 3, 0) (by simp)
  dsimp only at hp hq hr
  obtain ⟨c, hc⟩ : ∃ c, c = a * √3 / 3 := ⟨_, rfl⟩
  have h2 : 3 * c ^ 2 + b ^ 2 = 1 := by
    rw [hc]; linear_combination (a ^ 2 / 3) * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num) + hab
  have A1 := mul_pos (show 0 < 1 - c - b by linarith) (show 0 < 1 - c + b by linarith)
  have A2 := mul_pos (show 0 < 1 + c - b by linarith) (show 0 < 1 + c + b by linarith)
  nlinarith [mul_pos A1 (show 0 < 2 * c + 1 by linarith), mul_pos A2 (show 0 < 1 - 2 * c by linarith)]
