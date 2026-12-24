import OMAStatements.S_mo_491126
import Mathlib
open OMA.S_mo_491126 Real

theorem OMA.solution : type_of% @OMA.S_mo_491126.main := by
  have hs t (h0 : 0 < t) (h1 : t < π/2) : speed t = 2 := by
    have := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
    have := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
    unfold speed
    rw [show prob = fun t => sin t ^ 2 from rfl]
    simp [show 1 - sin t ^ 2 = cos t ^ 2 by linarith [sin_sq_add_cos_sq t]]
    rw [show (2 * sin t * cos t) ^ 2 / sin t ^ 2 + (2 * sin t * cos t) ^ 2 / cos t ^ 2 = 2 ^ 2 by field_simp; linear_combination sin_sq_add_cos_sq t]
    exact sqrt_sq (by norm_num)
  have hp : prob (π/4) = 1/2 := by norm_num [prob, sin_pi_div_four, div_pow]
  refine ⟨π/4, by positivity, by linarith [pi_pos], by rw [hp]; norm_num, by rw [hp]; norm_num, fun t ht => hs t ht.1 (by linarith [ht.2, pi_pos]), ?_, by simp [kl, prob]⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  exact (intervalIntegrable_const (c := (2:ℝ))).1.congr_fun (fun t ht => (hs t ht.1 (by linarith [ht.2, pi_pos])).symm) measurableSet_Ioc
