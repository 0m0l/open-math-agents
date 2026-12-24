import OMAStatements.S_mo_190854
import Mathlib
open OMA.S_mo_190854

theorem OMA.solution : type_of% @OMA.S_mo_190854.main := by
  refine ⟨fun n M p v h => ?_, fun L => ?_, fun C => ?_⟩
  · have := abs_real_inner_le_norm p v
    have : (inner ℝ p v) ^ 2 ≤ (‖p‖ * ‖v‖) ^ 2 := sq_le_sq' (by linarith [neg_abs_le (inner ℝ p v)]) (by linarith [le_abs_self (inner ℝ p v)])
    have : ‖p‖ ^ 4 ≤ M ^ 4 := by gcongr
    refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
    unfold Q
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ‖p‖), mul_le_mul_of_nonneg_right ‹‖p‖ ^ 4 ≤ M ^ 4› (sq_nonneg ‖v‖)]
  · have := le_self_pow₀ (by linarith [abs_nonneg L] : 1 ≤ |L| + 1) (by norm_num : 4 ≠ 0)
    refine ⟨(|L| + 1) • EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, ?_⟩
    simp [Q, norm_smul, real_inner_smul_left]
    nlinarith [le_abs_self L, abs_nonneg L]
  · refine ⟨32 * |C| + 1, fun x y => (32 * |C| + 1) * x ^ 2 + 2 - y ^ 2, by linarith [abs_nonneg C], by fun_prop,
      fun x y hx hy => ⟨?_, ?_⟩, by norm_num; nlinarith [le_abs_self C]⟩
    · nlinarith [abs_lt.1 hy, sq_abs y, abs_nonneg y, mul_nonneg (by positivity : (0:ℝ) ≤ 32 * |C| + 1) (sq_nonneg x)]
    · simp [xx, yy]
