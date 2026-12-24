import OMAStatements.S_mo_228478
import Mathlib

open OMA.S_mo_228478 in
theorem OMA.solution : type_of% @OMA.S_mo_228478.main := by
  refine ⟨(1, 0), (1 / 2, 1), (27 / 40, 9 / 20), 9 / 20, 9 / 20, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp [dot] <;> norm_num [abs_of_pos]
  · ext <;> simp <;> norm_num
  · have hf : ⌊(9 / 20 : ℝ)⌋ = 0 := by
      rw [Int.floor_eq_iff]; norm_num
    have hr : round (9 / 20 : ℝ) = 0 := by
      rw [round_eq, Int.floor_eq_iff]; norm_num
    have hz : nrm (((0 : ℤ) : ℝ) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℤ) : ℝ) • ((1 / 2 : ℝ), (1 : ℝ))
        - ((27 / 40 : ℝ), (9 / 20 : ℝ))) = Real.sqrt (1053 / 1600) := by
      unfold nrm dot; congr 1; simp; norm_num
    have hm : max (nrm ((1 : ℝ), (0 : ℝ))) (nrm ((1 / 2 : ℝ), (1 : ℝ))) = Real.sqrt (5 / 4) := by
      unfold nrm dot
      rw [max_eq_right (Real.sqrt_le_sqrt (by norm_num))]; norm_num
    have key : 1 / 2 * Real.sqrt 2 * Real.sqrt (5 / 4) < Real.sqrt (1053 / 1600) := by
      rw [Real.lt_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hf, hr, hz, hm]
    exact ⟨key, key⟩
