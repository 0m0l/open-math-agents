import OMAStatements.S_mo_252077
import Mathlib

open OMA.S_mo_252077 in
theorem OMA.solution : type_of% @OMA.S_mo_252077.main := by
  refine ⟨fun z => z • !![(1:ℝ), 0; 0, 0], ?_, ?_, ?_⟩
  · exact continuous_id.smul continuous_const
  · intro z
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨0, by simp [IsMoorePenrose]⟩
    · refine ⟨z⁻¹ • !![(1:ℝ), 0; 0, 0], ?_, ?_, ?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hz]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hz]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, hz]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, hz]
  · intro B hB hcont
    have key : ∀ z : ℝ, z ≠ 0 → B z 0 0 = z⁻¹ := by
      intro z hz
      have h1 : (z • !![(1:ℝ), 0; 0, 0]) * B z * (z • !![(1:ℝ), 0; 0, 0]) = z • !![(1:ℝ), 0; 0, 0] := (hB z).1
      have h2 : ((z • !![(1:ℝ), 0; 0, 0]) * B z * (z • !![(1:ℝ), 0; 0, 0])) 0 0
          = (z • !![(1:ℝ), 0; 0, 0]) 0 0 := congrFun (congrFun h1 0) 0
      have e00 : (z • !![(1:ℝ), 0; 0, 0]) 0 0 = z := by simp
      have e01 : (z • !![(1:ℝ), 0; 0, 0]) 0 1 = 0 := by simp
      have e10 : (z • !![(1:ℝ), 0; 0, 0]) 1 0 = 0 := by simp
      have h3 : ((z • !![(1:ℝ), 0; 0, 0]) * B z * (z • !![(1:ℝ), 0; 0, 0])) 0 0 = z * B z 0 0 * z := by
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.sum_univ_two, e00, e01, e10]
        ring
      rw [h3, e00] at h2
      have h5 : z * (B z 0 0 * z) = z * 1 := by linarith
      exact eq_inv_of_mul_eq_one_left (mul_left_cancel₀ hz h5)
    have hc : ContinuousAt (fun z => B z 0 0) 0 := ((continuous_id.matrix_elem 0 0).continuousAt).comp hcont
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
    have hpos : 0 < |B 0 0 0| + 2 := by positivity
    obtain ⟨z, hz0, hz1, hz2⟩ : ∃ z : ℝ, 0 < z ∧ z < δ ∧ z ≤ 1 / (|B 0 0 0| + 2) :=
      ⟨min (δ / 2) (1 / (|B 0 0 0| + 2)), lt_min (by linarith) (by positivity),
        lt_of_le_of_lt (min_le_left _ _) (by linarith), min_le_right _ _⟩
    have h4 := @hδ' z (by rw [Real.dist_eq, sub_zero, abs_of_pos hz0]; exact hz1)
    rw [key z hz0.ne', Real.dist_eq] at h4
    have h5 : |B 0 0 0| + 2 ≤ z⁻¹ := by
      rw [le_inv_comm₀ hpos hz0]
      rw [one_div] at hz2
      exact hz2
    have h6 := abs_lt.1 h4
    have h7 := le_abs_self (B 0 0 0)
    linarith [h6.2]
