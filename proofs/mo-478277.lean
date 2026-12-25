import OMAStatements.S_mo_478277

open OMA.S_mo_478277

theorem OMA.solution : type_of% @OMA.S_mo_478277.main := by
  have quadratic (x : Fin 2 → ℝ) :
      (∑ i : Fin 2, ∑ j : Fin 2, x i * (surgMat i j : ℝ) * x j) =
        -(x 0 - 2 * x 1) ^ 2 - x 1 ^ 2 := by
    simp [Fin.sum_univ_two, surgMat] <;> ring
  have squareDiff (n : ℤ) : 2 ∣ n - n ^ 2 := by
    obtain ⟨a, ha | ha⟩ : ∃ a : ℤ, n = 2 * a ∨ n = 2 * a + 1 :=
      ⟨n / 2, by omega⟩
    · refine ⟨a - 2 * a ^ 2, ?_⟩
      rw [ha]
      ring
    · refine ⟨-a - 2 * a ^ 2, ?_⟩
      rw [ha]
      ring
  refine ⟨?_, ⟨?_, ?_, ?_⟩, quadratic, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro a b c l1 l2
    rw [Matrix.det_fin_three, Matrix.det_fin_two]
    simp [preBlowdown, postBlowdown] <;> ring
  · rw [Matrix.det_fin_two]
    norm_num [surgMat]
  · ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [surgMat, surgMatInv, Fin.sum_univ_two, Matrix.one_apply]
  · ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [surgMat, surgMatInv, Fin.sum_univ_two, Matrix.one_apply]
  · intro x hx
    rw [quadratic] at hx
    have h1 : x 1 = 0 := by
      nlinarith [sq_nonneg (x 0 - 2 * x 1), sq_nonneg (x 1)]
    have h0 : x 0 = 0 := by
      rw [h1] at hx
      nlinarith [sq_nonneg (x 0)]
    funext i
    fin_cases i <;> assumption
  · norm_num
  · norm_num [contactD3]
  · norm_num [contactD3]
  · norm_num [contactD3]
  · norm_num [contactD3]
  · norm_num [surgMatInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [surgMatInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro x
    obtain ⟨a, ha⟩ := squareDiff (x 0)
    obtain ⟨b, hb⟩ := squareDiff (x 1)
    constructor <;> rw [Int.modEq_iff_dvd]
    · refine ⟨-a - 5 * b + x 0 + 3 * x 1 - 2 * x 0 * x 1, ?_⟩
      simp [surgMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -ha - 5 * hb
    · refine ⟨-a - 5 * b + x 0 + 2 * x 1 - 2 * x 0 * x 1, ?_⟩
      simp [surgMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -ha - 5 * hb
