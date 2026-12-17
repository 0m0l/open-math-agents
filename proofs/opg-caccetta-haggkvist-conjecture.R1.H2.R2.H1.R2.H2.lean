import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2

open Finset Matrix

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2.H2 := by
  intro I _ _ _ M hM hnn
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine ⟨M⁻¹ *ᵥ (fun _ => 1), (M⁻¹)ᵀ *ᵥ (fun _ => 1), ?_, ?_, ?_, ?_⟩
  · intro i
    have hsum : (M⁻¹ *ᵥ (fun _ => (1 : ℝ))) i = ∑ j, M⁻¹ i j := by
      simp [Matrix.mulVec, dotProduct]
    rw [hsum]
    rcases eq_or_lt_of_le (Finset.sum_nonneg (fun j _ => hnn i j)) with h0 | hpos
    · exfalso
      have hrow : ∀ j, M⁻¹ i j = 0 := by
        have h := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => hnn i j)).mp h0.symm
        intro j
        exact h j (Finset.mem_univ j)
      have hentry := congrFun (congrFun (Matrix.nonsing_inv_mul M hdet) i) i
      simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hentry
      rw [Finset.sum_eq_zero (fun j _ => by rw [hrow j]; ring)] at hentry
      exact one_ne_zero hentry.symm
    · exact hpos
  · intro i
    have hsum : ((M⁻¹)ᵀ *ᵥ (fun _ => (1 : ℝ))) i = ∑ j, M⁻¹ j i := by
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hsum]
    rcases eq_or_lt_of_le (Finset.sum_nonneg (fun j _ => hnn j i)) with h0 | hpos
    · exfalso
      have hcol : ∀ j, M⁻¹ j i = 0 := by
        have h := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => hnn j i)).mp h0.symm
        intro j
        exact h j (Finset.mem_univ j)
      have hentry := congrFun (congrFun (Matrix.mul_nonsing_inv M hdet) i) i
      simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hentry
      rw [Finset.sum_eq_zero (fun j _ => by rw [hcol j]; ring)] at hentry
      exact one_ne_zero hentry.symm
    · exact hpos
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  · have h1 : Mᵀ * (M⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul M hdet, Matrix.transpose_one]
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
