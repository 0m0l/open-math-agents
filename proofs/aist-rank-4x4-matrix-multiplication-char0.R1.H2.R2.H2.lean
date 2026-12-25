import OMAReductions.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R2

-- Step aist-rank-4x4-matrix-multiplication-char0.R1.H2.R2.H2: hypothesis H2 of reduction aist-rank-4x4-matrix-multiplication-char0.R1.H2.R2
-- Credit: @vavo

open Matrix

theorem OMA.solution : OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R2.H2 := by
  intro u v w h a b c d e f
  have pick (s : Fin 4 → Fin 4 → ℚ) (x y : Fin 4) :
      (∑ i, ∑ j, s i j * (single x y (1 : ℚ)) i j) = s x y := by
    simp [Matrix.single, ite_and]
  have t := h (single a b 1) (single c d 1) (single e f 1)
  simp only [pick] at t
  rw [← t]
  by_cases bc : b = c
  · subst c
    rw [single_mul_single_same]
    by_cases de : d = e
    · subst e
      rw [single_mul_single_same]
      by_cases fa : f = a
      · subst f
        simp
      · simp [Ne.symm fa, fa]
    · rw [single_mul_single_of_ne _ _ _ _ de]
      simp [de]
  · rw [single_mul_single_of_ne _ _ _ _ bc]
    simp [bc]
