import OMAStatements.S_mo_273014

open OMA.S_mo_273014 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_273014.main := by
  refine ⟨Set.Ioo (3 / 5 : ℝ) (4 / 5 : ℝ), rfl, ?_, ?_⟩
  · rw [Real.volume_Ioo]
    norm_num
  · intro u hu
    rcases hu with ⟨hu1, hu2⟩
    have h1u : 0 < 1 - u ^ 2 := by nlinarith
    have hsq : (Real.sqrt (1 - u ^ 2)) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u.le
    have hrad : ∀ t : ℝ, radialSq u t = (1 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) * Real.sqrt (1 - u ^ 2) * t + t ^ 2 := by
      intro t
      unfold radialSq
      nlinarith [hsq]
    refine ⟨(1 / 4 : ℝ) * Real.sqrt (1 - u ^ 2), ?_, ?_, ?_⟩
    · exact mul_pos (by norm_num) (Real.sqrt_pos.mpr h1u)
    · rw [hrad]
      ring
    · intro t ht
      rcases ht with ⟨ht0, htT⟩
      rw [hrad]
      constructor
      · have hmin : (1 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) * Real.sqrt (1 - u ^ 2) * t + t ^ 2 ≥
            (u / 8 : ℝ) ^ 2 := by
          have hcomp : (1 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) * Real.sqrt (1 - u ^ 2) * t + t ^ 2 - (u / 8 : ℝ) ^ 2 =
              (t - (1 / 8 : ℝ) * Real.sqrt (1 - u ^ 2)) ^ 2 := by
            nlinarith [hsq]
          nlinarith [sq_nonneg (t - (1 / 8 : ℝ) * Real.sqrt (1 - u ^ 2))]
        have hcmp : (1 / 16 : ℝ) ^ 2 < (u / 8 : ℝ) ^ 2 := by nlinarith
        linarith
      · have hdiff : (1 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) * Real.sqrt (1 - u ^ 2) * t + t ^ 2 - (1 / 8 : ℝ) ^ 2 =
            t * (t - (1 / 4 : ℝ) * Real.sqrt (1 - u ^ 2)) := by ring
        have hneg : t * (t - (1 / 4 : ℝ) * Real.sqrt (1 - u ^ 2)) < 0 :=
          mul_neg_of_pos_of_neg ht0 (sub_neg.mpr htT)
        linarith
