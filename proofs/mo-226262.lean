import OMAStatements.S_mo_226262

theorem OMA.solution : type_of% @OMA.S_mo_226262.main := by
  intro c
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_226262.invConic]
  · intro z
    simp [OMA.S_mo_226262.invConic]
  · intro z
    by_cases hz : z = 0
    · subst hz
      simp [OMA.S_mo_226262.invConic]
    · have hns : Complex.normSq z ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr hz)
      simp only [OMA.S_mo_226262.invConic, Set.mem_ofPred_eq, Complex.normSq_inv, Complex.inv_re]
      constructor
      · intro h
        field_simp [hns]
        linarith
      · intro h
        have h' : (1 - c * z.re + Complex.normSq z) / Complex.normSq z = 0 := by
          field_simp [hns] at h ⊢
          linarith
        have hnum : 1 - c * z.re + Complex.normSq z = 0 := (div_eq_zero_iff.mp h').resolve_right hns
        linarith
  · constructor
    · rintro ⟨z, hz⟩
      simp only [OMA.S_mo_226262.invConic, Set.mem_ofPred_eq, Complex.normSq_apply] at hz
      have hsq : (z.re - c / 2) ^ 2 + z.im ^ 2 = c ^ 2 / 4 - 1 := by linarith
      have hnonneg : 0 ≤ (z.re - c / 2) ^ 2 + z.im ^ 2 := by positivity
      have hc2 : 4 ≤ c ^ 2 := by linarith
      have habs : 2 ≤ |c| := by
        have h1 : (2 : ℝ) ^ 2 ≤ |c| ^ 2 := by
          rw [sq_abs]
          linarith
        nlinarith [abs_nonneg c]
      exact habs
    · intro hc
      have hc2 : 4 ≤ c ^ 2 := by
        have h1 : (2 : ℝ) ^ 2 ≤ |c| ^ 2 := by nlinarith [abs_nonneg c]
        rw [sq_abs] at h1
        linarith
      have hrad : 0 ≤ c ^ 2 / 4 - 1 := by linarith
      refine ⟨⟨c / 2, Real.sqrt (c ^ 2 / 4 - 1)⟩, ?_⟩
      simp only [OMA.S_mo_226262.invConic, Set.mem_ofPred_eq, Complex.normSq_apply]
      have hsq : Real.sqrt (c ^ 2 / 4 - 1) * Real.sqrt (c ^ 2 / 4 - 1) = c ^ 2 / 4 - 1 :=
        Real.mul_self_sqrt hrad
      linarith
