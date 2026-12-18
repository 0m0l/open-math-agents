import OMAStatements.S_mo_111562

open OMA.S_mo_111562

-- Retain the three-outcome probability model of the first proof. Its set
-- of attainable absolute errors is exactly the half-open interval below.
theorem OMA.solution : type_of% @OMA.S_mo_111562.main := by
  constructor
  · have image : (fun t : ℝ => ‖t - 0‖) '' {t ∈ Θ | |t - 0| ≤ 2} = Set.Ico 0 (1/4 : ℝ) := by
      ext x
      constructor
      · rintro ⟨t, ⟨⟨hl, hu⟩, _⟩, rfl⟩
        simpa only [sub_zero, Real.norm_eq_abs] using
          (show |t| ∈ Set.Ico 0 (1/4 : ℝ) from ⟨abs_nonneg _, abs_lt.mpr ⟨hl, hu⟩⟩)
      · rintro ⟨hx, hu⟩
        refine ⟨x, ⟨⟨by linarith, hu⟩, ?_⟩, ?_⟩
        · simp [abs_of_nonneg hx]
          linarith
        · simp [Real.norm_eq_abs, abs_of_nonneg hx]
    rw [image, csSup_Ico (by norm_num)]
  · rintro a ⟨hal, hau⟩
    refine ⟨fun t => ![(a-t)/2, 1-a, (a+t)/2], ?_, ?_⟩
    · rintro θ ⟨hl, hu⟩
      refine ⟨?_, ?_⟩
      · intro i
        refine ⟨?_, ?_, ?_⟩
        · fin_cases i <;> dsimp <;> linarith
        · fin_cases i <;> simp [y, abs_le] <;> constructor <;> linarith
        · fin_cases i <;> dsimp <;> fun_prop
      · constructor <;> simp [Fin.sum_univ_three, y] <;> ring
    · simp [Fin.sum_univ_three]
      field_simp
      ring
