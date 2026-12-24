import OMAStatements.S_mo_380916

theorem OMA.solution : type_of% @OMA.S_mo_380916.main := by
  intro K _ x y q _ hxy
  intro X Y
  have hXY : X ≠ 0 ∨ Y ≠ 0 := by
    rcases hxy with h | h
    · exact Or.inl (pow_ne_zero _ h)
    · exact Or.inr (pow_ne_zero _ h)
  clear_value X Y
  intro a b c h
  by_cases hY : Y = 0
  · have hX : X ≠ 0 := by
      rcases hXY with h' | h'
      · exact h'
      · exact absurd hY h'
    subst hY
    have ha : a = 0 := by
      have : a * X ^ 2 = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h1 | h1
      · exact h1
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1) hX
    refine ⟨(b / X, c / X), ⟨?_, ?_, ?_⟩, ?_⟩
    · simp [ha]
    · simp only
      field_simp
      ring
    · simp only
      field_simp
    · rintro ⟨s1, s2⟩ ⟨h1, h2, h3⟩
      simp only at h1 h2 h3
      ext
      · simp only
        field_simp
        linear_combination -h2
      · simp only
        field_simp
        linear_combination -h3
  · refine ⟨(-a / Y, (X * (-a / Y) - b) / Y), ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only
      field_simp
    · simp only
      field_simp
      ring
    · simp only
      field_simp
      linear_combination h
    · rintro ⟨s1, s2⟩ ⟨h1, h2, h3⟩
      simp only at h1 h2 h3
      have e1 : s1 = -a / Y := by
        field_simp
        linear_combination h1
      ext
      · exact e1
      · simp only
        rw [← e1]
        field_simp
        linear_combination h2
