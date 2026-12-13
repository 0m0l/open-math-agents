import OMAStatements.S_mo_220359

theorem OMA.solution : type_of% @OMA.S_mo_220359.main := by
  refine ⟨fun u v h => ?_, fun u τ hu hτ => ?_⟩
  · have hu : u ≠ 0 := by
      rintro rfl
      simp at h
    refine ⟨hu, ?_, by field_simp⟩
    rw [Complex.div_im, ← sub_div]
    apply div_pos _ (Complex.normSq_pos.mpr hu)
    nlinarith
  · refine ⟨?_, by field_simp⟩
    simp only [Complex.mul_im, Complex.mul_re]
    have hn : 0 < u.re ^ 2 + u.im ^ 2 := by
      have := Complex.normSq_pos.mpr hu
      rw [Complex.normSq_apply] at this
      nlinarith
    nlinarith [mul_pos hn hτ]
