import OMAStatements.S_mo_162458

theorem OMA.solution : type_of% @OMA.S_mo_162458.main := by
  rintro ⟨A, B, C, hd, rfl, hsub, hC⟩
  have hA : A = ∅ := by simpa using hd
  subst hA
  simp at hsub
  have := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  rw [hC, Real.volume_Icc] at this
  norm_num at this
