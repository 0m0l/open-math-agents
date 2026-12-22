import OMAStatements.S_arxiv_1807_05741

open OMA.S_arxiv_1807_05741

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_05741.main := by
  refine ⟨fun n β => ?_, fun n κ₃ κ₄ => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp [mass₁, expect₁, vals₁, Fin.sum_univ_four]
      ring
  · refine ⟨?_, ?_, ?_, ?_, ?_, fun hpos => ?_⟩
    · simp [mass₂, Fin.sum_univ_five]
      ring
    · simp [mass₂, expect₂, vals₂, Fin.sum_univ_five]
      ring
    · simp [mass₂, expect₂, vals₂, Fin.sum_univ_five]
      ring
    · simp [cumulant₃, mass₂, expect₂, vals₂, Fin.sum_univ_five]
      ring
    · simp [cumulant₄, mass₂, expect₂, vals₂, Fin.sum_univ_five]
      ring
    · have h1 := hpos 1
      have h3 := hpos 3
      simp only [mass₂, expect₂, vals₂, Fin.sum_univ_five, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h3 ⊢
      norm_num at h1 h3 ⊢
      linarith
