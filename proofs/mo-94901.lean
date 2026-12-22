import OMAStatements.S_mo_94901
/-- Ratios a*x_i/a recover x_i, and t_j/a already lies in the chart field, so the closures coincide. -/
theorem OMA.solution : type_of% @OMA.S_mo_94901.main := by
  intro K _ k n m x a t ha f
  have hx : ∀ i, a.val * x i / a.val = x i := fun i => mul_div_cancel_left₀ (x i) ha
  refine ⟨ha, hx, le_antisymm ?_ ?_⟩
  · apply Subfield.closure_le.mpr
    rintro y (hy | ⟨j, rfl⟩)
    · exact Subfield.subset_closure (Or.inl hy)
    · rcases j with i | j
      · show a.val * x i / a.val ∈ _
        rw [hx]
        exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
      · exact Subfield.div_mem _ (t j).2 a.2
  · apply Subfield.closure_le.mpr
    rintro y (hy | ⟨i, rfl⟩)
    · exact Subfield.subset_closure (Or.inl hy)
    · exact Subfield.subset_closure (Or.inr ⟨Sum.inl i, hx i⟩)
