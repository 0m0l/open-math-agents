import OMAStatements.S_arxiv_2102_13069

open OMA.S_arxiv_2102_13069 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_13069.main := by
  intro m n κ A _ _ _ _
  unfold pairCount partitionCount uniformMean
  simp only [Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hN : (Fintype.card (SignMatrix m n) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [div_div_div_cancel_right₀ hN]
  congr 1
  · refine Finset.sum_congr rfl (fun G _ => ?_)
    by_cases hA : A G
    · simp [hA] <;> (congr 1; ext x; simp [hA])
    · simp [hA]
  · refine Finset.sum_congr rfl (fun G _ => ?_)
    simp <;> (congr 1; ext x; simp)
