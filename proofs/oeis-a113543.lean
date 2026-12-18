import OMAStatements.S_oeis_a113543

open OMA.S_oeis_a113543

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a113543.main) := by
  intro h
  have h0 := h 0
  have hA : ¬ IsA113543 0 := fun hh => not_squarefree_zero hh.1
  have hS : SquareTriangular 0 := ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  simp at h0
  unfold countUpTo at h0
  rw [Finset.range_one, Finset.filter_singleton, Finset.filter_singleton, if_neg hA,
    if_pos hS] at h0
  simp at h0
