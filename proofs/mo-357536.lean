import OMAStatements.S_mo_357536

theorem OMA.solution : type_of% @OMA.S_mo_357536.main := by
  intro n v w
  apply le_antisymm <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  all_goals refine ⟨?_, Submodule.subset_span (by simp)⟩
  · rw [← add_sub_cancel_right v w]
    exact Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  · exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
