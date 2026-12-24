import OMAStatements.S_arxiv_2009_07381

open OMA.S_arxiv_2009_07381

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_07381.main := by
  intro k _ _ n d r hn M hM L hL a ha
  let points : Fin d ↪ (Fin n → k) :=
    ⟨fun l j => a (L l j), by
      intro l m h
      apply L.injective
      funext j
      exact ha (congrFun h j)⟩
  refine ⟨points, fun l j => rfl, ?_⟩
  intro l i
  obtain ⟨j, hj⟩ := (hL (L l)).mp ⟨l, rfl⟩ i
  unfold distractedGenerator
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  apply Finset.prod_eq_zero (i := L l j)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  · exact sub_self _
