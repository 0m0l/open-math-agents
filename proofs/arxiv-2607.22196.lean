import OMAStatements.S_arxiv_2607_22196

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_22196.main := by
  intro X F
  haveI : Infinite X := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    haveI : Finite ℕ := Finite.of_injective F F.injective
    exact not_finite ℕ
  refine ⟨fun n => {Infinite.natEmbedding X n}, fun n => by simp, ?_⟩
  intro i j hij
  simp only [Function.onFun, Finset.disjoint_singleton]
  intro h
  exact hij ((Infinite.natEmbedding X).injective h)
