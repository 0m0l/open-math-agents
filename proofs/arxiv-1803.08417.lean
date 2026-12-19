import OMAStatements.S_arxiv_1803_08417

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08417.main := by
  intro A R G _ _ _ _ _ _ _ _ _
  haveI : Fintype G := Fintype.ofFinite G
  let S := FixedPoints.subalgebra A R G
  haveI : Algebra.IsInvariant S R G := ⟨fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩
  haveI : Algebra.IsIntegral S R := Algebra.IsInvariant.isIntegral S R G
  haveI : Algebra.FiniteType S R := Algebra.FiniteType.of_restrictScalars_finiteType A S R
  exact Algebra.IsIntegral.finite
