import OMAStatements.S_arxiv_2410_15167

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_15167.main := by
  intro R S A ι κ _ _ _ _ _ _ _ b a bDual aDual trSR trAS _ _ hb ha
  refine ⟨b.smulTower a, fun i => ?_, fun i j => ?_⟩
  · simp [Module.Basis.smulTower_apply, Algebra.smul_def]
  · have hmul : (b.smulTower a) i * (algebraMap S A (bDual j.1) * aDual j.2) =
        (b i.1 * bDual j.1) • (a i.2 * aDual j.2) := by
      simp only [Module.Basis.smulTower_apply, Algebra.smul_def, map_mul]
      ring
    rw [hmul, trAS.map_smul, smul_eq_mul, ha i.2 j.2]
    rcases i with ⟨i1, i2⟩
    rcases j with ⟨j1, j2⟩
    by_cases h2 : i2 = j2
    · subst h2
      simp [hb i1 j1]
    · simp [h2]
