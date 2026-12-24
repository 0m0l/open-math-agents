import OMAStatements.S_arxiv_2410_15167

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_15167.main := by
  intro R S A ι κ _ _ _ _ _ _ _ b a bDual aDual trSR trAS _ _ hb ha
  refine ⟨b.smulTower a, fun i => ?_, fun i j => ?_⟩
  · rw [Module.Basis.smulTower_apply, Algebra.smul_def]
  · rw [Module.Basis.smulTower_apply, Algebra.smul_def]
    have : algebraMap S A (b i.1) * a i.2 * (algebraMap S A (bDual j.1) * aDual j.2)
        = (b i.1 * bDual j.1) • (a i.2 * aDual j.2) := by
      rw [Algebra.smul_def, map_mul]; ring
    rw [this, map_smul, ha, smul_eq_mul]
    obtain ⟨i1, i2⟩ := i
    obtain ⟨j1, j2⟩ := j
    by_cases h2 : i2 = j2
    · subst h2
      simp only [if_true, mul_one, hb, Prod.mk.injEq, and_true]
    · simp [h2]
