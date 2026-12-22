import OMAReductions.R_InvariantSubspaceProblem_Invariant_subspace_problem_R3

/-! For a nonzero commuting operator, a nontrivial kernel or a proper closed
range supplies a closed invariant subspace. -/
theorem OMA.solution : OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R3.H1 := by
  intro H _ _ T S hS commute h
  have hne : S.toLinearMap ≠ 0 := by
    intro hz
    apply hS
    ext x
    exact congrArg (fun f : H →ₗ[ℂ] H => f x) hz
  rcases h with hinj | hdense
  · refine ⟨⟨S.ker, fun hb => hinj (LinearMap.ker_eq_bot.mp hb),
      fun ht => hne (LinearMap.ker_eq_top.mp ht), S.isClosed_ker, ?_⟩⟩
    rw [Submodule.map_le_iff_le_comap]
    intro x hx
    have hx0 : S x = 0 := hx
    change S (T x) = 0
    rw [commute, hx0, map_zero]
  · let R := S.toLinearMap.range
    let W := R.topologicalClosure
    have hbot : W ≠ ⊥ := by
      intro hw
      have hR : R = ⊥ := le_bot_iff.mp (hw ▸ R.le_topologicalClosure)
      exact hne (LinearMap.range_eq_bot.mp hR)
    have htop : W ≠ ⊤ := by
      intro hw
      apply hdense
      intro x
      change x ∈ W
      rw [hw]
      trivial
    have hR : Set.MapsTo T (R : Set H) R := by
      rintro _ ⟨x, rfl⟩
      exact ⟨T x, commute x⟩
    refine ⟨⟨W, hbot, htop, R.isClosed_topologicalClosure, ?_⟩⟩
    rw [Submodule.map_le_iff_le_comap]
    exact hR.closure T.continuous
