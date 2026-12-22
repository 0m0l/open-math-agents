import OMAStatements.S_arxiv_2111_05698

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05698.main := by
  intro k t u v
  constructor
  · rintro ⟨σ, hσ⟩ i j
    rw [← hσ i, ← hσ j]
    exact σ.injective.eq_iff.symm
  · intro h
    let f : Set.range u ↪ Fin k :=
      ⟨fun x => v x.2.choose, by
        rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
        simp only at hxy
        have := (h _ _).2 hxy
        rw [hx.choose_spec, hy.choose_spec] at this
        exact Subtype.ext this⟩
    obtain ⟨g, hg⟩ := Cardinal.extend_function_finite f ⟨Equiv.refl _⟩
    refine ⟨g, fun i => ?_⟩
    have := hg ⟨u i, i, rfl⟩
    rw [this]
    show v (Exists.choose (⟨i, rfl⟩ : ∃ j, u j = u i)) = v i
    exact (h _ _).1 (Exists.choose_spec (⟨i, rfl⟩ : ∃ j, u j = u i))
