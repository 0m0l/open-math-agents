import OMAStatements.S_wp_hales_jewett_theorem

theorem OMA.solution : type_of% @OMA.S_wp_hales_jewett_theorem.main := fun n => by
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin n) Bool
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun C => ?_⟩
  obtain ⟨l, c, cl⟩ := hι fun v => C (v ∘ e)
  obtain ⟨i, hi⟩ := l.proper
  exact ⟨⟨l.idxFun ∘ e, e.symm i, by simpa using hi⟩, c, cl⟩
