import OMAStatements.S_mo_475212

theorem OMA.solution : type_of% @OMA.S_mo_475212.main := by
  intro R _ hfg
  obtain ⟨N, hN⟩ : ∃ N : ℕ, nilradical R ^ N = ⊥ :=
    (Ideal.FG.isNilpotent_iff_le_nilradical hfg).mpr le_rfl
  refine ⟨⟨N, hN⟩, ?_⟩
  rw [isAdicComplete_iff]
  have hbot : (nilradical R ^ N • ⊤ : Submodule R R) = ⊥ := by
    rw [hN]; simp
  refine ⟨⟨fun x hx => ?_⟩, ⟨fun f hf => ?_⟩⟩
  · have hxN := hx N
    rw [hbot, SModEq.bot] at hxN
    exact hxN
  · refine ⟨f N, fun n => ?_⟩
    rcases le_total n N with hnN | hNn
    · exact hf hnN
    · have hfN := hf hNn
      rw [hbot, SModEq.bot] at hfN
      rw [hfN]
