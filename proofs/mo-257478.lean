import OMAStatements.S_mo_257478

open OMA.S_mo_257478

theorem OMA.solution : type_of% @OMA.S_mo_257478.main := by
  intro F _ n G S hSG hS
  let P : Set (Subgroup (Matrix.GeneralLinearGroup (Fin n) F)) :=
    {T | S ≤ T ∧ T ≤ G ∧ IsSplitTorus T}
  have hS_mem : S ∈ P := ⟨le_rfl, hSG, hS⟩
  have hchain : ∀ c ⊆ P, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ P, ∀ z ∈ c, z ≤ ub := by
    intro c hc hch y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    have hdir : DirectedOn (· ≤ ·) c := hch.directedOn
    have hne : c.Nonempty := ⟨y, hy⟩
    refine ⟨(hc hy).1.trans (le_sSup hy), sSup_le fun H hH => (hc hH).2.1, ?_, ?_⟩
    · intro a ha b hb
      rw [Subgroup.mem_sSup_of_directedOn hne hdir] at ha hb
      rcases ha with ⟨H₁, hH₁, ha₁⟩
      rcases hb with ⟨H₂, hH₂, hb₂⟩
      rcases hch.total hH₁ hH₂ with h12 | h21
      · exact (hc hH₂).2.2.1 a (h12 ha₁) b hb₂
      · exact (hc hH₁).2.2.1 a ha₁ b (h21 hb₂)
    · intro a ha
      rw [Subgroup.mem_sSup_of_directedOn hne hdir] at ha
      rcases ha with ⟨H, hH, haH⟩
      exact (hc hH).2.2.2 a haH
  obtain ⟨T, hST, hT_max⟩ := zorn_le_nonempty₀ P hchain S hS_mem
  refine ⟨T, hST, hT_max.prop.2.1, hT_max.prop.2.2, ?_⟩
  intro T' hT'G hT'tor hTT'
  have hT'_mem : T' ∈ P := ⟨hST.trans hTT', hT'G, hT'tor⟩
  exact le_antisymm (hT_max.le_of_ge hT'_mem hTT') hTT'
