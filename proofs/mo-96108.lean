import OMAStatements.S_mo_96108

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96108.main) := by
  intro h
  obtain ⟨U, hle, hnonprinc⟩ := h ℕ (pure 0) Filter.pure_neBot
  have hmem : ({0} : Set ℕ) ∈ (U : Filter ℕ) := hle (Filter.mem_pure.mpr rfl)
  have heq : (U : Filter ℕ) = pure 0 :=
    le_antisymm hle (Filter.pure_le_iff.mpr fun s hs => by
      obtain ⟨x, hx1, hx2⟩ := U.neBot.nonempty_of_mem (Filter.inter_mem hs hmem)
      rwa [Set.mem_singleton_iff.mp hx2] at hx1)
  exact hnonprinc 0 heq
