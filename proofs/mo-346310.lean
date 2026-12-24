import OMAStatements.S_mo_346310

theorem OMA.solution : type_of% @OMA.S_mo_346310.main := by
  intro F b I ρ hex hρ hb
  have h1 : ∀ n, n ≤ 2 * I n + 2 := by
    intro n
    obtain ⟨x, hx⟩ := hex n
    have h := le_trans (hρ n) (hb n x)
    rw [hx] at h
    exact_mod_cast h
  refine ⟨h1, Filter.tendsto_atTop_atTop.mpr fun c => ⟨2 * c + 2, fun a ha => ?_⟩⟩
  have := h1 a
  omega
