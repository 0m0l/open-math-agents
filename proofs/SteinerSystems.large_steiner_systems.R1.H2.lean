import OMAReductions.R_SteinerSystems_large_steiner_systems_R1

-- Step SteinerSystems.large_steiner_systems.R1.H2: hypothesis H2 of reduction SteinerSystems.large_steiner_systems.R1
-- Credit: @Survex

theorem OMA.solution : OMA.R_SteinerSystems_large_steiner_systems_R1.H2 := by
  intro t k n C htk hkn hwt hdist R hR
  classical
  apply Finset.card_le_one.mpr
  intro A hA B hB
  simp only [Finset.mem_filter, Finset.mem_image] at hA hB
  obtain ⟨⟨u, hu, rfl⟩, hRA⟩ := hA
  obtain ⟨⟨v, hv, rfl⟩, hRB⟩ := hB
  by_contra hne
  have huv : u ≠ v := by
    rintro rfl
    exact hne rfl
  have hd := hdist u hu v hv huv
  have hku := hwt u hu
  have hkv := hwt v hv
  -- counting identity
  have hid : (Finset.univ.filter (fun i => u i ≠ v i)).card
      + 2 * (Finset.univ.filter (fun i => u i = true ∧ v i = true)).card
      = (Finset.univ.filter (fun i => u i = true)).card
        + (Finset.univ.filter (fun i => v i = true)).card := by
    simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases u i <;> cases v i <;> simp
  have hsub : R ⊆ Finset.univ.filter (fun i => u i = true ∧ v i = true) := by
    intro i hi
    have h1 := hRA hi
    have h2 := hRB hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  have hc := Finset.card_le_card hsub
  rw [hR] at hc
  omega
