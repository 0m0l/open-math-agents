import OMAStatements.S_mo_215363

theorem OMA.solution : type_of% @OMA.S_mo_215363.main := by
  intro V _ _ _ _ _ _ _ κ h
  obtain ⟨D, hD, hκ⟩ := h
  have key : ∀ v : V, ∃ u : ℕ → D, Filter.Tendsto (fun n => (u n : V)) Filter.atTop (nhds v) := by
    intro v
    obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.mp (hD v)
    exact ⟨fun n => ⟨u n, hu n⟩, hl⟩
  choose f hf using key
  have inj : Function.Injective f := fun a b h =>
    tendsto_nhds_unique (hf a) (by rw [h]; exact hf b)
  calc Cardinal.mk V ≤ Cardinal.mk (ℕ → D) := Cardinal.mk_le_of_injective inj
    _ = (Cardinal.mk D) ^ Cardinal.aleph0 := by simp
    _ ≤ κ ^ Cardinal.aleph0 := Cardinal.power_le_power_right hκ
