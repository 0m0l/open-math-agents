import OMAStatements.S_arxiv_2512_18243

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_18243.main := by
  intro d hd C R S height hray hterminal hsingular w hw hw_height u hu hle
  obtain ⟨a, ha, rfl⟩ := hle
  have hu_height : 1 < height u := by
    apply lt_of_not_ge
    intro hu_le
    have hu_singular := hsingular hu
    apply hu_singular.2
    rw [← hterminal]
    exact ⟨hu_singular.1, hu_le⟩
  have ha_height : height a < 1 := by
    rw [map_add] at hw_height
    linarith
  have ha_low : a ∈ {0} ∪ R := by
    rw [← hterminal]
    exact ⟨ha, ha_height.le⟩
  rcases ha_low with ha_zero | ha_ray
  · rw [Set.mem_singleton_iff.mp ha_zero, add_zero]
  · exact (ne_of_lt ha_height (hray a ha_ray)).elim
