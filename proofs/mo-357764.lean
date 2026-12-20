import OMAStatements.S_mo_357764

theorem OMA.solution : type_of% @OMA.S_mo_357764.main := by
  intro f hf r
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · intro h
    obtain ⟨s, ⟨α, rfl, a, b, ha, hab, hb, hx, C, hC⟩, hs⟩ := lt_sSup_iff.mp h
    exact ⟨a, b, ⟨ha, hab, hb, α, C, hs, hC⟩, hx⟩
  · rintro ⟨a, b, ⟨ha, hab, hb, α, C, hr, hC⟩, hx⟩
    exact lt_of_lt_of_le hr (le_sSup ⟨α, rfl, a, b, ha, hab, hb, hx, C, hC⟩)
