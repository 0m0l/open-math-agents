import OMAStatements.S_mo_262979
/-- Diagram chase: Čech differences of local primitives, exactness, and injectivity of r'. -/
theorem OMA.solution : type_of% @OMA.S_mo_262979.main := by
  intro G L P Q G' L' P' _ _ _ _ _ _ _ r d e r' d' D D₀ D₁ h1 h2 h3 hinj hr hd
  refine ⟨?_, ?_⟩
  · intro a l hl
    refine ⟨(h2 (d l)).2 ⟨l, rfl⟩, ?_, ?_, ?_⟩
    · rw [hd, hl]; exact (h3 _).2 ⟨a, rfl⟩
    · intro m hm
      exact ⟨l - m, by rw [map_sub, hl, hm, sub_self], by rw [map_sub]⟩
    · constructor
      · rintro ⟨b, hb0, hb⟩
        obtain ⟨s, hs⟩ := (h1 (l - b)).1 (by rw [map_sub, hb, sub_self])
        refine ⟨s, hinj ?_⟩
        rw [← hr, hs, map_sub, hl, hb0, sub_zero]
      · rintro ⟨s, hs⟩
        refine ⟨l - r s, ?_, ?_⟩
        · rw [map_sub, hr, hs, hl, sub_self]
        · rw [map_sub, (h1 (r s)).2 ⟨s, rfl⟩, sub_zero]
  · intro p hp hD
    obtain ⟨l, rfl⟩ := (h2 p).1 hp
    rw [hd] at hD
    obtain ⟨a, ha⟩ := (h3 _).1 hD
    exact ⟨a, l, ha.symm, rfl⟩
