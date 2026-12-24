import OMAStatements.S_mo_49026
theorem OMA.solution : type_of% @OMA.S_mo_49026.main := by
  intro G _ _ _
  constructor
  · rintro ⟨c, he, hc, hu, _⟩
    have hk (k : G) : k = 1 := by
      by_contra hn
      have H := he k 1 k⁻¹ k
      simp at H
      rw [hc k 1 k, hu, hu] at H
      simp [hn] at H
    exact ⟨fun a b => (hk a).trans (hk b).symm⟩
  · intro h
    exact ⟨fun _ _ _ => 1, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
      fun a b => by simp [h.elim a b], fun _ _ _ _ => rfl⟩
