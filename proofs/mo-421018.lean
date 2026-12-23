import OMAStatements.S_mo_421018

theorem OMA.solution : type_of% @OMA.S_mo_421018.main := by
  intro 𝕜 E _ _ _ H1 H2 h21 A B A2 hB hA2 hsym hsurj v hv
  obtain ⟨vstar, hvstar⟩ := hv
  obtain ⟨w, hw⟩ := hsurj vstar
  have key : ∀ u : H2, inner 𝕜 (v - (B w : E)) (A2 u) = 0 := by
    intro u
    have h1 : inner 𝕜 vstar (A ⟨u, h21 u.property⟩) = inner 𝕜 (B w : E) (A2 u) := by
      rw [← hw, hA2 w, hA2 u, ← hB u]
      exact hsym (B w) (B u)
    rw [inner_sub_left, hvstar u, h1, sub_self]
  obtain ⟨u, hu⟩ := hsurj (v - (B w : E))
  have h0 := key u
  rw [hu, inner_self_eq_zero, sub_eq_zero] at h0
  rw [h0]
  exact (B w).property
