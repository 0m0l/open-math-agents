import OMAStatements.S_mo_91023
-- r is injective (kernel = image of δ = 0, via injective_iff_map_eq_zero); existence and
-- uniqueness of the restriction preimage follow from eq_vadd_iff_vsub_eq and vadd_vsub.
theorem OMA.solution : type_of% @OMA.S_mo_91023.main := by
  rintro E A B C _ _ _ _ S T U _ _ i δ r j ⟨e, he⟩ h₁ h₂ h₃ R R₀ h h' u
  have s : S := Classical.ofNonempty
  obtain ⟨a, ha⟩ := (h₃ _).1 (h' u s)
  refine ⟨a +ᵥ s, by simp [h, ha], fun t ht => (eq_vadd_iff_vsub_eq _ _ _).2 ((injective_iff_map_eq_zero r).2 (fun a ha => ?_) ?_)⟩
  · obtain ⟨⟨m, n⟩, rfl⟩ := (h₂ a).1 ha
    simpa [he] using h₁ (m • e) n
  rw [ha, ← ht, ← vadd_vsub (r (t -ᵥ s)) (R s), ← h, vsub_vadd]
