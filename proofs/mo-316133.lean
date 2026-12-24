import OMAStatements.S_mo_316133

theorem OMA.solution : type_of% @OMA.S_mo_316133.main := by
  intro z _ D
  have hD : ∀ x, D x = (z - 1) * x := fun x => by simp only [D]; ring
  refine ⟨⟨fun h hz => ?_, fun hz => ?_⟩, fun hz x => ?_⟩
  · have h0 := h.1 (a₁ := 0) (a₂ := 1) (by rw [hD, hD, hz]; ring)
    exact zero_ne_one h0
  · have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    refine ⟨fun a b hab => ?_, fun y => ⟨y / (z - 1), ?_⟩⟩
    · rw [hD, hD] at hab
      exact mul_left_cancel₀ hz' hab
    · rw [hD]
      field_simp
  · rw [hD, hz]; ring
