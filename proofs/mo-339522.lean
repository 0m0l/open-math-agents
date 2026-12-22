import OMAStatements.S_mo_339522

open OMA.S_mo_339522

namespace OMA.P_mo_339522

theorem step₁ : DiskShelling [leftDigon, upper]
    [forward .leftLower, forward .rightUpper, backward .outerUpper] := by
  refine DiskShelling.attach (before := []) (arc := [forward .leftUpper])
    (after := [forward .rightUpper, backward .outerUpper])
    (fs := [upper]) (forward .leftLower) ?_ ?_ ?_ ?_ ?_ ?_
  · exact DiskShelling.single upper (by unfold SimplePolygon; decide)
  · decide
  · decide
  · intro f hf
    simp only [List.mem_singleton] at hf
    subst f
    decide
  · unfold SimplePolygon
    decide
  · unfold SimplePolygon
    decide

theorem step₂ : DiskShelling [rightDigon, leftDigon, upper]
    [forward .leftLower, forward .rightLower, backward .outerUpper] := by
  refine DiskShelling.attach (before := [forward .leftLower]) (arc := [forward .rightUpper])
    (after := [backward .outerUpper]) (fs := [leftDigon, upper])
    (forward .rightLower) step₁ ?_ ?_ ?_ ?_ ?_
  · decide
  · decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  · unfold SimplePolygon
    decide
  · unfold SimplePolygon
    decide

theorem shell : DiskShelling faces outerBoundary := by
  refine DiskShelling.attach (before := []) (arc := [forward .leftLower, forward .rightLower])
    (after := [backward .outerUpper]) (fs := [rightDigon, leftDigon, upper])
    (forward .outerLower) step₂ ?_ ?_ ?_ ?_ ?_
  · decide
  · decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  · unfold SimplePolygon
    decide
  · unfold SimplePolygon
    decide

end OMA.P_mo_339522

theorem OMA.solution : type_of% @OMA.S_mo_339522.main := by
  refine ⟨OMA.P_mo_339522.shell, ?_, ?_⟩
  · intro v
    cases v <;> decide
  · intro α h
    obtain ⟨w, r, hw, hr⟩ := h
    have hf : ∀ f ∈ faces, (boundaryWord w f).length = r.length := by
      intro f hm
      rcases hr f hm with h | h
      · exact h.perm.length_eq.symm
      · simpa [inverseWord] using h.perm.length_eq.symm
    have hU := hf upper (by simp [faces])
    have hL := hf lower (by simp [faces])
    have hD₁ := hf leftDigon (by simp [faces])
    have hD₂ := hf rightDigon (by simp [faces])
    simp [boundaryWord, upper, forward, backward, inverseWord] at hU
    simp [boundaryWord, lower, forward, backward, inverseWord] at hL
    simp [boundaryWord, leftDigon, forward, backward, inverseWord] at hD₁
    simp [boundaryWord, rightDigon, forward, backward, inverseWord] at hD₂
    have hp := List.length_pos_of_ne_nil (hw Edge.outerUpper)
    omega
