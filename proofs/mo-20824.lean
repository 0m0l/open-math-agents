import OMAStatements.S_mo_20824

-- Credit: @mjkang-estrella

open OMA.S_mo_20824 in
theorem OMA.S_mo_20824.classify (R : Type) [CommRing R] (α β : R) :
    IsWt2Invariant α β ↔ (β = 4 * α ∧ 12 * α = 0) := by
  constructor
  · intro h
    -- test curve: all coefficients zero
    let W0 : WeierstrassCurve R := ⟨0, 0, 0, 0, 0⟩
    have h1 := h W0 ⟨1, 0, 1, 0⟩
    have h2 := h W0 ⟨1, 1, 0, 0⟩
    simp only [wt2, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      inv_one, Units.val_one, W0] at h1 h2
    have e3 : 3 * β = 0 := by linear_combination h2
    have e4 : β = 4 * α := by linear_combination -h1
    exact ⟨e4, by linear_combination e3 - 3 * e4⟩
  · rintro ⟨hb, h12⟩ W C
    subst hb
    simp only [wt2, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂]
    linear_combination (C.r * ((C.u⁻¹ : Rˣ) : R) ^ 2) * h12

theorem OMA.solution : type_of% @OMA.S_mo_20824.main := by
  refine ⟨OMA.S_mo_20824.classify, ?_, ?_, ?_⟩
  · intro α β h
    obtain ⟨hb, h12⟩ := (OMA.S_mo_20824.classify ℤ α β).1 h
    have : α = 0 := by omega
    exact ⟨this, by omega⟩
  · refine ⟨(OMA.S_mo_20824.classify (ZMod 3) 1 4).2 ⟨by decide, by decide⟩, ?_⟩
    intro W
    simp only [OMA.S_mo_20824.wt2, WeierstrassCurve.b₂]
    ring
  · refine ⟨⟨0, 1, 0, 0, 1⟩, ?_, ?_⟩
    · rw [WeierstrassCurve.isElliptic_iff]
      decide
    · decide
