import OMAStatements.S_mo_286138

-- Problem: every group is a free group modulo a free normal subgroup (MathOverflow 286138)
-- Upstream: formal-conjectures statements/mo-286138.lean (declaration OMA.S_mo_286138.main)
-- Credit: @yhay81
-- F = FreeGroup G with the surjection FreeGroup.lift id; its kernel is free by the
-- Nielsen–Schreier theorem (Mathlib's subgroupIsFreeOfIsFree).

theorem OMA.solution : type_of% @OMA.S_mo_286138.main := by
  intro G _
  let φ : FreeGroup G →* G := FreeGroup.lift id
  have hφ : Function.Surjective φ := fun g => ⟨FreeGroup.of g, by simp [φ]⟩
  exact ⟨FreeGroup G, inferInstance, inferInstance, φ.ker, inferInstance,
    subgroupIsFreeOfIsFree φ.ker, ⟨QuotientGroup.quotientKerEquivOfSurjective φ hφ⟩⟩
