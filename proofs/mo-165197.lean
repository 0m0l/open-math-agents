import OMAStatements.S_mo_165197

-- Problem: Why "non-linear similarity" is the same as equivalence of representations for connected Lie groups? (MathOverflow 165197)
-- Proves that orthogonal representations preserve the unit disk and unit sphere and act on both by homeomorphisms.

theorem OMA.solution : type_of% @OMA.S_mo_165197.main := by
  intro G _ V _ _ ρ
  have hD : ∀ (g : G) (v : V),
      v ∈ Metric.closedBall (0 : V) 1 ↔ ρ g v ∈ Metric.closedBall (0 : V) 1 := by
    intro g v
    simp [Metric.mem_closedBall, dist_zero_right]
  have hS : ∀ (g : G) (v : V),
      v ∈ Metric.sphere (0 : V) 1 ↔ ρ g v ∈ Metric.sphere (0 : V) 1 := by
    intro g v
    simp
  have hmul : ∀ (g h : G) (v : V), ρ (g * h) v = ρ g (ρ h v) := by
    intro g h v
    rw [map_mul]
    rfl
  have hone : ∀ v : V, ρ 1 v = v := by
    intro v
    rw [map_one]
    rfl
  let actD : G → Metric.closedBall (0 : V) 1 ≃ₜ Metric.closedBall (0 : V) 1 := fun g =>
    { toFun := fun x => ⟨ρ g x.1, (hD g x.1).mp x.2⟩
      invFun := fun x => ⟨ρ g⁻¹ x.1, (hD g⁻¹ x.1).mp x.2⟩
      left_inv := fun x => Subtype.ext (by dsimp only; rw [← hmul, inv_mul_cancel, hone])
      right_inv := fun x => Subtype.ext (by dsimp only; rw [← hmul, mul_inv_cancel, hone])
      continuous_toFun := ((ρ g).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((ρ g⁻¹).continuous.comp continuous_subtype_val).subtype_mk _ }
  let actS : G → Metric.sphere (0 : V) 1 ≃ₜ Metric.sphere (0 : V) 1 := fun g =>
    { toFun := fun x => ⟨ρ g x.1, (hS g x.1).mp x.2⟩
      invFun := fun x => ⟨ρ g⁻¹ x.1, (hS g⁻¹ x.1).mp x.2⟩
      left_inv := fun x => Subtype.ext (by dsimp only; rw [← hmul, inv_mul_cancel, hone])
      right_inv := fun x => Subtype.ext (by dsimp only; rw [← hmul, mul_inv_cancel, hone])
      continuous_toFun := ((ρ g).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((ρ g⁻¹).continuous.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨hD, hS,
    ⟨actD, fun _ _ => rfl, fun x => Subtype.ext (hone x.1),
      fun g h x => Subtype.ext (hmul g h x.1)⟩,
    ⟨actS, fun _ _ => rfl, fun x => Subtype.ext (hone x.1),
      fun g h x => Subtype.ext (hmul g h x.1)⟩⟩
