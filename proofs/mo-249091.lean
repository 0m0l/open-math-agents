import OMAStatements.S_mo_249091

open OMA.S_mo_249091

theorem OMA.solution : type_of% @OMA.S_mo_249091.main := by
  constructor
  · intro G _ σ _
    have rel (x y : G) : QuotientGroup.leftRel (fixedSubgroup σ) x y ↔
        x * (σ x)⁻¹ = y * (σ y)⁻¹ := by
      rw [QuotientGroup.leftRel_apply]
      change σ (x⁻¹ * y) = x⁻¹ * y ↔ _
      rw [map_mul, map_inv, eq_inv_mul_iff_mul_eq, ← mul_assoc, eq_mul_inv_iff_mul_eq]
    let ι : (G ⧸ fixedSubgroup σ) → G :=
      Quotient.lift (fun x : G => x * (σ x)⁻¹) (fun x y => (rel x y).mp)
    refine ⟨ι, fun _ => rfl, ?_, ?_⟩
    · intro a b
      refine QuotientGroup.induction_on a fun x => ?_
      refine QuotientGroup.induction_on b fun y => ?_
      exact fun h => Quotient.sound ((rel x y).mpr h)
    · intro h g
      change h * g * (σ (h * g))⁻¹ = h * (g * (σ g)⁻¹) * (σ h)⁻¹
      simp only [map_mul, mul_inv_rev, mul_assoc]
  · intro G _ _ σ hl hr h
    apply isometry_iff_dist_eq.mpr
    intro x y
    exact (hr (σ h)⁻¹ (h * x) (h * y)).trans (hl h x y)
