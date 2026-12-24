import OMAStatements.S_mo_127744

theorem OMA.solution : type_of% @OMA.S_mo_127744.main := by
  intro G G' _ _ α₁ α₂
  dsimp only
  set H : Subgroup G :=
    { carrier := {h : G | α₁ h = α₂ h}
      mul_mem' := fun {a b} ha hb => by
        change α₁ (a * b) = α₂ (a * b)
        rw [map_mul, map_mul]
        exact congrArg₂ (· * ·) ha hb
      one_mem' := by
        change α₁ 1 = α₂ 1
        rw [map_one, map_one]
      inv_mem' := fun {a} ha => by
        change α₁ a⁻¹ = α₂ a⁻¹
        rw [map_inv, map_inv]
        exact congrArg Inv.inv ha }
  let f : G ⧸ H → G' :=
    Quotient.lift (fun g : G => α₁ g * (α₂ g)⁻¹) (by
      intro a b hab
      have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
      have heq : α₁ (a⁻¹ * b) = α₂ (a⁻¹ * b) := hmem
      rw [map_mul, map_inv, map_mul, map_inv] at heq
      have h1 : α₁ b = α₁ a * ((α₂ a)⁻¹ * α₂ b) := by
        rw [← heq, ← mul_assoc, mul_inv_cancel, one_mul]
      calc α₁ a * (α₂ a)⁻¹
          = α₁ a * ((α₂ a)⁻¹ * α₂ b) * (α₂ b)⁻¹ := by group
        _ = α₁ b * (α₂ b)⁻¹ := by rw [← h1])
  refine ⟨f, ?_, ?_, ?_⟩
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂' q₁ q₂ (fun a b hab => ?_) hq
    apply QuotientGroup.eq.mpr
    show α₁ (a⁻¹ * b) = α₂ (a⁻¹ * b)
    rw [map_mul, map_inv, map_mul, map_inv]
    have hmul : α₁ a * (α₂ a)⁻¹ = α₁ b * (α₂ b)⁻¹ := hab
    calc (α₁ a)⁻¹ * α₁ b
        = (α₁ a)⁻¹ * (α₁ b * (α₂ b)⁻¹) * α₂ b := by group
      _ = (α₁ a)⁻¹ * (α₁ a * (α₂ a)⁻¹) * α₂ b := by rw [← hmul]
      _ = (α₂ a)⁻¹ * α₂ b := by group
  · show f (QuotientGroup.mk 1) = 1
    simp [f]
  · intro g q
    refine Quotient.inductionOn' q (fun x => ?_)
    show f (QuotientGroup.mk (g * x)) = α₁ g * f (QuotientGroup.mk x) * (α₂ g)⁻¹
    simp only [f, QuotientGroup.mk, Quotient.lift_mk, map_mul, mul_inv_rev]
    group
