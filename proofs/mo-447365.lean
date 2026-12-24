import OMAStatements.S_mo_447365
open scoped TensorProduct
open OMA.S_mo_447365
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447365.main) := by
  rintro ⟨G, _, _, _, _, _, _, V, W, _, _, _, _, ρV, ρW, _, hW, he⟩
  have hinv (f : Representation.IntertwiningMap (ρW.tprod ρV) (.trivial ℂ G ℂ)) (g : G) (w : W) (v : V) :
      f (ρW g w ⊗ₜ[ℂ] v) = f (w ⊗ₜ[ℂ] ρV g⁻¹ v) := by
    have h := congrArg (fun k : W ⊗[ℂ] V →ₗ[ℂ] ℂ => k (w ⊗ₜ[ℂ] ρV g⁻¹ v)) (f.isIntertwining' g)
    simpa [Representation.tprod] using h
  refine he.false
    { toFun := fun f =>
        { toLinearMap := (TensorProduct.curry f.toLinearMap).codRestrict _ fun w =>
            let ⟨H, hH⟩ := hW w
            ⟨H, fun g hg => by ext v; change f (w ⊗ₜ[ℂ] ρV g⁻¹ v) = f (w ⊗ₜ[ℂ] v); rw [← hinv f g w v, hH g hg]⟩
          isIntertwining' := fun g => by ext w v; exact hinv f g w v }
      invFun := fun f =>
        { toLinearMap := TensorProduct.lift ((contragredient ρV).toSubmodule.subtype.comp f.toLinearMap)
          isIntertwining' := fun g => by
            ext w v
            have h := congrArg (fun k : W →ₗ[ℂ] _ => (k w).1 (ρV g v)) (f.isIntertwining' g)
            change (f (ρW g w)).1 (ρV g v) = (f w).1 (ρV g⁻¹ (ρV g v)) at h
            simpa [← Module.End.mul_apply, ← map_mul] using h }
      left_inv := fun f => by ext w v; rfl
      right_inv := fun f => by ext w v; rfl
      map_add' := fun _ _ => by ext w v; rfl
      map_smul' := fun _ _ => by ext w v; rfl }
