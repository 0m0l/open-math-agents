import OMAStatements.S_mo_240195

open scoped TensorProduct InnerProductSpace
open UniformSpace

theorem OMA.solution : type_of% @OMA.S_mo_240195.main := by
  intro G H K _ _ _ _ _ _ _ ρ π
  dsimp only
  let i : H ⊗[ℂ] K →ₗ[ℂ] Completion (H ⊗[ℂ] K) := Completion.toComplₗᵢ.toLinearMap
  have hi_dense : DenseRange i := Completion.denseRange_coe
  let e : G → (H ⊗[ℂ] K) ≃ₗᵢ[ℂ] (H ⊗[ℂ] K) := fun g =>
    TensorProduct.congrIsometry (ρ g) (π g)
  let op : G → Completion (H ⊗[ℂ] K) ≃ₗᵢ[ℂ] Completion (H ⊗[ℂ] K) := fun g =>
    (e g).toLinearEquiv.extendOfIsometry i i hi_dense hi_dense fun u => by
      simp [i, Completion.norm_coe]
  have hop_coe : ∀ g (u : H ⊗[ℂ] K), op g (↑u) = ↑(e g u) := fun g u =>
    LinearEquiv.extendOfIsometry_eq (e g).toLinearEquiv i i hi_dense hi_dense _ u
  let τ : G →* (Completion (H ⊗[ℂ] K) ≃ₗᵢ[ℂ] Completion (H ⊗[ℂ] K)) :=
    { toFun := op
      map_one' := by
        ext z
        refine Completion.induction_on z ?_ ?_
        · exact isClosed_eq (op 1).continuous continuous_id
        · intro u
          rw [hop_coe 1 u]
          simp only [LinearIsometryEquiv.coe_one, id_eq]
          congr 1
          induction u using TensorProduct.induction_on with
          | zero => simp
          | tmul x y => simp [e]; rfl
          | add u v hu hv => simp [hu, hv]
      map_mul' := fun g h => by
        ext z
        refine Completion.induction_on z ?_ ?_
        · exact isClosed_eq (op (g * h)).continuous (op g * op h).continuous
        · intro u
          change op (g * h) (↑u) = op g (op h (↑u))
          rw [hop_coe (g * h) u, hop_coe h u, hop_coe g (e h u)]
          congr 1
          induction u using TensorProduct.induction_on with
          | zero => simp
          | tmul x y => simp [e]; rfl
          | add u v hu hv => simp [hu, hv] }
  refine ⟨τ, ?_, ?_⟩
  · intro g x y
    exact hop_coe g (x ⊗ₜ[ℂ] y)
  · intro U _ hMaps g
    refine ⟨⟨hMaps g, (τ g).injective.injOn, ?_⟩, ?_⟩
    · intro u hu
      refine ⟨τ g⁻¹ u, hMaps g⁻¹ hu, ?_⟩
      change (τ g * τ g⁻¹) u = u
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    · intro x _ y _
      exact (τ g).inner_map_map x y
