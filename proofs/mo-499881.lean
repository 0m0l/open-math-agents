import OMAStatements.S_mo_499881

open OMA.S_mo_499881

namespace OMA.P_mo_499881

open scoped TensorProduct

lemma exch_tmul {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (a : A) (b : B) (c : A) :
    (exchange (A := A) (B := B)) ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c) = (c ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] a := by
  rw [exchange, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  simp [reassoc, mirror]

lemma exch_exch {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (x : LeftSpace A B) : exchange (exchange x) = x := by
  have h : ((exchange (A := A) (B := B)).toLinearMap ∘ₗ (exchange (A := A) (B := B)).toLinearMap)
      = LinearMap.id := by
    apply TensorProduct.ext_threefold
    intro a b c
    simp [exch_tmul]
  exact LinearMap.congr_fun h x

lemma exch_map {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (f : A →ₗ[ℂ] A) (g : B →ₗ[ℂ] B) (x : LeftSpace A B) :
    exchange (TensorProduct.map (TensorProduct.map f g) f x)
      = TensorProduct.map (TensorProduct.map f g) f (exchange x) := by
  have h : ((exchange (A := A) (B := B)).toLinearMap ∘ₗ TensorProduct.map (TensorProduct.map f g) f)
      = TensorProduct.map (TensorProduct.map f g) f ∘ₗ (exchange (A := A) (B := B)).toLinearMap := by
    apply TensorProduct.ext_threefold
    intro a b c
    simp [exch_tmul]
  exact LinearMap.congr_fun h x

end OMA.P_mo_499881

open OMA.P_mo_499881 in
theorem OMA.solution : type_of% @OMA.S_mo_499881.main := by
  refine ⟨?_, ?_⟩
  · intro Γ A B M _ _ _ _ _ _ _ ρ τ σ h
    refine ⟨((exchange (A := A) (B := B)).toLinearMap ∘ₗ
      h.toLinearMap).intertwiningMap_of_isIntertwiningMap σ ((ρ.tprod τ).tprod ρ) ?_, ?_, ?_⟩
    · intro g v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        Representation.IntertwiningMap.coe_toLinearMap]
      rw [h.isIntertwining]
      simp only [Representation.tprod_apply]
      exact exch_map (A := A) (B := B) (ρ g) (τ g) (h v)
    · intro m
      rfl
    · intro m
      exact exch_exch _
  · refine ⟨fun a _ => (Complex.I ^ a) • LinearMap.mul' ℂ ℂ, ?_, ?_, 1, 0, ?_⟩
    · intro a b
      simp [LinearMap.mul'_apply]
    · intro a b z x y
      simp only [LinearMap.smul_apply, LinearMap.mul'_apply, smul_eq_mul]
      ring
    · simp only [LinearMap.smul_apply, LinearMap.mul'_apply, smul_eq_mul]
      norm_num
