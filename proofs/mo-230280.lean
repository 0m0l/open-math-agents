import OMAStatements.S_mo_230280
import Mathlib

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace MO230280

open OMA.S_mo_230280

/-! ### Part 1: Basic properties of `dualBaseChange` -/

lemma dualBaseChange_tmul_tmul {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] (s s' : S) (φ : M →ₗ[R] R) (m : M) :
    dualBaseChange R S M (s ⊗ₜ[R] φ) (s' ⊗ₜ[R] m) = s * s' * algebraMap R S (φ m) := by
  simp only [dualBaseChange, TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.lsmul_apply, LinearMap.smul_apply, LinearMap.llcomp_apply,
    LinearMap.baseChangeHom_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.AlgebraTensorModule.rid_tmul, smul_eq_mul, Algebra.smul_def]
  ring

lemma dualBaseChange_eq_comp_isBaseChange {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] :
    let eR : (S ⊗[R] M →ₗ[S] S ⊗[R] R) ≃ₗ[S] (S ⊗[R] M →ₗ[S] S) :=
      LinearEquiv.arrowCongr (LinearEquiv.refl S (S ⊗[R] M))
        (TensorProduct.AlgebraTensorModule.rid R S S)
    dualBaseChange R S M =
      eR.toLinearMap.comp
        (TensorProduct.AlgebraTensorModule.lift
          { toFun := fun s =>
              ((LinearMap.lsmul S (S ⊗[R] M →ₗ[S] S ⊗[R] R) s).restrictScalars R).comp
                (LinearMap.baseChangeHom R S M R)
            map_add' := fun s₁ s₂ => LinearMap.ext fun _ => add_smul s₁ s₂ _
            map_smul' := fun c s => LinearMap.ext fun _ => mul_smul c s _ }) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s φ
  apply TensorProduct.AlgebraTensorModule.ext
  intro s' m
  simp [dualBaseChange_tmul_tmul, Algebra.smul_def]
  ring

lemma dualBaseChange_bijective_of_isBaseChange {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M]
    (hbc : IsBaseChange S (LinearMap.baseChangeHom R S M R)) :
    Function.Bijective (dualBaseChange R S M) := by
  let eR : (S ⊗[R] M →ₗ[S] S ⊗[R] R) ≃ₗ[S] (S ⊗[R] M →ₗ[S] S) :=
    LinearEquiv.arrowCongr (LinearEquiv.refl S (S ⊗[R] M))
      (TensorProduct.AlgebraTensorModule.rid R S S)
  have hcomp : dualBaseChange R S M = eR.toLinearMap.comp hbc.equiv.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s φ
    apply TensorProduct.AlgebraTensorModule.ext
    intro s' m
    simp [eR, hbc.equiv_tmul, dualBaseChange_tmul_tmul, Algebra.smul_def]
    ring
  rw [hcomp]
  exact eR.bijective.comp hbc.equiv.bijective

lemma dualBaseChange_bijective_of_free {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) :
    Function.Bijective (dualBaseChange R S (Fin n → R)) :=
  dualBaseChange_bijective_of_isBaseChange (Module.isBaseChange_map_of_finite_free R S (Fin n))

lemma dualBaseChange_bijective_of_flat {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [AddCommGroup M] [Module R M] [Module.FinitePresentation R M] :
    Function.Bijective (dualBaseChange R S M) :=
  dualBaseChange_bijective_of_isBaseChange (Module.FinitePresentation.isBaseChange_map R M R S)

lemma dualBaseChange_natural {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    (LinearMap.lcomp S S (f.baseChange S)).comp (dualBaseChange R S N) =
      (dualBaseChange R S M).comp ((LinearMap.lcomp R R f).baseChange S) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s φ
  apply TensorProduct.AlgebraTensorModule.ext
  intro s' m
  simp [dualBaseChange_tmul_tmul]

/-- Composition compatibility of `dualBaseChange` along a tower `R → S → T`. -/
lemma dualBaseChange_comp_tower {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [AddCommGroup M] [Module R M] :
    let eL : T ⊗[S] (S ⊗[R] (M →ₗ[R] R)) ≃ₗ[T] T ⊗[R] (M →ₗ[R] R) :=
      TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T (M →ₗ[R] R)
    let eM : T ⊗[S] (S ⊗[R] M) ≃ₗ[T] T ⊗[R] M :=
      TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T M
    let eR : (T ⊗[R] M →ₗ[T] T) ≃ₗ[T] (T ⊗[S] (S ⊗[R] M) →ₗ[T] T) :=
      LinearEquiv.arrowCongr eM.symm (LinearEquiv.refl T T)
    eR.toLinearMap.comp ((dualBaseChange R T M).comp eL.toLinearMap) =
      (dualBaseChange S T (S ⊗[R] M)).comp ((dualBaseChange R S M).baseChange T) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro t x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [TensorProduct.tmul_add, map_add]
    rw [hx₁, hx₂]
  | tmul s φ =>
    apply TensorProduct.AlgebraTensorModule.ext
    intro t' y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [TensorProduct.tmul_add, map_add]
      rw [hy₁, hy₂]
    | tmul s' m =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.arrowCongr_apply, LinearEquiv.refl_apply, LinearEquiv.symm_symm,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        LinearMap.baseChange_tmul, dualBaseChange_tmul_tmul, Algebra.smul_def,
        IsScalarTower.algebraMap_apply R S T, map_mul]
      ring

/-- Transport of `dualBaseChange` along ring equivalences `eR : R₁ ≃+* R₂`, `eS : S₁ ≃+* S₂`
compatible with the algebra maps and an additive equivalence `eM : M₁ ≃+ M₂`
semilinear over `eR`. -/
lemma dualBaseChange_surjective_iff_of_equiv {R₁ S₁ M₁ R₂ S₂ M₂ : Type*}
    [CommRing R₁] [CommRing S₁] [Algebra R₁ S₁] [AddCommGroup M₁] [Module R₁ M₁]
    [CommRing R₂] [CommRing S₂] [Algebra R₂ S₂] [AddCommGroup M₂] [Module R₂ M₂]
    (eR : R₁ ≃+* R₂) (eS : S₁ ≃+* S₂)
    (hRS : ∀ r : R₁, eS (algebraMap R₁ S₁ r) = algebraMap R₂ S₂ (eR r))
    (eM : M₁ ≃+ M₂) (hM : ∀ (r : R₁) (m : M₁), eM (r • m) = eR r • eM m) :
    (Function.Surjective (dualBaseChange R₁ S₁ M₁) ↔
      Function.Surjective (dualBaseChange R₂ S₂ M₂)) ∧
    (Function.Bijective (dualBaseChange R₁ S₁ M₁) ↔
      Function.Bijective (dualBaseChange R₂ S₂ M₂)) := by
  have hRS' : ∀ r₂ : R₂, eS.symm (algebraMap R₂ S₂ r₂) = algebraMap R₁ S₁ (eR.symm r₂) := by
    intro r₂; apply eS.injective; simp [hRS]
  have hM' : ∀ (r₂ : R₂) (m₂ : M₂), eM.symm (r₂ • m₂) = eR.symm r₂ • eM.symm m₂ := by
    intro r₂ m₂; apply eM.injective; simp [hM]
  let eD : (M₁ →ₗ[R₁] R₁) ≃+ (M₂ →ₗ[R₂] R₂) :=
    { toFun := fun φ =>
        { toFun := fun m₂ => eR (φ (eM.symm m₂))
          map_add' := fun x y => by simp
          map_smul' := fun r₂ x => by simp [hM'] }
      invFun := fun ψ =>
        { toFun := fun m₁ => eR.symm (ψ (eM m₁))
          map_add' := fun x y => by simp
          map_smul' := fun r₁ x => by simp [hM] }
      left_inv := fun φ => LinearMap.ext fun m => by simp
      right_inv := fun ψ => LinearMap.ext fun m => by simp
      map_add' := fun φ₁ φ₂ => LinearMap.ext fun m => by simp }
  have hD : ∀ (r : R₁) (φ : M₁ →ₗ[R₁] R₁), eD (r • φ) = eR r • eD φ := by
    intro r φ; ext m₂; simp [eD]
  have hD' : ∀ (r₂ : R₂) (ψ : M₂ →ₗ[R₂] R₂), eD.symm (r₂ • ψ) = eR.symm r₂ • eD.symm ψ := by
    intro r₂ ψ; ext m₁; simp [eD]
  let _ : Module R₁ (S₂ ⊗[R₂] M₂) := Module.compHom (S₂ ⊗[R₂] M₂) eR.toRingHom
  let _ : Module R₂ (S₁ ⊗[R₁] M₁) := Module.compHom (S₁ ⊗[R₁] M₁) eR.symm.toRingHom
  let _ : Module R₁ (S₂ ⊗[R₂] (M₂ →ₗ[R₂] R₂)) :=
    Module.compHom (S₂ ⊗[R₂] (M₂ →ₗ[R₂] R₂)) eR.toRingHom
  let _ : Module R₂ (S₁ ⊗[R₁] (M₁ →ₗ[R₁] R₁)) :=
    Module.compHom (S₁ ⊗[R₁] (M₁ →ₗ[R₁] R₁)) eR.symm.toRingHom
  let eM_bc : (S₁ ⊗[R₁] M₁) ≃+ (S₂ ⊗[R₂] M₂) :=
    { toFun := TensorProduct.lift
        ({ toFun := fun s₁ =>
            ({ toFun := fun m₁ => eS s₁ ⊗ₜ[R₂] eM m₁
               map_add' := fun x y => by simp [TensorProduct.tmul_add]
               map_smul' := fun r₁ x => by
                 change eS s₁ ⊗ₜ[R₂] eM (r₁ • x) = eR r₁ • (eS s₁ ⊗ₜ[R₂] eM x)
                 rw [hM, TensorProduct.tmul_smul] } : M₁ →ₗ[R₁] (S₂ ⊗[R₂] M₂))
           map_add' := fun s s' => LinearMap.ext fun m => by simp [TensorProduct.add_tmul]
           map_smul' := fun r s => LinearMap.ext fun m => by
             change eS (r • s) ⊗ₜ[R₂] eM m = eR r • (eS s ⊗ₜ[R₂] eM m)
             rw [Algebra.smul_def, map_mul, hRS, ← Algebra.smul_def, TensorProduct.smul_tmul'] } :
           S₁ →ₗ[R₁] M₁ →ₗ[R₁] (S₂ ⊗[R₂] M₂))
      invFun := TensorProduct.lift
        ({ toFun := fun s₂ =>
            ({ toFun := fun m₂ => eS.symm s₂ ⊗ₜ[R₁] eM.symm m₂
               map_add' := fun x y => by simp [TensorProduct.tmul_add]
               map_smul' := fun r₂ x => by
                 change eS.symm s₂ ⊗ₜ[R₁] eM.symm (r₂ • x) =
                   eR.symm r₂ • (eS.symm s₂ ⊗ₜ[R₁] eM.symm x)
                 rw [hM', TensorProduct.tmul_smul] } : M₂ →ₗ[R₂] (S₁ ⊗[R₁] M₁))
           map_add' := fun s s' => LinearMap.ext fun m => by simp [TensorProduct.add_tmul]
           map_smul' := fun r s => LinearMap.ext fun m => by
             change eS.symm (r • s) ⊗ₜ[R₁] eM.symm m = eR.symm r • (eS.symm s ⊗ₜ[R₁] eM.symm m)
             rw [Algebra.smul_def, map_mul, hRS', ← Algebra.smul_def, TensorProduct.smul_tmul'] } :
           S₂ →ₗ[R₂] M₂ →ₗ[R₂] (S₁ ⊗[R₁] M₁))
      left_inv := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul s m => simp
        | add x y hx hy => simp [hx, hy]
      right_inv := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul s m => simp
        | add x y hx hy => simp [hx, hy]
      map_add' := map_add _ }
  have hM_bc : ∀ (s : S₁) (z : S₁ ⊗[R₁] M₁), eM_bc (s • z) = eS s • eM_bc z := by
    intro s z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul s' m =>
      change (eS (s * s')) ⊗ₜ[R₂] eM m = eS s • (eS s' ⊗ₜ[R₂] eM m)
      rw [map_mul, TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy => simp only [smul_add, map_add] at hx hy ⊢; rw [hx, hy]
  have hM_bc' : ∀ (s₂ : S₂) (z₂ : S₂ ⊗[R₂] M₂),
      eM_bc.symm (s₂ • z₂) = eS.symm s₂ • eM_bc.symm z₂ := by
    intro s₂ z₂; apply eM_bc.injective; simp [hM_bc]
  let eL : (S₁ ⊗[R₁] (M₁ →ₗ[R₁] R₁)) ≃+ (S₂ ⊗[R₂] (M₂ →ₗ[R₂] R₂)) :=
    { toFun := TensorProduct.lift
        ({ toFun := fun s₁ =>
            ({ toFun := fun φ => eS s₁ ⊗ₜ[R₂] eD φ
               map_add' := fun x y => by simp [TensorProduct.tmul_add]
               map_smul' := fun r₁ x => by
                 change eS s₁ ⊗ₜ[R₂] eD (r₁ • x) = eR r₁ • (eS s₁ ⊗ₜ[R₂] eD x)
                 rw [hD, TensorProduct.tmul_smul] } :
                 (M₁ →ₗ[R₁] R₁) →ₗ[R₁] (S₂ ⊗[R₂] (M₂ →ₗ[R₂] R₂)))
           map_add' := fun s s' => LinearMap.ext fun φ => by simp [TensorProduct.add_tmul]
           map_smul' := fun r s => LinearMap.ext fun φ => by
             change eS (r • s) ⊗ₜ[R₂] eD φ = eR r • (eS s ⊗ₜ[R₂] eD φ)
             rw [Algebra.smul_def, map_mul, hRS, ← Algebra.smul_def, TensorProduct.smul_tmul'] } :
           S₁ →ₗ[R₁] (M₁ →ₗ[R₁] R₁) →ₗ[R₁] (S₂ ⊗[R₂] (M₂ →ₗ[R₂] R₂)))
      invFun := TensorProduct.lift
        ({ toFun := fun s₂ =>
            ({ toFun := fun ψ => eS.symm s₂ ⊗ₜ[R₁] eD.symm ψ
               map_add' := fun x y => by simp [TensorProduct.tmul_add]
               map_smul' := fun r₂ x => by
                 change eS.symm s₂ ⊗ₜ[R₁] eD.symm (r₂ • x) =
                   eR.symm r₂ • (eS.symm s₂ ⊗ₜ[R₁] eD.symm x)
                 rw [hD', TensorProduct.tmul_smul] } :
                 (M₂ →ₗ[R₂] R₂) →ₗ[R₂] (S₁ ⊗[R₁] (M₁ →ₗ[R₁] R₁)))
           map_add' := fun s s' => LinearMap.ext fun ψ => by simp [TensorProduct.add_tmul]
           map_smul' := fun r s => LinearMap.ext fun ψ => by
             change eS.symm (r • s) ⊗ₜ[R₁] eD.symm ψ = eR.symm r • (eS.symm s ⊗ₜ[R₁] eD.symm ψ)
             rw [Algebra.smul_def, map_mul, hRS', ← Algebra.smul_def, TensorProduct.smul_tmul'] } :
           S₂ →ₗ[R₂] (M₂ →ₗ[R₂] R₂) →ₗ[R₂] (S₁ ⊗[R₁] (M₁ →ₗ[R₁] R₁)))
      left_inv := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul s φ => simp
        | add x y hx hy => simp [hx, hy]
      right_inv := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul s ψ => simp
        | add x y hx hy => simp [hx, hy]
      map_add' := map_add _ }
  let eOut : (S₁ ⊗[R₁] M₁ →ₗ[S₁] S₁) ≃ (S₂ ⊗[R₂] M₂ →ₗ[S₂] S₂) :=
    { toFun := fun f =>
        { toFun := fun z₂ => eS (f (eM_bc.symm z₂))
          map_add' := fun x y => by simp
          map_smul' := fun s₂ x => by simp [hM_bc'] }
      invFun := fun g =>
        { toFun := fun z₁ => eS.symm (g (eM_bc z₁))
          map_add' := fun x y => by simp
          map_smul' := fun s₁ x => by simp [hM_bc] }
      left_inv := fun f => LinearMap.ext fun z => by simp
      right_inv := fun g => LinearMap.ext fun z => by simp }
  have hsq : ∀ z, eOut (dualBaseChange R₁ S₁ M₁ z) = dualBaseChange R₂ S₂ M₂ (eL z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
      apply LinearMap.ext; intro w; simp [eOut]
    | add x y hx hy =>
      apply LinearMap.ext; intro w
      have hx' := LinearMap.congr_fun hx w
      have hy' := LinearMap.congr_fun hy w
      simp only [map_add] at hx' hy' ⊢
      change eS (dualBaseChange R₁ S₁ M₁ x (eM_bc.symm w) +
        dualBaseChange R₁ S₁ M₁ y (eM_bc.symm w)) = _
      rw [map_add]
      exact congrArg₂ (· + ·) hx' hy'
    | tmul s φ =>
      apply TensorProduct.AlgebraTensorModule.ext
      intro s₂ m₂
      change eS (dualBaseChange R₁ S₁ M₁ (s ⊗ₜ[R₁] φ) (eS.symm s₂ ⊗ₜ[R₁] eM.symm m₂)) =
        dualBaseChange R₂ S₂ M₂ (eS s ⊗ₜ[R₂] eD φ) (s₂ ⊗ₜ[R₂] m₂)
      rw [dualBaseChange_tmul_tmul, dualBaseChange_tmul_tmul]
      simp [eD, hRS]
  have hfn : (eOut ∘ dualBaseChange R₁ S₁ M₁) = (dualBaseChange R₂ S₂ M₂ ∘ eL) := funext hsq
  constructor
  · constructor
    · intro hsurj
      have h1 : Function.Surjective (eOut ∘ dualBaseChange R₁ S₁ M₁) :=
        eOut.surjective.comp hsurj
      rw [hfn] at h1
      exact Function.Surjective.of_comp h1
    · intro hsurj
      have h1 : Function.Surjective (dualBaseChange R₂ S₂ M₂ ∘ eL) :=
        hsurj.comp eL.surjective
      rw [← hfn] at h1
      exact (Function.Surjective.of_comp_iff' eOut.bijective _).mp h1
  · constructor
    · intro hbij
      have h1 : Function.Bijective (eOut ∘ dualBaseChange R₁ S₁ M₁) :=
        eOut.bijective.comp hbij
      rw [hfn] at h1
      exact (Function.Bijective.of_comp_iff _ eL.bijective).mp h1
    · intro hbij
      have h1 : Function.Bijective (dualBaseChange R₂ S₂ M₂ ∘ eL) :=
        hbij.comp eL.bijective
      rw [← hfn] at h1
      exact (Function.Bijective.of_comp_iff' eOut.bijective _).mp h1

/-! ### Part 2: Flatness exactness & Local Criterion for Flatness -/

lemma lsmul_tensor_range {A F : Type*} [CommRing A] [AddCommGroup F] [Module A F]
    (J : Ideal A) :
    LinearMap.range (TensorProduct.lift ((LinearMap.lsmul A F).comp J.subtype)) =
      J • (⊤ : Submodule A F) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      simpa using Submodule.smul_mem_smul a.2 (Submodule.mem_top : x ∈ (⊤ : Submodule A F))
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · rw [Submodule.smul_le]
    intro a ha x _
    exact ⟨⟨a, ha⟩ ⊗ₜ[A] x, by simp⟩

lemma flat_quotient_iff_inter_smul_le {A F : Type*} [CommRing A] [AddCommGroup F] [Module A F]
    [Module.Flat A F] (I : Submodule A F) :
    Module.Flat A (F ⧸ I) ↔ ∀ J : Ideal A, I ⊓ (J • (⊤ : Submodule A F)) ≤ J • I := by
  have hcomm (J : Ideal A) :
      I.mkQ.comp (TensorProduct.lift ((LinearMap.lsmul A F).comp J.subtype)) =
        (TensorProduct.lift ((LinearMap.lsmul A (F ⧸ I)).comp J.subtype)).comp
          (I.mkQ.lTensor J) := by
    ext a x; simp
  have hsub (J : Ideal A) :
      (TensorProduct.lift ((LinearMap.lsmul A F).comp J.subtype)).comp (I.subtype.lTensor J) =
        I.subtype.comp (TensorProduct.lift ((LinearMap.lsmul A I).comp J.subtype)) := by
    ext a x; simp
  have hrangeI (J : Ideal A) :
      LinearMap.range ((TensorProduct.lift ((LinearMap.lsmul A F).comp J.subtype)).comp
        (I.subtype.lTensor J)) = J • I := by
    rw [hsub, LinearMap.range_comp, lsmul_tensor_range]
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro a ha y _
        exact Submodule.smul_mem_smul ha y.2
      · intro y z hy hz
        exact Submodule.add_mem _ hy hz
    · rw [Submodule.smul_le]
      intro a ha x hx
      exact ⟨a • ⟨x, hx⟩, Submodule.smul_mem_smul ha Submodule.mem_top, rfl⟩
  have hex0 : Function.Exact I.subtype I.mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype]
  have hex (J : Ideal A) : Function.Exact (I.subtype.lTensor J) (I.mkQ.lTensor J) :=
    lTensor_exact J hex0 I.mkQ_surjective
  constructor
  · intro hQ J x ⟨hxI, hxJF⟩
    have hQ_inj : Function.Injective
        (TensorProduct.lift ((LinearMap.lsmul A (F ⧸ I)).comp J.subtype)) := by
      have := Module.Flat.iff_rTensor_injective'.mp hQ J
      have heq : TensorProduct.lift ((LinearMap.lsmul A (F ⧸ I)).comp J.subtype) =
          (TensorProduct.lid A (F ⧸ I)).toLinearMap.comp (J.subtype.rTensor (F ⧸ I)) := by
        ext a q; simp
      rw [heq]
      exact (TensorProduct.lid A (F ⧸ I)).injective.comp this
    rw [← lsmul_tensor_range J] at hxJF
    obtain ⟨u, rfl⟩ := hxJF
    have hu0 : I.mkQ.lTensor J u = 0 := by
      apply hQ_inj
      rw [map_zero, ← LinearMap.comp_apply, ← hcomm, LinearMap.comp_apply]
      exact (Submodule.Quotient.mk_eq_zero I).mpr hxI
    obtain ⟨v, rfl⟩ := (hex J u).mp hu0
    rw [← hrangeI J]
    exact ⟨v, rfl⟩
  · intro h
    rw [Module.Flat.iff_rTensor_injective']
    intro J
    have heqQ : TensorProduct.lift ((LinearMap.lsmul A (F ⧸ I)).comp J.subtype) =
        (TensorProduct.lid A (F ⧸ I)).toLinearMap.comp (J.subtype.rTensor (F ⧸ I)) := by
      ext a q; simp
    have hF_inj : Function.Injective
        (TensorProduct.lift ((LinearMap.lsmul A F).comp J.subtype)) := by
      have heqF : TensorProduct.lift ((LinearMap.lsmul A F).comp J.subtype) =
          (TensorProduct.lid A F).toLinearMap.comp (J.subtype.rTensor F) := by
        ext a q; simp
      rw [heqF]
      exact (TensorProduct.lid A F).injective.comp
        (Module.Flat.iff_rTensor_injective'.mp ‹Module.Flat A F› J)
    suffices hQ : Function.Injective
        (TensorProduct.lift ((LinearMap.lsmul A (F ⧸ I)).comp J.subtype)) by
      rw [heqQ] at hQ
      exact Function.Injective.of_comp hQ
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨u, rfl⟩ := LinearMap.lTensor_surjective J I.mkQ_surjective z
    have hmemI : TensorProduct.lift ((LinearMap.lsmul A F).comp J.subtype) u ∈ I := by
      rw [← Submodule.Quotient.mk_eq_zero I]
      change (I.mkQ.comp (TensorProduct.lift ((LinearMap.lsmul A F).comp J.subtype))) u = 0
      rw [hcomm, LinearMap.comp_apply, hz]
    have hmemJI : TensorProduct.lift ((LinearMap.lsmul A F).comp J.subtype) u ∈ J • I :=
      h J ⟨hmemI, by rw [← lsmul_tensor_range J]; exact ⟨u, rfl⟩⟩
    rw [← hrangeI J] at hmemJI
    obtain ⟨v, hv⟩ := hmemJI
    have hu : I.subtype.lTensor J v = u := hF_inj hv
    rw [← hu]
    exact (hex J _).mpr ⟨v, rfl⟩

lemma flat_submodule_of_flat_quotient {A F : Type*} [CommRing A] [AddCommGroup F] [Module A F]
    [Module.Flat A F] (I : Submodule A F) [Module.Flat A (F ⧸ I)] :
    Module.Flat A I := by
  apply Module.Flat.of_forall_isTrivialRelation
  intro l a x hsum
  have hsumF : ∑ i : Fin l, a i • (x i : F) = 0 := by
    have := congrArg I.subtype hsum
    simpa using this
  obtain ⟨m, c, y, hxy, hac⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (M := F) hsumF
  let mapY : (Fin m →₀ A) →ₗ[A] F := Finsupp.linearCombination A y
  let mapRel : (Fin l →₀ A) →ₗ[A] (Fin m →₀ A) :=
    Finsupp.linearCombination A (fun i => ∑ j : Fin m, c i j • Finsupp.single j (1 : A))
  have hcomp0 : (I.mkQ.comp mapY).comp mapRel = 0 := by
    ext i
    change I.mkQ (mapY (mapRel (Finsupp.single i 1))) = 0
    have h1 : mapY (mapRel (Finsupp.single i 1)) = (x i : F) := by
      simp [mapRel, mapY, hxy i]
    rw [h1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (x i).2
  obtain ⟨k, α, β, hβα, hα0⟩ :=
    Module.Flat.exists_factorization_of_comp_eq_zero_of_free (M := F ⧸ I) hcomp0
  choose liftβ hliftβ using fun t : Fin k => I.mkQ_surjective (β (Finsupp.single t 1))
  let β' : (Fin k →₀ A) →ₗ[A] F := Finsupp.linearCombination A liftβ
  have hβ' : I.mkQ.comp β' = β := by
    ext t
    simp [β', hliftβ]
  let zF : Fin m → F := fun j => y j - β' (α (Finsupp.single j 1))
  have hzI : ∀ j, zF j ∈ I := by
    intro j
    rw [← Submodule.Quotient.mk_eq_zero I]
    change I.mkQ (y j) - (I.mkQ.comp β') (α (Finsupp.single j 1)) = 0
    rw [hβ']
    have := LinearMap.congr_fun hβα (Finsupp.single j 1)
    simp only [LinearMap.comp_apply, mapY, Finsupp.linearCombination_single, one_smul] at this
    rw [← this, sub_self]
  let z : Fin m → I := fun j => ⟨zF j, hzI j⟩
  refine ⟨m, c, z, fun i => Subtype.ext ?_, hac⟩
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, z, zF, smul_sub,
    Finset.sum_sub_distrib, ← hxy i]
  have hkill : α (∑ j : Fin m, c i j • Finsupp.single j (1 : A)) = 0 := by
    have := LinearMap.congr_fun hα0 (Finsupp.single i 1)
    simpa [mapRel] using this
  have hzero : ∑ j : Fin m, c i j • β' (α (Finsupp.single j 1)) = 0 := by
    have h1 : ∑ j : Fin m, c i j • β' (α (Finsupp.single j 1)) =
        β' (α (∑ j : Fin m, c i j • Finsupp.single j (1 : A))) := by
      simp only [map_sum, map_smul]
    rw [h1, hkill, map_zero]
  rw [hzero, sub_zero]

lemma local_criterion_flatness {A R F : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [Algebra A R]
    [IsLocalHom (algebraMap A R)] [AddCommGroup F] [Module R F] [Module A F]
    [IsScalarTower A R F] [Module.Flat A F]
    (I : Submodule R F) [Module.Finite R I]
    (hm : I.restrictScalars A ⊓
      (IsLocalRing.maximalIdeal A • (⊤ : Submodule A F)) ≤
      IsLocalRing.maximalIdeal A • I.restrictScalars A) :
    Module.Flat A (F ⧸ I.restrictScalars A) := by
  classical
  let mA := IsLocalRing.maximalIdeal A
  let mR := IsLocalRing.maximalIdeal R
  have hpow : ∀ L : Ideal A, (∃ s : ℕ, mA ^ s ≤ L) →
      I.restrictScalars A ⊓ (L • (⊤ : Submodule A F)) ≤ L • I.restrictScalars A := by
    by_contra hneg
    push Not at hneg
    let S : Set (Ideal A) :=
      { L | (∃ s : ℕ, mA ^ s ≤ L) ∧
            ¬ (I.restrictScalars A ⊓ (L • (⊤ : Submodule A F)) ≤ L • I.restrictScalars A) }
    have hS : S.Nonempty := by
      obtain ⟨L, hs, hL⟩ := hneg; exact ⟨L, hs, hL⟩
    obtain ⟨L, ⟨⟨s₀, hs₀⟩, hLnot⟩, hLmax⟩ := set_has_maximal_iff_noetherian.mpr inferInstance S hS
    have hLneTop : L ≠ ⊤ := by
      intro htop; subst htop; apply hLnot
      intro x ⟨hxI, _⟩
      simpa using hxI
    have hex_s : ∃ s : ℕ, mA ^ s ≤ L := ⟨s₀, hs₀⟩
    let s := Nat.find hex_s
    have hs_le : mA ^ s ≤ L := Nat.find_spec hex_s
    have hs_pos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := Nat.eq_zero_of_not_pos h0
      rw [hs0, pow_zero, Ideal.one_eq_top] at hs_le
      exact hLneTop (top_unique hs_le)
    have hprev : ¬ (mA ^ (s - 1) ≤ L) := Nat.find_min hex_s (Nat.sub_lt hs_pos one_pos)
    obtain ⟨a, ha_mem, ha_notL⟩ := SetLike.not_le_iff_exists.mp hprev
    have hmAa : ∀ r ∈ mA, r * a ∈ L := by
      intro r hr
      have : r * a ∈ mA ^ s := by
        have hseq : s = (s - 1) + 1 := (Nat.sub_add_cancel hs_pos).symm
        rw [hseq, pow_succ']
        exact Ideal.mul_mem_mul hr ha_mem
      exact hs_le this
    let L' : Ideal A := L ⊔ Ideal.span {a}
    have hLL' : L < L' := lt_of_le_of_ne le_sup_left fun heq =>
      ha_notL (heq ▸ (le_sup_right : Ideal.span {a} ≤ L')
        (Ideal.subset_span (Set.mem_singleton a)))
    have hL'ok : I.restrictScalars A ⊓ (L' • (⊤ : Submodule A F)) ≤ L' • I.restrictScalars A := by
      by_contra hbad
      have hmemS : L' ∈ S := ⟨⟨s, hs_le.trans le_sup_left⟩, hbad⟩
      exact hLmax L' hmemS hLL'
    apply hLnot
    intro x ⟨hxI, hxLF⟩
    have hxL'I : x ∈ L' • I.restrictScalars A :=
      hL'ok ⟨hxI, Submodule.smul_mono_left le_sup_left hxLF⟩
    have hsup_smul : L' • I.restrictScalars A =
        (L • I.restrictScalars A) ⊔ (Ideal.span {a} • I.restrictScalars A) :=
      Submodule.sup_smul L (Ideal.span {a}) (I.restrictScalars A)
    rw [hsup_smul, Submodule.mem_sup] at hxL'I
    obtain ⟨y, hyLI, z, hzAI, rfl⟩ := hxL'I
    have hz_eq : ∃ w ∈ I.restrictScalars A, z = a • w := by
      refine Submodule.smul_induction_on hzAI ?_ ?_
      · intro r hr w hw
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
        exact ⟨c • w, (I.restrictScalars A).smul_mem c hw, by rw [mul_smul]⟩
      · intro u v hu hv
        obtain ⟨w₁, hw₁, rfl⟩ := hu
        obtain ⟨w₂, hw₂, rfl⟩ := hv
        exact ⟨w₁ + w₂, (I.restrictScalars A).add_mem hw₁ hw₂, (smul_add a w₁ w₂).symm⟩
    obtain ⟨w, hwI, rfl⟩ := hz_eq
    have hawLF : a • w ∈ L • (⊤ : Submodule A F) := by
      have hyLF : y ∈ L • (⊤ : Submodule A F) := Submodule.smul_mono le_rfl le_top hyLI
      have := (L • (⊤ : Submodule A F)).sub_mem hxLF hyLF
      simpa using this
    let μ : (A ⧸ mA) →ₗ[A] (A ⧸ L) :=
      mA.liftQ (L.mkQ.comp (LinearMap.mulRight A a)) (fun r hr => by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulRight_apply,
          Submodule.mkQ_apply, Ideal.Quotient.mk_eq_mk]
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact hmAa r hr)
    have hμ_inj : Function.Injective μ := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      change (Ideal.Quotient.mk L) (r * a) = 0 at hq
      rw [Ideal.Quotient.eq_zero_iff_mem] at hq
      rw [Ideal.Quotient.eq_zero_iff_mem]
      by_contra hrmA
      have hru : IsUnit r := (IsLocalRing.notMem_maximalIdeal.mp hrmA)
      obtain ⟨u, rfl⟩ := hru
      have : a = (u⁻¹ : Aˣ) * ((u : A) * a) := by simp [← mul_assoc]
      exact ha_notL (this ▸ Ideal.mul_mem_left L _ hq)
    have hμF_inj : Function.Injective (μ.rTensor F) :=
      Module.Flat.rTensor_preserves_injective_linearMap μ hμ_inj
    have hw_mAF : w ∈ mA • (⊤ : Submodule A F) := by
      let e₁ := TensorProduct.quotTensorEquivQuotSMul F mA
      let e₂ := TensorProduct.quotTensorEquivQuotSMul F L
      have h0 : μ.rTensor F ((Ideal.Quotient.mk mA 1) ⊗ₜ[A] w) = 0 := by
        apply e₂.injective
        rw [map_zero]
        change e₂ ((Ideal.Quotient.mk L (1 * a)) ⊗ₜ[A] w) = 0
        simp only [one_mul, e₂, TensorProduct.quotTensorEquivQuotSMul_mk_tmul,
          Submodule.Quotient.mk_eq_zero]
        exact hawLF
      have h1 : (Ideal.Quotient.mk mA 1) ⊗ₜ[A] w = 0 := hμF_inj (h0.trans (map_zero _).symm)
      have h2 := congrArg e₁ h1
      simpa [e₁, TensorProduct.quotTensorEquivQuotSMul_mk_tmul, Submodule.Quotient.mk_eq_zero]
        using h2
    have hw_mAI : w ∈ mA • I.restrictScalars A := hm ⟨hwI, hw_mAF⟩
    have haw_LI : a • w ∈ L • I.restrictScalars A := by
      refine Submodule.smul_induction_on hw_mAI ?_ ?_
      · intro r hr v hv
        rw [smul_smul, mul_comm]
        exact Submodule.smul_mem_smul (hmAa r hr) hv
      · intro u v hu hv
        rw [smul_add]; exact Submodule.add_mem _ hu hv
    exact (L • I.restrictScalars A).add_mem hyLI haw_LI
  rw [flat_quotient_iff_inter_smul_le]
  intro J x ⟨hxI, hxJF⟩
  let JR : Ideal R := J.map (algebraMap A R)
  have hJ_eq : ∀ y : I, (y : F) ∈ J • I.restrictScalars A ↔ y ∈ JR • (⊤ : Submodule R I) := by
    intro y
    constructor
    · intro hy
      have hmem : ∀ z ∈ J • I.restrictScalars A,
          ∃ w ∈ JR • (⊤ : Submodule R I), (w : F) = z := by
        intro z hz
        refine Submodule.smul_induction_on hz ?_ ?_
        · intro a ha v hv
          refine ⟨(algebraMap A R a) • (⟨v, hv⟩ : I),
            Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) Submodule.mem_top, ?_⟩
          change (algebraMap A R a) • v = a • v
          exact algebraMap_smul R a v
        · intro u v hu hv
          obtain ⟨w₁, hw₁, rfl⟩ := hu
          obtain ⟨w₂, hw₂, rfl⟩ := hv
          exact ⟨w₁ + w₂, Submodule.add_mem _ hw₁ hw₂, rfl⟩
      obtain ⟨w, hw, hwy⟩ := hmem y hy
      have : w = y := Subtype.ext hwy
      exact this ▸ hw
    · intro hy
      refine Submodule.smul_induction_on hy ?_ ?_
      · intro r hr v _
        induction hr using Submodule.span_induction with
        | mem _ hmem =>
          obtain ⟨a, ha, rfl⟩ := hmem
          change (algebraMap A R a) • (v : F) ∈ J • I.restrictScalars A
          rw [algebraMap_smul]
          exact Submodule.smul_mem_smul ha v.2
        | zero => simp
        | add r₁ r₂ _ _ hr₁ hr₂ =>
          change (r₁ + r₂) • (v : F) ∈ _
          rw [add_smul]; exact Submodule.add_mem _ hr₁ hr₂
        | smul s r₁ _ hr₁ =>
          change (s * r₁) • (v : F) ∈ _
          have hs_mem : ∀ z ∈ J • I.restrictScalars A, s • z ∈ J • I.restrictScalars A := by
            intro z hz
            refine Submodule.smul_induction_on hz ?_ ?_
            · intro a ha u hu
              rw [smul_comm]
              exact Submodule.smul_mem_smul ha (I.smul_mem s hu)
            · intro u₁ u₂ hu₁ hu₂
              rw [smul_add]; exact Submodule.add_mem _ hu₁ hu₂
          rw [mul_smul]
          exact hs_mem _ hr₁
      · intro u v hu hv
        exact Submodule.add_mem _ hu hv
  rw [hJ_eq ⟨x, hxI⟩]
  let N : Submodule R I := JR • (⊤ : Submodule R I)
  rw [← Submodule.Quotient.mk_eq_zero N]
  have hmR_neTop : mR ≠ ⊤ := Ideal.IsPrime.ne_top'
  have hKrull : (⨅ s : ℕ, mR ^ s • (⊤ : Submodule R (I ⧸ N))) = ⊥ :=
    mR.iInf_pow_smul_eq_bot_of_isLocalRing hmR_neTop
  suffices hmem : (N.mkQ ⟨x, hxI⟩) ∈ (⨅ s : ℕ, mR ^ s • (⊤ : Submodule R (I ⧸ N))) by
    rw [hKrull, Submodule.mem_bot] at hmem
    exact hmem
  rw [Submodule.mem_iInf]
  intro s
  have hx_s : x ∈ (J ⊔ mA ^ s) • I.restrictScalars A :=
    hpow (J ⊔ mA ^ s) ⟨s, le_sup_right⟩ ⟨hxI, Submodule.smul_mono_left le_sup_left hxJF⟩
  rw [Submodule.sup_smul, Submodule.mem_sup] at hx_s
  obtain ⟨y, hyJI, z, hzmsI, hxyz⟩ := hx_s
  have hyI : y ∈ I :=
    Submodule.smul_le.mpr (fun a _ u hu => (I.restrictScalars A).smul_mem a hu) hyJI
  have hzI : z ∈ I :=
    Submodule.smul_le.mpr (fun a _ u hu => (I.restrictScalars A).smul_mem a hu) hzmsI
  have hx_eq : (⟨x, hxI⟩ : I) = ⟨y, hyI⟩ + ⟨z, hzI⟩ := Subtype.ext hxyz.symm
  rw [hx_eq, map_add, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero N).mpr ((hJ_eq ⟨y, hyI⟩).mp hyJI), zero_add]
  have hmap_le : (mA ^ s).map (algebraMap A R) ≤ mR ^ s := by
    rw [Ideal.map_pow]
    exact pow_le_pow_left' ((IsLocalRing.local_hom_TFAE (algebraMap A R)).out 0 2 |>.mp ‹_›) s
  have hz_mem : ∀ u ∈ (mA ^ s) • I.restrictScalars A,
      ∃ hu : u ∈ I, N.mkQ ⟨u, hu⟩ ∈ mR ^ s • (⊤ : Submodule R (I ⧸ N)) := by
    intro u hu
    refine Submodule.smul_induction_on hu ?_ ?_
    · intro a ha v hv
      refine ⟨(I.restrictScalars A).smul_mem a hv, ?_⟩
      have haR : algebraMap A R a ∈ mR ^ s := hmap_le (Ideal.mem_map_of_mem _ ha)
      have heq : (⟨a • v, (I.restrictScalars A).smul_mem a hv⟩ : I) =
          (algebraMap A R a) • (⟨v, hv⟩ : I) :=
        Subtype.ext (algebraMap_smul R a v).symm
      rw [heq, map_smul]
      exact Submodule.smul_mem_smul haR Submodule.mem_top
    · intro u₁ u₂ hu₁ hu₂
      obtain ⟨h1, hm1⟩ := hu₁
      obtain ⟨h2, hm2⟩ := hu₂
      refine ⟨I.add_mem h1 h2, ?_⟩
      have heq : (⟨u₁ + u₂, I.add_mem h1 h2⟩ : I) = ⟨u₁, h1⟩ + ⟨u₂, h2⟩ := rfl
      rw [heq, map_add]
      exact Submodule.add_mem _ hm1 hm2
  obtain ⟨_, hres⟩ := hz_mem z hzmsI
  exact hres

/-! ### Part 2b: Presentation dual sequence characterization of `dualBaseChange` -/

lemma smul_ideal_map_eq_restrictScalars {A R F : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup F] [Module R F] [Module A F] [IsScalarTower A R F]
    (J : Ideal A) (I : Submodule R F) :
    (J.map (algebraMap A R) • I).restrictScalars A = J • I.restrictScalars A := by
  apply le_antisymm
  · intro x hx
    change x ∈ J.map (algebraMap A R) • I at hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr v hv
      induction hr using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨a, ha, rfl⟩ := hmem
        rw [algebraMap_smul]
        exact Submodule.smul_mem_smul ha hv
      | zero => simp
      | add r₁ r₂ _ _ hr₁ hr₂ =>
        rw [add_smul]; exact Submodule.add_mem _ hr₁ hr₂
      | smul s r₁ _ hr₁ =>
        have hs : ∀ z ∈ J • I.restrictScalars A, s • z ∈ J • I.restrictScalars A := by
          intro z hz
          refine Submodule.smul_induction_on hz ?_ ?_
          · intro a ha u hu
            rw [smul_comm]
            exact Submodule.smul_mem_smul ha (I.smul_mem s hu)
          · intro u₁ u₂ hu₁ hu₂
            rw [smul_add]; exact Submodule.add_mem _ hu₁ hu₂
        rw [smul_eq_mul, mul_smul]
        exact hs _ hr₁
    · intro u v hu hv
      exact Submodule.add_mem _ hu hv
  · rw [Submodule.smul_le]
    intro a ha v hv
    change a • v ∈ J.map (algebraMap A R) • I
    rw [← algebraMap_smul R a v]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) hv

/-- Presentation characterization of surjectivity and bijectivity of `dualBaseChange R (R ⧸ K) M`
for a finitely presented `R`-module `M` with presentation
`(Fin m → R) --g--> (Fin n → R) --f--> M → 0`. -/
lemma dualBaseChange_quotient_iff_presentation {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (K : Ideal R) {n m : ℕ}
    (f : (Fin n → R) →ₗ[R] M) (g : (Fin m → R) →ₗ[R] (Fin n → R))
    (hf : Function.Surjective f) (hfg : Function.Exact g f) :
    let dT : ((Fin n → R) →ₗ[R] R) →ₗ[R] ((Fin m → R) →ₗ[R] R) := LinearMap.lcomp R R g
    let I := LinearMap.range dT
    let D := LinearMap.ker dT
    (Function.Surjective (dualBaseChange R (R ⧸ K) M) ↔
      I ⊓ (K • (⊤ : Submodule R ((Fin m → R) →ₗ[R] R))) ≤ K • I) ∧
    (Function.Bijective (dualBaseChange R (R ⧸ K) M) ↔
      (I ⊓ (K • (⊤ : Submodule R ((Fin m → R) →ₗ[R] R))) ≤ K • I) ∧
      (D ⊓ (K • (⊤ : Submodule R ((Fin n → R) →ₗ[R] R))) ≤ K • D)) := by
  intro dT I D
  let S := R ⧸ K
  let u : (M →ₗ[R] R) →ₗ[R] ((Fin n → R) →ₗ[R] R) := LinearMap.lcomp R R f
  have hbn : Function.Bijective (dualBaseChange R S (Fin n → R)) :=
    dualBaseChange_bijective_of_free n
  have hbm : Function.Bijective (dualBaseChange R S (Fin m → R)) :=
    dualBaseChange_bijective_of_free m
  have hf_bc : Function.Surjective (f.baseChange S) := LinearMap.baseChange_surjective S hf
  have hfg_bc : Function.Exact (g.baseChange S) (f.baseChange S) := by
    intro x
    change (f.lTensor S) x = 0 ↔ ∃ y, (g.lTensor S) y = x
    exact lTensor_exact S hfg hf x
  have hbot_inj : Function.Injective (LinearMap.lcomp S S (f.baseChange S)) :=
    LinearMap.lcomp_injective_of_surjective _ hf_bc
  have hbot_ex : Function.Exact (LinearMap.lcomp S S (f.baseChange S))
      (LinearMap.lcomp S S (g.baseChange S)) :=
    LinearMap.exact_lcomp_of_exact_of_surjective S hfg_bc hf_bc
  have htop_inj : Function.Injective u := LinearMap.lcomp_injective_of_surjective _ hf
  have htop_ex : Function.Exact u dT := LinearMap.exact_lcomp_of_exact_of_surjective R hfg hf
  have hnat_f := dualBaseChange_natural (S := S) f
  have hnat_g := dualBaseChange_natural (S := S) g
  -- Use `quotTensorEquivQuotSMul` on `M →ₗ[R] R`, `F₀ →ₗ[R] R`, `F₁ →ₗ[R] R`.
  let eM := TensorProduct.quotTensorEquivQuotSMul (M →ₗ[R] R) K
  let e₀ := TensorProduct.quotTensorEquivQuotSMul ((Fin n → R) →ₗ[R] R) K
  let e₁ := TensorProduct.quotTensorEquivQuotSMul ((Fin m → R) →ₗ[R] R) K
  have hu_e : ∀ ψ : M →ₗ[R] R,
      e₀ (u.baseChange S ((Ideal.Quotient.mk K 1) ⊗ₜ[R] ψ)) =
        Submodule.Quotient.mk (u ψ) := fun ψ => by
    rw [LinearMap.baseChange_tmul, TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul]
  have hdT_e : ∀ φ : (Fin n → R) →ₗ[R] R,
      e₁ (dT.baseChange S ((Ideal.Quotient.mk K 1) ⊗ₜ[R] φ)) =
        Submodule.Quotient.mk (dT φ) := fun φ => by
    rw [LinearMap.baseChange_tmul, TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul]
  have heM_mk : ∀ z : S ⊗[R] (M →ₗ[R] R),
      ∃ ψ : M →ₗ[R] R, z = (Ideal.Quotient.mk K 1) ⊗ₜ[R] ψ := by
    intro z
    obtain ⟨ψ, hψ⟩ := Submodule.Quotient.mk_surjective _ (eM z)
    refine ⟨ψ, eM.injective ?_⟩
    rw [← hψ, TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul]
  have he₀_mk : ∀ x : S ⊗[R] ((Fin n → R) →ₗ[R] R),
      ∃ φ : (Fin n → R) →ₗ[R] R, x = (Ideal.Quotient.mk K 1) ⊗ₜ[R] φ := by
    intro x
    obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (e₀ x)
    refine ⟨φ, e₀.injective ?_⟩
    rw [← hφ, TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul]
  have hker_dT_iff : ∀ φ : (Fin n → R) →ₗ[R] R,
      dT.baseChange S ((Ideal.Quotient.mk K 1) ⊗ₜ[R] φ) = 0 ↔
        dT φ ∈ K • (⊤ : Submodule R ((Fin m → R) →ₗ[R] R)) := by
    intro φ
    constructor
    · intro h0
      have h1 : e₁ (dT.baseChange S ((Ideal.Quotient.mk K 1) ⊗ₜ[R] φ)) = 0 := by rw [h0, map_zero]
      rw [hdT_e, Submodule.Quotient.mk_eq_zero] at h1
      exact h1
    · intro hmem
      apply e₁.injective
      rw [map_zero, hdT_e, Submodule.Quotient.mk_eq_zero]
      exact hmem
  have hmem_KI_iff : ∀ φ : (Fin n → R) →ₗ[R] R,
      dT φ ∈ K • I ↔
        ∃ z : S ⊗[R] (M →ₗ[R] R), u.baseChange S z = (Ideal.Quotient.mk K 1) ⊗ₜ[R] φ := by
    intro φ
    constructor
    · intro hKI
      -- Lift `dT φ ∈ K • I` along `dT` to `φ' ∈ K • ⊤` with `dT φ' = dT φ`.
      have hlift : ∀ y ∈ K • I, ∃ φ' ∈ K • (⊤ : Submodule R ((Fin n → R) →ₗ[R] R)), dT φ' = y := by
        intro y hy
        refine Submodule.smul_induction_on hy ?_ ?_
        · intro r hr v hv
          obtain ⟨φ₁, rfl⟩ := hv
          exact ⟨r • φ₁, Submodule.smul_mem_smul hr Submodule.mem_top, map_smul dT r φ₁⟩
        · intro a b ha hb
          obtain ⟨φ₁, hφ₁, rfl⟩ := ha
          obtain ⟨φ₂, hφ₂, rfl⟩ := hb
          exact ⟨φ₁ + φ₂, Submodule.add_mem _ hφ₁ hφ₂, map_add dT φ₁ φ₂⟩
      obtain ⟨φ', hφ'K, hdTφ'⟩ := hlift (dT φ) hKI
      have hdiff : dT (φ - φ') = 0 := by rw [map_sub, hdTφ', sub_self]
      obtain ⟨ψ, hψ⟩ := (htop_ex (φ - φ')).mp hdiff
      refine ⟨(Ideal.Quotient.mk K 1) ⊗ₜ[R] ψ, e₀.injective ?_⟩
      rw [hu_e, hψ]
      simp only [e₀, TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul]
      rw [Submodule.Quotient.eq]
      simpa [sub_sub_cancel_left] using
        (K • (⊤ : Submodule R ((Fin n → R) →ₗ[R] R))).neg_mem hφ'K
    · rintro ⟨z, hz⟩
      obtain ⟨ψ, rfl⟩ := heM_mk z
      have h0 : e₀ (u.baseChange S ((Ideal.Quotient.mk K 1) ⊗ₜ[R] ψ)) =
          e₀ ((Ideal.Quotient.mk K 1) ⊗ₜ[R] φ) := congrArg e₀ hz
      rw [hu_e] at h0
      simp only [e₀, TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul] at h0
      rw [Submodule.Quotient.eq] at h0
      have hsub : φ - u ψ ∈ K • (⊤ : Submodule R ((Fin n → R) →ₗ[R] R)) := by
        simpa using (K • (⊤ : Submodule R ((Fin n → R) →ₗ[R] R))).neg_mem h0
      have hdT_eq : dT φ = dT (φ - u ψ) := by
        rw [map_sub, (htop_ex (u ψ)).mpr ⟨ψ, rfl⟩, sub_zero]
      rw [hdT_eq]
      refine Submodule.smul_induction_on hsub ?_ ?_
      · intro r hr φ₁ _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr ⟨φ₁, rfl⟩
      · intro a b ha hb
        rw [map_add]; exact Submodule.add_mem _ ha hb
  -- Surjectivity iff `I ⊓ K • ⊤ ≤ K • I`:
  have hsurj_iff : Function.Surjective (dualBaseChange R S M) ↔
      I ⊓ (K • (⊤ : Submodule R ((Fin m → R) →ₗ[R] R))) ≤ K • I := by
    constructor
    · intro hsurj y ⟨hyI, hK⟩
      obtain ⟨φ, rfl⟩ := hyI
      have hdT0 : dT.baseChange S ((Ideal.Quotient.mk K 1) ⊗ₜ[R] φ) = 0 :=
        (hker_dT_iff φ).mpr hK
      have hbot0 : LinearMap.lcomp S S (g.baseChange S)
          (dualBaseChange R S (Fin n → R) ((Ideal.Quotient.mk K 1) ⊗ₜ[R] φ)) = 0 := by
        have := LinearMap.congr_fun hnat_g ((Ideal.Quotient.mk K 1) ⊗ₜ[R] φ)
        simp only [LinearMap.comp_apply] at this
        rw [this, hdT0, map_zero]
      obtain ⟨ψ, hψ⟩ := (hbot_ex _).mp hbot0
      obtain ⟨z, rfl⟩ := hsurj ψ
      have hz : u.baseChange S z = (Ideal.Quotient.mk K 1) ⊗ₜ[R] φ := by
        apply hbn.1
        have := LinearMap.congr_fun hnat_f z
        simp only [LinearMap.comp_apply] at this
        rw [← this, hψ]
      exact (hmem_KI_iff φ).mpr ⟨z, hz⟩
    · intro hle ψ
      have h0 : LinearMap.lcomp S S (g.baseChange S)
          (LinearMap.lcomp S S (f.baseChange S) ψ) = 0 := (hbot_ex _).mpr ⟨ψ, rfl⟩
      obtain ⟨x, hx⟩ := hbn.2 (LinearMap.lcomp S S (f.baseChange S) ψ)
      obtain ⟨φ, rfl⟩ := he₀_mk x
      have hdT0 : dT.baseChange S ((Ideal.Quotient.mk K 1) ⊗ₜ[R] φ) = 0 := by
        apply hbm.1
        rw [map_zero]
        have := LinearMap.congr_fun hnat_g ((Ideal.Quotient.mk K 1) ⊗ₜ[R] φ)
        simp only [LinearMap.comp_apply] at this
        rw [← this, hx, h0]
      have hKI : dT φ ∈ K • I := hle ⟨⟨φ, rfl⟩, (hker_dT_iff φ).mp hdT0⟩
      obtain ⟨z, hz⟩ := (hmem_KI_iff φ).mp hKI
      refine ⟨z, hbot_inj ?_⟩
      have := LinearMap.congr_fun hnat_f z
      simp only [LinearMap.comp_apply] at this
      rw [this, hz, hx]
  -- Injectivity iff `D ⊓ K • ⊤ ≤ K • D`:
  have hinj_iff : Function.Injective (dualBaseChange R S M) ↔
      D ⊓ (K • (⊤ : Submodule R ((Fin n → R) →ₗ[R] R))) ≤ K • D := by
    have hinj_u :
        Function.Injective (dualBaseChange R S M) ↔ Function.Injective (u.baseChange S) := by
      constructor
      · intro h z₁ z₂ hz
        apply h; apply hbot_inj
        have h1 := LinearMap.congr_fun hnat_f z₁
        have h2 := LinearMap.congr_fun hnat_f z₂
        simp only [LinearMap.comp_apply] at h1 h2
        rw [h1, h2, hz]
      · intro h z₁ z₂ hz
        apply h; apply hbn.1
        have h1 := LinearMap.congr_fun hnat_f z₁
        have h2 := LinearMap.congr_fun hnat_f z₂
        simp only [LinearMap.comp_apply] at h1 h2
        rw [← h1, ← h2, hz]
    rw [hinj_u, injective_iff_map_eq_zero]
    constructor
    · intro h φ ⟨hφD, hφK⟩
      obtain ⟨ψ, rfl⟩ := (htop_ex φ).mp hφD
      have hu0 : u.baseChange S ((Ideal.Quotient.mk K 1) ⊗ₜ[R] ψ) = 0 := by
        apply e₀.injective
        rw [map_zero, hu_e, Submodule.Quotient.mk_eq_zero]
        exact hφK
      have hz0 : ((Ideal.Quotient.mk K 1) ⊗ₜ[R] ψ : S ⊗[R] (M →ₗ[R] R)) = 0 := h _ hu0
      have hψK : ψ ∈ K • (⊤ : Submodule R (M →ₗ[R] R)) := by
        have h1 : eM ((Ideal.Quotient.mk K 1) ⊗ₜ[R] ψ) = 0 := by rw [hz0, map_zero]
        rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul,
          Submodule.Quotient.mk_eq_zero] at h1
        exact h1
      refine Submodule.smul_induction_on hψK ?_ ?_
      · intro r hr ψ₁ _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr ((htop_ex (u ψ₁)).mpr ⟨ψ₁, rfl⟩)
      · intro a b ha hb
        rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro hle z hz
      obtain ⟨ψ, rfl⟩ := heM_mk z
      have huψK : u ψ ∈ K • (⊤ : Submodule R ((Fin n → R) →ₗ[R] R)) := by
        have := congrArg e₀ hz
        rw [map_zero, hu_e, Submodule.Quotient.mk_eq_zero] at this
        exact this
      have huψKD : u ψ ∈ K • D := hle ⟨(htop_ex (u ψ)).mpr ⟨ψ, rfl⟩, huψK⟩
      have hψK : ψ ∈ K • (⊤ : Submodule R (M →ₗ[R] R)) := by
        have hlift : ∀ φ ∈ K • D, ∃ ψ' ∈ K • (⊤ : Submodule R (M →ₗ[R] R)), u ψ' = φ := by
          intro φ hφ
          refine Submodule.smul_induction_on hφ ?_ ?_
          · intro r hr v hv
            obtain ⟨ψ₁, rfl⟩ := (htop_ex v).mp hv
            exact ⟨r • ψ₁, Submodule.smul_mem_smul hr Submodule.mem_top, map_smul u r ψ₁⟩
          · intro a b ha hb
            obtain ⟨ψ₁, hψ₁, rfl⟩ := ha
            obtain ⟨ψ₂, hψ₂, rfl⟩ := hb
            exact ⟨ψ₁ + ψ₂, Submodule.add_mem _ hψ₁ hψ₂, map_add u ψ₁ ψ₂⟩
        obtain ⟨ψ', hψ'K, huψ'⟩ := hlift (u ψ) huψKD
        exact (htop_inj huψ') ▸ hψ'K
      apply eM.injective
      rw [map_zero, TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul,
        Submodule.Quotient.mk_eq_zero]
      exact hψK
  exact ⟨hsurj_iff, by rw [Function.Bijective, hsurj_iff, hinj_iff, and_comm]⟩

/-- **Key Local Equivalence**: Over a local hom `(A, mA) → (R, mR)` of Noetherian local rings
with `[Module.Flat A R]` and a finite presentation `(Fin m → R) --g--> (Fin n → R) --f--> M → 0`,
with `Q := ((Fin m → R) →ₗ[R] R) ⧸ LinearMap.range (LinearMap.lcomp R R g)` and
`S := R ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A R)`:
`Surjective (dualBaseChange R S M) ↔ Bijective (dualBaseChange R S M) ↔ Module.Flat A Q`! -/
lemma dualBaseChange_local_equiv_flat {A R M : Type*} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [Algebra A R]
    [IsLocalHom (algebraMap A R)] [Module.Flat A R]
    [AddCommGroup M] [Module R M] {n m : ℕ}
    (f : (Fin n → R) →ₗ[R] M) (g : (Fin m → R) →ₗ[R] (Fin n → R))
    (hf : Function.Surjective f) (hfg : Function.Exact g f) :
    let dT : ((Fin n → R) →ₗ[R] R) →ₗ[R] ((Fin m → R) →ₗ[R] R) := LinearMap.lcomp R R g
    let I := LinearMap.range dT
    let S := R ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A R)
    (Function.Surjective (dualBaseChange R S M) ↔
      Module.Flat A (((Fin m → R) →ₗ[R] R) ⧸ I.restrictScalars A)) ∧
    (Function.Bijective (dualBaseChange R S M) ↔
      Module.Flat A (((Fin m → R) →ₗ[R] R) ⧸ I.restrictScalars A)) := by
  intro dT I S
  let mA := IsLocalRing.maximalIdeal A
  let K := mA.map (algebraMap A R)
  let D := LinearMap.ker dT
  have hchar := dualBaseChange_quotient_iff_presentation K f g hf hfg
  -- `((Fin m → R) →ₗ[R] R)` and `((Fin n → R) →ₗ[R] R)` are free over `R`, hence `A`-flat.
  have hFm_flat : Module.Flat A ((Fin m → R) →ₗ[R] R) := by
    have : Module.Free R ((Fin m → R) →ₗ[R] R) :=
      Module.Free.of_equiv (Pi.basisFun R (Fin m)).dualBasis.repr.symm
    exact Module.Flat.trans A R ((Fin m → R) →ₗ[R] R)
  have hFn_flat : Module.Flat A ((Fin n → R) →ₗ[R] R) := by
    have : Module.Free R ((Fin n → R) →ₗ[R] R) :=
      Module.Free.of_equiv (Pi.basisFun R (Fin n)).dualBasis.repr.symm
    exact Module.Flat.trans A R ((Fin n → R) →ₗ[R] R)
  have hI_fin : Module.Finite R I := by
    have : Module.Finite R ((Fin m → R) →ₗ[R] R) :=
      Module.Finite.equiv (Pi.basisFun R (Fin m)).dualBasis.repr.symm
    exact Module.Finite.iff_fg.mpr (IsNoetherian.noetherian I)
  have hI_iff : I ⊓ (K • (⊤ : Submodule R ((Fin m → R) →ₗ[R] R))) ≤ K • I ↔
      I.restrictScalars A ⊓ (mA • (⊤ : Submodule A ((Fin m → R) →ₗ[R] R))) ≤
        mA • I.restrictScalars A := by
    have h1 := smul_ideal_map_eq_restrictScalars mA I
    have h2 := smul_ideal_map_eq_restrictScalars mA (⊤ : Submodule R ((Fin m → R) →ₗ[R] R))
    rw [Submodule.restrictScalars_top] at h2
    constructor
    · intro h x ⟨hxI, hx2⟩
      have hx2' : x ∈ K • (⊤ : Submodule R ((Fin m → R) →ₗ[R] R)) := by
        change x ∈ (K • (⊤ : Submodule R ((Fin m → R) →ₗ[R] R))).restrictScalars A
        rw [h2]; exact hx2
      have hres := h ⟨hxI, hx2'⟩
      change x ∈ (K • I).restrictScalars A at hres
      rwa [h1] at hres
    · intro h x ⟨hxI, hx2⟩
      have hx2' : x ∈ mA • (⊤ : Submodule A ((Fin m → R) →ₗ[R] R)) := by
        rw [← h2]; exact hx2
      have hres := h ⟨hxI, hx2'⟩
      rw [← h1] at hres; exact hres
  have hD_iff : D ⊓ (K • (⊤ : Submodule R ((Fin n → R) →ₗ[R] R))) ≤ K • D ↔
      D.restrictScalars A ⊓ (mA • (⊤ : Submodule A ((Fin n → R) →ₗ[R] R))) ≤
        mA • D.restrictScalars A := by
    have h1 := smul_ideal_map_eq_restrictScalars mA D
    have h2 := smul_ideal_map_eq_restrictScalars mA (⊤ : Submodule R ((Fin n → R) →ₗ[R] R))
    rw [Submodule.restrictScalars_top] at h2
    constructor
    · intro h x ⟨hxD, hx2⟩
      have hx2' : x ∈ K • (⊤ : Submodule R ((Fin n → R) →ₗ[R] R)) := by
        change x ∈ (K • (⊤ : Submodule R ((Fin n → R) →ₗ[R] R))).restrictScalars A
        rw [h2]; exact hx2
      have hres := h ⟨hxD, hx2'⟩
      change x ∈ (K • D).restrictScalars A at hres
      rwa [h1] at hres
    · intro h x ⟨hxD, hx2⟩
      have hx2' : x ∈ mA • (⊤ : Submodule A ((Fin n → R) →ₗ[R] R)) := by
        rw [← h2]; exact hx2
      have hres := h ⟨hxD, hx2'⟩
      rw [← h1] at hres; exact hres
  have hsurj_flat : Function.Surjective (dualBaseChange R S M) ↔
      Module.Flat A (((Fin m → R) →ₗ[R] R) ⧸ I.restrictScalars A) := by
    rw [hchar.1, hI_iff]
    constructor
    · intro h; exact local_criterion_flatness I h
    · intro hQ; exact (flat_quotient_iff_inter_smul_le (I.restrictScalars A)).mp hQ mA
  refine ⟨hsurj_flat, ?_⟩
  constructor
  · intro hbij; exact hsurj_flat.mp hbij.2
  · intro hQ
    rw [hchar.2, hI_iff, hD_iff]
    refine ⟨(flat_quotient_iff_inter_smul_le (I.restrictScalars A)).mp hQ mA, ?_⟩
    have hI_flat : Module.Flat A (I.restrictScalars A) :=
      flat_submodule_of_flat_quotient (I.restrictScalars A)
    let eQ : (((Fin n → R) →ₗ[R] R) ⧸ D.restrictScalars A) ≃ₗ[A] I.restrictScalars A :=
      (dT.quotKerEquivRange).restrictScalars A
    have hFnD_flat : Module.Flat A (((Fin n → R) →ₗ[R] R) ⧸ D.restrictScalars A) :=
      Module.Flat.of_linearEquiv eQ
    exact (flat_quotient_iff_inter_smul_le (D.restrictScalars A)).mp hFnD_flat mA



/-! ### Part 3: Krull dimension, Localization helpers, & Generic Freeness (Stacks 051R) -/

/-- If `R → S` is an injective integral ring homomorphism, then
`ringKrullDim R ≤ ringKrullDim S`. -/
lemma ringKrullDim_le_of_isIntegral_injective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R ≤ ringKrullDim S := by
  rw [ringKrullDim, ringKrullDim, Order.krullDim]
  refine iSup_le fun p => ?_
  have hlift : ∀ (k : ℕ) (hk : k ≤ p.length),
      ∃ q : LTSeries (PrimeSpectrum S),
        q.length = k ∧
          (q.last.asIdeal.comap (algebraMap R S) = (p ⟨k, Nat.lt_succ_of_le hk⟩).asIdeal) := by
    intro k hk
    induction k with
    | zero =>
      have hbot : (⊥ : Ideal S).comap (algebraMap R S) ≤ (p ⟨0, Nat.lt_succ_of_le hk⟩).asIdeal := by
        intro r hr
        rw [Ideal.mem_comap, Ideal.mem_bot] at hr
        rw [hinj (hr.trans (map_zero _).symm)]
        exact Ideal.zero_mem _
      obtain ⟨Q, _, hQprime, hQcomap⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral (p ⟨0, Nat.lt_succ_of_le hk⟩).asIdeal ⊥ hbot
      refine ⟨RelSeries.singleton _ ⟨Q, hQprime⟩, rfl, ?_⟩
      simpa using hQcomap
    | succ k ih =>
      obtain ⟨q, hqlen, hqlast⟩ := ih (Nat.le_of_succ_le hk)
      have hle : q.last.asIdeal.comap (algebraMap R S) ≤
          (p ⟨k + 1, Nat.lt_succ_of_le hk⟩).asIdeal := by
        rw [hqlast]
        exact (p.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))).le
      obtain ⟨Q, hqQ, hQprime, hQcomap⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime
          (p ⟨k + 1, Nat.lt_succ_of_le hk⟩).asIdeal q.last.asIdeal hle
      have hlt : q.last < ⟨Q, hQprime⟩ := by
        refine lt_of_le_of_ne hqQ fun heq => ?_
        have h1 : (p ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).asIdeal =
            (p ⟨k + 1, Nat.lt_succ_of_le hk⟩).asIdeal := by
          rw [← hqlast, heq, hQcomap]
        exact (p.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))).ne (PrimeSpectrum.ext h1)
      refine ⟨q.snoc ⟨Q, hQprime⟩ hlt, by simp [hqlen], ?_⟩
      simpa using hQcomap
  obtain ⟨q, hqlen, _⟩ := hlift p.length le_rfl
  rw [← hqlen]
  exact le_iSup (fun s : LTSeries (PrimeSpectrum S) => (s.length : WithBot ℕ∞)) q

/-- Short exact sequence of modules over a ring `R` with outer terms free implies
middle term free. -/
lemma module_free_of_shortExact {R N₁ N₂ N₃ : Type*} [CommRing R]
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₃] [Module R N₃]
    (f : N₁ →ₗ[R] N₂) (g : N₂ →ₗ[R] N₃)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    [Module.Free R N₁] [Module.Free R N₃] :
    Module.Free R N₂ := by
  let b₃ := Module.Free.chooseBasis R N₃
  choose s hs using fun i => hg (b₃ i)
  let σ : N₃ →ₗ[R] N₂ := b₃.constr R s
  have hgσ : g.comp σ = LinearMap.id := by
    apply b₃.ext; intro i; simp [σ, hs]
  have hσ_apply : ∀ z, g (σ z) = z := fun z => LinearMap.congr_fun hgσ z
  let e : (N₁ × N₃) ≃ₗ[R] N₂ :=
    { toFun := fun p => f p.1 + σ p.2
      invFun := fun y =>
        let hker : g (y - σ (g y)) = 0 := by rw [map_sub, hσ_apply, sub_self]
        ⟨((hex _).mp hker).choose, g y⟩
      left_inv := fun ⟨x, z⟩ => by
        have hgy : g (f x + σ z) = z := by
          rw [map_add, (hex _).mpr ⟨x, rfl⟩, zero_add, hσ_apply]
        refine Prod.ext ?_ hgy
        apply hf
        have hker : g (f x + σ z - σ (g (f x + σ z))) = 0 := by rw [map_sub, hσ_apply, sub_self]
        have hspec : f (((hex _).mp hker).choose) = f x + σ z - σ (g (f x + σ z)) :=
          ((hex _).mp hker).choose_spec
        dsimp only
        rw [hspec, hgy, add_sub_cancel_right]
      right_inv := fun y => by
        have hker : g (y - σ (g y)) = 0 := by rw [map_sub, hσ_apply, sub_self]
        have hspec := ((hex _).mp hker).choose_spec
        dsimp only
        rw [hspec, sub_add_cancel]
      map_add' := fun p q => by simp [add_add_add_comm]
      map_smul' := fun r p => by simp [smul_add] }
  exact Module.Free.of_equiv e

/-- If `Localization.Away a ⊗[A] M` is free over `Localization.Away a`, then for any `b : A`,
`Localization.Away (a * b) ⊗[A] M` is free over `Localization.Away (a * b)`. -/
lemma module_free_tensor_away_mul {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (a b : A) [Module.Free (Localization.Away a) (Localization.Away a ⊗[A] M)] :
    Module.Free (Localization.Away (a * b)) (Localization.Away (a * b) ⊗[A] M) := by
  let R₁ := Localization.Away a
  let R₂ := Localization.Away (a * b)
  have hu : IsUnit (algebraMap A R₂ a) := by
    have hmul : IsUnit (algebraMap A R₂ (a * b)) :=
      IsLocalization.Away.algebraMap_isUnit (a * b)
    rw [map_mul] at hmul
    exact isUnit_of_mul_isUnit_left hmul
  let φ : R₁ →+* R₂ := IsLocalization.Away.lift a hu
  let _ : Algebra R₁ R₂ := φ.toAlgebra
  have _ : IsScalarTower A R₁ R₂ :=
    IsScalarTower.of_algebraMap_eq fun r => (IsLocalization.Away.lift_eq a hu r).symm
  let e : R₂ ⊗[R₁] (R₁ ⊗[A] M) ≃ₗ[R₂] R₂ ⊗[A] M :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A R₁ R₂ R₂ M
  exact Module.Free.of_equiv e

/-- Transitivity of freeness over `Localization.Away`: if `a₁' ≠ 0` in `Localization.Away a₀`
makes `Localization.Away a₁' ⊗[Localization.Away a₀] (Localization.Away a₀ ⊗[A] M)` free,
then there exists `a₁ ≠ 0` in `A` such that `Localization.Away (a₀ * a₁) ⊗[A] M` is free. -/
lemma exists_free_tensor_away_of_away {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] {a₀ : A} (ha₀ : a₀ ≠ 0)
    {a₁' : Localization.Away a₀} (ha₁' : a₁' ≠ 0)
    [Module.Free (Localization.Away a₁')
      (Localization.Away a₁' ⊗[Localization.Away a₀] (Localization.Away a₀ ⊗[A] M))] :
    ∃ a : A, a ≠ 0 ∧ Module.Free (Localization.Away a) (Localization.Away a ⊗[A] M) := by
  let R₀ := Localization.Away a₀
  obtain ⟨⟨a₁, ⟨_, k, rfl⟩⟩, ha₁_eq⟩ := IsLocalization.surj (Submonoid.powers a₀) a₁'
  have ha₁ : a₁ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ha₁_eq
    have hu : IsUnit (algebraMap A R₀ (a₀ ^ k)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit a₀).pow k
    exact ha₁' (hu.mul_left_eq_zero.mp ha₁_eq)
  let R₁ := Localization.Away a₁'
  let R₂ := Localization.Away (a₀ * a₁)
  have hu0 : IsUnit (algebraMap A R₂ a₀) :=
    isUnit_of_mul_isUnit_left
      (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (a₀ * a₁))
  have hu1 : IsUnit (algebraMap A R₂ a₁) :=
    isUnit_of_mul_isUnit_right
      (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (a₀ * a₁))
  let ψ₀ : R₀ →+* R₂ := IsLocalization.Away.lift a₀ hu0
  have hu1' : IsUnit (ψ₀ a₁') := by
    have hmul : ψ₀ a₁' * algebraMap A R₂ (a₀ ^ k) = algebraMap A R₂ a₁ := by
      have := congrArg ψ₀ ha₁_eq
      rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at this
      exact this
    have : IsUnit (ψ₀ a₁' * algebraMap A R₂ (a₀ ^ k)) := hmul ▸ hu1
    exact isUnit_of_mul_isUnit_left this
  let ψ₁ : R₁ →+* R₂ := IsLocalization.Away.lift a₁' hu1'
  let _ : Algebra R₀ R₂ := ψ₀.toAlgebra
  have _ : IsScalarTower A R₀ R₂ :=
    IsScalarTower.of_algebraMap_eq fun r => (IsLocalization.Away.lift_eq a₀ hu0 r).symm
  let _ : Algebra R₁ R₂ := ψ₁.toAlgebra
  have _ : IsScalarTower R₀ R₁ R₂ :=
    IsScalarTower.mk fun x y z => by
      have hxy : x • y = algebraMap R₀ R₁ x * y := by
        induction y using Localization.induction_on with
        | H a =>
          rcases a with ⟨r, s⟩
          simp [Algebra.algebraMap_eq_smul_one]
      rw [hxy]
      change ψ₁ (algebraMap R₀ R₁ x * y) * z = ψ₀ x * (ψ₁ y * z)
      rw [map_mul, IsLocalization.Away.lift_eq a₁' hu1' x, mul_assoc]
  let e1 : R₂ ⊗[R₁] (R₁ ⊗[R₀] (R₀ ⊗[A] M)) ≃ₗ[R₂] R₂ ⊗[R₀] (R₀ ⊗[A] M) :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange R₀ R₁ R₂ R₂ (R₀ ⊗[A] M)
  let e2 : R₂ ⊗[R₀] (R₀ ⊗[A] M) ≃ₗ[R₂] R₂ ⊗[A] M :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A R₀ R₂ R₂ M
  exact ⟨a₀ * a₁, mul_ne_zero ha₀ ha₁, Module.Free.of_equiv (e1.trans e2)⟩

/-- Clearing denominators in `K ⊗[R] M` where `K` is the fraction ring of an integral domain `R`. -/
lemma exists_clear_denom_tensor {R K M : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [AddCommGroup M] [Module R M] (z : K ⊗[R] M) :
    ∃ (m : M) (d : nonZeroDivisors R), (algebraMap R K d) • z = (1 : K) ⊗ₜ[R] m := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 1, by simp⟩
  | tmul c m =>
    obtain ⟨⟨a, d⟩, hcd⟩ := IsLocalization.surj (nonZeroDivisors R) c
    refine ⟨a • m, d, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, hcd,
      ← mul_one (algebraMap R K a), ← Algebra.smul_def, TensorProduct.smul_tmul]
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨m₁, d₁, hd₁⟩ := h₁
    obtain ⟨m₂, d₂, hd₂⟩ := h₂
    refine ⟨d₂.1 • m₁ + d₁.1 • m₂, d₁ * d₂, ?_⟩
    rw [Submonoid.coe_mul, map_mul, smul_add, TensorProduct.tmul_add]
    have ht1 : (algebraMap R K d₁.1 * algebraMap R K d₂.1) • z₁ = (1 : K) ⊗ₜ[R] (d₂.1 • m₁) := by
      rw [mul_comm, mul_smul, hd₁, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        ← mul_one (algebraMap R K d₂.1), ← Algebra.smul_def, TensorProduct.smul_tmul]
    have ht2 : (algebraMap R K d₁.1 * algebraMap R K d₂.1) • z₂ = (1 : K) ⊗ₜ[R] (d₁.1 • m₂) := by
      rw [mul_smul, hd₂, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        ← mul_one (algebraMap R K d₁.1), ← Algebra.smul_def, TensorProduct.smul_tmul]
    rw [ht1, ht2]

/-- Clearing `a`-denominators in `Localization.Away a ⊗[A] M`. -/
lemma exists_clear_denom_away {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (a : A) (z : Localization.Away a ⊗[A] M) :
    ∃ (m : M) (k : ℕ), (algebraMap A (Localization.Away a) (a ^ k)) • z = (1 : _) ⊗ₜ[A] m := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul c m =>
    obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hcr⟩ := IsLocalization.surj (Submonoid.powers a) c
    refine ⟨r • m, k, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, hcr,
      ← mul_one (algebraMap A _ r), ← Algebra.smul_def, TensorProduct.smul_tmul]
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨m₁, k₁, hk₁⟩ := h₁
    obtain ⟨m₂, k₂, hk₂⟩ := h₂
    refine ⟨a ^ k₂ • m₁ + a ^ k₁ • m₂, k₁ + k₂, ?_⟩
    rw [pow_add, map_mul, smul_add, TensorProduct.tmul_add]
    have ht1 : (algebraMap A (Localization.Away a) (a ^ k₁) *
        algebraMap A (Localization.Away a) (a ^ k₂)) • z₁ = (1 : _) ⊗ₜ[A] (a ^ k₂ • m₁) := by
      rw [mul_comm, mul_smul, hk₁, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        ← mul_one (algebraMap A _ (a ^ k₂)), ← Algebra.smul_def, TensorProduct.smul_tmul]
    have ht2 : (algebraMap A (Localization.Away a) (a ^ k₁) *
        algebraMap A (Localization.Away a) (a ^ k₂)) • z₂ = (1 : _) ⊗ₜ[A] (a ^ k₁ • m₂) := by
      rw [mul_smul, hk₂, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        ← mul_one (algebraMap A _ (a ^ k₁)), ← Algebra.smul_def, TensorProduct.smul_tmul]
    rw [ht1, ht2]

/-- If `z = (1 : K) ⊗ₜ[R] m = 0` in `K ⊗[R] M` (where `K = FractionRing R`), then `∃ d ≠ 0` in `R`
with `d • m = 0`. -/
lemma exists_annihilator_of_one_tmul_eq_zero {R K M : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup M] [Module R M]
    {m : M} (hm : ((1 : K) ⊗ₜ[R] m : K ⊗[R] M) = 0) :
    ∃ d : R, d ≠ 0 ∧ d • m = 0 := by
  have hloc : IsLocalizedModule (nonZeroDivisors R) (TensorProduct.mk R K M 1) := inferInstance
  obtain ⟨u, hu⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors R)
    (TensorProduct.mk R K M 1)).mp hm
  exact ⟨u.1, mem_nonZeroDivisors_iff_ne_zero.mp u.2, hu⟩

/-- Tensoring a quotient `P ⧸ Ideal.span {h}` of `MvPolynomial (Fin s) A` with `K`
gives a ring equivalent to
`MvPolynomial (Fin s) K ⧸ Ideal.span {MvPolynomial.map (algebraMap A K) h}`. -/
noncomputable def tensorQuotientMvPolyEquiv {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    (s : ℕ) (h : MvPolynomial (Fin s) A) :
    K ⊗[A] (MvPolynomial (Fin s) A ⧸ Ideal.span {h}) ≃+*
      (MvPolynomial (Fin s) K ⧸ Ideal.span {MvPolynomial.map (algebraMap A K) h}) := by
  let f : K ⊗[A] (MvPolynomial (Fin s) A ⧸ Ideal.span {h}) →+*
      (MvPolynomial (Fin s) K ⧸ Ideal.span {MvPolynomial.map (algebraMap A K) h}) :=
    (Algebra.TensorProduct.lift
      ((Ideal.Quotient.mkₐ K _).comp (Algebra.ofId K (MvPolynomial (Fin s) K)))
      (Ideal.Quotient.liftₐ (Ideal.span {h})
        ((Ideal.Quotient.mkₐ A _).comp (MvPolynomial.mapAlgHom (Algebra.ofId A K)))
        fun p hp => by
          obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
          simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.mapAlgHom_apply]
          rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
      (fun _ _ => Commute.all _ _)).toRingHom
  let evAlg : MvPolynomial (Fin s) K →ₐ[K] K ⊗[A] (MvPolynomial (Fin s) A ⧸ Ideal.span {h}) :=
    MvPolynomial.aeval
      (fun i => (1 : K) ⊗ₜ[A] Ideal.Quotient.mk (Ideal.span {h}) (MvPolynomial.X i))
  have heq : ∀ r : MvPolynomial (Fin s) A,
      evAlg (MvPolynomial.map (algebraMap A K) r) =
        (1 : K) ⊗ₜ[A] Ideal.Quotient.mk (Ideal.span {h}) r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C a =>
      simp only [evAlg, MvPolynomial.map_C, MvPolynomial.aeval_C]
      change (algebraMap A K a) ⊗ₜ[A] (1 : MvPolynomial (Fin s) A ⧸ Ideal.span {h}) =
        (1 : K) ⊗ₜ[A] Ideal.Quotient.mk (Ideal.span {h}) (MvPolynomial.C a)
      rw [← mul_one (algebraMap A K a), ← Algebra.smul_def, TensorProduct.smul_tmul]
      congr 1
      exact (Algebra.smul_def (A := MvPolynomial (Fin s) A ⧸ Ideal.span {h}) a 1).trans (mul_one _)
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add, map_add, map_add, TensorProduct.tmul_add, hp₁, hp₂]
    | mul_X p₁ i hp₁ =>
      rw [map_mul, map_mul, hp₁, MvPolynomial.map_X]
      simp only [evAlg, MvPolynomial.aeval_X, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        map_mul]
  have hev : ∀ p ∈ Ideal.span {MvPolynomial.map (algebraMap A K) h}, evAlg p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul]
    have hh : evAlg (MvPolynomial.map (algebraMap A K) h) = 0 := by
      rw [heq h, (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton _)),
        TensorProduct.tmul_zero]
    rw [hh]
    exact zero_mul (evAlg q)
  let g :=
    (Ideal.Quotient.liftₐ (Ideal.span {MvPolynomial.map (algebraMap A K) h}) evAlg hev).toRingHom
  refine RingEquiv.ofRingHom f g ?_ ?_
  · apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change f (evAlg (MvPolynomial.C c)) = _
      simp only [evAlg, MvPolynomial.aeval_C]
      change f (c ⊗ₜ[A] (1 : MvPolynomial (Fin s) A ⧸ Ideal.span {h})) = _
      simp only [f, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul,
        AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Algebra.ofId_apply, map_one, mul_one]
      rfl
    · intro i
      change f (evAlg (MvPolynomial.X i)) = _
      simp only [evAlg, MvPolynomial.aeval_X]
      simp only [f, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul,
        map_one, one_mul, Ideal.Quotient.liftₐ_apply]
      change Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap A K) (MvPolynomial.X i)) =
        Ideal.Quotient.mk _ (MvPolynomial.X i)
      rw [MvPolynomial.map_X]
  · apply RingHom.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add x y hx hy =>
      change g (f (x + y)) = x + y
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hx hy
    | tmul c q =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      change g (f (c ⊗ₜ[A] Ideal.Quotient.mk (Ideal.span {h}) r)) = _
      have hf : f (c ⊗ₜ[A] Ideal.Quotient.mk (Ideal.span {h}) r) =
          Ideal.Quotient.mk _ (MvPolynomial.C c * MvPolynomial.map (algebraMap A K) r) := by
        simp only [f, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul,
          AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Algebra.ofId_apply,
          Ideal.Quotient.liftₐ_apply, map_mul]
        rfl
      rw [hf]
      change evAlg (MvPolynomial.C c * MvPolynomial.map (algebraMap A K) r) = _
      rw [map_mul, MvPolynomial.aeval_C, heq r]
      change (c ⊗ₜ[A] (1 : MvPolynomial (Fin s) A ⧸ Ideal.span {h})) *
          ((1 : K) ⊗ₜ[A] Ideal.Quotient.mk (Ideal.span {h}) r) = _
      simp [Algebra.TensorProduct.tmul_mul_tmul]

lemma module_free_away_of_shortExact_single {A N₁ N₂ N₃ : Type u} [CommRing A]
    [AddCommGroup N₁] [Module A N₁] [AddCommGroup N₂] [Module A N₂] [AddCommGroup N₃] [Module A N₃]
    (a : A) (fA : N₁ →ₗ[A] N₂) (gA : N₂ →ₗ[A] N₃)
    (hf : Function.Injective fA) (hg : Function.Surjective gA) (hex : Function.Exact fA gA)
    [Module.Free (Localization.Away a) (Localization.Away a ⊗[A] N₁)]
    [Module.Free (Localization.Away a) (Localization.Away a ⊗[A] N₃)] :
    Module.Free (Localization.Away a) (Localization.Away a ⊗[A] N₂) := by
  have hf_bc : Function.Injective (fA.baseChange (Localization.Away a)) := by
    rw [show ⇑(fA.baseChange _) = ⇑(fA.lTensor _) from LinearMap.baseChange_eq_ltensor _]
    exact Module.Flat.lTensor_preserves_injective_linearMap fA hf
  have hg_bc : Function.Surjective (gA.baseChange (Localization.Away a)) :=
    LinearMap.baseChange_surjective _ hg
  have hex_bc : Function.Exact (fA.baseChange (Localization.Away a))
      (gA.baseChange (Localization.Away a)) := by
    intro x
    change (gA.lTensor _) x = 0 ↔ ∃ y, (fA.lTensor _) y = x
    exact lTensor_exact _ hex hg x
  exact module_free_of_shortExact _ _ hf_bc hg_bc hex_bc

/-- Step A of Generic Freeness: if `B` is a domain finite over `MvPolynomial (Fin s) A`,
and we have generic freeness in Krull dimension `< s`, then `B` is generically free over `A`. -/
lemma generic_freeness_of_finite_mvPoly {A B : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [CommRing B] [IsDomain B] [Algebra A B] {s : ℕ}
    (g : MvPolynomial (Fin s) A →ₐ[A] B) (hg_fin : g.Finite)
    (hIH : ∀ d < s, ∀ (B₁ : Type u) [CommRing B₁] [Algebra A B₁] [Algebra.FiniteType A B₁],
      ringKrullDim (FractionRing A ⊗[A] B₁) ≤ (d : WithBot ℕ∞) →
      ∀ (Q : Type u) [AddCommGroup Q] [Module B₁ Q] [Module.Finite B₁ Q],
        let _ : Module A Q := Module.compHom Q (algebraMap A B₁)
        ∃ a : A, a ≠ 0 ∧ Module.Free (Localization.Away a) (Localization.Away a ⊗[A] Q)) :
    ∃ a : A, a ≠ 0 ∧ Module.Free (Localization.Away a) (Localization.Away a ⊗[A] B) := by
  classical
  let P := MvPolynomial (Fin s) A
  let _ : Algebra P B := g.toRingHom.toAlgebra
  have _ : IsScalarTower A P B := IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  have _ : Module.Finite P B := hg_fin
  let L := FractionRing P
  have _ : Module.Finite L (L ⊗[P] B) := inferInstance
  let _ : Module.Free L (L ⊗[P] B) := Module.Free.of_divisionRing L (L ⊗[P] B)
  let bL := Module.Free.chooseBasis L (L ⊗[P] B)
  let ι := Module.Free.ChooseBasisIndex L (L ⊗[P] B)
  have _ : Finite ι := Module.Finite.finite_basis bL
  have _ : Fintype ι := Fintype.ofFinite ι
  choose v d hv using fun i : ι => exists_clear_denom_tensor (bL i)
  let φ : (ι → P) →ₗ[P] B := Fintype.linearCombination P v
  have hdu : ∀ i : ι, algebraMap P L (d i).1 ≠ 0 := fun i h0 =>
    mem_nonZeroDivisors_iff_ne_zero.mp (d i).2
      (IsFractionRing.injective P L (h0.trans (map_zero _).symm))
  let bL' : Module.Basis ι L (L ⊗[P] B) := bL.unitsSMul (fun i : ι => Units.mk0 _ (hdu i))
  have hφL_bij : Function.Bijective (φ.baseChange L) := by
    let e : L ⊗[P] (ι → P) ≃ₗ[L] (ι → L) := TensorProduct.piScalarRight P L L ι
    have hcomp : (φ.baseChange L).comp e.symm.toLinearMap = bL'.equivFun.symm.toLinearMap := by
      apply (Pi.basisFun L ι).ext
      intro i
      have he : e.symm (Pi.single i (1 : L)) = (1 : L) ⊗ₜ[P] Pi.single i (1 : P) := by
        apply e.injective
        ext j
        simp [e, Pi.single_apply]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Pi.basisFun_apply, he,
        LinearMap.baseChange_tmul]
      have hφi : φ (Pi.single i (1 : P)) = v i := by simp [φ]
      rw [hφi, ← hv i]
      simp [bL', Module.Basis.unitsSMul_apply, Units.smul_def]
    have h1 : Function.Bijective ((φ.baseChange L).comp e.symm.toLinearMap) := by
      rw [hcomp]; exact bL'.equivFun.symm.bijective
    exact (Function.Bijective.of_comp_iff _ e.symm.bijective).mp h1
  -- Deduce `φ` is injective!
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h0 : φ.baseChange L ((1 : L) ⊗ₜ[P] c) = 0 := by
      rw [LinearMap.baseChange_tmul, hc, TensorProduct.tmul_zero]
    have hc0 : ((1 : L) ⊗ₜ[P] c : L ⊗[P] (ι → P)) = 0 := hφL_bij.1 (h0.trans (map_zero _).symm)
    obtain ⟨r, hr0, hrc⟩ := exists_annihilator_of_one_tmul_eq_zero hc0
    funext i
    have hi : r * c i = 0 := by simpa using congrFun hrc i
    exact (mul_eq_zero.mp hi).resolve_left hr0
  -- Cokernel `C := B ⧸ LinearMap.range φ` is killed by some nonzero `h ∈ P`!
  let C := B ⧸ LinearMap.range φ
  have _ : Module.Finite P C := Module.Finite.of_surjective (LinearMap.range φ).mkQ
    (Submodule.mkQ_surjective _)
  have hLC_sub : Subsingleton (L ⊗[P] C) := by
    have hex : Function.Exact (φ.baseChange L) ((LinearMap.range φ).mkQ.baseChange L) := by
      have hex0 : Function.Exact φ (LinearMap.range φ).mkQ := by
        rw [LinearMap.exact_iff, Submodule.ker_mkQ]
      intro x
      change ((LinearMap.range φ).mkQ.lTensor L) x = 0 ↔ ∃ y, (φ.lTensor L) y = x
      exact lTensor_exact L hex0 (Submodule.mkQ_surjective _) x
    have hsurj : Function.Surjective ((LinearMap.range φ).mkQ.baseChange L) :=
      LinearMap.baseChange_surjective L (Submodule.mkQ_surjective _)
    refine ⟨fun x y => ?_⟩
    have hz : ∀ z : L ⊗[P] C, z = 0 := by
      intro z
      obtain ⟨w, rfl⟩ := hsurj z
      obtain ⟨u, rfl⟩ := hφL_bij.2 w
      exact (hex _).mpr ⟨u, rfl⟩
    rw [hz x, hz y]
  obtain ⟨tC, htC⟩ := Module.Finite.fg_top (R := P) (M := C)
  choose hc hhc_ne hhc_kill using fun x : tC =>
    exists_annihilator_of_one_tmul_eq_zero (R := P) (K := L) (m := x.1) (Subsingleton.elim _ _)
  let h : P := ∏ x : tC, hc x
  have hh_ne : h ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => hhc_ne x
  have hh_kill : ∀ c : C, h • c = 0 := by
    intro c
    have hc_mem : c ∈ Submodule.span P (tC : Set C) := htC.symm ▸ Submodule.mem_top
    induction hc_mem using Submodule.span_induction with
    | mem y hy =>
      have hdvd : hc ⟨y, hy⟩ ∣ h := Finset.dvd_prod_of_mem hc (Finset.mem_univ (⟨y, hy⟩ : tC))
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, mul_comm, mul_smul, hhc_kill ⟨y, hy⟩, smul_zero]
    | zero => simp
    | add u v _ _ hu hv => rw [smul_add, hu, hv, add_zero]
    | smul p u _ hu => rw [smul_comm, hu, smul_zero]
  -- `ι → P` is FREE over `A`!
  have hP_free : Module.Free A P := Module.Free.of_basis (MvPolynomial.basisMonomials (Fin s) A)
  have hιP_free : Module.Free A (ι → P) := inferInstance
  let φA : (ι → P) →ₗ[A] B :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := fun r x => by
        change φ (r • x) = r • φ x
        rw [← algebraMap_smul P r x, φ.map_smul, algebraMap_smul] }
  let mkQA : B →ₗ[A] C :=
    { toFun := (LinearMap.range φ).mkQ
      map_add' := (LinearMap.range φ).mkQ.map_add
      map_smul' := fun r x => by
        change (LinearMap.range φ).mkQ (r • x) = r • (LinearMap.range φ).mkQ x
        rw [← algebraMap_smul P r x, (LinearMap.range φ).mkQ.map_smul, algebraMap_smul] }
  have hmkQ_surj : Function.Surjective mkQA := Submodule.mkQ_surjective (LinearMap.range φ)
  have hex_A : Function.Exact φA mkQA := fun b => by
    change (LinearMap.range φ).mkQ b = 0 ↔ ∃ c, φ c = b
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl
  -- Now split on `s = 0` vs `s = d + 1`!
  cases s with
  | zero =>
    let eP : P ≃ₐ[A] A := MvPolynomial.isEmptyAlgEquiv A (Fin 0)
    let a : A := eP h
    have ha : a ≠ 0 := fun h0 => hh_ne (eP.injective (h0.trans (map_zero _).symm))
    have ha_kill : ∀ c : C, a • c = 0 := by
      intro c
      have hC : MvPolynomial.C a = h := by
        apply eP.injective
        exact eP.commutes a
      have : a • c = (MvPolynomial.C a) • c := (algebraMap_smul P a c).symm
      rw [this, hC, hh_kill c]
    refine ⟨a, ha, ?_⟩
    have hAC_sub : Subsingleton (Localization.Away a ⊗[A] C) := by
      refine ⟨fun x y => ?_⟩
      have hz : ∀ z : Localization.Away a ⊗[A] C, z = 0 := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => rfl
        | add u w hu hw => rw [hu, hw, add_zero]
        | tmul r c =>
          obtain ⟨u, hu_eq⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a
          have hmul : ((algebraMap A (Localization.Away a) a * r) ⊗ₜ[A] c :
              Localization.Away a ⊗[A] C) = 0 := by
            rw [← Algebra.smul_def, TensorProduct.smul_tmul, ha_kill c, TensorProduct.tmul_zero]
          have hr : r = ((u⁻¹ : (Localization.Away a)ˣ) : Localization.Away a) *
              (algebraMap A (Localization.Away a) a * r) := by
            rw [← mul_assoc, ← hu_eq, Units.inv_mul, one_mul]
          rw [hr]
          change ((u⁻¹ : (Localization.Away a)ˣ) : Localization.Away a) •
            ((algebraMap A (Localization.Away a) a * r) ⊗ₜ[A] c) = 0
          rw [hmul, smul_zero]
      rw [hz x, hz y]
    have _ : Module.Free (Localization.Away a) (Localization.Away a ⊗[A] C) :=
      Module.Free.of_subsingleton _ _
    have _ : Module.Free (Localization.Away a) (Localization.Away a ⊗[A] (ι → P)) := inferInstance
    exact module_free_away_of_shortExact_single a φA mkQA hφ_inj hmkQ_surj hex_A
  | succ d_dim =>
    let B₁ := P ⧸ Ideal.span {h}
    have hB₁_ft : Algebra.FiniteType A B₁ :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ A (Ideal.span {h}))
        Ideal.Quotient.mk_surjective
    -- Endow `C` with a `B₁`-module structure (since `h` kills `C`).
    have hI_kill : ∀ p ∈ Ideal.span {h}, ∀ c : C, p • c = 0 := by
      intro p hp c
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [mul_comm, mul_smul, hh_kill c, smul_zero]
    let _ : Module B₁ C :=
      { smul := fun q c => Quotient.liftOn' q (fun p => p • c) fun p₁ p₂ hrel => by
          have hsub : p₁ - p₂ ∈ Ideal.span {h} := by
            have := (Submodule.quotientRel_def (Ideal.span {h})).mp hrel
            exact neg_mem_iff.mp (by simpa [sub_eq_add_neg, add_comm] using this)
          exact sub_eq_zero.mp (by rw [← sub_smul, hI_kill _ hsub c])
        one_smul := fun c => one_smul P c
        mul_smul := fun q₁ q₂ c => by
          obtain ⟨p₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
          obtain ⟨p₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
          exact mul_smul p₁ p₂ c
        smul_zero := fun q => by
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
          exact smul_zero p
        smul_add := fun q c₁ c₂ => by
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
          exact smul_add p c₁ c₂
        add_smul := fun q₁ q₂ c => by
          obtain ⟨p₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
          obtain ⟨p₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
          exact add_smul p₁ p₂ c
        zero_smul := fun c => zero_smul P c }
    have hC_fin_B₁ : Module.Finite B₁ C := by
      refine ⟨⟨tC, ?_⟩⟩
      rw [eq_top_iff]
      intro c hc_top
      clear hc_top
      have hc_mem : c ∈ Submodule.span P (tC : Set C) := htC.symm ▸ Submodule.mem_top
      induction hc_mem using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span hy
      | zero => exact Submodule.zero_mem _
      | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
      | smul p u _ hu =>
        exact (Submodule.span B₁ (tC : Set C)).smul_mem (Ideal.Quotient.mk (Ideal.span {h}) p) hu
    -- Bound `ringKrullDim (FractionRing A ⊗[A] B₁) ≤ d_dim`!
    have hdim_B₁ : ringKrullDim (FractionRing A ⊗[A] B₁) ≤ (d_dim : WithBot ℕ∞) := by
      let K := FractionRing A
      let hK := MvPolynomial.map (algebraMap A K) h
      have hhK_ne : hK ≠ 0 := by
        intro h0
        have hinj_map : Function.Injective (MvPolynomial.map (algebraMap A K) :
            MvPolynomial (Fin (d_dim + 1)) A →+* MvPolynomial (Fin (d_dim + 1)) K) :=
          MvPolynomial.map_injective (algebraMap A K) (IsFractionRing.injective A K)
        exact hh_ne (hinj_map (h0.trans (map_zero _).symm))
      have hhK_nzd : hK ∈ nonZeroDivisors (MvPolynomial (Fin (d_dim + 1)) K) :=
        mem_nonZeroDivisors_of_ne_zero hhK_ne
      have hsucc := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hhK_nzd
      have hmv :
          ringKrullDim (MvPolynomial (Fin (d_dim + 1)) K) = ((d_dim + 1 : ℕ) : WithBot ℕ∞) := by
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
          Nat.card_fin, zero_add]
      rw [hmv] at hsucc
      rw [ringKrullDim_eq_of_ringEquiv (tensorQuotientMvPolyEquiv (d_dim + 1) h)]
      cases hr : ringKrullDim (MvPolynomial (Fin (d_dim + 1)) K ⧸ Ideal.span {hK}) with
      | bot => exact bot_le
      | coe x =>
        rw [hr] at hsucc
        have hx : x + 1 ≤ (d_dim + 1 : ℕ) := by exact_mod_cast hsucc
        have hxd : x ≤ (d_dim : ℕ∞) := by
          cases x with
          | top => simp at hx
          | coe m =>
            have : m + 1 ≤ d_dim + 1 := by exact_mod_cast hx
            exact_mod_cast (Nat.le_of_succ_le_succ this)
        exact_mod_cast hxd
    -- Apply `hIH` to `(B₁, C)`!
    obtain ⟨a, ha, hfree_C⟩ := hIH d_dim (Nat.lt_succ_self d_dim) B₁ hdim_B₁ C
    refine ⟨a, ha, ?_⟩
    -- Notice `Module.compHom C (algebraMap A B₁)` equals the original `Module A C` by `Module.ext`!
    have hmod_eq : Module.compHom C (algebraMap A B₁) = (inferInstance : Module A C) := by
      ext r c
      change (MvPolynomial.C r : P) • c = r • c
      exact algebraMap_smul P r c
    have hfree_C' : Module.Free (Localization.Away a) (Localization.Away a ⊗[A] C) := by
      rwa [hmod_eq] at hfree_C
    have _ : Module.Free (Localization.Away a) (Localization.Away a ⊗[A] C) := hfree_C'
    have _ : Module.Free (Localization.Away a) (Localization.Away a ⊗[A] (ι → P)) := inferInstance
    exact module_free_away_of_shortExact_single a φA mkQA hφ_inj hmkQ_surj hex_A

/-- Step B of Generic Freeness: clear denominators of Noether Normalization
`g : MvPolynomial (Fin s) (FractionRing A) →ₐ[FractionRing A] (FractionRing A ⊗[A] B)`
to obtain `a₀ ≠ 0` in `A` and a finite `Localization.Away a₀`-algebra hom
`g' : MvPolynomial (Fin s) (Localization.Away a₀) →ₐ[Localization.Away a₀]
  (Localization.Away a₀ ⊗[A] B)`. -/
lemma clear_denoms_noether_normalization {A B : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [CommRing B] [IsDomain B] [Algebra A B] [Algebra.FiniteType A B]
    (hinj : Function.Injective (algebraMap A B)) {s : ℕ}
    (g : MvPolynomial (Fin s) (FractionRing A) →ₐ[FractionRing A] (FractionRing A ⊗[A] B))
    (hg_fin : g.Finite) :
    ∃ (a₀ : A) (_ : a₀ ≠ 0),
      IsDomain (Localization.Away a₀ ⊗[A] B) ∧
      ∃ g' : MvPolynomial (Fin s) (Localization.Away a₀) →ₐ[Localization.Away a₀]
          (Localization.Away a₀ ⊗[A] B), g'.Finite := by
  classical
  let K := FractionRing A
  choose bX dX hdX using fun i : Fin s => exists_clear_denom_tensor (g (MvPolynomial.X i))
  obtain ⟨genB, hgenB⟩ := (‹Algebra.FiniteType A B›).out
  have hg_int : g.IsIntegral := RingHom.IsIntegral.of_finite hg_fin
  choose poly hpoly_monic hpoly_eval using fun x : genB => hg_int ((1 : K) ⊗ₜ[A] x.1)
  let coeffDenoms (p : MvPolynomial (Fin s) K) : nonZeroDivisors A :=
    ∏ μ ∈ p.support, (IsLocalization.surj (nonZeroDivisors A) (p.coeff μ)).choose.2
  let polyDenom (x : genB) : nonZeroDivisors A :=
    ∏ j ∈ Finset.range ((poly x).natDegree + 1), coeffDenoms ((poly x).coeff j)
  let a₀_sub : nonZeroDivisors A :=
    (∏ i : Fin s, dX i) * (∏ x : genB, polyDenom x)
  let a₀ : A := a₀_sub.1
  have ha₀ : a₀ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a₀_sub.2
  let A' := Localization.Away a₀
  have hunit_of_dvd : ∀ d : A, d ∣ a₀ → IsUnit (algebraMap A A' d) := by
    intro d ⟨c, hc⟩
    have h1 : IsUnit (algebraMap A A' (d * c)) := hc ▸ IsLocalization.Away.algebraMap_isUnit a₀
    rw [map_mul] at h1
    exact isUnit_of_mul_isUnit_left h1
  -- Build `ιA' : A' →ₐ[A] K` and `ιB : A' ⊗[A] B →ₐ[A] K ⊗[A] B`.
  have ha₀_K_unit : IsUnit (algebraMap A K a₀) := isUnit_iff_ne_zero.mpr
    (fun h0 => ha₀ (IsFractionRing.injective A K (h0.trans (map_zero _).symm)))
  let ιA'_ring : A' →+* K := IsLocalization.Away.lift a₀ ha₀_K_unit
  let ιA' : A' →ₐ[A] K :=
    { ιA'_ring with commutes' := fun r => IsLocalization.Away.lift_eq a₀ ha₀_K_unit r }
  let ιB : (A' ⊗[A] B) →ₐ[A] (K ⊗[A] B) := Algebra.TensorProduct.map ιA' (AlgHom.id A B)
  -- `ιB` is injective and `A' ⊗[A] B` is a domain!
  have hιB_inj : Function.Injective ιB := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨b, k, hbk⟩ := exists_clear_denom_away a₀ z
    have h1 : ((1 : K) ⊗ₜ[A] b : K ⊗[A] B) = 0 := by
      have := congrArg ιB hbk
      have hlhs : ιB ((algebraMap A A' (a₀ ^ k)) • z) = 0 := by
        rw [algebraMap_smul, map_smul, hz, smul_zero]
      rw [hlhs] at this
      simpa [ιB] using this.symm
    obtain ⟨d, hd, hdb⟩ := exists_annihilator_of_one_tmul_eq_zero h1
    have hb0 : b = 0 := by
      have : algebraMap A B d * b = 0 := by simpa [Algebra.smul_def] using hdb
      exact (mul_eq_zero.mp this).resolve_left (fun h0 => hd (hinj (h0.trans (map_zero _).symm)))
    rw [hb0, TensorProduct.tmul_zero] at hbk
    have hu : IsUnit (algebraMap A A' (a₀ ^ k)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit a₀).pow k
    obtain ⟨u, hu_eq⟩ := hu
    have : z = (u⁻¹ : A'ˣ) • ((algebraMap A A' (a₀ ^ k)) • z) := by
      rw [← hu_eq, Units.smul_def, smul_smul, Units.inv_mul, one_smul]
    rw [this, hbk, smul_zero]
  have hAB_dom : IsDomain (A' ⊗[A] B) := by
    have _ : Nontrivial (A' ⊗[A] B) := by
      refine ⟨⟨1 ⊗ₜ 1, 0, fun h0 => ?_⟩⟩
      have h1 : ((1 : K) ⊗ₜ[A] (1 : B) : K ⊗[A] B) = 0 := by
        have := congrArg ιB h0; simpa [ιB] using this
      obtain ⟨d, hd, hd1⟩ := exists_annihilator_of_one_tmul_eq_zero h1
      exact hd (hinj
        ((by simpa [Algebra.smul_def] using hd1 : algebraMap A B d = 0).trans (map_zero _).symm))
    have _ : NoZeroDivisors (A' ⊗[A] B) := ⟨fun {z₁ z₂} hz => by
      obtain ⟨b₁, k₁, hk₁⟩ := exists_clear_denom_away a₀ z₁
      obtain ⟨b₂, k₂, hk₂⟩ := exists_clear_denom_away a₀ z₂
      have hmul : ((1 : A') ⊗ₜ[A] (b₁ * b₂) : A' ⊗[A] B) = 0 := by
        have : ((1 : A') ⊗ₜ[A] b₁ : A' ⊗[A] B) * ((1 : A') ⊗ₜ[A] b₂) = 0 := by
          rw [← hk₁, ← hk₂, smul_mul_smul_comm, hz, smul_zero]
        simpa [Algebra.TensorProduct.tmul_mul_tmul] using this
      have hK0 : ((1 : K) ⊗ₜ[A] (b₁ * b₂) : K ⊗[A] B) = 0 := by
        have := congrArg ιB hmul; simpa [ιB] using this
      obtain ⟨d, hd, hdb⟩ := exists_annihilator_of_one_tmul_eq_zero hK0
      have hb12 : b₁ * b₂ = 0 := by
        have : algebraMap A B d * (b₁ * b₂) = 0 := by simpa [Algebra.smul_def] using hdb
        exact (mul_eq_zero.mp this).resolve_left (fun h0 => hd (hinj (h0.trans (map_zero _).symm)))
      rcases mul_eq_zero.mp hb12 with hb1 | hb2
      · left
        rw [hb1, TensorProduct.tmul_zero] at hk₁
        have hu : IsUnit (algebraMap A A' (a₀ ^ k₁)) := by
          rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit a₀).pow k₁
        obtain ⟨u, hu_eq⟩ := hu
        have : z₁ = (u⁻¹ : A'ˣ) • ((algebraMap A A' (a₀ ^ k₁)) • z₁) := by
          rw [← hu_eq, Units.smul_def, smul_smul, Units.inv_mul, one_smul]
        rw [this, hk₁, smul_zero]
      · right
        rw [hb2, TensorProduct.tmul_zero] at hk₂
        have hu : IsUnit (algebraMap A A' (a₀ ^ k₂)) := by
          rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit a₀).pow k₂
        obtain ⟨u, hu_eq⟩ := hu
        have : z₂ = (u⁻¹ : A'ˣ) • ((algebraMap A A' (a₀ ^ k₂)) • z₂) := by
          rw [← hu_eq, Units.smul_def, smul_smul, Units.inv_mul, one_smul]
        rw [this, hk₂, smul_zero]⟩
    exact NoZeroDivisors.to_isDomain _
  -- Helper: lift any `c : K` whose `IsLocalization.surj` denominator divides `a₀` to `A'`.
  have hliftK : ∀ c : K, (IsLocalization.surj (nonZeroDivisors A) c).choose.2.1 ∣ a₀ →
      ∃ c' : A', ιA' c' = c := by
    intro c hdvd
    let nd := (IsLocalization.surj (nonZeroDivisors A) c).choose
    have hspec : c * algebraMap A K nd.2.1 = algebraMap A K nd.1 :=
      (IsLocalization.surj (nonZeroDivisors A) c).choose_spec
    obtain ⟨u, hu⟩ := hunit_of_dvd nd.2.1 hdvd
    refine ⟨(u⁻¹ : A'ˣ) * algebraMap A A' nd.1, ?_⟩
    have hdK_ne : algebraMap A K nd.2.1 ≠ 0 := fun h0 =>
      mem_nonZeroDivisors_iff_ne_zero.mp nd.2.2
        (IsFractionRing.injective A K (h0.trans (map_zero _).symm))
    apply mul_right_cancel₀ hdK_ne
    rw [hspec, ← ιA'.commutes nd.2.1, ← map_mul, ← hu, mul_right_comm, Units.inv_mul, one_mul,
      ιA'.commutes]
  -- Lift `g (X i)` to `gX i : A' ⊗[A] B`!
  have hdX_dvd : ∀ i : Fin s, (dX i).1 ∣ a₀ := fun i =>
    dvd_mul_of_dvd_left (by
      have h1 : dX i ∣ ∏ j : Fin s, dX j := Finset.dvd_prod_of_mem dX (Finset.mem_univ i)
      obtain ⟨q, hq⟩ := h1
      exact ⟨q.1, congrArg Subtype.val hq⟩) _
  let uX : Fin s → A'ˣ := fun i => (hunit_of_dvd (dX i).1 (hdX_dvd i)).unit
  let gX : Fin s → (A' ⊗[A] B) := fun i => ((uX i)⁻¹ : A'ˣ) ⊗ₜ[A] bX i
  have hgX : ∀ i : Fin s, ιB (gX i) = g (MvPolynomial.X i) := by
    intro i
    have hdK_ne : algebraMap A K (dX i).1 ≠ 0 := fun h0 =>
      mem_nonZeroDivisors_iff_ne_zero.mp (dX i).2
        (IsFractionRing.injective A K (h0.trans (map_zero _).symm))
    have hsmul : (algebraMap A K (dX i).1) • ιB (gX i) =
        (algebraMap A K (dX i).1) • g (MvPolynomial.X i) := by
      rw [hdX i]
      change (algebraMap A K (dX i).1) • (ιA' ((uX i)⁻¹ : A'ˣ) ⊗ₜ[A] bX i) = (1 : K) ⊗ₜ[A] bX i
      rw [TensorProduct.smul_tmul', smul_eq_mul, ← ιA'.commutes (dX i).1, ← map_mul]
      have hu_eq : algebraMap A A' (dX i).1 = (uX i : A') := (IsUnit.unit_spec _).symm
      rw [hu_eq, Units.mul_inv, map_one]
    have h1 := congrArg ((algebraMap A K (dX i).1)⁻¹ • ·) hsmul
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hdK_ne, one_smul, one_smul] at h1
    exact h1
  let g' : MvPolynomial (Fin s) A' →ₐ[A'] (A' ⊗[A] B) := MvPolynomial.aeval gX
  have hsq : ιB.toRingHom.comp g'.toRingHom =
      g.toRingHom.comp (MvPolynomial.map ιA'.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro a'
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, g',
        MvPolynomial.aeval_C, MvPolynomial.map_C]
      change ιB (a' ⊗ₜ[A] (1 : B)) = g (MvPolynomial.C (ιA' a'))
      simp only [ιB, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      have hgC : g (MvPolynomial.C (ιA' a')) = (ιA' a') ⊗ₜ[A] (1 : B) := g.commutes (ιA' a')
      exact hgC.symm
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, g',
        MvPolynomial.aeval_X, MvPolynomial.map_X, hgX i]
  -- Lift each `poly x` (`x : genB`) to a monic polynomial over `MvPolynomial (Fin s) A'`!
  have hgen_int : ∀ x : genB, RingHom.IsIntegralElem g'.toRingHom ((1 : A') ⊗ₜ[A] x.1) := by
    intro x
    have hcoeff_lift : ∀ j ≤ (poly x).natDegree,
        ∃ q : MvPolynomial (Fin s) A', MvPolynomial.map ιA'.toRingHom q = (poly x).coeff j := by
      intro j hj
      set p := (poly x).coeff j
      have hμ_lift : ∀ μ ∈ p.support, ∃ c' : A', ιA' c' = p.coeff μ := by
        intro μ hμ
        apply hliftK (p.coeff μ)
        have h1 : (IsLocalization.surj (nonZeroDivisors A) (p.coeff μ)).choose.2 ∣ coeffDenoms p :=
          Finset.dvd_prod_of_mem _ hμ
        have h2 : coeffDenoms p ∣ polyDenom x :=
          Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
        have h3 : polyDenom x ∣ ∏ y : genB, polyDenom y :=
          Finset.dvd_prod_of_mem _ (Finset.mem_univ x)
        have h4 : (IsLocalization.surj (nonZeroDivisors A) (p.coeff μ)).choose.2 ∣ a₀_sub :=
          dvd_mul_of_dvd_right (h1.trans (h2.trans h3)) _
        obtain ⟨r, hr⟩ := h4
        exact ⟨r.1, congrArg Subtype.val hr⟩
      choose cLift hcLift using hμ_lift
      let q : MvPolynomial (Fin s) A' :=
        ∑ μ ∈ p.support.attach, MvPolynomial.monomial μ.1 (cLift μ.1 μ.2)
      refine ⟨q, ?_⟩
      simp only [q, map_sum, MvPolynomial.map_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      conv_rhs => rw [p.as_sum]
      rw [← Finset.sum_attach p.support (fun μ => MvPolynomial.monomial μ (p.coeff μ))]
      exact Finset.sum_congr rfl fun μ _ => congrArg (MvPolynomial.monomial μ.1) (hcLift μ.1 μ.2)
    choose qCoeff hqCoeff using hcoeff_lift
    let N := (poly x).natDegree
    let poly'' : Polynomial (MvPolynomial (Fin s) A') :=
      Polynomial.X ^ N + ∑ j ∈ (Finset.range N).attach,
        Polynomial.C (qCoeff j.1 (Nat.le_of_lt (Finset.mem_range.mp j.2))) * Polynomial.X ^ j.1
    have hpoly''_monic : poly''.Monic := by
      apply Polynomial.monic_X_pow_add
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun j _ => ?_
      refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le j.1 _) ?_
      exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp j.2)
    have hpoly''_map : Polynomial.map (MvPolynomial.map ιA'.toRingHom) poly'' = poly x := by
      ext j
      simp only [poly'', Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.coeff_add,
        Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hjN : j = N
      · subst hjN
        have hsum0 : ∑ k ∈ (Finset.range N).attach,
            (if N = k.1 then MvPolynomial.map ιA'.toRingHom
              (qCoeff k.1 (Nat.le_of_lt (Finset.mem_range.mp k.2))) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k _
          rw [if_neg (ne_of_gt (Finset.mem_range.mp k.2))]
        rw [if_pos rfl, hsum0, add_zero, (hpoly_monic x).coeff_natDegree]
      · rw [if_neg hjN, zero_add]
        by_cases hjlt : j < N
        · rw [Finset.sum_eq_single ⟨j, Finset.mem_range.mpr hjlt⟩]
          · rw [if_pos rfl, hqCoeff j (Nat.le_of_lt hjlt)]
          · intro k _ hkne
            rw [if_neg (fun h => hkne (Subtype.ext h.symm))]
          · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
        · have hsum0 : ∑ k ∈ (Finset.range N).attach,
              (if j = k.1 then MvPolynomial.map ιA'.toRingHom
                (qCoeff k.1 (Nat.le_of_lt (Finset.mem_range.mp k.2))) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro k _
            rw [if_neg (fun (h : j = k.1) => hjlt (h ▸ Finset.mem_range.mp k.2))]
          rw [hsum0, (Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_ne (not_lt.mp hjlt) (Ne.symm hjN))).symm]
    refine ⟨poly'', hpoly''_monic, ?_⟩
    apply hιB_inj
    rw [map_zero]
    have hev : ιB.toRingHom (Polynomial.eval₂ g'.toRingHom ((1 : A') ⊗ₜ[A] x.1) poly'') =
        Polynomial.eval₂ (ιB.toRingHom.comp g'.toRingHom) ((1 : K) ⊗ₜ[A] x.1) poly'' := by
      rw [Polynomial.hom_eval₂]
      simp [ιB]
    change ιB.toRingHom (Polynomial.eval₂ g'.toRingHom ((1 : A') ⊗ₜ[A] x.1) poly'') = 0
    rw [hev, hsq, ← Polynomial.eval₂_map, hpoly''_map]
    exact hpoly_eval x
  -- Every element of `A' ⊗[A] B` is integral over `g'`, since `A' ⊗[A] B` is
  -- generated by `1 ⊗ genB`!
  have hg'_int : g'.IsIntegral := by
    let _ : Algebra (MvPolynomial (Fin s) A') (A' ⊗[A] B) := g'.toRingHom.toAlgebra
    have _ : IsScalarTower A' (MvPolynomial (Fin s) A') (A' ⊗[A] B) :=
      IsScalarTower.of_algebraMap_eq fun r => (g'.commutes r).symm
    have hgen_top : Algebra.adjoin (MvPolynomial (Fin s) A')
        ((fun x : B => ((1 : A') ⊗ₜ[A] x : A' ⊗[A] B)) '' (genB : Set B)) = ⊤ := by
      rw [eq_top_iff]
      intro z hz_top
      clear hz_top
      induction z using TensorProduct.induction_on with
      | zero => exact Subalgebra.zero_mem _
      | add u w hu hw => exact Subalgebra.add_mem _ hu hw
      | tmul c b =>
        have hb : b ∈ Algebra.adjoin A (genB : Set B) := hgenB.symm ▸ Algebra.mem_top
        have h1b : ((1 : A') ⊗ₜ[A] b : A' ⊗[A] B) ∈
            Algebra.adjoin (MvPolynomial (Fin s) A')
              ((fun x : B => ((1 : A') ⊗ₜ[A] x : A' ⊗[A] B)) '' (genB : Set B)) := by
          induction hb using Algebra.adjoin_induction with
          | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
          | algebraMap r =>
            have : ((1 : A') ⊗ₜ[A] algebraMap A B r : A' ⊗[A] B) =
                algebraMap (MvPolynomial (Fin s) A') (A' ⊗[A] B)
                  (MvPolynomial.C (algebraMap A A' r)) := by
              change ((1 : A') ⊗ₜ[A] algebraMap A B r : A' ⊗[A] B) =
                g' (MvPolynomial.C (algebraMap A A' r))
              simp only [g', MvPolynomial.aeval_C]
              change ((1 : A') ⊗ₜ[A] algebraMap A B r : A' ⊗[A] B) =
                (algebraMap A A' r) ⊗ₜ[A] (1 : B)
              rw [← mul_one (algebraMap A A' r), ← Algebra.smul_def, TensorProduct.smul_tmul,
                Algebra.smul_def, mul_one]
            rw [this]
            exact Subalgebra.algebraMap_mem _ _
          | add x y _ _ hx hy =>
            rw [TensorProduct.tmul_add]; exact Subalgebra.add_mem _ hx hy
          | mul x y _ _ hx hy =>
            have : ((1 : A') ⊗ₜ[A] (x * y) : A' ⊗[A] B) =
                ((1 : A') ⊗ₜ[A] x) * ((1 : A') ⊗ₜ[A] y) := by
              simp [Algebra.TensorProduct.tmul_mul_tmul]
            rw [this]; exact Subalgebra.mul_mem _ hx hy
        have hcb : (c ⊗ₜ[A] b : A' ⊗[A] B) =
            algebraMap (MvPolynomial (Fin s) A') (A' ⊗[A] B) (MvPolynomial.C c) *
              ((1 : A') ⊗ₜ[A] b) := by
          change (c ⊗ₜ[A] b : A' ⊗[A] B) = g' (MvPolynomial.C c) * ((1 : A') ⊗ₜ[A] b)
          simp only [g', MvPolynomial.aeval_C]
          change (c ⊗ₜ[A] b : A' ⊗[A] B) = (c ⊗ₜ[A] (1 : B)) * ((1 : A') ⊗ₜ[A] b)
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [hcb]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) h1b
    intro z
    have hz : z ∈ Algebra.adjoin (MvPolynomial (Fin s) A')
        ((fun x : B => ((1 : A') ⊗ₜ[A] x : A' ⊗[A] B)) '' (genB : Set B)) :=
      hgen_top.symm ▸ Algebra.mem_top
    induction hz using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      exact hgen_int ⟨x, hx⟩
    | algebraMap p => exact isIntegral_algebraMap
    | add u w _ _ hu hw => exact IsIntegral.add hu hw
    | mul u w _ _ hu hw => exact IsIntegral.mul hu hw
  have hg'_ft : g'.toRingHom.FiniteType := by
    have hft : (algebraMap A' (A' ⊗[A] B)).FiniteType :=
      RingHom.finiteType_algebraMap.mpr inferInstance
    have hcomp : algebraMap A' (A' ⊗[A] B) =
        g'.toRingHom.comp (algebraMap A' (MvPolynomial (Fin s) A')) := by
      ext r; simp [g']
    exact (hcomp ▸ hft).of_comp_finiteType
  exact ⟨a₀, ha₀, hAB_dom, g', hg'_int.to_finite hg'_ft⟩

/-- Domain step of Generic Freeness, extracted to keep `generic_freeness_aux` crisp and fast. -/
lemma generic_freeness_domain {n : ℕ} {A B' : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [CommRing B'] [IsDomain B'] [Algebra A B'] [Algebra.FiniteType A B']
    (hdim' : ringKrullDim (FractionRing A ⊗[A] B') ≤ (n : WithBot ℕ∞))
    (ih : ∀ m < n, ∀ (A₁ : Type u) [CommRing A₁] [IsDomain A₁] [IsNoetherianRing A₁]
      (B₁ : Type u) [CommRing B₁] [Algebra A₁ B₁] [Algebra.FiniteType A₁ B₁],
      ringKrullDim (FractionRing A₁ ⊗[A₁] B₁) ≤ (m : WithBot ℕ∞) →
      ∀ (Q₁ : Type u) [AddCommGroup Q₁] [Module B₁ Q₁] [Module.Finite B₁ Q₁],
        let _ : Module A₁ Q₁ := Module.compHom Q₁ (algebraMap A₁ B₁)
        ∃ a : A₁, a ≠ 0 ∧ Module.Free (Localization.Away a) (Localization.Away a ⊗[A₁] Q₁)) :
    ∃ a : A, a ≠ 0 ∧ Module.Free (Localization.Away a) (Localization.Away a ⊗[A] B') := by
  by_cases hinj : Function.Injective (algebraMap A B')
  · let K := FractionRing A
    have _ : Nontrivial (K ⊗[A] B') := by
      have h10 : ((1 : K) ⊗ₜ[A] (1 : B') : K ⊗[A] B') ≠ 0 := by
        intro h0
        obtain ⟨d, hd, hdm⟩ := exists_annihilator_of_one_tmul_eq_zero h0
        have hd0 : algebraMap A B' d = 0 := by simpa [Algebra.smul_def] using hdm
        exact hd (hinj (hd0.trans (map_zero _).symm))
      exact ⟨⟨1 ⊗ₜ 1, 0, h10⟩⟩
    obtain ⟨s, g, hg_inj, hg_fin⟩ := exists_finite_inj_algHom_of_fg K (K ⊗[A] B')
    have hs_le_n : s ≤ n := by
      have hg_int : g.IsIntegral := RingHom.IsIntegral.of_finite hg_fin
      let _ : Algebra (MvPolynomial (Fin s) K) (K ⊗[A] B') := g.toRingHom.toAlgebra
      have _ : Algebra.IsIntegral (MvPolynomial (Fin s) K) (K ⊗[A] B') := ⟨fun x => hg_int x⟩
      have h1 : ringKrullDim (MvPolynomial (Fin s) K) ≤ ringKrullDim (K ⊗[A] B') :=
        ringKrullDim_le_of_isIntegral_injective hg_inj
      have h2 : ringKrullDim (MvPolynomial (Fin s) K) = (s : WithBot ℕ∞) := by
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
          Nat.card_fin, zero_add]
      have h3 : (s : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := h2 ▸ h1.trans hdim'
      exact_mod_cast h3
    obtain ⟨a₀, ha₀, hdom_AB, g', hg'_fin⟩ :=
      clear_denoms_noether_normalization hinj g hg_fin
    have _ : IsDomain (Localization.Away a₀) := IsLocalization.isDomain_localization
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr ha₀))
    have _ : IsNoetherianRing (Localization.Away a₀) :=
      IsLocalization.isNoetherianRing (Submonoid.powers a₀) _ ‹_›
    have _ : IsDomain (Localization.Away a₀ ⊗[A] B') := hdom_AB
    obtain ⟨a₁', ha₁', hfree'⟩ :=
      generic_freeness_of_finite_mvPoly g' hg'_fin
        (fun d hd B₁ _ _ _ hdim₁ Q₁ _ _ _ => ih d (lt_of_lt_of_le hd hs_le_n) _ B₁ hdim₁ Q₁)
    exact exists_free_tensor_away_of_away ha₀ ha₁'
  · rw [injective_iff_map_eq_zero] at hinj
    push Not at hinj
    obtain ⟨a, ha0, hane⟩ := hinj
    refine ⟨a, hane, ?_⟩
    have hsub : Subsingleton (Localization.Away a ⊗[A] B') := by
      refine ⟨fun x y => ?_⟩
      have hz : ∀ z : Localization.Away a ⊗[A] B', z = 0 := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => rfl
        | add u v hu hv => rw [hu, hv, add_zero]
        | tmul c b =>
          obtain ⟨u, hu_eq⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a
          have hmul : ((algebraMap A (Localization.Away a) a * c) ⊗ₜ[A] b :
              Localization.Away a ⊗[A] B') = 0 := by
            rw [← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, ha0, zero_mul,
              TensorProduct.tmul_zero]
          have hc : c = ((u⁻¹ : (Localization.Away a)ˣ) : Localization.Away a) *
              (algebraMap A _ a * c) := by
            rw [← mul_assoc, ← hu_eq, Units.inv_mul, one_mul]
          rw [hc]
          change ((u⁻¹ : (Localization.Away a)ˣ) : Localization.Away a) •
            ((algebraMap A (Localization.Away a) a * c) ⊗ₜ[A] b) = 0
          rw [hmul, smul_zero]
      rw [hz x, hz y]
    exact Module.Free.of_subsingleton _ _

lemma ringKrullDim_tensor_quotient_le {A B : Type u} [CommRing A] [IsDomain A]
    [CommRing B] [Algebra A B] (I : Ideal B) :
    ringKrullDim (FractionRing A ⊗[A] (B ⧸ I)) ≤ ringKrullDim (FractionRing A ⊗[A] B) := by
  let φ := Algebra.TensorProduct.map (AlgHom.id A (FractionRing A)) (Ideal.Quotient.mkₐ A I)
  refine ringKrullDim_le_of_surjective φ.toRingHom fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩
  | tmul c q =>
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨c ⊗ₜ[A] b, rfl⟩

lemma module_free_away_shortExact_aux {A N₁ N₂ N₃ : Type u} [CommRing A] [IsDomain A]
    [AddCommGroup N₁] [Module A N₁] [AddCommGroup N₂] [Module A N₂] [AddCommGroup N₃] [Module A N₃]
    (fA : N₁ →ₗ[A] N₂) (gA : N₂ →ₗ[A] N₃)
    (hf : Function.Injective fA) (hg : Function.Surjective gA) (hex : Function.Exact fA gA)
    {a₁ a₃ : A} (ha₁ : a₁ ≠ 0) (ha₃ : a₃ ≠ 0)
    [Module.Free (Localization.Away a₁) (Localization.Away a₁ ⊗[A] N₁)]
    [Module.Free (Localization.Away a₃) (Localization.Away a₃ ⊗[A] N₃)] :
    ∃ a : A, a ≠ 0 ∧ Module.Free (Localization.Away a) (Localization.Away a ⊗[A] N₂) := by
  refine ⟨a₁ * a₃, mul_ne_zero ha₁ ha₃, ?_⟩
  have _ : Module.Free (Localization.Away (a₁ * a₃)) (Localization.Away (a₁ * a₃) ⊗[A] N₁) :=
    module_free_tensor_away_mul a₁ a₃
  have _ : Module.Free (Localization.Away (a₁ * a₃)) (Localization.Away (a₁ * a₃) ⊗[A] N₃) := by
    rw [mul_comm]
    exact module_free_tensor_away_mul a₃ a₁
  have hf_bc : Function.Injective (fA.baseChange (Localization.Away (a₁ * a₃))) := by
    rw [show ⇑(fA.baseChange _) = ⇑(fA.lTensor _) from LinearMap.baseChange_eq_ltensor _]
    exact Module.Flat.lTensor_preserves_injective_linearMap fA hf
  have hg_bc : Function.Surjective (gA.baseChange (Localization.Away (a₁ * a₃))) :=
    LinearMap.baseChange_surjective _ hg
  have hex_bc : Function.Exact (fA.baseChange (Localization.Away (a₁ * a₃)))
      (gA.baseChange (Localization.Away (a₁ * a₃))) := by
    intro x
    change (gA.lTensor _) x = 0 ↔ ∃ y, (fA.lTensor _) y = x
    exact lTensor_exact _ hex hg x
  exact module_free_of_shortExact _ _ hf_bc hg_bc hex_bc

/-- **Generic Freeness (Stacks 051R)** over a Noetherian domain `A`. -/
theorem generic_freeness_aux :
    ∀ (n : ℕ) (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A]
      (B : Type u) [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
      (_ : ringKrullDim (FractionRing A ⊗[A] B) ≤ (n : WithBot ℕ∞))
      (Q : Type u) [AddCommGroup Q] [Module B Q] [Module.Finite B Q],
      let _ : Module A Q := Module.compHom Q (algebraMap A B)
      ∃ a : A, a ≠ 0 ∧ Module.Free (Localization.Away a) (Localization.Away a ⊗[A] Q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A _ _ _ B _ _ _ hdim Q _ _ _
    have _ : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
    refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime (A := B) ‹Module.Finite B Q›
      (motive := fun N _ _ _ =>
        let _ : Module A N := Module.compHom N (algebraMap A B)
        ∃ a : A, a ≠ 0 ∧ Module.Free (Localization.Away a) (Localization.Away a ⊗[A] N))
      ?_ ?_ ?_
    · intro N _ _ _ _
      let _ : Module A N := Module.compHom N (algebraMap A B)
      refine ⟨1, one_ne_zero, ?_⟩
      have _ : Subsingleton (Localization.Away (1 : A) ⊗[A] N) := inferInstance
      exact Module.Free.of_subsingleton _ _
    · intro N _ _ _ p eN
      let _ : Module A N := Module.compHom N (algebraMap A B)
      let B' := B ⧸ p.asIdeal
      have _ : Algebra.FiniteType A B' :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ A p.asIdeal)
          Ideal.Quotient.mk_surjective
      have hdim' : ringKrullDim (FractionRing A ⊗[A] B') ≤ (n : WithBot ℕ∞) :=
        (ringKrullDim_tensor_quotient_le p.asIdeal).trans hdim
      obtain ⟨a, ha, _⟩ := generic_freeness_domain hdim' ih
      let eNA : N ≃ₗ[A] B' :=
        { toFun := eN
          invFun := eN.symm
          left_inv := eN.left_inv
          right_inv := eN.right_inv
          map_add' := eN.map_add
          map_smul' := fun r x => by
            rw [RingHom.id_apply, ← algebraMap_smul B r (eN x), ← eN.map_smul]
            rfl }
      exact ⟨a, ha, Module.Free.of_equiv (eNA.symm.baseChange A (Localization.Away a) _ _)⟩
    · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hex h₁ h₃
      let _ : Module A N₁ := Module.compHom N₁ (algebraMap A B)
      let _ : Module A N₂ := Module.compHom N₂ (algebraMap A B)
      let _ : Module A N₃ := Module.compHom N₃ (algebraMap A B)
      have _ : IsScalarTower A B N₁ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      have _ : IsScalarTower A B N₂ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      have _ : IsScalarTower A B N₃ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      obtain ⟨a₁, ha₁, _⟩ := h₁
      obtain ⟨a₃, ha₃, _⟩ := h₃
      exact module_free_away_shortExact_aux (f.restrictScalars A) (g.restrictScalars A)
        hf hg hex ha₁ ha₃

/-- Unconditional Generic Freeness over a Noetherian domain `A`. -/
theorem generic_freeness {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    {B : Type u} [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    {Q : Type u} [AddCommGroup Q] [Module B Q] [Module.Finite B Q] :
    let _ : Module A Q := Module.compHom Q (algebraMap A B)
    ∃ a : A, a ≠ 0 ∧ Module.Free (Localization.Away a) (Localization.Away a ⊗[A] Q) := by
  have hBK_ft : Algebra.FiniteType (FractionRing A) (FractionRing A ⊗[A] B) := inferInstance
  obtain ⟨m, f, hfsurj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hBK_ft
  have hdim : ringKrullDim (FractionRing A ⊗[A] B) ≤ (m : WithBot ℕ∞) := by
    have h1 := ringKrullDim_le_of_surjective f.toRingHom hfsurj
    have h2 : ringKrullDim (MvPolynomial (Fin m) (FractionRing A)) = (m : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
        Nat.card_fin, zero_add]
    exact h2 ▸ h1
  exact generic_freeness_aux m A B hdim Q

/-! ### Part 4: Nagata Openness Criterion -/

/-- **Nagata's Openness Criterion** for the spectrum of a Noetherian ring `B`. -/
lemma isOpen_of_nagata {B : Type*} [CommRing B] [IsNoetherianRing B]
    (U : Set (PrimeSpectrum B))
    (hgen : ∀ P Q : PrimeSpectrum B, P.asIdeal ≤ Q.asIdeal → Q ∈ U → P ∈ U)
    (hloc : ∀ P ∈ U, ∃ f : B, f ∉ P.asIdeal ∧
      ∀ Q : PrimeSpectrum B, P.asIdeal ≤ Q.asIdeal → f ∉ Q.asIdeal → Q ∈ U) :
    IsOpen U := by
  rw [← isClosed_compl_iff]
  by_contra hnot
  let S : Set (TopologicalSpace.Closeds (PrimeSpectrum B)) :=
    { C | ¬ IsClosed ((C : Set (PrimeSpectrum B)) ∩ Uᶜ) }
  have hS : S.Nonempty := ⟨⊤, by simpa [S] using hnot⟩
  have hwf : WellFoundedLT (TopologicalSpace.Closeds (PrimeSpectrum B)) := inferInstance
  obtain ⟨C, hC_mem, hC_min⟩ := hwf.wf.has_min S hS
  have hC_ne : (C : Set (PrimeSpectrum B)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hC_mem
    rw [hemp, Set.empty_inter]
    exact isClosed_empty
  have hC_irr : IsIrreducible (C : Set (PrimeSpectrum B)) := by
    refine ⟨hC_ne, ?_⟩
    rw [isPreirreducible_iff_isClosed_union_isClosed]
    intro Z₁ Z₂ hZ₁ hZ₂ hsub
    by_contra hneither
    push Not at hneither
    obtain ⟨h1, h2⟩ := hneither
    let C₁ : TopologicalSpace.Closeds (PrimeSpectrum B) := ⟨(C : Set _) ∩ Z₁, C.isClosed.inter hZ₁⟩
    let C₂ : TopologicalSpace.Closeds (PrimeSpectrum B) := ⟨(C : Set _) ∩ Z₂, C.isClosed.inter hZ₂⟩
    have hC₁_lt : C₁ < C := lt_of_le_of_ne Set.inter_subset_left fun heq => by
      apply h1; intro x hx
      have : x ∈ (C₁ : Set _) := heq.symm ▸ hx
      exact this.2
    have hC₂_lt : C₂ < C := lt_of_le_of_ne Set.inter_subset_left fun heq => by
      apply h2; intro x hx
      have : x ∈ (C₂ : Set _) := heq.symm ▸ hx
      exact this.2
    have h1cl : IsClosed ((C₁ : Set _) ∩ Uᶜ) := by
      by_contra hbad; exact hC_min C₁ hbad hC₁_lt
    have h2cl : IsClosed ((C₂ : Set _) ∩ Uᶜ) := by
      by_contra hbad; exact hC_min C₂ hbad hC₂_lt
    apply hC_mem
    have heq : (C : Set _) ∩ Uᶜ = ((C₁ : Set _) ∩ Uᶜ) ∪ ((C₂ : Set _) ∩ Uᶜ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_union, C₁, C₂, TopologicalSpace.Closeds.coe_mk]
      constructor
      · rintro ⟨hxC, hxU⟩
        rcases hsub hxC with hx1 | hx2
        · exact Or.inl ⟨⟨hxC, hx1⟩, hxU⟩
        · exact Or.inr ⟨⟨hxC, hx2⟩, hxU⟩
      · rintro (⟨⟨hxC, _⟩, hxU⟩ | ⟨⟨hxC, _⟩, hxU⟩) <;> exact ⟨hxC, hxU⟩
    rw [heq]
    exact h1cl.union h2cl
  have hP_prime : (PrimeSpectrum.vanishingIdeal (C : Set (PrimeSpectrum B))).IsPrime :=
    PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp hC_irr
  let P : PrimeSpectrum B := ⟨PrimeSpectrum.vanishingIdeal (C : Set (PrimeSpectrum B)), hP_prime⟩
  have hC_eq : (C : Set (PrimeSpectrum B)) = PrimeSpectrum.zeroLocus (P.asIdeal : Set B) :=
    ((PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure (C : Set (PrimeSpectrum B))).trans
      C.isClosed.closure_eq).symm
  have hmemC : ∀ Q : PrimeSpectrum B, Q ∈ (C : Set (PrimeSpectrum B)) ↔ P.asIdeal ≤ Q.asIdeal := by
    intro Q
    rw [hC_eq, PrimeSpectrum.mem_zeroLocus]
    rfl
  by_cases hPU : P ∈ U
  · obtain ⟨f, hfP, hfU⟩ := hloc P hPU
    let C' : TopologicalSpace.Closeds (PrimeSpectrum B) :=
      ⟨(C : Set _) ∩ PrimeSpectrum.zeroLocus {f},
        C.isClosed.inter (PrimeSpectrum.isClosed_zeroLocus {f})⟩
    have hC'_lt : C' < C := lt_of_le_of_ne Set.inter_subset_left fun heq => by
      have hPC : P ∈ (C : Set _) := (hmemC P).mpr le_rfl
      have hPC' : P ∈ (C' : Set _) := heq.symm ▸ hPC
      exact hfP (hPC'.2 (Set.mem_singleton f))
    have hC'_cl : IsClosed ((C' : Set _) ∩ Uᶜ) := by
      by_contra hbad; exact hC_min C' hbad hC'_lt
    apply hC_mem
    have heq : (C : Set _) ∩ Uᶜ = (C' : Set _) ∩ Uᶜ := by
      ext Q
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, C', TopologicalSpace.Closeds.coe_mk,
        PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe]
      constructor
      · rintro ⟨hQC, hQU⟩
        refine ⟨⟨hQC, ?_⟩, hQU⟩
        by_contra hfQ
        exact hQU (hfU Q ((hmemC Q).mp hQC) hfQ)
      · rintro ⟨⟨hQC, _⟩, hQU⟩
        exact ⟨hQC, hQU⟩
    rw [heq]
    exact hC'_cl
  · apply hC_mem
    have heq : (C : Set _) ∩ Uᶜ = (C : Set _) := by
      refine Set.inter_eq_left.mpr fun Q hQC hQU => ?_
      exact hPU (hgen P Q ((hmemC Q).mp hQC) hQU)
    rw [heq]
    exact C.isClosed


/-! ### Part 5: Openness of the Flat Locus (Matsumura Thm 24.3) -/

/-- Helper: `algebraMap B S s • (1 ⊗ₜ w) = 1 ⊗ₜ (s • w)`. -/
lemma algebraMap_smul_one_tmul {B S M : Type*} [CommRing B] [CommRing S] [Algebra B S]
    [AddCommGroup M] [Module B M] (s : B) (w : M) :
    algebraMap B S s • ((1 : S) ⊗ₜ[B] w) = (1 : S) ⊗ₜ[B] (s • w) := by
  change (algebraMap B S s * 1) ⊗ₜ[B] w = (1 : S) ⊗ₜ[B] (s • w)
  rw [← Algebra.smul_def, TensorProduct.smul_tmul]

/-- For any localization `R_S` of `R` and any `R_S`-module `M`, flatness over `R_S` is equivalent
to flatness over `R`. -/
lemma flat_localization_iff {R : Type*} [CommRing R] (S : Submonoid R)
    {M : Type*} [AddCommGroup M] [Module (Localization S) M] [Module R M]
    [IsScalarTower R (Localization S) M] :
    Module.Flat (Localization S) M ↔ Module.Flat R M := by
  constructor
  · intro h
    exact Module.Flat.trans R (Localization S) M
  · intro h
    let toF : (Localization S ⊗[R] M) →ₗ[R] M :=
      TensorProduct.lift
        { toFun := fun z =>
            { toFun := fun m => z • m
              map_add' := smul_add z
              map_smul' := fun r m => by
                change z • (r • m) = r • (z • m)
                rw [← IsScalarTower.algebraMap_smul (Localization S) r m,
                  ← mul_smul, mul_comm, mul_smul,
                  IsScalarTower.algebraMap_smul (Localization S) r] }
          map_add' := fun z₁ z₂ => LinearMap.ext fun m => add_smul z₁ z₂ m
          map_smul' := fun r z => LinearMap.ext fun m => by
            change (r • z) • m = r • (z • m)
            rw [Algebra.smul_def, mul_smul, IsScalarTower.algebraMap_smul] }
    let e : (Localization S ⊗[R] M) ≃ₗ[Localization S] M :=
      { toFun := toF
        invFun := fun m => (1 : Localization S) ⊗ₜ[R] m
        map_add' := map_add toF
        map_smul' := fun z x => by
          induction x using TensorProduct.induction_on with
          | zero => simp
          | add x₁ x₂ hx₁ hx₂ => rw [smul_add, map_add, hx₁, hx₂, map_add, smul_add]
          | tmul w m =>
            change (z * w) • m = z • (w • m)
            rw [mul_smul]
        left_inv := fun x => by
          induction x using TensorProduct.induction_on with
          | zero => simp
          | add x₁ x₂ hx₁ hx₂ =>
            dsimp only at hx₁ hx₂ ⊢
            rw [map_add, TensorProduct.tmul_add, hx₁, hx₂]
          | tmul z m =>
            change (1 : Localization S) ⊗ₜ[R] (z • m) = z ⊗ₜ[R] m
            induction z using Localization.induction_on with
            | H pair =>
              rcases pair with ⟨r, s⟩
              have hs : IsUnit (algebraMap R (Localization S) s.1) :=
                IsLocalization.map_units (Localization S) s
              obtain ⟨u, hu⟩ := hs
              have hmul : (u : Localization S) •
                  ((1 : Localization S) ⊗ₜ[R] (Localization.mk r s • m)) =
                  (u : Localization S) • (Localization.mk r s ⊗ₜ[R] m) := by
                rw [hu, algebraMap_smul_one_tmul]
                change (1 : Localization S) ⊗ₜ[R] (s.1 • (Localization.mk r s • m)) =
                  (algebraMap R (Localization S) s.1 * Localization.mk r s) ⊗ₜ[R] m
                rw [← IsScalarTower.algebraMap_smul (Localization S) s.1,
                  ← mul_smul, mul_comm (algebraMap R _ s.1),
                  Localization.mk_eq_mk', IsLocalization.mk'_spec,
                  IsScalarTower.algebraMap_smul, ← algebraMap_smul_one_tmul]
                change (algebraMap R (Localization S) r * 1) ⊗ₜ[R] m =
                  (algebraMap R (Localization S) r) ⊗ₜ[R] m
                rw [mul_one]
              have := congrArg (fun t => (↑u⁻¹ : Localization S) • t) hmul
              simpa only [← mul_smul, Units.inv_mul, one_smul] using this
        right_inv := fun m => by
          change (1 : Localization S) • m = m
          rw [one_smul] }
    exact Module.Flat.of_linearEquiv e.symm

/-- Transport `Module.Flat` across a ring isomorphism `e : R₁ ≃+* R₂` on the same module `M`. -/
lemma flat_of_ringEquiv_self {R₁ R₂ M : Type*} [CommRing R₁] [CommRing R₂]
    [AddCommGroup M] [Module R₁ M] [Module R₂ M] (e : R₁ ≃+* R₂)
    (hsmul : ∀ (r : R₁) (m : M), r • m = e r • m) [hfl : Module.Flat R₁ M] :
    Module.Flat R₂ M := by
  have hsmul' : ∀ (c : R₂) (m : M), c • m = e.symm c • m := fun c m => by
    rw [hsmul (e.symm c) m, e.apply_symm_apply]
  rw [Module.Flat.iff_rTensor_injective']
  intro J
  let J₀ : Ideal R₁ := J.comap e.toRingHom
  have hinjJ₀ := (Module.Flat.iff_rTensor_injective'.mp hfl) J₀
  let _ : Module R₂ (J₀ ⊗[R₁] M) := Module.compHom (J₀ ⊗[R₁] M) e.symm.toRingHom
  let _ : Module R₂ (R₁ ⊗[R₁] M) := Module.compHom (R₁ ⊗[R₁] M) e.symm.toRingHom
  let _ : Module R₁ (J ⊗[R₂] M) := Module.compHom (J ⊗[R₂] M) e.toRingHom
  let eJ_inv (y : J) : J₀ := ⟨e.symm y.1, by change e (e.symm y.1) ∈ J; simp [y.2]⟩
  let eJ (x : J₀) : J := ⟨e x.1, x.2⟩
  let φT : (J ⊗[R₂] M) →+ (J₀ ⊗[R₁] M) :=
    (TensorProduct.lift (R := R₂)
      ({ toFun := fun y =>
          { toFun := fun m => eJ_inv y ⊗ₜ[R₁] m
            map_add' := fun m₁ m₂ => TensorProduct.tmul_add _ _ _
            map_smul' := fun c m => by
              change eJ_inv y ⊗ₜ[R₁] (c • m) = e.symm c • (eJ_inv y ⊗ₜ[R₁] m)
              rw [hsmul' c m, ← TensorProduct.smul_tmul]; rfl }
         map_add' := fun y₁ y₂ => LinearMap.ext fun m => by
           change eJ_inv (y₁ + y₂) ⊗ₜ[R₁] m = eJ_inv y₁ ⊗ₜ[R₁] m + eJ_inv y₂ ⊗ₜ[R₁] m
           have : eJ_inv (y₁ + y₂) = eJ_inv y₁ + eJ_inv y₂ := Subtype.ext (map_add e.symm y₁.1 y₂.1)
           rw [this, TensorProduct.add_tmul]
         map_smul' := fun c y => LinearMap.ext fun m => by
           change eJ_inv (c • y) ⊗ₜ[R₁] m = e.symm c • (eJ_inv y ⊗ₜ[R₁] m)
           have : eJ_inv (c • y) = e.symm c • eJ_inv y := Subtype.ext (map_mul e.symm c y.1)
           rw [this]; rfl } : J →ₗ[R₂] M →ₗ[R₂] (J₀ ⊗[R₁] M))).toAddMonoidHom
  let ψT : (J₀ ⊗[R₁] M) →+ (J ⊗[R₂] M) :=
    (TensorProduct.lift (R := R₁)
      ({ toFun := fun x =>
          { toFun := fun m => eJ x ⊗ₜ[R₂] m
            map_add' := fun m₁ m₂ => TensorProduct.tmul_add _ _ _
            map_smul' := fun r m => by
              change eJ x ⊗ₜ[R₂] (r • m) = e r • (eJ x ⊗ₜ[R₂] m)
              rw [hsmul r m, ← TensorProduct.smul_tmul]; rfl }
         map_add' := fun x₁ x₂ => LinearMap.ext fun m => by
           change eJ (x₁ + x₂) ⊗ₜ[R₂] m = eJ x₁ ⊗ₜ[R₂] m + eJ x₂ ⊗ₜ[R₂] m
           have : eJ (x₁ + x₂) = eJ x₁ + eJ x₂ := Subtype.ext (map_add e x₁.1 x₂.1)
           rw [this, TensorProduct.add_tmul]
         map_smul' := fun r x => LinearMap.ext fun m => by
           change eJ (r • x) ⊗ₜ[R₂] m = e r • (eJ x ⊗ₜ[R₂] m)
           have : eJ (r • x) = e r • eJ x := Subtype.ext (map_mul e r x.1)
           rw [this]; rfl } : J₀ →ₗ[R₁] M →ₗ[R₁] (J ⊗[R₂] M))).toAddMonoidHom
  have hψφ : ∀ t, ψT (φT t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | tmul y m =>
      change eJ (eJ_inv y) ⊗ₜ[R₂] m = y ⊗ₜ[R₂] m
      have : eJ (eJ_inv y) = y := Subtype.ext (e.apply_symm_apply y.1)
      rw [this]
  let φA : (R₂ ⊗[R₂] M) →+ (R₁ ⊗[R₁] M) :=
    (TensorProduct.lift (R := R₂)
      ({ toFun := fun c =>
          { toFun := fun m => e.symm c ⊗ₜ[R₁] m
            map_add' := fun m₁ m₂ => TensorProduct.tmul_add _ _ _
            map_smul' := fun d m => by
              change e.symm c ⊗ₜ[R₁] (d • m) = e.symm d • (e.symm c ⊗ₜ[R₁] m)
              rw [hsmul' d m, ← TensorProduct.smul_tmul]; rfl }
         map_add' := fun c₁ c₂ => LinearMap.ext fun m => by
           change e.symm (c₁ + c₂) ⊗ₜ[R₁] m = e.symm c₁ ⊗ₜ[R₁] m + e.symm c₂ ⊗ₜ[R₁] m
           rw [map_add, TensorProduct.add_tmul]
         map_smul' := fun d c => LinearMap.ext fun m => by
           change e.symm (d * c) ⊗ₜ[R₁] m = (e.symm d * e.symm c) ⊗ₜ[R₁] m
           rw [map_mul] } : R₂ →ₗ[R₂] M →ₗ[R₂] (R₁ ⊗[R₁] M))).toAddMonoidHom
  have hcomm : ∀ t : J ⊗[R₂] M, φA (J.subtype.rTensor M t) = J₀.subtype.rTensor M (φT t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
    | tmul y m => rfl
  intro t₁ t₂ h12
  have hφ : φT t₁ = φT t₂ := hinjJ₀ (by rw [← hcomm t₁, ← hcomm t₂, h12])
  rw [← hψφ t₁, ← hψφ t₂, hφ]

/-- If `N` is an `A`-flat `B`-module and `B'` is a `B`-flat `B`-algebra, then `B' ⊗[B] N` is
`A`-flat. -/
lemma flat_tensor_of_flat_base {A : Type u₁} {B B' N : Type*} [CommRing A] [CommRing B]
    [CommRing B'] [Algebra A B] [Algebra B B'] [Algebra A B'] [IsScalarTower A B B']
    [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]
    [Module.Flat A N] [Module.Flat B B'] :
    Module.Flat A (B' ⊗[B] N) := by
  rw [Module.Flat.iff_rTensor_injective']
  intro I
  let f : I →ₗ[A] A := I.subtype
  have hf : Function.Injective f := Subtype.val_injective
  have h1' : Function.Injective (f.lTensor N) :=
    Module.Flat.lTensor_preserves_injective_linearMap f hf
  let fB : (N ⊗[A] I) →ₗ[B] (N ⊗[A] A) :=
    { toFun := f.lTensor N
      map_add' := map_add _
      map_smul' := fun b x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x₁ x₂ hx₁ hx₂ => rw [smul_add, map_add, hx₁, hx₂, map_add, smul_add]
        | tmul n m => rfl }
  have h2 : Function.Injective (fB.lTensor B') :=
    Module.Flat.lTensor_preserves_injective_linearMap fB h1'
  let eqA (M : Type u₁) [AddCommGroup M] [Module A M] :
      (M ⊗[A] (B' ⊗[B] N)) ≃+ (B' ⊗[B] (N ⊗[A] M)) :=
    (TensorProduct.comm A M (B' ⊗[B] N)).toAddEquiv.trans
      (TensorProduct.AlgebraTensorModule.assoc A B B' B' N M).toAddEquiv
  have hcomm : ∀ x : I ⊗[A] (B' ⊗[B] N),
      eqA A (f.rTensor (B' ⊗[B] N) x) = fB.lTensor B' (eqA I x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, map_add, map_add, hx₁, hx₂]
    | tmul m y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y₁ y₂ hy₁ hy₂ =>
        rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hy₁, hy₂]
      | tmul b' n => rfl
  intro x₁ x₂ h
  apply (eqA I).injective
  apply h2
  rw [← hcomm x₁, ← hcomm x₂, h]

/-- Pure-`B` helper: if `P ≤ P'` are prime ideals of `B`, then `B_P` is flat over `B_{P'}`. -/
lemma flat_atPrime_of_le {B : Type*} [CommRing B] (P P' : Ideal B) [P.IsPrime] [P'.IsPrime]
    (hPP' : P ≤ P') :
    let hsub : P'.primeCompl ≤ P.primeCompl.comap (RingHom.id B) := fun _ hb hP => hb (hPP' hP)
    let _ : Algebra (Localization.AtPrime P') (Localization.AtPrime P) :=
      (IsLocalization.map (Localization.AtPrime P) (RingHom.id B) hsub).toAlgebra
    Module.Flat (Localization.AtPrime P') (Localization.AtPrime P) := by
  intro hsub _
  have _ : IsScalarTower B (Localization P'.primeCompl) (Localization.AtPrime P) :=
    IsScalarTower.of_algebraMap_smul fun b x => by
      rw [Algebra.smul_def, Algebra.smul_def]
      exact congrArg (· * x) (IsLocalization.map_eq hsub b)
  exact (flat_localization_iff P'.primeCompl (M := Localization.AtPrime P)).mpr inferInstance

/-- The flat locus of a `B`-module `Q` over `A`: primes `P` of `B` such that `B_P ⊗[B] Q` is flat
over `A_p`, where `p = P ∩ A`. -/
def FlatLocus (A B Q : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup Q] [Module B Q] : Set (PrimeSpectrum B) :=
  { P : PrimeSpectrum B |
    let p := P.asIdeal.comap (algebraMap A B)
    let _ : Algebra (Localization.AtPrime p) (Localization.AtPrime P.asIdeal) :=
      (Localization.localRingHom p P.asIdeal (algebraMap A B) rfl).toAlgebra
    Module.Flat (Localization.AtPrime p) (Localization.AtPrime P.asIdeal ⊗[B] Q) }

lemma mem_flatLocus_iff_flat_A {A B Q : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup Q] [Module B Q] (P : PrimeSpectrum B) :
    P ∈ FlatLocus A B Q ↔ Module.Flat A (Localization.AtPrime P.asIdeal ⊗[B] Q) := by
  dsimp only [FlatLocus, Set.mem_ofPred_eq]
  set p := P.asIdeal.comap (algebraMap A B)
  let _ : Algebra (Localization.AtPrime p) (Localization.AtPrime P.asIdeal) :=
    (Localization.localRingHom p P.asIdeal (algebraMap A B) rfl).toAlgebra
  have _ : IsScalarTower A (Localization p.primeCompl) (Localization.AtPrime P.asIdeal ⊗[B] Q) :=
    ⟨fun a z x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x₁ x₂ h₁ h₂ =>
        have ha1 := smul_add (a • z) x₁ x₂
        have ha2 := smul_add z x₁ x₂
        have ha3 := smul_add a (z • x₁) (z • x₂)
        rw [ha1, ha2, ha3, h₁, h₂]
      | tmul w q =>
        change ((a • z) • w) ⊗ₜ[B] q = (a • (z • w)) ⊗ₜ[B] q
        congr 1
        rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul,
          mul_assoc, IsScalarTower.algebraMap_apply A B (Localization.AtPrime P.asIdeal)]
        exact congrArg (· * (algebraMap _ _ z * w))
          (Localization.localRingHom_to_map p P.asIdeal (algebraMap A B) rfl a)⟩
  exact flat_localization_iff p.primeCompl (M := Localization.AtPrime P.asIdeal ⊗[B] Q)

/-- Generization stability of `FlatLocus`: `P ≤ P'` and `P' ∈ FlatLocus` ⇒ `P ∈ FlatLocus`. -/
lemma flatLocus_generize {A B Q : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup Q] [Module B Q] (P P' : PrimeSpectrum B)
    (hPP' : P.asIdeal ≤ P'.asIdeal) (hP' : P' ∈ FlatLocus A B Q) :
    P ∈ FlatLocus A B Q := by
  rw [mem_flatLocus_iff_flat_A P'] at hP'
  rw [mem_flatLocus_iff_flat_A P]
  have hsub : P'.asIdeal.primeCompl ≤ P.asIdeal.primeCompl.comap (RingHom.id B) :=
    fun b hb hP => hb (hPP' hP)
  let φ : Localization.AtPrime P'.asIdeal →+* Localization.AtPrime P.asIdeal :=
    IsLocalization.map (Localization.AtPrime P.asIdeal) (RingHom.id B) hsub
  let _ : Algebra (Localization.AtPrime P'.asIdeal) (Localization.AtPrime P.asIdeal) := φ.toAlgebra
  have hflat_BP : Module.Flat (Localization.AtPrime P'.asIdeal) (Localization.AtPrime P.asIdeal) :=
    flat_atPrime_of_le P.asIdeal P'.asIdeal hPP'
  have _ : IsScalarTower A (Localization.AtPrime P'.asIdeal) (Localization.AtPrime P.asIdeal) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply A B (Localization.AtPrime P.asIdeal),
        IsScalarTower.algebraMap_apply A B (Localization.AtPrime P'.asIdeal)]
      exact (IsLocalization.map_eq hsub (algebraMap A B a)).symm
  have hflat_tensor : Module.Flat A
      (Localization.AtPrime P.asIdeal ⊗[Localization.AtPrime P'.asIdeal]
        (Localization.AtPrime P'.asIdeal ⊗[B] Q)) :=
    flat_tensor_of_flat_base
  have _ : IsScalarTower B (Localization.AtPrime P'.asIdeal) (Localization.AtPrime P.asIdeal) :=
    IsScalarTower.of_algebraMap_eq fun b => (IsLocalization.map_eq hsub b).symm
  let eB := TensorProduct.AlgebraTensorModule.cancelBaseChange B
    (Localization.AtPrime P'.asIdeal) (Localization.AtPrime P.asIdeal)
    (Localization.AtPrime P.asIdeal) Q
  let eCancel :
      (Localization.AtPrime P.asIdeal ⊗[Localization.AtPrime P'.asIdeal]
        (Localization.AtPrime P'.asIdeal ⊗[B] Q)) ≃ₗ[A]
      (Localization.AtPrime P.asIdeal ⊗[B] Q) :=
    eB.restrictScalars A
  exact Module.Flat.of_linearEquiv eCancel.symm

/-- Helper: clearing denominators in `B_P ⊗[B] (Fin n → B)`. -/
lemma exists_clear_denom_fin {B : Type*} [CommRing B] (P : Ideal B) [P.IsPrime] {n : ℕ}
    (v : Fin n → B) (hv : (1 : Localization.AtPrime P) ⊗ₜ[B] v = 0) :
    ∃ s : B, s ∉ P ∧ s • v = 0 := by
  have hcoord : ∀ i : Fin n, ∃ s : B, s ∉ P ∧ s * v i = 0 := by
    intro i
    let ev : (Localization.AtPrime P ⊗[B] (Fin n → B)) →ₗ[B] Localization.AtPrime P :=
      TensorProduct.lift
        { toFun := fun z =>
            { toFun := fun w => z * algebraMap B _ (w i)
              map_add' := fun w₁ w₂ => by simp [mul_add]
              map_smul' := fun b w => by
                dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
                rw [map_mul, Algebra.smul_def]
                ring }
          map_add' := fun z₁ z₂ => LinearMap.ext fun w => by simp [add_mul]
          map_smul' := fun b z => LinearMap.ext fun w => by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
            rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def] }
    have h0 : algebraMap B (Localization.AtPrime P) (v i) = 0 := by
      have := congrArg ev hv
      simpa only [ev, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, one_mul,
        map_zero] using this
    obtain ⟨⟨s, hs⟩, hs0⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ _).mp h0
    exact ⟨s, hs, hs0⟩
  choose s hs hs0 using hcoord
  refine ⟨∏ i : Fin n, s i, P.primeCompl.prod_mem (fun i _ => hs i), ?_⟩
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hdvd : s i ∣ ∏ j : Fin n, s j := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
  obtain ⟨c, hc⟩ := hdvd
  rw [hc, mul_assoc, mul_comm c, ← mul_assoc, hs0 i, zero_mul]

/-- Helper: given `z ∈ (I_P : Submodule B_P (B_P ⊗[B] F))` where `I : Submodule B F`,
there exists `s ∉ P` and `w ∈ I` with `s • z = 1 ⊗ₜ w`. -/
lemma exists_clear_denom_submodule {B F : Type*} [CommRing B] (P : Ideal B) [P.IsPrime]
    [AddCommGroup F] [Module B F] (I : Submodule B F)
    (z : Localization.AtPrime P ⊗[B] F)
    (hz : z ∈ LinearMap.range (I.subtype.baseChange (Localization.AtPrime P))) :
    ∃ s : B, s ∉ P ∧ ∃ w ∈ I,
      (algebraMap B (Localization.AtPrime P) s) • z = (1 : Localization.AtPrime P) ⊗ₜ[B] w := by
  obtain ⟨t, rfl⟩ := hz
  induction t using TensorProduct.induction_on with
  | zero =>
    exact ⟨1, P.primeCompl.one_mem, 0, I.zero_mem, by simp⟩
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨s₁, hs₁, w₁, hw₁, heq₁⟩ := h₁
    obtain ⟨s₂, hs₂, w₂, hw₂, heq₂⟩ := h₂
    refine ⟨s₁ * s₂, P.primeCompl.mul_mem hs₁ hs₂, s₂ • w₁ + s₁ • w₂,
      I.add_mem (I.smul_mem _ hw₁) (I.smul_mem _ hw₂), ?_⟩
    rw [map_add, map_mul, smul_add]
    have hL : (algebraMap B (Localization.AtPrime P) s₁ * algebraMap B _ s₂) •
        (I.subtype.baseChange _ t₁) = (1 : Localization.AtPrime P) ⊗ₜ[B] (s₂ • w₁) := by
      rw [mul_comm, mul_smul, heq₁, algebraMap_smul_one_tmul]
    have hR : (algebraMap B (Localization.AtPrime P) s₁ * algebraMap B _ s₂) •
        (I.subtype.baseChange _ t₂) = (1 : Localization.AtPrime P) ⊗ₜ[B] (s₁ • w₂) := by
      rw [mul_smul, heq₂, algebraMap_smul_one_tmul]
    rw [hL, hR, TensorProduct.tmul_add]
  | tmul u y =>
    induction u using Localization.induction_on with
    | H pair =>
      rcases pair with ⟨b, s⟩
      refine ⟨s.1, s.2, b • y.1, I.smul_mem b y.2, ?_⟩
      rw [LinearMap.baseChange_tmul, Submodule.coe_subtype]
      change (algebraMap B (Localization.AtPrime P) s.1 * Localization.mk b s) ⊗ₜ[B] y.1 =
        (1 : Localization.AtPrime P) ⊗ₜ[B] (b • y.1)
      rw [mul_comm, Localization.mk_eq_mk', IsLocalization.mk'_spec, ← algebraMap_smul_one_tmul]
      change (algebraMap B (Localization.AtPrime P) b) ⊗ₜ[B] y.1 =
        (algebraMap B (Localization.AtPrime P) b * 1) ⊗ₜ[B] y.1
      rw [mul_one]

/-- Helper: given `z ∈ (L.map (algebraMap B B_P)) • (LinearMap.range (I.subtype.baseChange B_P))`,
there exists `s ∉ P` and `w ∈ L • I` with `s • z = 1 ⊗ₜ w`. -/
lemma exists_clear_denom_ideal_smul {B F : Type*} [CommRing B] (P : Ideal B) [P.IsPrime]
    [AddCommGroup F] [Module B F] (L : Ideal B) (I : Submodule B F)
    (z : Localization.AtPrime P ⊗[B] F)
    (hz : z ∈ L.map (algebraMap B (Localization.AtPrime P)) •
      LinearMap.range (I.subtype.baseChange (Localization.AtPrime P))) :
    ∃ s : B, s ∉ P ∧ ∃ w ∈ L • I,
      (algebraMap B (Localization.AtPrime P) s) • z = (1 : Localization.AtPrime P) ⊗ₜ[B] w := by
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro r hr x hx
    obtain ⟨s₁, hs₁, w₁, hw₁, heq₁⟩ := exists_clear_denom_submodule P I x hx
    have hr' : ∃ s₂ : B, s₂ ∉ P ∧ ∃ l ∈ L, algebraMap B _ s₂ * r = algebraMap B _ l := by
      refine Submodule.span_induction (p := fun r _ =>
        ∃ s₂ : B, s₂ ∉ P ∧ ∃ l ∈ L, algebraMap B _ s₂ * r = algebraMap B _ l) ?_ ?_ ?_ ?_ hr
      · rintro _ ⟨l, hl, rfl⟩
        exact ⟨1, P.primeCompl.one_mem, l, hl, by simp⟩
      · exact ⟨1, P.primeCompl.one_mem, 0, L.zero_mem, by simp⟩
      · rintro r₁ r₂ _ _ ⟨s₁, hs₁, l₁, hl₁, h₁⟩ ⟨s₂, hs₂, l₂, hl₂, h₂⟩
        refine ⟨s₁ * s₂, P.primeCompl.mul_mem hs₁ hs₂, s₂ * l₁ + s₁ * l₂,
          L.add_mem (L.mul_mem_left _ hl₁) (L.mul_mem_left _ hl₂), ?_⟩
        rw [map_mul, mul_add, map_add, map_mul, map_mul]
        calc algebraMap B _ s₁ * algebraMap B _ s₂ * r₁ +
              algebraMap B _ s₁ * algebraMap B _ s₂ * r₂
            = algebraMap B _ s₂ * (algebraMap B _ s₁ * r₁) +
              algebraMap B _ s₁ * (algebraMap B _ s₂ * r₂) := by ring
          _ = algebraMap B _ s₂ * algebraMap B _ l₁ +
              algebraMap B _ s₁ * algebraMap B _ l₂ := by rw [h₁, h₂]
      · rintro u r₁ _ ⟨s₁, hs₁, l₁, hl₁, h₁⟩
        induction u using Localization.induction_on with
        | H pair =>
          rcases pair with ⟨b, s⟩
          refine ⟨s.1 * s₁, P.primeCompl.mul_mem s.2 hs₁, b * l₁, L.mul_mem_left b hl₁, ?_⟩
          rw [map_mul, map_mul, smul_eq_mul]
          calc algebraMap B _ s.1 * algebraMap B _ s₁ * (Localization.mk b s * r₁)
              = (Localization.mk b s * algebraMap B _ s.1) * (algebraMap B _ s₁ * r₁) := by ring
            _ = algebraMap B _ b * algebraMap B _ l₁ := by
              rw [Localization.mk_eq_mk', IsLocalization.mk'_spec, h₁]
    obtain ⟨s₂, hs₂, l, hl, hl_eq⟩ := hr'
    refine ⟨s₂ * s₁, P.primeCompl.mul_mem hs₂ hs₁, l • w₁, Submodule.smul_mem_smul hl hw₁, ?_⟩
    rw [map_mul, mul_smul, ← mul_smul, ← mul_smul]
    calc (algebraMap B _ s₂ * algebraMap B _ s₁ * r) • x
        = ((algebraMap B _ s₂ * r) * algebraMap B _ s₁) • x := by ring_nf
      _ = algebraMap B _ l • (algebraMap B _ s₁ • x) := by rw [hl_eq, mul_smul]
      _ = (1 : Localization.AtPrime P) ⊗ₜ[B] (l • w₁) := by rw [heq₁, algebraMap_smul_one_tmul]
  · rintro z₁ z₂ ⟨s₁, hs₁, w₁, hw₁, heq₁⟩ ⟨s₂, hs₂, w₂, hw₂, heq₂⟩
    refine ⟨s₁ * s₂, P.primeCompl.mul_mem hs₁ hs₂, s₂ • w₁ + s₁ • w₂,
      Submodule.add_mem (L • I) (Submodule.smul_mem (L • I) s₂ hw₁)
        (Submodule.smul_mem (L • I) s₁ hw₂), ?_⟩
    rw [map_mul, smul_add]
    have hL : (algebraMap B (Localization.AtPrime P) s₁ *
        algebraMap B (Localization.AtPrime P) s₂) • z₁ =
        (1 : Localization.AtPrime P) ⊗ₜ[B] (s₂ • w₁) := by
      rw [mul_comm, mul_smul, heq₁, algebraMap_smul_one_tmul]
    have hR : (algebraMap B (Localization.AtPrime P) s₁ *
        algebraMap B (Localization.AtPrime P) s₂) • z₂ =
        (1 : Localization.AtPrime P) ⊗ₜ[B] (s₁ • w₂) := by
      rw [mul_smul, heq₂, algebraMap_smul_one_tmul]
    rw [hL, hR, TensorProduct.tmul_add]

/-- Step 2.2 of Matsumura Thm 24.3: for `P ∈ FlatLocus A B Q` and surjection `π : (Fin n → B) → Q`
with kernel `I`, there exists `f₁ ∉ P` sending `I ⊓ pB • ⊤` into `pB • I`. -/
lemma flatLocus_exists_kill_inter {A B Q : Type u} [CommRing A] [IsNoetherianRing A]
    [CommRing B] [IsNoetherianRing B] [Algebra A B] [Module.Flat A B]
    [AddCommGroup Q] [Module B Q] {n : ℕ} (π : (Fin n → B) →ₗ[B] Q)
    (hπ : Function.Surjective π) (P : PrimeSpectrum B) (hP : P ∈ FlatLocus A B Q) :
    let pB : Ideal B := (P.asIdeal.comap (algebraMap A B)).map (algebraMap A B)
    ∃ f₁ : B, f₁ ∉ P.asIdeal ∧
      ∀ x ∈ LinearMap.ker π ⊓ (pB • (⊤ : Submodule B (Fin n → B))),
        f₁ • x ∈ pB • LinearMap.ker π := by
  intro pB
  set p : Ideal A := P.asIdeal.comap (algebraMap A B)
  let I : Submodule B (Fin n → B) := LinearMap.ker π
  have hJ_fg : (I ⊓ (pB • (⊤ : Submodule B (Fin n → B)))).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs⟩ := hJ_fg
  have hkill_one : ∀ x ∈ I ⊓ (pB • (⊤ : Submodule B (Fin n → B))),
      ∃ t : B, t ∉ P.asIdeal ∧ t • x ∈ pB • I := by
    intro x ⟨hxI, hxpB⟩
    let _ : Algebra (Localization.AtPrime p) (Localization.AtPrime P.asIdeal) :=
      (Localization.localRingHom p P.asIdeal (algebraMap A B) rfl).toAlgebra
    have _ : Module.Flat (Localization.AtPrime p) (Localization.AtPrime P.asIdeal ⊗[B] Q) := hP
    have hBP_flat_Ap : Module.Flat (Localization.AtPrime p) (Localization.AtPrime P.asIdeal) := by
      have _ : IsScalarTower A (Localization p.primeCompl) (Localization.AtPrime P.asIdeal) :=
        IsScalarTower.of_algebraMap_smul fun a z => by
          rw [Algebra.smul_def, Algebra.smul_def,
            IsScalarTower.algebraMap_apply A B (Localization.AtPrime P.asIdeal)]
          exact congrArg (· * z)
            (Localization.localRingHom_to_map p P.asIdeal (algebraMap A B) rfl a)
      exact (flat_localization_iff p.primeCompl (M := Localization.AtPrime P.asIdeal)).mpr
        (Module.Flat.trans A B (Localization.AtPrime P.asIdeal))
    have hFP_flat_Ap : Module.Flat (Localization.AtPrime p)
        (Localization.AtPrime P.asIdeal ⊗[B] (Fin n → B)) := by
      have _ : Module.Free (Localization.AtPrime P.asIdeal)
          (Localization.AtPrime P.asIdeal ⊗[B] (Fin n → B)) := inferInstance
      exact Module.Flat.trans (Localization.AtPrime p) (Localization.AtPrime P.asIdeal)
        (Localization.AtPrime P.asIdeal ⊗[B] (Fin n → B))
    let I_P : Submodule (Localization.AtPrime P.asIdeal)
        (Localization.AtPrime P.asIdeal ⊗[B] (Fin n → B)) :=
      LinearMap.range (I.subtype.baseChange (Localization.AtPrime P.asIdeal))
    have hker : LinearMap.ker (π.baseChange (Localization.AtPrime P.asIdeal)) = I_P := by
      have hex : Function.Exact I.subtype π := LinearMap.exact_subtype_ker_map π
      have hexP :=
        (lTensor_exact (Localization.AtPrime P.asIdeal) hex (fun y => hπ y)).linearMap_ker_eq
      exact Submodule.ext fun z => SetLike.ext_iff.mp hexP z
    have hquot_flat : Module.Flat (Localization.AtPrime p)
        ((Localization.AtPrime P.asIdeal ⊗[B] (Fin n → B)) ⧸
          I_P.restrictScalars (Localization.AtPrime p)) := by
      have hsurjP : Function.Surjective (π.baseChange (Localization.AtPrime P.asIdeal)) :=
        LinearMap.lTensor_surjective _ hπ
      let eQ := (π.baseChange (Localization.AtPrime P.asIdeal)).quotKerEquivOfSurjective hsurjP
      let eQ' : ((Localization.AtPrime P.asIdeal ⊗[B] (Fin n → B)) ⧸
          I_P.restrictScalars (Localization.AtPrime p)) ≃ₗ[Localization.AtPrime p]
          (Localization.AtPrime P.asIdeal ⊗[B] Q) :=
        ((Submodule.quotEquivOfEq _ _ hker.symm).trans eQ).restrictScalars (Localization.AtPrime p)
      exact Module.Flat.of_linearEquiv eQ'
    let mAp := IsLocalRing.maximalIdeal (Localization.AtPrime p)
    have hinter := (flat_quotient_iff_inter_smul_le (A := Localization.AtPrime p)
      (F := Localization.AtPrime P.asIdeal ⊗[B] (Fin n → B))
      (I_P.restrictScalars (Localization.AtPrime p))).mp hquot_flat mAp
    have hm_eq : mAp.map (algebraMap (Localization.AtPrime p) (Localization.AtPrime P.asIdeal)) =
        pB.map (algebraMap B (Localization.AtPrime P.asIdeal)) := by
      have hmp : mAp = p.map (algebraMap A (Localization.AtPrime p)) :=
        (IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p)).symm
      rw [hmp, Ideal.map_map, Ideal.map_map]
      congr 1; ext a
      exact Localization.localRingHom_to_map p P.asIdeal (algebraMap A B) rfl a
    have hx_in_IP : (1 : Localization.AtPrime P.asIdeal) ⊗ₜ[B] x ∈ I_P :=
      ⟨(1 : Localization.AtPrime P.asIdeal) ⊗ₜ[B] ⟨x, hxI⟩, by simp⟩
    have hx_in_m : (1 : Localization.AtPrime P.asIdeal) ⊗ₜ[B] x ∈
        mAp • (⊤ : Submodule (Localization.AtPrime p)
          (Localization.AtPrime P.asIdeal ⊗[B] (Fin n → B))) := by
      have htop_r : (⊤ : Submodule (Localization.AtPrime p)
          (Localization.AtPrime P.asIdeal ⊗[B] (Fin n → B))) =
          (⊤ : Submodule (Localization.AtPrime P.asIdeal)
            (Localization.AtPrime P.asIdeal ⊗[B] (Fin n → B))).restrictScalars
              (Localization.AtPrime p) := rfl
      rw [htop_r, ← smul_ideal_map_eq_restrictScalars (R := Localization.AtPrime P.asIdeal), hm_eq]
      change (1 : Localization.AtPrime P.asIdeal) ⊗ₜ[B] x ∈
        pB.map (algebraMap B (Localization.AtPrime P.asIdeal)) •
          (⊤ : Submodule (Localization.AtPrime P.asIdeal)
            (Localization.AtPrime P.asIdeal ⊗[B] (Fin n → B)))
      refine Submodule.smul_induction_on hxpB ?_ ?_
      · intro r hr y _
        rw [← algebraMap_smul_one_tmul]
        exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr) Submodule.mem_top
      · intro y₁ y₂ h₁ h₂
        rw [TensorProduct.tmul_add]
        exact Submodule.add_mem _ h₁ h₂
    have hx_smul : (1 : Localization.AtPrime P.asIdeal) ⊗ₜ[B] x ∈
        pB.map (algebraMap B (Localization.AtPrime P.asIdeal)) • I_P := by
      have hres := hinter ⟨hx_in_IP, hx_in_m⟩
      rw [← smul_ideal_map_eq_restrictScalars (R := Localization.AtPrime P.asIdeal), hm_eq] at hres
      exact hres
    obtain ⟨s₁, hs₁, w, hw, heq₁⟩ :=
      exists_clear_denom_ideal_smul P.asIdeal pB I
        ((1 : Localization.AtPrime P.asIdeal) ⊗ₜ[B] x) hx_smul
    have hzero : (1 : Localization.AtPrime P.asIdeal) ⊗ₜ[B] (s₁ • x - w) = 0 := by
      rw [TensorProduct.tmul_sub, ← heq₁, algebraMap_smul_one_tmul]
      exact sub_self _
    obtain ⟨s₂, hs₂, hs₂0⟩ := exists_clear_denom_fin P.asIdeal (s₁ • x - w) hzero
    refine ⟨s₂ * s₁, P.asIdeal.primeCompl.mul_mem hs₂ hs₁, ?_⟩
    rw [smul_sub, sub_eq_zero] at hs₂0
    rw [mul_smul, hs₂0]
    exact Submodule.smul_mem _ s₂ hw
  have hkill_s : ∀ x : s, ∃ t : B, t ∉ P.asIdeal ∧ t • x.1 ∈ pB • I := fun x =>
    hkill_one x.1 (hs ▸ Submodule.subset_span x.2)
  choose t ht ht_mem using hkill_s
  refine ⟨∏ x ∈ s.attach, t x, P.asIdeal.primeCompl.prod_mem (fun x _ => ht x), ?_⟩
  intro y hy
  rw [← hs] at hy
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · intro x hx
    have hdvd : t ⟨x, hx⟩ ∣ ∏ z ∈ s.attach, t z :=
      Finset.dvd_prod_of_mem t (Finset.mem_attach s ⟨x, hx⟩)
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, mul_comm, mul_smul]
    exact Submodule.smul_mem _ c (ht_mem ⟨x, hx⟩)
  · rw [smul_zero]; exact Submodule.zero_mem _
  · intro x₁ x₂ _ _ h₁ h₂
    rw [smul_add]; exact Submodule.add_mem _ h₁ h₂
  · intro b x _ hx
    rw [smul_comm]; exact Submodule.smul_mem _ b hx

/-- Helper: `Localization.AtPrime p' ⧸ (p.map (algebraMap A A_{p'}))` is the localization of
`A ⧸ p` at `(p'.map (Ideal.Quotient.mk p)).primeCompl`, for primes `p ≤ p'`. -/
lemma isLocalization_quot_atPrime {A : Type*} [CommRing A] (p p' : Ideal A) [p.IsPrime]
    [p'.IsPrime] (hp : p ≤ p') :
    let p_Ap' : Ideal (Localization.AtPrime p') := p.map (algebraMap A (Localization.AtPrime p'))
    let φA : (A ⧸ p) →+* (Localization.AtPrime p' ⧸ p_Ap') :=
      Ideal.Quotient.lift p ((Ideal.Quotient.mk p_Ap').comp (algebraMap A _)) fun x hx => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ hx
    let pbar : Ideal (A ⧸ p) := p'.map (Ideal.Quotient.mk p)
    let _ : pbar.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hp)
    @IsLocalization (A ⧸ p) _ pbar.primeCompl (Localization.AtPrime p' ⧸ p_Ap') _ φA.toAlgebra := by
  intro p_Ap' φA pbar _
  let _ : Algebra (A ⧸ p) (Localization.AtPrime p' ⧸ p_Ap') := φA.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x', hx'⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x'
    have hxp' : x ∉ p' := fun h => hx' (Ideal.mem_map_of_mem _ h)
    exact (IsLocalization.map_units (Localization.AtPrime p') (⟨x, hxp'⟩ : p'.primeCompl)).map
      (Ideal.Quotient.mk p_Ap')
  · intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨x, ⟨s, hs⟩⟩, hw⟩ := IsLocalization.surj p'.primeCompl w
    have hs' : Ideal.Quotient.mk p s ∈ pbar.primeCompl := by
      intro hmem
      change Ideal.Quotient.mk p s ∈ Ideal.map (Ideal.Quotient.mk p) p' at hmem
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem
      obtain ⟨y, hy, hyeq⟩ := hmem
      exact hs (sub_sub_cancel y s ▸ p'.sub_mem hy (hp ((Ideal.Quotient.eq).mp hyeq)))
    refine ⟨⟨Ideal.Quotient.mk p x, ⟨Ideal.Quotient.mk p s, hs'⟩⟩, ?_⟩
    dsimp only at hw ⊢
    have := congrArg (Ideal.Quotient.mk p_Ap') hw
    rw [map_mul] at this
    exact this
  · intro x₁' x₂' heq
    obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁'
    obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂'
    have hdiff : algebraMap A (Localization.AtPrime p') (x₁ - x₂) ∈ p_Ap' := by
      rw [map_sub, ← Ideal.Quotient.eq]; exact heq
    have hmem := (IsLocalization.mem_map_algebraMap_iff p'.primeCompl
      (Localization.AtPrime p')).mp hdiff
    obtain ⟨⟨⟨y, hy⟩, ⟨s, hs⟩⟩, hys⟩ := hmem
    dsimp only at hys
    have h0 : algebraMap A (Localization.AtPrime p') (s * (x₁ - x₂) - y) = 0 := by
      rw [map_sub, map_mul, mul_comm, hys, sub_self]
    obtain ⟨⟨t, ht⟩, ht0⟩ := (IsLocalization.map_eq_zero_iff p'.primeCompl _ _).mp h0
    have hts : t * s ∉ p' := p'.primeCompl.mul_mem ht hs
    have hts_mem : (t * s) * (x₁ - x₂) ∈ p := by
      rw [mul_sub] at ht0
      have : t * s * (x₁ - x₂) = t * y := by rw [mul_assoc]; exact sub_eq_zero.mp ht0
      rw [this]; exact p.mul_mem_left t hy
    have hts' : Ideal.Quotient.mk p (t * s) ∈ pbar.primeCompl := by
      intro hmem'
      change Ideal.Quotient.mk p (t * s) ∈ Ideal.map (Ideal.Quotient.mk p) p' at hmem'
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem'
      obtain ⟨y', hy', hyeq'⟩ := hmem'
      exact hts (sub_sub_cancel y' (t * s) ▸ p'.sub_mem hy' (hp ((Ideal.Quotient.eq).mp hyeq')))
    refine ⟨⟨Ideal.Quotient.mk p (t * s), hts'⟩, ?_⟩
    dsimp only
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub]
    exact hts_mem

/-- Helper: `Localization.AtPrime P' ⧸ (pB.map (algebraMap B B_{P'}))` is flat over `B ⧸ pB`
whenever `pB ≤ P'` (even when `pB` is NOT prime, just any ideal `≤ P'`). -/
lemma flat_quot_atPrime_of_le {B : Type*} [CommRing B] (L P' : Ideal B) [P'.IsPrime]
    (hLP' : L ≤ P') :
    let L_BP' : Ideal (Localization.AtPrime P') := L.map (algebraMap B (Localization.AtPrime P'))
    let φB : (B ⧸ L) →+* (Localization.AtPrime P' ⧸ L_BP') :=
      Ideal.Quotient.lift L ((Ideal.Quotient.mk L_BP').comp (algebraMap B _)) fun b hb => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ hb
    let _ : Algebra (B ⧸ L) (Localization.AtPrime P' ⧸ L_BP') := φB.toAlgebra
    Module.Flat (B ⧸ L) (Localization.AtPrime P' ⧸ L_BP') := by
  intro L_BP' φB _
  let Pbar : Ideal (B ⧸ L) := P'.map (Ideal.Quotient.mk L)
  have _ : Pbar.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hLP')
  have hloc : IsLocalization Pbar.primeCompl (Localization.AtPrime P' ⧸ L_BP') := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨b', hb'⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
      have hbP' : b ∉ P' := fun h => hb' (Ideal.mem_map_of_mem _ h)
      exact (IsLocalization.map_units (Localization.AtPrime P') (⟨b, hbP'⟩ : P'.primeCompl)).map
        (Ideal.Quotient.mk L_BP')
    · intro z
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨⟨b, ⟨s, hs⟩⟩, hw⟩ := IsLocalization.surj P'.primeCompl w
      have hs' : Ideal.Quotient.mk L s ∈ Pbar.primeCompl := by
        intro hmem
        change Ideal.Quotient.mk L s ∈ Ideal.map (Ideal.Quotient.mk L) P' at hmem
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem
        obtain ⟨y, hy, hyeq⟩ := hmem
        exact hs (sub_sub_cancel y s ▸ P'.sub_mem hy (hLP' ((Ideal.Quotient.eq).mp hyeq)))
      refine ⟨⟨Ideal.Quotient.mk L b, ⟨Ideal.Quotient.mk L s, hs'⟩⟩, ?_⟩
      dsimp only at hw ⊢
      have := congrArg (Ideal.Quotient.mk L_BP') hw
      rw [map_mul] at this
      exact this
    · intro b₁' b₂' heq
      obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective b₁'
      obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective b₂'
      have hdiff : algebraMap B (Localization.AtPrime P') (b₁ - b₂) ∈ L_BP' := by
        rw [map_sub, ← Ideal.Quotient.eq]; exact heq
      have hmem := (IsLocalization.mem_map_algebraMap_iff P'.primeCompl
        (Localization.AtPrime P')).mp hdiff
      obtain ⟨⟨⟨y, hy⟩, ⟨s, hs⟩⟩, hys⟩ := hmem
      dsimp only at hys
      have h0 : algebraMap B (Localization.AtPrime P') (s * (b₁ - b₂) - y) = 0 := by
        rw [map_sub, map_mul, mul_comm, hys, sub_self]
      obtain ⟨⟨t, ht⟩, ht0⟩ := (IsLocalization.map_eq_zero_iff P'.primeCompl _ _).mp h0
      have hts : t * s ∉ P' := P'.primeCompl.mul_mem ht hs
      have hts_mem : (t * s) * (b₁ - b₂) ∈ L := by
        rw [mul_sub] at ht0
        have : t * s * (b₁ - b₂) = t * y := by rw [mul_assoc]; exact sub_eq_zero.mp ht0
        rw [this]; exact L.mul_mem_left t hy
      have hts' : Ideal.Quotient.mk L (t * s) ∈ Pbar.primeCompl := by
        intro hmem'
        change Ideal.Quotient.mk L (t * s) ∈ Ideal.map (Ideal.Quotient.mk L) P' at hmem'
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem'
        obtain ⟨y', hy', hyeq'⟩ := hmem'
        exact hts (sub_sub_cancel y' (t * s) ▸ P'.sub_mem hy' (hLP' ((Ideal.Quotient.eq).mp hyeq')))
      refine ⟨⟨Ideal.Quotient.mk L (t * s), hts'⟩, ?_⟩
      dsimp only
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub]
      exact hts_mem
  exact IsLocalization.flat (Localization.AtPrime P' ⧸ L_BP') Pbar.primeCompl

/-- Helper: if `N = Localization.Away a' ⊗[R] M` is `R`-flat (free over `R_{a'}`), `S` is a
flat `R`-algebra where `algebraMap R S a'` is a unit, and `S''` is a flat `S`-algebra, then
`S'' ⊗[S] M` is `R`-flat! (Cleanly isolates `eNQ` with zero `Ideal.Quotient` noise!) -/
lemma flat_baseChange_of_away_free {R S S'' M : Type*} [CommRing R] [CommRing S] [CommRing S'']
    [Algebra R S] [Algebra S S''] [Algebra R S''] [IsScalarTower R S S'']
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
    (a' : R) [Module.Free (Localization.Away a') (Localization.Away a' ⊗[R] M)]
    [Module.Flat S S''] (ha : IsUnit (algebraMap R S'' a')) :
    Module.Flat R (S'' ⊗[S] M) := by
  have hN_flat : Module.Flat R (Localization.Away a' ⊗[R] M) :=
    Module.Flat.trans R (Localization.Away a') (Localization.Away a' ⊗[R] M)
  let lS (s : S) : (Localization.Away a' ⊗[R] M) →ₗ[R] (Localization.Away a' ⊗[R] M) :=
    LinearMap.lTensor (Localization.Away a') (Algebra.lsmul R R M s)
  let _ : Module S (Localization.Away a' ⊗[R] M) :=
    { smul := fun s x => lS s x
      one_smul := fun x => by
        change lS 1 x = x
        induction x using TensorProduct.induction_on with
        | zero => exact map_zero (lS 1)
        | add x₁ x₂ h₁ h₂ => rw [map_add, h₁, h₂]
        | tmul z m =>
          change z ⊗ₜ[R] ((1 : S) • m) = z ⊗ₜ[R] m
          rw [one_smul]
      mul_smul := fun s₁ s₂ x => by
        change lS (s₁ * s₂) x = lS s₁ (lS s₂ x)
        induction x using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero, map_zero]
        | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
        | tmul z m =>
          change z ⊗ₜ[R] ((s₁ * s₂) • m) = z ⊗ₜ[R] (s₁ • (s₂ • m))
          rw [mul_smul]
      smul_zero := fun s => map_zero (lS s)
      smul_add := fun s x₁ x₂ => map_add (lS s) x₁ x₂
      add_smul := fun s₁ s₂ x => by
        change lS (s₁ + s₂) x = lS s₁ x + lS s₂ x
        induction x using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero, map_zero, add_zero]
        | add x₁ x₂ h₁ h₂ =>
          rw [map_add, map_add, map_add, h₁, h₂]; abel
        | tmul z m =>
          change z ⊗ₜ[R] ((s₁ + s₂) • m) = z ⊗ₜ[R] (s₁ • m) + z ⊗ₜ[R] (s₂ • m)
          rw [add_smul, TensorProduct.tmul_add]
      zero_smul := fun x => by
        change lS 0 x = 0
        induction x using TensorProduct.induction_on with
        | zero => exact map_zero (lS 0)
        | add x₁ x₂ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
        | tmul z m =>
          change z ⊗ₜ[R] ((0 : S) • m) = 0
          rw [zero_smul, TensorProduct.tmul_zero] }
  have _ : IsScalarTower R S (Localization.Away a' ⊗[R] M) :=
    IsScalarTower.of_algebraMap_smul fun r x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x₁ x₂ h₁ h₂ => rw [smul_add, smul_add, h₁, h₂]
      | tmul z m =>
        change z ⊗ₜ[R] (algebraMap R S r • m) = (r • z) ⊗ₜ[R] m
        rw [IsScalarTower.algebraMap_smul, ← TensorProduct.smul_tmul]
  have hBN_flat : Module.Flat R (S'' ⊗[S] (Localization.Away a' ⊗[R] M)) :=
    flat_tensor_of_flat_base
  let ι : Localization.Away a' →+* S'' := IsLocalization.Away.lift a' ha
  have hι : ∀ r : R, ι (algebraMap R _ r) = algebraMap R S'' r := fun r =>
    IsLocalization.Away.lift_eq a' ha r
  let inner (b'' : S'') : (Localization.Away a' ⊗[R] M) →ₗ[R] (S'' ⊗[S] M) :=
    TensorProduct.lift (R := R)
      ({ toFun := fun z =>
          { toFun := fun m => (b'' * ι z) ⊗ₜ[S] m
            map_add' := fun m₁ m₂ => TensorProduct.tmul_add _ _ _
            map_smul' := fun r m => by
              dsimp only [RingHom.id_apply]
              rw [← IsScalarTower.algebraMap_smul S r m, ← TensorProduct.smul_tmul,
                IsScalarTower.algebraMap_smul S r]
              rfl }
         map_add' := fun z₁ z₂ => LinearMap.ext fun m => by
           change (b'' * ι (z₁ + z₂)) ⊗ₜ[S] m = (b'' * ι z₁) ⊗ₜ[S] m + (b'' * ι z₂) ⊗ₜ[S] m
           rw [map_add, mul_add, TensorProduct.add_tmul]
         map_smul' := fun r z => LinearMap.ext fun m => by
           dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
           change (b'' * ι (r • z)) ⊗ₜ[S] m = (r • (b'' * ι z)) ⊗ₜ[S] m
           rw [Algebra.smul_def, Algebra.smul_def, map_mul, hι]
           congr 1; ring } : Localization.Away a' →ₗ[R] M →ₗ[R] (S'' ⊗[S] M))
  let toF : (S'' ⊗[S] (Localization.Away a' ⊗[R] M)) →ₗ[R] (S'' ⊗[S] M) :=
    (TensorProduct.lift (R := S)
      ({ toFun := fun b'' =>
          { toFun := fun x => inner b'' x
            map_add' := fun x₁ x₂ => map_add (inner b'') x₁ x₂
            map_smul' := fun s x => by
              induction x using TensorProduct.induction_on with
              | zero => simp
              | add x₁ x₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
              | tmul z m =>
                dsimp only [RingHom.id_apply]
                change (b'' * ι z) ⊗ₜ[S] (s • m) = (s • (b'' * ι z)) ⊗ₜ[S] m
                rw [← TensorProduct.smul_tmul] }
         map_add' := fun b₁ b₂ => LinearMap.ext fun x => by
           induction x using TensorProduct.induction_on with
           | zero => simp
           | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
           | tmul z m =>
             change ((b₁ + b₂) * ι z) ⊗ₜ[S] m = (b₁ * ι z) ⊗ₜ[S] m + (b₂ * ι z) ⊗ₜ[S] m
             rw [add_mul, TensorProduct.add_tmul]
         map_smul' := fun s b'' => LinearMap.ext fun x => by
           induction x using TensorProduct.induction_on with
           | zero => simp
           | add x₁ x₂ h₁ h₂ =>
             simp only [LinearMap.smul_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
           | tmul z m =>
             dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
             change ((s • b'') * ι z) ⊗ₜ[S] m = (s • (b'' * ι z)) ⊗ₜ[S] m
             rw [smul_mul_assoc] } :
             S'' →ₗ[S] (Localization.Away a' ⊗[R] M) →ₗ[S] (S'' ⊗[S] M))).restrictScalars R
  let invF : (S'' ⊗[S] M) →ₗ[R] (S'' ⊗[S] (Localization.Away a' ⊗[R] M)) :=
    (TensorProduct.lift (R := S)
      ({ toFun := fun b'' =>
          { toFun := fun m => b'' ⊗ₜ[S] ((1 : Localization.Away a') ⊗ₜ[R] m)
            map_add' := fun m₁ m₂ => by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
            map_smul' := fun s m => by
              change b'' ⊗ₜ[S] (s • ((1 : Localization.Away a') ⊗ₜ[R] m)) = _
              rw [← TensorProduct.smul_tmul]; rfl }
         map_add' := fun b₁ b₂ => LinearMap.ext fun m => TensorProduct.add_tmul _ _ _
         map_smul' := fun s b'' => LinearMap.ext fun m => rfl } :
        S'' →ₗ[S] M →ₗ[S] (S'' ⊗[S] (Localization.Away a' ⊗[R] M)))).restrictScalars R
  let eNQ : (S'' ⊗[S] (Localization.Away a' ⊗[R] M)) ≃ₗ[R] (S'' ⊗[S] M) := by
    refine LinearEquiv.ofLinearMap toF invF ?_ ?_
    · apply LinearMap.ext; intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | tmul b'' m =>
        change (b'' * ι 1) ⊗ₜ[S] m = b'' ⊗ₜ[S] m
        rw [map_one, mul_one]
    · apply LinearMap.ext; intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | tmul b'' x =>
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x₁ x₂ h₁ h₂ =>
          simp only [TensorProduct.tmul_add, LinearMap.comp_apply, map_add] at h₁ h₂ ⊢
          rw [h₁, h₂]
        | tmul z m =>
          change (b'' * ι z) ⊗ₜ[S] ((1 : Localization.Away a') ⊗ₜ[R] m) = b'' ⊗ₜ[S] (z ⊗ₜ[R] m)
          induction z using Localization.induction_on with
          | H pair =>
            rcases pair with ⟨r, s⟩
            obtain ⟨k, hk⟩ := s.2
            have hs_eq : (s : R) = a' ^ k := hk.symm
            have hk_unit : IsUnit (algebraMap R S'' (s : R)) := by
              rw [hs_eq, map_pow]; exact ha.pow k
            obtain ⟨u, hu⟩ := hk_unit
            have hmul : (u : S'') • ((b'' * ι (Localization.mk r s)) ⊗ₜ[S]
                ((1 : Localization.Away a') ⊗ₜ[R] m)) =
                (u : S'') • (b'' ⊗ₜ[S] (Localization.mk r s ⊗ₜ[R] m)) := by
              rw [hu]
              change (algebraMap R S'' (s : R) * (b'' * ι (Localization.mk r s))) ⊗ₜ[S]
                  ((1 : Localization.Away a') ⊗ₜ[R] m) =
                (algebraMap R S'' (s : R) * b'') ⊗ₜ[S] (Localization.mk r s ⊗ₜ[R] m)
              have hι_mul : algebraMap R S'' (s : R) * ι (Localization.mk r s) =
                  algebraMap R S'' r := by
                rw [← hι, ← map_mul, mul_comm, Localization.mk_eq_mk', IsLocalization.mk'_spec, hι]
              have hL : algebraMap R S'' (s : R) * (b'' * ι (Localization.mk r s)) =
                  algebraMap R S'' r * b'' := by
                rw [← mul_assoc, mul_comm _ b'', mul_assoc, hι_mul, mul_comm]
              rw [hL, IsScalarTower.algebraMap_apply R S S'', ← Algebra.smul_def,
                TensorProduct.smul_tmul, IsScalarTower.algebraMap_apply R S S'',
                ← Algebra.smul_def, TensorProduct.smul_tmul]
              congr 1
              change (1 : Localization.Away a') ⊗ₜ[R] (algebraMap R S r • m) =
                Localization.mk r s ⊗ₜ[R] (algebraMap R S (s : R) • m)
              rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul,
                ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul]
              congr 1
              rw [Algebra.smul_def, mul_one, Algebra.smul_def, mul_comm, Localization.mk_eq_mk',
                IsLocalization.mk'_spec]
            have := congrArg (fun t => (↑u⁻¹ : S'') • t) hmul
            simpa only [← mul_smul, Units.inv_mul, one_smul] using this
  exact Module.Flat.of_linearEquiv eNQ.symm

/-- Canonical `(R ⧸ I)`-module structure on `M ⧸ (I • ⊤)`. -/
abbrev quotSMulModule {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (I : Ideal R) :
    Module (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))) where
  smul c x :=
    Quotient.liftOn₂' c x (fun r m => Submodule.Quotient.mk (r • m)) fun r₁ m₁ r₂ m₂ hr hm => by
      rw [Submodule.Quotient.eq]
      have hr' : r₁ - r₂ ∈ I := (Submodule.quotientRel_def I).mp hr
      have hm' : m₁ - m₂ ∈ I • (⊤ : Submodule R M) := (Submodule.quotientRel_def _).mp hm
      have hdecomp : r₁ • m₁ - r₂ • m₂ = (r₁ - r₂) • m₁ + r₂ • (m₁ - m₂) := by
        rw [sub_smul, smul_sub]; abel
      rw [hdecomp]
      exact Submodule.add_mem _ (Submodule.smul_mem_smul hr' Submodule.mem_top)
        (Submodule.smul_mem _ r₂ hm')
  one_smul x := Quotient.inductionOn' x fun m => congrArg Submodule.Quotient.mk (one_smul R m)
  mul_smul c₁ c₂ x :=
    Quotient.inductionOn₃' c₁ c₂ x fun r₁ r₂ m =>
      congrArg Submodule.Quotient.mk (mul_smul r₁ r₂ m)
  smul_zero c := Quotient.inductionOn' c fun r => congrArg Submodule.Quotient.mk (smul_zero r)
  smul_add c x₁ x₂ :=
    Quotient.inductionOn₃' c x₁ x₂ fun r m₁ m₂ =>
      congrArg Submodule.Quotient.mk (smul_add r m₁ m₂)
  add_smul c₁ c₂ x :=
    Quotient.inductionOn₃' c₁ c₂ x fun r₁ r₂ m =>
      congrArg Submodule.Quotient.mk (add_smul r₁ r₂ m)
  zero_smul x := Quotient.inductionOn' x fun m => congrArg Submodule.Quotient.mk (zero_smul R m)

/-- Upgrade `TensorProduct.quotTensorEquivQuotSMul` to an `(R ⧸ I)`-linear equivalence. -/
noncomputable def quotTensorEquivQuotSMulLinear {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (I : Ideal R) :
    let _ := quotSMulModule (M := M) I
    ((R ⧸ I) ⊗[R] M) ≃ₗ[R ⧸ I] (M ⧸ (I • (⊤ : Submodule R M))) :=
  let _ := quotSMulModule (M := M) I
  let e := TensorProduct.quotTensorEquivQuotSMul M I
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := map_add e
    map_smul' := fun c x => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x₁ x₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]
      | tmul d m =>
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective d
        change e ((Ideal.Quotient.mk I (r * s)) ⊗ₜ[R] m) =
          Ideal.Quotient.mk I r • e ((Ideal.Quotient.mk I s) ⊗ₜ[R] m)
        simp only [e, TensorProduct.quotTensorEquivQuotSMul_mk_tmul]
        change Submodule.Quotient.mk ((r * s) • m) = Submodule.Quotient.mk (r • (s • m))
        rw [mul_smul] }

/-- If `S` is a localization of `R` at `T` and an `S`-module `W` is flat over `R` (via
`algebraMap R S`), then `W` is flat over `S`. -/
lemma flat_of_isLocalization_ring {R S W : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (T : Submonoid R) [IsLocalization T S] [AddCommGroup W] [Module S W]
    (h : @Module.Flat R W _ _ (Module.compHom W (algebraMap R S))) :
    Module.Flat S W := by
  let _ : Module R W := Module.compHom W (algebraMap R S)
  let eA : Localization T ≃ₐ[R] S := IsLocalization.algEquiv T (Localization T) S
  let e : Localization T ≃+* S := eA.toRingEquiv
  let _ : Module (Localization T) W := Module.compHom W e.toRingHom
  have _ : IsScalarTower R (Localization T) W :=
    IsScalarTower.of_algebraMap_smul fun r w => by
      change eA (algebraMap R _ r) • w = algebraMap R S r • w
      rw [eA.commutes]
  have _ : Module.Flat (Localization T) W := (flat_localization_iff T).mpr h
  exact flat_of_ringEquiv_self e (fun _ _ => rfl)

/-- Abstract image of `I' : Submodule RP F'` in `F' ⧸ (J • ⊤)` as an `(Rp ⧸ J)`-submodule. -/
def fiberQuotSubmodule {Rp RP F' : Type*} [CommRing Rp] [CommRing RP] [Algebra Rp RP]
    [AddCommGroup F'] [Module RP F'] [Module Rp F'] [IsScalarTower Rp RP F']
    (J : Ideal Rp) (I' : Submodule RP F') :
    let _ := quotSMulModule (M := F') J
    Submodule (Rp ⧸ J) (F' ⧸ (J • (⊤ : Submodule Rp F'))) :=
  let _ := quotSMulModule (M := F') J
  { carrier := Submodule.mkQ (J • (⊤ : Submodule Rp F')) '' (I' : Set F')
    add_mem' := by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x + y, I'.add_mem hx hy, map_add _ x y⟩
    zero_mem' := ⟨0, I'.zero_mem, map_zero _⟩
    smul_mem' := by
      rintro c _ ⟨x, hx, rfl⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      refine ⟨algebraMap Rp RP r • x, I'.smul_mem _ hx, ?_⟩
      rw [IsScalarTower.algebraMap_smul]
      rfl }

/-- `(B ⧸ pB)`-module structure on `F' ⧸ (I' ⊔ pB_RP • ⊤)` for any `RP`-module `F'`. -/
noncomputable abbrev singleQuotBModule {B RP F' : Type*} [CommRing B] [CommRing RP] [Algebra B RP]
    [AddCommGroup F'] [Module RP F'] (pB : Ideal B) (I' : Submodule RP F') :
    Module (B ⧸ pB) (F' ⧸ (I' ⊔ (pB.map (algebraMap B RP) • (⊤ : Submodule RP F')))) :=
  { smul := fun b' w =>
      Quotient.liftOn' b' (fun b =>
        Quotient.liftOn' w (fun t => Submodule.Quotient.mk (algebraMap B RP b • t)) (by
          intro t₁ t₂ ht
          have hd : t₁ - t₂ ∈ I' ⊔ (pB.map (algebraMap B RP) • (⊤ : Submodule RP F')) :=
            (Submodule.quotientRel_def _).mp ht
          rw [Submodule.Quotient.eq, ← smul_sub]
          exact Submodule.smul_mem _ _ hd)) (by
        intro b₁ b₂ hb
        have hd : b₁ - b₂ ∈ pB := (Submodule.quotientRel_def pB).mp hb
        induction w using Submodule.Quotient.induction_on with | H t =>
        change Submodule.Quotient.mk (algebraMap B RP b₁ • t) =
          Submodule.Quotient.mk (algebraMap B RP b₂ • t)
        rw [Submodule.Quotient.eq, ← sub_smul, ← map_sub]
        exact Submodule.mem_sup_right
          (Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hd) Submodule.mem_top))
    one_smul := fun w => by
      induction w using Submodule.Quotient.induction_on with | H t =>
      change Submodule.Quotient.mk (algebraMap B RP 1 • t) = _
      rw [map_one, one_smul]
    mul_smul := fun b₁' b₂' w => by
      obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective b₁'
      obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective b₂'
      induction w using Submodule.Quotient.induction_on with | H t =>
      change Submodule.Quotient.mk (algebraMap B RP (b₁ * b₂) • t) =
        Submodule.Quotient.mk (algebraMap B RP b₁ • (algebraMap B RP b₂ • t))
      rw [map_mul, mul_smul]
    smul_zero := fun b' => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
      change Submodule.Quotient.mk (algebraMap B RP b • 0) = 0
      rw [smul_zero]; rfl
    smul_add := fun b' w₁ w₂ => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
      induction w₁ using Submodule.Quotient.induction_on with | H t₁ =>
      induction w₂ using Submodule.Quotient.induction_on with | H t₂ =>
      change Submodule.Quotient.mk (algebraMap B RP b • (t₁ + t₂)) =
        Submodule.Quotient.mk (algebraMap B RP b • t₁) +
          Submodule.Quotient.mk (algebraMap B RP b • t₂)
      rw [smul_add, Submodule.Quotient.mk_add]
    add_smul := fun b₁' b₂' w => by
      obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective b₁'
      obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective b₂'
      induction w using Submodule.Quotient.induction_on with | H t =>
      change Submodule.Quotient.mk (algebraMap B RP (b₁ + b₂) • t) =
        Submodule.Quotient.mk (algebraMap B RP b₁ • t) +
          Submodule.Quotient.mk (algebraMap B RP b₂ • t)
      rw [map_add, add_smul, Submodule.Quotient.mk_add]
    zero_smul := fun w => by
      induction w using Submodule.Quotient.induction_on with | H t =>
      change Submodule.Quotient.mk (algebraMap B RP 0 • t) = 0
      rw [map_zero, zero_smul]; rfl }

lemma singleQuotBModule_smul_mk {B RP F' : Type*} [CommRing B] [CommRing RP] [Algebra B RP]
    [AddCommGroup F'] [Module RP F'] (pB : Ideal B) (I' : Submodule RP F') (b : B) (t : F') :
    let _ := singleQuotBModule pB I'
    Ideal.Quotient.mk pB b •
        (Submodule.Quotient.mk t :
          F' ⧸ (I' ⊔ (pB.map (algebraMap B RP) • (⊤ : Submodule RP F')))) =
      Submodule.Quotient.mk (algebraMap B RP b • t) := rfl

/-- Third isomorphism theorem: `(F' ⧸ (p_Rp • ⊤)) ⧸ fiberQuotSubmodule p_Rp I'` is
`(A ⧸ p)`-linearly isomorphic to the single quotient `F' ⧸ (I' ⊔ pB_RP • ⊤)`. -/
noncomputable def doubleQuotEquivSingleQuot {A B Rp RP F' : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [CommRing Rp] [CommRing RP] [Algebra A Rp] [Algebra B RP] [Algebra Rp RP]
    (hcomm : ∀ a : A, algebraMap Rp RP (algebraMap A Rp a) = algebraMap B RP (algebraMap A B a))
    [AddCommGroup F'] [Module RP F'] [Module Rp F'] [IsScalarTower Rp RP F']
    (p : Ideal A) (I' : Submodule RP F') :
    let p_Rp : Ideal Rp := p.map (algebraMap A Rp)
    let pB : Ideal B := p.map (algebraMap A B)
    let _ : Module (Rp ⧸ p_Rp) (F' ⧸ (p_Rp • (⊤ : Submodule Rp F'))) := quotSMulModule p_Rp
    let I'' := fiberQuotSubmodule p_Rp I'
    let φA : (A ⧸ p) →+* (Rp ⧸ p_Rp) :=
      Ideal.Quotient.lift p ((Ideal.Quotient.mk p_Rp).comp (algebraMap A Rp)) fun x hx => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ hx
    let φ' : (A ⧸ p) →+* (B ⧸ pB) :=
      Ideal.Quotient.lift p ((Ideal.Quotient.mk pB).comp (algebraMap A B)) fun x hx => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem (algebraMap A B) hx
    let _ : Module (A ⧸ p) ((F' ⧸ (p_Rp • (⊤ : Submodule Rp F'))) ⧸ I'') := Module.compHom _ φA
    let _ : Module (B ⧸ pB) (F' ⧸ (I' ⊔ (pB.map (algebraMap B RP) • (⊤ : Submodule RP F')))) :=
      singleQuotBModule pB I'
    let _ : Module (A ⧸ p) (F' ⧸ (I' ⊔ (pB.map (algebraMap B RP) • (⊤ : Submodule RP F')))) :=
      Module.compHom _ φ'
    ((F' ⧸ (p_Rp • (⊤ : Submodule Rp F'))) ⧸ I'') ≃ₗ[A ⧸ p]
      (F' ⧸ (I' ⊔ (pB.map (algebraMap B RP) • (⊤ : Submodule RP F')))) := by
  intro p_Rp pB _ I'' φA φ' _ _ _
  let pB_RP : Ideal RP := pB.map (algebraMap B RP)
  have hpB_eq : p_Rp.map (algebraMap Rp RP) = pB_RP := by
    dsimp only [p_Rp, pB_RP, pB]
    rw [Ideal.map_map, Ideal.map_map]
    congr 1; ext a; exact hcomm a
  have htop_r : (⊤ : Submodule Rp F') = (⊤ : Submodule RP F').restrictScalars Rp := rfl
  let N : Submodule RP F' := I' ⊔ (pB_RP • (⊤ : Submodule RP F'))
  let mkF'' := Submodule.mkQ (p_Rp • (⊤ : Submodule Rp F'))
  have hle_p : ∀ t ∈ p_Rp • (⊤ : Submodule Rp F'), (Submodule.mkQ N) t = 0 := by
    intro t ht
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [htop_r, ← smul_ideal_map_eq_restrictScalars (R := RP), hpB_eq] at ht
    change t ∈ pB_RP • (⊤ : Submodule RP F') at ht
    exact Submodule.mem_sup_right ht
  let to1 := QuotientAddGroup.lift (p_Rp • (⊤ : Submodule Rp F')).toAddSubgroup
    (Submodule.mkQ N).toAddMonoidHom fun t ht => hle_p t ht
  have hle_I : ∀ v ∈ I'', to1 v = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    change Submodule.mkQ N x = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_left hx
  let toAdd := QuotientAddGroup.lift I''.toAddSubgroup to1 fun v hv => hle_I v hv
  have hle_N : ∀ t ∈ N, (Submodule.mkQ I'').toAddMonoidHom (mkF''.toAddMonoidHom t) = 0 := by
    intro t ht
    rw [Submodule.mem_sup] at ht
    rcases ht with ⟨x, hx, y, hy, rfl⟩
    rw [map_add, map_add]
    have hy0 : mkF'' y = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, htop_r,
        ← smul_ideal_map_eq_restrictScalars (R := RP), hpB_eq]
      exact hy
    change Submodule.Quotient.mk (mkF'' x) + Submodule.Quotient.mk (mkF'' y) = 0
    rw [hy0, Submodule.Quotient.mk_zero, add_zero, Submodule.Quotient.mk_eq_zero]
    exact ⟨x, hx, rfl⟩
  let invAdd := QuotientAddGroup.lift N.toAddSubgroup
    ((Submodule.mkQ I'').toAddMonoidHom.comp mkF''.toAddMonoidHom) fun t ht => hle_N t ht
  exact
    { toFun := toAdd
      invFun := invAdd
      left_inv := fun w => by
        induction w using Submodule.Quotient.induction_on with | H v =>
        induction v using Submodule.Quotient.induction_on with | H t =>
        rfl
      right_inv := fun w => by
        induction w using Submodule.Quotient.induction_on with | H t =>
        rfl
      map_add' := map_add toAdd
      map_smul' := fun a' w => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
        induction w using Submodule.Quotient.induction_on with | H v =>
        induction v using Submodule.Quotient.induction_on with | H t =>
        change Submodule.Quotient.mk (algebraMap A Rp a • t) =
          Submodule.Quotient.mk (algebraMap B RP (algebraMap A B a) • t)
        rw [← IsScalarTower.algebraMap_smul RP (algebraMap A Rp a) t, hcomm a] }

/-- Forward `(A ⧸ p)`-linear map `(RP ⧸ pB_RP) ⊗[B ⧸ pB] (Q ⧸ pB Q) → (RP ⊗[B] (Fin n → B)) ⧸ N`. -/
noncomputable def tensorQuotToSingleQuot {A B RP Q : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [CommRing RP] [Algebra B RP] [AddCommGroup Q] [Module B Q]
    (p : Ideal A) {n : ℕ} (π : (Fin n → B) →ₗ[B] Q) (hπ : Function.Surjective π) :
    let pB : Ideal B := p.map (algebraMap A B)
    let φ' : (A ⧸ p) →+* (B ⧸ pB) :=
      Ideal.Quotient.lift p ((Ideal.Quotient.mk pB).comp (algebraMap A B)) fun x hx => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem (algebraMap A B) hx
    let _ : Algebra (A ⧸ p) (B ⧸ pB) := φ'.toAlgebra
    let _ : Module (B ⧸ pB) (Q ⧸ (pB • (⊤ : Submodule B Q))) := quotSMulModule pB
    let pB_RP : Ideal RP := pB.map (algebraMap B RP)
    let φB : (B ⧸ pB) →+* (RP ⧸ pB_RP) :=
      Ideal.Quotient.lift pB ((Ideal.Quotient.mk pB_RP).comp (algebraMap B RP)) fun b hb => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ hb
    let _ : Algebra (B ⧸ pB) (RP ⧸ pB_RP) := φB.toAlgebra
    let _ : Algebra (A ⧸ p) (RP ⧸ pB_RP) := (φB.comp φ').toAlgebra
    let I' : Submodule RP (RP ⊗[B] (Fin n → B)) :=
      LinearMap.range ((LinearMap.ker π).subtype.baseChange RP)
    let _ : Module (B ⧸ pB)
        ((RP ⊗[B] (Fin n → B)) ⧸ (I' ⊔ (pB_RP • (⊤ : Submodule RP (RP ⊗[B] (Fin n → B)))))) :=
      singleQuotBModule pB I'
    let _ : Module (A ⧸ p)
        ((RP ⊗[B] (Fin n → B)) ⧸ (I' ⊔ (pB_RP • (⊤ : Submodule RP (RP ⊗[B] (Fin n → B)))))) :=
      Module.compHom _ φ'
    ((RP ⧸ pB_RP) ⊗[B ⧸ pB] (Q ⧸ (pB • (⊤ : Submodule B Q)))) →ₗ[A ⧸ p]
      ((RP ⊗[B] (Fin n → B)) ⧸ (I' ⊔ (pB_RP • (⊤ : Submodule RP (RP ⊗[B] (Fin n → B)))))) := by
  intro pB φ' _ _ pB_RP φB _ _ I' _ _
  have _ : IsScalarTower (A ⧸ p) (B ⧸ pB) (RP ⧸ pB_RP) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let N : Submodule RP (RP ⊗[B] (Fin n → B)) :=
    I' ⊔ (pB_RP • (⊤ : Submodule RP (RP ⊗[B] (Fin n → B))))
  have _ : IsScalarTower (A ⧸ p) (B ⧸ pB) ((RP ⊗[B] (Fin n → B)) ⧸ N) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let toAux (z : RP) (q : Q) : (RP ⊗[B] (Fin n → B)) ⧸ N :=
    Submodule.Quotient.mk (z ⊗ₜ[B] (hπ q).choose)
  have htoAux_indep : ∀ (z : RP) (x : Fin n → B),
      toAux z (π x) = Submodule.Quotient.mk (z ⊗ₜ[B] x) := by
    intro z x
    dsimp only [toAux]
    rw [Submodule.Quotient.eq, ← TensorProduct.tmul_sub]
    exact Submodule.mem_sup_left ⟨z ⊗ₜ[B] ⟨(hπ (π x)).choose - x, by
      change π ((hπ (π x)).choose - x) = 0
      rw [map_sub, (hπ (π x)).choose_spec, sub_self]⟩, by simp⟩
  have htoAux_zero_B : ∀ (z : RP) (q : Q), z ∈ pB_RP → toAux z q = 0 := by
    intro z q hz
    dsimp only [toAux]
    rw [Submodule.Quotient.mk_eq_zero]
    have hz_eq : z ⊗ₜ[B] (hπ q).choose = z • ((1 : RP) ⊗ₜ[B] (hπ q).choose) := by
      change z ⊗ₜ[B] _ = (z * 1) ⊗ₜ[B] _; rw [mul_one]
    rw [hz_eq]
    exact Submodule.mem_sup_right (Submodule.smul_mem_smul hz Submodule.mem_top)
  have htoAux_zero_Q : ∀ (z : RP) (q : Q), q ∈ pB • (⊤ : Submodule B Q) → toAux z q = 0 := by
    intro z q hq
    refine Submodule.smul_induction_on hq ?_ ?_
    · intro r hr y _
      obtain ⟨x, rfl⟩ := hπ y
      rw [← map_smul, htoAux_indep, Submodule.Quotient.mk_eq_zero]
      have : z ⊗ₜ[B] (r • x) = algebraMap B RP r • (z ⊗ₜ[B] x) := by
        change z ⊗ₜ[B] (r • x) = (algebraMap B RP r * z) ⊗ₜ[B] x
        rw [← Algebra.smul_def, TensorProduct.smul_tmul]
      rw [this]
      exact Submodule.mem_sup_right
        (Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr) Submodule.mem_top)
    · intro q₁ q₂ h₁ h₂
      obtain ⟨x₁, rfl⟩ := hπ q₁
      obtain ⟨x₂, rfl⟩ := hπ q₂
      rw [← map_add, htoAux_indep z (x₁ + x₂), TensorProduct.tmul_add, Submodule.Quotient.mk_add,
        ← htoAux_indep z x₁, ← htoAux_indep z x₂, h₁, h₂, add_zero]
  let toG_fun (z' : RP ⧸ pB_RP) (q' : Q ⧸ (pB • (⊤ : Submodule B Q))) :
      (RP ⊗[B] (Fin n → B)) ⧸ N :=
    Quotient.liftOn' z' (fun z =>
      Quotient.liftOn' q' (fun q => toAux z q) (by
        intro q₁ q₂ hq
        have hq' : q₁ - q₂ ∈ pB • (⊤ : Submodule B Q) := (Submodule.quotientRel_def _).mp hq
        obtain ⟨x₁, rfl⟩ := hπ q₁
        obtain ⟨x₂, rfl⟩ := hπ q₂
        rw [← sub_eq_zero, htoAux_indep z x₁, htoAux_indep z x₂,
          ← Submodule.Quotient.mk_sub, ← TensorProduct.tmul_sub,
          ← htoAux_indep z (x₁ - x₂), map_sub]
        exact htoAux_zero_Q z _ hq')) (by
      intro z₁ z₂ hz
      have hz' : z₁ - z₂ ∈ pB_RP := (Submodule.quotientRel_def pB_RP).mp hz
      induction q' using Submodule.Quotient.induction_on with | H q =>
      obtain ⟨x, rfl⟩ := hπ q
      change toAux z₁ (π x) = toAux z₂ (π x)
      rw [← sub_eq_zero, htoAux_indep z₁ x, htoAux_indep z₂ x,
        ← Submodule.Quotient.mk_sub, ← TensorProduct.sub_tmul, ← htoAux_indep (z₁ - z₂) x]
      exact htoAux_zero_B (z₁ - z₂) (π x) hz')
  have htoG_mk : ∀ (z : RP) (x : Fin n → B),
      toG_fun (Ideal.Quotient.mk pB_RP z) (Submodule.Quotient.mk (π x)) =
        Submodule.Quotient.mk (z ⊗ₜ[B] x) := fun z x => htoAux_indep z x
  let toG_bil : (RP ⧸ pB_RP) →ₗ[B ⧸ pB] (Q ⧸ (pB • (⊤ : Submodule B Q))) →ₗ[B ⧸ pB]
        ((RP ⊗[B] (Fin n → B)) ⧸ N) :=
    { toFun := fun z' =>
        { toFun := toG_fun z'
          map_add' := fun q₁' q₂' => by
            obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z'
            induction q₁' using Submodule.Quotient.induction_on with | H q₁ =>
            induction q₂' using Submodule.Quotient.induction_on with | H q₂ =>
            obtain ⟨x₁, rfl⟩ := hπ q₁
            obtain ⟨x₂, rfl⟩ := hπ q₂
            rw [← Submodule.Quotient.mk_add, ← map_add, htoG_mk, htoG_mk, htoG_mk,
              TensorProduct.tmul_add, Submodule.Quotient.mk_add]
          map_smul' := fun b' q' => by
            obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z'
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
            induction q' using Submodule.Quotient.induction_on with | H q =>
            obtain ⟨x, rfl⟩ := hπ q
            change toG_fun (Ideal.Quotient.mk pB_RP z) (Submodule.Quotient.mk (b • π x)) =
              Ideal.Quotient.mk pB b •
                toG_fun (Ideal.Quotient.mk pB_RP z) (Submodule.Quotient.mk (π x))
            rw [← map_smul, htoG_mk, htoG_mk, singleQuotBModule_smul_mk]
            congr 1
            change z ⊗ₜ[B] (b • x) = (algebraMap B RP b * z) ⊗ₜ[B] x
            rw [← Algebra.smul_def, TensorProduct.smul_tmul] }
      map_add' := fun z₁' z₂' => LinearMap.ext fun q' => by
        obtain ⟨z₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁'
        obtain ⟨z₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂'
        induction q' using Submodule.Quotient.induction_on with | H q =>
        obtain ⟨x, rfl⟩ := hπ q
        change toG_fun (Ideal.Quotient.mk pB_RP (z₁ + z₂)) (Submodule.Quotient.mk (π x)) =
          toG_fun (Ideal.Quotient.mk pB_RP z₁) (Submodule.Quotient.mk (π x)) +
            toG_fun (Ideal.Quotient.mk pB_RP z₂) (Submodule.Quotient.mk (π x))
        rw [htoG_mk, htoG_mk, htoG_mk, TensorProduct.add_tmul, Submodule.Quotient.mk_add]
      map_smul' := fun b' z' => LinearMap.ext fun q' => by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z'
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
        induction q' using Submodule.Quotient.induction_on with | H q =>
        obtain ⟨x, rfl⟩ := hπ q
        change toG_fun (Ideal.Quotient.mk pB_RP (algebraMap B RP b * z))
            (Submodule.Quotient.mk (π x)) =
          Ideal.Quotient.mk pB b •
            toG_fun (Ideal.Quotient.mk pB_RP z) (Submodule.Quotient.mk (π x))
        rw [htoG_mk, htoG_mk, singleQuotBModule_smul_mk]; rfl }
  exact (TensorProduct.lift toG_bil).restrictScalars (A ⧸ p)

lemma tensorQuotToSingleQuot_tmul {A B RP Q : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [CommRing RP] [Algebra B RP] [AddCommGroup Q] [Module B Q]
    (p : Ideal A) {n : ℕ} (π : (Fin n → B) →ₗ[B] Q) (hπ : Function.Surjective π)
    (z : RP) (x : Fin n → B) :
    let pB : Ideal B := p.map (algebraMap A B)
    let _ : Module (B ⧸ pB) (Q ⧸ (pB • (⊤ : Submodule B Q))) := quotSMulModule pB
    let pB_RP : Ideal RP := pB.map (algebraMap B RP)
    let φB : (B ⧸ pB) →+* (RP ⧸ pB_RP) :=
      Ideal.Quotient.lift pB ((Ideal.Quotient.mk pB_RP).comp (algebraMap B RP)) fun b hb => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ hb
    let _ : Algebra (B ⧸ pB) (RP ⧸ pB_RP) := φB.toAlgebra
    tensorQuotToSingleQuot p π hπ
        ((Ideal.Quotient.mk pB_RP z) ⊗ₜ[B ⧸ pB] (Submodule.Quotient.mk (π x))) =
      Submodule.Quotient.mk (z ⊗ₜ[B] x) := by
  intro pB _ pB_RP φB _
  change Submodule.Quotient.mk (z ⊗ₜ[B] (hπ (π x)).choose) = Submodule.Quotient.mk (z ⊗ₜ[B] x)
  rw [Submodule.Quotient.eq, ← TensorProduct.tmul_sub]
  exact Submodule.mem_sup_left ⟨z ⊗ₜ[B] ⟨(hπ (π x)).choose - x, by
    change π ((hπ (π x)).choose - x) = 0
    rw [map_sub, (hπ (π x)).choose_spec, sub_self]⟩, by simp⟩

/-- Inverse `(A ⧸ p)`-linear map `(RP ⊗[B] (Fin n → B)) ⧸ N → (RP ⧸ pB_RP) ⊗[B ⧸ pB] (Q ⧸ pB Q)`. -/
noncomputable def singleQuotToTensorQuot {A B RP Q : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [CommRing RP] [Algebra B RP] [AddCommGroup Q] [Module B Q]
    (p : Ideal A) {n : ℕ} (π : (Fin n → B) →ₗ[B] Q) :
    let pB : Ideal B := p.map (algebraMap A B)
    let φ' : (A ⧸ p) →+* (B ⧸ pB) :=
      Ideal.Quotient.lift p ((Ideal.Quotient.mk pB).comp (algebraMap A B)) fun x hx => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem (algebraMap A B) hx
    let _ : Algebra (A ⧸ p) (B ⧸ pB) := φ'.toAlgebra
    let _ : Module (B ⧸ pB) (Q ⧸ (pB • (⊤ : Submodule B Q))) := quotSMulModule pB
    let pB_RP : Ideal RP := pB.map (algebraMap B RP)
    let φB : (B ⧸ pB) →+* (RP ⧸ pB_RP) :=
      Ideal.Quotient.lift pB ((Ideal.Quotient.mk pB_RP).comp (algebraMap B RP)) fun b hb => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ hb
    let _ : Algebra (B ⧸ pB) (RP ⧸ pB_RP) := φB.toAlgebra
    let _ : Algebra (A ⧸ p) (RP ⧸ pB_RP) := (φB.comp φ').toAlgebra
    let I' : Submodule RP (RP ⊗[B] (Fin n → B)) :=
      LinearMap.range ((LinearMap.ker π).subtype.baseChange RP)
    let _ : Module (B ⧸ pB)
        ((RP ⊗[B] (Fin n → B)) ⧸ (I' ⊔ (pB_RP • (⊤ : Submodule RP (RP ⊗[B] (Fin n → B)))))) :=
      singleQuotBModule pB I'
    let _ : Module (A ⧸ p)
        ((RP ⊗[B] (Fin n → B)) ⧸ (I' ⊔ (pB_RP • (⊤ : Submodule RP (RP ⊗[B] (Fin n → B)))))) :=
      Module.compHom _ φ'
    ((RP ⊗[B] (Fin n → B)) ⧸ (I' ⊔ (pB_RP • (⊤ : Submodule RP (RP ⊗[B] (Fin n → B)))))) →ₗ[A ⧸ p]
      ((RP ⧸ pB_RP) ⊗[B ⧸ pB] (Q ⧸ (pB • (⊤ : Submodule B Q)))) := by
  intro pB φ' _ _ pB_RP φB _ _ I' _ _
  let N : Submodule RP (RP ⊗[B] (Fin n → B)) :=
    I' ⊔ (pB_RP • (⊤ : Submodule RP (RP ⊗[B] (Fin n → B))))
  let _ : Module B ((RP ⧸ pB_RP) ⊗[B ⧸ pB] (Q ⧸ (pB • (⊤ : Submodule B Q)))) :=
    Module.compHom _ ((Ideal.Quotient.mk pB_RP).comp (algebraMap B RP))
  let invPre : (RP ⊗[B] (Fin n → B)) →ₗ[B]
      ((RP ⧸ pB_RP) ⊗[B ⧸ pB] (Q ⧸ (pB • (⊤ : Submodule B Q)))) :=
    TensorProduct.lift (R := B)
      ({ toFun := fun z =>
          { toFun := fun x =>
              (Ideal.Quotient.mk pB_RP z) ⊗ₜ[B ⧸ pB] (Submodule.Quotient.mk (π x))
            map_add' := fun x₁ x₂ => by
              rw [map_add, Submodule.Quotient.mk_add, TensorProduct.tmul_add]
            map_smul' := fun b x => by
              change (Ideal.Quotient.mk pB_RP z) ⊗ₜ[B ⧸ pB] (Submodule.Quotient.mk (π (b • x))) =
                (Ideal.Quotient.mk pB_RP (algebraMap B RP b) * Ideal.Quotient.mk pB_RP z) ⊗ₜ[B ⧸ pB]
                  (Submodule.Quotient.mk (π x))
              rw [map_smul]
              change _ ⊗ₜ[B ⧸ pB] (Ideal.Quotient.mk pB b • Submodule.Quotient.mk (π x)) = _
              rw [← TensorProduct.smul_tmul, Algebra.smul_def]; rfl }
         map_add' := fun z₁ z₂ => LinearMap.ext fun x => by
           change Ideal.Quotient.mk pB_RP (z₁ + z₂) ⊗ₜ[B ⧸ pB] _ = _
           rw [map_add, TensorProduct.add_tmul]; rfl
         map_smul' := fun b z => LinearMap.ext fun x => by
           change Ideal.Quotient.mk pB_RP (b • z) ⊗ₜ[B ⧸ pB]
             (Submodule.Quotient.mk (π x) : Q ⧸ (pB • (⊤ : Submodule B Q))) = _
           rw [Algebra.smul_def, map_mul]; rfl } : RP →ₗ[B] (Fin n → B) →ₗ[B] _)
  have hinv_smul_RP : ∀ (r : RP) (t : RP ⊗[B] (Fin n → B)),
      invPre (r • t) = Ideal.Quotient.mk pB_RP r • invPre t := by
    intro r t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]
    | tmul z x =>
      change Ideal.Quotient.mk pB_RP (r * z) ⊗ₜ[B ⧸ pB] _ =
        (Ideal.Quotient.mk pB_RP r * Ideal.Quotient.mk pB_RP z) ⊗ₜ[B ⧸ pB] _
      rw [map_mul]
  have hinv_N : ∀ t ∈ N, invPre t = 0 := by
    intro t ht
    rw [Submodule.mem_sup] at ht
    rcases ht with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
    rw [map_add]
    have h1 : invPre t₁ = 0 := by
      obtain ⟨u, rfl⟩ := ht₁
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u₁ u₂ hu₁ hu₂ => rw [map_add, map_add, hu₁, hu₂, add_zero]
      | tmul z y =>
        change Ideal.Quotient.mk pB_RP z ⊗ₜ[B ⧸ pB] Submodule.Quotient.mk (π y.1) = 0
        have hy0 : π y.1 = 0 := y.2
        rw [hy0, Submodule.Quotient.mk_zero, TensorProduct.tmul_zero]
    have h2 : invPre t₂ = 0 := by
      refine Submodule.smul_induction_on ht₂ ?_ ?_
      · intro r hr y _
        rw [hinv_smul_RP, (Ideal.Quotient.eq_zero_iff_mem).mpr hr, zero_smul]
      · intro y₁ y₂ hy₁ hy₂; rw [map_add, hy₁, hy₂, add_zero]
    rw [h1, h2, add_zero]
  let invG_add := QuotientAddGroup.lift N.toAddSubgroup invPre.toAddMonoidHom
    fun t ht => hinv_N t ht
  exact
    { toFun := invG_add
      map_add' := map_add invG_add
      map_smul' := fun a' w => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
        induction w using Submodule.Quotient.induction_on with | H t =>
        change invPre (algebraMap B RP (algebraMap A B a) • t) = Ideal.Quotient.mk p a • invPre t
        rw [hinv_smul_RP]; rfl }

lemma singleQuotToTensorQuot_mk_tmul {A B RP Q : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [CommRing RP] [Algebra B RP] [AddCommGroup Q] [Module B Q]
    (p : Ideal A) {n : ℕ} (π : (Fin n → B) →ₗ[B] Q) (z : RP) (x : Fin n → B) :
    let pB : Ideal B := p.map (algebraMap A B)
    let _ : Module (B ⧸ pB) (Q ⧸ (pB • (⊤ : Submodule B Q))) := quotSMulModule pB
    let pB_RP : Ideal RP := pB.map (algebraMap B RP)
    let φB : (B ⧸ pB) →+* (RP ⧸ pB_RP) :=
      Ideal.Quotient.lift pB ((Ideal.Quotient.mk pB_RP).comp (algebraMap B RP)) fun b hb => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ hb
    let _ : Algebra (B ⧸ pB) (RP ⧸ pB_RP) := φB.toAlgebra
    singleQuotToTensorQuot p π (Submodule.Quotient.mk (z ⊗ₜ[B] x)) =
      (Ideal.Quotient.mk pB_RP z) ⊗ₜ[B ⧸ pB] (Submodule.Quotient.mk (π x)) := rfl

lemma flat_singleQuot_of_flat_tensorQuot {A B RP Q : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [CommRing RP] [Algebra B RP] [AddCommGroup Q] [Module B Q]
    (p : Ideal A) {n : ℕ} (π : (Fin n → B) →ₗ[B] Q) (hπ : Function.Surjective π)
    (hBQ_flat :
      let pB : Ideal B := p.map (algebraMap A B)
      let φ' : (A ⧸ p) →+* (B ⧸ pB) :=
        Ideal.Quotient.lift p ((Ideal.Quotient.mk pB).comp (algebraMap A B)) fun x hx => by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_map_of_mem (algebraMap A B) hx
      let _ : Algebra (A ⧸ p) (B ⧸ pB) := φ'.toAlgebra
      let _ : Module (B ⧸ pB) (Q ⧸ (pB • (⊤ : Submodule B Q))) := quotSMulModule pB
      let pB_RP : Ideal RP := pB.map (algebraMap B RP)
      let φB : (B ⧸ pB) →+* (RP ⧸ pB_RP) :=
        Ideal.Quotient.lift pB ((Ideal.Quotient.mk pB_RP).comp (algebraMap B RP)) fun b hb => by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_map_of_mem _ hb
      let _ : Algebra (B ⧸ pB) (RP ⧸ pB_RP) := φB.toAlgebra
      let _ : Algebra (A ⧸ p) (RP ⧸ pB_RP) := (φB.comp φ').toAlgebra
      Module.Flat (A ⧸ p) ((RP ⧸ pB_RP) ⊗[B ⧸ pB] (Q ⧸ (pB • (⊤ : Submodule B Q))))) :
    let pB : Ideal B := p.map (algebraMap A B)
    let φ' : (A ⧸ p) →+* (B ⧸ pB) :=
      Ideal.Quotient.lift p ((Ideal.Quotient.mk pB).comp (algebraMap A B)) fun x hx => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem (algebraMap A B) hx
    let pB_RP : Ideal RP := pB.map (algebraMap B RP)
    let I' : Submodule RP (RP ⊗[B] (Fin n → B)) :=
      LinearMap.range ((LinearMap.ker π).subtype.baseChange RP)
    let _ : Module (B ⧸ pB)
        ((RP ⊗[B] (Fin n → B)) ⧸ (I' ⊔ (pB_RP • (⊤ : Submodule RP (RP ⊗[B] (Fin n → B)))))) :=
      singleQuotBModule pB I'
    @Module.Flat (A ⧸ p)
      ((RP ⊗[B] (Fin n → B)) ⧸ (I' ⊔ (pB_RP • (⊤ : Submodule RP (RP ⊗[B] (Fin n → B))))))
      _ _ (Module.compHom _ φ') := by
  intro pB φ' pB_RP I' _
  let _ : Algebra (A ⧸ p) (B ⧸ pB) := φ'.toAlgebra
  let _ : Module (B ⧸ pB) (Q ⧸ (pB • (⊤ : Submodule B Q))) := quotSMulModule pB
  let φB : (B ⧸ pB) →+* (RP ⧸ pB_RP) :=
    Ideal.Quotient.lift pB ((Ideal.Quotient.mk pB_RP).comp (algebraMap B RP)) fun b hb => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hb
  let _ : Algebra (B ⧸ pB) (RP ⧸ pB_RP) := φB.toAlgebra
  let _ : Algebra (A ⧸ p) (RP ⧸ pB_RP) := (φB.comp φ').toAlgebra
  let _ : Module (A ⧸ p)
      ((RP ⊗[B] (Fin n → B)) ⧸ (I' ⊔ (pB_RP • (⊤ : Submodule RP (RP ⊗[B] (Fin n → B)))))) :=
    Module.compHom _ φ'
  let toG := tensorQuotToSingleQuot (A := A) (B := B) (RP := RP) (Q := Q) p π hπ
  let invG := singleQuotToTensorQuot (A := A) (B := B) (RP := RP) (Q := Q) p π
  let e2 : ((RP ⧸ pB_RP) ⊗[B ⧸ pB] (Q ⧸ (pB • (⊤ : Submodule B Q)))) ≃ₗ[A ⧸ p]
      ((RP ⊗[B] (Fin n → B)) ⧸ (I' ⊔ (pB_RP • (⊤ : Submodule RP (RP ⊗[B] (Fin n → B)))))) :=
    LinearEquiv.ofLinearMap toG invG
      (by
        apply LinearMap.ext; intro w
        induction w using Submodule.Quotient.induction_on with | H t =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add t₁ t₂ h₁ h₂ =>
          simp only [LinearMap.comp_apply, LinearMap.id_apply] at h₁ h₂ ⊢
          rw [Submodule.Quotient.mk_add, map_add, map_add, h₁, h₂]
        | tmul z x =>
          simp only [LinearMap.comp_apply, LinearMap.id_apply]
          rw [singleQuotToTensorQuot_mk_tmul, tensorQuotToSingleQuot_tmul])
      (by
        apply LinearMap.ext; intro y
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y₁ y₂ h₁ h₂ =>
          simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at h₁ h₂ ⊢
          rw [h₁, h₂]
        | tmul z' q' =>
          obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z'
          induction q' using Submodule.Quotient.induction_on with | H q =>
          obtain ⟨x, rfl⟩ := hπ q
          simp only [LinearMap.comp_apply, LinearMap.id_apply]
          rw [tensorQuotToSingleQuot_tmul, singleQuotToTensorQuot_mk_tmul])
  have _ : Module.Flat (A ⧸ p) ((RP ⧸ pB_RP) ⊗[B ⧸ pB] (Q ⧸ (pB • (⊤ : Submodule B Q)))) := hBQ_flat
  exact Module.Flat.of_linearEquiv e2.symm

/-- Abstract `(A ⧸ p)`-linear isomorphism between `(RP ⧸ pB_RP) ⊗[B ⧸ pB] (Q ⧸ pB Q)` and
`(F' ⧸ p_Rp F') ⧸ I''`, via the single quotient `F' ⧸ (I' ⊔ pB_RP • ⊤)`. -/
lemma flat_quot_fiber_equiv_gen {A B Rp RP Q : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing Rp] [CommRing RP] [Algebra A Rp] [Algebra B RP] [Algebra Rp RP]
    (hcomm : ∀ a : A, algebraMap Rp RP (algebraMap A Rp a) = algebraMap B RP (algebraMap A B a))
    [AddCommGroup Q] [Module B Q] (p : Ideal A) {n : ℕ} (π : (Fin n → B) →ₗ[B] Q)
    (hπ : Function.Surjective π)
    (hBQ_flat :
      let pB : Ideal B := p.map (algebraMap A B)
      let φ' : (A ⧸ p) →+* (B ⧸ pB) :=
        Ideal.Quotient.lift p ((Ideal.Quotient.mk pB).comp (algebraMap A B)) fun x hx => by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_map_of_mem (algebraMap A B) hx
      let _ : Algebra (A ⧸ p) (B ⧸ pB) := φ'.toAlgebra
      let _ : Module (B ⧸ pB) (Q ⧸ (pB • (⊤ : Submodule B Q))) := quotSMulModule pB
      let pB_RP : Ideal RP := pB.map (algebraMap B RP)
      let φB : (B ⧸ pB) →+* (RP ⧸ pB_RP) :=
        Ideal.Quotient.lift pB ((Ideal.Quotient.mk pB_RP).comp (algebraMap B RP)) fun b hb => by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_map_of_mem _ hb
      let _ : Algebra (B ⧸ pB) (RP ⧸ pB_RP) := φB.toAlgebra
      let _ : Algebra (A ⧸ p) (RP ⧸ pB_RP) := (φB.comp φ').toAlgebra
      Module.Flat (A ⧸ p) ((RP ⧸ pB_RP) ⊗[B ⧸ pB] (Q ⧸ (pB • (⊤ : Submodule B Q))))) :
    let p_Rp : Ideal Rp := p.map (algebraMap A Rp)
    let _ : Module (Rp ⧸ p_Rp)
        ((RP ⊗[B] (Fin n → B)) ⧸ (p_Rp • (⊤ : Submodule Rp (RP ⊗[B] (Fin n → B))))) :=
      quotSMulModule p_Rp
    let I' : Submodule RP (RP ⊗[B] (Fin n → B)) :=
      LinearMap.range ((LinearMap.ker π).subtype.baseChange RP)
    let I'' := fiberQuotSubmodule p_Rp I'
    let φA : (A ⧸ p) →+* (Rp ⧸ p_Rp) :=
      Ideal.Quotient.lift p ((Ideal.Quotient.mk p_Rp).comp (algebraMap A Rp)) fun x hx => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ hx
    @Module.Flat (A ⧸ p)
      (((RP ⊗[B] (Fin n → B)) ⧸ (p_Rp • (⊤ : Submodule Rp (RP ⊗[B] (Fin n → B))))) ⧸ I'')
      _ _ (Module.compHom _ φA) := by
  intro p_Rp _ I' I'' φA
  let _ : Module (A ⧸ p)
      (((RP ⊗[B] (Fin n → B)) ⧸ (p_Rp • (⊤ : Submodule Rp (RP ⊗[B] (Fin n → B))))) ⧸ I'') :=
    Module.compHom _ φA
  let pB : Ideal B := p.map (algebraMap A B)
  let φ' : (A ⧸ p) →+* (B ⧸ pB) :=
    Ideal.Quotient.lift p ((Ideal.Quotient.mk pB).comp (algebraMap A B)) fun x hx => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem (algebraMap A B) hx
  let _ : Module (B ⧸ pB)
      ((RP ⊗[B] (Fin n → B)) ⧸
        (I' ⊔ (pB.map (algebraMap B RP) • (⊤ : Submodule RP (RP ⊗[B] (Fin n → B)))))) :=
    singleQuotBModule pB I'
  let _ : Module (A ⧸ p)
      ((RP ⊗[B] (Fin n → B)) ⧸
        (I' ⊔ (pB.map (algebraMap B RP) • (⊤ : Submodule RP (RP ⊗[B] (Fin n → B)))))) :=
    Module.compHom _ φ'
  let e1 := doubleQuotEquivSingleQuot (F' := RP ⊗[B] (Fin n → B)) hcomm p I'
  have _ :=
    flat_singleQuot_of_flat_tensorQuot (A := A) (B := B) (RP := RP) (Q := Q) p π hπ hBQ_flat
  exact Module.Flat.of_linearEquiv e1

/-- Helper isolating Sub-step B of Matsumura Thm 24.3: given `p ≤ p'` and `P'` lying over `p'`,
generic freeness of `Q / pB Q` away from `a ∉ p'` implies `(F' / p_Ap' F') / I''` is flat over
`A_{p'} / p_Ap'`. -/
lemma flat_quot_fiber_of_away_free {A B Q : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup Q] [Module B Q] (p : Ideal A) [p.IsPrime] {n : ℕ} (π : (Fin n → B) →ₗ[B] Q)
    (hπ : Function.Surjective π) (a : A)
    (hfree_a' :
      let pB : Ideal B := p.map (algebraMap A B)
      let φ' : (A ⧸ p) →+* (B ⧸ pB) :=
        Ideal.Quotient.lift p ((Ideal.Quotient.mk pB).comp (algebraMap A B)) fun x hx => by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_map_of_mem (algebraMap A B) hx
      let _ : Algebra (A ⧸ p) (B ⧸ pB) := φ'.toAlgebra
      let _ : Module (B ⧸ pB) (Q ⧸ (pB • (⊤ : Submodule B Q))) := quotSMulModule pB
      let _ : Module (A ⧸ p) (Q ⧸ (pB • (⊤ : Submodule B Q))) :=
        Module.compHom (Q ⧸ (pB • (⊤ : Submodule B Q))) φ'
      Module.Free (Localization.Away (Ideal.Quotient.mk p a))
        (Localization.Away (Ideal.Quotient.mk p a) ⊗[A ⧸ p] (Q ⧸ (pB • (⊤ : Submodule B Q)))))
    (P' : PrimeSpectrum B)
    (hp_le_p' : p ≤ P'.asIdeal.comap (algebraMap A B))
    (haP' : algebraMap A B a ∉ P'.asIdeal) :
    let p' : Ideal A := P'.asIdeal.comap (algebraMap A B)
    let _ : Algebra (Localization.AtPrime p') (Localization.AtPrime P'.asIdeal) :=
      (Localization.localRingHom p' P'.asIdeal (algebraMap A B) rfl).toAlgebra
    let p_Ap' : Ideal (Localization.AtPrime p') := p.map (algebraMap A (Localization.AtPrime p'))
    let _ : Module (Localization.AtPrime p' ⧸ p_Ap')
        ((Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B)) ⧸
          (p_Ap' • (⊤ : Submodule (Localization.AtPrime p')
            (Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B))))) :=
      quotSMulModule p_Ap'
    let I' : Submodule (Localization.AtPrime P'.asIdeal)
        (Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B)) :=
      LinearMap.range ((LinearMap.ker π).subtype.baseChange (Localization.AtPrime P'.asIdeal))
    Module.Flat (Localization.AtPrime p' ⧸ p_Ap')
      (((Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B)) ⧸
        (p_Ap' • (⊤ : Submodule (Localization.AtPrime p')
          (Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B))))) ⧸
        fiberQuotSubmodule p_Ap' I') := by
  intro p' _ p_Ap' _ I'
  let pB : Ideal B := p.map (algebraMap A B)
  let φ' : (A ⧸ p) →+* (B ⧸ pB) :=
    Ideal.Quotient.lift p ((Ideal.Quotient.mk pB).comp (algebraMap A B)) fun x hx => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem (algebraMap A B) hx
  let _ : Algebra (A ⧸ p) (B ⧸ pB) := φ'.toAlgebra
  let _ : Module (B ⧸ pB) (Q ⧸ (pB • (⊤ : Submodule B Q))) := quotSMulModule pB
  let _ : Module (A ⧸ p) (Q ⧸ (pB • (⊤ : Submodule B Q))) :=
    Module.compHom (Q ⧸ (pB • (⊤ : Submodule B Q))) φ'
  have _ : IsScalarTower (A ⧸ p) (B ⧸ pB) (Q ⧸ (pB • (⊤ : Submodule B Q))) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have _ : Module.Free (Localization.Away (Ideal.Quotient.mk p a))
      (Localization.Away (Ideal.Quotient.mk p a) ⊗[A ⧸ p] (Q ⧸ (pB • (⊤ : Submodule B Q)))) :=
    hfree_a'
  let φA : (A ⧸ p) →+* (Localization.AtPrime p' ⧸ p_Ap') :=
    Ideal.Quotient.lift p ((Ideal.Quotient.mk p_Ap').comp (algebraMap A _)) fun x hx => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hx
  let _ : Algebra (A ⧸ p) (Localization.AtPrime p' ⧸ p_Ap') := φA.toAlgebra
  let pbar : Ideal (A ⧸ p) := p'.map (Ideal.Quotient.mk p)
  have _ : pbar.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hp_le_p')
  have _ : IsLocalization pbar.primeCompl (Localization.AtPrime p' ⧸ p_Ap') :=
    isLocalization_quot_atPrime p p' hp_le_p'
  apply flat_of_isLocalization_ring (R := A ⧸ p) (S := Localization.AtPrime p' ⧸ p_Ap')
    pbar.primeCompl
  let pB_BP' : Ideal (Localization.AtPrime P'.asIdeal) :=
    pB.map (algebraMap B (Localization.AtPrime P'.asIdeal))
  let φB : (B ⧸ pB) →+* (Localization.AtPrime P'.asIdeal ⧸ pB_BP') :=
    Ideal.Quotient.lift pB ((Ideal.Quotient.mk pB_BP').comp (algebraMap B _)) fun b hb => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hb
  let _ : Algebra (B ⧸ pB) (Localization.AtPrime P'.asIdeal ⧸ pB_BP') := φB.toAlgebra
  let _ : Algebra (A ⧸ p) (Localization.AtPrime P'.asIdeal ⧸ pB_BP') := (φB.comp φ').toAlgebra
  have _ : IsScalarTower (A ⧸ p) (B ⧸ pB) (Localization.AtPrime P'.asIdeal ⧸ pB_BP') :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hle_pB : pB ≤ P'.asIdeal := by rw [Ideal.map_le_iff_le_comap]; exact hp_le_p'
  have _ : Module.Flat (B ⧸ pB) (Localization.AtPrime P'.asIdeal ⧸ pB_BP') :=
    flat_quot_atPrime_of_le pB P'.asIdeal hle_pB
  have ha_unit_B'' : IsUnit (algebraMap (A ⧸ p) (Localization.AtPrime P'.asIdeal ⧸ pB_BP')
      (Ideal.Quotient.mk p a)) := by
    change IsUnit (Ideal.Quotient.mk pB_BP' (algebraMap B _ (algebraMap A B a)))
    exact (IsLocalization.map_units (Localization.AtPrime P'.asIdeal)
      (⟨algebraMap A B a, haP'⟩ : P'.asIdeal.primeCompl)).map _
  have hBQ_flat : Module.Flat (A ⧸ p)
      ((Localization.AtPrime P'.asIdeal ⧸ pB_BP') ⊗[B ⧸ pB]
        (Q ⧸ (pB • (⊤ : Submodule B Q)))) :=
    flat_baseChange_of_away_free (Ideal.Quotient.mk p a) ha_unit_B''
  exact flat_quot_fiber_equiv_gen (Rp := Localization.AtPrime p')
    (RP := Localization.AtPrime P'.asIdeal)
    (fun x => Localization.localRingHom_to_map p' P'.asIdeal (algebraMap A B) rfl x)
    p π hπ hBQ_flat

/-- Helper isolating Sub-step A of Matsumura Thm 24.3: if `f₁ ∉ P'` kills
`(ker π ⊓ pB • ⊤) / (pB • ker π)`, then `I' ⊓ (p_Ap' • F') ≤ p_Ap' • I'`. -/
lemma flatLocus_stepA_inter {A B Q : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup Q] [Module B Q] (p : Ideal A) {n : ℕ} (π : (Fin n → B) →ₗ[B] Q)
    (f₁ : B)
    (hf₁_kill :
      let pB : Ideal B := p.map (algebraMap A B)
      ∀ x ∈ LinearMap.ker π ⊓ (pB • (⊤ : Submodule B (Fin n → B))),
        f₁ • x ∈ pB • LinearMap.ker π)
    (P' : PrimeSpectrum B) (hf₁P' : f₁ ∉ P'.asIdeal) :
    let p' : Ideal A := P'.asIdeal.comap (algebraMap A B)
    let _ : Algebra (Localization.AtPrime p') (Localization.AtPrime P'.asIdeal) :=
      (Localization.localRingHom p' P'.asIdeal (algebraMap A B) rfl).toAlgebra
    let p_Ap' : Ideal (Localization.AtPrime p') := p.map (algebraMap A (Localization.AtPrime p'))
    let I' : Submodule (Localization.AtPrime P'.asIdeal)
        (Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B)) :=
      LinearMap.range ((LinearMap.ker π).subtype.baseChange (Localization.AtPrime P'.asIdeal))
    I'.restrictScalars (Localization.AtPrime p') ⊓
        (p_Ap' • (⊤ : Submodule (Localization.AtPrime p')
          (Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B)))) ≤
      p_Ap' • I'.restrictScalars (Localization.AtPrime p') := by
  intro p' _ p_Ap' I' z ⟨hzI', hzp⟩
  let pB : Ideal B := p.map (algebraMap A B)
  let I : Submodule B (Fin n → B) := LinearMap.ker π
  have hpB_eq : p_Ap'.map (algebraMap (Localization.AtPrime p')
      (Localization.AtPrime P'.asIdeal)) =
      pB.map (algebraMap B (Localization.AtPrime P'.asIdeal)) := by
    rw [Ideal.map_map, Ideal.map_map]; congr 1; ext x
    exact Localization.localRingHom_to_map p' P'.asIdeal (algebraMap A B) rfl x
  rw [← smul_ideal_map_eq_restrictScalars (R := Localization.AtPrime P'.asIdeal), hpB_eq]
  have htop_r : (⊤ : Submodule (Localization.AtPrime p')
      (Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B))) =
      (⊤ : Submodule (Localization.AtPrime P'.asIdeal)
        (Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B))).restrictScalars
          (Localization.AtPrime p') := rfl
  rw [htop_r, ← smul_ideal_map_eq_restrictScalars (R := Localization.AtPrime P'.asIdeal),
    hpB_eq] at hzp
  have htop_eq : (⊤ : Submodule (Localization.AtPrime P'.asIdeal)
      (Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B))) =
      LinearMap.range ((⊤ : Submodule B (Fin n → B)).subtype.baseChange _) := by
    symm
    rw [eq_top_iff]
    rintro t -
    induction t using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add t₁ t₂ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
    | tmul u y => exact ⟨u ⊗ₜ[B] ⟨y, Submodule.mem_top⟩, by simp⟩
  obtain ⟨s₁, hs₁, w₁, hw₁, heq₁⟩ := exists_clear_denom_submodule P'.asIdeal I z hzI'
  have hzp' : z ∈ pB.map (algebraMap B (Localization.AtPrime P'.asIdeal)) •
      LinearMap.range ((⊤ : Submodule B (Fin n → B)).subtype.baseChange _) := by
    rwa [← htop_eq]
  obtain ⟨s₂, hs₂, w₂, hw₂, heq₂⟩ :=
    exists_clear_denom_ideal_smul P'.asIdeal pB (⊤ : Submodule B (Fin n → B)) z hzp'
  have hdiff0 : (1 : Localization.AtPrime P'.asIdeal) ⊗ₜ[B] (s₂ • w₁ - s₁ • w₂) = 0 := by
    rw [TensorProduct.tmul_sub]
    have hL : (1 : Localization.AtPrime P'.asIdeal) ⊗ₜ[B] (s₂ • w₁) =
        algebraMap B (Localization.AtPrime P'.asIdeal) (s₂ * s₁) • z := by
      rw [map_mul, mul_smul, heq₁, algebraMap_smul_one_tmul]
    have hR : (1 : Localization.AtPrime P'.asIdeal) ⊗ₜ[B] (s₁ • w₂) =
        algebraMap B (Localization.AtPrime P'.asIdeal) (s₁ * s₂) • z := by
      rw [map_mul, mul_smul, heq₂, algebraMap_smul_one_tmul]
    rw [hL, hR, mul_comm s₂ s₁, sub_self]
  obtain ⟨s₃, hs₃, hs₃0⟩ := exists_clear_denom_fin P'.asIdeal (s₂ • w₁ - s₁ • w₂) hdiff0
  rw [smul_sub, sub_eq_zero] at hs₃0
  have hmemJ : s₃ • s₂ • w₁ ∈ I ⊓ (pB • (⊤ : Submodule B (Fin n → B))) := by
    refine ⟨I.smul_mem s₃ (I.smul_mem s₂ hw₁), ?_⟩
    rw [hs₃0]
    exact Submodule.smul_mem (pB • (⊤ : Submodule B (Fin n → B))) s₃
      (Submodule.smul_mem (pB • (⊤ : Submodule B (Fin n → B))) s₁ hw₂)
  have hkilled : f₁ • (s₃ • s₂ • w₁) ∈ pB • I := hf₁_kill _ hmemJ
  have hu : IsUnit (algebraMap B (Localization.AtPrime P'.asIdeal) (f₁ * s₃ * s₂ * s₁)) :=
    IsLocalization.map_units _ ⟨f₁ * s₃ * s₂ * s₁,
      P'.asIdeal.primeCompl.mul_mem
        (P'.asIdeal.primeCompl.mul_mem
          (P'.asIdeal.primeCompl.mul_mem hf₁P' hs₃) hs₂) hs₁⟩
  obtain ⟨u, hu_eq⟩ := hu
  have hmul_in : (u : Localization.AtPrime P'.asIdeal) • z ∈
      pB.map (algebraMap B (Localization.AtPrime P'.asIdeal)) • I' := by
    rw [hu_eq, map_mul, map_mul, map_mul, mul_smul, mul_smul, mul_smul, heq₁,
      algebraMap_smul_one_tmul, algebraMap_smul_one_tmul, algebraMap_smul_one_tmul]
    refine Submodule.smul_induction_on hkilled ?_ ?_
    · intro r hr y hy
      rw [← algebraMap_smul_one_tmul]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr)
        ⟨(1 : Localization.AtPrime P'.asIdeal) ⊗ₜ[B] ⟨y, hy⟩, by simp⟩
    · intro y₁ y₂ h₁ h₂
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ h₁ h₂
  have hres := Submodule.smul_mem _ (↑u⁻¹ : Localization.AtPrime P'.asIdeal) hmul_in
  change z ∈ pB.map (algebraMap B (Localization.AtPrime P'.asIdeal)) • I'
  simpa only [← mul_smul, Units.inv_mul, one_smul] using hres

/-- **Matsumura Theorem 24.3**: For a finite-type algebra `B` over a Noetherian ring `A` with
`[Module.Flat A B]` and a finite `B`-module `Q`, `FlatLocus A B Q` is open in `PrimeSpectrum B`. -/
theorem isOpen_flatLocus {A B Q : Type u} [CommRing A] [IsNoetherianRing A]
    [CommRing B] [IsNoetherianRing B] [Algebra A B] [Algebra.FiniteType A B] [Module.Flat A B]
    [AddCommGroup Q] [Module B Q] [Module.Finite B Q] :
    IsOpen (FlatLocus A B Q) := by
  classical
  apply isOpen_of_nagata
  · exact flatLocus_generize
  · intro P hP
    set p : Ideal A := P.asIdeal.comap (algebraMap A B)
    have hp_prime : p.IsPrime := Ideal.IsPrime.comap (algebraMap A B)
    let pB : Ideal B := p.map (algebraMap A B)
    -- Step 1: Finite presentation `0 → I → F → Q → 0` and `f₁ ∉ P` killing `(I ⊓ pB F) / (pB I)`.
    obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' B Q
    let I : Submodule B (Fin n → B) := LinearMap.ker π
    obtain ⟨f₁, hf₁P, hf₁_kill⟩ := flatLocus_exists_kill_inter π hπ P hP
    -- Step 2: Apply `generic_freeness` over `A ⧸ p` to `B ⧸ pB` and `Q ⧸ (pB • ⊤)`.
    have _ : IsDomain (A ⧸ p) := Ideal.Quotient.isDomain p
    let φ' : (A ⧸ p) →+* (B ⧸ pB) :=
      Ideal.Quotient.lift p ((Ideal.Quotient.mk pB).comp (algebraMap A B)) fun a ha => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem (algebraMap A B) ha
    let _ : Algebra (A ⧸ p) (B ⧸ pB) := φ'.toAlgebra
    have _ : Algebra.FiniteType (A ⧸ p) (B ⧸ pB) := by
      obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := A) (A := B)
      refine ⟨⟨T.image (Ideal.Quotient.mk pB), ?_⟩⟩
      rw [eq_top_iff]
      rintro x _
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hb : b ∈ Algebra.adjoin A (T : Set B) := hT.symm ▸ Algebra.mem_top
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hb
      · intro y hy
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
      · intro a
        have : Ideal.Quotient.mk pB (algebraMap A B a) =
            algebraMap (A ⧸ p) (B ⧸ pB) (Ideal.Quotient.mk p a) := rfl
        rw [this]
        exact Subalgebra.algebraMap_mem _ _
      · intro y₁ y₂ _ _ h₁ h₂; rw [map_add]; exact add_mem h₁ h₂
      · intro y₁ y₂ _ _ h₁ h₂; rw [map_mul]; exact mul_mem h₁ h₂
    let _ : Module (B ⧸ pB) (Q ⧸ (pB • (⊤ : Submodule B Q))) := quotSMulModule pB
    have _ : Module.Finite (B ⧸ pB) (Q ⧸ (pB • (⊤ : Submodule B Q))) := by
      have hfinB : Module.Finite B (Q ⧸ (pB • (⊤ : Submodule B Q))) :=
        Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
      obtain ⟨S, hS⟩ := hfinB.fg_top
      refine ⟨⟨S, ?_⟩⟩
      rw [eq_top_iff]
      intro q _
      have hq : q ∈ Submodule.span B (S : Set (Q ⧸ (pB • (⊤ : Submodule B Q)))) :=
        hS.symm ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
      · intro y hy; exact Submodule.subset_span hy
      · exact Submodule.zero_mem _
      · intro y₁ y₂ _ _ h₁ h₂; exact Submodule.add_mem _ h₁ h₂
      · intro b y _ hy
        have hby : b • y = Ideal.Quotient.mk pB b • y :=
          Quotient.inductionOn' y fun _ => rfl
        rw [hby]
        exact Submodule.smul_mem _ _ hy
    obtain ⟨a', ha'0, hfree_a'⟩ :=
      generic_freeness (A := A ⧸ p) (B := B ⧸ pB) (Q := Q ⧸ (pB • (⊤ : Submodule B Q)))
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
    have ha_not_p : a ∉ p := fun ha => ha'0 ((Ideal.Quotient.eq_zero_iff_mem).mpr ha)
    have ha_not_P : algebraMap A B a ∉ P.asIdeal := ha_not_p
    -- Step 3: Set `f = f₁ * algebraMap A B a ∉ P` and verify `P' ∈ FlatLocus`
    -- for `P' ∈ V(P) ∩ D(f)`.
    refine ⟨f₁ * algebraMap A B a, P.asIdeal.primeCompl.mul_mem hf₁P ha_not_P, ?_⟩
    intro P' hPP' hfP'
    have hf₁P' : f₁ ∉ P'.asIdeal := fun h => hfP' (P'.asIdeal.mul_mem_right _ h)
    have haP' : algebraMap A B a ∉ P'.asIdeal := fun h => hfP' (P'.asIdeal.mul_mem_left _ h)
    set p' : Ideal A := P'.asIdeal.comap (algebraMap A B)
    have hp_le_p' : p ≤ p' := fun x hx => hPP' hx
    dsimp only [FlatLocus, Set.mem_ofPred_eq]
    let _ : Algebra (Localization.AtPrime p') (Localization.AtPrime P'.asIdeal) :=
      (Localization.localRingHom p' P'.asIdeal (algebraMap A B) rfl).toAlgebra
    have _ : IsLocalHom (algebraMap (Localization.AtPrime p') (Localization.AtPrime P'.asIdeal)) :=
      inferInstance
    have hBP'_flat_Ap' :
        Module.Flat (Localization.AtPrime p') (Localization.AtPrime P'.asIdeal) := by
      have _ : IsScalarTower A (Localization p'.primeCompl) (Localization.AtPrime P'.asIdeal) :=
        IsScalarTower.of_algebraMap_smul fun x z => by
          rw [Algebra.smul_def, Algebra.smul_def,
            IsScalarTower.algebraMap_apply A B (Localization.AtPrime P'.asIdeal)]
          exact congrArg (· * z)
            (Localization.localRingHom_to_map p' P'.asIdeal (algebraMap A B) rfl x)
      exact (flat_localization_iff p'.primeCompl (M := Localization.AtPrime P'.asIdeal)).mpr
        (Module.Flat.trans A B (Localization.AtPrime P'.asIdeal))
    have hFP'_flat_Ap' : Module.Flat (Localization.AtPrime p')
        (Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B)) := by
      have _ : Module.Free (Localization.AtPrime P'.asIdeal)
          (Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B)) := inferInstance
      exact Module.Flat.trans (Localization.AtPrime p') (Localization.AtPrime P'.asIdeal)
        (Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B))
    let I' : Submodule (Localization.AtPrime P'.asIdeal)
        (Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B)) :=
      LinearMap.range (I.subtype.baseChange (Localization.AtPrime P'.asIdeal))
    have hker' : LinearMap.ker (π.baseChange (Localization.AtPrime P'.asIdeal)) = I' := by
      have hex : Function.Exact I.subtype π := LinearMap.exact_subtype_ker_map π
      have hexP :=
        (lTensor_exact (Localization.AtPrime P'.asIdeal) hex (fun y => hπ y)).linearMap_ker_eq
      exact Submodule.ext fun z => SetLike.ext_iff.mp hexP z
    have hI'_fin : Module.Finite (Localization.AtPrime P'.asIdeal) I' := by
      have _ : Module.Finite (Localization.AtPrime P'.asIdeal)
          (Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B)) := inferInstance
      exact Module.Finite.iff_fg.mpr (IsNoetherian.noetherian I')
    suffices hFlatQuot : Module.Flat (Localization.AtPrime p')
        ((Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B)) ⧸
          I'.restrictScalars (Localization.AtPrime p')) by
      have hsurjP' : Function.Surjective (π.baseChange (Localization.AtPrime P'.asIdeal)) :=
        LinearMap.lTensor_surjective _ hπ
      let eQ := (π.baseChange (Localization.AtPrime P'.asIdeal)).quotKerEquivOfSurjective hsurjP'
      let eQ' : ((Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B)) ⧸
          I'.restrictScalars (Localization.AtPrime p')) ≃ₗ[Localization.AtPrime p']
          (Localization.AtPrime P'.asIdeal ⊗[B] Q) :=
        ((Submodule.quotEquivOfEq _ _ hker'.symm).trans eQ).restrictScalars
          (Localization.AtPrime p')
      exact Module.Flat.of_linearEquiv eQ'.symm
    apply local_criterion_flatness (A := Localization.AtPrime p')
      (R := Localization.AtPrime P'.asIdeal)
      (F := Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B)) I'
    set mAp' := IsLocalRing.maximalIdeal (Localization.AtPrime p')
    set p_Ap' : Ideal (Localization.AtPrime p') := p.map (algebraMap A (Localization.AtPrime p'))
    have hp_le_m : p_Ap' ≤ mAp' := by
      dsimp only [p_Ap', mAp']
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p' (Localization.AtPrime p')]
      exact Ideal.map_mono hp_le_p'
    have hpB_eq : p_Ap'.map (algebraMap (Localization.AtPrime p')
        (Localization.AtPrime P'.asIdeal)) =
        pB.map (algebraMap B (Localization.AtPrime P'.asIdeal)) := by
      rw [Ideal.map_map, Ideal.map_map]; congr 1; ext x
      exact Localization.localRingHom_to_map p' P'.asIdeal (algebraMap A B) rfl x
    -- Sub-step A: `I' ⊓ (p_Ap' • F') ≤ p_Ap' • I'` (using `f₁ ∉ P'` and `hf₁_kill`).
    have hp_inter : I'.restrictScalars (Localization.AtPrime p') ⊓
        (p_Ap' • (⊤ : Submodule (Localization.AtPrime p')
          (Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B)))) ≤
        p_Ap' • I'.restrictScalars (Localization.AtPrime p') :=
      flatLocus_stepA_inter p π f₁ hf₁_kill P' hf₁P'
    -- Sub-step B: Prove `(F' / p_Ap' F') / I''` is flat over `A_{p'} / p_Ap'` via `hfree_a'`.
    let mkF'' := Submodule.mkQ (p_Ap' • (⊤ : Submodule (Localization.AtPrime p')
      (Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B))))
    let _ : Module (Localization.AtPrime p' ⧸ p_Ap')
        ((Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B)) ⧸
          (p_Ap' • (⊤ : Submodule (Localization.AtPrime p')
            (Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B))))) :=
      quotSMulModule p_Ap'
    let I'' := fiberQuotSubmodule p_Ap' I'
    have hF''_flat : Module.Flat (Localization.AtPrime p' ⧸ p_Ap')
        ((Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B)) ⧸
          (p_Ap' • (⊤ : Submodule (Localization.AtPrime p')
            (Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B))))) :=
      Module.Flat.of_linearEquiv
        (quotTensorEquivQuotSMulLinear
          (M := Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B)) p_Ap').symm
    have hQ''_flat : Module.Flat (Localization.AtPrime p' ⧸ p_Ap')
        (((Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B)) ⧸
          (p_Ap' • (⊤ : Submodule (Localization.AtPrime p')
            (Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B))))) ⧸ I'') :=
      flat_quot_fiber_of_away_free p π hπ a hfree_a' P' hp_le_p' haP'
    -- Sub-step C: Combine `hQ''_flat` (via `flat_quotient_iff_inter_smul_le`) and `hp_inter`!
    let mA'' : Ideal (Localization.AtPrime p' ⧸ p_Ap') := mAp'.map (Ideal.Quotient.mk p_Ap')
    have hinter'' := (flat_quotient_iff_inter_smul_le (A := Localization.AtPrime p' ⧸ p_Ap')
      I'').mp hQ''_flat mA''
    intro x ⟨hxI', hxm⟩
    have hx_bar_I : mkF'' x ∈ I'' := ⟨x, hxI', rfl⟩
    have hx_bar_m : mkF'' x ∈ mA'' • (⊤ : Submodule (Localization.AtPrime p' ⧸ p_Ap') _) := by
      refine Submodule.smul_induction_on hxm ?_ ?_
      · intro r hr y _
        have hmk : mkF'' (r • y) = Ideal.Quotient.mk p_Ap' r • mkF'' y := rfl
        rw [hmk]
        exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem (Ideal.Quotient.mk p_Ap') hr)
          Submodule.mem_top
      · intro y₁ y₂ h₁ h₂
        rw [map_add]
        exact Submodule.add_mem _ h₁ h₂
    have hx_bar_smul : mkF'' x ∈ mA'' • I'' := hinter'' ⟨hx_bar_I, hx_bar_m⟩
    have hlift : ∀ v ∈ mA'' • I'', ∃ y ∈ mAp' • I'.restrictScalars (Localization.AtPrime p'),
        mkF'' y = v := by
      intro v hv
      refine Submodule.smul_induction_on hv ?_ ?_
      · intro r' hr' w hw
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hr'
        obtain ⟨r, hr, rfl⟩ := hr'
        obtain ⟨z, hz, rfl⟩ := hw
        exact ⟨r • z, Submodule.smul_mem_smul hr hz, rfl⟩
      · rintro v₁ v₂ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
        exact ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, map_add mkF'' y₁ y₂⟩
    obtain ⟨y, hy_mI', hy_eq⟩ := hlift (mkF'' x) hx_bar_smul
    have hxy_I' : x - y ∈ I'.restrictScalars (Localization.AtPrime p') :=
      (I'.restrictScalars (Localization.AtPrime p')).sub_mem hxI' (Submodule.smul_le_right hy_mI')
    have hxy_p : x - y ∈ p_Ap' • (⊤ : Submodule (Localization.AtPrime p')
        (Localization.AtPrime P'.asIdeal ⊗[B] (Fin n → B))) := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change mkF'' (x - y) = 0
      rw [map_sub, hy_eq, sub_self]
    have hxy_pI' : x - y ∈ p_Ap' • I'.restrictScalars (Localization.AtPrime p') :=
      hp_inter ⟨hxy_I', hxy_p⟩
    have hxy_mI' : x - y ∈ mAp' • I'.restrictScalars (Localization.AtPrime p') :=
      Submodule.smul_induction_on hxy_pI'
        (fun r hr z hz => Submodule.smul_mem_smul (hp_le_m hr) hz)
        (fun _ _ => Submodule.add_mem _)
    have := Submodule.add_mem _ hy_mI' hxy_mI'
    rwa [add_sub_cancel] at this

/-! ### Part 6: Affine Fiber Localization
(`dualBaseChangeAt` ↔ local `dualBaseChange` at all primes over `p`) -/

/-- An `S`-linear map `Φ : X →ₗ[S] Y` is surjective (resp. bijective) iff its base change to
`Localization.AtPrime q.asIdeal` is surjective (resp. bijective) for every `q : PrimeSpectrum S`. -/
lemma linearMap_surjective_bijective_iff_atPrime {S X Y : Type*} [CommRing S]
    [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y] (Φ : X →ₗ[S] Y) :
    (Function.Surjective Φ ↔
      ∀ q : PrimeSpectrum S, Function.Surjective (Φ.baseChange (Localization.AtPrime q.asIdeal))) ∧
    (Function.Bijective Φ ↔
      ∀ q : PrimeSpectrum S,
        Function.Bijective (Φ.baseChange (Localization.AtPrime q.asIdeal))) := by
  have hsurj : Function.Surjective Φ ↔
      ∀ q : PrimeSpectrum S,
        Function.Surjective (Φ.baseChange (Localization.AtPrime q.asIdeal)) := by
    constructor
    · intro h q
      exact LinearMap.lTensor_surjective (Localization.AtPrime q.asIdeal) h
    · intro h y
      let J : Ideal S :=
        { carrier := { s : S | ∃ x : X, Φ x = s • y }
          add_mem' := by
            rintro s₁ s₂ ⟨x₁, h₁⟩ ⟨x₂, h₂⟩
            exact ⟨x₁ + x₂, by rw [map_add, h₁, h₂, add_smul]⟩
          zero_mem' := ⟨0, by simp⟩
          smul_mem' := by
            rintro c s ⟨x, hx⟩
            exact ⟨c • x, by rw [map_smul, hx, smul_eq_mul, mul_smul]⟩ }
      have hJ : J = ⊤ := by
        by_contra hne
        obtain ⟨m, hm_max, hJm⟩ := Ideal.exists_le_maximal J hne
        let q : PrimeSpectrum S := ⟨m, hm_max.isPrime⟩
        have hz_cl : ∀ z : Localization.AtPrime m ⊗[S] X,
            ∃ s : S, s ∉ m ∧ ∃ x : X,
              algebraMap S (Localization.AtPrime m) s • z =
                (1 : Localization.AtPrime m) ⊗ₜ[S] x := by
          intro z
          induction z using TensorProduct.induction_on with
          | zero => exact ⟨1, m.primeCompl.one_mem, 0, by simp⟩
          | add z₁ z₂ h₁ h₂ =>
            obtain ⟨s₁, hs₁, x₁, hx₁⟩ := h₁
            obtain ⟨s₂, hs₂, x₂, hx₂⟩ := h₂
            refine ⟨s₁ * s₂, m.primeCompl.mul_mem hs₁ hs₂, s₂ • x₁ + s₁ • x₂, ?_⟩
            rw [map_mul, smul_add]
            have hL : (algebraMap S (Localization.AtPrime m) s₁ * algebraMap S _ s₂) • z₁ =
                (1 : Localization.AtPrime m) ⊗ₜ[S] (s₂ • x₁) := by
              rw [mul_comm, mul_smul, hx₁, algebraMap_smul_one_tmul]
            have hR : (algebraMap S (Localization.AtPrime m) s₁ * algebraMap S _ s₂) • z₂ =
                (1 : Localization.AtPrime m) ⊗ₜ[S] (s₁ • x₂) := by
              rw [mul_smul, hx₂, algebraMap_smul_one_tmul]
            rw [hL, hR, TensorProduct.tmul_add]
          | tmul u x =>
            induction u using Localization.induction_on with
            | H pair =>
              rcases pair with ⟨c, s⟩
              refine ⟨s.1, s.2, c • x, ?_⟩
              change (algebraMap S _ s.1 * Localization.mk c s) ⊗ₜ[S] x =
                (1 : Localization.AtPrime m) ⊗ₜ[S] (c • x)
              rw [mul_comm, Localization.mk_eq_mk', IsLocalization.mk'_spec,
                ← algebraMap_smul_one_tmul]
              change algebraMap S _ c ⊗ₜ[S] x = (algebraMap S _ c * 1) ⊗ₜ[S] x
              rw [mul_one]
        obtain ⟨z, hz⟩ := h q ((1 : Localization.AtPrime m) ⊗ₜ[S] y)
        obtain ⟨s, hs, x, hx⟩ := hz_cl z
        have hzero : (1 : Localization.AtPrime m) ⊗ₜ[S] (Φ x - s • y) = 0 := by
          rw [TensorProduct.tmul_sub]
          have h1 : (1 : Localization.AtPrime m) ⊗ₜ[S] (Φ x) =
              Φ.baseChange (Localization.AtPrime m) ((1 : _) ⊗ₜ[S] x) := by simp
          rw [h1, ← hx, map_smul, hz, algebraMap_smul_one_tmul, sub_self]
        have hlocY : IsLocalizedModule m.primeCompl
            (TensorProduct.mk S (Localization.AtPrime m) Y 1) := inferInstance
        obtain ⟨⟨t, ht⟩, ht0⟩ := (IsLocalizedModule.eq_zero_iff m.primeCompl
          (TensorProduct.mk S (Localization.AtPrime m) Y 1)).mp hzero
        have ht0' : t • (Φ x - s • y) = 0 := ht0
        rw [smul_sub, sub_eq_zero] at ht0'
        have hmem : t * s ∈ J := ⟨t • x, by rw [map_smul, ht0', mul_smul]⟩
        exact m.primeCompl.mul_mem ht hs (hJm hmem)
      have h1 : (1 : S) ∈ J := hJ.symm ▸ Submodule.mem_top
      obtain ⟨x, hx⟩ := h1
      exact ⟨x, by simpa using hx⟩
  have hinj : Function.Injective Φ ↔
      ∀ q : PrimeSpectrum S,
        Function.Injective (Φ.baseChange (Localization.AtPrime q.asIdeal)) := by
    constructor
    · intro h q
      exact Module.Flat.lTensor_preserves_injective_linearMap Φ h
    · intro h x₁ x₂ hΦ
      have hdiff : Φ (x₁ - x₂) = 0 := by rw [map_sub, hΦ, sub_self]
      suffices x₁ - x₂ = 0 from sub_eq_zero.mp this
      set x := x₁ - x₂
      let J : Ideal S :=
        { carrier := { s : S | s • x = 0 }
          add_mem' := fun {s₁ s₂} h₁ h₂ => by
            change (s₁ + s₂) • x = 0
            rw [add_smul, h₁, h₂, add_zero]
          zero_mem' := zero_smul S x
          smul_mem' := fun c {s} hs => by
            change (c * s) • x = 0
            rw [mul_smul, hs, smul_zero] }
      have hJ : J = ⊤ := by
        by_contra hne
        obtain ⟨m, hm_max, hJm⟩ := Ideal.exists_le_maximal J hne
        have h0 : (1 : Localization.AtPrime m) ⊗ₜ[S] x = 0 := by
          apply h ⟨m, hm_max.isPrime⟩
          rw [map_zero, LinearMap.baseChange_tmul, hdiff, TensorProduct.tmul_zero]
        have hlocX : IsLocalizedModule m.primeCompl
            (TensorProduct.mk S (Localization.AtPrime m) X 1) := inferInstance
        obtain ⟨⟨t, ht⟩, ht0⟩ := (IsLocalizedModule.eq_zero_iff m.primeCompl
          (TensorProduct.mk S (Localization.AtPrime m) X 1)).mp h0
        exact ht (hJm ht0)
      have h1 : (1 : S) ∈ J := hJ.symm ▸ Submodule.mem_top
      simpa [J] using h1
  refine ⟨hsurj, ?_⟩
  simp only [Function.Bijective, hinj, hsurj, forall_and]

/-- Key fiber localization lemma: for `p : PrimeSpectrum A`, any `[Field K] [Algebra A K]`
equipped with a ring isomorphism `eK : ResidueField (A_p) ≃+* K` compatible with `algebraMap A`,
and a prime `P` of `B` with `P.comap (algebraMap A B) = p`:
the canonical hom `θ : B ⊗[A] K →+* S_P := B_P ⧸ m_p B_P` exhibits `S_P` as the localization of
`B ⊗[A] K` at any `q` lying over `P`, and such a `q` exists. -/
lemma fiber_ring_localization {A B K : Type*} [CommRing A] [CommRing B] [Field K]
    [Algebra A B] [Algebra A K] (p : PrimeSpectrum A) (P : PrimeSpectrum B)
    (hcomap : p.asIdeal = P.asIdeal.comap (algebraMap A B))
    (eK : IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal) ≃+* K)
    (heK : ∀ a : A,
      algebraMap A K a =
        eK (IsLocalRing.residue _ (algebraMap A (Localization.AtPrime p.asIdeal) a))) :
    let loc := Localization.localRingHom p.asIdeal P.asIdeal (algebraMap A B) hcomap
    let m_p := IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)
    ∃ (θ : (B ⊗[A] K) →+* (Localization.AtPrime P.asIdeal ⧸ m_p.map loc)),
      (∀ b : B, θ (algebraMap B (B ⊗[A] K) b) =
        Ideal.Quotient.mk (m_p.map loc) (algebraMap B _ b)) ∧
      (∀ q : PrimeSpectrum (B ⊗[A] K), q.asIdeal.comap (algebraMap B (B ⊗[A] K)) = P.asIdeal →
        @IsLocalization (B ⊗[A] K) _ q.asIdeal.primeCompl
          (Localization.AtPrime P.asIdeal ⧸ m_p.map loc) _ θ.toAlgebra) ∧
      (∃ q : PrimeSpectrum (B ⊗[A] K), q.asIdeal.comap (algebraMap B (B ⊗[A] K)) = P.asIdeal) := by
  intro loc m_p
  let φK0 : IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal) →+*
      (Localization.AtPrime P.asIdeal ⧸ m_p.map loc) :=
    Ideal.Quotient.lift m_p ((Ideal.Quotient.mk (m_p.map loc)).comp loc) fun x hx => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem loc hx
  let φK : K →+* (Localization.AtPrime P.asIdeal ⧸ m_p.map loc) := φK0.comp eK.symm.toRingHom
  let φB_alg : B →ₐ[A] (Localization.AtPrime P.asIdeal ⧸ m_p.map loc) :=
    { toRingHom := (Ideal.Quotient.mk (m_p.map loc)).comp (algebraMap B _)
      commutes' := fun a => by
        change Ideal.Quotient.mk (m_p.map loc) (algebraMap B _ (algebraMap A B a)) =
          Ideal.Quotient.mk (m_p.map loc) (algebraMap A (Localization.AtPrime P.asIdeal) a)
        rw [IsScalarTower.algebraMap_apply A B (Localization.AtPrime P.asIdeal)] }
  let φK_alg : K →ₐ[A] (Localization.AtPrime P.asIdeal ⧸ m_p.map loc) :=
    { toRingHom := φK
      commutes' := fun a => by
        change φK0 (eK.symm (algebraMap A K a)) =
          Ideal.Quotient.mk (m_p.map loc) (algebraMap A (Localization.AtPrime P.asIdeal) a)
        rw [heK a, eK.symm_apply_apply]
        change Ideal.Quotient.mk (m_p.map loc) (loc (algebraMap A _ a)) =
          Ideal.Quotient.mk (m_p.map loc) (algebraMap A (Localization.AtPrime P.asIdeal) a)
        rw [Localization.localRingHom_to_map,
          IsScalarTower.algebraMap_apply A B (Localization.AtPrime P.asIdeal)] }
  let θ : (B ⊗[A] K) →+* (Localization.AtPrime P.asIdeal ⧸ m_p.map loc) :=
    (Algebra.TensorProduct.lift φB_alg φK_alg (fun _ _ => Commute.all _ _)).toRingHom
  have hθB : ∀ b : B, θ (algebraMap B (B ⊗[A] K) b) =
      Ideal.Quotient.mk (m_p.map loc) (algebraMap B _ b) := by
    intro b
    change θ (b ⊗ₜ[A] (1 : K)) = _
    simp [θ, φB_alg]
  have hS_clear : ∀ z : B ⊗[A] K, ∃ t : A, t ∉ p.asIdeal ∧ ∃ b : B,
      ((1 : B) ⊗ₜ[A] (algebraMap A K t)) * z = algebraMap B (B ⊗[A] K) b := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨1, p.asIdeal.primeCompl.one_mem, 0, by simp⟩
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨t₁, ht₁, b₁, hb₁⟩ := h₁
      obtain ⟨t₂, ht₂, b₂, hb₂⟩ := h₂
      refine ⟨t₁ * t₂, p.asIdeal.primeCompl.mul_mem ht₁ ht₂,
        algebraMap A B t₂ * b₁ + algebraMap A B t₁ * b₂, ?_⟩
      rw [map_mul, mul_add]
      have hL : ((1 : B) ⊗ₜ[A] (algebraMap A K t₁ * algebraMap A K t₂)) * z₁ =
          algebraMap B (B ⊗[A] K) (algebraMap A B t₂ * b₁) := by
        have h1 : ((1 : B) ⊗ₜ[A] (algebraMap A K t₁ * algebraMap A K t₂)) =
            ((1 : B) ⊗ₜ[A] algebraMap A K t₂) * ((1 : B) ⊗ₜ[A] algebraMap A K t₁) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
        rw [h1, mul_assoc, hb₁]
        change ((1 : B) ⊗ₜ[A] algebraMap A K t₂) * (b₁ ⊗ₜ[A] (1 : K)) =
          (algebraMap A B t₂ * b₁) ⊗ₜ[A] (1 : K)
        simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        rw [← mul_one (algebraMap A K t₂), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
          Algebra.smul_def]
      have hR : ((1 : B) ⊗ₜ[A] (algebraMap A K t₁ * algebraMap A K t₂)) * z₂ =
          algebraMap B (B ⊗[A] K) (algebraMap A B t₁ * b₂) := by
        have h1 : ((1 : B) ⊗ₜ[A] (algebraMap A K t₁ * algebraMap A K t₂)) =
            ((1 : B) ⊗ₜ[A] algebraMap A K t₁) * ((1 : B) ⊗ₜ[A] algebraMap A K t₂) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [h1, mul_assoc, hb₂]
        change ((1 : B) ⊗ₜ[A] algebraMap A K t₁) * (b₂ ⊗ₜ[A] (1 : K)) =
          (algebraMap A B t₁ * b₂) ⊗ₜ[A] (1 : K)
        simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        rw [← mul_one (algebraMap A K t₁), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
          Algebra.smul_def]
      rw [hL, hR, map_add]
    | tmul b k =>
      obtain ⟨x, hx_eq⟩ := Ideal.Quotient.mk_surjective (eK.symm k)
      have hk_eq : k = eK (IsLocalRing.residue _ x) := by
        rw [← eK.apply_symm_apply k]; exact congrArg eK hx_eq.symm
      obtain ⟨⟨a, ⟨t, ht⟩⟩, hx⟩ := IsLocalization.surj p.asIdeal.primeCompl x
      dsimp only at hx
      refine ⟨t, ht, algebraMap A B a * b, ?_⟩
      rw [heK t, hk_eq]
      change ((1 : B) ⊗ₜ[A] eK (IsLocalRing.residue _ (algebraMap A _ t))) *
          (b ⊗ₜ[A] eK (IsLocalRing.residue _ x)) = (algebraMap A B a * b) ⊗ₜ[A] (1 : K)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← map_mul, ← map_mul, mul_comm, hx,
        ← heK a, ← mul_one (algebraMap A K a), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
        Algebra.smul_def]
  have ht_unit_S : ∀ t : A, t ∉ p.asIdeal → IsUnit ((1 : B) ⊗ₜ[A] (algebraMap A K t)) := by
    intro t ht
    have hne : algebraMap A K t ≠ 0 := by
      rw [heK t]
      intro h0
      have hm0 : IsLocalRing.residue _ (algebraMap A (Localization.AtPrime p.asIdeal) t) = 0 :=
        eK.injective (h0.trans (map_zero eK).symm)
      have hm : algebraMap A (Localization.AtPrime p.asIdeal) t ∈ m_p :=
        (Ideal.Quotient.eq_zero_iff_mem).mp hm0
      exact ht ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ p.asIdeal t).mp hm)
    obtain ⟨u, hu⟩ := isUnit_iff_ne_zero.mpr hne
    refine ⟨⟨(1 : B) ⊗ₜ[A] (u : K), (1 : B) ⊗ₜ[A] (↑u⁻¹ : K), ?_, ?_⟩, ?_⟩
    · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Units.mul_inv]; rfl
    · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Units.inv_mul]; rfl
    · dsimp only; rw [hu]
  have hle_max : m_p.map loc ≤ IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx
    intro hu
    exact hx (isUnit_of_map_unit loc x hu)
  have hne_top : m_p.map loc ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top hle_max
  have _ : Nontrivial (Localization.AtPrime P.asIdeal ⧸ m_p.map loc) :=
    Ideal.Quotient.nontrivial_iff.mpr hne_top
  refine ⟨θ, hθB, ?_, ?_⟩
  · intro q hq
    let _ : Algebra (B ⊗[A] K) (Localization.AtPrime P.asIdeal ⧸ m_p.map loc) := θ.toAlgebra
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨z, hz⟩
      obtain ⟨t, ht, b, hb⟩ := hS_clear z
      have htu : IsUnit ((1 : B) ⊗ₜ[A] (algebraMap A K t)) := ht_unit_S t ht
      have hb_not_P : b ∉ P.asIdeal := by
        intro hbP
        rw [← hq] at hbP
        have hmul_in : ((1 : B) ⊗ₜ[A] (algebraMap A K t)) * z ∈ q.asIdeal := hb.symm ▸ hbP
        have htu_not : (1 : B) ⊗ₜ[A] (algebraMap A K t) ∉ q.asIdeal := fun h =>
          q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top
            (q.asIdeal.eq_top_of_isUnit_mem h htu ▸ Submodule.mem_top)
        exact hz ((q.isPrime.mem_or_mem hmul_in).resolve_left htu_not)
      have hb_unit : IsUnit (θ (algebraMap B (B ⊗[A] K) b)) := by
        rw [hθB]
        exact (IsLocalization.map_units (Localization.AtPrime P.asIdeal)
          (⟨b, hb_not_P⟩ : P.asIdeal.primeCompl)).map _
      rw [← hb, map_mul] at hb_unit
      exact (IsUnit.mul_iff.mp hb_unit).2
    · intro w
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
      obtain ⟨⟨b, ⟨u, hu⟩⟩, hy⟩ := IsLocalization.surj P.asIdeal.primeCompl y
      have hu_not_q : algebraMap B (B ⊗[A] K) u ∈ q.asIdeal.primeCompl := by
        intro hmem; exact hu (hq ▸ hmem)
      refine ⟨⟨algebraMap B (B ⊗[A] K) b, ⟨algebraMap B (B ⊗[A] K) u, hu_not_q⟩⟩, ?_⟩
      change Ideal.Quotient.mk (m_p.map loc) y * θ (algebraMap B (B ⊗[A] K) u) =
        θ (algebraMap B (B ⊗[A] K) b)
      rw [hθB, hθB, ← map_mul, hy]
    · intro z₁ z₂ heq
      have h0 : θ (z₁ - z₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr heq
      obtain ⟨t, ht, b, hb⟩ := hS_clear (z₁ - z₂)
      have hθb0 : θ (algebraMap B (B ⊗[A] K) b) = 0 := by rw [← hb, map_mul, h0, mul_zero]
      rw [hθB, Ideal.Quotient.eq_zero_iff_mem] at hθb0
      have hm_eq : m_p.map loc = (p.asIdeal.map (algebraMap A B)).map (algebraMap B _) := by
        have hmp : m_p = p.asIdeal.map (algebraMap A (Localization.AtPrime p.asIdeal)) :=
          (IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal _).symm
        rw [hmp, Ideal.map_map, Ideal.map_map]
        congr 1; ext a
        exact Localization.localRingHom_to_map p.asIdeal P.asIdeal (algebraMap A B) hcomap a
      rw [hm_eq] at hθb0
      have hmem := (IsLocalization.mem_map_algebraMap_iff P.asIdeal.primeCompl
        (Localization.AtPrime P.asIdeal)).mp hθb0
      obtain ⟨⟨⟨y, hy⟩, ⟨u, hu⟩⟩, hyu⟩ := hmem
      dsimp only at hyu
      have hdiff0 : algebraMap B (Localization.AtPrime P.asIdeal) (u * b - y) = 0 := by
        rw [map_sub, map_mul, mul_comm, hyu, sub_self]
      obtain ⟨⟨v, hv⟩, hv0⟩ := (IsLocalization.map_eq_zero_iff P.asIdeal.primeCompl _ _).mp hdiff0
      have hvu_not_P : v * u ∉ P.asIdeal := P.asIdeal.primeCompl.mul_mem hv hu
      have hvu_b : (v * u) * b ∈ p.asIdeal.map (algebraMap A B) := by
        rw [mul_sub] at hv0
        have : v * u * b = v * y := by rw [mul_assoc]; exact sub_eq_zero.mp hv0
        rw [this]
        exact Ideal.mul_mem_left _ v hy
      have hvu_not_q : algebraMap B (B ⊗[A] K) (v * u) ∈ q.asIdeal.primeCompl := by
        intro hmem'; exact hvu_not_P (hq ▸ hmem')
      refine ⟨⟨algebraMap B (B ⊗[A] K) (v * u), hvu_not_q⟩, ?_⟩
      obtain ⟨uT, huT⟩ := ht_unit_S t ht
      suffices algebraMap B (B ⊗[A] K) (v * u) * (z₁ - z₂) = 0 by
        rw [mul_sub] at this; exact sub_eq_zero.mp this
      have hmul0 : (uT : B ⊗[A] K) * (algebraMap B (B ⊗[A] K) (v * u) * (z₁ - z₂)) = 0 := by
        rw [mul_left_comm, huT, hb, ← map_mul]
        refine Submodule.span_induction
          (p := fun r _ => algebraMap B (B ⊗[A] K) r = 0) ?_ ?_ ?_ ?_ hvu_b
        · rintro _ ⟨a, ha, rfl⟩
          change (algebraMap A B a) ⊗ₜ[A] (1 : K) = 0
          rw [← mul_one (algebraMap A B a), ← Algebra.smul_def, TensorProduct.smul_tmul,
            Algebra.smul_def, mul_one, heK a]
          have ha0 : IsLocalRing.residue _ (algebraMap A (Localization.AtPrime p.asIdeal) a) = 0 :=
            (Ideal.Quotient.eq_zero_iff_mem).mpr
              ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ p.asIdeal a).mpr ha)
          rw [ha0, map_zero, TensorProduct.tmul_zero]
        · exact map_zero _
        · intro r₁ r₂ _ _ h₁ h₂; rw [map_add, h₁, h₂, add_zero]
        · intro r₁ r₂ _ h₂; rw [smul_eq_mul, map_mul, h₂, mul_zero]
      have := congrArg (fun x => (↑uT⁻¹ : B ⊗[A] K) * x) hmul0
      simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using this
  · let mP := (IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal)).map
      (Ideal.Quotient.mk (m_p.map loc))
    have hmP_prime : mP.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact hle_max)
    refine ⟨⟨mP.comap θ, Ideal.IsPrime.comap θ⟩, ?_⟩
    ext b
    simp only [Ideal.mem_comap, hθB, mP]
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · rintro ⟨y, hy, hyb⟩
      have hdiff : y - algebraMap B _ b ∈ m_p.map loc := (Ideal.Quotient.eq).mp hyb
      have hmem : algebraMap B _ b ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal) := by
        have := (IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal)).sub_mem
          hy (hle_max hdiff)
        rwa [sub_sub_cancel] at this
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P.asIdeal b).mp hmem
    · intro hb
      exact ⟨algebraMap B _ b,
        (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P.asIdeal b).mpr hb, rfl⟩

/-- Abstract tower equivalence (right leg bijective): `baseChange T (dualBaseChange R S M)` is
surjective/bijective iff `dualBaseChange R T M` is. -/
lemma dualBaseChange_tower_iff_right {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [AddCommGroup M] [Module R M]
    (hST : Function.Bijective (dualBaseChange S T (S ⊗[R] M))) :
    (Function.Surjective ((dualBaseChange R S M).baseChange T) ↔
      Function.Surjective (dualBaseChange R T M)) ∧
    (Function.Bijective ((dualBaseChange R S M).baseChange T) ↔
      Function.Bijective (dualBaseChange R T M)) := by
  have htower := dualBaseChange_comp_tower (R := R) (S := S) (T := T) (M := M)
  let eL := TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T (M →ₗ[R] R)
  let eM := TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T M
  let eR : (T ⊗[R] M →ₗ[T] T) ≃ₗ[T] (T ⊗[S] (S ⊗[R] M) →ₗ[T] T) :=
    LinearEquiv.arrowCongr eM.symm (LinearEquiv.refl T T)
  have hfun : (eR : _ → _) ∘ (dualBaseChange R T M) ∘ (eL : _ → _) =
      (dualBaseChange S T (S ⊗[R] M)) ∘ ((dualBaseChange R S M).baseChange T) := by
    funext x; exact LinearMap.congr_fun htower x
  constructor
  · constructor
    · intro h
      have hcomp : Function.Surjective ((eR : _ → _) ∘ (dualBaseChange R T M) ∘ (eL : _ → _)) := by
        rw [hfun]; exact hST.2.comp h
      intro y
      obtain ⟨x, hx⟩ := hcomp (eR y)
      exact ⟨eL x, eR.injective hx⟩
    · intro h
      have hcomp : Function.Surjective
          ((dualBaseChange S T (S ⊗[R] M)) ∘ ((dualBaseChange R S M).baseChange T)) := by
        rw [← hfun]; exact eR.surjective.comp (h.comp eL.surjective)
      intro y
      obtain ⟨x, hx⟩ := hcomp (dualBaseChange S T (S ⊗[R] M) y)
      exact ⟨x, hST.1 hx⟩
  · constructor
    · intro h
      have hcomp : Function.Bijective ((eR : _ → _) ∘ (dualBaseChange R T M) ∘ (eL : _ → _)) := by
        rw [hfun]; exact hST.comp h
      refine ⟨fun x₁ x₂ h12 => ?_, fun y => ?_⟩
      · have := hcomp.1 (show (eR : _ → _) (dualBaseChange R T M (eL (eL.symm x₁))) =
            (eR : _ → _) (dualBaseChange R T M (eL (eL.symm x₂))) by simp [h12])
        exact eL.symm.injective this
      · obtain ⟨x, hx⟩ := hcomp.2 (eR y)
        exact ⟨eL x, eR.injective hx⟩
    · intro h
      have hcomp : Function.Bijective
          ((dualBaseChange S T (S ⊗[R] M)) ∘ ((dualBaseChange R S M).baseChange T)) := by
        rw [← hfun]; exact eR.bijective.comp (h.comp eL.bijective)
      refine ⟨fun x₁ x₂ h12 => hcomp.1 (congrArg (dualBaseChange S T (S ⊗[R] M)) h12), fun y => ?_⟩
      obtain ⟨x, hx⟩ := hcomp.2 (dualBaseChange S T (S ⊗[R] M) y)
      exact ⟨x, hST.1 hx⟩

/-- Abstract tower equivalence (left leg bijective): `dualBaseChange R T M` is
surjective/bijective iff `dualBaseChange S T (S ⊗[R] M)` is. -/
lemma dualBaseChange_tower_iff_left {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [AddCommGroup M] [Module R M]
    (hRS : Function.Bijective (dualBaseChange R S M)) :
    (Function.Surjective (dualBaseChange R T M) ↔
      Function.Surjective (dualBaseChange S T (S ⊗[R] M))) ∧
    (Function.Bijective (dualBaseChange R T M) ↔
      Function.Bijective (dualBaseChange S T (S ⊗[R] M))) := by
  have htower := dualBaseChange_comp_tower (R := R) (S := S) (T := T) (M := M)
  let eL := TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T (M →ₗ[R] R)
  let eM := TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T M
  let eR : (T ⊗[R] M →ₗ[T] T) ≃ₗ[T] (T ⊗[S] (S ⊗[R] M) →ₗ[T] T) :=
    LinearEquiv.arrowCongr eM.symm (LinearEquiv.refl T T)
  have hbase_bij : Function.Bijective ((dualBaseChange R S M).baseChange T) :=
    ((LinearEquiv.ofBijective (dualBaseChange R S M) hRS).lTensor T).bijective
  have hfun : (eR : _ → _) ∘ (dualBaseChange R T M) ∘ (eL : _ → _) =
      (dualBaseChange S T (S ⊗[R] M)) ∘ ((dualBaseChange R S M).baseChange T) := by
    funext x; exact LinearMap.congr_fun htower x
  constructor
  · constructor
    · intro h y
      have hcomp : Function.Surjective
          ((dualBaseChange S T (S ⊗[R] M)) ∘ ((dualBaseChange R S M).baseChange T)) := by
        rw [← hfun]; exact eR.surjective.comp (h.comp eL.surjective)
      obtain ⟨x, hx⟩ := hcomp y
      exact ⟨(dualBaseChange R S M).baseChange T x, hx⟩
    · intro h y
      have hcomp : Function.Surjective ((eR : _ → _) ∘ (dualBaseChange R T M) ∘ (eL : _ → _)) := by
        rw [hfun]; exact h.comp hbase_bij.2
      obtain ⟨x, hx⟩ := hcomp (eR y)
      exact ⟨eL x, eR.injective hx⟩
  · constructor
    · intro h
      have hcomp : Function.Bijective
          ((dualBaseChange S T (S ⊗[R] M)) ∘ ((dualBaseChange R S M).baseChange T)) := by
        rw [← hfun]; exact eR.bijective.comp (h.comp eL.bijective)
      let eB := LinearEquiv.ofBijective _ hbase_bij
      refine ⟨fun x₁ x₂ h12 => ?_, fun y => ?_⟩
      · have := hcomp.1 (show dualBaseChange S T (S ⊗[R] M) (eB (eB.symm x₁)) =
            dualBaseChange S T (S ⊗[R] M) (eB (eB.symm x₂)) by simp [h12])
        exact eB.symm.injective this
      · obtain ⟨x, hx⟩ := hcomp.2 y
        exact ⟨eB x, hx⟩
    · intro h
      have hcomp : Function.Bijective ((eR : _ → _) ∘ (dualBaseChange R T M) ∘ (eL : _ → _)) := by
        rw [hfun]; exact h.comp hbase_bij
      refine ⟨fun x₁ x₂ h12 => ?_, fun y => ?_⟩
      · have := hcomp.1 (show (eR : _ → _) (dualBaseChange R T M (eL (eL.symm x₁))) =
            (eR : _ → _) (dualBaseChange R T M (eL (eL.symm x₂))) by simp [h12])
        exact eL.symm.injective this
      · obtain ⟨x, hx⟩ := hcomp.2 (eR y)
        exact ⟨eL x, eR.injective hx⟩

/-- **Affine Fiber Criterion**: For Noetherian `A`, finite-type flat `A`-algebra `B`, finite
`B`-module `M`, `p : PrimeSpectrum A`, and any field `K` isomorphic to `ResidueField (A_p)` as
an `A`-algebra: `dualBaseChangeAt A B K M` is surjective (resp. bijective) iff for every prime
`P` of `B` lying over `p`, the local `dualBaseChange B_P (B_P / m_p B_P) (B_P ⊗[B] M)` is
surjective (resp. bijective). -/
lemma dualBaseChangeAt_affine_iff_primes {A B K M : Type*} [CommRing A] [IsNoetherianRing A]
    [CommRing B] [IsNoetherianRing B] [Field K] [Algebra A B] [Algebra.FiniteType A B]
    [Module.Flat A B] [Algebra A K] [AddCommGroup M] [Module B M] [Module.Finite B M]
    (p : PrimeSpectrum A)
    (eK : IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal) ≃+* K)
    (heK : ∀ a : A,
      algebraMap A K a =
        eK (IsLocalRing.residue _ (algebraMap A (Localization.AtPrime p.asIdeal) a))) :
    (Function.Surjective (dualBaseChangeAt A B K M) ↔
      ∀ (P : PrimeSpectrum B) (hcomap : p.asIdeal = P.asIdeal.comap (algebraMap A B)),
        let loc := Localization.localRingHom p.asIdeal P.asIdeal (algebraMap A B) hcomap
        let S_P := Localization.AtPrime P.asIdeal ⧸
          (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).map loc
        Function.Surjective (dualBaseChange (Localization.AtPrime P.asIdeal) S_P
          (Localization.AtPrime P.asIdeal ⊗[B] M))) ∧
    (Function.Bijective (dualBaseChangeAt A B K M) ↔
      ∀ (P : PrimeSpectrum B) (hcomap : p.asIdeal = P.asIdeal.comap (algebraMap A B)),
        let loc := Localization.localRingHom p.asIdeal P.asIdeal (algebraMap A B) hcomap
        let S_P := Localization.AtPrime P.asIdeal ⧸
          (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).map loc
        Function.Bijective (dualBaseChange (Localization.AtPrime P.asIdeal) S_P
          (Localization.AtPrime P.asIdeal ⊗[B] M))) := by
  classical
  have hM_fp : Module.FinitePresentation B M := Module.finitePresentation_of_finite B M
  have hS_noeth : IsNoetherianRing (B ⊗[A] K) := by
    let _ : Algebra K (B ⊗[A] K) := Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
    have hft : Algebra.FiniteType K (B ⊗[A] K) := by
      obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := A) (A := B)
      refine ⟨⟨T.image (fun b => b ⊗ₜ[A] (1 : K)), ?_⟩⟩
      rw [eq_top_iff]
      rintro z -
      induction z using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | add z₁ z₂ h₁ h₂ => exact add_mem h₁ h₂
      | tmul b k =>
        have hb : b ∈ Algebra.adjoin A (T : Set B) := hT.symm ▸ Algebra.mem_top
        have hbt : b ⊗ₜ[A] (1 : K) ∈
            Algebra.adjoin K (T.image (fun b => b ⊗ₜ[A] (1 : K)) : Set (B ⊗[A] K)) := by
          refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hb
          · intro x hx
            exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
          · intro a
            have : (algebraMap A B a) ⊗ₜ[A] (1 : K) =
                algebraMap K (B ⊗[A] K) (algebraMap A K a) := by
              change (algebraMap A B a) ⊗ₜ[A] (1 : K) = (1 : B) ⊗ₜ[A] (algebraMap A K a)
              rw [← mul_one (algebraMap A B a), ← Algebra.smul_def, TensorProduct.smul_tmul,
                Algebra.smul_def, mul_one]
            rw [this]
            exact Subalgebra.algebraMap_mem _ _
          · intro x₁ x₂ _ _ h₁ h₂
            rw [TensorProduct.add_tmul]; exact add_mem h₁ h₂
          · intro x₁ x₂ _ _ h₁ h₂
            have : (x₁ * x₂) ⊗ₜ[A] (1 : K) = (x₁ ⊗ₜ[A] (1 : K)) * (x₂ ⊗ₜ[A] (1 : K)) := by
              simp [Algebra.TensorProduct.tmul_mul_tmul]
            rw [this]; exact mul_mem h₁ h₂
        have hk : (1 : B) ⊗ₜ[A] k ∈
            Algebra.adjoin K (T.image (fun b => b ⊗ₜ[A] (1 : K)) : Set (B ⊗[A] K)) :=
          Subalgebra.algebraMap_mem _ k
        have : b ⊗ₜ[A] k = (b ⊗ₜ[A] (1 : K)) * ((1 : B) ⊗ₜ[A] k) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [this]; exact mul_mem hbt hk
    exact Algebra.FiniteType.isNoetherianRing K (B ⊗[A] K)
  have hSM_fp : Module.FinitePresentation (B ⊗[A] K) ((B ⊗[A] K) ⊗[B] M) :=
    Module.finitePresentation_of_finite (B ⊗[A] K) ((B ⊗[A] K) ⊗[B] M)
  have hq_over_p : ∀ q : PrimeSpectrum (B ⊗[A] K),
      p.asIdeal = (q.asIdeal.comap (algebraMap B (B ⊗[A] K))).comap (algebraMap A B) := by
    intro q
    ext a
    simp only [Ideal.mem_comap]
    constructor
    · intro ha
      have h0 : algebraMap B (B ⊗[A] K) (algebraMap A B a) = 0 := by
        change (algebraMap A B a) ⊗ₜ[A] (1 : K) = 0
        rw [← mul_one (algebraMap A B a), ← Algebra.smul_def, TensorProduct.smul_tmul,
          Algebra.smul_def, mul_one, heK a]
        have ha0 : IsLocalRing.residue _ (algebraMap A (Localization.AtPrime p.asIdeal) a) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr
            ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ p.asIdeal a).mpr ha)
        rw [ha0, map_zero, TensorProduct.tmul_zero]
      rw [h0]; exact q.asIdeal.zero_mem
    · intro ha
      by_contra hnot
      have hne : algebraMap A K a ≠ 0 := by
        rw [heK a]
        intro h0
        have hm0 : IsLocalRing.residue _ (algebraMap A (Localization.AtPrime p.asIdeal) a) = 0 :=
          eK.injective (h0.trans (map_zero eK).symm)
        exact hnot ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ p.asIdeal a).mp
          ((Ideal.Quotient.eq_zero_iff_mem).mp hm0))
      have hu : IsUnit (algebraMap B (B ⊗[A] K) (algebraMap A B a)) := by
        have heq : algebraMap B (B ⊗[A] K) (algebraMap A B a) =
            (1 : B) ⊗ₜ[A] (algebraMap A K a) := by
          change (algebraMap A B a) ⊗ₜ[A] (1 : K) = (1 : B) ⊗ₜ[A] (algebraMap A K a)
          rw [← mul_one (algebraMap A B a), ← Algebra.smul_def, TensorProduct.smul_tmul,
            Algebra.smul_def, mul_one]
        rw [heq]
        obtain ⟨u, hu⟩ := isUnit_iff_ne_zero.mpr hne
        refine ⟨⟨(1 : B) ⊗ₜ[A] (u : K), (1 : B) ⊗ₜ[A] (↑u⁻¹ : K), ?_, ?_⟩, ?_⟩
        · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Units.mul_inv]; rfl
        · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Units.inv_mul]; rfl
        · dsimp only; rw [hu]
      exact q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem ha hu)
  have hprime_iff : ∀ (q : PrimeSpectrum (B ⊗[A] K)) (P : PrimeSpectrum B)
      (hqP : q.asIdeal.comap (algebraMap B (B ⊗[A] K)) = P.asIdeal)
      (hcomap : p.asIdeal = P.asIdeal.comap (algebraMap A B)),
      let loc := Localization.localRingHom p.asIdeal P.asIdeal (algebraMap A B) hcomap
      let S_P := Localization.AtPrime P.asIdeal ⧸
        (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).map loc
      (Function.Surjective ((dualBaseChange B (B ⊗[A] K) M).baseChange
          (Localization.AtPrime q.asIdeal)) ↔
        Function.Surjective (dualBaseChange (Localization.AtPrime P.asIdeal) S_P
          (Localization.AtPrime P.asIdeal ⊗[B] M))) ∧
      (Function.Bijective ((dualBaseChange B (B ⊗[A] K) M).baseChange
          (Localization.AtPrime q.asIdeal)) ↔
        Function.Bijective (dualBaseChange (Localization.AtPrime P.asIdeal) S_P
          (Localization.AtPrime P.asIdeal ⊗[B] M))) := by
    intro q P hqP hcomap loc S_P
    obtain ⟨θ, hθB, hlocθ, _⟩ := fiber_ring_localization p P hcomap eK heK
    let _ : Algebra (B ⊗[A] K)
        (Localization.AtPrime P.asIdeal ⧸
          (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).map loc) := θ.toAlgebra
    have _ : IsLocalization q.asIdeal.primeCompl
        (Localization.AtPrime P.asIdeal ⧸
          (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).map loc) := hlocθ q hqP
    have _ : Module.Flat (B ⊗[A] K)
        (Localization.AtPrime P.asIdeal ⧸
          (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).map loc) :=
      IsLocalization.flat _ q.asIdeal.primeCompl
    let eSq : Localization.AtPrime q.asIdeal ≃ₐ[B ⊗[A] K] S_P :=
      IsLocalization.algEquiv q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal) S_P
    have hbase_eq :
        (Function.Surjective ((dualBaseChange B (B ⊗[A] K) M).baseChange
            (Localization.AtPrime q.asIdeal)) ↔
          Function.Surjective ((dualBaseChange B (B ⊗[A] K) M).baseChange S_P)) ∧
        (Function.Bijective ((dualBaseChange B (B ⊗[A] K) M).baseChange
            (Localization.AtPrime q.asIdeal)) ↔
          Function.Bijective ((dualBaseChange B (B ⊗[A] K) M).baseChange S_P)) := by
      let eDom := (TensorProduct.congr eSq.toLinearEquiv
        (LinearEquiv.refl (B ⊗[A] K) ((B ⊗[A] K) ⊗[B] (M →ₗ[B] B)))).toAddEquiv
      let eCod := (TensorProduct.congr eSq.toLinearEquiv
        (LinearEquiv.refl (B ⊗[A] K) (((B ⊗[A] K) ⊗[B] M) →ₗ[B ⊗[A] K] (B ⊗[A] K)))).toAddEquiv
      have hcomm : ∀ x, eCod ((dualBaseChange B (B ⊗[A] K) M).baseChange
            (Localization.AtPrime q.asIdeal) x) =
          (dualBaseChange B (B ⊗[A] K) M).baseChange S_P (eDom x) := by
        intro x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | tmul z y => simp [eDom, eCod]
      constructor
      · constructor
        · intro h y
          obtain ⟨x, hx⟩ := h (eCod.symm y)
          refine ⟨eDom x, ?_⟩
          rw [← hcomm x, hx, eCod.apply_symm_apply]
        · intro h y
          obtain ⟨x, hx⟩ := h (eCod y)
          refine ⟨eDom.symm x, eCod.injective ?_⟩
          rw [hcomm, eDom.apply_symm_apply, hx]
      · constructor
        · intro h
          refine ⟨fun x₁ x₂ h12 => eDom.symm.injective (h.1 (eCod.injective ?_)), ?_⟩
          · rw [hcomm, hcomm, eDom.apply_symm_apply, eDom.apply_symm_apply, h12]
          · intro y
            obtain ⟨x, hx⟩ := h.2 (eCod.symm y)
            exact ⟨eDom x, by rw [← hcomm, hx, eCod.apply_symm_apply]⟩
        · intro h
          refine ⟨fun x₁ x₂ h12 => eDom.injective (h.1 ?_), ?_⟩
          · rw [← hcomm, ← hcomm, h12]
          · intro y
            obtain ⟨x, hx⟩ := h.2 (eCod y)
            exact ⟨eDom.symm x, eCod.injective (by rw [hcomm, eDom.apply_symm_apply, hx])⟩
    have _ : IsScalarTower B (B ⊗[A] K)
        (Localization.AtPrime P.asIdeal ⧸
          (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).map loc) :=
      IsScalarTower.of_algebraMap_eq fun b => (hθB b).symm
    have hbij1 : Function.Bijective (dualBaseChange (B ⊗[A] K)
        (Localization.AtPrime P.asIdeal ⧸
          (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).map loc)
        ((B ⊗[A] K) ⊗[B] M)) :=
      dualBaseChange_bijective_of_flat (R := B ⊗[A] K)
        (S := Localization.AtPrime P.asIdeal ⧸
          (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).map loc)
        (M := (B ⊗[A] K) ⊗[B] M)
    have h1_iff := dualBaseChange_tower_iff_right (R := B) (S := B ⊗[A] K)
      (T := Localization.AtPrime P.asIdeal ⧸
        (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).map loc) (M := M) hbij1
    have hbij2 : Function.Bijective (dualBaseChange B (Localization.AtPrime P.asIdeal) M) :=
      dualBaseChange_bijective_of_flat (R := B) (S := Localization.AtPrime P.asIdeal) (M := M)
    have h2_iff := dualBaseChange_tower_iff_left (R := B) (S := Localization.AtPrime P.asIdeal)
      (T := Localization.AtPrime P.asIdeal ⧸
        (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).map loc) (M := M) hbij2
    exact ⟨hbase_eq.1.trans (h1_iff.1.trans h2_iff.1),
      hbase_eq.2.trans (h1_iff.2.trans h2_iff.2)⟩
  have hloc := linearMap_surjective_bijective_iff_atPrime (dualBaseChange B (B ⊗[A] K) M)
  constructor
  · change Function.Surjective (dualBaseChange B (B ⊗[A] K) M) ↔ _
    rw [hloc.1]
    constructor
    · intro h P hcomap
      obtain ⟨_, _, _, ⟨q, hqP⟩⟩ := fiber_ring_localization p P hcomap eK heK
      exact (hprime_iff q P hqP hcomap).1.mp (h q)
    · intro h q
      let P : PrimeSpectrum B :=
        ⟨q.asIdeal.comap (algebraMap B (B ⊗[A] K)), Ideal.IsPrime.comap _⟩
      exact (hprime_iff q P rfl (hq_over_p q)).1.mpr (h P (hq_over_p q))
  · change Function.Bijective (dualBaseChange B (B ⊗[A] K) M) ↔ _
    rw [hloc.2]
    constructor
    · intro h P hcomap
      obtain ⟨_, _, _, ⟨q, hqP⟩⟩ := fiber_ring_localization p P hcomap eK heK
      exact (hprime_iff q P hqP hcomap).2.mp (h q)
    · intro h q
      let P : PrimeSpectrum B :=
        ⟨q.asIdeal.comap (algebraMap B (B ⊗[A] K)), Ideal.IsPrime.comap _⟩
      exact (hprime_iff q P rfl (hq_over_p q)).2.mpr (h P (hq_over_p q))

end MO230280


open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace MO230280Scheme

/-! ### Scheme Lemma 1: `Γ(F, V.1)` is a finite `Γ(X, V.1)`-module when `F.IsFinitePresentation` -/

lemma module_finite_of_spec_free_epi {R : CommRingCat.{0}} (M : (Spec R).Modules)
    [M.IsQuasicoherent] {I : Type 0} [Finite I]
    (p : SheafOfModules.free I ⟶ M) [Epi p] :
    Module.Finite R Γ(M, ⊤) := by
  let freeQC : (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory :=
    ⟨SheafOfModules.free I, by
      change (SheafOfModules.free I).IsQuasicoherent
      exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
        (AlgebraicGeometry.tildeFinsupp (R := R) I)
        (by
          change (AlgebraicGeometry.tilde (ModuleCat.of R (I →₀ R))).IsQuasicoherent
          infer_instance)⟩
  let MQC : (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory := ⟨M, ‹_›⟩
  let πQC : freeQC ⟶ MQC := ObjectProperty.homMk p
  have _ : Epi πQC :=
    ⟨fun f g h => ObjectProperty.hom_ext _ ((cancel_epi p).mp (congrArg (fun k => k.hom) h))⟩
  have _ : Epi ((AlgebraicGeometry.tildeEquiv (R := R)).inverse.map πQC) := inferInstance
  have hsurj : Function.Surjective
      (((AlgebraicGeometry.tildeEquiv (R := R)).inverse.map πQC).hom) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  let eFree :
      ModuleCat.of R (I →₀ R) ≅ (AlgebraicGeometry.tildeEquiv (R := R)).inverse.obj freeQC :=
    ((AlgebraicGeometry.tildeEquiv (R := R)).unitIso.app (ModuleCat.of R (I →₀ R))) ≪≫
      (AlgebraicGeometry.tildeEquiv (R := R)).inverse.mapIso
        (ObjectProperty.isoMk _ (AlgebraicGeometry.tildeFinsupp (R := R) I))
  have _ : Module.Finite R (I →₀ R) := inferInstance
  have _ : Module.Finite R ((AlgebraicGeometry.tildeEquiv (R := R)).inverse.obj freeQC) :=
    Module.Finite.equiv eFree.toLinearEquiv
  exact Module.Finite.of_surjective _ hsurj

/-- Helper to view `PrimeSpectrum.basicOpen g` explicitly as an open of `Spec R`. -/
abbrev specBasicOpen {R : CommRingCat.{0}} (g : R) : (Spec R).Opens :=
  PrimeSpectrum.basicOpen g

/-- Linear equivalence `Γ(F.restrict hV.fromSpec, ⊤) ≃ₗ[Γ(X, V)] Γ(F, V)` for an affine open `V`. -/
noncomputable def restrictFromSpecΓEquiv {X : Scheme.{0}} (F : X.Modules) {V : X.Opens}
    (hV : IsAffineOpen V) :
    Γ(F.restrict hV.fromSpec, ⊤) ≃ₗ[Γ(X, V)] Γ(F, V) := by
  have hrange : hV.fromSpec ''ᵁ (⊤ : (Spec Γ(X, V)).Opens) = V := by
    rw [Scheme.Hom.image_top_eq_opensRange, hV.opensRange_fromSpec]
  let eTop : Γ(F.restrict hV.fromSpec, ⊤) ≅ Γ(F, V) :=
    F.restrictAppIso hV.fromSpec ⊤ ≪≫ F.presheaf.mapIso (eqToIso hrange.symm).op
  refine
    { toFun := eTop.hom
      invFun := eTop.inv
      left_inv := fun x => by simp [← ConcreteCategory.comp_apply]
      right_inv := fun x => by simp [← ConcreteCategory.comp_apply]
      map_add' := map_add _
      map_smul' := fun r x => by
        dsimp only [RingHom.id_apply, eTop, Iso.trans_hom, Functor.mapIso_hom]
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, Scheme.Modules.smul_Spec_def]
        have htop : (Spec Γ(X, V)).presheaf.map (⊤ : (Spec Γ(X, V)).Opens).leTop.op
            ((Scheme.ΓSpecIso Γ(X, V)).inv r) = (Scheme.ΓSpecIso Γ(X, V)).inv r := by
          have : (⊤ : (Spec Γ(X, V)).Opens).leTop = 𝟙 _ := rfl
          rw [this, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
        rw [htop]
        have h1 : (F.restrictAppIso hV.fromSpec ⊤).hom
            ((Scheme.ΓSpecIso Γ(X, V)).inv r • x) =
            (hV.fromSpec.appIso ⊤).inv ((Scheme.ΓSpecIso Γ(X, V)).inv r) •
              (F.restrictAppIso hV.fromSpec ⊤).hom x :=
          F.smul_restrictAppIso_hom_apply hV.fromSpec ⊤ ((Scheme.ΓSpecIso Γ(X, V)).inv r) x
        rw [h1]
        have hmap : (eqToIso hrange.symm).op.hom = (eqToHom hrange.symm).op := rfl
        rw [hmap, Scheme.Modules.map_smul]
        congr 1
        have h2 : X.presheaf.map (eqToHom hrange).op ≫ (hV.fromSpec.appIso ⊤).hom =
            (Scheme.ΓSpecIso Γ(X, V)).inv := by
          rw [Scheme.Hom.appIso_hom, hV.fromSpec.naturality_assoc, hV.fromSpec_app_self]
          simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, ← op_comp]
          have h_map : ∀ f : Opposite.op (⊤ : (Spec Γ(X, V)).Opens) ⟶ Opposite.op ⊤,
              (Spec Γ(X, V)).presheaf.map f = 𝟙 _ :=
            fun f => by rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id]
          rw [h_map, Category.comp_id]
        have h4 := ConcreteCategory.congr_hom
          (congrArg (· ≫ (hV.fromSpec.appIso ⊤).inv ≫ X.presheaf.map (eqToHom hrange.symm).op) h2) r
        simp only [Category.assoc, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp,
          ← op_comp, eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id,
          ConcreteCategory.id_apply] at h4
        exact h4.symm }

/-- Linear equivalence on a basic open `Γ(F.restrict hV.fromSpec, D(g)) ≃ₗ[Γ(X, V)] Γ(F, D(g))`. -/
noncomputable def restrictFromSpecBasicOpenEquiv {X : Scheme.{0}} (F : X.Modules) {V : X.Opens}
    (hV : IsAffineOpen V) (g : Γ(X, V)) :
    letI : Module Γ(X, V) Γ(F, X.basicOpen g) :=
      Module.compHom Γ(F, X.basicOpen g) (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
    Γ(F.restrict hV.fromSpec, (specBasicOpen g : (Spec Γ(X, V)).Opens)) ≃ₗ[Γ(X, V)]
      Γ(F, X.basicOpen g) := by
  letI : Module Γ(X, V) Γ(F, X.basicOpen g) :=
    Module.compHom Γ(F, X.basicOpen g) (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
  have himg : hV.fromSpec ''ᵁ (specBasicOpen g : (Spec Γ(X, V)).Opens) = X.basicOpen g :=
    hV.fromSpec_image_basicOpen g
  let eB : Γ(F.restrict hV.fromSpec, (specBasicOpen g : (Spec Γ(X, V)).Opens)) ≅
      Γ(F, X.basicOpen g) :=
    F.restrictAppIso hV.fromSpec (specBasicOpen g) ≪≫
      F.presheaf.mapIso (eqToIso himg.symm).op
  refine
    { toFun := eB.hom
      invFun := eB.inv
      left_inv := fun x => by simp [← ConcreteCategory.comp_apply]
      right_inv := fun x => by simp [← ConcreteCategory.comp_apply]
      map_add' := map_add _
      map_smul' := fun r x => by
        dsimp only [RingHom.id_apply, eB, Iso.trans_hom, Functor.mapIso_hom]
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, Scheme.Modules.smul_Spec_def]
        have h1 := F.smul_restrictAppIso_hom_apply hV.fromSpec (specBasicOpen g)
          ((Spec Γ(X, V)).presheaf.map (specBasicOpen g).leTop.op
            ((Scheme.ΓSpecIso Γ(X, V)).inv r)) x
        rw [h1]
        have hmap : (eqToIso himg.symm).op.hom = (eqToHom himg.symm).op := rfl
        rw [hmap, Scheme.Modules.map_smul]
        show (X.presheaf.map (eqToHom himg.symm).op
            ((hV.fromSpec.appIso (specBasicOpen g)).inv
              ((Spec Γ(X, V)).presheaf.map (specBasicOpen g).leTop.op
                ((Scheme.ΓSpecIso Γ(X, V)).inv r)))) •
            (F.presheaf.map (eqToHom himg.symm).op
              ((F.restrictAppIso hV.fromSpec (specBasicOpen g)).hom x)) =
          (X.presheaf.map (homOfLE (X.basicOpen_le g)).op r) •
            (F.presheaf.map (eqToHom himg.symm).op
              ((F.restrictAppIso hV.fromSpec (specBasicOpen g)).hom x))
        congr 1
        have h2 : X.presheaf.map (homOfLE (X.basicOpen_le g)).op ≫
            X.presheaf.map (eqToHom himg).op ≫
            (hV.fromSpec.appIso (specBasicOpen g)).hom =
            (Scheme.ΓSpecIso Γ(X, V)).inv ≫
              (Spec Γ(X, V)).presheaf.map (specBasicOpen g).leTop.op := by
          rw [Scheme.Hom.appIso_hom, hV.fromSpec.naturality_assoc, hV.fromSpec.naturality_assoc,
            hV.fromSpec_app_self]
          simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, ← op_comp]
          rfl
        have h4 := ConcreteCategory.congr_hom
          (congrArg (· ≫ (hV.fromSpec.appIso (specBasicOpen g)).inv ≫
            X.presheaf.map (eqToHom himg.symm).op) h2) r
        simp only [Category.assoc, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp,
          ← op_comp, eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id,
          ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h4
        exact h4.symm }

lemma restrictFromSpecBasicOpenEquiv_comm {X : Scheme.{0}} (F : X.Modules) {V : X.Opens}
    (hV : IsAffineOpen V) (g : Γ(X, V)) (s : Γ(F.restrict hV.fromSpec, ⊤)) :
    restrictFromSpecBasicOpenEquiv F hV g
        ((F.restrict hV.fromSpec).presheaf.map (specBasicOpen g).leTop.op s) =
      F.presheaf.map (homOfLE (X.basicOpen_le g)).op (restrictFromSpecΓEquiv F hV s) := by
  dsimp only [restrictFromSpecBasicOpenEquiv, restrictFromSpecΓEquiv, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Iso.trans_hom, Functor.mapIso_hom]
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  have h1 := F.map_restrictAppIso_hom_apply hV.fromSpec (specBasicOpen g).leTop.op s
  rw [h1]
  have hmap1 : (eqToIso (hV.fromSpec_image_basicOpen g).symm).op.hom =
      (eqToHom (hV.fromSpec_image_basicOpen g).symm).op := rfl
  have hrange : hV.fromSpec ''ᵁ (⊤ : (Spec Γ(X, V)).Opens) = V := by
    rw [Scheme.Hom.image_top_eq_opensRange, hV.opensRange_fromSpec]
  have hmap2 : (eqToIso hrange.symm).op.hom = (eqToHom hrange.symm).op := rfl
  rw [hmap1, hmap2]
  simp only [← ConcreteCategory.comp_apply, Category.assoc, ← CategoryTheory.Functor.map_comp,
    ← op_comp]
  rfl

/-- Pre-composing an `IsLocalizedModule` map with a linear equivalence preserves
`IsLocalizedModule`. -/
lemma isLocalizedModule_comp_linearEquiv {R M₁ M₂ M₃ : Type*} [CommRing R] (S : Submonoid R)
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] (f : M₂ →ₗ[R] M₃) (h : IsLocalizedModule S f)
    (e : M₁ ≃ₗ[R] M₂) : IsLocalizedModule S (f.comp e.toLinearMap) where
  map_units := h.map_units
  surj y := by
    obtain ⟨⟨x, s⟩, hxs⟩ := h.surj y
    exact ⟨⟨e.symm x, s⟩, by simpa [LinearMap.comp_apply] using hxs⟩
  exists_of_eq {x₁ x₂} heq := by
    obtain ⟨s, hs⟩ := h.exists_of_eq heq
    refine ⟨s, e.injective ?_⟩
    change e (s.1 • x₁) = e (s.1 • x₂)
    rw [map_smul, map_smul]
    exact hs

/-- Post-composing an `IsLocalizedModule` map with a linear equivalence preserves
`IsLocalizedModule`. -/
lemma isLocalizedModule_linearEquiv_comp {R M₁ M₂ M₃ : Type*} [CommRing R] (S : Submonoid R)
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] (f : M₁ →ₗ[R] M₂) (h : IsLocalizedModule S f)
    (e : M₂ ≃ₗ[R] M₃) : IsLocalizedModule S (e.toLinearMap.comp f) where
  map_units s := by
    rw [Module.End.isUnit_iff]
    have hu := (Module.End.isUnit_iff _).mp (h.map_units s)
    refine ⟨fun x₁ x₂ h12 => e.symm.injective (hu.1 (by
      rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply] at h12 ⊢
      exact e.injective
        (by rw [map_smul, map_smul, e.apply_symm_apply, e.apply_symm_apply]; exact h12))),
      fun y => ?_⟩
    obtain ⟨x, hx⟩ := hu.2 (e.symm y)
    refine ⟨e x, ?_⟩
    rw [Module.algebraMap_end_apply] at hx ⊢
    rw [← map_smul, hx, e.apply_symm_apply]
  surj y := by
    obtain ⟨⟨x, s⟩, hxs⟩ := h.surj (e.symm y)
    refine ⟨⟨x, s⟩, ?_⟩
    change s.1 • y = e (f x)
    have : s.1 • e.symm y = f x := hxs
    rw [← this, map_smul, e.apply_symm_apply]
  exists_of_eq {x₁ x₂} heq := h.exists_of_eq (e.injective heq)

lemma isLocalizedModule_basicOpen {X : Scheme.{0}} (F : X.Modules) [F.IsQuasicoherent]
    {V : X.Opens} (hV : IsAffineOpen V) (g : Γ(X, V)) :
    letI : Module Γ(X, V) Γ(F, X.basicOpen g) :=
      Module.compHom Γ(F, X.basicOpen g) (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
    let res : Γ(F, V) →ₗ[Γ(X, V)] Γ(F, X.basicOpen g) :=
      { toFun := F.presheaf.map (homOfLE (X.basicOpen_le g)).op
        map_add' := map_add _
        map_smul' := fun r m => by
          dsimp only [RingHom.id_apply]
          exact Scheme.Modules.map_smul F (homOfLE (X.basicOpen_le g)) r m }
    IsLocalizedModule (Submonoid.powers g) res := by
  intro res
  let _ : Module Γ(X, V) Γ(F, X.basicOpen g) :=
    Module.compHom Γ(F, X.basicOpen g) (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
  have _ : (F.restrict hV.fromSpec).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor hV.fromSpec F
  have hloc : IsLocalizedModule (Submonoid.powers g)
      (((AlgebraicGeometry.modulesSpecToSheaf.obj (F.restrict hV.fromSpec)).obj.map
        (specBasicOpen g).leTop.op).hom) :=
    ((AlgebraicGeometry.isIso_fromTildeΓ_iff_isLocalizing (F.restrict hV.fromSpec)).mp
      inferInstance) g
  have hcomm : res.comp (restrictFromSpecΓEquiv F hV).toLinearMap =
      (restrictFromSpecBasicOpenEquiv F hV g).toLinearMap.comp
        (((AlgebraicGeometry.modulesSpecToSheaf.obj (F.restrict hV.fromSpec)).obj.map
          (specBasicOpen g).leTop.op).hom) := by
    ext s
    exact (restrictFromSpecBasicOpenEquiv_comm F hV g s).symm
  have h1 : IsLocalizedModule (Submonoid.powers g)
      ((restrictFromSpecBasicOpenEquiv F hV g).toLinearMap.comp
        (((AlgebraicGeometry.modulesSpecToSheaf.obj (F.restrict hV.fromSpec)).obj.map
          (specBasicOpen g).leTop.op).hom)) :=
    isLocalizedModule_linearEquiv_comp (Submonoid.powers g) _ hloc
      (restrictFromSpecBasicOpenEquiv F hV g)
  rw [← hcomm] at h1
  have h2 : res = (res.comp (restrictFromSpecΓEquiv F hV).toLinearMap).comp
      (restrictFromSpecΓEquiv F hV).symm.toLinearMap := by
    ext s; simp
  rw [h2]
  exact isLocalizedModule_comp_linearEquiv (Submonoid.powers g) _ h1
    (restrictFromSpecΓEquiv F hV).symm

lemma epi_of_iso_hom {C : Type*} [Category C] {A B : C} (e : A ≅ B) : Epi e.hom := inferInstance

lemma epi_comp4 {C : Type*} [Category C] {A B D E F : C}
    (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (k : E ⟶ F)
    (hf : Epi f) (hg : Epi g) (hh : Epi h) (hk : Epi k) : Epi (f ≫ g ≫ h ≫ k) := by
  have _ : Epi (h ≫ k) := epi_comp h k
  have _ : Epi (g ≫ h ≫ k) := epi_comp g (h ≫ k)
  exact epi_comp f (g ≫ h ≫ k)

/-- Parameterized over `S : CommRingCat.{0}` so `Module S Γ(_, ⊤)` synthesizes directly. -/
lemma module_finite_spec_restrict_away {X : Scheme.{0}} {F : X.Modules}
    [F.IsQuasicoherent] {V : X.Opens} (hV : IsAffineOpen V) (g : Γ(X, V))
    (S : CommRingCat.{0}) (a : Γ(X, V) ⟶ S) [IsOpenImmersion (Spec.map a)]
    (himg : Spec.map a ''ᵁ (⊤ : (Spec S).Opens) = PrimeSpectrum.basicOpen g)
    (eS : S ≃+* Localization.Away g)
    (heS : ∀ r : Γ(X, V), eS (a r) = algebraMap Γ(X, V) (Localization.Away g) r)
    (Ui : X.Opens) (G_i : (F.over Ui).GeneratingSections) [G_i.IsFiniteType]
    (hgi : PrimeSpectrum.basicOpen g ≤ hV.fromSpec ⁻¹ᵁ Ui) :
    Module.Finite (Localization.Away g)
      (LocalizedModule.Away g Γ(F.restrict hV.fromSpec, ⊤)) := by
  let R : CommRingCat.{0} := Γ(X, V)
  let M : (Spec R).Modules := F.restrict hV.fromSpec
  have _ : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor hV.fromSpec F
  let ψ : Spec S ⟶ Spec R := Spec.map a
  have hrange : Set.range (ψ ≫ hV.fromSpec) ⊆ (Ui : Set X) := by
    rintro z ⟨w, rfl⟩
    have hw : ψ w ∈ PrimeSpectrum.basicOpen g := by
      rw [← himg]
      exact ⟨w, trivial, rfl⟩
    exact hgi hw
  let u : Spec S ⟶ Ui.toScheme :=
    IsOpenImmersion.lift Ui.ι (ψ ≫ hV.fromSpec) (by rw [Scheme.Opens.range_ι]; exact hrange)
  have _ : IsOpenImmersion u := IsOpenImmersion.of_comp u Ui.ι
  have hu_eq : u ≫ Ui.ι = ψ ≫ hV.fromSpec := IsOpenImmersion.lift_fac _ _ _
  let iso1 : ((Scheme.Modules.overEquiv Ui).functor ⋙ Scheme.Modules.restrictFunctor u).obj
      (F.over Ui) ≅ M.restrict ψ :=
    (Scheme.Modules.restrictFunctor u).mapIso ((Scheme.Modules.overFunctorEquiv Ui).app F) ≪≫
      (Scheme.Modules.restrictFunctorComp u Ui.ι).symm.app F ≪≫
      (Scheme.Modules.restrictFunctorCongr hu_eq).app F ≪≫
      (Scheme.Modules.restrictFunctorComp ψ hV.fromSpec).app F
  -- Build an epimorphism `SheafOfModules.free G_i.I ⟶ M.restrict ψ`
  -- directly via `isColimitFreeCofan`!
  have _ : Finite G_i.I := SheafOfModules.GeneratingSections.IsFiniteType.finite
  have _ : Epi G_i.π := G_i.epi
  have hP1 : PreservesColimitsOfShape (Discrete G_i.I) (Scheme.Modules.overEquiv Ui).functor :=
    inferInstance
  have hP2 : PreservesColimitsOfShape (Discrete G_i.I) (Scheme.Modules.restrictFunctor u) :=
    inferInstance
  let isoFree₁ : SheafOfModules.free G_i.I ≅
      (Scheme.Modules.overEquiv Ui).functor.obj (SheafOfModules.free G_i.I) :=
    (SheafOfModules.isColimitFreeCofan G_i.I).coconePointsIsoOfNatIso
      (hP1.preservesColimit.preserves (SheafOfModules.isColimitFreeCofan G_i.I)).some
      (Discrete.natIso fun _ => Iso.refl _)
  let isoFree₂ : SheafOfModules.free G_i.I ≅
      (Scheme.Modules.restrictFunctor u).obj (SheafOfModules.free G_i.I) :=
    (SheafOfModules.isColimitFreeCofan G_i.I).coconePointsIsoOfNatIso
      (hP2.preservesColimit.preserves (SheafOfModules.isColimitFreeCofan G_i.I)).some
      (Discrete.natIso fun _ => (Scheme.Modules.restrictUnitIso u).symm)
  let p_epi : SheafOfModules.free G_i.I ⟶ M.restrict ψ :=
    isoFree₂.hom ≫ (Scheme.Modules.restrictFunctor u).map isoFree₁.hom ≫
      (Scheme.Modules.restrictFunctor u).map ((Scheme.Modules.overEquiv Ui).functor.map G_i.π) ≫
      iso1.hom
  have _ : Epi ((Scheme.Modules.overEquiv Ui).functor.map G_i.π) := inferInstance
  have hEpi3 : Epi ((Scheme.Modules.restrictFunctor u).map
      ((Scheme.Modules.overEquiv Ui).functor.map G_i.π)) := inferInstance
  have _ : Epi p_epi := epi_comp4 isoFree₂.hom
    ((Scheme.Modules.restrictFunctor u).map isoFree₁.hom)
    ((Scheme.Modules.restrictFunctor u).map ((Scheme.Modules.overEquiv Ui).functor.map G_i.π))
    iso1.hom
    (epi_of_iso_hom isoFree₂)
    (epi_of_iso_hom ((Scheme.Modules.restrictFunctor u).mapIso isoFree₁))
    hEpi3
    (epi_of_iso_hom iso1)
  have _ : (M.restrict ψ).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor ψ M
  have hMψ_fin_S : Module.Finite S Γ(M.restrict ψ, ⊤) :=
    module_finite_of_spec_free_epi (M.restrict ψ) p_epi
  have hloc : IsLocalizedModule (Submonoid.powers g)
      (((AlgebraicGeometry.modulesSpecToSheaf.obj M).obj.map
        (specBasicOpen g).leTop.op).hom) :=
    ((AlgebraicGeometry.isIso_fromTildeΓ_iff_isLocalizing M).mp inferInstance) g
  let eApp : Γ(M.restrict ψ, ⊤) ≅ Γ(M, specBasicOpen g) :=
    M.restrictAppIso ψ ⊤ ≪≫ M.presheaf.mapIso (eqToIso himg.symm).op
  let _ : Module (Localization.Away g) Γ(M.restrict ψ, ⊤) :=
    Module.compHom Γ(M.restrict ψ, ⊤) eS.symm.toRingHom
  let _ : Module R Γ(M.restrict ψ, ⊤) := Module.compHom Γ(M.restrict ψ, ⊤) a.hom
  have _ : IsScalarTower R (Localization.Away g) Γ(M.restrict ψ, ⊤) :=
    IsScalarTower.of_algebraMap_smul fun r x => by
      change eS.symm (algebraMap R (Localization.Away g) r) • x = a r • x
      rw [← heS r, eS.symm_apply_apply]
  have hMψ_fin_Ag : Module.Finite (Localization.Away g) Γ(M.restrict ψ, ⊤) := by
    obtain ⟨T, hT⟩ := hMψ_fin_S.fg_top
    refine ⟨⟨T, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span S (T : Set Γ(M.restrict ψ, ⊤)) := hT.symm ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy; exact Submodule.subset_span hy
    · exact Submodule.zero_mem _
    · intro y₁ y₂ _ _ h₁ h₂; exact Submodule.add_mem _ h₁ h₂
    · intro s y _ hy
      have : s • y = (eS s) • y := by
        change s • y = eS.symm (eS s) • y
        rw [eS.symm_apply_apply]
      rw [this]
      exact Submodule.smul_mem _ (eS s) hy
  let eApp_R : Γ(M.restrict ψ, ⊤) ≃ₗ[R] Γ(M, specBasicOpen g) :=
    { toFun := eApp.hom
      invFun := eApp.inv
      left_inv := fun x => by simp [← ConcreteCategory.comp_apply]
      right_inv := fun x => by simp [← ConcreteCategory.comp_apply]
      map_add' := map_add _
      map_smul' := fun r x => by
        change eApp.hom (a r • x) = r • eApp.hom x
        dsimp only [eApp, Iso.trans_hom, Functor.mapIso_hom]
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
        have hsm := Scheme.Modules.restrictAppIso_smul_Spec (M := M) a (U := ⊤) r x
        have hmap : (eqToIso himg.symm).op.hom = (eqToHom himg.symm).op := rfl
        rw [hmap]
        change M.presheaf.map (eqToHom himg.symm).op
            ((M.restrictAppIso (Spec.map a) ⊤).hom (a r • x)) = _
        rw [hsm]
        exact Scheme.Modules.map_smul_Spec (M := M) (eqToHom himg.symm).op r
          ((M.restrictAppIso ψ ⊤).hom x) }
  have _ : IsLocalizedModule (Submonoid.powers g)
      (eApp_R.symm.toLinearMap.comp
        (((AlgebraicGeometry.modulesSpecToSheaf.obj M).obj.map
          (specBasicOpen g).leTop.op).hom)) :=
    isLocalizedModule_linearEquiv_comp (Submonoid.powers g) _ hloc eApp_R.symm
  let eLoc : LocalizedModule.Away g Γ(M, ⊤) ≃ₗ[Localization.Away g] Γ(M.restrict ψ, ⊤) :=
    (IsLocalizedModule.iso (Submonoid.powers g)
      (eApp_R.symm.toLinearMap.comp
        (((AlgebraicGeometry.modulesSpecToSheaf.obj M).obj.map
          (specBasicOpen g).leTop.op).hom))).extendScalarsOfIsLocalization
      (Submonoid.powers g) (Localization.Away g)
  exact Module.Finite.equiv eLoc.symm

lemma module_finite_sections_of_isFinitePresentation {X : Scheme.{0}} [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsFinitePresentation] (V : X.affineOpens) :
    Module.Finite Γ(X, V.1) Γ(F, V.1) := by
  let hV : IsAffineOpen V.1 := V.2
  let R : CommRingCat.{0} := Γ(X, V.1)
  let M : (Spec R).Modules := F.restrict hV.fromSpec
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData F
  have _ : F.IsQuasicoherent := ⟨⟨σ⟩⟩
  let S_cov : Set R :=
    { g : R | ∃ i : σ.I, (PrimeSpectrum.basicOpen g : (Spec R).Opens) ≤ hV.fromSpec ⁻¹ᵁ σ.X i }
  have hS_span : Ideal.span S_cov = ⊤ := by
    by_contra hne
    obtain ⟨m, hm_max, hS_le⟩ := Ideal.exists_le_maximal (Ideal.span S_cov) hne
    let x : Spec R := ⟨m, hm_max.isPrime⟩
    have hx_cov : hV.fromSpec x ∈ ⨆ i : σ.I, σ.X i := by
      have hcov : TopologicalSpace.IsOpenCover σ.X := (Opens.coversTop_iff _ _).mp σ.coversTop
      rw [hcov.iSup_eq_top]
      trivial
    rw [TopologicalSpace.Opens.mem_iSup] at hx_cov
    obtain ⟨i, hi⟩ := hx_cov
    have hx_pre : x ∈ hV.fromSpec ⁻¹ᵁ σ.X i := hi
    obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hgx, hg_le⟩ :=
      PrimeSpectrum.isBasis_basic_opens.mem_nhds_iff.mp
        ((hV.fromSpec ⁻¹ᵁ σ.X i).isOpen.mem_nhds hx_pre)
    exact hgx (hS_le (Ideal.subset_span ⟨i, hg_le⟩))
  have hloc_fin : ∀ g : S_cov,
      Module.Finite (Localization.Away g.1) (LocalizedModule.Away g.1 Γ(M, ⊤)) := by
    intro ⟨g, i, hgi⟩
    have _ : (σ.presentation i).IsFinite := hσ.isFinite_presentation i
    let a : R ⟶ CommRingCat.of (Localization.Away g) :=
      CommRingCat.ofHom (algebraMap R (Localization.Away g))
    exact module_finite_spec_restrict_away hV g (CommRingCat.of (Localization.Away g)) a
      (by ext x; simp [a]) (RingEquiv.refl _) (fun _ => rfl)
      (σ.X i) (σ.presentation i).generators hgi
  have _ : Module.Finite R Γ(M, ⊤) := Module.Finite.of_localizationSpan S_cov hS_span hloc_fin
  exact Module.Finite.equiv (restrictFromSpecΓEquiv F hV)

/-! ### Scheme Lemma 2: Canonical local equivalences between affine neighborhoods of a point -/

/-- Canonical ring isomorphism `Localization.AtPrime P ≃+* X.presheaf.stalk y` for `y ∈ V`. -/
noncomputable def stalkRingEquiv {X : Scheme.{0}} {V : X.Opens} (hV : IsAffineOpen V)
    (y : X) (hy : y ∈ V) :
    Localization.AtPrime (hV.primeIdealOf ⟨y, hy⟩).asIdeal ≃+* X.presheaf.stalk y :=
  letI : Algebra Γ(X, V) (X.presheaf.stalk y) := X.presheaf.algebra_section_stalk ⟨y, hy⟩
  haveI : IsLocalization.AtPrime (X.presheaf.stalk y) (hV.primeIdealOf ⟨y, hy⟩).asIdeal :=
    hV.isLocalization_stalk ⟨y, hy⟩
  (IsLocalization.algEquiv (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
    (Localization.AtPrime (hV.primeIdealOf ⟨y, hy⟩).asIdeal) (X.presheaf.stalk y)).toRingEquiv

lemma stalkRingEquiv_algebraMap {X : Scheme.{0}} {V : X.Opens} (hV : IsAffineOpen V)
    (y : X) (hy : y ∈ V) (b : Γ(X, V)) :
    stalkRingEquiv hV y hy (algebraMap Γ(X, V) _ b) = X.presheaf.germ V y hy b := by
  let _ : Algebra Γ(X, V) (X.presheaf.stalk y) := X.presheaf.algebra_section_stalk ⟨y, hy⟩
  have _ : IsLocalization.AtPrime (X.presheaf.stalk y) (hV.primeIdealOf ⟨y, hy⟩).asIdeal :=
    hV.isLocalization_stalk ⟨y, hy⟩
  exact AlgEquiv.commutes
    (IsLocalization.algEquiv (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
      (Localization.AtPrime (hV.primeIdealOf ⟨y, hy⟩).asIdeal) (X.presheaf.stalk y)) b

lemma stalkRingEquiv_comp_localRingHom {X Y : Scheme.{0}} (π : X ⟶ Y)
    {W : Y.Opens} (hW : IsAffineOpen W) {V : X.Opens} (hV : IsAffineOpen V)
    (hVW : V ≤ π ⁻¹ᵁ W) (y : X) (hy : y ∈ V) :
    let hyW : π y ∈ W := hVW hy
    let p := (hW.primeIdealOf ⟨π y, hyW⟩).asIdeal
    let P := (hV.primeIdealOf ⟨y, hy⟩).asIdeal
    let hcomap : p = P.comap (π.appLE W V hVW).hom :=
      (congrArg PrimeSpectrum.asIdeal
        (IsAffineOpen.comap_primeIdealOf_appLE W hW V hV hVW hy)).symm
    (stalkRingEquiv hV y hy).toRingHom.comp
        (Localization.localRingHom p P (π.appLE W V hVW).hom hcomap) =
      (π.stalkMap y).hom.comp (stalkRingEquiv hW (π y) hyW).toRingHom := by
  intro hyW p P hcomap
  apply IsLocalization.ringHom_ext p.primeCompl
  ext a
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    Localization.localRingHom_to_map]
  rw [stalkRingEquiv_algebraMap hV y hy, stalkRingEquiv_algebraMap hW (π y) hyW]
  change X.presheaf.germ V y hy (X.presheaf.map (homOfLE hVW).op (π.app W a)) =
    π.stalkMap y (Y.presheaf.germ W (π y) hyW a)
  rw [TopCat.Presheaf.germ_res_apply]
  exact (π.germ_stalkMap_apply W y hyW a).symm

/-- Pure commutative-algebra heart of `localizedBasicOpenEquiv`: avoids all `CommRingCat` unfolding
and constructs the equivalence directly via `AddEquiv.ofBijective` (zero `whnf` overhead). -/
lemma localized_away_atPrime_equiv {B B' M M' : Type*} [CommRing B] [CommRing B'] [Algebra B B']
    [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module B' M'] [Module B M']
    [IsScalarTower B B' M'] (g : B) [IsLocalization.Away g B']
    (res : M →ₗ[B] M') [IsLocalizedModule (Submonoid.powers g) res]
    (P : Ideal B) [P.IsPrime] (P' : Ideal B') [P'.IsPrime]
    (hgP : g ∉ P) (eR : Localization.AtPrime P ≃+* Localization.AtPrime P')
    (heR : ∀ b : B, eR (algebraMap B (Localization.AtPrime P) b) =
      algebraMap B' (Localization.AtPrime P') (algebraMap B B' b)) :
    ∃ eM : (Localization.AtPrime P ⊗[B] M) ≃+ (Localization.AtPrime P' ⊗[B'] M'),
      ∀ (w : Localization.AtPrime P) (x : Localization.AtPrime P ⊗[B] M),
        eM (w • x) = eR w • eM x := by
  -- Forward map `φ₀ : B_P ⊗[B] M →ₗ[B] B'_{P'} ⊗[B'] M'` sending `z ⊗ₜ m ↦ eR z ⊗ₜ res m`.
  let φ_bil : Localization.AtPrime P →ₗ[B] M →ₗ[B] (Localization.AtPrime P' ⊗[B'] M') :=
    { toFun := fun z =>
        { toFun := fun m => eR z ⊗ₜ[B'] res m
          map_add' := fun m₁ m₂ => by rw [map_add, TensorProduct.tmul_add]
          map_smul' := fun b m => by
            change eR z ⊗ₜ[B'] res (b • m) = (b • eR z) ⊗ₜ[B'] res m
            rw [res.map_smul, ← IsScalarTower.algebraMap_smul B' b (res m),
              ← TensorProduct.smul_tmul, ← IsScalarTower.algebraMap_smul B' b (eR z)] }
      map_add' := fun z₁ z₂ => LinearMap.ext fun m => by
        dsimp; rw [map_add, TensorProduct.add_tmul]
      map_smul' := fun b z => LinearMap.ext fun m => by
        change eR (b • z) ⊗ₜ[B'] res m = (b • eR z) ⊗ₜ[B'] res m
        rw [Algebra.smul_def, map_mul, heR, ← IsScalarTower.algebraMap_smul B' b (eR z),
          Algebra.smul_def] }
  let φ₀ := TensorProduct.lift φ_bil
  have hφ_tmul : ∀ (z : Localization.AtPrime P) (m : M),
      φ₀ (z ⊗ₜ[B] m) = eR z ⊗ₜ[B'] res m := fun _ _ => rfl
  have hφ_smul : ∀ (w : Localization.AtPrime P) (x : Localization.AtPrime P ⊗[B] M),
      φ₀ (w • x) = eR w • φ₀ x := by
    intro w x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]
    | tmul z m =>
      change φ₀ ((w * z) ⊗ₜ[B] m) = eR w • φ₀ (z ⊗ₜ[B] m)
      rw [hφ_tmul, hφ_tmul, map_mul]; rfl
  have hsurj : Function.Surjective φ₀ := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero φ₀⟩
    | add y₁ y₂ h₁ h₂ =>
      obtain ⟨x₁, rfl⟩ := h₁
      obtain ⟨x₂, rfl⟩ := h₂
      exact ⟨x₁ + x₂, map_add φ₀ x₁ x₂⟩
    | tmul z' m' =>
      obtain ⟨⟨m, ⟨_, ⟨n, rfl⟩⟩⟩, hm'⟩ := IsLocalizedModule.surj (Submonoid.powers g) res m'
      have hu : IsUnit (algebraMap B (Localization.AtPrime P) (g ^ n)) :=
        IsLocalization.map_units (Localization.AtPrime P) ⟨g ^ n, P.primeCompl.pow_mem hgP n⟩
      obtain ⟨u, hu_eq⟩ := hu
      refine ⟨(eR.symm z' * (↑u⁻¹ : Localization.AtPrime P)) ⊗ₜ[B] m, ?_⟩
      rw [hφ_tmul, map_mul, eR.apply_symm_apply]
      have hgn : res m = algebraMap B B' (g ^ n) • m' := by
        have hm'' : g ^ n • m' = res m := hm'
        rw [← hm'', IsScalarTower.algebraMap_smul]
      rw [hgn, ← TensorProduct.smul_tmul, Algebra.smul_def, ← heR, ← hu_eq]
      congr 1
      calc eR (↑u : Localization.AtPrime P) * (z' * eR (↑u⁻¹ : Localization.AtPrime P))
          = z' * eR ((↑u : Localization.AtPrime P) * (↑u⁻¹ : Localization.AtPrime P)) := by
              rw [map_mul]; ring
        _ = z' := by rw [Units.mul_inv, map_one, mul_one]
  have hinj : Function.Injective φ₀ := by
    intro x₁ x₂ h12
    have h0 : φ₀ (x₁ - x₂) = 0 := by rw [map_sub, h12, sub_self]
    suffices x₁ - x₂ = 0 from sub_eq_zero.mp this
    set x := x₁ - x₂
    -- Clear denominators of `x ∈ B_P ⊗[B] M`: `∃ s ∉ P, ∃ m, algebraMap s • x = 1 ⊗ₜ m`.
    have hcl : ∀ t : Localization.AtPrime P ⊗[B] M,
        ∃ s : B, s ∉ P ∧ ∃ m : M,
          algebraMap B (Localization.AtPrime P) s • t = (1 : _) ⊗ₜ[B] m := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨1, P.primeCompl.one_mem, 0, by simp⟩
      | add t₁ t₂ h₁ h₂ =>
        obtain ⟨s₁, hs₁, m₁, hm₁⟩ := h₁
        obtain ⟨s₂, hs₂, m₂, hm₂⟩ := h₂
        refine ⟨s₁ * s₂, P.primeCompl.mul_mem hs₁ hs₂, s₂ • m₁ + s₁ • m₂, ?_⟩
        rw [map_mul, smul_add]
        have hL : (algebraMap B (Localization.AtPrime P) s₁ *
            algebraMap B (Localization.AtPrime P) s₂) • t₁ =
            (1 : Localization.AtPrime P) ⊗ₜ[B] (s₂ • m₁) := by
          rw [mul_comm, mul_smul, hm₁]
          change (algebraMap B (Localization.AtPrime P) s₂ * 1) ⊗ₜ[B] m₁ = _
          rw [← Algebra.smul_def, TensorProduct.smul_tmul]
        have hR : (algebraMap B (Localization.AtPrime P) s₁ *
            algebraMap B (Localization.AtPrime P) s₂) • t₂ =
            (1 : Localization.AtPrime P) ⊗ₜ[B] (s₁ • m₂) := by
          rw [mul_smul, hm₂]
          change (algebraMap B (Localization.AtPrime P) s₁ * 1) ⊗ₜ[B] m₂ = _
          rw [← Algebra.smul_def, TensorProduct.smul_tmul]
        rw [hL, hR, TensorProduct.tmul_add]
      | tmul z m =>
        induction z using Localization.induction_on with
        | H pair =>
          rcases pair with ⟨b, s⟩
          refine ⟨s.1, s.2, b • m, ?_⟩
          change (algebraMap B _ s.1 * Localization.mk b s) ⊗ₜ[B] m = (1 : _) ⊗ₜ[B] (b • m)
          rw [mul_comm, Localization.mk_eq_mk', IsLocalization.mk'_spec,
            ← mul_one (algebraMap B _ b),
            ← Algebra.smul_def, TensorProduct.smul_tmul]
    obtain ⟨s, hs, m, hm⟩ := hcl x
    have htmul0 : (1 : Localization.AtPrime P') ⊗ₜ[B'] res m = 0 := by
      have := hφ_smul (algebraMap B _ s) x
      rw [hm, h0, smul_zero, hφ_tmul, map_one] at this
      exact this
    have hloc' : IsLocalizedModule P'.primeCompl
        (TensorProduct.mk B' (Localization.AtPrime P') M' 1) := inferInstance
    obtain ⟨⟨t', ht'⟩, ht'0⟩ := (IsLocalizedModule.eq_zero_iff P'.primeCompl
      (TensorProduct.mk B' (Localization.AtPrime P') M' 1)).mp htmul0
    obtain ⟨⟨c, ⟨_, ⟨k, rfl⟩⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers g) t'
    have hc_not_P : c ∉ P := by
      intro hcP
      have hmul_in : t' * algebraMap B B' (g ^ k) ∈ P' := by
        have hmem : algebraMap B (Localization.AtPrime P) c ∈
            IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
          (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P c).mpr hcP
        have hmem' : eR (algebraMap B (Localization.AtPrime P) c) ∈
            IsLocalRing.maximalIdeal (Localization.AtPrime P') := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem ⊢
          intro hu
          exact hmem (by simpa using hu.map eR.symm)
        rw [heR] at hmem'
        have hcP' : algebraMap B B' c ∈ P' :=
          (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P' (algebraMap B B' c)).mp hmem'
        exact hc.symm ▸ hcP'
      have hgk_not_P' : algebraMap B B' (g ^ k) ∉ P' := by
        intro hgkP'
        have hmem' : algebraMap B' (Localization.AtPrime P') (algebraMap B B' (g ^ k)) ∈
            IsLocalRing.maximalIdeal (Localization.AtPrime P') :=
          (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P' _).mpr hgkP'
        rw [← heR] at hmem'
        have hunit : IsUnit (eR (algebraMap B (Localization.AtPrime P) (g ^ k))) :=
          (IsLocalization.map_units (Localization.AtPrime P)
            ⟨g ^ k, P.primeCompl.pow_mem hgP k⟩).map eR
        exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
          ((IsLocalRing.maximalIdeal _).eq_top_of_isUnit_mem hmem' hunit)
      exact ht' ((‹P'.IsPrime›.mem_or_mem hmul_in).resolve_right hgk_not_P')
    have hres0 : res (c • m) = 0 := by
      have ht'0' : t' • res m = 0 := ht'0
      have hc' : t' * algebraMap B B' (g ^ k) = algebraMap B B' c := hc
      rw [res.map_smul, ← IsScalarTower.algebraMap_smul B' c (res m), ← hc', mul_comm, mul_smul,
        ht'0', smul_zero]
    obtain ⟨⟨_, ⟨j, rfl⟩⟩, hj0⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers g) res).mp hres0
    have hj0' : g ^ j • (c • m) = 0 := hj0
    have hunit_tot : IsUnit (algebraMap B (Localization.AtPrime P) (g ^ j * c * s)) :=
      IsLocalization.map_units (Localization.AtPrime P)
        ⟨g ^ j * c * s, P.primeCompl.mul_mem (P.primeCompl.mul_mem
          (P.primeCompl.pow_mem hgP j) hc_not_P) hs⟩
    obtain ⟨u, hu⟩ := hunit_tot
    have hux : (u : Localization.AtPrime P) • x = 0 := by
      rw [hu, map_mul, map_mul, mul_smul, mul_smul, hm]
      change (algebraMap B _ (g ^ j) * (algebraMap B _ c * 1)) ⊗ₜ[B] m = 0
      rw [mul_one, ← map_mul, ← mul_one (algebraMap B _ (g ^ j * c)), ← Algebra.smul_def,
        TensorProduct.smul_tmul, mul_smul, hj0', TensorProduct.tmul_zero]
    have := congrArg (fun t => (↑u⁻¹ : Localization.AtPrime P) • t) hux
    simpa only [← mul_smul, Units.inv_mul, one_smul, smul_zero] using this
  exact ⟨AddEquiv.ofBijective φ₀.toAddMonoidHom ⟨hinj, hsurj⟩, hφ_smul⟩

/-- Local module equivalence across a basic open `U = X.basicOpen g ≤ V` containing `y`. -/
lemma localizedBasicOpenEquiv {X : Scheme.{0}} (F : X.Modules) [F.IsQuasicoherent]
    {V : X.Opens} (hV : IsAffineOpen V) (g : Γ(X, V)) (y : X) (hy : y ∈ X.basicOpen g) :
    let hU : IsAffineOpen (X.basicOpen g) := hV.basicOpen g
    let hyV : y ∈ V := X.basicOpen_le g hy
    let eR : Localization.AtPrime (hV.primeIdealOf ⟨y, hyV⟩).asIdeal ≃+*
        Localization.AtPrime (hU.primeIdealOf ⟨y, hy⟩).asIdeal :=
      (stalkRingEquiv hV y hyV).trans (stalkRingEquiv hU y hy).symm
    ∃ eM : (Localization.AtPrime (hV.primeIdealOf ⟨y, hyV⟩).asIdeal ⊗[Γ(X, V)] Γ(F, V)) ≃+
        (Localization.AtPrime (hU.primeIdealOf ⟨y, hy⟩).asIdeal ⊗[Γ(X, X.basicOpen g)]
          Γ(F, X.basicOpen g)),
      ∀ (w : Localization.AtPrime (hV.primeIdealOf ⟨y, hyV⟩).asIdeal)
        (x : Localization.AtPrime (hV.primeIdealOf ⟨y, hyV⟩).asIdeal ⊗[Γ(X, V)] Γ(F, V)),
        eM (w • x) = eR w • eM x := by
  intro hU hyV eR
  let ρ : Γ(X, V) →+* Γ(X, X.basicOpen g) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
  let _ : Algebra Γ(X, V) Γ(X, X.basicOpen g) := ρ.toAlgebra
  let _ : Module Γ(X, V) Γ(F, X.basicOpen g) := Module.compHom Γ(F, X.basicOpen g) ρ
  have _ : IsScalarTower Γ(X, V) Γ(X, X.basicOpen g) Γ(F, X.basicOpen g) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have _ : IsLocalization.Away g Γ(X, X.basicOpen g) := hV.isLocalization_basicOpen g
  let res : Γ(F, V) →ₗ[Γ(X, V)] Γ(F, X.basicOpen g) :=
    { toFun := F.presheaf.map (homOfLE (X.basicOpen_le g)).op
      map_add' := map_add _
      map_smul' := fun r m => by
        dsimp only [RingHom.id_apply]
        exact Scheme.Modules.map_smul F (homOfLE (X.basicOpen_le g)) r m }
  have _ : IsLocalizedModule (Submonoid.powers g) res :=
    isLocalizedModule_basicOpen F hV g
  have heR_alg : ∀ b : Γ(X, V), eR (algebraMap Γ(X, V) _ b) =
      algebraMap Γ(X, X.basicOpen g) _ (algebraMap Γ(X, V) Γ(X, X.basicOpen g) b) := by
    intro b
    change (stalkRingEquiv hU y hy).symm (stalkRingEquiv hV y hyV (algebraMap Γ(X, V) _ b)) = _
    rw [stalkRingEquiv_algebraMap, (stalkRingEquiv hU y hy).symm_apply_eq,
      stalkRingEquiv_algebraMap]
    exact (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (X.basicOpen_le g)) y hy b).symm
  have hgP : g ∉ (hV.primeIdealOf ⟨y, hyV⟩).asIdeal := by
    have hmem : hV.primeIdealOf ⟨y, hyV⟩ ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen g := by
      change hV.fromSpec (hV.primeIdealOf ⟨y, hyV⟩) ∈ X.basicOpen g
      rw [hV.fromSpec_primeIdealOf ⟨y, hyV⟩]
      exact hy
    rw [hV.fromSpec_preimage_basicOpen g] at hmem
    exact hmem
  exact localized_away_atPrime_equiv g res (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
    (hU.primeIdealOf ⟨y, hy⟩).asIdeal hgP eR heR_alg

/-- Given ANY two affine-open pairs `(W₁, V₁)` and `(W₂, V₂)` around `y` with `V_i ≤ π⁻¹(W_i)`,
there exist canonical ring isomorphisms `eA`, `eR` commuting with `Localization.localRingHom`
and an `eR`-semilinear additive equivalence `eM` between the localized sections of `F`. -/
lemma exists_local_equiv_of_affine_pair {X Y : Scheme.{0}} (π : X ⟶ Y) (F : X.Modules)
    [F.IsQuasicoherent] {W₁ W₂ : Y.Opens} (hW₁ : IsAffineOpen W₁) (hW₂ : IsAffineOpen W₂)
    {V₁ V₂ : X.Opens} (hV₁ : IsAffineOpen V₁) (hV₂ : IsAffineOpen V₂)
    (hVW₁ : V₁ ≤ π ⁻¹ᵁ W₁) (hVW₂ : V₂ ≤ π ⁻¹ᵁ W₂) (y : X) (hy₁ : y ∈ V₁) (hy₂ : y ∈ V₂) :
    let hyW₁ : π y ∈ W₁ := hVW₁ hy₁
    let hyW₂ : π y ∈ W₂ := hVW₂ hy₂
    let p₁ := (hW₁.primeIdealOf ⟨π y, hyW₁⟩).asIdeal
    let p₂ := (hW₂.primeIdealOf ⟨π y, hyW₂⟩).asIdeal
    let P₁ := (hV₁.primeIdealOf ⟨y, hy₁⟩).asIdeal
    let P₂ := (hV₂.primeIdealOf ⟨y, hy₂⟩).asIdeal
    let hcomap₁ : p₁ = P₁.comap (π.appLE W₁ V₁ hVW₁).hom :=
      (congrArg PrimeSpectrum.asIdeal
        (IsAffineOpen.comap_primeIdealOf_appLE W₁ hW₁ V₁ hV₁ hVW₁ hy₁)).symm
    let hcomap₂ : p₂ = P₂.comap (π.appLE W₂ V₂ hVW₂).hom :=
      (congrArg PrimeSpectrum.asIdeal
        (IsAffineOpen.comap_primeIdealOf_appLE W₂ hW₂ V₂ hV₂ hVW₂ hy₂)).symm
    ∃ (eA : Localization.AtPrime p₁ ≃+* Localization.AtPrime p₂)
      (eR : Localization.AtPrime P₁ ≃+* Localization.AtPrime P₂)
      (eM : (Localization.AtPrime P₁ ⊗[Γ(X, V₁)] Γ(F, V₁)) ≃+
        (Localization.AtPrime P₂ ⊗[Γ(X, V₂)] Γ(F, V₂))),
      (∀ (w : Localization.AtPrime P₁) (x : Localization.AtPrime P₁ ⊗[Γ(X, V₁)] Γ(F, V₁)),
        eM (w • x) = eR w • eM x) ∧
      eR.toRingHom.comp (Localization.localRingHom p₁ P₁ (π.appLE W₁ V₁ hVW₁).hom hcomap₁) =
        (Localization.localRingHom p₂ P₂ (π.appLE W₂ V₂ hVW₂).hom hcomap₂).comp eA.toRingHom := by
  intro hyW₁ hyW₂ p₁ p₂ P₁ P₂ hcomap₁ hcomap₂
  obtain ⟨g₁, g₂, hUeq, hyU₁⟩ :=
    AlgebraicGeometry.exists_basicOpen_le_affine_inter hV₁ hV₂ y ⟨hy₁, hy₂⟩
  have hyU₂ : y ∈ X.basicOpen g₂ := hUeq ▸ hyU₁
  let eA : Localization.AtPrime p₁ ≃+* Localization.AtPrime p₂ :=
    (stalkRingEquiv hW₁ (π y) hyW₁).trans (stalkRingEquiv hW₂ (π y) hyW₂).symm
  let eR : Localization.AtPrime P₁ ≃+* Localization.AtPrime P₂ :=
    (stalkRingEquiv hV₁ y hy₁).trans (stalkRingEquiv hV₂ y hy₂).symm
  let hU₁ : IsAffineOpen (X.basicOpen g₁) := hV₁.basicOpen g₁
  let hU₂ : IsAffineOpen (X.basicOpen g₂) := hV₂.basicOpen g₂
  obtain ⟨eM₁, heM₁⟩ := localizedBasicOpenEquiv F hV₁ g₁ y hyU₁
  obtain ⟨eM₂, heM₂⟩ := localizedBasicOpenEquiv F hV₂ g₂ y hyU₂
  have hM : ∃ eM : (Localization.AtPrime P₁ ⊗[Γ(X, V₁)] Γ(F, V₁)) ≃+
      (Localization.AtPrime P₂ ⊗[Γ(X, V₂)] Γ(F, V₂)),
      ∀ w x, eM (w • x) = eR w • eM x := by
    have hcomp :
        ∀ (U₁ U₂ : X.Opens) (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
          (hEq : U₁ = U₂) (hy₁' : y ∈ U₁) (hy₂' : y ∈ U₂)
          (m₁ : (Localization.AtPrime P₁ ⊗[Γ(X, V₁)] Γ(F, V₁)) ≃+
            (Localization.AtPrime (hU₁.primeIdealOf ⟨y, hy₁'⟩).asIdeal ⊗[Γ(X, U₁)] Γ(F, U₁)))
          (hm₁ : ∀ w x, m₁ (w • x) =
            ((stalkRingEquiv hV₁ y hy₁).trans (stalkRingEquiv hU₁ y hy₁').symm) w • m₁ x)
          (m₂ : (Localization.AtPrime P₂ ⊗[Γ(X, V₂)] Γ(F, V₂)) ≃+
            (Localization.AtPrime (hU₂.primeIdealOf ⟨y, hy₂'⟩).asIdeal ⊗[Γ(X, U₂)] Γ(F, U₂)))
          (hm₂ : ∀ w x, m₂ (w • x) =
            ((stalkRingEquiv hV₂ y hy₂).trans (stalkRingEquiv hU₂ y hy₂').symm) w • m₂ x),
          ∃ eM : (Localization.AtPrime P₁ ⊗[Γ(X, V₁)] Γ(F, V₁)) ≃+
            (Localization.AtPrime P₂ ⊗[Γ(X, V₂)] Γ(F, V₂)),
            ∀ w x, eM (w • x) = eR w • eM x := by
      rintro U _ hU₁ hU₂ rfl hy₁' hy₂' m₁ hm₁ m₂ hm₂
      refine ⟨m₁.trans m₂.symm, fun w x => ?_⟩
      dsimp only [AddEquiv.trans_apply]
      rw [hm₁ w x]
      apply m₂.injective
      rw [m₂.apply_symm_apply, hm₂ (eR w) (m₂.symm (m₁ x)), m₂.apply_symm_apply]
      congr 1
      simp [eR, RingEquiv.trans_apply]
    exact hcomp _ _ hU₁ hU₂ hUeq hyU₁ hyU₂ eM₁ heM₁ eM₂ heM₂
  obtain ⟨eM, heM⟩ := hM
  refine ⟨eA, eR, eM, heM, ?_⟩
  ext x
  have h1 := RingHom.congr_fun (stalkRingEquiv_comp_localRingHom π hW₁ hV₁ hVW₁ y hy₁) x
  have h2 := RingHom.congr_fun (stalkRingEquiv_comp_localRingHom π hW₂ hV₂ hVW₂ y hy₂) (eA x)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at h1 h2 ⊢
  change (stalkRingEquiv hV₂ y hy₂).symm
      (stalkRingEquiv hV₁ y hy₁
        (Localization.localRingHom p₁ P₁ (π.appLE W₁ V₁ hVW₁).hom hcomap₁ x)) = _
  rw [h1, (stalkRingEquiv hV₂ y hy₂).symm_apply_eq, h2]
  simp [eA]

end MO230280Scheme

/-! ### Part 7: Global Scheme Assembly and Final Proof -/

namespace MO230280Final

open CategoryTheory Limits AlgebraicGeometry TensorProduct OMA.S_mo_230280 MO230280 MO230280Scheme

/-- Abstract quotient ring equivalence induced by `eR : R₁ ≃+* R₂` matching ideals `I₁` and `I₂`. -/
noncomputable def quotRingEquivOfMap {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (eR : R₁ ≃+* R₂) (I₁ : Ideal R₁) (I₂ : Ideal R₂)
    (h12 : ∀ r ∈ I₁, eR r ∈ I₂) (h21 : ∀ r ∈ I₂, eR.symm r ∈ I₁) :
    (R₁ ⧸ I₁) ≃+* (R₂ ⧸ I₂) :=
  let toS : (R₁ ⧸ I₁) →+* (R₂ ⧸ I₂) :=
    Ideal.Quotient.lift I₁ ((Ideal.Quotient.mk I₂).comp eR.toRingHom) fun r hr => by
      rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        Ideal.Quotient.eq_zero_iff_mem]
      exact h12 r hr
  let invS : (R₂ ⧸ I₂) →+* (R₁ ⧸ I₁) :=
    Ideal.Quotient.lift I₂ ((Ideal.Quotient.mk I₁).comp eR.symm.toRingHom) fun r hr => by
      rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        Ideal.Quotient.eq_zero_iff_mem]
      exact h21 r hr
  { toFun := toS
    invFun := invS
    left_inv := fun x => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk I₁ (eR.symm (eR r)) = Ideal.Quotient.mk I₁ r
      rw [eR.symm_apply_apply]
    right_inv := fun x => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk I₂ (eR (eR.symm r)) = Ideal.Quotient.mk I₂ r
      rw [eR.apply_symm_apply]
    map_mul' := toS.map_mul
    map_add' := toS.map_add }

lemma quotRingEquivOfMap_mk {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (eR : R₁ ≃+* R₂) (I₁ : Ideal R₁) (I₂ : Ideal R₂)
    (h12 : ∀ r ∈ I₁, eR r ∈ I₂) (h21 : ∀ r ∈ I₂, eR.symm r ∈ I₁) (r : R₁) :
    quotRingEquivOfMap eR I₁ I₂ h12 h21 (Ideal.Quotient.mk I₁ r) = Ideal.Quotient.mk I₂ (eR r) :=
  rfl

/-- Abstract residue-field ring equivalence induced by a ring equivalence of local rings. -/
noncomputable def residueFieldEquivOfRingEquiv {R₁ R₂ : Type*} [CommRing R₁] [IsLocalRing R₁]
    [CommRing R₂] [IsLocalRing R₂] (e : R₁ ≃+* R₂) :
    IsLocalRing.ResidueField R₁ ≃+* IsLocalRing.ResidueField R₂ :=
  quotRingEquivOfMap e (IsLocalRing.maximalIdeal R₁) (IsLocalRing.maximalIdeal R₂)
    (fun x hx => by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
      intro hu; exact hx (by simpa using hu.map e.symm))
    (fun x hx => by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
      intro hu; exact hx (by simpa using hu.map e))

lemma residueFieldEquivOfRingEquiv_residue {R₁ R₂ : Type*} [CommRing R₁] [IsLocalRing R₁]
    [CommRing R₂] [IsLocalRing R₂] (e : R₁ ≃+* R₂) (x : R₁) :
    residueFieldEquivOfRingEquiv e (IsLocalRing.residue R₁ x) = IsLocalRing.residue R₂ (e x) :=
  rfl

/-- Canonical ring equivalence between the residue field of `Localization.AtPrime p` and
`T.residueField u` at `u ∈ W` for an affine open `W` of `T`, compatible with `T.evaluation`. -/
lemma residueFieldEquivOfAffine {T : Scheme.{0}} {W : T.Opens} (hW : IsAffineOpen W)
    (u : T) (hu : u ∈ W) :
    let p := hW.primeIdealOf ⟨u, hu⟩
    let _ : Algebra Γ(T, W) (T.residueField u) := (T.evaluation W u hu).hom.toAlgebra
    ∃ eK : IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal) ≃+* T.residueField u,
      ∀ a : Γ(T, W),
        algebraMap Γ(T, W) (T.residueField u) a =
          eK (IsLocalRing.residue _ (algebraMap Γ(T, W) (Localization.AtPrime p.asIdeal) a)) := by
  intro p _
  let eStalk : Localization.AtPrime p.asIdeal ≃+* T.presheaf.stalk u := stalkRingEquiv hW u hu
  refine ⟨residueFieldEquivOfRingEquiv eStalk, fun a => ?_⟩
  exact (congrArg (IsLocalRing.residue (T.presheaf.stalk u))
    (stalkRingEquiv_algebraMap hW u hu a)).symm.trans
    (residueFieldEquivOfRingEquiv_residue eStalk _).symm

/-- Abstract transport of `dualBaseChange R (R ⧸ m_A R) M` along a commuting pair of local ring
equivalences `eA`, `eR` and an `eR`-semilinear additive equivalence `eM`. -/
lemma dualBaseChange_quot_iff_of_local_equiv {A₁ A₂ R₁ R₂ M₁ M₂ : Type*}
    [CommRing A₁] [IsLocalRing A₁] [CommRing A₂] [IsLocalRing A₂]
    [CommRing R₁] [CommRing R₂] [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂]
    (eA : A₁ ≃+* A₂) (eR : R₁ ≃+* R₂) (loc₁ : A₁ →+* R₁) (loc₂ : A₂ →+* R₂)
    (hcomm : eR.toRingHom.comp loc₁ = loc₂.comp eA.toRingHom)
    (eM : M₁ ≃+ M₂) (heM : ∀ (r : R₁) (m : M₁), eM (r • m) = eR r • eM m) :
    (Function.Surjective (dualBaseChange R₁ (R₁ ⧸ (IsLocalRing.maximalIdeal A₁).map loc₁) M₁) ↔
      Function.Surjective (dualBaseChange R₂ (R₂ ⧸ (IsLocalRing.maximalIdeal A₂).map loc₂) M₂)) ∧
    (Function.Bijective (dualBaseChange R₁ (R₁ ⧸ (IsLocalRing.maximalIdeal A₁).map loc₁) M₁) ↔
      Function.Bijective (dualBaseChange R₂ (R₂ ⧸ (IsLocalRing.maximalIdeal A₂).map loc₂) M₂)) := by
  let I₁ : Ideal R₁ := (IsLocalRing.maximalIdeal A₁).map loc₁
  let I₂ : Ideal R₂ := (IsLocalRing.maximalIdeal A₂).map loc₂
  have hmap₁₂ : ∀ r ∈ I₁, eR r ∈ I₂ := by
    intro r hr
    refine Submodule.span_induction (p := fun r _ => eR r ∈ I₂) ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨a, ha, rfl⟩
      have hcomm_a : eR (loc₁ a) = loc₂ (eA a) := RingHom.congr_fun hcomm a
      rw [hcomm_a]
      refine Ideal.mem_map_of_mem loc₂ ?_
      change a ∈ IsLocalRing.maximalIdeal A₁ at ha
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
      intro hu; exact ha (by simpa using hu.map eA.symm)
    · rw [map_zero]; exact I₂.zero_mem
    · intro r₁ r₂ _ _ h₁ h₂; rw [map_add]; exact I₂.add_mem h₁ h₂
    · intro b r₁ _ h₁; rw [smul_eq_mul, map_mul]; exact I₂.mul_mem_left _ h₁
  have hmap₂₁ : ∀ r ∈ I₂, eR.symm r ∈ I₁ := by
    intro r hr
    refine Submodule.span_induction (p := fun r _ => eR.symm r ∈ I₁) ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨a, ha, rfl⟩
      have hcomm_a : eR.symm (loc₂ a) = loc₁ (eA.symm a) := by
        apply eR.injective
        rw [eR.apply_symm_apply]
        have := RingHom.congr_fun hcomm (eA.symm a)
        simpa using this.symm
      rw [hcomm_a]
      refine Ideal.mem_map_of_mem loc₁ ?_
      change a ∈ IsLocalRing.maximalIdeal A₂ at ha
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
      intro hu; exact ha (by simpa using hu.map eA)
    · rw [map_zero]; exact I₁.zero_mem
    · intro r₁ r₂ _ _ h₁ h₂; rw [map_add]; exact I₁.add_mem h₁ h₂
    · intro b r₁ _ h₁; rw [smul_eq_mul, map_mul]; exact I₁.mul_mem_left _ h₁
  let eS : (R₁ ⧸ I₁) ≃+* (R₂ ⧸ I₂) := quotRingEquivOfMap eR I₁ I₂ hmap₁₂ hmap₂₁
  exact dualBaseChange_surjective_iff_of_equiv eR eS
    (fun r => quotRingEquivOfMap_mk eR I₁ I₂ hmap₁₂ hmap₂₁ r) eM heM

/-- Tensor specialization of `dualBaseChange_quot_iff_of_local_equiv` avoiding
`TensorProduct.instSMul` vs `TensorProduct.leftModule` kernel unfolding on scheme modules. -/
lemma dualBaseChange_quot_iff_of_local_equiv_tensor {A₁ A₂ B₁ B₂ R₁ R₂ N₁ N₂ : Type*}
    [CommRing A₁] [IsLocalRing A₁] [CommRing A₂] [IsLocalRing A₂]
    [CommRing B₁] [CommRing B₂] [CommRing R₁] [CommRing R₂]
    [Algebra B₁ R₁] [Algebra B₂ R₂]
    [AddCommGroup N₁] [Module B₁ N₁] [AddCommGroup N₂] [Module B₂ N₂]
    (eA : A₁ ≃+* A₂) (eR : R₁ ≃+* R₂) (loc₁ : A₁ →+* R₁) (loc₂ : A₂ →+* R₂)
    (hcomm : eR.toRingHom.comp loc₁ = loc₂.comp eA.toRingHom)
    (eM : (R₁ ⊗[B₁] N₁) ≃+ (R₂ ⊗[B₂] N₂))
    (heM : ∀ (r : R₁) (m : R₁ ⊗[B₁] N₁), eM (r • m) = eR r • eM m) :
    (Function.Surjective (dualBaseChange R₁ (R₁ ⧸ (IsLocalRing.maximalIdeal A₁).map loc₁)
        (R₁ ⊗[B₁] N₁)) ↔
      Function.Surjective (dualBaseChange R₂ (R₂ ⧸ (IsLocalRing.maximalIdeal A₂).map loc₂)
        (R₂ ⊗[B₂] N₂))) ∧
    (Function.Bijective (dualBaseChange R₁ (R₁ ⧸ (IsLocalRing.maximalIdeal A₁).map loc₁)
        (R₁ ⊗[B₁] N₁)) ↔
      Function.Bijective (dualBaseChange R₂ (R₂ ⧸ (IsLocalRing.maximalIdeal A₂).map loc₂)
        (R₂ ⊗[B₂] N₂))) :=
  dualBaseChange_quot_iff_of_local_equiv eA eR loc₁ loc₂ hcomm eM fun r m => heM r m

/-- Abstract prime-ideal wrapper for `dualBaseChange_quot_iff_of_local_equiv_tensor` avoiding
kernel `whnf` unfolding of `IsAffineOpen.primeIdealOf` and scheme sheaves. -/
lemma dualBaseChange_local_equiv_of_exists {B₁ B₂ A₁_ring A₂_ring N₁ N₂ : Type*}
    [CommRing B₁] [CommRing B₂] [CommRing A₁_ring] [CommRing A₂_ring]
    [AddCommGroup N₁] [Module B₁ N₁] [AddCommGroup N₂] [Module B₂ N₂]
    (f₁ : A₁_ring →+* B₁) (f₂ : A₂_ring →+* B₂)
    (p₁ : Ideal A₁_ring) [p₁.IsPrime] (p₂ : Ideal A₂_ring) [p₂.IsPrime]
    (P₁ : Ideal B₁) [P₁.IsPrime] (P₂ : Ideal B₂) [P₂.IsPrime]
    (hcomap₁ : p₁ = P₁.comap f₁) (hcomap₂ : p₂ = P₂.comap f₂)
    (h : ∃ (eA : Localization.AtPrime p₁ ≃+* Localization.AtPrime p₂)
      (eR : Localization.AtPrime P₁ ≃+* Localization.AtPrime P₂)
      (eM : (Localization.AtPrime P₁ ⊗[B₁] N₁) ≃+ (Localization.AtPrime P₂ ⊗[B₂] N₂)),
      (∀ (w : Localization.AtPrime P₁) (x : Localization.AtPrime P₁ ⊗[B₁] N₁),
        eM (w • x) = eR w • eM x) ∧
      eR.toRingHom.comp (Localization.localRingHom p₁ P₁ f₁ hcomap₁) =
        (Localization.localRingHom p₂ P₂ f₂ hcomap₂).comp eA.toRingHom) :
    let loc₁ := Localization.localRingHom p₁ P₁ f₁ hcomap₁
    let loc₂ := Localization.localRingHom p₂ P₂ f₂ hcomap₂
    (Function.Surjective (dualBaseChange (Localization.AtPrime P₁)
        (Localization.AtPrime P₁ ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime p₁)).map loc₁)
        (Localization.AtPrime P₁ ⊗[B₁] N₁)) ↔
      Function.Surjective (dualBaseChange (Localization.AtPrime P₂)
        (Localization.AtPrime P₂ ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime p₂)).map loc₂)
        (Localization.AtPrime P₂ ⊗[B₂] N₂))) ∧
    (Function.Bijective (dualBaseChange (Localization.AtPrime P₁)
        (Localization.AtPrime P₁ ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime p₁)).map loc₁)
        (Localization.AtPrime P₁ ⊗[B₁] N₁)) ↔
      Function.Bijective (dualBaseChange (Localization.AtPrime P₂)
        (Localization.AtPrime P₂ ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime p₂)).map loc₂)
        (Localization.AtPrime P₂ ⊗[B₂] N₂))) := by
  intro loc₁ loc₂
  obtain ⟨eA, eR, eM, heM, hcomm⟩ := h
  exact dualBaseChange_quot_iff_of_local_equiv_tensor (B₁ := B₁) (B₂ := B₂)
    (N₁ := N₁) (N₂ := N₂) eA eR loc₁ loc₂ hcomm eM heM

/-- Independence of local `dualBaseChange` surjectivity/bijectivity from the choice of affine
open pair `(W, V)` around `y`. -/
lemma dualBaseChange_local_equiv_of_affine_pair {X Y : Scheme.{0}} (π : X ⟶ Y) (F : X.Modules)
    [F.IsQuasicoherent] {W₁ W₂ : Y.Opens} (hW₁ : IsAffineOpen W₁) (hW₂ : IsAffineOpen W₂)
    {V₁ V₂ : X.Opens} (hV₁ : IsAffineOpen V₁) (hV₂ : IsAffineOpen V₂)
    (hVW₁ : V₁ ≤ π ⁻¹ᵁ W₁) (hVW₂ : V₂ ≤ π ⁻¹ᵁ W₂) (y : X) (hy₁ : y ∈ V₁) (hy₂ : y ∈ V₂) :
    let p₁ := (hW₁.primeIdealOf ⟨π y, hVW₁ hy₁⟩).asIdeal
    let p₂ := (hW₂.primeIdealOf ⟨π y, hVW₂ hy₂⟩).asIdeal
    let P₁ := (hV₁.primeIdealOf ⟨y, hy₁⟩).asIdeal
    let P₂ := (hV₂.primeIdealOf ⟨y, hy₂⟩).asIdeal
    let hcomap₁ : p₁ = P₁.comap (π.appLE W₁ V₁ hVW₁).hom :=
      (congrArg PrimeSpectrum.asIdeal
        (IsAffineOpen.comap_primeIdealOf_appLE W₁ hW₁ V₁ hV₁ hVW₁ hy₁)).symm
    let hcomap₂ : p₂ = P₂.comap (π.appLE W₂ V₂ hVW₂).hom :=
      (congrArg PrimeSpectrum.asIdeal
        (IsAffineOpen.comap_primeIdealOf_appLE W₂ hW₂ V₂ hV₂ hVW₂ hy₂)).symm
    let loc₁ := Localization.localRingHom p₁ P₁ (π.appLE W₁ V₁ hVW₁).hom hcomap₁
    let loc₂ := Localization.localRingHom p₂ P₂ (π.appLE W₂ V₂ hVW₂).hom hcomap₂
    (Function.Surjective (dualBaseChange (Localization.AtPrime P₁)
        (Localization.AtPrime P₁ ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime p₁)).map loc₁)
        (Localization.AtPrime P₁ ⊗[Γ(X, V₁)] Γ(F, V₁))) ↔
      Function.Surjective (dualBaseChange (Localization.AtPrime P₂)
        (Localization.AtPrime P₂ ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime p₂)).map loc₂)
        (Localization.AtPrime P₂ ⊗[Γ(X, V₂)] Γ(F, V₂)))) ∧
    (Function.Bijective (dualBaseChange (Localization.AtPrime P₁)
        (Localization.AtPrime P₁ ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime p₁)).map loc₁)
        (Localization.AtPrime P₁ ⊗[Γ(X, V₁)] Γ(F, V₁))) ↔
      Function.Bijective (dualBaseChange (Localization.AtPrime P₂)
        (Localization.AtPrime P₂ ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime p₂)).map loc₂)
        (Localization.AtPrime P₂ ⊗[Γ(X, V₂)] Γ(F, V₂)))) :=
  dualBaseChange_local_equiv_of_exists (π.appLE W₁ V₁ hVW₁).hom (π.appLE W₂ V₂ hVW₂).hom
    _ _ _ _ _ _ (exists_local_equiv_of_affine_pair π F hW₁ hW₂ hV₁ hV₂ hVW₁ hVW₂ y hy₁ hy₂)

/-- Helper: `(Fin r → R') ≃ₗ[R'] (R' ⊗[R] (Fin r → R))`. -/
noncomputable def piFinBaseChangeEquiv (R R' : Type*) [CommRing R] [CommRing R'] [Algebra R R']
    (r : ℕ) : (Fin r → R') ≃ₗ[R'] (R' ⊗[R] (Fin r → R)) :=
  let toL : (Fin r → R') →ₗ[R'] (R' ⊗[R] (Fin r → R)) :=
    { toFun := fun v => ∑ i : Fin r, v i ⊗ₜ[R] Pi.single i (1 : R)
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rfl }
  let invL : (R' ⊗[R] (Fin r → R)) →ₗ[R'] (Fin r → R') :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun z =>
          { toFun := fun w i => z * algebraMap R R' (w i)
            map_add' := fun w₁ w₂ => by ext i; simp [mul_add]
            map_smul' := fun b w => by
              ext i
              dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              rw [map_mul, Algebra.smul_def]
              ring }
        map_add' := fun z₁ z₂ => LinearMap.ext fun w => by ext i; simp [add_mul]
        map_smul' := fun c z => LinearMap.ext fun w => by
          ext i
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply]
          ring }
  LinearEquiv.ofLinearMap toL invL
    (by
      apply TensorProduct.AlgebraTensorModule.ext
      intro z w
      change ∑ i : Fin r, (z * algebraMap R R' (w i)) ⊗ₜ[R] Pi.single i (1 : R) = z ⊗ₜ[R] w
      have hterm : ∀ i : Fin r, (z * algebraMap R R' (w i)) ⊗ₜ[R] Pi.single i (1 : R) =
          z ⊗ₜ[R] (w i • Pi.single i (1 : R)) := fun i => by
        rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul]
      simp_rw [hterm, ← TensorProduct.tmul_sum]
      congr 1
      ext j
      simp [Finset.sum_apply, Pi.single_apply])
    (by
      apply LinearMap.ext
      intro v
      ext j
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toL, LinearMap.coe_mk, AddHom.coe_mk,
        map_sum, Finset.sum_apply]
      change (∑ i : Fin r, v i * algebraMap R R' ((Pi.single i (1 : R) : Fin r → R) j)) = v j
      simp [Pi.single_apply])

/-- On a fixed affine chart `A → B` (`[IsNoetherianRing A]`, `[IsNoetherianRing B]`,
`[Algebra.FiniteType A B]`, `[Module.Flat A B]`, `[Module.Finite B M]`), there is an open set
`U ⊆ PrimeSpectrum B` such that at every `P : PrimeSpectrum B`, local `dualBaseChange` is
surjective ↔ bijective ↔ `P ∈ U`. -/
lemma dualBaseChange_affine_local_open {A B M : Type u} [CommRing A] [IsNoetherianRing A]
    [CommRing B] [IsNoetherianRing B] [Algebra A B] [Algebra.FiniteType A B] [Module.Flat A B]
    [AddCommGroup M] [Module B M] [Module.Finite B M] :
    ∃ U : Set (PrimeSpectrum B), IsOpen U ∧
      ∀ (P : PrimeSpectrum B),
        let p := P.asIdeal.comap (algebraMap A B)
        let loc := Localization.localRingHom p P.asIdeal (algebraMap A B) rfl
        let S_P := Localization.AtPrime P.asIdeal ⧸
          (IsLocalRing.maximalIdeal (Localization.AtPrime p)).map loc
        (Function.Surjective (dualBaseChange (Localization.AtPrime P.asIdeal) S_P
            (Localization.AtPrime P.asIdeal ⊗[B] M)) ↔ P ∈ U) ∧
        (Function.Bijective (dualBaseChange (Localization.AtPrime P.asIdeal) S_P
            (Localization.AtPrime P.asIdeal ⊗[B] M)) ↔ P ∈ U) := by
  have _ : Module.FinitePresentation B M := Module.finitePresentation_of_finite B M
  obtain ⟨n, m, f, g, hf, hfg⟩ := Module.FinitePresentation.exists_fin' B M
  let dT : ((Fin n → B) →ₗ[B] B) →ₗ[B] ((Fin m → B) →ₗ[B] B) := LinearMap.lcomp B B g
  let Q := ((Fin m → B) →ₗ[B] B) ⧸ LinearMap.range dT
  have _ : Module.Finite B ((Fin m → B) →ₗ[B] B) :=
    Module.Finite.equiv (Pi.basisFun B (Fin m)).dualBasis.repr.symm
  have _ : Module.Finite B Q := Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
  refine ⟨FlatLocus A B Q, isOpen_flatLocus, ?_⟩
  intro P p loc S_P
  let _ : Algebra (Localization.AtPrime p) (Localization.AtPrime P.asIdeal) := loc.toAlgebra
  have _ : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime P.asIdeal)) :=
    inferInstance
  have hBP_flat : Module.Flat (Localization.AtPrime p) (Localization.AtPrime P.asIdeal) := by
    have _ : IsScalarTower A (Localization p.primeCompl) (Localization.AtPrime P.asIdeal) :=
      IsScalarTower.of_algebraMap_smul fun a z => by
        rw [Algebra.smul_def, Algebra.smul_def,
          IsScalarTower.algebraMap_apply A B (Localization.AtPrime P.asIdeal)]
        exact congrArg (· * z) (Localization.localRingHom_to_map p P.asIdeal (algebraMap A B) rfl a)
    exact (flat_localization_iff p.primeCompl (M := Localization.AtPrime P.asIdeal)).mpr
      (Module.Flat.trans A B (Localization.AtPrime P.asIdeal))
  let eFn := piFinBaseChangeEquiv B (Localization.AtPrime P.asIdeal) n
  let eFm := piFinBaseChangeEquiv B (Localization.AtPrime P.asIdeal) m
  let fP : (Fin n → Localization.AtPrime P.asIdeal) →ₗ[Localization.AtPrime P.asIdeal]
      (Localization.AtPrime P.asIdeal ⊗[B] M) :=
    (f.baseChange (Localization.AtPrime P.asIdeal)).comp eFn.toLinearMap
  let gP : (Fin m → Localization.AtPrime P.asIdeal) →ₗ[Localization.AtPrime P.asIdeal]
      (Fin n → Localization.AtPrime P.asIdeal) :=
    (eFn.symm.toLinearMap.comp (g.baseChange (Localization.AtPrime P.asIdeal))).comp eFm.toLinearMap
  have hfP : Function.Surjective fP :=
    (LinearMap.lTensor_surjective (Localization.AtPrime P.asIdeal) hf).comp eFn.surjective
  have hfgP : Function.Exact gP fP := by
    have hexB : Function.Exact (g.baseChange (Localization.AtPrime P.asIdeal))
        (f.baseChange (Localization.AtPrime P.asIdeal)) :=
      lTensor_exact (Localization.AtPrime P.asIdeal) hfg hf
    intro v
    constructor
    · intro hv
      have hv' : f.baseChange (Localization.AtPrime P.asIdeal) (eFn v) = 0 := hv
      obtain ⟨w, hw⟩ := (hexB (eFn v)).mp hv'
      refine ⟨eFm.symm w, ?_⟩
      change eFn.symm (g.baseChange _ (eFm (eFm.symm w))) = v
      rw [eFm.apply_symm_apply, hw, eFn.symm_apply_apply]
    · rintro ⟨u, rfl⟩
      change f.baseChange (Localization.AtPrime P.asIdeal)
        (eFn (eFn.symm (g.baseChange (Localization.AtPrime P.asIdeal) (eFm u)))) = 0
      rw [eFn.apply_symm_apply]
      exact (hexB _).mpr ⟨eFm u, rfl⟩
  have hloc_equiv := dualBaseChange_local_equiv_flat (A := Localization.AtPrime p)
    (R := Localization.AtPrime P.asIdeal) (M := Localization.AtPrime P.asIdeal ⊗[B] M)
    fP gP hfP hfgP
  -- Show `(((Fin m → B_P) →ₗ B_P) ⧸ range (lcomp gP)) ≃ₗ[B_P] (B_P ⊗[B] Q)`.
  let eDual (r : ℕ) :
      (Localization.AtPrime P.asIdeal ⊗[B] ((Fin r → B) →ₗ[B] B)) ≃ₗ[Localization.AtPrime P.asIdeal]
        ((Fin r → Localization.AtPrime P.asIdeal) →ₗ[Localization.AtPrime P.asIdeal]
          Localization.AtPrime P.asIdeal) :=
    (LinearEquiv.ofBijective (dualBaseChange B (Localization.AtPrime P.asIdeal) (Fin r → B))
      (dualBaseChange_bijective_of_free (R := B) (S := Localization.AtPrime P.asIdeal) r)).trans
      (LinearEquiv.arrowCongr (piFinBaseChangeEquiv B (Localization.AtPrime P.asIdeal) r).symm
        (LinearEquiv.refl (Localization.AtPrime P.asIdeal) (Localization.AtPrime P.asIdeal)))
  have heDual_comm : ∀ x : Localization.AtPrime P.asIdeal ⊗[B] ((Fin n → B) →ₗ[B] B),
      eDual m (dT.baseChange (Localization.AtPrime P.asIdeal) x) =
        LinearMap.lcomp (Localization.AtPrime P.asIdeal) (Localization.AtPrime P.asIdeal) gP
          (eDual n x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul z φ =>
      apply LinearMap.ext
      intro v
      change dualBaseChange B (Localization.AtPrime P.asIdeal) (Fin m → B) (z ⊗ₜ[B] (φ.comp g))
          (eFm v) =
        dualBaseChange B (Localization.AtPrime P.asIdeal) (Fin n → B) (z ⊗ₜ[B] φ)
          (eFn (eFn.symm (g.baseChange (Localization.AtPrime P.asIdeal) (eFm v))))
      rw [eFn.apply_symm_apply]
      generalize eFm v = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul z' u =>
        rw [LinearMap.baseChange_tmul, dualBaseChange_tmul_tmul, dualBaseChange_tmul_tmul]
        rfl
  let mkQ_P := (LinearMap.range dT).mkQ.baseChange (Localization.AtPrime P.asIdeal)
  have hmkQ_surj : Function.Surjective mkQ_P :=
    LinearMap.lTensor_surjective (Localization.AtPrime P.asIdeal) (Submodule.mkQ_surjective _)
  have hmkQ_ker : LinearMap.ker mkQ_P =
      LinearMap.range (dT.baseChange (Localization.AtPrime P.asIdeal)) := by
    have hex : Function.Exact dT (LinearMap.range dT).mkQ := by
      intro φ
      change (LinearMap.range dT).mkQ φ = 0 ↔ φ ∈ LinearMap.range dT
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hexP := lTensor_exact (Localization.AtPrime P.asIdeal) hex (Submodule.mkQ_surjective _)
    exact Submodule.ext fun z => hexP z
  have hmap_range :
      Submodule.map (eDual m).toLinearMap (LinearMap.ker mkQ_P) =
        LinearMap.range (LinearMap.lcomp (Localization.AtPrime P.asIdeal)
          (Localization.AtPrime P.asIdeal) gP) := by
    rw [hmkQ_ker]
    ext ψ
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨eDual n x, (heDual_comm x).symm⟩
    · rintro ⟨η, rfl⟩
      refine ⟨dT.baseChange (Localization.AtPrime P.asIdeal) ((eDual n).symm η), ⟨_, rfl⟩, ?_⟩
      change eDual m (dT.baseChange (Localization.AtPrime P.asIdeal) ((eDual n).symm η)) = _
      rw [heDual_comm, (eDual n).apply_symm_apply]
  let eQP : (((Fin m → Localization.AtPrime P.asIdeal) →ₗ[Localization.AtPrime P.asIdeal]
        Localization.AtPrime P.asIdeal) ⧸
      (LinearMap.range (LinearMap.lcomp (Localization.AtPrime P.asIdeal)
        (Localization.AtPrime P.asIdeal) gP)).restrictScalars (Localization.AtPrime p))
      ≃ₗ[Localization.AtPrime p]
      (Localization.AtPrime P.asIdeal ⊗[B] Q) :=
    ((Submodule.Quotient.equiv _ _ (eDual m) hmap_range).symm.trans
      (mkQ_P.quotKerEquivOfSurjective hmkQ_surj)).restrictScalars (Localization.AtPrime p)
  have hflat_iff :
      Module.Flat (Localization.AtPrime p)
        (((Fin m → Localization.AtPrime P.asIdeal) →ₗ[Localization.AtPrime P.asIdeal]
            Localization.AtPrime P.asIdeal) ⧸
          (LinearMap.range (LinearMap.lcomp (Localization.AtPrime P.asIdeal)
            (Localization.AtPrime P.asIdeal) gP)).restrictScalars (Localization.AtPrime p)) ↔
        P ∈ FlatLocus A B Q := by
    dsimp only [FlatLocus, Set.mem_ofPred_eq]
    constructor
    · intro h; exact Module.Flat.of_linearEquiv eQP.symm
    · intro h; exact Module.Flat.of_linearEquiv eQP
  exact ⟨hloc_equiv.1.trans hflat_iff, hloc_equiv.2.trans hflat_iff⟩

/-- Clean cast helper for `Function.Surjective` of local `dualBaseChange` along prime equalities. -/
lemma dualBaseChange_local_surj_cast {A B M : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module B M] (f : A →+* B)
    {p₁ p₂ : Ideal A} [p₁.IsPrime] [p₂.IsPrime] {P₁ P₂ : Ideal B} [P₁.IsPrime] [P₂.IsPrime]
    (hp : p₁ = p₂) (hP : P₁ = P₂) (hc₁ : p₁ = P₁.comap f) (hc₂ : p₂ = P₂.comap f)
    (h : Function.Surjective (dualBaseChange (Localization.AtPrime P₁)
      (Localization.AtPrime P₁ ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime p₁)).map
        (Localization.localRingHom p₁ P₁ f hc₁))
      (Localization.AtPrime P₁ ⊗[B] M))) :
    Function.Surjective (dualBaseChange (Localization.AtPrime P₂)
      (Localization.AtPrime P₂ ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime p₂)).map
        (Localization.localRingHom p₂ P₂ f hc₂))
      (Localization.AtPrime P₂ ⊗[B] M)) := by
  subst hp; subst hP; exact h

/-- Clean cast helper for `Function.Bijective` of local `dualBaseChange` along prime equalities. -/
lemma dualBaseChange_local_bij_cast {A B M : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module B M] (f : A →+* B)
    {p₁ p₂ : Ideal A} [p₁.IsPrime] [p₂.IsPrime] {P₁ P₂ : Ideal B} [P₁.IsPrime] [P₂.IsPrime]
    (hp : p₁ = p₂) (hP : P₁ = P₂) (hc₁ : p₁ = P₁.comap f) (hc₂ : p₂ = P₂.comap f)
    (h : Function.Bijective (dualBaseChange (Localization.AtPrime P₁)
      (Localization.AtPrime P₁ ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime p₁)).map
        (Localization.localRingHom p₁ P₁ f hc₁))
      (Localization.AtPrime P₁ ⊗[B] M))) :
    Function.Bijective (dualBaseChange (Localization.AtPrime P₂)
      (Localization.AtPrime P₂ ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime p₂)).map
        (Localization.localRingHom p₂ P₂ f hc₂))
      (Localization.AtPrime P₂ ⊗[B] M)) := by
  subst hp; subst hP; exact h

/-- Global scheme theorem for any flat, locally of finite type, universally closed morphism
`π : X_T ⟶ T` between locally Noetherian schemes and any finitely presented `F : X_T.Modules`. -/
lemma dualBaseChange_open_of_proper_flat {X_T T : Scheme.{0}} [IsLocallyNoetherian T]
    [IsLocallyNoetherian X_T] (π : X_T ⟶ T) [Flat π] [LocallyOfFiniteType π]
    [UniversallyClosed π] (F : X_T.Modules) [F.IsFinitePresentation] (t : T)
    (ht : ∀ (W : T.affineOpens) (hu : t ∈ W.1) (V : X_T.affineOpens) (hVW : V.1 ≤ π ⁻¹ᵁ W.1),
      Function.Surjective
        (@dualBaseChangeAt Γ(T, W.1) Γ(X_T, V.1) (T.residueField t) Γ(F, V.1)
          _ _ _ ((π.appLE W.1 V.1 hVW).hom.toAlgebra)
          ((T.evaluation W.1 t hu).hom.toAlgebra) _ _)) :
    ∃ U : Set T, IsOpen U ∧ t ∈ U ∧
      ∀ u ∈ U, ∀ (W : T.affineOpens) (hu : u ∈ W.1) (V : X_T.affineOpens)
        (hVW : V.1 ≤ π ⁻¹ᵁ W.1),
        Function.Bijective
          (@dualBaseChangeAt Γ(T, W.1) Γ(X_T, V.1) (T.residueField u) Γ(F, V.1)
            _ _ _ ((π.appLE W.1 V.1 hVW).hom.toAlgebra)
            ((T.evaluation W.1 u hu).hom.toAlgebra) _ _) := by
  obtain ⟨σ, _⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData F
  have _ : F.IsQuasicoherent := ⟨⟨σ⟩⟩
  let GoodPoint (y : X_T) : Prop :=
    ∀ (W : T.affineOpens) (V : X_T.affineOpens) (hVW : V.1 ≤ π ⁻¹ᵁ W.1) (hy : y ∈ V.1),
      let hW : IsAffineOpen W.1 := W.2
      let hV : IsAffineOpen V.1 := V.2
      let p := (hW.primeIdealOf ⟨π y, hVW hy⟩).asIdeal
      let P := (hV.primeIdealOf ⟨y, hy⟩).asIdeal
      let hcomap : p = P.comap (π.appLE W.1 V.1 hVW).hom :=
        (congrArg PrimeSpectrum.asIdeal
          (IsAffineOpen.comap_primeIdealOf_appLE W.1 hW V.1 hV hVW hy)).symm
      let loc := Localization.localRingHom p P (π.appLE W.1 V.1 hVW).hom hcomap
      Function.Bijective (dualBaseChange (Localization.AtPrime P)
        (Localization.AtPrime P ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime p)).map loc)
        (Localization.AtPrime P ⊗[Γ(X_T, V.1)] Γ(F, V.1)))
  have hOpenGood : IsOpen { y : X_T | GoodPoint y } := by
    rw [isOpen_iff_forall_mem_open]
    intro y₀ hy₀
    obtain ⟨_, ⟨W, hW_mem, rfl⟩, hπy₀W, _⟩ :=
      T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (π y₀)) isOpen_univ
    let W₀ : T.affineOpens := ⟨W, hW_mem⟩
    have hW₀ : IsAffineOpen W₀.1 := W₀.2
    obtain ⟨_, ⟨V, hV_mem, rfl⟩, hy₀V, hVW₀⟩ :=
      X_T.isBasis_affineOpens.exists_subset_of_mem_open
        (show y₀ ∈ ((π ⁻¹ᵁ W₀.1 : X_T.Opens) : Set X_T) from hπy₀W) (π ⁻¹ᵁ W₀.1).2
    let V₀ : X_T.affineOpens := ⟨V, hV_mem⟩
    have hV₀ : IsAffineOpen V₀.1 := V₀.2
    have hVW : V₀.1 ≤ π ⁻¹ᵁ W₀.1 := hVW₀
    have hy₀V' : y₀ ∈ V₀.1 := hy₀V
    let _ : Algebra Γ(T, W₀.1) Γ(X_T, V₀.1) := (π.appLE W₀.1 V₀.1 hVW).hom.toAlgebra
    have _ : IsNoetherianRing Γ(T, W₀.1) := IsLocallyNoetherian.component_noetherian W₀
    have _ : IsNoetherianRing Γ(X_T, V₀.1) := IsLocallyNoetherian.component_noetherian V₀
    have _ : Algebra.FiniteType Γ(T, W₀.1) Γ(X_T, V₀.1) :=
      LocallyOfFiniteType.finiteType_appLE π hW₀ hV₀ hVW
    have _ : Module.Flat Γ(T, W₀.1) Γ(X_T, V₀.1) := Flat.flat_appLE π hW₀ hV₀ hVW
    have _ : Module.Finite Γ(X_T, V₀.1) Γ(F, V₀.1) :=
      module_finite_sections_of_isFinitePresentation F V₀
    obtain ⟨U_V, hU_V_open, hU_V_iff⟩ :=
      dualBaseChange_affine_local_open (A := Γ(T, W₀.1)) (B := Γ(X_T, V₀.1)) (M := Γ(F, V₀.1))
    refine ⟨hV₀.fromSpec '' U_V, ?_, hV₀.fromSpec.isOpenEmbedding.isOpenMap U_V hU_V_open, ?_⟩
    · rintro _ ⟨P, hPU, rfl⟩
      have hyV : hV₀.fromSpec P ∈ V₀.1 := by
        show hV₀.fromSpec P ∈ (V₀.1 : Set X_T)
        rw [← hV₀.range_fromSpec]
        exact Set.mem_range_self P
      have hPeq : hV₀.primeIdealOf ⟨hV₀.fromSpec P, hyV⟩ = P :=
        hV₀.fromSpec.isOpenEmbedding.injective (hV₀.fromSpec_primeIdealOf _)
      have hbij₀ :
          let p := (hW₀.primeIdealOf ⟨π (hV₀.fromSpec P), hVW hyV⟩).asIdeal
          let P' := (hV₀.primeIdealOf ⟨hV₀.fromSpec P, hyV⟩).asIdeal
          let hcomap : p = P'.comap (π.appLE W₀.1 V₀.1 hVW).hom :=
            (congrArg PrimeSpectrum.asIdeal
              (IsAffineOpen.comap_primeIdealOf_appLE W₀.1 hW₀ V₀.1 hV₀ hVW hyV)).symm
          let loc := Localization.localRingHom p P' (π.appLE W₀.1 V₀.1 hVW).hom hcomap
          Function.Bijective (dualBaseChange (Localization.AtPrime P')
            (Localization.AtPrime P' ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime p)).map loc)
            (Localization.AtPrime P' ⊗[Γ(X_T, V₀.1)] Γ(F, V₀.1))) := by
        have hbijP := (hU_V_iff P).2.mpr hPU
        have : P.asIdeal.IsPrime := P.isPrime
        have hcomap_eq :
            hW₀.primeIdealOf ⟨π (hV₀.fromSpec P), hVW hyV⟩ =
              PrimeSpectrum.comap (π.appLE W₀.1 V₀.1 hVW).hom P := by
          have h1 := (IsAffineOpen.comap_primeIdealOf_appLE W₀.1 hW₀ V₀.1 hV₀ hVW hyV).symm
          rw [hPeq] at h1
          exact h1
        exact dualBaseChange_local_bij_cast (π.appLE W₀.1 V₀.1 hVW).hom
          (congrArg PrimeSpectrum.asIdeal hcomap_eq).symm
          (congrArg PrimeSpectrum.asIdeal hPeq).symm rfl _ hbijP
      intro W' V' hVW' hyV'
      exact (dualBaseChange_local_equiv_of_affine_pair π F hW₀ W'.2 hV₀ V'.2 hVW hVW'
        (hV₀.fromSpec P) hyV hyV').2.mp hbij₀
    · refine ⟨hV₀.primeIdealOf ⟨y₀, hy₀V'⟩, ?_, hV₀.fromSpec_primeIdealOf ⟨y₀, hy₀V'⟩⟩
      have hbij₀ := hy₀ W₀ V₀ hVW hy₀V'
      have hcomap_eq :
          (hW₀.primeIdealOf ⟨π y₀, hVW hy₀V'⟩).asIdeal =
            (hV₀.primeIdealOf ⟨y₀, hy₀V'⟩).asIdeal.comap (π.appLE W₀.1 V₀.1 hVW).hom :=
        (congrArg PrimeSpectrum.asIdeal
          (IsAffineOpen.comap_primeIdealOf_appLE W₀.1 hW₀ V₀.1 hV₀ hVW hy₀V')).symm
      exact (hU_V_iff (hV₀.primeIdealOf ⟨y₀, hy₀V'⟩)).2.mp
        (dualBaseChange_local_bij_cast (π.appLE W₀.1 V₀.1 hVW).hom hcomap_eq rfl _ rfl hbij₀)
  let Z : Set X_T := { y : X_T | GoodPoint y }ᶜ
  let U : Set T := (π '' Z)ᶜ
  refine ⟨U, (π.isClosedMap Z hOpenGood.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro ⟨y, hyZ, hπy⟩
    apply hyZ
    obtain ⟨_, ⟨W, hW_mem, rfl⟩, hπyW, _⟩ :=
      T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (π y)) isOpen_univ
    let W₀ : T.affineOpens := ⟨W, hW_mem⟩
    have hW₀ : IsAffineOpen W₀.1 := W₀.2
    obtain ⟨_, ⟨V, hV_mem, rfl⟩, hyV, hVW₀⟩ :=
      X_T.isBasis_affineOpens.exists_subset_of_mem_open
        (show y ∈ ((π ⁻¹ᵁ W₀.1 : X_T.Opens) : Set X_T) from hπyW) (π ⁻¹ᵁ W₀.1).2
    let V₀ : X_T.affineOpens := ⟨V, hV_mem⟩
    have hV₀ : IsAffineOpen V₀.1 := V₀.2
    have hVW : V₀.1 ≤ π ⁻¹ᵁ W₀.1 := hVW₀
    have hyV' : y ∈ V₀.1 := hyV
    have htW : t ∈ W₀.1 := hπy ▸ hπyW
    let _ : Algebra Γ(T, W₀.1) Γ(X_T, V₀.1) := (π.appLE W₀.1 V₀.1 hVW).hom.toAlgebra
    let _ : Algebra Γ(T, W₀.1) (T.residueField t) := (T.evaluation W₀.1 t htW).hom.toAlgebra
    have _ : IsNoetherianRing Γ(T, W₀.1) := IsLocallyNoetherian.component_noetherian W₀
    have _ : IsNoetherianRing Γ(X_T, V₀.1) := IsLocallyNoetherian.component_noetherian V₀
    have _ : Algebra.FiniteType Γ(T, W₀.1) Γ(X_T, V₀.1) :=
      LocallyOfFiniteType.finiteType_appLE π hW₀ hV₀ hVW
    have _ : Module.Flat Γ(T, W₀.1) Γ(X_T, V₀.1) := Flat.flat_appLE π hW₀ hV₀ hVW
    have _ : Module.Finite Γ(X_T, V₀.1) Γ(F, V₀.1) :=
      module_finite_sections_of_isFinitePresentation F V₀
    obtain ⟨eK, heK⟩ := residueFieldEquivOfAffine hW₀ t htW
    have hsurj_aff : Function.Surjective
        (dualBaseChangeAt Γ(T, W₀.1) Γ(X_T, V₀.1) (T.residueField t) Γ(F, V₀.1)) :=
      ht W₀ htW V₀ hVW
    have hprime := (dualBaseChangeAt_affine_iff_primes (A := Γ(T, W₀.1))
      (B := Γ(X_T, V₀.1)) (K := T.residueField t) (M := Γ(F, V₀.1))
      (hW₀.primeIdealOf ⟨t, htW⟩) eK heK).1.mp hsurj_aff
    have hcomap_t : (hW₀.primeIdealOf ⟨t, htW⟩).asIdeal =
        (hV₀.primeIdealOf ⟨y, hyV'⟩).asIdeal.comap (π.appLE W₀.1 V₀.1 hVW).hom := by
      have h1 : (⟨t, htW⟩ : W₀.1) = ⟨π y, hVW hyV'⟩ := Subtype.ext hπy.symm
      rw [h1]
      exact (congrArg PrimeSpectrum.asIdeal
        (IsAffineOpen.comap_primeIdealOf_appLE W₀.1 hW₀ V₀.1 hV₀ hVW hyV')).symm
    have hsurj_P := hprime (hV₀.primeIdealOf ⟨y, hyV'⟩) hcomap_t
    obtain ⟨U_V, _, hU_V_iff⟩ :=
      dualBaseChange_affine_local_open (A := Γ(T, W₀.1)) (B := Γ(X_T, V₀.1)) (M := Γ(F, V₀.1))
    have hP_in_U : hV₀.primeIdealOf ⟨y, hyV'⟩ ∈ U_V :=
      (hU_V_iff (hV₀.primeIdealOf ⟨y, hyV'⟩)).1.mp
        (dualBaseChange_local_surj_cast (π.appLE W₀.1 V₀.1 hVW).hom hcomap_t rfl _ rfl hsurj_P)
    have hbij₀ :
        let p := (hW₀.primeIdealOf ⟨π y, hVW hyV'⟩).asIdeal
        let P' := (hV₀.primeIdealOf ⟨y, hyV'⟩).asIdeal
        let hcomap : p = P'.comap (π.appLE W₀.1 V₀.1 hVW).hom :=
          (congrArg PrimeSpectrum.asIdeal
            (IsAffineOpen.comap_primeIdealOf_appLE W₀.1 hW₀ V₀.1 hV₀ hVW hyV')).symm
        let loc := Localization.localRingHom p P' (π.appLE W₀.1 V₀.1 hVW).hom hcomap
        Function.Bijective (dualBaseChange (Localization.AtPrime P')
          (Localization.AtPrime P' ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime p)).map loc)
          (Localization.AtPrime P' ⊗[Γ(X_T, V₀.1)] Γ(F, V₀.1))) :=
      dualBaseChange_local_bij_cast (π.appLE W₀.1 V₀.1 hVW).hom
        (congrArg PrimeSpectrum.asIdeal
          (IsAffineOpen.comap_primeIdealOf_appLE W₀.1 hW₀ V₀.1 hV₀ hVW hyV'))
        rfl rfl _ ((hU_V_iff (hV₀.primeIdealOf ⟨y, hyV'⟩)).2.mpr hP_in_U)
    intro W' V' hVW' hyV''
    exact (dualBaseChange_local_equiv_of_affine_pair π F hW₀ W'.2 hV₀ V'.2 hVW hVW'
      y hyV' hyV'').2.mp hbij₀
  · intro u huU W hu V hVW
    have hW : IsAffineOpen W.1 := W.2
    have hV : IsAffineOpen V.1 := V.2
    let _ : Algebra Γ(T, W.1) Γ(X_T, V.1) := (π.appLE W.1 V.1 hVW).hom.toAlgebra
    let _ : Algebra Γ(T, W.1) (T.residueField u) := (T.evaluation W.1 u hu).hom.toAlgebra
    have _ : IsNoetherianRing Γ(T, W.1) := IsLocallyNoetherian.component_noetherian W
    have _ : IsNoetherianRing Γ(X_T, V.1) := IsLocallyNoetherian.component_noetherian V
    have _ : Algebra.FiniteType Γ(T, W.1) Γ(X_T, V.1) :=
      LocallyOfFiniteType.finiteType_appLE π hW hV hVW
    have _ : Module.Flat Γ(T, W.1) Γ(X_T, V.1) := Flat.flat_appLE π hW hV hVW
    have _ : Module.Finite Γ(X_T, V.1) Γ(F, V.1) :=
      module_finite_sections_of_isFinitePresentation F V
    obtain ⟨eK, heK⟩ := residueFieldEquivOfAffine hW u hu
    apply (dualBaseChangeAt_affine_iff_primes (A := Γ(T, W.1)) (B := Γ(X_T, V.1))
      (K := T.residueField u) (M := Γ(F, V.1)) (hW.primeIdealOf ⟨u, hu⟩) eK heK).2.mpr
    intro P hcomap
    let y : X_T := hV.fromSpec P
    have hyV : y ∈ V.1 := by
      show hV.fromSpec P ∈ (V.1 : Set X_T)
      rw [← hV.range_fromSpec]
      exact Set.mem_range_self P
    have hPeq : hV.primeIdealOf ⟨y, hyV⟩ = P :=
      hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf _)
    have hπy : π y = u := by
      have hpeq : hW.primeIdealOf ⟨π y, hVW hyV⟩ = hW.primeIdealOf ⟨u, hu⟩ := by
        apply PrimeSpectrum.ext
        have hc := congrArg PrimeSpectrum.asIdeal
          (IsAffineOpen.comap_primeIdealOf_appLE W.1 hW V.1 hV hVW hyV)
        rw [hPeq] at hc
        exact hc.symm.trans hcomap.symm
      have := congrArg (fun q => hW.fromSpec q) hpeq
      simpa only [hW.fromSpec_primeIdealOf] using this
    have hyGood : GoodPoint y := by
      by_contra hnot
      exact huU ⟨y, hnot, hπy⟩
    have hbij := hyGood W V hVW hyV
    have hpeq : (hW.primeIdealOf ⟨π y, hVW hyV⟩).asIdeal = (hW.primeIdealOf ⟨u, hu⟩).asIdeal := by
      have : (⟨π y, hVW hyV⟩ : W.1) = ⟨u, hu⟩ := Subtype.ext hπy
      rw [this]
    exact dualBaseChange_local_bij_cast (π.appLE W.1 V.1 hVW).hom hpeq
      (congrArg PrimeSpectrum.asIdeal hPeq) _ hcomap hbij

end MO230280Final

theorem OMA.solution : type_of% @OMA.S_mo_230280.main := by
  intro k _ X T _ fX fT _ F _ t ht
  exact MO230280Final.dualBaseChange_open_of_proper_flat
    (CategoryTheory.Limits.pullback.snd fX fT) F t ht
