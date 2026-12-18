import OMAStatements.S_mo_484483
import Mathlib

theorem OMA.quad_iota {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (I : Ideal (TensorAlgebra k V)) (hI : OMA.S_mo_484483.Quadratic I) (v : V)
    (h : TensorAlgebra.ι k v ∈ I) : v = 0 := by
  let _ : Module kᵐᵒᵖ V := Module.compHom _ ((RingHom.id k).fromOpposite mul_comm)
  have _ : IsCentralScalar k V := ⟨fun r m => rfl⟩
  let φ := (TensorAlgebra.toTrivSqZeroExt : TensorAlgebra k V →ₐ[k] TrivSqZeroExt k V)
  have hq : OMA.S_mo_484483.quadrics k V ≤ LinearMap.ker φ.toLinearMap := by
    unfold OMA.S_mo_484483.quadrics
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    simp [φ]
  obtain ⟨S, hS, rfl⟩ := hI
  have hle : Ideal.span {x | ∃ q ∈ S, ∃ a : TensorAlgebra k V, x = q * a} ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro _ ⟨q, hqS, a, rfl⟩
    have h0 : φ q = 0 := hq (hS hqS)
    simp [RingHom.mem_ker, h0]
  have := hle h
  rw [RingHom.mem_ker] at this
  have h2 : φ (TensorAlgebra.ι k v) = TrivSqZeroExt.inr v := TensorAlgebra.toTrivSqZeroExt_ι v
  rw [h2] at this
  exact congrArg TrivSqZeroExt.snd this

theorem OMA.solution : type_of% @OMA.S_mo_484483.main := by
  intro k V _ _ _ I J _ _ hI hJ E jI jJ hrange
  have injI : Function.Injective jI := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply OMA.quad_iota I hI v
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact hv
  have injJ : Function.Injective jJ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply OMA.quad_iota J hJ v
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact hv
  have hmem : ∀ v, (E.toLinearMap ∘ₗ jI) v ∈ LinearMap.range jJ := by
    intro v
    rw [← hrange]
    exact Submodule.mem_map_of_mem (LinearMap.mem_range_self jI v)
  let e' : V →ₗ[k] V := (LinearEquiv.ofInjective jJ injJ).symm.toLinearMap ∘ₗ
    (E.toLinearMap ∘ₗ jI).codRestrict (LinearMap.range jJ) hmem
  have he' : ∀ v, jJ (e' v) = E (jI v) := by
    intro v
    simp only [e', LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.ofInjective_symm_apply]
    rfl
  have bij : Function.Bijective e' := by
    constructor
    · intro v w hvw
      apply injI
      apply E.injective
      rw [← he', ← he', hvw]
    · intro w
      have : jJ w ∈ (LinearMap.range jI).map E.toLinearMap := by
        rw [hrange]; exact LinearMap.mem_range_self jJ w
      obtain ⟨y, ⟨v, rfl⟩, hy⟩ := this
      refine ⟨v, injJ ?_⟩
      rw [he']
      exact hy
  let e : V ≃ₗ[k] V := LinearEquiv.ofBijective e' bij
  have hee : ∀ v, jJ (e v) = E (jI v) := fun v => he' v
  let F : TensorAlgebra k V ≃ₐ[k] TensorAlgebra k V :=
    AlgEquiv.ofAlgHom (TensorAlgebra.lift k (TensorAlgebra.ι k ∘ₗ e.toLinearMap))
      (TensorAlgebra.lift k (TensorAlgebra.ι k ∘ₗ e.symm.toLinearMap))
      (by ext v; simp) (by ext v; simp)
  have hF : ∀ v, F (TensorAlgebra.ι k v) = TensorAlgebra.ι k (e v) := by
    intro v; simp [F]
  have hcomp : ∀ a, Ideal.Quotient.mkₐ k J (F a) = E (Ideal.Quotient.mkₐ k I a) := by
    have : (Ideal.Quotient.mkₐ k J).comp F.toAlgHom = E.toAlgHom.comp (Ideal.Quotient.mkₐ k I) := by
      ext v
      have := hee v
      simpa [jI, jJ, hF] using this
    intro a
    exact AlgHom.congr_fun this a
  refine ⟨e, F, hF, hcomp, ?_⟩
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    show F a ∈ J
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k, hcomp,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · intro b hb
    have hb' : F (F.symm b) = b := F.apply_symm_apply b
    have hmemI : F.symm b ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k]
      apply E.injective
      rw [← hcomp, hb', map_zero, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hb]
    rw [← hb']
    exact Ideal.mem_map_of_mem F.toRingHom hmemI
