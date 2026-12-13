import OMAStatements.S_mo_424660
import Mathlib

open BoundedContinuousFunction

namespace OMA.Aux424660

lemma part1 (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (e : C(Y, X))
    (he : Function.Surjective e) (l : StrongDual ℝ (X →ᵇ ℝ)) :
    ∃ L : StrongDual ℝ (Y →ᵇ ℝ),
      (∀ f : X →ᵇ ℝ, L (f.compContinuous e) = l f) ∧ ‖L‖ = ‖l‖ := by
  have hnorm : ∀ f : X →ᵇ ℝ, ‖f.compContinuous e‖ = ‖f‖ := by
    intro f
    rw [BoundedContinuousFunction.norm_eq_iSup_norm,
      BoundedContinuousFunction.norm_eq_iSup_norm]
    exact he.iSup_comp (fun x => ‖f x‖)
  obtain ⟨T, hT⟩ : ∃ T : (X →ᵇ ℝ) →ₗᵢ[ℝ] (Y →ᵇ ℝ), ∀ f, T f = f.compContinuous e :=
    ⟨{ toFun := fun f => f.compContinuous e
       map_add' := fun f g => by
         ext y
         rfl
       map_smul' := fun c f => by
         ext y
         rfl
       norm_map' := hnorm }, fun f => rfl⟩
  obtain ⟨f0, hf0⟩ : ∃ f0 : StrongDual ℝ (LinearMap.range T.toLinearMap),
      ∀ x, f0 x = l (T.equivRange.symm x) :=
    ⟨l.comp (T.equivRange.symm : LinearMap.range T.toLinearMap →L[ℝ] (X →ᵇ ℝ)), fun x => rfl⟩
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq (LinearMap.range T.toLinearMap) f0
  have hTe : ∀ f, ((T.equivRange f : LinearMap.range T.toLinearMap) : Y →ᵇ ℝ) =
      f.compContinuous e := fun f => by
    rw [← hT f]
    rfl
  have hgl : ∀ f : X →ᵇ ℝ, g (f.compContinuous e) = l f := by
    intro f
    have h1 := hg (T.equivRange f)
    rw [hf0, LinearIsometryEquiv.symm_apply_apply, hTe] at h1
    exact h1
  refine ⟨g, hgl, ?_⟩
  apply le_antisymm
  · rw [hgn]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg l)
    intro x
    rw [hf0]
    have h1 : ‖l (T.equivRange.symm x)‖ ≤ ‖l‖ * ‖T.equivRange.symm x‖ := l.le_opNorm _
    rw [LinearIsometryEquiv.norm_map] at h1
    exact h1
  · refine ContinuousLinearMap.opNorm_le_bound l (norm_nonneg g) (fun f => ?_)
    have h1 := g.le_opNorm (f.compContinuous e)
    rw [hgl f, hnorm f] at h1
    exact h1

lemma const_of_coarse (f : OMA.S_mo_424660.CoarseReal →ᵇ ℝ)
    (a b : OMA.S_mo_424660.CoarseReal) : f a = f b := by
  have hopen : IsOpen (f ⁻¹' {f a}ᶜ) := (isOpen_compl_singleton).preimage f.continuous
  rw [IndiscreteTopology.isOpen_iff] at hopen
  rcases hopen with h | h
  · by_contra hne
    have hb : b ∈ f ⁻¹' {f a}ᶜ := by
      show f b ∈ ({f a}ᶜ : Set ℝ)
      exact fun hba => hne (Set.mem_singleton_iff.mp hba).symm
    rw [h] at hb
    exact hb
  · have ha : a ∈ f ⁻¹' {f a}ᶜ := by
      rw [h]
      exact Set.mem_univ a
    exact absurd rfl ha

lemma norm_eval {Z : Type} [TopologicalSpace Z] (x : Z) :
    ‖(BoundedContinuousFunction.evalCLM ℝ x : (Z →ᵇ ℝ) →L[ℝ] ℝ)‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    exact f.norm_coe_le_norm x
  · haveI : Nonempty Z := ⟨x⟩
    have h := (BoundedContinuousFunction.evalCLM ℝ x : (Z →ᵇ ℝ) →L[ℝ] ℝ).le_opNorm
      (BoundedContinuousFunction.const Z (1 : ℝ))
    rw [BoundedContinuousFunction.norm_const_eq] at h
    simpa using h

end OMA.Aux424660

open OMA.S_mo_424660 OMA.Aux424660 in
theorem OMA.solution : type_of% @OMA.S_mo_424660.main := by
  refine ⟨fun X Y _ _ e he l => part1 X Y e he.2 l, ?_⟩
  refine ⟨(BoundedContinuousFunction.evalCLM ℝ (forgetTopology (0 : ℝ)) :
      (CoarseReal →ᵇ ℝ) →L[ℝ] ℝ),
    (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] ℝ),
    (BoundedContinuousFunction.evalCLM ℝ (1 : ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] ℝ), ?_, ?_, ?_, ?_⟩
  · intro h
    let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.sin x)
      Real.continuous_sin 1 (fun x => by
        rw [Real.norm_eq_abs]
        exact Real.abs_sin_le_one x)
    have h1 := congrArg (fun L : StrongDual ℝ (ℝ →ᵇ ℝ) => L g) h
    have h2 : Real.sin 0 = Real.sin 1 := h1
    rw [Real.sin_zero] at h2
    have h3 : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
    linarith
  · intro f
    refine ⟨rfl, ?_⟩
    show f (forgetTopology 1) = f (forgetTopology 0)
    exact const_of_coarse f _ _
  · rw [norm_eval, norm_eval]
  · rw [norm_eval, norm_eval]
