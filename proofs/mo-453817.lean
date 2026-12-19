import OMAStatements.S_mo_453817
import Mathlib

open scoped InnerProductSpace
open Filter Topology

namespace OMA.Aux453817

universe u

abbrev ι := ULift.{u} ℕ
noncomputable abbrev H := lp (fun _ : ι => ℂ) 2

noncomputable def b : HilbertBasis ι ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

instance sep : TopologicalSpace.SeparableSpace H := by
  have h1 : TopologicalSpace.IsSeparable (Submodule.span ℂ (Set.range b) : Set H) :=
    (Set.countable_range b).isSeparable.span
  have h2 := h1.closure
  rw [← Submodule.topologicalClosure_coe, b.dense_span] at h2
  exact TopologicalSpace.isSeparable_univ_iff.mp (by simpa using h2)

def f (n : ℕ) : ℕ := if n % 2 = 0 then n + 1 else n - 1

theorem f_invol : Function.Involutive f := by
  intro n
  unfold f
  by_cases h : n % 2 = 0
  · have h' : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h']
  · have h' : (n - 1) % 2 = 0 := by omega
    simp only [h, h', if_false, if_true]
    omega

theorem f_ne (n : ℕ) : f n ≠ n := by
  unfold f
  split_ifs <;> omega

def σ : ι ≃ ι :=
  (Equiv.ulift.trans (Function.Involutive.toPerm f f_invol)).trans Equiv.ulift.symm

theorem σ_ne (n : ι) : σ n ≠ n := by
  intro h
  apply f_ne n.down
  have := congrArg ULift.down h
  simpa [σ] using this

noncomputable def b' : HilbertBasis ι ℂ H :=
  HilbertBasis.mk (v := b ∘ σ) (b.orthonormal.comp σ σ.injective) (by
    rw [EquivLike.range_comp, b.dense_span])

noncomputable def T : H ≃ₗᵢ[ℂ] H := b'.repr.trans b.repr.symm

theorem T_apply (n : ι) : T (b (σ n)) = b n := by
  have hb : b' n = b (σ n) := by simp [b', HilbertBasis.coe_mk]
  rw [← hb, T, LinearIsometryEquiv.trans_apply, HilbertBasis.repr_self,
    HilbertBasis.repr_symm_single]

noncomputable def a : H →L[ℂ] H := (T : H →L[ℂ] H)

noncomputable def R (n : ι) : H ≃ₗᵢ[ℂ] H := (ℂ ∙ b n)ᗮ.reflection

noncomputable def W (n : ι) : unitary (H →L[ℂ] H) := Unitary.linearIsometryEquiv.symm (R n)

theorem W_apply (n : ι) (x : H) : (W n : H →L[ℂ] H) x = R n x := rfl

theorem a_apply (n : ι) : a (b (σ n)) = b n := T_apply n

theorem R_sub (n : ι) (x : H) : R n x - x = -((2:ℂ) * ⟪b n, x⟫_ℂ) • b n := by
  rw [R, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    b.orthonormal.1 n]
  simp only [RCLike.ofReal_one, one_pow, div_one]
  have h2 : (2 : ℕ) • (⟪b n, x⟫_ℂ • b n) = ((2 : ℂ) * ⟪b n, x⟫_ℂ) • b n := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  rw [h2, neg_smul]
  abel

theorem inner_tendsto (x : H) : Tendsto (fun m : ℕ => ‖⟪b ⟨m⟩, x⟫_ℂ‖) atTop (𝓝 0) := by
  have hs := b.orthonormal.inner_products_summable (x := x)
  have h1 := hs.tendsto_cofinite_zero
  have h2 : Tendsto (fun m : ℕ => (⟨m⟩ : ι)) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact ULift.up_injective.tendsto_cofinite
  have h3 := h1.comp h2
  have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
  simp only [Real.sqrt_zero] at h4
  refine h4.congr (fun m => ?_)
  simp [Function.comp, Real.sqrt_sq (norm_nonneg _)]

theorem W_tendsto (x : H) : Tendsto (fun m : ℕ => (W ⟨m⟩ : H →L[ℂ] H) x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have := (inner_tendsto x).const_mul 2
  simp only [mul_zero] at this
  refine this.congr (fun m => ?_)
  rw [W_apply, R_sub, norm_smul, norm_neg, norm_mul, b.orthonormal.1]
  simp

theorem key (n : ι) : 2 ≤ ‖(W n : H →L[ℂ] H) * a * ((star (W n) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) - a‖ := by
  have hx : ‖b (σ n)‖ = 1 := b.orthonormal.1 _
  have hmem : b (σ n) ∈ (ℂ ∙ b n)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact b.orthonormal.2 (σ_ne n).symm
  have hWx : (W n : H →L[ℂ] H) (b (σ n)) = b (σ n) := by
    rw [W_apply, R, Submodule.reflection_mem_subspace_eq_self hmem]
  have hsx : ((star (W n) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) (b (σ n)) = b (σ n) := by
    have := congrArg (fun T : H →L[ℂ] H => T (b (σ n))) (Unitary.coe_star_mul_self (W n))
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, hWx] at this
    exact this
  have hWb : (W n : H →L[ℂ] H) (b n) = -b n := by
    rw [W_apply, R, Submodule.reflection_orthogonalComplement_singleton_eq_neg]
  have hval : ((W n : H →L[ℂ] H) * a * ((star (W n) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) - a)
      (b (σ n)) = -(2:ℂ) • b n := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, hsx, a_apply, hWb]
    module
  have := ((W n : H →L[ℂ] H) * a * ((star (W n) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) - a).le_opNorm
    (b (σ n))
  rw [hval, hx, mul_one, norm_smul, b.orthonormal.1] at this
  simpa using this

end OMA.Aux453817

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453817.main) := by
  intro h
  have hPS := (h OMA.Aux453817.H).2.1
  have hU : @Tendsto ℕ (OMA.S_mo_453817.U OMA.Aux453817.H) (fun m => OMA.Aux453817.W ⟨m⟩) atTop
      (@nhds _ (OMA.S_mo_453817.strong OMA.Aux453817.H) 1) := by
    rw [nhds_induced, tendsto_comap_iff, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
    intro x
    convert OMA.Aux453817.W_tendsto x using 2
    all_goals rfl
  have hq : @Tendsto ℕ (OMA.S_mo_453817.PU OMA.Aux453817.H)
      (fun m => OMA.S_mo_453817.project OMA.Aux453817.H (OMA.Aux453817.W ⟨m⟩)) atTop
      (@nhds _ (OMA.S_mo_453817.quotientStrong OMA.Aux453817.H)
        (OMA.S_mo_453817.project OMA.Aux453817.H 1)) := by
    letI : TopologicalSpace (OMA.S_mo_453817.U OMA.Aux453817.H) :=
      OMA.S_mo_453817.strong OMA.Aux453817.H
    letI : TopologicalSpace (OMA.S_mo_453817.PU OMA.Aux453817.H) :=
      OMA.S_mo_453817.quotientStrong OMA.Aux453817.H
    exact (continuous_coinduced_rng.tendsto 1).comp hU
  rw [← hPS] at hq
  have ha : Tendsto (fun m => (OMA.S_mo_453817.project OMA.Aux453817.H
      (OMA.Aux453817.W ⟨m⟩)).val OMA.Aux453817.a) atTop
      (𝓝 ((OMA.S_mo_453817.project OMA.Aux453817.H 1).val OMA.Aux453817.a)) := by
    simp only [nhds_iInf, nhds_induced, tendsto_iInf,
      tendsto_comap_iff] at hq
    exact hq OMA.Aux453817.a
  have h1 : (OMA.S_mo_453817.project OMA.Aux453817.H 1).val OMA.Aux453817.a =
      OMA.Aux453817.a := by
    simp [OMA.S_mo_453817.project, OMA.S_mo_453817.conjugation]
  rw [h1] at ha
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha 1 one_pos
  have hd := hN N le_rfl
  simp only [OMA.S_mo_453817.project, OMA.S_mo_453817.conjugation,
    Unitary.conjStarAlgAut_apply, dist_eq_norm] at hd
  have hk := OMA.Aux453817.key ⟨N⟩
  rw [Unitary.coe_star] at hk
  linarith
