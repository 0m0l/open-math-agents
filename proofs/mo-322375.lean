import OMAStatements.S_mo_322375
import Mathlib

open scoped InnerProductSpace

namespace R322375

noncomputable def lift {X : Type} (K : Matrix X X ℝ) : Matrix X X (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun x y => K x y • ContinuousLinearMap.id ℝ ℝ

lemma lift_psd {X : Type} (K : Matrix X X ℝ) (hK : K.PosSemidef) : (lift K).PosSemidef := by
  apply ((RKHS.posSemidef_tfae (𝕜 := ℝ) (V := ℝ) (K := lift K)).out 0 2).mpr
  refine ⟨?_, fun vv => ?_⟩
  · ext x y : 1
    have h := hK.1.apply x y
    simp only [Matrix.conjTranspose_apply, lift, Matrix.of_apply, star_smul,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id] at h ⊢
    rw [← h]
  · have h := hK.2 vv
    refine h.trans_eq ?_
    have e : ∀ x x' : X, ∀ w w' : ℝ, ⟪(lift K x' x) w, w'⟫_ℝ = K x' x * w * w' := by
      intro x x' w w'
      simp [lift, RCLike.inner_apply]
      ring
    simp only [e, RCLike.re_to_real, star_trivial]
    rw [Finsupp.sum_comm]
    refine Finsupp.sum_congr fun i _ => Finsupp.sum_congr fun j _ => ?_
    have hs := hK.1.apply i j
    simp only [star_trivial] at hs
    rw [hs]
    ring

end R322375

open R322375 in
theorem OMA.solution : type_of% @OMA.S_mo_322375.main := by
  intro X K hK
  haveI : Fact (lift K).PosSemidef := ⟨lift_psd K hK⟩
  refine ⟨RKHS.OfKernel (lift K), inferInstance, inferInstance, inferInstance, inferInstance,
    ?_, ?_, ?_⟩
  · intro x y
    rw [RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel]
    simp [lift]
  · have hd := RKHS.kerFun_dense (𝕜 := ℝ) (H := RKHS.OfKernel (lift K))
    rw [eq_top_iff] at hd ⊢
    refine hd.trans (Submodule.topologicalClosure_mono ?_)
    rw [Submodule.span_le]
    rintro _ ⟨x, v, rfl⟩
    have : RKHS.kerFun (RKHS.OfKernel (lift K)) x v =
        v • RKHS.kerFun (RKHS.OfKernel (lift K)) x 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ v (Submodule.subset_span (Set.mem_range_self x))
  · intro m n x y a b
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      RKHS.kerFun_inner, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [lift, RCLike.inner_apply]
    ring
