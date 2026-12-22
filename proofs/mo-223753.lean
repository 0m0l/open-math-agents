import OMAStatements.S_mo_223753
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dimension.LinearMap
-- Credit: @NotAnonymous33

namespace Push
open OMA.S_mo_223753 InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section

lemma represent {W H : Type} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : W →ₗ[ℝ] H) (b : W →ₗ[ℝ] ℝ) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ w, |b w| ≤ C * ‖A w‖) :
    ∃ Y : H, ‖Y‖ ≤ C ∧ ∀ w, ⟪A w,Y⟫ = b w := by
  obtain ⟨g,hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have ha (u : LinearMap.range A) : A (g u) = u.val :=
    congrArg Subtype.val (DFunLike.congr_fun hg u)
  let L := b.comp g
  have hl (u : LinearMap.range A) : ‖L u‖ ≤ C * ‖u‖ := by
    change ‖b (g u)‖ ≤ C * ‖u.val‖
    rw [Real.norm_eq_abs,← ha u]
    exact h _
  let m := L.mkContinuous C hl
  obtain ⟨T,hT,hn⟩ := exists_extension_norm_eq (LinearMap.range A) m
  refine ⟨(toDual ℝ H).symm T,?_,?_⟩
  · rw [LinearIsometryEquiv.norm_map,hn]
    exact m.opNorm_le_bound hc hl
  intro w
  rw [real_inner_comm, toDual_symm_apply]
  let u := A.rangeRestrict w
  have he : b (g u - w) = 0 := by
    apply abs_nonpos_iff.mp
    exact (h _).trans (by rw [map_sub,ha]; simp [u])
  rw [map_sub,sub_eq_zero] at he
  exact (hT u).trans he

end
end Push

open Push OMA.S_mo_223753 InnerProductSpace in
open scoped RealInnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_223753.main := by
  intro M N H E V _ _ _ _ _ _ _ f D X ev
  constructor
  · intro C hc
    constructor
    · rintro ⟨Y,hY,he⟩ c
      unfold pushes at he
      have hh : Finsupp.linearCombination ℝ (data f D X) c =
          ⟪Finsupp.linearCombination ℝ (kernels f ev) c,Y⟫ := by
        simp only [Finsupp.linearCombination_apply,Finsupp.sum_inner,real_inner_smul_left,
          smul_eq_mul,kernels,toDual_symm_apply,ContinuousLinearMap.comp_apply,
          innerSL_apply_apply,he,data]
      rw [hh,mul_comm]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hY (norm_nonneg _))
    · intro h
      obtain ⟨Y,hY,ht⟩ := represent _ _ C hc h
      refine ⟨Y,hY,?_⟩
      intro p
      apply ext_inner_left ℝ
      intro v
      have hv := ht (Finsupp.single ⟨p,v⟩ 1)
      simpa only [Finsupp.linearCombination_single,one_smul,kernels,toDual_symm_apply,
        ContinuousLinearMap.comp_apply,innerSL_apply_apply,data] using hv
  · intro Y hY
    constructor
    · intro hu W hw
      have h := hu (W+Y) (fun p => by rw [map_add,hw,zero_add,hY p])
      exact add_right_cancel (h.trans (zero_add Y).symm)
    · intro hu Z hz
      exact sub_eq_zero.mp (hu (Z-Y) (fun p => by rw [map_sub,hz p,hY p,sub_self]))
