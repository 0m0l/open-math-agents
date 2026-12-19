import OMAStatements.S_arxiv_2010_14600
import Mathlib

namespace OMA.P_arxiv_2010_14600

open OMA.S_arxiv_2010_14600

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma expand (K : E →L[ℝ] E) (u : E) (β : ℝ) (z d : E) :
    cost K u β (z + d) = cost K u β z +
      inner ℝ (hessian K β z - ContinuousLinearMap.adjoint K u) (d) +
      (‖K d‖ ^ 2 + β * ‖d‖ ^ 2) / 2 := by
  unfold cost hessian
  have h1 : K (z + d) - u = (K z - u) + K d := by rw [map_add]; abel
  rw [h1, norm_add_sq_real, norm_add_sq_real]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, inner_sub_left, inner_add_left,
    real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  ring

lemma hess_inner (K : E →L[ℝ] E) (β : ℝ) (v : E) :
    inner ℝ (hessian K β v) (v) = ‖K v‖ ^ 2 + β * ‖v‖ ^ 2 := by
  unfold hessian
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
    real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

lemma char (K : E →L[ℝ] E) (u : E) (β : ℝ) (hβ : 0 < β) (z : E) :
    (∀ w, cost K u β z ≤ cost K u β w) ↔
      hessian K β z = ContinuousLinearMap.adjoint K u := by
  constructor
  · intro h
    by_contra hne
    set g := hessian K β z - ContinuousLinearMap.adjoint K u with hgdef
    have hg : g ≠ 0 := sub_ne_zero.2 hne
    have hG : 0 < ‖g‖ ^ 2 := by have := norm_pos_iff.2 hg; positivity
    set c := ‖K g‖ ^ 2 + β * ‖g‖ ^ 2 with hcdef
    have hc : 0 < c := by have := sq_nonneg ‖K g‖; nlinarith
    set t := ‖g‖ ^ 2 / c with htdef
    have ht : 0 < t := div_pos hG hc
    have htc : t * c = ‖g‖ ^ 2 := by rw [htdef]; field_simp
    have hw := h (z + (-t) • g)
    rw [expand] at hw
    have e1 : ‖K ((-t) • g)‖ ^ 2 = t ^ 2 * ‖K g‖ ^ 2 := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht]; ring
    have e2 : ‖(-t) • g‖ ^ 2 = t ^ 2 * ‖g‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht]; ring
    have e3 : inner ℝ (g) ((-t) • g) = -t * ‖g‖ ^ 2 := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [e1, e2, e3] at hw
    have e4 : t ^ 2 * ‖K g‖ ^ 2 + β * (t ^ 2 * ‖g‖ ^ 2) = t * (t * c) := by
      rw [hcdef]; ring
    rw [e4, htc] at hw
    have hpos : 0 < t * ‖g‖ ^ 2 := mul_pos ht hG
    linarith
  · intro h w
    have := expand K u β z (w - z)
    rw [add_sub_cancel, h, sub_self, inner_zero_left] at this
    rw [this]
    nlinarith [sq_nonneg ‖K (w - z)‖, sq_nonneg ‖w - z‖]

end OMA.P_arxiv_2010_14600

open OMA.S_arxiv_2010_14600 OMA.P_arxiv_2010_14600 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_14600.main := by
  intro E _ _ _ K u β hβ
  refine ⟨?_, fun z => char K u β hβ z⟩
  have hcoer : IsCoercive ((innerSL ℝ).comp (hessian K β)) := by
    refine ⟨β, hβ, fun v => ?_⟩
    have : ((innerSL ℝ).comp (hessian K β)) v v = inner ℝ (hessian K β v) (v) := rfl
    rw [this, hess_inner]
    nlinarith [sq_nonneg ‖K v‖, sq_nonneg ‖v‖]
  obtain ⟨z, hz⟩ := hcoer.continuousLinearEquivOfBilin.surjective
    (ContinuousLinearMap.adjoint K u)
  have hHz : hessian K β z = ContinuousLinearMap.adjoint K u := by
    rw [← hz]
    apply ext_inner_right ℝ
    intro w
    rw [IsCoercive.continuousLinearEquivOfBilin_apply]
    rfl
  refine ⟨z, (char K u β hβ z).2 hHz, fun z' hz' => ?_⟩
  have h1 := (char K u β hβ z').1 hz'
  have h2 : hessian K β (z' - z) = 0 := by rw [map_sub, h1, hHz, sub_self]
  have h3 := hess_inner K β (z' - z)
  rw [h2, inner_zero_left] at h3
  have h4 : ‖z' - z‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖K (z' - z)‖, sq_nonneg ‖z' - z‖]
  have h5 : z' - z = 0 := by
    rw [sq_eq_zero_iff, norm_eq_zero] at h4; exact h4
  exact sub_eq_zero.1 h5
