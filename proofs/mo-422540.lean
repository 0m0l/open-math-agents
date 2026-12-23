import OMAStatements.S_mo_422540
import Mathlib

-- Problem: mo-422540
-- Upstream: https://mathoverflow.net/questions/422540
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_422540
open OMA.S_mo_422540 MeasureTheory Metric Filter Topology
variable {n : ℕ} (u w : UnitNormal n)

noncomputable def R : Euc n ≃ₗᵢ[ℝ] Euc n :=
  (ℝ ∙ ((u : Euc n) - -(w : Euc n)))ᗮ.reflection

lemma maps (x : Euc n) : R u w x ∈ NormalSpace w ↔ x ∈ NormalSpace u := by
  have h : R u w u = -(w : Euc n) :=
    Submodule.reflection_sub (by rw [norm_neg, u.property, w.property])
  unfold OMA.S_mo_422540.NormalSpace
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
    Submodule.mem_orthogonal_singleton_iff_inner_right,
    ← (R u w).inner_map_map (u : Euc n) x, h, inner_neg_left, neg_eq_zero]

noncomputable def iso : NormalSpace u ≃ₗᵢ[ℝ] NormalSpace w where
  toFun x := ⟨R u w x, (maps u w _).2 x.property⟩
  invFun y := ⟨(R u w).symm y, (maps u w _).1 (by simp)⟩
  left_inv x := Subtype.ext ((R u w).symm_apply_apply x)
  right_inv y := Subtype.ext ((R u w).apply_symm_apply y)
  map_add' x y := Subtype.ext (map_add (R u w) _ _)
  map_smul' c x := Subtype.ext (map_smul (R u w) c _)
  norm_map' x := (R u w).norm_map x

lemma contR (x : Euc n) : ContinuousAt (fun v => R u v x) u := by
  have h : (u : Euc n) - -(u : Euc n) ≠ 0 := by
    rw [sub_neg_eq_add, ← two_smul ℝ]
    exact smul_ne_zero two_ne_zero (norm_ne_zero_iff.mp (by rw [u.property]; norm_num))
  simp only [R, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    RCLike.ofReal_real_eq_id, id_eq]
  have hv : ContinuousAt (fun v : UnitNormal n => (v : Euc n)) u := continuous_subtype_val.continuousAt
  fun_prop (disch := exact pow_ne_zero _ (norm_ne_zero_iff.mpr h))

variable {f : Euc n → ℝ}
lemma trunc (hf : Continuous f) (r : ℕ) :
    Continuous (fun p : UnitNormal n × ℝ => radonWithin f p.1 p.2 r) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a,b⟩
  let F := fun (p : UnitNormal n × ℝ) (x : NormalSpace a) =>
    f (slice p.1 p.2 (iso a p.1 x))
  have eq : (fun p : UnitNormal n × ℝ => radonWithin f p.1 p.2 r) =
      fun p => ∫ x in closedBall (0 : NormalSpace a) (r : ℝ), F p x := by
    funext p
    let e := iso a p.1
    have H := e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
      (fun y => f (slice p.1 p.2 y)) (closedBall 0 (r : ℝ))
    have he : e ⁻¹' closedBall 0 (r : ℝ) = closedBall 0 (r : ℝ) := by
      ext x
      simp [mem_closedBall]
    rw [he] at H
    exact H.symm
  rw [eq]
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Euc n) (‖b‖ + 1 + r)).exists_bound_of_continuousOn
    hf.continuousOn
  apply continuousAt_of_dominated (bound := fun _ => C)
  · filter_upwards with p
    exact (show Continuous (F p) by unfold F slice; fun_prop).aestronglyMeasurable
  · filter_upwards [continuous_snd.continuousAt (x := (a,b)) |>.norm.eventually
      (gt_mem_nhds (show ‖b‖ < ‖b‖ + 1 by linarith))] with p hp
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    apply hC
    rw [mem_closedBall, dist_zero_right, slice]
    rw [mem_closedBall, dist_zero_right] at hx
    apply (norm_add_le _ _).trans
    rw [norm_smul, p.1.property, mul_one, Submodule.norm_coe, LinearIsometryEquiv.norm_map]
    exact add_le_add (le_of_lt hp) hx
  · exact continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  · filter_upwards with x
    change ContinuousAt (fun p : UnitNormal n × ℝ =>
      f (p.2 • (p.1 : Euc n) + R a p.1 x)) (a,b)
    have H := (contR a x).comp (continuous_fst.continuousAt (x := (a,b)))
    exact hf.continuousAt.comp (ContinuousAt.add (by fun_prop)
      H)

lemma lower (b : ℝ) (x : NormalSpace w) : ‖x‖ ≤ ‖slice w b x‖ := by
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property
  have e := norm_add_sq_real (b • (w : Euc n)) (x : Euc n)
  rw [real_inner_smul_left, h, Submodule.norm_coe] at e
  unfold slice
  nlinarith [norm_nonneg (b • (w : Euc n) + (x : Euc n)), sq_nonneg ‖b • (w : Euc n)‖]

lemma compactCase (hf : Continuous f) (hc : HasCompactSupport f) :
    (∀ (w : UnitNormal n) (b : ℝ), Integrable (fun x => f (slice w b x))) ∧
      Continuous (fun p : UnitNormal n × ℝ => radon f p.1 p.2) := by
  obtain ⟨A, _, hA⟩ := hc.exists_pos_le_norm
  obtain ⟨r, hr⟩ := exists_nat_gt A
  have hz (w : UnitNormal n) (b : ℝ) (x : NormalSpace w)
      (hx : x ∉ closedBall 0 (r : ℝ)) : f (slice w b x) = 0 := by
    simp only [mem_closedBall, dist_zero_right, not_le] at hx
    exact hA _ ((hr.trans hx).le.trans (lower w b x))
  constructor
  · intro w b
    apply Continuous.integrable_of_hasCompactSupport
    · unfold slice
      fun_prop
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r : ℝ))
    exact fun x hx => Classical.byContradiction fun h => hx (hz w b x h)
  · apply (trunc hf r).congr
    intro p
    unfold radonWithin radon
    rw [← integral_indicator measurableSet_closedBall]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      by_cases hx : x ∈ closedBall 0 (r : ℝ)
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        exact (hz _ _ x hx).symm)

lemma tailCase (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) (b : ℝ)
    (hi : ∀ w : UnitNormal n, Integrable (fun x => f (slice w b x))) :
    Continuous (fun w : UnitNormal n => radon f w b) ↔ LocallyUniformTails f b := by
  have ct (r : ℕ) : Continuous (fun w : UnitNormal n => radonWithin f w b r) :=
    by
      have H := (trunc hf r).comp (show Continuous (fun w : UnitNormal n => (w,b)) by fun_prop)
      exact H
  constructor
  · intro h w ε he
    have ht : Tendsto (fun r : ℕ => radonWithin f w b r) atTop (𝓝 (radon f w b)) := by
      have H := tendsto_setIntegral_of_monotone
        (s := fun r : ℕ => closedBall (0 : NormalSpace w) (r : ℝ))
        (fun _ => measurableSet_closedBall)
        (fun _ _ hle => closedBall_subset_closedBall (Nat.cast_le.mpr hle))
        ((hi w).integrableOn)
      rw [iUnion_closedBall_nat, setIntegral_univ] at H
      exact H
    obtain ⟨N,hN⟩ := (ht.eventually (lt_mem_nhds (show radon f w b - ε < radon f w b by
      linarith))).exists
    change radon f w b - ε < radonWithin f w b N at hN
    refine ⟨N, {v | radon f v b - radonWithin f v b N < ε},
      (h.sub (ct N)).continuousAt.preimage_mem_nhds (gt_mem_nhds ?_), ?_⟩
    · change radon f w b - radonWithin f w b N < ε
      linarith
    intro v hv r hr
    change radon f v b - radonWithin f v b N < ε at hv
    have h₁ : radonWithin f v b r ≤ radon f v b :=
      setIntegral_le_integral (hi v) (Eventually.of_forall fun _ => hp _)
    have h₂ : radonWithin f v b N ≤ radonWithin f v b r :=
      setIntegral_mono_set (hi v).integrableOn (Eventually.of_forall fun _ => hp _)
        (Eventually.of_forall fun _ hx => closedBall_subset_closedBall (Nat.cast_le.mpr hr) hx)
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith
  · intro h
    rw [continuous_iff_continuousAt]
    intro w
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨N,U,hU,hN⟩ := h w (ε/3) (by positivity)
    filter_upwards [hU, Metric.tendsto_nhds.mp ((ct N).tendsto w) (ε/3) (by positivity)]
      with v hv hd
    change dist (radonWithin f v b N) (radonWithin f w b N) < ε / 3 at hd
    rw [Real.dist_eq, abs_lt] at hd ⊢
    have H := abs_lt.mp (hN v hv N le_rfl)
    have K := abs_lt.mp (hN w (mem_of_mem_nhds hU) N le_rfl)
    constructor <;> linarith

end OMA.Aux_mo_422540


open OMA.Aux_mo_422540 OMA.S_mo_422540 MeasureTheory Metric Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_422540.main := by
  exact ⟨fun _ _ => compactCase, fun _ _ => tailCase⟩
