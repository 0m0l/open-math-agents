import OMAStatements.S_mo_387118

open OMA.S_mo_387118
open Filter Set MeasureTheory Metric
open scoped Topology ENNReal InnerProductSpace
namespace OMA.P_mo_387118

variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma normal_zero (C : LocalGraph E H) (ν : H)
    (hn : IsNormalAt C.manifold (C.chart 0) ν)
    (hd : DifferentiableAt ℝ C.chart 0) :
    normalCovector C.chart ν 0 = 0 := by
  ext u
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have hL : L 0 = 0 := map_zero _
  have hD := hd.hasFDerivAt
  rw [← hL] at hD
  have hcurve := hD.comp 0 L.hasFDerivAt
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), C.chart (L t) ∈ C.manifold := by
    have hT : Tendsto L (𝓝 0) (𝓝 (0:E)) := by
      simpa only [hL] using (L.continuous.continuousAt (x := (0:ℝ))).tendsto
    exact hT.eventually C.chart_mem
  have h := hn (C.chart ∘ L) ((fderiv ℝ C.chart 0).comp L)
    (by simp [hL]) hm (by simpa only [hL] using hcurve)
  simpa [normalCovector, L] using h

lemma normal_of_zero (C : LocalGraph E H) (w : H) (x : E)
    (hd : DifferentiableAt ℝ C.chart x)
    (hp : C.projection (C.chart x - C.chart 0) = x)
    (hg : ∀ᶠ q in 𝓝 (C.chart x),
      q ∈ C.manifold → C.chart (C.projection (q - C.chart 0)) = q)
    (hz : normalCovector C.chart w x = 0) :
    IsNormalAt C.manifold (C.chart x) w := by
  intro curve v hc hm hv
  have hproj := C.projection.hasFDerivAt.comp 0 (hv.sub_const (C.chart 0))
  have hpx : C.projection (curve 0 - C.chart 0) = x := by rw [hc, hp]
  have hd' := hd.hasFDerivAt
  rw [← hpx] at hd'
  have hcomp := hd'.comp 0 hproj
  have he : curve =ᶠ[𝓝 0] (fun t => C.chart (C.projection (curve t - C.chart 0))) := by
    have hg' := hv.continuousAt.tendsto.eventually (by simpa [hc] using hg)
    filter_upwards [hm, hg'] with t ht hg''
    simpa only [map_sub] using (hg'' ht).symm
  have hv' := hcomp.congr_of_eventuallyEq he
  have heq : (fderiv ℝ C.chart x).comp (C.projection.comp v) = v := by
    simpa only [hpx] using hv'.unique hv
  rw [← heq]
  have h := congrArg (fun l : E →L[ℝ] ℝ => l (C.projection (v 1))) hz
  simpa [normalCovector] using h

end OMA.P_mo_387118

open OMA.P_mo_387118

theorem OMA.solution : type_of% @OMA.S_mo_387118.main := by
  intro E H _ _ _ _ _ _ _ _ C ν a b hcompact hn ha hab hcurv
  classical
  have hs := C.smooth.self_of_nhds
  have hd : DifferentiableAt ℝ C.chart 0 := hs.differentiableAt (by norm_num)
  have hz := normal_zero C ν hn hd
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ C.chart) 0 := hs.fderiv_right (by norm_num)
  have hnd : DifferentiableAt ℝ (normalCovector C.chart ν) 0 := by
    exact ((ContinuousLinearMap.compL ℝ E H ℝ (innerSL ℝ ν)).differentiableAt.comp 0
      (hfd.differentiableAt (by norm_num)))
  have hco : ∀ᶠ x : E in 𝓝 0,
      ‖normalCovector C.chart ν x - secondFundamentalForm C.chart ν x‖ ≤
        (a / 4) * ‖x‖ := by
    simpa [hz, secondFundamentalForm] using hnd.hasFDerivAt.isLittleO.def (show 0 < a / 4 by positivity)
  have hchart : ∀ᶠ x : E in 𝓝 0, ‖C.chart x - C.chart 0‖ ≤ (9/8 : ℝ) * ‖x‖ := by
    filter_upwards [hd.hasFDerivAt.isLittleO.def (show (0:ℝ) < 1/8 by norm_num)] with x hx
    simp only [sub_zero] at hx
    have h := norm_le_norm_add_norm_sub' (C.chart x - C.chart 0) (fderiv ℝ C.chart 0 x)
    rw [C.tangent_norm] at h
    linarith
  have hfdnorm : ∀ᶠ x : E in 𝓝 0, ‖fderiv ℝ C.chart x - fderiv ℝ C.chart 0‖ < (1/8 : ℝ) := by
    have hh : ContinuousAt (fun x : E => ‖fderiv ℝ C.chart x - fderiv ℝ C.chart 0‖) 0 :=
      (hfd.continuousAt.sub continuousAt_const).norm
    have hh' : ‖fderiv ℝ C.chart 0 - fderiv ℝ C.chart 0‖ < (1/8 : ℝ) := by norm_num
    exact hh.tendsto.eventually (gt_mem_nhds hh')
  have hgraph : ∀ᶠ x : E in 𝓝 0, ∀ᶠ q in 𝓝 (C.chart x),
      q ∈ C.manifold → C.chart (C.projection (q - C.chart 0)) = q := by
    exact hd.continuousAt.tendsto.eventually (eventually_mem_nhds_iff.mpr C.graph_at)
  have hall := C.smooth.and (C.chart_mem.and (C.project_chart.and
    (hgraph.and (hco.and (hchart.and hfdnorm)))))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hall
  refine ⟨4 * a * r / 7, by positivity, ?_⟩
  intro δ hδ hδr μ _ closest hμ
  have hpoint : ∀ e : H, ‖e‖ = 1 →
      ∃ q, q ∈ C.manifold ∧ IsNormalAt C.manifold q (ν + δ • e) ∧
        dist q (C.chart 0) ≤ 2 * δ / a := by
    intro e he
    let w := ν + δ • e
    let R := 7 * δ / (4 * a)
    have hR : 0 < R := by dsimp [R]; positivity
    have hRr : R < r := by
      dsimp [R]
      apply (div_lt_iff₀ (by positivity : 0 < 4*a)).2
      linarith
    have hb : closedBall (0:E) R ⊆ closedBall 0 r := closedBall_subset_closedBall hRr.le
    let f : E → ℝ := fun x => innerSL ℝ w (C.chart x)
    have hdiff : ∀ x ∈ closedBall (0:E) R, DifferentiableAt ℝ C.chart x :=
      fun x hx => (hball (hb hx)).1.differentiableAt (by norm_num)
    obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall (0:E) R).exists_isMinOn
      ⟨0, mem_closedBall_self hR.le⟩
      (show ContinuousOn f (closedBall 0 R) from
        fun y hy => ((innerSL ℝ w).continuous.continuousAt.comp (hdiff y hy).continuousAt).continuousWithinAt)
    obtain ⟨_, hm, hp, hg, hco', hchart', hfd'⟩ := hball (hb hx)
    have hderiv : HasFDerivAt f (normalCovector C.chart w x) x :=
      (innerSL ℝ w).hasFDerivAt.comp x (hdiff x hx).hasFDerivAt
    have ht : -x ∈ posTangentConeAt (closedBall (0:E) R) x := by
      simpa using sub_mem_posTangentConeAt_of_segment_subset
        ((convex_closedBall (0:E) R).segment_subset hx (mem_closedBall_self hR.le))
    have hnneg := hmin.localize.hasFDerivWithinAt_nonneg hderiv.hasFDerivWithinAt ht
    rw [map_neg] at hnneg
    have hbound := ContinuousLinearMap.le_opNorm
      (normalCovector C.chart ν x - secondFundamentalForm C.chart ν x) x
    have hbound' := mul_le_mul_of_nonneg_right hco' (norm_nonneg x)
    have hc := (hcurv x).1
    have hc' : (3*a/4) * ‖x‖^2 ≤ normalCovector C.chart ν x x := by
      simp only [ContinuousLinearMap.sub_apply, Real.norm_eq_abs] at hbound
      have hh := neg_le_of_abs_le (hbound.trans hbound')
      nlinarith
    have hu := ContinuousLinearMap.le_opNorm (fderiv ℝ C.chart x - fderiv ℝ C.chart 0) x
    have hu' := norm_le_norm_add_norm_sub' (fderiv ℝ C.chart x x) (fderiv ℝ C.chart 0 x)
    rw [C.tangent_norm] at hu'
    have hxder : ‖fderiv ℝ C.chart x x‖ ≤ (9/8 : ℝ) * ‖x‖ := by
      simp only [ContinuousLinearMap.sub_apply] at hu
      have hh := mul_le_mul_of_nonneg_right hfd'.le (norm_nonneg x)
      linarith
    have hinner := abs_real_inner_le_norm e (fderiv ℝ C.chart x x)
    rw [he, one_mul] at hinner
    have hw : normalCovector C.chart w x x =
        normalCovector C.chart ν x x + δ * ⟪e, fderiv ℝ C.chart x x⟫_ℝ := by
      simp [normalCovector, w, innerSL_apply_apply, inner_add_left, real_inner_smul_left]
    have hbnd : (3*a/4) * ‖x‖^2 ≤ δ * ((9/8 : ℝ) * ‖x‖) := by
      have hh := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hinner.trans hxder)) hδ.le
      rw [hw] at hnneg
      linarith
    have hxr : ‖x‖ < R := by
      have hle : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hx
      by_contra! hnlt
      have heq : ‖x‖ = R := le_antisymm hle hnlt
      have hpos : 0 < ‖x‖ := heq.symm ▸ hR
      have hh : (3*a/4) * ‖x‖ ≤ δ * (9/8) := by
        apply le_of_mul_le_mul_right _ hpos
        nlinarith [hbnd]
      rw [heq] at hh
      dsimp [R] at hh
      field_simp at hh
      nlinarith
    have hlocal : IsLocalMin f x := hmin.isLocalMin
      (mem_of_superset (isOpen_ball.mem_nhds (by simpa [mem_ball, dist_zero_right] using hxr))
        ball_subset_closedBall)
    have hwzero := hlocal.hasFDerivAt_eq_zero hderiv
    refine ⟨C.chart x, hm, normal_of_zero C w x (hdiff x hx) hp hg hwzero, ?_⟩
    rw [dist_eq_norm]
    apply hchart'.trans
    have hh := mul_le_mul_of_nonneg_left hxr.le (by norm_num : (0:ℝ) ≤ 9/8)
    apply hh.trans
    dsimp [R]
    field_simp
    nlinarith
  calc
    _ ≤ ∫⁻ _, ENNReal.ofReal (2 * δ / a) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hμ] with e he
      obtain ⟨q, hq, hqn, hqd⟩ := hpoint e he.1
      exact ENNReal.ofReal_le_ofReal ((he.2.2.2 q hq hqn).trans hqd)
    _ = _ := by simp [lintegral_const]
