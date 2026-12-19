import OMAStatements.S_mo_387118

namespace OMA.P_mo_387118

open OMA.S_mo_387118
open Filter MeasureTheory
open scoped Topology ENNReal

variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private structure NormalChart (E H : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a : ℝ) where
  manifold : Set H
  normal : H → H → Prop
  chart : E → H
  nu : H
  tangent : E →L[ℝ] H
  tangent_bound : ∀ x, ‖tangent x‖ ≤ ‖x‖
  chart_deriv : HasStrictFDerivAt chart tangent 0
  chart_valid : ∀ᶠ x in 𝓝 (0 : E),
    chart x ∈ manifold ∧ ∀ w, (normalMap chart (x, w)).1 = 0 → normal (chart x) w
  normal_base : normalMap chart (0, nu) = (0, nu)
  shape : E →L[ℝ] (E →L[ℝ] ℝ)
  curvature : ∀ x, a * ‖x‖ ≤ ‖shape x‖
  lin : (E × H) ≃L[ℝ] ((E →L[ℝ] ℝ) × H)
  lin_apply : ∀ x w, lin (x, w) = (shape x + (innerSL ℝ w).comp tangent, w)
  normal_deriv : HasStrictFDerivAt (normalMap chart) (lin : (E × H) →L[ℝ] _) (0, nu)

variable [CompleteSpace E] [CompleteSpace H] in
private theorem candidate_bound {a : ℝ} (ha : 0 < a) (C : NormalChart E H a) :
    ∃ δ₀ > 0, ∀ w : H, dist w C.nu < δ₀ →
      ∃ q ∈ C.manifold, C.normal q w ∧ dist q (C.chart 0) ≤ (2 / a) * dist w C.nu := by
  let j : H →L[ℝ] (E →L[ℝ] ℝ) × H :=
    (0 : H →L[ℝ] (E →L[ℝ] ℝ)).prod (ContinuousLinearMap.id ℝ H)
  let s : (E × H) →L[ℝ] E := ContinuousLinearMap.fst ℝ E H
  let I := C.normal_deriv.localInverse (normalMap C.chart) C.lin (0, C.nu)
  have hj (w : H) : j w = (0, w) := rfl
  have hjb : j C.nu = normalMap C.chart (0, C.nu) := by rw [hj, C.normal_base]
  have hIbase : I (j C.nu) = (0, C.nu) := by
    rw [hjb]
    exact C.normal_deriv.localInverse_apply_image
  let x (w : H) : E := s (I (j w))
  have hxbase : x C.nu = 0 := by
    change (I (j C.nu)).1 = 0
    rw [hIbase]
  have hI := C.normal_deriv.to_localInverse
  have hdiffI : HasStrictFDerivAt I (C.lin.symm : _ →L[ℝ] _) (j C.nu) := by
    rwa [hjb]
  let L : H →L[ℝ] E := s.comp ((C.lin.symm : _ →L[ℝ] _).comp j)
  have hxd : HasStrictFDerivAt x L C.nu :=
    s.hasStrictFDerivAt.comp C.nu (hdiffI.comp C.nu j.hasStrictFDerivAt)
  let P : H → H := fun w => C.chart (x w)
  let DP := C.tangent.comp L
  have hC : HasStrictFDerivAt C.chart C.tangent (x C.nu) := by
    rw [hxbase]
    exact C.chart_deriv
  have hPD : HasStrictFDerivAt P DP C.nu := hC.comp C.nu hxd
  have hDP : ‖DP‖ ≤ 1 / a := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    obtain ⟨u, w, hpair⟩ : ∃ u w, C.lin.symm (j v) = (u, w) := by
      exact ⟨_, _, Prod.eta _ |>.symm⟩
    have hlin : C.lin (u,w) = j v := by
      rw [← hpair, ContinuousLinearEquiv.apply_symm_apply]
    rw [C.lin_apply, hj] at hlin
    have hw : w = v := congrArg Prod.snd hlin
    have hz : C.shape u + (innerSL ℝ v).comp C.tangent = 0 := by
      rw [← hw]
      exact congrArg Prod.fst hlin
    have hshape : ‖C.shape u‖ ≤ ‖v‖ := by
      have heq : C.shape u = - (innerSL ℝ v).comp C.tangent := eq_neg_of_add_eq_zero_left hz
      rw [heq, norm_neg]
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro y
      rw [ContinuousLinearMap.comp_apply]
      have hv : ‖innerSL ℝ v‖ ≤ ‖v‖ := by
        calc
          _ ≤ ‖innerSL ℝ‖ * ‖v‖ := (innerSL ℝ).le_opNorm v
          _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ) (norm_nonneg _)
          _ = _ := one_mul _
      exact ((innerSL ℝ v).le_opNorm (C.tangent y)).trans
        (mul_le_mul hv (C.tangent_bound y) (norm_nonneg _) (norm_nonneg _))
    have hLu : L v = u := by
      change (C.lin.symm (j v)).1 = u
      rw [hpair]
    change ‖C.tangent (L v)‖ ≤ 1 / a * ‖v‖
    rw [hLu]
    have hu : ‖u‖ ≤ ‖v‖ / a :=
      (le_div_iff₀ ha).2 (by simpa only [mul_comm] using (C.curvature u).trans hshape)
    calc
      _ ≤ ‖v‖ / a := (C.tangent_bound u).trans hu
      _ = _ := by ring
  let K : NNReal := ⟨2 / a, by positivity⟩
  have hK : ‖DP‖₊ < K := by
    change ‖DP‖ < 2 / a
    exact hDP.trans_lt (div_lt_div_of_pos_right (by norm_num) ha)
  obtain ⟨S, hS, hLip⟩ := hPD.exists_lipschitzOnWith_of_nnnorm_lt K hK
  have hRight := C.normal_deriv.eventually_right_inverse
  have hjt : Tendsto j (𝓝 C.nu) (𝓝 (normalMap C.chart (0, C.nu))) := by
    rw [← hjb]
    exact j.continuous.continuousAt
  have hEq : ∀ᶠ w in 𝓝 C.nu, normalMap C.chart (I (j w)) = (0, w) := by
    filter_upwards [hjt.eventually hRight] with w h
    simpa only [hj] using h
  have hxt : Tendsto x (𝓝 C.nu) (𝓝 0) := by
    rw [← hxbase]
    exact hxd.continuousAt
  have hSe : ∀ᶠ w in 𝓝 C.nu, w ∈ S := hS
  have hAll := hSe.and (hEq.and (hxt.eventually C.chart_valid))
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp hAll
  refine ⟨r, hr, fun w hw => ?_⟩
  obtain ⟨hwS, hEqw, hM, hN⟩ := hsub hw
  refine ⟨P w, hM, ?_, ?_⟩
  · apply hN
    have hsecond : (I (j w)).2 = w := congrArg Prod.snd hEqw
    have hpair : I (j w) = (x w, w) := Prod.ext rfl hsecond
    rw [← hpair, hEqw]
  · have h := hLip.dist_le_mul w hwS C.nu (mem_of_mem_nhds hS)
    have hcoe : (K : ℝ) = 2 / a := rfl
    simpa only [P, hxbase, hcoe] using h

private theorem graph_chart_valid (C : LocalGraph E H) :
    ∀ᶠ x in 𝓝 (0 : E), C.chart x ∈ C.manifold ∧
      ∀ w, normalCovector C.chart w x = 0 → IsNormalAt C.manifold (C.chart x) w := by
  have hs : ContDiffAt ℝ 2 C.chart 0 := mem_of_mem_nhds C.smooth
  have hc : ContinuousAt C.chart 0 := hs.continuousAt
  have hgraph := hc.tendsto.eventually (eventually_eventually_nhds.mpr C.graph_at)
  filter_upwards [C.chart_mem, C.project_chart, C.smooth, hgraph] with x hx hproj hsm hrec
  refine ⟨hx, fun w hn curve velocity hcurve hmem hvel => ?_⟩
  have hcoords : HasFDerivAt (fun t => C.projection (curve t - C.chart 0))
      (C.projection.comp velocity) 0 :=
    C.projection.hasFDerivAt.comp 0 (hvel.sub_const _)
  have hzero : C.projection (curve 0 - C.chart 0) = x := by rwa [hcurve]
  have hchart : HasFDerivAt C.chart (fderiv ℝ C.chart x)
      (C.projection (curve 0 - C.chart 0)) := by
    rw [hzero]
    exact (hsm.differentiableAt (by decide)).hasFDerivAt
  have hrec_at : ∀ᶠ r in 𝓝 (curve 0),
      r ∈ C.manifold → C.chart (C.projection (r - C.chart 0)) = r := by rwa [hcurve]
  have hrec_curve := hvel.continuousAt.tendsto.eventually hrec_at
  have heq : (fun t => C.chart (C.projection (curve t - C.chart 0))) =ᶠ[𝓝 (0 : ℝ)] curve := by
    filter_upwards [hrec_curve, hmem] with t ht htm
    exact ht htm
  have hD : HasFDerivAt curve ((fderiv ℝ C.chart x).comp (C.projection.comp velocity)) 0 :=
    (hchart.comp 0 hcoords).congr_of_eventuallyEq heq.symm
  rw [hvel.unique hD]
  exact DFunLike.congr_fun hn (C.projection (velocity 1))

private theorem graph_normal_base (C : LocalGraph E H) (ν : H)
    (hn : IsNormalAt C.manifold (C.chart 0) ν) :
    normalMap C.chart (0, ν) = (0, ν) := by
  have hs : ContDiffAt ℝ 2 C.chart 0 := mem_of_mem_nhds C.smooth
  have hchart : HasFDerivAt C.chart (fderiv ℝ C.chart 0) 0 :=
    (hs.differentiableAt (by decide)).hasFDerivAt
  change (normalCovector C.chart ν 0, ν) = (0, ν)
  congr 1
  ext u
  let line : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have hz : line 0 = 0 := map_zero line
  have hline : Tendsto line (𝓝 0) (𝓝 (0 : E)) := by
    rw [← hz]
    exact line.continuous.continuousAt
  have hD : HasFDerivAt (C.chart ∘ line) ((fderiv ℝ C.chart 0).comp line) 0 := by
    have h : HasFDerivAt C.chart (fderiv ℝ C.chart 0) (line 0) := by rwa [hz]
    exact h.comp 0 line.hasFDerivAt
  have hu := hn (C.chart ∘ line) _ (by simp [hz]) (hline.eventually C.chart_mem) hD
  simpa [normalCovector, line] using hu

variable [CompleteSpace E] [CompleteSpace H] in
private noncomputable def normalChartOfGraph [FiniteDimensional ℝ E]
    (C : LocalGraph E H) (ν : H) {a : ℝ} (ha : 0 < a)
    (hn : IsNormalAt C.manifold (C.chart 0) ν)
    (hc : ∀ u : E, a * ‖u‖ ^ 2 ≤ secondFundamentalForm C.chart ν u u) :
    NormalChart E H a := by
  let T := fderiv ℝ C.chart 0
  let A := secondFundamentalForm C.chart ν
  let X := fderiv ℝ (fderiv ℝ C.chart) 0
  let B : H →L[ℝ] (E →L[ℝ] H) →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ E H ℝ).comp (innerSL ℝ)
  let F := ContinuousLinearMap.fst ℝ E H
  let S := ContinuousLinearMap.snd ℝ E H
  have hC : ContDiffAt ℝ 2 C.chart 0 := mem_of_mem_nhds C.smooth
  have hX : HasStrictFDerivAt (fderiv ℝ C.chart) X 0 :=
    (hC.fderiv_right (m := 1) (by decide)).hasStrictFDerivAt (by decide)
  have hCov : HasFDerivAt (normalCovector C.chart ν) ((B ν).comp X) 0 :=
    (B ν).hasFDerivAt.comp 0 hX.hasFDerivAt
  have hA : A = (B ν).comp X := hCov.fderiv
  let J := (A.comp F + (B.flip T).comp S).prod S
  have hJ (x : E) (w : H) : J (x, w) = (A x + (innerSL ℝ w).comp T, w) := rfl
  have hDX : HasStrictFDerivAt (fun z : E × H => fderiv ℝ C.chart z.1)
      (X.comp F) (0, ν) := hX.comp (0, ν) F.hasStrictFDerivAt
  have hDJ : HasStrictFDerivAt (normalMap C.chart) J (0, ν) := by
    have hB := B.hasStrictFDerivAt_of_bilinear (S.hasStrictFDerivAt (x := (0, ν))) hDX
    have hfirst : HasStrictFDerivAt
        (fun z : E × H => normalCovector C.chart z.2 z.1)
        (((B ν).comp X).comp F + (B.flip T).comp S) (0, ν) := hB
    rw [← hA] at hfirst
    exact hfirst.prodMk (S.hasStrictFDerivAt (x := (0, ν)))
  have hbound (u : E) : a * ‖u‖ ≤ ‖A u‖ := by
    by_cases hu : u = 0
    · simp [hu]
    have hpos := norm_pos_iff.mpr hu
    have hmul : (a * ‖u‖) * ‖u‖ ≤ ‖A u‖ * ‖u‖ := calc
      (a * ‖u‖) * ‖u‖ = a * ‖u‖ ^ 2 := by ring
      _ ≤ A u u := hc u
      _ ≤ |A u u| := le_abs_self _
      _ ≤ ‖A u‖ * ‖u‖ := by simpa only [Real.norm_eq_abs] using (A u).le_opNorm u
    by_contra! hlt
    exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right hlt hpos)
  have hAinj : Function.Injective A := by
    intro u v huv
    by_contra hne
    have hzero : A (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hz := hbound (u - v)
    rw [hzero, norm_zero] at hz
    exact (not_lt_of_ge hz) (mul_pos ha (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ E).toLinearEquiv.finrank_eq
  let eA := LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap hAinj hdim
  have hAsurj : Function.Surjective A := eA.surjective
  have hJinj : Function.Injective J := by
    rintro ⟨u, w⟩ ⟨v, z⟩ h
    rw [hJ, hJ] at h
    have hw : w = z := congrArg Prod.snd h
    subst z
    exact Prod.ext (hAinj (add_right_cancel (congrArg Prod.fst h))) rfl
  have hJsurj : Function.Surjective J := by
    rintro ⟨f, w⟩
    obtain ⟨u, hu⟩ := hAsurj (f - (innerSL ℝ w).comp T)
    exact ⟨(u,w), by rw [hJ, hu, sub_add_cancel]⟩
  let eJ := ContinuousLinearEquiv.ofBijective J
    (LinearMap.ker_eq_bot.mpr hJinj) (LinearMap.range_eq_top.mpr hJsurj)
  exact {
    manifold := C.manifold
    normal := IsNormalAt C.manifold
    chart := C.chart
    nu := ν
    tangent := T
    tangent_bound := fun u => (C.tangent_norm u).le
    chart_deriv := hC.hasStrictFDerivAt (by decide)
    chart_valid := graph_chart_valid C
    normal_base := graph_normal_base C ν hn
    shape := A
    curvature := hbound
    lin := eJ
    lin_apply := hJ
    normal_deriv := by rw [ContinuousLinearEquiv.coe_ofBijective]; exact hDJ
  }

end OMA.P_mo_387118

open OMA.S_mo_387118 Filter MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_387118.main := by
  intro E H _ _ _ _ _ _ _ _ G ν a b _ hn ha _ hc
  let C := OMA.P_mo_387118.normalChartOfGraph G ν ha hn (fun u => (hc u).1)
  obtain ⟨r, hr, h⟩ := OMA.P_mo_387118.candidate_bound ha C
  refine ⟨r, hr, ?_⟩
  intro δ hδ hδr μ _ closest hclosest
  calc
    _ ≤ ∫⁻ _, ENNReal.ofReal (2 * δ / a) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hclosest] with e he
      have hd : dist (C.nu + δ • e) C.nu = δ := by
        rw [dist_eq_norm]
        simp [norm_smul, Real.norm_eq_abs, abs_of_pos hδ, he.1]
      obtain ⟨q, hq, hn, hqdist⟩ := h (C.nu + δ • e) (by rw [hd]; exact hδr)
      apply ENNReal.ofReal_le_ofReal
      have hcompare := he.2.2.2 q hq hn
      calc
        _ ≤ dist q (C.chart 0) := hcompare
        _ ≤ (2 / a) * dist (C.nu + δ • e) C.nu := hqdist
        _ = _ := by rw [hd]; ring
    _ = _ := by simp
