import OMAStatements.S_mo_191665

/-
Crux. Let M = ℝ × (AddCircle 1)³ with the diagonal metric
dt² + a(t)² dx² + b(t)² dy² + c(t)² dz², where a(t) = exp(-t),
b(t) = exp(exp(3t) - exp(-3t)), w(t) = 1 / (exp(3t) + exp(-3t)),
and c(t) = w(t)/(a(t)b(t)). Let μ be its Riemannian volume and J the
classical jet of (t,x,y,z) ↦ cos(2πx). For every K : Jet 4 M such that
IsBoundedC2 K and InSobolev 1 μ K, the function
u(t) = 2 ∫_[0,1]³ cos(2πx) K.value(t,x,y,z) dx dy dz
is continuously differentiable, tends to zero at +∞, and for every t > 0
  exp(-3t) |1 - u(t)| ≤ 4 w(t) ∫_[0,1]³ |J.value - K.value|
  |u′(t)| ≤ (2/3) w(t) ∫_[0,1]³ |J.hessian - K.hessian|_g .
The first estimate uses exp(-3t) ≤ 2 w(t). Periodicity in y makes the
integral of ∂yy K vanish, so the yy unit Hessian component detects
b′(t)/b(t) times ∂t K. Integration by parts in x bounds |u(t)| by
a constant times a(t) times the uniform bound on the differential.
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal

private theorem averaged_trace_bound
    {u du A H : ℝ → ℝ}
    (hdu : Continuous du)
    (hu : ∀ t : ℝ, HasDerivAt u (du t) t)
    (hlim : Tendsto u atTop (𝓝 0))
    (hA : IntegrableOn A (Ioi 0))
    (hH : IntegrableOn H (Ioi 0))
    (hval : ∀ t > 0, Real.exp (-3 * t) * |1 - u t| ≤ A t)
    (hd : ∀ t > 0, |du t| ≤ H t) :
    Real.exp (-3) ≤ (∫ t in Ioi (0 : ℝ), A t) + ∫ t in Ioi (0 : ℝ), H t := by
  have hdint : IntegrableOn du (Ioi 0) :=
    hH.mono' hdu.aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact (Real.norm_eq_abs _).symm ▸ hd t ht)
  have hHpos : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ H t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (abs_nonneg _).trans (hd t ht)
  have hApos : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ A t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans (hval t ht)
  let totalH := ∫ t in Ioi (0 : ℝ), H t
  have htotalH : 0 ≤ totalH := integral_nonneg_of_ae hHpos
  have hpoint (t : ℝ) (ht : 0 ≤ t) : |u t| ≤ totalH := by
    have hs : Ioi t ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi ht
    have hint := hdint.mono_set hs
    have hcalc := integral_Ioi_of_hasDerivAt_of_tendsto'
      (a := t) (fun x _ ↦ hu x) hint hlim
    calc
      |u t| = ‖∫ s in Ioi t, du s‖ := by rw [hcalc, zero_sub, norm_neg, Real.norm_eq_abs]
      _ ≤ ∫ s in Ioi t, ‖du s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioi (0 : ℝ), ‖du s‖ :=
        setIntegral_mono_set hdint.norm (.of_forall fun _ ↦ norm_nonneg _) hs.eventuallyLE
      _ ≤ totalH := by
        apply integral_mono_ae hdint.norm hH
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        simpa only [Real.norm_eq_abs] using hd x hx
  have hstrip (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : Real.exp (-3) ≤ A t + totalH := by
    have h₁ : 1 ≤ |1 - u t| + |u t| := by
      simpa using abs_add_le (1 - u t) (u t)
    have h₂ : Real.exp (-3) ≤ Real.exp (-3 * t) := Real.exp_le_exp.mpr (by linarith [ht.2])
    have h₃ : Real.exp (-3) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    calc
      Real.exp (-3) ≤ Real.exp (-3) * (|1 - u t| + |u t|) := by
        simpa using mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (-3)).le
      _ ≤ A t + totalH := by
        rw [mul_add]
        exact add_le_add
          ((mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans (hval t ht.1))
          ((mul_le_of_le_one_left (abs_nonneg _) h₃).trans (hpoint t ht.1.le))
  have hset : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have hAs := hA.mono_set hset
  have hmass : volume.real (Ioc (0 : ℝ) 1) = 1 := by
    simp [Measure.real, Real.volume_Ioc]
  letI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩
  calc
    Real.exp (-3) = ∫ t in Ioc (0 : ℝ) 1, Real.exp (-3) := by
      rw [setIntegral_const, hmass, one_smul]
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, (A t + totalH) := by
      apply integral_mono_ae (integrable_const _) (hAs.add (integrable_const _))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hstrip t ht
    _ = (∫ t in Ioc (0 : ℝ) 1, A t) + totalH := by
      rw [integral_add hAs (integrable_const _), setIntegral_const, hmass, one_smul]
    _ ≤ (∫ t in Ioi (0 : ℝ), A t) + ∫ t in Ioi (0 : ℝ), H t :=
      add_le_add (setIntegral_mono_set hA hApos hset.eventuallyLE) le_rfl

open Bornology Bundle Filter Manifold Set Topology
open scoped Bundle ContDiff Topology Manifold Matrix
open OMA.S_mo_191665

namespace OMA.AffineQuotient

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M]
variable (q : E →+ M) (hq : IsLocalHomeomorph q) (hs : Function.Surjective q)

private def charted (chart : M → OpenPartialHomeomorph M E)
    (hsrc : ∀ x, x ∈ (chart x).source) : ChartedSpace E M where
  atlas := range chart
  chartAt := chart
  mem_chart_source := hsrc
  chart_mem_atlas := mem_range_self

include hq in
private theorem locally_eq_add (f : E → E) {s : Set E} (hsopen : IsOpen s)
    (hf : ContinuousOn f s) (hproj : ∀ z ∈ s, q (f z) = q z) {y : E} (hy : y ∈ s) :
    f =ᶠ[𝓝 y] (fun z ↦ z + (f y - y)) := by
  let F : E → E := fun z ↦ f z - z
  have hF : ContinuousAt F y :=
    ((hf y hy).continuousAt (hsopen.mem_nhds hy)).sub continuousAt_id
  obtain ⟨e, he, heq⟩ := hq (F y)
  have hqs (z : E) (hz : z ∈ s) : q (F z) = 0 := by
    simp [F, hproj z hz]
  filter_upwards [hsopen.mem_nhds hy, hF.preimage_mem_nhds (e.open_source.mem_nhds he)]
    with z hz hez
  have hFz : F z = F y :=
    e.injOn hez he (by rw [← heq, hqs z hz, hqs y hy])
  change f z - z = f y - y at hFz
  exact (sub_eq_iff_eq_add.mp hFz).trans (add_comm _ _)

include hq in
private theorem smooth (chart : M → OpenPartialHomeomorph M E)
    (hsrc : ∀ x, x ∈ (chart x).source)
    (hinv : ∀ x, ⇑(chart x).symm = q) : letI := charted chart hsrc
    IsManifold (modelWithCornersSelf ℝ E) ∞ M := by
  letI := charted chart hsrc
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
  let e := (chart x).symm.trans (chart x')
  change ContDiffOn ℝ ∞ (fun y ↦ e y) (id ⁻¹' e.source ∩ range id)
  rw [preimage_id_eq, range_id, inter_univ]
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.congr_of_eventuallyEq
    (f := fun z : E ↦ z + (e y - y))
    (contDiffAt_id.add contDiffAt_const)
  refine locally_eq_add q hq e e.open_source e.continuousOn ?_ hy
  intro z hz
  calc
    q (e z) = (chart x').symm (e z) := (congrFun (hinv x') (e z)).symm
    _ = (chart x).symm z := (chart x').left_inv hz.2
    _ = q z := congrFun (hinv x) z

end

end OMA.AffineQuotient

namespace OMA.AffineQuotient

private abbrev Periodic := AddCircle (1 : ℝ)
private abbrev Cylinder := ℝ × Periodic × Periodic × Periodic
private abbrev E4 := Coordinates 4

private noncomputable def coordinatesProd : E4 ≃ₜ (ℝ × ℝ × ℝ × ℝ) where
  toFun v := (v 0, v 1, v 2, v 3)
  invFun x := WithLp.toLp 2 ![x.1, x.2.1, x.2.2.1, x.2.2.2]
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun :=
    (PiLp.continuous_apply 2 _ 0).prodMk
      ((PiLp.continuous_apply 2 _ 1).prodMk
        ((PiLp.continuous_apply 2 _ 2).prodMk (PiLp.continuous_apply 2 _ 3)))
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ by fin_cases i <;> change Continuous _ <;> fun_prop)

private noncomputable def cover : E4 →+ Cylinder where
  toFun v := (v 0, (v 1 : Periodic), (v 2 : Periodic), (v 3 : Periodic))
  map_zero' := by simp [AddCircle.coe_zero]
  map_add' v w := by
    change (v 0 + w 0, ((v 1 + w 1 : ℝ) : Periodic), ((v 2 + w 2 : ℝ) : Periodic),
      ((v 3 + w 3 : ℝ) : Periodic)) =
      (v 0, (v 1 : Periodic), (v 2 : Periodic), (v 3 : Periodic)) +
      (w 0, (w 1 : Periodic), (w 2 : Periodic), (w 3 : Periodic))
    simp [AddCircle.coe_add]

private theorem cover_local : IsLocalHomeomorph cover := by
  intro v
  obtain ⟨e₁, he₁, heq₁⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) (v 1)
  obtain ⟨e₂, he₂, heq₂⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) (v 2)
  obtain ⟨e₃, he₃, heq₃⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) (v 3)
  let ee := (OpenPartialHomeomorph.refl ℝ).prod (e₁.prod (e₂.prod e₃))
  refine ⟨coordinatesProd.toOpenPartialHomeomorph.trans ee, ⟨trivial, ?_⟩, ?_⟩
  · exact ⟨trivial, he₁, he₂, he₃⟩
  · funext u
    change (u 0, (u 1 : Periodic), (u 2 : Periodic), (u 3 : Periodic)) =
      (u 0, e₁ (u 1), e₂ (u 2), e₃ (u 3))
    rw [congrFun heq₁ (u 1), congrFun heq₂ (u 2), congrFun heq₃ (u 3)]

private theorem cover_surjective : Function.Surjective cover := by
  rintro ⟨t, x, y, z⟩
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) x
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) y
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) z
  exact ⟨coordinatesProd.symm (t, r, s, u), rfl⟩

private noncomputable def circleCut (x : Periodic) : ℝ :=
  (AddCircle.equivIco 1 0 x : ℝ) - 1 / 2

private theorem mem_circleChart (x : Periodic) :
    x ∈ (AddCircle.openPartialHomeomorphCoe 1 (circleCut x)).target := by
  let u : ℝ := AddCircle.equivIco 1 0 x
  have hu : u ∈ Ioo (circleCut x) (circleCut x + 1) := by
    change u - 1 / 2 < u ∧ u < (u - 1 / 2) + 1
    constructor <;> linarith
  have hm := (AddCircle.openPartialHomeomorphCoe 1 (circleCut x)).map_source hu
  exact (AddCircle.equivIco 1 0).symm_apply_apply x ▸ hm

private noncomputable def cylinderCoverChart (x : Cylinder) :
    OpenPartialHomeomorph E4 Cylinder :=
  coordinatesProd.toOpenPartialHomeomorph.trans
    ((OpenPartialHomeomorph.refl ℝ).prod
      ((AddCircle.openPartialHomeomorphCoe 1 (circleCut x.2.1)).prod
        ((AddCircle.openPartialHomeomorphCoe 1 (circleCut x.2.2.1)).prod
          (AddCircle.openPartialHomeomorphCoe 1 (circleCut x.2.2.2)))))

private theorem mem_cylinderCoverChart_target (x : Cylinder) :
    x ∈ (cylinderCoverChart x).target := by
  refine ⟨⟨trivial, mem_circleChart _, mem_circleChart _, mem_circleChart _⟩, trivial⟩

private theorem cylinderCoverChart_apply (x : Cylinder) : ⇑(cylinderCoverChart x) = cover := rfl

private noncomputable local instance cylinderCharted : ChartedSpace (Coordinates 4) Cylinder :=
  charted (fun x ↦ (cylinderCoverChart x).symm) mem_cylinderCoverChart_target

private local instance cylinderManifold : IsManifold (Model 4) ∞ Cylinder :=
  smooth cover cover_local (fun x ↦ (cylinderCoverChart x).symm)
    mem_cylinderCoverChart_target cylinderCoverChart_apply

private theorem cover_continuous : Continuous cover :=
  cover_local.continuous

private theorem extChart_coe (x : Cylinder) :
    ⇑(extChartAt (Model 4) x) = chartAt E4 x := rfl

private theorem extChart_symm (x : Cylinder) :
    ⇑(extChartAt (Model 4) x).symm = cover :=
  cylinderCoverChart_apply x

private theorem cover_section (x : Cylinder) {p : Cylinder} (hp : p ∈ (chartAt E4 x).source) :
    cover (chartAt E4 x p) = p := by
  rw [← extChart_symm x, ← extChart_coe x]
  exact (extChartAt (Model 4) x).left_inv (by rwa [extChartAt_source])

private theorem cover_chart_eventually (x : Cylinder) (u : E4)
    (hu : cover u ∈ (chartAt E4 x).source) :
    (chartAt E4 x ∘ cover) =ᶠ[𝓝 u]
      (fun v ↦ v + (chartAt E4 x (cover u) - u)) := by
  let e := chartAt E4 x
  apply locally_eq_add cover cover_local (e ∘ cover)
    (e.open_source.preimage cover_continuous) (e.continuousOn.comp cover_continuous.continuousOn (fun _ h ↦ h))
  · intro v hv
    exact cover_section x hv
  · exact hu

private theorem cover_hasMFDerivAt (u : E4) :
    HasMFDerivAt (Model 4) (Model 4) cover u (ContinuousLinearMap.id ℝ E4) := by
  refine ⟨cover_continuous.continuousAt, ?_⟩
  have h := cover_chart_eventually (cover u) u (mem_chart_source E4 (cover u))
  have H : HasFDerivAt (fun v : E4 ↦ v + (chartAt E4 (cover u) (cover u) - u))
      (ContinuousLinearMap.id ℝ E4) u := (hasFDerivAt_id u).add_const _
  change HasFDerivWithinAt (chartAt E4 (cover u) ∘ cover)
    (ContinuousLinearMap.id ℝ E4) (range (Model 4)) u
  exact (H.congr_of_eventuallyEq h).hasFDerivWithinAt

private theorem tangentCoord_eq {x y z : Cylinder} (hx : z ∈ (chartAt E4 x).source)
    (hy : z ∈ (chartAt E4 y).source) :
    tangentCoordChange (Model 4) x y z = ContinuousLinearMap.id ℝ E4 := by
  rw [tangentCoordChange_def, extChart_symm, extChart_coe]
  have h : cover (chartAt E4 x z) ∈ (chartAt E4 y).source := by
    rwa [cover_section x hx]
  have H := (hasFDerivAt_id (𝕜 := ℝ) (chartAt E4 x z)).add_const
    (chartAt E4 y (cover (chartAt E4 x z)) - chartAt E4 x z)
  rw [show range (Model 4) = univ from range_id, fderivWithin_univ]
  exact (H.congr_of_eventuallyEq (cover_chart_eventually y _ h)).fderiv

private theorem cover_smooth {k : WithTop ℕ∞} : ContMDiff (Model 4) (Model 4) k cover := by
  intro u
  rw [contMDiffAt_iff]
  refine ⟨cover_continuous.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChart_coe, chartAt_self_eq, mfld_simps]
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq
    (cover_chart_eventually (cover u) u (mem_chart_source E4 (cover u)))).contDiffWithinAt

private theorem smooth_of_cover {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : WithTop ℕ∞} {f : Cylinder → F} (hf : ContDiff ℝ k (f ∘ cover)) :
    ContMDiff (Model 4) (modelWithCornersSelf ℝ F) k f := by
  intro x
  rw [contMDiffAt_iff_source, extChart_symm, show range (Model 4) = univ from range_id,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  exact hf.contDiffAt

private theorem coordinateVector_eq (x : Cylinder) (y : E4) (i : Fin 4) :
    coordinateVector x y i = EuclideanSpace.single i (1 : ℝ) := by
  change (mfderiv (Model 4) (Model 4) (extChartAt (Model 4) x).symm y : E4 →L[ℝ] E4) _ = _
  rw [extChart_symm, (cover_hasMFDerivAt y).mfderiv]
  rfl

private noncomputable def X (i : Fin 4) : E4 →L[ℝ] ℝ :=
  PiLp.proj 2 _ i

private noncomputable def e (i : Fin 4) : E4 := EuclideanSpace.single i 1

private theorem e_apply (i j : Fin 4) : e i j = if j = i then 1 else 0 := by
  simp [e, EuclideanSpace.single_apply]

private noncomputable def rescale (r : Fin 4 → ℝ) : E4 →L[ℝ] E4 :=
  ∑ i, (r i) • (X i).smulRight (e i)

private theorem rescale_apply (r : Fin 4 → ℝ) (v : E4) (j : Fin 4) :
    rescale r v j = r j * v j := by
  change X j (rescale r v) = r j * v j
  simp only [rescale, ContinuousLinearMap.sum_apply, map_sum,
    ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply]
  simp only [X, PiLp.proj_apply, e_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem rescale_inv (r : Fin 4 → ℝ) (hr : ∀ i, r i ≠ 0) (v : E4) :
    rescale (fun i ↦ (r i)⁻¹) (rescale r v) = v := by
  ext i
  simp only [rescale_apply, ← mul_assoc, inv_mul_cancel₀ (hr i), one_mul]

private noncomputable def diagonal (r : Fin 4 → ℝ) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  ∑ i, r i ^ 2 • (X i).smulRight (X i)

private theorem diagonal_apply (r : Fin 4 → ℝ) (v w : E4) :
    diagonal r v w = ∑ i, r i ^ 2 * v i * w i := by
  simp only [diagonal, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, X, PiLp.proj_apply, mul_assoc]

private theorem diagonal_sq (r : Fin 4 → ℝ) (v : E4) :
    diagonal r v v = ‖rescale r v‖ ^ 2 := by
  rw [diagonal_apply, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [rescale_apply]
  ring

private theorem diagonal_pos (r : Fin 4 → ℝ) (hr : ∀ i, r i ≠ 0) {v : E4} (hv : v ≠ 0) :
    0 < diagonal r v v := by
  rw [diagonal_sq]
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro H
  apply hv
  rw [← rescale_inv r hr v, H, map_zero]

private theorem diagonal_bounded (r : Fin 4 → ℝ) (hr : ∀ i, r i ≠ 0) :
    IsVonNBounded ℝ {v : E4 | diagonal r v v < 1} := by
  apply (NormedSpace.isVonNBounded_ball ℝ E4 ‖rescale (fun i ↦ (r i)⁻¹)‖).subset
  intro v hv
  have hn : ‖rescale r v‖ < 1 := by
    rw [mem_setOf_eq, diagonal_sq] at hv
    nlinarith [norm_nonneg (rescale r v)]
  by_cases hz : ‖rescale (fun i ↦ (r i)⁻¹)‖ = 0
  · have hmap := norm_eq_zero.mp hz
    have he : e 0 = 0 :=
      (rescale_inv r hr (e 0)).symm.trans (by simp [hmap])
    have := congrArg (fun v : E4 ↦ v 0) he
    simp [e_apply] at this
  rw [Metric.mem_ball, dist_zero_right, ← rescale_inv r hr v]
  exact (ContinuousLinearMap.le_opNorm _ _).trans_lt
    (mul_lt_of_lt_one_right (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)) hn)

private theorem diagonal_smooth {k : WithTop ℕ∞} {r : ℝ → Fin 4 → ℝ}
    (hr : ∀ i, ContDiff ℝ k (fun t ↦ r t i)) :
    ContDiff ℝ k (fun t ↦ diagonal (r t)) := by
  rw [contDiff_clm_apply_iff]
  intro v
  rw [contDiff_clm_apply_iff]
  intro w
  simp only [diagonal_apply]
  exact ContDiff.sum (fun i _ ↦ (((hr i).pow 2).mul contDiff_const).mul contDiff_const)

private theorem diagonal_single (r : Fin 4 → ℝ) (i j : Fin 4) :
    diagonal r (e i) (e j) = if i = j then r i ^ 2 else 0 := by
  rw [diagonal_apply]
  simp only [e_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  by_cases h : i = j <;> simp [h, eq_comm]

private theorem component_bound {r : Fin 4 → ℝ} (hr : ∀ i, 0 < r i)
    {v : E4} (hv : diagonal r v v ≤ 1) (i : Fin 4) : |v i| ≤ (r i)⁻¹ := by
  have H : (r i * v i) ^ 2 ≤ diagonal r v v := by
    rw [diagonal_sq, EuclideanSpace.real_norm_sq_eq, ← rescale_apply]
    exact Finset.single_le_sum (f := fun j ↦ (rescale r v j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [← one_div, le_div_iff₀ (hr i)]
  have hh := H.trans hv
  rw [mul_pow, ← sq_abs (v i)] at hh
  nlinarith [mul_nonneg (abs_nonneg (v i)) (hr i).le]

private noncomputable def a (t : ℝ) : ℝ := Real.exp (-t)
private noncomputable def b (t : ℝ) : ℝ := Real.exp (Real.exp (3 * t) - Real.exp (-3 * t))
private noncomputable def wgt (t : ℝ) : ℝ := (Real.exp (3 * t) + Real.exp (-3 * t))⁻¹
private noncomputable def c (t : ℝ) : ℝ := wgt t / (a t * b t)

private theorem wgt_pos (t : ℝ) : 0 < wgt t := by unfold wgt; positivity
private theorem abc_pos (t : ℝ) : 0 < a t ∧ 0 < b t ∧ 0 < c t := by
  have hw := wgt_pos t
  unfold a b c
  unfold a b
  exact ⟨Real.exp_pos _, Real.exp_pos _, by positivity⟩

private noncomputable def radius (t : ℝ) : Fin 4 → ℝ := ![1, a t, b t, c t]

private theorem radius_pos (t : ℝ) (i : Fin 4) : 0 < radius t i := by
  have H := abc_pos t
  fin_cases i <;> simp [radius, H.1, H.2.1, H.2.2]

private theorem radius_smooth (i : Fin 4) : ContDiff ℝ ∞ (fun t ↦ radius t i) := by
  fin_cases i
  · exact contDiff_const
  · change ContDiff ℝ ∞ a
    unfold a
    fun_prop
  · change ContDiff ℝ ∞ b
    unfold b
    fun_prop
  · change ContDiff ℝ ∞ c
    unfold c wgt a b
    apply ContDiff.div
    · apply ContDiff.inv
      · fun_prop
      · intro t
        positivity
    · fun_prop
    · intro t
      positivity

private theorem diag_on_cover :
    ContDiff ℝ ∞ ((fun x : Cylinder ↦ diagonal (radius x.1)) ∘ cover) :=
  (diagonal_smooth radius_smooth).comp (X 0).contDiff

private theorem tangentSymm_id {x z : Cylinder} (hz : z ∈ (chartAt E4 x).source) :
    (trivializationAt E4 (TangentSpace (Model 4)) x).symmL ℝ z =
      (ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hz]
  exact tangentCoord_eq hz (mem_chart_source E4 z)

private theorem tangentSymm_apply {x z : Cylinder} (hz : z ∈ (chartAt E4 x).source) (v : E4) :
    (trivializationAt E4 (TangentSpace (Model 4)) x).symm z v = v := by
  have hb : z ∈ (trivializationAt E4 (TangentSpace (Model 4)) x).baseSet := hz
  rw [← Trivialization.symmL_apply (R := ℝ) _ hb, tangentSymm_id hz]
  rfl

private theorem diagonal_symm (r : Fin 4 → ℝ) (v w : E4) :
    diagonal r v w = diagonal r w v := by
  simp only [diagonal_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

private noncomputable def metricInner (x : Cylinder) :
    TangentSpace (Model 4) x →L[ℝ] TangentSpace (Model 4) x →L[ℝ] ℝ :=
  diagonal (radius x.1)

private noncomputable def metric :
    ContMDiffRiemannianMetric (Model 4) ∞ E4 (TangentSpace (Model 4) (M := Cylinder)) where
  inner := metricInner
  symm x v w := diagonal_symm _ v w
  pos x v hv := diagonal_pos _ (fun i ↦ (radius_pos x.1 i).ne') hv
  isVonNBounded x := diagonal_bounded _ (fun i ↦ (radius_pos x.1 i).ne')
  contMDiff := by
    intro x
    erw [contMDiffAt_section]
    refine (smooth_of_cover diag_on_cover x).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E4 x).open_source.mem_nhds (mem_chart_source E4 x)] with z hz
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := Bundle.Trivial Cylinder ℝ)
      (show z ∈ (trivializationAt E4 (TangentSpace (Model 4)) x).baseSet from hz)
      (show z ∈ (trivializationAt E4 (TangentSpace (Model 4)) x).baseSet from hz)
      (show z ∈ (trivializationAt ℝ (Bundle.Trivial Cylinder ℝ) x).baseSet from trivial)]
    simp [tangentSymm_apply hz, metricInner] <;> rfl

private noncomputable local instance cylinderBundle : RiemannianBundle (TangentSpace (Model 4) (M := Cylinder)) :=
  ⟨metric.toRiemannianMetric⟩

private local instance cylinderSmoothBundle :
    IsContMDiffRiemannianBundle (Model 4) ∞ E4 (TangentSpace (Model 4) (M := Cylinder)) :=
  ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩

private local instance :
    IsContinuousRiemannianBundle E4 (TangentSpace (Model 4) (M := Cylinder)) :=
  ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩

private noncomputable local instance cylinderEMetric : EMetricSpace Cylinder :=
  .ofRiemannianMetric (Model 4) Cylinder

private noncomputable local instance : PseudoEMetricSpace Cylinder :=
  .ofRiemannianMetric (Model 4) Cylinder

private local instance cylinderRiemannian : IsRiemannianManifold (Model 4) Cylinder :=
  ⟨fun _ _ ↦ rfl⟩


private theorem fst_smooth :
    ContMDiff (Model 4) (modelWithCornersSelf ℝ ℝ) ∞ (Prod.fst : Cylinder → ℝ) :=
  smooth_of_cover (f := Prod.fst) (X 0).contDiff

private theorem mfderiv_fst (x : Cylinder) :
    (mfderiv (Model 4) (modelWithCornersSelf ℝ ℝ) (Prod.fst : Cylinder → ℝ) x : E4 →L[ℝ] ℝ) =
      X 0 := by
  obtain ⟨z, rfl⟩ := cover_surjective x
  have hc := (cover_hasMFDerivAt z)
  have H := mfderiv_comp z (fst_smooth.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    hc.mdifferentiableAt
  rw [hc.mfderiv] at H
  change (mfderiv (Model 4) (modelWithCornersSelf ℝ ℝ) (Prod.fst ∘ cover) z : E4 →L[ℝ] ℝ) =
    (mfderiv (Model 4) (modelWithCornersSelf ℝ ℝ) Prod.fst (cover z) : E4 →L[ℝ] ℝ) ∘L ContinuousLinearMap.id ℝ E4 at H
  have eq : (Prod.fst : Cylinder → ℝ) ∘ cover = X 0 := rfl
  rw [eq, mfderiv_eq_fderiv, (X 0).fderiv] at H
  apply ContinuousLinearMap.ext
  intro v
  exact (congrArg (fun L : E4 →L[ℝ] ℝ ↦ L v) H).symm

private theorem fst_norm_le (x : Cylinder) (v : TangentSpace (Model 4) x) :
    |(show E4 from v) 0| ≤ ‖v‖ := by
  have h : ((show E4 from v) 0) ^ 2 ≤ (rescale (radius x.1) v |> norm) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have H := Finset.single_le_sum (f := fun j ↦ (rescale (radius x.1) v j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 4))
    have he : rescale (radius x.1) (show E4 from v) 0 = (show E4 from v) 0 := by
      convert rescale_apply (radius x.1) (show E4 from v) 0 using 1
      exact (one_mul _).symm
    exact he ▸ H
  have hnorm : ‖v‖ ^ 2 = diagonal (radius x.1) (show E4 from v) (show E4 from v) := by
    rw [← real_inner_self_eq_norm_sq]
    rfl
  rw [diagonal_sq] at hnorm
  rw [← hnorm] at h
  nlinarith [norm_nonneg v, abs_nonneg ((show E4 from v) 0), sq_abs ((show E4 from v) 0)]

private theorem fst_lipschitz : LipschitzWith 1 (Prod.fst : Cylinder → ℝ) := by
  intro x y
  change edist x.1 y.1 ≤ (1 : ℝ≥0∞) * @edist Cylinder
    (show EDist Cylinder from (inferInstance : PseudoEMetricSpace Cylinder).toEDist) x y
  rw [one_mul, IsRiemannianManifold.out (I := Model 4) (M := Cylinder)]
  apply le_of_forall_gt
  intro r hr
  obtain ⟨γ, h0, h1, hγ, hlen, _, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
  have hs := (fst_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).comp hγ
  have hl := riemannianEDist_le_pathELength hs.contMDiffOn
    (show (Prod.fst ∘ γ) 0 = x.1 by simp [h0])
    (show (Prod.fst ∘ γ) 1 = y.1 by simp [h1]) zero_le_one
  rw [← IsRiemannianManifold.out (I := modelWithCornersSelf ℝ ℝ) (M := ℝ)] at hl
  refine hl.trans_lt ?_
  apply lt_of_le_of_lt _ hlen
  rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc]
  apply lintegral_mono
  intro t
  dsimp only
  rw [mfderiv_comp t (fst_smooth.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    (hγ.mdifferentiableAt one_ne_zero), ContinuousLinearMap.comp_apply, mfderiv_fst]
  rw [← ofReal_norm, ← ofReal_norm, norm_tangentSpace_vectorSpace]
  let z : TangentSpace (Model 4) (γ t) :=
    mfderiv (modelWithCornersSelf ℝ ℝ) (Model 4) γ t 1
  change ENNReal.ofReal ‖(X 0) (show E4 from z)‖ ≤ ENNReal.ofReal ‖z‖
  exact ENNReal.ofReal_le_ofReal ((Real.norm_eq_abs _).trans_le (fst_norm_le _ z))

private local instance unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private noncomputable local instance : UniformSpace Cylinder :=
  (inferInstance : PseudoEMetricSpace Cylinder).toUniformSpace

private local instance cylinderComplete : CompleteSpace Cylinder := by
  apply EMetric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨t, ht⟩ := cauchySeq_tendsto_of_complete (fst_lipschitz.uniformContinuous.comp_cauchySeq hu)
  have ht' := ht.eventually_mem (Icc_mem_nhds (show t - 1 < t by linarith)
    (show t < t + 1 by linarith))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ht'
  have hc : IsCompact (Icc (t - 1) (t + 1) ×ˢ (univ : Set (Periodic × Periodic × Periodic))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨x, _, hx⟩ := cauchySeq_tendsto_of_isComplete hc.isComplete
    (u := fun n ↦ u (n + N)) (fun n ↦ ⟨hN _ (by omega), trivial⟩)
    (hu.comp_tendsto ((tendsto_add_atTop_iff_nat N).2 tendsto_id))
  exact ⟨x, (tendsto_add_atTop_iff_nat N).1 hx⟩


private theorem coordinatesProd_volume : MeasurePreserving coordinatesProd := by
  let e₂ := (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
  let e₃ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr e₂)
  let e₄ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr e₃)
  have h₂ : MeasurePreserving e₂ := volume_preserving_finTwoArrow ℝ
  have h₃ : MeasurePreserving e₃ :=
    ((MeasurePreserving.id volume).prod h₂).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)
  have h₄ : MeasurePreserving e₄ :=
    ((MeasurePreserving.id volume).prod h₃).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0)
  exact h₄.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4))

private theorem cylinderCoverChart_volume (x : Cylinder) :
    MeasurePreserving cover (volume.restrict (cylinderCoverChart x).source) volume := by
  let s (z : Periodic) := Ioo (circleCut z) (circleCut z + 1)
  have H (z : Periodic) :
      MeasurePreserving ((↑) : ℝ → Periodic) (volume.restrict (s z)) volume := by
    dsimp [s]
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact AddCircle.measurePreserving_mk 1 _
  let S := (univ : Set ℝ) ×ˢ (s x.2.1 ×ˢ (s x.2.2.1 ×ˢ s x.2.2.2))
  have hS : MeasurableSet S := MeasurableSet.univ.prod
    (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
  have Hmap := (MeasurePreserving.id (volume : Measure ℝ)).prod
    ((H x.2.1).prod ((H x.2.2.1).prod (H x.2.2.2)))
  have Hmap' : MeasurePreserving
      (Prod.map (id : ℝ → ℝ)
        (Prod.map ((↑) : ℝ → Periodic) (Prod.map ((↑) : ℝ → Periodic) ((↑) : ℝ → Periodic))))
      (volume.restrict S) (volume : Measure Cylinder) := by
    simpa only [S, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] using Hmap
  have hsource : (cylinderCoverChart x).source = coordinatesProd ⁻¹' S := by
    ext v
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩
  rw [hsource]
  exact Hmap'.comp (coordinatesProd_volume.restrict_preimage hS)

private theorem coverChart_inv_measurable (x : Cylinder) :
    Measurable (cylinderCoverChart x).symm := by
  have H (z : Periodic) :
      Measurable (AddCircle.openPartialHomeomorphCoe 1 (circleCut z)).symm :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 (circleCut z)).measurable
  exact coordinatesProd.symm.continuous.measurable.comp
    ((measurable_fst.prodMk
      (((H x.2.1).comp (measurable_fst.comp measurable_snd)).prodMk
        (((H x.2.2.1).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
          ((H x.2.2.2).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))

private theorem preserve_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} (hf : MeasurePreserving f μ ν)
    {g : B → ℝ≥0∞} (hg : Measurable g) :
    MeasurePreserving f (μ.withDensity (g ∘ f)) (ν.withDensity g) := by
  refine ⟨hf.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs, ← hf.map_eq, setLIntegral_map hs hg hf.measurable]
  rfl

private theorem coverChart_weighted_volume (x : Cylinder) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    Measure.map (cylinderCoverChart x).symm
      (((volume : Measure Cylinder).withDensity (fun z ↦ f z.1)).restrict
        (cylinderCoverChart x).target) =
      ((volume : Measure E4).restrict (cylinderCoverChart x).source).withDensity
        (fun v ↦ f (v 0)) := by
  let e := cylinderCoverChart x
  let η := ((volume : Measure E4).restrict e.source).withDensity (fun v ↦ f (v 0))
  have hmap : MeasurePreserving cover η ((volume : Measure Cylinder).withDensity (fun z ↦ f z.1)) := by
    have H : Measurable (fun z : Cylinder ↦ f z.1) := hf.comp measurable_fst
    have H' := preserve_density (f := (cover : E4 → Cylinder))
      (g := fun z : Cylinder ↦ f z.1) (cylinderCoverChart_volume x) H
    exact H' 
  have ha : ∀ᵐ v ∂η, v ∈ e.source :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem e.open_source.measurableSet)
  have hb : ∀ᵐ z ∂((volume : Measure Cylinder).withDensity (fun z ↦ f z.1)), z ∈ e.target := by
    rw [← hmap.map_eq, ae_map_iff hmap.measurable.aemeasurable]
    · exact ha.mono (fun v hv ↦ e.map_source hv)
    · exact e.open_target.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem hb, ← hmap.map_eq,
    Measure.map_map (coverChart_inv_measurable x) hmap.measurable]
  calc
    Measure.map (e.symm ∘ cover) η = Measure.map id η := by
      apply Measure.map_congr
      exact ha.mono (fun v hv ↦ e.left_inv hv)
    _ = η := Measure.map_id


private theorem chartMetric_diagonal (x : Cylinder) (v : E4) :
    chartMetric x v = Matrix.diagonal (fun i ↦ radius (v 0) i ^ 2) := by
  ext i j
  unfold chartMetric
  rw [coordinateVector_eq, coordinateVector_eq, extChart_symm]
  exact (diagonal_single _ i j).trans (Matrix.diagonal_apply (fun i ↦ radius (v 0) i ^ 2) i j).symm

private theorem chartMetric_sqrt_det (x : Cylinder) (v : E4) :
    Real.sqrt (chartMetric x v).det = wgt (v 0) := by
  rw [chartMetric_diagonal, Matrix.det_diagonal, Fin.prod_univ_four]
  change Real.sqrt (1 ^ 2 * a (v 0) ^ 2 * b (v 0) ^ 2 * c (v 0) ^ 2) = _
  have h : a (v 0) * b (v 0) * c (v 0) = wgt (v 0) := by
    unfold c
    exact mul_div_cancel₀ _ (mul_ne_zero (abc_pos (v 0)).1.ne' (abc_pos (v 0)).2.1.ne')
  rw [show 1 ^ 2 * a (v 0) ^ 2 * b (v 0) ^ 2 * c (v 0) ^ 2 =
    (a (v 0) * b (v 0) * c (v 0)) ^ 2 by ring, h, Real.sqrt_sq (wgt_pos _).le]

private theorem partial_scalar (F : ℝ → ℝ) (v : E4) (i j : Fin 4)
    (hF : DifferentiableAt ℝ F (v j)) :
    partialDerivative (fun z : E4 ↦ F (z j)) i v =
      if j = i then deriv F (v j) else 0 := by
  rw [partialDerivative]
  have h := hF.hasDerivAt.comp_hasFDerivAt v (X j).hasFDerivAt
  change (fderiv ℝ (F ∘ X j) v) (e i) = _
  rw [h.fderiv]
  change deriv F (v j) * e i j = _
  by_cases h' : j = i <;> simp [e_apply, h']

private theorem chartMetric_partial (x : Cylinder) (v : E4) (i j l : Fin 4) :
    partialDerivative (fun z ↦ chartMetric x z j l) i v =
      if j = l ∧ i = 0 then deriv (fun t ↦ radius t j ^ 2) (v 0) else 0 := by
  by_cases hj : j = l
  · have h : (fun z ↦ chartMetric x z j l) = (fun z : E4 ↦ radius (z 0) j ^ 2) := by
      funext z
      subst l
      rw [chartMetric_diagonal, Matrix.diagonal_apply_eq]
    rw [h, partial_scalar _ v i 0 (((radius_smooth j).pow 2).differentiable (by simp) _)]
    by_cases hi : i = 0 <;> simp [hj, hi, eq_comm]
  · have h : (fun z ↦ chartMetric x z j l) = (fun _ : E4 ↦ 0) := by
      funext z
      rw [chartMetric_diagonal, Matrix.diagonal_apply_ne _ hj]
    simp [h, hj, partialDerivative]

private theorem chartMetric_inv (x : Cylinder) (v : E4) :
    (chartMetric x v)⁻¹ = Matrix.diagonal (fun i ↦ (radius (v 0) i ^ 2)⁻¹) := by
  rw [chartMetric_diagonal, Matrix.inv_diagonal]
  congr 1
  let d := (fun i ↦ radius (v 0) i ^ 2)
  let u : (Fin 4 → ℝ)ˣ :=
    ⟨d, fun i ↦ (d i)⁻¹, funext (fun i ↦ mul_inv_cancel₀ (pow_ne_zero 2 (radius_pos _ _).ne')),
      funext (fun i ↦ inv_mul_cancel₀ (pow_ne_zero 2 (radius_pos _ _).ne'))⟩
  exact Ring.inverse_unit u

private theorem christoffel_formula (x : Cylinder) (v : E4) (k i j : Fin 4) :
    christoffel x k i j v = (1 / 2) * (radius (v 0) k ^ 2)⁻¹ *
      ((if j = k ∧ i = 0 then deriv (fun t ↦ radius t j ^ 2) (v 0) else 0) +
       (if i = k ∧ j = 0 then deriv (fun t ↦ radius t i ^ 2) (v 0) else 0) -
       (if i = j ∧ k = 0 then deriv (fun t ↦ radius t i ^ 2) (v 0) else 0)) := by
  unfold christoffel
  simp only [chartMetric_inv, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, chartMetric_partial, mul_assoc]

private theorem b_deriv (t : ℝ) :
    HasDerivAt b (b t * (3 * (Real.exp (3 * t) + Real.exp (-3 * t)))) t := by
  have h1 : HasDerivAt (fun z : ℝ ↦ 3 * z) 3 t := by
    simpa using (hasDerivAt_id t).const_mul 3
  have h2 : HasDerivAt (fun z : ℝ ↦ -3 * z) (-3) t := by
    simpa using (hasDerivAt_id t).const_mul (-3)
  have H := (h1.exp.sub h2.exp).exp
  change HasDerivAt b
    (b t * (Real.exp (3 * t) * 3 - Real.exp (-3 * t) * (-3))) t at H
  convert H using 1 <;> ring

private theorem christoffel_yy (x : Cylinder) (v : E4) (k : Fin 4) :
    christoffel x k 2 2 v =
      if k = 0 then -(b (v 0) ^ 2 * (3 / wgt (v 0))) else 0 := by
  rw [christoffel_formula]
  by_cases h : k = 0
  · subst k
    have hb : deriv (fun t ↦ b t ^ 2) (v 0) = _ :=
      ((b_deriv (v 0)).pow 2).deriv
    simp [radius, hb, wgt]
    ring
  · simp [h]



private theorem partial_translate {F : E4 → ℝ} {d : E4}
    (hF : (fun z ↦ F (z + d)) = F) (i : Fin 4) (v : E4) :
    partialDerivative F i (v + d) = partialDerivative F i v := by
  unfold partialDerivative
  rw [← fderiv_comp_add_right (f := F) (𝕜 := ℝ) (x := v) d, hF]

private theorem pullback_classical (K : Jet 4 Cylinder) (hK : IsClassicalJet K) :
    ContDiff ℝ 2 (K.value ∘ cover) ∧
    ∀ (x : Cylinder) (v : E4) (i : Fin 4),
      chartDifferential K x i v = partialDerivative (K.value ∘ cover) i v ∧
      ∀ j : Fin 4,
        chartSecondPartial K x i j v = partialDerivative (chartDifferential K x j) i v := by
  refine ⟨?_, ?_⟩
  · rw [← contMDiff_iff_contDiff]
    exact hK.1.comp (cover_smooth.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
  intro x v i
  let p := cover v
  let y := extChartAt (Model 4) p p
  let d := y - v
  have hd : cover d = 0 := by
    have hy := cover_section p (mem_chart_source E4 p)
    change cover y = p at hy
    rw [map_sub, hy, sub_self]
  have htr (z : E4) : cover (z + d) = cover z := by rw [map_add, hd, add_zero]
  have hyd : y = v + d := by simp [d, add_comm]
  have htime (z : E4) : (z + d) 0 = z 0 := congrArg Prod.fst (htr z)
  have hv : (fun z ↦ (K.value ∘ cover) (z + d)) = K.value ∘ cover := by
    funext z
    change K.value (cover (z + d)) = K.value (cover z)
    rw [htr]
  have h1 (i : Fin 4) (x' : Cylinder) (z : E4) :
      chartDifferential K x' i z = K.differential (cover z) (e i) := by
    unfold chartDifferential
    rw [coordinateVector_eq, extChart_symm]
    rfl
  have h2 (i j : Fin 4) (x' : Cylinder) (z : E4) :
      chartHessian K x' i j z = K.hessian (cover z) (e i) (e j) := by
    unfold chartHessian
    rw [coordinateVector_eq, coordinateVector_eq, extChart_symm]
    rfl
  have hj (j : Fin 4) : chartDifferential K x j = chartDifferential K p j := by
    funext z
    rw [h1, h1]
  have hdtr (j : Fin 4) : (fun z ↦ chartDifferential K p j (z + d)) = chartDifferential K p j := by
    funext z
    rw [h1, h1, htr]
  have hcl := hK.2 p y (mem_extChartAt_target p) i
  rw [extChart_symm] at hcl
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [h1, ← htr v, ← hyd, ← h1 i p, hcl.1, hyd, partial_translate hv]
  · rw [hj j, ← partial_translate (hdtr j) i v, ← hyd, ← hcl.2 j]
    unfold chartSecondPartial
    rw [h2, h2, hyd, htr]
    apply congrArg (fun z : ℝ ↦ K.hessian (cover v) (e i) (e j) + z)
    apply Finset.sum_congr rfl
    intro k _
    rw [h1, h1, htr, christoffel_formula, christoffel_formula, htime]


private theorem wgt_continuous : Continuous wgt := by
  unfold wgt
  apply Continuous.inv₀
  · fun_prop
  · intro t
    positivity

private noncomputable def μ : Measure Cylinder :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (wgt x.1))

private theorem μ_volume : IsRiemannianVolume (n := 4) μ := by
  intro x
  dsimp only
  rw [extChart_coe, extChartAt_source, extChartAt_target]
  have ht : (Model 4).symm ⁻¹' (chartAt E4 x).target ∩ range (Model 4) =
      (cylinderCoverChart x).source := by
    change id ⁻¹' (cylinderCoverChart x).source ∩ range id = _
    rw [preimage_id_eq, range_id, inter_univ]
    rfl
  rw [ht]
  change Measure.map (cylinderCoverChart x).symm (μ.restrict (cylinderCoverChart x).target) = _
  simp only [chartMetric_sqrt_det]
  exact coverChart_weighted_volume x (fun t ↦ ENNReal.ofReal (wgt t))
    (wgt_continuous.measurable.ennreal_ofReal)

open Function

private theorem continuous_partial {n : ℕ} {f : Coordinates n → ℝ} (i : Fin n)
    (hf : ContDiff ℝ 1 f) : Continuous (partialDerivative f i) :=
  ((hf.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const)

private theorem weakPartial_of_smooth {n : ℕ} {f : Coordinates n → ℝ} {U : Set (Coordinates n)}
    (hU : MeasurableSet U) (i : Fin n) (hf : ContDiff ℝ 1 f) :
    IsWeakPartial U i f (partialDerivative f i) := by
  have Hf := hf.continuous
  have Hdf := continuous_partial i hf
  refine ⟨Hf.continuousOn.locallyIntegrableOn hU, Hdf.continuousOn.locallyIntegrableOn hU, ?_⟩
  intro φ hφ hc hs
  have Hφ := hφ.continuous
  have hdφ : Continuous (partialDerivative φ i) :=
    continuous_partial i (hφ.of_le (by simp))
  have hdc : HasCompactSupport (partialDerivative φ i) := hc.fderiv_apply ℝ _
  have hdsub : tsupport (partialDerivative φ i) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ _).trans hs
  have hleft : ∀ x ∉ U, f x * partialDerivative φ i x = 0 := by
    intro x hx
    have hz : partialDerivative φ i x = 0 := notMem_support.mp
      (fun h ↦ hx (hdsub (subset_tsupport _ h)))
    rw [hz, mul_zero]
  have hright : ∀ x ∉ U, partialDerivative f i x * φ x = 0 := by
    intro x hx
    have hz : φ x = 0 := notMem_support.mp
      (fun h ↦ hx (hs (subset_tsupport _ h)))
    rw [hz, mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hleft,
    setIntegral_eq_integral_of_forall_compl_eq_zero hright]
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (Hdf.mul Hφ).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hc)
  · exact (Hf.mul hdφ).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hdc)
  · exact (Hf.mul Hφ).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hc)
  · exact fun x _ ↦ hf.differentiable (by norm_num) x
  · exact fun x _ ↦ hφ.differentiable (by simp) x


private theorem sup_linear (L : E4 →L[ℝ] ℝ) :
    sSup {s : ℝ | ∃ v : E4, ‖v‖ ≤ 1 ∧ s = |L v|} = ‖L‖ := by
  let S := {s : ℝ | ∃ v : E4, ‖v‖ ≤ 1 ∧ s = |L v|}
  have hS : S.Nonempty := ⟨0, 0, by simp, by simp⟩
  have hb (s : ℝ) (hs : s ∈ S) : s ≤ ‖L‖ := by
    obtain ⟨v, hv, rfl⟩ := hs
    simpa only [Real.norm_eq_abs] using L.unit_le_opNorm v hv
  have hB : BddAbove S := ⟨‖L‖, hb⟩
  apply le_antisymm (csSup_le hS hb)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm
  · exact le_csSup hB (show (0 : ℝ) ∈ S from ⟨0, by simp, by simp⟩)
  · intro v hv
    rw [Real.norm_eq_abs]
    exact le_csSup hB (show |L v| ∈ S from ⟨v, hv.le, rfl⟩)

private theorem sup_bilinear (L : E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    sSup {s : ℝ | ∃ v w : E4, ‖v‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧ s = |L v w|} = ‖L‖ := by
  let S := {s : ℝ | ∃ v w : E4, ‖v‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧ s = |L v w|}
  have hS : (0 : ℝ) ∈ S := ⟨0, 0, by simp, by simp, by simp⟩
  have hb (s : ℝ) (hs : s ∈ S) : s ≤ ‖L‖ := by
    obtain ⟨v, w, hv, hw, rfl⟩ := hs
    rw [← Real.norm_eq_abs]
    exact ((L v).unit_le_opNorm w hw).trans (L.unit_le_opNorm v hv)
  have hB : BddAbove S := ⟨‖L‖, hb⟩
  apply le_antisymm (csSup_le ⟨0, hS⟩ hb)
  have hp := le_csSup hB hS
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hp
  intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hp
  intro w hw
  rw [Real.norm_eq_abs]
  exact le_csSup hB (show |L v w| ∈ S from ⟨v, w, hv.le, hw.le, rfl⟩)

private noncomputable def unscale (x : Cylinder) : E4 →L[ℝ] E4 :=
  rescale (fun i ↦ (radius x.1 i)⁻¹)

private theorem unscale_left (x : Cylinder) (v : E4) :
    unscale x (rescale (radius x.1) v) = v :=
  rescale_inv _ (fun i ↦ (radius_pos _ i).ne') v

private theorem unscale_right (x : Cylinder) (v : E4) :
    rescale (radius x.1) (unscale x v) = v := by
  have h := rescale_inv (fun i ↦ (radius x.1 i)⁻¹)
    (fun i ↦ inv_ne_zero (radius_pos _ i).ne') v
  simpa only [inv_inv, unscale] using h

private theorem diagonal_le_one (x : Cylinder) (v : E4) :
    diagonal (radius x.1) v v ≤ 1 ↔ ‖rescale (radius x.1) v‖ ≤ 1 := by
  rw [diagonal_sq]
  constructor <;> intro h <;> nlinarith [norm_nonneg (rescale (radius x.1) v)]

private theorem covectorNorm_eq (x : Cylinder) (L : E4 →L[ℝ] ℝ) :
    covectorNorm x L = ‖L.comp (unscale x)‖ := by
  unfold covectorNorm
  rw [← sup_linear]
  congr 1
  ext s
  change (∃ v : E4, diagonal (radius x.1) v v ≤ 1 ∧ s = |L v|) ↔ _
  simp only [diagonal_le_one, ContinuousLinearMap.comp_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, hv, by rw [unscale_left]⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨unscale x v, by rwa [unscale_right], rfl⟩

private theorem hessianNorm_eq (x : Cylinder) (L : E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    hessianNorm x L = ‖L.bilinearComp (unscale x) (unscale x)‖ := by
  unfold hessianNorm
  rw [← sup_bilinear]
  congr 1
  ext s
  change (∃ v w : E4, diagonal (radius x.1) v v ≤ 1 ∧ diagonal (radius x.1) w w ≤ 1 ∧
    s = |L v w|) ↔ _
  simp only [diagonal_le_one, ContinuousLinearMap.bilinearComp_apply]
  constructor
  · rintro ⟨v, w, hv, hw, rfl⟩
    exact ⟨_, _, hv, hw, by rw [unscale_left, unscale_left]⟩
  · rintro ⟨v, w, hv, hw, rfl⟩
    exact ⟨unscale x v, unscale x w, by rwa [unscale_right], by rwa [unscale_right], rfl⟩


private theorem unscale_continuous : Continuous unscale := by
  unfold unscale rescale
  apply continuous_finset_sum
  intro i _
  have hc : Continuous (fun x : Cylinder ↦ (radius x.1 i)⁻¹) :=
    ((radius_smooth i).continuous.comp continuous_fst).inv₀
      (fun x ↦ (radius_pos x.1 i).ne')
  exact hc.smul (continuous_const (y := (X i).smulRight (e i)))

private theorem hessianNorm_continuous {L : Cylinder → E4 →L[ℝ] E4 →L[ℝ] ℝ}
    (hL : Continuous L) : Continuous (fun x ↦ hessianNorm x (L x)) := by
  simp only [hessianNorm_eq]
  simp only [ContinuousLinearMap.bilinearComp, ContinuousLinearMap.opNorm_flip]
  have hflip : Continuous (fun x : Cylinder ↦ ((L x).comp (unscale x)).flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E4 E4 ℝ).continuous.comp (hL.clm_comp unscale_continuous)
  exact (hflip.clm_comp unscale_continuous).norm

private theorem covectorNorm_continuous {L : Cylinder → E4 →L[ℝ] ℝ}
    (hL : Continuous L) : Continuous (fun x ↦ covectorNorm x (L x)) := by
  simp only [covectorNorm_eq]
  exact (hL.clm_comp unscale_continuous).norm



private noncomputable def waveNumber : ℝ := 2 * Real.pi

private theorem waveNumber_pos : 0 < waveNumber := mul_pos (by norm_num) Real.pi_pos

private noncomputable def wave (r : ℝ) : ℝ := Real.cos (waveNumber * r)
private noncomputable def waveD (r : ℝ) : ℝ := -waveNumber * Real.sin (waveNumber * r)
private noncomputable def waveDD (r : ℝ) : ℝ := -(waveNumber ^ 2) * wave r

private theorem wave_periodic : Function.Periodic wave 1 := by
  intro r
  change Real.cos (waveNumber * (r + 1)) = Real.cos (waveNumber * r)
  rw [mul_add, mul_one]
  exact Real.cos_add_two_pi _

private theorem waveD_periodic : Function.Periodic waveD 1 := by
  intro r
  change -waveNumber * Real.sin (waveNumber * (r + 1)) =
    -waveNumber * Real.sin (waveNumber * r)
  rw [mul_add, mul_one]
  exact congrArg (-waveNumber * ·) (Real.sin_add_two_pi _)

private theorem waveDD_periodic : Function.Periodic waveDD 1 := by
  intro r
  unfold waveDD
  rw [wave_periodic r]

private theorem wave_deriv (r : ℝ) : HasDerivAt wave (waveD r) r := by
  have h := ((hasDerivAt_id r).const_mul waveNumber).cos
  change HasDerivAt wave _ r at h
  exact h.congr_deriv (by unfold waveD; simp only [id_eq, mul_one]; ring)

private theorem waveD_deriv (r : ℝ) : HasDerivAt waveD (waveDD r) r := by
  have h := ((hasDerivAt_id r).const_mul waveNumber).sin.const_mul (-waveNumber)
  change HasDerivAt waveD _ r at h
  exact h.congr_deriv (by unfold waveDD wave; simp only [id_eq, mul_one]; ring)

private theorem wave_smooth : ContDiff ℝ ∞ wave := by unfold wave; fun_prop
private theorem waveD_smooth : ContDiff ℝ ∞ waveD := by unfold waveD; fun_prop
private theorem waveDD_smooth : ContDiff ℝ ∞ waveDD := by unfold waveDD wave; fun_prop

private noncomputable def referenceD (x : Cylinder) : E4 →L[ℝ] ℝ :=
  (waveD_periodic.lift x.2.1) • X 1

private noncomputable def referenceH (x : Cylinder) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  (waveDD_periodic.lift x.2.1) • (X 1).smulRight (X 1) +
    (waveD_periodic.lift x.2.1) • ((X 0).smulRight (X 1) + (X 1).smulRight (X 0))

private noncomputable def reference : Jet 4 Cylinder where
  value x := wave_periodic.lift x.2.1
  differential := referenceD
  hessian := referenceH

private theorem pullback_value (K : Jet 4 Cylinder) (x : Cylinder) :
    K.value ∘ (extChartAt (Model 4) x).symm = K.value ∘ cover := by
  rw [extChart_symm]

private theorem pullback_diff (K : Jet 4 Cylinder) (x : Cylinder) (i : Fin 4) (v : E4) :
    chartDifferential K x i v = K.differential (cover v) (e i) := by
  unfold chartDifferential
  rw [coordinateVector_eq, extChart_symm]
  rfl

private theorem pullback_hess (K : Jet 4 Cylinder) (x : Cylinder) (i j : Fin 4) (v : E4) :
    chartHessian K x i j v = K.hessian (cover v) (e i) (e j) := by
  unfold chartHessian
  rw [coordinateVector_eq, coordinateVector_eq, extChart_symm]
  rfl

private theorem christoffel_x (x : Cylinder) (v : E4) (i j : Fin 4) :
    christoffel x 1 i j v = -(if j = 1 ∧ i = 0 then 1 else 0) -
      (if i = 1 ∧ j = 0 then 1 else 0) := by
  have hd (t : ℝ) : HasDerivAt a (-a t) t := by
    unfold a
    exact ((hasDerivAt_id t).neg.exp).congr_deriv (by simp)
  have ha : deriv (fun t ↦ a t ^ 2) (v 0) = -2 * (a (v 0)) ^ 2 := by
    change deriv (a ^ 2) (v 0) = _
    rw [((hd (v 0)).pow 2).deriv]
    ring
  rw [christoffel_formula]
  by_cases hi : i = 1 <;> by_cases hj : j = 1
  · subst i; subst j; norm_num
  · subst i
    by_cases hz : j = 0
    · subst j
      simp [radius, ha]
      field_simp [(abc_pos (v 0)).1.ne']
      <;> ring
    · simp [hj, hz]
  · subst j
    by_cases hz : i = 0
    · subst i
      simp [radius, ha]
      field_simp [(abc_pos (v 0)).1.ne']
      <;> ring
    · simp [hi, hz]
  · simp [hi, hj]

private theorem reference_diff (x : Cylinder) (i : Fin 4) (v : E4) :
    chartDifferential reference x i v = if i = 1 then waveD (v 1) else 0 := by
  rw [pullback_diff]
  change waveD (v 1) * e i 1 = _
  by_cases h : i = 1 <;> simp [e_apply, h, eq_comm]

private theorem reference_second (x : Cylinder) (i j : Fin 4) (v : E4) :
    chartSecondPartial reference x i j v = if i = 1 ∧ j = 1 then waveDD (v 1) else 0 := by
  unfold chartSecondPartial
  simp only [reference_diff, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [pullback_hess, christoffel_x]
  change waveDD (v 1) * (e i 1 * e j 1) +
      waveD (v 1) * (e i 0 * e j 1 + e i 1 * e j 0) + _ = _
  fin_cases i <;> fin_cases j <;> norm_num [e_apply] <;> ring

private theorem reference_classical : IsClassicalJet reference := by
  have hv : reference.value ∘ cover = fun v : E4 ↦ wave (v 1) := rfl
  have hs : ContDiff ℝ 2 wave := wave_smooth.of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  refine ⟨smooth_of_cover (hv.symm ▸ hs.comp (X 1).contDiff), ?_⟩
  intro x v _ i
  rw [pullback_value, hv, reference_diff, partial_scalar _ _ _ _
    (wave_deriv (v 1)).differentiableAt, (wave_deriv _).deriv]
  refine ⟨by simp only [eq_comm (a := (1 : Fin 4)) (b := i)], fun j ↦ ?_⟩
  have hd : chartDifferential reference x j = fun v : E4 ↦
      if j = 1 then waveD (v 1) else 0 := funext (reference_diff x j)
  rw [reference_second, hd]
  by_cases hj : j = 1
  · subst j
    simp only [true_and, and_true, if_true]
    rw [partial_scalar _ _ _ _ (waveD_deriv (v 1)).differentiableAt,
      (waveD_deriv _).deriv]
    simp only [eq_comm (a := (1 : Fin 4)) (b := i)]
  · simp [hj, partialDerivative]

private theorem classical_weak (K : Jet 4 Cylinder) (hK : IsClassicalJet K) :
    IsWeakJet K := by
  obtain ⟨hv, hder⟩ := pullback_classical K hK
  intro x
  dsimp only
  intro i
  have hm : MeasurableSet (extChartAt (Model 4) x).target := by
    rw [extChartAt_target]
    change MeasurableSet (id ⁻¹' (cylinderCoverChart x).source ∩ range id)
    rw [preimage_id_eq, range_id, inter_univ]
    exact (cylinderCoverChart x).open_source.measurableSet
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [pullback_value, show chartDifferential K x i = partialDerivative (K.value ∘ cover) i
      from funext (fun v ↦ (hder x v i).1)]
    exact weakPartial_of_smooth hm i (hv.of_le (by norm_num))
  · rw [show chartSecondPartial K x i j = partialDerivative (chartDifferential K x j) i
      from funext (fun v ↦ (hder x v i).2 j)]
    apply weakPartial_of_smooth hm i
    rw [show chartDifferential K x j = partialDerivative (K.value ∘ cover) j
      from funext (fun v ↦ (hder x v j).1)]
    exact (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem reference_hess_yy (x : Cylinder) : reference.hessian x (e 2) (e 2) = 0 := by
  change waveDD_periodic.lift x.2.1 * (e 2 1 * e 2 1) +
    waveD_periodic.lift x.2.1 * (e 2 0 * e 2 1 + e 2 1 * e 2 0) = 0
  simp [e_apply, show (1 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 2 by decide]


private abbrev Slice := Periodic × Periodic × Periodic

private local instance : IsProbabilityMeasure (volume : Measure Periodic) :=
  ⟨by rw [AddCircle.measure_univ]; simp⟩

private theorem continuous_of_cover {Y : Type*} [TopologicalSpace Y] {F : Cylinder → Y}
    (hF : Continuous (F ∘ cover)) : Continuous F :=
  (cover_local.isOpenMap.isQuotientMap cover_continuous cover_surjective).continuous_iff.mpr hF

private theorem volume_weight_measurable :
    Measurable (fun t : ℝ ↦ ENNReal.ofReal (wgt t)) :=
  wgt_continuous.measurable.ennreal_ofReal

private theorem μ_prod :
    μ = ((volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (wgt t))).prod
      (volume : Measure Slice) := by
  rw [prod_withDensity_left volume_weight_measurable]
  rfl

private theorem weighted_prod_integral {F : Cylinder → ℝ} (hF : Integrable F μ) :
    Integrable (fun t : ℝ ↦ wgt t * ∫ z : Slice, ‖F (t, z)‖) ∧
    (∫ t : ℝ, wgt t * ∫ z : Slice, ‖F (t, z)‖) = ∫ x, ‖F x‖ ∂μ := by
  rw [μ_prod] at hF
  have hI := hF.integral_norm_prod_left
  constructor
  · have h := (integrable_withDensity_iff_integrable_smul' volume_weight_measurable
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hI
    simpa only [ENNReal.toReal_ofReal (wgt_pos _).le, smul_eq_mul] using h
  · rw [μ_prod, integral_prod _ hF.norm]
    let w : ℝ → NNReal := fun t ↦ ⟨wgt t, (wgt_pos t).le⟩
    have hw : Measurable w := wgt_continuous.measurable.subtype_mk
    have he : (fun t ↦ ENNReal.ofReal (wgt t)) = fun t ↦ (w t : ℝ≥0∞) :=
      funext fun t ↦ (ENNReal.ofReal_coe_nnreal (p := w t))
    rw [he, integral_withDensity_eq_integral_smul hw]
    rfl

private theorem exp_decay_integrable : Integrable (fun t : ℝ ↦ Real.exp (-|t|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  apply IntegrableOn.union
  · apply (integrableOn_exp_Iic 0).congr_fun _ measurableSet_Iic
    intro t ht
    simp [abs_of_nonpos (mem_Iic.mp ht)]
  · apply (integrableOn_exp_neg_Ioi 0).congr_fun _ measurableSet_Ioi
    intro t ht
    simp [abs_of_nonneg (mem_Ioi.mp ht).le]

private theorem wgt_decay {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 2) (t : ℝ) :
    wgt t * Real.exp (k * t) ≤ Real.exp (-|t|) := by
  have hp : 0 < Real.exp (3 * t) + Real.exp (-3 * t) := by positivity
  unfold wgt
  rw [inv_mul_eq_div, div_le_iff₀ hp, mul_add, ← Real.exp_add, ← Real.exp_add]
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · rw [abs_of_nonpos (le_of_not_ge ht), neg_neg]
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)

private theorem wgt_le_decay (t : ℝ) : wgt t ≤ Real.exp (-|t|) := by
  simpa using wgt_decay (k := 0) (by norm_num) (by norm_num) t

private theorem weighted_integrable {F : Cylinder → ℝ} (hF : Continuous F) (C : ℝ)
    (hB : ∀ x, wgt x.1 * |F x| ≤ C * Real.exp (-|x.1|)) : Integrable F μ := by
  unfold μ
  have hm : Measurable (fun x : Cylinder ↦ ENNReal.ofReal (wgt x.1)) :=
    volume_weight_measurable.comp measurable_fst
  apply (integrable_withDensity_iff_integrable_smul' hm
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2
  simp only [ENNReal.toReal_ofReal (wgt_pos _).le, smul_eq_mul]
  apply ((exp_decay_integrable.const_mul C).comp_fst (volume : Measure Slice)).mono'
    ((wgt_continuous.comp continuous_fst).mul hF).aestronglyMeasurable
  refine .of_forall fun x ↦ ?_
  change ‖wgt x.1 * F x‖ ≤ C * Real.exp (-|x.1|)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wgt_pos _)]
  exact hB x

private theorem covectorNorm_le (x : Cylinder) (L : E4 →L[ℝ] ℝ) {C : ℝ}
    (hC : ∀ v : E4, diagonal (radius x.1) v v ≤ 1 → |L v| ≤ C) :
    covectorNorm x L ≤ C := by
  change sSup {s : ℝ | ∃ v : E4, diagonal (radius x.1) v v ≤ 1 ∧ s = |L v|} ≤ C
  apply csSup_le
  · exact ⟨0, 0, by simp, by simp⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hC v hv

private theorem hessianNorm_le (x : Cylinder) (L : E4 →L[ℝ] E4 →L[ℝ] ℝ) {C : ℝ}
    (hC : ∀ v w : E4, diagonal (radius x.1) v v ≤ 1 →
      diagonal (radius x.1) w w ≤ 1 → |L v w| ≤ C) : hessianNorm x L ≤ C := by
  change sSup {s : ℝ | ∃ v w : E4, diagonal (radius x.1) v v ≤ 1 ∧
    diagonal (radius x.1) w w ≤ 1 ∧ s = |L v w|} ≤ C
  apply csSup_le
  · exact ⟨0, 0, 0, by simp, by simp, by simp⟩
  · rintro _ ⟨v, w, hv, hw, rfl⟩
    exact hC v w hv hw

set_option synthInstance.maxHeartbeats 100000 in
private theorem reference_field_continuous :
    Continuous referenceD ∧ Continuous referenceH := by
  have hD : Continuous (fun x : Cylinder ↦ waveD_periodic.lift x.2.1) := by
    apply continuous_of_cover
    exact waveD_smooth.continuous.comp (X 1).continuous
  have hDD : Continuous (fun x : Cylinder ↦ waveDD_periodic.lift x.2.1) := by
    apply continuous_of_cover
    exact waveDD_smooth.continuous.comp (X 1).continuous
  refine ⟨hD.smul continuous_const, ?_⟩
  change Continuous (fun x : Cylinder ↦ waveDD_periodic.lift x.2.1 • (X 1).smulRight (X 1) +
    waveD_periodic.lift x.2.1 • ((X 0).smulRight (X 1) + (X 1).smulRight (X 0)))
  let B := E4 →L[ℝ] E4 →L[ℝ] ℝ
  let c₁ : B := (X 1).smulRight (X 1)
  let c₂ : B := (X 0).smulRight (X 1) + (X 1).smulRight (X 0)
  letI : NormedAddCommGroup B := inferInstanceAs (NormedAddCommGroup
    (E4 →L[ℝ] E4 →L[ℝ] ℝ))
  have h₁ : Continuous (fun x : Cylinder ↦ waveDD_periodic.lift x.2.1 • c₁) :=
    hDD.smul continuous_const
  have h₂ : Continuous (fun x : Cylinder ↦ waveD_periodic.lift x.2.1 • c₂) :=
    hD.smul continuous_const
  exact h₁.add h₂

private theorem wave_abs (r : ℝ) : |wave r| ≤ 1 := Real.abs_cos_le_one _
private theorem waveD_abs (r : ℝ) : |waveD r| ≤ waveNumber := by
  unfold waveD
  rw [abs_mul, abs_neg, abs_of_pos waveNumber_pos]
  exact mul_le_of_le_one_right waveNumber_pos.le (Real.abs_sin_le_one _)
private theorem waveDD_abs (r : ℝ) : |waveDD r| ≤ waveNumber ^ 2 := by
  unfold waveDD
  rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (wave_abs _)

private theorem reference_bounds (x : Cylinder) :
    |reference.value x| ≤ 1 ∧
    covectorNorm x (reference.differential x) ≤ waveNumber * Real.exp x.1 ∧
    hessianNorm x (reference.hessian x) ≤ waveNumber ^ 2 * Real.exp (2 * x.1) +
      2 * waveNumber * Real.exp x.1 := by
  obtain ⟨q, rfl⟩ := cover_surjective x
  refine ⟨wave_abs (q 1), ?_, ?_⟩
  · apply covectorNorm_le
    intro v hv
    have h := component_bound (radius_pos (q 0)) hv 1
    change |v 1| ≤ (a (q 0))⁻¹ at h
    rw [a, ← Real.exp_neg, neg_neg] at h
    change |waveD (q 1) * v 1| ≤ waveNumber * Real.exp (q 0)
    rw [abs_mul]
    exact mul_le_mul (waveD_abs _) h (abs_nonneg _) waveNumber_pos.le
  · apply hessianNorm_le
    intro v w hv hw
    have h0 {u : E4} (hu : diagonal (radius (q 0)) u u ≤ 1) : |u 0| ≤ 1 := by
      have h := component_bound (radius_pos (q 0)) hu 0
      change |u 0| ≤ (1 : ℝ)⁻¹ at h
      simpa using h
    have h1 {u : E4} (hu : diagonal (radius (q 0)) u u ≤ 1) : |u 1| ≤ Real.exp (q 0) := by
      have h := component_bound (radius_pos (q 0)) hu 1
      change |u 1| ≤ (a (q 0))⁻¹ at h
      rwa [a, ← Real.exp_neg, neg_neg] at h
    have hEx : Real.exp (q 0) * Real.exp (q 0) = Real.exp (2 * q 0) := by
      rw [← Real.exp_add, two_mul]
    change |waveDD (q 1) * (v 1 * w 1) + waveD (q 1) * (v 0 * w 1 + v 1 * w 0)| ≤
      waveNumber ^ 2 * Real.exp (2 * q 0) + 2 * waveNumber * Real.exp (q 0)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, ← hEx]
      exact mul_le_mul (waveDD_abs _) (mul_le_mul (h1 hv) (h1 hw) (abs_nonneg _)
        (Real.exp_pos _).le) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _)
    · rw [abs_mul]
      have hcross : |v 0 * w 1 + v 1 * w 0| ≤ Real.exp (q 0) + Real.exp (q 0) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, ← one_mul (Real.exp (q 0))]
          exact mul_le_mul (h0 hv) (h1 hw) (abs_nonneg _) zero_le_one
        · rw [abs_mul, ← mul_one (Real.exp (q 0))]
          exact mul_le_mul (h1 hv) (h0 hw) (abs_nonneg _) (Real.exp_pos _).le
      calc
        |waveD (q 1)| * |v 0 * w 1 + v 1 * w 0| ≤
            waveNumber * (Real.exp (q 0) + Real.exp (q 0)) :=
          mul_le_mul (waveD_abs _) hcross (abs_nonneg _) waveNumber_pos.le
        _ = _ := by ring

set_option synthInstance.maxHeartbeats 100000 in
private theorem reference_sobolev : InSobolev 1 μ reference := by
  refine ⟨classical_weak _ reference_classical, ?_, ?_, ?_⟩
  all_goals apply (memLp_one_iff_integrable).2
  · apply weighted_integrable reference_classical.1.continuous 1
    intro x
    simpa using (mul_le_of_le_one_right (wgt_pos _).le (reference_bounds x).1).trans
      (wgt_le_decay x.1)
  · apply weighted_integrable (covectorNorm_continuous reference_field_continuous.1) waveNumber
    intro x
    change wgt x.1 * |covectorNorm x (referenceD x)| ≤ _
    rw [abs_of_nonneg (by rw [covectorNorm_eq]; exact norm_nonneg _)]
    calc
      _ ≤ wgt x.1 * (waveNumber * Real.exp x.1) :=
        mul_le_mul_of_nonneg_left (reference_bounds x).2.1 (wgt_pos _).le
      _ ≤ _ := by
        have h := wgt_decay (k := 1) (by norm_num) (by norm_num) x.1
        rw [one_mul] at h
        simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left h waveNumber_pos.le
  · apply weighted_integrable (hessianNorm_continuous reference_field_continuous.2)
      (waveNumber ^ 2 + 2 * waveNumber)
    intro x
    change wgt x.1 * |hessianNorm x (referenceH x)| ≤ _
    have hn : 0 ≤ hessianNorm x (referenceH x) := (hessianNorm_eq x (referenceH x)).symm ▸
      norm_nonneg ((referenceH x).bilinearComp (unscale x) (unscale x))
    rw [abs_of_nonneg hn]
    have h1 := wgt_decay (k := 1) (by norm_num) (by norm_num) x.1
    have h2 := wgt_decay (k := 2) (by norm_num) (by norm_num) x.1
    rw [one_mul] at h1
    calc
      _ ≤ wgt x.1 * (waveNumber ^ 2 * Real.exp (2 * x.1) + 2 * waveNumber * Real.exp x.1) :=
        mul_le_mul_of_nonneg_left (reference_bounds x).2.2 (wgt_pos _).le
      _ ≤ _ := by
        rw [mul_add, add_mul, mul_left_comm (wgt x.1) (waveNumber ^ 2),
          mul_left_comm (wgt x.1) (2 * waveNumber)]
        exact add_le_add (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
          (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) waveNumber_pos.le))

private theorem hasDerivAt_integral_compact {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {μ : Measure Z} [IsFiniteMeasure μ]
    {F D : ℝ → Z → ℝ}
    (hF : Continuous F.uncurry) (hD : Continuous D.uncurry)
    (hderiv : ∀ t z, HasDerivAt (fun s ↦ F s z) (D t z) t) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ z, F s z ∂μ) (∫ z, D t z ∂μ) t := by
  let s := Icc (t - 1) (t + 1)
  have hs : s ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hcont (t' : ℝ) : Continuous (F t') := hF.comp (continuous_const.prodMk continuous_id)
  have hcompact : IsCompact (s ×ˢ (univ : Set Z)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image hD.norm.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (bound := fun _ ↦ B)
    hs (.of_forall fun r ↦ (hcont r).aestronglyMeasurable) ?_ ?_ ?_
    (integrable_const B) (.of_forall fun z r _ ↦ hderiv r z)).2
  · exact integrableOn_univ.mp ((hcont t).continuousOn.integrableOn_compact isCompact_univ)
  · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine .of_forall fun z r hr ↦ ?_
    have hz : (r, z) ∈ s ×ˢ (univ : Set Z) := ⟨hr, trivial⟩
    exact hB (mem_image_of_mem (fun p ↦ ‖D.uncurry p‖) hz)


private noncomputable def coeff (K : Jet 4 Cylinder) (i : Fin 4) (x : Cylinder) : ℝ :=
  K.differential x (e i)

private noncomputable def coeffYY (K : Jet 4 Cylinder) (x : Cylinder) : ℝ :=
  K.hessian x (e 2) (e 2)

private noncomputable def normalizedYY (K : Jet 4 Cylinder) (x : Cylinder) : ℝ :=
  coeffYY K x / b x.1 ^ 2

private theorem coeff_lift_smooth (K : Jet 4 Cylinder) (hK : IsClassicalJet K) (i : Fin 4) :
    ContDiff ℝ 1 (coeff K i ∘ cover) := by
  obtain ⟨hval, hder⟩ := pullback_classical K hK
  have he : coeff K i ∘ cover = partialDerivative (K.value ∘ cover) i :=
    funext fun v ↦ (pullback_diff K (cover v) i v).symm.trans (hder (cover v) v i).1
  rw [he]
  exact (hval.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem coeff_continuous (K : Jet 4 Cylinder) (hK : IsClassicalJet K) (i : Fin 4) :
    Continuous (coeff K i) :=
  continuous_of_cover (coeff_lift_smooth K hK i).continuous

private theorem coeffYY_identity (K : Jet 4 Cylinder) (hK : IsClassicalJet K) (v : E4) :
    partialDerivative (coeff K 2 ∘ cover) 2 v = coeffYY K (cover v) -
      (b (v 0) ^ 2 * (3 / wgt (v 0))) * coeff K 0 (cover v) := by
  let x := cover v
  have hdiff (i : Fin 4) : chartDifferential K x i = coeff K i ∘ cover :=
    funext (pullback_diff K x i)
  rw [← hdiff, ← ((pullback_classical K hK).2 x v 2).2 2]
  unfold chartSecondPartial
  simp only [pullback_hess, hdiff, Function.comp_apply, christoffel_yy, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change coeffYY K (cover v) + (-(b (v 0) ^ 2 * (3 / wgt (v 0)))) * coeff K 0 (cover v) =
    coeffYY K (cover v) - (b (v 0) ^ 2 * (3 / wgt (v 0))) * coeff K 0 (cover v)
  ring

private theorem coeffYY_continuous (K : Jet 4 Cylinder) (hK : IsClassicalJet K) :
    Continuous (coeffYY K) := by
  apply continuous_of_cover
  have he : coeffYY K ∘ cover = fun v : E4 ↦
      partialDerivative (coeff K 2 ∘ cover) 2 v +
      (b (v 0) ^ 2 * (3 / wgt (v 0))) * coeff K 0 (cover v) := by
    funext v
    rw [coeffYY_identity K hK]
    simp
  rw [he]
  have hb : Continuous b := by unfold b; fun_prop
  exact (continuous_partial 2 (coeff_lift_smooth K hK 2)).add
    ((((hb.comp (X 0).continuous).pow 2).mul
      (continuous_const.div (wgt_continuous.comp (X 0).continuous) (fun v ↦
        (wgt_pos (v 0)).ne'))).mul (coeff_lift_smooth K hK 0).continuous)

private theorem normalizedYY_continuous (K : Jet 4 Cylinder) (hK : IsClassicalJet K) :
    Continuous (normalizedYY K) := by
  have hb : Continuous b := by unfold b; fun_prop
  exact (coeffYY_continuous K hK).div ((hb.comp continuous_fst).pow 2)
    (fun x ↦ pow_ne_zero 2 (abc_pos x.1).2.1.ne')

private theorem normalizedYY_reference (x : Cylinder) : normalizedYY reference x = 0 := by
  unfold normalizedYY coeffYY
  rw [reference_hess_yy, zero_div]

private theorem unscale_single (x : Cylinder) (i : Fin 4) :
    unscale x (e i) = (radius x.1 i)⁻¹ • e i := by
  ext j
  change rescale (fun k ↦ (radius x.1 k)⁻¹) (e i) j = (radius x.1 i)⁻¹ * e i j
  rw [rescale_apply]
  by_cases h : j = i <;> simp [e_apply, h]

private theorem e_norm (i : Fin 4) : ‖e i‖ = 1 := by simp [e]

private theorem coeff_le_covectorNorm (K : Jet 4 Cylinder) (x : Cylinder) (i : Fin 4) :
    |coeff K i x| ≤ (radius x.1 i) * covectorNorm x (K.differential x) := by
  let L : E4 →L[ℝ] ℝ := K.differential x
  have h := (L.comp (unscale x)).unit_le_opNorm (e i) (e_norm i).le
  rw [ContinuousLinearMap.comp_apply, unscale_single, map_smul, smul_eq_mul, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr (radius_pos x.1 i).le)] at h
  change |L (e i)| ≤ (radius x.1 i) * covectorNorm x L
  rw [covectorNorm_eq]
  rwa [← div_eq_inv_mul, div_le_iff₀ (radius_pos x.1 i), mul_comm] at h

private theorem normalizedYY_le_hessianNorm (J K : Jet 4 Cylinder) (x : Cylinder) :
    |normalizedYY J x - normalizedYY K x| ≤ hessianNorm x (J.hessian x - K.hessian x) := by
  let L : E4 →L[ℝ] E4 →L[ℝ] ℝ := J.hessian x - K.hessian x
  let P := L.bilinearComp (unscale x) (unscale x)
  have he : normalizedYY J x - normalizedYY K x = P (e 2) (e 2) := by
    simp only [P, ContinuousLinearMap.bilinearComp_apply, unscale_single,
      map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    change _ - _ = (b x.1)⁻¹ * ((b x.1)⁻¹ * (coeffYY J x - coeffYY K x))
    unfold normalizedYY
    simp only [div_eq_mul_inv, inv_pow, pow_two]
    ring
  rw [he, ← Real.norm_eq_abs]
  exact ((P (e 2)).unit_le_opNorm (e 2) (e_norm 2).le).trans
    ((P.unit_le_opNorm (e 2) (e_norm 2).le).trans_eq (hessianNorm_eq x L).symm)

private theorem cover_scale0 (s : ℝ) : cover (s • e 0) = (s, 0, 0, 0) := by
  change (s * e 0 0, ((s * e 0 1 : ℝ) : Periodic), ((s * e 0 2 : ℝ) : Periodic),
    ((s * e 0 3 : ℝ) : Periodic)) = _
  simp [e_apply, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 0 by decide, AddCircle.coe_zero]

private theorem cover_scale1 (s : ℝ) : cover (s • e 1) = (0, (s : Periodic), 0, 0) := by
  change (s * e 1 0, ((s * e 1 1 : ℝ) : Periodic), ((s * e 1 2 : ℝ) : Periodic),
    ((s * e 1 3 : ℝ) : Periodic)) = _
  simp [e_apply, show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 1 by decide, AddCircle.coe_zero]

private theorem cover_scale2 (s : ℝ) : cover (s • e 2) = (0, 0, (s : Periodic), 0) := by
  change (s * e 2 0, ((s * e 2 1 : ℝ) : Periodic), ((s * e 2 2 : ℝ) : Periodic),
    ((s * e 2 3 : ℝ) : Periodic)) = _
  simp [e_apply, show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide,
    show (3 : Fin 4) ≠ 2 by decide, AddCircle.coe_zero]

private theorem line_deriv {F : E4 → ℝ} (v : E4) (i : Fin 4) (s : ℝ)
    (hF : DifferentiableAt ℝ F (v + s • e i)) :
    HasDerivAt (fun r ↦ F (v + r • e i)) (partialDerivative F i (v + s • e i)) s := by
  have hline : HasDerivAt (fun r : ℝ ↦ v + r • e i) (e i) s := by
    have h := ((hasDerivAt_id s).smul_const (e i)).const_add v
    rw [one_smul] at h
    exact h
  exact hF.hasFDerivAt.comp_hasDerivAt s hline

private theorem value_lift_deriv (K : Jet 4 Cylinder) (hK : IsClassicalJet K)
    (v : E4) (i : Fin 4) (s : ℝ) :
    HasDerivAt (fun r ↦ K.value (cover v + cover (r • e i)))
      (coeff K i (cover v + cover (s • e i))) s := by
  have H := pullback_classical K hK
  have hd := line_deriv v i s (H.1.differentiable (by norm_num) (v + s • e i))
  rw [← (H.2 (cover v) (v + s • e i) i).1, pullback_diff] at hd
  change HasDerivAt (fun r ↦ K.value (cover (v + r • e i)))
    (coeff K i (cover (v + s • e i))) s at hd
  simpa only [map_add] using hd

private theorem time_deriv (K : Jet 4 Cylinder) (hK : IsClassicalJet K)
    (z : Slice) (t : ℝ) :
    HasDerivAt (fun s ↦ K.value (s, z)) (coeff K 0 (t, z)) t := by
  obtain ⟨v, hv⟩ := cover_surjective ((0 : ℝ), z)
  have hz : ((0, 0, 0) : Slice) = 0 := rfl
  simpa only [hv, cover_scale0, Prod.mk_add_mk, hz, zero_add, add_zero] using
    value_lift_deriv K hK v 0 t

private theorem x_deriv (K : Jet 4 Cylinder) (hK : IsClassicalJet K)
    (t : ℝ) (y z : Periodic) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ K.value (t, (r : Periodic), y, z))
      (coeff K 1 (t, (s : Periodic), y, z)) s := by
  obtain ⟨v, hv⟩ := cover_surjective (t, (0 : Periodic), y, z)
  simpa only [hv, cover_scale1, Prod.mk_add_mk, zero_add, add_zero] using
    value_lift_deriv K hK v 1 s

private theorem y_deriv (K : Jet 4 Cylinder) (hK : IsClassicalJet K)
    (t : ℝ) (x z : Periodic) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ coeff K 2 (t, x, (r : Periodic), z))
      (coeffYY K (t, x, (s : Periodic), z) -
        (b t ^ 2 * (3 / wgt t)) * coeff K 0 (t, x, (s : Periodic), z)) s := by
  obtain ⟨v, hv⟩ := cover_surjective (t, x, (0 : Periodic), z)
  have hF := coeff_lift_smooth K hK 2
  have hd := line_deriv v 2 s (hF.differentiable (by norm_num) (v + s • e 2))
  rw [coeffYY_identity K hK] at hd
  have he (r : ℝ) : cover (v + r • e 2) = (t, x, (r : Periodic), z) := by
    rw [map_add, hv, cover_scale2]
    simp [Prod.mk_add_mk]
  have ht : (v + s • e 2) 0 = t := congrArg Prod.fst (he s)
  simpa only [Function.comp_apply, he, ht] using hd


private noncomputable def circleWave : Periodic → ℝ := wave_periodic.lift

private theorem circleWave_continuous : Continuous circleWave := by
  have H : Continuous (fun x : Cylinder ↦ circleWave x.2.1) := by
    apply continuous_of_cover
    exact wave_smooth.continuous.comp (X 1).continuous
  exact H.comp (show Continuous (fun x : Periodic ↦ ((0 : ℝ), x, (0 : Periodic), (0 : Periodic)))
    from continuous_const.prodMk (continuous_id.prodMk continuous_const))

private theorem circleWave_abs (x : Periodic) : |circleWave x| ≤ 1 := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) x
  exact wave_abs r

private theorem circleWave_square : (∫ x : Periodic, circleWave x * circleWave x) = 1 / 2 := by
  rw [← AddCircle.intervalIntegral_preimage 1 0]
  simp only [zero_add]
  change (∫ r in (0 : ℝ)..1, wave r * wave r) = 1 / 2
  simp only [← pow_two, wave]
  rw [intervalIntegral.integral_comp_mul_left (fun r : ℝ ↦ Real.cos r ^ 2) waveNumber_pos.ne',
    mul_zero, mul_one, integral_cos_sq]
  simp only [waveNumber, Real.sin_two_pi, Real.sin_zero, mul_zero, sub_zero, zero_add, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

private theorem compact_integrable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [MeasurableSpace Z] [BorelSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]
    {f : Z → ℝ} (hf : Continuous f) : Integrable f ν :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

private theorem probReal {Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν] : ν.real univ = 1 := by
  simp [Measure.real]

private theorem abs_average_le {Z : Type*} [MeasurableSpace Z]
    {ν : Measure Z} [IsProbabilityMeasure ν] {f : Z → ℝ} {B : ℝ}
    (h : ∀ z, |f z| ≤ B) : |∫ z, f z ∂ν| ≤ B := by
  simpa only [Real.norm_eq_abs, probReal, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := ν) (f := f) (.of_forall fun z ↦
      (Real.norm_eq_abs _).trans_le (h z)))

private theorem circle_normalizedYY_integral (K : Jet 4 Cylinder) (hK : IsClassicalJet K)
    (t : ℝ) (x z : Periodic) :
    (∫ y : Periodic, normalizedYY K (t, x, y, z)) =
      (3 / wgt t) * ∫ y : Periodic, coeff K 0 (t, x, y, z) := by
  let G (y : Periodic) : Cylinder := (t, x, y, z)
  have hG : Continuous G :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hH := (coeffYY_continuous K hK).comp hG
  have hD := (coeff_continuous K hK 0).comp hG
  let m := b t ^ 2 * (3 / wgt t)
  let f (y : Periodic) := coeffYY K (G y) - m * coeff K 0 (G y)
  have hf : Continuous f := hH.sub (continuous_const.mul hD)
  have hzero : ∫ y : Periodic, f y = 0 := by
    rw [← AddCircle.intervalIntegral_preimage 1 0, zero_add]
    have hi : IntervalIntegrable (fun s : ℝ ↦ f (s : Periodic)) volume 0 1 :=
      (hf.comp (AddCircle.continuous_mk' 1)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ y_deriv K hK t x z s) hi]
    change coeff K 2 (G ((1 : ℝ) : Periodic)) - coeff K 2 (G ((0 : ℝ) : Periodic)) = 0
    rw [AddCircle.coe_period, AddCircle.coe_zero, sub_self]
  have hzero' : (∫ y : Periodic, coeffYY K (G y)) =
      m * ∫ y : Periodic, coeff K 0 (G y) := by
    have h := compact_integrable (ν := (volume : Measure Periodic)) hH
    have h' := (compact_integrable (ν := (volume : Measure Periodic)) hD).const_mul m
    change (∫ y : Periodic, coeffYY K (G y) - m * coeff K 0 (G y)) = 0 at hzero
    change (∫ y : Periodic, (coeffYY K ∘ G) y - m * (coeff K 0 ∘ G) y) = 0 at hzero
    rwa [integral_sub h h', integral_const_mul, sub_eq_zero] at hzero
  change (∫ y : Periodic, coeffYY K (G y) / b t ^ 2) =
    (3 / wgt t) * ∫ y : Periodic, coeff K 0 (G y)
  simp only [div_eq_mul_inv, integral_mul_const, hzero', m]
  field_simp [(abc_pos t).2.1.ne']
  <;> ring

private theorem slice_normalizedYY_integral (K : Jet 4 Cylinder) (hK : IsClassicalJet K)
    (t : ℝ) :
    (∫ z : Slice, circleWave z.1 * normalizedYY K (t, z)) =
      (3 / wgt t) * ∫ z : Slice, circleWave z.1 * coeff K 0 (t, z) := by
  let F (z : Slice) := circleWave z.1 * normalizedYY K (t, z)
  let G (z : Slice) := circleWave z.1 * coeff K 0 (t, z)
  have ht : Continuous (fun z : Slice ↦ (t, z)) := continuous_const.prodMk continuous_id
  have hF : Continuous F :=
    (circleWave_continuous.comp continuous_fst).mul ((normalizedYY_continuous K hK).comp ht)
  have hG : Continuous G :=
    (circleWave_continuous.comp continuous_fst).mul ((coeff_continuous K hK 0).comp ht)
  change (∫ z, F z ∂(volume : Measure Slice)) = (3 / wgt t) * ∫ z, G z ∂(volume : Measure Slice)
  rw [Measure.volume_eq_prod, integral_prod F (compact_integrable hF),
    integral_prod G (compact_integrable hG), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hIx : Continuous (fun yz : Periodic × Periodic ↦ (x, yz)) :=
    continuous_const.prodMk continuous_id
  let Fx (yz : Periodic × Periodic) := F (x, yz)
  let Gx (yz : Periodic × Periodic) := G (x, yz)
  change (∫ yz, Fx yz ∂(volume : Measure Periodic).prod volume) =
    (3 / wgt t) * ∫ yz, Gx yz ∂(volume : Measure Periodic).prod volume
  rw [integral_prod_symm Fx (compact_integrable (hF.comp hIx)),
    integral_prod_symm Gx (compact_integrable (hG.comp hIx)), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  change (∫ y : Periodic, circleWave x * normalizedYY K (t, x, y, z)) =
    (3 / wgt t) * ∫ y : Periodic, circleWave x * coeff K 0 (t, x, y, z)
  rw [integral_const_mul, integral_const_mul, circle_normalizedYY_integral K hK, mul_left_comm]

private theorem circle_x_moment_bound (K : Jet 4 Cylinder) (hK : IsClassicalJet K)
    (C : ℝ) (hC : ∀ x, covectorNorm x (K.differential x) ≤ C)
    (t : ℝ) (y z : Periodic) :
    |∫ x : Periodic, circleWave x * K.value (t, x, y, z)| ≤ C * a t / waveNumber := by
  let v (r : ℝ) := Real.sin (waveNumber * r) / waveNumber
  have hv (r : ℝ) : HasDerivAt v (wave r) r := by
    have h := ((hasDerivAt_id r).const_mul waveNumber).sin.div_const waveNumber
    change HasDerivAt v _ r at h
    exact h.congr_deriv (by simp [wave, waveNumber_pos.ne'])
  let U (r : ℝ) := K.value (t, (r : Periodic), y, z)
  let DU (r : ℝ) := coeff K 1 (t, (r : Periodic), y, z)
  have hJ : Continuous (fun r : ℝ ↦ (t, (r : Periodic), y, z) : ℝ → Cylinder) :=
    continuous_const.prodMk ((AddCircle.continuous_mk' 1).prodMk continuous_const)
  have hU : Continuous U := hK.1.continuous.comp hJ
  have hDU : Continuous DU := (coeff_continuous K hK 1).comp hJ
  have hV : Continuous v := continuous_iff_continuousAt.mpr fun r ↦ (hv r).continuousAt
  rw [← AddCircle.intervalIntegral_preimage 1 0, zero_add]
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) hU.continuousOn hV.continuousOn
    (fun r _ ↦ x_deriv K hK t y z r) (fun r _ ↦ hv r)
    (hDU.intervalIntegrable _ _) (wave_smooth.continuous.intervalIntegrable _ _)
  have hv0 : v 0 = 0 := by simp [v]
  have hv1 : v 1 = 0 := by simp [v, waveNumber, Real.sin_two_pi]
  simp only [hv0, hv1, mul_zero, sub_self, zero_sub] at h
  have h' : (∫ r in (0 : ℝ)..1, wave r * U r) = -(∫ r in (0 : ℝ)..1, DU r * v r) := by
    simpa only [mul_comm (U _) (wave _)] using h
  change |∫ r in (0 : ℝ)..1, wave r * U r| ≤ _
  rw [h', abs_neg, ← Real.norm_eq_abs]
  have hbd : ∀ r, ‖DU r * v r‖ ≤ C * a t / waveNumber := by
    intro r
    have hcr := (coeff_le_covectorNorm K (t, (r : Periodic), y, z) 1).trans
      (mul_le_mul_of_nonneg_left (hC (t, (r : Periodic), y, z)) (abc_pos t).1.le)
    change |DU r| ≤ a t * C at hcr
    rw [Real.norm_eq_abs, abs_mul]
    have hvr : |v r| ≤ 1 / waveNumber := by
      change |Real.sin (waveNumber * r) / waveNumber| ≤ _
      rw [abs_div, abs_of_pos waveNumber_pos]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) waveNumber_pos.le
    calc
      _ ≤ (a t * C) * (1 / waveNumber) :=
        mul_le_mul hcr hvr (abs_nonneg _) ((abs_nonneg _).trans hcr)
      _ = _ := by ring
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (fun r _ ↦ hbd r)

private theorem slice_x_moment_bound (K : Jet 4 Cylinder) (hK : IsClassicalJet K)
    (C : ℝ) (hC : ∀ x, covectorNorm x (K.differential x) ≤ C) (t : ℝ) :
    |∫ z : Slice, circleWave z.1 * K.value (t, z)| ≤ C * a t / waveNumber := by
  let F (z : Slice) := circleWave z.1 * K.value (t, z)
  have hF : Continuous F := (circleWave_continuous.comp continuous_fst).mul
    (hK.1.continuous.comp (continuous_const.prodMk continuous_id))
  change |∫ z, F z ∂(volume : Measure Slice)| ≤ _
  rw [Measure.volume_eq_prod, integral_prod_symm F (compact_integrable hF)]
  exact abs_average_le (fun (z : Periodic × Periodic) ↦ circle_x_moment_bound K hK C hC t z.1 z.2)

private theorem slice_reference_moment (t : ℝ) :
    2 * (∫ z : Slice, circleWave z.1 * reference.value (t, z)) = 1 := by
  let F (z : Slice) := circleWave z.1 * circleWave z.1
  have hF : Continuous F :=
    (circleWave_continuous.comp continuous_fst).mul (circleWave_continuous.comp continuous_fst)
  change 2 * (∫ z, F z ∂(volume : Measure Slice)) = 1
  rw [Measure.volume_eq_prod, integral_prod F (compact_integrable hF)]
  change 2 * (∫ x : Periodic, ∫ _ : Periodic × Periodic,
    circleWave x * circleWave x) = 1
  simp only [integral_const, probReal, one_smul]
  rw [circleWave_square]
  norm_num


private noncomputable def sliceMoment (K : Jet 4 Cylinder) (t : ℝ) : ℝ :=
  2 * ∫ z : Slice, circleWave z.1 * K.value (t, z)

private noncomputable def sliceMomentD (K : Jet 4 Cylinder) (t : ℝ) : ℝ :=
  2 * ∫ z : Slice, circleWave z.1 * coeff K 0 (t, z)

private theorem sliceMoment_deriv (K : Jet 4 Cylinder) (hK : IsClassicalJet K) :
    Continuous (sliceMomentD K) ∧
    ∀ t : ℝ, HasDerivAt (sliceMoment K) (sliceMomentD K t) t := by
  let F (t : ℝ) (z : Slice) := circleWave z.1 * K.value (t, z)
  let D (t : ℝ) (z : Slice) := circleWave z.1 * coeff K 0 (t, z)
  have hw : Continuous (fun x : Cylinder ↦ circleWave x.2.1) :=
    circleWave_continuous.comp (continuous_fst.comp continuous_snd)
  have hF : Continuous F.uncurry := hw.mul hK.1.continuous
  have hD : Continuous D.uncurry := hw.mul (coeff_continuous K hK 0)
  have hc : Continuous (fun t : ℝ ↦ ∫ z, D t z) := by
    simpa using continuous_parametric_integral_of_continuous (μ := (volume : Measure Slice))
      hD isCompact_univ
  refine ⟨continuous_const.mul hc, ?_⟩
  intro t
  exact (hasDerivAt_integral_compact (μ := (volume : Measure Slice)) hF hD
    (fun s z ↦ (time_deriv K hK z s).const_mul (circleWave z.1)) t).const_mul 2

private theorem sliceMoment_vanish (K : Jet 4 Cylinder) (hK : IsBoundedC2 K) :
    Tendsto (sliceMoment K) atTop (𝓝 0) := by
  obtain ⟨hclass, C, hC⟩ := hK
  have h := slice_x_moment_bound K hclass C (fun x ↦ (hC x).2.1)
  have ha : Tendsto a atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have HB : Tendsto (fun t : ℝ ↦ (2 * C / waveNumber) * a t) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha.const_mul (2 * C / waveNumber)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) HB
  rw [Real.norm_eq_abs, sliceMoment, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (C * a t / waveNumber) := mul_le_mul_of_nonneg_left (h t) (by norm_num)
    _ = _ := by ring

private theorem wgt_lower (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-3 * t) ≤ 2 * wgt t := by
  rw [wgt, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_add,
    ← Real.exp_add, ← Real.exp_add,
    show -3 * t + 3 * t = 0 by ring, Real.exp_zero]
  linarith [Real.exp_le_one_iff.mpr (show -3 * t + -3 * t ≤ 0 by linarith)]

private theorem slice_value_bound (K : Jet 4 Cylinder) (hK : IsClassicalJet K) (t : ℝ)
    (ht : 0 ≤ t) :
    Real.exp (-3 * t) * |1 - sliceMoment K t| ≤
      4 * (wgt t * ∫ z : Slice, ‖reference.value (t, z) - K.value (t, z)‖) := by
  let F (z : Slice) := reference.value (t, z) - K.value (t, z)
  have hT : Continuous (fun z : Slice ↦ (t, z)) := continuous_const.prodMk continuous_id
  have hF : Continuous F :=
    (reference_classical.1.continuous.sub hK.1.continuous).comp hT
  have hw := circleWave_continuous.comp (continuous_fst : Continuous (Prod.fst : Slice → Periodic))
  have hR := compact_integrable (ν := (volume : Measure Slice)) (hw.mul (reference_classical.1.continuous.comp hT))
  have hK' := compact_integrable (ν := (volume : Measure Slice)) (hw.mul (hK.1.continuous.comp hT))
  change Integrable (fun z : Slice ↦ circleWave z.1 * reference.value (t, z)) volume at hR
  change Integrable (fun z : Slice ↦ circleWave z.1 * K.value (t, z)) volume at hK'
  have he : 1 - sliceMoment K t = 2 * ∫ z : Slice, circleWave z.1 * F z := by
    calc
      1 - sliceMoment K t = sliceMoment reference t - sliceMoment K t :=
        congrArg (· - sliceMoment K t) (slice_reference_moment t).symm
      _ = _ := by
        rw [sliceMoment, sliceMoment, ← mul_sub, ← integral_sub hR hK']
        simp only [F, mul_sub]
  have hI : |∫ z : Slice, circleWave z.1 * F z| ≤ ∫ z : Slice, ‖F z‖ := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (compact_integrable (ν := (volume : Measure Slice)) hF.norm) (.of_forall fun z ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs (circleWave _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (circleWave_abs _)
  rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hM : 0 ≤ ∫ z : Slice, ‖F z‖ :=
    integral_nonneg (fun _ ↦ norm_nonneg _)
  calc
    _ ≤ (2 * wgt t) * (2 * ∫ z : Slice, ‖F z‖) := mul_le_mul (wgt_lower t ht)
      (mul_le_mul_of_nonneg_left hI (by norm_num)) (mul_nonneg (by norm_num) (abs_nonneg _)) (mul_nonneg (by norm_num) (wgt_pos t).le)
    _ = _ := by ring

private theorem slice_derivative_bound (K : Jet 4 Cylinder) (hK : IsClassicalJet K) (t : ℝ) :
    |sliceMomentD K t| ≤ (2 / 3) *
      (wgt t * ∫ z : Slice, ‖normalizedYY K (t, z)‖) := by
  let h (z : Slice) := normalizedYY K (t, z)
  have hh : Continuous h := (normalizedYY_continuous K hK).comp
    (continuous_const.prodMk continuous_id)
  have hI : |∫ z : Slice, circleWave z.1 * h z| ≤ ∫ z : Slice, ‖h z‖ := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (compact_integrable (ν := (volume : Measure Slice)) hh.norm) (.of_forall fun z ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs (circleWave _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (circleWave_abs _)
  have he : sliceMomentD K t = (2 / 3) * wgt t * ∫ z : Slice, circleWave z.1 * h z := by
    rw [slice_normalizedYY_integral K hK]
    unfold sliceMomentD
    field_simp [(wgt_pos t).ne']
    <;> ring
  have hw : 0 ≤ (2 / 3) * wgt t := mul_nonneg (by norm_num) (wgt_pos t).le
  rw [he, abs_mul, abs_of_nonneg hw]
  exact (mul_le_mul_of_nonneg_left hI hw).trans_eq (mul_assoc _ _ _)

private theorem l1_norm_eq_ofReal_integral {F : Cylinder → ℝ} (hF : Integrable F μ) :
    eLpNorm F 1 μ = ENNReal.ofReal (∫ x, ‖F x‖ ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_enorm, ofReal_integral_eq_lintegral_ofReal hF.norm
    (.of_forall fun _ ↦ norm_nonneg _)]
  simp only [ofReal_norm]

private theorem approximation_gap (K : Jet 4 Cylinder) (hK : IsBoundedC2 K)
    (hKS : InSobolev 1 μ K) :
    ENNReal.ofReal (Real.exp (-3) / 4) ≤ sobolevDistance 1 μ reference K := by
  let F (x : Cylinder) := reference.value x - K.value x
  let G (x : Cylinder) := normalizedYY K x
  have hF : Integrable F μ :=
    (memLp_one_iff_integrable.mp reference_sobolev.2.1).sub
      (memLp_one_iff_integrable.mp hKS.2.1)
  have hG : Integrable G μ := by
    apply (memLp_one_iff_integrable.mp hKS.2.2.2).mono'
      (normalizedYY_continuous K hK.1).aestronglyMeasurable
    refine .of_forall fun x ↦ ?_
    let L : E4 →L[ℝ] E4 →L[ℝ] ℝ := K.hessian x
    let P := L.bilinearComp (unscale x) (unscale x)
    have he : G x = P (e 2) (e 2) := by
      simp only [P, ContinuousLinearMap.bilinearComp_apply, unscale_single,
        map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      change coeffYY K x / b x.1 ^ 2 = (b x.1)⁻¹ * ((b x.1)⁻¹ * coeffYY K x)
      simp only [div_eq_mul_inv, inv_pow, pow_two]
      ring
    change ‖G x‖ ≤ hessianNorm x L
    rw [he, hessianNorm_eq x L]
    exact ((P (e 2)).unit_le_opNorm (e 2) (e_norm 2).le).trans
      (P.unit_le_opNorm (e 2) (e_norm 2).le)
  let A (t : ℝ) := 4 * (wgt t * ∫ z : Slice, ‖F (t, z)‖)
  let H (t : ℝ) := (2 / 3) * (wgt t * ∫ z : Slice, ‖G (t, z)‖)
  obtain ⟨hIA, heA⟩ := weighted_prod_integral hF
  obtain ⟨hIH, heH⟩ := weighted_prod_integral hG
  have hiA : Integrable A := hIA.const_mul _
  have hiH : Integrable H := hIH.const_mul _
  have hApos : ∀ᵐ t ∂volume, 0 ≤ A t := .of_forall fun t ↦
    mul_nonneg (by norm_num) (mul_nonneg (wgt_pos _).le (integral_nonneg fun _ ↦ norm_nonneg _))
  have hHpos : ∀ᵐ t ∂volume, 0 ≤ H t := .of_forall fun t ↦
    mul_nonneg (by norm_num) (mul_nonneg (wgt_pos _).le (integral_nonneg fun _ ↦ norm_nonneg _))
  obtain ⟨hD, hder⟩ := sliceMoment_deriv K hK.1
  have htrace := averaged_trace_bound hD hder (sliceMoment_vanish K hK)
    hiA.integrableOn hiH.integrableOn (fun t ht ↦ slice_value_bound K hK.1 t ht.le)
    (fun t _ ↦ slice_derivative_bound K hK.1 t)
  have hA : (∫ t in Ioi (0 : ℝ), A t) ≤ 4 * ∫ x, ‖F x‖ ∂μ := by
    calc
      _ ≤ ∫ t, A t := setIntegral_le_integral hiA hApos
      _ = _ := by dsimp only [A]; rw [integral_const_mul, heA]
  have hH : (∫ t in Ioi (0 : ℝ), H t) ≤ (2 / 3) * ∫ x, ‖G x‖ ∂μ := by
    calc
      _ ≤ ∫ t, H t := setIntegral_le_integral hiH hHpos
      _ = _ := by dsimp only [H]; rw [integral_const_mul, heH]
  have hposF : 0 ≤ ∫ x, ‖F x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  have hposG : 0 ≤ ∫ x, ‖G x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  have hgap : Real.exp (-3) / 4 ≤ (∫ x, ‖F x‖ ∂μ) + ∫ x, ‖G x‖ ∂μ := by linarith
  have hcomp : eLpNorm G 1 μ ≤ eLpNorm (fun x ↦
      hessianNorm x (reference.hessian x - K.hessian x)) 1 μ := by
    apply eLpNorm_mono
    intro x
    have hh := normalizedYY_le_hessianNorm reference K x
    rw [normalizedYY_reference, zero_sub, abs_neg] at hh
    simpa only [Real.norm_eq_abs] using hh.trans (le_abs_self _)
  unfold sobolevDistance
  change _ ≤ eLpNorm F 1 μ + _ + _
  calc
    _ ≤ ENNReal.ofReal ((∫ x, ‖F x‖ ∂μ) + ∫ x, ‖G x‖ ∂μ) := ENNReal.ofReal_le_ofReal hgap
    _ = eLpNorm F 1 μ + eLpNorm G 1 μ := by
      rw [ENNReal.ofReal_add hposF hposG, l1_norm_eq_ofReal_integral hF, l1_norm_eq_ofReal_integral hG]
    _ ≤ _ := add_le_add (le_self_add) hcomp


universe u

private abbrev LiftCylinder := ULift.{u} Cylinder

private noncomputable def liftChart (x : LiftCylinder) :
    OpenPartialHomeomorph E4 LiftCylinder :=
  (cylinderCoverChart x.down).trans Homeomorph.ulift.symm.toOpenPartialHomeomorph

private theorem liftChart_mem (x : LiftCylinder) : x ∈ (liftChart x).target := by
  exact ⟨trivial, mem_cylinderCoverChart_target x.down⟩

private noncomputable def liftCover : E4 →+ LiftCylinder where
  toFun v := ⟨cover v⟩
  map_zero' := congrArg ULift.up cover.map_zero
  map_add' v w := congrArg ULift.up (cover.map_add v w)

private theorem liftCover_local : IsLocalHomeomorph liftCover :=
  Homeomorph.ulift.symm.isLocalHomeomorph.comp cover_local

private noncomputable local instance liftCharted : ChartedSpace E4 LiftCylinder :=
  charted (fun x ↦ (liftChart x).symm) liftChart_mem

private local instance liftManifold : IsManifold (Model 4) ∞ LiftCylinder :=
  smooth liftCover liftCover_local (fun x ↦ (liftChart x).symm) liftChart_mem (fun _ ↦ rfl)

private theorem lift_down_smooth {k : ℕ∞ω} :
    ContMDiff (Model 4) (Model 4) k (ULift.down : LiftCylinder → Cylinder) := by
  intro x
  rw [contMDiffAt_iff]
  exact ⟨Homeomorph.ulift.continuous.continuousAt,
    (contMDiffAt_iff.mp (contMDiffAt_id (I := Model 4) (x := x.down))).2⟩

private theorem lift_up_smooth {k : ℕ∞ω} :
    ContMDiff (Model 4) (Model 4) k (ULift.up : Cylinder → LiftCylinder) := by
  intro x
  rw [contMDiffAt_iff]
  exact ⟨Homeomorph.ulift.symm.continuous.continuousAt,
    (contMDiffAt_iff.mp (contMDiffAt_id (I := Model 4) (x := x))).2⟩

private theorem lift_down_hasMFDerivAt (x : LiftCylinder) :
    HasMFDerivAt (Model 4) (Model 4) ULift.down x (ContinuousLinearMap.id ℝ E4) := by
  exact ⟨Homeomorph.ulift.continuous.continuousAt, (hasMFDerivAt_id (I := Model 4) x.down).2⟩

private theorem lift_up_hasMFDerivAt (x : Cylinder) :
    HasMFDerivAt (Model 4) (Model 4) (ULift.up : Cylinder → LiftCylinder) x
      (ContinuousLinearMap.id ℝ E4) := by
  exact ⟨Homeomorph.ulift.symm.continuous.continuousAt, (hasMFDerivAt_id (I := Model 4) x).2⟩

private theorem lift_coordinateVector (x : LiftCylinder) (v : E4) (i : Fin 4) :
    coordinateVector x v i = e i := by
  change mfderiv (Model 4) (Model 4) (ULift.up ∘ cover : E4 → LiftCylinder) v (e i) = e i
  rw [(lift_up_hasMFDerivAt (cover v)).comp v (cover_hasMFDerivAt v) |>.mfderiv]
  rfl

private theorem lift_tangentSymm {x z : LiftCylinder} (hz : z ∈ (chartAt E4 x).source)
    (v : E4) : (trivializationAt E4 (TangentSpace (Model 4)) x).symm z v = v := by
  have hb : z ∈ (trivializationAt E4 (TangentSpace (Model 4)) x).baseSet := hz
  rw [← Trivialization.symmL_apply (R := ℝ) _ hb, TangentBundle.symmL_trivializationAt_eq_core hz]
  have H : tangentCoordChange (Model 4) x z z = tangentCoordChange (Model 4) x.down z.down z.down := rfl
  change (tangentCoordChange (Model 4) x z z) v = v
  have hd : z.down ∈ (chartAt E4 x.down).source := hz.2
  rw [H, tangentCoord_eq hd
    (mem_chart_source E4 z.down)]
  rfl

private noncomputable def liftMetric :
    ContMDiffRiemannianMetric (Model 4) ∞ E4 (TangentSpace (Model 4) (M := LiftCylinder)) where
  inner x := metricInner x.down
  symm x v w := metric.symm x.down v w
  pos x v hv := metric.pos x.down v hv
  isVonNBounded x := metric.isVonNBounded x.down
  contMDiff := by
    intro x
    erw [contMDiffAt_section]
    have hs := (smooth_of_cover diag_on_cover).comp lift_down_smooth
    refine (hs x).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E4 x).open_source.mem_nhds (mem_chart_source E4 x)] with z hz
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    simp only [hom_trivializationAt_apply]
    have hbase : z ∈ (trivializationAt E4 (TangentSpace (Model 4)) x).baseSet := hz
    have htriv : z ∈ (trivializationAt ℝ (Bundle.Trivial LiftCylinder ℝ) x).baseSet := trivial
    have h := inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₁ := E4) (F₂ := E4) (F₃ := ℝ)
      (E₃ := Bundle.Trivial LiftCylinder ℝ) (ϕ := metricInner z.down) (v := v) (w := w)
      hbase hbase htriv
    exact h.trans (by simp [lift_tangentSymm hz, metricInner] <;> rfl)

private noncomputable local instance liftBundle :
    RiemannianBundle (TangentSpace (Model 4) (M := LiftCylinder)) :=
  ⟨liftMetric.toRiemannianMetric⟩

private local instance liftSmoothBundle :
    IsContMDiffRiemannianBundle (Model 4) ∞ E4 (TangentSpace (Model 4) (M := LiftCylinder)) :=
  ⟨liftMetric.inner, liftMetric.contMDiff, fun _ _ _ ↦ rfl⟩

private theorem lift_enorm (x : LiftCylinder) (v : E4) :
    ‖(show TangentSpace (Model 4) x from v)‖ₑ =
      ‖(show TangentSpace (Model 4) x.down from v)‖ₑ := rfl

private theorem lift_riemannianEDist (x y : LiftCylinder) :
    riemannianEDist (Model 4) x y = riemannianEDist (Model 4) x.down y.down := by
  simp only [riemannianEDist]
  apply le_antisymm
  · refine le_iInf fun γ ↦ le_iInf fun hγ ↦ ?_
    let δ := γ.map (Homeomorph.ulift.symm.continuous : Continuous (ULift.up : Cylinder → LiftCylinder))
    have hδ : ContMDiff _ (Model 4) 1 δ := lift_up_smooth.comp hγ
    refine (iInf_le_of_le δ (iInf_le_of_le hδ le_rfl)).trans ?_
    apply le_of_eq
    apply lintegral_congr
    intro t
    change ‖mfderiv _ (Model 4) (ULift.up ∘ ⇑γ : _ → LiftCylinder) t 1‖ₑ = _
    rw [mfderiv_comp t (lift_up_hasMFDerivAt (γ t)).mdifferentiableAt
      (hγ.mdifferentiableAt (by norm_num)),
      (lift_up_hasMFDerivAt (γ t)).mfderiv]
    exact lift_enorm ⟨γ t⟩ _
  · refine le_iInf fun γ ↦ le_iInf fun hγ ↦ ?_
    let δ := γ.map (Homeomorph.ulift.continuous : Continuous (ULift.down : LiftCylinder → Cylinder))
    have hδ : ContMDiff _ (Model 4) 1 δ := lift_down_smooth.comp hγ
    refine (iInf_le_of_le δ (iInf_le_of_le hδ le_rfl)).trans ?_
    apply le_of_eq
    apply lintegral_congr
    intro t
    change ‖mfderiv _ (Model 4) (ULift.down ∘ ⇑γ : _ → Cylinder) t 1‖ₑ = _
    rw [mfderiv_comp t (lift_down_hasMFDerivAt (γ t)).mdifferentiableAt
      (hγ.mdifferentiableAt (by norm_num)),
      (lift_down_hasMFDerivAt (γ t)).mfderiv]
    exact (lift_enorm (γ t) _).symm

private local instance liftRiemannian : IsRiemannianManifold (Model 4) LiftCylinder :=
  ⟨fun x y ↦ (lift_riemannianEDist x y).symm⟩


private noncomputable def liftμ : Measure LiftCylinder :=
  μ.map ULift.up

private noncomputable def jetDown (J : Jet 4 LiftCylinder) : Jet 4 Cylinder :=
  ⟨fun x ↦ J.value ⟨x⟩, fun x ↦ J.differential ⟨x⟩, fun x ↦ J.hessian ⟨x⟩⟩

private noncomputable def jetUp (J : Jet 4 Cylinder) : Jet 4 LiftCylinder :=
  ⟨fun x ↦ J.value x.down, fun x ↦ J.differential x.down, fun x ↦ J.hessian x.down⟩

private theorem jetDown_up (J : Jet 4 Cylinder) : jetDown (jetUp J) = J := rfl

private theorem lift_chartMetric (x : LiftCylinder) (v : E4) :
    chartMetric x v = chartMetric x.down v := by
  ext i j
  unfold chartMetric
  rw [lift_coordinateVector, lift_coordinateVector, coordinateVector_eq, coordinateVector_eq]
  rfl

private theorem lift_christoffel (x : LiftCylinder) (k i j : Fin 4) (v : E4) :
    christoffel x k i j v = christoffel x.down k i j v := by
  unfold christoffel
  simp only [lift_chartMetric]

private theorem lift_chartDifferential (J : Jet 4 LiftCylinder) (x : LiftCylinder)
    (i : Fin 4) (v : E4) :
    chartDifferential J x i v = chartDifferential (jetDown J) x.down i v := by
  unfold chartDifferential
  rw [lift_coordinateVector, coordinateVector_eq]
  rfl

private theorem lift_chartHessian (J : Jet 4 LiftCylinder) (x : LiftCylinder)
    (i j : Fin 4) (v : E4) :
    chartHessian J x i j v = chartHessian (jetDown J) x.down i j v := by
  unfold chartHessian
  rw [lift_coordinateVector, lift_coordinateVector, coordinateVector_eq, coordinateVector_eq]
  rfl

private theorem lift_chartSecondPartial (J : Jet 4 LiftCylinder) (x : LiftCylinder)
    (i j : Fin 4) (v : E4) :
    chartSecondPartial J x i j v = chartSecondPartial (jetDown J) x.down i j v := by
  unfold chartSecondPartial
  simp only [lift_chartHessian, lift_christoffel, lift_chartDifferential]

private theorem lift_chartSource (x : LiftCylinder) :
    (extChartAt (Model 4) x).source = ULift.down ⁻¹' (extChartAt (Model 4) x.down).source := by
  rw [extChartAt_source, extChartAt_source]
  ext y
  change (y ∈ univ ∧ y.down ∈ (chartAt E4 x.down).source) ↔ _
  simp

private theorem lift_chartTarget (x : LiftCylinder) :
    (extChartAt (Model 4) x).target = (extChartAt (Model 4) x.down).target := by
  rw [extChartAt_target, extChartAt_target]
  congr 2
  ext y
  change (y ∈ (chartAt E4 x.down).target ∧ (chartAt E4 x.down).symm y ∈ univ) ↔ _
  simp

private theorem lift_chartValue (J : Jet 4 LiftCylinder) (x : LiftCylinder) :
    J.value ∘ (extChartAt (Model 4) x).symm =
      (jetDown J).value ∘ (extChartAt (Model 4) x.down).symm := rfl

private theorem liftWeak_iff (J : Jet 4 LiftCylinder) :
    IsWeakJet J ↔ IsWeakJet (jetDown J) := by
  have hdiff (x : LiftCylinder) (i : Fin 4) :
      chartDifferential J x i = chartDifferential (jetDown J) x.down i :=
    funext (lift_chartDifferential J x i)
  have hsecond (x : LiftCylinder) (i j : Fin 4) :
      chartSecondPartial J x i j = chartSecondPartial (jetDown J) x.down i j :=
    funext (lift_chartSecondPartial J x i j)
  constructor
  · intro h x
    dsimp only
    intro i
    simpa only [lift_chartTarget, lift_chartValue, hdiff, hsecond] using h ⟨x⟩ i
  · intro h x
    dsimp only
    intro i
    simpa only [lift_chartTarget, lift_chartValue, hdiff, hsecond] using h x.down i

private theorem liftBounded_down (K : Jet 4 LiftCylinder) (hK : IsBoundedC2 K) :
    IsBoundedC2 (jetDown K) := by
  refine ⟨⟨hK.1.1.comp lift_up_smooth, ?_⟩, ?_⟩
  · intro x v hv i
    have h := hK.1.2 (ULift.up x) v (by rwa [lift_chartTarget]) i
    have hdiff (j : Fin 4) :
        chartDifferential K (ULift.up x) j = chartDifferential (jetDown K) x j :=
      funext (lift_chartDifferential K _ j)
    simpa only [lift_chartValue, hdiff, lift_chartSecondPartial] using h
  · obtain ⟨C, hC⟩ := hK.2
    exact ⟨C, fun x ↦ hC (ULift.up x)⟩

private theorem liftSobolev_iff (J : Jet 4 LiftCylinder) :
    InSobolev 1 liftμ J ↔ InSobolev 1 μ (jetDown J) := by
  have he : MeasurableEmbedding (ULift.up : Cylinder → LiftCylinder) :=
    (MeasurableEquiv.ulift.symm : Cylinder ≃ᵐ LiftCylinder).measurableEmbedding
  unfold InSobolev liftμ
  rw [liftWeak_iff, he.memLp_map_measure_iff, he.memLp_map_measure_iff,
    he.memLp_map_measure_iff] <;> rfl

private theorem liftDistance (J K : Jet 4 LiftCylinder) :
    sobolevDistance 1 liftμ J K = sobolevDistance 1 μ (jetDown J) (jetDown K) := by
  have he : MeasurableEmbedding (ULift.up : Cylinder → LiftCylinder) :=
    (MeasurableEquiv.ulift.symm : Cylinder ≃ᵐ LiftCylinder).measurableEmbedding
  unfold sobolevDistance liftμ
  rw [he.eLpNorm_map_measure, he.eLpNorm_map_measure, he.eLpNorm_map_measure] <;> rfl

private theorem liftμ_volume : IsRiemannianVolume (n := 4) liftμ := by
  intro x
  have he : MeasurableEmbedding (ULift.up : Cylinder → LiftCylinder) :=
    (MeasurableEquiv.ulift.symm : Cylinder ≃ᵐ LiftCylinder).measurableEmbedding
  have hmeas : Measurable (extChartAt (Model 4) x) :=
    (coverChart_inv_measurable x.down).comp measurable_down
  have hpre : (ULift.up : Cylinder → LiftCylinder) ⁻¹' (extChartAt (Model 4) x).source =
      (extChartAt (Model 4) x.down).source := by
    rw [lift_chartSource]
    rfl
  dsimp only
  unfold liftμ
  rw [he.restrict_map, hpre, Measure.map_map hmeas measurable_up]
  simp only [lift_chartTarget, lift_chartMetric]
  exact μ_volume x.down

end OMA.AffineQuotient


open OMA.AffineQuotient

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_191665.main) := by
  intro h
  letI := unitPeriod
  letI := cylinderEMetric
  letI := cylinderComplete
  letI := liftCharted
  letI := liftManifold
  letI := liftBundle
  letI := liftSmoothBundle
  letI := liftRiemannian
  let ε : NNReal := ⟨Real.exp (-3) / 4, by positivity⟩
  have hε : 0 < ε := by
    change (0 : ℝ) < Real.exp (-3) / 4
    positivity
  have href : InSobolev 1 liftμ (jetUp reference) :=
    (liftSobolev_iff _).2 reference_sobolev
  obtain ⟨K, hKC, hKS, hdist⟩ := h 4 LiftCylinder liftμ liftμ_volume 1 le_rfl
    ENNReal.one_lt_top (jetUp reference) href ε hε
  rw [liftDistance, jetDown_up] at hdist
  apply not_lt_of_ge (approximation_gap (jetDown K) (liftBounded_down K hKC)
    ((liftSobolev_iff K).1 hKS))
  have he : ENNReal.ofReal (Real.exp (-3) / 4) = (ε : ℝ≥0∞) :=
    ENNReal.ofReal_coe_nnreal (p := ε)
  exact he.symm ▸ hdist
