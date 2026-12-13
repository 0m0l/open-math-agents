/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @evnsnclr (upstream commit a5e9734a5730b9f7a2c274571a5d0e52df285a53).
Proof from @evnsnclr (PR #228681, commit f4916375abeb18d78481c2d1b5aa271b586127c4).
Source: https://github.com/evnsnclr/open-math-agents/blob/f4916375abeb18d78481c2d1b5aa271b586127c4/proofs/mo-442228.lean
Changes: added source attribution, normalized line endings, and addressed Lean style warnings.
-/

import OMAStatements.S_mo_442228

/-!
Crux. For every natural number d, every Hausdorff compact manifold M with a smooth
atlas modeled on EuclideanSpace ℝ (Fin d) and its Borel measurable space, every
smooth Riemannian metric g on M and measure μ satisfying IsRiemannianVolume g μ,
every sequence u : ℕ → C^∞(M, ℝ) for which
  ∀ j : ℕ, Tendsto (fun N => (eLpNorm ((laplaceBeltrami g)^[j] (u N)) 2 μ).toReal) atTop (𝓝 0),
every a : M, every k : ℕ, and every compact K ⊆ (chartAt (Coordinates d) a).target,
one has
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ x ∈ K,
    ‖iteratedFDeriv ℝ k (u N ∘ (chartAt (Coordinates d) a).symm) x‖ < ε.
-/

namespace OMA.Mo442228

open OMA.S_mo_442228
open Bundle Filter MeasureTheory Set
open scoped BigOperators ContDiff Manifold Topology InnerProductSpace

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
  [IsManifold 𝓘(ℝ, Coordinates d) ∞ M]

private abbrev Smooth (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] :=
  C^∞⟮𝓘(ℝ, Coordinates d), M; 𝓘(ℝ, ℝ), ℝ⟯

private theorem metric_entry_smooth (g : SmoothMetric (d := d) M) (a : M) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun y => metricMatrix g a y i j) (chartAt (Coordinates d) a).target := by
  let e := chartAt (Coordinates d) a
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Coordinates d) x) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, Coordinates d) ∞ (Coordinates d) (TangentSpace 𝓘(ℝ, Coordinates d) (M := M)) := by
    exact ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  have hchart : ContMDiffOn 𝓘(ℝ, Coordinates d) 𝓘(ℝ, Coordinates d) ∞ e.symm e.target := contMDiffOn_chart_symm
  have hvec (v : (Coordinates d)) : ContMDiffOn 𝓘(ℝ, Coordinates d) (𝓘(ℝ, Coordinates d)).tangent ∞
      (fun y => (⟨e.symm y, mfderiv 𝓘(ℝ, Coordinates d) 𝓘(ℝ, Coordinates d) e.symm y v⟩ : TangentBundle 𝓘(ℝ, Coordinates d) M)) e.target := by
    have hmk : ContMDiff 𝓘(ℝ, Coordinates d) (𝓘(ℝ, Coordinates d)).tangent ∞ (fun y => (⟨y, v⟩ : TangentBundle 𝓘(ℝ, Coordinates d) (Coordinates d))) := by
      exact contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    have ht := hchart.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      e.open_target.uniqueMDiffOn
    refine (ht.comp hmk.contMDiffOn (fun _ hx => hx)).congr ?_
    intro y hy
    change (⟨e.symm y, mfderiv 𝓘(ℝ, Coordinates d) 𝓘(ℝ, Coordinates d) e.symm y v⟩ : TangentBundle 𝓘(ℝ, Coordinates d) M) =
      ⟨e.symm y, mfderivWithin 𝓘(ℝ, Coordinates d) 𝓘(ℝ, Coordinates d) e.symm e.target y v⟩
    rw [mfderivWithin_of_mem_nhds (e.open_target.mem_nhds hy)]
  exact ((hvec (b i)).inner_bundle (hvec (b j))).contDiffOn

private theorem metric_posDef (g : SmoothMetric (d := d) M) (a : M)
    {y : (Coordinates d)} (hy : y ∈ (chartAt (Coordinates d) a).target) : (metricMatrix g a y).PosDef := by
  let e := chartAt (Coordinates d) a
  let b : Fin d → TangentSpace (𝓘(ℝ, Coordinates d)) y := EuclideanSpace.basisFun (Fin d) ℝ
  have hb : LinearIndependent ℝ b := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.linearIndependent
  let D := mfderiv 𝓘(ℝ, Coordinates d) 𝓘(ℝ, Coordinates d) e.symm y
  have he : e.MDifferentiable 𝓘(ℝ, Coordinates d) 𝓘(ℝ, Coordinates d) := ⟨
    (contMDiffOn_chart (I := 𝓘(ℝ, Coordinates d)) (x := a) (n := ∞)).mdifferentiableOn (by simp),
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, Coordinates d)) (x := a) (n := ∞)).mdifferentiableOn (by simp)⟩
  have hDin : Function.Injective D := he.symm.mfderiv_injective hy
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    exact g.symm (e.symm y) (D (b j)) (D (b i))
  · intro x hx
    have hv : (∑ i, x i • b i) ≠ 0 := by
      intro h
      apply hx
      funext i
      exact (linearIndependent_iff'.mp hb Finset.univ x h i (Finset.mem_univ i))
    have hp := g.pos (e.symm y) (D (∑ i, x i • b i))
      (fun h => hv (hDin (h.trans D.map_zero.symm)))
    have hentry (i j : Fin d) : metricMatrix g a y i j = g.inner (e.symm y) (D (b i)) (D (b j)) :=
      rfl
    simp only [Matrix.mulVec, dotProduct, star_trivial, hentry, Finset.mul_sum]
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      smul_eq_mul, Finset.mul_sum] at hp
    refine lt_of_lt_of_eq hp ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [g.symm (e.symm y) (D (b j)) (D (b i))]
    ring

private theorem density_pos (g : SmoothMetric (d := d) M) (a : M)
    {y : (Coordinates d)} (hy : y ∈ (chartAt (Coordinates d) a).target) : 0 < volumeDensity g a y :=
  Real.sqrt_pos.2 (metric_posDef g a hy).det_pos

private theorem metric_det_smooth (g : SmoothMetric (d := d) M) (a : M) :
    ContDiffOn ℝ ∞ (fun y => (metricMatrix g a y).det) (chartAt (Coordinates d) a).target := by
  classical
  simp only [Matrix.det_apply]
  apply ContDiffOn.sum
  intro s _
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul]
  apply contDiffOn_const.mul
  exact contDiffOn_prod fun i _ => metric_entry_smooth g a (s i) i

private theorem density_smooth (g : SmoothMetric (d := d) M) (a : M) :
    ContDiffOn ℝ ∞ (volumeDensity g a) (chartAt (Coordinates d) a).target := by
  intro y hy
  exact ((metric_det_smooth g a y hy).sqrt (ne_of_gt (metric_posDef g a hy).det_pos))

private theorem finite_volume [T2Space M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] (g : SmoothMetric (d := d) M) (μ : Measure M)
    (hμ : IsRiemannianVolume g μ) : IsFiniteMeasure μ := by
  let : IsLocallyFiniteMeasure μ := by
    constructor
    intro a
    let e := chartAt (Coordinates d) a
    have ha : a ∈ e.source := mem_chart_source _ _
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target (e a) (e.map_source ha)
    let B := Metric.closedBall (e a) (r / 2)
    have hBt : B ⊆ e.target :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
    have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hs : MeasurableSet e.source := e.open_source.measurableSet
    have hchart : AEMeasurable e (μ.restrict e.source) :=
      aemeasurable_restrict_of_measurable_subtype hs
        ((continuousOn_iff_continuous_domRestrict.mp e.continuousOn).measurable)
    refine ⟨e ⁻¹' B ∩ e.source, ?_, ?_⟩
    · rw [inter_comm]
      exact inter_mem (e.open_source.mem_nhds ha)
        ((e.continuousOn.continuousAt (e.open_source.mem_nhds ha)).preimage_mem_nhds
          (Metric.closedBall_mem_nhds _ (half_pos hr)))
    · rw [← Measure.restrict_apply' hs, ← Measure.map_apply_of_aemeasurable hchart hBm,
        hμ a, Measure.restrict_apply hBm, inter_eq_left.2 hBt, withDensity_apply _ hBm]
      apply setLIntegral_lt_top_of_bddAbove (isCompact_closedBall _ _).measure_lt_top.ne
      have hc : ContinuousOn (fun y => Real.toNNReal (volumeDensity g a y)) B :=
        continuous_real_toNNReal.comp_continuousOn ((density_smooth g a).continuousOn.mono hBt)
      exact ((isCompact_closedBall _ _).image_of_continuousOn hc).bddAbove
  infer_instance

private theorem smooth_chart (u : Smooth d M) (a : M) :
    ContDiffOn ℝ ∞ (u ∘ (chartAt (Coordinates d) a).symm)
      (chartAt (Coordinates d) a).target := by
  exact (u.contMDiff.comp_contMDiffOn contMDiffOn_chart_symm).contDiffOn

private theorem metric_inv_entry_smooth (g : SmoothMetric (d := d) M) (a : M)
    (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun y => ((metricMatrix g a y)⁻¹) i j)
      (chartAt (Coordinates d) a).target := by
  classical
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.adjugate_apply,
    smul_eq_mul]
  refine ((metric_det_smooth g a).inv (fun y hy => ne_of_gt (metric_posDef g a hy).det_pos)).mul ?_
  simp only [Matrix.det_apply, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul]
  apply ContDiffOn.sum
  intro σ _
  apply contDiffOn_const.mul
  apply contDiffOn_prod
  intro k _
  by_cases hk : σ k = j
  · simp only [hk, Matrix.updateRow_self]
    exact contDiffOn_const
  · simpa only [Matrix.updateRow_ne hk] using metric_entry_smooth g a (σ k) k

private noncomputable def chartEnergy (g : SmoothMetric (d := d) M)
    (a : M) (y v : Coordinates d) : ℝ :=
  volumeDensity g a y * dotProduct v.ofLp (((metricMatrix g a y)⁻¹).mulVec v.ofLp)

private theorem chartEnergy_pos (g : SmoothMetric (d := d) M) (a : M)
    {y v : Coordinates d} (hy : y ∈ (chartAt (Coordinates d) a).target) (hv : v ≠ 0) :
    0 < chartEnergy g a y v := by
  refine mul_pos (density_pos g a hy) ?_
  have hv' : v.ofLp ≠ 0 := fun h => hv (WithLp.ofLp_injective _ (by simpa using h))
  simpa only [star_trivial] using (metric_posDef g a hy).inv.dotProduct_mulVec_pos hv'

private theorem chartEnergy_smul (g : SmoothMetric (d := d) M) (a : M)
    (y v : Coordinates d) (c : ℝ) :
    chartEnergy g a y (c • v) = c ^ 2 * chartEnergy g a y v := by
  simp only [chartEnergy, WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

private theorem chartEnergy_continuousOn (g : SmoothMetric (d := d) M) (a : M) :
    ContinuousOn (fun p : Coordinates d × Coordinates d => chartEnergy g a p.1 p.2)
      ((chartAt (Coordinates d) a).target ×ˢ univ) := by
  have hv (i : Fin d) : Continuous (fun p : Coordinates d × Coordinates d => p.2 i) :=
    Continuous.comp (PiLp.continuous_apply (p := 2) (β := fun _ : Fin d => ℝ) i) continuous_snd
  have ha (i j : Fin d) : ContinuousOn
      (fun p : Coordinates d × Coordinates d => ((metricMatrix g a p.1)⁻¹) i j)
      ((chartAt (Coordinates d) a).target ×ˢ univ) :=
    (metric_inv_entry_smooth g a i j).continuousOn.comp continuousOn_fst (fun _ h => h.1)
  refine ((density_smooth g a).continuousOn.comp continuousOn_fst (fun _ h => h.1)).mul ?_
  simp only [dotProduct, Matrix.mulVec]
  apply continuousOn_finsetSum _ fun i _ => ?_
  exact (hv i).continuousOn.mul
    (continuousOn_finsetSum _ fun j _ => (ha i j).mul (hv j).continuousOn)

private theorem chart_ellipticity (g : SmoothMetric (d := d) M) (a : M)
    (K : Set (Coordinates d)) (hK : IsCompact K)
    (hKt : K ⊆ (chartAt (Coordinates d) a).target) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, ∀ v : Coordinates d, c * ‖v‖ ^ 2 ≤ chartEnergy g a y v := by
  let S := Metric.sphere (0 : Coordinates d) 1
  have hnormalize (v : Coordinates d) (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ S := by
    simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  have hzero (y : Coordinates d) : chartEnergy g a y 0 = 0 := by
    simpa using chartEnergy_smul g a y 0 0
  by_cases hne : (K ×ˢ S).Nonempty
  · obtain ⟨p, hp, hmin⟩ := (hK.prod (isCompact_sphere _ _)).exists_isMinOn hne
      ((chartEnergy_continuousOn g a).mono (Set.prod_mono hKt (Set.subset_univ _)))
    have hp' : p.2 ≠ 0 := by
      have hnorm : ‖p.2‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hp.2
      exact fun h => by simp [h] at hnorm
    refine ⟨chartEnergy g a p.1 p.2, chartEnergy_pos g a (hKt hp.1) hp', ?_⟩
    intro y hy v
    by_cases hv : v = 0
    · simp [hv, hzero]
    have h := hmin (show (y, ‖v‖⁻¹ • v) ∈ K ×ˢ S from ⟨hy, hnormalize v hv⟩)
    change chartEnergy g a p.1 p.2 ≤ chartEnergy g a y (‖v‖⁻¹ • v) at h
    rwa [chartEnergy_smul, inv_pow, ← div_eq_inv_mul,
      le_div_iff₀ (pow_pos (norm_pos_iff.mpr hv) _)] at h
  · refine ⟨1, zero_lt_one, ?_⟩
    intro y hy v
    have hv : v = 0 := by
      by_contra h
      exact hne ⟨(y, ‖v‖⁻¹ • v), hy, hnormalize v h⟩
    simp [hv, hzero]


private theorem coordinatePartial_smooth {f : Coordinates d → ℝ} {U : Set (Coordinates d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (i : Fin d) :
    ContDiffOn ℝ ∞ (coordinatePartial i f) U :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hf).2.clm_apply contDiffOn_const

private noncomputable def chartFlux (g : SmoothMetric (d := d) M) (a : M)
    (u : M → ℝ) (i : Fin d) (z : Coordinates d) : ℝ :=
  volumeDensity g a z * ∑ j, ((metricMatrix g a z)⁻¹) i j *
    coordinatePartial j (u ∘ (chartAt (Coordinates d) a).symm) z

private noncomputable def chartLaplacian (g : SmoothMetric (d := d) M) (a : M)
    (u : M → ℝ) (z : Coordinates d) : ℝ :=
  -(∑ i, coordinatePartial i (chartFlux g a u i) z) / volumeDensity g a z

private theorem chartFlux_smooth (g : SmoothMetric (d := d) M) (a : M)
    (u : Smooth d M) (i : Fin d) :
    ContDiffOn ℝ ∞ (chartFlux g a u i) (chartAt (Coordinates d) a).target := by
  refine (density_smooth g a).mul (ContDiffOn.sum fun j _ => ?_)
  exact (metric_inv_entry_smooth g a i j).mul
    (coordinatePartial_smooth (chartAt (Coordinates d) a).open_target (smooth_chart u a) j)

private theorem chartLaplacian_smooth (g : SmoothMetric (d := d) M) (a : M)
    (u : Smooth d M) :
    ContDiffOn ℝ ∞ (chartLaplacian g a u) (chartAt (Coordinates d) a).target := by
  refine (ContDiffOn.sum fun i _ => ?_).neg.div (density_smooth g a)
    (fun y hy => ne_of_gt (density_pos g a hy))
  exact coordinatePartial_smooth (chartAt (Coordinates d) a).open_target
    (chartFlux_smooth g a u i) i

private theorem chartFlux_add (g : SmoothMetric (d := d) M) (a : M)
    (u v : Smooth d M) (i : Fin d) {y : Coordinates d}
    (hy : y ∈ (chartAt (Coordinates d) a).target) :
    chartFlux g a (u + v : Smooth d M) i y = chartFlux g a u i y + chartFlux g a v i y := by
  have h := (chartAt (Coordinates d) a).open_target.mem_nhds hy
  have hu := ((smooth_chart u a).differentiableOn (by simp) y hy).differentiableAt h
  have hv := ((smooth_chart v a).differentiableOn (by simp) y hy).differentiableAt h
  simp only [chartFlux, coordinatePartial]
  change volumeDensity g a y * (∑ j, _ *
      fderiv ℝ ((u ∘ (chartAt (Coordinates d) a).symm) +
        (v ∘ (chartAt (Coordinates d) a).symm)) y _) = _
  simp only [fderiv_add hu hv, add_apply, mul_add, Finset.sum_add_distrib]

private theorem chartFlux_smul (g : SmoothMetric (d := d) M) (a : M)
    (c : ℝ) (u : Smooth d M) (i : Fin d) {y : Coordinates d}
    (hy : y ∈ (chartAt (Coordinates d) a).target) :
    chartFlux g a (c • u : Smooth d M) i y = c * chartFlux g a u i y := by
  have h := (chartAt (Coordinates d) a).open_target.mem_nhds hy
  have hu := ((smooth_chart u a).differentiableOn (by simp) y hy).differentiableAt h
  simp only [chartFlux, coordinatePartial]
  change volumeDensity g a y * (∑ j, _ *
      fderiv ℝ (c • (u ∘ (chartAt (Coordinates d) a).symm)) y _) = _
  simp only [fderiv_const_smul hu, smul_apply, smul_eq_mul]
  simp only [mul_left_comm, ← Finset.mul_sum]

section LocalIntegration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem continuous_mul_of_tsupport {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U)
    {A v : X → ℝ} (hA : ContinuousOn A U) (hv : Continuous v) (hvU : tsupport v ⊆ U) :
    Continuous (fun y => A y * v y) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ tsupport v
  · exact (hA.continuousAt (hU.mem_nhds (hvU hy))).mul hv.continuousAt
  · apply Filter.EventuallyEq.continuousAt (y := (0 : ℝ))
    filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hy] with z hz
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

private theorem local_integration_by_parts (μ : Measure E) [Measure.IsAddHaarMeasure μ] {U : Set E} (hU : IsOpen U)
    {A v : E → ℝ} (hA : ContDiffOn ℝ ∞ A U) (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) (hvU : tsupport v ⊆ U) (w : E) :
    (∫ y in U, -fderiv ℝ A y w * v y ∂μ) = ∫ y in U, A y * fderiv ℝ v y w ∂μ := by
  have hA' : ContDiffOn ℝ ∞ (fun y => fderiv ℝ A y w) U :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hA).2.clm_apply contDiffOn_const
  have hv' : ContDiff ℝ ∞ (fun y => fderiv ℝ v y w) :=
    (contDiffOn_univ.mp ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_univ).1
      hv.contDiffOn).2).clm_apply contDiff_const
  have hvc' := HasCompactSupport.fderiv_apply ℝ hvc w
  have hvU' := (tsupport_fderiv_apply_subset ℝ w (f := v)).trans hvU
  have h₁ := (continuous_mul_of_tsupport hU hA'.continuousOn hv.continuous hvU).integrable_of_hasCompactSupport (μ := μ) hvc.mul_left
  have h₂ := (continuous_mul_of_tsupport hU hA.continuousOn hv'.continuous hvU').integrable_of_hasCompactSupport (μ := μ) hvc'.mul_left
  have h₃ := (continuous_mul_of_tsupport hU hA.continuousOn hv.continuous hvU).integrable_of_hasCompactSupport (μ := μ) hvc.mul_left
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₃
    (fun x hx => ((hA.differentiableOn (by simp) x (hvU hx)).differentiableAt
      (hU.mem_nhds (hvU hx)))) (fun x _ => hv.differentiable (by simp) x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport v from fun h => hy (hvU h)), mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport (fun x => fderiv ℝ v x w) from fun h => hy (hvU' h)), mul_zero]),
    hibp]
  simp only [neg_mul, integral_neg]


end LocalIntegration

private theorem chart_weak_identity (g : SmoothMetric (d := d) M) (a : M)
    (u : Smooth d M) (w : Coordinates d → ℝ) (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (hws : tsupport w ⊆ (chartAt (Coordinates d) a).target) :
    (∫ y in (chartAt (Coordinates d) a).target,
        volumeDensity g a y * (chartLaplacian g a u y * w y)) =
      ∫ y in (chartAt (Coordinates d) a).target,
        ∑ i : Fin d, chartFlux g a u i y * coordinatePartial i w y := by
  let U := (chartAt (Coordinates d) a).target
  have hU : IsOpen U := (chartAt (Coordinates d) a).open_target
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hleft (i : Fin d) :
      IntegrableOn (fun y => -coordinatePartial i (chartFlux g a u i) y * w y) U := by
    have hA := (coordinatePartial_smooth hU (chartFlux_smooth g a u i) i).neg
    exact ((continuous_mul_of_tsupport hU hA.continuousOn hw.continuous hws).integrable_of_hasCompactSupport hwc.mul_left).integrableOn
  have hright (i : Fin d) :
      IntegrableOn (fun y => chartFlux g a u i y * coordinatePartial i w y) U := by
    have hDw : Continuous (coordinatePartial i w) :=
      (hw.continuous_fderiv (by simp)).clm_apply continuous_const
    have hDwc : HasCompactSupport (coordinatePartial i w) :=
      HasCompactSupport.fderiv_apply ℝ hwc (b i)
    have hDws : tsupport (coordinatePartial i w) ⊆ U :=
      (tsupport_fderiv_apply_subset ℝ (b i) (f := w)).trans hws
    exact ((continuous_mul_of_tsupport hU (chartFlux_smooth g a u i).continuousOn hDw hDws).integrable_of_hasCompactSupport hDwc.mul_left).integrableOn
  calc
    _ = ∫ y in U, ∑ i : Fin d, -coordinatePartial i (chartFlux g a u i) y * w y := by
      apply setIntegral_congr_fun hU.measurableSet
      intro y hy
      have hρ := ne_of_gt (density_pos g a hy)
      change volumeDensity g a y * (chartLaplacian g a u y * w y) = _
      dsimp only [chartLaplacian]
      rw [← mul_assoc, mul_div_cancel₀ _ hρ, ← Finset.sum_neg_distrib, Finset.sum_mul]
    _ = ∑ i : Fin d, ∫ y in U, -coordinatePartial i (chartFlux g a u i) y * w y :=
      integral_finsetSum _ fun i _ => hleft i
    _ = ∑ i : Fin d, ∫ y in U, chartFlux g a u i y * coordinatePartial i w y :=
      Finset.sum_congr rfl fun i _ =>
        local_integration_by_parts volume hU (chartFlux_smooth g a u i) hw hwc hws (b i)
    _ = _ := (integral_finsetSum _ fun i _ => hright i).symm

private noncomputable def chartGradient (g : SmoothMetric (d := d) M) (a : M)
    (u : Smooth d M) (y : Coordinates d) :
    TangentSpace 𝓘(ℝ, Coordinates d) ((chartAt (Coordinates d) a).symm y) :=
  let e := chartAt (Coordinates d) a
  let D := mfderiv 𝓘(ℝ, Coordinates d) 𝓘(ℝ, Coordinates d) e.symm y
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let p := ((metricMatrix g a y)⁻¹).mulVec
    (fun j => coordinatePartial j (u ∘ e.symm) y)
  ∑ i, p i • D (b i)

private theorem chartGradient_spec (g : SmoothMetric (d := d) M) (a : M)
    (u : Smooth d M) {y : Coordinates d} (hy : y ∈ (chartAt (Coordinates d) a).target) :
    g.inner ((chartAt (Coordinates d) a).symm y) (chartGradient g a u y) =
      mfderiv 𝓘(ℝ, Coordinates d) 𝓘(ℝ, ℝ) u ((chartAt (Coordinates d) a).symm y) := by
  let e := chartAt (Coordinates d) a
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let D := mfderiv 𝓘(ℝ, Coordinates d) 𝓘(ℝ, Coordinates d) e.symm y
  let du := mfderiv 𝓘(ℝ, Coordinates d) 𝓘(ℝ, ℝ) u (e.symm y)
  let v := chartGradient g a u y
  let z (i : Fin d) := coordinatePartial i (u ∘ e.symm) y
  let p := ((metricMatrix g a y)⁻¹).mulVec z
  have he : MDifferentiableAt 𝓘(ℝ, Coordinates d) 𝓘(ℝ, Coordinates d) e.symm y := (mdifferentiable_chart (I := 𝓘(ℝ, Coordinates d)) a).mdifferentiableAt_symm hy
  have hz (i : Fin d) : z i = du (D (b i)) := by
    dsimp only [z, coordinatePartial, D, du, b]
    rw [← mfderiv_eq_fderiv, mfderiv_comp y (u.contMDiff.mdifferentiable (by simp) _) he]
    rfl
  have hp : (metricMatrix g a y).mulVec p = z := by
    change (metricMatrix g a y).mulVec (((metricMatrix g a y)⁻¹).mulVec z) = z
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ne_of_gt (metric_posDef g a hy).det_pos)),
      Matrix.one_mulVec]
  have hbasis (i : Fin d) : g.inner (e.symm y) v (D (b i)) = du (D (b i)) := by
    rw [← hz, ← hp]
    change g.inner (e.symm y) (∑ j, p j • D (b j)) (D (b i)) = _
    rw [g.symm]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    change p j * g.inner (e.symm y) (D (b i)) (D (b j)) =
      g.inner (e.symm y) (D (b i)) (D (b j)) * p j
    exact mul_comm _ _
  ext w
  obtain ⟨t, rfl⟩ := (mdifferentiable_chart (I := 𝓘(ℝ, Coordinates d)) a).symm.mfderiv_surjective hy w
  have hcomp : (g.inner (e.symm y) v).comp D = du.comp D := by
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    exact hbasis
  exact DFunLike.congr_fun hcomp t

private theorem metric_gradient_unique (g : SmoothMetric (d := d) M) (x : M)
    {v w : TangentSpace 𝓘(ℝ, Coordinates d) x}
    (h : g.inner x v = g.inner x w) : v = w := by
  by_contra hne
  have hp := g.pos x (v - w) (sub_ne_zero.mpr hne)
  have hz : g.inner x (v - w) = 0 := by rw [map_sub, h, sub_self]
  simp [hz] at hp

private noncomputable def metricGradient (g : SmoothMetric (d := d) M)
    (u : Smooth d M) (x : M) : TangentSpace 𝓘(ℝ, Coordinates d) x :=
  chartGradient g x u (chartAt (Coordinates d) x x)

private theorem metricGradient_spec (g : SmoothMetric (d := d) M) (u : Smooth d M) (x : M) :
    g.inner x (metricGradient g u x) = mfderiv 𝓘(ℝ, Coordinates d) 𝓘(ℝ, ℝ) u x := by
  let e := chartAt (Coordinates d) x
  have hx : x ∈ e.source := mem_chart_source _ _
  have he := e.left_inv hx
  unfold metricGradient
  have h := chartGradient_spec g x u (e.map_source hx)
  change g.inner (e.symm (e x)) (chartGradient g x u (e x)) =
    mfderiv 𝓘(ℝ, Coordinates d) 𝓘(ℝ, ℝ) u (e.symm (e x)) at h
  rwa [he] at h

private noncomputable def gradientPairing (g : SmoothMetric (d := d) M)
    (u v : Smooth d M) (x : M) : ℝ :=
  mfderiv 𝓘(ℝ, Coordinates d) 𝓘(ℝ, ℝ) v x (metricGradient g u x)

private theorem gradientPairing_comm (g : SmoothMetric (d := d) M)
    (u v : Smooth d M) (x : M) : gradientPairing g u v x = gradientPairing g v u x := by
  unfold gradientPairing
  rw [← metricGradient_spec, ← metricGradient_spec]
  exact g.symm x _ _

private theorem gradientPairing_chart (g : SmoothMetric (d := d) M) (a : M)
    (u v : Smooth d M) {y : Coordinates d} (hy : y ∈ (chartAt (Coordinates d) a).target) :
    volumeDensity g a y * gradientPairing g u v ((chartAt (Coordinates d) a).symm y) =
      ∑ i : Fin d, chartFlux g a u i y *
        coordinatePartial i (v ∘ (chartAt (Coordinates d) a).symm) y := by
  let e := chartAt (Coordinates d) a
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let D := mfderiv 𝓘(ℝ, Coordinates d) 𝓘(ℝ, Coordinates d) e.symm y
  let dv : TangentSpace 𝓘(ℝ, Coordinates d) (e.symm y) →L[ℝ] ℝ := mfderiv 𝓘(ℝ, Coordinates d) 𝓘(ℝ, ℝ) v (e.symm y)
  let p := ((metricMatrix g a y)⁻¹).mulVec
    (fun j => coordinatePartial j (u ∘ e.symm) y)
  have hgrad : metricGradient g u (e.symm y) = chartGradient g a u y :=
    metric_gradient_unique g _ ((metricGradient_spec g u _).trans (chartGradient_spec g a u hy).symm)
  have he : MDifferentiableAt 𝓘(ℝ, Coordinates d) 𝓘(ℝ, Coordinates d) e.symm y :=
    (mdifferentiable_chart (I := 𝓘(ℝ, Coordinates d)) a).mdifferentiableAt_symm hy
  have hcoord (i : Fin d) : coordinatePartial i (v ∘ e.symm) y = dv (D (b i)) := by
    dsimp only [coordinatePartial, dv, D, b]
    rw [← mfderiv_eq_fderiv, mfderiv_comp y (v.contMDiff.mdifferentiable (by simp) _) he]
    rfl
  change volumeDensity g a y * dv (metricGradient g u (e.symm y)) =
    ∑ i : Fin d, (volumeDensity g a y * p i) * coordinatePartial i (v ∘ e.symm) y
  rw [hgrad]
  change volumeDensity g a y * dv (∑ i, p i • D (b i)) = _
  rw [map_sum dv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [dv.map_smul, hcoord, smul_eq_mul, mul_assoc]

private theorem chart_integral [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric (d := d) M) (μ : Measure M) (hμ : IsRiemannianVolume g μ)
    (a : M) (F : M → ℝ) (hF : ContinuousOn F (chartAt (Coordinates d) a).source) :
    (∫ x in (chartAt (Coordinates d) a).source, F x ∂μ) =
      ∫ y in (chartAt (Coordinates d) a).target,
        volumeDensity g a y * F ((chartAt (Coordinates d) a).symm y) := by
  let e := chartAt (Coordinates d) a
  have hs : MeasurableSet e.source := e.open_source.measurableSet
  have ht : MeasurableSet e.target := e.open_target.measurableSet
  have hm : AEMeasurable e (μ.restrict e.source) :=
    aemeasurable_restrict_of_measurable_subtype hs
      ((continuousOn_iff_continuous_domRestrict.mp e.continuousOn).measurable)
  have hFc : ContinuousOn (F ∘ e.symm) e.target :=
    hF.comp e.symm.continuousOn (fun _ hy => e.map_target hy)
  have hFm : AEMeasurable (F ∘ e.symm)
      ((volume.withDensity fun y => ENNReal.ofReal (volumeDensity g a y)).restrict e.target) :=
    aemeasurable_restrict_of_measurable_subtype ht
      ((continuousOn_iff_continuous_domRestrict.mp hFc).measurable)
  have hρ : AEMeasurable (fun y => ENNReal.ofReal (volumeDensity g a y))
      (volume.restrict e.target) :=
    aemeasurable_restrict_of_measurable_subtype ht
      ((continuousOn_iff_continuous_domRestrict.mp
        (ENNReal.continuous_ofReal.comp_continuousOn (density_smooth g a).continuousOn)).measurable)
  calc
    _ = ∫ x in e.source, (F ∘ e.symm) (e x) ∂μ := by
      apply setIntegral_congr_fun hs
      intro x hx
      simp only [Function.comp_apply, e.left_inv hx]
    _ = ∫ y, (F ∘ e.symm) y ∂(Measure.map e (μ.restrict e.source)) :=
      (integral_map hm (hμ a ▸ hFm).aestronglyMeasurable).symm
    _ = ∫ y in e.target, (F ∘ e.symm) y
        ∂(volume.withDensity fun y => ENNReal.ofReal (volumeDensity g a y)) := by
      rw [hμ a]
    _ = _ := by
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hρ
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ ht]
      apply setIntegral_congr_fun ht
      intro y hy
      dsimp only [Function.comp_apply]
      rw [ENNReal.toReal_ofReal (density_pos g a hy).le, smul_eq_mul]

private theorem chart_test_function [T2Space M] [CompactSpace M] (a : M)
    (v : Smooth d M) (hv : tsupport (v : M → ℝ) ⊆ (chartAt (Coordinates d) a).source) :
    ∃ w : Coordinates d → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      tsupport w ⊆ (chartAt (Coordinates d) a).target ∧
      EqOn w (v ∘ (chartAt (Coordinates d) a).symm) (chartAt (Coordinates d) a).target := by
  let e := chartAt (Coordinates d) a
  classical
  let w := e.target.indicator (v ∘ e.symm)
  let K := e '' tsupport (v : M → ℝ)
  have hK : IsCompact K := (isClosed_tsupport (v : M → ℝ)).isCompact.image_of_continuousOn
    (e.continuousOn.mono hv)
  have hKt : K ⊆ e.target := image_subset_iff.mpr (fun _ hx => e.map_source (hv hx))
  have hw : EqOn w (v ∘ e.symm) e.target := fun _ hy => indicator_of_mem hy _
  have hsub : Function.support w ⊆ K := by
    intro y hy
    have hyt : y ∈ e.target := by
      by_contra h
      exact hy (indicator_of_notMem h _)
    have hys : e.symm y ∈ Function.support (v : M → ℝ) := by
      simpa only [Function.mem_support, hw hyt, Function.comp_apply] using hy
    exact ⟨e.symm y, subset_tsupport _ hys, e.right_inv hyt⟩
  have hts : tsupport w ⊆ K := closure_minimal hsub hK.isClosed
  refine ⟨w, ?_, hK.of_isClosed_subset (isClosed_tsupport w) hts, hts.trans hKt, hw⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ e.target
  · have hn := e.open_target.mem_nhds hy
    exact ((smooth_chart v a y hy).contDiffAt hn).congr_of_eventuallyEq
      (Filter.mem_of_superset hn fun _ hz => hw hz)
  · have hn : Kᶜ ∈ 𝓝 y := hK.isClosed.isOpen_compl.mem_nhds (fun h => hy (hKt h))
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.mem_of_superset hn fun z hz => image_eq_zero_of_notMem_tsupport
        (show z ∉ tsupport w from fun hz' => hz (hts hz')))

private theorem volume_open_pos [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric (d := d) M) (μ : Measure M) (hμ : IsRiemannianVolume g μ) :
    Measure.IsOpenPosMeasure μ := by
  constructor
  intro W hW hWne
  obtain ⟨a, ha⟩ := hWne
  let e := chartAt (Coordinates d) a
  let U := e.target ∩ e.symm ⁻¹' W
  have hUs : IsOpen U := e.isOpen_inter_preimage_symm hW
  have hUt : U ⊆ e.target := inter_subset_left
  have hUa : e a ∈ U := ⟨e.map_source (mem_chart_source _ _), by
    change e.symm (e a) ∈ W
    rw [e.left_inv (mem_chart_source _ _)]
    exact ha⟩
  have hs : MeasurableSet e.source := e.open_source.measurableSet
  have hm : AEMeasurable e (μ.restrict e.source) :=
    aemeasurable_restrict_of_measurable_subtype hs
      ((continuousOn_iff_continuous_domRestrict.mp e.continuousOn).measurable)
  have hset : e ⁻¹' U ∩ e.source ⊆ W := by
    intro x hx
    have h := hx.1.2
    change e.symm (e x) ∈ W at h
    rwa [e.left_inv hx.2] at h
  have hρ (y : Coordinates d) (hy : y ∈ U) : 0 < ENNReal.ofReal (volumeDensity g a y) :=
    ENNReal.ofReal_pos.mpr (density_pos g a (hUt hy))
  have hmρ : AEMeasurable (fun y => ENNReal.ofReal (volumeDensity g a y)) (volume.restrict U) :=
    aemeasurable_restrict_of_measurable_subtype hUs.measurableSet
      ((continuousOn_iff_continuous_domRestrict.mp
        (ENNReal.continuous_ofReal.comp_continuousOn
          ((density_smooth g a).continuousOn.mono hUt))).measurable)
  have hpos : 0 < (∫⁻ y in U, ENNReal.ofReal (volumeDensity g a y)) := by
    apply pos_iff_ne_zero.mpr
    intro h
    have hz := (setLIntegral_eq_zero_iff' hUs.measurableSet hmρ).mp h
    have hnull : ∀ᵐ y ∂(volume : Measure (Coordinates d)), y ∉ U :=
      hz.mono fun y hy hyU => (hρ y hyU).ne' (hy hyU)
    have : volume U = 0 := by
      rw [ae_iff] at hnull
      convert hnull using 2
      ext y
      change y ∈ U ↔ ¬ ¬ y ∈ U
      exact Classical.not_not.symm
    exact hUs.measure_ne_zero volume ⟨e a, hUa⟩ this
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (measure_mono hset)
  rw [← Measure.restrict_apply' hs, ← Measure.map_apply_of_aemeasurable hm hUs.measurableSet,
    hμ a, Measure.restrict_apply hUs.measurableSet, inter_eq_left.2 hUt,
    withDensity_apply _ hUs.measurableSet]
  exact hpos

private theorem gradientPairing_continuous (g : SmoothMetric (d := d) M) (u v : Smooth d M) :
    Continuous (gradientPairing g u v) := by
  rw [continuous_iff_continuousAt]
  intro a
  let e := chartAt (Coordinates d) a
  have hnum : ContinuousOn (fun y => ∑ i : Fin d, chartFlux g a u i y *
      coordinatePartial i (v ∘ e.symm) y) e.target :=
    continuousOn_finsetSum _ fun i _ => (chartFlux_smooth g a u i).continuousOn.mul
      (coordinatePartial_smooth e.open_target (smooth_chart v a) i).continuousOn
  have hquot := hnum.div (density_smooth g a).continuousOn
    (fun y hy => (density_pos g a hy).ne')
  have hch := hquot.comp e.continuousOn (fun _ hx => e.map_source hx)
  have ha : a ∈ e.source := mem_chart_source _ _
  apply (hch.continuousAt (e.open_source.mem_nhds ha)).congr
  filter_upwards [e.open_source.mem_nhds ha] with x hx
  have h := gradientPairing_chart g a u v (e.map_source hx)
  rw [e.left_inv hx] at h
  exact ((eq_div_iff (density_pos g a (e.map_source hx)).ne').2
    ((mul_comm _ _).trans h)).symm

private theorem chart_weak_manifold [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric (d := d) M) (μ : Measure M) (hμ : IsRiemannianVolume g μ)
    (a : M) (u v : Smooth d M) (hv : tsupport (v : M → ℝ) ⊆ (chartAt (Coordinates d) a).source) :
    (∫ x in (chartAt (Coordinates d) a).source,
        chartLaplacian g a u (chartAt (Coordinates d) a x) * v x ∂μ) =
      ∫ x in (chartAt (Coordinates d) a).source, gradientPairing g u v x ∂μ := by
  let e := chartAt (Coordinates d) a
  have hl : ContinuousOn (fun x => chartLaplacian g a u (e x) * v x) e.source :=
    ((chartLaplacian_smooth g a u).continuousOn.comp e.continuousOn
      (fun _ hx => e.map_source hx)).mul v.contMDiff.continuous.continuousOn
  rw [chart_integral g μ hμ a _ hl,
    chart_integral g μ hμ a _ (gradientPairing_continuous g u v).continuousOn]
  obtain ⟨w, hw, hwc, hws, hwEq⟩ := chart_test_function a v hv
  calc
    _ = ∫ y in e.target, volumeDensity g a y * (chartLaplacian g a u y * w y) := by
      apply setIntegral_congr_fun e.open_target.measurableSet
      intro y hy
      change volumeDensity g a y * (chartLaplacian g a u (e (e.symm y)) * v (e.symm y)) =
        volumeDensity g a y * (chartLaplacian g a u y * w y)
      rw [e.right_inv hy, hwEq hy]
      rfl
    _ = ∫ y in e.target, ∑ i : Fin d, chartFlux g a u i y * coordinatePartial i w y :=
      chart_weak_identity g a u w hw hwc hws
    _ = _ := by
      apply setIntegral_congr_fun e.open_target.measurableSet
      intro y hy
      have hev : w =ᶠ[𝓝 y] (v ∘ e.symm) :=
        Filter.mem_of_superset (e.open_target.mem_nhds hy) fun _ hz => hwEq hz
      change (∑ i : Fin d, chartFlux g a u i y * coordinatePartial i w y) =
        volumeDensity g a y * gradientPairing g u v (e.symm y)
      rw [gradientPairing_chart g a u v hy]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hcoord : coordinatePartial i w y = coordinatePartial i (v ∘ e.symm) y :=
        congrArg (fun D : Coordinates d →L[ℝ] ℝ => D (EuclideanSpace.basisFun (Fin d) ℝ i))
          hev.fderiv_eq
      rw [hcoord]

private theorem gradientPairing_of_notMem_tsupport (g : SmoothMetric (d := d) M)
    (u v : Smooth d M) {x : M} (hx : x ∉ tsupport (v : M → ℝ)) :
    gradientPairing g u v x = 0 := by
  have heq : (v : M → ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    Filter.mem_of_superset ((isClosed_tsupport (v : M → ℝ)).isOpen_compl.mem_nhds hx)
      fun _ hy => image_eq_zero_of_notMem_tsupport hy
  unfold gradientPairing
  rw [heq.mfderiv_eq, mfderiv_const]
  rfl

private theorem nonpos_of_test_integrals [T2Space M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {U : Set M} (hU : IsOpen U) (H : M → ℝ) (hH : ContinuousOn H U)
    (htest : ∀ v : Smooth d M, tsupport (v : M → ℝ) ⊆ U →
      (∫ x, H x * v x ∂μ) = 0) :
    ∀ x ∈ U, H x ≤ 0 := by
  intro x hx
  by_contra hn
  have hxpos : 0 < H x := lt_of_not_ge hn
  let W := U ∩ H ⁻¹' Ioi 0
  have hW : IsOpen W := isOpen_iff_mem_nhds.mpr fun y hy =>
    inter_mem (hU.mem_nhds hy.1)
      ((hH.continuousAt (hU.mem_nhds hy.1)).preimage_mem_nhds (Ioi_mem_nhds hy.2))
  have hxW : x ∈ W := ⟨hx, hxpos⟩
  obtain ⟨V, hV, hxV, hVW⟩ := (isCompact_singleton (x := x)).exists_isOpen_closure_subset
    (by simpa using hW.mem_nhds hxW)
  obtain ⟨f, hf, hfs, hfpos⟩ := hV.exists_contMDiff_support_eq
    (I := 𝓘(ℝ, Coordinates d)) (n := ⊤)
  let v : Smooth d M := ⟨f, hfs⟩
  have hV' : V ⊆ W := subset_closure.trans hVW
  have hvs : tsupport (v : M → ℝ) ⊆ U := by
    change closure (Function.support f) ⊆ U
    rw [hf]
    exact hVW.trans inter_subset_left
  have hprod : Continuous (fun y => H y * v y) :=
    continuous_mul_of_tsupport hU hH v.contMDiff.continuous hvs
  have hnonneg : 0 ≤ (fun y => H y * v y) := by
    intro y
    by_cases hy : y ∈ V
    · exact mul_nonneg (hV' hy).2.le (hfpos y)
    · have hz : v y = 0 := by
        change f y = 0
        rwa [← Function.notMem_support, hf]
      simp [hz]
  have hpx : 0 < H x * v x := by
    apply mul_pos hxpos
    refine lt_of_le_of_ne (hfpos x) (Ne.symm ?_)
    change x ∈ Function.support f
    rw [hf]
    exact hxV (mem_singleton x)
  have hopen : IsOpen (Function.support (fun y => H y * v y)) :=
    isOpen_ne_fun hprod continuous_const
  have hI := (integral_pos_iff_support_of_nonneg hnonneg (hprod.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _))).2
    (hopen.measure_pos μ ⟨x, hpx.ne'⟩)
  exact hI.ne' (htest v hvs)

private theorem chart_overlap [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric (d := d) M) (μ : Measure M) (hμ : IsRiemannianVolume g μ)
    (a b : M) (u : Smooth d M) :
    EqOn (chartLaplacian g a u ∘ chartAt (Coordinates d) a)
      (chartLaplacian g b u ∘ chartAt (Coordinates d) b)
      ((chartAt (Coordinates d) a).source ∩ (chartAt (Coordinates d) b).source) := by
  let := finite_volume g μ hμ
  let := volume_open_pos g μ hμ
  let e := chartAt (Coordinates d) a
  let e' := chartAt (Coordinates d) b
  let A := chartLaplacian g a u ∘ e
  let B := chartLaplacian g b u ∘ e'
  let U := e.source ∩ e'.source
  have hU : IsOpen U := e.open_source.inter e'.open_source
  have hA : ContinuousOn A e.source :=
    (chartLaplacian_smooth g a u).continuousOn.comp e.continuousOn (fun _ h => e.map_source h)
  have hB : ContinuousOn B e'.source :=
    (chartLaplacian_smooth g b u).continuousOn.comp e'.continuousOn (fun _ h => e'.map_source h)
  have hintegrals (v : Smooth d M) (hv : tsupport (v : M → ℝ) ⊆ U) :
      (∫ x, A x * v x ∂μ) = ∫ x, B x * v x ∂μ := by
    have hv₁ := hv.trans (inter_subset_left : U ⊆ e.source)
    have hv₂ := hv.trans (inter_subset_right : U ⊆ e'.source)
    calc
      _ = ∫ x in e.source, A x * v x ∂μ := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (v : M → ℝ)
          from fun h => hx (hv₁ h)), mul_zero]
      _ = ∫ x in e.source, gradientPairing g u v x ∂μ := chart_weak_manifold g μ hμ a u v hv₁
      _ = ∫ x, gradientPairing g u v x ∂μ := setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => gradientPairing_of_notMem_tsupport g u v (fun h => hx (hv₁ h)))
      _ = ∫ x in e'.source, gradientPairing g u v x ∂μ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => gradientPairing_of_notMem_tsupport g u v (fun h => hx (hv₂ h)))).symm
      _ = ∫ x in e'.source, B x * v x ∂μ := (chart_weak_manifold g μ hμ b u v hv₂).symm
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (v : M → ℝ)
          from fun h => hx (hv₂ h)), mul_zero]

  have hle (P Q : M → ℝ) (hP : ContinuousOn P U) (hQ : ContinuousOn Q U)
      (hPQ : ∀ v : Smooth d M, tsupport (v : M → ℝ) ⊆ U →
        (∫ x, P x * v x ∂μ) = ∫ x, Q x * v x ∂μ) : ∀ x ∈ U, P x ≤ Q x := by
    intro x hx
    apply sub_nonpos.mp
    refine nonpos_of_test_integrals (d := d) μ hU (fun z => P z - Q z) (hP.sub hQ) ?_ x hx
    intro v hv
    have hp := (continuous_mul_of_tsupport hU hP v.contMDiff.continuous hv).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    have hq := (continuous_mul_of_tsupport hU hQ v.contMDiff.continuous hv).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    simp only [sub_mul, integral_sub hp hq, hPQ v hv, sub_self]
  intro x hx
  exact le_antisymm (hle A B (hA.mono inter_subset_left) (hB.mono inter_subset_right) hintegrals x hx)
    (hle B A (hB.mono inter_subset_right) (hA.mono inter_subset_left)
      (fun v hv => (hintegrals v hv).symm) x hx)

private theorem laplace_smooth [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric (d := d) M) (μ : Measure M) (hμ : IsRiemannianVolume g μ) (u : Smooth d M) :
    ContMDiff 𝓘(ℝ, Coordinates d) 𝓘(ℝ, ℝ) ∞ (laplaceBeltrami g u) := by
  intro a
  let e := chartAt (Coordinates d) a
  have hlocal : ContMDiffOn 𝓘(ℝ, Coordinates d) 𝓘(ℝ, ℝ) ∞ (chartLaplacian g a u ∘ e) e.source :=
    ((chartLaplacian_smooth g a u).contMDiffOn).comp contMDiffOn_chart
      (fun _ hx => e.map_source hx)
  have hglobal : ContMDiffOn 𝓘(ℝ, Coordinates d) 𝓘(ℝ, ℝ) ∞
      (laplaceBeltrami g u) e.source :=
    hlocal.congr fun x hx => chart_overlap g μ hμ x a u ⟨mem_chart_source _ _, hx⟩
  exact (hglobal a (mem_chart_source _ _)).contMDiffAt (e.open_source.mem_nhds (mem_chart_source _ _))

private theorem laplace_add (g : SmoothMetric (d := d) M) (u v : Smooth d M) :
    laplaceBeltrami g (u + v : Smooth d M) =
      laplaceBeltrami g u + laplaceBeltrami g v := by
  funext x
  let e := chartAt (Coordinates d) x
  have hy : e x ∈ e.target := e.map_source (mem_chart_source _ _)
  have h := e.open_target.mem_nhds hy
  have hpartial (i : Fin d) :
      coordinatePartial i (chartFlux g x (u + v : Smooth d M) i) (e x) =
        coordinatePartial i (chartFlux g x u i) (e x) +
        coordinatePartial i (chartFlux g x v i) (e x) := by
    have hu := ((chartFlux_smooth g x u i).differentiableOn (by simp) _ hy).differentiableAt h
    have hv := ((chartFlux_smooth g x v i).differentiableOn (by simp) _ hy).differentiableAt h
    have hflux : chartFlux g x (u + v : Smooth d M) i =ᶠ[𝓝 (e x)]
        chartFlux g x u i + chartFlux g x v i :=
      Filter.mem_of_superset h fun y hy => chartFlux_add g x u v i hy
    simp only [coordinatePartial, hflux.fderiv_eq, fderiv_add hu hv,
      add_apply]
  change chartLaplacian g x (u + v : Smooth d M) (e x) =
    chartLaplacian g x u (e x) + chartLaplacian g x v (e x)
  simp only [chartLaplacian, hpartial, Finset.sum_add_distrib, neg_add, add_div]

private theorem laplace_smul (g : SmoothMetric (d := d) M) (c : ℝ) (u : Smooth d M) :
    laplaceBeltrami g (c • u : Smooth d M) = c • laplaceBeltrami g u := by
  funext x
  let e := chartAt (Coordinates d) x
  have hy : e x ∈ e.target := e.map_source (mem_chart_source _ _)
  have h := e.open_target.mem_nhds hy
  have hpartial (i : Fin d) :
      coordinatePartial i (chartFlux g x (c • u : Smooth d M) i) (e x) =
        c * coordinatePartial i (chartFlux g x u i) (e x) := by
    have hu := ((chartFlux_smooth g x u i).differentiableOn (by simp) _ hy).differentiableAt h
    have hflux : chartFlux g x (c • u : Smooth d M) i =ᶠ[𝓝 (e x)]
        c • chartFlux g x u i :=
      Filter.mem_of_superset h fun y hy => chartFlux_smul g x c u i hy
    simp only [coordinatePartial, hflux.fderiv_eq, fderiv_const_smul hu,
      smul_apply, smul_eq_mul]
  change chartLaplacian g x (c • u : Smooth d M) (e x) = c * chartLaplacian g x u (e x)
  simp only [chartLaplacian, hpartial, ← Finset.mul_sum, neg_mul_eq_mul_neg, mul_div_assoc]

private noncomputable def laplace [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric (d := d) M) (μ : Measure M) (hμ : IsRiemannianVolume g μ) :
    Module.End ℝ (Smooth d M) where
  toFun u := ⟨laplaceBeltrami g u, laplace_smooth g μ hμ u⟩
  map_add' u v := ContMDiffMap.coe_injective (laplace_add g u v)
  map_smul' c u := ContMDiffMap.coe_injective (laplace_smul g c u)

private theorem laplace_pow_coe [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric (d := d) M) (μ : Measure M) (hμ : IsRiemannianVolume g μ) (j : ℕ) (u : Smooth d M) :
    ((laplace g μ hμ ^ j) u : M → ℝ) = (laplaceBeltrami g)^[j] u := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply']
    change laplaceBeltrami g ((laplace g μ hμ ^ j) u : M → ℝ) = _
    rw [ih]

private theorem coordinatePartial_congr {d : ℕ} {U : Set (Coordinates d)} (hU : IsOpen U)
    {f g : Coordinates d → ℝ} (h : EqOn f g U) (i : Fin d) :
    EqOn (coordinatePartial i f) (coordinatePartial i g) U := by
  intro x hx
  have he : f =ᶠ[𝓝 x] g := Filter.mem_of_superset (hU.mem_nhds hx) h
  simp only [coordinatePartial, he.fderiv_eq]

private theorem coordinatePartial_add {d : ℕ} {f g : Coordinates d → ℝ}
    {x : Coordinates d} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin d) :
    coordinatePartial i (fun y => f y + g y) x =
      coordinatePartial i f x + coordinatePartial i g x := by
  simp only [coordinatePartial, fderiv_fun_add hf hg, add_apply]

private theorem coordinatePartial_mul {d : ℕ} {f g : Coordinates d → ℝ}
    {x : Coordinates d} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin d) :
    coordinatePartial i (fun y => f y * g y) x =
      f x * coordinatePartial i g x + g x * coordinatePartial i f x := by
  simp only [coordinatePartial, fderiv_fun_mul hf hg, add_apply,
    smul_apply, smul_eq_mul]

private theorem coordinatePartial_sum {d : ℕ} {ι : Type*}
    (s : Finset ι) {f : ι → Coordinates d → ℝ} {x : Coordinates d}
    (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) x) (i : Fin d) :
    coordinatePartial i (fun y => ∑ j ∈ s, f j y) x =
      ∑ j ∈ s, coordinatePartial i (f j) x := by
  simp only [coordinatePartial, fderiv_fun_sum hf, sum_apply]

private theorem coordinatePartial_comm {d : ℕ} {f : Coordinates d → ℝ}
    {x : Coordinates d} (hf : ContDiffAt ℝ ∞ f x) (i j : Fin d) :
    coordinatePartial i (coordinatePartial j f) x = coordinatePartial j (coordinatePartial i f) x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have h2 : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hD := (hf.fderiv_right (m := 1) (by exact h2)).differentiableAt one_ne_zero
  have h (i j : Fin d) :
      coordinatePartial i (coordinatePartial j f) x = fderiv ℝ (fderiv ℝ f) x (b i) (b j) := by
    unfold coordinatePartial
    rw [fderiv_clm_apply hD (differentiableAt_const _)]
    simp [b]
  rw [h, h]
  exact (hf.isSymmSndFDerivAt (by simpa only [minSmoothness_of_isRCLikeNormedField] using h2)).eq _ _

private noncomputable def divergenceFlux {d : ℕ} (A : Fin d → Fin d → Coordinates d → ℝ)
    (u : Coordinates d → ℝ) (B : Fin d → Coordinates d → ℝ) (i : Fin d)
    (x : Coordinates d) : ℝ :=
  (∑ j, A i j x * coordinatePartial j u x) + B i x

private def DivergenceEquation {d : ℕ} (U : Set (Coordinates d))
    (A : Fin d → Fin d → Coordinates d → ℝ) (u F : Coordinates d → ℝ)
    (B : Fin d → Coordinates d → ℝ) : Prop :=
  EqOn (fun x => -(∑ i, coordinatePartial i (divergenceFlux A u B i) x)) F U

private theorem divergenceFlux_smooth {d : ℕ} {U : Set (Coordinates d)} (hU : IsOpen U)
    {A : Fin d → Fin d → Coordinates d → ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) U)
    {u : Coordinates d → ℝ} {B : Fin d → Coordinates d → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) U) (i : Fin d) :
    ContDiffOn ℝ ∞ (divergenceFlux A u B i) U :=
  (ContDiffOn.sum fun j _ => (hA i j).mul (coordinatePartial_smooth hU hu j)).add (hB i)

private noncomputable def differentiatedForcing {d : ℕ}
    (A : Fin d → Fin d → Coordinates d → ℝ) (u : Coordinates d → ℝ)
    (B : Fin d → Coordinates d → ℝ) (k i : Fin d) (x : Coordinates d) : ℝ :=
  (∑ j, coordinatePartial k (A i j) x * coordinatePartial j u x) + coordinatePartial k (B i) x

private theorem differentiatedForcing_smooth {d : ℕ} {U : Set (Coordinates d)} (hU : IsOpen U)
    {A : Fin d → Fin d → Coordinates d → ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) U)
    {u : Coordinates d → ℝ} {B : Fin d → Coordinates d → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) U) (k i : Fin d) :
    ContDiffOn ℝ ∞ (differentiatedForcing A u B k i) U :=
  (ContDiffOn.sum fun j _ => (coordinatePartial_smooth hU (hA i j) k).mul
    (coordinatePartial_smooth hU hu j)).add (coordinatePartial_smooth hU (hB i) k)

private theorem divergenceEquation_partial {d : ℕ} {U : Set (Coordinates d)} (hU : IsOpen U)
    {A : Fin d → Fin d → Coordinates d → ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) U)
    {u F : Coordinates d → ℝ} {B : Fin d → Coordinates d → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) U)
    (hE : DivergenceEquation U A u F B) (k : Fin d) :
    DivergenceEquation U A (coordinatePartial k u) (coordinatePartial k F)
      (differentiatedForcing A u B k) := by
  have hd {f : Coordinates d → ℝ} (hf : ContDiffOn ℝ ∞ f U) {x : Coordinates d} (hx : x ∈ U) :
      DifferentiableAt ℝ f x :=
    (hf.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
  have hflux (i : Fin d) : EqOn (coordinatePartial k (divergenceFlux A u B i))
      (divergenceFlux A (coordinatePartial k u) (differentiatedForcing A u B k) i) U := by
    intro x hx
    unfold divergenceFlux differentiatedForcing
    rw [coordinatePartial_add (hd (ContDiffOn.sum (fun j _ =>
      (hA i j).mul (coordinatePartial_smooth hU hu j))) hx) (hd (hB i) hx),
      coordinatePartial_sum _ (fun j _ => hd ((hA i j).mul (coordinatePartial_smooth hU hu j)) hx)]
    simp only [coordinatePartial_mul (hd (hA i _) hx) (hd (coordinatePartial_smooth hU hu _) hx),
      coordinatePartial_comm ((hu x hx).contDiffAt (hU.mem_nhds hx)) k,
      Finset.sum_add_distrib]
    simp only [mul_comm (coordinatePartial _ u _), add_assoc]
  intro x hx
  change -(∑ i, coordinatePartial i (divergenceFlux A (coordinatePartial k u)
    (differentiatedForcing A u B k) i) x) = coordinatePartial k F x
  have hinner : ∀ i, coordinatePartial i (divergenceFlux A (coordinatePartial k u)
      (differentiatedForcing A u B k) i) x =
        coordinatePartial k (coordinatePartial i (divergenceFlux A u B i)) x := by
    intro i
    rw [← coordinatePartial_congr hU (hflux i) i hx,
      coordinatePartial_comm (((divergenceFlux_smooth hU hA hu hB i) x hx).contDiffAt
        (hU.mem_nhds hx))]
  have hneg (v : Coordinates d → ℝ) : coordinatePartial k (fun y => -v y) x =
      -coordinatePartial k v x := by simp only [coordinatePartial, fderiv_fun_neg, neg_apply]
  calc
    _ = -(∑ i, coordinatePartial k (coordinatePartial i (divergenceFlux A u B i)) x) := by simp only [hinner]
    _ = coordinatePartial k (fun y => -(∑ i, coordinatePartial i (divergenceFlux A u B i) y)) x := by
      rw [hneg, coordinatePartial_sum _ (fun i _ => hd
        (coordinatePartial_smooth hU (divergenceFlux_smooth hU hA hu hB i) i) hx)]
    _ = _ := coordinatePartial_congr hU hE k hx

private theorem divergenceEquation_weak {d : ℕ} {U L : Set (Coordinates d)}
    (hU : IsOpen U) (hL : IsCompact L) (hLU : L ⊆ U)
    {A : Fin d → Fin d → Coordinates d → ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) U)
    {u F : Coordinates d → ℝ} {B : Fin d → Coordinates d → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) U)
    (hE : DivergenceEquation U A u F B) (w : Coordinates d → ℝ)
    (hw : ContDiff ℝ ∞ w) (hwL : tsupport w ⊆ L) :
    (∫ x in L, ∑ i, divergenceFlux A u B i x * coordinatePartial i w x) =
      ∫ x in L, F x * w x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let P := divergenceFlux A u B
  have hP (i : Fin d) : ContDiffOn ℝ ∞ (P i) U := divergenceFlux_smooth hU hA hu hB i
  have hwc : HasCompactSupport w := hL.of_isClosed_subset (isClosed_tsupport w) hwL
  have hDwL (i : Fin d) : tsupport (coordinatePartial i w) ⊆ L :=
    (tsupport_fderiv_apply_subset ℝ (b i) (f := w)).trans hwL
  have hleft (i : Fin d) : IntegrableOn (fun x => P i x * coordinatePartial i w x) L :=
    (((hP i).continuousOn.mul (((hw.continuous_fderiv (by simp)).clm_apply
      continuous_const).continuousOn)).mono hLU).integrableOn_compact (μ := volume) hL
  have hright (i : Fin d) : IntegrableOn (fun x => -coordinatePartial i (P i) x * w x) L :=
    ((((coordinatePartial_smooth hU (hP i) i).continuousOn.neg).mul
      hw.continuous.continuousOn).mono hLU).integrableOn_compact (μ := volume) hL
  have hibp (i : Fin d) : (∫ x in L, P i x * coordinatePartial i w x) =
      ∫ x in L, -coordinatePartial i (P i) x * w x := by
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (f := fun x => P i x * coordinatePartial i w x) hU.measurableSet hLU
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport
          (show x ∉ tsupport (coordinatePartial i w) from fun h => hx.2 (hDwL i h)), mul_zero]),
      ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (f := fun x => -coordinatePartial i (P i) x * w x) hU.measurableSet hLU
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport
          (show x ∉ tsupport w from fun h => hx.2 (hwL h)), mul_zero])]
    exact (local_integration_by_parts volume hU (hP i) hw hwc (hwL.trans hLU) (b i)).symm
  change (∫ x in L, ∑ i, P i x * coordinatePartial i w x) = _
  rw [integral_finsetSum _ fun i _ => hleft i]
  simp_rw [hibp]
  rw [← integral_finsetSum _ fun i _ => hright i]
  apply setIntegral_congr_fun hL.isClosed.measurableSet
  intro x hx
  dsimp only
  rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  exact congrArg (fun r : ℝ => r * w x) (hE (hLU hx))

private theorem localized_energy_algebra {d : ℕ} (c D : ℝ) (hc : 0 < c) (hD : 0 ≤ D)
    (A : Fin d → Fin d → ℝ) (p q B : Fin d → ℝ) (u F η : ℝ)
    (hη : η ∈ Icc 0 1)
    (hA : c * (∑ i, p i ^ 2) ≤ ∑ i, (∑ j, A i j * p j) * p i)
    (hcross : ∀ j, (2 * (∑ i, A i j * q i)) ^ 2 ≤ D)
    (hq : ∀ i, (2 * η * q i) ^ 2 ≤ D) :
    (c / 2) * (∑ i, (η * p i) ^ 2) ≤
      (∑ i, ((∑ j, A i j * p j) + B i) * (η ^ 2 * p i + 2 * η * q i * u)) -
        F * (η ^ 2 * u) +
      ((d : ℝ) * ((D + 1) / c + (D + 1) / 2) + 1 / 2) *
        (u ^ 2 + F ^ 2 + ∑ i, B i ^ 2) := by
  let Q := u ^ 2 + F ^ 2 + ∑ i, B i ^ 2
  let t (i : Fin d) := η * p i
  let b (i : Fin d) := 2 * (∑ j, A j i * q j)
  let r (i : Fin d) := 2 * η * q i
  have hη2 : η ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hη.1 (sub_nonneg.mpr hη.2)]
  have hQsum : 0 ≤ ∑ i, B i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (B i)
  have huQ : u ^ 2 ≤ Q := by dsimp [Q]; nlinarith [sq_nonneg F]
  have hFQ : F ^ 2 ≤ Q := by dsimp [Q]; nlinarith [sq_nonneg u]
  have hBQ (i : Fin d) : B i ^ 2 ≤ Q := by
    have := Finset.single_le_sum (f := fun i => B i ^ 2)
      (fun j _ => sq_nonneg (B j)) (Finset.mem_univ i)
    dsimp [Q]
    nlinarith [sq_nonneg u, sq_nonneg F]
  have hquad (x y : ℝ) : -x * y ≤ c / 2 * x ^ 2 + (y ^ 2) / (2 * c) := by
    have hh : (-x * y - c / 2 * x ^ 2) * (2 * c) ≤ y ^ 2 := by
      nlinarith only [sq_nonneg (c * x + y)]
    exact sub_le_iff_le_add'.mp ((le_div_iff₀ (by positivity : 0 < 2 * c)).mpr hh)
  have hmix (i : Fin d) :
      -(u * b i + η * B i) * t i ≤ c / 2 * t i ^ 2 + ((D + 1) / c) * Q := by
    have hb := mul_le_mul_of_nonneg_left (hcross i) (sq_nonneg u)
    have hv := mul_le_mul_of_nonneg_right hη2 (sq_nonneg (B i))
    have hd := mul_le_mul_of_nonneg_left huQ hD
    have hh : (u * b i + η * B i) ^ 2 ≤ 2 * ((D + 1) * Q) := by
      change u ^ 2 * (b i) ^ 2 ≤ u ^ 2 * D at hb
      calc
        _ ≤ 2 * ((u * b i) ^ 2 + (η * B i) ^ 2) :=
          by nlinarith only [sq_nonneg (u * b i - η * B i)]
        _ ≤ _ := by nlinarith only [hb, hv, hd, hBQ i]
    refine (hquad (t i) (u * b i + η * B i)).trans' ?_ |>.trans ?_
    · ring_nf
      exact le_rfl
    · apply add_le_add_right
      rw [div_le_iff₀ (by positivity : 0 < 2 * c)]
      calc
        _ ≤ 2 * ((D + 1) * Q) := hh
        _ = (D + 1) / c * Q * (2 * c) := by field_simp [hc.ne']
  have hrest (i : Fin d) : -(r i * u * B i) ≤ ((D + 1) / 2) * Q := by
    have hr := mul_le_mul_of_nonneg_left (hq i) (sq_nonneg u)
    change u ^ 2 * (r i) ^ 2 ≤ u ^ 2 * D at hr
    have hd := mul_le_mul_of_nonneg_left huQ hD
    nlinarith only [sq_nonneg (r i * u + B i), hr, hd, hBQ i]
  have hf : F * (η ^ 2 * u) ≤ (1 / 2) * Q := by
    have hv := mul_le_mul_of_nonneg_right hη2 (sq_nonneg u)
    have hw := mul_le_mul_of_nonneg_right hη2 (sq_nonneg (η * u))
    have hfu : (η ^ 2 * u) ^ 2 ≤ u ^ 2 := by nlinarith only [hv, hw]
    dsimp [Q]
    nlinarith only [sq_nonneg (F - η ^ 2 * u), hfu, hQsum]
  have ht : c * (∑ i, t i ^ 2) ≤ ∑ i, (∑ j, A i j * p j) * (η ^ 2 * p i) := by
    calc
      _ = η ^ 2 * (c * (∑ i, p i ^ 2)) := by
        simp only [t, mul_pow, ← Finset.mul_sum]
        ring
      _ ≤ η ^ 2 * (∑ i, (∑ j, A i j * p j) * p i) :=
        mul_le_mul_of_nonneg_left hA (sq_nonneg η)
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
  have hswap : (∑ i, (∑ j, A i j * p j) * (2 * η * q i * u)) =
      ∑ i, u * b i * t i := by
    simp only [b, t, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsplit :
      (∑ i, ((∑ j, A i j * p j) + B i) * (η ^ 2 * p i + 2 * η * q i * u)) =
        (∑ i, (∑ j, A i j * p j) * (η ^ 2 * p i)) +
          (∑ i, (u * b i + η * B i) * t i) + ∑ i, r i * u * B i := by
    simp only [add_mul, mul_add, Finset.sum_add_distrib, hswap]
    have h₁ : (∑ i, B i * (η ^ 2 * p i)) = ∑ i, η * B i * t i :=
      Finset.sum_congr rfl fun i _ => by dsimp [t]; ring
    have h₂ : (∑ i, B i * (2 * η * q i * u)) = ∑ i, r i * u * B i :=
      Finset.sum_congr rfl fun i _ => by dsimp [r]; ring
    rw [h₁, h₂]
    ring
  have hm := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmix i)
  have hr := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrest i)
  simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hm hr
  change (c / 2) * (∑ i, t i ^ 2) ≤ _ + _ * Q
  rw [hsplit]
  nlinarith only [ht, hm, hr, hf]

private theorem compact_cutoff {d : ℕ} {K U : Set (Coordinates d)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ L : Set (Coordinates d), IsCompact L ∧ L ⊆ U ∧
      ∃ χ : Coordinates d → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ L ∧
        (∀ x, χ x ∈ Icc 0 1) ∧ ∃ V : Set (Coordinates d), IsOpen V ∧ K ⊆ V ∧
          EqOn χ 1 V := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨J, hJ, hKJ, hJL⟩ := exists_compact_between hK isOpen_interior hKL
  obtain ⟨χ, hχ, hχrange, hχsupp, hχone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (𝓘(ℝ, Coordinates d))
      (n := ⊤) isOpen_interior hJ.isClosed hJL
  refine ⟨L, hL, hLU, χ, hχ.contDiff, ?_, fun x => hχrange (mem_range_self x),
    interior J, isOpen_interior, hKJ, fun x hx => (hχone x).mp (interior_subset hx)⟩
  exact closure_minimal (hχsupp.trans_subset interior_subset) hL.isClosed

private theorem contDiff_mul_of_tsupport {d : ℕ} {U : Set (Coordinates d)} (hU : IsOpen U)
    {χ u : Coordinates d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hu : ContDiffOn ℝ ∞ u U)
    (hχU : tsupport χ ⊆ U) : ContDiff ℝ ∞ (fun x => χ x * u x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.mul ((hu x (hχU hx)).contDiffAt (hU.mem_nhds (hχU hx)))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

private theorem local_sq_bound {d : ℕ} {L U : Set (Coordinates d)} (hL : IsCompact L)
    (hLU : L ⊆ U) {f : Coordinates d → ℝ} (hf : ContinuousOn f U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ L, f x ^ 2 ≤ C := by
  obtain ⟨C, hC⟩ := (hL.image_of_continuousOn ((hf.pow 2).mono hLU)).bddAbove
  exact ⟨max C 0, le_max_right _ _, fun x hx => (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

private theorem localized_energy {d : ℕ} {U K : Set (Coordinates d)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (A : Fin d → Fin d → Coordinates d → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) U)
    (hcoercive : ∀ L : Set (Coordinates d), IsCompact L → L ⊆ U →
      ∃ c : ℝ, 0 < c ∧ ∀ x ∈ L, ∀ p : Fin d → ℝ,
        c * (∑ i, p i ^ 2) ≤ ∑ i, (∑ j, A i j x * p j) * p i) :
    ∃ (L : Set (Coordinates d)) (C : ℝ), IsCompact L ∧ K ⊆ L ∧ L ⊆ U ∧ 0 ≤ C ∧
      ∀ (u F : Coordinates d → ℝ) (B : Fin d → Coordinates d → ℝ),
        ContDiffOn ℝ ∞ u U → ContDiffOn ℝ ∞ F U → (∀ i, ContDiffOn ℝ ∞ (B i) U) →
        (∀ w : Coordinates d → ℝ, ContDiff ℝ ∞ w → tsupport w ⊆ L →
          (∫ x in L, ∑ i, ((∑ j, A i j x * coordinatePartial j u x) + B i x) *
            coordinatePartial i w x) = ∫ x in L, F x * w x) →
        (∫ x in K, ∑ i, coordinatePartial i u x ^ 2) ≤
          C * (∫ x in L, u x ^ 2 + F x ^ 2 + ∑ i, B i x ^ 2) := by
  classical
  obtain ⟨L, hL, hLU, χ, hχ, hχL, hχrange, V, hV, hKV, hχone⟩ := compact_cutoff hK hU hKU
  have hKL : K ⊆ L := by
    intro x hx
    exact hχL (subset_tsupport _ (by simp [Function.mem_support, hχone (hKV hx)]))
  obtain ⟨c, hc, hcL⟩ := hcoercive L hL hLU
  let q i := coordinatePartial i χ
  have hq (i : Fin d) : Continuous (q i) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  choose D₁ hD₁ hbd₁ using fun j : Fin d =>
    local_sq_bound hL hLU (f := fun x => 2 * ∑ i, A i j x * q i x)
      (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
        (hA i j).continuousOn.mul (hq i).continuousOn))
  choose D₂ hD₂ hbd₂ using fun i : Fin d =>
    local_sq_bound hL hLU (f := fun x => 2 * χ x * q i x)
      ((continuousOn_const.mul hχ.continuous.continuousOn).mul (hq i).continuousOn)
  let D := ∑ i, (D₁ i + D₂ i)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => add_nonneg (hD₁ i) (hD₂ i)
  have hDle (i : Fin d) : D₁ i + D₂ i ≤ D :=
    Finset.single_le_sum (fun j _ => add_nonneg (hD₁ j) (hD₂ j)) (Finset.mem_univ i)
  let C₀ : ℝ := (d : ℝ) * ((D + 1) / c + (D + 1) / 2) + 1 / 2
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨L, C₀ / (c / 2), hL, hKL, hLU, by positivity, ?_⟩
  intro u F B hu hF hB hweak
  let w (x : Coordinates d) := χ x ^ 2 * u x
  have hsqχ : tsupport (fun x => χ x ^ 2) ⊆ tsupport χ :=
    closure_mono fun x hx h => hx (show χ x ^ 2 = 0 by rw [h, zero_pow (by decide)])
  have hw : ContDiff ℝ ∞ w :=
    contDiff_mul_of_tsupport hU (hχ.pow 2) hu (hsqχ.trans (hχL.trans hLU))
  have hwL : tsupport w ⊆ L := tsupport_mul_subset_left.trans (hsqχ.trans hχL)
  let p (i : Fin d) := coordinatePartial i u
  have hp (i : Fin d) : ContDiffOn ℝ ∞ (p i) U := coordinatePartial_smooth hU hu i
  have hwD (i : Fin d) {x : Coordinates d} (hx : x ∈ U) :
      coordinatePartial i w x = χ x ^ 2 * p i x + 2 * χ x * q i x * u x := by
    have hu' := (hu.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
    have hχ' := hχ.differentiable (by simp) x
    change fderiv ℝ (fun y => χ y ^ 2 * u y) x _ = _
    have hχsq : DifferentiableAt ℝ (fun y => χ y ^ 2) x := hχ'.pow 2
    rw [fderiv_fun_mul hχsq hu']
    simp only [fderiv_fun_pow 2 hχ',
      add_apply, smul_apply, smul_eq_mul,
      Nat.reduceSub, pow_one]
    dsimp [p, q, coordinatePartial]
    ring
  let X (x : Coordinates d) := ∑ i, (χ x * p i x) ^ 2
  let Y (x : Coordinates d) := ∑ i, ((∑ j, A i j x * p j x) + B i x) * coordinatePartial i w x
  let Z (x : Coordinates d) := u x ^ 2 + F x ^ 2 + ∑ i, B i x ^ 2
  have hX : ContinuousOn X U := continuousOn_finsetSum _ fun i _ =>
    (hχ.continuous.continuousOn.mul (hp i).continuousOn).pow 2
  have hY : ContinuousOn Y U := continuousOn_finsetSum _ fun i _ =>
    ((continuousOn_finsetSum _ fun j _ => (hA i j).continuousOn.mul (hp j).continuousOn).add
      (hB i).continuousOn).mul
      (((hw.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)
  have hZ : ContinuousOn Z U := ((hu.continuousOn.pow 2).add (hF.continuousOn.pow 2)).add
    (continuousOn_finsetSum _ fun i _ => (hB i).continuousOn.pow 2)
  have iX := (hX.mono hLU).integrableOn_compact (μ := volume) hL
  have iY := (hY.mono hLU).integrableOn_compact (μ := volume) hL
  have iZ := (hZ.mono hLU).integrableOn_compact (μ := volume) hL
  have iFw : IntegrableOn (fun x => F x * w x) L volume := ((hF.continuousOn.mul hw.continuous.continuousOn).mono hLU).integrableOn_compact (μ := volume) hL
  have hpoint (x : Coordinates d) (hx : x ∈ L) :
      (c / 2) * X x ≤ Y x - F x * w x + C₀ * Z x := by
    simp only [X, Y, C₀, Z, hwD _ (hLU hx)]
    exact localized_energy_algebra c D hc hD (fun i j => A i j x) (fun i => p i x)
      (fun i => q i x) (fun i => B i x) (u x) (F x) (χ x) (hχrange x) (hcL x hx _)
      (fun i => (hbd₁ i x hx).trans ((le_add_of_nonneg_right (hD₂ i)).trans (hDle i)))
      (fun i => (hbd₂ i x hx).trans ((le_add_of_nonneg_left (hD₁ i)).trans (hDle i)))
  have hI := setIntegral_mono_on (iX.const_mul (c / 2))
    ((iY.sub iFw).add (iZ.const_mul C₀)) hL.isClosed.measurableSet hpoint
  change (∫ x in L, (c / 2) * X x) ≤ ∫ x in L, (Y x - F x * w x) + C₀ * Z x at hI
  have hW : (∫ x in L, Y x) = ∫ x in L, F x * w x := hweak w hw hwL
  have hSub : IntegrableOn (fun x => Y x - F x * w x) L volume := iY.sub iFw
  have hZmul : IntegrableOn (fun x => C₀ * Z x) L volume := iZ.const_mul C₀
  rw [integral_const_mul, integral_add hSub hZmul, integral_sub iY iFw, hW,
    sub_self, zero_add, integral_const_mul] at hI
  have hIK : (∫ x in K, ∑ i, p i x ^ 2) = ∫ x in K, X x := by
    apply setIntegral_congr_fun hK.isClosed.measurableSet
    intro x hx
    have hxχ : χ x = 1 := hχone (hKV hx)
    simp [X, hxχ]
  rw [hIK]
  have hXL := setIntegral_mono_set iX
    (Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg (χ x * p i x))
    (Eventually.of_forall hKL)
  apply hXL.trans
  rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < c / 2 by positivity), mul_comm]
  exact hI

private def LocalSqZero {d : ℕ} (U : Set (Coordinates d)) (u : ℕ → Coordinates d → ℝ) : Prop :=
  ∀ K : Set (Coordinates d), IsCompact K → K ⊆ U →
    Tendsto (fun n => ∫ x in K, u n x ^ 2) atTop (𝓝 0)

private def LocalSqDerivs {d : ℕ} (U : Set (Coordinates d)) :
    ℕ → (ℕ → Coordinates d → ℝ) → Prop
  | 0, u => LocalSqZero U u
  | n + 1, u => LocalSqZero U u ∧ ∀ i : Fin d, LocalSqDerivs U n (fun t => coordinatePartial i (u t))

private theorem localSqDerivs_base {d : ℕ} {U : Set (Coordinates d)} {n : ℕ}
    {u : ℕ → Coordinates d → ℝ} (h : LocalSqDerivs U n u) : LocalSqZero U u := by
  cases n
  · exact h
  · exact h.1

private theorem localSqDerivs_less {d : ℕ} {U : Set (Coordinates d)} {n : ℕ}
    {u : ℕ → Coordinates d → ℝ} (h : LocalSqDerivs U (n + 1) u) : LocalSqDerivs U n u := by
  induction n generalizing u with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1, fun i => ih (h.2 i)⟩

private theorem localSqDerivs_congr {d : ℕ} {U : Set (Coordinates d)} (hU : IsOpen U) (n : ℕ)
    {u v : ℕ → Coordinates d → ℝ} (h : LocalSqDerivs U n u) (he : ∀ t, EqOn (u t) (v t) U) :
    LocalSqDerivs U n v := by
  have base : LocalSqZero U v := by
    intro K hK hKU
    refine (localSqDerivs_base h K hK hKU).congr' (Eventually.of_forall fun t => ?_)
    exact setIntegral_congr_fun hK.isClosed.measurableSet
      (fun x hx => congrArg (fun r : ℝ => r ^ 2) (he t (hKU hx)))
  revert base
  induction n generalizing u v with
  | zero => exact id
  | succ n ih =>
    intro base
    refine ⟨base, fun i => ih (h.2 i) (fun t => coordinatePartial_congr hU (he t) i) ?_⟩
    intro K hK hKU
    refine (localSqDerivs_base (h.2 i) K hK hKU).congr' (Eventually.of_forall fun t => ?_)
    exact setIntegral_congr_fun hK.isClosed.measurableSet (fun x hx =>
      congrArg (fun r : ℝ => r ^ 2) (coordinatePartial_congr hU (he t) i (hKU hx)))

private theorem localSqDerivs_zero {d : ℕ} {U : Set (Coordinates d)} (n : ℕ) :
    LocalSqDerivs U n (fun _ _ => 0) := by
  have base : LocalSqZero U (fun _ _ => 0) := by
    intro K hK hKU
    simp
  induction n with
  | zero => exact base
  | succ n ih =>
    refine ⟨base, fun i => ?_⟩
    have hz : coordinatePartial i (fun _ : Coordinates d => (0 : ℝ)) = fun _ => 0 := by
      funext x
      simp [coordinatePartial]
    simp only [hz]
    exact ih

private theorem localSqZero_add {d : ℕ} {U : Set (Coordinates d)}
    {u v : ℕ → Coordinates d → ℝ} (hu : ∀ t, ContinuousOn (u t) U) (hv : ∀ t, ContinuousOn (v t) U)
    (h : LocalSqZero U u) (h' : LocalSqZero U v) :
    LocalSqZero U (fun t x => u t x + v t x) := by
  intro K hK hKU
  have hlim : Tendsto (fun t => 2 * ((∫ x in K, u t x ^ 2) + ∫ x in K, v t x ^ 2))
      atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using ((h K hK hKU).add (h' K hK hKU)).const_mul 2
  refine squeeze_zero (fun t => integral_nonneg fun x => sq_nonneg _) (fun t => ?_) hlim
  have hu' : IntegrableOn (fun x => u t x ^ 2) K volume := ((hu t).mono hKU).pow 2 |>.integrableOn_compact (μ := volume) hK
  have hv' : IntegrableOn (fun x => v t x ^ 2) K volume := ((hv t).mono hKU).pow 2 |>.integrableOn_compact (μ := volume) hK
  have hadd := (((hu t).add (hv t)).pow 2 |>.mono hKU).integrableOn_compact (μ := volume) hK
  rw [← integral_add hu' hv', ← integral_const_mul]
  exact setIntegral_mono_on hadd ((hu'.add hv').const_mul 2) hK.isClosed.measurableSet
    (fun x _ => by dsimp only; nlinarith only [sq_nonneg (u t x - v t x)])

private theorem localSqZero_mul {d : ℕ} {U : Set (Coordinates d)}
    {a : Coordinates d → ℝ} {u : ℕ → Coordinates d → ℝ}
    (ha : ContinuousOn a U) (hu : ∀ t, ContinuousOn (u t) U) (h : LocalSqZero U u) :
    LocalSqZero U (fun t x => a x * u t x) := by
  intro K hK hKU
  obtain ⟨C, _, hC⟩ := local_sq_bound hK hKU ha
  have hlim : Tendsto (fun t => C * ∫ x in K, u t x ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero] using (h K hK hKU).const_mul C
  refine squeeze_zero (fun t => integral_nonneg fun x => sq_nonneg _) (fun t => ?_) hlim
  have i₁ := (((ha.mul (hu t)).pow 2).mono hKU).integrableOn_compact (μ := volume) hK
  have i₂ := (((hu t).pow 2).mono hKU).integrableOn_compact (μ := volume) hK
  rw [← integral_const_mul]
  refine setIntegral_mono_on i₁ (i₂.const_mul C) hK.isClosed.measurableSet (fun x hx => ?_)
  dsimp only
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (hC x hx) (sq_nonneg _)

private theorem localSqDerivs_add {d : ℕ} {U : Set (Coordinates d)} (hU : IsOpen U) (n : ℕ)
    {u v : ℕ → Coordinates d → ℝ} (hu : ∀ t, ContDiffOn ℝ ∞ (u t) U) (hv : ∀ t, ContDiffOn ℝ ∞ (v t) U)
    (h : LocalSqDerivs U n u) (h' : LocalSqDerivs U n v) :
    LocalSqDerivs U n (fun t x => u t x + v t x) := by
  have base := localSqZero_add (fun t => (hu t).continuousOn) (fun t => (hv t).continuousOn)
    (localSqDerivs_base h) (localSqDerivs_base h')
  revert base
  induction n generalizing u v with
  | zero => exact id
  | succ n ih =>
    intro base
    refine ⟨base, fun i => ?_⟩
    have hdu := fun t => coordinatePartial_smooth hU (hu t) i
    have hdv := fun t => coordinatePartial_smooth hU (hv t) i
    apply localSqDerivs_congr hU n (ih hdu hdv (h.2 i) (h'.2 i)
      (localSqZero_add (fun t => (hdu t).continuousOn) (fun t => (hdv t).continuousOn)
        (localSqDerivs_base (h.2 i)) (localSqDerivs_base (h'.2 i))))
    intro t x hx
    exact (coordinatePartial_add
      (((hu t).differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx))
      (((hv t).differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)) i).symm

private theorem localSqDerivs_mul {d : ℕ} {U : Set (Coordinates d)} (hU : IsOpen U) (n : ℕ)
    {a : Coordinates d → ℝ} {u : ℕ → Coordinates d → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hu : ∀ t, ContDiffOn ℝ ∞ (u t) U) (h : LocalSqDerivs U n u) :
    LocalSqDerivs U n (fun t x => a x * u t x) := by
  have base := localSqZero_mul ha.continuousOn (fun t => (hu t).continuousOn) (localSqDerivs_base h)
  revert base
  induction n generalizing a u with
  | zero => exact id
  | succ n ih =>
    intro base
    refine ⟨base, fun i => ?_⟩
    have hdu := fun t => coordinatePartial_smooth hU (hu t) i
    have hda := coordinatePartial_smooth hU ha i
    have h₁ := ih ha hdu (h.2 i) (localSqZero_mul ha.continuousOn (fun t => (hdu t).continuousOn)
      (localSqDerivs_base (h.2 i)))
    have h₂ := ih hda hu (localSqDerivs_less h)
      (localSqZero_mul hda.continuousOn (fun t => (hu t).continuousOn) (localSqDerivs_base h))
    apply localSqDerivs_congr hU n (localSqDerivs_add hU n
      (fun t => ha.mul (coordinatePartial_smooth hU (hu t) i))
      (fun t => (coordinatePartial_smooth hU ha i).mul (hu t)) h₁ h₂)
    intro t x hx
    rw [coordinatePartial_mul
      ((ha.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx))
      (((hu t).differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)) i]
    exact congrArg (fun r : ℝ => a x * coordinatePartial i (u t) x + r) (mul_comm _ _)

private theorem localSqDerivs_sum {d : ℕ} {U : Set (Coordinates d)} (hU : IsOpen U) (n : ℕ)
    {ι : Type*} (s : Finset ι) {u : ι → ℕ → Coordinates d → ℝ}
    (hu : ∀ i ∈ s, ∀ t, ContDiffOn ℝ ∞ (u i t) U) (h : ∀ i ∈ s, LocalSqDerivs U n (u i)) :
    LocalSqDerivs U n (fun t x => ∑ i ∈ s, u i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (localSqDerivs_zero (U := U) n)
  | insert i s hi ih =>
    have hs j (hj : j ∈ s) := Finset.mem_insert_of_mem (b := i) hj
    simp only [Finset.sum_insert hi]
    exact localSqDerivs_add hU n (hu i (Finset.mem_insert_self i s))
      (fun t => ContDiffOn.sum (fun j hj => hu j (hs j hj) t)) (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => hu j (hs j hj)) (fun j hj => h j (hs j hj)))

private def LocallyCoercive {d : ℕ} (U : Set (Coordinates d))
    (A : Fin d → Fin d → Coordinates d → ℝ) : Prop :=
  ∀ L : Set (Coordinates d), IsCompact L → L ⊆ U →
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ L, ∀ p : Fin d → ℝ,
      c * (∑ i, p i ^ 2) ≤ ∑ i, (∑ j, A i j x * p j) * p i

private theorem localSq_derivative {d : ℕ} {U : Set (Coordinates d)} (hU : IsOpen U)
    {A : Fin d → Fin d → Coordinates d → ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) U)
    (hcoercive : LocallyCoercive U A)
    {u F : ℕ → Coordinates d → ℝ} {B : Fin d → ℕ → Coordinates d → ℝ}
    (hu : ∀ t, ContDiffOn ℝ ∞ (u t) U) (hF : ∀ t, ContDiffOn ℝ ∞ (F t) U)
    (hB : ∀ i t, ContDiffOn ℝ ∞ (B i t) U)
    (hE : ∀ t, DivergenceEquation U A (u t) (F t) (fun i => B i t))
    (h : LocalSqZero U u) (h' : LocalSqZero U F) (h'' : ∀ i, LocalSqZero U (B i))
    (i : Fin d) : LocalSqZero U (fun t => coordinatePartial i (u t)) := by
  intro K hK hKU
  obtain ⟨L, C, hL, hKL, hLU, _, henergy⟩ := localized_energy hU hK hKU A hA hcoercive
  let z (t : ℕ) := ∫ x in L, u t x ^ 2 + F t x ^ 2 + ∑ j, B j t x ^ 2
  have hz : Tendsto z atTop (𝓝 0) := by
    have hs := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun j _ => h'' j L hL hLU
    have hh := ((h L hL hLU).add (h' L hL hLU)).add hs
    simp only [add_zero, Finset.sum_const_zero] at hh
    convert hh using 1
    funext t
    have iU : IntegrableOn (fun x => u t x ^ 2) L volume := (((hu t).continuousOn.pow 2).mono hLU).integrableOn_compact (μ := volume) hL
    have iF : IntegrableOn (fun x => F t x ^ 2) L volume := (((hF t).continuousOn.pow 2).mono hLU).integrableOn_compact (μ := volume) hL
    have iB (j : Fin d) : IntegrableOn (fun x => B j t x ^ 2) L volume := (((hB j t).continuousOn.pow 2).mono hLU).integrableOn_compact (μ := volume) hL
    change (∫ x in L, u t x ^ 2 + F t x ^ 2 + ∑ j, B j t x ^ 2) = _
    have iUF : IntegrableOn (fun x => u t x ^ 2 + F t x ^ 2) L volume := iU.add iF
    have iBs : IntegrableOn (fun x => ∑ j, B j t x ^ 2) L volume :=
      integrable_finsetSum _ fun j _ => iB j
    rw [integral_add iUF iBs, integral_add iU iF, integral_finsetSum _ fun j _ => iB j]
  have hz' : Tendsto (fun t => C * z t) atTop (𝓝 0) := by simpa only [mul_zero] using hz.const_mul C
  refine squeeze_zero (fun t => integral_nonneg fun _ => sq_nonneg _) (fun t => ?_) hz'
  have iP (j : Fin d) := (((coordinatePartial_smooth hU (hu t) j).continuousOn.pow 2).mono hKU).integrableOn_compact (μ := volume) hK
  refine (setIntegral_mono_on (iP i) (integrable_finsetSum _ fun j _ => iP j)
    hK.isClosed.measurableSet
    (fun x _ => Finset.single_le_sum (fun j _ => sq_nonneg (coordinatePartial j (u t) x)) (Finset.mem_univ i))).trans ?_
  exact henergy (u t) (F t) (fun i => B i t) (hu t) (hF t) (fun i => hB i t)
    (divergenceEquation_weak hU hL hLU hA (hu t) (fun i => hB i t) (hE t))

private theorem localSq_regularity {d : ℕ} {U : Set (Coordinates d)} (hU : IsOpen U) (n : ℕ)
    {A : Fin d → Fin d → Coordinates d → ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) U)
    (hcoercive : LocallyCoercive U A)
    {u F : ℕ → Coordinates d → ℝ} {B : Fin d → ℕ → Coordinates d → ℝ}
    (hu : ∀ t, ContDiffOn ℝ ∞ (u t) U) (hF : ∀ t, ContDiffOn ℝ ∞ (F t) U)
    (hB : ∀ i t, ContDiffOn ℝ ∞ (B i t) U)
    (hE : ∀ t, DivergenceEquation U A (u t) (F t) (fun i => B i t))
    (h : LocalSqZero U u) (h' : LocalSqDerivs U n F) (h'' : ∀ i, LocalSqDerivs U n (B i)) :
    LocalSqDerivs U (n + 1) u := by
  induction n generalizing u F B with
  | zero =>
    exact ⟨h, localSq_derivative hU hA hcoercive hu hF hB hE h h' h''⟩
  | succ n ih =>
    have hUder := ih hu hF hB hE h (localSqDerivs_less h')
      (fun i => localSqDerivs_less (h'' i))
    refine ⟨h, fun i => ?_⟩
    refine ih (fun t => coordinatePartial_smooth hU (hu t) i)
      (fun t => coordinatePartial_smooth hU (hF t) i)
      (fun j t => differentiatedForcing_smooth hU hA (hu t) (fun k => hB k t) i j)
      (fun t => divergenceEquation_partial hU hA (hu t) (fun j => hB j t) (hE t) i)
      (localSqDerivs_base (hUder.2 i)) (h'.2 i) (fun j => ?_)
    exact localSqDerivs_add hU n
      (fun t => ContDiffOn.sum (fun k _ => (coordinatePartial_smooth hU (hA j k) i).mul
        (coordinatePartial_smooth hU (hu t) k)))
      (fun t => coordinatePartial_smooth hU (hB j t) i)
      (localSqDerivs_sum hU n Finset.univ
        (fun k _ t => (coordinatePartial_smooth hU (hA j k) i).mul
          (coordinatePartial_smooth hU (hu t) k))
        (fun k _ => localSqDerivs_mul hU n (coordinatePartial_smooth hU (hA j k) i)
          (fun t => coordinatePartial_smooth hU (hu t) k) (hUder.2 k))) ((h'' j).2 i)


private theorem sq_eLpNorm_two {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {u : X → F} (hu : MemLp u 2 μ) :
    (eLpNorm u 2 μ).toReal ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [hu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  rw [← Real.sqrt_eq_rpow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hnonneg : 0 ≤ ∫ x, ‖u x‖ ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg ‖u x‖
  exact Real.sq_sqrt hnonneg

private theorem chart_localSqZero [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric (d := d) M) (μ : Measure M) (hμ : IsRiemannianVolume g μ) (a : M)
    (u : ℕ → Smooth d M)
    (hu : Tendsto (fun t => (eLpNorm (u t : M → ℝ) 2 μ).toReal) atTop (𝓝 0)) :
    LocalSqZero (chartAt (Coordinates d) a).target
      (fun t => u t ∘ (chartAt (Coordinates d) a).symm) := by
  let e := chartAt (Coordinates d) a
  let := finite_volume g μ hμ
  intro K hK hKt
  by_cases hne : K.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne ((density_smooth g a).continuousOn.mono hKt)
  let c := volumeDensity g a y
  have hc : 0 < c := density_pos g a (hKt hy)
  have hlim : Tendsto (fun t => c⁻¹ * (eLpNorm (u t : M → ℝ) 2 μ).toReal ^ 2) atTop (𝓝 0) := by
    simpa using (hu.pow 2).const_mul c⁻¹
  refine squeeze_zero (fun t => integral_nonneg fun _ => sq_nonneg _) (fun t => ?_) hlim
  let F (x : M) := u t x ^ 2
  let V (z : Coordinates d) := F (e.symm z)
  let ρ (z : Coordinates d) := ENNReal.ofReal (volumeDensity g a z)
  let W (z : Coordinates d) := volumeDensity g a z * V z
  have hFc : Continuous F := (u t).contMDiff.continuous.pow 2
  have hFi : Integrable F μ := hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs := e.open_source.measurableSet
  have ht := e.open_target.measurableSet
  have he : AEMeasurable e (μ.restrict e.source) :=
    aemeasurable_restrict_of_measurable_subtype hs
      ((continuousOn_iff_continuous_domRestrict.mp e.continuousOn).measurable)
  have hVc : ContinuousOn V e.target := hFc.comp_continuousOn e.symm.continuousOn
  have hV : IntegrableOn V e.target (volume.withDensity ρ) := by
    have hVm : AEStronglyMeasurable V ((volume.withDensity ρ).restrict e.target) :=
      (aemeasurable_restrict_of_measurable_subtype ht
        ((continuousOn_iff_continuous_domRestrict.mp hVc).measurable)).aestronglyMeasurable
    rw [IntegrableOn, ← hμ a, integrable_map_measure (hμ a ▸ hVm) he]
    exact hFi.integrableOn.congr (ae_restrict_of_forall_mem hs (fun x hx => by
      change F x = F (e.symm (e x))
      rw [e.left_inv hx]))
  have hρ : AEMeasurable ρ (volume.restrict e.target) :=
    aemeasurable_restrict_of_measurable_subtype ht
      ((continuousOn_iff_continuous_domRestrict.mp
        (ENNReal.continuous_ofReal.comp_continuousOn (density_smooth g a).continuousOn)).measurable)
  have hW : IntegrableOn W e.target := by
    rw [IntegrableOn, restrict_withDensity ht,
      integrable_withDensity_iff_integrable_smul₀' hρ
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hV
    exact hV.congr (ae_restrict_of_forall_mem ht fun z hz => by
      change (ρ z).toReal • V z = W z
      rw [show (ρ z).toReal = volumeDensity g a z from ENNReal.toReal_ofReal (density_pos g a hz).le]
      rfl)
  have hVK := (hVc.mono hKt).integrableOn_compact (μ := volume) hK
  have hineq : c * (∫ z in K, V z) ≤ (eLpNorm (u t : M → ℝ) 2 μ).toReal ^ 2 := by
    rw [← integral_const_mul]
    calc
      _ ≤ ∫ z in K, W z := setIntegral_mono_on (hVK.const_mul c) (hW.mono_set hKt)
        hK.isClosed.measurableSet (fun z hz => mul_le_mul_of_nonneg_right (hmin hz) (sq_nonneg _))
      _ ≤ ∫ z in e.target, W z := setIntegral_mono_set hW
        (ae_restrict_of_forall_mem ht (fun z hz => mul_nonneg (density_pos g a hz).le (sq_nonneg _)))
        (Eventually.of_forall hKt)
      _ = ∫ x in e.source, F x ∂μ := (chart_integral g μ hμ a F hFc.continuousOn).symm
      _ ≤ ∫ x, F x ∂μ := setIntegral_le_integral hFi (Eventually.of_forall fun _ => sq_nonneg _)
      _ = _ := by
        have hm := (u t).contMDiff.continuous.memLp_of_hasCompactSupport (μ := μ) (p := 2)
          (HasCompactSupport.of_compactSpace (u t : M → ℝ))
        rw [sq_eLpNorm_two hm]
        simp only [F, Real.norm_eq_abs, sq_abs]
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact hineq

private noncomputable def chartCoefficient (g : SmoothMetric (d := d) M) (a : M)
    (i j : Fin d) (x : Coordinates d) : ℝ :=
  volumeDensity g a x * ((metricMatrix g a x)⁻¹) i j

private theorem chartCoefficient_smooth (g : SmoothMetric (d := d) M) (a : M) (i j : Fin d) :
    ContDiffOn ℝ ∞ (chartCoefficient g a i j) (chartAt (Coordinates d) a).target :=
  (density_smooth g a).mul (metric_inv_entry_smooth g a i j)

private theorem chartCoefficient_coercive (g : SmoothMetric (d := d) M) (a : M) :
    LocallyCoercive (chartAt (Coordinates d) a).target (chartCoefficient g a) := by
  intro K hK hKt
  obtain ⟨c, hc, h⟩ := chart_ellipticity g a K hK hKt
  refine ⟨c, hc, fun x hx p => ?_⟩
  have hh := h x hx (WithLp.toLp 2 p)
  rw [EuclideanSpace.real_norm_sq_eq] at hh
  convert hh using 1
  simp only [chartCoefficient, chartEnergy, dotProduct, Matrix.mulVec]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

private theorem chart_divergenceEquation [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric (d := d) M) (μ : Measure M) (hμ : IsRiemannianVolume g μ)
    (a : M) (u : Smooth d M) :
    DivergenceEquation (chartAt (Coordinates d) a).target (chartCoefficient g a)
      (u ∘ (chartAt (Coordinates d) a).symm)
      (fun x => volumeDensity g a x * laplaceBeltrami g u ((chartAt (Coordinates d) a).symm x))
      (fun _ _ => 0) := by
  let e := chartAt (Coordinates d) a
  intro y hy
  have hL := chart_overlap g μ hμ a (e.symm y) u
    (show e.symm y ∈ e.source ∩ (chartAt (Coordinates d) (e.symm y)).source from
      ⟨e.map_target hy, mem_chart_source _ _⟩)
  change chartLaplacian g a u (e (e.symm y)) = laplaceBeltrami g u (e.symm y) at hL
  rw [e.right_inv hy, chartLaplacian, div_eq_iff (density_pos g a hy).ne'] at hL
  have hflux (i : Fin d) :
      (fun x => (∑ j, chartCoefficient g a i j x * coordinatePartial j (u ∘ e.symm) x) + 0) =
        chartFlux g a u i := by
    funext x
    simp only [chartFlux, chartCoefficient, add_zero, mul_assoc, Finset.mul_sum, e]
  change -(∑ i, coordinatePartial i (fun x =>
    (∑ j, chartCoefficient g a i j x * coordinatePartial j (u ∘ e.symm) x) + 0) y) = _
  simp_rw [hflux]
  rw [hL, mul_comm]

private theorem chart_graph_regularity [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric (d := d) M) (μ : Measure M) (hμ : IsRiemannianVolume g μ)
    (a : M) (u : ℕ → Smooth d M)
    (hu : ∀ j : ℕ, Tendsto (fun t => (eLpNorm ((laplaceBeltrami g)^[j] (u t)) 2 μ).toReal) atTop (𝓝 0))
    (n : ℕ) : LocalSqDerivs (chartAt (Coordinates d) a).target n
      (fun t => u t ∘ (chartAt (Coordinates d) a).symm) := by
  let e := chartAt (Coordinates d) a
  let w (j t : ℕ) := (laplace g μ hμ ^ j) (u t)
  have h0 (j : ℕ) : LocalSqZero e.target (fun t => w j t ∘ e.symm) := by
    apply chart_localSqZero g μ hμ
    simpa only [w, laplace_pow_coe] using hu j
  have hn : ∀ n j : ℕ, LocalSqDerivs e.target n (fun t => w j t ∘ e.symm) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      intro j
      have hs (t : ℕ) : ContDiffOn ℝ ∞ (w (j + 1) t ∘ e.symm) e.target := smooth_chart _ _
      have he (t : ℕ) : (w (j + 1) t : M → ℝ) = laplaceBeltrami g (w j t) := by
        dsimp only [w]
        rw [pow_succ', Module.End.mul_apply]
        rfl
      have hd := localSqDerivs_mul e.open_target n (density_smooth g a) hs (ih (j + 1))
      apply localSq_regularity e.open_target n (chartCoefficient_smooth g a)
        (chartCoefficient_coercive g a) (fun t => smooth_chart (w j t) a)
        (fun t => (density_smooth g a).mul (hs t)) (fun _ _ => contDiffOn_const)
        (B := fun _ _ _ => 0) ?_ (h0 j) hd (fun _ => localSqDerivs_zero n)
      intro t
      simpa only [he t, Function.comp_apply] using chart_divergenceEquation g μ hμ a (w j t)
  simpa only [w, pow_zero, Module.End.one_apply] using hn n 0

open MeasureTheory Filter Finset FourierTransform
open scoped ContDiff Topology BigOperators ENNReal FourierTransform SchwartzMap

private theorem schwartz_sobolev_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : 𝓢(E, ℂ)) (x : E),
      ‖iteratedFDeriv ℝ k f x‖ ≤ C * (eLpNorm
        (fun y : E => (1 + ‖y‖ ^ 2) ^ m • (𝓕⁻ f) y) 2 volume).toReal := by
  let μ : Measure E := volume
  have hμ : μ.HasTemperateGrowth := inferInstance
  obtain ⟨l, hl⟩ := hμ.exists_eLpNorm_lt_top 2
  let w (y : E) : ℝ := (1 + ‖y‖) ^ (-l : ℝ)
  have hwc : Continuous w := ((continuous_const (y := (1 : ℝ))).add
    (continuous_norm : Continuous fun y : E => ‖y‖)).rpow_const
      (fun y => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg y))))
  have hw : MemLp w 2 μ := ⟨hwc.aestronglyMeasurable, hl⟩
  have hwpos (y : E) : 0 < w y := Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg y)) _
  have hwNorm (y : E) : ‖w y‖ = w y := Real.norm_of_nonneg (hwpos y).le
  let m := l + k
  let W (y : E) : ℝ := (1 + ‖y‖ ^ 2) ^ m
  have hW : W.HasTemperateGrowth := by
    simpa only [Real.rpow_natCast] using
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (m : ℝ))
  refine ⟨m, (2 * Real.pi) ^ k * (k + 1 : ℝ) * (2 ^ m * (eLpNorm w 2 μ).toReal),
    by positivity, ?_⟩
  intro f x
  let v : 𝓢(E, ℂ) := 𝓕⁻ f
  let G := SchwartzMap.smulLeftCLM ℂ W v
  have hG (y : E) : G y = W y • v y := SchwartzMap.smulLeftCLM_apply_apply hW v y
  have hGp : MemLp G 2 μ := G.memLp 2 μ
  have hH : MemLp (w • (G : E → ℂ)) 1 μ := hGp.smul hw
  have hProd : ∫ y, w y * ‖G y‖ ∂μ ≤
      (eLpNorm w 2 μ).toReal * (eLpNorm G 2 μ).toReal := by
    have hle := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hGp.1 hw.1
    have hle' := ENNReal.toReal_mono (ENNReal.mul_ne_top hw.2.ne hGp.2.ne) hle
    rw [ENNReal.toReal_mul, eLpNorm_one_eq_lintegral_enorm,
      ← integral_norm_eq_lintegral_enorm hH.1] at hle'
    simpa only [Pi.smul_apply', norm_smul, hwNorm] using hle'
  have hMoment (j : ℕ) (hj : j ≤ k) :
      (∫ y, ‖y‖ ^ j * ‖v y‖ ∂μ) ≤
        2 ^ m * ((eLpNorm w 2 μ).toReal * (eLpNorm G 2 μ).toReal) := by
    refine le_trans (integral_mono (g := fun y => 2 ^ m * (w y * ‖G y‖)) (v.integrable_pow_mul μ j) ?_ ?_) ?_
    · have hh := (memLp_one_iff_integrable.mp hH).norm.const_mul (2 ^ m : ℝ)
      simpa only [Pi.smul_apply', norm_smul, hwNorm] using hh
    · intro y
      change ‖y‖ ^ j * ‖v y‖ ≤ 2 ^ m * (w y * ‖G y‖)
      rw [hG, norm_smul, Real.norm_of_nonneg (by dsimp [W]; positivity : 0 ≤ W y)]
      rw [← mul_assoc (w y), ← mul_assoc (2 ^ m : ℝ)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [show w y = ((1 + ‖y‖) ^ l)⁻¹ by
        simp only [w, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖y‖), Real.rpow_natCast]]
      have hweight : ‖y‖ ^ j * (1 + ‖y‖) ^ l ≤ 2 ^ m * W y := by
        calc
          ‖y‖ ^ j * (1 + ‖y‖) ^ l ≤ (1 + ‖y‖) ^ k * (1 + ‖y‖) ^ l := by
            gcongr
            exact (pow_le_pow_left₀ (norm_nonneg y) (by linarith) j).trans
              (pow_le_pow_right₀ (by linarith [norm_nonneg y]) hj)
          _ = (1 + ‖y‖) ^ m := by
            change (1 + ‖y‖) ^ k * (1 + ‖y‖) ^ l = (1 + ‖y‖) ^ (l + k)
            rw [pow_add, mul_comm]
          _ ≤ (2 * (1 + ‖y‖ ^ 2)) ^ m := by
            gcongr
            nlinarith [sq_nonneg (‖y‖ - 1)]
          _ = 2 ^ m * W y := mul_pow _ _ _
      calc
        ‖y‖ ^ j ≤ (2 ^ m * W y) / ((1 + ‖y‖) ^ l) :=
          (le_div_iff₀ (by positivity)).2 hweight
        _ = _ := by rw [div_eq_mul_inv]; ring
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hProd (by positivity)
  have hvf : 𝓕 (v : E → ℂ) = (f : E → ℂ) := by
    rw [← SchwartzMap.fourier_coe]
    exact congrArg (fun u : 𝓢(E, ℂ) => (u : E → ℂ)) (fourier_fourierInv_eq f)
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (v.smooth ⊤)
    (fun i j _ _ => v.integrable_pow_mul_iteratedFDeriv μ i j)
    (K := ⊤) (k := k) (n := 0) le_top le_top x
  simp only [hvf, pow_zero, one_mul, mul_one, zero_add, Finset.range_one,
    Finset.product_singleton, Finset.sum_map, Function.Embedding.coeFn_mk,
    norm_iteratedFDeriv_zero] at h
  refine h.trans ?_
  have hs := Finset.sum_le_sum (s := Finset.range (k + 1)) fun j hj =>
    hMoment j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have heq : (G : E → ℂ) = fun y : E => (1 + ‖y‖ ^ 2) ^ m • (𝓕⁻ f) y := funext hG
  rw [← heq]
  calc
    _ ≤ (2 * Real.pi) ^ k * (∑ _j ∈ Finset.range (k + 1),
        2 ^ m * ((eLpNorm w 2 μ).toReal * (eLpNorm G 2 μ).toReal)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring


private theorem fourier_even_weight_reflect {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (W : E → ℝ) (hW : W.HasTemperateGrowth) (hEven : ∀ y, W (-y) = W y)
    (f : 𝓢(E, ℂ)) :
    (fun y : E => W y • (𝓕⁻ f) y) =
      (SchwartzMap.smulLeftCLM ℂ W (𝓕 f) : E → ℂ) ∘ Neg.neg := by
  funext y
  rw [SchwartzMap.fourierInv_apply_eq]
  change W y • (𝓕 f) (-y) = SchwartzMap.smulLeftCLM ℂ W (𝓕 f) (-y)
  rw [SchwartzMap.smulLeftCLM_apply_apply hW, hEven]

private theorem schwartz_even_weight_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (W : E → ℝ) (hW : W.HasTemperateGrowth) (hEven : ∀ y, W (-y) = W y)
    (f : 𝓢(E, ℂ)) :
    (eLpNorm (fun y : E => W y • (𝓕⁻ f) y) 2 volume).toReal =
      ‖(SchwartzMap.fourierMultiplierCLM ℂ W f).toLp 2 (volume : Measure E)‖ := by
  let G : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ W (𝓕 f)
  have hneg : MeasurePreserving (Neg.neg : E → E) (volume : Measure E) volume :=
    Measure.measurePreserving_neg volume
  have hm : AEStronglyMeasurable (G : E → ℂ) (volume : Measure E) :=
    G.continuous.aestronglyMeasurable
  rw [fourier_even_weight_reflect W hW hEven f]
  change (eLpNorm ((G : E → ℂ) ∘ Neg.neg) 2 (volume : Measure E)).toReal = _
  rw [eLpNorm_comp_measurePreserving hm hneg]
  rw [← SchwartzMap.norm_toLp (f := G) (p := 2) (μ := (volume : Measure E))]
  let Q : 𝓢(E, ℂ) := SchwartzMap.fourierMultiplierCLM ℂ W f
  have hG : 𝓕 Q = G := by
    change 𝓕 (SchwartzMap.fourierMultiplierCLM ℂ W f) = G
    rw [SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq]
  change ‖G.toLp 2 (volume : Measure E)‖ = ‖Q.toLp 2 (volume : Measure E)‖
  rw [← hG]
  exact SchwartzMap.norm_fourier_toL2_eq Q

private theorem schwartz_sobolev_multiplier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : 𝓢(E, ℂ)) (x : E),
      ‖iteratedFDeriv ℝ k f x‖ ≤ C *
        ‖(SchwartzMap.fourierMultiplierCLM ℂ (fun y : E => (1 + ‖y‖ ^ 2) ^ m) f).toLp
          2 (volume : Measure E)‖ := by
  obtain ⟨m, C, hC, h⟩ := schwartz_sobolev_bound (E := E) k
  let W (y : E) : ℝ := (1 + ‖y‖ ^ 2) ^ m
  have hW : W.HasTemperateGrowth := by
    simpa only [Real.rpow_natCast] using
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (m : ℝ))
  have hEven (y : E) : W (-y) = W y := by simp only [W, norm_neg]
  refine ⟨m, C, hC, fun f x => ?_⟩
  have hf : ‖iteratedFDeriv ℝ k f x‖ ≤
      C * (eLpNorm (fun y : E => W y • (𝓕⁻ f) y) 2 (volume : Measure E)).toReal := h f x
  rw [schwartz_even_weight_norm W hW hEven f] at hf
  exact hf


open FourierTransform
open scoped FourierTransform SchwartzMap Laplacian LineDeriv ENNReal

private noncomputable def coordinateBessel {d : ℕ} (u : Coordinates d → ℝ) (x : Coordinates d) : ℝ :=
  u x + (-(2 * Real.pi) ^ 2)⁻¹ *
    ∑ i : Fin d, coordinatePartial i (coordinatePartial i u) x

private theorem coordinateBessel_smooth {d : ℕ} {U : Set (Coordinates d)} (hU : IsOpen U)
    {u : Coordinates d → ℝ} (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (coordinateBessel u) U :=
  hu.add (contDiffOn_const.mul (ContDiffOn.sum fun i _ =>
    coordinatePartial_smooth hU (coordinatePartial_smooth hU hu i) i))

private theorem coordinateBessel_tsupport {d : ℕ} (u : Coordinates d → ℝ) :
    tsupport (coordinateBessel u) ⊆ tsupport u := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport u)
  by_contra h
  apply hx
  have hd (i : Fin d) : coordinatePartial i (coordinatePartial i u) x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hh => h
      ((tsupport_fderiv_apply_subset ℝ _).trans (tsupport_fderiv_apply_subset ℝ _) hh))
  simp [coordinateBessel, hd, image_eq_zero_of_notMem_tsupport h]

private theorem coordinateBessel_localSq {d : ℕ} {U : Set (Coordinates d)} (hU : IsOpen U)
    (n : ℕ) {u : ℕ → Coordinates d → ℝ} (hu : ∀ t, ContDiffOn ℝ ∞ (u t) U)
    (hl : LocalSqDerivs U (n + 2) u) :
    LocalSqDerivs U n (fun t => coordinateBessel (u t)) := by
  have hS (j : Fin d) (t : ℕ) :
      ContDiffOn ℝ ∞ (coordinatePartial j (coordinatePartial j (u t))) U :=
    coordinatePartial_smooth hU (coordinatePartial_smooth hU (hu t) j) j
  exact localSqDerivs_add hU n hu
    (fun t => contDiffOn_const.mul (ContDiffOn.sum fun i _ => hS i t))
    (localSqDerivs_less (localSqDerivs_less hl))
    (localSqDerivs_mul hU n contDiffOn_const (fun t => ContDiffOn.sum fun i _ => hS i t)
      (localSqDerivs_sum hU n Finset.univ (fun i _ t => hS i t) (fun i _ => (hl.2 i).2 i)))

private theorem coordinateBessel_iterate_control {d : ℕ} {U L : Set (Coordinates d)}
    (hU : IsOpen U) (m : ℕ) {u : ℕ → Coordinates d → ℝ}
    (hu : ∀ t, ContDiff ℝ ∞ (u t)) (huL : ∀ t, tsupport (u t) ⊆ L)
    (h : LocalSqDerivs U (2 * m) u) :
    (∀ t, ContDiff ℝ ∞ ((coordinateBessel^[m]) (u t))) ∧
    (∀ t, tsupport ((coordinateBessel^[m]) (u t)) ⊆ L) ∧
    LocalSqZero U (fun t => coordinateBessel^[m] (u t)) := by
  induction m generalizing u with
  | zero => simpa only [Function.iterate_zero, id_eq, mul_zero] using And.intro hu (And.intro huL (localSqDerivs_base h))
  | succ m ih =>
    rw [Nat.mul_succ] at h
    simpa only [Function.iterate_succ_apply] using
      ih (fun t => contDiffOn_univ.mp (coordinateBessel_smooth isOpen_univ (hu t).contDiffOn))
        (fun t => (coordinateBessel_tsupport (u t)).trans (huL t))
        (coordinateBessel_localSq hU (2 * m) (fun t => (hu t).contDiffOn) h)

private theorem fourierMultiplier_besselStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : 𝓢(E, ℂ)) :
    SchwartzMap.fourierMultiplierCLM ℂ (fun x : E => 1 + ‖x‖ ^ 2) f =
      f + (-(2 * Real.pi) ^ 2)⁻¹ • Δ f := by
  let r (x : E) : ℝ := ‖x‖ ^ 2
  have hr : r.HasTemperateGrowth := by dsimp [r]; fun_prop
  have h1 : (fun _ : E => (1 : ℝ)).HasTemperateGrowth := by fun_prop
  have hs : (-(2 * Real.pi) ^ 2 : ℝ) ≠ 0 := by
    exact neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  have hadd : SchwartzMap.fourierMultiplierCLM ℂ (fun x : E => 1 + ‖x‖ ^ 2) f =
      f + SchwartzMap.fourierMultiplierCLM ℂ r f := by
    change SchwartzMap.fourierMultiplierCLM ℂ ((fun _ : E => (1 : ℝ)) + r) f = _
    simp only [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.smulLeftCLM_add h1 hr,
      add_apply, FourierTransform.fourierInv_add,
      SchwartzMap.smulLeftCLM_const,
      ContinuousLinearMap.id_apply, one_smul, FourierTransform.fourierInv_fourier_eq]
  rw [hadd, SchwartzMap.laplacian_eq_fourierMultiplierCLM, smul_smul, inv_mul_cancel₀ hs, one_smul]

private theorem fourierMultiplier_besselPow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (m : ℕ) (f : 𝓢(E, ℂ)) :
    SchwartzMap.fourierMultiplierCLM ℂ (fun x : E => (1 + ‖x‖ ^ 2) ^ m) f =
      (fun g : 𝓢(E, ℂ) => g + (-(2 * Real.pi) ^ 2)⁻¹ • Δ g)^[m] f := by
  have hW (j : ℕ) : (fun x : E => (1 + ‖x‖ ^ 2) ^ j).HasTemperateGrowth := by
    simpa only [Real.rpow_natCast] using Function.hasTemperateGrowth_one_add_norm_sq_rpow E (j : ℝ)
  have h1 : (fun x : E => 1 + ‖x‖ ^ 2).HasTemperateGrowth := by simpa only [pow_one] using hW 1
  induction m with
  | zero =>
    simp only [pow_zero, Function.iterate_zero, id_eq, SchwartzMap.fourierMultiplierCLM_const,
      ContinuousLinearMap.id_apply, one_smul]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change _ = (fun g : 𝓢(E, ℂ) => g + (-(2 * Real.pi) ^ 2)⁻¹ • Δ g)
      ((fun g : 𝓢(E, ℂ) => g + (-(2 * Real.pi) ^ 2)⁻¹ • Δ g)^[m] f)
    rw [← ih]
    let q := SchwartzMap.fourierMultiplierCLM ℂ (fun x : E => (1 + ‖x‖ ^ 2) ^ m) f
    change _ = q + (-(2 * Real.pi) ^ 2)⁻¹ • Δ q
    rw [← fourierMultiplier_besselStep q]
    change _ = SchwartzMap.fourierMultiplierCLM ℂ (fun x : E => 1 + ‖x‖ ^ 2)
      (SchwartzMap.fourierMultiplierCLM ℂ (fun x : E => (1 + ‖x‖ ^ 2) ^ m) f)
    rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply h1 (hW m)]
    exact congrArg (fun W : E → ℝ => SchwartzMap.fourierMultiplierCLM ℂ W f)
      (funext fun x => pow_succ' (1 + ‖x‖ ^ 2) m)

private theorem schwartz_lineDeriv_ofReal {d : ℕ} {u : Coordinates d → ℝ}
    (hu : ContDiff ℝ ∞ u) (f : 𝓢(Coordinates d, ℂ))
    (hf : (f : Coordinates d → ℂ) = Complex.ofReal ∘ u) (i : Fin d) :
    ((∂_{EuclideanSpace.basisFun (Fin d) ℝ i} f : 𝓢(Coordinates d, ℂ)) : Coordinates d → ℂ) =
      Complex.ofReal ∘ coordinatePartial i u := by
  funext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hf]
  change (fderiv ℝ (Complex.ofRealCLM ∘ u) x) _ = _
  rw [fderiv_comp x Complex.ofRealCLM.differentiableAt
    (hu.differentiable (by simp) x), Complex.ofRealCLM.fderiv, ContinuousLinearMap.comp_apply]
  rfl

private theorem schwartz_besselStep_coe {d : ℕ} {u : Coordinates d → ℝ}
    (hu : ContDiff ℝ ∞ u) (f : 𝓢(Coordinates d, ℂ))
    (hf : (f : Coordinates d → ℂ) = Complex.ofReal ∘ u) :
    ((f + (-(2 * Real.pi) ^ 2)⁻¹ • Δ f : 𝓢(Coordinates d, ℂ)) : Coordinates d → ℂ) =
      Complex.ofReal ∘ coordinateBessel u := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hD (i : Fin d) : ContDiff ℝ ∞ (coordinatePartial i u) :=
    contDiffOn_univ.mp (coordinatePartial_smooth isOpen_univ hu.contDiffOn i)
  have hDD (i : Fin d) := schwartz_lineDeriv_ofReal (hD i) (∂_{b i} f)
    (schwartz_lineDeriv_ofReal hu f hf i) i
  have hDD' (i : Fin d) (x : Coordinates d) :=
    congrFun (hDD i) x
  funext x
  rw [add_apply, smul_apply, SchwartzMap.laplacian_eq_sum b,
    _root_.sum_apply, hf]
  simp only [b, hDD', Function.comp_apply, coordinateBessel, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.real_smul]

private theorem schwartz_besselPow_coe {d : ℕ} {u : Coordinates d → ℝ}
    (hu : ContDiff ℝ ∞ u) (f : 𝓢(Coordinates d, ℂ))
    (hf : (f : Coordinates d → ℂ) = Complex.ofReal ∘ u) (m : ℕ) :
    ((SchwartzMap.fourierMultiplierCLM ℂ (fun x : Coordinates d => (1 + ‖x‖ ^ 2) ^ m) f :
      𝓢(Coordinates d, ℂ)) : Coordinates d → ℂ) = Complex.ofReal ∘ (coordinateBessel^[m]) u := by
  rw [fourierMultiplier_besselPow]
  induction m with
  | zero => exact hf
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    apply schwartz_besselStep_coe _ _ ih
    clear f hf ih
    induction m with
    | zero => exact hu
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact contDiffOn_univ.mp (coordinateBessel_smooth isOpen_univ ih.contDiffOn)

private theorem localSq_uniform_derivative {d : ℕ} {U K : Set (Coordinates d)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (u : ℕ → Coordinates d → ℝ) (hu : ∀ t, ContDiffOn ℝ ∞ (u t) U)
    (h : ∀ n : ℕ, LocalSqDerivs U n u) (k : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (u t) x‖ < ε := by
  obtain ⟨L, hL, hLU, χ, hχ, hχL, _, V, hV, hKV, hχone⟩ := compact_cutoff hK hU hKU
  let v (t : ℕ) (x : Coordinates d) := χ x * u t x
  have hv (t : ℕ) : ContDiff ℝ ∞ (v t) :=
    contDiff_mul_of_tsupport hU hχ (hu t) (hχL.trans hLU)
  have hvL (t : ℕ) : tsupport (v t) ⊆ L := tsupport_mul_subset_left.trans hχL
  have hvc (t : ℕ) : HasCompactSupport (Complex.ofReal ∘ v t) := by
    refine hL.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hL.isClosed)
    intro x hx
    apply hvL t
    apply subset_tsupport
    intro hx'
    exact hx (by simp [Function.comp_apply, hx'])
  let f (t : ℕ) : 𝓢(Coordinates d, ℂ) :=
    (hvc t).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (hv t))
  have hf (t : ℕ) : (f t : Coordinates d → ℂ) = Complex.ofReal ∘ v t := rfl
  obtain ⟨m, C, _, hC⟩ := schwartz_sobolev_multiplier (E := Coordinates d) k
  let w (t : ℕ) := coordinateBessel^[m] (v t)
  let G (t : ℕ) := SchwartzMap.fourierMultiplierCLM ℂ (fun x : Coordinates d => (1 + ‖x‖ ^ 2) ^ m) (f t)
  have hG (t : ℕ) : (G t : Coordinates d → ℂ) = Complex.ofReal ∘ w t :=
    schwartz_besselPow_coe (hv t) (f t) (hf t) m
  obtain ⟨_, hwL, hw⟩ := coordinateBessel_iterate_control (U := U) (L := L) hU m hv hvL
    (localSqDerivs_mul hU (2 * m) hχ.contDiffOn hu (h (2 * m)))
  have hnorm (t : ℕ) : ‖(G t).toLp 2‖ ^ 2 = ∫ x in L, w t x ^ 2 := by
    rw [SchwartzMap.norm_toLp, sq_eLpNorm_two ((G t).memLp 2 volume)]
    have hp (x : Coordinates d) : ‖G t x‖ ^ 2 = w t x ^ 2 := by
      rw [hG t, Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hp]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (w t) from fun hh => hx (hwL t hh)), zero_pow (by decide)]
  have hlim : Tendsto (fun t => ‖(G t).toLp 2‖) atTop (𝓝 0) := by
    have hh : Tendsto (fun t => Real.sqrt (∫ x in L, w t x ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp (hw L hL hLU)
    simpa only [← hnorm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh
  have hlim' : Tendsto (fun t => C * ‖(G t).toLp 2‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul C
  intro ε hε
  filter_upwards [(tendsto_order.1 hlim').2 ε hε] with t ht x hx
  have heq : v t =ᶠ[𝓝 x] u t := Filter.mem_of_superset (hV.mem_nhds (hKV hx))
    (fun y hy => by simp [v, hχone hy])
  have hD := (heq.iteratedFDeriv ℝ k).eq_of_nhds
  rw [← hD]
  have hnormF : ‖iteratedFDeriv ℝ k (Complex.ofReal ∘ v t) x‖ =
      ‖iteratedFDeriv ℝ k (v t) x‖ :=
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left ((hv t).contDiffAt (x := x))
      (i := k) (WithTop.coe_le_coe.mpr le_top)
  rw [← hnormF, ← hf t]
  exact (hC (f t) x).trans_lt ht

private theorem integral_gradientPairing [T2Space M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] (g : SmoothMetric (d := d) M) (μ : Measure M)
    (hμ : IsRiemannianVolume g μ) (u v : Smooth d M) :
    (∫ x, laplaceBeltrami g u x * v x ∂μ) = ∫ x, gradientPairing g u v x ∂μ := by
  classical
  let := finite_volume g μ hμ
  obtain ⟨p, hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source
    𝓘(ℝ, Coordinates d) M
  let s := p.locallyFinite.finite_nonempty_of_compact.toFinset
  let w (a : M) : Smooth d M := p a * v
  have hs (x : M) : ∑ a ∈ s, p a x = 1 := by
    rw [← finsum_eq_sum_of_support_subset (s := s)]
    · exact p.sum_eq_one (mem_univ x)
    · intro a ha
      exact (Set.Finite.mem_toFinset _).mpr ⟨x, ha⟩
  have hw (x : M) : (∑ a ∈ s, (w a : M → ℝ)) x = v x := by
    simp only [Finset.sum_apply, w, ContMDiffMap.coe_mul, Pi.mul_apply,
      ← Finset.sum_mul, hs, one_mul]
  have hv (a : M) : tsupport (w a : M → ℝ) ⊆ (chartAt (Coordinates d) a).source :=
    tsupport_mul_subset_left.trans (hp a)
  have hΔ := (laplace_smooth g μ hμ u).continuous
  have hlocalized (a : M) :
      (∫ x, laplaceBeltrami g u x * w a x ∂μ) = ∫ x, gradientPairing g u (w a) x ∂μ := by
    let e := chartAt (Coordinates d) a
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.source)
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport
        (show x ∉ tsupport (w a : M → ℝ) from fun hz => hx (hv a hz)), mul_zero])]
    calc
      _ = ∫ x in e.source, chartLaplacian g a u (e x) * w a x ∂μ := by
        apply setIntegral_congr_fun e.open_source.measurableSet
        intro x hx
        change laplaceBeltrami g u x * w a x = chartLaplacian g a u (e x) * w a x
        rw [show laplaceBeltrami g u x = chartLaplacian g a u (e x) from
          chart_overlap g μ hμ x a u ⟨mem_chart_source _ _, hx⟩]
      _ = ∫ x in e.source, gradientPairing g u (w a) x ∂μ := chart_weak_manifold g μ hμ a u (w a) (hv a)
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => gradientPairing_of_notMem_tsupport g u (w a) (fun hz => hx (hv a hz)))
  have hgrad (x : M) : ∑ a ∈ s, gradientPairing g u (w a) x = gradientPairing g u v x := by

    let D (v : M → ℝ) : TangentSpace 𝓘(ℝ, Coordinates d) x →L[ℝ] ℝ :=
      mfderiv 𝓘(ℝ, Coordinates d) 𝓘(ℝ, ℝ) v x
    let Has (F : M → ℝ) (L : TangentSpace 𝓘(ℝ, Coordinates d) x →L[ℝ] ℝ) : Prop :=
      HasMFDerivAt 𝓘(ℝ, Coordinates d) 𝓘(ℝ, ℝ) F x L
    have hsum (t : Finset M) : Has (∑ a ∈ t, (w a : M → ℝ)) (∑ a ∈ t, D (w a)) := by
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact hasMFDerivAt_const (I := 𝓘(ℝ, Coordinates d)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) x
      | insert a t ha ih =>
        have ha' : HasMFDerivAt 𝓘(ℝ, Coordinates d) 𝓘(ℝ, ℝ) (w a) x (D (w a)) :=
          ((w a).contMDiff.mdifferentiable (by simp) x).hasMFDerivAt
        simp only [Finset.sum_insert ha]
        exact ha'.add ih
    have h : HasMFDerivAt 𝓘(ℝ, Coordinates d) 𝓘(ℝ, ℝ)
        (∑ a ∈ s, (w a : M → ℝ)) x (∑ a ∈ s, D (w a)) := hsum s
    have hD : D (∑ a ∈ s, (w a : M → ℝ)) = ∑ a ∈ s, D (w a) := h.mfderiv
    rw [funext hw] at hD
    change (∑ a ∈ s, D (w a) (metricGradient g u x)) = D v (metricGradient g u x)
    rw [← _root_.sum_apply, ← hD]
  calc
    _ = ∫ x, ∑ a ∈ s, laplaceBeltrami g u x * w a x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← Finset.mul_sum]
      congr 1
      simpa only [Finset.sum_apply] using (hw x).symm
    _ = ∑ a ∈ s, ∫ x, laplaceBeltrami g u x * w a x ∂μ :=
      integral_finsetSum _ fun a _ => (hΔ.mul (w a).contMDiff.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    _ = ∑ a ∈ s, ∫ x, gradientPairing g u (w a) x ∂μ :=
      Finset.sum_congr rfl fun a _ => hlocalized a
    _ = ∫ x, ∑ a ∈ s, gradientPairing g u (w a) x ∂μ :=
      (integral_finsetSum _ fun a _ =>
        (gradientPairing_continuous g u (w a)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).symm
    _ = _ := integral_congr_ae (Eventually.of_forall hgrad)

private theorem green_identity [T2Space M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] (g : SmoothMetric (d := d) M) (μ : Measure M)
    (hμ : IsRiemannianVolume g μ) (u v : Smooth d M) :
    (∫ x, laplaceBeltrami g u x * v x ∂μ) = ∫ x, u x * laplaceBeltrami g v x ∂μ := by
  simp_rw [mul_comm (u _) (laplaceBeltrami g v _)]
  rw [integral_gradientPairing g μ hμ u v, integral_gradientPairing g μ hμ v u]
  exact integral_congr_ae (Eventually.of_forall (gradientPairing_comm g u v))

section Hilbert

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
variable (μ : Measure M) [IsFiniteMeasure μ]

private noncomputable def asLp : Smooth d M →ₗ[ℝ] Lp ℝ 2 μ :=
  (ContinuousMap.toLp 2 μ ℝ).toLinearMap.comp
    ({ toFun := fun u => (u : C(M, ℝ))
       map_add' := fun _u _v => ContinuousMap.ext fun _ => rfl
       map_smul' := fun _c _u => ContinuousMap.ext fun _ => rfl } : Smooth d M →ₗ[ℝ] C(M, ℝ))

omit [IsManifold 𝓘(ℝ, Coordinates d) ∞ M] in
private theorem asLp_ae (u : Smooth d M) : (asLp μ u : M → ℝ) =ᵐ[μ] u :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (u : C(M, ℝ))

omit [IsManifold 𝓘(ℝ, Coordinates d) ∞ M] in
private theorem asLp_norm (u : Smooth d M) : ‖asLp μ u‖ = (eLpNorm u 2 μ).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (asLp_ae μ u)]

omit [IsManifold 𝓘(ℝ, Coordinates d) ∞ M] in
private theorem asLp_inner (u v : Smooth d M) :
    inner ℝ (asLp μ v) (asLp μ u) = ∫ x, u x * v x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [asLp_ae μ u, asLp_ae μ v] with x hu hv
  rw [hu, hv, real_inner_comm, Real.inner_apply]

variable {ι : Type*} (index : ι ↪ ℕ) (basis : HilbertBasis ι ℝ (Lp ℝ 2 μ))
variable (φ : ι → Smooth d M) (hRep : ∀ i, (basis i : M → ℝ) =ᵐ[μ] φ i)

include hRep in
omit [IsManifold 𝓘(ℝ, Coordinates d) ∞ M] in
private theorem basis_eq_asLp (i : ι) : basis i = asLp μ (φ i) :=
  Lp.ext ((hRep i).trans (asLp_ae μ (φ i)).symm)

private noncomputable def projection (u : Smooth d M) (N : ℕ) : Smooth d M :=
  ∑ i ∈ (Finset.range N).preimage index index.injective.injOn,
    basis.repr (asLp μ u) i • φ i

include hRep

omit [IsManifold 𝓘(ℝ, Coordinates d) ∞ M] in
private theorem asLp_projection_tendsto (u : Smooth d M) :
    Tendsto (fun N => asLp μ (projection μ index basis φ u N)) atTop (𝓝 (asLp μ u)) := by
  have hcut := (tendsto_finset_preimage_atTop_atTop index.injective).comp tendsto_finset_range
  have h := (basis.hasSum_repr (asLp μ u)).comp hcut
  refine h.congr' (Eventually.of_forall fun N => ?_)
  change (∑ i ∈ (Finset.range N).preimage index index.injective.injOn,
    basis.repr (asLp μ u) i • basis i) = asLp μ (projection μ index basis φ u N)
  simp only [projection, map_sum, map_smul, basis_eq_asLp μ basis φ hRep]

private theorem repr_laplace [T2Space M] {g : SmoothMetric (d := d) M}
    (hμ : IsRiemannianVolume g μ) {ev : ι → ℝ}
    (hEigen : ∀ i, laplace g μ hμ (φ i) = ev i • φ i)
    (u : Smooth d M) (i : ι) :
    basis.repr (asLp μ (laplace g μ hμ u)) i = ev i * basis.repr (asLp μ u) i := by
  rw [basis.repr_apply_apply, basis.repr_apply_apply, basis_eq_asLp μ basis φ hRep,
    asLp_inner, asLp_inner]
  change (∫ x, laplaceBeltrami g u x * φ i x ∂μ) = ev i * ∫ x, u x * φ i x ∂μ
  rw [green_identity g μ hμ u (φ i), ← integral_const_mul]
  congr 1
  ext x
  have he := congrArg (fun w : Smooth d M => w x) (hEigen i)
  change laplaceBeltrami g (φ i) x = ev i * φ i x at he
  rw [he]
  ring

private theorem laplace_projection [T2Space M] {g : SmoothMetric (d := d) M}
    (hμ : IsRiemannianVolume g μ) {ev : ι → ℝ}
    (hEigen : ∀ i, laplace g μ hμ (φ i) = ev i • φ i)
    (u : Smooth d M) (N : ℕ) :
    laplace g μ hμ (projection μ index basis φ u N) = projection μ index basis φ (laplace g μ hμ u) N := by
  simp only [projection, map_sum, map_smul, hEigen,
    repr_laplace μ basis φ hRep hμ hEigen, smul_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

private theorem laplace_pow_projection [T2Space M] {g : SmoothMetric (d := d) M}
    (hμ : IsRiemannianVolume g μ) {ev : ι → ℝ}
    (hEigen : ∀ i, laplace g μ hμ (φ i) = ev i • φ i)
    (j : ℕ) (u : Smooth d M) (N : ℕ) :
    (laplace g μ hμ ^ j) (projection μ index basis φ u N) =
      projection μ index basis φ ((laplace g μ hμ ^ j) u) N := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [pow_succ', Module.End.mul_apply, ih,
      laplace_projection μ index basis φ hRep hμ hEigen]

private theorem graph_error_tendsto [T2Space M] {g : SmoothMetric (d := d) M}
    (hμ : IsRiemannianVolume g μ) {ev : ι → ℝ}
    (hEigen : ∀ i, laplace g μ hμ (φ i) = ev i • φ i)
    (j : ℕ) (u : Smooth d M) :
    Tendsto (fun N => (eLpNorm ((laplaceBeltrami g)^[j]
      (u - projection μ index basis φ u N : Smooth d M)) 2 μ).toReal) atTop (𝓝 0) := by
  simp_rw [← laplace_pow_coe g μ hμ j, ← asLp_norm μ, map_sub,
    laplace_pow_projection μ index basis φ hRep hμ hEigen]
  have h := (tendsto_const_nhds (x := asLp μ ((laplace g μ hμ ^ j) u))).sub
    (asLp_projection_tendsto μ index basis φ hRep ((laplace g μ hμ ^ j) u))
  simpa only [sub_self, norm_zero] using h.norm

end Hilbert

end OMA.Mo442228

open OMA.S_mo_442228 OMA.Mo442228
open Bundle Filter MeasureTheory
open scoped BigOperators ContDiff Manifold Topology InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_442228.main := by
  intro d M _ _ _ _ _ _ _ g μ hμ ι index basis φ hRep hSmooth eigenvalue hEigen f hf
  classical
  let := finite_volume g μ hμ
  let u : Smooth d M := ⟨f, hf⟩
  let v (i : ι) : Smooth d M := ⟨φ i, hSmooth i⟩
  have hv : ∀ i, (basis i : M → ℝ) =ᵐ[μ] v i := hRep
  have he : ∀ i, laplace g μ hμ (v i) = eigenvalue i • v i := by
    intro i
    ext x
    exact hEigen i x
  have hproj (N : ℕ) : (projection μ index basis v u N : M → ℝ) = partialSum μ index φ f N := by
    funext x
    change (∑ i ∈ (Finset.range N).preimage index index.injective.injOn,
      basis.repr (asLp μ u) i • v i) x = _
    change ContMDiffMap.evalRingHom x (∑ i ∈ (Finset.range N).preimage index index.injective.injOn,
      basis.repr (asLp μ u) i • v i) = _
    rw [map_sum]
    unfold partialSum
    refine Finset.sum_congr rfl fun i _ => ?_
    change basis.repr (asLp μ u) i * v i x = _
    rw [basis.repr_apply_apply,
      basis_eq_asLp μ basis v hv, asLp_inner]
    rfl
  intro a k K chart hK hKt
  rw [Metric.tendstoUniformlyOn_iff]
  let w (N : ℕ) : Smooth d M := u - projection μ index basis v u N
  have hgraph (j : ℕ) :
      Tendsto (fun N => (eLpNorm ((laplaceBeltrami g)^[j] (w N)) 2 μ).toReal) atTop (𝓝 0) :=
    graph_error_tendsto μ index basis v hv hμ he j u
  have hder (n : ℕ) :
      LocalSqDerivs chart.target n (fun N => w N ∘ chart.symm) :=
    chart_graph_regularity g μ hμ a w hgraph n
  have hunif := localSq_uniform_derivative chart.open_target hK hKt
    (fun N => w N ∘ chart.symm) (fun N => smooth_chart (w N) a) hder k
  intro ε hε
  filter_upwards [hunif ε hε] with N hN y hy
  let p := projection μ index basis v u N
  have hyt : y ∈ chart.target := hKt hy
  have hlocal (z : Smooth d M) : ContDiffAt ℝ k (z ∘ chart.symm) y :=
    ((smooth_chart z a).contDiffAt (chart.open_target.mem_nhds hyt)).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [dist_eq_norm, ← hproj N]
  change ‖iteratedFDeriv ℝ k (u ∘ chart.symm) y -
    iteratedFDeriv ℝ k (p ∘ chart.symm) y‖ < ε
  rw [← iteratedFDeriv_sub_apply (hlocal u) (hlocal p)]
  exact hN y hy
