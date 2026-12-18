import OMAStatements.S_mo_373418

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Interval

namespace OMA.S_mo_373418

private theorem openDomain : IsOpen Ω := by
  have h₁ : Continuous (fun p : ℂ × ℂ => ‖p.1‖) := by fun_prop
  have h₂ : Continuous (fun p : ℂ × ℂ => ‖p.2 + p.1‖) := by fun_prop
  exact (isOpen_lt h₁ continuous_const).inter (isOpen_lt h₂ continuous_const)

private theorem memDomain {z u : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ < 1) :
    (z, u - z) ∈ Ω := by
  change ‖z‖ < 1 ∧ ‖u - z + z‖ < 1
  simpa using And.intro hz hu

/-- Every jet in the family has a global polynomial lift. -/
private theorem polynomialLift (n : ℕ) : Extends n (fun p => p.2 ^ (n + 1)) := by
  constructor
  · fun_prop
  · intro w _
    exact ⟨rfl, hasDerivAt_const 0 (w ^ (n + 1))⟩

private theorem measurableRepresentative {n : ℕ} {F : ℂ × ℂ → ℂ} (hF : Extends n F) :
    ∃ G : ℂ × ℂ → ℂ, Measurable G ∧ Extends n G ∧
      euclideanWeightedCost G = euclideanWeightedCost F := by
  classical
  let G := Ω.indicator F
  have heq (p : ℂ × ℂ) (hp : p ∈ Ω) : G p = F p := Set.indicator_of_mem hp _
  refine ⟨G, ?_, ⟨hF.1.congr heq, ?_⟩, ?_⟩
  · exact hF.1.continuousOn.measurable_piecewise continuousOn_const openDomain.measurableSet
  · intro w hw
    have h₀ : (0, w) ∈ Ω := by simpa [Ω] using hw
    have hc : Continuous (fun z : ℂ => (z, w)) := by fun_prop
    have hnear : (fun z => G (z, w)) =ᶠ[𝓝 0] (fun z => F (z, w)) := by
      filter_upwards [(openDomain.preimage hc).mem_nhds h₀] with z hz
      exact heq (z, w) hz
    exact ⟨(heq (0, w) h₀).trans (hF.2 w hw).1, (hF.2 w hw).2.congr_of_eventuallyEq hnear⟩
  unfold euclideanWeightedCost
  refine setLIntegral_congr_fun openDomain.measurableSet fun p hp => ?_
  rw [heq p hp]

private theorem holomorphicSlice {n : ℕ} {F : ℂ × ℂ → ℂ} (hF : Extends n F)
    {u : ℂ} (hu : ‖u‖ < 1) {r : ℝ} (hr : r < 1) :
    DifferentiableOn ℂ (fun z => pullShear F z u) (Metric.closedBall 0 r) := by
  exact hF.1.comp
    (show DifferentiableOn ℂ (fun z : ℂ => (z, u - z)) (Metric.closedBall 0 r) by fun_prop)
    (fun z hz => memDomain ((mem_closedBall_zero_iff.mp hz).trans_lt hr) hu)

set_option maxHeartbeats 500000 in
private theorem derivativeAfterShear {n : ℕ} {F : ℂ × ℂ → ℂ} (hF : Extends n F)
    {u : ℂ} (hu : ‖u‖ < 1) :
    HasDerivAt (fun z => pullShear F z u) (-((n + 1 : ℕ) : ℂ) * u ^ n) 0 := by
  let D := fderiv ℂ F (0, u)
  have hd : HasFDerivAt F D (0, u) := by
    apply (hF.1.differentiableAt (openDomain.mem_nhds _)).hasFDerivAt
    simpa using (memDomain (z := (0 : ℂ)) (by simp) hu)
  have hzpath : HasDerivAt (fun z : ℂ => (z, u)) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const _ _)
  have hwpath : HasDerivAt (fun w : ℂ => ((0 : ℂ), w)) (0, 1) u :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id u)
  have hnormal := hd.comp_hasDerivAt_of_eq (0 : ℂ) hzpath rfl
  have htangent := hd.comp_hasDerivAt_of_eq u hwpath rfl
  have hz : D (1, 0) = 0 := hnormal.deriv.symm.trans (hF.2 u hu).2.deriv
  have hpower : HasDerivAt (fun w : ℂ => F (0, w)) (((n + 1 : ℕ) : ℂ) * u ^ n) u := by
    have hp : HasDerivAt (fun w : ℂ => w ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * u ^ n) u := by
      simpa using hasDerivAt_pow (n + 1) u
    apply hp.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (continuous_norm : Continuous (norm : ℂ → ℝ)) continuous_const).mem_nhds hu] with w hw
    exact (hF.2 w hw).1
  have hw : D (0, 1) = ((n + 1 : ℕ) : ℂ) * u ^ n := htangent.deriv.symm.trans hpower.deriv
  have hspath : HasDerivAt (fun z : ℂ => (z, u - z)) (1, -1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).prodMk
      ((hasDerivAt_const (0 : ℂ) u).sub (hasDerivAt_id (0 : ℂ)))
  have hlinear : D (1, -1) = -((n + 1 : ℕ) : ℂ) * u ^ n := by
    have hp : ((1 : ℂ), (-1 : ℂ)) = (1, 0) - (0, 1) := by simp
    rw [hp, map_sub, hz, hw, zero_sub, neg_mul]
  rw [← hlinear]
  exact hd.comp_hasDerivAt_of_eq (0 : ℂ) hspath (by simp)

private theorem circleDerivativeBound {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 r)) :
    (2 * Real.pi) * r * ‖deriv f 0‖ ≤ ∫ θ in 0..2 * Real.pi, ‖f (circleMap 0 r θ)‖ := by
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hR : 0 < R := hr
  have hseries := (hf.hasFPowerSeriesOnBall hR).hasFPowerSeriesAt
  have hcoef : ‖deriv f 0‖ ≤ ‖cauchyPowerSeries f 0 r 1‖ := by
    have hd := hseries.deriv
    change deriv f 0 = cauchyPowerSeries f 0 r 1 (fun _ => 1) at hd
    rw [hd]
    calc
      _ ≤ ‖cauchyPowerSeries f 0 r 1‖ * ∏ _ : Fin 1, ‖(1 : ℂ)‖ :=
        (cauchyPowerSeries f 0 r 1).le_opNorm (fun _ => 1)
      _ = _ := by simp
  have hnorm := hcoef.trans (norm_cauchyPowerSeries_le f 0 r 1)
  rw [pow_one, abs_of_pos hr] at hnorm
  have hnorm' := mul_le_mul_of_nonneg_left hnorm (mul_nonneg Real.two_pi_pos.le hr.le)
  calc
    (2 * Real.pi) * r * ‖deriv f 0‖ ≤
        (2 * Real.pi) * r * (((2 * Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi,
          ‖f (circleMap 0 r θ)‖) * r⁻¹) := hnorm'
    _ = _ := by field_simp [Real.pi_ne_zero, hr.ne']

private theorem tangentialRadiusBounds {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (lowerRadius n) (upperRadius n)) :
    0 ≤ t ∧ t < 1 ∧ 1 / 2 ≤ t ^ n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hden : 0 < 2 * ((n : ℝ) + 1) := by positivity
  have hlo : 1 / 2 ≤ t := by
    have hfrac : 1 / (2 * ((n : ℝ) + 1)) ≤ (1 : ℝ) / 2 :=
      (div_le_iff₀ hden).2 (by linarith)
    have := ht.1
    dsimp [lowerRadius] at this
    linarith
  have hhi : t < 1 := by
    have hpos : 0 < 1 / (4 * ((n : ℝ) + 1)) := by positivity
    have := ht.2
    dsimp [upperRadius] at this
    linarith
  have hdiff : 1 - t ≤ 1 / (2 * ((n : ℝ) + 1)) := by
    have := ht.1
    dsimp [lowerRadius] at this
    linarith
  have hproduct : (n : ℝ) * (1 - t) ≤ 1 / 2 := by
    calc
      _ ≤ (n : ℝ) * (1 / (2 * ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hdiff hn
      _ = (n : ℝ) / (2 * ((n : ℝ) + 1)) := by ring
      _ ≤ _ := (div_le_iff₀ hden).2 (by linarith)
  refine ⟨by linarith, hhi, ?_⟩
  exact (show 1 / 2 ≤ 1 + (n : ℝ) * (t - 1) by linarith).trans
    (one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ t) n)

private theorem sliceBound {n : ℕ} {F : ℂ × ℂ → ℂ} (hF : Extends n F)
    {t r : ℝ} (ht : t ∈ Ioc (lowerRadius n) (upperRadius n))
    (hr : r ∈ Ioc (1 / 4 : ℝ) (1 / 2)) (φ : ℝ) :
    ENNReal.ofReal (((n : ℝ) + 1) / 4) ≤ ∫⁻ θ,
      ENNReal.ofReal ‖pullShear F (circleMap 0 r θ) (circleMap 0 t φ)‖ ∂angularMeasure := by
  let u := circleMap 0 t φ
  let f := fun z => pullShear F z u
  obtain ⟨ht0, ht1, htn⟩ := tangentialRadiusBounds ht
  have hnorm : ‖u‖ = t := by simp [u, norm_circleMap_zero, abs_of_nonneg ht0]
  have hr0 : 0 < r := by linarith [hr.1]
  have hr1 : r < 1 := by linarith [hr.2]
  have hu : ‖u‖ < 1 := by simpa [hnorm] using ht1
  have hhol : DifferentiableOn ℂ f (Metric.closedBall 0 r) := holomorphicSlice hF hu hr1
  have hderiv : ‖deriv f 0‖ = ((n : ℝ) + 1) * t ^ n := by
    rw [(derivativeAfterShear hF hu).deriv, norm_mul, norm_neg, Complex.norm_natCast, norm_pow,
      hnorm, Nat.cast_add, Nat.cast_one]
  have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
  have hreal : ((n : ℝ) + 1) / 4 ≤ ∫ θ in 0..2 * Real.pi, ‖f (circleMap 0 r θ)‖ := by
    calc
      _ = (2 * 1) * (1 / 4) * (((n : ℝ) + 1) * (1 / 2)) := by ring
      _ ≤ (2 * Real.pi) * r * (((n : ℝ) + 1) * t ^ n) := by
        have := hr.1
        gcongr
      _ ≤ _ := hderiv ▸ circleDerivativeBound hr0 hhol
  have hc : Continuous (fun θ => ‖f (circleMap 0 r θ)‖) := by
    apply (hhol.continuousOn.comp_continuous (continuous_circleMap _ _) _).norm
    exact fun θ => Metric.sphere_subset_closedBall (circleMap_mem_sphere _ hr0.le θ)
  have hi : Integrable (fun θ => ‖f (circleMap 0 r θ)‖) angularMeasure :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).1
      (hc.intervalIntegrable (-Real.pi) Real.pi)
  have hp : Function.Periodic (fun θ => ‖f (circleMap 0 r θ)‖) (2 * Real.pi) :=
    fun θ => congrArg (fun z => ‖f z‖) (periodic_circleMap 0 r θ)
  have hshift := hp.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  rw [hshift] at hreal
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (by simpa [angularMeasure, intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] using hreal)

private theorem measurablePolar {F : ℂ × ℂ → ℂ} (hF : Measurable F) :
    Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal ‖pullShear F (circleMap 0 p.2.1 p.2.2) (circleMap 0 p.1.1 p.1.2)‖) := by
  unfold pullShear circleMap
  fun_prop

private theorem fixedLowerBound {n : ℕ} {F : ℂ × ℂ → ℂ} (hF : Extends n F) (hmF : Measurable F) :
    ENNReal.ofReal (1 / 32 : ℝ) ≤ cost n F := by
  let normalRadius : Measure ℝ := volume.restrict (Ioc (1 / 4 : ℝ) (1 / 2))
  let tangentRadius : Measure ℝ := volume.restrict (Ioc (lowerRadius n) (upperRadius n))
  let polar := fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
    ENNReal.ofReal ‖pullShear F (circleMap 0 p.2.1 p.2.2) (circleMap 0 p.1.1 p.1.2)‖
  have hm : Measurable polar := measurablePolar hmF
  letI : SFinite angularMeasure := by unfold angularMeasure; infer_instance
  letI : SFinite normalMeasure := by unfold normalMeasure; infer_instance
  have hR : normalRadius univ = ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [show normalRadius univ = ENNReal.ofReal ((1 / 2 : ℝ) - 1 / 4) by
      simp only [normalRadius, Measure.restrict_apply_univ, Real.volume_Ioc] ]
    congr 1
    norm_num
  have hang : angularMeasure univ = ENNReal.ofReal (2 * Real.pi) := by
    simp [angularMeasure, Real.volume_Ioc, sub_neg_eq_add, two_mul]
  have hπ : ENNReal.ofReal (2 : ℝ) ≤ angularMeasure univ := by
    rw [hang]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.one_le_pi_div_two])
  have hT : tangentRadius univ = ENNReal.ofReal (1 / (4 * ((n : ℝ) + 1))) := by
    simp [tangentRadius, Real.volume_Ioc, lowerRadius, upperRadius]
    congr 1
    have hn : 0 < (n : ℝ) + 1 := by positivity
    field_simp [hn.ne']
    <;> ring
  have hnormal (a : ℝ × ℝ) (ha : a.1 ∈ Ioc (lowerRadius n) (upperRadius n)) :
      ENNReal.ofReal (((n : ℝ) + 1) / 16) ≤ ∫⁻ b, polar (a, b) ∂normalMeasure := by
    have hs : Measurable (fun b : ℝ × ℝ => polar (a, b)) :=
      hm.comp measurable_prodMk_left
    rw [normalMeasure, lintegral_prod _ hs.aemeasurable]
    calc
      _ = ∫⁻ _ : ℝ, ENNReal.ofReal (((n : ℝ) + 1) / 4) ∂normalRadius := by
        rw [lintegral_const, hR, ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((n : ℝ) + 1) / 4)]
        congr 1
        ring
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
        exact sliceBound hF ha hr a.2
  change _ ≤ ∫⁻ p, polar p ∂(tangentRadius.prod angularMeasure).prod normalMeasure
  rw [lintegral_prod _ hm.aemeasurable]
  have houter : Measurable (fun a => ∫⁻ b, polar (a, b) ∂normalMeasure) :=
    Measurable.lintegral_prod_right hm
  rw [lintegral_prod _ houter.aemeasurable]
  calc
    _ = ∫⁻ _ : ℝ, ENNReal.ofReal (((n : ℝ) + 1) / 16) * ENNReal.ofReal (2 : ℝ)
        ∂tangentRadius := by
      rw [lintegral_const, hT, ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((n : ℝ) + 1) / 16),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((n : ℝ) + 1) / 16 * 2)]
      congr 1
      have hn : 0 < (n : ℝ) + 1 := by positivity
      field_simp [hn.ne']
      <;> ring
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
      calc
        _ ≤ ENNReal.ofReal (((n : ℝ) + 1) / 16) * angularMeasure univ :=
          by gcongr
        _ = ∫⁻ _ : ℝ, ENNReal.ofReal (((n : ℝ) + 1) / 16) ∂angularMeasure :=
          (lintegral_const _).symm
        _ ≤ _ := lintegral_mono fun φ => hnormal (t, φ) ht

private theorem normalRadiusBounds {r : ℝ}
    (hr : r ∈ Ioc (1 / 4 : ℝ) (1 / 2)) : 0 < r ∧ 0 < r * (1 - Real.log r) ∧
      (r * (1 - Real.log r)) ^ 2 ≤ 1 := by
  have hr0 : 0 < r := by linarith [hr.1]
  have hr1 : r ≤ 1 := by linarith [hr.2]
  have hl : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
  have hpos : 0 < r * (1 - Real.log r) := mul_pos hr0 (by linarith)
  refine ⟨hr0, hpos, ?_⟩
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)
  rw [Real.log_inv] at h
  have hh := mul_le_mul_of_nonneg_left h hr0.le
  rw [mul_sub, mul_inv_cancel₀ hr0.ne', mul_one] at hh
  have hle : r * (1 - Real.log r) ≤ 1 := by nlinarith
  exact le_trans (pow_le_pow_left₀ hpos.le hle 2) (by norm_num)

private theorem polarAnnulusBound {n : ℕ} {F : ℂ × ℂ → ℂ}
    (p : (ℝ × ℝ) × (ℝ × ℝ))
    (ht : p.1.1 ∈ Ioc (lowerRadius n) (upperRadius n))
    (hr : p.2.1 ∈ Ioc (1 / 4 : ℝ) (1 / 2)) :
    ENNReal.ofReal ‖pullShear F (circleMap 0 p.2.1 p.2.2) (circleMap 0 p.1.1 p.1.2)‖ ≤
      1 + 8 * weightedIntegrand F p := by
  obtain ⟨hr0, hd, hdle⟩ := normalRadiusBounds hr
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hden : 0 < 2 * ((n : ℝ) + 1) := by positivity
  have htlow : 1 / 2 ≤ p.1.1 := by
    have hfrac : 1 / (2 * ((n : ℝ) + 1)) ≤ (1 : ℝ) / 2 :=
      (div_le_iff₀ hden).2 (by linarith)
    have := ht.1
    dsimp [lowerRadius] at this
    linarith
  have htr : 1 / 8 ≤ p.1.1 * p.2.1 := by
    have hh := mul_le_mul htlow hr.1.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by linarith : 0 ≤ p.1.1)
    norm_num at hh
    exact hh
  let v := ‖pullShear F (circleMap 0 p.2.1 p.2.2) (circleMap 0 p.1.1 p.1.2)‖
  let d := (p.2.1 * (1 - Real.log p.2.1)) ^ 2
  have hquot : v ^ 2 ≤ v ^ 2 / d :=
    (le_div_iff₀ (by dsimp [d]; positivity)).2
      (mul_le_of_le_one_right (sq_nonneg v) hdle)
  have hscaled : v ^ 2 ≤ 8 * (p.1.1 * p.2.1 * (v ^ 2 / d)) := by
    calc
      _ ≤ v ^ 2 / d := hquot
      _ = 8 * (1 / 8 * (v ^ 2 / d)) := by ring
      _ ≤ _ := by gcongr
  have hreal : v ≤ 1 + 8 * (p.1.1 * p.2.1 * (v ^ 2 / d)) :=
    (show v ≤ 1 + v ^ 2 by nlinarith [sq_nonneg (v - 1 / 2)]).trans (add_le_add (le_refl 1) hscaled)
  have hnonneg : 0 ≤ p.1.1 * p.2.1 * (v ^ 2 / d) := by positivity
  unfold weightedIntegrand
  change ENNReal.ofReal v ≤ 1 + 8 * ENNReal.ofReal (p.1.1 * p.2.1 * (v ^ 2 / d))
  simpa only [ENNReal.ofReal_add zero_le_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hnonneg),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    using ENNReal.ofReal_le_ofReal hreal

private theorem prodMass {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] :
    (μ.prod ν) univ = μ univ * ν univ := by
  rw [← univ_prod_univ, Measure.prod_prod]

private theorem annulusMass (n : ℕ) :
    ((tangentialMeasure n).prod normalMeasure) univ =
      ENNReal.ofReal (Real.pi ^ 2 / (4 * ((n : ℝ) + 1))) := by
  have hT : upperRadius n - lowerRadius n = 1 / (4 * ((n : ℝ) + 1)) := by
    unfold upperRadius lowerRadius
    have hn : 0 < (n : ℝ) + 1 := by positivity
    field_simp [hn.ne']
    <;> ring
  have hR : ((1 / 2 : ℝ) - 1 / 4) = 1 / 4 := by norm_num
  letI : SFinite angularMeasure := by unfold angularMeasure; infer_instance
  letI : SFinite normalMeasure := by unfold normalMeasure; infer_instance
  simp only [prodMass, tangentialMeasure, normalMeasure, angularMeasure,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_neg_eq_add, ← two_mul, hT, hR]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (4 * ((n : ℝ) + 1))),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (4 * ((n : ℝ) + 1)) * (2 * Real.pi))]
  congr 1
  have hn : 0 < (n : ℝ) + 1 := by positivity
  field_simp [hn.ne']
  <;> ring

private theorem annulusSubset (n : ℕ) :
    (tangentialMeasure n).prod normalMeasure ≤ diskPolarMeasure.prod diskPolarMeasure := by
  letI : SFinite angularMeasure := by unfold angularMeasure; infer_instance
  letI : SFinite diskPolarMeasure := by unfold diskPolarMeasure; infer_instance
  apply Measure.prod_mono
  · unfold tangentialMeasure diskPolarMeasure
    apply Measure.prod_mono _ le_rfl
    apply Measure.restrict_mono _ le_rfl
    intro t ht
    obtain ⟨_, ht1, _⟩ := tangentialRadiusBounds ht
    have hn : 0 < 2 * ((n : ℝ) + 1) := by positivity
    have hfrac : 1 / (2 * ((n : ℝ) + 1)) ≤ (1 : ℝ) / 2 :=
      (div_le_iff₀ hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have := ht.1
    dsimp [lowerRadius] at this
    exact ⟨by linarith, ht1.le⟩
  · unfold normalMeasure diskPolarMeasure
    apply Measure.prod_mono _ le_rfl
    apply Measure.restrict_mono _ le_rfl
    intro r hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

private theorem massAndWeightBound {n : ℕ} {F : ℂ × ℂ → ℂ} (hmF : Measurable F) :
    cost n F ≤ ENNReal.ofReal (Real.pi ^ 2 / (4 * ((n : ℝ) + 1))) + 8 * weightedCost F := by
  let μ := (tangentialMeasure n).prod normalMeasure
  letI : SFinite angularMeasure := by unfold angularMeasure; infer_instance
  letI : SFinite normalMeasure := by unfold normalMeasure; infer_instance
  have hw : Measurable (weightedIntegrand F) := by
    unfold weightedIntegrand pullShear circleMap
    have hlog : Measurable Real.log := Real.measurable_log
    fun_prop
  have hae : ∀ᵐ p ∂μ, p.1.1 ∈ Ioc (lowerRadius n) (upperRadius n) ∧
      p.2.1 ∈ Ioc (1 / 4 : ℝ) (1 / 2) := by
    have ht : ∀ᵐ p ∂tangentialMeasure n, p.1 ∈ Ioc (lowerRadius n) (upperRadius n) := by
      rw [tangentialMeasure, Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)]
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
      exact Eventually.of_forall fun _ => ht
    have hr : ∀ᵐ p ∂normalMeasure, p.1 ∈ Ioc (1 / 4 : ℝ) (1 / 2) := by
      rw [normalMeasure, Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)]
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
      exact Eventually.of_forall fun _ => hr
    change ∀ᵐ p ∂(tangentialMeasure n).prod normalMeasure, _
    apply (Measure.ae_prod_iff_ae_ae
      (p := fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1 ∈ Ioc (lowerRadius n) (upperRadius n) ∧
        p.2.1 ∈ Ioc (1 / 4 : ℝ) (1 / 2)) ?_).2
    · filter_upwards [ht] with t ht
      filter_upwards [hr] with r hr
      exact ⟨ht, hr⟩
    · exact ((measurable_fst.comp measurable_fst) measurableSet_Ioc).inter
        ((measurable_fst.comp measurable_snd) measurableSet_Ioc)
  calc
    cost n F ≤ ∫⁻ p, (1 + 8 * weightedIntegrand F p) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hae] with p hp
      exact polarAnnulusBound p hp.1 hp.2
    _ = ENNReal.ofReal (Real.pi ^ 2 / (4 * ((n : ℝ) + 1))) +
        8 * ∫⁻ p, weightedIntegrand F p ∂μ := by
      rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
        lintegral_const_mul _ hw, annulusMass]
    _ ≤ _ := by
      have hh := lintegral_mono' (annulusSubset n) (le_refl (weightedIntegrand F))
      dsimp [weightedCost]
      gcongr

private theorem diskPolarChange (g : ℂ → ℝ≥0∞) :
    (∫⁻ p, ENNReal.ofReal p.1 * g (circleMap 0 p.1 p.2) ∂diskPolarMeasure) =
      ∫⁻ z in Metric.ball (0 : ℂ) 1, g z := by
  let d := Metric.ball (0 : ℂ) 1
  let radial := Iio (1 : ℝ) ×ˢ (univ : Set ℝ)
  let h := fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g (circleMap 0 p.1 p.2)
  have hradial : MeasurableSet radial := measurableSet_Iio.prod MeasurableSet.univ
  have hrestrict :
      (volume.restrict Complex.polarCoord.target).restrict radial = diskPolarMeasure := by
    rw [Measure.restrict_restrict hradial, Complex.polarCoord_target]
    have hs : radial ∩ (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) =
        Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
      ext p
      simp only [radial, mem_inter_iff, mem_prod, mem_Iio, mem_Ioi, mem_Ioo, mem_univ, and_true]
      tauto
    rw [hs, Measure.volume_eq_prod, ← Measure.prod_restrict,
      restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ioc] <;> rfl
  change (∫⁻ p, h p ∂diskPolarMeasure) = ∫⁻ z in d, g z
  rw [← hrestrict, ← lintegral_indicator hradial,
    ← lintegral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.lintegral_comp_polarCoord_symm]
  apply setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet
  intro p hp
  rw [Complex.polarCoord_target] at hp
  have hpos : 0 < p.1 := hp.1
  have hcircle : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
  have hm : Complex.polarCoord.symm p ∈ d ↔ p ∈ radial := by
    simp [d, radial, abs_of_pos hpos]
  change radial.indicator h p = ENNReal.ofReal p.1 • d.indicator g (Complex.polarCoord.symm p)
  by_cases hr : p ∈ radial
  · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (hm.mpr hr), hcircle] <;> rfl
  · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem (mt hm.mp hr)]
    simp

private theorem jetNormSq_eq (n : ℕ) :
    jetNormSq n = ENNReal.ofReal (Real.pi / ((n : ℝ) + 2)) := by
  let m : ℕ := (n + 1) * 2 + 1
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 *
      ENNReal.ofReal (‖circleMap 0 p.1 p.2 ^ (n + 1)‖ ^ 2)) := by
    unfold circleMap
    fun_prop
  letI : SFinite angularMeasure := by unfold angularMeasure; infer_instance
  have ha : angularMeasure univ = ENNReal.ofReal (2 * Real.pi) := by
    simp [angularMeasure, Real.volume_Ioc, sub_neg_eq_add, two_mul]
  unfold jetNormSq
  rw [← diskPolarChange, diskPolarMeasure, lintegral_prod _ hmeas.aemeasurable]
  change (∫⁻ r, ∫⁻ θ, ENNReal.ofReal r *
    ENNReal.ofReal (‖circleMap 0 r θ ^ (n + 1)‖ ^ 2) ∂angularMeasure ∂μ) = _
  have hpolar : (∫⁻ r, ∫⁻ θ, ENNReal.ofReal r *
      ENNReal.ofReal (‖circleMap 0 r θ ^ (n + 1)‖ ^ 2) ∂angularMeasure ∂μ) =
      ∫⁻ r, ENNReal.ofReal (r ^ m) * ENNReal.ofReal (2 * Real.pi) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
    have hr0 : 0 ≤ r := hr.1.le
    simp_rw [norm_pow, norm_circleMap_zero, abs_of_nonneg hr0, ← ENNReal.ofReal_mul hr0,
      ← pow_mul, ← pow_succ']
    rw [lintegral_const, ha]
  rw [hpolar, lintegral_mul_const _ (by fun_prop)]
  have hi : Integrable (fun r : ℝ => r ^ m) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      ((continuous_id.pow m).intervalIntegrable 0 1)
  have hnn : 0 ≤ᵐ[μ] fun r : ℝ => r ^ m := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
    exact pow_nonneg hr.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]
  change ENNReal.ofReal (∫ r in Ioc (0 : ℝ) 1, r ^ m) * ENNReal.ofReal (2 * Real.pi) = _
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero m), sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast [m]
  have hn : 0 < (n : ℝ) + 2 := by positivity
  field_simp
  <;> ring

private theorem diskProductPolarChange (g : ℂ × ℂ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p : (ℝ × ℝ) × (ℝ × ℝ), ENNReal.ofReal p.1.1 * ENNReal.ofReal p.2.1 *
        g (circleMap 0 p.1.1 p.1.2, circleMap 0 p.2.1 p.2.2)
      ∂(diskPolarMeasure.prod diskPolarMeasure)) =
      ∫⁻ q in Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1, g q := by
  let d := Metric.ball (0 : ℂ) 1
  let μ : Measure ℂ := volume.restrict d
  let c := fun p : ℝ × ℝ => circleMap 0 p.1 p.2
  have hc : Measurable c := by dsimp [c, circleMap]; fun_prop
  have hprod : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal p.1.1 * ENNReal.ofReal p.2.1 * g (c p.1, c p.2)) := by fun_prop
  letI : SFinite angularMeasure := by unfold angularMeasure; infer_instance
  letI : SFinite diskPolarMeasure := by unfold diskPolarMeasure; infer_instance
  change (∫⁻ p, ENNReal.ofReal p.1.1 * ENNReal.ofReal p.2.1 * g (c p.1, c p.2)
    ∂(diskPolarMeasure.prod diskPolarMeasure)) = ∫⁻ q in d ×ˢ d, g q
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hprod.aemeasurable,
    lintegral_prod _ hg.aemeasurable]
  have houter : (∫⁻ p, ENNReal.ofReal p.1 *
      (∫⁻ z, g (c p, z) ∂μ) ∂diskPolarMeasure) = ∫⁻ u, (∫⁻ z, g (u, z) ∂μ) ∂μ :=
    diskPolarChange (fun u => ∫⁻ z, g (u, z) ∂μ)
  rw [← houter]
  apply lintegral_congr
  intro p
  have hinner : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal q.1 * g (c p, c q)) := by fun_prop
  simp_rw [mul_assoc]
  rw [lintegral_const_mul _ hinner, diskPolarChange (fun z => g (c p, z))]

/-- The polar quadrature and the integral in the original Euclidean coordinates agree. -/
private theorem weightedCost_eq_euclidean {F : ℂ × ℂ → ℂ} (hF : Measurable F) :
    weightedCost F = euclideanWeightedCost F := by
  let d := Metric.ball (0 : ℂ) 1
  let shear := fun q : ℂ × ℂ => (q.2, q.1 - q.2)
  let k := fun q : ℂ × ℂ =>
    ENNReal.ofReal (‖F q‖ ^ 2 / (‖q.1‖ * (1 - Real.log ‖q.1‖)) ^ 2)
  have hk : Measurable k := by
    dsimp [k]
    have hlog := Real.measurable_log
    fun_prop
  have hs : MeasurePreserving shear volume volume := by
    change MeasurePreserving shear ((volume : Measure ℂ).prod volume) (volume.prod volume)
    simpa [shear, Function.comp_def, sub_eq_add_neg, add_comm] using
      (measurePreserving_prod_neg_add (volume : Measure ℂ) volume).comp Measure.measurePreserving_swap
  have hmem (q : ℂ × ℂ) : shear q ∈ Ω ↔ q ∈ d ×ˢ d := by
    simp [shear, Ω, d, and_comm]
  have hchange : (∫⁻ q in d ×ˢ d, k (shear q)) = ∫⁻ q in Ω, k q := by
    have hpre : shear ⁻¹' Ω = d ×ˢ d := Set.ext hmem
    rw [← hpre, hs.setLIntegral_comp_preimage openDomain.measurableSet hk]
  change weightedCost F = ∫⁻ q in Ω, k q
  rw [← hchange]
  change weightedCost F = ∫⁻ q in Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1, (k ∘ shear) q
  rw [← diskProductPolarChange (k ∘ shear) (hk.comp hs.measurable)]
  unfold weightedCost
  letI : SFinite angularMeasure := by unfold angularMeasure; infer_instance
  letI : SFinite diskPolarMeasure := by unfold diskPolarMeasure; infer_instance
  have hr : ∀ᵐ p ∂diskPolarMeasure, p.1 ∈ Ioc (0 : ℝ) 1 := by
    rw [diskPolarMeasure, Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
    exact Eventually.of_forall fun _ => hr
  apply lintegral_congr_ae
  have hae : ∀ᵐ p ∂(diskPolarMeasure.prod diskPolarMeasure), p.1.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2.1 ∈ Ioc (0 : ℝ) 1 := by
    apply (Measure.ae_prod_iff_ae_ae
      (p := fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2.1 ∈ Ioc (0 : ℝ) 1)
      (((measurable_fst.comp measurable_fst) measurableSet_Ioc).inter
        ((measurable_fst.comp measurable_snd) measurableSet_Ioc))).2
    filter_upwards [hr] with p hp
    filter_upwards [hr] with q hq
    exact ⟨hp, hq⟩
  filter_upwards [hae] with p hp
  simp only [weightedIntegrand, Function.comp_apply, shear, k, pullShear, norm_circleMap_zero,
    abs_of_pos hp.2.1, ENNReal.ofReal_mul hp.1.1.le,
    ENNReal.ofReal_mul hp.2.1.le, mul_assoc]

/-- In bidisc coordinates the prescribed first normal coefficient becomes
`-(n+1) * u^n`. Cauchy's inequality detects it on a fixed normal annulus and a
tangential annulus of width proportional to `1/(n+1)`. The resulting positive
lower bound for the annular norm rules out a weighted cost of order `1/(n+2)`. -/
theorem counterexample :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∃ F : ℂ × ℂ → ℂ, Extends n F ∧
      euclideanWeightedCost F ≤ ENNReal.ofReal C * jetNormSq n := by
  rintro ⟨C, hC, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (32 * (Real.pi ^ 2 / 4 + 8 * (C * Real.pi)))
  obtain ⟨F₀, hF₀, hF₀bound⟩ := h n
  obtain ⟨F, hmF, hF, hcost⟩ := measurableRepresentative hF₀
  let jetSq := Real.pi / ((n : ℝ) + 2)
  have hFbound : weightedCost F ≤ ENNReal.ofReal (C * jetSq) := by
    simpa [weightedCost_eq_euclidean hmF, hcost, jetSq, jetNormSq_eq, ENNReal.ofReal_mul hC]
      using hF₀bound
  have hπ := Real.pi_pos
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hn2 : 0 < (n : ℝ) + 2 := by positivity
  have hsmall : Real.pi ^ 2 / (4 * ((n : ℝ) + 1)) + 8 * (C * jetSq) < 1 / 32 := by
    unfold jetSq
    calc
      _ ≤ (Real.pi ^ 2 / 4 + 8 * (C * Real.pi)) / ((n : ℝ) + 1) := by
        rw [add_div]
        have heq : Real.pi ^ 2 / (4 * ((n : ℝ) + 1)) =
            Real.pi ^ 2 / 4 / ((n : ℝ) + 1) := by
          field_simp [hn1.ne']
        rw [heq]
        apply add_le_add (le_refl _)
        simp only [mul_div_assoc]
        gcongr <;> linarith
      _ < _ := (div_lt_iff₀ hn1).2 (by linarith)
  have hupper : ENNReal.ofReal (1 / 32 : ℝ) ≤
      ENNReal.ofReal (Real.pi ^ 2 / (4 * ((n : ℝ) + 1)) + 8 * (C * jetSq)) := by
    rw [ENNReal.ofReal_add (by positivity) (by unfold jetSq; positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_ofNat]
    calc
      _ ≤ cost n F := fixedLowerBound hF hmF
      _ ≤ _ := massAndWeightBound (n := n) hmF
      _ ≤ _ := by gcongr
  exact (not_lt_of_ge hupper) ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hsmall)

end OMA.S_mo_373418

theorem OMA.solution : type_of% @OMA.S_mo_373418.main := OMA.S_mo_373418.counterexample
