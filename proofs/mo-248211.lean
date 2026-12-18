-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_248211

open MeasureTheory Metric Set Filter Real
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace Topology ContDiff Pointwise

namespace Mo248211

open OMA.S_mo_248211

/-! ### Section 1: Polar coordinates, radial integrals, and 1D power integrals -/

lemma finrank_space (d : ℕ) : Module.finrank ℝ (Space d) = d := by
  simp [Space]

lemma nontrivial_space {d : ℕ} (hd : 1 ≤ d) : Nontrivial (Space d) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  infer_instance

noncomputable def sphereArea (d : ℕ) : ℝ :=
  (volume : Measure (Space d)).toSphere.real Set.univ

lemma sphereArea_pos {d : ℕ} (hd : 1 ≤ d) : 0 < sphereArea d := by
  have : Nontrivial (Space d) := nontrivial_space hd
  rw [sphereArea, Measure.toSphere_real_apply_univ, finrank_space]
  have hball : 0 < (volume : Measure (Space d)).real (ball (0 : Space d) 1) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨isOpen_ball.measure_pos _ ⟨0, mem_ball_self zero_lt_one⟩, measure_ball_lt_top⟩
  positivity

lemma toSphere_univ_eq {d : ℕ} :
    (volume : Measure (Space d)).toSphere Set.univ = ENNReal.ofReal (sphereArea d) := by
  rw [sphereArea, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma lintegral_polar {d : ℕ} (hd : 1 ≤ d) {F : Space d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x : Space d, F x ∂volume =
      ∫⁻ θ : sphere (0 : Space d) 1,
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * F (r • (θ : Space d))
          ∂volume ∂(volume : Measure (Space d)).toSphere := by
  have : Nontrivial (Space d) := nontrivial_space hd
  have h1 : ∫⁻ x : Space d, F x ∂volume =
      ∫⁻ x : ({(0 : Space d)}ᶜ : Set (Space d)), F x.1 ∂(volume.comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl F,
      restrict_compl_singleton]
  have hmp := (volume : Measure (Space d)).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_space] at hmp
  have h2 : ∫⁻ x : ({(0 : Space d)}ᶜ : Set (Space d)), F x.1 ∂(volume.comap Subtype.val) =
      ∫⁻ p : sphere (0 : Space d) 1 × Ioi (0 : ℝ), F (p.2.1 • (p.1 : Space d))
        ∂((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    rw [← hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)]
    congr 1; ext x
    simp [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
      smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr x.2)]
  rw [h1, h2, lintegral_prod]
  · congr 1; ext θ
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul]
    · simp only [Pi.mul_apply]
      exact lintegral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)) * F (r • (θ : Space d)))
    · exact (measurable_subtype_coe.pow_const _).ennreal_ofReal
    · dsimp only
      exact hF.comp (measurable_subtype_coe.smul measurable_const)
  · exact (hF.comp ((measurable_subtype_coe.comp measurable_snd).smul
      (measurable_subtype_coe.comp measurable_fst))).aemeasurable

lemma lintegral_radial {d : ℕ} (hd : 1 ≤ d) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : Space d, g ‖x‖ ∂volume =
      ENNReal.ofReal (sphereArea d) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * g r ∂volume := by
  rw [lintegral_polar hd (F := fun x => g ‖x‖) (hg.comp measurable_norm)]
  have hcongr : ∀ θ : sphere (0 : Space d) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * g ‖r • (θ : Space d)‖ ∂volume) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * g r ∂volume := by
    intro θ
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
  simp_rw [hcongr, lintegral_const, toSphere_univ_eq, mul_comm]

lemma lintegral_spherical_average {d : ℕ} (hd : 1 ≤ d)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    {G : Space d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x : Space d,
        w ‖x‖ * ((ENNReal.ofReal (sphereArea d))⁻¹ *
          ∫⁻ θ : sphere (0 : Space d) 1, G (‖x‖ • (θ : Space d))
            ∂(volume : Measure (Space d)).toSphere) ∂volume =
      ∫⁻ x : Space d, w ‖x‖ * G x ∂volume := by
  have hpos : 0 < sphereArea d := sphereArea_pos hd
  let avg : ℝ → ℝ≥0∞ := fun r =>
    (ENNReal.ofReal (sphereArea d))⁻¹ *
      ∫⁻ θ : sphere (0 : Space d) 1, G (r • (θ : Space d))
        ∂(volume : Measure (Space d)).toSphere
  have hmeas_avg : Measurable avg := by
    refine Measurable.const_mul ?_ _
    exact (hG.comp (measurable_fst.smul
      (measurable_subtype_coe.comp measurable_snd))).lintegral_prod_right'
  have hlhs := lintegral_radial hd (g := fun r => w r * avg r) (hw.mul hmeas_avg)
  have hrhs := lintegral_polar hd (F := fun x => w ‖x‖ * G x) ((hw.comp measurable_norm).mul hG)
  rw [hlhs, hrhs]
  have hswap :
      ∫⁻ θ : sphere (0 : Space d) 1,
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
            (w ‖r • (θ : Space d)‖ * G (r • (θ : Space d))) ∂volume
          ∂(volume : Measure (Space d)).toSphere =
      ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (d - 1)) * w r *
            ∫⁻ θ : sphere (0 : Space d) 1, G (r • (θ : Space d))
              ∂(volume : Measure (Space d)).toSphere ∂volume := by
    have hcongr : ∀ θ : sphere (0 : Space d) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
            (w ‖r • (θ : Space d)‖ * G (r • (θ : Space d))) ∂volume) =
          ∫⁻ r in Ioi (0 : ℝ), (ENNReal.ofReal (r ^ (d - 1)) * w r) * G (r • (θ : Space d))
            ∂volume := by
      intro θ
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one,
        mul_assoc]
    simp_rw [hcongr]
    rw [lintegral_lintegral_swap]
    · congr 1; ext r
      rw [lintegral_const_mul]
      exact hG.comp (Measurable.const_smul measurable_subtype_coe r)
    · exact (((measurable_snd.pow_const _).ennreal_ofReal.mul
        (hw.comp measurable_snd)).mul
        (hG.comp (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)))).aemeasurable
  rw [hswap]
  have hmul : ENNReal.ofReal (sphereArea d) * (ENNReal.ofReal (sphereArea d))⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top
  have hmeas_inner : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)) * (w r * avg r)) :=
    ((measurable_id.pow_const _).ennreal_ofReal).mul (hw.mul hmeas_avg)
  rw [← lintegral_const_mul (ENNReal.ofReal (sphereArea d)) hmeas_inner]
  congr 1; ext r
  simp only [avg]
  calc
    ENNReal.ofReal (sphereArea d) *
        (ENNReal.ofReal (r ^ (d - 1)) * (w r * ((ENNReal.ofReal (sphereArea d))⁻¹ *
          ∫⁻ θ : sphere (0 : Space d) 1, G (r • (θ : Space d))
            ∂(volume : Measure (Space d)).toSphere)))
      = (ENNReal.ofReal (sphereArea d) * (ENNReal.ofReal (sphereArea d))⁻¹) *
          (ENNReal.ofReal (r ^ (d - 1)) * w r *
            ∫⁻ θ : sphere (0 : Space d) 1, G (r • (θ : Space d))
              ∂(volume : Measure (Space d)).toSphere) := by ring
    _ = ENNReal.ofReal (r ^ (d - 1)) * w r *
          ∫⁻ θ : sphere (0 : Space d) 1, G (r • (θ : Space d))
            ∂(volume : Measure (Space d)).toSphere := by rw [hmul, one_mul]

lemma volume_sphere_eq_zero {d : ℕ} (hd : 1 ≤ d) (r : ℝ) :
    (volume : Measure (Space d)) {y : Space d | ‖y‖ = r} = 0 := by
  have hmeas : Measurable (Set.indicator {r} (fun _ : ℝ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (measurableSet_singleton r)
  have hset : ({y : Space d | ‖y‖ = r} : Set (Space d)) = (fun y : Space d => ‖y‖) ⁻¹' {r} := rfl
  have h1 : (volume : Measure (Space d)) {y : Space d | ‖y‖ = r} =
      ∫⁻ y : Space d, Set.indicator {r} (fun _ : ℝ => (1 : ℝ≥0∞)) ‖y‖ ∂volume := by
    rw [hset, ← lintegral_indicator_one ((measurableSet_singleton r).preimage measurable_norm)]
    rfl
  rw [h1, lintegral_radial hd hmeas]
  have hzero : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (d - 1)) *
      Set.indicator {r} (fun _ : ℝ => (1 : ℝ≥0∞)) t ∂volume) = 0 := by
    rw [lintegral_eq_zero_iff (by measurability)]
    have hnull : (volume.restrict (Ioi (0 : ℝ))) {r} = 0 := by
      have hle := Measure.restrict_apply_le (μ := (volume : Measure ℝ)) (Ioi 0) {r}
      rw [Real.volume_singleton] at hle
      exact nonpos_iff_eq_zero.mp hle
    have hae : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), t ≠ r := by
      rw [ae_iff]
      simp [hnull]
    filter_upwards [hae] with t ht
    simp [ht]
  rw [hzero, mul_zero]

lemma lintegral_Ioo_rpow {α a : ℝ} (hα : -1 < α) (ha : 0 < a) :
    ∫⁻ r in Ioo (0 : ℝ) a, ENNReal.ofReal (r ^ α) ∂volume =
      ENNReal.ofReal (a ^ (α + 1) / (α + 1)) := by
  have hint : IntegrableOn (fun r : ℝ => r ^ α) (Ioo 0 a) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff ha).mpr hα
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha.le,
      _root_.integral_rpow (Or.inl hα), Real.zero_rpow (by linarith), sub_zero]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact Real.rpow_nonneg hr.1.le _

lemma lintegral_Ioi_rpow {α a : ℝ} (hα : α < -1) (ha : 0 < a) :
    ∫⁻ r in Ioi a, ENNReal.ofReal (r ^ α) ∂volume =
      ENNReal.ofReal (a ^ (α + 1) / -(α + 1)) := by
  have hint : IntegrableOn (fun r : ℝ => r ^ α) (Ioi a) volume :=
    integrableOn_Ioi_rpow_of_lt hα ha
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [integral_Ioi_rpow_of_lt hα ha]
    have hne : α + 1 ≠ 0 := by linarith
    field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact Real.rpow_nonneg (ha.trans hr).le _

lemma lintegral_ball_rpow {d : ℕ} (hd : 1 ≤ d) {α R : ℝ}
    (hα : -(d : ℝ) < α) (hR : 0 < R) :
    ∫⁻ x in ball (0 : Space d) R, ENNReal.ofReal (‖x‖ ^ α) ∂volume =
      ENNReal.ofReal (sphereArea d * (R ^ (α + d) / (α + d))) := by
  have h1 : ∫⁻ x in ball (0 : Space d) R, ENNReal.ofReal (‖x‖ ^ α) ∂volume =
      ∫⁻ x : Space d, (Iio R).indicator (fun r : ℝ => ENNReal.ofReal (r ^ α)) ‖x‖ ∂volume := by
    rw [← lintegral_indicator measurableSet_ball]
    congr 1; ext x; by_cases hx : ‖x‖ < R <;> simp [hx]
  have hmeas : Measurable ((Iio R).indicator (fun r : ℝ => ENNReal.ofReal (r ^ α))) :=
    ((measurable_id.pow_const α).ennreal_ofReal).indicator measurableSet_Iio
  rw [h1, lintegral_radial hd (g := (Iio R).indicator (fun r : ℝ => ENNReal.ofReal (r ^ α))) hmeas]
  have h2 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
      (Iio R).indicator (fun r : ℝ => ENNReal.ofReal (r ^ α)) r ∂volume =
      ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (α + (d : ℝ) - 1)) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
    congr 1; ext r
    by_cases hr1 : 0 < r <;> by_cases hr2 : r < R
    · simp only [mem_Ioi, mem_Iio, mem_Ioo, hr1, hr2, and_self, indicator_of_mem,
        ← ENNReal.ofReal_mul (pow_nonneg hr1.le _)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_add hr1]
      congr 1
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub hd
      rw [hd1]; ring
    · simp [hr1, hr2]
    · simp [hr1, hr2]
    · simp [hr1, hr2]
  rw [h2, lintegral_Ioo_rpow (by linarith) hR,
    ← ENNReal.ofReal_mul (sphereArea_pos hd).le]
  congr 1
  ring_nf

lemma lintegral_compl_ball_rpow {d : ℕ} (hd : 1 ≤ d) {α R : ℝ}
    (hα : α < -(d : ℝ)) (hR : 0 < R) :
    ∫⁻ x in (closedBall (0 : Space d) R)ᶜ, ENNReal.ofReal (‖x‖ ^ α) ∂volume =
      ENNReal.ofReal (sphereArea d * (R ^ (α + d) / -(α + d))) := by
  have h1 : ∫⁻ x in (closedBall (0 : Space d) R)ᶜ, ENNReal.ofReal (‖x‖ ^ α) ∂volume =
      ∫⁻ x : Space d, (Ioi R).indicator (fun r : ℝ => ENNReal.ofReal (r ^ α)) ‖x‖ ∂volume := by
    rw [← lintegral_indicator measurableSet_closedBall.compl]
    congr 1; ext x; by_cases hx : R < ‖x‖ <;> simp [hx, not_le]
  have hmeas : Measurable ((Ioi R).indicator (fun r : ℝ => ENNReal.ofReal (r ^ α))) :=
    ((measurable_id.pow_const α).ennreal_ofReal).indicator measurableSet_Ioi
  rw [h1, lintegral_radial hd (g := (Ioi R).indicator (fun r : ℝ => ENNReal.ofReal (r ^ α))) hmeas]
  have h2 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
      (Ioi R).indicator (fun r : ℝ => ENNReal.ofReal (r ^ α)) r ∂volume =
      ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (α + (d : ℝ) - 1)) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    congr 1; ext r
    by_cases hr2 : R < r
    · have hr1 : 0 < r := hR.trans hr2
      simp only [mem_Ioi, hr1, hr2, indicator_of_mem,
        ← ENNReal.ofReal_mul (pow_nonneg hr1.le _)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_add hr1]
      congr 1
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub hd
      rw [hd1]; ring
    · simp [hr2]
  rw [h2, lintegral_Ioi_rpow (by linarith) hR,
    ← ENNReal.ofReal_mul (sphereArea_pos hd).le]
  congr 1
  ring_nf

/-! ### Section 2: Smooth radial cutoffs, L2 membership, and Riesz integrability -/

noncomputable def radialBump {d : ℕ} (rIn rOut : ℝ) (x : Space d) : ℝ :=
  Real.smoothTransition ((rOut - ‖x‖) / (rOut - rIn))

lemma radialBump_nonneg {d : ℕ} (rIn rOut : ℝ) (x : Space d) :
    0 ≤ radialBump rIn rOut x :=
  Real.smoothTransition.nonneg _

lemma radialBump_le_one {d : ℕ} (rIn rOut : ℝ) (x : Space d) :
    radialBump rIn rOut x ≤ 1 :=
  Real.smoothTransition.le_one _

lemma radialBump_eq_one {d : ℕ} {rIn rOut : ℝ} (hr : rIn < rOut) {x : Space d}
    (hx : ‖x‖ ≤ rIn) : radialBump rIn rOut x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [one_le_div (sub_pos.mpr hr)]
  linarith

lemma radialBump_eq_zero {d : ℕ} {rIn rOut : ℝ} (hr : rIn < rOut) {x : Space d}
    (hx : rOut ≤ ‖x‖) : radialBump rIn rOut x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hr).le

lemma contDiff_radialBump {d : ℕ} {rIn rOut : ℝ} (hrIn : 0 < rIn) (hr : rIn < rOut) :
    ContDiff ℝ ∞ (radialBump (d := d) rIn rOut) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hmem : ball (0 : Space d) rIn ∈ 𝓝 (0 : Space d) := ball_mem_nhds 0 hrIn
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with y hy
    rw [mem_ball_zero_iff] at hy
    exact radialBump_eq_one hr hy.le
  · refine Real.smoothTransition.contDiffAt.comp _ ?_
    exact ((contDiffAt_const (c := rOut)).sub (contDiffAt_id.norm ℝ hx)).div_const _

lemma hasCompactSupport_radialBump {d : ℕ} {rIn rOut : ℝ} (hr : rIn < rOut) :
    HasCompactSupport (radialBump (d := d) rIn rOut) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) rOut) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  push Not at hlt
  exact hx (radialBump_eq_zero hr hlt.le)

noncomputable def absNablaSymbol {d : ℕ} (u : SchwartzMap (Space d) ℂ) (ξ : Space d) : ℂ :=
  (2 * Real.pi * ‖ξ‖) • 𝓕 (u : Space d → ℂ) ξ

lemma absNabla_eq_fourierInv {d : ℕ} (u : SchwartzMap (Space d) ℂ) :
    absNabla u = 𝓕⁻ (absNablaSymbol u) := rfl

lemma continuous_absNablaSymbol {d : ℕ} (u : SchwartzMap (Space d) ℂ) :
    Continuous (absNablaSymbol u) := by
  unfold absNablaSymbol
  have hcont : Continuous (𝓕 (u : Space d → ℂ)) := (𝓕 u : SchwartzMap (Space d) ℂ).continuous
  fun_prop

lemma integrable_absNablaSymbol {d : ℕ} (u : SchwartzMap (Space d) ℂ) :
    Integrable (absNablaSymbol u) volume := by
  let uhat : SchwartzMap (Space d) ℂ := 𝓕 u
  have h1 : Integrable (fun ξ : Space d => ‖ξ‖ ^ 1 * ‖uhat ξ‖) volume :=
    uhat.integrable_pow_mul volume 1
  refine (h1.const_mul (2 * Real.pi)).mono' (continuous_absNablaSymbol u).aestronglyMeasurable ?_
  filter_upwards with ξ
  have hcoe : 𝓕 (u : Space d → ℂ) ξ = uhat ξ := rfl
  simp only [absNablaSymbol, hcoe, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * ‖ξ‖), pow_one]
  linarith [mul_assoc (2 * Real.pi) ‖ξ‖ ‖uhat ξ‖]

lemma integrable_sq_absNablaSymbol {d : ℕ} (u : SchwartzMap (Space d) ℂ) :
    Integrable (fun ξ : Space d => ‖absNablaSymbol u ξ‖ ^ 2) volume := by
  let uhat : SchwartzMap (Space d) ℂ := 𝓕 u
  obtain ⟨C, hC⟩ := uhat.decay' 0 0
  have h2 : Integrable (fun ξ : Space d => ‖ξ‖ ^ 2 * ‖uhat ξ‖) volume :=
    uhat.integrable_pow_mul volume 2
  refine (h2.const_mul ((2 * Real.pi) ^ 2 * max C 0)).mono'
    ((continuous_absNablaSymbol u).norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with ξ
  have hcoe : 𝓕 (u : Space d → ℂ) ξ = uhat ξ := rfl
  have hbound : ‖uhat ξ‖ ≤ max C 0 := by
    have h0 := hC ξ
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
    exact h0.trans (le_max_left _ _)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [absNablaSymbol, hcoe, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * ‖ξ‖)]
  calc
    (2 * Real.pi * ‖ξ‖ * ‖uhat ξ‖) ^ 2
      = (2 * Real.pi) ^ 2 * (‖ξ‖ ^ 2 * ‖uhat ξ‖) * ‖uhat ξ‖ := by ring
    _ ≤ (2 * Real.pi) ^ 2 * (‖ξ‖ ^ 2 * ‖uhat ξ‖) * max C 0 := by gcongr
    _ = (2 * Real.pi) ^ 2 * max C 0 * (‖ξ‖ ^ 2 * ‖uhat ξ‖) := by ring

lemma norm_absNabla_le {d : ℕ} (u : SchwartzMap (Space d) ℂ) (x : Space d) :
    ‖absNabla u x‖ ≤ ∫ ξ : Space d, ‖absNablaSymbol u ξ‖ ∂volume := by
  rw [absNabla_eq_fourierInv, Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1; ext ξ
  rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]

lemma continuous_absNabla {d : ℕ} (u : SchwartzMap (Space d) ℂ) :
    Continuous (absNabla u) := by
  rw [absNabla_eq_fourierInv]
  have h1 : (𝓕⁻ (absNablaSymbol u) : Space d → ℂ) = fun x => 𝓕 (absNablaSymbol u) (-x) := by
    ext x; exact Real.fourierInv_eq_fourier_neg _ x
  rw [h1]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    continuous_inner (integrable_absNablaSymbol u)).comp continuous_neg

lemma integrable_sq_absNabla {d : ℕ} (u : SchwartzMap (Space d) ℂ) :
    Integrable (fun x : Space d => ‖absNabla u x‖ ^ 2) volume := by
  let cut : ℕ → Space d → ℝ := fun n ξ =>
    radialBump (n + 1 : ℝ) (n + 2 : ℝ) ξ -
      radialBump (1 / (2 * (n + 1 : ℝ))) (1 / (n + 1 : ℝ)) ξ
  have hcut_range : ∀ n ξ, 0 ≤ cut n ξ ∧ cut n ξ ≤ 1 := by
    intro n ξ
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hlt1 : (n + 1 : ℝ) < n + 2 := by linarith
    have hlt2 : 1 / (2 * (n + 1 : ℝ)) < 1 / (n + 1 : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hn]; linarith
    have hle : radialBump (1 / (2 * (n + 1 : ℝ))) (1 / (n + 1 : ℝ)) ξ ≤
        radialBump (n + 1 : ℝ) (n + 2 : ℝ) ξ := by
      by_cases hξ : 1 / (n + 1 : ℝ) ≤ ‖ξ‖
      · rw [radialBump_eq_zero hlt2 hξ]; exact radialBump_nonneg _ _ _
      · push Not at hξ
        have hξ1 : ‖ξ‖ ≤ n + 1 := by
          have : 1 / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hn.le
          linarith
        rw [radialBump_eq_one hlt1 hξ1]; exact radialBump_le_one _ _ _
    constructor
    · exact sub_nonneg.mpr hle
    · linarith [radialBump_le_one (n + 1 : ℝ) (n + 2 : ℝ) ξ,
        radialBump_nonneg (1 / (2 * (n + 1 : ℝ))) (1 / (n + 1 : ℝ)) ξ]
  have hcut_zero_near : ∀ (n : ℕ) (ξ : Space d), ‖ξ‖ ≤ 1 / (2 * (n + 1 : ℝ)) → cut n ξ = 0 := by
    intro n ξ hξ
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hlt1 : (n + 1 : ℝ) < n + 2 := by linarith
    have hlt2 : 1 / (2 * (n + 1 : ℝ)) < 1 / (n + 1 : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hn]; linarith
    have hξ1 : ‖ξ‖ ≤ n + 1 := by
      have : 1 / (2 * (n + 1 : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    simp only [cut, radialBump_eq_one hlt1 hξ1, radialBump_eq_one hlt2 hξ, sub_self]
  let φ : ℕ → Space d → ℂ := fun n ξ => (cut n ξ) • absNablaSymbol u ξ
  have hφ_smooth : ∀ n, ContDiff ℝ ∞ (φ n) := by
    intro n
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hlt1 : (n + 1 : ℝ) < n + 2 := by linarith
    have hlt2 : 1 / (2 * (n + 1 : ℝ)) < 1 / (n + 1 : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hn]; linarith
    rw [contDiff_iff_contDiffAt]
    intro ξ
    rcases eq_or_ne ξ 0 with rfl | hξ
    · have hmem : ball (0 : Space d) (1 / (2 * (n + 1 : ℝ))) ∈ 𝓝 (0 : Space d) :=
        ball_mem_nhds 0 (by positivity)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hmem] with η hη
      rw [mem_ball_zero_iff] at hη
      simp [φ, hcut_zero_near n η hη.le]
    · have hcut_cd : ContDiffAt ℝ ∞ (cut n) ξ :=
        ((contDiff_radialBump hn hlt1).sub
          (contDiff_radialBump (by positivity) hlt2)).contDiffAt
      have hsym_cd : ContDiffAt ℝ ∞ (absNablaSymbol u) ξ := by
        unfold absNablaSymbol
        exact ((contDiffAt_const.mul (contDiffAt_id.norm ℝ hξ)).smul
          ((𝓕 u : SchwartzMap (Space d) ℂ).smooth ⊤).contDiffAt)
      exact hcut_cd.smul hsym_cd
  have hφ_supp : ∀ n, HasCompactSupport (φ n) := by
    intro n
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hlt1 : (n + 1 : ℝ) < n + 2 := by linarith
    have hlt2 : 1 / (2 * (n + 1 : ℝ)) < 1 / (n + 1 : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hn]; linarith
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Space d) (n + 2 : ℝ)) ?_
    intro ξ hξ
    rw [Function.mem_support] at hξ
    rw [mem_closedBall_zero_iff]
    by_contra hgt
    push Not at hgt
    have h1 : 1 / (n + 1 : ℝ) ≤ ‖ξ‖ := by
      have : 1 / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hn.le
      linarith
    have hc : cut n ξ = 0 := by
      simp only [cut, radialBump_eq_zero hlt1 hgt.le, radialBump_eq_zero hlt2 h1, sub_self]
    exact hξ (by simp [φ, hc])
  let Φ : ℕ → SchwartzMap (Space d) ℂ := fun n => (hφ_supp n).toSchwartzMap (hφ_smooth n)
  have hplanch : ∀ n, ∫⁻ x : Space d, ENNReal.ofReal (‖𝓕⁻ (Φ n : Space d → ℂ) x‖ ^ 2) ∂volume ≤
      ENNReal.ofReal (∫ ξ : Space d, ‖absNablaSymbol u ξ‖ ^ 2 ∂volume) := by
    intro n
    have hF_int : Integrable (fun x : Space d => ‖𝓕⁻ (Φ n : Space d → ℂ) x‖ ^ 2) volume := by
      have hmem := (𝓕⁻ (Φ n) : SchwartzMap (Space d) ℂ).memLp 2 volume
      have hsq : Integrable (fun x : Space d => ‖(𝓕⁻ (Φ n) : SchwartzMap (Space d) ℂ) x‖ ^ 2) volume := by
        simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
      refine hsq.congr ?_
      filter_upwards with x
      simp [SchwartzMap.fourierInv_coe]
    rw [← ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all _ fun _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have heq_neg : ∫ x : Space d, ‖𝓕⁻ (Φ n : Space d → ℂ) x‖ ^ 2 ∂volume =
        ∫ x : Space d, ‖𝓕 (Φ n : Space d → ℂ) x‖ ^ 2 ∂volume := by
      have h1 : (fun x : Space d => ‖𝓕⁻ (Φ n : Space d → ℂ) x‖ ^ 2) =
          fun x => ‖𝓕 (Φ n : Space d → ℂ) (0 - x)‖ ^ 2 := by
        ext x; rw [zero_sub, Real.fourierInv_eq_fourier_neg]
      rw [h1, integral_sub_left_eq_self (fun x => ‖𝓕 (Φ n : Space d → ℂ) x‖ ^ 2) volume 0]
    rw [heq_neg]
    have hsch : ∫ x : Space d, ‖𝓕 (Φ n : Space d → ℂ) x‖ ^ 2 ∂volume =
        ∫ ξ : Space d, ‖(Φ n : Space d → ℂ) ξ‖ ^ 2 ∂volume :=
      SchwartzMap.integral_norm_sq_fourier (Φ n)
    rw [hsch]
    have hφ_int : Integrable (fun ξ : Space d => ‖(Φ n : Space d → ℂ) ξ‖ ^ 2) volume := by
      simpa [Real.rpow_two] using ((Φ n).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
    refine integral_mono hφ_int (integrable_sq_absNablaSymbol u) fun ξ => ?_
    change ‖φ n ξ‖ ^ 2 ≤ ‖absNablaSymbol u ξ‖ ^ 2
    simp only [φ, norm_smul, Real.norm_of_nonneg (hcut_range n ξ).1]
    have hle1 : cut n ξ * ‖absNablaSymbol u ξ‖ ≤ ‖absNablaSymbol u ξ‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (hcut_range n ξ).2
    nlinarith [norm_nonneg (absNablaSymbol u ξ), mul_nonneg (hcut_range n ξ).1 (norm_nonneg (absNablaSymbol u ξ))]
  have htend : ∀ x : Space d,
      Tendsto (fun n => 𝓕⁻ (Φ n : Space d → ℂ) x) atTop (𝓝 (absNabla u x)) := by
    intro x
    rw [absNabla_eq_fourierInv]
    simp_rw [Real.fourierInv_eq]
    refine tendsto_integral_of_dominated_convergence (fun ξ => ‖absNablaSymbol u ξ‖) ?_
      (integrable_absNablaSymbol u).norm ?_ ?_
    · intro n
      exact ((Real.continuous_fourierChar.comp (continuous_inner.comp
        (continuous_id.prodMk continuous_const))).smul (Φ n).continuous).aestronglyMeasurable
    · intro n
      filter_upwards with ξ
      change ‖Real.fourierChar ⟪ξ, x⟫ • φ n ξ‖ ≤ ‖absNablaSymbol u ξ‖
      rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
      simp only [φ, norm_smul, Real.norm_of_nonneg (hcut_range n ξ).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hcut_range n ξ).2
    · by_cases hd0 : d = 0
      · subst hd0
        filter_upwards with ξ
        have hξ0 : ξ = 0 := Subsingleton.elim ξ 0
        subst hξ0
        simp [Φ, φ, absNablaSymbol]
      · have : Nontrivial (Space d) := nontrivial_space (by omega)
        have hne0 : ∀ᵐ ξ : Space d ∂volume, ξ ≠ 0 := by
          rw [ae_iff]
          simp
        filter_upwards [hne0] with ξ hξ
        have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N1, hN1⟩ := exists_nat_gt ‖ξ‖
        obtain ⟨N2, hN2⟩ := exists_nat_gt (1 / ‖ξ‖)
        filter_upwards [eventually_ge_atTop (max N1 N2)] with n hn
        have hn1 : (N1 : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
        have hn2 : (N2 : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
        have hlt1 : (n + 1 : ℝ) < n + 2 := by linarith
        have hlt2 : 1 / (2 * (n + 1 : ℝ)) < 1 / (n + 1 : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
        have hle_in : ‖ξ‖ ≤ n + 1 := by linarith
        have hge_out : 1 / (n + 1 : ℝ) ≤ ‖ξ‖ := by
          rw [div_le_iff₀ (by positivity)]
          have : 1 / ‖ξ‖ < (n : ℝ) + 1 := by linarith
          rw [div_lt_iff₀ hpos] at this
          linarith
        have hcut1 : cut n ξ = 1 := by
          simp only [cut, radialBump_eq_one hlt1 hle_in, radialBump_eq_zero hlt2 hge_out, sub_zero]
        change _ = Real.fourierChar ⟪ξ, x⟫ • φ n ξ
        simp [φ, hcut1]
  have hfatou : ∫⁻ x : Space d, ENNReal.ofReal (‖absNabla u x‖ ^ 2) ∂volume ≤
      ENNReal.ofReal (∫ ξ : Space d, ‖absNablaSymbol u ξ‖ ^ 2 ∂volume) := by
    have hlim : ∀ x : Space d, ENNReal.ofReal (‖absNabla u x‖ ^ 2) =
        liminf (fun n => ENNReal.ofReal (‖𝓕⁻ (Φ n : Space d → ℂ) x‖ ^ 2)) atTop := by
      intro x
      exact (((ENNReal.continuous_ofReal.comp
        ((continuous_norm.pow 2))).tendsto _).comp (htend x)).liminf_eq.symm
    calc
      ∫⁻ x : Space d, ENNReal.ofReal (‖absNabla u x‖ ^ 2) ∂volume
        = ∫⁻ x : Space d, liminf (fun n => ENNReal.ofReal (‖𝓕⁻ (Φ n : Space d → ℂ) x‖ ^ 2)) atTop
            ∂volume := by congr 1; ext x; exact hlim x
      _ ≤ liminf (fun n => ∫⁻ x : Space d, ENNReal.ofReal (‖𝓕⁻ (Φ n : Space d → ℂ) x‖ ^ 2) ∂volume)
            atTop := by
        refine lintegral_liminf_le fun n => ?_
        have hcont : Continuous (𝓕⁻ (Φ n : Space d → ℂ)) := by
          have : (𝓕⁻ (Φ n : Space d → ℂ)) = ⇑(𝓕⁻ (Φ n) : SchwartzMap (Space d) ℂ) :=
            (SchwartzMap.fourierInv_coe (Φ n)).symm
          rw [this]; exact (𝓕⁻ (Φ n) : SchwartzMap (Space d) ℂ).continuous
        exact (hcont.norm.pow 2).measurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal (∫ ξ : Space d, ‖absNablaSymbol u ξ‖ ^ 2 ∂volume) :=
        liminf_le_of_frequently_le' (Eventually.of_forall hplanch).frequently
  refine ⟨((continuous_absNabla u).norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
  exact hfatou.trans_lt ENNReal.ofReal_lt_top

lemma exists_uniform_riesz_bound {d : ℕ} (hd : 3 ≤ d) (u : SchwartzMap (Space d) ℂ) :
    ∃ M : ℝ, ∀ x : Space d,
      Integrable (fun y : Space d => ‖absNabla u y‖ / ‖x - y‖ ^ (d - 1)) volume ∧
      ∫ y : Space d, ‖absNabla u y‖ / ‖x - y‖ ^ (d - 1) ∂volume ≤ M := by
  have hd1 : 1 ≤ d := by omega
  let Mf : ℝ := ∫ ξ : Space d, ‖absNablaSymbol u ξ‖ ∂volume
  have hMf : 0 ≤ Mf := integral_nonneg fun _ => norm_nonneg _
  let g1 : Space d → ℝ := (ball (0 : Space d) 2).indicator (fun z => Mf * ‖z‖ ^ (-(d - 1 : ℝ)))
  let g2 : Space d → ℝ := (closedBall (0 : Space d) 1)ᶜ.indicator
    (fun z => (1 / 2 : ℝ) * ‖z‖ ^ (-(2 * (d : ℝ) - 2)))
  have hg1_int : Integrable g1 volume := by
    refine ⟨((measurable_const.mul (measurable_norm.pow_const _)).indicator
      measurableSet_ball).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · have hle : ∫⁻ z : Space d, ENNReal.ofReal (g1 z) ∂volume =
          ENNReal.ofReal Mf * ∫⁻ z in ball (0 : Space d) 2, ENNReal.ofReal (‖z‖ ^ (-(d - 1 : ℝ))) ∂volume := by
        rw [← lintegral_indicator measurableSet_ball, ← lintegral_const_mul _
          ((measurable_norm.pow_const _).ennreal_ofReal.indicator measurableSet_ball)]
        congr 1; ext z
        by_cases hz : z ∈ ball (0 : Space d) 2
        · simp [g1, hz, ENNReal.ofReal_mul hMf]
        · simp [g1, hz]
      rw [hle, lintegral_ball_rpow hd1 (by linarith : -(d : ℝ) < -(d - 1 : ℝ)) (by norm_num)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    · filter_upwards with z
      by_cases hz : z ∈ ball (0 : Space d) 2
      · simp only [g1, indicator_of_mem hz]; exact mul_nonneg hMf (Real.rpow_nonneg (norm_nonneg _) _)
      · simp [g1, hz]
  have hg2_int : Integrable g2 volume := by
    refine ⟨((measurable_const.mul (measurable_norm.pow_const _)).indicator
      measurableSet_closedBall.compl).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · have hle : ∫⁻ z : Space d, ENNReal.ofReal (g2 z) ∂volume =
          ENNReal.ofReal (1 / 2) * ∫⁻ z in (closedBall (0 : Space d) 1)ᶜ,
            ENNReal.ofReal (‖z‖ ^ (-(2 * (d : ℝ) - 2))) ∂volume := by
        rw [← lintegral_indicator measurableSet_closedBall.compl, ← lintegral_const_mul _
          ((measurable_norm.pow_const _).ennreal_ofReal.indicator measurableSet_closedBall.compl)]
        congr 1; ext z
        by_cases hz : z ∈ (closedBall (0 : Space d) 1)ᶜ
        · simp [g2, hz]
        · simp [g2, hz]
      have hd_cast : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      rw [hle, lintegral_compl_ball_rpow hd1 (by linarith : -(2 * (d : ℝ) - 2) < -(d : ℝ)) zero_lt_one]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    · filter_upwards with z
      by_cases hz : z ∈ (closedBall (0 : Space d) 1)ᶜ
      · simp only [g2, indicator_of_mem hz]
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
      · simp [g2, hz]
  refine ⟨∫ z, g1 z ∂volume + ∫ z, g2 z ∂volume + (1 / 2) * ∫ y, ‖absNabla u y‖ ^ 2 ∂volume, fun x => ?_⟩
  have hdom_int : Integrable (fun y : Space d => g1 (x - y) + g2 (x - y) + (1 / 2) * ‖absNabla u y‖ ^ 2)
      volume :=
    ((hg1_int.comp_sub_left x).add (hg2_int.comp_sub_left x)).add ((integrable_sq_absNabla u).const_mul _)
  have hmeas_f : AEStronglyMeasurable (fun y : Space d => ‖absNabla u y‖ / ‖x - y‖ ^ (d - 1)) volume :=
    ((continuous_absNabla u).norm.measurable.div
      ((continuous_const.sub continuous_id).norm.pow _).measurable).aestronglyMeasurable
  have hle_dom : ∀ y : Space d,
      ‖absNabla u y‖ / ‖x - y‖ ^ (d - 1) ≤ g1 (x - y) + g2 (x - y) + (1 / 2) * ‖absNabla u y‖ ^ 2 := by
    intro y
    have hg1_nn : 0 ≤ g1 (x - y) := by
      by_cases hz : x - y ∈ ball (0 : Space d) 2
      · simp only [g1, indicator_of_mem hz]; exact mul_nonneg hMf (Real.rpow_nonneg (norm_nonneg _) _)
      · simp [g1, hz]
    have hg2_nn : 0 ≤ g2 (x - y) := by
      by_cases hz : x - y ∈ (closedBall (0 : Space d) 1)ᶜ
      · simp only [g2, indicator_of_mem hz]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
      · simp [g2, hz]
    by_cases hlt : ‖x - y‖ < 2
    · have hmem : x - y ∈ ball (0 : Space d) 2 := by simpa using hlt
      have h1 : ‖absNabla u y‖ / ‖x - y‖ ^ (d - 1) ≤ g1 (x - y) := by
        simp only [g1, indicator_of_mem hmem]
        rcases eq_or_ne (x - y) 0 with h0 | hne
        · simp [h0, Nat.sub_ne_zero_of_lt (by omega : 1 < d)]
          exact mul_nonneg hMf (Real.rpow_nonneg (le_refl 0) _)
        · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr hne
          have hd1' : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub hd1
          have hrp : (‖x - y‖ ^ (d - 1))⁻¹ = ‖x - y‖ ^ (-(d - 1 : ℝ)) := by
            rw [Real.rpow_neg hpos.le, ← Real.rpow_natCast, hd1']
          rw [div_eq_mul_inv, hrp]
          exact mul_le_mul_of_nonneg_right (norm_absNabla_le u y) (Real.rpow_nonneg hpos.le _)
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖absNabla u y‖)]
    · push Not at hlt
      have hmem : x - y ∈ (closedBall (0 : Space d) 1)ᶜ := by
        simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]; linarith
      have hpos : 0 < ‖x - y‖ := by linarith
      have hrp : (‖x - y‖ ^ (d - 1))⁻¹ ^ 2 = ‖x - y‖ ^ (-(2 * (d : ℝ) - 2)) := by
        rw [inv_pow, ← pow_mul, Real.rpow_neg hpos.le, ← Real.rpow_natCast]
        congr 2
        have hd1' : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub hd1
        push_cast; rw [hd1']; ring
      have hamgm : ‖absNabla u y‖ / ‖x - y‖ ^ (d - 1) ≤
          (1 / 2) * (‖x - y‖ ^ (d - 1))⁻¹ ^ 2 + (1 / 2) * ‖absNabla u y‖ ^ 2 := by
        rw [div_eq_mul_inv]
        nlinarith [sq_nonneg (‖absNabla u y‖ - (‖x - y‖ ^ (d - 1))⁻¹)]
      have h2 : g2 (x - y) = (1 / 2) * (‖x - y‖ ^ (d - 1))⁻¹ ^ 2 := by
        simp only [g2, indicator_of_mem hmem, hrp]
      linarith
  have hint : Integrable (fun y : Space d => ‖absNabla u y‖ / ‖x - y‖ ^ (d - 1)) volume := by
    refine hdom_int.mono' hmeas_f ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))]
    exact hle_dom y
  refine ⟨hint, ?_⟩
  have hsplit : ∫ y : Space d, (g1 (x - y) + g2 (x - y) + (1 / 2) * ‖absNabla u y‖ ^ 2) ∂volume =
      (∫ y : Space d, g1 (x - y) ∂volume) + (∫ y : Space d, g2 (x - y) ∂volume) +
        (1 / 2) * ∫ y : Space d, ‖absNabla u y‖ ^ 2 ∂volume := by
    have h12 : Integrable (fun y : Space d => g1 (x - y) + g2 (x - y)) volume :=
      (hg1_int.comp_sub_left x).add (hg2_int.comp_sub_left x)
    rw [integral_add h12 ((integrable_sq_absNabla u).const_mul _)]
    congr 1
    · exact integral_add (hg1_int.comp_sub_left x) (hg2_int.comp_sub_left x)
    · exact integral_const_mul _ _
  calc
    ∫ y : Space d, ‖absNabla u y‖ / ‖x - y‖ ^ (d - 1) ∂volume
      ≤ ∫ y : Space d, (g1 (x - y) + g2 (x - y) + (1 / 2) * ‖absNabla u y‖ ^ 2) ∂volume :=
        integral_mono hint hdom_int hle_dom
    _ = (∫ y : Space d, g1 (x - y) ∂volume) + (∫ y : Space d, g2 (x - y) ∂volume) +
          (1 / 2) * ∫ y : Space d, ‖absNabla u y‖ ^ 2 ∂volume := hsplit
    _ = ∫ z, g1 z ∂volume + ∫ z, g2 z ∂volume + (1 / 2) * ∫ y, ‖absNabla u y‖ ^ 2 ∂volume := by
        rw [integral_sub_left_eq_self g1 volume x, integral_sub_left_eq_self g2 volume x]

/-! ### Section 3: Riesz potential representation via Gaussian-Gamma Fubini -/

noncomputable def rieszConst (d : ℕ) : ℝ :=
  Real.Gamma (((d : ℝ) - 1) / 2) / (2 * Real.pi ^ (((d : ℝ) + 1) / 2))

lemma rieszConst_pos {d : ℕ} (hd : 3 ≤ d) : 0 < rieszConst d := by
  unfold rieszConst
  have h1 : 0 < (((d : ℝ) - 1) / 2) := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hgam : 0 < Real.Gamma (((d : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos h1
  positivity

lemma integral_absNabla_mul_gaussian {d : ℕ} (u : SchwartzMap (Space d) ℂ)
    {t : ℝ} (ht : 0 < t) (x : Space d) :
    ∫ y : Space d, absNabla u y * ((Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) : ℝ) : ℂ) ∂volume =
      ∫ ξ : Space d,
        (((Real.fourierChar ⟪x, ξ⟫ : ℂ) *
          (((t ^ (-(d : ℝ) / 2) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ))) *
          absNablaSymbol u ξ) ∂volume := by
  have hb : (0 : ℝ) < ((Real.pi * t : ℝ) : ℂ).re := by simp; positivity
  have hgauss_int : Integrable (fun y : Space d =>
      ((Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) : ℝ) : ℂ)) volume := by
    have h0 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Space d) hb 0 0).comp_sub_left x
    refine h0.congr ?_
    filter_upwards with y
    simp only [zero_mul, add_zero, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hprod_int : Integrable (fun p : Space d × Space d =>
      (Real.fourierChar ⟪p.2, p.1⟫ • absNablaSymbol u p.2) *
        ((Real.exp (-Real.pi * t * ‖x - p.1‖ ^ 2) : ℝ) : ℂ)) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : Space d × Space d =>
        (Real.fourierChar ⟪p.2, p.1⟫ • absNablaSymbol u p.2) *
          ((Real.exp (-Real.pi * t * ‖x - p.1‖ ^ 2) : ℝ) : ℂ)) (volume.prod volume) := by
      refine Continuous.aestronglyMeasurable ?_
      have hc1 : Continuous (fun p : Space d × Space d => Real.fourierChar ⟪p.2, p.1⟫) :=
        Real.continuous_fourierChar.comp (continuous_inner.comp (continuous_snd.prodMk continuous_fst))
      have hc2 : Continuous (fun p : Space d × Space d => absNablaSymbol u p.2) :=
        (continuous_absNablaSymbol u).comp continuous_snd
      have hc3 : Continuous (fun p : Space d × Space d =>
          ((Real.exp (-Real.pi * t * ‖x - p.1‖ ^ 2) : ℝ) : ℂ)) := by fun_prop
      exact (hc1.smul hc2).mul hc3
    refine (hgauss_int.norm.mul_prod (integrable_absNablaSymbol u).norm).mono' hmeas ?_
    filter_upwards with p
    rw [norm_mul, Circle.smul_def, norm_smul, Circle.norm_coe, one_mul, mul_comm]
  calc
    ∫ y : Space d, absNabla u y * ((Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) : ℝ) : ℂ) ∂volume
      = ∫ y : Space d, ∫ ξ : Space d,
          (Real.fourierChar ⟪ξ, y⟫ • absNablaSymbol u ξ) *
            ((Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) : ℝ) : ℂ) ∂volume ∂volume := by
        congr 1; ext y
        rw [absNabla_eq_fourierInv, Real.fourierInv_eq, ← integral_mul_const]
    _ = ∫ ξ : Space d, ∫ y : Space d,
          (Real.fourierChar ⟪ξ, y⟫ • absNablaSymbol u ξ) *
            ((Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) : ℝ) : ℂ) ∂volume ∂volume :=
        integral_integral_swap hprod_int
    _ = ∫ ξ : Space d,
          (((Real.fourierChar ⟪x, ξ⟫ : ℂ) *
            (((t ^ (-(d : ℝ) / 2) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ))) *
            absNablaSymbol u ξ) ∂volume := by
        congr 1; ext ξ
        have hstep1 : ∫ y : Space d,
            (Real.fourierChar ⟪ξ, y⟫ • absNablaSymbol u ξ) *
              ((Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) : ℝ) : ℂ) ∂volume =
            (∫ y : Space d, (Real.fourierChar ⟪ξ, y⟫ : ℂ) *
              ((Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) : ℝ) : ℂ) ∂volume) * absNablaSymbol u ξ := by
          rw [← integral_mul_const]
          congr 1; ext y
          rw [Circle.smul_def, smul_eq_mul]; ring
        rw [hstep1]
        congr 1
        rw [← integral_sub_left_eq_self (fun y : Space d =>
          (Real.fourierChar ⟪ξ, y⟫ : ℂ) *
            ((Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) : ℝ) : ℂ)) volume x]
        have hchar : ∀ z : Space d,
            (Real.fourierChar ⟪ξ, x - z⟫ : ℂ) *
              ((Real.exp (-Real.pi * t * ‖x - (x - z)‖ ^ 2) : ℝ) : ℂ) =
            (Real.fourierChar ⟪x, ξ⟫ : ℂ) *
              (Real.fourierChar (-⟪z, ξ⟫) • Complex.exp (-((Real.pi * t : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2)) := by
          intro z
          have hsub : x - (x - z) = z := sub_sub_cancel x z
          rw [hsub, inner_sub_right, sub_eq_add_neg, real_inner_comm ξ x, real_inner_comm ξ z,
            AddChar.map_add_eq_mul, Circle.coe_mul, Circle.smul_def, smul_eq_mul, mul_assoc,
            Complex.ofReal_exp]
          congr 3; push_cast; ring
        simp_rw [hchar, integral_const_mul]
        congr 1
        have hf := fourier_gaussian_innerProductSpace (V := Space d) hb ξ
        rw [Real.fourier_eq] at hf
        rw [hf, finrank_space]
        have h1 : ((Real.pi : ℂ) / ((Real.pi * t : ℝ) : ℂ)) ^ ((d : ℂ) / 2) =
            ((t ^ (-(d : ℝ) / 2) : ℝ) : ℂ) := by
          have hdiv : (Real.pi : ℂ) / ((Real.pi * t : ℝ) : ℂ) = ((t⁻¹ : ℝ) : ℂ) := by
            push_cast
            have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
            have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
            field_simp
          rw [hdiv]
          have hexp : ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [hexp, ← Complex.ofReal_cpow (inv_nonneg.mpr ht.le)]
          congr 1
          rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_div]
        have h2 : Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / ((Real.pi * t : ℝ) : ℂ)) =
            ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]
          congr 1
          push_cast
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          field_simp
        rw [h1, h2, Complex.ofReal_mul]

lemma integral_Ioi_rpow_mul_exp_neg_mul {α b : ℝ} (hα : -1 < α) (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-b * t) ∂volume =
      b ^ (-(α + 1)) * Real.Gamma (α + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow zero_lt_one hα hb
  simp only [rpow_one, div_one, mul_one] at h
  exact h

lemma integrableOn_Ioi_rpow_mul_exp_neg_mul {α b : ℝ} (hα : -1 < α) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ α * Real.exp (-b * t)) (Ioi 0) volume := by
  have hpos : 0 < b ^ (-(α + 1)) * Real.Gamma (α + 1) :=
    mul_pos (Real.rpow_pos_of_pos hb _) (Real.Gamma_pos_of_pos (by linarith))
  by_contra hnot
  have h0 := integral_undef hnot
  rw [integral_Ioi_rpow_mul_exp_neg_mul hα hb] at h0
  linarith

lemma integral_Ioi_rpow_neg_three_halves {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(3 : ℝ) / 2) * Real.exp (-b / t) ∂volume =
      Real.sqrt Real.pi / Real.sqrt b := by
  have hsub := integral_comp_rpow_Ioi
    (fun s : ℝ => s ^ (-(1 : ℝ) / 2) * Real.exp (-b * s)) (p := (-1 : ℝ)) (by norm_num)
  have heq : ∫ t in Ioi (0 : ℝ), t ^ (-(3 : ℝ) / 2) * Real.exp (-b / t) ∂volume =
      ∫ s in Ioi (0 : ℝ), s ^ (-(1 : ℝ) / 2) * Real.exp (-b * s) ∂volume := by
    rw [← hsub]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [abs_neg, abs_one, one_mul, smul_eq_mul]
    rw [← mul_assoc, ← Real.rpow_mul ht.le, ← Real.rpow_add ht, Real.rpow_neg_one, div_eq_mul_inv]
    congr 2; norm_num
  rw [heq, integral_Ioi_rpow_mul_exp_neg_mul (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2) hb]
  have hhalf : -(1 : ℝ) / 2 + 1 = 1 / 2 := by norm_num
  rw [hhalf, Real.Gamma_one_half_eq, Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow,
    div_eq_inv_mul]

lemma integrableOn_Ioi_rpow_neg_three_halves {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (-(3 : ℝ) / 2) * Real.exp (-b / t)) (Ioi 0) volume := by
  have hpos : 0 < Real.sqrt Real.pi / Real.sqrt b :=
    div_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr hb)
  by_contra hnot
  have h0 := integral_undef hnot
  rw [integral_Ioi_rpow_neg_three_halves hb] at h0
  linarith

lemma riesz_representation {d : ℕ} (hd : 3 ≤ d) (u : SchwartzMap (Space d) ℂ) (x : Space d) :
    u x = (rieszConst d : ℂ) *
      ∫ y : Space d, absNabla u y / ((‖x - y‖ ^ (d - 1) : ℝ) : ℂ) ∂volume := by
  have hd1 : 1 ≤ d := by omega
  have hd_cast : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have : Nontrivial (Space d) := nontrivial_space hd1
  let μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let α : ℝ := ((d : ℝ) - 3) / 2
  have hα : -1 < α := by simp only [α]; linarith
  let FL : ℝ × Space d → ℂ := fun p =>
    ((p.1 ^ α * Real.exp (-Real.pi * p.1 * ‖x - p.2‖ ^ 2) : ℝ) : ℂ) * absNabla u p.2
  let FR : ℝ × Space d → ℂ := fun p =>
    ((p.1 ^ (-(3 : ℝ) / 2) * Real.exp (-Real.pi * ‖p.2‖ ^ 2 / p.1) : ℝ) : ℂ) *
      ((Real.fourierChar ⟪x, p.2⟫ : ℂ) * absNablaSymbol u p.2)
  have hslice_eq : ∀ t ∈ Ioi (0 : ℝ),
      (∫ y : Space d, FL (t, y) ∂volume) = ∫ ξ : Space d, FR (t, ξ) ∂volume := by
    intro t ht
    have hmul := congr_arg (fun z : ℂ => ((t ^ α : ℝ) : ℂ) * z)
      (integral_absNabla_mul_gaussian u ht x)
    rw [← integral_const_mul, ← integral_const_mul] at hmul
    calc
      ∫ y : Space d, FL (t, y) ∂volume
        = ∫ y : Space d, ((t ^ α : ℝ) : ℂ) *
            (absNabla u y * ((Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) : ℝ) : ℂ)) ∂volume := by
          congr 1; ext y; simp only [FL, Complex.ofReal_mul]; ring
      _ = ∫ ξ : Space d, ((t ^ α : ℝ) : ℂ) *
            (((Real.fourierChar ⟪x, ξ⟫ : ℂ) *
              (((t ^ (-(d : ℝ) / 2) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ))) *
              absNablaSymbol u ξ) ∂volume := hmul
      _ = ∫ ξ : Space d, FR (t, ξ) ∂volume := by
          congr 1; ext ξ
          simp only [FR]
          have hpow : t ^ α * t ^ (-(d : ℝ) / 2) = t ^ (-(3 : ℝ) / 2) := by
            rw [← Real.rpow_add ht]
            congr 1; simp only [α]; ring
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
            mul_comm ((t ^ α : ℝ) : ℂ) (Real.fourierChar ⟪x, ξ⟫ : ℂ),
            mul_assoc (Real.fourierChar ⟪x, ξ⟫ : ℂ), ← Complex.ofReal_mul, ← mul_assoc (t ^ α),
            hpow]
          simp only [Complex.ofReal_mul]; ring
  have hFL_int : Integrable FL (μt.prod volume) := by
    have hmeas : AEStronglyMeasurable FL (μt.prod volume) := by
      refine Measurable.aestronglyMeasurable ?_
      have hm1 : Measurable (fun p : ℝ × Space d =>
          ((p.1 ^ α * Real.exp (-Real.pi * p.1 * ‖x - p.2‖ ^ 2) : ℝ) : ℂ)) := by
        refine Complex.measurable_ofReal.comp ?_
        exact (measurable_fst.pow_const α).mul
          (Real.measurable_exp.comp (((measurable_const.mul measurable_fst).mul
            ((measurable_const.sub measurable_snd).norm.pow_const 2))))
      exact hm1.mul ((continuous_absNabla u).measurable.comp measurable_snd)
    rw [integrable_prod_iff' hmeas]
    have hae_ne : ∀ᵐ y : Space d ∂volume, y ≠ x := by
      rw [ae_iff]; simp
    constructor
    · filter_upwards [hae_ne, hmeas.prodMk_right] with y hy hmeas_y
      have hb : 0 < Real.pi * ‖x - y‖ ^ 2 := by
        have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
        positivity
      have hint_t := integrableOn_Ioi_rpow_mul_exp_neg_mul hα hb
      refine (hint_t.norm.mul_const ‖absNabla u y‖).mono' hmeas_y ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [FL, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
        (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
      have hring : -Real.pi * t * ‖x - y‖ ^ 2 = -(Real.pi * ‖x - y‖ ^ 2) * t := by ring
      rw [hring]
    · obtain ⟨M, hM⟩ := exists_uniform_riesz_bound hd u
      have hconst_int : Integrable (fun y : Space d =>
          (Real.Gamma (((d : ℝ) - 1) / 2) / Real.pi ^ (((d : ℝ) - 1) / 2)) *
            (‖absNabla u y‖ / ‖x - y‖ ^ (d - 1))) volume :=
        (hM x).1.const_mul _
      refine hconst_int.congr ?_
      filter_upwards [hae_ne] with y hy
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
      have hb : 0 < Real.pi * ‖x - y‖ ^ 2 := by positivity
      have hnorm : ∀ t ∈ Ioi (0 : ℝ),
          ‖FL (t, y)‖ = (t ^ α * Real.exp (-(Real.pi * ‖x - y‖ ^ 2) * t)) * ‖absNabla u y‖ := by
        intro t ht
        simp only [FL, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
        congr 3; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hnorm, integral_mul_const,
        integral_Ioi_rpow_mul_exp_neg_mul hα hb]
      have hα1 : α + 1 = ((d : ℝ) - 1) / 2 := by simp only [α]; ring
      rw [hα1, Real.rpow_neg hb.le, Real.mul_rpow Real.pi_pos.le (sq_nonneg _),
        ← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul hpos.le]
      have hpow2 : ((2 : ℕ) : ℝ) * (((d : ℝ) - 1) / 2) = ((d - 1 : ℕ) : ℝ) := by
        have hd1' : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub hd1
        push_cast; rw [hd1']; ring
      rw [hpow2, Real.rpow_natCast]
      ring
  have hFR_int : Integrable FR (μt.prod volume) := by
    have hmeas : AEStronglyMeasurable FR (μt.prod volume) := by
      refine Measurable.aestronglyMeasurable ?_
      have hm1 : Measurable (fun p : ℝ × Space d =>
          ((p.1 ^ (-(3 : ℝ) / 2) * Real.exp (-Real.pi * ‖p.2‖ ^ 2 / p.1) : ℝ) : ℂ)) := by
        refine Complex.measurable_ofReal.comp ?_
        exact (measurable_fst.pow_const _).mul
          (Real.measurable_exp.comp (((measurable_const.mul (measurable_snd.norm.pow_const 2)).div
            measurable_fst)))
      have hm2 : Measurable (fun p : ℝ × Space d => (Real.fourierChar ⟪x, p.2⟫ : ℂ)) :=
        (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_const.inner continuous_snd))).measurable
      exact hm1.mul (hm2.mul ((continuous_absNablaSymbol u).measurable.comp measurable_snd))
    rw [integrable_prod_iff' hmeas]
    have hae_ne : ∀ᵐ ξ : Space d ∂volume, ξ ≠ 0 := by
      rw [ae_iff]; simp
    constructor
    · filter_upwards [hae_ne, hmeas.prodMk_right] with ξ hξ hmeas_ξ
      have hb : 0 < Real.pi * ‖ξ‖ ^ 2 := by
        have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        positivity
      have hint_t := integrableOn_Ioi_rpow_neg_three_halves hb
      refine (hint_t.norm.mul_const ‖absNablaSymbol u ξ‖).mono' hmeas_ξ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [FR, norm_mul, Complex.norm_real, Circle.norm_coe, one_mul,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
      have hring : -Real.pi * ‖ξ‖ ^ 2 / t = -(Real.pi * ‖ξ‖ ^ 2) / t := by ring
      rw [hring]
    · have huhat_int : Integrable (fun ξ : Space d => 2 * Real.pi * ‖𝓕 (u : Space d → ℂ) ξ‖) volume :=
        ((𝓕 u : SchwartzMap (Space d) ℂ).integrable.norm).const_mul (2 * Real.pi)
      refine huhat_int.congr ?_
      filter_upwards [hae_ne] with ξ hξ
      have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hb : 0 < Real.pi * ‖ξ‖ ^ 2 := by positivity
      have hnorm : ∀ t ∈ Ioi (0 : ℝ),
          ‖FR (t, ξ)‖ = (t ^ (-(3 : ℝ) / 2) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2) / t)) *
            ‖absNablaSymbol u ξ‖ := by
        intro t ht
        simp only [FR, norm_mul, Complex.norm_real, Circle.norm_coe, one_mul,
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
        congr 3; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hnorm, integral_mul_const,
        integral_Ioi_rpow_neg_three_halves hb]
      rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hpos.le,
        div_mul_eq_div_div, div_self (Real.sqrt_pos.mpr Real.pi_pos).ne']
      simp only [absNablaSymbol, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * ‖ξ‖)]
      field_simp
  have hmain_eq : (∫ y : Space d, ∫ t in Ioi (0 : ℝ), FL (t, y) ∂volume ∂volume) =
      ∫ ξ : Space d, ∫ t in Ioi (0 : ℝ), FR (t, ξ) ∂volume ∂volume := by
    have hL : (∫ t in Ioi (0 : ℝ), ∫ y : Space d, FL (t, y) ∂volume ∂volume) =
        ∫ y : Space d, ∫ t in Ioi (0 : ℝ), FL (t, y) ∂volume ∂volume :=
      integral_integral_swap hFL_int
    have hR : (∫ t in Ioi (0 : ℝ), ∫ ξ : Space d, FR (t, ξ) ∂volume ∂volume) =
        ∫ ξ : Space d, ∫ t in Ioi (0 : ℝ), FR (t, ξ) ∂volume ∂volume :=
      integral_integral_swap hFR_int
    rw [← hL, ← hR]
    exact setIntegral_congr_fun measurableSet_Ioi hslice_eq
  have hlhs_eval : (∫ y : Space d, ∫ t in Ioi (0 : ℝ), FL (t, y) ∂volume ∂volume) =
      ((Real.Gamma (((d : ℝ) - 1) / 2) / Real.pi ^ (((d : ℝ) - 1) / 2) : ℝ) : ℂ) *
        ∫ y : Space d, absNabla u y / ((‖x - y‖ ^ (d - 1) : ℝ) : ℂ) ∂volume := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hae_ne : ∀ᵐ y : Space d ∂volume, y ≠ x := by
      rw [ae_iff]; simp
    filter_upwards [hae_ne] with y hy
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
    have hb : 0 < Real.pi * ‖x - y‖ ^ 2 := by positivity
    simp only [FL]
    rw [integral_mul_const]
    have hreal : (∫ t in Ioi (0 : ℝ),
        ((t ^ α * Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) : ℝ) : ℂ) ∂volume) =
        ((∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂volume : ℝ) : ℂ) :=
      Complex.ofRealLI.integral_comp_comm _
    rw [hreal]
    have hring : ∀ t : ℝ, t ^ α * Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) =
        t ^ α * Real.exp (-(Real.pi * ‖x - y‖ ^ 2) * t) := fun t => by congr 2; ring
    simp_rw [hring]
    rw [integral_Ioi_rpow_mul_exp_neg_mul hα hb]
    have hα1 : α + 1 = ((d : ℝ) - 1) / 2 := by simp only [α]; ring
    rw [hα1, Real.rpow_neg hb.le, Real.mul_rpow Real.pi_pos.le (sq_nonneg _),
      ← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul hpos.le]
    have hpow2 : ((2 : ℕ) : ℝ) * (((d : ℝ) - 1) / 2) = ((d - 1 : ℕ) : ℝ) := by
      have hd1' : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub hd1
      push_cast; rw [hd1']; ring
    rw [hpow2, Real.rpow_natCast]
    push_cast; ring
  have hrhs_eval : (∫ ξ : Space d, ∫ t in Ioi (0 : ℝ), FR (t, ξ) ∂volume ∂volume) =
      ((2 * Real.pi : ℝ) : ℂ) * u x := by
    have hinv : 𝓕⁻ (𝓕 (u : Space d → ℂ)) x = u x :=
      congr_fun (u.continuous.fourierInv_fourier_eq u.integrable
        (𝓕 u : SchwartzMap (Space d) ℂ).integrable) x
    rw [← hinv, Real.fourierInv_eq, ← integral_const_mul]
    refine integral_congr_ae ?_
    have hae_ne : ∀ᵐ ξ : Space d ∂volume, ξ ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hae_ne] with ξ hξ
    have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hb : 0 < Real.pi * ‖ξ‖ ^ 2 := by positivity
    simp only [FR]
    rw [integral_mul_const]
    have hreal : (∫ t in Ioi (0 : ℝ),
        ((t ^ (-(3 : ℝ) / 2) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) ∂volume) =
        ((∫ t in Ioi (0 : ℝ), t ^ (-(3 : ℝ) / 2) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) ∂volume : ℝ) : ℂ) :=
      Complex.ofRealLI.integral_comp_comm _
    rw [hreal]
    have hring : ∀ t : ℝ, t ^ (-(3 : ℝ) / 2) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) =
        t ^ (-(3 : ℝ) / 2) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2) / t) := fun t => by congr 2; ring
    simp_rw [hring]
    rw [integral_Ioi_rpow_neg_three_halves hb, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hpos.le,
      div_mul_eq_div_div, div_self (Real.sqrt_pos.mpr Real.pi_pos).ne']
    simp only [absNablaSymbol, Complex.real_smul, Circle.smul_def, smul_eq_mul,
      real_inner_comm ξ x]
    have hnorm_ne : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    push_cast
    field_simp
  rw [hlhs_eval, hrhs_eval] at hmain_eq
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hconst_eq : (rieszConst d : ℂ) =
      ((Real.Gamma (((d : ℝ) - 1) / 2) / Real.pi ^ (((d : ℝ) - 1) / 2) : ℝ) : ℂ) /
        ((2 * Real.pi : ℝ) : ℂ) := by
    rw [rieszConst, ← Complex.ofReal_div]
    congr 1
    have hpi_pow : Real.pi ^ (((d : ℝ) + 1) / 2) = Real.pi ^ (((d : ℝ) - 1) / 2) * Real.pi := by
      rw [← Real.rpow_add_one Real.pi_pos.ne']
      congr 1; ring
    rw [hpi_pow]; ring
  rw [hconst_eq, div_mul_eq_mul_div, hmain_eq, mul_div_cancel_left₀ _ h2pi]

/-! ### Section 4: Subtracting spherical average and pointwise kernel bounds -/

lemma abs_inv_pow_sub_inv_pow_le {n : ℕ} {m a b : ℝ}
    (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |(a ^ n)⁻¹ - (b ^ n)⁻¹| ≤ (n : ℝ) * |a - b| / m ^ (n + 1) := by
  have ha0 : 0 < a := hm.trans_le ha
  have hb0 : 0 < b := hm.trans_le hb
  have hdiff : (a ^ n)⁻¹ - (b ^ n)⁻¹ = (b ^ n - a ^ n) / (a ^ n * b ^ n) := by
    field_simp
  rw [hdiff, abs_div, abs_of_pos (mul_pos (pow_pos ha0 n) (pow_pos hb0 n))]
  rw [← geom_sum₂_mul b a n, abs_mul, abs_sub_comm b a]
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hb0.le _) (pow_nonneg ha0.le _)
  rw [abs_of_nonneg hsum_nn, mul_div_right_comm, mul_comm (n : ℝ) |a - b|, mul_div_assoc,
    mul_comm |a - b| ((n : ℝ) / m ^ (n + 1))]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [Finset.sum_div]
  calc
    ∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i) / (a ^ n * b ^ n)
      ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) / m ^ (n + 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        have h1 : b ^ i * a ^ (n - 1 - i) / (a ^ n * b ^ n) =
            1 / (a ^ (i + 1) * b ^ (n - i)) := by
          have ha_split : a ^ n = a ^ (n - 1 - i) * a ^ (i + 1) := by
            rw [← pow_add]; congr 1; omega
          have hb_split : b ^ n = b ^ i * b ^ (n - i) := by
            rw [← pow_add]; congr 1; omega
          rw [ha_split, hb_split]
          have hne1 : a ^ (n - 1 - i) ≠ 0 := (pow_pos ha0 _).ne'
          have hne2 : b ^ i ≠ 0 := (pow_pos hb0 _).ne'
          have hne3 : a ^ (i + 1) ≠ 0 := (pow_pos ha0 _).ne'
          have hne4 : b ^ (n - i) ≠ 0 := (pow_pos hb0 _).ne'
          field_simp
        rw [h1]
        have hm_pow : m ^ (n + 1) ≤ a ^ (i + 1) * b ^ (n - i) := by
          have hsplit : m ^ (n + 1) = m ^ (i + 1) * m ^ (n - i) := by
            rw [← pow_add]; congr 1; omega
          rw [hsplit]
          exact mul_le_mul (pow_le_pow_left₀ hm.le ha _) (pow_le_pow_left₀ hm.le hb _)
            (pow_nonneg hm.le _) (pow_nonneg ha0.le _)
        exact one_div_le_one_div_of_le (pow_pos hm _) hm_pow
    _ = (n : ℝ) / m ^ (n + 1) := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

lemma riesz_zero_spherical_mean {d : ℕ} (hd : 3 ≤ d) (u : SchwartzMap (Space d) ℂ)
    (hu : ZeroSphericalMean u) {x : Space d} (hx : x ≠ 0) :
    u x = (rieszConst d : ℂ) * ∫ y : Space d,
      (((‖x - y‖ ^ (d - 1))⁻¹ - (sphereArea d)⁻¹ *
        ∫ θ : sphere (0 : Space d) 1, (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹
          ∂(volume : Measure (Space d)).toSphere) : ℝ) • absNabla u y ∂volume := by
  have hd1 : 1 ≤ d := by omega
  let σ : Measure (sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  let G : sphere (0 : Space d) 1 × Space d → ℂ := fun p =>
    ((‖‖x‖ • (p.1 : Space d) - p.2‖ ^ (d - 1))⁻¹ : ℝ) • absNabla u p.2
  have hG_meas : AEStronglyMeasurable G (σ.prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    have hm1 : Measurable (fun p : sphere (0 : Space d) 1 × Space d =>
        (‖‖x‖ • (p.1 : Space d) - p.2‖ ^ (d - 1))⁻¹) :=
      (((Measurable.const_smul (measurable_subtype_coe.comp measurable_fst) ‖x‖).sub
        measurable_snd).norm.pow_const (d - 1)).inv
    exact hm1.smul ((continuous_absNabla u).measurable.comp measurable_snd)
  obtain ⟨M, hM⟩ := exists_uniform_riesz_bound hd u
  have hG_int : Integrable G (σ.prod volume) := by
    rw [integrable_prod_iff hG_meas]
    constructor
    · filter_upwards [hG_meas.prodMk_left] with θ hmeas_θ
      refine (hM (‖x‖ • (θ : Space d))).1.mono' hmeas_θ ?_
      filter_upwards with y
      simp only [G, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)),
        div_eq_inv_mul]
      exact le_rfl
    · refine (integrable_const (max M 0)).mono' hG_meas.norm.integral_prod_right' ?_
      filter_upwards with θ
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have heq : (∫ y : Space d, ‖G (θ, y)‖ ∂volume) =
          ∫ y : Space d, ‖absNabla u y‖ / ‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1) ∂volume := by
        congr 1; ext y
        simp only [G, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)),
          div_eq_inv_mul]
      rw [heq]
      exact (hM (‖x‖ • (θ : Space d))).2.trans (le_max_left _ _)
  have havg_zero : ∫ y : Space d,
      ((sphereArea d)⁻¹ *
        ∫ θ : sphere (0 : Space d) 1, (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹ ∂σ) •
          absNabla u y ∂volume = 0 := by
    have h1 : (∫ θ : sphere (0 : Space d) 1, ∫ y : Space d, G (θ, y) ∂volume ∂σ) = 0 := by
      have hu0 : (∫ θ : sphere (0 : Space d) 1, u (‖x‖ • (θ : Space d)) ∂σ) = 0 :=
        hu ‖x‖ (norm_pos_iff.mpr hx)
      have hrep : ∀ θ : sphere (0 : Space d) 1,
          u (‖x‖ • (θ : Space d)) = (rieszConst d : ℂ) * ∫ y : Space d, G (θ, y) ∂volume := by
        intro θ
        rw [riesz_representation hd u (‖x‖ • (θ : Space d))]
        congr 1; congr 1; ext y
        simp only [G, Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
      simp_rw [hrep, integral_const_mul] at hu0
      exact (mul_eq_zero.mp hu0).resolve_left
        (Complex.ofReal_ne_zero.mpr (rieszConst_pos hd).ne')
    have hswap : (∫ y : Space d, ∫ θ : sphere (0 : Space d) 1, G (θ, y) ∂σ ∂volume) = 0 := by
      rw [← integral_integral_swap hG_int, h1]
    have hsmul : ∀ y : Space d,
        ((sphereArea d)⁻¹ *
          ∫ θ : sphere (0 : Space d) 1, (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹ ∂σ) •
            absNabla u y =
          (sphereArea d)⁻¹ • ∫ θ : sphere (0 : Space d) 1, G (θ, y) ∂σ := by
      intro y
      simp only [G]
      rw [integral_smul_const, mul_smul]
    simp_rw [hsmul, integral_smul, hswap, smul_zero]
  have hint1 : Integrable (fun y : Space d =>
      ((‖x - y‖ ^ (d - 1))⁻¹ : ℝ) • absNabla u y) volume := by
    refine (hM x).1.mono' ?_ ?_
    · exact (((((measurable_const.sub measurable_id).norm.pow_const _).inv).smul
        (continuous_absNabla u).measurable)).aestronglyMeasurable
    · filter_upwards with y
      simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)),
        div_eq_inv_mul]
      exact le_rfl
  have hint2 : Integrable (fun y : Space d =>
      ((sphereArea d)⁻¹ *
        ∫ θ : sphere (0 : Space d) 1, (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹ ∂σ) •
          absNabla u y) volume := by
    have h2' : Integrable (fun y : Space d =>
        (sphereArea d)⁻¹ • ∫ θ : sphere (0 : Space d) 1, G (θ, y) ∂σ) volume :=
      hG_int.integral_prod_right.smul (sphereArea d)⁻¹
    refine h2'.congr ?_
    filter_upwards with y
    simp only [G]
    rw [integral_smul_const, mul_smul]
  rw [riesz_representation hd u x]
  congr 1
  have hrew : (∫ y : Space d, absNabla u y / ((‖x - y‖ ^ (d - 1) : ℝ) : ℂ) ∂volume) =
      ∫ y : Space d, ((‖x - y‖ ^ (d - 1))⁻¹ : ℝ) • absNabla u y ∂volume := by
    congr 1; ext y; simp [Complex.real_smul, div_eq_inv_mul]
  rw [hrew, ← sub_zero (∫ y : Space d, ((‖x - y‖ ^ (d - 1))⁻¹ : ℝ) • absNabla u y ∂volume),
    ← havg_zero, ← integral_sub hint1 hint2]
  congr 1; ext y
  rw [sub_smul]

noncomputable def farConst (d : ℕ) : ℝ :=
  2 ^ (d + 1) * ((d - 1 : ℕ) : ℝ)

lemma farConst_nonneg (d : ℕ) : 0 ≤ farConst d := by
  unfold farConst; positivity

noncomputable def majorantKernel (d : ℕ) (x y : Space d) : ℝ≥0∞ :=
  if ‖y‖ ≤ ‖x‖ / 2 then
    ENNReal.ofReal (farConst d * ‖y‖ / ‖x‖ ^ (d + 1))
  else if ‖x‖ ≤ ‖y‖ / 2 then
    ENNReal.ofReal (farConst d / ‖y‖ ^ d)
  else
    ENNReal.ofReal ‖x‖⁻¹ *
      (ENNReal.ofReal (‖x - y‖ ^ (d - 1))⁻¹ +
        ENNReal.ofReal (sphereArea d)⁻¹ *
          ∫⁻ θ : sphere (0 : Space d) 1,
            ENNReal.ofReal (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹
              ∂(volume : Measure (Space d)).toSphere)

lemma measurable_majorantKernel (d : ℕ) :
    Measurable (Function.uncurry (majorantKernel d)) := by
  unfold Function.uncurry majorantKernel
  have hs1 : MeasurableSet {p : Space d × Space d | ‖p.2‖ ≤ ‖p.1‖ / 2} :=
    measurableSet_le (measurable_norm.comp measurable_snd)
      ((measurable_norm.comp measurable_fst).div_const 2)
  have hs2 : MeasurableSet {p : Space d × Space d | ‖p.1‖ ≤ ‖p.2‖ / 2} :=
    measurableSet_le (measurable_norm.comp measurable_fst)
      ((measurable_norm.comp measurable_snd).div_const 2)
  have hm1 : Measurable (fun p : Space d × Space d =>
      ENNReal.ofReal (farConst d * ‖p.2‖ / ‖p.1‖ ^ (d + 1))) :=
    ((measurable_const.mul (measurable_norm.comp measurable_snd)).div
      ((measurable_norm.comp measurable_fst).pow_const _)).ennreal_ofReal
  have hm2 : Measurable (fun p : Space d × Space d =>
      ENNReal.ofReal (farConst d / ‖p.2‖ ^ d)) :=
    (measurable_const.div ((measurable_norm.comp measurable_snd).pow_const _)).ennreal_ofReal
  have hm_lint : Measurable (fun p : Space d × Space d =>
      ∫⁻ θ : sphere (0 : Space d) 1,
        ENNReal.ofReal (‖‖p.1‖ • (θ : Space d) - p.2‖ ^ (d - 1))⁻¹
          ∂(volume : Measure (Space d)).toSphere) := by
    refine Measurable.lintegral_prod_right'
      (ν := (volume : Measure (Space d)).toSphere)
      (f := fun q : (Space d × Space d) × sphere (0 : Space d) 1 =>
        ENNReal.ofReal (‖‖q.1.1‖ • (q.2 : Space d) - q.1.2‖ ^ (d - 1))⁻¹) ?_
    exact (((((measurable_norm.comp (measurable_fst.comp measurable_fst)).smul
      (measurable_subtype_coe.comp measurable_snd)).sub
      (measurable_snd.comp measurable_fst)).norm.pow_const _).inv).ennreal_ofReal
  have hm3 : Measurable (fun p : Space d × Space d =>
      ENNReal.ofReal ‖p.1‖⁻¹ *
        (ENNReal.ofReal (‖p.1 - p.2‖ ^ (d - 1))⁻¹ +
          ENNReal.ofReal (sphereArea d)⁻¹ *
            ∫⁻ θ : sphere (0 : Space d) 1,
              ENNReal.ofReal (‖‖p.1‖ • (θ : Space d) - p.2‖ ^ (d - 1))⁻¹
                ∂(volume : Measure (Space d)).toSphere)) := by
    refine ((measurable_norm.comp measurable_fst).inv.ennreal_ofReal).mul ?_
    refine ((((measurable_fst.sub measurable_snd).norm.pow_const _).inv).ennreal_ofReal).add ?_
    exact measurable_const.mul hm_lint
  exact Measurable.ite hs1 hm1 (Measurable.ite hs2 hm2 hm3)

lemma measurable_majorantKernel_left (d : ℕ) (y : Space d) :
    Measurable (fun x : Space d => majorantKernel d x y) :=
  (measurable_majorantKernel d).of_uncurry_right

lemma measurable_majorantKernel_right (d : ℕ) (x : Space d) :
    Measurable (fun y : Space d => majorantKernel d x y) :=
  (measurable_majorantKernel d).of_uncurry_left

lemma enorm_div_norm_le_lintegral_majorant {d : ℕ} (hd : 3 ≤ d)
    (u : SchwartzMap (Space d) ℂ) (hu : ZeroSphericalMean u) {x : Space d} (hx : x ≠ 0) :
    ‖u x / (‖x‖ : ℂ)‖ₑ ≤
      ENNReal.ofReal (rieszConst d) *
        ∫⁻ y : Space d, majorantKernel d x y * ‖absNabla u y‖ₑ ∂volume := by
  have hd1 : 1 ≤ d := by omega
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hωpos : 0 < sphereArea d := sphereArea_pos hd1
  let σ : Measure (sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  let K : Space d → ℝ := fun y =>
    (‖x - y‖ ^ (d - 1))⁻¹ - (sphereArea d)⁻¹ *
      ∫ θ : sphere (0 : Space d) 1, (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹ ∂σ
  have hrep : u x / (‖x‖ : ℂ) =
      (rieszConst d : ℂ) * ∫ y : Space d, (K y / ‖x‖) • absNabla u y ∂volume := by
    rw [riesz_zero_spherical_mean hd u hu hx, mul_div_assoc, ← integral_div]
    congr 1; congr 1; ext y
    simp only [K, Complex.real_smul, Complex.ofReal_div]
    ring
  have hrc_enorm : ‖(rieszConst d : ℂ)‖ₑ = ENNReal.ofReal (rieszConst d) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (rieszConst_pos hd).le]
  rw [hrep, enorm_mul, hrc_enorm]
  gcongr
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hae : ∀ᵐ y : Space d ∂volume, ‖y‖ ≠ ‖x‖ := by
    rw [ae_iff]
    simpa [not_ne_iff] using volume_sphere_eq_zero hd1 ‖x‖
  refine lintegral_mono_ae ?_
  filter_upwards [hae] with y hy
  rw [enorm_smul, Real.enorm_eq_ofReal_abs, abs_div, abs_of_pos hxpos]
  gcongr
  have hθ_cont : Continuous (fun θ : sphere (0 : Space d) 1 =>
      (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹) := by
    refine Continuous.inv₀ ?_ fun θ => ?_
    · exact ((continuous_subtype_val.const_smul ‖x‖).sub continuous_const).norm.pow _
    · apply pow_ne_zero
      have hge : |‖x‖ - ‖y‖| ≤ ‖‖x‖ • (θ : Space d) - y‖ := by
        have hnorm : ‖‖x‖ • (θ : Space d)‖ = ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg hxpos.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
        simpa [hnorm] using abs_norm_sub_norm_le (‖x‖ • (θ : Space d)) y
      have hpos : 0 < |‖x‖ - ‖y‖| := abs_pos.mpr (sub_ne_zero.mpr hy.symm)
      exact (hpos.trans_le hge).ne'
  have hθ_int : Integrable (fun θ : sphere (0 : Space d) 1 =>
      (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹) σ :=
    hθ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hK_eq : K y = (sphereArea d)⁻¹ *
      ∫ θ : sphere (0 : Space d) 1,
        ((‖x - y‖ ^ (d - 1))⁻¹ - (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹) ∂σ := by
    rw [integral_sub (integrable_const _) hθ_int, integral_const, smul_eq_mul, mul_sub, ← mul_assoc]
    change K y = (sphereArea d)⁻¹ * sphereArea d * (‖x - y‖ ^ (d - 1))⁻¹ -
      (sphereArea d)⁻¹ * ∫ θ : sphere (0 : Space d) 1, (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹ ∂σ
    rw [inv_mul_cancel₀ hωpos.ne', one_mul]
  unfold majorantKernel
  split_ifs with h1 h2
  · apply ENNReal.ofReal_le_ofReal
    have hm : 0 < ‖x‖ / 2 := by positivity
    have hK_bd : |K y| ≤ farConst d * ‖y‖ / ‖x‖ ^ d := by
      rw [hK_eq, abs_mul, abs_of_pos (inv_pos.mpr hωpos)]
      have hle_int : |∫ θ : sphere (0 : Space d) 1,
            ((‖x - y‖ ^ (d - 1))⁻¹ - (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹) ∂σ| ≤
          sphereArea d * (farConst d * ‖y‖ / ‖x‖ ^ d) := by
        have h1' := norm_integral_le_of_norm_le_const (C := farConst d * ‖y‖ / ‖x‖ ^ d)
          (f := fun θ : sphere (0 : Space d) 1 =>
            (‖x - y‖ ^ (d - 1))⁻¹ - (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹) (μ := σ)
        rw [Real.norm_eq_abs] at h1'
        refine (h1' (ae_of_all _ fun θ => ?_)).trans_eq (by rw [mul_comm]; rfl)
        rw [Real.norm_eq_abs]
        have ha : ‖x‖ / 2 ≤ ‖x - y‖ := by
          have := norm_sub_norm_le x y; linarith
        have hθn : ‖‖x‖ • (θ : Space d)‖ = ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg hxpos.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
        have hb : ‖x‖ / 2 ≤ ‖‖x‖ • (θ : Space d) - y‖ := by
          have := norm_sub_norm_le (‖x‖ • (θ : Space d)) y; linarith
        have hdiff_le : |‖x - y‖ - ‖‖x‖ • (θ : Space d) - y‖| ≤ 2 * ‖y‖ := by
          have hA : |‖x - y‖ - ‖x‖| ≤ ‖y‖ := by
            simpa [sub_sub_cancel_left, norm_neg] using abs_norm_sub_norm_le (x - y) x
          have hB : |‖‖x‖ • (θ : Space d) - y‖ - ‖x‖| ≤ ‖y‖ := by
            simpa [hθn] using abs_norm_sub_norm_le (‖x‖ • (θ : Space d) - y) (‖x‖ • (θ : Space d))
          calc
            |‖x - y‖ - ‖‖x‖ • (θ : Space d) - y‖|
              = |(‖x - y‖ - ‖x‖) - (‖‖x‖ • (θ : Space d) - y‖ - ‖x‖)| := by ring_nf
            _ ≤ |‖x - y‖ - ‖x‖| + |‖‖x‖ • (θ : Space d) - y‖ - ‖x‖| := abs_sub _ _
            _ ≤ ‖y‖ + ‖y‖ := add_le_add hA hB
            _ = 2 * ‖y‖ := by ring
        calc
          |(‖x - y‖ ^ (d - 1))⁻¹ - (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹|
            ≤ ((d - 1 : ℕ) : ℝ) * |‖x - y‖ - ‖‖x‖ • (θ : Space d) - y‖| / (‖x‖ / 2) ^ (d - 1 + 1) :=
              abs_inv_pow_sub_inv_pow_le hm ha hb
          _ ≤ ((d - 1 : ℕ) : ℝ) * (2 * ‖y‖) / (‖x‖ / 2) ^ d := by
              rw [Nat.sub_add_cancel hd1]
              gcongr
          _ = farConst d * ‖y‖ / ‖x‖ ^ d := by
              unfold farConst
              rw [div_pow, div_div_eq_mul_div, pow_succ]
              ring
      calc
        (sphereArea d)⁻¹ * |∫ θ : sphere (0 : Space d) 1,
            ((‖x - y‖ ^ (d - 1))⁻¹ - (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹) ∂σ|
          ≤ (sphereArea d)⁻¹ * (sphereArea d * (farConst d * ‖y‖ / ‖x‖ ^ d)) := by gcongr
        _ = farConst d * ‖y‖ / ‖x‖ ^ d := by
            rw [← mul_assoc, inv_mul_cancel₀ hωpos.ne', one_mul]
    calc
      |K y| / ‖x‖ ≤ (farConst d * ‖y‖ / ‖x‖ ^ d) / ‖x‖ := by gcongr
      _ = farConst d * ‖y‖ / ‖x‖ ^ (d + 1) := by rw [div_div, pow_succ]
  · apply ENNReal.ofReal_le_ofReal
    have hypos : 0 < ‖y‖ := by linarith
    have hm : 0 < ‖y‖ / 2 := by positivity
    have hK_bd : |K y| ≤ farConst d * ‖x‖ / ‖y‖ ^ d := by
      rw [hK_eq, abs_mul, abs_of_pos (inv_pos.mpr hωpos)]
      have hle_int : |∫ θ : sphere (0 : Space d) 1,
            ((‖x - y‖ ^ (d - 1))⁻¹ - (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹) ∂σ| ≤
          sphereArea d * (farConst d * ‖x‖ / ‖y‖ ^ d) := by
        have h1' := norm_integral_le_of_norm_le_const (C := farConst d * ‖x‖ / ‖y‖ ^ d)
          (f := fun θ : sphere (0 : Space d) 1 =>
            (‖x - y‖ ^ (d - 1))⁻¹ - (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹) (μ := σ)
        rw [Real.norm_eq_abs] at h1'
        refine (h1' (ae_of_all _ fun θ => ?_)).trans_eq (by rw [mul_comm]; rfl)
        rw [Real.norm_eq_abs]
        have ha : ‖y‖ / 2 ≤ ‖x - y‖ := by
          have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; linarith
        have hθn : ‖‖x‖ • (θ : Space d)‖ = ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg hxpos.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
        have hb : ‖y‖ / 2 ≤ ‖‖x‖ • (θ : Space d) - y‖ := by
          have := norm_sub_norm_le y (‖x‖ • (θ : Space d))
          rw [norm_sub_rev] at this; linarith
        have hdiff_le : |‖x - y‖ - ‖‖x‖ • (θ : Space d) - y‖| ≤ 2 * ‖x‖ := by
          have hA : |‖x - y‖ - ‖y‖| ≤ ‖x‖ := by
            have := abs_norm_sub_norm_le (x - y) (-y)
            simpa [sub_neg_eq_add, sub_add_cancel, norm_neg] using this
          have hB : |‖‖x‖ • (θ : Space d) - y‖ - ‖y‖| ≤ ‖x‖ := by
            have := abs_norm_sub_norm_le (‖x‖ • (θ : Space d) - y) (-y)
            simpa [sub_neg_eq_add, sub_add_cancel, norm_neg, hθn] using this
          calc
            |‖x - y‖ - ‖‖x‖ • (θ : Space d) - y‖|
              = |(‖x - y‖ - ‖y‖) - (‖‖x‖ • (θ : Space d) - y‖ - ‖y‖)| := by ring_nf
            _ ≤ |‖x - y‖ - ‖y‖| + |‖‖x‖ • (θ : Space d) - y‖ - ‖y‖| := abs_sub _ _
            _ ≤ ‖x‖ + ‖x‖ := add_le_add hA hB
            _ = 2 * ‖x‖ := by ring
        calc
          |(‖x - y‖ ^ (d - 1))⁻¹ - (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹|
            ≤ ((d - 1 : ℕ) : ℝ) * |‖x - y‖ - ‖‖x‖ • (θ : Space d) - y‖| / (‖y‖ / 2) ^ (d - 1 + 1) :=
              abs_inv_pow_sub_inv_pow_le hm ha hb
          _ ≤ ((d - 1 : ℕ) : ℝ) * (2 * ‖x‖) / (‖y‖ / 2) ^ d := by
              rw [Nat.sub_add_cancel hd1]
              gcongr
          _ = farConst d * ‖x‖ / ‖y‖ ^ d := by
              unfold farConst
              rw [div_pow, div_div_eq_mul_div, pow_succ]
              ring
      calc
        (sphereArea d)⁻¹ * |∫ θ : sphere (0 : Space d) 1,
            ((‖x - y‖ ^ (d - 1))⁻¹ - (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹) ∂σ|
          ≤ (sphereArea d)⁻¹ * (sphereArea d * (farConst d * ‖x‖ / ‖y‖ ^ d)) := by gcongr
        _ = farConst d * ‖x‖ / ‖y‖ ^ d := by
            rw [← mul_assoc, inv_mul_cancel₀ hωpos.ne', one_mul]
    calc
      |K y| / ‖x‖ ≤ (farConst d * ‖x‖ / ‖y‖ ^ d) / ‖x‖ := by gcongr
      _ = farConst d / ‖y‖ ^ d := by
          rw [mul_div_right_comm, mul_div_cancel_right₀ _ hxpos.ne']
  · have htri : |K y| ≤ (‖x - y‖ ^ (d - 1))⁻¹ + (sphereArea d)⁻¹ *
        ∫ θ : sphere (0 : Space d) 1, (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹ ∂σ := by
      have hnn1 : 0 ≤ (‖x - y‖ ^ (d - 1))⁻¹ := inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)
      have hnn2 : 0 ≤ (sphereArea d)⁻¹ *
          ∫ θ : sphere (0 : Space d) 1, (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹ ∂σ :=
        mul_nonneg (inv_nonneg.mpr hωpos.le)
          (integral_nonneg fun _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
      calc
        |K y| ≤ |(‖x - y‖ ^ (d - 1))⁻¹| + |(sphereArea d)⁻¹ *
            ∫ θ : sphere (0 : Space d) 1, (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹ ∂σ| := abs_sub _ _
        _ = _ := by rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
    have hlint : ENNReal.ofReal (∫ θ : sphere (0 : Space d) 1,
          (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹ ∂σ) =
        ∫⁻ θ : sphere (0 : Space d) 1,
          ENNReal.ofReal (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹ ∂σ :=
      ofReal_integral_eq_lintegral_ofReal hθ_int
        (ae_of_all _ fun _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hxpos.le)]
    gcongr
    calc
      ENNReal.ofReal |K y|
        ≤ ENNReal.ofReal ((‖x - y‖ ^ (d - 1))⁻¹ + (sphereArea d)⁻¹ *
            ∫ θ : sphere (0 : Space d) 1, (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹ ∂σ) :=
          ENNReal.ofReal_le_ofReal htri
      _ = ENNReal.ofReal (‖x - y‖ ^ (d - 1))⁻¹ +
            ENNReal.ofReal (sphereArea d)⁻¹ *
              ENNReal.ofReal (∫ θ : sphere (0 : Space d) 1,
                (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹ ∂σ) := by
          rw [ENNReal.ofReal_add (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
            (mul_nonneg (inv_nonneg.mpr hωpos.le)
              (integral_nonneg fun _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))),
            ENNReal.ofReal_mul (inv_nonneg.mpr hωpos.le)]
      _ = _ := by rw [hlint]

/-! ### Section 5: Weighted Schur test bounds and the p < top inequality -/

lemma lintegral_ball_inv_pow_sub_le {d : ℕ} (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    {z : Space d} (hz : ‖z‖ = r) :
    ∫⁻ y in ball (0 : Space d) (2 * r), ENNReal.ofReal (‖z - y‖ ^ (d - 1))⁻¹ ∂volume ≤
      ENNReal.ofReal (sphereArea d * (3 * r)) := by
  have hd1 : 1 ≤ d := by omega
  have : Nontrivial (Space d) := nontrivial_space hd1
  have hsub : ball (0 : Space d) (2 * r) ⊆ (fun y => z - y) ⁻¹' ball (0 : Space d) (3 * r) := by
    intro y hy
    simp only [mem_preimage, mem_ball_zero_iff] at hy ⊢
    calc
      ‖z - y‖ ≤ ‖z‖ + ‖y‖ := norm_sub_le z y
      _ < r + 2 * r := by rw [hz]; linarith
      _ = 3 * r := by ring
  calc
    ∫⁻ y in ball (0 : Space d) (2 * r), ENNReal.ofReal (‖z - y‖ ^ (d - 1))⁻¹ ∂volume
      ≤ ∫⁻ y in (fun y => z - y) ⁻¹' ball (0 : Space d) (3 * r),
          ENNReal.ofReal (‖z - y‖ ^ (d - 1))⁻¹ ∂volume :=
        lintegral_mono_set hsub
    _ = ∫⁻ w in ball (0 : Space d) (3 * r), ENNReal.ofReal (‖w‖ ^ (d - 1))⁻¹ ∂volume := by
        have hpre : MeasurableSet ((fun y : Space d => z - y) ⁻¹' ball (0 : Space d) (3 * r)) :=
          measurableSet_ball.preimage (measurable_const.sub measurable_id)
        rw [← lintegral_indicator hpre, ← lintegral_indicator measurableSet_ball]
        have hcomp := lintegral_sub_left_eq_self (μ := (volume : Measure (Space d)))
          (fun w : Space d => (ball (0 : Space d) (3 * r)).indicator
            (fun w => ENNReal.ofReal (‖w‖ ^ (d - 1))⁻¹) w) z
        calc
          ∫⁻ y : Space d, ((fun y => z - y) ⁻¹' ball (0 : Space d) (3 * r)).indicator
              (fun y => ENNReal.ofReal (‖z - y‖ ^ (d - 1))⁻¹) y ∂volume
            = ∫⁻ y : Space d, (ball (0 : Space d) (3 * r)).indicator
                (fun w => ENNReal.ofReal (‖w‖ ^ (d - 1))⁻¹) (z - y) ∂volume := by
              rfl
          _ = ∫⁻ w : Space d, (ball (0 : Space d) (3 * r)).indicator
                (fun w => ENNReal.ofReal (‖w‖ ^ (d - 1))⁻¹) w ∂volume := hcomp
    _ = ∫⁻ w in ball (0 : Space d) (3 * r), ENNReal.ofReal (‖w‖ ^ (-((d : ℝ) - 1))) ∂volume := by
        have hne0 : ∀ᵐ w : Space d ∂volume, w ≠ 0 := by rw [ae_iff]; simp
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hne0] with w hw
        have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        have hd1' : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub hd1
        rw [Real.rpow_neg hpos.le, ← Real.rpow_natCast, hd1']
    _ = ENNReal.ofReal (sphereArea d * (3 * r)) := by
        rw [lintegral_ball_rpow hd1 (by linarith : -(d : ℝ) < -((d : ℝ) - 1)) (by positivity)]
        congr 1
        have h1 : -((d : ℝ) - 1) + (d : ℝ) = 1 := by ring
        rw [h1, Real.rpow_one, div_one]

lemma lintegral_majorantKernel_right {d : ℕ} (hd : 3 ≤ d) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ B₁ : ℝ≥0, ∀ x : Space d, x ≠ 0 →
      ∫⁻ y : Space d, majorantKernel d x y * ENNReal.ofReal (‖y‖ ^ (-γ)) ∂volume ≤
        (B₁ : ℝ≥0∞) * ENNReal.ofReal (‖x‖ ^ (-γ)) := by
  have hd1 : 1 ≤ d := by omega
  have hd_cast : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hωpos : 0 < sphereArea d := sphereArea_pos hd1
  let c1 : ℝ := farConst d * sphereArea d * ((1 / 2 : ℝ) ^ (1 - γ + d) / (1 - γ + d))
  let c2 : ℝ := farConst d * sphereArea d * ((2 : ℝ) ^ (-γ) / γ)
  let c3 : ℝ := 6 * (2 : ℝ) ^ γ * sphereArea d
  have hfc : 0 ≤ farConst d := farConst_nonneg d
  have hc1_nn : 0 ≤ c1 := by
    have : 0 < 1 - γ + (d : ℝ) := by linarith
    positivity
  have hc2_nn : 0 ≤ c2 := by positivity
  have hc3_nn : 0 ≤ c3 := by positivity
  have hc_nn : 0 ≤ c1 + c2 + c3 := by linarith
  refine ⟨(c1 + c2 + c3).toNNReal, fun x hx => ?_⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let S1 : Set (Space d) := ball (0 : Space d) (‖x‖ / 2)
  let S2 : Set (Space d) := (closedBall (0 : Space d) (2 * ‖x‖))ᶜ
  let S3 : Set (Space d) := {y : Space d | ‖x‖ / 2 < ‖y‖ ∧ ‖y‖ < 2 * ‖x‖}
  have hS3_meas : MeasurableSet S3 :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hae_sph : ∀ᵐ y : Space d ∂volume, ‖y‖ ≠ ‖x‖ / 2 ∧ ‖y‖ ≠ 2 * ‖x‖ :=
    (ae_iff.mpr (by simpa [not_ne_iff] using volume_sphere_eq_zero hd1 (‖x‖ / 2))).and
      (ae_iff.mpr (by simpa [not_ne_iff] using volume_sphere_eq_zero hd1 (2 * ‖x‖)))
  have hdom : ∀ᵐ y : Space d ∂volume,
      majorantKernel d x y * ENNReal.ofReal (‖y‖ ^ (-γ)) ≤
        S1.indicator (fun y => ENNReal.ofReal (farConst d / ‖x‖ ^ (d + 1)) *
          ENNReal.ofReal (‖y‖ ^ (1 - γ))) y +
        S2.indicator (fun y => ENNReal.ofReal (farConst d) *
          ENNReal.ofReal (‖y‖ ^ (-(d : ℝ) - γ))) y +
        S3.indicator (fun y => ENNReal.ofReal (2 ^ γ * ‖x‖ ^ (-γ) * ‖x‖⁻¹) *
          (ENNReal.ofReal (‖x - y‖ ^ (d - 1))⁻¹ +
            ENNReal.ofReal (sphereArea d)⁻¹ *
              ∫⁻ θ : sphere (0 : Space d) 1,
                ENNReal.ofReal (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹
                  ∂(volume : Measure (Space d)).toSphere)) y := by
    filter_upwards [hae_sph] with y ⟨hy1, hy2⟩
    unfold majorantKernel
    split_ifs with h1 h2
    · have hyS1 : y ∈ S1 := by
        simp only [S1, mem_ball_zero_iff]; exact lt_of_le_of_ne h1 hy1
      refine le_trans ?_ (le_trans (le_self_add) (le_self_add))
      rw [indicator_of_mem hyS1]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rcases eq_or_ne y 0 with rfl | hy0
      · simp [Real.zero_rpow (by linarith : 1 - γ ≠ 0)]
      · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hrp : ‖y‖ * ‖y‖ ^ (-γ) = ‖y‖ ^ (1 - γ) := by
          nth_rw 1 [← Real.rpow_one ‖y‖]
          rw [← Real.rpow_add hypos, sub_eq_add_neg]
        have heq : farConst d * ‖y‖ / ‖x‖ ^ (d + 1) * ‖y‖ ^ (-γ) =
            farConst d / ‖x‖ ^ (d + 1) * ‖y‖ ^ (1 - γ) := by
          rw [← hrp]; ring
        exact heq.le
    · have hyS2 : y ∈ S2 := by
        simp only [S2, mem_compl_iff, mem_closedBall_zero_iff, not_le]
        exact lt_of_le_of_ne (by linarith) hy2.symm
      refine le_trans ?_ (le_self_add)
      refine le_trans ?_ (le_add_self)
      rw [indicator_of_mem hyS2]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hfc]
      apply ENNReal.ofReal_le_ofReal
      have hypos : 0 < ‖y‖ := by linarith
      have hrp : (‖y‖ ^ d)⁻¹ * ‖y‖ ^ (-γ) = ‖y‖ ^ (-(d : ℝ) - γ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hypos.le, ← Real.rpow_add hypos, sub_eq_add_neg]
      exact (by rw [div_eq_mul_inv, mul_assoc, hrp] : farConst d / ‖y‖ ^ d * ‖y‖ ^ (-γ) = _).le
    · push Not at h1 h2
      have hyS3 : y ∈ S3 := ⟨h1, by linarith⟩
      refine le_trans ?_ (le_add_self)
      rw [indicator_of_mem hyS3]
      have hy_pow : ‖y‖ ^ (-γ) ≤ 2 ^ γ * ‖x‖ ^ (-γ) := by
        have hle : ‖x‖ / 2 ≤ ‖y‖ := h1.le
        have h1' : ‖y‖ ^ (-γ) ≤ (‖x‖ / 2) ^ (-γ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
        have h2' : (‖x‖ / 2) ^ (-γ) = 2 ^ γ * ‖x‖ ^ (-γ) := by
          rw [div_eq_mul_inv, Real.mul_rpow hr.le (by positivity),
            Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
        linarith
      rw [mul_comm (ENNReal.ofReal ‖x‖⁻¹ * _), ← mul_assoc]
      gcongr
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [inv_nonneg.mpr hr.le]
  have hI1 : ∫⁻ y in S1, ENNReal.ofReal (farConst d / ‖x‖ ^ (d + 1)) *
      ENNReal.ofReal (‖y‖ ^ (1 - γ)) ∂volume =
      ENNReal.ofReal c1 * ENNReal.ofReal (‖x‖ ^ (-γ)) := by
    rw [lintegral_const_mul _ ((measurable_norm.pow_const _).ennreal_ofReal),
      lintegral_ball_rpow hd1 (by linarith : -(d : ℝ) < 1 - γ) (by positivity)]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc1_nn]
    congr 1
    have hsplit : (‖x‖ / 2) ^ (1 - γ + (d : ℝ)) = (1 / 2 : ℝ) ^ (1 - γ + d) * ‖x‖ ^ (1 - γ + d) := by
      rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by positivity) hr.le, one_div]
    have hpowx : ‖x‖ ^ (1 - γ + (d : ℝ)) / ‖x‖ ^ (d + 1) = ‖x‖ ^ (-γ) := by
      rw [← Real.rpow_natCast ‖x‖ (d + 1), ← Real.rpow_sub hr]
      congr 1; push_cast; ring
    simp only [c1]
    rw [hsplit]
    calc
      farConst d / ‖x‖ ^ (d + 1) *
          (sphereArea d * ((1 / 2 : ℝ) ^ (1 - γ + ↑d) * ‖x‖ ^ (1 - γ + ↑d) / (1 - γ + ↑d)))
        = farConst d * sphereArea d * ((1 / 2 : ℝ) ^ (1 - γ + ↑d) / (1 - γ + ↑d)) *
            (‖x‖ ^ (1 - γ + ↑d) / ‖x‖ ^ (d + 1)) := by ring
      _ = _ := by rw [hpowx]
  have hI2 : ∫⁻ y in S2, ENNReal.ofReal (farConst d) *
      ENNReal.ofReal (‖y‖ ^ (-(d : ℝ) - γ)) ∂volume =
      ENNReal.ofReal c2 * ENNReal.ofReal (‖x‖ ^ (-γ)) := by
    rw [lintegral_const_mul _ ((measurable_norm.pow_const _).ennreal_ofReal),
      lintegral_compl_ball_rpow hd1 (by linarith : -(d : ℝ) - γ < -(d : ℝ)) (by positivity)]
    rw [← ENNReal.ofReal_mul hfc, ← ENNReal.ofReal_mul hc2_nn]
    congr 1
    have h1 : -(d : ℝ) - γ + (d : ℝ) = -γ := by ring
    rw [h1, neg_neg, Real.mul_rpow (by positivity) hr.le]
    simp only [c2]; ring
  have hI3 : ∫⁻ y in S3,
      ENNReal.ofReal (2 ^ γ * ‖x‖ ^ (-γ) * ‖x‖⁻¹) *
        (ENNReal.ofReal (‖x - y‖ ^ (d - 1))⁻¹ +
          ENNReal.ofReal (sphereArea d)⁻¹ *
            ∫⁻ θ : sphere (0 : Space d) 1,
              ENNReal.ofReal (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹
                ∂(volume : Measure (Space d)).toSphere) ∂volume ≤
      ENNReal.ofReal c3 * ENNReal.ofReal (‖x‖ ^ (-γ)) := by
    have hsub3 : S3 ⊆ ball (0 : Space d) (2 * ‖x‖) := fun y hy => by
      simp only [mem_ball_zero_iff]; exact hy.2
    refine (lintegral_mono_set hsub3).trans ?_
    have hm_t1 : Measurable (fun y : Space d => ENNReal.ofReal (‖x - y‖ ^ (d - 1))⁻¹) :=
      (((measurable_const.sub measurable_id).norm.pow_const _).inv).ennreal_ofReal
    have hm_t2 : Measurable (fun y : Space d =>
        ∫⁻ θ : sphere (0 : Space d) 1,
          ENNReal.ofReal (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹
            ∂(volume : Measure (Space d)).toSphere) :=
      Measurable.lintegral_prod_right' (ν := (volume : Measure (Space d)).toSphere)
        (f := fun p : Space d × sphere (0 : Space d) 1 =>
          ENNReal.ofReal (‖‖x‖ • (p.2 : Space d) - p.1‖ ^ (d - 1))⁻¹)
        ((((Measurable.const_smul (measurable_subtype_coe.comp measurable_snd) ‖x‖).sub
          measurable_fst).norm.pow_const _).inv).ennreal_ofReal
    have hmeas_b : Measurable (fun y : Space d =>
        ENNReal.ofReal (‖x - y‖ ^ (d - 1))⁻¹ +
          ENNReal.ofReal (sphereArea d)⁻¹ *
            ∫⁻ θ : sphere (0 : Space d) 1,
              ENNReal.ofReal (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹
                ∂(volume : Measure (Space d)).toSphere) :=
      hm_t1.add (measurable_const.mul hm_t2)
    rw [lintegral_const_mul _ hmeas_b, lintegral_add_left hm_t1]
    have hterm1 : ∫⁻ y in ball (0 : Space d) (2 * ‖x‖),
        ENNReal.ofReal (‖x - y‖ ^ (d - 1))⁻¹ ∂volume ≤
        ENNReal.ofReal (sphereArea d * (3 * ‖x‖)) :=
      lintegral_ball_inv_pow_sub_le hd hr rfl
    have hterm2 : ENNReal.ofReal (sphereArea d)⁻¹ *
        ∫⁻ y in ball (0 : Space d) (2 * ‖x‖),
          ∫⁻ θ : sphere (0 : Space d) 1,
            ENNReal.ofReal (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹
              ∂(volume : Measure (Space d)).toSphere ∂volume ≤
        ENNReal.ofReal (sphereArea d * (3 * ‖x‖)) := by
      rw [lintegral_lintegral_swap]
      · have hle_θ : ∀ θ : sphere (0 : Space d) 1,
            ∫⁻ y in ball (0 : Space d) (2 * ‖x‖),
              ENNReal.ofReal (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹ ∂volume ≤
            ENNReal.ofReal (sphereArea d * (3 * ‖x‖)) := by
          intro θ
          apply lintegral_ball_inv_pow_sub_le hd hr
          rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
        calc
          ENNReal.ofReal (sphereArea d)⁻¹ *
              ∫⁻ θ : sphere (0 : Space d) 1,
                ∫⁻ y in ball (0 : Space d) (2 * ‖x‖),
                  ENNReal.ofReal (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹ ∂volume
                ∂(volume : Measure (Space d)).toSphere
            ≤ ENNReal.ofReal (sphereArea d)⁻¹ *
                ∫⁻ _θ : sphere (0 : Space d) 1, ENNReal.ofReal (sphereArea d * (3 * ‖x‖))
                  ∂(volume : Measure (Space d)).toSphere := by
              gcongr with θ; exact hle_θ θ
          _ = ENNReal.ofReal (sphereArea d)⁻¹ *
                (ENNReal.ofReal (sphereArea d) * ENNReal.ofReal (sphereArea d * (3 * ‖x‖))) := by
              rw [lintegral_const, toSphere_univ_eq]; ring
          _ = ENNReal.ofReal (sphereArea d * (3 * ‖x‖)) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hωpos.le),
                inv_mul_cancel₀ hωpos.ne', ENNReal.ofReal_one, one_mul]
      · exact ((((Measurable.const_smul (measurable_subtype_coe.comp measurable_snd) ‖x‖).sub
          measurable_fst).norm.pow_const _).inv).ennreal_ofReal.aemeasurable
    have hsum_le :
        (∫⁻ y in ball (0 : Space d) (2 * ‖x‖), ENNReal.ofReal (‖x - y‖ ^ (d - 1))⁻¹ ∂volume) +
        (∫⁻ y in ball (0 : Space d) (2 * ‖x‖),
          ENNReal.ofReal (sphereArea d)⁻¹ *
            ∫⁻ θ : sphere (0 : Space d) 1,
              ENNReal.ofReal (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹
                ∂(volume : Measure (Space d)).toSphere ∂volume) ≤
        ENNReal.ofReal (2 * sphereArea d * (3 * ‖x‖)) := by
      rw [lintegral_const_mul _ hm_t2]
      calc
        _ ≤ ENNReal.ofReal (sphereArea d * (3 * ‖x‖)) + ENNReal.ofReal (sphereArea d * (3 * ‖x‖)) :=
            add_le_add hterm1 hterm2
        _ = ENNReal.ofReal (2 * sphereArea d * (3 * ‖x‖)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    calc
      ENNReal.ofReal (2 ^ γ * ‖x‖ ^ (-γ) * ‖x‖⁻¹) * _
        ≤ ENNReal.ofReal (2 ^ γ * ‖x‖ ^ (-γ) * ‖x‖⁻¹) * ENNReal.ofReal (2 * sphereArea d * (3 * ‖x‖)) := by
          gcongr
      _ = ENNReal.ofReal c3 * ENNReal.ofReal (‖x‖ ^ (-γ)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; simp only [c3]; field_simp; ring
  have hm1 : Measurable (S1.indicator (fun y : Space d =>
      ENNReal.ofReal (farConst d / ‖x‖ ^ (d + 1)) * ENNReal.ofReal (‖y‖ ^ (1 - γ)))) :=
    (measurable_const.mul ((measurable_norm.pow_const _).ennreal_ofReal)).indicator measurableSet_ball
  have hm2 : Measurable (S2.indicator (fun y : Space d =>
      ENNReal.ofReal (farConst d) * ENNReal.ofReal (‖y‖ ^ (-(d : ℝ) - γ)))) :=
    (measurable_const.mul ((measurable_norm.pow_const _).ennreal_ofReal)).indicator
      measurableSet_closedBall.compl
  have hm12 : Measurable (fun y : Space d =>
      S1.indicator (fun y : Space d =>
        ENNReal.ofReal (farConst d / ‖x‖ ^ (d + 1)) * ENNReal.ofReal (‖y‖ ^ (1 - γ))) y +
      S2.indicator (fun y : Space d =>
        ENNReal.ofReal (farConst d) * ENNReal.ofReal (‖y‖ ^ (-(d : ℝ) - γ))) y) :=
    hm1.add hm2
  refine (lintegral_mono_ae hdom).trans ?_
  rw [lintegral_add_left hm12, lintegral_add_left hm1,
    lintegral_indicator measurableSet_ball, lintegral_indicator measurableSet_closedBall.compl,
    lintegral_indicator hS3_meas, hI1, hI2]
  calc
    ENNReal.ofReal c1 * ENNReal.ofReal (‖x‖ ^ (-γ)) +
        ENNReal.ofReal c2 * ENNReal.ofReal (‖x‖ ^ (-γ)) + _
      ≤ ENNReal.ofReal c1 * ENNReal.ofReal (‖x‖ ^ (-γ)) +
          ENNReal.ofReal c2 * ENNReal.ofReal (‖x‖ ^ (-γ)) +
          ENNReal.ofReal c3 * ENNReal.ofReal (‖x‖ ^ (-γ)) := by gcongr
    _ = (ENNReal.ofReal c1 + ENNReal.ofReal c2 + ENNReal.ofReal c3) *
          ENNReal.ofReal (‖x‖ ^ (-γ)) := by ring
    _ = ((c1 + c2 + c3).toNNReal : ℝ≥0∞) * ENNReal.ofReal (‖x‖ ^ (-γ)) := by
        rw [← ENNReal.ofReal_add hc1_nn hc2_nn,
          ← ENNReal.ofReal_add (add_nonneg hc1_nn hc2_nn) hc3_nn]
        rfl

lemma lintegral_majorantKernel_left {d : ℕ} (hd : 3 ≤ d) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ B₂ : ℝ≥0, ∀ y : Space d, y ≠ 0 →
      ∫⁻ x : Space d, majorantKernel d x y * ENNReal.ofReal (‖x‖ ^ (-γ)) ∂volume ≤
        (B₂ : ℝ≥0∞) * ENNReal.ofReal (‖y‖ ^ (-γ)) := by
  have hd1 : 1 ≤ d := by omega
  have hd_cast : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hωpos : 0 < sphereArea d := sphereArea_pos hd1
  let c1 : ℝ := farConst d * sphereArea d * ((2 : ℝ) ^ (-(1 + γ)) / (1 + γ))
  let c2 : ℝ := farConst d * sphereArea d * ((1 / 2 : ℝ) ^ (-γ + d) / (-γ + d))
  let c3 : ℝ := 6 * (2 : ℝ) ^ (1 + γ) * sphereArea d
  have hfc : 0 ≤ farConst d := farConst_nonneg d
  have hc1_nn : 0 ≤ c1 := by positivity
  have hc2_nn : 0 ≤ c2 := by
    have : 0 < -γ + (d : ℝ) := by linarith
    positivity
  have hc3_nn : 0 ≤ c3 := by positivity
  have hc_nn : 0 ≤ c1 + c2 + c3 := by linarith
  refine ⟨(c1 + c2 + c3).toNNReal, fun y hy => ?_⟩
  have hρ : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let S1 : Set (Space d) := (closedBall (0 : Space d) (2 * ‖y‖))ᶜ
  let S2 : Set (Space d) := ball (0 : Space d) (‖y‖ / 2)
  let S3 : Set (Space d) := {x : Space d | ‖y‖ / 2 < ‖x‖ ∧ ‖x‖ < 2 * ‖y‖}
  have hS3_meas : MeasurableSet S3 :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hae_sph : ∀ᵐ x : Space d ∂volume, ‖x‖ ≠ 2 * ‖y‖ ∧ ‖x‖ ≠ ‖y‖ / 2 :=
    (ae_iff.mpr (by simpa [not_ne_iff] using volume_sphere_eq_zero hd1 (2 * ‖y‖))).and
      (ae_iff.mpr (by simpa [not_ne_iff] using volume_sphere_eq_zero hd1 (‖y‖ / 2)))
  have hdom : ∀ᵐ x : Space d ∂volume,
      majorantKernel d x y * ENNReal.ofReal (‖x‖ ^ (-γ)) ≤
        S1.indicator (fun x => ENNReal.ofReal (farConst d * ‖y‖) *
          ENNReal.ofReal (‖x‖ ^ (-(d + 1 : ℝ) - γ))) x +
        S2.indicator (fun x => ENNReal.ofReal (farConst d / ‖y‖ ^ d) *
          ENNReal.ofReal (‖x‖ ^ (-γ))) x +
        S3.indicator (fun x => ENNReal.ofReal (2 ^ (1 + γ) * ‖y‖ ^ (-(1 + γ))) *
          (ENNReal.ofReal (‖x - y‖ ^ (d - 1))⁻¹ +
            ENNReal.ofReal (sphereArea d)⁻¹ *
              ∫⁻ θ : sphere (0 : Space d) 1,
                ENNReal.ofReal (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹
                  ∂(volume : Measure (Space d)).toSphere)) x := by
    filter_upwards [hae_sph] with x ⟨hx1, hx2⟩
    unfold majorantKernel
    split_ifs with h1 h2
    · have hxS1 : x ∈ S1 := by
        simp only [S1, mem_compl_iff, mem_closedBall_zero_iff, not_le]
        exact lt_of_le_of_ne (by linarith) hx1.symm
      refine le_trans ?_ (le_trans (le_self_add) (le_self_add))
      rw [indicator_of_mem hxS1]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hxpos : 0 < ‖x‖ := by linarith
      have hrp : (‖x‖ ^ (d + 1))⁻¹ * ‖x‖ ^ (-γ) = ‖x‖ ^ (-(d + 1 : ℝ) - γ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hxpos.le, ← Real.rpow_add hxpos]
        congr 1; push_cast; ring
      exact (by rw [div_eq_mul_inv, mul_assoc, hrp] : farConst d * ‖y‖ / ‖x‖ ^ (d + 1) * ‖x‖ ^ (-γ) = _).le
    · have hxS2 : x ∈ S2 := by
        simp only [S2, mem_ball_zero_iff]; exact lt_of_le_of_ne h2 hx2
      refine le_trans ?_ (le_self_add)
      refine le_trans ?_ (le_add_self)
      rw [indicator_of_mem hxS2]
    · push Not at h1 h2
      have hxS3 : x ∈ S3 := ⟨h2, by linarith⟩
      refine le_trans ?_ (le_add_self)
      rw [indicator_of_mem hxS3]
      have hxpos : 0 < ‖x‖ := by linarith
      have hx_pow : ‖x‖ ^ (-γ) * ‖x‖⁻¹ ≤ 2 ^ (1 + γ) * ‖y‖ ^ (-(1 + γ)) := by
        have h1' : ‖x‖ ^ (-γ) * ‖x‖⁻¹ = ‖x‖ ^ (-(1 + γ)) := by
          rw [← Real.rpow_neg_one ‖x‖, ← Real.rpow_add hxpos]; congr 1; ring
        have h2' : ‖x‖ ^ (-(1 + γ)) ≤ (‖y‖ / 2) ^ (-(1 + γ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h2.le (by linarith)
        have h3' : (‖y‖ / 2) ^ (-(1 + γ)) = 2 ^ (1 + γ) * ‖y‖ ^ (-(1 + γ)) := by
          rw [div_eq_mul_inv, Real.mul_rpow hρ.le (by positivity),
            Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
        linarith
      rw [mul_comm (ENNReal.ofReal ‖x‖⁻¹ * _), ← mul_assoc]
      gcongr
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hxpos.le _)]
      exact ENNReal.ofReal_le_ofReal hx_pow
  have hI1 : ∫⁻ x in S1, ENNReal.ofReal (farConst d * ‖y‖) *
      ENNReal.ofReal (‖x‖ ^ (-(d + 1 : ℝ) - γ)) ∂volume =
      ENNReal.ofReal c1 * ENNReal.ofReal (‖y‖ ^ (-γ)) := by
    rw [lintegral_const_mul _ ((measurable_norm.pow_const _).ennreal_ofReal),
      lintegral_compl_ball_rpow hd1 (by linarith : -(d + 1 : ℝ) - γ < -(d : ℝ)) (by positivity)]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc1_nn]
    congr 1
    have h1 : -(d + 1 : ℝ) - γ + (d : ℝ) = -(1 + γ) := by ring
    rw [h1, neg_neg, Real.mul_rpow (by positivity) hρ.le]
    have hpowy : ‖y‖ * ‖y‖ ^ (-(1 + γ)) = ‖y‖ ^ (-γ) := by
      nth_rw 1 [← Real.rpow_one ‖y‖]
      rw [← Real.rpow_add hρ]; congr 1; ring
    simp only [c1]
    calc
      farConst d * ‖y‖ * (sphereArea d * (2 ^ (-(1 + γ)) * ‖y‖ ^ (-(1 + γ)) / (1 + γ)))
        = farConst d * sphereArea d * (2 ^ (-(1 + γ)) / (1 + γ)) * (‖y‖ * ‖y‖ ^ (-(1 + γ))) := by ring
      _ = _ := by rw [hpowy]
  have hI2 : ∫⁻ x in S2, ENNReal.ofReal (farConst d / ‖y‖ ^ d) *
      ENNReal.ofReal (‖x‖ ^ (-γ)) ∂volume =
      ENNReal.ofReal c2 * ENNReal.ofReal (‖y‖ ^ (-γ)) := by
    rw [lintegral_const_mul _ ((measurable_norm.pow_const _).ennreal_ofReal),
      lintegral_ball_rpow hd1 (by linarith : -(d : ℝ) < -γ) (by positivity)]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc2_nn]
    congr 1
    have hsplit : (‖y‖ / 2) ^ (-γ + (d : ℝ)) = (1 / 2 : ℝ) ^ (-γ + d) * ‖y‖ ^ (-γ + d) := by
      rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by positivity) hρ.le, one_div]
    have hpowy : ‖y‖ ^ (-γ + (d : ℝ)) / ‖y‖ ^ d = ‖y‖ ^ (-γ) := by
      rw [← Real.rpow_natCast ‖y‖ d, ← Real.rpow_sub hρ]; congr 1; ring
    simp only [c2]
    rw [hsplit]
    calc
      farConst d / ‖y‖ ^ d * (sphereArea d * ((1 / 2 : ℝ) ^ (-γ + ↑d) * ‖y‖ ^ (-γ + ↑d) / (-γ + ↑d)))
        = farConst d * sphereArea d * ((1 / 2 : ℝ) ^ (-γ + ↑d) / (-γ + ↑d)) *
            (‖y‖ ^ (-γ + ↑d) / ‖y‖ ^ d) := by ring
      _ = _ := by rw [hpowy]
  have hI3 : ∫⁻ x in S3,
      ENNReal.ofReal (2 ^ (1 + γ) * ‖y‖ ^ (-(1 + γ))) *
        (ENNReal.ofReal (‖x - y‖ ^ (d - 1))⁻¹ +
          ENNReal.ofReal (sphereArea d)⁻¹ *
            ∫⁻ θ : sphere (0 : Space d) 1,
              ENNReal.ofReal (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹
                ∂(volume : Measure (Space d)).toSphere) ∂volume ≤
      ENNReal.ofReal c3 * ENNReal.ofReal (‖y‖ ^ (-γ)) := by
    have hsub3 : S3 ⊆ ball (0 : Space d) (2 * ‖y‖) := fun x hx => by
      simp only [mem_ball_zero_iff]; exact hx.2
    refine (lintegral_mono_set hsub3).trans ?_
    have hm_t1 : Measurable (fun x : Space d => ENNReal.ofReal (‖x - y‖ ^ (d - 1))⁻¹) :=
      (((measurable_id.sub measurable_const).norm.pow_const _).inv).ennreal_ofReal
    have hm_t2 : Measurable (fun x : Space d =>
        ∫⁻ θ : sphere (0 : Space d) 1,
          ENNReal.ofReal (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹
            ∂(volume : Measure (Space d)).toSphere) :=
      Measurable.lintegral_prod_right' (ν := (volume : Measure (Space d)).toSphere)
        (f := fun p : Space d × sphere (0 : Space d) 1 =>
          ENNReal.ofReal (‖‖p.1‖ • (p.2 : Space d) - y‖ ^ (d - 1))⁻¹)
        (((((measurable_norm.comp measurable_fst).smul
          (measurable_subtype_coe.comp measurable_snd)).sub measurable_const).norm.pow_const _).inv).ennreal_ofReal
    have hmeas_b : Measurable (fun x : Space d =>
        ENNReal.ofReal (‖x - y‖ ^ (d - 1))⁻¹ +
          ENNReal.ofReal (sphereArea d)⁻¹ *
            ∫⁻ θ : sphere (0 : Space d) 1,
              ENNReal.ofReal (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹
                ∂(volume : Measure (Space d)).toSphere) :=
      hm_t1.add (measurable_const.mul hm_t2)
    rw [lintegral_const_mul _ hmeas_b, lintegral_add_left hm_t1]
    have hterm1 : ∫⁻ x in ball (0 : Space d) (2 * ‖y‖),
        ENNReal.ofReal (‖x - y‖ ^ (d - 1))⁻¹ ∂volume ≤
        ENNReal.ofReal (sphereArea d * (3 * ‖y‖)) := by
      have heq : (fun x : Space d => ENNReal.ofReal (‖x - y‖ ^ (d - 1))⁻¹) =
          fun x => ENNReal.ofReal (‖y - x‖ ^ (d - 1))⁻¹ := by
        ext x; rw [norm_sub_rev]
      rw [heq]
      exact lintegral_ball_inv_pow_sub_le hd hρ rfl
    have hterm2_eq : ∫⁻ x in ball (0 : Space d) (2 * ‖y‖),
        ENNReal.ofReal (sphereArea d)⁻¹ *
          ∫⁻ θ : sphere (0 : Space d) 1,
            ENNReal.ofReal (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹
              ∂(volume : Measure (Space d)).toSphere ∂volume =
        ∫⁻ x in ball (0 : Space d) (2 * ‖y‖), ENNReal.ofReal (‖x - y‖ ^ (d - 1))⁻¹ ∂volume := by
      let w : ℝ → ℝ≥0∞ := (Iio (2 * ‖y‖)).indicator (fun _ => 1)
      let G : Space d → ℝ≥0∞ := fun x => ENNReal.ofReal (‖x - y‖ ^ (d - 1))⁻¹
      have hw : Measurable w := measurable_const.indicator measurableSet_Iio
      have hG : Measurable G :=
        (((measurable_id.sub measurable_const).norm.pow_const _).inv).ennreal_ofReal
      have havg := lintegral_spherical_average hd1 hw hG
      rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
      have hL : (fun x : Space d => (ball (0 : Space d) (2 * ‖y‖)).indicator
          (fun x => ENNReal.ofReal (sphereArea d)⁻¹ *
            ∫⁻ θ : sphere (0 : Space d) 1,
              ENNReal.ofReal (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹
                ∂(volume : Measure (Space d)).toSphere) x) =
          fun x => w ‖x‖ * ((ENNReal.ofReal (sphereArea d))⁻¹ *
            ∫⁻ θ : sphere (0 : Space d) 1, G (‖x‖ • (θ : Space d))
              ∂(volume : Measure (Space d)).toSphere) := by
        ext x
        by_cases hx : ‖x‖ < 2 * ‖y‖
        · simp [w, G, hx, ENNReal.ofReal_inv_of_pos hωpos]
        · simp [w, G, hx]
      have hR : (fun x : Space d => (ball (0 : Space d) (2 * ‖y‖)).indicator
          (fun x => ENNReal.ofReal (‖x - y‖ ^ (d - 1))⁻¹) x) =
          fun x => w ‖x‖ * G x := by
        ext x
        by_cases hx : ‖x‖ < 2 * ‖y‖ <;> simp [w, G, hx]
      rw [hL, hR, havg]
    have hsum_le :
        (∫⁻ x in ball (0 : Space d) (2 * ‖y‖), ENNReal.ofReal (‖x - y‖ ^ (d - 1))⁻¹ ∂volume) +
        (∫⁻ x in ball (0 : Space d) (2 * ‖y‖),
          ENNReal.ofReal (sphereArea d)⁻¹ *
            ∫⁻ θ : sphere (0 : Space d) 1,
              ENNReal.ofReal (‖‖x‖ • (θ : Space d) - y‖ ^ (d - 1))⁻¹
                ∂(volume : Measure (Space d)).toSphere ∂volume) ≤
        ENNReal.ofReal (2 * sphereArea d * (3 * ‖y‖)) := by
      rw [hterm2_eq]
      calc
        _ ≤ ENNReal.ofReal (sphereArea d * (3 * ‖y‖)) + ENNReal.ofReal (sphereArea d * (3 * ‖y‖)) :=
            add_le_add hterm1 hterm1
        _ = ENNReal.ofReal (2 * sphereArea d * (3 * ‖y‖)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    calc
      ENNReal.ofReal (2 ^ (1 + γ) * ‖y‖ ^ (-(1 + γ))) * _
        ≤ ENNReal.ofReal (2 ^ (1 + γ) * ‖y‖ ^ (-(1 + γ))) * ENNReal.ofReal (2 * sphereArea d * (3 * ‖y‖)) := by
          gcongr
      _ = ENNReal.ofReal c3 * ENNReal.ofReal (‖y‖ ^ (-γ)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpowy : ‖y‖ ^ (-(1 + γ)) * ‖y‖ = ‖y‖ ^ (-γ) := by
            nth_rw 2 [← Real.rpow_one ‖y‖]
            rw [← Real.rpow_add hρ]; congr 1; ring
          simp only [c3]
          calc
            2 ^ (1 + γ) * ‖y‖ ^ (-(1 + γ)) * (2 * sphereArea d * (3 * ‖y‖))
              = 6 * 2 ^ (1 + γ) * sphereArea d * (‖y‖ ^ (-(1 + γ)) * ‖y‖) := by ring
            _ = _ := by rw [hpowy]
  have hm1 : Measurable (S1.indicator (fun x : Space d =>
      ENNReal.ofReal (farConst d * ‖y‖) * ENNReal.ofReal (‖x‖ ^ (-(d + 1 : ℝ) - γ)))) :=
    (measurable_const.mul ((measurable_norm.pow_const _).ennreal_ofReal)).indicator
      measurableSet_closedBall.compl
  have hm2 : Measurable (S2.indicator (fun x : Space d =>
      ENNReal.ofReal (farConst d / ‖y‖ ^ d) * ENNReal.ofReal (‖x‖ ^ (-γ)))) :=
    (measurable_const.mul ((measurable_norm.pow_const _).ennreal_ofReal)).indicator measurableSet_ball
  have hm12 : Measurable (fun x : Space d =>
      S1.indicator (fun x : Space d =>
        ENNReal.ofReal (farConst d * ‖y‖) * ENNReal.ofReal (‖x‖ ^ (-(d + 1 : ℝ) - γ))) x +
      S2.indicator (fun x : Space d =>
        ENNReal.ofReal (farConst d / ‖y‖ ^ d) * ENNReal.ofReal (‖x‖ ^ (-γ))) x) :=
    hm1.add hm2
  refine (lintegral_mono_ae hdom).trans ?_
  rw [lintegral_add_left hm12, lintegral_add_left hm1,
    lintegral_indicator measurableSet_closedBall.compl, lintegral_indicator measurableSet_ball,
    lintegral_indicator hS3_meas, hI1, hI2]
  calc
    ENNReal.ofReal c1 * ENNReal.ofReal (‖y‖ ^ (-γ)) +
        ENNReal.ofReal c2 * ENNReal.ofReal (‖y‖ ^ (-γ)) + _
      ≤ ENNReal.ofReal c1 * ENNReal.ofReal (‖y‖ ^ (-γ)) +
          ENNReal.ofReal c2 * ENNReal.ofReal (‖y‖ ^ (-γ)) +
          ENNReal.ofReal c3 * ENNReal.ofReal (‖y‖ ^ (-γ)) := by gcongr
    _ = (ENNReal.ofReal c1 + ENNReal.ofReal c2 + ENNReal.ofReal c3) *
          ENNReal.ofReal (‖y‖ ^ (-γ)) := by ring
    _ = ((c1 + c2 + c3).toNNReal : ℝ≥0∞) * ENNReal.ofReal (‖y‖ ^ (-γ)) := by
        rw [← ENNReal.ofReal_add hc1_nn hc2_nn,
          ← ENNReal.ofReal_add (add_nonneg hc1_nn hc2_nn) hc3_nn]
        rfl

lemma hardy_lp_of_lt_top {d : ℕ} (hd : 3 ≤ d) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p < ⊤) :
    ∃ C : ℝ≥0, ∀ u : SchwartzMap (Space d) ℂ, ZeroSphericalMean u →
      eLpNorm (fun x : Space d => u x / (‖x‖ : ℂ)) p volume ≤
        (C : ℝ≥0∞) * eLpNorm (absNabla u) p volume := by
  have hd1 : 1 ≤ d := by omega
  have : Nontrivial (Space d) := nontrivial_space hd1
  have hae_ne0 : ∀ᵐ x : Space d ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  rcases eq_or_lt_of_le hp1 with rfl | hp_gt
  · obtain ⟨B₂, hB₂⟩ := lintegral_majorantKernel_left hd (γ := 0) le_rfl zero_lt_one
    refine ⟨(rieszConst d).toNNReal * B₂, fun u hu => ?_⟩
    rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_one_eq_lintegral_enorm]
    have hm_outer : Measurable (fun x : Space d =>
        ∫⁻ y : Space d, majorantKernel d x y * ‖absNabla u y‖ₑ ∂volume) :=
      ((measurable_majorantKernel d).mul
        ((continuous_absNabla u).measurable.enorm.comp measurable_snd)).lintegral_prod_right'
    have hstep1 : ∫⁻ x : Space d, ‖u x / (‖x‖ : ℂ)‖ₑ ∂volume ≤
        ENNReal.ofReal (rieszConst d) *
          ∫⁻ x : Space d, ∫⁻ y : Space d, majorantKernel d x y * ‖absNabla u y‖ₑ ∂volume ∂volume := by
      rw [← lintegral_const_mul _ hm_outer]
      refine lintegral_mono_ae ?_
      filter_upwards [hae_ne0] with x hx
      exact enorm_div_norm_le_lintegral_majorant hd u hu hx
    refine hstep1.trans ?_
    rw [lintegral_lintegral_swap
      (((measurable_majorantKernel d).mul
        ((continuous_absNabla u).measurable.enorm.comp measurable_snd)).aemeasurable)]
    have hinner : ∫⁻ y : Space d, ∫⁻ x : Space d, majorantKernel d x y * ‖absNabla u y‖ₑ ∂volume ∂volume ≤
        (B₂ : ℝ≥0∞) * ∫⁻ y : Space d, ‖absNabla u y‖ₑ ∂volume := by
      rw [← lintegral_const_mul _ (continuous_absNabla u).measurable.enorm]
      refine lintegral_mono_ae ?_
      filter_upwards [hae_ne0] with y hy
      have hm_x : Measurable (fun x : Space d => majorantKernel d x y) :=
        measurable_majorantKernel_left d y
      rw [lintegral_mul_const _ hm_x]
      have hB := hB₂ y hy
      simp only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one] at hB
      gcongr
    calc
      ENNReal.ofReal (rieszConst d) * _
        ≤ ENNReal.ofReal (rieszConst d) * ((B₂ : ℝ≥0∞) * ∫⁻ y : Space d, ‖absNabla u y‖ₑ ∂volume) := by
          gcongr
      _ = (((rieszConst d).toNNReal * B₂ : ℝ≥0) : ℝ≥0∞) * ∫⁻ y : Space d, ‖absNabla u y‖ₑ ∂volume := by
          rw [ENNReal.coe_mul, mul_assoc]; rfl
  · have hp0 : p ≠ 0 := (zero_lt_one.trans hp_gt).ne'
    let p₀ : ℝ := p.toReal
    have hp₀_gt : 1 < p₀ := by
      have h1 : (1 : ℝ≥0∞).toReal < p.toReal :=
        ENNReal.toReal_strict_mono hptop.ne hp_gt
      simpa using h1
    have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀_gt
    let q₀ : ℝ := p₀ / (p₀ - 1)
    have hq₀_gt : 1 < q₀ := by
      simp only [q₀]; rw [one_lt_div (by linarith)]; linarith
    have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀_gt
    have hpq : p₀.HolderConjugate q₀ := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp₀_gt, ?_⟩
      simp only [q₀]
      have hne : p₀ - 1 ≠ 0 := by linarith
      field_simp; ring
    let β : ℝ := 1 / (p₀ * q₀)
    let γ₁ : ℝ := 1 / p₀
    let γ₂ : ℝ := 1 / q₀
    have hγ₁ : 0 < γ₁ ∧ γ₁ < 1 := ⟨by positivity, by simp only [γ₁]; rw [div_lt_one hp₀_pos]; exact hp₀_gt⟩
    have hγ₂ : 0 ≤ γ₂ ∧ γ₂ < 1 := ⟨by positivity, by simp only [γ₂]; rw [div_lt_one hq₀_pos]; exact hq₀_gt⟩
    obtain ⟨B₁, hB₁⟩ := lintegral_majorantKernel_right hd hγ₁.1 hγ₁.2
    obtain ⟨B₂, hB₂⟩ := lintegral_majorantKernel_left hd hγ₂.1 hγ₂.2
    let C_real : ℝ := rieszConst d * (B₁ : ℝ) ^ (1 / q₀) * (B₂ : ℝ) ^ (1 / p₀)
    refine ⟨C_real.toNNReal, fun u hu => ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop.ne,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop.ne]
    change (∫⁻ x : Space d, ‖u x / (‖x‖ : ℂ)‖ₑ ^ p₀ ∂volume) ^ (1 / p₀) ≤ _
    have hpow_inner : ∀ x : Space d, x ≠ 0 →
        (∫⁻ y : Space d, majorantKernel d x y * ‖absNabla u y‖ₑ ∂volume) ^ p₀ ≤
          ((B₁ : ℝ≥0∞) ^ (p₀ / q₀) * ENNReal.ofReal (‖x‖ ^ (-γ₂))) *
            ∫⁻ y : Space d,
              majorantKernel d x y * ENNReal.ofReal (‖y‖ ^ γ₂) * ‖absNabla u y‖ₑ ^ p₀ ∂volume := by
      intro x hx
      let f1 : Space d → ℝ≥0∞ := fun y =>
        majorantKernel d x y ^ (1 / p₀) * ENNReal.ofReal (‖y‖ ^ β) * ‖absNabla u y‖ₑ
      let f2 : Space d → ℝ≥0∞ := fun y =>
        majorantKernel d x y ^ (1 / q₀) * ENNReal.ofReal (‖y‖ ^ (-β))
      have hfac : ∀ᵐ y : Space d ∂volume,
          majorantKernel d x y * ‖absNabla u y‖ₑ = f1 y * f2 y := by
        filter_upwards [hae_ne0] with y hy
        have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        have hker : majorantKernel d x y ^ (1 / p₀) * majorantKernel d x y ^ (1 / q₀) =
            majorantKernel d x y := by
          have hadd := ENNReal.rpow_add_of_nonneg (x := majorantKernel d x y)
            (1 / p₀) (1 / q₀) (by positivity) (by positivity)
          rw [← hadd, one_div, one_div, hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
        have hy1 : ENNReal.ofReal (‖y‖ ^ β) * ENNReal.ofReal (‖y‖ ^ (-β)) = 1 := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hypos.le _), ← Real.rpow_add hypos,
            add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
        simp only [f1, f2]
        calc
          majorantKernel d x y * ‖absNabla u y‖ₑ
            = (majorantKernel d x y ^ (1 / p₀) * majorantKernel d x y ^ (1 / q₀)) * 1 *
                ‖absNabla u y‖ₑ := by rw [hker, mul_one]
          _ = (majorantKernel d x y ^ (1 / p₀) * ENNReal.ofReal (‖y‖ ^ β) * ‖absNabla u y‖ₑ) *
                (majorantKernel d x y ^ (1 / q₀) * ENNReal.ofReal (‖y‖ ^ (-β))) := by
              rw [← hy1]; ring
      have hf1_m : AEMeasurable f1 volume :=
        (((measurable_majorantKernel_right d x).pow_const _).mul
          ((measurable_norm.pow_const _).ennreal_ofReal)).mul
            (continuous_absNabla u).measurable.enorm |>.aemeasurable
      have hf2_m : AEMeasurable f2 volume :=
        ((measurable_majorantKernel_right d x).pow_const _).mul
          ((measurable_norm.pow_const _).ennreal_ofReal) |>.aemeasurable
      have hhold : ∫⁻ y : Space d, majorantKernel d x y * ‖absNabla u y‖ₑ ∂volume ≤
          (∫⁻ y : Space d, f1 y ^ p₀ ∂volume) ^ (1 / p₀) *
            (∫⁻ y : Space d, f2 y ^ q₀ ∂volume) ^ (1 / q₀) := by
        rw [lintegral_congr_ae hfac]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf1_m hf2_m
      have hf1_pow : ∀ᵐ y : Space d ∂volume,
          f1 y ^ p₀ = majorantKernel d x y * ENNReal.ofReal (‖y‖ ^ γ₂) * ‖absNabla u y‖ₑ ^ p₀ := by
        filter_upwards [hae_ne0] with y hy
        have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        simp only [f1]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le,
          ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp₀_pos.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hypos.le _) hp₀_pos.le,
          ← Real.rpow_mul hypos.le]
        have hbp : β * p₀ = γ₂ := by simp only [β, γ₂]; field_simp
        rw [hbp]
      have hf2_pow : ∀ᵐ y : Space d ∂volume,
          f2 y ^ q₀ = majorantKernel d x y * ENNReal.ofReal (‖y‖ ^ (-γ₁)) := by
        filter_upwards [hae_ne0] with y hy
        have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        simp only [f2]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq₀_pos.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hq₀_pos.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hypos.le _) hq₀_pos.le,
          ← Real.rpow_mul hypos.le]
        have hbq : -β * q₀ = -γ₁ := by simp only [β, γ₁]; field_simp
        rw [hbq]
      have hhold' : ∫⁻ y : Space d, majorantKernel d x y * ‖absNabla u y‖ₑ ∂volume ≤
          (∫⁻ y : Space d, majorantKernel d x y * ENNReal.ofReal (‖y‖ ^ γ₂) * ‖absNabla u y‖ₑ ^ p₀ ∂volume) ^ (1 / p₀) *
            ((B₁ : ℝ≥0∞) * ENNReal.ofReal (‖x‖ ^ (-γ₁))) ^ (1 / q₀) := by
        refine hhold.trans ?_
        rw [lintegral_congr_ae hf1_pow, lintegral_congr_ae hf2_pow]
        gcongr
        exact hB₁ x hx
      calc
        (∫⁻ y : Space d, majorantKernel d x y * ‖absNabla u y‖ₑ ∂volume) ^ p₀
          ≤ ((∫⁻ y : Space d, majorantKernel d x y * ENNReal.ofReal (‖y‖ ^ γ₂) * ‖absNabla u y‖ₑ ^ p₀ ∂volume) ^ (1 / p₀) *
              ((B₁ : ℝ≥0∞) * ENNReal.ofReal (‖x‖ ^ (-γ₁))) ^ (1 / q₀)) ^ p₀ :=
            ENNReal.rpow_le_rpow hhold' hp₀_pos.le
        _ = (∫⁻ y : Space d, majorantKernel d x y * ENNReal.ofReal (‖y‖ ^ γ₂) * ‖absNabla u y‖ₑ ^ p₀ ∂volume) *
              ((B₁ : ℝ≥0∞) ^ (p₀ / q₀) * ENNReal.ofReal (‖x‖ ^ (-γ₂))) := by
            have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le,
              ← ENNReal.rpow_mul, one_div_mul_cancel hp₀_pos.ne', ENNReal.rpow_one,
              ← ENNReal.rpow_mul, one_div_mul_eq_div,
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hxpos.le _) (by positivity),
              ← Real.rpow_mul hxpos.le]
            have hγ : -γ₁ * (p₀ / q₀) = -γ₂ := by simp only [γ₁, γ₂]; field_simp
            rw [hγ]
        _ = ((B₁ : ℝ≥0∞) ^ (p₀ / q₀) * ENNReal.ofReal (‖x‖ ^ (-γ₂))) *
              ∫⁻ y : Space d, majorantKernel d x y * ENNReal.ofReal (‖y‖ ^ γ₂) * ‖absNabla u y‖ₑ ^ p₀ ∂volume :=
            mul_comm _ _
    have hmain_p : ∫⁻ x : Space d, ‖u x / (‖x‖ : ℂ)‖ₑ ^ p₀ ∂volume ≤
        (ENNReal.ofReal (rieszConst d) ^ p₀ * (B₁ : ℝ≥0∞) ^ (p₀ / q₀) * (B₂ : ℝ≥0∞)) *
          ∫⁻ y : Space d, ‖absNabla u y‖ₑ ^ p₀ ∂volume := by
      have hm_int : Measurable (fun p : Space d × Space d =>
          (majorantKernel d p.1 p.2 * ENNReal.ofReal (‖p.1‖ ^ (-γ₂))) *
            (ENNReal.ofReal (‖p.2‖ ^ γ₂) * ‖absNabla u p.2‖ₑ ^ p₀)) :=
        ((measurable_majorantKernel d).mul
          (((measurable_norm.comp measurable_fst).pow_const _).ennreal_ofReal)).mul
          ((((measurable_norm.comp measurable_snd).pow_const _).ennreal_ofReal).mul
            (((continuous_absNabla u).measurable.enorm.comp measurable_snd).pow_const _))
      have hm_outer : Measurable (fun x : Space d =>
          ∫⁻ y : Space d,
            (majorantKernel d x y * ENNReal.ofReal (‖x‖ ^ (-γ₂))) *
              (ENNReal.ofReal (‖y‖ ^ γ₂) * ‖absNabla u y‖ₑ ^ p₀) ∂volume) :=
        hm_int.lintegral_prod_right'
      have hstep1 : ∫⁻ x : Space d, ‖u x / (‖x‖ : ℂ)‖ₑ ^ p₀ ∂volume ≤
          ENNReal.ofReal (rieszConst d) ^ p₀ * (B₁ : ℝ≥0∞) ^ (p₀ / q₀) *
            ∫⁻ x : Space d, ∫⁻ y : Space d,
              (majorantKernel d x y * ENNReal.ofReal (‖x‖ ^ (-γ₂))) *
                (ENNReal.ofReal (‖y‖ ^ γ₂) * ‖absNabla u y‖ₑ ^ p₀) ∂volume ∂volume := by
        rw [← lintegral_const_mul _ hm_outer]
        refine lintegral_mono_ae ?_
        filter_upwards [hae_ne0] with x hx
        have h1 := ENNReal.rpow_le_rpow (enorm_div_norm_le_lintegral_majorant hd u hu hx) hp₀_pos.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le] at h1
        have hm_y : Measurable (fun y : Space d =>
            majorantKernel d x y * ENNReal.ofReal (‖y‖ ^ γ₂) * ‖absNabla u y‖ₑ ^ p₀) :=
          ((measurable_majorantKernel_right d x).mul
            ((measurable_norm.pow_const _).ennreal_ofReal)).mul
            ((continuous_absNabla u).measurable.enorm.pow_const _)
        calc
          ‖u x / (‖x‖ : ℂ)‖ₑ ^ p₀
            ≤ ENNReal.ofReal (rieszConst d) ^ p₀ *
                (∫⁻ y : Space d, majorantKernel d x y * ‖absNabla u y‖ₑ ∂volume) ^ p₀ := h1
          _ ≤ ENNReal.ofReal (rieszConst d) ^ p₀ *
                (((B₁ : ℝ≥0∞) ^ (p₀ / q₀) * ENNReal.ofReal (‖x‖ ^ (-γ₂))) *
                  ∫⁻ y : Space d, majorantKernel d x y * ENNReal.ofReal (‖y‖ ^ γ₂) * ‖absNabla u y‖ₑ ^ p₀ ∂volume) := by
              gcongr; exact hpow_inner x hx
          _ = ENNReal.ofReal (rieszConst d) ^ p₀ * (B₁ : ℝ≥0∞) ^ (p₀ / q₀) *
                (ENNReal.ofReal (‖x‖ ^ (-γ₂)) *
                  ∫⁻ y : Space d, majorantKernel d x y * ENNReal.ofReal (‖y‖ ^ γ₂) * ‖absNabla u y‖ₑ ^ p₀ ∂volume) := by
              ring
          _ = ENNReal.ofReal (rieszConst d) ^ p₀ * (B₁ : ℝ≥0∞) ^ (p₀ / q₀) *
                ∫⁻ y : Space d,
                  (majorantKernel d x y * ENNReal.ofReal (‖x‖ ^ (-γ₂))) *
                    (ENNReal.ofReal (‖y‖ ^ γ₂) * ‖absNabla u y‖ₑ ^ p₀) ∂volume := by
              rw [← lintegral_const_mul (ENNReal.ofReal (‖x‖ ^ (-γ₂))) hm_y]
              congr 1; congr 1; ext y; ring
      refine hstep1.trans ?_
      rw [lintegral_lintegral_swap hm_int.aemeasurable]
      have hinner : ∫⁻ y : Space d, ∫⁻ x : Space d,
            (majorantKernel d x y * ENNReal.ofReal (‖x‖ ^ (-γ₂))) *
              (ENNReal.ofReal (‖y‖ ^ γ₂) * ‖absNabla u y‖ₑ ^ p₀) ∂volume ∂volume ≤
          (B₂ : ℝ≥0∞) * ∫⁻ y : Space d, ‖absNabla u y‖ₑ ^ p₀ ∂volume := by
        rw [← lintegral_const_mul _ ((continuous_absNabla u).measurable.enorm.pow_const _)]
        refine lintegral_mono_ae ?_
        filter_upwards [hae_ne0] with y hy
        have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        have hm_x : Measurable (fun x : Space d =>
            majorantKernel d x y * ENNReal.ofReal (‖x‖ ^ (-γ₂))) :=
          (measurable_majorantKernel_left d y).mul ((measurable_norm.pow_const _).ennreal_ofReal)
        rw [lintegral_mul_const _ hm_x]
        calc
          (∫⁻ x : Space d, majorantKernel d x y * ENNReal.ofReal (‖x‖ ^ (-γ₂)) ∂volume) *
              (ENNReal.ofReal (‖y‖ ^ γ₂) * ‖absNabla u y‖ₑ ^ p₀)
            ≤ ((B₂ : ℝ≥0∞) * ENNReal.ofReal (‖y‖ ^ (-γ₂))) *
                (ENNReal.ofReal (‖y‖ ^ γ₂) * ‖absNabla u y‖ₑ ^ p₀) := by
              gcongr; exact hB₂ y hy
          _ = (B₂ : ℝ≥0∞) * (ENNReal.ofReal (‖y‖ ^ (-γ₂)) * ENNReal.ofReal (‖y‖ ^ γ₂)) *
                ‖absNabla u y‖ₑ ^ p₀ := by ring
          _ = (B₂ : ℝ≥0∞) * ‖absNabla u y‖ₑ ^ p₀ := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hypos.le _), ← Real.rpow_add hypos,
                neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
      calc
        ENNReal.ofReal (rieszConst d) ^ p₀ * (B₁ : ℝ≥0∞) ^ (p₀ / q₀) * _
          ≤ ENNReal.ofReal (rieszConst d) ^ p₀ * (B₁ : ℝ≥0∞) ^ (p₀ / q₀) *
              ((B₂ : ℝ≥0∞) * ∫⁻ y : Space d, ‖absNabla u y‖ₑ ^ p₀ ∂volume) := by gcongr
        _ = _ := by ring
    calc
      (∫⁻ x : Space d, ‖u x / (‖x‖ : ℂ)‖ₑ ^ p₀ ∂volume) ^ (1 / p₀)
        ≤ ((ENNReal.ofReal (rieszConst d) ^ p₀ * (B₁ : ℝ≥0∞) ^ (p₀ / q₀) * (B₂ : ℝ≥0∞)) *
            ∫⁻ y : Space d, ‖absNabla u y‖ₑ ^ p₀ ∂volume) ^ (1 / p₀) :=
          ENNReal.rpow_le_rpow hmain_p (by positivity)
      _ = (C_real.toNNReal : ℝ≥0∞) *
            (∫⁻ y : Space d, ‖absNabla u y‖ₑ ^ p₀ ∂volume) ^ (1 / p₀) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, mul_one_div_cancel hp₀_pos.ne', ENNReal.rpow_one,
            ← ENNReal.rpow_mul, div_mul_eq_mul_div, mul_one_div_cancel hp₀_pos.ne']
          congr 1
          change _ = ENNReal.ofReal C_real
          simp only [C_real]
          rw [ENNReal.ofReal_mul (by have := (rieszConst_pos hd).le; positivity),
            ENNReal.ofReal_mul (rieszConst_pos hd).le,
            ← ENNReal.ofReal_rpow_of_nonneg B₁.coe_nonneg (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg B₂.coe_nonneg (by positivity),
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-! ### Section 6: Counterexample at p = top -/

noncomputable def reflect0Linear {d : ℕ} (hd : 1 ≤ d) : Space d →ₗ[ℝ] Space d where
  toFun x := WithLp.toLp 2 (fun i : Fin d => if i = ⟨0, by omega⟩ then -x i else x i)
  map_add' x y := by
    ext i
    by_cases hi : i = ⟨0, by omega⟩ <;> simp [hi]
    ring
  map_smul' c x := by
    ext i
    by_cases hi : i = ⟨0, by omega⟩ <;> simp [hi]

noncomputable def reflect0 {d : ℕ} (hd : 1 ≤ d) : Space d ≃ₗᵢ[ℝ] Space d :=
  { toLinearEquiv := LinearEquiv.ofInvolutive (reflect0Linear hd) (fun x => by
      ext i
      by_cases hi : i = ⟨0, by omega⟩ <;> simp [reflect0Linear, hi])
    norm_map' := fun x => by
      have hsq : ‖reflect0Linear hd x‖ ^ 2 = ‖x‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, reflect0Linear,
          LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i = ⟨0, by omega⟩ <;> simp [hi]
      change ‖reflect0Linear hd x‖ = ‖x‖
      nlinarith [norm_nonneg x, norm_nonneg (reflect0Linear hd x)] }

lemma reflect0_apply {d : ℕ} (hd : 1 ≤ d) (x : Space d) (i : Fin d) :
    reflect0 hd x i = if i = ⟨0, by omega⟩ then -x i else x i := by
  simp [reflect0, reflect0Linear]

lemma reflect0_involutive {d : ℕ} (hd : 1 ≤ d) (x : Space d) :
    reflect0 hd (reflect0 hd x) = x := by
  ext i
  by_cases hi : i = ⟨0, by omega⟩ <;> simp [reflect0_apply, hi]

lemma reflect0_symm_eq {d : ℕ} (hd : 1 ≤ d) :
    (reflect0 hd).symm = reflect0 hd :=
  LinearIsometryEquiv.ext fun x =>
    (reflect0 hd).injective (by rw [LinearIsometryEquiv.apply_symm_apply, reflect0_involutive])

lemma inner_reflect0 {d : ℕ} (hd : 1 ≤ d) (x y : Space d) :
    ⟪reflect0 hd x, y⟫ = ⟪x, reflect0 hd y⟫ := by
  have h := (reflect0 hd).inner_map_map x (reflect0 hd y)
  rw [reflect0_involutive] at h
  exact h

noncomputable def reflect0Sphere {d : ℕ} (hd : 1 ≤ d) :
    sphere (0 : Space d) 1 ≃ₜ sphere (0 : Space d) 1 where
  toFun θ := ⟨reflect0 hd θ.1, by simp [mem_sphere_zero_iff_norm.mp θ.2]⟩
  invFun θ := ⟨reflect0 hd θ.1, by simp [mem_sphere_zero_iff_norm.mp θ.2]⟩
  left_inv θ := Subtype.ext (reflect0_involutive hd θ.1)
  right_inv θ := Subtype.ext (reflect0_involutive hd θ.1)
  continuous_toFun := ((reflect0 hd).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((reflect0 hd).continuous.comp continuous_subtype_val).subtype_mk _

lemma zeroSphericalMean_of_odd {d : ℕ} (hd : 1 ≤ d) (u : SchwartzMap (Space d) ℂ)
    (hodd : ∀ x : Space d, u (reflect0 hd x) = -u x) :
    ZeroSphericalMean u := by
  intro r _hr
  have hmp : MeasurePreserving (reflect0Sphere hd)
      (volume : Measure (Space d)).toSphere (volume : Measure (Space d)).toSphere := by
    refine ⟨(reflect0Sphere hd).measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (reflect0Sphere hd).measurable hs]
    have hpre_meas : MeasurableSet ((reflect0Sphere hd) ⁻¹' s) :=
      (reflect0Sphere hd).measurable hs
    rw [Measure.toSphere_apply' _ hpre_meas, Measure.toSphere_apply' _ hs]
    congr 1
    have hset : Ioo (0 : ℝ) 1 • (Subtype.val '' ((reflect0Sphere hd) ⁻¹' s)) =
        (reflect0 hd) ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
      ext x
      simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨t, ht, _, ⟨θ, hθ, rfl⟩, rfl⟩
        refine ⟨t, ht, (reflect0Sphere hd θ).1, ⟨reflect0Sphere hd θ, hθ, rfl⟩, ?_⟩
        simp [reflect0Sphere, map_smul]
      · rintro ⟨t, ht, _, ⟨θ, hθ, rfl⟩, hx⟩
        refine ⟨t, ht, (reflect0Sphere hd θ).1, ⟨reflect0Sphere hd θ, ?_, rfl⟩, ?_⟩
        · simpa [reflect0Sphere, reflect0_involutive] using hθ
        · have := congr_arg (reflect0 hd) hx
          rw [reflect0_involutive, map_smul] at this
          exact this
    rw [hset, (reflect0 hd).measurePreserving.measure_preimage_emb
      (reflect0 hd).toHomeomorph.measurableEmbedding]
  have hneg : (∫ θ : sphere (0 : Space d) 1, u (r • (θ : Space d))
      ∂(volume : Measure (Space d)).toSphere) =
      -(∫ θ : sphere (0 : Space d) 1, u (r • (θ : Space d))
        ∂(volume : Measure (Space d)).toSphere) := by
    calc
      ∫ θ : sphere (0 : Space d) 1, u (r • (θ : Space d))
          ∂(volume : Measure (Space d)).toSphere
        = ∫ θ : sphere (0 : Space d) 1, u (r • (reflect0Sphere hd θ : Space d))
            ∂(volume : Measure (Space d)).toSphere :=
          (hmp.integral_comp (reflect0Sphere hd).measurableEmbedding
            (fun θ : sphere (0 : Space d) 1 => u (r • (θ : Space d)))).symm
      _ = ∫ θ : sphere (0 : Space d) 1, -u (r • (θ : Space d))
            ∂(volume : Measure (Space d)).toSphere := by
          congr 1; ext θ
          have hsm : r • (reflect0Sphere hd θ : Space d) = reflect0 hd (r • (θ : Space d)) := by
            simp [reflect0Sphere, map_smul]
          rw [hsm, hodd]
      _ = -(∫ θ : sphere (0 : Space d) 1, u (r • (θ : Space d))
            ∂(volume : Measure (Space d)).toSphere) := integral_neg _
  have h2 : (2 : ℂ) * ∫ θ : sphere (0 : Space d) 1, u (r • (θ : Space d))
      ∂(volume : Measure (Space d)).toSphere = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

noncomputable def baseFn {d : ℕ} (hd : 1 ≤ d) (x : Space d) : ℂ :=
  ((x ⟨0, by omega⟩ : ℝ) : ℂ) * ((radialBump 1 2 x : ℝ) : ℂ)

lemma contDiff_baseFn {d : ℕ} (hd : 1 ≤ d) : ContDiff ℝ ∞ (baseFn hd) := by
  unfold baseFn
  have hcoord : ContDiff ℝ ∞ (fun x : Space d => ((x ⟨0, by omega⟩ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩ : Fin d)).contDiff
  have hbump : ContDiff ℝ ∞ (fun x : Space d => ((radialBump 1 2 x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_radialBump zero_lt_one one_lt_two)
  exact hcoord.mul hbump

lemma hasCompactSupport_baseFn {d : ℕ} (hd : 1 ≤ d) : HasCompactSupport (baseFn hd) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) 2) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  push Not at hlt
  exact hx (by simp [baseFn, radialBump_eq_zero one_lt_two hlt.le])

noncomputable def baseSchwartz {d : ℕ} (hd : 1 ≤ d) : SchwartzMap (Space d) ℂ :=
  (hasCompactSupport_baseFn hd).toSchwartzMap (contDiff_baseFn hd)

lemma baseFn_odd {d : ℕ} (hd : 1 ≤ d) (x : Space d) :
    baseFn hd (reflect0 hd x) = -baseFn hd x := by
  simp only [baseFn, reflect0_apply, ↓reduceIte, radialBump, LinearIsometryEquiv.norm_map,
    Complex.ofReal_neg, neg_mul]

lemma fourier_baseSchwartz_odd {d : ℕ} (hd : 1 ≤ d) (ξ : Space d) :
    𝓕 (baseSchwartz hd : Space d → ℂ) (reflect0 hd ξ) =
      -𝓕 (baseSchwartz hd : Space d → ℂ) ξ := by
  rw [Real.fourier_eq, Real.fourier_eq]
  rw [← (reflect0 hd).measurePreserving.integral_comp
    (reflect0 hd).toHomeomorph.measurableEmbedding]
  have heq : ∀ y : Space d,
      Real.fourierChar (-⟪reflect0 hd y, reflect0 hd ξ⟫) • (baseSchwartz hd : Space d → ℂ) (reflect0 hd y) =
      -(Real.fourierChar (-⟪y, ξ⟫) • (baseSchwartz hd : Space d → ℂ) y) := by
    intro y
    rw [(reflect0 hd).inner_map_map]
    change Real.fourierChar (-⟪y, ξ⟫) • baseFn hd (reflect0 hd y) =
      -(Real.fourierChar (-⟪y, ξ⟫) • baseFn hd y)
    rw [baseFn_odd, smul_neg]
  simp_rw [heq, integral_neg]

lemma fourier_baseSchwartz_zero {d : ℕ} (hd : 1 ≤ d) :
    𝓕 (baseSchwartz hd : Space d → ℂ) 0 = 0 := by
  have h := fourier_baseSchwartz_odd hd 0
  rw [map_zero] at h
  have h2 : (2 : ℂ) * 𝓕 (baseSchwartz hd : Space d → ℂ) 0 = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

lemma absNabla_baseSchwartz_zero {d : ℕ} (hd : 1 ≤ d) :
    absNabla (baseSchwartz hd) 0 = 0 := by
  rw [absNabla_eq_fourierInv, Real.fourierInv_eq]
  have hneg : (∫ ξ : Space d, Real.fourierChar ⟪ξ, 0⟫ • absNablaSymbol (baseSchwartz hd) ξ ∂volume) =
      -(∫ ξ : Space d, Real.fourierChar ⟪ξ, 0⟫ • absNablaSymbol (baseSchwartz hd) ξ ∂volume) := by
    calc
      ∫ ξ : Space d, Real.fourierChar ⟪ξ, 0⟫ • absNablaSymbol (baseSchwartz hd) ξ ∂volume
        = ∫ ξ : Space d,
            Real.fourierChar ⟪reflect0 hd ξ, 0⟫ • absNablaSymbol (baseSchwartz hd) (reflect0 hd ξ) ∂volume :=
          ((reflect0 hd).measurePreserving.integral_comp
            (reflect0 hd).toHomeomorph.measurableEmbedding _).symm
      _ = ∫ ξ : Space d, -(Real.fourierChar ⟪ξ, 0⟫ • absNablaSymbol (baseSchwartz hd) ξ) ∂volume := by
          congr 1; ext ξ
          simp only [inner_zero_right, absNablaSymbol, LinearIsometryEquiv.norm_map,
            fourier_baseSchwartz_odd, smul_neg]
      _ = -(∫ ξ : Space d, Real.fourierChar ⟪ξ, 0⟫ • absNablaSymbol (baseSchwartz hd) ξ ∂volume) :=
          integral_neg _
  have h2 : (2 : ℂ) * ∫ ξ : Space d, Real.fourierChar ⟪ξ, 0⟫ • absNablaSymbol (baseSchwartz hd) ξ ∂volume = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

lemma norm_fourierChar_sub_one_le (t : ℝ) :
    ‖(Real.fourierChar t : ℂ) - 1‖ ≤ 2 * Real.pi * |t| := by
  rw [Real.fourierChar_apply]
  have hsq : ‖Complex.exp (↑(2 * Real.pi * t) * Complex.I) - 1‖ ^ 2 ≤ (2 * Real.pi * |t|) ^ 2 := by
    have hexp : Complex.exp (↑(2 * Real.pi * t) * Complex.I) =
        ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) + ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hexp]
    have hnorm : ‖((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I - 1‖ ^ 2 =
        (Real.cos (2 * Real.pi * t) - 1) ^ 2 + (Real.sin (2 * Real.pi * t)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
        zero_add, Complex.one_im, sq]
    rw [hnorm]
    have htrig : (Real.cos (2 * Real.pi * t) - 1) ^ 2 + (Real.sin (2 * Real.pi * t)) ^ 2 =
        4 * (Real.sin (Real.pi * t)) ^ 2 := by
      have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      have h2 := Real.cos_two_mul' (Real.pi * t)
      have h2' : 2 * (Real.pi * t) = 2 * Real.pi * t := by ring
      rw [h2'] at h2
      have hcs1 := Real.sin_sq_add_cos_sq (Real.pi * t)
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (Real.pi * t)| ≤ |Real.pi * t| := Real.abs_sin_le_abs
    have hsin2 : (Real.sin (Real.pi * t)) ^ 2 ≤ (Real.pi * |t|) ^ 2 := by
      have h1 : (Real.sin (Real.pi * t)) ^ 2 = |Real.sin (Real.pi * t)| ^ 2 := (sq_abs _).symm
      have h2 : |Real.pi * t| = Real.pi * |t| := by rw [abs_mul, abs_of_pos Real.pi_pos]
      rw [h1, ← h2]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    nlinarith
  have hnn : 0 ≤ 2 * Real.pi * |t| := by positivity
  nlinarith [norm_nonneg (Complex.exp (↑(2 * Real.pi * t) * Complex.I) - 1)]

lemma absNabla_baseSchwartz_small_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x : Space d, ‖absNabla (baseSchwartz hd) x‖ ≤ C₁ * ‖x‖ := by
  let uhat : SchwartzMap (Space d) ℂ := 𝓕 (baseSchwartz hd)
  let C₁ : ℝ := 2 * Real.pi * ∫ ξ : Space d, ‖ξ‖ * ‖absNablaSymbol (baseSchwartz hd) ξ‖ ∂volume
  have hint : Integrable (fun ξ : Space d => ‖ξ‖ * ‖absNablaSymbol (baseSchwartz hd) ξ‖) volume := by
    have h2 : Integrable (fun ξ : Space d => ‖ξ‖ ^ 2 * ‖uhat ξ‖) volume :=
      uhat.integrable_pow_mul volume 2
    refine (h2.const_mul (2 * Real.pi)).congr ?_
    filter_upwards with ξ
    have hcoe : 𝓕 (baseSchwartz hd : Space d → ℂ) ξ = uhat ξ := rfl
    simp only [absNablaSymbol, hcoe, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * ‖ξ‖)]
    ring
  refine ⟨C₁, mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity), fun x => ?_⟩
  have hsub : absNabla (baseSchwartz hd) x =
      ∫ ξ : Space d, ((Real.fourierChar ⟪ξ, x⟫ : ℂ) - 1) * absNablaSymbol (baseSchwartz hd) ξ ∂volume := by
    have h0 := absNabla_baseSchwartz_zero hd
    have heq : absNabla (baseSchwartz hd) x =
        absNabla (baseSchwartz hd) x - absNabla (baseSchwartz hd) 0 := by rw [h0, sub_zero]
    rw [heq, absNabla_eq_fourierInv, Real.fourierInv_eq, Real.fourierInv_eq]
    have hi1 : Integrable (fun ξ : Space d => Real.fourierChar ⟪ξ, x⟫ • absNablaSymbol (baseSchwartz hd) ξ) volume := by
      refine (integrable_absNablaSymbol (baseSchwartz hd)).norm.mono' ?_ ?_
      · exact ((Real.continuous_fourierChar.comp (continuous_inner.comp
          (continuous_id.prodMk continuous_const))).smul (continuous_absNablaSymbol _)).aestronglyMeasurable
      · filter_upwards with ξ
        rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
    have hi2 : Integrable (fun ξ : Space d => Real.fourierChar ⟪ξ, 0⟫ • absNablaSymbol (baseSchwartz hd) ξ) volume := by
      simpa [inner_zero_right] using integrable_absNablaSymbol (baseSchwartz hd)
    rw [← integral_sub hi1 hi2]
    congr 1; ext ξ
    simp [inner_zero_right, Circle.smul_def, sub_mul]
  rw [hsub]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hbd : Integrable (fun ξ : Space d => (2 * Real.pi * ‖x‖) * (‖ξ‖ * ‖absNablaSymbol (baseSchwartz hd) ξ‖)) volume :=
    hint.const_mul _
  have hle : ∀ ξ : Space d,
      ‖((Real.fourierChar ⟪ξ, x⟫ : ℂ) - 1) * absNablaSymbol (baseSchwartz hd) ξ‖ ≤
        (2 * Real.pi * ‖x‖) * (‖ξ‖ * ‖absNablaSymbol (baseSchwartz hd) ξ‖) := by
    intro ξ
    rw [norm_mul]
    calc
      ‖(Real.fourierChar ⟪ξ, x⟫ : ℂ) - 1‖ * ‖absNablaSymbol (baseSchwartz hd) ξ‖
        ≤ (2 * Real.pi * |⟪ξ, x⟫|) * ‖absNablaSymbol (baseSchwartz hd) ξ‖ := by
          gcongr; exact norm_fourierChar_sub_one_le _
      _ ≤ (2 * Real.pi * (‖ξ‖ * ‖x‖)) * ‖absNablaSymbol (baseSchwartz hd) ξ‖ := by
          gcongr; exact abs_real_inner_le_norm ξ x
      _ = (2 * Real.pi * ‖x‖) * (‖ξ‖ * ‖absNablaSymbol (baseSchwartz hd) ξ‖) := by ring
  have hnorm_int : Integrable (fun ξ : Space d =>
      ‖((Real.fourierChar ⟪ξ, x⟫ : ℂ) - 1) * absNablaSymbol (baseSchwartz hd) ξ‖) volume := by
    refine hbd.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      have hc1 : Continuous (fun ξ : Space d => (Real.fourierChar ⟪ξ, x⟫ : ℂ) - 1) :=
        (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const))).sub continuous_const
      exact (hc1.mul (continuous_absNablaSymbol _)).norm
    · filter_upwards with ξ
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hle ξ
  calc
    ∫ ξ : Space d, ‖((Real.fourierChar ⟪ξ, x⟫ : ℂ) - 1) * absNablaSymbol (baseSchwartz hd) ξ‖ ∂volume
      ≤ ∫ ξ : Space d, (2 * Real.pi * ‖x‖) * (‖ξ‖ * ‖absNablaSymbol (baseSchwartz hd) ξ‖) ∂volume :=
        integral_mono hnorm_int hbd hle
    _ = C₁ * ‖x‖ := by
        rw [integral_const_mul]; simp only [C₁]; ring

lemma absNabla_baseSchwartz_large_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x : Space d, ‖x‖ * ‖absNabla (baseSchwartz hd) x‖ ≤ C₂ := by
  have : Nontrivial (Space d) := nontrivial_space hd
  let uhat : SchwartzMap (Space d) ℂ := 𝓕 (baseSchwartz hd)
  let H : Space d → ℂ := absNablaSymbol (baseSchwartz hd)
  have hH_eq : ∀ ξ : Space d, H ξ = (2 * Real.pi * ‖ξ‖) • uhat ξ := fun _ => rfl
  have huhat0 : uhat 0 = 0 := fourier_baseSchwartz_zero hd
  have hH_diff_zero : HasFDerivAt H (0 : Space d →L[ℝ] ℂ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hbig := uhat.differentiableAt (x := (0 : Space d)) |>.isBigO_sub
    rw [Asymptotics.isBigO_iff] at hbig
    obtain ⟨K, hK⟩ := hbig
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hKpos : 0 < 2 * Real.pi * max K 0 + 1 := by positivity
    have hball : ball (0 : Space d) (c / (2 * Real.pi * max K 0 + 1)) ∈ 𝓝 (0 : Space d) :=
      ball_mem_nhds 0 (div_pos hc hKpos)
    filter_upwards [hK, hball] with ξ hξK hξb
    rw [mem_ball_zero_iff] at hξb
    simp only [zero_add, sub_zero, zero_apply, hH_eq, norm_zero, mul_zero,
      zero_smul]
    simp only [huhat0, sub_zero] at hξK
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * ‖ξ‖)]
    calc
      2 * Real.pi * ‖ξ‖ * ‖uhat ξ‖
        ≤ 2 * Real.pi * ‖ξ‖ * (K * ‖ξ‖) := by gcongr
      _ ≤ 2 * Real.pi * ‖ξ‖ * (max K 0 * ‖ξ‖) := by gcongr; exact le_max_left _ _
      _ = (2 * Real.pi * max K 0) * ‖ξ‖ * ‖ξ‖ := by ring
      _ ≤ (2 * Real.pi * max K 0 + 1) * (c / (2 * Real.pi * max K 0 + 1)) * ‖ξ‖ := by
          have h1 : 2 * Real.pi * max K 0 ≤ 2 * Real.pi * max K 0 + 1 := by linarith
          have h2 : (2 * Real.pi * max K 0) * ‖ξ‖ ≤
              (2 * Real.pi * max K 0 + 1) * (c / (2 * Real.pi * max K 0 + 1)) := by
            exact mul_le_mul h1 hξb.le (norm_nonneg _) hKpos.le
          exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = c * ‖ξ‖ := by rw [mul_div_cancel₀ _ hKpos.ne']
  have hH_diff_ne : ∀ ξ : Space d, ξ ≠ 0 →
      HasFDerivAt H
        ((2 * Real.pi * ‖ξ‖) • fderiv ℝ (uhat : Space d → ℂ) ξ +
          ((2 * Real.pi * ‖ξ‖⁻¹) • innerSL ℝ ξ).smulRight (uhat ξ)) ξ := by
    intro ξ hξ
    have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hnorm_fd : HasFDerivAt (fun η : Space d => ‖η‖) (‖ξ‖⁻¹ • innerSL ℝ ξ) ξ := by
      have hsq : HasFDerivAt (fun η : Space d => ‖η‖ ^ 2) (2 • innerSL ℝ ξ) ξ :=
        (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt
      have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖ξ‖ ^ 2))) (‖ξ‖ ^ 2) :=
        Real.hasDerivAt_sqrt (sq_pos_of_pos hpos).ne'
      have hcomp := hsqrt.comp_hasFDerivAt ξ hsq
      have hfun : (Real.sqrt ∘ fun η : Space d => ‖η‖ ^ 2) = fun η => ‖η‖ := by
        ext η; exact Real.sqrt_sq (norm_nonneg η)
      rw [hfun, Real.sqrt_sq hpos.le] at hcomp
      have heq_clm : (1 / (2 * ‖ξ‖)) • (2 : ℕ) • innerSL ℝ ξ = ‖ξ‖⁻¹ • innerSL ℝ ξ := by
        ext v
        simp only [smul_apply, nsmul_eq_mul, smul_eq_mul]
        push_cast; field_simp
      rwa [heq_clm] at hcomp
    have hphi_fd : HasFDerivAt (fun η : Space d => 2 * Real.pi * ‖η‖)
        ((2 * Real.pi * ‖ξ‖⁻¹) • innerSL ℝ ξ) ξ := by
      have h := hnorm_fd.const_mul (2 * Real.pi)
      rwa [smul_smul] at h
    have hu_fd : HasFDerivAt (uhat : Space d → ℂ) (fderiv ℝ (uhat : Space d → ℂ) ξ) ξ :=
      uhat.differentiableAt.hasFDerivAt
    exact hphi_fd.smul hu_fd
  have hH_diff : Differentiable ℝ H := by
    intro ξ
    rcases eq_or_ne ξ 0 with rfl | hξ
    · exact hH_diff_zero.differentiableAt
    · exact (hH_diff_ne ξ hξ).differentiableAt
  have hH_fderiv_int : Integrable (fderiv ℝ H) volume := by
    let D : Space d → (Space d →L[ℝ] ℂ) := fun ξ =>
      (2 * Real.pi * ‖ξ‖) • fderiv ℝ (uhat : Space d → ℂ) ξ +
        ((2 * Real.pi * ‖ξ‖⁻¹) • innerSL ℝ ξ).smulRight (uhat ξ)
    have hae_ne : ∀ᵐ ξ : Space d ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
    have hD_meas : AEStronglyMeasurable (fderiv ℝ H) volume := by
      have hcont_on : ContinuousOn D ({(0 : Space d)}ᶜ) := by
        have hc1 : ContinuousOn (fun ξ : Space d =>
            (2 * Real.pi * ‖ξ‖) • fderiv ℝ (uhat : Space d → ℂ) ξ) ({(0 : Space d)}ᶜ) :=
          ((continuous_const.mul continuous_norm).smul
            (SchwartzMap.fderivCLM ℝ (Space d) ℂ uhat).continuous).continuousOn
        have hc2 : ContinuousOn (fun ξ : Space d =>
            ((2 * Real.pi * ‖ξ‖⁻¹) • innerSL ℝ ξ).smulRight (uhat ξ)) ({(0 : Space d)}ᶜ) := by
          have hinv : ContinuousOn (fun ξ : Space d => 2 * Real.pi * ‖ξ‖⁻¹) ({(0 : Space d)}ᶜ) :=
            continuousOn_const.mul (continuous_norm.continuousOn.inv₀ fun ξ hξ =>
              norm_ne_zero_iff.mpr hξ)
          have hlin : ContinuousOn (fun ξ : Space d => (2 * Real.pi * ‖ξ‖⁻¹) • innerSL ℝ ξ)
              ({(0 : Space d)}ᶜ) :=
            hinv.smul (innerSL ℝ (E := Space d)).continuous.continuousOn
          exact ((ContinuousLinearMap.smulRightL ℝ (Space d) ℂ).continuous.comp_continuousOn hlin).clm_apply
            uhat.continuous.continuousOn
        exact hc1.add hc2
      have hD_m : AEStronglyMeasurable D volume := by
        have hm := hcont_on.aestronglyMeasurable (μ := (volume : Measure (Space d)))
          (measurableSet_singleton _).compl
        rwa [restrict_compl_singleton] at hm
      refine hD_m.congr ?_
      filter_upwards [hae_ne] with ξ hξ
      exact (hH_diff_ne ξ hξ).fderiv.symm
    have hdom1 : Integrable (fun ξ : Space d =>
        2 * Real.pi * (‖ξ‖ ^ 1 * ‖iteratedFDeriv ℝ 1 (uhat : Space d → ℂ) ξ‖)) volume :=
      (uhat.integrable_pow_mul_iteratedFDeriv volume 1 1).const_mul (2 * Real.pi)
    have hdom2 : Integrable (fun ξ : Space d => 2 * Real.pi * ‖uhat ξ‖) volume :=
      uhat.integrable.norm.const_mul (2 * Real.pi)
    refine (hdom1.add hdom2).mono' hD_meas ?_
    filter_upwards [hae_ne] with ξ hξ
    have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    rw [(hH_diff_ne ξ hξ).fderiv]
    have hnorm_in : ‖(2 * Real.pi * ‖ξ‖⁻¹) • innerSL ℝ ξ‖ ≤ 2 * Real.pi := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖innerSL ℝ ξ‖ ≤ ‖ξ‖ := by
        rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
        intro v; exact abs_real_inner_le_norm ξ v
      calc
        2 * Real.pi * ‖ξ‖⁻¹ * ‖innerSL ℝ ξ‖
          ≤ 2 * Real.pi * ‖ξ‖⁻¹ * ‖ξ‖ := by gcongr
        _ = 2 * Real.pi := by rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
    calc
      ‖(2 * Real.pi * ‖ξ‖) • fderiv ℝ (uhat : Space d → ℂ) ξ +
          ((2 * Real.pi * ‖ξ‖⁻¹) • innerSL ℝ ξ).smulRight (uhat ξ)‖
        ≤ ‖(2 * Real.pi * ‖ξ‖) • fderiv ℝ (uhat : Space d → ℂ) ξ‖ +
            ‖((2 * Real.pi * ‖ξ‖⁻¹) • innerSL ℝ ξ).smulRight (uhat ξ)‖ := norm_add_le _ _
      _ ≤ 2 * Real.pi * (‖ξ‖ ^ 1 * ‖iteratedFDeriv ℝ 1 (uhat : Space d → ℂ) ξ‖) +
            2 * Real.pi * ‖uhat ξ‖ := by
          refine add_le_add ?_ ?_
          · rw [norm_smul, Real.norm_of_nonneg (by positivity), pow_one, norm_iteratedFDeriv_one,
              mul_assoc]
          · rw [ContinuousLinearMap.norm_smulRight_apply]
            exact mul_le_mul_of_nonneg_right hnorm_in (norm_nonneg _)
  have hfderiv_eq := Real.fourier_fderiv (integrable_absNablaSymbol (baseSchwartz hd)) hH_diff hH_fderiv_int
  refine ⟨(2 * Real.pi)⁻¹ * ∫ ξ : Space d, ‖fderiv ℝ H ξ‖ ∂volume,
    mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _), fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp; exact mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hpt := congr_arg (fun L : Space d →L[ℝ] ℂ => L x) (congr_fun hfderiv_eq (-x))
    simp only [VectorFourier.fourierSMulRight_apply, neg_apply] at hpt
    have hinner_val : -((innerSL ℝ) (-x) x) = ‖x‖ ^ 2 := by
      rw [innerSL_apply_apply, inner_neg_left, neg_neg, real_inner_self_eq_norm_sq]
    rw [hinner_val] at hpt
    have hF_eq : 𝓕 H (-x) = absNabla (baseSchwartz hd) x :=
      (Real.fourierInv_eq_fourier_neg H x).symm
    rw [hF_eq] at hpt
    have hnorm_rhs : ‖-(2 * (Real.pi : ℂ) * Complex.I) • (‖x‖ ^ 2 : ℝ) • absNabla (baseSchwartz hd) x‖ =
        2 * Real.pi * ‖x‖ ^ 2 * ‖absNabla (baseSchwartz hd) x‖ := by
      rw [norm_smul, norm_smul, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (sq_nonneg _)]
      ring
    have hnorm_lhs : ‖𝓕 (fderiv ℝ H) (-x) x‖ ≤ (∫ ξ : Space d, ‖fderiv ℝ H ξ‖ ∂volume) * ‖x‖ := by
      calc
        ‖𝓕 (fderiv ℝ H) (-x) x‖
          ≤ ‖𝓕 (fderiv ℝ H) (-x)‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (∫ ξ : Space d, ‖fderiv ℝ H ξ‖ ∂volume) * ‖x‖ := by
            gcongr
            rw [Real.fourier_eq]
            refine (norm_integral_le_integral_norm _).trans_eq ?_
            congr 1; ext ξ
            rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
    rw [← hpt] at hnorm_rhs
    have hineq : 2 * Real.pi * ‖x‖ * (‖x‖ * ‖absNabla (baseSchwartz hd) x‖) ≤
        (∫ ξ : Space d, ‖fderiv ℝ H ξ‖ ∂volume) * ‖x‖ := by
      calc
        2 * Real.pi * ‖x‖ * (‖x‖ * ‖absNabla (baseSchwartz hd) x‖)
          = 2 * Real.pi * ‖x‖ ^ 2 * ‖absNabla (baseSchwartz hd) x‖ := by ring
        _ = ‖𝓕 (fderiv ℝ H) (-x) x‖ := hnorm_rhs.symm
        _ ≤ (∫ ξ : Space d, ‖fderiv ℝ H ξ‖ ∂volume) * ‖x‖ := hnorm_lhs
    have hineq' : 2 * Real.pi * (‖x‖ * ‖absNabla (baseSchwartz hd) x‖) ≤
        ∫ ξ : Space d, ‖fderiv ℝ H ξ‖ ∂volume := by
      have h1 : 2 * Real.pi * (‖x‖ * ‖absNabla (baseSchwartz hd) x‖) * ‖x‖ ≤
          (∫ ξ : Space d, ‖fderiv ℝ H ξ‖ ∂volume) * ‖x‖ := by linarith
      exact le_of_mul_le_mul_right h1 hxpos
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith

lemma absNabla_scale {d : ℕ} {v w : SchwartzMap (Space d) ℂ} {lam : ℝ} (hlam : 0 < lam)
    (hvw : ∀ x : Space d, v x = (lam : ℂ) * w (lam⁻¹ • x)) (x : Space d) :
    absNabla v x = absNabla w (lam⁻¹ • x) := by
  have hfour : ∀ ξ : Space d,
      𝓕 (v : Space d → ℂ) ξ = ((lam ^ (d + 1) : ℝ) : ℂ) * 𝓕 (w : Space d → ℂ) (lam • ξ) := by
    intro ξ
    rw [Real.fourier_eq, Real.fourier_eq]
    have hcomp := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Space d)))
      (fun z : Space d => Real.fourierChar (-⟪z, lam • ξ⟫) • ((lam : ℂ) * w z))
      lam⁻¹ (hR := inv_nonneg.mpr hlam.le)
    rw [finrank_space, inv_pow, inv_inv] at hcomp
    have hrew : (fun y : Space d => Real.fourierChar (-⟪y, ξ⟫) • (v : Space d → ℂ) y) =
        fun y => Real.fourierChar (-⟪lam⁻¹ • y, lam • ξ⟫) • ((lam : ℂ) * w (lam⁻¹ • y)) := by
      ext y
      rw [hvw y, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
    rw [hrew, hcomp, Complex.real_smul]
    have hpull : (∫ z : Space d, Real.fourierChar (-⟪z, lam • ξ⟫) • ((lam : ℂ) * w z) ∂volume) =
        (lam : ℂ) * ∫ z : Space d, Real.fourierChar (-⟪z, lam • ξ⟫) • w z ∂volume := by
      rw [← integral_const_mul]
      congr 1; ext z
      rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring
    rw [hpull, ← mul_assoc]
    congr 1; push_cast; rw [pow_succ]
  have hsym : ∀ ξ : Space d,
      absNablaSymbol v ξ = ((lam ^ d : ℝ) : ℂ) * absNablaSymbol w (lam • ξ) := by
    intro ξ
    simp only [absNablaSymbol, hfour, Complex.real_smul, norm_smul,
      Real.norm_of_nonneg hlam.le]
    push_cast; rw [pow_succ]; ring
  rw [absNabla_eq_fourierInv, absNabla_eq_fourierInv, Real.fourierInv_eq, Real.fourierInv_eq]
  have hcomp := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Space d)))
    (fun η : Space d => Real.fourierChar ⟪η, lam⁻¹ • x⟫ • absNablaSymbol w η)
    lam (hR := hlam.le)
  rw [finrank_space] at hcomp
  have hrew : (fun ξ : Space d => Real.fourierChar ⟪ξ, x⟫ • absNablaSymbol v ξ) =
      fun ξ => ((lam ^ d : ℝ) : ℂ) *
        (Real.fourierChar ⟪lam • ξ, lam⁻¹ • x⟫ • absNablaSymbol w (lam • ξ)) := by
    ext ξ
    rw [hsym ξ, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul,
      Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
    ring
  rw [hrew, integral_const_mul, hcomp, Complex.real_smul, ← mul_assoc]
  have hcancel : ((lam ^ d : ℝ) : ℂ) * (((lam ^ d)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (pow_pos hlam d).ne', Complex.ofReal_one]
  rw [hcancel, one_mul]

lemma geom_half_sum_le (M : ℕ) :
    ∑ j ∈ Finset.range M, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
  have h := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) M
  rw [h]
  have hrew : ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ M := by ring
  rw [hrew]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
  linarith

lemma dyadic_sum_bound {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {h : Space d → ℂ}
    (h1 : ∀ x : Space d, ‖h x‖ ≤ C₁ * ‖x‖)
    (h2 : ∀ x : Space d, ‖x‖ * ‖h x‖ ≤ C₂)
    (N : ℕ) (x : Space d) :
    ∑ k ∈ Finset.range N, ‖h (((2 : ℝ) ^ k)⁻¹ • x)‖ ≤ 2 * C₁ + 2 * C₂ := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : ‖h 0‖ = 0 := by
      have := h1 0; simp only [norm_zero, mul_zero] at this
      exact le_antisymm this (norm_nonneg _)
    simp only [smul_zero, h0, Finset.sum_const_zero]
    linarith
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let S1 : Finset ℕ := (Finset.range N).filter (fun k => ‖x‖ ≤ (2 : ℝ) ^ k)
    let S2 : Finset ℕ := (Finset.range N).filter (fun k => ¬(‖x‖ ≤ (2 : ℝ) ^ k))
    have hsplit : ∑ k ∈ Finset.range N, ‖h (((2 : ℝ) ^ k)⁻¹ • x)‖ =
        (∑ k ∈ S1, ‖h (((2 : ℝ) ^ k)⁻¹ • x)‖) + (∑ k ∈ S2, ‖h (((2 : ℝ) ^ k)⁻¹ • x)‖) := by
      exact (Finset.sum_filter_add_sum_filter_not (Finset.range N)
        (fun k => ‖x‖ ≤ (2 : ℝ) ^ k) _).symm
    rw [hsplit]
    have hS1_le : ∑ k ∈ S1, ‖h (((2 : ℝ) ^ k)⁻¹ • x)‖ ≤ 2 * C₁ := by
      by_cases hne : S1.Nonempty
      · let k₀ := S1.min' hne
        have hk₀_mem : k₀ ∈ S1 := Finset.min'_mem S1 hne
        have hk₀_le : ‖x‖ ≤ (2 : ℝ) ^ k₀ := (Finset.mem_filter.mp hk₀_mem).2
        have hstep : ∑ k ∈ S1, ‖h (((2 : ℝ) ^ k)⁻¹ • x)‖ ≤
            ∑ k ∈ S1, C₁ * (1 / 2 : ℝ) ^ (k - k₀) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_ge : k₀ ≤ k := Finset.min'_le S1 k hk
          have hpow_eq : ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k₀ = (1 / 2 : ℝ) ^ (k - k₀) := by
            have hk_split : k = k₀ + (k - k₀) := (Nat.add_sub_cancel' hk_ge).symm
            conv_lhs => rw [hk_split, pow_add]
            rw [one_div, inv_pow]
            field_simp
          calc
            ‖h (((2 : ℝ) ^ k)⁻¹ • x)‖
              ≤ C₁ * ‖((2 : ℝ) ^ k)⁻¹ • x‖ := h1 _
            _ = C₁ * (((2 : ℝ) ^ k)⁻¹ * ‖x‖) := by
                rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            _ ≤ C₁ * (((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k₀) := by gcongr
            _ = C₁ * (1 / 2 : ℝ) ^ (k - k₀) := by rw [hpow_eq]
        refine hstep.trans ?_
        rw [← Finset.mul_sum]
        have hsub_sum : ∑ k ∈ S1, (1 / 2 : ℝ) ^ (k - k₀) ≤ ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := by
          have himg : S1.image (fun k => k - k₀) ⊆ Finset.range N := by
            intro j hj
            rw [Finset.mem_image] at hj
            obtain ⟨k, hk, rfl⟩ := hj
            rw [Finset.mem_range]
            have hkN : k < N := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
            omega
          have hinj : Set.InjOn (fun k => k - k₀) (S1 : Set ℕ) := by
            intro a ha b hb hab
            dsimp only at hab
            have ha' : k₀ ≤ a := Finset.min'_le S1 a ha
            have hb' : k₀ ≤ b := Finset.min'_le S1 b hb
            omega
          rw [← Finset.sum_image (fun a ha b hb => hinj ha hb)]
          exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
        calc
          C₁ * ∑ k ∈ S1, (1 / 2 : ℝ) ^ (k - k₀)
            ≤ C₁ * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := by gcongr
          _ ≤ C₁ * 2 := by gcongr; exact geom_half_sum_le N
          _ = 2 * C₁ := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; linarith
    have hS2_le : ∑ k ∈ S2, ‖h (((2 : ℝ) ^ k)⁻¹ • x)‖ ≤ 2 * C₂ := by
      by_cases hne : S2.Nonempty
      · let k₁ := S2.max' hne
        have hk₁_mem : k₁ ∈ S2 := Finset.max'_mem S2 hne
        have hk₁_lt : (2 : ℝ) ^ k₁ < ‖x‖ := not_le.mp (Finset.mem_filter.mp hk₁_mem).2
        have hstep : ∑ k ∈ S2, ‖h (((2 : ℝ) ^ k)⁻¹ • x)‖ ≤
            ∑ k ∈ S2, C₂ * (1 / 2 : ℝ) ^ (k₁ - k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_le : k ≤ k₁ := Finset.le_max' S2 k hk
          have hnorm_pos : 0 < ‖((2 : ℝ) ^ k)⁻¹ • x‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]; positivity
          have hbd := h2 (((2 : ℝ) ^ k)⁻¹ • x)
          have hle_div : ‖h (((2 : ℝ) ^ k)⁻¹ • x)‖ ≤ C₂ / ‖((2 : ℝ) ^ k)⁻¹ • x‖ :=
            (le_div_iff₀' hnorm_pos).mpr hbd
          have hpow_eq : (2 : ℝ) ^ k / (2 : ℝ) ^ k₁ = (1 / 2 : ℝ) ^ (k₁ - k) := by
            have hk_split : k₁ = k + (k₁ - k) := (Nat.add_sub_cancel' hk_le).symm
            conv_lhs => rw [hk_split, pow_add]
            rw [one_div, inv_pow]
            field_simp
          calc
            ‖h (((2 : ℝ) ^ k)⁻¹ • x)‖
              ≤ C₂ / (((2 : ℝ) ^ k)⁻¹ * ‖x‖) := by
                rwa [norm_smul, Real.norm_of_nonneg (by positivity)] at hle_div
            _ = C₂ * ((2 : ℝ) ^ k / ‖x‖) := by field_simp
            _ ≤ C₂ * ((2 : ℝ) ^ k / (2 : ℝ) ^ k₁) := by
                gcongr
            _ = C₂ * (1 / 2 : ℝ) ^ (k₁ - k) := by rw [hpow_eq]
        refine hstep.trans ?_
        rw [← Finset.mul_sum]
        have hsub_sum : ∑ k ∈ S2, (1 / 2 : ℝ) ^ (k₁ - k) ≤ ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := by
          have himg : S2.image (fun k => k₁ - k) ⊆ Finset.range N := by
            intro j hj
            rw [Finset.mem_image] at hj
            obtain ⟨k, hk, rfl⟩ := hj
            rw [Finset.mem_range]
            have hk₁N : k₁ < N := Finset.mem_range.mp (Finset.mem_filter.mp hk₁_mem).1
            omega
          have hinj : Set.InjOn (fun k => k₁ - k) (S2 : Set ℕ) := by
            intro a ha b hb hab
            dsimp only at hab
            have ha' : a ≤ k₁ := Finset.le_max' S2 a ha
            have hb' : b ≤ k₁ := Finset.le_max' S2 b hb
            omega
          rw [← Finset.sum_image (fun a ha b hb => hinj ha hb)]
          exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
        calc
          C₂ * ∑ k ∈ S2, (1 / 2 : ℝ) ^ (k₁ - k)
            ≤ C₂ * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := by gcongr
          _ ≤ C₂ * 2 := by gcongr; exact geom_half_sum_le N
          _ = 2 * C₂ := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; linarith
    linarith

lemma hardy_top_fails {d : ℕ} (hd : 3 ≤ d) :
    ¬ ∃ C : ℝ≥0, ∀ u : SchwartzMap (Space d) ℂ, ZeroSphericalMean u →
      eLpNorm (fun x : Space d => u x / (‖x‖ : ℂ)) ⊤ volume ≤
        (C : ℝ≥0∞) * eLpNorm (absNabla u) ⊤ volume := by
  have hd1 : 1 ≤ d := by omega
  rintro ⟨C, hC⟩
  obtain ⟨C₁, hC₁, hbd1⟩ := absNabla_baseSchwartz_small_bound hd1
  obtain ⟨C₂, hC₂, hbd2⟩ := absNabla_baseSchwartz_large_bound hd1
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (C : ℝ) * (2 * C₁ + 2 * C₂))
  let g_k : ℕ → SchwartzMap (Space d) ℂ := fun k =>
    have hlam : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hcd : ContDiff ℝ ∞ (fun x : Space d => (((2 : ℝ) ^ k : ℝ) : ℂ) * baseFn hd1 (((2 : ℝ) ^ k)⁻¹ • x)) :=
      contDiff_const.mul ((contDiff_baseFn hd1).comp (contDiff_id.const_smul (((2 : ℝ) ^ k)⁻¹)))
    have hcs : HasCompactSupport (fun x : Space d => (((2 : ℝ) ^ k : ℝ) : ℂ) * baseFn hd1 (((2 : ℝ) ^ k)⁻¹ • x)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Space d) (2 * (2 : ℝ) ^ k)) ?_
      intro x hx
      rw [Function.mem_support] at hx
      rw [mem_closedBall_zero_iff]
      by_contra hgt
      push Not at hgt
      have hge2 : 2 ≤ ‖((2 : ℝ) ^ k)⁻¹ • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, le_div_iff₀ hlam]
        linarith
      exact hx (by simp [baseFn, radialBump_eq_zero one_lt_two hge2])
    hcs.toSchwartzMap hcd
  let uN : SchwartzMap (Space d) ℂ := ∑ k ∈ Finset.range N, g_k k
  have huN_apply : ∀ x : Space d,
      uN x = ∑ k ∈ Finset.range N, (((2 : ℝ) ^ k : ℝ) : ℂ) * baseFn hd1 (((2 : ℝ) ^ k)⁻¹ • x) := by
    intro x
    simp only [uN, sum_apply]
    rfl
  have huN_odd : ∀ x : Space d, uN (reflect0 hd1 x) = -uN x := by
    intro x
    rw [huN_apply, huN_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_smul, baseFn_odd]; ring
  have huN_zsm : ZeroSphericalMean uN := zeroSphericalMean_of_odd hd1 uN huN_odd
  have habsNabla_uN : ∀ x : Space d,
      absNabla uN x = ∑ k ∈ Finset.range N, absNabla (baseSchwartz hd1) (((2 : ℝ) ^ k)⁻¹ • x) := by
    intro x
    have hfour_sum : ∀ ξ : Space d,
        𝓕 (uN : Space d → ℂ) ξ = ∑ k ∈ Finset.range N, 𝓕 (g_k k : Space d → ℂ) ξ := by
      intro ξ
      have hsch : (𝓕 uN : SchwartzMap (Space d) ℂ) = ∑ k ∈ Finset.range N, 𝓕 (g_k k) := by
        exact map_sum (FourierTransform.fourierCLM ℂ (E := SchwartzMap (Space d) ℂ))
          g_k (Finset.range N)
      simpa [SchwartzMap.fourier_coe] using congr_arg (fun f : SchwartzMap (Space d) ℂ => f ξ) hsch
    have hsym_sum : ∀ ξ : Space d,
        absNablaSymbol uN ξ = ∑ k ∈ Finset.range N, absNablaSymbol (g_k k) ξ := by
      intro ξ
      simp only [absNablaSymbol, hfour_sum, Finset.smul_sum]
    rw [absNabla_eq_fourierInv, Real.fourierInv_eq]
    have hrew : (fun ξ : Space d => Real.fourierChar ⟪ξ, x⟫ • absNablaSymbol uN ξ) =
        fun ξ => ∑ k ∈ Finset.range N, Real.fourierChar ⟪ξ, x⟫ • absNablaSymbol (g_k k) ξ := by
      ext ξ; rw [hsym_sum, Finset.smul_sum]
    rw [hrew, integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Real.fourierInv_eq, ← absNabla_eq_fourierInv]
      exact absNabla_scale (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) (fun y => rfl) x
    · intro k _
      refine (integrable_absNablaSymbol (g_k k)).norm.mono' ?_ ?_
      · exact ((Real.continuous_fourierChar.comp (continuous_inner.comp
          (continuous_id.prodMk continuous_const))).smul (continuous_absNablaSymbol _)).aestronglyMeasurable
      · filter_upwards with ξ
        rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
  have hrhs_le : eLpNorm (absNabla uN) ⊤ volume ≤ ENNReal.ofReal (2 * C₁ + 2 * C₂) := by
    rw [eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x => ?_)
    rw [habsNabla_uN]
    exact (norm_sum_le _ _).trans (dyadic_sum_bound hC₁ hC₂ hbd1 hbd2 N x)
  have hlhs_ge : ENNReal.ofReal ((N : ℝ) / 2) ≤
      eLpNorm (fun x : Space d => uN x / (‖x‖ : ℂ)) ⊤ volume := by
    rw [eLpNorm_exponent_top]
    let U : Set (Space d) :=
      {x : Space d | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ (1 / 2 : ℝ) * ‖x‖ < x ⟨0, by omega⟩}
    have hU_open : IsOpen U := by
      have ho1 : IsOpen {x : Space d | 0 < ‖x‖} := isOpen_lt continuous_const continuous_norm
      have ho2 : IsOpen {x : Space d | ‖x‖ < 1} := isOpen_lt continuous_norm continuous_const
      have ho3 : IsOpen {x : Space d | (1 / 2 : ℝ) * ‖x‖ < x ⟨0, by omega⟩} :=
        isOpen_lt (continuous_const.mul continuous_norm)
          (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩ : Fin d)).continuous
      exact ho1.inter (ho2.inter ho3)
    have hU_ne : U.Nonempty := by
      refine ⟨(1 / 2 : ℝ) • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ), ?_⟩
      have hnorm : ‖(1 / 2 : ℝ) • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)‖ = 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), EuclideanSpace.single, PiLp.norm_single,
          norm_one, mul_one]
      have hcoord : ((1 / 2 : ℝ) • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) ⟨0, by omega⟩ = 1 / 2 := by
        simp
      refine ⟨by rw [hnorm]; norm_num, by rw [hnorm]; norm_num, ?_⟩
      rw [hnorm, hcoord]; norm_num
    have hU_pos : volume U ≠ 0 := (hU_open.measure_pos volume hU_ne).ne'
    have hae := ae_le_eLpNormEssSup (f := fun x : Space d => uN x / (‖x‖ : ℂ)) (μ := volume)
    have hex : ∃ x ∈ U, ‖uN x / (‖x‖ : ℂ)‖ₑ ≤
        eLpNormEssSup (fun x : Space d => uN x / (‖x‖ : ℂ)) volume := by
      by_contra hall
      push Not at hall
      have hsub : U ⊆ {x : Space d | ¬ ‖uN x / (‖x‖ : ℂ)‖ₑ ≤
          eLpNormEssSup (fun x : Space d => uN x / (‖x‖ : ℂ)) volume} := fun x hx =>
        not_le.mpr (hall x hx)
      have h0 : volume U = 0 := measure_mono_null hsub (ae_iff.mp hae)
      exact hU_pos h0
    obtain ⟨x, ⟨hx0, hx1, hxc⟩, hxle⟩ := hex
    refine le_trans ?_ hxle
    have huN_x : uN x = (N : ℂ) * ((x ⟨0, by omega⟩ : ℝ) : ℂ) := by
      rw [huN_apply]
      have hterm : ∀ k : ℕ, (((2 : ℝ) ^ k : ℝ) : ℂ) * baseFn hd1 (((2 : ℝ) ^ k)⁻¹ • x) =
          ((x ⟨0, by omega⟩ : ℝ) : ℂ) := by
        intro k
        have hlam : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have hle1 : ‖((2 : ℝ) ^ k)⁻¹ • x‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div,
            div_le_one (by positivity)]
          linarith
        simp only [baseFn, PiLp.smul_apply, smul_eq_mul, radialBump_eq_one one_lt_two hle1,
          Complex.ofReal_one, mul_one, Complex.ofReal_mul, Complex.ofReal_inv]
        have hne : (((2 : ℝ) ^ k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        field_simp
      simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [huN_x, ← ofReal_norm, Complex.norm_div, Complex.norm_mul, Complex.norm_natCast,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hx0.le, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hx0]
    nlinarith
  have hineq : ENNReal.ofReal ((N : ℝ) / 2) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (2 * C₁ + 2 * C₂) :=
    calc
      ENNReal.ofReal ((N : ℝ) / 2)
        ≤ eLpNorm (fun x : Space d => uN x / (‖x‖ : ℂ)) ⊤ volume := hlhs_ge
      _ ≤ (C : ℝ≥0∞) * eLpNorm (absNabla uN) ⊤ volume := hC uN huN_zsm
      _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (2 * C₁ + 2 * C₂) := by gcongr
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hineq
  linarith

end Mo248211

theorem OMA.solution : type_of% @OMA.S_mo_248211.main := by
  intro d hd p hp
  constructor
  · intro h
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    subst htop
    exact Mo248211.hardy_top_fails hd h
  · intro hptop
    exact Mo248211.hardy_lp_of_lt_top hd hp hptop
