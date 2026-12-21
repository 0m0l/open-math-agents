import OMAStatements.S_mo_330947

-- Problem: Can we approximate harmonic maps which are a.e. orientation-preserving with maps which preserve orientation globally?
-- Statement: statements/mo-330947.lean (declaration OMA.S_mo_330947.main)
-- Credit: @mjkang-estrella

namespace OMAHarmonicSquare

open Complex Metric MeasureTheory Set Real InnerProductSpace Filter
open scoped Real Interval ENNReal Topology ContDiff

private def disk : Set ℂ := Metric.ball 0 1

private def closedDisk : Set ℂ := Metric.closedBall 0 1

private noncomputable def jacobian (D : ℂ →L[ℝ] ℂ) : ℝ :=
  (D 1).re * (D Complex.I).im - (D 1).im * (D Complex.I).re

private noncomputable def energy (F f : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z in disk, ENNReal.ofReal
    (‖F z - f z‖ ^ 2 +
      ‖fderiv ℝ F z 1 - fderiv ℝ f z 1‖ ^ 2 +
      ‖fderiv ℝ F z Complex.I - fderiv ℝ f z Complex.I‖ ^ 2)

private theorem disk_average_zero {q : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hq : DifferentiableOn ℂ q (closedBall 0 R)) :
    (∫ w in ball (0 : ℂ) R, q w) = (π * R ^ 2) • q 0 := by
  let P : ℝ × ℝ → ℂ := fun p => p.1 • q (Complex.polarCoord.symm p)
  let rectangle := Ioo (0 : ℝ) R ×ˢ Ioo (-π) π
  have point (p : ℝ × ℝ) :
      Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
  have cont : ContinuousOn P (Icc (0 : ℝ) R ×ˢ Icc (-π) π) := by
    apply continuous_fst.continuousOn.smul
    refine hq.continuousOn.comp ?_ ?_
    · have hp : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) *
          ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * I) := by fun_prop
      convert hp.continuousOn using 1
      ext p
      exact Complex.polarCoord_symm_apply p
    · rintro p ⟨hp, _⟩
      simp [mem_closedBall, abs_of_nonneg hp.1, hp.2]
  have hP : IntegrableOn P rectangle (volume : Measure (ℝ × ℝ)) :=
    (cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have polar :
      (∫ w in ball (0 : ℂ) R, q w) = ∫ p in rectangle, P p := by
    rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
    change (∫ p in Complex.polarCoord.target,
      p.1 • (ball (0 : ℂ) R).indicator q (Complex.polarCoord.symm p)) = _
    have hp : ∀ p ∈ Complex.polarCoord.target,
        p.1 • (ball (0 : ℂ) R).indicator q (Complex.polarCoord.symm p) =
          rectangle.indicator P p := by
      intro p hp
      rw [Complex.polarCoord_target] at hp
      obtain ⟨hp₁, hp₂⟩ := hp
      have heq : Complex.polarCoord.symm p ∈ ball (0 : ℂ) R ↔ p ∈ rectangle := by
        simp [rectangle, mem_ball,
          abs_of_pos (mem_Ioi.mp hp₁), mem_Ioi.mp hp₁, hp₂]
      by_cases hr : p ∈ rectangle
      · rw [indicator_of_mem hr, indicator_of_mem (heq.mpr hr)]
      · rw [indicator_of_notMem hr, indicator_of_notMem (heq.not.mpr hr), smul_zero]
    rw [setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet hp,
      setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      inter_eq_right.mpr]
    rw [Complex.polarCoord_target]
    exact prod_mono (fun _ hx => hx.1) Subset.rfl
  have angle (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) R) :
      (∫ θ in Ioo (-π) π, q (circleMap 0 r θ)) = (2 * π) • q 0 := by
    have hav : circleAverage q 0 r = q 0 := by
      apply DiffContOnCl.circleAverage
      rw [abs_of_pos hr.1]
      exact hq.diffContOnCl_ball (closedBall_subset_closedBall hr.2.le)
    rw [circleAverage_eq_integral_add (-π)] at hav
    rw [intervalIntegral.integral_comp_add_right (fun θ ↦ q (circleMap 0 r θ))] at hav
    rw [zero_add, show 2 * π + -π = π by ring,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo] at hav
    rw [← hav, smul_smul, mul_inv_cancel₀ (by positivity : 2 * π ≠ 0), one_smul]
  rw [polar]
  change (∫ p, P p ∂(volume : Measure (ℝ × ℝ)).restrict rectangle) = _
  have prod_eq : (volume : Measure (ℝ × ℝ)).restrict rectangle =
      (volume.restrict (Ioo (0 : ℝ) R)).prod (volume.restrict (Ioo (-π) π)) :=
    (Measure.prod_restrict _ _).symm
  change Integrable P ((volume : Measure (ℝ × ℝ)).restrict rectangle) at hP
  rw [prod_eq] at hP ⊢
  rw [integral_prod _ hP]
  calc
    (∫ r in Ioo (0 : ℝ) R, ∫ θ in Ioo (-π) π, P (r, θ)) =
        ∫ r in Ioo (0 : ℝ) R, r • ((2 * π) • q 0) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      simp only [P, point]
      rw [integral_smul, angle r hr]
    _ = (π * R ^ 2) • q 0 := by
      rw [integral_smul_const, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hR.le, integral_id, smul_smul]
      congr 1
      ring

private theorem translated_ball (z : ℂ) (R : ℝ) :
    (fun w : ℂ => z + w) ⁻¹' ball z R = ball 0 R := by
  ext w
  simp [Metric.mem_ball, dist_eq_norm]

private theorem disk_average {q : ℂ → ℂ} {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hq : DifferentiableOn ℂ q (closedBall z R)) :
    (∫ w in ball z R, q w) = (π * R ^ 2) • q z := by
  have hadd : DifferentiableOn ℂ (fun w : ℂ => z + w) (closedBall 0 R) :=
    by fun_prop
  have hmap : MapsTo (fun w : ℂ => z + w) (closedBall 0 R) (closedBall z R) := by
    intro w hw
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have h := disk_average_zero hR (hq.comp hadd hmap)
  have ht := (measurePreserving_add_left (volume : Measure ℂ) z).setIntegral_preimage_emb
    (measurableEmbedding_addLeft z) q (ball z R)
  rw [translated_ball] at ht
  rw [← ht]
  simpa [Function.comp_def] using h

private theorem disk_bound {q : ℂ → ℂ} {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hq : DifferentiableOn ℂ q (closedBall z R)) :
    (π * R ^ 2) * ‖q z‖ ≤
      (π * R ^ 2) / 4 + ∫ w in ball z R, ‖q w‖ ^ 2 := by
  have h1 : IntegrableOn (fun w => ‖q w‖) (ball z R) :=
    (hq.continuousOn.norm.integrableOn_compact (isCompact_closedBall z R)).mono_set ball_subset_closedBall
  have h2 : IntegrableOn (fun w => ‖q w‖ ^ 2) (ball z R) :=
    ((hq.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall z R)).mono_set
      ball_subset_closedBall
  have hconst : IntegrableOn (fun _ : ℂ => (1 / 4 : ℝ)) (ball z R) :=
    integrableOn_const (measure_ball_lt_top.ne)
  have hnonneg : 0 ≤ π * R ^ 2 := by positivity
  calc
    (π * R ^ 2) * ‖q z‖ = ‖∫ w in ball z R, q w‖ := by
      rw [disk_average hR hq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    _ ≤ ∫ w in ball z R, ‖q w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w in ball z R, (1 / 4 : ℝ) + ‖q w‖ ^ 2 := by
      apply setIntegral_mono_on h1 (hconst.add h2) measurableSet_ball
      intro w _
      change ‖q w‖ ≤ 1 / 4 + ‖q w‖ ^ 2
      nlinarith [sq_nonneg (‖q w‖ - 1 / 2)]
    _ = (π * R ^ 2) / 4 + ∫ w in ball z R, ‖q w‖ ^ 2 := by
      rw [integral_add hconst h2, setIntegral_const, measureReal_def, Complex.volume_ball,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
        ENNReal.coe_toReal, NNReal.coe_real_pi, smul_eq_mul]
      ring

private noncomputable def complexPartial (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ F z 1 - I * fderiv ℝ F z I

private theorem differentiable_complexPartial {F : ℂ → ℂ} {z : ℂ}
    (h : HarmonicAt F z) : DifferentiableAt ℂ (complexPartial F) z := by
  have hr := HarmonicAt.differentiableAt_complex_partial (h.comp_CLM reCLM)
  have hi := HarmonicAt.differentiableAt_complex_partial (h.comp_CLM imCLM)
  apply (hr.add (hi.const_mul I)).congr_of_eventuallyEq
  have hdiff : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ F w := by
    filter_upwards [h.1.eventually (by norm_num)] with w hw
    exact hw.differentiableAt (by norm_num)
  filter_upwards [hdiff] with w hw
  have hre := (reCLM.hasFDerivAt.comp w hw.hasFDerivAt).fderiv
  have him := (imCLM.hasFDerivAt.comp w hw.hasFDerivAt).fderiv
  simp only [Pi.add_apply]
  rw [hre, him]
  apply Complex.ext <;> simp [complexPartial] <;> ring

private theorem complexPartial_ne_zero {D : ℂ →L[ℝ] ℂ} (hD : 0 < jacobian D) :
    D 1 - I * D I ≠ 0 := by
  intro hz
  have hr := congrArg Complex.re (sub_eq_zero.mp hz)
  have hi := congrArg Complex.im (sub_eq_zero.mp hz)
  simp only [mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add] at hr hi
  dsimp [jacobian] at hD
  rw [hr, hi] at hD
  nlinarith [sq_nonneg (D I).re, sq_nonneg (D I).im]

private theorem square_derivative (z w : ℂ) :
    fderiv ℝ (fun v : ℂ => v ^ 2) z w = (2 * z) * w := by
  have h := ((hasDerivAt_id z).pow 2).hasFDerivAt.restrictScalars ℝ
  simpa [pow_one, Pi.pow_def, id_def, mul_smul_comm, mul_comm w, mul_assoc] using
    congrArg (fun L : ℂ →L[ℝ] ℂ => L w) h.fderiv

private theorem square_partial (z : ℂ) : complexPartial (fun w : ℂ => w ^ 2) z = 4 * z := by
  rw [complexPartial, square_derivative, square_derivative, mul_one]
  calc
    2 * z - I * (2 * z * I) = 2 * z - (I * I) * (2 * z) := by ring
    _ = 4 * z := by rw [I_mul_I]; ring

private theorem small_derivative_error {F : ℂ → ℂ} {z : ℂ}
    (hF : HarmonicOnNhd F disk) (hz : z ∈ closedBall (0 : ℂ) (1 / 2))
    (hE : energy F (fun w : ℂ => w ^ 2) < ENNReal.ofReal (π / 128)) :
    ‖complexPartial F z - 4 * z‖ < 1 / 2 := by
  let q : ℂ → ℂ := fun w => complexPartial F w - 4 * w
  have hsub : closedBall z (1 / 4) ⊆ disk := by
    intro w hw
    change dist w 0 < 1
    have hh := dist_triangle w z (0 : ℂ)
    have hw' := Metric.mem_closedBall.mp hw
    have hz' := Metric.mem_closedBall.mp hz
    linarith
  have hq : DifferentiableOn ℂ q (closedBall z (1 / 4)) := by
    intro w hw
    have hlin : DifferentiableAt ℂ (fun w : ℂ => 4 * w) w := by fun_prop
    exact ((differentiable_complexPartial (hF w (hsub hw))).sub hlin).differentiableWithinAt
  have hupper : (∫⁻ w in ball z (1 / 4), ENNReal.ofReal (‖q w‖ ^ 2)) ≤
      ENNReal.ofReal 2 * energy F (fun w : ℂ => w ^ 2) := by
    refine (lintegral_mono_set (ball_subset_closedBall.trans hsub)).trans ?_
    rw [energy, ← lintegral_const_mul']
    · apply lintegral_mono
      intro w
      dsimp only
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply ENNReal.ofReal_le_ofReal
      dsimp [q]
      rw [← square_partial, complexPartial, complexPartial]
      set a := fderiv ℝ F w 1 - fderiv ℝ (fun v : ℂ => v ^ 2) w 1
      set b := fderiv ℝ F w I - fderiv ℝ (fun v : ℂ => v ^ 2) w I
      have heq : fderiv ℝ F w 1 - I * fderiv ℝ F w I -
          (fderiv ℝ (fun v : ℂ => v ^ 2) w 1 - I * fderiv ℝ (fun v : ℂ => v ^ 2) w I) =
          a - I * b := by dsimp [a, b]; ring
      rw [heq]
      have ht : ‖a - I * b‖ ≤ ‖a‖ + ‖b‖ := by
        simpa [norm_mul] using norm_sub_le a (I * b)
      have hs : ‖a - I * b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by gcongr
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖F w - w ^ 2‖)]
    · exact ENNReal.ofReal_ne_top
  have hqint : IntegrableOn (fun w => ‖q w‖ ^ 2) (ball z (1 / 4)) :=
    ((hq.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall z (1 / 4))).mono_set
      ball_subset_closedBall
  have hsq : (∫ w in ball z (1 / 4), ‖q w‖ ^ 2) < π / 64 := by
    have hmul : ENNReal.ofReal 2 * energy F (fun w : ℂ => w ^ 2) <
        ENNReal.ofReal (π / 64) := by
      have hm := ENNReal.mul_lt_mul_right (a := ENNReal.ofReal 2)
        (by norm_num) ENNReal.ofReal_ne_top hE
      rwa [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        show 2 * (π / 128) = π / 64 by ring] at hm
    have hh := hupper.trans_lt hmul
    rw [← ofReal_integral_eq_lintegral_ofReal hqint (Eventually.of_forall (fun w => sq_nonneg _))] at hh
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < π / 64)).mp hh
  have h := disk_bound (by norm_num : (0 : ℝ) < 1 / 4) hq
  have hle : (π * (1 / 4) ^ 2) * ‖q z‖ < (π * (1 / 4) ^ 2) * (1 / 2) := by
    linarith
  exact lt_of_mul_lt_mul_left hle (by positivity)

private theorem uniqueDiff_closedDisk : UniqueDiffOn ℝ closedDisk := by
  apply uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
  rw [interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
  exact ⟨0, mem_ball_self (by norm_num)⟩

private theorem square_jacobian_pos :
    ∀ᵐ z : ℂ ∂volume.restrict closedDisk,
      0 < jacobian (fderivWithin ℝ (fun w : ℂ => w ^ 2) closedDisk z) := by
  have hmem : ∀ᵐ z ∂volume.restrict closedDisk, z ∈ closedDisk :=
    ae_restrict_mem measurableSet_closedBall
  have hne : ∀ᵐ z : ℂ ∂volume.restrict closedDisk, z ≠ 0 :=
    (volume.restrict closedDisk).ae_ne 0
  filter_upwards [hmem, hne] with z hz hz0
  have hf : AnalyticAt ℂ (fun w : ℂ => w ^ 2) z := analyticAt_id.pow 2
  rw [fderivWithin_eq_fderiv (uniqueDiff_closedDisk z hz)
    (hf.restrictScalars (𝕜 := ℝ)).differentiableAt]
  dsimp [jacobian]
  rw [square_derivative, square_derivative]
  simp only [mul_one, mul_re, mul_im, I_re, I_im, mul_zero, mul_one,
    zero_sub, add_zero]
  have hn := Complex.normSq_pos.mpr hz0
  simp only [Complex.normSq_apply] at hn
  norm_num
  nlinarith

private theorem no_approx_square :
    ¬ ∃ F : ℕ → ℂ → ℂ,
      (∀ n, HarmonicOnNhd (F n) disk ∧ DifferentiableOn ℝ (F n) closedDisk ∧
        ∀ z ∈ closedDisk, 0 < jacobian (fderivWithin ℝ (F n) closedDisk z)) ∧
      (∀ n, energy (F n) (fun z : ℂ => z ^ 2) < ⊤) ∧
      Tendsto (fun n => energy (F n) (fun z : ℂ => z ^ 2)) atTop (𝓝 0) := by
  rintro ⟨F, hF, _, ht⟩
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds
    (by simp [Real.pi_pos] : (0 : ℝ≥0∞) < ENNReal.ofReal (π / 128)))).exists
  have hclose (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (1 / 2)) :=
    small_derivative_error (hF n).1 hz hn
  let Q := complexPartial (F n)
  have disk_mono : closedBall (0 : ℂ) (1 / 2) ⊆ disk :=
    closedBall_subset_ball (by norm_num)
  have hQ : ∀ z ∈ closedBall (0 : ℂ) (1 / 2), Q z ≠ 0 := by
    intro z hz
    have hdisk := disk_mono hz
    have hc : z ∈ closedDisk := ball_subset_closedBall hdisk
    have hu : UniqueDiffWithinAt ℝ closedDisk z :=
      uniqueDiff_closedDisk z hc
    have hdiff : DifferentiableAt ℝ (F n) z :=
      ((hF n).1 z hdisk).1.differentiableAt (by norm_num)
    have hj := (hF n).2.2 z hc
    rw [fderivWithin_eq_fderiv hu hdiff] at hj
    exact complexPartial_ne_zero hj
  have hinv : DifferentiableOn ℂ (fun z => (Q z)⁻¹) (closedBall 0 (1 / 2)) := by
    intro z hz
    exact ((differentiable_complexPartial ((hF n).1 z (disk_mono hz))).inv
      (hQ z hz)).differentiableWithinAt
  have hbound : ∀ z ∈ frontier (ball (0 : ℂ) (1 / 2)), ‖(Q z)⁻¹‖ ≤ (1 : ℝ) := by
    intro z hz
    have hs : z ∈ sphere (0 : ℂ) (1 / 2) := frontier_ball_subset_sphere hz
    have hz' : ‖z‖ = 1 / 2 := by simpa [mem_sphere, dist_eq_norm] using hs
    have h := hclose z (sphere_subset_closedBall hs)
    have ht' := norm_add_le (4 * z - Q z) (Q z)
    rw [sub_add_cancel, norm_sub_rev, norm_mul, hz'] at ht'
    change ‖Q z - 4 * z‖ < 1 / 2 at h
    have hlarge : 1 ≤ ‖Q z‖ := by norm_num at ht'; linarith
    rw [norm_inv]
    exact (inv_le_one₀ (by positivity)).2 hlarge
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hinv.diffContOnCl_ball Subset.rfl) hbound
    (subset_closure (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))
  have h0 := hclose 0 (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hpos : 0 < ‖Q 0‖ := norm_pos_iff.mpr
    (hQ 0 (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 2)))
  rw [norm_inv] at hmax
  have hlarge := (inv_le_one₀ hpos).mp hmax
  change ‖Q 0 - 4 * 0‖ < 1 / 2 at h0
  simp at h0
  linarith

open OMA.S_mo_330947 (ballOpen ballClosed admissible valueError derivativeError finiteEnergy
  distanceSq)

private theorem jacobian_eq (f : ℂ → ℂ) (z : ℂ) :
    OMA.S_mo_330947.jacobian f z = jacobian (fderivWithin ℝ f closedDisk z) := by
  let D := fderivWithin ℝ f closedDisk z
  change D.toLinearMap.det = jacobian D
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    jacobian, mul_comm]

private theorem energy_le_distanceSq {F f : ℂ → ℂ} (hF : admissible F)
    (hf : admissible f) (hfin : finiteEnergy F f) :
    energy F f ≤ ENNReal.ofReal (2 * distanceSq F f) := by
  let error : ℂ → ℝ := fun z => 2 * (valueError F f z + derivativeError F f z)
  have hint : IntegrableOn error ballOpen := (hfin.1.add hfin.2).const_mul 2
  have hnonneg : ∀ z, 0 ≤ error z := by
    intro z
    dsimp [error, valueError, derivativeError]
    positivity
  have hIntegral : (∫ z in ballOpen, error z) = 2 * distanceSq F f := by
    exact integral_const_mul 2 _
  unfold energy
  rw [← hIntegral, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnonneg)]
  apply lintegral_mono_ae
  have hmem : ∀ᵐ z : ℂ ∂volume.restrict disk, z ∈ disk :=
    ae_restrict_mem measurableSet_ball
  filter_upwards [hmem] with z hz
  have hu := uniqueDiff_closedDisk z (ball_subset_closedBall hz)
  have hFd := (hF.2.1 z hz).differentiableAt
  have hfd := (hf.2.1 z hz).differentiableAt
  let D := fderiv ℝ F z - fderiv ℝ f z
  have hone : ‖D 1‖ ≤ ‖D‖ := by simpa using D.le_opNorm (1 : ℂ)
  have hi : ‖D Complex.I‖ ≤ ‖D‖ := by simpa using D.le_opNorm Complex.I
  apply ENNReal.ofReal_le_ofReal
  change ‖F z - f z‖ ^ 2 + ‖D 1‖ ^ 2 + ‖D Complex.I‖ ^ 2 ≤
    2 * (‖F z - f z‖ ^ 2 +
      ‖fderivWithin ℝ F closedDisk z - fderivWithin ℝ f closedDisk z‖ ^ 2)
  rw [fderivWithin_eq_fderiv hu hFd, fderivWithin_eq_fderiv hu hfd]
  linarith [pow_le_pow_left₀ (norm_nonneg _) hone 2,
    pow_le_pow_left₀ (norm_nonneg _) hi 2, sq_nonneg ‖F z - f z‖]

end OMAHarmonicSquare

open OMAHarmonicSquare
open OMA.S_mo_330947 (ballClosed ballOpen admissible distanceSq)
open Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330947.main) := by
  intro h
  let f : ℂ → ℂ := fun z => z ^ 2
  have hf : ∀ z, AnalyticAt ℂ f z := fun z => analyticAt_id.pow 2
  have hsmooth : ContDiffOn ℝ ∞ f ballClosed := by
    dsimp [f]
    fun_prop
  have hadm : admissible f :=
    ⟨hsmooth.differentiableOn (by simp), fun z _ => (hf z).restrictScalars,
      fun z _ => (hf z).harmonicAt⟩
  have hpos : ∀ᵐ z : ℂ ∂volume.restrict ballClosed, 0 < OMA.S_mo_330947.jacobian f z := by
    simp only [jacobian_eq]
    exact square_jacobian_pos
  obtain ⟨F, hF, ht⟩ :=
    h 2 (by norm_num) ℂ Complex.finrank_real_complex f hsmooth hadm hpos
  have hle (k : ℕ) : energy (F k) f ≤ ENNReal.ofReal (2 * distanceSq (F k) f) :=
    energy_le_distanceSq (hF k).1 hadm (hF k).2.1
  have ht' : Tendsto (fun k => ENNReal.ofReal (2 * distanceSq (F k) f)) atTop (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => ENNReal.ofReal (2 * r)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using (hc.tendsto 0).comp ht
  apply no_approx_square
  refine ⟨F, ?_, fun k => (hle k).trans_lt ENNReal.ofReal_lt_top, ?_⟩
  · intro k
    refine ⟨(hF k).1.2.2, (hF k).1.1, fun z hz => ?_⟩
    simpa only [← jacobian_eq] using (hF k).2.2 z hz
  · exact tendsto_const_nhds.squeeze ht' (fun _ => zero_le) hle
