import OMAStatements.S_mo_89292

open Set MeasureTheory Filter Real
open scoped ContDiff Topology ENNReal

namespace OMA.Mo89292

open S_mo_89292

noncomputable section

private def ray (θ r : ℝ) : ℝ × ℝ := (r * cos θ, r * sin θ)

private def y (t : ℝ) := sin (arsinh t)
private def z (t : ℝ) := cos (arsinh t)
private def q (t : ℝ) := (√(1 + t ^ 2))⁻¹
private def p (t : ℝ) := t * q t
private def coeff (t : ℝ) := 3 + y t + p t * z t
private def primitive (t : ℝ) := t * (3 + y t)

private lemma sqrt_pos' (t : ℝ) : 0 < √(1 + t ^ 2) := by positivity

private lemma dy (t : ℝ) : HasDerivAt y (z t * q t) t :=
  (hasDerivAt_arsinh t).sin

private lemma dz (t : ℝ) : HasDerivAt z (-y t * q t) t :=
  (hasDerivAt_arsinh t).cos

private lemma dq (t : ℝ) : HasDerivAt q (-p t * q t ^ 2) t := by
  have h : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id t).pow 2).const_add 1
  have hs := h.sqrt (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)
  have he : -p t * q t ^ 2 =
      -(2 * t / (2 * √(1 + t ^ 2))) / (√(1 + t ^ 2)) ^ 2 := by
    unfold p q
    field_simp [(sqrt_pos' t).ne']
  rw [he]
  exact hs.inv (sqrt_pos' t).ne'

private lemma dp (t : ℝ) : HasDerivAt p (q t ^ 3) t := by
  have he : q t ^ 3 = 1 * q t + t * (-p t * q t ^ 2) := by
    unfold p q
    field_simp [(sqrt_pos' t).ne']
    nlinarith [sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]
  rw [he]
  exact (hasDerivAt_id t).mul (dq t)

private lemma dprimitive (t : ℝ) : HasDerivAt primitive (coeff t) t := by
  have he : coeff t = 1 * (3 + y t) + t * (z t * q t) := by unfold coeff p; ring
  rw [he]
  exact (hasDerivAt_id t).mul ((dy t).const_add 3)

private lemma p_bound (t : ℝ) : |p t| ≤ 1 := by
  have h : |t| ≤ √(1 + t ^ 2) := by
    nlinarith [sq_abs t, abs_nonneg t, (sqrt_pos' t).le,
      sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]
  simpa [p, q, div_eq_mul_inv, abs_mul, abs_inv, abs_of_pos (sqrt_pos' t)] using
    (div_le_one (sqrt_pos' t)).2 h

private lemma q_bound (t : ℝ) : |q t| ≤ 1 := by
  have h : 1 ≤ √(1 + t ^ 2) := by
    nlinarith [(sqrt_pos' t).le, sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]
  simpa [q, abs_of_pos (inv_pos.mpr (sqrt_pos' t)), one_div] using
    (div_le_one (sqrt_pos' t)).2 h

private lemma coeff_bounds (t : ℝ) : 1 ≤ coeff t ∧ coeff t ≤ 5 := by
  have hy := abs_sin_le_one (arsinh t)
  have hz := abs_cos_le_one (arsinh t)
  have hpz : |p t * z t| ≤ 1 := by
    rw [abs_mul]
    simpa [z] using mul_le_mul (p_bound t) hz (abs_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)
  unfold coeff y
  constructor <;> linarith [(abs_le.mp hy).1, (abs_le.mp hy).2, (abs_le.mp hpz).1, (abs_le.mp hpz).2]

private def jetAlgebra : Subalgebra ℝ (ℝ → ℝ) :=
  Algebra.adjoin ℝ {y, z, p, q}

private lemma baseJets : y ∈ jetAlgebra ∧ z ∈ jetAlgebra ∧ p ∈ jetAlgebra ∧ q ∈ jetAlgebra := by
  exact ⟨Algebra.subset_adjoin (by simp), Algebra.subset_adjoin (by simp),
    Algebra.subset_adjoin (by simp), Algebra.subset_adjoin (by simp)⟩

private lemma jet_properties {f : ℝ → ℝ} (hf : f ∈ jetAlgebra) :
    ContDiff ℝ ∞ f ∧ (∃ C : ℝ, ∀ t, |f t| ≤ C) ∧ deriv f ∈ jetAlgebra := by
  have hq : ContDiff ℝ ∞ q := by
    unfold q
    exact ((contDiff_const.add (contDiff_id.pow 2)).sqrt (fun t => by positivity)).inv
      (fun t => (sqrt_pos' t).ne')
  rcases baseJets with ⟨hy, hz, hp, hqmem⟩
  change f ∈ Algebra.adjoin ℝ {y, z, p, q} at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨contDiff_arsinh.sin, ⟨1, fun _ => abs_sin_le_one _⟩,
        (show deriv y = z * q by funext t; exact (dy t).deriv) ▸ jetAlgebra.mul_mem hz hqmem⟩
    · exact ⟨contDiff_arsinh.cos, ⟨1, fun _ => abs_cos_le_one _⟩, by
        rw [show deriv z = -y * q by funext t; exact (dz t).deriv]
        exact jetAlgebra.mul_mem (jetAlgebra.neg_mem hy) hqmem⟩
    · exact ⟨contDiff_id.mul hq, ⟨1, p_bound⟩, by
        rw [show deriv p = q ^ 3 by funext t; exact (dp t).deriv]
        exact jetAlgebra.pow_mem hqmem _⟩
    · exact ⟨hq, ⟨1, q_bound⟩, by
        rw [show deriv q = -p * q ^ 2 by funext t; exact (dq t).deriv]
        exact jetAlgebra.mul_mem (jetAlgebra.neg_mem hp) (jetAlgebra.pow_mem hqmem _)⟩
  | algebraMap c =>
    change ContDiff ℝ ∞ (fun _ : ℝ => c) ∧ _ ∧ deriv (fun _ : ℝ => c) ∈ jetAlgebra
    exact ⟨contDiff_const, ⟨|c|, fun _ => le_rfl⟩, by
      rw [show deriv (fun _ : ℝ => c) = 0 by ext t; simp]
      exact jetAlgebra.zero_mem⟩
  | add f g _ _ hf hg =>
    rcases hf with ⟨hfs, ⟨C, hC⟩, hfd⟩
    rcases hg with ⟨hgs, ⟨D, hD⟩, hgd⟩
    refine ⟨hfs.add hgs, ⟨C + D, fun t => (abs_add_le (f t) (g t)).trans (add_le_add (hC t) (hD t))⟩, ?_⟩
    rw [show deriv (f + g) = deriv f + deriv g by
      funext t
      exact ((hfs.differentiable (by simp) t).hasDerivAt.add
        (hgs.differentiable (by simp) t).hasDerivAt).deriv]
    exact jetAlgebra.add_mem hfd hgd
  | mul f g _ _ hf hg =>
    rcases hf with ⟨hfs, ⟨C, hC⟩, hfd⟩
    rcases hg with ⟨hgs, ⟨D, hD⟩, hgd⟩
    refine ⟨hfs.mul hgs, ⟨C * D, fun t => ?_⟩, ?_⟩
    · exact (abs_mul (f t) (g t)).le.trans
        (mul_le_mul (hC t) (hD t) (abs_nonneg _) ((abs_nonneg _).trans (hC 0)))
    · rw [show deriv (f * g) = deriv f * g + f * deriv g by
        funext t
        exact ((hfs.differentiable (by simp) t).hasDerivAt.mul
          (hgs.differentiable (by simp) t).hasDerivAt).deriv]
      exact jetAlgebra.add_mem (jetAlgebra.mul_mem hfd ‹g ∈ _›) (jetAlgebra.mul_mem ‹f ∈ _› hgd)

private lemma coeff_mem : coeff ∈ jetAlgebra := by
  obtain ⟨hy, hz, hp, _⟩ := baseJets
  exact jetAlgebra.add_mem (jetAlgebra.add_mem (jetAlgebra.natCast_mem 3) hy)
    (jetAlgebra.mul_mem hp hz)

private lemma iter_mem (k : ℕ) : iteratedDeriv k coeff ∈ jetAlgebra := by
  induction k with
  | zero => simpa using coeff_mem
  | succ k ih => rw [iteratedDeriv_succ]; exact (jet_properties ih).2.2

private lemma primitive_mono : StrictMono primitive :=
  strictMono_of_deriv_pos fun t => by rw [(dprimitive t).deriv]; linarith [(coeff_bounds t).1]

private lemma primitive_surj : Function.Surjective primitive := by
  intro b
  let m := |b| + 1
  have hm : 0 < m := by dsimp [m]; positivity
  have hp (v : ℝ) : 2 ≤ 3 + y v := by unfold y; linarith [neg_one_le_sin (arsinh v)]
  have hlo := mul_le_mul_of_nonpos_left (hp (-m)) (by linarith : -m ≤ 0)
  have hhi := mul_le_mul_of_nonneg_left (hp m) hm.le
  have hb : b ∈ Icc (primitive (-m)) (primitive m) := ⟨
    hlo.trans (by dsimp [m]; linarith [neg_abs_le b]),
    (show b ≤ m * 2 by dsimp [m]; linarith [le_abs_self b]).trans hhi⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : -m ≤ m)
    (fun t _ => (dprimitive t).continuousAt.continuousWithinAt) hb
  exact ⟨t, ht⟩

private def transform : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective primitive primitive_mono primitive_surj

private def profile (r : ℝ) : ℝ := transform.symm (logProfile r)

private lemma profile_cont : Measurable profile :=
  transform.symm.toHomeomorph.continuous.measurable.comp measurable_log.neg

private lemma inverse_deriv (s : ℝ) :
    HasDerivAt transform.symm (coeff (transform.symm s))⁻¹ s :=
  (dprimitive (transform.symm s)).of_local_left_inverse
    transform.symm.toHomeomorph.continuous.continuousAt
    (by linarith [(coeff_bounds (transform.symm s)).1])
    (Eventually.of_forall fun s => transform.apply_symm_apply s)

private lemma profile_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt profile (-(coeff (profile r))⁻¹ * r⁻¹) r := by
  have hl : HasDerivAt logProfile (-r⁻¹) r := (hasDerivAt_log hr.ne').neg
  change HasDerivAt (⇑transform.symm ∘ logProfile) (-(coeff (profile r))⁻¹ * r⁻¹) r
  rw [neg_mul, ← mul_neg]
  exact (inverse_deriv (logProfile r)).comp r hl

private lemma profile_estimate {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    0 ≤ profile r ∧ profile r ≤ logProfile r := by
  have hlog : 0 ≤ logProfile r := by exact neg_nonneg.mpr (log_nonpos hr.1.le hr.2)
  have h0 : transform 0 = 0 := by change primitive 0 = _; simp [primitive]
  have hp : 0 ≤ profile r := transform.le_iff_le.mp (by simpa [h0, profile] using hlog)
  have hb : 1 ≤ 3 + y (profile r) := by unfold y; linarith [neg_one_le_sin (arsinh (profile r))]
  refine ⟨hp, ?_⟩
  have ha : primitive (profile r) = logProfile r := transform.apply_symm_apply _
  simpa only [mul_one] using (mul_le_mul_of_nonneg_left hb hp).trans_eq ha

private lemma profile_integrable :
    IntervalIntegrable (fun r => r * profile r) volume 0 1 := by
  refine (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).neg.mono_fun
    (measurable_id.mul profile_cont).aestronglyMeasurable ?_
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  obtain ⟨h₁, h₂⟩ := profile_estimate hr
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr.1.le h₁), Real.norm_eq_abs]
  change r * profile r ≤ |logProfile r|
  rw [abs_of_nonneg (h₁.trans h₂)]
  exact (mul_le_of_le_one_left h₁ hr.2).trans h₂

private lemma flux {r : ℝ} (hr : 0 < r) : r * coeff (profile r) * deriv profile r = -1 := by
  rw [(profile_deriv hr).deriv]
  field_simp [hr.ne', (show coeff (profile r) ≠ 0 by linarith [(coeff_bounds (profile r)).1])]

private lemma slope_integrable :
    IntervalIntegrable (fun r => r * deriv profile r) volume 0 1 := by
  refine (intervalIntegrable_const (μ := volume) (a := 0) (b := 1) (c := (1 : ℝ))).mono_fun
    (measurable_id.mul (measurable_deriv profile)).aestronglyMeasurable ?_
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have ha := (coeff_bounds (profile r)).1
  have hf : r * deriv profile r = -(coeff (profile r))⁻¹ := by
    rw [(profile_deriv hr.1).deriv]
    field_simp [hr.1.ne']
  rw [hf, Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr (by linarith)), Real.norm_eq_abs,
    abs_one]
  exact inv_le_one_of_one_le₀ ha

private lemma weak_equation
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hb : ∀ θ, φ (ray θ 1) = 0) :
    (∫ θ in -π..π,
      ∫ r in (0 : ℝ)..1, -(r * coeff (profile r) * deriv profile r) * deriv (φ ∘ ray θ) r) =
      (-2 * π) * φ (0, 0) := by
  have hinner (θ : ℝ) :
      (∫ r in (0 : ℝ)..1, -(r * coeff (profile r) * deriv profile r) * deriv (φ ∘ ray θ) r)
        = -φ (0, 0) := by
    have hd : ContDiff ℝ 1 (φ ∘ ray θ) := hφ.comp (by unfold ray; fun_prop)
    calc
      _ = ∫ r in (0 : ℝ)..1, deriv (φ ∘ ray θ) r := by
        apply intervalIntegral.integral_congr_ae'
        · filter_upwards with r hr
          rw [flux hr.1, neg_neg, one_mul]
        · filter_upwards with r hr
          exfalso
          linarith [hr.1, hr.2]
      _ = _ := by
        rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => hd.differentiable (by norm_num) t)
          ((hd.continuous_deriv le_rfl).intervalIntegrable 0 1)]
        simp only [Function.comp_apply, hb θ, zero_sub]
        simp [ray]
  simp_rw [hinner]
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

private lemma one_phase (T θ : ℝ) :
    ∃ r ∈ Ioo (0 : ℝ) 1, T < logProfile r ∧
      profile r = logProfile r / (3 + sin θ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((max T 0 + |θ|) / (2 * π))
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * π)] at hn
  let t := sinh (θ + n * (2 * π))
  have hphase : max T 0 < θ + n * (2 * π) := by linarith [neg_abs_le θ]
  have ht₀ : 0 < θ + n * (2 * π) := (le_max_right T 0).trans_lt hphase
  have ht := hphase.trans_le (self_le_sinh_iff.mpr ht₀.le)
  have hsin : y t = sin θ := by simp [y, t, arsinh_sinh, sin_add_nat_mul_two_pi]
  let b := primitive t
  have hc : 1 ≤ 3 + sin θ := by linarith [neg_one_le_sin θ]
  have htb : t ≤ b := by
    simpa only [b, primitive, hsin, mul_one] using
      mul_le_mul_of_nonneg_left hc ((le_max_right T 0).trans ht.le)
  have hT : T < b := (le_max_left T 0).trans_lt (ht.trans_le htb)
  have hb : 0 < b := (le_max_right T 0).trans_lt (ht.trans_le htb)
  refine ⟨exp (-b), ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)⟩, ?_, ?_⟩
  · simpa only [logProfile, log_exp, neg_neg] using hT
  · rw [logProfile, log_exp, neg_neg]
    have hu : profile (exp (-b)) = t := by
      change transform.symm (-log (exp (-b))) = t
      rw [log_exp, neg_neg]
      exact transform.symm_apply_apply t
    rw [hu, show b = t * (3 + sin θ) by simp only [b, primitive, hsin]]
    field_simp [show 3 + sin θ ≠ 0 by linarith]

private def radialSolution (x : ℝ × ℝ) := profile (radius x)

private def gradient (x : ℝ × ℝ) := (deriv profile (radius x) / radius x) • x

private lemma radius_cont : Continuous radius := by
  unfold radius
  fun_prop

private lemma disk_measurable : MeasurableSet disk :=
  (isOpen_lt radius_cont continuous_const).measurableSet

private lemma radius_ray (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) : radius (ray θ r) = r := by
  unfold radius ray
  change √((r * cos θ) ^ 2 + (r * sin θ) ^ 2) = r
  rw [show (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 by
    calc
      _ = r ^ 2 * (sin θ ^ 2 + cos θ ^ 2) := by ring
      _ = _ := by rw [sin_sq_add_cos_sq, mul_one],
    sqrt_sq hr]

private lemma gradient_ray (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    gradient (ray θ r) = deriv profile r • (cos θ, sin θ) := by
  unfold gradient
  rw [radius_ray θ hr.le]
  change (deriv profile r / r) • (r • (cos θ, sin θ)) = _
  rw [smul_smul, div_mul_cancel₀ _ hr.ne']

private def chart : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-π) π

private lemma chart_measurable : MeasurableSet chart :=
  measurableSet_Ioo.prod measurableSet_Ioo

private lemma chart_subset : chart ⊆ polarCoord.target := fun _ h => ⟨h.1.1, h.2⟩

private lemma chart_image : polarCoord.symm '' chart = polarCoord.source ∩ disk := by
  ext x
  constructor
  · rintro ⟨⟨r, θ⟩, h, rfl⟩
    refine ⟨polarCoord.symm.map_source (chart_subset h), ?_⟩
    change radius (ray θ r) < 1
    exact (radius_ray θ h.1.1.le).trans_lt h.1.2
  · rintro ⟨hx, hD⟩
    refine ⟨polarCoord x, ⟨⟨(polarCoord.map_source hx).1, hD⟩, (polarCoord.map_source hx).2⟩,
      polarCoord.left_inv hx⟩

private lemma source_disk_ae :
    (polarCoord.source ∩ disk : Set (ℝ × ℝ)) =ᵐ[volume] disk := by
  filter_upwards [polarCoord_source_ae_eq_univ] with x hx
  change (x ∈ polarCoord.source) = (x ∈ univ) at hx
  have h : x ∈ polarCoord.source := hx.mpr (mem_univ x)
  change (x ∈ polarCoord.source ∧ x ∈ disk) = (x ∈ disk)
  simp only [h, true_and]

private lemma integrable_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E}
    (hf : IntegrableOn (fun p : ℝ × ℝ => p.1 • f (polarCoord.symm p)) chart) :
    IntegrableOn f disk := by
  rw [← integrableOn_congr_set_ae source_disk_ae, ← chart_image]
  apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    volume chart_measurable (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    (polarCoord.symm.injOn.mono chart_subset) f).2
  refine hf.congr_fun (fun p hp => ?_) chart_measurable
  change p.1 • f (polarCoord.symm p) = |(fderivPolarCoordSymm p).det| • f (polarCoord.symm p)
  rw [det_fderivPolarCoordSymm, abs_of_pos hp.1.1]

-- The polar-coordinate chart omits a null ray and covers the disk up to this ray.
private lemma disk_integral (f : ℝ × ℝ → ℝ) (hf : IntegrableOn f disk) :
    (∫ x in disk, f x) =
      ∫ θ in -π..π, ∫ r in (0 : ℝ)..1, r * f (ray θ r) := by
  have hchart :
      IntegrableOn (fun p : ℝ × ℝ => p.1 • f (polarCoord.symm p)) chart := by
    have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      (g := f) volume chart_measurable (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      (polarCoord.symm.injOn.mono chart_subset)).1
      (by rw [chart_image, integrableOn_congr_set_ae source_disk_ae]; exact hf)
    refine hi.congr_fun (fun p hp => ?_) chart_measurable
    change |(fderivPolarCoordSymm p).det| • f (polarCoord.symm p) = p.1 • f (polarCoord.symm p)
    rw [det_fderivPolarCoordSymm, abs_of_pos hp.1.1]
  calc
    _ = ∫ x in polarCoord.symm '' chart, f x := by
      rw [chart_image, setIntegral_congr_set source_disk_ae]
    _ = ∫ p in chart, p.1 • f (polarCoord.symm p) := by
      rw [integral_image_eq_integral_abs_det_fderiv_smul
        volume chart_measurable (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
        (polarCoord.symm.injOn.mono chart_subset) f]
      refine setIntegral_congr_fun chart_measurable fun p hp => ?_
      rw [det_fderivPolarCoordSymm, abs_of_pos hp.1.1]
    _ = _ := by
      change Integrable _ ((volume.prod volume).restrict chart) at hchart
      change (∫ p, p.1 • f (polarCoord.symm p) ∂(volume.prod volume).restrict chart) = _
      unfold chart at hchart ⊢
      rw [← Measure.prod_restrict] at hchart ⊢
      rw [integral_prod_symm _ hchart, intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
        integral_Ioc_eq_integral_Ioo]
      congr 1
      funext θ
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      rfl

private lemma integrable_solution : IntegrableOn radialSolution disk := by
  apply integrable_chart
  have h := profile_integrable.1.mono_set Ioo_subset_Ioc_self
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-π) π) :=
    integrableOn_const (measure_Ioo_lt_top.ne)
  have hp := h.mul_prod hc
  rw [Measure.prod_restrict] at hp
  refine Integrable.congr hp ?_
  filter_upwards [ae_restrict_mem chart_measurable] with p hp
  change _ = p.1 * profile (radius (ray p.2 p.1))
  rw [radius_ray _ hp.1.1.le, mul_one]

private lemma gradient_measurable : Measurable gradient := by
  unfold gradient
  exact (((measurable_deriv profile).comp radius_cont.measurable).div radius_cont.measurable).smul
    measurable_id

private lemma integrable_gradient : IntegrableOn gradient disk := by
  apply integrable_chart
  have h := slope_integrable.1.mono_set Ioo_subset_Ioc_self
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-π) π) :=
    integrableOn_const (measure_Ioo_lt_top.ne)
  have hp := h.mul_prod hc
  rw [Measure.prod_restrict] at hp
  refine hp.mono ?_ ?_
  · exact (measurable_fst.smul (gradient_measurable.comp
      continuous_polarCoord_symm.measurable)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem chart_measurable] with p hp
    change ‖p.1 • gradient (ray p.2 p.1)‖ ≤ _
    rw [gradient_ray _ hp.1.1, smul_smul, norm_smul, mul_one, Real.norm_eq_abs,
      Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (max_le (abs_cos_le_one _) (abs_sin_le_one _))

private lemma line_deriv (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (θ r : ℝ) :
    deriv (φ ∘ ray θ) r = fderiv ℝ φ (ray θ r) (cos θ, sin θ) := by
  have hl : HasDerivAt (ray θ) (cos θ, sin θ) r := by
    unfold ray
    simpa only [one_mul, id_eq] using
      ((hasDerivAt_id r).mul_const (cos θ)).prodMk ((hasDerivAt_id r).mul_const (sin θ))
  exact (((hφ.differentiable one_ne_zero) (ray θ r)).hasFDerivAt.comp_hasDerivAt r hl).deriv

private lemma support_vanish {φ : ℝ × ℝ → ℝ} (hs : tsupport φ ⊆ disk)
    {x : ℝ × ℝ} (hx : x ∉ disk) : φ x = 0 ∧ fderiv ℝ φ x = 0 := by
  have ho : x ∉ tsupport φ := fun h => hx (hs h)
  constructor
  · by_contra hn
    exact ho (subset_closure hn)
  · by_contra hn
    exact ho (support_fderiv_subset ℝ hn)

private lemma cartesian_equation (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ disk) :
    (∫ x in disk, -coeff (radialSolution x) * fderiv ℝ φ x (gradient x)) =
      (-2 * π) * φ (0, 0) := by
  have hF := hφ.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hF
  let f := fun x => -coeff (radialSolution x) * fderiv ℝ φ x (gradient x)
  have hf : IntegrableOn f disk := by
    refine (integrable_gradient.norm.const_mul (5 * C)).mono' ?_ ?_
    · exact (((jet_properties coeff_mem).1.continuous.measurable.comp
        (profile_cont.comp radius_cont.measurable)).neg.mul
          (((continuous_fst.clm_apply continuous_snd :
              Continuous (fun p : ((ℝ × ℝ) →L[ℝ] ℝ) × (ℝ × ℝ) => p.1 p.2)).measurable).comp
            (hF.measurable.prodMk gradient_measurable))).aestronglyMeasurable
    · filter_upwards with x
      have hA := coeff_bounds (radialSolution x)
      have hn : 0 ≤ C := (norm_nonneg _).trans (hC x)
      calc
        ‖f x‖ = coeff (radialSolution x) * ‖fderiv ℝ φ x (gradient x)‖ := by
          simp [f, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hA.1)]
        _ ≤ 5 * C * ‖gradient x‖ := by
          calc
            _ ≤ coeff (radialSolution x) * (‖fderiv ℝ φ x‖ * ‖gradient x‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (zero_le_one.trans hA.1)
            _ ≤ _ := by
              simp only [← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hA.2 (hC x) (norm_nonneg _) (by norm_num)) (norm_nonneg _)
  change (∫ x in disk, f x) = _
  rw [disk_integral f hf, ← weak_equation φ hφ (fun θ =>
    (support_vanish hs (by simp [disk, radius_ray θ zero_le_one] : ray θ 1 ∉ disk)).1)]
  congr 1
  funext θ
  apply intervalIntegral.integral_congr_ae'
  · filter_upwards with r hr
    change r * (-coeff (radialSolution (ray θ r)) * fderiv ℝ φ (ray θ r) (gradient (ray θ r))) = _
    rw [gradient_ray _ hr.1, map_smul, smul_eq_mul, line_deriv φ hφ]
    simp only [radialSolution, radius_ray θ hr.1.le]
    ring
  · filter_upwards with r hr
    linarith [hr.1, hr.2]

private lemma unbounded_remainder (c M ε : ℝ) (hε : 0 < ε) :
    ∃ x : ℝ × ℝ, 0 < radius x ∧ radius x < min ε 1 ∧
      logProfile (radius x) / 8 ≤ |radialSolution x - c * logProfile (radius x)| ∧
      M < |radialSolution x - c * logProfile (radius x)| := by
  have hmin : 0 < min ε 1 := lt_min hε zero_lt_one
  have hd : ∃ (θ : ℝ), 1 / 8 ≤ |(3 + sin θ)⁻¹ - c| := by
    by_cases h : c ≤ 3 / 8
    · refine ⟨-(π / 2), ?_⟩
      rw [sin_neg, sin_pi_div_two, abs_of_nonneg (by norm_num; linarith)]
      norm_num
      linarith
    · refine ⟨π / 2, ?_⟩
      rw [sin_pi_div_two, abs_of_nonpos (by norm_num; linarith)]
      norm_num
      linarith
  obtain ⟨θ, hθ⟩ := hd
  obtain ⟨r, hr, hT, hphase⟩ := one_phase (max (8 * |M|) (logProfile (min ε 1))) θ
  refine ⟨ray θ r, ?_, ?_, ?_⟩
  all_goals rw [radius_ray θ hr.1.le]
  · exact hr.1
  · apply (log_lt_log_iff hr.1 hmin).mp
    have hh := (le_max_right (8 * |M|) (logProfile (min ε 1))).trans_lt hT
    unfold logProfile at hh
    linarith
  · have hp : 0 ≤ logProfile r := neg_nonneg.mpr (log_nonpos hr.1.le hr.2.le)
    have he : logProfile r / (3 + sin θ) - c * logProfile r =
        logProfile r * ((3 + sin θ)⁻¹ - c) := by rw [div_eq_mul_inv]; ring
    rw [radialSolution, radius_ray θ hr.1.le, hphase, he, abs_mul, abs_of_nonneg hp]
    have hM := (le_max_left (8 * |M|) (logProfile (min ε 1))).trans_lt hT
    have hgap := mul_le_mul_of_nonneg_left hθ hp
    constructor
    · calc
        logProfile r / 8 = logProfile r * (1 / 8) := by ring
        _ ≤ _ := hgap
    · exact (le_abs_self M).trans_lt ((by linarith : |M| < logProfile r * (1 / 8)).trans_le hgap)

private def slice (b : Bool) (y t : ℝ) : ℝ × ℝ := if b then (y, t) else (t, y)

private lemma slice_radius (b : Bool) (y t : ℝ) :
    radius (slice b y t) = √(t ^ 2 + y ^ 2) := by
  cases b <;> simp [radius, slice, add_comm]

private lemma param_bound (b : Bool) (y t : ℝ) : |t| ≤ radius (slice b y t) := by
  rw [slice_radius]
  nlinarith [sq_abs t, abs_nonneg t, sqrt_nonneg (t ^ 2 + y ^ 2),
    sq_sqrt (show 0 ≤ t ^ 2 + y ^ 2 by positivity), sq_nonneg y]

private lemma slice_deriv (b : Bool) (y t : ℝ) : HasDerivAt (slice b y) (axis b) t := by
  cases b
  · exact (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  · exact (hasDerivAt_const t y).prodMk (hasDerivAt_id t)

private lemma solution_slice_deriv (b : Bool) {y : ℝ} (hy : y ≠ 0) (t : ℝ) :
    HasDerivAt (radialSolution ∘ slice b y) (component b (gradient (slice b y t))) t := by
  have hpos : 0 < t ^ 2 + y ^ 2 := by positivity
  have hr : 0 < radius (slice b y t) := by rw [slice_radius]; exact sqrt_pos.2 hpos
  have hs : HasDerivAt (radius ∘ slice b y) (t / radius (slice b y t)) t := by
    simp_rw [Function.comp_def, slice_radius]
    have h := (((hasDerivAt_id t).pow 2).add_const (y ^ 2)).sqrt hpos.ne'
    simp only [Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one] at h
    have he : 2 * t / (2 * √(t ^ 2 + y ^ 2)) = t / √(t ^ 2 + y ^ 2) := by
      field_simp [(sqrt_pos.2 hpos).ne']
    rwa [he] at h
  have h := (profile_deriv hr).comp t hs
  rw [← (profile_deriv hr).deriv] at h
  have he : component b (gradient (slice b y t)) =
      deriv profile (radius (slice b y t)) * (t / radius (slice b y t)) := by
    cases b <;> simp [component, gradient, slice, smul_eq_mul] <;> ring
  rw [he]
  exact h

private lemma weak_gradient (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ disk) (b : Bool) :
    (∫ x in disk, radialSolution x * fderiv ℝ φ x (axis b) + component b (gradient x) * φ x) = 0 := by
  let f := fun x => radialSolution x * fderiv ℝ φ x (axis b) + component b (gradient x) * φ x
  have hF := hφ.continuous_fderiv one_ne_zero
  have haxis : Continuous (fun x => fderiv ℝ φ x (axis b)) :=
    hF.clm_apply continuous_const
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hF
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hcomp : IntegrableOn (fun x => component b (gradient x)) disk := by
    refine Integrable.mono integrable_gradient ?_ (Filter.Eventually.of_forall fun x => ?_)
    · cases b
      · exact gradient_measurable.fst.aestronglyMeasurable
      · exact gradient_measurable.snd.aestronglyMeasurable
    · cases b
      · exact le_max_left _ _
      · exact le_max_right _ _
  have hf : IntegrableOn f disk := by
    refine (integrable_solution.mul_bdd (c := C * ‖axis b‖) haxis.measurable.aestronglyMeasurable ?_).add
      (hcomp.mul_bdd hφ.continuous.measurable.aestronglyMeasurable (Filter.Eventually.of_forall hD))
    filter_upwards with x
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg (axis b)))
  have hzero (x : ℝ × ℝ) (hx : x ∉ disk) : f x = 0 := by
    simp [f, (support_vanish hs hx).1, (support_vanish hs hx).2]
  have hfglob : Integrable f := by
    have hi := hf.integrable_indicator disk_measurable
    refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ disk
    · simp [hx]
    · simp [hx, hzero x hx]
  change (∫ x in disk, f x) = 0
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hl : (∫ x, f x) = ∫ y, ∫ t, f (slice b y t) := by
    cases b
    · exact integral_prod_symm f hfglob
    · exact integral_prod f hfglob
  -- Almost every coordinate line avoids the singularity and admits ordinary integration by parts.
  have hli : ∀ᵐ y : ℝ, Integrable (fun t => f (slice b y t)) := by
    cases b
    · exact hfglob.prod_left_ae
    · exact hfglob.prod_right_ae
  have hy0 : ∀ᵐ y : ℝ, y ≠ 0 := by
    rw [ae_iff]
    simp
  rw [hl]
  calc
    _ = ∫ _ : ℝ, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [hli, hy0] with y hy hy0
      let H := fun t => radialSolution (slice b y t) * φ (slice b y t)
      have dH (t : ℝ) : HasDerivAt H (f (slice b y t)) t := by
        have htest := ((hφ.differentiable one_ne_zero (slice b y t)).hasFDerivAt).comp_hasDerivAt
          t (slice_deriv b y t)
        change HasDerivAt ((radialSolution ∘ slice b y) * (φ ∘ slice b y)) _ t
        simpa only [f, Function.comp_apply, add_comm] using
          (solution_slice_deriv b hy0 t).mul htest
      have hout (t : ℝ) (ht : t ∉ Ioc (-1 : ℝ) 1) : slice b y t ∉ disk := by
        have habs : 1 ≤ |t| := by
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with ht | ht
          · linarith [neg_le_abs t]
          · linarith [le_abs_self t]
        exact fun hh => (not_lt_of_ge (habs.trans (param_bound b y t))) hh
      have hleft : slice b y (-1) ∉ disk := hout (-1) (by simp)
      have hright : slice b y 1 ∉ disk := fun h =>
        (not_lt_of_ge (by simpa using param_bound b y 1)) h
      calc
        _ = ∫ t in (-1 : ℝ)..1, f (slice b y t) := by
          rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
            setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => hzero _ (hout t ht))]
        _ = H 1 - H (-1) := by
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dH t)
            hy.intervalIntegrable
        _ = 0 := by simp [H, (support_vanish hs hleft).1, (support_vanish hs hright).1]
    _ = 0 := by simp

end
end OMA.Mo89292

open OMA.S_mo_89292 OMA.Mo89292

theorem OMA.solution : type_of% @OMA.S_mo_89292.main := by
  exact ⟨coeff, radialSolution, gradient, (jet_properties coeff_mem).1,
    fun k => (jet_properties (iter_mem k)).2.1, coeff_bounds,
    integrable_solution, integrable_gradient, weak_gradient, cartesian_equation,
    unbounded_remainder⟩
