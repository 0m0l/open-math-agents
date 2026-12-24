import OMAStatements.S_mo_326081
-- Credit: @evstki

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open OMA.S_mo_326081

namespace OMA.P_mo_326081

variable {E : Type} [MeasurableSpace E]

private def tail (μ : Measure E) (f : E → ℝ) (t : ℝ) : ℝ≥0∞ :=
  μ {x | t < |f x|}

private lemma tail_antitone (μ : Measure E) (f : E → ℝ) : Antitone (tail μ f) :=
  fun _ _ hab => measure_mono fun _ hx => hab.trans_lt hx

/-- The generalized inverse of the distribution function, with values in the extended reals. -/
private noncomputable def rearr (μ : Measure E) (f : E → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ (_ : ENNReal.ofReal s < tail μ f t), ENNReal.ofReal t

private lemma rearr_antitone (μ : Measure E) (f : E → ℝ) : Antitone (rearr μ f) := by
  intro a b hab
  exact iSup_le fun t => iSup_le fun ht =>
    le_iSup_of_le t (le_iSup (fun _ => ENNReal.ofReal t) ((ENNReal.ofReal_le_ofReal hab).trans_lt ht))

private lemma lt_rearr_iff (μ : Measure E) (f : E → ℝ) {s t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal t < rearr μ f s ↔ ENNReal.ofReal s < tail μ f t := by
  simp only [rearr, lt_iSup_iff, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]
  constructor
  · rintro ⟨u, hu, htu⟩
    exact hu.trans_le (tail_antitone μ f htu.le)
  · intro h
    let A (r : {r : ℚ // t < (r : ℝ)}) : Set E := {x | (r.val : ℝ) < |f x|}
    have hA : Directed (· ⊆ ·) A := by
      intro i j
      refine ⟨min i j, fun x hx => ?_, fun x hx => ?_⟩
      · exact lt_of_le_of_lt (show (((min i j).val : ℚ) : ℝ) ≤ (i.val : ℝ) by
          exact_mod_cast min_le_left i.val j.val) hx
      · exact lt_of_le_of_lt (show (((min i j).val : ℚ) : ℝ) ≤ (j.val : ℝ) by
          exact_mod_cast min_le_right i.val j.val) hx
    have hu : {x | t < |f x|} = ⋃ i, A i := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun hx => let ⟨r, hr, hr'⟩ := exists_rat_btwn hx; ⟨⟨r, hr⟩, hr'⟩,
        fun ⟨i, hi⟩ => i.property.trans hi⟩
    rw [tail, hu, hA.measure_iUnion, lt_iSup_iff] at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i.val, hi, i.property⟩

private noncomputable def weight (a t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (t ^ (a - 1))

private lemma weight_measurable (a : ℝ) : Measurable (weight a) :=
  (measurable_id.pow_const (a - 1)).ennreal_ofReal

private noncomputable abbrev ray : Measure ℝ := volume.restrict (Ioi 0)

private noncomputable def cut (v : ℝ≥0∞) := {t : ℝ | ENNReal.ofReal t < v}

private lemma measurableSet_cut (v : ℝ≥0∞) : MeasurableSet (cut v) :=
  measurableSet_lt ENNReal.measurable_ofReal measurable_const

private lemma power_cut_finite {a : ℝ} (ha : 0 < a) {v : ℝ} (hv : 0 ≤ v) :
    (∫⁻ t in cut (ENNReal.ofReal v), weight a t ∂ray) =
      ENNReal.ofReal (v ^ a / a) := by
  have hset : cut (ENNReal.ofReal v) ∩ Ioi 0 = Ioo 0 v := by
    ext t
    exact ⟨fun ⟨ht, ht'⟩ => ⟨ht', (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht'.le).1 ht⟩,
      fun ⟨ht, ht'⟩ => ⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).2 ht', ht⟩⟩
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := v)
    (show -1 < a - 1 by linarith)
  rw [ray, Measure.restrict_restrict (measurableSet_cut _), hset,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  unfold weight
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.1) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _), ← intervalIntegral.integral_of_le hv,
    integral_rpow (Or.inl (by linarith : -1 < a - 1)), sub_add_cancel,
    Real.zero_rpow ha.ne', sub_zero]

private noncomputable abbrev powerMeasure (a : ℝ) : Measure ℝ :=
  ray.withDensity fun t => ENNReal.ofReal a * weight a t

private lemma powerMeasure_cut_ofReal {a : ℝ} (ha : 0 < a) {v : ℝ} (hv : 0 ≤ v) :
    powerMeasure a (cut (ENNReal.ofReal v)) = ENNReal.ofReal v ^ a := by
  rw [withDensity_apply _ (measurableSet_cut _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    power_cut_finite ha hv, ← ENNReal.ofReal_mul ha.le, ENNReal.ofReal_rpow_of_nonneg hv ha.le]
  congr 1
  field_simp

private lemma powerMeasure_cut {a : ℝ} (ha : 0 < a) (v : ℝ≥0∞) :
    powerMeasure a (cut v) = v ^ a := by
  by_cases hv : v = ∞
  · subst v
    rw [ENNReal.top_rpow_of_pos ha, eq_top_iff, ← ENNReal.rpow_le_rpow_iff (z := a⁻¹) (by positivity),
      ENNReal.top_rpow_of_pos (by positivity), ← ENNReal.iSup_natCast]
    refine iSup_le fun n => ?_
    have h := measure_mono (μ := powerMeasure a)
      (show cut (ENNReal.ofReal n) ⊆ cut ∞ from fun _ _ => ENNReal.ofReal_lt_top)
    rw [powerMeasure_cut_ofReal ha (Nat.cast_nonneg n)] at h
    simpa [← ENNReal.rpow_mul, ha.ne', ENNReal.iSup_natCast] using ENNReal.rpow_le_rpow h (inv_nonneg.mpr ha.le)
  · simpa [ENNReal.ofReal_toReal hv] using powerMeasure_cut_ofReal ha v.toReal_nonneg

private lemma pos_ae_ray : ∀ᵐ t ∂ray, 0 < t := ae_restrict_mem measurableSet_Ioi

private lemma pos_ae_powerMeasure (a : ℝ) : ∀ᵐ t ∂powerMeasure a, 0 < t :=
  (withDensity_absolutelyContinuous _ _).ae_le pos_ae_ray

private lemma layer_swap {m n : Measure ℝ} [SFinite m] [SFinite n]
    (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ s, n (cut (h s)) ∂m = ∫⁻ t, m {s | ENNReal.ofReal t < h s} ∂n := by
  classical
  let F (s t : ℝ) : ℝ≥0∞ := if ENNReal.ofReal t < h s then 1 else 0
  have hF : Measurable (Function.uncurry F) := by
    exact measurable_const.ite (measurableSet_lt
      (ENNReal.measurable_ofReal.comp measurable_snd) (hh.comp measurable_fst)) measurable_const
  have h₁ (s : ℝ) : ∫⁻ t, F s t ∂n = n (cut (h s)) :=
    by
      rw [← lintegral_indicator_one (measurableSet_cut _)]
      apply lintegral_congr
      intro t
      by_cases ht : ENNReal.ofReal t < h s <;> simp [F, cut, ht, indicator]
  have h₂ (t : ℝ) : ∫⁻ s, F s t ∂m = m {s | ENNReal.ofReal t < h s} :=
    by
      rw [← lintegral_indicator_one (measurableSet_lt measurable_const hh)]
      apply lintegral_congr
      intro s
      by_cases hs : ENNReal.ofReal t < h s <;> simp [F, hs, indicator]
  simp_rw [← h₁, ← h₂]
  exact lintegral_lintegral_swap (f := F) hF.aemeasurable

private lemma rearr_moment (μ : Measure E) (f : E → ℝ) {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    ∫⁻ s, rearr μ f s ^ q ∂powerMeasure a = ∫⁻ t, tail μ f t ^ a ∂powerMeasure q := by
  simp_rw [← powerMeasure_cut hq (rearr μ f _)]
  rw [layer_swap _ (rearr_antitone μ f).measurable]
  apply lintegral_congr_ae
  filter_upwards [pos_ae_powerMeasure q] with t ht
  simp_rw [lt_rearr_iff μ f ht.le]
  exact powerMeasure_cut ha _

private lemma integral_powerMeasure (a : ℝ) (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ t, h t ∂powerMeasure a = ENNReal.ofReal a * ∫⁻ t, weight a t * h t ∂ray := by
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_const.fun_mul (weight_measurable a)) hh]
  simp only [Pi.mul_apply, mul_assoc]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma lorentz_rearr (μ : Measure E) (f : E → ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    lorentzNorm μ p q f =
      (∫⁻ s, weight (q / p) s * rearr μ f s ^ q ∂ray) ^ (1 / q) := by
  have hqp := div_pos hq hp
  have h := rearr_moment μ f hqp hq
  rw [integral_powerMeasure _ _ ((rearr_antitone μ f).measurable.pow_const _),
    integral_powerMeasure _ _ ((tail_antitone μ f).measurable.pow_const _)] at h
  have h' := congr_arg (fun v => (ENNReal.ofReal (q / p))⁻¹ * v) h
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul,
    ← mul_assoc, ENNReal.ofReal_div_of_pos hp, ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl (by positivity)),
    ENNReal.div_mul_cancel (by positivity) ENNReal.ofReal_ne_top] at h'
  rw [h', ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  rfl

private lemma ray_cut (v : ℝ≥0∞) : ray (cut v) = v := by
  simpa [powerMeasure, weight] using powerMeasure_cut zero_lt_one v

private lemma ray_layers (m : Measure ℝ) [SFinite m] (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ s, h s ∂m = ∫⁻ t, m {s | ENNReal.ofReal t < h s} ∂ray :=
  (lintegral_congr fun s => (ray_cut (h s)).symm).trans (layer_swap h hh)

private lemma rearr_product_layers (μ : Measure E) (g f : E → ℝ) :
    ∫⁻ s, rearr μ g s * rearr μ f s ∂ray =
      ∫⁻ t, ∫⁻ u, min (tail μ g u) (tail μ f t) ∂ray ∂ray := by
  have hg := (rearr_antitone μ g).measurable
  have hf := (rearr_antitone μ f).measurable
  rw [← show _ = ∫⁻ s, rearr μ g s * rearr μ f s ∂ray from
    lintegral_withDensity_eq_lintegral_mul ray hg hf]
  rw [ray_layers _ _ hf]
  apply lintegral_congr_ae
  filter_upwards [pos_ae_ray] with t ht
  let A := {s : ℝ | ENNReal.ofReal t < rearr μ f s}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hf
  change (ray.withDensity (rearr μ g)) A = _
  rw [withDensity_apply _ hA]
  rw [ray_layers _ _ hg]
  apply lintegral_congr_ae
  filter_upwards [pos_ae_ray] with u hu
  rw [Measure.restrict_apply (measurableSet_lt measurable_const hg)]
  convert ray_cut (min (tail μ g u) (tail μ f t)) using 2
  ext s
  exact (and_congr (lt_rearr_iff μ g hu.le) (lt_rearr_iff μ f ht.le)).trans lt_min_iff.symm

/-- Apply layer cake first to the measure with density $|g|$, then to its level-set integrals.
This order permits arbitrary source measures. -/
private lemma hardy_littlewood (μ : Measure E) {g f : E → ℝ} (hg : Measurable g)
    (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal |g x * f x| ∂μ ≤ ∫⁻ s, rearr μ g s * rearr μ f s ∂ray := by
  simp_rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  rw [← show _ = ∫⁻ x, ENNReal.ofReal |g x| * ENNReal.ofReal |f x| ∂μ from
    lintegral_withDensity_eq_lintegral_mul μ hg.abs.ennreal_ofReal hf.abs.ennreal_ofReal,
    lintegral_eq_lintegral_meas_lt _ (.of_forall fun x => abs_nonneg (f x)) hf.abs.aemeasurable,
    rearr_product_layers]
  apply lintegral_mono
  intro t
  dsimp only
  rw [withDensity_apply _ (measurableSet_lt measurable_const hf.abs),
    lintegral_eq_lintegral_meas_lt _ (.of_forall fun x => abs_nonneg (g x)) hg.abs.aemeasurable]
  apply lintegral_mono
  intro u
  dsimp only
  rw [Measure.restrict_apply (measurableSet_lt measurable_const hg.abs)]
  exact le_min (measure_mono inter_subset_left) (measure_mono inter_subset_right)

private noncomputable def factor (p q : ℝ) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (s ^ (1 / p - 1 / q))

private lemma factor_measurable (p q : ℝ) : Measurable (factor p q) :=
  (measurable_id.pow_const _).ennreal_ofReal

private lemma factor_pow {p q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    factor p q s ^ q = weight (q / p) s := by
  rw [factor, weight, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs _),
    ← Real.rpow_mul hs.le]
  congr 2
  field_simp

private lemma factor_moment (μ : Measure E) (f : E → ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∫⁻ s, (factor p q s * rearr μ f s) ^ q ∂ray) ^ (1 / q) = lorentzNorm μ p q f := by
  rw [lorentz_rearr μ f hp hq]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [pos_ae_ray] with s hs
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, factor_pow hq hs]

private lemma holder (μ : Measure E) {p q p' q' : ℝ} (hp : p.HolderConjugate p')
    (hq : q.HolderConjugate q') {g f : E → ℝ} (hg : Measurable g) (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal |g x * f x| ∂μ ≤ lorentzNorm μ p' q' g * lorentzNorm μ p q f := by
  apply (hardy_littlewood μ hg hf).trans
  let G := fun s => factor p' q' s * rearr μ g s
  let F := fun s => factor p q s * rearr μ f s
  have hG : Measurable G := (factor_measurable _ _).fun_mul (rearr_antitone μ g).measurable
  have hF : Measurable F := (factor_measurable _ _).fun_mul (rearr_antitone μ f).measurable
  calc
    _ = ∫⁻ s, (G * F) s ∂ray := by
      apply lintegral_congr_ae
      filter_upwards [pos_ae_ray] with s hs
      have he : (1 / p' - 1 / q') + (1 / p - 1 / q) = 0 := by
        linarith [hp.one_div_add_one_div, hq.one_div_add_one_div]
      dsimp only [G, F, Pi.mul_apply]
      rw [mul_mul_mul_comm, factor, factor,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs, he,
        Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := (ENNReal.lintegral_mul_le_Lp_mul_Lq ray hq.symm hG.aemeasurable hF.aemeasurable).trans_eq
      (congrArg₂ (· * ·) (factor_moment μ g hp.symm.pos hq.symm.pos) (factor_moment μ f hp.pos hq.pos))

private lemma pairing_integrable (μ : Measure E) {p q p' q' : ℝ} (hp : p.HolderConjugate p')
    (hq : q.HolderConjugate q') {g f : E → ℝ} (hg : Measurable g) (hf : Measurable f)
    (ng : lorentzNorm μ p' q' g ≠ ∞) (nf : lorentzNorm μ p q f ≠ ∞) :
    Integrable (fun x => g x * f x) μ := by
  refine ⟨(hg.mul hf).aestronglyMeasurable, ?_⟩
  simpa only [HasFiniteIntegral, Real.enorm_eq_ofReal_abs] using
    (holder μ hp hq hg hf).trans_lt (ENNReal.mul_ne_top ng nf).lt_top

private lemma pairing_bound (μ : Measure E) {p q p' q' : ℝ} (hp : p.HolderConjugate p')
    (hq : q.HolderConjugate q') {g f : E → ℝ} (hg : Measurable g) (hf : Measurable f)
    (ng : lorentzNorm μ p' q' g ≠ ∞) (nf : lorentzNorm μ p q f ≠ ∞) :
    |∫ x, g x * f x ∂μ| ≤ (lorentzNorm μ p' q' g).toReal * (lorentzNorm μ p q f).toReal := by
  have h := enorm_integral_le_lintegral_enorm (μ := μ) (fun x => g x * f x)
  simp only [Real.enorm_eq_ofReal_abs] at h
  simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono (ENNReal.mul_ne_top ng nf)
    (h.trans (holder μ hp hq hg hf))

private lemma norm_zero (μ : Measure E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    lorentzNorm μ p q (fun _ => 0) = 0 := by
  have h : ∀ᵐ t ∂ray, weight q t * tail μ (fun _ => 0) t ^ (q / p) = 0 := by
    filter_upwards [pos_ae_ray] with t ht
    simp [tail, not_lt.mpr ht.le, ENNReal.zero_rpow_of_pos (div_pos hq hp)]
  change _ * (∫⁻ t, weight q t * tail μ (fun _ => 0) t ^ (q / p) ∂ray) ^ (1 / q) = 0
  rw [lintegral_congr_ae h]
  simp [hq]

private lemma pairing_dual (μ : Measure E) {p q p' q' : ℝ} (hp : p.HolderConjugate p')
    (hq : q.HolderConjugate q') {g : E → ℝ} (hg : Measurable g) (ng : lorentzNorm μ p' q' g ≠ ∞) :
    IsLorentzDualFunctional μ p q (fun f => ∫ x, g x * f x ∂μ) ∧
    dualNorm μ p q (fun f => ∫ x, g x * f x ∂μ) ≤ (lorentzNorm μ p' q' g).toReal := by
  constructor
  · refine ⟨?_, ?_, ?_, (lorentzNorm μ p' q' g).toReal, ENNReal.toReal_nonneg, ?_⟩
    · intro f h hf hh nf nh
      simp_rw [mul_add]
      exact integral_add (pairing_integrable μ hp hq hg hf ng nf)
        (pairing_integrable μ hp hq hg hh ng nh)
    · intro c f _ _
      simp_rw [mul_left_comm (g _) c, integral_const_mul]
    · intro f h _ _ _ _ he
      apply integral_congr_ae
      filter_upwards [he] with x hx using congrArg (g x * ·) hx
    · intro f hf nf
      exact pairing_bound μ hp hq hg hf ng nf
  · refine csSup_le ⟨0, (fun _ => 0), measurable_const, (norm_zero μ hp.pos hq.pos).le.trans
        zero_le_one, by simp⟩ ?_
    rintro r ⟨f, hf, nf, rfl⟩
    apply (pairing_bound μ hp hq hg hf ng (nf.trans_lt ENNReal.one_lt_top).ne).trans
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top nf)

private lemma norm_moment (μ : Measure E) (f : E → ℝ) {p q : ℝ} (hq : 0 < q) :
    lorentzNorm μ p q f ^ q =
      ENNReal.ofReal (p / q) * ∫⁻ t, tail μ f t ^ (q / p) ∂powerMeasure q := by
  rw [integral_powerMeasure _ _ ((tail_antitone μ f).measurable.pow_const _),
    ENNReal.ofReal_div_of_pos hq, ← mul_assoc, ENNReal.div_mul_cancel (by positivity) ENNReal.ofReal_ne_top,
    lorentzNorm, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one, ENNReal.rpow_one]
  rfl

private lemma indicator_moment (μ : Measure E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (A : Set E) (b : ℝ) (hb : 0 ≤ b) :
    lorentzNorm μ p q (A.indicator (fun _ => b)) ^ q =
      ENNReal.ofReal (p / q) * (ENNReal.ofReal b ^ q * μ A ^ (q / p)) := by
  classical
  rw [norm_moment μ _ hq]
  congr 1
  have he : ∀ᵐ t ∂powerMeasure q, tail μ (A.indicator fun _ => b) t ^ (q / p) =
      (cut (ENNReal.ofReal b)).indicator (fun _ => μ A ^ (q / p)) t := by
    filter_upwards [pos_ae_powerMeasure q] with t ht
    have hc : t ∈ cut (ENNReal.ofReal b) ↔ t < b :=
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le
    by_cases htb : t < b
    · rw [indicator_of_mem (hc.mpr htb)]
      congr 2
      apply congrArg μ
      ext x
      by_cases hx : x ∈ A <;> simp [hx, abs_of_nonneg hb, htb, ht.not_gt]
    · rw [indicator_of_notMem (hc.not.mpr htb)]
      have hs : {x | t < |A.indicator (fun _ => b) x|} = ∅ := by
        ext x
        by_cases hx : x ∈ A <;> simp [hx, abs_of_nonneg hb, htb, ht.not_gt]
      simp [tail, hs, ENNReal.zero_rpow_of_pos (div_pos hq hp)]
  rw [lintegral_congr_ae he, lintegral_indicator (measurableSet_cut _), setLIntegral_const,
    powerMeasure_cut hq, mul_comm]

private lemma indicator_finite (μ : Measure E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {A : Set E} (hA : μ A ≠ ∞) {b : ℝ} (hb : 0 ≤ b) :
    lorentzNorm μ p q (A.indicator (fun _ => b)) ≠ ∞ := by
  apply (ENNReal.rpow_eq_top_iff_of_pos hq).not.mp
  rw [indicator_moment μ hp hq A b hb]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hq.le hp.le) hA))

private lemma norm_mono (μ : Measure E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {f g : E → ℝ} (h : ∀ x, |f x| ≤ |g x|) : lorentzNorm μ p q f ≤ lorentzNorm μ p q g := by
  unfold lorentzNorm
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply ENNReal.rpow_le_rpow _ (by positivity)
  apply lintegral_mono
  intro t
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply ENNReal.rpow_le_rpow _ (by positivity)
  exact measure_mono fun x hx => lt_of_lt_of_le hx (h x)

private lemma tail_finite (μ : Measure E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {f : E → ℝ}
    (nf : lorentzNorm μ p q f ≠ ∞) {b : ℝ} (hb : 0 < b) : tail μ f b ≠ ∞ := by
  classical
  let A := {x | b < |f x|}
  have h : lorentzNorm μ p q (A.indicator fun _ => b) ≤ lorentzNorm μ p q f := by
    apply norm_mono μ hp hq
    intro x
    by_cases hx : x ∈ A
    · simpa [hx, abs_of_pos hb] using (le_of_lt (show b < |f x| from hx))
    · simp [hx]
  have h' := (ENNReal.rpow_le_rpow h hq.le).trans_lt (ENNReal.rpow_lt_top_of_nonneg hq.le nf)
  rw [indicator_moment μ hp hq A b hb.le] at h'
  intro htop
  change μ A = ∞ at htop
  simp [htop, ENNReal.top_rpow_of_pos (div_pos hq hp), hb, div_pos hp hq] at h'

omit [MeasurableSpace E] in
private lemma mul_indicator (g : E → ℝ) (A : Set E) :
    (fun x => g x * A.indicator (fun _ => (1 : ℝ)) x) = A.indicator g := by
  ext x
  by_cases hx : x ∈ A <;> simp [hx]

private lemma pairing_integrableOn (μ : Measure E) {p q p' q' : ℝ} (hp : p.HolderConjugate p')
    (hq : q.HolderConjugate q') {g : E → ℝ} (hg : Measurable g)
    (ng : lorentzNorm μ p' q' g ≠ ∞) {A : Set E} (hA : MeasurableSet A) (nA : μ A ≠ ∞) :
    IntegrableOn g A μ := by
  rw [← integrable_indicator_iff hA, ← mul_indicator]
  exact pairing_integrable μ hp hq hg (measurable_const.indicator hA) ng
    (indicator_finite μ hp.pos hq.pos nA zero_le_one)

private lemma pairing_unique (μ : Measure E) {p q p' q' : ℝ} (hp : p.HolderConjugate p')
    (hq : q.HolderConjugate q') {g h : E → ℝ} (hg : Measurable g) (hh : Measurable h)
    (ng : lorentzNorm μ p' q' g ≠ ∞) (nh : lorentzNorm μ p' q' h ≠ ∞)
    (he : ∀ f : E → ℝ, Measurable f → lorentzNorm μ p q f ≠ ∞ →
      ∫ x, g x * f x ∂μ = ∫ x, h x * f x ∂μ) : g =ᵐ[μ] h := by
  have he' (A : Set E) (hA : MeasurableSet A) (nA : μ A < ∞) :
      ∫ x in A, g x ∂μ = ∫ x in A, h x ∂μ := by
    simpa only [mul_indicator, integral_indicator hA] using he _ (measurable_const.indicator hA)
      (indicator_finite μ hp.pos hq.pos nA.ne zero_le_one)
  have heA (A : Set E) (hA : MeasurableSet A) (nA : μ A ≠ ∞) :
      ∀ᵐ x ∂μ, x ∈ A → g x = h x :=
    (ae_restrict_iff' hA).mp <| ae_eq_restrict_of_forall_setIntegral_eq
      (fun _ hs ns => pairing_integrableOn μ hp hq hg ng hs ns.ne)
      (fun _ hs ns => pairing_integrableOn μ hp hq hh nh hs ns.ne) he' hA nA
  let A (n : ℕ) := {x | 1 / (n + 1 : ℝ) < |g x|} ∪ {x | 1 / (n + 1 : ℝ) < |h x|}
  have hall (n : ℕ) : ∀ᵐ x ∂μ, x ∈ A n → g x = h x := by
    apply heA
    · exact (measurableSet_lt measurable_const hg.abs).union (measurableSet_lt measurable_const hh.abs)
    · apply ne_of_lt
      exact measure_union_lt_top_iff.mpr ⟨(tail_finite μ hp.symm.pos hq.symm.pos ng (by positivity)).lt_top,
        (tail_finite μ hp.symm.pos hq.symm.pos nh (by positivity)).lt_top⟩
  filter_upwards [ae_all_iff.mpr hall] with x hx
  by_cases gx : g x = 0
  · by_cases hx' : h x = 0
    · exact gx.trans hx'.symm
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hx')
      exact hx n (Or.inr hn)
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr gx)
    exact hx n (Or.inl hn)

private noncomputable def scale (k : ℤ) : ℝ := 2 ^ k

private lemma scale_pos (k : ℤ) : 0 < scale k := by unfold scale; positivity

private lemma scale_succ (k : ℤ) : scale (k + 1) = scale k * 2 := zpow_add_one₀ (by norm_num) _

private lemma scale_mono : Monotone scale := fun _ _ h => zpow_le_zpow_right₀ (by norm_num) h

private lemma dyadic_upper (μ : Measure E) (g : E → ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    lorentzNorm μ p q g ^ q ≤ ENNReal.ofReal (p / q) * ((2 : ℝ≥0∞) ^ q *
      ∑' k : ℤ, ENNReal.ofReal (scale k) ^ q * tail μ g (scale k) ^ (q / p)) := by
  classical
  rw [norm_moment μ g hq]
  apply mul_le_mul_of_nonneg_left _ zero_le
  let H (k : ℤ) := (cut (ENNReal.ofReal (scale (k + 1)))).indicator
    (fun _ => tail μ g (scale k) ^ (q / p))
  calc
    _ ≤ ∫⁻ t, ∑' k, H k t ∂powerMeasure q := by
      apply lintegral_mono_ae
      filter_upwards [pos_ae_powerMeasure q] with t ht
      obtain ⟨k, hk, hk'⟩ := exists_mem_Ico_zpow ht (by norm_num : (1 : ℝ) < 2)
      apply le_trans _ (ENNReal.le_tsum k)
      have hc : t ∈ cut (ENNReal.ofReal (scale (k + 1))) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).2 hk'
      simpa only [H, indicator_of_mem hc] using ENNReal.rpow_le_rpow
        (tail_antitone μ g (show scale k ≤ t from hk)) (div_nonneg hq.le hp.le)
    _ = _ := by
      rw [lintegral_tsum (fun k => (measurable_const.indicator (measurableSet_cut _)).aemeasurable),
        ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro k
      rw [lintegral_indicator (measurableSet_cut _), setLIntegral_const, powerMeasure_cut hq,
        scale_succ, ENNReal.ofReal_mul (scale_pos _).le, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
      rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num]
      ac_rfl

private lemma dyadic_sum_le (s : Finset ℤ) {a : ℤ} (ha : ∀ i ∈ s, i < a) :
    ∑ i ∈ s, scale i ≤ scale a := by
  induction s using Finset.induction_on_max generalizing a with
  | empty => simpa using (scale_pos a).le
  | insert j s hj ih =>
    have hjs : j ∉ s := fun h => (hj j h).false
    rw [Finset.sum_insert hjs]
    have hja : j + 1 ≤ a := ha j (Finset.mem_insert_self _ _)
    calc
      _ ≤ scale j + scale j := by gcongr; exact ih hj
      _ = scale (j + 1) := by rw [scale_succ]; ring
      _ ≤ _ := scale_mono hja

private def levels (g : E → ℝ) (k : ℤ) := {x | scale k < |g x|}

/-- A finite maximum of weighted indicators of nested superlevel sets. Each positive
superlevel set of this test is itself one of the superlevel sets of $|g|$, or is empty. -/
private noncomputable def testMax (s : Finset ℤ) (w : ℤ → ℝ≥0∞) (g : E → ℝ) (x : E) :=
  s.sup fun k => (levels g k).indicator (fun _ => w k) x

private lemma measurable_testMax (s : Finset ℤ) (w : ℤ → ℝ≥0∞) {g : E → ℝ} (hg : Measurable g) :
    Measurable (testMax s w g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold testMax
    simpa only [Finset.sup_empty] using (measurable_const (a := (⊥ : ℝ≥0∞)) : Measurable (fun _ : E => _))
  | insert k s _ ih =>
    unfold testMax
    simp only [Finset.sup_insert]
    exact ((measurable_const (a := w k)).indicator (measurableSet_lt measurable_const hg.abs)).sup ih

omit [MeasurableSpace E] in
private lemma testMax_finite (s : Finset ℤ) {w : ℤ → ℝ≥0∞} (hw : ∀ k, w k ≠ ∞)
    (g : E → ℝ) (x : E) : testMax s w g x ≠ ∞ := by
  classical
  apply ne_of_lt
  apply (Finset.sup_lt_iff ENNReal.zero_lt_top).mpr
  intro k _
  by_cases hx : x ∈ levels g k <;> simp [hx, (hw k).lt_top]

private lemma testMax_tail (μ : Measure E) (s : Finset ℤ) {w : ℤ → ℝ≥0∞} (hw : ∀ k, w k ≠ ∞)
    (g : E → ℝ) {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    tail μ (fun x => (testMax s w g x).toReal) t ^ a ≤
      ∑ k ∈ s, (cut (w k)).indicator (fun _ => tail μ g (scale k) ^ a) t := by
  classical
  let active := s.filter (fun k => ENNReal.ofReal t < w k)
  have he (x : E) (hx : t < |(testMax s w g x).toReal|) : ∃ k ∈ active, x ∈ levels g k := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.ofReal_lt_iff_lt_toReal ht.le
      (testMax_finite s hw g x)] at hx
    obtain ⟨k, hk, hx'⟩ := Finset.lt_sup_iff.mp hx
    by_cases h : x ∈ levels g k
    · exact ⟨k, Finset.mem_filter.mpr ⟨hk, by simpa [h] using hx'⟩, h⟩
    · simp [h] at hx'
  by_cases h : active.Nonempty
  · let i := active.min' h
    obtain ⟨hi, hwi⟩ := Finset.mem_filter.mp (active.min'_mem h)
    have hsub : {x | t < |(testMax s w g x).toReal|} ⊆ levels g i := by
      intro x hx
      obtain ⟨k, hk, hk'⟩ := he x hx
      exact lt_of_le_of_lt (scale_mono (active.min'_le k hk)) hk'
    apply (ENNReal.rpow_le_rpow (measure_mono hsub) ha.le).trans
    have hc : t ∈ cut (w i) := hwi
    exact (le_of_eq (indicator_of_mem hc _).symm).trans
      (Finset.single_le_sum (f := fun k => (cut (w k)).indicator (fun _ => tail μ g (scale k) ^ a) t)
        (fun _ _ => zero_le) hi)
  · have hs : {x | t < |(testMax s w g x).toReal|} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => let ⟨k, hk, _⟩ := he x hx; h ⟨k, hk⟩
    rw [tail, hs, measure_empty, ENNReal.zero_rpow_of_pos ha]
    exact zero_le

private lemma testMax_norm (μ : Measure E) (s : Finset ℤ) {w : ℤ → ℝ≥0∞} (hw : ∀ k, w k ≠ ∞)
    (g : E → ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    lorentzNorm μ p q (fun x => (testMax s w g x).toReal) ^ q ≤
      ENNReal.ofReal (p / q) * ∑ k ∈ s, w k ^ q * tail μ g (scale k) ^ (q / p) := by
  classical
  rw [norm_moment μ _ hq]
  apply mul_le_mul_of_nonneg_left _ zero_le
  calc
    _ ≤ _ := lintegral_mono_ae ((pos_ae_powerMeasure q).mono fun _ ht =>
      testMax_tail μ s hw g ht (div_pos hq hp))
    _ = _ := by
      rw [lintegral_finsetSum s (fun k _ => measurable_const.indicator (measurableSet_cut (w k)))]
      apply Finset.sum_congr rfl
      intro k _
      rw [lintegral_indicator (measurableSet_cut _), setLIntegral_const, powerMeasure_cut hq, mul_comm]

private lemma testMax_pair (μ : Measure E) (s : Finset ℤ) (w : ℤ → ℝ≥0∞)
    {g : E → ℝ} (hg : Measurable g) :
    ∑ k ∈ s, (ENNReal.ofReal (scale k) * w k) * tail μ g (scale k) ≤
      2 * ∫⁻ x, ENNReal.ofReal |g x| * testMax s w g x ∂μ := by
  classical
  let L (k : ℤ) := (levels g k).indicator (fun _ => ENNReal.ofReal (scale k) * w k)
  have hL (k : ℤ) : MeasurableSet (levels g k) := measurableSet_lt measurable_const hg.abs
  have he (k : ℤ) : (ENNReal.ofReal (scale k) * w k) * tail μ g (scale k) = ∫⁻ x, L k x ∂μ := by
    unfold L
    rw [lintegral_indicator (hL k), setLIntegral_const]
    rfl
  simp_rw [he]
  rw [← lintegral_finsetSum s (fun k _ => measurable_const.indicator (hL k)),
    ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  apply lintegral_mono
  intro x
  let J := s.filter (fun k => x ∈ levels g k)
  have hsum : ∑ k ∈ s, L k x = ∑ k ∈ J, ENNReal.ofReal (scale k) * w k := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : x ∈ levels g k <;> simp [h, L]
  change ∑ k ∈ s, L k x ≤ 2 * (ENNReal.ofReal |g x| * testMax s w g x)
  rw [hsum]
  by_cases hJ : J.Nonempty
  · let j := J.max' hJ
    have hj : scale j < |g x| := (Finset.mem_filter.mp (J.max'_mem hJ)).2
    have hb : ∑ k ∈ J, scale k ≤ 2 * |g x| := calc
      _ ≤ scale (j + 1) := dyadic_sum_le J fun k hk => Int.lt_add_one_of_le (J.le_max' k hk)
      _ ≤ _ := by rw [scale_succ]; linarith
    calc
      _ ≤ ∑ k ∈ J, ENNReal.ofReal (scale k) * testMax s w g x := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨hk', hx⟩ := Finset.mem_filter.mp hk
        apply mul_le_mul_of_nonneg_left _ zero_le
        exact (le_of_eq (indicator_of_mem hx (fun _ => w k)).symm).trans
          (Finset.le_sup (f := fun i => (levels g i).indicator (fun _ => w i) x) hk')
      _ = ENNReal.ofReal (∑ k ∈ J, scale k) * testMax s w g x := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (scale_pos i).le), Finset.sum_mul]
      _ ≤ ENNReal.ofReal (2 * |g x|) * testMax s w g x :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hb) zero_le
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num [mul_assoc]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hJ]

private noncomputable def testWeight (p' q' : ℝ) (d m : ℝ≥0∞) :=
  if m = 0 then 0 else d ^ (q' - 1) * m ^ (q' / p' - 1)

private lemma testWeight_finite {d m : ℝ≥0∞} (hd : d ≠ 0) (hd' : d ≠ ∞) (hm : m ≠ ∞)
    (p' q' : ℝ) : testWeight p' q' d m ≠ ∞ := by
  by_cases hm' : m = 0
  · simp [testWeight, hm']
  · simpa only [testWeight, if_neg hm'] using ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_ne_zero hd hd') (ENNReal.rpow_ne_top_of_ne_zero hm' hm)

private lemma testWeight_pair {p' q' : ℝ} (hp' : 0 < p') (hq' : 0 < q') {d m : ℝ≥0∞}
    (hd : d ≠ 0) (hd' : d ≠ ∞) (hm : m ≠ ∞) :
    d * testWeight p' q' d m * m = d ^ q' * m ^ (q' / p') := by
  by_cases hz : m = 0
  · simp [hz, ENNReal.zero_rpow_of_pos (div_pos hq' hp')]
  rw [testWeight, if_neg hz]
  calc
    _ = (d ^ (q' - 1) * d ^ (1 : ℝ)) * (m ^ (q' / p' - 1) * m ^ (1 : ℝ)) := by
      rw [ENNReal.rpow_one, ENNReal.rpow_one]; ac_rfl
    _ = _ := by rw [← ENNReal.rpow_add _ _ hd hd', ← ENNReal.rpow_add _ _ hz hm]; simp

private lemma testWeight_pow {p q p' q' : ℝ} (hp : p.HolderConjugate p')
    (hq : q.HolderConjugate q') {d m : ℝ≥0∞} (hm : m ≠ ∞) :
    (testWeight p' q' d m) ^ q * m ^ (q / p) = d ^ q' * m ^ (q' / p') := by
  by_cases hz : m = 0
  · simp [hz, testWeight, ENNReal.zero_rpow_of_pos (div_pos hq.symm.pos hp.symm.pos),
      ENNReal.zero_rpow_of_pos hq.pos]
  rw [testWeight, if_neg hz, ENNReal.mul_rpow_of_nonneg _ _ hq.nonneg, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, hq.symm.sub_one_mul_conj, mul_assoc, ← ENNReal.rpow_add _ _ hz hm]
  congr 2
  have e := hp.one_div_add_one_div
  have e' := hq.mul_eq_add
  field_simp [hp.ne_zero, hp.symm.ne_zero] at e ⊢
  linear_combination p * e' + q * e

private noncomputable def reverseConstant (p q p' q' : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (p' / q')) ^ q'⁻¹ * 2 * (2 * ENNReal.ofReal (p / q) ^ q⁻¹)

/-- Choose the weights so that the pairing and the $q$-th power of the test norm
are controlled by the same finite sum. Then take the supremum over finite index sets. -/
private lemma reverse_estimate (μ : Measure E) {p q p' q' : ℝ} (hp : p.HolderConjugate p')
    (hq : q.HolderConjugate q') {g : E → ℝ} (hg : Measurable g)
    (hm : ∀ k, tail μ g (scale k) ≠ ∞) {M : ℝ≥0∞}
    (hb : ∀ (s : Finset ℤ) (w : ℤ → ℝ≥0∞), (∀ k, w k ≠ ∞) →
      ∫⁻ x, ENNReal.ofReal |g x| * testMax s w g x ∂μ ≤
        M * lorentzNorm μ p q (fun x => (testMax s w g x).toReal)) :
    lorentzNorm μ p' q' g ≤ reverseConstant p q p' q' * M := by
  let d (k : ℤ) := ENNReal.ofReal (scale k)
  let m (k : ℤ) := tail μ g (scale k)
  let w (k : ℤ) := testWeight p' q' (d k) (m k)
  let b (k : ℤ) := d k ^ q' * m k ^ (q' / p')
  let K := 2 * ENNReal.ofReal (p / q) ^ q⁻¹
  have hd (k : ℤ) : d k ≠ 0 := (ENNReal.ofReal_pos.mpr (scale_pos k)).ne'
  have hw (k : ℤ) : w k ≠ ∞ := testWeight_finite (hd k) ENNReal.ofReal_ne_top (hm k) _ _
  have hid (k : ℤ) : d k * w k * m k = b k :=
    testWeight_pair hp.symm.pos hq.symm.pos (hd k) ENNReal.ofReal_ne_top (hm k)
  have hid' (k : ℤ) : w k ^ q * m k ^ (q / p) = b k := testWeight_pow hp hq (hm k)
  have hsum (s : Finset ℤ) : ∑ k ∈ s, b k ≤ (K * M) ^ q' := by
    let B := ∑ k ∈ s, b k
    have hB : B ≠ ∞ := ENNReal.sum_ne_top.mpr fun k _ => ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hq.symm.nonneg ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hq.symm.nonneg hp.symm.nonneg) (hm k))
    have h₁ := testMax_norm μ s hw g hp.pos hq.pos
    change _ ≤ ENNReal.ofReal (p / q) * ∑ k ∈ s, w k ^ q * m k ^ (q / p) at h₁
    simp_rw [hid'] at h₁
    have h₂ := testMax_pair μ s w hg
    change ∑ k ∈ s, d k * w k * m k ≤ _ at h₂
    simp_rw [hid] at h₂
    have hn := (ENNReal.le_rpow_inv_iff hq.pos).mpr h₁
    have h₃ : B ≤ K * M * B ^ q⁻¹ := calc
      B ≤ _ := h₂
      _ ≤ 2 * (M * (ENNReal.ofReal (p / q) * B) ^ q⁻¹) :=
        mul_le_mul_of_nonneg_left ((hb s w hw).trans (mul_le_mul_of_nonneg_left hn zero_le)) zero_le
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq.nonneg)]; unfold K; ac_rfl
    by_cases h0 : B = 0
    · change B ≤ _
      simp [h0]
    apply (ENNReal.rpow_inv_le_iff hq.symm.pos).mp
    apply (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0) hB).ne'
      (ENNReal.rpow_ne_top_of_ne_zero h0 hB)).mp
    change B ^ q'⁻¹ * B ^ q⁻¹ ≤ _
    rw [← ENNReal.rpow_add _ _ h0 hB, hq.symm.inv_add_inv_eq_one, ENNReal.rpow_one]
    exact h₃
  have ht : ∑' k, b k ≤ (K * M) ^ q' := by
    rw [ENNReal.tsum_eq_iSup_sum]
    exact iSup_le hsum
  apply (ENNReal.rpow_le_rpow_iff hq.symm.pos).mp
  calc
    _ ≤ _ := dyadic_upper μ g hp.symm.pos hq.symm.pos
    _ ≤ ENNReal.ofReal (p' / q') * (2 ^ q' * (K * M) ^ q') := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht zero_le) zero_le
    _ = _ := by
      simp only [reverseConstant, ENNReal.mul_rpow_of_nonneg _ _ hq.symm.nonneg,
        ENNReal.rpow_inv_rpow hq.symm.ne_zero, K]
      ac_rfl

private lemma norm_smul_pos (μ : Measure E) (f : E → ℝ) {p q c : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hc : 0 < c) : lorentzNorm μ p q (fun x => c * f x) = ENNReal.ofReal c * lorentzNorm μ p q f := by
  have he (s : ℝ) : rearr μ (fun x => c * f x) s = rearr μ f s * ENNReal.ofReal c := by
    have hcut (r : ℝ≥0) : (r : ℝ≥0∞) < rearr μ (fun x => c * f x) s ↔
        (r : ℝ≥0∞) < rearr μ f s * ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_coe_nnreal (p := r)]
      rw [← ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr hc).ne') (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_div_of_pos hc, lt_rearr_iff μ f (s := s) (show (0 : ℝ) ≤ (r : ℝ) / c from div_nonneg r.2 hc.le),
        lt_rearr_iff μ (fun x => c * f x) (t := (r : ℝ)) (s := s) r.2]
      simp only [tail, abs_mul, abs_of_pos hc, div_lt_iff₀ hc, mul_comm c]
    exact le_antisymm (ENNReal.le_of_forall_nnreal_lt fun r hr => ((hcut r).mp hr).le)
      (ENNReal.le_of_forall_nnreal_lt fun r hr => ((hcut r).mpr hr).le)
  rw [lorentz_rearr μ _ hp hq, lorentz_rearr μ _ hp hq]
  simp_rw [he, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← mul_assoc]
  rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq).le, one_div,
    ENNReal.rpow_rpow_inv hq.ne', mul_comm]

private lemma norm_of_abs_eq (μ : Measure E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {f g : E → ℝ} (h : ∀ x, |f x| = |g x|) : lorentzNorm μ p q f = lorentzNorm μ p q g :=
  le_antisymm (norm_mono μ hp hq fun x => (h x).le) (norm_mono μ hp hq fun x => (h x).ge)

private lemma dual_bound (μ : Measure E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {T : (E → ℝ) → ℝ} (hT : IsLorentzDualFunctional μ p q T) {f : E → ℝ} (hf : Measurable f)
    (nf : lorentzNorm μ p q f ≠ ∞) : |T f| ≤ dualNorm μ p q T * (lorentzNorm μ p q f).toReal := by
  obtain ⟨M, hM, hb⟩ := hT.2.2.2
  by_cases hn : lorentzNorm μ p q f = 0
  · simpa [hn] using hb f hf nf
  have hv := ENNReal.toReal_pos hn nf
  let c := (lorentzNorm μ p q f).toReal⁻¹
  have hc : 0 < c := inv_pos.mpr hv
  have hnorm : lorentzNorm μ p q (fun x => c * f x) ≤ 1 := by
    rw [norm_smul_pos μ f hp hq hc, show ENNReal.ofReal c = (lorentzNorm μ p q f)⁻¹ by
      simp [c, ENNReal.ofReal_inv_of_pos hv, nf],
      ENNReal.inv_mul_cancel hn nf]
  have hsup : |T (fun x => c * f x)| ≤ dualNorm μ p q T := by
    apply le_csSup (s := {r : ℝ | ∃ u : E → ℝ, Measurable u ∧ lorentzNorm μ p q u ≤ 1 ∧ r = |T u|})
    · refine ⟨M, ?_⟩
      rintro r ⟨u, hu, n, rfl⟩
      apply (hb _ hu (n.trans_lt ENNReal.one_lt_top).ne).trans
      exact mul_le_of_le_one_right hM (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top n)
    · exact ⟨_, measurable_const.mul hf, hnorm, rfl⟩
  rw [hT.2.1 c f hf nf, abs_mul, abs_of_pos hc] at hsup
  exact (div_le_iff₀ hv).mp (by simpa [c, div_eq_inv_mul] using hsup)

private noncomputable def signedTest (g h : E → ℝ) (x : E) := if 0 ≤ g x then h x else -h x

omit [MeasurableSpace E] in
private lemma signedTest_abs (g h : E → ℝ) (x : E) : |signedTest g h x| = |h x| := by
  by_cases hx : 0 ≤ g x <;> simp [signedTest, hx]

omit [MeasurableSpace E] in
private lemma signedTest_pair (g h : E → ℝ) (x : E) :
    g x * signedTest g h x = |g x| * h x := by
  by_cases hx : 0 ≤ g x
  · rw [signedTest, if_pos hx, abs_of_nonneg hx]
  · simp [signedTest, hx, abs_of_neg (lt_of_not_ge hx)]

private lemma reverse_of_pairing (μ : Measure E) {p q p' q' : ℝ} (hp : p.HolderConjugate p')
    (hq : q.HolderConjugate q') {g : E → ℝ} (hg : Measurable g) (ng : lorentzNorm μ p' q' g ≠ ∞)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ f : E → ℝ, Measurable f → lorentzNorm μ p q f ≠ ∞ →
      |∫ x, g x * f x ∂μ| ≤ M * (lorentzNorm μ p q f).toReal) :
    lorentzNorm μ p' q' g ≤ reverseConstant p q p' q' * ENNReal.ofReal M := by
  have hm (k : ℤ) := tail_finite μ hp.symm.pos hq.symm.pos ng (scale_pos k)
  apply reverse_estimate μ hp hq hg hm
  intro s w hw
  let h (x : E) := (testMax s w g x).toReal
  have hh : Measurable h := (measurable_testMax s w hg).ennreal_toReal
  have hn : lorentzNorm μ p q h ≠ ∞ := by
    apply (ENNReal.rpow_eq_top_iff_of_pos hq.pos).not.mp
    apply ne_top_of_le_ne_top _ (testMax_norm μ s hw g hp.pos hq.pos)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr fun k _ =>
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.nonneg (hw k))
        (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hq.nonneg hp.nonneg) (hm k)))
  have he := norm_of_abs_eq μ hp.pos hq.pos (signedTest_abs g h)
  have hs : Measurable (signedTest g h) :=
    hh.ite (measurableSet_le measurable_const hg) hh.neg
  have hi := pairing_integrable μ hp hq hg hs ng (he.trans_ne hn)
  have hpos (x : E) : 0 ≤ g x * signedTest g h x := by
    rw [signedTest_pair]; exact mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have hval (x : E) : ENNReal.ofReal (g x * signedTest g h x) =
      ENNReal.ofReal |g x| * testMax s w g x := by
    unfold h
    rw [signedTest_pair, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_toReal (testMax_finite s hw g x)]
  simp_rw [← hval]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hpos)]
  have hb' := hb _ hs (he.trans_ne hn)
  rw [abs_of_nonneg (integral_nonneg hpos), he] at hb'
  simpa only [ENNReal.ofReal_mul hM, ENNReal.ofReal_toReal hn] using ENNReal.ofReal_le_ofReal hb'

private lemma tail_tendsto_zero (μ : Measure E) {f : E → ℝ} (hf : Measurable f) {b : ℝ} (hb : 0 < b)
    (nb : tail μ f b ≠ ∞) {F : ℕ → E → ℝ} (hF : ∀ n, Measurable (F n))
    (hdom : ∀ n x, |F n x| ≤ |f x|) (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    Tendsto (fun n => tail μ (F n) b) atTop (𝓝 0) := by
  classical
  let A (g : E → ℝ) := {x | b < |g x|}
  let I (g : E → ℝ) := (A g).indicator (1 : E → ℝ≥0∞)
  have he {g : E → ℝ} (hg : Measurable g) : ∫⁻ x, I g x ∂μ = tail μ g b :=
    lintegral_indicator_one (measurableSet_lt measurable_const hg.abs)
  have h := tendsto_lintegral_of_dominated_convergence (I f) (f := fun _ => 0)
    (F := fun n => I (F n)) (μ := μ)
    (fun n => measurable_const.indicator (measurableSet_lt measurable_const (hF n).abs))
    (fun n => .of_forall fun x => by
      by_cases hx : x ∈ A (F n)
      · have hy : x ∈ A f := lt_of_lt_of_le hx (hdom n x)
        simp [I, hx, hy]
      · simp [I, hx]) (by rwa [he hf]) (.of_forall fun x => by
      apply tendsto_const_nhds.congr'
      have h' : ∀ᶠ n in atTop, |F n x| < b := ((hlim x).abs.eventually_lt_const (by simpa using hb))
      filter_upwards [h'] with n hn
      simp [I, A, hn.not_gt])
  simpa only [he (hF _), lintegral_zero] using h

private lemma norm_dominated_zero (μ : Measure E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {f : E → ℝ} (hf : Measurable f) (nf : lorentzNorm μ p q f ≠ ∞) {F : ℕ → E → ℝ}
    (hF : ∀ n, Measurable (F n)) (hdom : ∀ n x, |F n x| ≤ |f x|)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    Tendsto (fun n => lorentzNorm μ p q (F n)) atTop (𝓝 0) := by
  let a := q / p
  have ha : 0 < a := div_pos hq hp
  have hfin := ENNReal.rpow_ne_top_of_nonneg hq.le nf
  rw [norm_moment μ _ hq] at hfin
  have hi := ENNReal.lt_top_of_mul_ne_top_right hfin (ENNReal.ofReal_pos.mpr (div_pos hp hq)).ne'
  have h := tendsto_lintegral_of_dominated_convergence (fun t => tail μ f t ^ a)
    (F := fun n t => tail μ (F n) t ^ a) (f := fun _ => 0) (μ := powerMeasure q)
    (fun n => (tail_antitone μ (F n)).measurable.pow_const _)
    (fun n => .of_forall fun t => ENNReal.rpow_le_rpow
      (measure_mono fun x hx => lt_of_lt_of_le hx (hdom n x)) ha.le) hi.ne
    ((pos_ae_powerMeasure q).mono fun t ht => by
      simpa only [ENNReal.zero_rpow_of_pos ha] using
        (tail_tendsto_zero μ hf ht (tail_finite μ hp hq nf ht) hF hdom hlim).ennrpow_const a)
  have h' := (ENNReal.Tendsto.const_mul h (a := ENNReal.ofReal (p / q)) (Or.inr ENNReal.ofReal_ne_top))
  dsimp only [a] at h'
  simpa only [lintegral_zero, mul_zero, ← norm_moment μ _ hq, ENNReal.rpow_rpow_inv hq.ne',
    ENNReal.zero_rpow_of_pos (inv_pos.mpr hq)] using h'.ennrpow_const q⁻¹

private lemma functional_tendsto (μ : Measure E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {T : (E → ℝ) → ℝ} (hT : IsLorentzDualFunctional μ p q T)
    {f : E → ℝ} (hf : Measurable f) (nf : lorentzNorm μ p q f ≠ ∞) {s : ℕ → E → ℝ}
    (hs : ∀ n, Measurable (s n)) (hd : ∀ n x, |s n x - f x| ≤ |f x|)
    (hl : ∀ x, Tendsto (fun n => s n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => T (s n)) atTop (𝓝 (T f)) := by
  let d (n : ℕ) (x : E) := s n x - f x
  have hm (n : ℕ) : Measurable (d n) := (hs n).sub hf
  have hn (n : ℕ) : lorentzNorm μ p q (d n) ≠ ∞ := ne_top_of_le_ne_top nf (norm_mono μ hp hq (hd n))
  have hz := norm_dominated_zero μ hp hq hf nf hm hd (fun x => by
    simpa [d] using (hl x).sub (tendsto_const_nhds (x := f x)))
  have he (n : ℕ) : T (s n) = T (d n) + T f := by
    simpa [d] using hT.1 _ _ (hm n) hf (hn n) nf
  obtain ⟨M, _, hM⟩ := hT.2.2.2
  have hz' : Tendsto (fun n => T (d n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => hM _ (hm n) (hn n))
    simpa using (tendsto_const_nhds (x := M)).mul ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hz)
  simp_rw [he]
  simpa using hz'.add (tendsto_const_nhds (x := T f))

private lemma norm_indicator_one (μ : Measure E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (A : Set E) : lorentzNorm μ p q (A.indicator (fun _ => 1)) =
      ENNReal.ofReal (p / q) ^ q⁻¹ * μ A ^ p⁻¹ := by
  apply (ENNReal.rpow_left_injective hq.ne')
  dsimp only
  rw [indicator_moment μ hp hq A 1 zero_le_one, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul,
    ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.rpow_inv_rpow hq.ne', ← ENNReal.rpow_mul]
  congr 2
  ring

private noncomputable abbrev chi (A : Set E) : E → ℝ := A.indicator (fun _ => 1)

private lemma functional_zero (μ : Measure E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {T : (E → ℝ) → ℝ} (hT : IsLorentzDualFunctional μ p q T) : T (fun _ => 0) = 0 := by
  simpa using hT.2.1 0 (fun _ => 0) measurable_const (by rw [norm_zero μ hp hq]; exact ENNReal.zero_ne_top)

private lemma chi_union (μ : Measure E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {T : (E → ℝ) → ℝ} (hT : IsLorentzDualFunctional μ p q T) {A B : Set E}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (nA : μ A ≠ ∞) (nB : μ B ≠ ∞)
    (hd : Disjoint A B) : T (chi (A ∪ B)) = T (chi A) + T (chi B) := by
  rw [chi, indicator_union_of_disjoint hd]
  exact hT.1 _ _ (measurable_const.indicator hA) (measurable_const.indicator hB)
    (indicator_finite μ hp hq nA zero_le_one) (indicator_finite μ hp hq nB zero_le_one)

private lemma chi_bound (μ : Measure E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {T : (E → ℝ) → ℝ} (hT : IsLorentzDualFunctional μ p q T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ A, MeasurableSet A → μ A ≠ ∞ →
      |T (chi A)| ≤ L * (μ.real A) ^ p⁻¹ := by
  obtain ⟨M, hM, h⟩ := hT.2.2.2
  refine ⟨M * ((ENNReal.ofReal (p / q)) ^ q⁻¹).toReal, mul_nonneg hM ENNReal.toReal_nonneg, ?_⟩
  intro A hA nA
  simpa only [chi, norm_indicator_one μ hp hq, ENNReal.toReal_mul, ENNReal.toReal_rpow,
    measureReal_def, mul_assoc] using h (chi A) (measurable_const.indicator hA) (indicator_finite μ hp hq nA zero_le_one)

private lemma chi_hasSum (μ : Measure E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {T : (E → ℝ) → ℝ} (hT : IsLorentzDualFunctional μ p q T) (A : ℕ → Set E)
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (hf : μ (⋃ i, A i) ≠ ∞) : HasSum (fun i => T (chi (A i))) (T (chi (⋃ i, A i))) := by
  classical
  let U := ⋃ i, A i
  let B (s : Finset ℕ) := ⋃ i ∈ s, A i
  have hB (s : Finset ℕ) : MeasurableSet (B s) := s.measurableSet_biUnion (fun i _ => hm i)
  have hsub (s : Finset ℕ) : B s ⊆ U := iUnion₂_subset fun i _ => subset_iUnion A i
  have hnB (s : Finset ℕ) : μ (B s) ≠ ∞ := ne_top_of_le_ne_top hf (measure_mono (hsub s))
  have hs (s : Finset ℕ) : ∑ i ∈ s, T (chi (A i)) = T (chi (B s)) := by
    induction s using Finset.induction_on with
    | empty => simpa [B, chi] using (functional_zero μ hp hq hT).symm
    | insert i s hi ih =>
      have he : B (insert i s) = A i ∪ B s := by simp [B]
      rw [Finset.sum_insert hi, ih, he, chi_union μ hp hq hT (hm i) (hB s)
        (ne_top_of_le_ne_top hf (measure_mono (subset_iUnion A i))) (hnB s)]
      exact disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj =>
        hd (fun hij => hi (hij ▸ hj))
  have hmB : Monotone B := fun _ _ h => iUnion₂_subset fun i hi => subset_biUnion_of_mem (h hi)
  have hBU : (⋃ s, B s) = U := by
    apply Subset.antisymm (iUnion_subset hsub)
    refine iUnion_subset fun i => (subset_iUnion_of_subset {i} ?_)
    exact subset_biUnion_of_mem (Finset.mem_singleton_self i)
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmB
  rw [hBU] at hlim
  have hdiff : Tendsto (fun s => μ (U \ B s)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, tsub_self, measure_sdiff (hsub _) (hB _).nullMeasurableSet (hnB _)]
      using ENNReal.Tendsto.sub (tendsto_const_nhds (x := μ U)) hlim (Or.inl hf)
  obtain ⟨L, _, hL⟩ := chi_bound μ hp hq hT
  have hmD (s) := (MeasurableSet.iUnion hm).diff (hB s)
  have hnD (s) := ne_top_of_le_ne_top hf (measure_mono (sdiff_subset (s := U) (t := B s)))
  have htD : Tendsto (fun s => T (chi (U \ B s))) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun s => hL _ (hmD s) (hnD s))
    have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdiff
    simpa [measureReal_def, Real.zero_rpow (inv_pos.mpr hp).ne'] using
      (tendsto_const_nhds (x := L)).mul (hr.rpow_const (Or.inr (inv_nonneg.mpr hp.le)))
  have he (s) : T (chi (B s)) = T (chi U) - T (chi (U \ B s)) := by
    have hu := chi_union μ hp hq hT (hmD s) (hB s) (hnD s) (hnB s) Set.disjoint_sdiff_left
    rw [sdiff_union_of_subset (hsub s)] at hu
    linarith
  change Tendsto _ atTop _
  simpa only [hs, he, sub_zero] using
    (show Tendsto (fun s => T (chi U) - T (chi (U \ B s))) atTop (𝓝 (T (chi U) - 0)) from
      tendsto_const_nhds.sub htD)

private lemma local_density (μ : Measure E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {T : (E → ℝ) → ℝ} (hT : IsLorentzDualFunctional μ p q T) {A : Set E}
    (hA : MeasurableSet A) (nA : μ A ≠ ∞) :
    ∃ g : E → ℝ, Measurable g ∧ IntegrableOn g A μ ∧ ∀ B, MeasurableSet B →
      T (chi (B ∩ A)) = ∫ x in B ∩ A, g x ∂μ := by
  classical
  let v : SignedMeasure E := {
    measureOf' := fun B => if MeasurableSet B then T (chi (B ∩ A)) else 0
    empty' := by simpa [chi] using functional_zero μ hp hq hT
    not_measurable' := by intro B hB; simp [hB]
    m_iUnion' := by
      intro B hB hd
      simp only [hB, if_true, MeasurableSet.iUnion hB, iUnion_inter]
      apply chi_hasSum μ hp hq hT _ (fun n => (hB n).inter hA)
        (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left)
      exact ne_top_of_le_ne_top nA (measure_mono (iUnion_subset fun _ => inter_subset_right)) }
  have hv (B : Set E) (hB : MeasurableSet B) : v B = T (chi (B ∩ A)) := if_pos hB
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.mpr nA
  have hac : v ≪ᵥ (μ.restrict A).toENNRealVectorMeasure := by
    apply VectorMeasure.AbsolutelyContinuous.mk
    intro B hB hn
    rw [Measure.toENNRealVectorMeasure_apply_measurable hB, Measure.restrict_apply hB] at hn
    rw [hv B hB]
    obtain ⟨L, _, hL⟩ := chi_bound μ hp hq hT
    have := hL _ (hB.inter hA) (hn ▸ ENNReal.zero_ne_top)
    simpa [measureReal_def, hn, Real.zero_rpow (inv_pos.mpr hp).ne'] using this
  let g := v.rnDeriv (μ.restrict A)
  refine ⟨g, v.measurable_rnDeriv _, v.integrable_rnDeriv _, ?_⟩
  intro B hB
  have he := congrArg (fun u : SignedMeasure E => u B) (v.withDensityᵥ_rnDeriv_eq _ hac)
  simpa only [withDensityᵥ_apply (v.integrable_rnDeriv _) hB, Measure.restrict_restrict hB, hv B hB]
    using he.symm

/-- For each integer $k$, choose sets approaching the supremum of
$k T(1_A) - μ(A)$ over finite-measure sets. Adding a disjoint set $B$ shows that
$k T(1_B) ≤ μ(B)$ for every $k$ whenever $B$ misses the chosen sets. -/
private lemma functional_support (μ : Measure E) {p q : ℝ} (hp : 1 < p) (hq : 0 < q)
    {T : (E → ℝ) → ℝ} (hT : IsLorentzDualFunctional μ p q T) :
    ∃ A : ℕ → Set E, (∀ n, MeasurableSet (A n)) ∧ (∀ n, μ (A n) ≠ ∞) ∧
      (Pairwise fun i j => Disjoint (A i) (A j)) ∧ ∀ B, MeasurableSet B → μ B ≠ ∞ →
        Disjoint B (⋃ n, A n) → T (chi B) = 0 := by
  classical
  let D := {A : Set E // MeasurableSet A ∧ μ A ≠ ∞}
  have : Nonempty D := ⟨⟨∅, MeasurableSet.empty, by simp⟩⟩
  let v (k : ℤ) (A : Set E) := k * T (chi A) - μ.real A
  let R (k : ℤ) := range (fun A : D => v k A.val)
  have hc := Real.HolderConjugate.conjExponent hp
  obtain ⟨L, hL, hb⟩ := chi_bound μ hc.pos hq hT
  have hbd (k : ℤ) : BddAbove (R k) := by
    refine ⟨(|(k : ℝ)| * L) ^ (Real.conjExponent p) / (Real.conjExponent p), ?_⟩
    rintro y ⟨A, rfl⟩
    have h₁ := Real.young_inequality_of_nonneg
      (Real.rpow_nonneg (measureReal_nonneg (μ := μ) (s := A.val)) p⁻¹)
      (mul_nonneg (abs_nonneg (k : ℝ)) hL) hc
    rw [Real.rpow_inv_rpow measureReal_nonneg hc.ne_zero] at h₁
    have h₂ : μ.real A.val / p ≤ μ.real A.val := by
      exact div_le_self measureReal_nonneg hp.le
    have h₃ : (k : ℝ) * T (chi A.val) ≤ |(k : ℝ)| * (L * (μ.real A.val) ^ p⁻¹) := calc
      _ ≤ |(k : ℝ) * T (chi A.val)| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; gcongr; exact hb _ A.property.1 A.property.2
    change (k : ℝ) * T (chi A.val) - _ ≤ _
    linarith only [h₁, h₂, h₃]
  have seq (k : ℤ) : ∃ a : ℕ → D, Tendsto (fun n => v k (a n).val) atTop (𝓝 (sSup (R k))) := by
    obtain ⟨u, _, hu, hmem⟩ := exists_seq_tendsto_sSup (range_nonempty (fun a : D => v k a.val)) (hbd k)
    choose a ha using hmem
    exact ⟨a, by simpa only [ha] using hu⟩
  choose a ha using seq
  let e := Denumerable.eqv (ℤ × ℕ)
  let F (i : ℕ) := (a (e.symm i).1 (e.symm i).2).val
  have hF (i : ℕ) : MeasurableSet (F i) := (a _ _).property.1
  refine ⟨disjointed F, MeasurableSet.disjointed hF, fun i => ne_top_of_le_ne_top
    (a (e.symm i).1 (e.symm i).2).property.2 (measure_mono (disjointed_subset F i)),
    disjoint_disjointed F, ?_⟩
  intro B hB nB hdis
  rw [iUnion_disjointed] at hdis
  have hkv (k : ℤ) : v k B ≤ 0 := by
    have hup (n : ℕ) : v k (a k n).val + v k B ≤ sSup (R k) := by
      let S := (a k n).val
      have hd : Disjoint S B := by
        have h := (disjoint_iUnion_right.mp hdis (e (k, n))).symm
        simpa [F, S] using h
      have hS := (a k n).property
      let C : D := ⟨S ∪ B, hS.1.union hB, (measure_union_lt_top hS.2.lt_top nB.lt_top).ne⟩
      have h := le_csSup (hbd k) (show v k C.val ∈ R k from ⟨C, rfl⟩)
      change v k (S ∪ B) ≤ _ at h
      unfold v at h
      rw [chi_union μ hc.pos hq hT (A := S) hS.1 hB hS.2 nB hd, measureReal_union hd hB hS.2 nB] at h
      change v k S + v k B ≤ _
      unfold v
      linarith only [h]
    have h := le_of_tendsto ((ha k).add (tendsto_const_nhds (x := v k B))) (.of_forall hup)
    linarith
  rcases lt_trichotomy (T (chi B)) 0 with h | h | h
  · obtain ⟨k, hk⟩ := exists_int_lt (μ.real B / T (chi B))
    have := (lt_div_iff_of_neg h).mp hk
    exact False.elim (by linarith only [this, show (k : ℝ) * T (chi B) - _ ≤ 0 from hkv k])
  · exact h
  · obtain ⟨k, hk⟩ := exists_int_gt (μ.real B / T (chi B))
    have := (div_lt_iff₀ h).mp hk
    exact False.elim (by linarith only [this, show (k : ℝ) * T (chi B) - _ ≤ 0 from hkv k])

private lemma simple_ext (μ : Measure E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {T U : (E → ℝ) → ℝ} (hT : IsLorentzDualFunctional μ p q T) (hU : IsLorentzDualFunctional μ p q U)
    (he : ∀ A, MeasurableSet A → μ A ≠ ∞ → T (chi A) = U (chi A)) (s : SimpleFunc E ℝ)
    (ns : lorentzNorm μ p q s ≠ ∞) : T s = U s := by
  classical
  induction s using SimpleFunc.induction with
  | @const c A hA =>
    have eχ : ⇑(SimpleFunc.piecewise A hA (SimpleFunc.const E c) (SimpleFunc.const E 0)) =
        A.indicator (fun _ => c) := by
      ext x
      by_cases hx : x ∈ A <;> simp [SimpleFunc.coe_piecewise, hx]
    rw [eχ] at ns ⊢
    by_cases hc : c = 0
    · subst c
      have hz : A.indicator (fun _ => (0 : ℝ)) = fun _ => 0 := by
        ext x
        by_cases hx : x ∈ A <;> simp [hx]
      rw [hz, functional_zero μ hp hq hT, functional_zero μ hp hq hU]
    have hc' := half_pos (abs_pos.mpr hc)
    have hset : {x | |c| / 2 < |A.indicator (fun _ => c) x|} = A := by
      ext x
      by_cases hx : x ∈ A <;> simp [hx, half_lt_self (abs_pos.mpr hc), hc'.not_gt]
    have nA := tail_finite μ hp hq ns hc'
    rw [tail, hset] at nA
    have heq : A.indicator (fun _ => c) = fun x => c * chi A x := by
      ext x
      by_cases hx : x ∈ A <;> simp [chi, hx]
    have hχ := indicator_finite μ hp hq nA zero_le_one
    rw [heq, hT.2.1 c _ (measurable_const.indicator hA) hχ,
      hU.2.1 c _ (measurable_const.indicator hA) hχ, he A hA nA]
  | @add f g hfg ihf ihg =>
    have hdis (x : E) : f x = 0 ∨ g x = 0 := by
      by_cases h : f x = 0
      · exact Or.inl h
      · exact Or.inr (not_not.mp (Set.disjoint_left.mp hfg (show x ∈ Function.support f from h)))
    have n₁ : lorentzNorm μ p q f ≠ ∞ := ne_top_of_le_ne_top ns (norm_mono μ hp hq fun x => by
      rcases hdis x with h | h <;> simp [h])
    have n₂ : lorentzNorm μ p q g ≠ ∞ := ne_top_of_le_ne_top ns (norm_mono μ hp hq fun x => by
      rcases hdis x with h | h <;> simp [h])
    exact (hT.1 _ _ f.measurable g.measurable n₁ n₂).trans
      ((congrArg₂ (· + ·) (ihf n₁) (ihg n₂)).trans (hU.1 _ _ f.measurable g.measurable n₁ n₂).symm)

private lemma functional_ext (μ : Measure E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {T U : (E → ℝ) → ℝ} (hT : IsLorentzDualFunctional μ p q T) (hU : IsLorentzDualFunctional μ p q U)
    (he : ∀ A, MeasurableSet A → μ A ≠ ∞ → T (chi A) = U (chi A))
    {f : E → ℝ} (hf : Measurable f) (nf : lorentzNorm μ p q f ≠ ∞) : T f = U f := by
  let s := SimpleFunc.approxOn f hf univ 0 (mem_univ _)
  have hd (n : ℕ) (x : E) : |s n x - f x| ≤ |f x| := by
    have h := NNReal.coe_le_coe.mpr (SimpleFunc.nnnorm_approxOn_le hf (mem_univ (0 : ℝ)) x n)
    simpa [Real.norm_eq_abs, s] using h
  have hl (x : E) : Tendsto (fun n => s n x) atTop (𝓝 (f x)) :=
    SimpleFunc.tendsto_approxOn hf (mem_univ _) (by simp)
  have hn (n : ℕ) : lorentzNorm μ p q (s n) ≠ ∞ := by
    have h : lorentzNorm μ p q (s n) ≤ lorentzNorm μ p q (fun x => 2 * f x) := by
      apply norm_mono μ hp hq
      intro x
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), two_mul]
      have ha := abs_sub_le (s n x) (f x) 0
      simp only [sub_zero] at ha
      linarith [hd n x]
    rw [norm_smul_pos μ f hp hq (by norm_num : (0 : ℝ) < 2)] at h
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top nf) h
  have ht := functional_tendsto μ hp hq hT hf nf (fun n => (s n).measurable) hd hl
  have hu := functional_tendsto μ hp hq hU hf nf (fun n => (s n).measurable) hd hl
  exact tendsto_nhds_unique (ht.congr fun n => simple_ext μ hp hq hT hU he (s n) (hn n)) hu

private lemma indicator_norm_le (μ : Measure E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (D : Set E) (f : E → ℝ) : lorentzNorm μ p q (D.indicator f) ≤ lorentzNorm μ p q f := by
  apply norm_mono μ hp hq
  intro x
  by_cases hx : x ∈ D <;> simp [hx]

private lemma indicator_dual (μ : Measure E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {T : (E → ℝ) → ℝ} (hT : IsLorentzDualFunctional μ p q T) {D : Set E} (hD : MeasurableSet D) :
    IsLorentzDualFunctional μ p q (fun f => T (D.indicator f)) := by
  have hn (f : E → ℝ) (nf : lorentzNorm μ p q f ≠ ∞) :=
    ne_top_of_le_ne_top nf (indicator_norm_le μ hp hq D f)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f g hf hg nf ng
    exact (congrArg T (D.indicator_add f g)).trans
      (hT.1 _ _ (hf.indicator hD) (hg.indicator hD) (hn f nf) (hn g ng))
  · intro c f hf nf
    exact (congrArg T (funext (D.indicator_const_mul f c))).trans
      (hT.2.1 _ _ (hf.indicator hD) (hn f nf))
  · intro f g hf hg nf ng he
    apply hT.2.2.1 _ _ (hf.indicator hD) (hg.indicator hD) (hn f nf) (hn g ng)
    filter_upwards [he] with x hx
    by_cases h : x ∈ D <;> simp [h, hx]
  · obtain ⟨M, hM, hb⟩ := hT.2.2.2
    exact ⟨M, hM, fun f hf nf => (hb _ (hf.indicator hD) (hn f nf)).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono nf (indicator_norm_le μ hp hq D f)) hM)⟩

private lemma glue_density (μ : Measure E) {p q : ℝ} (hp : 1 < p) (hq : 0 < q)
    {T : (E → ℝ) → ℝ} (hT : IsLorentzDualFunctional μ p q T) :
    ∃ (g : E → ℝ) (A : ℕ → Set E), Measurable g ∧ (∀ n, MeasurableSet (A n)) ∧
      (∀ n, μ (A n) ≠ ∞) ∧ (∀ x, g x ≠ 0 → ∃ n, x ∈ A n) ∧
      ∀ B, MeasurableSet B → μ B ≠ ∞ → IntegrableOn g B μ →
        T (chi B) = ∫ x in B, g x ∂μ := by
  classical
  have hp0 := zero_lt_one.trans hp
  obtain ⟨A, hA, nA, hd, hrest⟩ := functional_support μ hp hq hT
  choose v hv _ hν using fun n => local_density μ hp0 hq hT (hA n) (nA n)
  let g (x : E) := ∑' i, (A i).indicator (v i) x
  have hg (i : ℕ) {x : E} (hx : x ∈ A i) : g x = v i x := by
    unfold g
    rw [tsum_eq_single i, indicator_of_mem hx]
    intro j hji
    exact indicator_of_notMem (Set.disjoint_left.mp (hd hji.symm) hx) _
  let S := ⋃ i, A i
  have hS : MeasurableSet S := MeasurableSet.iUnion hA
  have hz {x : E} (hx : x ∉ S) : g x = 0 := by
    have h (i : ℕ) : x ∉ A i := fun hi => hx (mem_iUnion.mpr ⟨i, hi⟩)
    simp [g, h]
  refine ⟨g, A, Measurable.tsum (fun i => (hv i).indicator (hA i)), hA, nA, ?_, ?_⟩
  · intro x hx
    by_contra! h
    exact hx (hz (by simpa [S] using h))
  intro B hB nB hi
  let W (i : ℕ) := B ∩ A i
  have hW (i) : MeasurableSet (W i) := hB.inter (hA i)
  have hdW : Pairwise fun i j => Disjoint (W i) (W j) := fun i j hij =>
    (hd hij).mono inter_subset_right inter_subset_right
  have heW : (⋃ i, W i) = B ∩ S := (inter_iUnion _ _).symm
  have hsub : (⋃ i, W i) ⊆ B := iUnion_subset fun _ => inter_subset_left
  have he (i : ℕ) : T (chi (W i)) = ∫ x in W i, g x ∂μ :=
    (hν i B hB).trans (setIntegral_congr_fun (hW i) fun x hx => (hg i hx.2).symm)
  have hsum := chi_hasSum μ hp0 hq hT W hW hdW (ne_top_of_le_ne_top nB (measure_mono hsub))
  have hs' := hasSum_integral_iUnion hW hdW (hi.mono_set hsub)
  simp_rw [he] at hsum
  have hrep := hsum.unique hs'
  rw [heW] at hrep
  have hn := ne_top_of_le_ne_top nB (measure_mono (sdiff_subset (s := B) (t := S)))
  have heB := chi_union μ hp0 hq hT (hB.diff hS) (hB.inter hS) hn
    (ne_top_of_le_ne_top nB (measure_mono inter_subset_left)) disjoint_sdiff_inter
  rw [sdiff_union_inter, hrest _ (hB.diff hS) hn Set.disjoint_sdiff_left, zero_add, hrep] at heB
  have hsg : S.indicator g = g := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx, hz]
  rwa [← setIntegral_indicator hS, hsg] at heB

private lemma norm_exhaustion (μ : Measure E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (g : E → ℝ) {D : ℕ → Set E} (hD : Monotone D) (hc : ∀ x, g x ≠ 0 → ∃ n, x ∈ D n) :
    Tendsto (fun n => lorentzNorm μ p q ((D n).indicator g)) atTop (𝓝 (lorentzNorm μ p q g)) := by
  let f (n : ℕ) := (D n).indicator g
  have htail {t : ℝ} (ht : 0 < t) (n : ℕ) : {x | t < |f n x|} = D n ∩ {x | t < |g x|} := by
    ext x
    by_cases hx : x ∈ D n <;> simp [f, hx, ht.not_gt]
  have hsets (t : ℝ) : Monotone fun n => D n ∩ {x | t < |g x|} := fun _ _ h =>
    inter_subset_inter_left _ (hD h)
  have hl (t : ℝ) (ht : 0 < t) : Tendsto (fun n => tail μ (f n) t) atTop (𝓝 (tail μ g t)) := by
    have he : (⋃ n, D n ∩ {x | t < |g x|}) = {x | t < |g x|} := by
      refine Subset.antisymm (iUnion_subset fun _ => inter_subset_right) ?_
      intro x hx
      obtain ⟨n, hn⟩ := hc x (abs_pos.mp (lt_trans ht hx))
      exact mem_iUnion.mpr ⟨n, hn, hx⟩
    simpa only [tail, htail ht, he, Function.comp_def] using tendsto_measure_iUnion_atTop (μ := μ) (hsets t)
  have h := lintegral_tendsto_of_tendsto_of_monotone (μ := powerMeasure q)
    (f := fun n t => tail μ (f n) t ^ (q / p)) (F := fun t => tail μ g t ^ (q / p))
    (fun n => ((tail_antitone μ (f n)).measurable.pow_const _).aemeasurable)
    ((pos_ae_powerMeasure q).mono fun t ht i j hij => ENNReal.rpow_le_rpow
      (by simpa only [tail, htail ht] using measure_mono (μ := μ) (hsets t hij)) (div_nonneg hq.le hp.le))
    ((pos_ae_powerMeasure q).mono fun t ht => (hl t ht).ennrpow_const _)
  have h' := (ENNReal.Tendsto.const_mul h (a := ENNReal.ofReal (p / q)) (Or.inr ENNReal.ofReal_ne_top))
  simpa only [← norm_moment μ _ hq, ENNReal.rpow_rpow_inv hq.ne'] using h'.ennrpow_const q⁻¹

/-- On a bounded truncation, the integral and the restricted functional agree on indicators.
Density extends the equality to every test used in the reverse estimate. -/
private lemma norm_truncation (μ : Measure E) {p q p' q' : ℝ} (hp : p.HolderConjugate p')
    (hq : q.HolderConjugate q') {T : (E → ℝ) → ℝ} (hT : IsLorentzDualFunctional μ p q T)
    {g : E → ℝ} (hg : Measurable g)
    (he : ∀ B, MeasurableSet B → μ B ≠ ∞ → IntegrableOn g B μ → T (chi B) = ∫ x in B, g x ∂μ)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ f : E → ℝ, Measurable f → lorentzNorm μ p q f ≠ ∞ →
      |T f| ≤ M * (lorentzNorm μ p q f).toReal)
    {D : Set E} (hD : MeasurableSet D) (nD : μ D ≠ ∞) {b : ℝ} (hb₀ : 0 ≤ b) (hbg : ∀ x ∈ D, |g x| ≤ b) :
    lorentzNorm μ p' q' (D.indicator g) ≤ reverseConstant p q p' q' * ENNReal.ofReal M := by
  let u := D.indicator g
  have hu : Measurable u := hg.indicator hD
  have hn : lorentzNorm μ p' q' u ≠ ∞ := by
    apply ne_top_of_le_ne_top (indicator_finite μ hp.symm.pos hq.symm.pos nD hb₀)
    apply norm_mono μ hp.symm.pos hq.symm.pos
    intro x
    by_cases hx : x ∈ D <;> simp [u, hx, abs_of_nonneg hb₀, hbg]
  have h₁ := indicator_dual μ hp.pos hq.pos hT hD
  have h₂ := (pairing_dual μ hp hq hu hn).1
  apply reverse_of_pairing μ hp hq hu hn hM
  intro f hf nf
  have he' (B : Set E) (hB : MeasurableSet B) (nB : μ B ≠ ∞) :
      T (D.indicator (chi B)) = ∫ x, u x * chi B x ∂μ := by
    have hi := pairing_integrableOn μ hp hq hu hn hB nB
    rw [integrableOn_indicator_iff hD] at hi
    rw [mul_indicator, integral_indicator hB, setIntegral_indicator hD, chi, indicator_indicator,
      inter_comm B D]
    exact he _ (hD.inter hB) (ne_top_of_le_ne_top nD (measure_mono inter_subset_left)) hi
  rw [← functional_ext μ hp.pos hq.pos h₁ h₂ he' hf nf]
  have hl := indicator_norm_le μ hp.pos hq.pos D f
  exact (hb _ (hf.indicator hD) (ne_top_of_le_ne_top nf hl)).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono nf hl) hM)

private lemma reverseConstant_pos {p q p' q' : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hp' : 0 < p') (hq' : 0 < q') : 0 < reverseConstant p q p' q' := by
  unfold reverseConstant
  positivity

private lemma reverseConstant_finite {p q p' q' : ℝ} (hq : 0 < q) (hq' : 0 < q') :
    reverseConstant p q p' q' ≠ ∞ := by
  unfold reverseConstant
  finiteness

private lemma representation (μ : Measure E) {p q p' q' : ℝ} (hp : p.HolderConjugate p')
    (hq : q.HolderConjugate q') {T : (E → ℝ) → ℝ} (hT : IsLorentzDualFunctional μ p q T) :
    ∃ g : E → ℝ, Measurable g ∧ lorentzNorm μ p' q' g ≠ ∞ ∧ ∀ f : E → ℝ, Measurable f →
      lorentzNorm μ p q f ≠ ∞ → T f = ∫ x, g x * f x ∂μ := by
  obtain ⟨g, A, hg, hA, nA, hc, he⟩ := glue_density μ hp.lt hq.pos hT
  let D (n : ℕ) := (⋃ i ≤ n, A i) ∩ {x | |g x| ≤ (n : ℝ)}
  have hmD (n : ℕ) : MeasurableSet (D n) := (MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun _ => hA i).inter (measurableSet_le hg.abs measurable_const)
  have hnD (n : ℕ) : μ (D n) ≠ ∞ :=
    ne_top_of_le_ne_top (measure_biUnion_ne_top (finite_le_nat n) (fun i _ => nA i))
      (measure_mono inter_subset_left)
  have hmono : Monotone D := by
    intro n m h x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx.1
    exact ⟨mem_iUnion₂.mpr ⟨i, hi.trans h, hxi⟩, le_trans (show |g x| ≤ (n : ℝ) from hx.2) (Nat.cast_le.mpr h)⟩
  have hcover (x : E) (hx : g x ≠ 0) : ∃ n, x ∈ D n := by
    obtain ⟨i, hi⟩ := hc x hx
    obtain ⟨j, hj⟩ := exists_nat_ge |g x|
    exact ⟨max i j, mem_iUnion₂.mpr ⟨i, le_max_left _ _, hi⟩, hj.trans (by exact_mod_cast le_max_right i j)⟩
  obtain ⟨M, hM, hb⟩ := hT.2.2.2
  have bound (n : ℕ) : lorentzNorm μ p' q' ((D n).indicator g) ≤
      reverseConstant p q p' q' * ENNReal.ofReal M :=
    norm_truncation μ hp hq hT hg he hM hb (hmD n) (hnD n) (Nat.cast_nonneg n) fun _ hx => hx.2
  have hn := ne_top_of_le_ne_top (ENNReal.mul_ne_top (reverseConstant_finite hq.pos hq.symm.pos)
    ENNReal.ofReal_ne_top) (le_of_tendsto' (norm_exhaustion μ hp.symm.pos hq.symm.pos g hmono hcover) bound)
  refine ⟨g, hg, hn, fun f hf nf => functional_ext μ hp.pos hq.pos hT (pairing_dual μ hp hq hg hn).1 ?_ hf nf⟩
  intro B hB nB
  simpa only [chi, mul_indicator, integral_indicator hB] using
    he B hB nB (pairing_integrableOn μ hp hq hg hn hB nB)

private lemma norm_equivalence (μ : Measure E) {p q p' q' : ℝ} (hp : p.HolderConjugate p')
    (hq : q.HolderConjugate q') {g : E → ℝ} (hg : Measurable g) (ng : lorentzNorm μ p' q' g ≠ ∞) :
    min 1 (reverseConstant p q p' q').toReal⁻¹ * (lorentzNorm μ p' q' g).toReal ≤
      dualNorm μ p q (fun f => ∫ x, g x * f x ∂μ) := by
  let T (f : E → ℝ) := ∫ x, g x * f x ∂μ
  have hT := (pairing_dual μ hp hq hg ng).1
  have hM : 0 ≤ dualNorm μ p q T := by
    apply Real.sSup_nonneg
    rintro r ⟨f, _, _, rfl⟩
    exact abs_nonneg _
  have h := reverse_of_pairing μ hp hq hg ng hM (fun _ hf nf => dual_bound μ hp.pos hq.pos hT hf nf)
  have hn := reverseConstant_finite (p := p) (p' := p') hq.pos hq.symm.pos
  have hk := ENNReal.toReal_pos (reverseConstant_pos hp.pos hq.pos hp.symm.pos hq.symm.pos).ne' hn
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hn ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at hr
  apply (mul_le_mul_of_nonneg_right (min_le_right _ _) ENNReal.toReal_nonneg).trans
  exact (inv_mul_le_iff₀ hk).mpr hr

end OMA.P_mo_326081

open OMA.P_mo_326081 in
theorem OMA.solution : type_of% @OMA.S_mo_326081.main := by
  intro p q hp hq E _ μ
  have hp' : p.HolderConjugate (conjExp p) := .conjExponent hp
  have hq' : q.HolderConjugate (conjExp q) := .conjExponent hq
  let K := reverseConstant p q (conjExp p) (conjExp q)
  have hK : 0 < K.toReal := ENNReal.toReal_pos
    (reverseConstant_pos hp'.pos hq'.pos hp'.symm.pos hq'.symm.pos).ne' (reverseConstant_finite hq'.pos hq'.symm.pos)
  refine ⟨min 1 K.toReal⁻¹, 1, lt_min zero_lt_one (inv_pos.mpr hK), min_le_left _ _, ?_, ?_⟩
  · intro g hg ng
    obtain ⟨hT, hbound⟩ := pairing_dual μ hp' hq' hg ng
    exact ⟨hT, norm_equivalence μ hp' hq' hg ng, by simpa only [one_mul] using hbound⟩
  · intro T hT
    obtain ⟨g, hg, ng, he⟩ := representation μ hp' hq' hT
    exact ⟨g, hg, ng, he, fun g' hg' ng' he' => pairing_unique μ hp' hq' hg' hg ng' ng
      fun f hf nf => (he' f hf nf).symm.trans (he f hf nf)⟩
