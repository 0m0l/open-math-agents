import OMAStatements.S_mo_407685

/-!
# Principal argument and the time spent in the lower half-plane

Özbek and Steuding, *On the distribution of the argument of the Riemann zeta-function
on the critical line*, Uniform Distribution Theory 10 (2015), Corollary 4, prove the
continuous equidistribution modulo π used in the first hypothesis.
https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol10/no2/09OzSteu.pdf
-/

namespace OMA.R_mo_407685_R1

open Filter Topology Set MeasureTheory

/-- Continuous equidistribution of the argument modulo π, with angles measured in units of π. -/
def H1 : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
    Tendsto (fun x : ℝ => (volume.restrict (Ioc 0 x)).real
      {t : ℝ | Int.fract ((1 / Real.pi) *
        Complex.arg (riemannZeta (1 / 2 + 2 * Real.pi * Complex.I * t))) ∈ Ico a b} / x)
      atTop (𝓝 (b - a))

/-- The lower half-plane has asymptotic time density one half. -/
def H2 : Prop :=
  Tendsto (fun x : ℝ => (volume.restrict (Ioc 0 x)).real
    {t : ℝ | (riemannZeta (1 / 2 + 2 * Real.pi * Complex.I * t)).im < 0} / x)
    atTop (𝓝 (1 / 2))

/-- Integrating the limiting tail probabilities gives the mean of the uniform law. -/
lemma mean_of_uniform_tails (f : ℝ → ℝ) (hf : Measurable f)
    (hr : ∀ t, f t ∈ Ico 0 1)
    (ht : ∀ u ∈ Ioc (0 : ℝ) 1, Tendsto (fun x : ℝ =>
      (volume.restrict (Ioc 0 x)).real {t | u ≤ f t} / x) atTop (𝓝 (1 - u))) :
    Tendsto (fun x : ℝ => (∫ t in (0 : ℝ)..x, f t) / x) atTop (𝓝 (1 / 2)) := by
  let tail (x u : ℝ) := (volume.restrict (Ioc 0 x)).real {t | u ≤ f t} / x
  have measurable_tail (x : ℝ) : Measurable (tail x) := by
    have hm : Antitone (fun u : ℝ => (volume.restrict (Ioc 0 x)) {t | u ≤ f t}) :=
      fun _ _ huv => measure_mono (fun _ ht => huv.trans ht)
    exact hm.measurable.ennreal_toReal.div_const x
  have bound (x : ℝ) (hx : 0 < x) (u : ℝ) : ‖tail x u‖ ≤ 1 := by
    have hvolume : (volume.restrict (Ioc 0 x)).real {t | u ≤ f t} ≤ x := by
      rw [measureReal_restrict_apply' measurableSet_Ioc]
      calc
        _ ≤ volume.real (Ioc 0 x) :=
          measureReal_mono inter_subset_right (by simp [Real.volume_Ioc])
        _ = x := by rw [Real.volume_real_Ioc_of_le hx.le, sub_zero]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg measureReal_nonneg hx.le)]
    exact (div_le_one hx).2 hvolume
  have limit := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioc (0 : ℝ) 1)) (F := tail) (f := fun u => 1 - u)
    (l := atTop) (fun _ => (1 : ℝ))
    (Eventually.of_forall fun x => (measurable_tail x).aestronglyMeasurable)
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx => ae_of_all _ (bound x hx))
    (integrable_const _) ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => ht u hu)
  have hint : (∫ u in Ioc (0 : ℝ) 1, (1 - u)) = 1 / 2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun u : ℝ => u)
        intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    norm_num
  rw [hint] at limit
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hfi : Integrable f (volume.restrict (Ioc 0 x)) :=
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ fun t => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hr t).1] using (hr t).2.le)
  rw [intervalIntegral.integral_of_le hx.le, hfi.integral_eq_integral_Ioc_meas_le
    (ae_of_all _ fun t => (hr t).1) (ae_of_all _ fun t => (hr t).2.le)]
  exact integral_div _ _

/-- A ray with fractional angle zero has density zero by enclosing it in arbitrarily short arcs. -/
private lemma boundary_density (A : ℝ → ℝ)
    (harc : ∀ b : ℝ, 0 < b → b ≤ 1 → Tendsto (fun x : ℝ =>
      (volume.restrict (Ioc 0 x)).real {t | Int.fract (A t) ∈ Ico 0 b} / x)
      atTop (𝓝 b)) :
    Tendsto (fun x : ℝ => (volume.restrict (Ioc 0 x)).real {t | A t = 1} / x)
      atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact hc.trans_le (div_nonneg measureReal_nonneg hx.le)
  · intro c hc
    let b := min (c / 2) 1
    have hb : 0 < b := lt_min (by linarith) zero_lt_one
    have hbc : b < c := (min_le_left _ _).trans_lt (by linarith)
    filter_upwards [(harc b hb (min_le_right _ _)).eventually_lt_const hbc,
      eventually_gt_atTop (0 : ℝ)] with x h hx
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (measureReal_mono ?_) hx.le) h
    intro t ht
    change Int.fract (A t) ∈ Ico 0 b
    rw [show A t = 1 from ht, Int.fract_one]
    exact ⟨le_rfl, hb⟩

private lemma split_angle (z : ℂ) :
    let a := (1 / Real.pi) * z.arg
    a = Int.fract a - (if z.im < 0 then 1 else 0) + (if a = 1 then 1 else 0) := by
  dsimp only
  let a := (1 / Real.pi) * z.arg
  change a = Int.fract a - (if z.im < 0 then 1 else 0) + (if a = 1 then 1 else 0)
  have hlo : -1 < a := by
    dsimp [a]
    rw [one_div, inv_mul_eq_div]
    exact (lt_div_iff₀ Real.pi_pos).2 (by linarith [Complex.neg_pi_lt_arg z])
  have hhi : a ≤ 1 := by
    dsimp [a]
    rw [one_div, inv_mul_eq_div]
    exact (div_le_one Real.pi_pos).2 (Complex.arg_le_pi z)
  have hneg : a < 0 ↔ z.im < 0 := by
    rw [← Complex.arg_neg_iff]
    dsimp [a]
    rw [one_div, inv_mul_eq_div, div_lt_iff₀ Real.pi_pos, zero_mul]
  by_cases hn : z.im < 0
  · have ha := hneg.mpr hn
    have hf : ⌊a⌋ = -1 := Int.floor_eq_iff.mpr (by norm_num; exact ⟨hlo.le, ha⟩)
    simp [Int.fract, hf, hn, ne_of_lt (ha.trans zero_lt_one)]
  · have ha := le_of_not_gt (mt hneg.mp hn)
    by_cases he : a = 1
    · simp [he, hn]
    · simp [hn, he, Int.fract_eq_self.2 ⟨ha, lt_of_le_of_ne hhi he⟩]

/-- Under equidistribution modulo π, the mean principal angle plus the lower
half-plane density tends to one half, even if neither summand has a limit. -/
theorem mean_add_lower_density (harcs : H1) :
    Tendsto (fun x : ℝ =>
      (1 / x) * (∫ t in (0 : ℝ)..x, (1 / Real.pi) *
        Complex.arg (riemannZeta (1 / 2 + 2 * Real.pi * Complex.I * t))) +
      (volume.restrict (Ioc 0 x)).real
        {t : ℝ | (riemannZeta (1 / 2 + 2 * Real.pi * Complex.I * t)).im < 0} / x)
      atTop (𝓝 (1 / 2)) := by
  let s (t : ℝ) : ℂ := 1 / 2 + 2 * Real.pi * Complex.I * t
  let z (t : ℝ) := riemannZeta (s t)
  let A (t : ℝ) := (1 / Real.pi) * (z t).arg
  let f (t : ℝ) := Int.fract (A t)
  let lower := {t : ℝ | (z t).im < 0}
  let cut := {t : ℝ | A t = 1}
  have hs : Continuous s := by dsimp [s]; fun_prop
  have hz : Continuous z := by
    refine continuous_iff_continuousAt.2 fun t =>
      (differentiableAt_riemannZeta (s := s t) ?_).continuousAt.comp hs.continuousAt
    intro h
    have hreal := congrArg Complex.re h
    norm_num [s, Complex.mul_re, Complex.mul_im] at hreal
  have hA : Measurable A := measurable_const.mul (Complex.measurable_arg.comp hz.measurable)
  have hf : Measurable f := hA.fract
  have hr (t : ℝ) : f t ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hlower : MeasurableSet lower :=
    measurableSet_lt (Complex.continuous_im.comp hz).measurable measurable_const
  have hcut : MeasurableSet cut := measurableSet_eq_fun hA measurable_const
  change ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → Tendsto (fun x : ℝ =>
    (volume.restrict (Ioc 0 x)).real {t | f t ∈ Ico a b} / x) atTop (𝓝 (b - a)) at harcs
  have hmean := mean_of_uniform_tails f hf hr (by
    intro u hu
    rcases hu.2.lt_or_eq with hlt | rfl
    · have hset : {t | f t ∈ Ico u 1} = {t | u ≤ f t} := by
        ext t
        exact and_iff_left (hr t).2
      simpa only [hset] using harcs u 1 hu.1.le hlt le_rfl
    · have hset : {t | 1 ≤ f t} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun t => not_le.mpr (hr t).2
      simp [hset])
  have hboundary := boundary_density A (fun b hb hb' => by
    simpa only [sub_zero] using harcs 0 b le_rfl hb hb')
  change Tendsto (fun x : ℝ => (1 / x) * (∫ t in (0 : ℝ)..x, A t) +
    (volume.restrict (Ioc 0 x)).real lower / x) atTop (𝓝 (1 / 2))
  have hsum := hmean.add hboundary
  rw [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  let μ : Measure ℝ := volume.restrict (Ioc 0 x)
  have : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioc 0 x)))
  have hfi : Integrable f μ := (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun t => by simpa [Real.norm_eq_abs, abs_of_nonneg (hr t).1] using (hr t).2.le)
  have hlowi : Integrable (lower.indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hlower
  have hcuti : Integrable (cut.indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hcut
  have hsplit : A = (fun t => f t - lower.indicator 1 t + cut.indicator 1 t) := by
    funext t
    simpa only [f, lower, cut, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, A]
      using split_angle (z t)
  simp only [intervalIntegral.integral_of_le hx.le]
  change (∫ t, f t ∂μ) / x + μ.real cut / x =
    (1 / x) * (∫ t, A t ∂μ) + μ.real lower / x
  have hdiff : Integrable (fun t => f t - lower.indicator 1 t) μ := hfi.sub hlowi
  rw [hsplit, integral_add hdiff hcuti, integral_sub hfi hlowi,
    integral_indicator_one hlower, integral_indicator_one hcut]
  ring

/-- The half-plane density is both necessary and sufficient under equidistribution modulo π. -/
theorem lower_density_iff_zero_mean (harcs : H1) : H2 ↔ type_of% @OMA.S_mo_407685.main := by
  constructor
  · intro hlower
    simpa only [add_sub_cancel_right, sub_self] using (mean_add_lower_density harcs).sub hlower
  · intro hmean
    simpa only [H2, add_sub_cancel_left, sub_zero] using (mean_add_lower_density harcs).sub hmean

theorem main : H1 → H2 → type_of% @OMA.S_mo_407685.main := by
  intro harcs
  exact (lower_density_iff_zero_mean harcs).mp

end OMA.R_mo_407685_R1
