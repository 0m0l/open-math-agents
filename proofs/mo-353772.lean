import OMAStatements.S_mo_353772

open OMA.S_mo_353772 MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

private theorem primitive_sub (m : Measure ℝ) (x y : ℝ) :
    primitive m y - primitive m x = ∫ u in x..y, cdf m u := by
  unfold primitive
  linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((monotone_cdf m).intervalIntegrable (a := 0) (b := x))
    ((monotone_cdf m).intervalIntegrable (a := x) (b := y))]

private theorem source_weight_shift (m : Measure ℝ) (ν t x z : ℝ) :
    sourceWeight m ν t x (z + x) = weight m ν t x z := by
  rw [sourceWeight, weight, primitive_sub, add_comm z x]
  rw [show (x - (x + z)) ^ 2 = z ^ 2 by ring]

private theorem source_weight_integral (m : Measure ℝ) (ν t x : ℝ) :
    (∫ y, sourceWeight m ν t x y) = ∫ z, weight m ν t x z := by
  rw [← integral_add_right_eq_self (sourceWeight m ν t x) x (μ := volume)]
  simp only [source_weight_shift]

private theorem source_evolution_eq (m : Measure ℝ) (ν t : ℝ) :
    sourceEvolution m ν t = evolution m ν t := by
  funext x
  by_cases ht : t = 0
  · simp [sourceEvolution, evolution, ht]
  · simp only [sourceEvolution, evolution, if_neg ht]
    have hnum : (∫ y, ((x - y) / t) * sourceWeight m ν t x y) =
        ∫ z, (-z / t) * weight m ν t x z := by
      rw [← integral_add_right_eq_self
        (fun y : ℝ => ((x - y) / t) * sourceWeight m ν t x y) x (μ := volume)]
      congr 1 with z
      rw [source_weight_shift, show x - (z + x) = -z by ring]
    rw [hnum, source_weight_integral]

private theorem primitive_bound (m : Measure ℝ) (x y : ℝ) :
    |primitive m y - primitive m x| ≤ |y - x| := by
  rw [primitive_sub, ← Real.norm_eq_abs]
  simpa using (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := cdf m) (C := 1) (a := x) (b := y)
    (fun u _ => by rw [Real.norm_of_nonneg (cdf_nonneg m u)]; exact cdf_le_one m u))

private theorem primitive_cont (m : Measure ℝ) : Continuous (primitive m) :=
  (show LipschitzWith 1 (primitive m) from
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa [Real.dist_eq] using primitive_bound m y x).continuous

private theorem weight_pos (m : Measure ℝ) (ν t x z : ℝ) : 0 < weight m ν t x z :=
  Real.exp_pos _

private theorem weight_cont (m : Measure ℝ) (ν t : ℝ) :
    Continuous (fun p : ℝ × ℝ => weight m ν t p.1 p.2) := by
  unfold weight
  exact Real.continuous_exp.comp
    ((((continuous_snd.pow 2).div_const (2 * t)).add
      (((primitive_cont m).comp (continuous_fst.add continuous_snd)).sub
        ((primitive_cont m).comp continuous_fst))).neg.div_const ν)

private theorem abs_le_quadratic {t : ℝ} (ht : 0 < t) (z : ℝ) :
    |z| ≤ z ^ 2 / (4 * t) + t := by
  have h := div_nonneg (sq_nonneg (|z| - 2 * t)) (show 0 ≤ 4 * t by positivity)
  have heq : (|z| - 2 * t) ^ 2 / (4 * t) = z ^ 2 / (4 * t) + t - |z| := by
    rw [sub_sq, sq_abs]
    field_simp
    ring
  rw [heq] at h
  linarith

private theorem weight_bound (m : Measure ℝ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (x z : ℝ) : weight m ν t x z ≤ gaussianUpper ν t z := by
  have hp := (abs_le.mp (primitive_bound m x (x + z))).1
  rw [add_sub_cancel_left] at hp
  have hquad := abs_le_quadratic ht z
  rw [weight, gaussianUpper, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hab : z ^ 2 / (2 * t) = 2 * (z ^ 2 / (4 * t)) := by
    field_simp
    ring
  rw [hab]
  have hq : -(2 * (z ^ 2 / (4 * t)) + (primitive m (x + z) - primitive m x)) ≤
      t - z ^ 2 / (4 * t) := by linarith
  have heq : (t - z ^ 2 / (4 * t)) / ν =
      t / ν + -(1 / (4 * t * ν)) * z ^ 2 := by
    field_simp [ht.ne', hν.ne']
    ring
  rw [← heq]
  exact div_le_div_of_nonneg_right hq hν.le

private theorem weight_lower (m : Measure ℝ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (x z : ℝ) : gaussianLower ν t z ≤ weight m ν t x z := by
  have hp := (abs_le.mp (primitive_bound m x (x + z))).2
  rw [add_sub_cancel_left] at hp
  have hquad := abs_le_quadratic ht z
  rw [gaussianLower, ← Real.exp_add, weight]
  apply Real.exp_le_exp.mpr
  have heq : -(t / ν) + -(3 / (4 * t * ν)) * z ^ 2 =
      -(z ^ 2 / (2 * t) + (z ^ 2 / (4 * t) + t)) / ν := by
    field_simp [ht.ne', hν.ne']
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith) hν.le

private theorem gaussian_lower_int {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    Integrable (gaussianLower ν t) :=
  (integrable_exp_neg_mul_sq (b := 3 / (4 * t * ν)) (by positivity)).const_mul _

private theorem gaussian_lower_integral_pos {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    0 < ∫ z, gaussianLower ν t z := by
  have hpos (z : ℝ) : 0 < gaussianLower ν t z := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  exact integral_pos_of_integrable_nonneg_nonzero (by unfold gaussianLower; fun_prop)
    (gaussian_lower_int hν ht) (fun z => (hpos z).le) (hpos 0).ne'

private theorem gaussian_upper_int {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    Integrable (gaussianUpper ν t) :=
  (integrable_exp_neg_mul_sq (b := 1 / (4 * t * ν)) (by positivity)).const_mul _

private theorem moment_bound_int {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    Integrable (fun z : ℝ => |(-z) / t| * gaussianUpper ν t z) := by
  have h := (integrable_mul_exp_neg_mul_sq (b := 1 / (4 * t * ν))
      (by positivity : 0 < 1 / (4 * t * ν))).norm.const_mul (Real.exp (t / ν) / t)
  convert h using 1
  funext z
  simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos ht,
    abs_of_pos (Real.exp_pos _), gaussianUpper]
  ring

private theorem weight_int (m : Measure ℝ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    Integrable (weight m ν t x) :=
  (gaussian_upper_int hν ht).mono'
    ((weight_cont m ν t).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (weight_pos m ν t x z).le]
      exact weight_bound m hν ht x z)

private theorem moment_int (m : Measure ℝ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    Integrable (fun z : ℝ => (-z / t) * weight m ν t x z) := by
  have hc : Continuous (weight m ν t x) :=
    (weight_cont m ν t).comp (continuous_const.prodMk continuous_id)
  refine (moment_bound_int hν ht).mono' ((by fun_prop : Continuous
    (fun z : ℝ => (-z / t) * weight m ν t x z))).aestronglyMeasurable ?_
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos m ν t x z)]
  exact mul_le_mul_of_nonneg_left (weight_bound m hν ht x z) (abs_nonneg _)

private theorem source_estimates (m : Measure ℝ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (x : ℝ) :
    (∀ y : ℝ, gaussianLower ν t (y - x) ≤ sourceWeight m ν t x y ∧
      sourceWeight m ν t x y ≤ gaussianUpper ν t (y - x)) ∧
    Integrable (sourceWeight m ν t x) ∧
    Integrable (fun y : ℝ => ((x - y) / t) * sourceWeight m ν t x y) ∧
    (∫ z, gaussianLower ν t z) ≤ (∫ y, sourceWeight m ν t x y) ∧
    (∫ y, sourceWeight m ν t x y) ≤ (∫ z, gaussianUpper ν t z) := by
  have hshift := measurePreserving_add_right (volume : Measure ℝ) x
  have hemb := (MeasurableEquiv.addRight x).measurableEmbedding
  refine ⟨fun y => ?_, ?_, ?_, ?_, ?_⟩
  · have hy := source_weight_shift m ν t x (y - x)
    rw [sub_add_cancel] at hy
    rw [hy]
    exact ⟨weight_lower m hν ht x (y - x), weight_bound m hν ht x (y - x)⟩
  · apply (hshift.integrable_comp_emb hemb).mp
    change Integrable (fun z => sourceWeight m ν t x (z + x))
    simpa only [source_weight_shift] using weight_int m hν ht x
  · apply (hshift.integrable_comp_emb hemb).mp
    change Integrable (fun z => ((x - (z + x)) / t) * sourceWeight m ν t x (z + x))
    have hdiff (z : ℝ) : x - (z + x) = -z := by ring
    simpa only [source_weight_shift, hdiff] using moment_int m hν ht x
  · rw [source_weight_integral]
    exact integral_mono (gaussian_lower_int hν ht) (weight_int m hν ht x)
      (weight_lower m hν ht x)
  · rw [source_weight_integral]
    exact integral_mono (weight_int m hν ht x) (gaussian_upper_int hν ht)
      (weight_bound m hν ht x)

private theorem den_pos (m : Measure ℝ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    0 < ∫ z, weight m ν t x z :=
  (gaussian_lower_integral_pos hν ht).trans_le
    (integral_mono (gaussian_lower_int hν ht) (weight_int m hν ht x)
      (weight_lower m hν ht x))

private theorem weight_ratio (m : Measure ℝ) {ν t x y : ℝ} (hν : 0 < ν) (hxy : x ≤ y) :
    Antitone (fun z => weight m ν t y z / weight m ν t x z) := by
  intro a b hab
  simp only [weight, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have h : primitive m (x + b) - primitive m (x + a) ≤
      primitive m (y + b) - primitive m (y + a) := by
    rw [primitive_sub, primitive_sub, add_comm x b, add_comm x a, add_comm y b, add_comm y a,
      ← intervalIntegral.integral_comp_add_right, ← intervalIntegral.integral_comp_add_right]
    have hm (c : ℝ) : Monotone (fun z => cdf m (z + c)) :=
      fun _ _ h => monotone_cdf m (add_le_add_left h c)
    exact intervalIntegral.integral_mono_on hab (hm x).intervalIntegrable
      (hm y).intervalIntegrable (fun z _ => monotone_cdf m (add_le_add_right hxy z))
  simp only [← sub_div]
  apply (div_le_div_iff_of_pos_right hν).2
  linarith

private theorem evolution_mono (m : Measure ℝ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    Monotone (evolution m ν t) := by
  intro x y hxy
  have ht' : t ≠ 0 := ht.ne'
  simp only [evolution, if_neg ht']
  let f := weight m ν t x
  let g := weight m ν t y
  let u : ℝ → ℝ := fun z => -z / t
  let k := (∫ z, u z * f z) / (∫ z, f z)
  let c := -t * k
  let r : ℝ → ℝ := fun z => g z / f z
  have hc : u c = k := by
    dsimp [u, c]
    field_simp
  have hu : Antitone u := fun _ _ h => div_le_div_of_nonneg_right (neg_le_neg h) ht.le
  have hr : Antitone r := weight_ratio m hν hxy
  -- Centering at the first mean makes the integral of the comparison term zero.
  have hpoint (z : ℝ) : r c * ((u z - k) * f z) ≤ (u z - k) * g z := by
    have hprod : 0 ≤ (u z - k) * (r z - r c) := by
      rw [← hc]
      rcases le_total z c with h | h
      · exact mul_nonneg (sub_nonneg.mpr (hu h)) (sub_nonneg.mpr (hr h))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hu h)) (sub_nonpos.mpr (hr h))
    have hf : 0 < f z := weight_pos m ν t x z
    have hrz : r z * f z = g z := div_mul_cancel₀ _ hf.ne'
    have := mul_nonneg hprod hf.le
    calc
      r c * ((u z - k) * f z) ≤ r c * ((u z - k) * f z) +
          ((u z - k) * (r z - r c)) * f z := le_add_of_nonneg_right this
      _ = (u z - k) * g z := by rw [← hrz]; ring
  have hin (a : ℝ) : Integrable (fun z => (u z - k) * weight m ν t a z) := by
    simp only [sub_mul]
    exact (moment_int m hν ht a).sub ((weight_int m hν ht a).const_mul k)
  have hcenter (a : ℝ) :
      (∫ z, (u z - k) * weight m ν t a z) =
        (∫ z, u z * weight m ν t a z) - k * (∫ z, weight m ν t a z) := by
    have hsub := integral_sub (μ := volume) (f := fun z : ℝ => u z * weight m ν t a z)
      (g := fun z : ℝ => k * weight m ν t a z)
      (moment_int m hν ht a) ((weight_int m hν ht a).const_mul k)
    simpa only [sub_mul, Pi.sub_apply, integral_const_mul] using hsub
  have hzero : (∫ z, (u z - k) * f z) = 0 := by
    rw [hcenter x, sub_eq_zero]
    exact (div_mul_cancel₀ (∫ z, u z * f z) (den_pos m hν ht x).ne').symm
  have hg : 0 ≤ ∫ z, (u z - k) * g z := by
    have h := integral_mono ((hin x).const_mul (r c)) (hin y) hpoint
    rwa [integral_const_mul, hzero, mul_zero] at h
  change k ≤ (∫ z, u z * g z) / (∫ z, g z)
  apply (le_div_iff₀ (den_pos m hν ht y)).2
  rw [hcenter y] at hg
  exact sub_nonneg.mp hg

private theorem increment_lim (m : Measure ℝ) {l : Filter ℝ} [l.IsCountablyGenerated]
    {k : ℝ} (hc : ∀ u : ℝ, Tendsto (fun x => cdf m (u + x)) l (𝓝 k)) (z : ℝ) :
    Tendsto (fun x => primitive m (x + z) - primitive m x) l (𝓝 (z * k)) := by
  have shift (x : ℝ) :
      primitive m (x + z) - primitive m x = ∫ u in (0 : ℝ)..z, cdf m (u + x) := by
    rw [primitive_sub, intervalIntegral.integral_comp_add_right, zero_add, add_comm z x]
  simpa only [shift, intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
    (show Tendsto (fun x => ∫ u in (0 : ℝ)..z, cdf m (u + x)) l
        (𝓝 (∫ _ in (0 : ℝ)..z, k)) from by
      have hdc (s : Set ℝ) [IsFiniteMeasure (volume.restrict s)] :
          Tendsto (fun x => ∫ u in s, cdf m (u + x)) l (𝓝 (∫ _ in s, k)) :=
        tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => 1)
          (Eventually.of_forall fun x =>
            ((monotone_cdf m).comp (monotone_id.add_const x)).measurable.aestronglyMeasurable)
          (Eventually.of_forall fun x => Eventually.of_forall fun u => by
            rw [Real.norm_of_nonneg (cdf_nonneg m _)]
            exact cdf_le_one m _)
          (integrable_const _)
          (Eventually.of_forall hc)
      rcases le_total 0 z with hz | hz
      · simpa only [intervalIntegral.integral_of_le hz] using hdc (Ioc 0 z)
      · simpa only [intervalIntegral.integral_of_ge hz] using (hdc (Ioc z 0)).neg)

private theorem evolution_lim_of_weight (m : Measure ℝ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) {l : Filter ℝ} [l.IsCountablyGenerated]
    {w : ℝ → ℝ} (hw : ∀ z, Tendsto (fun x => weight m ν t x z) l (𝓝 (w z)))
    (hwpos : 0 < ∫ z, w z) :
    Tendsto (evolution m ν t) l (𝓝 ((∫ z, (-z / t) * w z) / (∫ z, w z))) := by
  have hd : Tendsto (fun x => ∫ z, weight m ν t x z) l (𝓝 (∫ z, w z)) :=
    tendsto_integral_filter_of_dominated_convergence (gaussianUpper ν t)
      (Eventually.of_forall fun x => (weight_int m hν ht x).aestronglyMeasurable)
      (Eventually.of_forall fun x => Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (weight_pos m ν t x z).le]
        exact weight_bound m hν ht x z)
      (gaussian_upper_int hν ht) (Eventually.of_forall hw)
  have hn : Tendsto (fun x => ∫ z, (-z / t) * weight m ν t x z) l
      (𝓝 (∫ z, (-z / t) * w z)) :=
    tendsto_integral_filter_of_dominated_convergence (fun z => |(-z) / t| * gaussianUpper ν t z)
      (Eventually.of_forall fun x => (moment_int m hν ht x).aestronglyMeasurable)
      (Eventually.of_forall fun x => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos m ν t x z)]
        exact mul_le_mul_of_nonneg_left (weight_bound m hν ht x z) (abs_nonneg _))
      (moment_bound_int hν ht) (Eventually.of_forall fun z => (hw z).const_mul _)
  have he : evolution m ν t = fun x =>
      (∫ z, (-z / t) * weight m ν t x z) / (∫ z, weight m ν t x z) := by
    funext x
    simp only [evolution, if_neg ht.ne']
  rw [he]
  exact hn.div hd hwpos.ne'

private theorem evolution_end (m : Measure ℝ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {l : Filter ℝ} [l.IsCountablyGenerated] {k : ℝ}
    (hc : ∀ u : ℝ, Tendsto (fun x => cdf m (u + x)) l (𝓝 k)) :
    Tendsto (evolution m ν t) l (𝓝 k) := by
  let b : ℝ := 1 / (2 * t * ν)
  let f : ℝ → ℝ := fun z => Real.exp (-b * z ^ 2)
  let d : ℝ := Real.exp (t * k ^ 2 / (2 * ν))
  -- Completing the square puts the limiting Gaussian at the point `-t * k`.
  let w : ℝ → ℝ := fun z => d * f (z + t * k)
  have hd : 0 < d := Real.exp_pos _
  have hf : Integrable f := integrable_exp_neg_mul_sq (by dsimp [b]; positivity)
  have hfpos : 0 < ∫ z, f z :=
    integral_pos_of_integrable_nonneg_nonzero (by dsimp [f]; fun_prop) hf
      (fun _ => (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'
  have hw (z : ℝ) : Tendsto (fun x => weight m ν t x z) l (𝓝 (w z)) := by
    have heq : w z = Real.exp (-(z ^ 2 / (2 * t) + z * k) / ν) := by
      dsimp [w, f, b, d]
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [heq]
    exact (Real.continuous_exp.tendsto _).comp
      (((tendsto_const_nhds (x := z ^ 2 / (2 * t))).add (increment_lim m hc z)).neg.div_const ν)
  have hden : (∫ z, w z) = d * ∫ z, f z := by
    dsimp [w]
    rw [integral_const_mul, integral_add_right_eq_self]
  have hdenpos : 0 < ∫ z, w z := by rw [hden]; exact mul_pos hd hfpos
  have hodd : (∫ z, z * f z) = 0 := by
    have h := integral_neg_eq_self (fun z : ℝ => z * f z) (μ := volume)
    simp only [f, neg_sq, neg_mul, integral_neg] at h ⊢
    linarith
  have htranslate :
      (∫ z, (-z / t) * w z) = ∫ z, ((-(z - t * k)) / t) * (d * f z) := by
    let q := fun z : ℝ => ((-(z - t * k)) / t) * (d * f z)
    calc
      (∫ z, (-z / t) * w z) = ∫ z, q (z + t * k) := by
        congr 1 with z
        simp [w, q]
      _ = ∫ z, q z := integral_add_right_eq_self ..
      _ = _ := rfl
  have hnum : (∫ z, (-z / t) * w z) = k * (∫ z, w z) := by
    rw [htranslate, hden]
    have heq (z : ℝ) : ((-(z - t * k)) / t) * (d * f z) =
        (k * d) * f z + (-d / t) * (z * f z) := by
      field_simp
      ring
    simp_rw [heq]
    have hzf : Integrable (fun z => z * f z) :=
      integrable_mul_exp_neg_mul_sq (by dsimp [b]; positivity)
    rw [integral_add (hf.const_mul (k * d)) (hzf.const_mul (-d / t)),
      integral_const_mul, integral_const_mul, hodd]
    ring
  simpa only [hnum, mul_div_cancel_right₀ _ hdenpos.ne'] using
    evolution_lim_of_weight m hν ht hw hdenpos

theorem OMA.solution : type_of% @OMA.S_mo_353772.main := by
  intro m _ ν t hν ht
  rw [source_evolution_eq]
  rcases ht.eq_or_lt with h | ht
  · subst t
    have he : evolution m ν 0 = cdf m := by
      funext x
      simp [evolution]
    rw [he]
    exact ⟨monotone_cdf m, tendsto_cdf_atBot m, tendsto_cdf_atTop m,
      (cdf m).right_continuous', fun ht => (lt_irrefl _ ht).elim⟩
  · have hcont : Continuous (evolution m ν t) := by
      rw [continuous_iff_continuousAt]
      intro x
      have hw (z : ℝ) :
          Tendsto (fun a => weight m ν t a z) (𝓝 x) (𝓝 (weight m ν t x z)) :=
        ((weight_cont m ν t).comp (continuous_id.prodMk continuous_const)).continuousAt
      have h := evolution_lim_of_weight m hν ht hw (den_pos m hν ht x)
      change Tendsto (evolution m ν t) (𝓝 x) (𝓝 (evolution m ν t x))
      rw [show evolution m ν t x =
        (∫ z, (-z / t) * weight m ν t x z) / (∫ z, weight m ν t x z) by
          simp only [evolution, if_neg ht.ne']]
      exact h
    refine ⟨evolution_mono m hν ht, evolution_end m hν ht ?_,
      evolution_end m hν ht ?_, fun _ => hcont.continuousAt.continuousWithinAt,
      fun _ => ⟨hcont, gaussian_lower_int hν ht, gaussian_upper_int hν ht,
        gaussian_lower_integral_pos hν ht, source_estimates m hν ht⟩⟩
    · intro u
      exact (tendsto_cdf_atBot m).comp (tendsto_atBot_add_const_left atBot u tendsto_id)
    · intro u
      exact (tendsto_cdf_atTop m).comp (tendsto_atTop_add_const_left atTop u tendsto_id)
