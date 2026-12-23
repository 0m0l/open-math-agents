import OMAStatements.S_mo_444467
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set
open scoped Topology FourierTransform NNReal ENNReal

namespace PowerExponentialOrdering

-- Compactify the nonnegative rates using the coordinate s = exp(-rate).
private abbrev UnitI := Set.Icc (0 : ℝ) 1
private abbrev Pos := Set.Ioi (0 : ℝ)

private noncomputable def laplace (μ : ProbabilityMeasure UnitI) (u : Pos) : ℝ :=
  ∫ s, (s : ℝ) ^ (u : ℝ) ∂(μ : Measure UnitI)

private noncomputable def mixtures : Set (Pos → ℝ) := Set.range laplace

private theorem powerContinuous (u : Pos) : Continuous (fun s : UnitI => (s : ℝ) ^ (u : ℝ)) :=
  continuous_subtype_val.rpow_const fun _ => Or.inr u.property.le

private theorem mixtures_closed : IsClosed mixtures := by
  apply (isCompact_range (f := laplace) ?_).isClosed
  exact continuous_pi fun u => ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_, powerContinuous u⟩ : C(UnitI, ℝ))

private theorem mixtures_limit {f : ℕ → Pos → ℝ} {g : Pos → ℝ}
    (hf : ∀ n, f n ∈ mixtures) (hg : ∀ u, Tendsto (fun n => f n u) atTop (𝓝 (g u))) :
    g ∈ mixtures :=
  mixtures_closed.mem_of_tendsto (tendsto_pi_nhds.mpr hg) (.of_forall hf)

private theorem mixtures_one : (fun _ => 1) ∈ mixtures := by
  refine ⟨diracProba ⟨1, by simp⟩, ?_⟩
  funext u
  simp [laplace, diracProba]

private theorem mixtures_mul {f g : Pos → ℝ} (hf : f ∈ mixtures) (hg : g ∈ mixtures) :
    f * g ∈ mixtures := by
  obtain ⟨μ, rfl⟩ := hf
  obtain ⟨ν, rfl⟩ := hg
  let mulI (s : UnitI × UnitI) : UnitI :=
    ⟨(s.1 : ℝ) * (s.2 : ℝ),
      mul_nonneg s.1.property.1 s.2.property.1,
      mul_le_one₀ s.1.property.2 s.2.property.1 s.2.property.2⟩
  have hm : Measurable mulI := by
    exact (measurable_subtype_coe.comp measurable_fst |>.mul
      (measurable_subtype_coe.comp measurable_snd)).subtype_mk
  let ρ : ProbabilityMeasure (UnitI × UnitI) :=
    ⟨(μ : Measure UnitI).prod (ν : Measure UnitI), inferInstance⟩
  refine ⟨ρ.map hm.aemeasurable, ?_⟩
  funext u
  unfold laplace
  rw [ProbabilityMeasure.toMeasure_map, integral_map hm.aemeasurable (powerContinuous u).aestronglyMeasurable]
  change (∫ s, ((s.1 : ℝ) * (s.2 : ℝ)) ^ (u : ℝ)
    ∂((μ : Measure UnitI).prod (ν : Measure UnitI))) = _
  calc
    _ = ∫ s : UnitI × UnitI, (s.1 : ℝ) ^ (u : ℝ) * (s.2 : ℝ) ^ (u : ℝ)
        ∂((μ : Measure UnitI).prod (ν : Measure UnitI)) := by
      apply integral_congr_ae
      exact .of_forall fun s => Real.mul_rpow s.1.property.1 s.2.property.1
    _ = _ := by
      rw [Pi.mul_apply]
      exact integral_prod_mul (μ := (μ : Measure UnitI)) (ν := (ν : Measure UnitI))
        (fun s => (s : ℝ) ^ (u : ℝ)) (fun s => (s : ℝ) ^ (u : ℝ))

private theorem mixtures_pow {f : Pos → ℝ} (hf : f ∈ mixtures) (n : ℕ) :
    (fun u => f u ^ n) ∈ mixtures := by
  induction n with
  | zero => simpa using mixtures_one
  | succ n ih =>
    have h := mixtures_mul ih hf
    change (fun u => f u ^ n * f u) ∈ mixtures at h
    simpa [pow_succ] using h

private theorem mixtures_finite (n : ℕ) (w : ℕ → ℝ) (s : ℕ → UnitI)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i ∈ Finset.range n, w i ≤ 1) :
    (fun u : Pos => ∑ i ∈ Finset.range n, w i * (s i : ℝ) ^ (u : ℝ)) ∈ mixtures := by
  let δ (i : ℕ) : Measure UnitI := ENNReal.ofReal (w i) • Measure.dirac (s i)
  let d := ENNReal.ofReal (1 - ∑ i ∈ Finset.range n, w i)
  let μ := d • Measure.dirac (⟨0, by simp⟩ : UnitI) + ∑ i ∈ Finset.range n, δ i
  have hmass : μ univ = 1 := by
    simp only [μ, δ, d, Measure.add_apply, Measure.finsetSum_apply,
      Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),
        ← ENNReal.ofReal_add (sub_nonneg.mpr hW) (Finset.sum_nonneg (fun i _ => hw i))]
    simp
  refine ⟨⟨μ, ⟨hmass⟩⟩, ?_⟩
  funext u
  change (∫ z : UnitI, (z : ℝ) ^ (u : ℝ) ∂μ) = _
  have hdirac (z : UnitI) (c : ℝ≥0∞) (hc : c ≠ ∞) :
      Integrable (fun a : UnitI => (a : ℝ) ^ (u : ℝ)) (c • Measure.dirac z) :=
    (integrable_dirac (by simp)).smul_measure hc
  have hi (i : ℕ) : Integrable (fun a : UnitI => (a : ℝ) ^ (u : ℝ)) (δ i) :=
    hdirac _ _ ENNReal.ofReal_ne_top
  rw [integral_add_measure (hdirac _ _ ENNReal.ofReal_ne_top)
    (integrable_finsetSum_measure.2 fun i _ => hi i), integral_finsetSum_measure (fun i _ => hi i)]
  simp [δ, integral_smul_measure, integral_dirac, Real.zero_rpow u.property.ne', hw]

private theorem choose_sign {r : ℝ} (hr : r ≤ 1) (n : ℕ) :
    0 ≤ (-1 : ℝ) ^ n * Ring.choose (r - 1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Ring.choose_smul_choose (r - 1) (n := n + 1) (k := n) (Nat.le_succ n)
    rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
      Ring.choose_one_right] at h
    apply nonneg_of_mul_nonneg_right (a := ((n + 1 : ℕ) : ℝ)) _ (by positivity)
    calc
      _ = (1 - r + n) * ((-1 : ℝ) ^ n * Ring.choose (r - 1) n) := by
        rw [pow_succ]
        linear_combination -((-1 : ℝ) ^ n) * h
      _ ≥ 0 := mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) ih

private noncomputable def weight (r : ℝ) (i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * Ring.choose r (i + 1)

private theorem weight_nonneg {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (i : ℕ) :
    0 ≤ weight r i := by
  have h := Ring.choose_smul_choose r (n := i + 1) (k := 1) (by omega)
  rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.add_sub_cancel,
    Nat.cast_one] at h
  unfold weight
  have hmul : 0 ≤ r * ((-1 : ℝ) ^ i * Ring.choose (r - 1) i) :=
    mul_nonneg hr (choose_sign hr' i)
  have heq : r * ((-1 : ℝ) ^ i * Ring.choose (r - 1) i) =
      ((i + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ i * Ring.choose r (i + 1)) := by
    linear_combination -((-1 : ℝ) ^ i) * h
  rw [heq] at hmul
  exact nonneg_of_mul_nonneg_right hmul (by positivity)

private theorem weight_sum (r : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, weight r i = 1 - (-1 : ℝ) ^ n * Ring.choose (r - 1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, weight, pow_succ]
    have h := Ring.choose_succ_succ (r - 1) n
    rw [sub_add_cancel] at h
    rw [h]
    ring

-- The binomial coefficients of 1 - (1 - z)^r are nonnegative for 0 ≤ r ≤ 1.
private theorem binomial_mixture {r d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hd : 0 < d) :
    (fun u : Pos => 1 - (1 - Real.exp (-d * u)) ^ r) ∈ mixtures := by
  let atom (i : ℕ) : UnitI :=
    ⟨Real.exp (-d * (i + 1)), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (by positivity))⟩
  refine mixtures_limit
    (fun n => mixtures_finite n (weight r) atom (weight_nonneg hr hr') ?_) ?_
  · rw [weight_sum]
    linarith [choose_sign hr' n]
  intro u
  let z := Real.exp (-d * (u : ℝ))
  have hz : z ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hd) u.property)⟩
  have hball : -z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, abs_neg,
      abs_of_pos hz.1]
    simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hz.2
  have hsum := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := r)).hasSum hball
  simp only [zero_add, binomialSeries_apply, List.prod_ofFn, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have ht : HasSum (fun i : ℕ => Ring.choose r (i + 1) * (-z) ^ (i + 1))
      ((1 + -z) ^ r - 1) := by
    apply (hasSum_nat_add_iff (f := fun i : ℕ => Ring.choose r i * (-z) ^ i) 1).2
    simpa using hsum
  have hlimit : Tendsto (fun n => ∑ i ∈ Finset.range n,
      -(Ring.choose r (i + 1) * (-z) ^ (i + 1))) atTop (𝓝 (1 - (1 - z) ^ r)) := by
    simpa [neg_sub, sub_eq_add_neg] using ht.neg.tendsto_sum_nat
  apply hlimit.congr
  intro n
  apply Finset.sum_congr rfl
  intro i hi
  have hzpow : (atom i : ℝ) ^ (u : ℝ) = z ^ (i + 1) := by
    change Real.exp (-d * (↑i + 1)) ^ (u : ℝ) = _
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [hzpow, weight, neg_eq_neg_one_mul z, mul_pow, pow_succ (-1 : ℝ)]
  ring

private theorem exp_power_mixture {r c : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hc : 0 < c) :
    (fun u : Pos => Real.exp (-c * (u : ℝ) ^ r)) ∈ mixtures := by
  let d (n : ℕ) : ℝ := (c / ((n : ℝ) + 1)) ^ (1 / r)
  have hd (n : ℕ) : 0 < d n := Real.rpow_pos_of_pos (div_pos hc (by positivity)) _
  have hdz : Tendsto d atTop (𝓝 0) := by
    unfold d
    have h := (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 1)
    have ht : Tendsto (fun n : ℕ => c / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Nat.cast_add] using h
    have h0 := ht.rpow_const (p := 1 / r) (Or.inr (one_div_nonneg.mpr hr.le))
    rwa [Real.zero_rpow (one_div_pos.mpr hr).ne'] at h0
  refine mixtures_limit
    (fun n => mixtures_pow (binomial_mixture hr.le hr' (hd n)) n) ?_
  intro u
  have ht : Tendsto (fun n => (1 - Real.exp (-d n * (u : ℝ))) / d n) atTop (𝓝 (u : ℝ)) := by
    have hder :
        HasDerivAt (fun x : ℝ => 1 - Real.exp (-x * (u : ℝ))) (u : ℝ) 0 := by
      simpa [Function.comp_def] using
        (((Real.hasDerivAt_exp (-0 * (u : ℝ))).comp 0
          ((hasDerivAt_neg (0 : ℝ)).mul_const (u : ℝ))).const_sub 1)
    have hp : Tendsto d atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hdz, .of_forall fun n => (hd n).ne'⟩
    simpa [Function.comp_def, slope_def_field] using hder.tendsto_slope.comp hp
  have hc' : Tendsto (fun n : ℕ => (n : ℝ) * (c / ((n : ℝ) + 1))) atTop (𝓝 c) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 1)
    convert tendsto_const_nhds.sub h using 1
    · ext n
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    · simp
  have hrpow : Tendsto (fun n => ((1 - Real.exp (-d n * (u : ℝ))) / d n) ^ r)
      atTop (𝓝 ((u : ℝ) ^ r)) :=
    ht.rpow_const (Or.inl u.property.ne')
  simp only [sub_eq_add_neg]
  apply Real.tendsto_one_add_pow_exp_of_tendsto
  convert (hc'.mul hrpow).neg using 1
  ext n
  change (n : ℝ) * -(1 - Real.exp (-d n * (u : ℝ))) ^ r = _
  rw [Real.div_rpow (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (hd n).le) u.property.le))) (hd n).le]
  have heq : d n ^ r = c / ((n : ℝ) + 1) := by
    unfold d
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one]
  rw [heq]
  field_simp
  ring

open OMA.S_mo_444467

private noncomputable def gammaRatio (a : ℝ) : ℝ := Real.Gamma (1 / a) / Real.Gamma (3 / a)

private theorem gammaRatio_pos {a : ℝ} (ha : 0 < a) : 0 < gammaRatio a :=
  div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity))

private noncomputable def rate (a : ℝ) : ℝ := (gammaRatio a) ^ (-a / 2)

private theorem rate_pos {a : ℝ} (ha : 0 < a) : 0 < rate a :=
  Real.rpow_pos_of_pos (gammaRatio_pos ha) _

private noncomputable def coeff (a : ℝ) : ℝ :=
  a / 2 / (Real.sqrt (gammaRatio a) * Real.Gamma (1 / a))

private theorem coeff_pos {a : ℝ} (ha : 0 < a) : 0 < coeff a :=
  div_pos (by positivity) (mul_pos (Real.sqrt_pos.2 (gammaRatio_pos ha))
    (Real.Gamma_pos_of_pos (by positivity)))

private noncomputable def kernel (a c x : ℝ) : ℝ := Real.exp (-(c * |x| ^ a))

private theorem density_eq {a : ℝ} (ha : 0 < a) (x : ℝ) :
    density a x = coeff a * kernel a (rate a) x := by
  have h1 : 0 < Real.Gamma (1 / a) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < Real.Gamma (3 / a) := Real.Gamma_pos_of_pos (by positivity)
  rw [density, coeff, kernel, rate, show -a / 2 = -(a / 2) by ring,
    Real.rpow_neg (gammaRatio_pos ha).le]
  change a / 2 * (Real.sqrt (Real.Gamma (3 / a)) / _ ) * _ = _
  have hs : Real.Gamma (1 / a) ^ (3 / 2 : ℝ) =
      Real.sqrt (Real.Gamma (1 / a)) * Real.Gamma (1 / a) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add h1, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hs, gammaRatio, Real.sqrt_div h1.le]
  have h1s := (Real.sqrt_pos.2 h1).ne'
  have h3s := (Real.sqrt_pos.2 h3).ne'
  congr 1
  · field_simp
  · congr 1
    ring

private theorem integrable_moment_kernel {a c q : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hq : -1 < q) : Integrable (fun x : ℝ => |x| ^ q * kernel a c x) := by
  let f (x : ℝ) := |x| ^ q * kernel a c x
  have hI : IntegrableOn f (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow hq ha hc).congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp [f, kernel, abs_of_pos (show 0 < x from hx), neg_mul]
  have hN : IntegrableOn f (Iic 0) := by
    have he : MeasurableEmbedding (fun x : ℝ => -x) :=
      (Homeomorph.neg ℝ).measurableEmbedding
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), he.integrableOn_map_iff]
    have hC : IntegrableOn f (Ici 0) := by
      rwa [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa [Function.comp_def, f, kernel, neg_preimage, neg_Iic] using hC
  apply integrableOn_univ.mp
  rw [← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hN, hI⟩

private theorem integral_moment_kernel {a c q : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hq : -1 < q) :
    (∫ x : ℝ, |x| ^ q * kernel a c x) =
      2 * (c ^ (-(q + 1) / a) * (1 / a) * Real.Gamma ((q + 1) / a)) := by
  simp only [kernel]
  rw [integral_comp_abs (f := fun x => x ^ q * Real.exp (-(c * x ^ a)))]
  have h := congrArg (fun x : ℝ => 2 * x) (integral_rpow_mul_exp_neg_mul_rpow ha hq hc)
  simpa only [neg_mul] using h

private theorem density_moment_integrable {a : ℝ} (ha : 0 < a) {q : ℝ} (hq : -1 < q) :
    Integrable (fun x : ℝ => |x| ^ q * density a x) := by
  simp_rw [density_eq ha, mul_left_comm _ (coeff a)]
  exact (integrable_moment_kernel ha (rate_pos ha) hq).const_mul _

private theorem mass_variance {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, density a x) = 1 ∧ (∫ x : ℝ, x ^ 2 * density a x) = 1 := by
  have h1 : 0 < Real.Gamma (1 / a) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < Real.Gamma (3 / a) := Real.Gamma_pos_of_pos (by positivity)
  have hR := gammaRatio_pos ha
  have hs := (Real.sqrt_pos.2 hR).ne'
  have moment (q : ℝ) (hq : -1 < q) :
      (∫ x : ℝ, |x| ^ q * density a x) =
        (gammaRatio a) ^ ((q + 1) / 2) * Real.Gamma ((q + 1) / a) /
          (Real.sqrt (gammaRatio a) * Real.Gamma (1 / a)) := by
    simp_rw [density_eq ha, mul_left_comm _ (coeff a)]
    rw [integral_const_mul, integral_moment_kernel ha (rate_pos ha) hq,
      rate, ← Real.rpow_mul hR.le,
      show (-a / 2) * (-(q + 1) / a) = (q + 1) / 2 by field_simp]
    unfold coeff
    field_simp
  constructor
  · have hm := moment 0 (by norm_num)
    simp only [Real.rpow_zero, one_mul, zero_add, ← Real.sqrt_eq_rpow] at hm
    rw [div_self (mul_ne_zero hs h1.ne')] at hm
    exact hm
  · have hm := moment 2 (by norm_num)
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hR,
      Real.rpow_one, ← Real.sqrt_eq_rpow] at hm
    norm_num only [Nat.reduceAdd, Real.rpow_two, sq_abs] at hm
    have hquot : Real.sqrt (gammaRatio a) * gammaRatio a * Real.Gamma (3 / a) /
        (Real.sqrt (gammaRatio a) * Real.Gamma (1 / a)) = 1 := by
      unfold gammaRatio
      field_simp
    have harg : (2 : ℝ) + 1 = 3 := by norm_num
    simpa only [harg, Real.rpow_two, sq_abs, hquot] using hm

private theorem density_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (density a) := by
  simpa using density_moment_integrable ha (q := 0) (by norm_num)

private theorem density_nonneg {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 ≤ density a x := by
  rw [density_eq ha, kernel]
  exact mul_nonneg (coeff_pos ha).le (Real.exp_nonneg _)

private theorem density_continuous {a : ℝ} (ha : 0 < a) : Continuous (density a) := by
  rw [show density a = (fun x => coeff a * Real.exp (-(rate a * |x| ^ a))) by
    exact funext (density_eq ha)]
  exact continuous_const.mul
    (Real.continuous_exp.comp ((continuous_const.mul
      (continuous_abs.rpow_const fun _ => Or.inr ha.le)).neg))

private noncomputable def wave (w x : ℝ) : ℝ := Real.cos (2 * Real.pi * x * w)

private theorem wave_bound (w x : ℝ) : ‖wave w x‖ ≤ 1 :=
  Real.abs_cos_le_one _

private theorem transform_eq {a : ℝ} (ha : 0 < a) (w : ℝ) :
    transform a w = ∫ x : ℝ, density a x * wave w x := by
  rw [transform, Real.fourier_real_eq_integral_exp_smul]
  have hi : Integrable (fun x : ℝ =>
      Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) • (density a x : ℂ)) := by
    have harg : Continuous (fun x : ℝ => -2 * Real.pi * x * w) := by fun_prop
    have hexp := Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp harg).mul
      (continuous_const : Continuous (fun _ : ℝ => Complex.I)))
    apply (density_integrable ha).mono
      (hexp.smul (Complex.continuous_ofReal.comp (density_continuous ha))).aestronglyMeasurable
    exact .of_forall fun x => by simp [Complex.norm_exp, Complex.mul_re]
  change Complex.reCLM (∫ x : ℝ, _) = _
  rw [← Complex.reCLM.integral_comp_comm hi]
  congr 1
  funext x
  simp [wave, smul_eq_mul, Complex.mul_re, Complex.exp_re, Complex.mul_im, Real.cos_neg,
    mul_comm, mul_left_comm]

private theorem transform_bound {a : ℝ} (ha : 0 < a) (w : ℝ) :
    ‖transform a w‖ ≤ 1 := by
  rw [transform_eq ha]
  calc
    _ ≤ ∫ x : ℝ, ‖density a x * wave w x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, density a x := by
      have hm : ∀ x, ‖density a x * wave w x‖ ≤ density a x := fun x => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (density_nonneg ha x)]
        exact mul_le_of_le_one_right (density_nonneg ha x) (wave_bound w x)
      refine integral_mono ((density_integrable ha).mono' ?_ (.of_forall fun x => by simpa using hm x))
        (density_integrable ha) hm
      exact ((density_continuous ha).mul (show Continuous (wave w) by unfold wave; fun_prop)).norm.aestronglyMeasurable
    _ = 1 := (mass_variance ha).1

private theorem transform_continuous {a : ℝ} (ha : 0 < a) : Continuous (transform a) := by
  have hi : Integrable (fun x : ℝ => (density a x : ℂ)) :=
    (density_integrable ha).mono
      (Complex.continuous_ofReal.comp (density_continuous ha)).aestronglyMeasurable
      (.of_forall fun x => (Complex.norm_real (density a x)).le)
  unfold transform
  exact Complex.continuous_re.comp
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi)

-- Weight the mixing law by the mass of each component before normalizing it.
private theorem mixture_integrate {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ (ν : ProbabilityMeasure UnitI) (σ : UnitI → ℝ),
      Measurable σ ∧ (∀ s, 0 ≤ σ s) ∧
      Integrable (fun s => σ s ^ 2) (ν : Measure UnitI) ∧
      (∫ s, σ s ^ 2 ∂(ν : Measure UnitI)) = 1 ∧
      ∀ w, transform a w = ∫ s, transform b (σ s * w) ∂(ν : Measure UnitI) := by
  have hb := ha.trans_le hab
  obtain ⟨μ, hμ⟩ := exp_power_mixture (div_pos ha hb) (div_le_one₀ hb |>.2 hab) (rate_pos ha)
  let κ (s : UnitI) (x : ℝ) : ℝ := coeff a * (s : ℝ) ^ (|x| ^ b)
  have hκ (s : UnitI) (x : ℝ) : 0 ≤ κ s x :=
    mul_nonneg (coeff_pos ha).le (Real.rpow_nonneg s.property.1 _)
  have κm : Measurable (fun p : ℝ × UnitI => κ p.2 p.1) := by
    unfold κ
    fun_prop
  have κb (x : ℝ) : Integrable (fun s : UnitI => κ s x) (μ : Measure UnitI) := by
    apply Integrable.of_bound (κm.comp measurable_prodMk_left).aestronglyMeasurable (coeff a)
    exact .of_forall fun s => by
      change ‖κ s x‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (hκ s x)]
      exact mul_le_of_le_one_right (coeff_pos ha).le
        (Real.rpow_le_one s.property.1 s.property.2 (Real.rpow_nonneg (abs_nonneg _) _))
  have κavg : (fun x : ℝ => ∫ s, κ s x ∂(μ : Measure UnitI)) =ᵐ[volume] density a := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
    have hpos := Real.rpow_pos_of_pos (abs_pos.2 hx) b
    have h := congr_fun hμ (⟨|x| ^ b, hpos⟩ : Pos)
    simp only [κ, integral_const_mul, density_eq ha]
    change coeff a * (laplace μ ⟨|x| ^ b, hpos⟩) = _
    rw [h]
    simp only [kernel]
    rw [← Real.rpow_mul (abs_nonneg x), mul_div_cancel₀ _ hb.ne', neg_mul]
  let m (s : UnitI) := ∫ x, κ s x
  let σ (s : UnitI) := (rate b / -Real.log (s : ℝ)) ^ (1 / b)
  have σm : Measurable σ := by unfold σ; fun_prop
  have σn (s : UnitI) : 0 ≤ σ s :=
    Real.rpow_nonneg (div_nonneg (rate_pos hb).le
      (neg_nonneg.mpr (Real.log_nonpos s.property.1 s.property.2))) _
  have hjoint (g : ℝ → ℝ) (hg : Measurable g)
      (hgi : Integrable (fun x => density a x * g x)) :
      Integrable (fun p : ℝ × UnitI => κ p.2 p.1 * g p.1) (volume.prod (μ : Measure UnitI)) := by
    have hf : Measurable (fun p : ℝ × UnitI => κ p.2 p.1 * g p.1) :=
      κm.mul (hg.comp measurable_fst)
    apply (integrable_prod_iff hf.aestronglyMeasurable).2
    refine ⟨.of_forall (fun x => (κb x).mul_const (g x)), hgi.norm.congr ?_⟩
    filter_upwards [κavg] with x hx
    simp only [norm_mul, Real.norm_eq_abs]
    simp_rw [abs_of_nonneg (hκ _ x), integral_mul_const, hx,
      abs_of_nonneg (density_nonneg ha x)]
  have hj0 : Integrable (fun p : ℝ × UnitI => κ p.2 p.1) (volume.prod (μ : Measure UnitI)) := by
    simpa using hjoint (fun _ => 1) measurable_const (by simpa using density_integrable ha)
  have hm : Measurable m := by
    exact (κm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hmn (s : UnitI) : 0 ≤ m s := integral_nonneg (hκ s)
  have hmass : (∫ s, m s ∂(μ : Measure UnitI)) = 1 := by
    rw [← integral_integral_swap (f := fun x s => κ s x) hj0]
    exact (integral_congr_ae κavg).trans (mass_variance ha).1
  let M (s : UnitI) : ℝ≥0 := ⟨m s, hmn s⟩
  have hM : Measurable M := hm.subtype_mk
  let νMeasure := (μ : Measure UnitI).withDensity fun s => (M s : ℝ≥0∞)
  have hprob : IsProbabilityMeasure νMeasure := by
    constructor
    change (μ : Measure UnitI).withDensity (fun s => (M s : ℝ≥0∞)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h := integral_eq_lintegral_of_nonneg_ae
      (.of_forall hmn) hm.aestronglyMeasurable (μ := (μ : Measure UnitI))
    rw [hmass] at h
    have hbdd : (∫⁻ s, ENNReal.ofReal (m s) ∂(μ : Measure UnitI)) ≠ ∞ := by
      intro htop
      rw [htop, ENNReal.toReal_top] at h
      exact one_ne_zero h
    simp_rw [show ∀ s, (M s : ℝ≥0∞) = ENNReal.ofReal (m s) from fun s => by
      change (M s : ℝ≥0∞) = ENNReal.ofReal ((M s : ℝ≥0) : ℝ)
      simp]
    rw [← ENNReal.ofReal_toReal hbdd, ← h]
    simp
  have hne : ∀ᵐ s : UnitI ∂(μ : Measure UnitI), (s : ℝ) ≠ 1 := by
    filter_upwards [hj0.prod_left_ae] with s hs he
    have : Integrable (fun _ : ℝ => coeff a) := by simpa [κ, he] using hs
    have hfinite := (integrable_const_iff_isFiniteMeasure (coeff_pos ha).ne').1 this
    exact hfinite.measure_univ_lt_top.ne Real.volume_univ
  have hchange (g : ℝ → ℝ) :
      ∀ᵐ s ∂(μ : Measure UnitI),
        (∫ x, κ s x * g x) = m s * ∫ x, density b x * g (σ s * x) := by
    filter_upwards [hne] with s hs
    by_cases hz : (s : ℝ) = 0
    · have hzero (g : ℝ → ℝ) : (∫ x, κ s x * g x) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
        simp [κ, hz, Real.zero_rpow (Real.rpow_pos_of_pos (abs_pos.2 hx) b).ne']
      have hh := hzero (fun _ => 1)
      simp only [mul_one] at hh
      rw [hzero, show m s = 0 from hh, zero_mul]
    have hs0 := lt_of_le_of_ne s.property.1 (Ne.symm hz)
    have hs1 := lt_of_le_of_ne s.property.2 hs
    have ht : 0 < -Real.log (s : ℝ) := neg_pos.mpr (Real.log_neg hs0 hs1)
    have hσ : 0 < σ s := Real.rpow_pos_of_pos (div_pos (rate_pos hb) ht) _
    have hσb : σ s ^ b = rate b / -Real.log (s : ℝ) := by
      unfold σ
      rw [← Real.rpow_mul (div_pos (rate_pos hb) ht).le, one_div_mul_cancel hb.ne', Real.rpow_one]
    have hκscale (x : ℝ) : κ s (σ s * x) = (coeff a / coeff b) * density b x := by
      change coeff a * (s : ℝ) ^ (|σ s * x| ^ b) = _
      rw [Real.rpow_def_of_pos hs0, density_eq hb, kernel,
        abs_mul, abs_of_pos hσ, Real.mul_rpow hσ.le (abs_nonneg x), hσb]
      have hlog : Real.log (s : ℝ) ≠ 0 := (Real.log_neg hs0 hs1).ne
      rw [show Real.log (s : ℝ) * (rate b / -Real.log (s : ℝ) * |x| ^ b) =
        -(rate b * |x| ^ b) by field_simp [hlog]]
      field_simp [(coeff_pos hb).ne']
    have hsubst (g : ℝ → ℝ) : (∫ x, κ s x * g x) =
        (σ s * (coeff a / coeff b)) * ∫ x, density b x * g (σ s * x) := by
      have he := Measure.integral_comp_mul_left (fun x => κ s x * g x) (σ s)
      simp only [abs_inv, abs_of_pos hσ, smul_eq_mul, hκscale, mul_assoc, integral_const_mul] at he
      calc
        _ = σ s * ((σ s)⁻¹ * ∫ x, κ s x * g x) := by
          rw [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]
        _ = _ := by rw [← he, ← mul_assoc]
    have hm' := hsubst (fun _ => 1)
    simp only [mul_one, (mass_variance hb).1] at hm'
    rw [hsubst, show m s = σ s * (coeff a / coeff b) from hm']
  have huse (g : ℝ → ℝ) (hg : Measurable g)
      (hgi : Integrable (fun x => density a x * g x)) :
      Integrable (fun s => ∫ x, density b x * g (σ s * x)) νMeasure ∧
      (∫ x, density a x * g x) =
        ∫ s, (∫ x, density b x * g (σ s * x)) ∂νMeasure := by
    have hj := hjoint g hg hgi
    constructor
    · apply (integrable_withDensity_iff_integrable_coe_smul hM).2
      exact hj.integral_prod_right.congr (hchange g)
    · rw [integral_withDensity_eq_integral_smul hM]
      calc
        _ = ∫ x, ∫ s, κ s x * g x ∂(μ : Measure UnitI) := by
          apply integral_congr_ae
          filter_upwards [κavg] with x hx
          rw [integral_mul_const, hx]
        _ = ∫ s, (∫ x : ℝ, κ s x * g x) ∂(μ : Measure UnitI) := integral_integral_swap hj
        _ = _ := integral_congr_ae (hchange g)
  have hg2 : Integrable (fun x : ℝ => density a x * x ^ 2) := by
    simpa [sq_abs, Real.rpow_two, mul_comm] using
      density_moment_integrable ha (q := 2) (by norm_num)
  have h2 := huse (fun x => x ^ 2) (by fun_prop) hg2
  simp_rw [mul_pow, mul_left_comm _ (σ _ ^ 2), integral_const_mul,
    mul_comm (density b _), (mass_variance hb).2, mul_one] at h2
  refine ⟨⟨νMeasure, hprob⟩, σ, σm, σn, h2.1, ?_, ?_⟩
  · change (∫ s, σ s ^ 2 ∂νMeasure) = 1
    rw [← h2.2]
    simpa [mul_comm] using (mass_variance ha).2
  · intro w
    simp_rw [transform_eq ha, transform_eq hb]
    have hw : Integrable (fun x => density a x * wave w x) :=
      (density_integrable ha).mono'
        ((density_continuous ha).mul (show Continuous (wave w) by unfold wave; fun_prop)).aestronglyMeasurable
        (.of_forall fun x => by
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (density_nonneg ha x)]
          exact mul_le_of_le_one_right (density_nonneg ha x) (wave_bound w x))
    have he := (huse (wave w) (by unfold wave; fun_prop) hw).2
    change (∫ x, density a x * wave w x) =
      ∫ s, (∫ x : ℝ, density b x * wave (σ s * w) x) ∂νMeasure
    rw [he]
    apply integral_congr_ae
    refine .of_forall fun s => integral_congr_ae (.of_forall fun x => ?_)
    simp only [wave]
    rw [show 2 * Real.pi * (σ s * x) * w = 2 * Real.pi * x * (σ s * w) by ring]

private theorem gaussian_transform (w : ℝ) :
    transform 2 w = (coeff 2 / Real.sqrt (rate 2 / Real.pi)) *
      Real.exp (-(Real.pi / (rate 2 / Real.pi)) * w ^ 2) := by
  have hrate := rate_pos (a := 2) (by norm_num)
  have hp : 0 < rate 2 / Real.pi := div_pos hrate Real.pi_pos
  have hπ := fourier_gaussian_pi (b := ((rate 2 / Real.pi : ℝ) : ℂ)) (by simpa using hp)
  have hfun : (fun x : ℝ => (density 2 x : ℂ)) =
      (coeff 2 : ℂ) • (fun x : ℝ => Complex.exp (-Real.pi * (↑(rate 2 / Real.pi) : ℂ) * x ^ 2)) := by
    funext x
    rw [density_eq (by norm_num : (0 : ℝ) < 2), kernel, Real.rpow_two, sq_abs]
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow,
      Pi.smul_apply, smul_eq_mul]
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero]
  have hsmul (f : ℝ → ℂ) (c : ℂ) : 𝓕 (c • f) = c • 𝓕 f :=
    VectorFourier.fourierIntegral_const_smul _ _ _ _ _
  rw [transform, hfun, hsmul, hπ]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show (↑(rate 2 / Real.pi) : ℂ) ^ (1 / 2 : ℂ) =
      (Real.sqrt (rate 2 / Real.pi) : ℂ) by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hp.le]
    norm_num]
  norm_cast
  simp [div_eq_mul_inv, mul_assoc]

private theorem square_transform_convex {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (w : ℝ) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun v => transform a (Real.sqrt v * w)) := by
  obtain ⟨ν, σ, hσm, hσn, -, -, hν⟩ := mixture_integrate ha ha2
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy u v hu hv huv
  have hpos : 0 ≤ u * x + v * y :=
    add_nonneg (mul_nonneg hu (show 0 ≤ x from hx)) (mul_nonneg hv (show 0 ≤ y from hy))
  simp only [hν, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul]
  have hi (r d : ℝ) :
      Integrable (fun s => d * transform 2 (σ s * (Real.sqrt r * w))) (ν : Measure UnitI) :=
    (Integrable.of_bound ((transform_continuous (by norm_num)).measurable.comp
      (hσm.mul_const _)).aestronglyMeasurable 1 (.of_forall fun s => transform_bound (by norm_num) _)).const_mul _
  rw [← integral_add (hi x u) (hi y v)]
  refine integral_mono (by simpa using hi (u * x + v * y) 1) ((hi x u).add (hi y v)) ?_
  intro s
  let c := -(Real.pi / (rate 2 / Real.pi)) * σ s ^ 2 * w ^ 2
  have hf (z : ℝ) (hz : 0 ≤ z) : transform 2 (σ s * (Real.sqrt z * w)) =
      (coeff 2 / Real.sqrt (rate 2 / Real.pi)) * Real.exp (c * z) := by
    rw [gaussian_transform, mul_pow, mul_pow, Real.sq_sqrt hz]
    congr 2
    unfold c
    ring
  dsimp only
  rw [hf _ hpos, hf x hx, hf y hy]
  have he := convexOn_exp.2 (mem_univ (c * x)) (mem_univ (c * y)) hu hv huv
  simp only [smul_eq_mul] at he
  rw [show u * (c * x) + v * (c * y) = c * (u * x + v * y) by ring] at he
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ coeff 2 / Real.sqrt (rate 2 / Real.pi) from
    div_nonneg (coeff_pos (by norm_num)).le (Real.sqrt_nonneg _))
  calc
    _ ≤ (coeff 2 / Real.sqrt (rate 2 / Real.pi)) *
        (u * Real.exp (c * x) + v * Real.exp (c * y)) := h
    _ = _ := by ring

end PowerExponentialOrdering

open OMA.S_mo_444467 PowerExponentialOrdering

theorem OMA.solution : type_of% @OMA.S_mo_444467.main := by
  intro a b ha hab hb w
  obtain ⟨ν, σ, hσm, hσn, hσi, hσ, hw⟩ := mixture_integrate ha hab
  have hb0 := ha.trans_le hab
  have hcont : Continuous (fun v => transform b (Real.sqrt v * w)) :=
    (transform_continuous hb0).comp (Real.continuous_sqrt.mul_const w)
  have hi : Integrable ((fun v => transform b (Real.sqrt v * w)) ∘ fun s => σ s ^ 2)
      (ν : Measure UnitI) :=
    Integrable.of_bound (hcont.measurable.comp (hσm.pow_const 2)).aestronglyMeasurable 1
      (.of_forall fun s => transform_bound hb0 _)
  have hj := (square_transform_convex hb0 hb w).map_integral_le hcont.continuousOn
    isClosed_Ici (.of_forall fun s => sq_nonneg (σ s)) hσi hi
  rw [hσ, Real.sqrt_one, one_mul] at hj
  simpa only [Function.comp_apply, Real.sqrt_sq (hσn _), ← hw] using hj

