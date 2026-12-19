import OMAStatements.S_mo_491049
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set intervalIntegral
open scoped ENNReal NNReal ProbabilityTheory

namespace OMA.P_mo_491049

open OMA.S_mo_491049

private noncomputable def orthogonalProbability (a b : ℝ) : ℝ≥0∞ :=
  ((gaussianReal 0 (1 / 6)).prod (gaussianReal 0 (1 / 18)))
    {z : ℝ × ℝ | z.1 + z.2 ≤ a ∧ z.1 - z.2 ≤ b}

private theorem gaussian_density_shift_lt {v : ℝ≥0} (hv : 0 < v)
    {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    gaussianPDFReal 0 v (x + r) < gaussianPDFReal 0 v (x + -r) := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have hsq : (x + -r) ^ 2 < (x + r) ^ 2 := by nlinarith [mul_pos hx hr]
  simp only [gaussianPDFReal, sub_zero]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) (by positivity))

private theorem continuous_gaussian_density (v : ℝ≥0) :
    Continuous (gaussianPDFReal 0 v) := by
  unfold gaussianPDFReal
  fun_prop

private theorem gaussian_integral_shift_right_lt {v : ℝ≥0} (hv : 0 < v)
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    (∫ x in (c - r)..(c + r), gaussianPDFReal 0 v x) <
      ∫ x in (-r)..r, gaussianPDFReal 0 v x := by
  let f := gaussianPDFReal 0 v
  have hf : Continuous f := continuous_gaussian_density v
  -- Compare the two strips swept by translating the endpoints to the right.
  have hstrip : (∫ x in (0 : ℝ)..c, f (x + r)) < ∫ x in (0 : ℝ)..c, f (x + -r) := by
    apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt hc
      (hf.comp (continuous_id.add continuous_const)).continuousOn
      (hf.comp (continuous_id.add continuous_const)).continuousOn
    · exact fun x hx => (gaussian_density_shift_lt hv hr hx.1).le
    · exact ⟨c, ⟨hc.le, le_rfl⟩, gaussian_density_shift_lt hv hr hc⟩
  rw [integral_comp_add_right f r, integral_comp_add_right f (-r)] at hstrip
  simp only [zero_add, ← sub_eq_add_neg, zero_sub] at hstrip
  have int (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable _ _
  have h₁ := integral_add_adjacent_intervals (int (-r) r) (int r (c + r))
  have h₂ := integral_add_adjacent_intervals (int (-r) (c - r)) (int (c - r) (c + r))
  change (∫ x in (c - r)..(c + r), f x) < ∫ x in (-r)..r, f x
  linarith

private theorem gaussian_integral_shift_lt {v : ℝ≥0} (hv : 0 < v)
    {r c : ℝ} (hr : 0 < r) (hc : c ≠ 0) :
    (∫ x in (c - r)..(c + r), gaussianPDFReal 0 v x) <
      ∫ x in (-r)..r, gaussianPDFReal 0 v x := by
  rcases lt_or_gt_of_ne hc with h | h
  · have heven (x : ℝ) : gaussianPDFReal 0 v (-x) = gaussianPDFReal 0 v x := by
      simp [gaussianPDFReal]
    have hreflect := integral_comp_neg (a := c - r) (b := c + r) (gaussianPDFReal 0 v)
    simp only [heven, neg_add, neg_sub, ← sub_eq_add_neg] at hreflect
    rw [hreflect, show r - c = -c + r by ring]
    exact gaussian_integral_shift_right_lt hv hr (neg_pos.mpr h)
  · exact gaussian_integral_shift_right_lt hv hr h

private theorem gaussian_Icc_eq_intervalIntegral {v : ℝ≥0} (hv : 0 < v)
    {a b : ℝ} (hab : a ≤ b) :
    gaussianReal 0 v (Icc a b) =
      ENNReal.ofReal (∫ x in a..b, gaussianPDFReal 0 v x) := by
  rw [gaussianReal_apply_eq_integral _ hv.ne', integral_Icc_eq_integral_Ioc, integral_of_le hab]

private theorem gaussian_Icc_shift_lt {v : ℝ≥0} (hv : 0 < v)
    {r c : ℝ} (hr : 0 < r) (hc : c ≠ 0) :
    gaussianReal 0 v (Icc (c - r) (c + r)) < gaussianReal 0 v (Icc (-r) r) := by
  have h : c - r ≤ c + r := by linarith
  rw [gaussian_Icc_eq_intervalIntegral hv h, gaussian_Icc_eq_intervalIntegral hv (by linarith)]
  apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (integral_nonneg_of_forall h (gaussianPDFReal_nonneg 0 v)) |>.2
  exact gaussian_integral_shift_lt hv hr hc

private theorem bridge_event_measurable (a b : ℝ) :
    MeasurableSet {z : ℝ × ℝ | z.1 + z.2 ≤ a ∧ z.1 - z.2 ≤ b} :=
  (measurableSet_le (f := fun z : ℝ × ℝ => z.1 + z.2) (g := fun _ => a)
    (by fun_prop) measurable_const).inter
    (measurableSet_le (f := fun z : ℝ × ℝ => z.1 - z.2) (g := fun _ => b)
      (by fun_prop) measurable_const)

private theorem bridge_section (a b u : ℝ) :
    Prod.mk u ⁻¹' {z : ℝ × ℝ | z.1 + z.2 ≤ a ∧ z.1 - z.2 ≤ b} =
      Icc (u - b) (a - u) := by
  ext v
  change (u + v ≤ a ∧ u - v ≤ b) ↔ (u - b ≤ v ∧ v ≤ a - u)
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private theorem orthogonalProbability_eq (a b : ℝ) :
    orthogonalProbability a b =
      ∫⁻ u, gaussianReal 0 (1 / 18) (Icc (u - b) (a - u)) ∂gaussianReal 0 (1 / 6) := by
  rw [orthogonalProbability, Measure.prod_apply (bridge_event_measurable a b)]
  simp only [bridge_section]

private theorem bridge_section_lt {a b u : ℝ} (hab : a ≠ b) (hu : u < (a + b) / 2) :
    gaussianReal 0 (1 / 18) (Icc (u - b) (a - u)) <
      gaussianReal 0 (1 / 18) (Icc (u - (a + b) / 2) ((a + b) / 2 - u)) := by
  let c := (a - b) / 2
  let r := (a + b) / 2 - u
  have hc : c ≠ 0 := by
    intro h
    apply hab
    dsimp [c] at h
    linarith
  have hr : 0 < r := sub_pos.mpr hu
  have hlo : u - b = c - r := by dsimp [c, r]; ring
  have hhi : a - u = c + r := by dsimp [c, r]; ring
  have hsym : u - (a + b) / 2 = -r := by dsimp [r]; ring
  rw [hlo, hhi, hsym]
  exact gaussian_Icc_shift_lt (by norm_num) hr hc

private theorem gaussian_Iio_ne_zero (m : ℝ) :
    gaussianReal 0 (1 / 6) (Iio m) ≠ 0 := by
  have h : m - 2 < m - 1 := by linarith
  have hsub : Icc (m - 2) (m - 1) ⊆ Iio m := fun _ hx => by
    rw [mem_Iio]
    linarith [hx.2]
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [gaussian_Icc_eq_intervalIntegral (by norm_num) h.le, ENNReal.ofReal_pos]
  exact intervalIntegral_pos_of_pos
    ((integrable_gaussianPDFReal _ _).intervalIntegrable)
    (fun x => gaussianPDFReal_pos 0 (1 / 6) x (by norm_num)) h

private theorem orthogonalProbability_lt {a b : ℝ} (hab : a ≠ b) :
    orthogonalProbability a b < orthogonalProbability ((a + b) / 2) ((a + b) / 2) := by
  let m := (a + b) / 2
  change orthogonalProbability a b < orthogonalProbability m m
  rw [orthogonalProbability_eq, orthogonalProbability_eq]
  have hmeas : Measurable (fun u => gaussianReal 0 (1 / 18) (Icc (u - m) (m - u))) := by
    simpa only [bridge_section] using
      (measurable_measure_prodMk_left (ν := gaussianReal 0 (1 / 18)) (bridge_event_measurable m m))
  have hfinite :
      (∫⁻ u, gaussianReal 0 (1 / 18) (Icc (u - b) (a - u)) ∂gaussianReal 0 (1 / 6)) ≠ ∞ := by
    rw [← orthogonalProbability_eq]
    exact measure_ne_top _ _
  -- Every nonempty slice with positive radius strictly improves after centering.
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on hmeas.aemeasurable hfinite
    (ae_of_all _ ?_) (gaussian_Iio_ne_zero m) (ae_of_all _ ?_)
  · intro u
    change gaussianReal 0 (1 / 18) (Icc (u - b) (a - u)) ≤
      gaussianReal 0 (1 / 18) (Icc (u - m) (m - u))
    by_cases h : u < m
    · exact (bridge_section_lt hab h).le
    · have hu : a - u ≤ u - b := by dsimp [m] at h; linarith
      rcases hu.lt_or_eq with hu | hu
      · simp [Icc_eq_empty_of_lt hu]
      · have := nullSingletonClass_gaussianReal (μ := 0) (v := 1 / 18) (by norm_num)
        rw [← hu, Icc_self, measure_singleton]
        exact zero_le
  · exact fun _ hu => bridge_section_lt hab hu

section BrownianLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private noncomputable def sampleTime : Fin 3 → ℝ≥0 := ![1 / 3, 2 / 3, 1]

private noncomputable def sampleSum (B : ℝ≥0 → Ω → ℝ) (c : Fin 3 → ℝ) (ω : Ω) : ℝ :=
  ∑ i, c i * B (sampleTime i) ω

private theorem sampleSum_jointly_gaussian (hB : IsPreBrownianReal B P) (c d : Fin 3 → ℝ) :
    HasGaussianLaw (fun ω => (sampleSum B c ω, sampleSum B d ω)) P := by
  classical
  let T := Finset.univ.image sampleTime
  let L (e : Fin 3 → ℝ) : (T → ℝ) →L[ℝ] ℝ :=
    ∑ i, e i • ContinuousLinearMap.proj (⟨sampleTime i, by simp [T]⟩ : T)
  simpa [L, sampleSum, Finset.restrict_def] using
    (hB.isGaussianProcess.hasGaussianLaw T).map_fun ((L c).prod (L d))

private theorem sampleSum_mean (hB : IsPreBrownianReal B P) (c : Fin 3 → ℝ) :
    P[sampleSum B c] = 0 := by
  unfold sampleSum
  rw [MeasureTheory.integral_finsetSum]
  · simp [MeasureTheory.integral_const_mul, hB.integral_eval]
  · exact fun i _ => (hB.integrable_eval (sampleTime i)).const_mul _

private theorem sampleSum_cov (hB : IsPreBrownianReal B P) (c d : Fin 3 → ℝ) :
    cov[sampleSum B c, sampleSum B d; P] =
      ∑ i, ∑ j, c i * (d j * (min (sampleTime i) (sampleTime j) : ℝ)) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  unfold sampleSum
  rw [covariance_fun_sum_fun_sum]
  · simp_rw [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_eval, NNReal.coe_min]
  · exact fun i => (hB.isGaussianProcess.hasGaussianLaw_eval (sampleTime i)).memLp_two.const_mul _
  · exact fun i => (hB.isGaussianProcess.hasGaussianLaw_eval (sampleTime i)).memLp_two.const_mul _

private theorem orthogonal_probability_eq_bridge (hB : IsPreBrownianReal B P) (a b : ℝ) :
    orthogonalProbability a b = bridgeProbability P B a b := by
  -- Coefficients of the half-sum and half-difference in the three Brownian samples.
  let c : Fin 3 → ℝ := ![1 / 2, 1 / 2, -(1 / 2)]
  let d : Fin 3 → ℝ := ![1 / 2, -(1 / 2), 1 / 6]
  let U := sampleSum B c
  let V := sampleSum B d
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hUV := sampleSum_jointly_gaussian hB c d
  have hcov : cov[U, V; P] = 0 := by
    rw [sampleSum_cov hB]
    simp only [c, d, sampleTime, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    norm_num [min_def]
  have hU : P.map U = gaussianReal 0 (1 / 6) := by
    rw [hUV.fst.map_eq_gaussianReal, sampleSum_mean hB,
      ← covariance_self hUV.fst.aemeasurable, sampleSum_cov hB]
    simp only [c, sampleTime, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    norm_num [min_def, Real.toNNReal_div]
  have hV : P.map V = gaussianReal 0 (1 / 18) := by
    rw [hUV.snd.map_eq_gaussianReal, sampleSum_mean hB,
      ← covariance_self hUV.snd.aemeasurable, sampleSum_cov hB]
    simp only [d, sampleTime, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    norm_num [min_def, Real.toNNReal_div]
  have hprod := (hUV.indepFun_of_covariance_eq_zero hcov).map_prod_eq_prod_map_map
    hUV.fst.aemeasurable hUV.snd.aemeasurable
  rw [hU, hV] at hprod
  rw [orthogonalProbability, ← hprod, Measure.map_apply_of_aemeasurable hUV.aemeasurable
    (bridge_event_measurable a b), bridgeProbability]
  congr 1
  have hfirst (ω : Ω) : U ω + V ω = bridge B (1 / 3) ω := by
    norm_num [U, V, c, d, sampleSum, sampleTime, Fin.sum_univ_three, Matrix.cons_val_two, bridge]
    ring
  have hsecond (ω : Ω) : U ω - V ω = bridge B (2 / 3) ω := by
    norm_num [U, V, c, d, sampleSum, sampleTime, Fin.sum_univ_three, Matrix.cons_val_two, bridge]
    ring
  ext ω
  change (U ω + V ω ≤ a ∧ U ω - V ω ≤ b) ↔ _
  rw [hfirst, hsecond]
  rfl

end BrownianLaw

end OMA.P_mo_491049

theorem OMA.solution : type_of% @OMA.S_mo_491049.main := by
  intro Ω inst P B hB a b
  simp only [← OMA.P_mo_491049.orthogonal_probability_eq_bridge hB]
  by_cases h : a = b
  · subst b
    rw [show (a + a) / 2 = a by ring]
    simp
  · have hlt := OMA.P_mo_491049.orthogonalProbability_lt h
    exact ⟨hlt.le, iff_of_false hlt.ne h⟩
