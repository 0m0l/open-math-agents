import OMAStatements.S_mo_498350
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Proof of MathOverflow 498350

Mean–median inequality for convex functions of a standard `n`-dimensional Gaussian:
1. Establish Borell's parabolic maximum principle for `Φ⁻¹ ∘ heatFlow` on compactly perturbed
   continuous functions `c + g`, using the explicit heat-kernel convolution on a compact ball.
2. Apply it to explicit piecewise-linear bump approximations of `{f < m - t}`, `{f < m + t}`,
   and `{f < m}` (using continuity of convex `f : (Fin n → ℝ) → ℝ`), yielding
   `γ_n {f < m - t} + γ_n {f < m + t} ≤ 1` for every `t > 0`.
3. Integrate over `t > 0` via the layer-cake identities `lintegral_eq_lintegral_meas_lt` and
   `lintegral_eq_lintegral_meas_le`.
-/

namespace OMA_mo_498350

open MeasureTheory ProbabilityTheory Filter Topology Set OMA.S_mo_498350
open scoped BigOperators ENNReal NNReal

/-! ## Section 1: Standard normal density `phi`, CDF `Phi`, and inverse `PhiInv` -/

private noncomputable def phi (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)

private lemma phi_pos (x : ℝ) : 0 < phi x := by
  unfold phi
  positivity

private lemma phi_neg (x : ℝ) : phi (-x) = phi x := by
  unfold phi
  simp

private lemma continuous_phi : Continuous phi := by
  unfold phi
  fun_prop

private lemma hasDerivAt_phi (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  unfold phi
  have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
    have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact ((hp.neg).div_const 2).congr_deriv (by ring)
  exact ((h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by ring)

private lemma gaussianPDFReal_zero_one (x : ℝ) : gaussianPDFReal 0 1 x = phi x := by
  rw [gaussianPDFReal_def]
  simp [phi]

private lemma integrable_phi : Integrable phi volume := by
  have h : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h2 := h.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  convert h2 using 1
  ext x
  unfold phi
  congr 2
  ring

private lemma integral_phi_univ : ∫ x : ℝ, phi x = 1 := by
  have h : ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2) = Real.sqrt (Real.pi / (1 / 2)) :=
    integral_gaussian (1 / 2)
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi] at h
  have hmul : ∫ x : ℝ, phi x = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    ext x
    unfold phi
    congr 2
    ring
  rw [hmul, h]
  have hpos : 0 < Real.sqrt (2 * Real.pi) := by positivity
  exact inv_mul_cancel₀ hpos.ne'

private noncomputable def Phi (x : ℝ) : ℝ :=
  1 / 2 + ∫ s in (0 : ℝ)..x, phi s

private lemma Phi_zero : Phi 0 = 1 / 2 := by
  simp [Phi]

private lemma hasDerivAt_Phi (x : ℝ) : HasDerivAt Phi (phi x) x := by
  unfold Phi
  have h := intervalIntegral.integral_hasDerivAt_right
    (continuous_phi.intervalIntegrable 0 x)
    (continuous_phi.stronglyMeasurableAtFilter _ _)
    continuous_phi.continuousAt
  simpa using h.const_add (1 / 2 : ℝ)

private lemma continuous_Phi : Continuous Phi :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Phi x).continuousAt

private lemma strictMono_Phi : StrictMono Phi :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_Phi x).deriv]
    exact phi_pos x

private lemma Phi_neg (x : ℝ) : Phi (-x) = 1 - Phi x := by
  unfold Phi
  have h : ∫ s in (0 : ℝ)..(-x), phi s = -(∫ s in (0 : ℝ)..x, phi s) := by
    have hc := intervalIntegral.integral_comp_neg (f := phi) (a := (0 : ℝ)) (b := x)
    simp only [neg_zero, phi_neg] at hc
    rw [intervalIntegral.integral_symm 0 (-x)] at hc
    linarith
  linarith

private lemma tendsto_Phi_atTop : Tendsto Phi atTop (𝓝 1) := by
  have h_half : ∫ x in Set.Ioi (0 : ℝ), phi x = 1 / 2 := by
    have hsplit : (∫ x in Set.Iic (0 : ℝ), phi x) + (∫ x in Set.Ioi (0 : ℝ), phi x) = ∫ x : ℝ, phi x := by
      have h1 := MeasureTheory.integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic integrable_phi
      simpa [Set.compl_Iic] using h1
    have hsym : ∫ x in Set.Iic (0 : ℝ), phi x = ∫ x in Set.Ioi (0 : ℝ), phi x := by
      have hIio : ∫ x in Set.Iic (0 : ℝ), phi x = ∫ x in Set.Iio (0 : ℝ), phi x :=
        MeasureTheory.integral_Iic_eq_integral_Iio
      rw [hIio]
      rw [← MeasureTheory.integral_indicator measurableSet_Iio,
        ← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_neg_eq_self (μ := volume) (fun x : ℝ => (Set.Ioi (0 : ℝ)).indicator phi x)]
      congr 1
      ext x
      by_cases hx : x < 0
      · have hx' : 0 < -x := by linarith
        rw [Set.indicator_of_mem (Set.mem_Iio.mpr hx), Set.indicator_of_mem (Set.mem_Ioi.mpr hx'), phi_neg]
      · have hx' : ¬(0 < -x) := by linarith
        rw [Set.indicator_of_notMem (by simpa [Set.mem_Iio] using hx),
          Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hx')]
    linarith [integral_phi_univ]
  have ht : Tendsto (fun x : ℝ => ∫ s in (0 : ℝ)..x, phi s) atTop (𝓝 (∫ s in Set.Ioi (0 : ℝ), phi s)) :=
    intervalIntegral_tendsto_integral_Ioi 0 integrable_phi.integrableOn tendsto_id
  rw [h_half] at ht
  have ht2 : Tendsto (fun x : ℝ => (1 / 2 : ℝ) + ∫ s in (0 : ℝ)..x, phi s) atTop (𝓝 ((1 / 2 : ℝ) + 1 / 2)) :=
    ht.const_add (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at ht2
  exact ht2

private lemma tendsto_Phi_atBot : Tendsto Phi atBot (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 1 - Phi (-x)) atBot (𝓝 (1 - 1)) :=
    (tendsto_Phi_atTop.comp tendsto_neg_atBot_atTop).const_sub 1
  simp only [sub_self] at h
  refine h.congr fun x => ?_
  rw [Phi_neg]
  ring

private lemma Phi_pos (x : ℝ) : 0 < Phi x := by
  have hle : ∀ y ≤ x, Phi y ≤ Phi x := fun y hy => strictMono_Phi.monotone hy
  have hlt : Phi (x - 1) < Phi x := strictMono_Phi (by linarith)
  have hge : 0 ≤ Phi (x - 1) := by
    refine le_of_tendsto tendsto_Phi_atBot ?_
    filter_upwards [eventually_le_atBot (x - 1)] with y hy
    exact strictMono_Phi.monotone hy
  linarith

private lemma Phi_lt_one (x : ℝ) : Phi x < 1 := by
  have := Phi_pos (-x)
  rw [Phi_neg] at this
  linarith

private lemma exists_Phi_eq {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) : ∃ x : ℝ, Phi x = y := by
  obtain ⟨a, ha⟩ := (tendsto_Phi_atBot.eventually (gt_mem_nhds hy0)).exists
  obtain ⟨b, hb⟩ := (tendsto_Phi_atTop.eventually (lt_mem_nhds hy1)).exists
  have hab : a ≤ b := by
    by_contra h
    push Not at h
    have := strictMono_Phi h
    linarith
  have hmem : y ∈ Set.Icc (Phi a) (Phi b) := ⟨le_of_lt ha, le_of_lt hb⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab continuous_Phi.continuousOn hmem
  exact ⟨x, hx⟩

private noncomputable def PhiInv (y : ℝ) : ℝ :=
  if h : 0 < y ∧ y < 1 then Classical.choose (exists_Phi_eq h.1 h.2) else 0

private lemma Phi_PhiInv {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) : Phi (PhiInv y) = y := by
  simp only [PhiInv, dif_pos (And.intro hy0 hy1)]
  exact Classical.choose_spec (exists_Phi_eq hy0 hy1)

private lemma PhiInv_Phi (x : ℝ) : PhiInv (Phi x) = x :=
  strictMono_Phi.injective (Phi_PhiInv (Phi_pos x) (Phi_lt_one x))

private lemma PhiInv_half : PhiInv (1 / 2) = 0 := by
  rw [← Phi_zero, PhiInv_Phi]

private lemma PhiInv_one_sub {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    PhiInv (1 - y) = -PhiInv y := by
  apply strictMono_Phi.injective
  rw [Phi_PhiInv (by linarith) (by linarith), Phi_neg, Phi_PhiInv hy0 hy1]

private lemma strictMonoOn_PhiInv : StrictMonoOn PhiInv (Set.Ioo 0 1) := by
  intro a ha b hb hab
  by_contra hle
  push Not at hle
  have := strictMono_Phi.monotone hle
  rw [Phi_PhiInv ha.1 ha.2, Phi_PhiInv hb.1 hb.2] at this
  linarith

private lemma continuousAt_PhiInv {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    ContinuousAt PhiInv y := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set x := PhiInv y
  have h1 : Phi (x - ε) < y := by
    rw [← Phi_PhiInv hy0 hy1]
    exact strictMono_Phi (by linarith)
  have h2 : y < Phi (x + ε) := by
    rw [← Phi_PhiInv hy0 hy1]
    exact strictMono_Phi (by linarith)
  refine ⟨min (y - Phi (x - ε)) (Phi (x + ε) - y), by positivity, fun z hz => ?_⟩
  rw [Real.dist_eq] at hz ⊢
  have hzl : Phi (x - ε) < z := by linarith [(abs_lt.mp hz).1, min_le_left (y - Phi (x - ε)) (Phi (x + ε) - y)]
  have hzu : z < Phi (x + ε) := by linarith [(abs_lt.mp hz).2, min_le_right (y - Phi (x - ε)) (Phi (x + ε) - y)]
  have hz0 : 0 < z := lt_trans (Phi_pos _) hzl
  have hz1 : z < 1 := lt_trans hzu (Phi_lt_one _)
  have hl : x - ε < PhiInv z := by
    rw [← PhiInv_Phi (x - ε)]
    exact strictMonoOn_PhiInv ⟨Phi_pos _, Phi_lt_one _⟩ ⟨hz0, hz1⟩ hzl
  have hu : PhiInv z < x + ε := by
    rw [← PhiInv_Phi (x + ε)]
    exact strictMonoOn_PhiInv ⟨hz0, hz1⟩ ⟨Phi_pos _, Phi_lt_one _⟩ hzu
  rw [abs_lt]
  constructor <;> linarith

private lemma hasDerivAt_PhiInv {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    HasDerivAt PhiInv (phi (PhiInv y))⁻¹ y := by
  have hcont : ContinuousAt PhiInv y := continuousAt_PhiInv hy0 hy1
  have hstrict : HasStrictDerivAt Phi (phi (PhiInv y)) (PhiInv y) := by
    have hderiv : ∀ x : ℝ, HasDerivAt Phi (phi x) x := hasDerivAt_Phi
    exact hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Eventually.of_forall hderiv)
      continuous_phi.continuousAt
  have hinv : ∀ᶠ z in 𝓝 y, Phi (PhiInv z) = z := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hy0, hy1⟩] with z hz
    exact Phi_PhiInv hz.1 hz.2
  exact (hstrict.of_local_left_inverse hcont (phi_pos _).ne' hinv).hasDerivAt

/-! ## Section 2: Density of `standardGaussian n` and the heat kernel -/

private lemma isProbabilityMeasure_standardGaussian (n : ℕ) :
    IsProbabilityMeasure (standardGaussian n) := by
  unfold standardGaussian
  infer_instance

private lemma standardGaussian_eq_withDensity (n : ℕ) :
    standardGaussian n = volume.withDensity (fun z : Fin n → ℝ => ENNReal.ofReal (∏ i, phi (z i))) := by
  have hmeas : Measurable (fun z : Fin n → ℝ => ENNReal.ofReal (∏ i, phi (z i))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact Finset.measurable_prod Finset.univ fun i _ =>
      continuous_phi.measurable.comp (measurable_pi_apply i)
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hprod_nonneg : ∀ z : Fin n → ℝ, 0 ≤ (Set.univ.pi s).indicator (fun z => ∏ i, phi (z i)) z := by
    intro z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      exact Finset.prod_nonneg fun i _ => (phi_pos _).le
    · rw [Set.indicator_of_notMem hz]
  have hind_eq : ∀ z : Fin n → ℝ,
      (Set.univ.pi s).indicator (fun z => ∏ i, phi (z i)) z = ∏ i, (s i).indicator phi (z i) := by
    intro z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hz i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_univ_pi, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi phi)
  have hint_prod : Integrable (fun z : Fin n → ℝ => ∏ i, (s i).indicator phi (z i)) volume := by
    have hvol : (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) := rfl
    rw [hvol]
    exact Integrable.fintype_prod fun i => integrable_phi.indicator (hs i)
  have hlhs : ∫⁻ z in Set.univ.pi s, ENNReal.ofReal (∏ i, phi (z i)) ∂volume =
      ENNReal.ofReal (∫ z : Fin n → ℝ, (Set.univ.pi s).indicator (fun z => ∏ i, phi (z i)) z ∂volume) := by
    rw [← MeasureTheory.lintegral_indicator (MeasurableSet.univ_pi hs)]
    have h1 : ∀ z : Fin n → ℝ, (Set.univ.pi s).indicator (fun z => ENNReal.ofReal (∏ i, phi (z i))) z =
        ENNReal.ofReal ((Set.univ.pi s).indicator (fun z => ∏ i, phi (z i)) z) := by
      intro z
      by_cases hz : z ∈ Set.univ.pi s <;> simp [hz]
    simp_rw [h1]
    have hint_lhs : Integrable ((Set.univ.pi s).indicator (fun z => ∏ i, phi (z i))) volume := by
      have hfun : (Set.univ.pi s).indicator (fun z => ∏ i, phi (z i)) =
          fun z => ∏ i, (s i).indicator phi (z i) := funext hind_eq
      rwa [hfun]
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_lhs
      (Eventually.of_forall hprod_nonneg)]
  rw [hlhs]
  simp_rw [hind_eq]
  have hvol : (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) := rfl
  rw [hvol, MeasureTheory.integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun x => by
    by_cases hx : x ∈ s i
    · rw [Set.indicator_of_mem hx]; exact (phi_pos _).le
    · simp [hx])]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hs i)]
  rw [MeasureTheory.integral_indicator (hs i)]
  rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal integrable_phi.integrableOn
    (Eventually.of_forall fun x => (phi_pos _).le)]
  refine setLIntegral_congr_fun (hs i) fun x _ => ?_
  rw [gaussianPDF, gaussianPDFReal_zero_one]

private lemma integral_standardGaussian {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∫ z, f z ∂standardGaussian n = ∫ z, (∏ i, phi (z i)) * f z ∂volume := by
  rw [standardGaussian_eq_withDensity]
  have hmeas : Measurable (fun z : Fin n → ℝ => ENNReal.ofReal (∏ i, phi (z i))) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod Finset.univ fun i _ =>
      continuous_phi.measurable.comp (measurable_pi_apply i))
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  ext z
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => (phi_pos _).le)]

private noncomputable def heatK1 (s a : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(a ^ 2) / (2 * s))

private noncomputable def heatK {n : ℕ} (s : ℝ) (w : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, heatK1 s (w i)

private lemma heatK1_pos {s : ℝ} (hs : 0 < s) (a : ℝ) : 0 < heatK1 s a := by
  unfold heatK1
  positivity

private lemma heatK1_eq_phi {s : ℝ} (hs : 0 < s) (a : ℝ) :
    heatK1 s a = (Real.sqrt s)⁻¹ * phi (a / Real.sqrt s) := by
  unfold heatK1 phi
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_inv, div_pow, Real.sq_sqrt hs.le]
  have h1 : -(a ^ 2 / s) / 2 = -(a ^ 2) / (2 * s) := by ring
  rw [h1]
  ring

private lemma hasDerivAt_heatK1_space {s : ℝ} (hs : 0 < s) (a : ℝ) :
    HasDerivAt (fun x => heatK1 s x) (-(a / s) * heatK1 s a) a := by
  unfold heatK1
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / (2 * s)) (-(a / s)) a := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * a) a := by simpa using hasDerivAt_pow 2 a
    exact ((hp.neg).div_const (2 * s)).congr_deriv (by field_simp [hs.ne'])
  exact ((h1.exp).const_mul (Real.sqrt (2 * Real.pi * s))⁻¹).congr_deriv (by ring)

private lemma hasDerivAt_heatK1_space2 {s : ℝ} (hs : 0 < s) (a : ℝ) :
    HasDerivAt (fun x => -(x / s) * heatK1 s x)
      ((a ^ 2 / s ^ 2 - 1 / s) * heatK1 s a) a := by
  have h1 : HasDerivAt (fun x : ℝ => -(x / s)) (-(1 / s)) a :=
    (((hasDerivAt_id a).div_const s).neg).congr_deriv (by ring)
  exact (h1.mul (hasDerivAt_heatK1_space hs a)).congr_deriv (by field_simp [hs.ne']; ring)

private lemma hasDerivAt_heatK1_time {s : ℝ} (hs : 0 < s) (a : ℝ) :
    HasDerivAt (fun r => heatK1 r a)
      ((a ^ 2 / (2 * s ^ 2) - 1 / (2 * s)) * heatK1 s a) s := by
  unfold heatK1
  have h2pis : 0 < 2 * Real.pi * s := by positivity
  have hmul : HasDerivAt (fun r : ℝ => 2 * Real.pi * r) (2 * Real.pi) s :=
    ((hasDerivAt_id s).const_mul (2 * Real.pi)).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun r : ℝ => Real.sqrt (2 * Real.pi * r))
      (2 * Real.pi / (2 * Real.sqrt (2 * Real.pi * s))) s :=
    hmul.sqrt h2pis.ne'
  have hinv : HasDerivAt (fun r : ℝ => (Real.sqrt (2 * Real.pi * r))⁻¹)
      (-(2 * Real.pi / (2 * Real.sqrt (2 * Real.pi * s))) / (Real.sqrt (2 * Real.pi * s)) ^ 2) s :=
    hsqrt.inv (Real.sqrt_pos.mpr h2pis).ne'
  have hexp_arg : HasDerivAt (fun r : ℝ => -(a ^ 2) / (2 * r))
      (a ^ 2 / (2 * s ^ 2)) s := by
    have h2r : HasDerivAt (fun r : ℝ => 2 * r) 2 s :=
      ((hasDerivAt_id s).const_mul 2).congr_deriv (by ring)
    exact ((hasDerivAt_const s (-(a ^ 2))).div h2r (by positivity : 2 * s ≠ 0)).congr_deriv
      (by field_simp [hs.ne']; ring)
  refine (hinv.mul hexp_arg.exp).congr_deriv ?_
  rw [Real.sq_sqrt h2pis.le]
  have hsqne : Real.sqrt (2 * Real.pi * s) ≠ 0 := (Real.sqrt_pos.mpr h2pis).ne'
  have hpine : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hs.ne', hsqne, hpine]
  ring

private lemma hasDerivAt_heatK_time {n : ℕ} {s : ℝ} (hs : 0 < s) (w : Fin n → ℝ) :
    HasDerivAt (fun r => heatK r w)
      ((∑ i : Fin n, ((w i) ^ 2 / (2 * s ^ 2) - 1 / (2 * s))) * heatK s w) s := by
  unfold heatK
  have hprod := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin n)))
    (f := fun i r => heatK1 r (w i)) (x := s)
    fun i _ => hasDerivAt_heatK1_time hs (w i)
  have hprod' : HasDerivAt (fun r => ∏ i : Fin n, heatK1 r (w i))
      (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, heatK1 s (w j)) *
        ((w i ^ 2 / (2 * s ^ 2) - 1 / (2 * s)) * heatK1 s (w i))) s := by
    have heq : (∏ i : Fin n, fun r => heatK1 r (w i)) = fun r => ∏ i : Fin n, heatK1 r (w i) := by
      ext r; simp
    rw [heq] at hprod
    exact hprod.congr_deriv (by simp [smul_eq_mul])
  refine hprod'.congr_deriv ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfac : heatK1 s (w i) * ∏ j ∈ Finset.univ.erase i, heatK1 s (w j) =
      ∏ j : Fin n, heatK1 s (w j) :=
    Finset.mul_prod_erase Finset.univ (fun j => heatK1 s (w j)) (Finset.mem_univ i)
  rw [← hfac]
  ring

private lemma hasDerivAt_heatK_coord1 {n : ℕ} {s : ℝ} (hs : 0 < s) (w : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun δ : ℝ => heatK s (w + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
      (-(w i / s) * heatK s w) 0 := by
  have heq : (fun δ : ℝ => heatK s (w + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ))) =
      fun δ : ℝ => heatK1 s (w i + δ) * ∏ j ∈ Finset.univ.erase i, heatK1 s (w j) := by
    ext δ
    unfold heatK
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [Pi.single_eq_of_ne hji]
  rw [heq]
  have h1 : HasDerivAt (fun δ : ℝ => w i + δ) 1 (0 : ℝ) :=
    (hasDerivAt_id (0 : ℝ)).const_add (w i)
  have h2 : HasDerivAt (fun δ : ℝ => heatK1 s (w i + δ)) (-(w i / s) * heatK1 s (w i)) (0 : ℝ) := by
    have hc := (hasDerivAt_heatK1_space hs (w i + 0)).comp (0 : ℝ) h1
    rw [add_zero] at hc
    exact hc.congr_deriv (by ring)
  refine (h2.mul_const (∏ j ∈ Finset.univ.erase i, heatK1 s (w j))).congr_deriv ?_
  unfold heatK
  rw [← Finset.mul_prod_erase Finset.univ (fun j => heatK1 s (w j)) (Finset.mem_univ i)]
  ring

private lemma hasDerivAt_heatK_coord2 {n : ℕ} {s : ℝ} (hs : 0 < s) (w : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun δ : ℝ => -((w i + δ) / s) * heatK s (w + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
      (((w i) ^ 2 / s ^ 2 - 1 / s) * heatK s w) 0 := by
  have heq : (fun δ : ℝ => -((w i + δ) / s) * heatK s (w + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ))) =
      fun δ : ℝ => (-((w i + δ) / s) * heatK1 s (w i + δ)) *
        ∏ j ∈ Finset.univ.erase i, heatK1 s (w j) := by
    ext δ
    unfold heatK
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [mul_assoc]
    congr 2
    · simp
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [Pi.single_eq_of_ne hji]
  rw [heq]
  have h1 : HasDerivAt (fun δ : ℝ => w i + δ) 1 (0 : ℝ) :=
    (hasDerivAt_id (0 : ℝ)).const_add (w i)
  have h2 : HasDerivAt (fun δ : ℝ => -((w i + δ) / s) * heatK1 s (w i + δ))
      (((w i) ^ 2 / s ^ 2 - 1 / s) * heatK1 s (w i)) (0 : ℝ) := by
    have hc := (hasDerivAt_heatK1_space2 hs (w i + 0)).comp (0 : ℝ) h1
    rw [add_zero] at hc
    exact hc.congr_deriv (by ring)
  refine (h2.mul_const (∏ j ∈ Finset.univ.erase i, heatK1 s (w j))).congr_deriv ?_
  unfold heatK
  rw [← Finset.mul_prod_erase Finset.univ (fun j => heatK1 s (w j)) (Finset.mem_univ i)]
  ring

/-! ## Section 3: Heat flow on compactly perturbed continuous functions -/

private noncomputable def heatFlow {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ z, f (x + Real.sqrt (1 - t) • z) ∂standardGaussian n

private lemma heatFlow_one {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    heatFlow f 1 x = f x := by
  have : IsProbabilityMeasure (standardGaussian n) := isProbabilityMeasure_standardGaussian n
  simp [heatFlow]

private lemma heatFlow_zero_zero {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    heatFlow f 0 0 = ∫ z, f z ∂standardGaussian n := by
  have : IsProbabilityMeasure (standardGaussian n) := isProbabilityMeasure_standardGaussian n
  simp [heatFlow]

private lemma heatFlow_bounds {n : ℕ} {f : (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hf_cont : Continuous f) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    (t : ℝ) (x : Fin n → ℝ) :
    a ≤ heatFlow f t x ∧ heatFlow f t x ≤ b := by
  have : IsProbabilityMeasure (standardGaussian n) := isProbabilityMeasure_standardGaussian n
  have hint : Integrable (fun z => f (x + Real.sqrt (1 - t) • z)) (standardGaussian n) := by
    refine Integrable.of_bound (hf_cont.comp (by fun_prop)).aestronglyMeasurable (max |a| |b|) ?_
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_le]
    have ha := hfa (x + Real.sqrt (1 - t) • z)
    have hb := hfb (x + Real.sqrt (1 - t) • z)
    constructor
    · linarith [neg_abs_le a, le_max_left |a| |b|]
    · linarith [le_abs_self b, le_max_right |a| |b|]
  constructor
  · have h := integral_mono (integrable_const a) hint (fun z => hfa _)
    simpa [heatFlow] using h
  · have h := integral_mono hint (integrable_const b) (fun z => hfb _)
    simpa [heatFlow] using h

private lemma continuous_heatFlow {n : ℕ} {f : (Fin n → ℝ) → ℝ} {B : ℝ}
    (hf_cont : Continuous f) (hf_bound : ∀ x, ‖f x‖ ≤ B) :
    Continuous (fun p : ℝ × (Fin n → ℝ) => heatFlow f p.1 p.2) := by
  have : IsProbabilityMeasure (standardGaussian n) := isProbabilityMeasure_standardGaussian n
  unfold heatFlow
  refine MeasureTheory.continuous_of_dominated (bound := fun _ => B)
    (fun p => (hf_cont.comp (by fun_prop)).aestronglyMeasurable)
    (fun p => Eventually.of_forall fun z => hf_bound _)
    (integrable_const B)
    (Eventually.of_forall fun z => hf_cont.comp (by fun_prop))

private lemma heatFlow_eq_conv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {c : ℝ} {R₀ : ℝ}
    (hf_cont : Continuous f) (hsupp : ∀ y, R₀ < ‖y‖ → f y = c)
    {t : ℝ} (ht : t < 1) (x : Fin n → ℝ) :
    heatFlow f t x =
      c + ∫ y in Metric.closedBall (0 : Fin n → ℝ) R₀,
        (f y - c) * heatK (1 - t) (x - y) ∂volume := by
  have : IsProbabilityMeasure (standardGaussian n) := isProbabilityMeasure_standardGaussian n
  set s := 1 - t
  have hs : 0 < s := by linarith
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  let g : (Fin n → ℝ) → ℝ := fun y => f y - c
  have hg_cont : Continuous g := hf_cont.sub continuous_const
  have hg_supp : ∀ y, R₀ < ‖y‖ → g y = 0 := fun y hy => sub_eq_zero.mpr (hsupp y hy)
  have hg_bound : ∃ M, ∀ y, ‖g y‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R₀).exists_bound_of_continuousOn hg_cont.continuousOn
    refine ⟨max M 0, fun y => ?_⟩
    by_cases hy : ‖y‖ ≤ R₀
    · exact le_trans (hM y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)) (le_max_left _ _)
    · rw [hg_supp y (lt_of_not_ge hy), norm_zero]; exact le_max_right _ _
  obtain ⟨Mg, hMg⟩ := hg_bound
  have hint_g : Integrable (fun z => g (x + Real.sqrt s • z)) (standardGaussian n) :=
    Integrable.of_bound (hg_cont.comp (by fun_prop)).aestronglyMeasurable Mg
      (Eventually.of_forall fun z => hMg _)
  have hsplit : heatFlow f t x = c + ∫ z, g (x + Real.sqrt s • z) ∂standardGaussian n := by
    unfold heatFlow
    have heq : (fun z => f (x + Real.sqrt s • z)) = fun z => c + g (x + Real.sqrt s • z) := by
      ext z; simp [g]
    rw [heq, integral_add (integrable_const c) hint_g]
    simp
  rw [hsplit]
  congr 1
  rw [integral_standardGaussian]
  have hsub : ∫ z : Fin n → ℝ, (∏ i, phi (z i)) * g (x + Real.sqrt s • z) ∂volume =
      ∫ y : Fin n → ℝ, g y * heatK s (x - y) ∂volume := by
    have hsmul := MeasureTheory.Measure.integral_comp_smul (μ := (volume : Measure (Fin n → ℝ)))
      (fun w : Fin n → ℝ => (∏ i, phi (w i / Real.sqrt s)) * g (x + w)) (Real.sqrt s)
    have hfinrank : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    rw [hfinrank] at hsmul
    have hsimp1 : ∀ z : Fin n → ℝ,
        (∏ i, phi ((Real.sqrt s • z) i / Real.sqrt s)) * g (x + Real.sqrt s • z) =
        (∏ i, phi (z i)) * g (x + Real.sqrt s • z) := by
      intro z
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Pi.smul_apply, mul_div_cancel_left₀ _ hsq.ne']
    simp_rw [hsimp1] at hsmul
    rw [hsmul]
    have habs : |(Real.sqrt s ^ n)⁻¹| = (Real.sqrt s ^ n)⁻¹ :=
      abs_of_pos (by positivity)
    rw [habs, smul_eq_mul, ← MeasureTheory.integral_const_mul]
    rw [← MeasureTheory.integral_add_left_eq_self (μ := volume) _ (-x)]
    congr 1
    ext y
    have hxy : -x + y = y - x := by abel
    have hxx : x + (-x + y) = y := by abel
    rw [hxx]
    have hK : (Real.sqrt s ^ n)⁻¹ * ∏ i, phi ((-x + y) i / Real.sqrt s) = heatK s (x - y) := by
      unfold heatK
      have hpow : (Real.sqrt s ^ n)⁻¹ = ∏ _i : Fin n, (Real.sqrt s)⁻¹ := by
        simp
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [heatK1_eq_phi hs]
      congr 1
      have hcoord : (-x + y) i = -(x - y) i := by simp; ring
      rw [hcoord, neg_div, phi_neg]
    rw [← hK]
    ring
  rw [hsub]
  symm
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  have hgt : R₀ < ‖y‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hy
  show (f y - c) * heatK s (x - y) = 0
  rw [sub_eq_zero.mpr (hsupp y hgt), zero_mul]

private lemma heatFlow_tendsto_infinity {n : ℕ} {f : (Fin n → ℝ) → ℝ} {c : ℝ} {R₀ : ℝ}
    (hf_cont : Continuous f) (hsupp : ∀ y, R₀ < ‖y‖ → f y = c) :
    ∀ ε > 0, ∃ L : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : Fin n → ℝ, L < ‖x‖ → |heatFlow f t x - c| ≤ ε := by
  have : IsProbabilityMeasure (standardGaussian n) := isProbabilityMeasure_standardGaussian n
  intro ε hε
  let g : (Fin n → ℝ) → ℝ := fun y => f y - c
  have hg_cont : Continuous g := hf_cont.sub continuous_const
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R₀).exists_bound_of_continuousOn hg_cont.continuousOn
  set M := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMg : ∀ y, |g y| ≤ M := by
    intro y
    by_cases hy : ‖y‖ ≤ R₀
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM₀ y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy))
        (le_max_left _ _)
    · rw [show g y = 0 from sub_eq_zero.mpr (hsupp y (lt_of_not_ge hy)), abs_zero]
      exact hM_pos.le
  have hmono : Monotone (fun k : ℕ => Metric.closedBall (0 : Fin n → ℝ) (k : ℝ)) :=
    fun a b hab => Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hab)
  have hunion : (⋃ k : ℕ, Metric.closedBall (0 : Fin n → ℝ) (k : ℝ)) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, Set.mem_univ, iff_true]
    exact exists_nat_ge ‖z‖
  have htend := MeasureTheory.tendsto_measure_iUnion_atTop (μ := standardGaussian n) hmono
  rw [hunion, measure_univ] at htend
  have hreal : Tendsto (fun k : ℕ => (standardGaussian n (Metric.closedBall (0 : Fin n → ℝ) k)).toReal)
      atTop (𝓝 1) := by
    have h1 := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp htend
    rw [ENNReal.toReal_one] at h1
    exact h1
  obtain ⟨K, hK⟩ := (hreal.eventually (lt_mem_nhds (show 1 - ε / M < 1 by
    have : 0 < ε / M := div_pos hε hM_pos
    linarith))).exists
  refine ⟨max R₀ 0 + (K : ℝ), fun t ht x hx => ?_⟩
  have hsq_le : Real.sqrt (1 - t) ≤ 1 := by
    have h1 : 1 - t ≤ 1 := by linarith [ht.1]
    calc Real.sqrt (1 - t) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
      _ = 1 := Real.sqrt_one
  have hint_g : Integrable (fun z => g (x + Real.sqrt (1 - t) • z)) (standardGaussian n) :=
    Integrable.of_bound (hg_cont.comp (by fun_prop)).aestronglyMeasurable M
      (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hMg _)
  have hdiff : heatFlow f t x - c = ∫ z, g (x + Real.sqrt (1 - t) • z) ∂standardGaussian n := by
    unfold heatFlow
    have heq : (fun z => f (x + Real.sqrt (1 - t) • z)) = fun z => c + g (x + Real.sqrt (1 - t) • z) := by
      ext z; simp [g]
    rw [heq, integral_add (integrable_const c) hint_g]
    simp
  rw [hdiff]
  let S : Set (Fin n → ℝ) := (Metric.closedBall (0 : Fin n → ℝ) (K : ℝ))ᶜ
  have hS_meas : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.compl
  have hbound : ∀ z : Fin n → ℝ, |g (x + Real.sqrt (1 - t) • z)| ≤ S.indicator (fun _ => M) z := by
    intro z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]; exact hMg _
    · rw [Set.indicator_of_notMem hz]
      have hzK : ‖z‖ ≤ K := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hz
      have hnorm : R₀ < ‖x + Real.sqrt (1 - t) • z‖ := by
        have htri : ‖x‖ ≤ ‖x + Real.sqrt (1 - t) • z‖ + ‖Real.sqrt (1 - t) • z‖ := by
          have := norm_add_le (x + Real.sqrt (1 - t) • z) (-(Real.sqrt (1 - t) • z))
          simpa using this
        have hsm : ‖Real.sqrt (1 - t) • z‖ ≤ K := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          calc Real.sqrt (1 - t) * ‖z‖ ≤ 1 * K :=
                mul_le_mul hsq_le hzK (norm_nonneg z) zero_le_one
            _ = K := one_mul _
        linarith [le_max_left R₀ 0]
      rw [show g (x + Real.sqrt (1 - t) • z) = 0 from sub_eq_zero.mpr (hsupp _ hnorm), abs_zero]
  have hle1 : |∫ z, g (x + Real.sqrt (1 - t) • z) ∂standardGaussian n| ≤
      ∫ z, S.indicator (fun _ => M) z ∂standardGaussian n := by
    calc |∫ z, g (x + Real.sqrt (1 - t) • z) ∂standardGaussian n|
        ≤ ∫ z, |g (x + Real.sqrt (1 - t) • z)| ∂standardGaussian n := abs_integral_le_integral_abs
      _ ≤ ∫ z, S.indicator (fun _ => M) z ∂standardGaussian n :=
          integral_mono hint_g.abs ((integrable_const M).indicator hS_meas) hbound
  have hS_int : ∫ z, S.indicator (fun _ => M) z ∂standardGaussian n =
      (standardGaussian n S).toReal * M := by
    rw [MeasureTheory.integral_indicator hS_meas, setIntegral_const, smul_eq_mul]
    simp [Measure.real]
  have hS_meas_val : (standardGaussian n S).toReal =
      1 - (standardGaussian n (Metric.closedBall (0 : Fin n → ℝ) (K : ℝ))).toReal := by
    have hcomp := measure_compl (s := Metric.closedBall (0 : Fin n → ℝ) (K : ℝ))
      Metric.isClosed_closedBall.measurableSet (measure_ne_top (standardGaussian n) _)
    rw [measure_univ] at hcomp
    change (standardGaussian n (Metric.closedBall (0 : Fin n → ℝ) (K : ℝ))ᶜ).toReal = _
    rw [hcomp, ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [hS_int, hS_meas_val] at hle1
  have hmul : (1 - (standardGaussian n (Metric.closedBall (0 : Fin n → ℝ) (K : ℝ))).toReal) * M ≤ ε := by
    have h1 : 1 - (standardGaussian n (Metric.closedBall (0 : Fin n → ℝ) (K : ℝ))).toReal < ε / M := by
      linarith
    have hlt := mul_lt_mul_of_pos_right h1 hM_pos
    rw [div_mul_cancel₀ _ hM_pos.ne'] at hlt
    exact hlt.le
  linarith

private lemma heatFlow_hasDerivAt_time {n : ℕ} {f : (Fin n → ℝ) → ℝ} {c R₀ : ℝ}
    (hf_cont : Continuous f) (hsupp : ∀ y, R₀ < ‖y‖ → f y = c)
    {t₀ : ℝ} (ht₀ : t₀ < 1) (x : Fin n → ℝ) :
    HasDerivAt (fun t => heatFlow f t x)
      (-(∫ y in Metric.closedBall (0 : Fin n → ℝ) R₀,
        (f y - c) * ((∑ i : Fin n, (((x - y) i) ^ 2 / (2 * (1 - t₀) ^ 2) - 1 / (2 * (1 - t₀)))) *
          heatK (1 - t₀) (x - y)) ∂volume)) t₀ := by
  let B := Metric.closedBall (0 : Fin n → ℝ) R₀
  have hB_fin : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall (0 : Fin n → ℝ) R₀).measure_lt_top⟩
  let δ : ℝ := (1 - t₀) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let K_t := Metric.closedBall t₀ δ
  have hKt_nhds : K_t ∈ 𝓝 t₀ := Metric.closedBall_mem_nhds t₀ hδ
  have hKt_lt : ∀ t ∈ K_t, 0 < 1 - t := by
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    dsimp only [δ] at ht
    linarith
  let F : ℝ → (Fin n → ℝ) → ℝ := fun t y => (f y - c) * heatK (1 - t) (x - y)
  let F' : ℝ → (Fin n → ℝ) → ℝ := fun t y =>
    -((f y - c) * ((∑ i : Fin n, (((x - y) i) ^ 2 / (2 * (1 - t) ^ 2) - 1 / (2 * (1 - t)))) *
      heatK (1 - t) (x - y)))
  have hK_cont : ContinuousOn (fun p : ℝ × (Fin n → ℝ) => heatK (1 - p.1) (x - p.2)) (K_t ×ˢ B) := by
    unfold heatK
    refine continuousOn_finsetProd Finset.univ fun i _ => ?_
    unfold heatK1
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.inv₀
        ((continuous_const.mul (continuous_const.sub continuous_fst)).sqrt.continuousOn) ?_
      intro p hp
      exact (Real.sqrt_pos.mpr (by have := hKt_lt p.1 hp.1; positivity)).ne'
    · refine Real.continuous_exp.comp_continuousOn (ContinuousOn.div ?_ ?_ ?_)
      · have hci : Continuous (fun p : ℝ × (Fin n → ℝ) => (x - p.2) i) :=
          (continuous_apply i).comp (continuous_const.sub continuous_snd)
        exact ((hci.pow 2).neg).continuousOn
      · exact (continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn
      · intro p hp; have := hKt_lt p.1 hp.1; positivity
  have hF_cont : ContinuousOn (fun p : ℝ × (Fin n → ℝ) => F p.1 p.2) (K_t ×ˢ B) :=
    ((hf_cont.comp continuous_snd).sub continuous_const).continuousOn.mul hK_cont
  have hF'_cont : ContinuousOn (fun p : ℝ × (Fin n → ℝ) => F' p.1 p.2) (K_t ×ˢ B) := by
    refine ContinuousOn.neg ?_
    refine ((hf_cont.comp continuous_snd).sub continuous_const).continuousOn.mul ?_
    refine ContinuousOn.mul ?_ hK_cont
    refine continuousOn_finsetSum Finset.univ fun i _ => ContinuousOn.sub ?_ ?_
    · have hci : Continuous (fun p : ℝ × (Fin n → ℝ) => (x - p.2) i) :=
        (continuous_apply i).comp (continuous_const.sub continuous_snd)
      refine ContinuousOn.div (hci.pow 2).continuousOn
        ((continuous_const.mul ((continuous_const.sub continuous_fst).pow 2)).continuousOn) ?_
      intro p hp; have := hKt_lt p.1 hp.1; positivity
    · refine ContinuousOn.div continuousOn_const
        ((continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn) ?_
      intro p hp; have := hKt_lt p.1 hp.1; positivity
  obtain ⟨M', hM'⟩ := ((isCompact_closedBall t₀ δ).prod (isCompact_closedBall (0 : Fin n → ℝ) R₀)).exists_bound_of_continuousOn hF'_cont
  obtain ⟨M0, hM0⟩ := ((isCompact_closedBall t₀ δ).prod (isCompact_closedBall (0 : Fin n → ℝ) R₀)).exists_bound_of_continuousOn hF_cont
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict B)
    (F := F) (F' := F') (bound := fun _ => M') hKt_nhds
    (by
      filter_upwards [hKt_nhds] with t ht
      have hct : ContinuousOn (F t) B := hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y hy => ⟨ht, hy⟩)
      exact hct.aestronglyMeasurable Metric.isClosed_closedBall.measurableSet)
    (by
      have hct : ContinuousOn (F t₀) B := hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y hy => ⟨Metric.mem_closedBall_self hδ.le, hy⟩)
      refine Integrable.of_bound (hct.aestronglyMeasurable Metric.isClosed_closedBall.measurableSet) M0 ?_
      filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with y hy
      exact hM0 (t₀, y) ⟨Metric.mem_closedBall_self hδ.le, hy⟩)
    (by
      have hct : ContinuousOn (F' t₀) B := hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y hy => ⟨Metric.mem_closedBall_self hδ.le, hy⟩)
      exact hct.aestronglyMeasurable Metric.isClosed_closedBall.measurableSet)
    (by
      filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with y hy
      intro t ht
      exact hM' (t, y) ⟨ht, hy⟩)
    (integrable_const M')
    (by
      filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with y _
      intro t ht
      have h1t : HasDerivAt (fun r : ℝ => 1 - r) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hK := (hasDerivAt_heatK_time (hKt_lt t ht) (x - y)).comp t h1t
      exact (hK.const_mul (f y - c)).congr_deriv (by dsimp only [F']; ring))).2
  have heq : (fun t => heatFlow f t x) =ᶠ[𝓝 t₀] (fun t => c + ∫ y in B, F t y ∂volume) := by
    filter_upwards [isOpen_Iio.mem_nhds ht₀] with t ht
    exact heatFlow_eq_conv hf_cont hsupp ht x
  have hfin := (hderiv_int.const_add c).congr_of_eventuallyEq heq
  exact hfin.congr_deriv (by dsimp only [F']; rw [integral_neg])

private lemma heatFlow_hasDerivAt_coord {n : ℕ} {f : (Fin n → ℝ) → ℝ} {c R₀ : ℝ}
    (hf_cont : Continuous f) (hsupp : ∀ y, R₀ < ‖y‖ → f y = c)
    {t : ℝ} (ht : t < 1) (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun δ : ℝ => heatFlow f t (x + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
      (∫ y in Metric.closedBall (0 : Fin n → ℝ) R₀,
        (f y - c) * (-((x - y) i / (1 - t)) * heatK (1 - t) (x - y)) ∂volume) 0 := by
  let B := Metric.closedBall (0 : Fin n → ℝ) R₀
  have hB_fin : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall (0 : Fin n → ℝ) R₀).measure_lt_top⟩
  have hs : 0 < 1 - t := by linarith
  let K_δ := Metric.closedBall (0 : ℝ) 1
  have hKδ_nhds : K_δ ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds 0 zero_lt_one
  let F : ℝ → (Fin n → ℝ) → ℝ := fun δ y =>
    (f y - c) * heatK (1 - t) ((x + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - y)
  let F' : ℝ → (Fin n → ℝ) → ℝ := fun δ y =>
    (f y - c) * (-(((x + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - y) i / (1 - t)) *
      heatK (1 - t) ((x + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - y))
  have hF_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => F p.1 p.2) := by
    refine ((hf_cont.comp continuous_snd).sub continuous_const).mul ?_
    unfold heatK
    refine continuous_finsetProd Finset.univ fun j _ => ?_
    unfold heatK1
    refine continuous_const.mul (Real.continuous_exp.comp ?_)
    have hcoord : Continuous (fun p : ℝ × (Fin n → ℝ) => ((x + p.1 • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - p.2) j) := by
      have : Continuous (fun p : ℝ × (Fin n → ℝ) => (x + p.1 • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - p.2) := by fun_prop
      exact (continuous_apply j).comp this
    exact ((hcoord.pow 2).neg).div_const (2 * (1 - t))
  have hF'_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => F' p.1 p.2) := by
    refine ((hf_cont.comp continuous_snd).sub continuous_const).mul ?_
    refine Continuous.mul ?_ ?_
    · have : Continuous (fun p : ℝ × (Fin n → ℝ) => (x + p.1 • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - p.2) := by fun_prop
      exact (((continuous_apply i).comp this).div_const (1 - t)).neg
    · unfold heatK
      refine continuous_finsetProd Finset.univ fun j _ => ?_
      unfold heatK1
      refine continuous_const.mul (Real.continuous_exp.comp ?_)
      have : Continuous (fun p : ℝ × (Fin n → ℝ) => (x + p.1 • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - p.2) := by fun_prop
      exact ((((continuous_apply j).comp this).pow 2).neg).div_const (2 * (1 - t))
  obtain ⟨M', hM'⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod (isCompact_closedBall (0 : Fin n → ℝ) R₀)).exists_bound_of_continuousOn hF'_cont.continuousOn
  obtain ⟨M0, hM0⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod (isCompact_closedBall (0 : Fin n → ℝ) R₀)).exists_bound_of_continuousOn hF_cont.continuousOn
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict B)
    (F := F) (F' := F') (bound := fun _ => M') hKδ_nhds
    (Eventually.of_forall fun δ => (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (by
      refine Integrable.of_bound
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable M0 ?_
      filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with y hy
      exact hM0 (0, y) ⟨Metric.mem_closedBall_self zero_le_one, hy⟩)
    ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with y hy
      intro δ hδ
      exact hM' (δ, y) ⟨hδ, hy⟩)
    (integrable_const M')
    (by
      filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with y _
      intro δ _
      have hshift : (fun r : ℝ => F r y) =
          (fun r : ℝ => (f y - c) * heatK (1 - t) (((x + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - y) + (r - δ) • (Pi.single i (1 : ℝ) : Fin n → ℝ))) := by
        ext r
        simp only [F]
        congr 2
        ext j
        simp [sub_smul]
        ring
      rw [hshift]
      have hsub : HasDerivAt (fun r : ℝ => r - δ) 1 δ :=
        ((hasDerivAt_id δ).sub_const δ).congr_deriv (by ring)
      have hK0 : HasDerivAt (fun δ_1 : ℝ => heatK (1 - t)
          (((x + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - y) + δ_1 • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
          (-(((x + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - y) i / (1 - t)) *
            heatK (1 - t) ((x + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - y)) (δ - δ) := by
        rw [sub_self]
        exact hasDerivAt_heatK_coord1 hs ((x + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - y) i
      have hK := HasDerivAt.comp (h := fun r : ℝ => r - δ) δ hK0 hsub
      exact (hK.const_mul (f y - c)).congr_deriv (by dsimp only [F']; ring))).2
  have heq : (fun δ : ℝ => heatFlow f t (x + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ))) =
      (fun δ : ℝ => c + ∫ y in B, F δ y ∂volume) := by
    ext δ
    exact heatFlow_eq_conv hf_cont hsupp ht (x + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ))
  rw [heq]
  simpa [F'] using hderiv.const_add c

private lemma heatFlow_hasDerivAt_coord2 {n : ℕ} {f : (Fin n → ℝ) → ℝ} {c R₀ : ℝ}
    (hf_cont : Continuous f) (_hsupp : ∀ y, R₀ < ‖y‖ → f y = c)
    {t : ℝ} (ht : t < 1) (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt
      (fun δ : ℝ => ∫ y in Metric.closedBall (0 : Fin n → ℝ) R₀,
        (f y - c) * (-(((x + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - y) i / (1 - t)) *
          heatK (1 - t) ((x + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - y)) ∂volume)
      (∫ y in Metric.closedBall (0 : Fin n → ℝ) R₀,
        (f y - c) * ((((x - y) i) ^ 2 / (1 - t) ^ 2 - 1 / (1 - t)) * heatK (1 - t) (x - y)) ∂volume)
      0 := by
  let B := Metric.closedBall (0 : Fin n → ℝ) R₀
  have hB_fin : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall (0 : Fin n → ℝ) R₀).measure_lt_top⟩
  have hs : 0 < 1 - t := by linarith
  let K_δ := Metric.closedBall (0 : ℝ) 1
  have hKδ_nhds : K_δ ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds 0 zero_lt_one
  let F : ℝ → (Fin n → ℝ) → ℝ := fun δ y =>
    (f y - c) * (-(((x + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - y) i / (1 - t)) *
      heatK (1 - t) ((x + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - y))
  let F' : ℝ → (Fin n → ℝ) → ℝ := fun δ y =>
    (f y - c) * (((((x + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - y) i) ^ 2 / (1 - t) ^ 2 - 1 / (1 - t)) *
      heatK (1 - t) ((x + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - y))
  have hK_cont : Continuous (fun p : ℝ × (Fin n → ℝ) =>
      heatK (1 - t) ((x + p.1 • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - p.2)) := by
    unfold heatK
    refine continuous_finsetProd Finset.univ fun j _ => ?_
    unfold heatK1
    refine continuous_const.mul (Real.continuous_exp.comp ?_)
    have : Continuous (fun p : ℝ × (Fin n → ℝ) => (x + p.1 • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - p.2) := by fun_prop
    exact ((((continuous_apply j).comp this).pow 2).neg).div_const (2 * (1 - t))
  have hF_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => F p.1 p.2) := by
    refine ((hf_cont.comp continuous_snd).sub continuous_const).mul ?_
    refine Continuous.mul ?_ hK_cont
    have : Continuous (fun p : ℝ × (Fin n → ℝ) => (x + p.1 • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - p.2) := by fun_prop
    exact (((continuous_apply i).comp this).div_const (1 - t)).neg
  have hF'_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => F' p.1 p.2) := by
    refine ((hf_cont.comp continuous_snd).sub continuous_const).mul ?_
    refine Continuous.mul ?_ hK_cont
    have : Continuous (fun p : ℝ × (Fin n → ℝ) => (x + p.1 • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - p.2) := by fun_prop
    exact ((((continuous_apply i).comp this).pow 2).div_const ((1 - t) ^ 2)).sub continuous_const
  obtain ⟨M', hM'⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod (isCompact_closedBall (0 : Fin n → ℝ) R₀)).exists_bound_of_continuousOn hF'_cont.continuousOn
  obtain ⟨M0, hM0⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod (isCompact_closedBall (0 : Fin n → ℝ) R₀)).exists_bound_of_continuousOn hF_cont.continuousOn
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict B)
    (F := F) (F' := F') (bound := fun _ => M') hKδ_nhds
    (Eventually.of_forall fun δ => (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (by
      refine Integrable.of_bound
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable M0 ?_
      filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with y hy
      exact hM0 (0, y) ⟨Metric.mem_closedBall_self zero_le_one, hy⟩)
    ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with y hy
      intro δ hδ
      exact hM' (δ, y) ⟨hδ, hy⟩)
    (integrable_const M')
    (by
      filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with y _
      intro δ _
      let w : Fin n → ℝ := (x + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) - y
      have hshift : (fun r : ℝ => F r y) =
          (fun r : ℝ => (f y - c) * (-((w i + (r - δ)) / (1 - t)) * heatK (1 - t) (w + (r - δ) • (Pi.single i (1 : ℝ) : Fin n → ℝ)))) := by
        ext r
        simp only [F, w]
        congr 2
        · congr 1; simp; ring
        · congr 1; ext j; simp [sub_smul]; ring
      rw [hshift]
      have hsub : HasDerivAt (fun r : ℝ => r - δ) 1 δ :=
        ((hasDerivAt_id δ).sub_const δ).congr_deriv (by ring)
      have hK0 : HasDerivAt (fun δ_1 : ℝ => -((w i + δ_1) / (1 - t)) *
          heatK (1 - t) (w + δ_1 • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
          (((w i) ^ 2 / (1 - t) ^ 2 - 1 / (1 - t)) * heatK (1 - t) w) (δ - δ) := by
        rw [sub_self]
        exact hasDerivAt_heatK_coord2 hs w i
      have hK := HasDerivAt.comp (h := fun r : ℝ => r - δ) δ hK0 hsub
      exact (hK.const_mul (f y - c)).congr_deriv (by dsimp only [F', w]; ring))).2
  dsimp only [F, F'] at hderiv
  exact hderiv.congr_deriv (by simp [B, zero_smul, add_zero])

private lemma heatFlow_pde {n : ℕ} {f : (Fin n → ℝ) → ℝ} {c R₀ : ℝ}
    (hf_cont : Continuous f) (_hsupp : ∀ y, R₀ < ‖y‖ → f y = c)
    {t : ℝ} (ht : t < 1) (x : Fin n → ℝ) :
    let B := Metric.closedBall (0 : Fin n → ℝ) R₀
    let ut := -(∫ y in B, (f y - c) *
      ((∑ i : Fin n, (((x - y) i) ^ 2 / (2 * (1 - t) ^ 2) - 1 / (2 * (1 - t)))) *
        heatK (1 - t) (x - y)) ∂volume)
    let uxx (i : Fin n) := ∫ y in B, (f y - c) *
      ((((x - y) i) ^ 2 / (1 - t) ^ 2 - 1 / (1 - t)) * heatK (1 - t) (x - y)) ∂volume
    ut + (1 / 2 : ℝ) * ∑ i : Fin n, uxx i = 0 := by
  intro B ut uxx
  have hB_fin : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall (0 : Fin n → ℝ) R₀).measure_lt_top⟩
  have hint : ∀ i : Fin n, Integrable (fun y => (f y - c) *
      ((((x - y) i) ^ 2 / (1 - t) ^ 2 - 1 / (1 - t)) * heatK (1 - t) (x - y))) (volume.restrict B) := by
    intro i
    have hc : Continuous (fun y : Fin n → ℝ => (f y - c) *
        ((((x - y) i) ^ 2 / (1 - t) ^ 2 - 1 / (1 - t)) * heatK (1 - t) (x - y))) := by
      refine (hf_cont.sub continuous_const).mul ?_
      refine Continuous.mul ?_ ?_
      · exact (((((continuous_apply i).comp (continuous_const.sub continuous_id)).pow 2)).div_const _).sub continuous_const
      · unfold heatK
        refine continuous_finsetProd Finset.univ fun j _ => ?_
        unfold heatK1
        refine continuous_const.mul (Real.continuous_exp.comp ?_)
        exact (((((continuous_apply j).comp (continuous_const.sub continuous_id)).pow 2)).neg).div_const _
    exact hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Fin n → ℝ) R₀)
  have hsum : ∑ i : Fin n, uxx i =
      ∫ y in B, ∑ i : Fin n, (f y - c) *
        ((((x - y) i) ^ 2 / (1 - t) ^ 2 - 1 / (1 - t)) * heatK (1 - t) (x - y)) ∂volume :=
    (integral_finsetSum Finset.univ fun i _ => hint i).symm
  dsimp only [ut]
  rw [hsum, ← MeasureTheory.integral_const_mul]
  have hpoint : ∀ y : Fin n → ℝ,
      (1 / 2 : ℝ) * ∑ i : Fin n, (f y - c) *
        ((((x - y) i) ^ 2 / (1 - t) ^ 2 - 1 / (1 - t)) * heatK (1 - t) (x - y)) =
      (f y - c) * ((∑ i : Fin n, (((x - y) i) ^ 2 / (2 * (1 - t) ^ 2) - 1 / (2 * (1 - t)))) *
        heatK (1 - t) (x - y)) := by
    intro y
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1t : 1 - t ≠ 0 := by linarith
    field_simp [h1t]
  simp_rw [hpoint]
  exact neg_add_cancel _

/-! ## Section 4: Parabolic PDE for `PhiInv ∘ heatFlow` and 1D extremum lemmas -/

private lemma deriv_nonneg_of_min_Icc {g : ℝ → ℝ} {g' t₀ : ℝ} (ht₀ : t₀ < 1)
    (hderiv : HasDerivAt g g' t₀) (hmin : ∀ t ∈ Set.Icc t₀ 1, g t₀ ≤ g t) : 0 ≤ g' := by
  have htend := hderiv.tendsto_slope_zero_right
  refine ge_of_tendsto htend ?_
  have hIoo : Set.Ioo (0 : ℝ) (1 - t₀) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (by linarith)
  filter_upwards [hIoo] with δ hδ
  have hge : g t₀ ≤ g (t₀ + δ) := hmin (t₀ + δ) ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  exact mul_nonneg (inv_nonneg.mpr hδ.1.le) (sub_nonneg.mpr hge)

private lemma second_deriv_nonneg_of_isLocalMin {g g' : ℝ → ℝ} {g'' : ℝ}
    (hg : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt g (g' s) s)
    (hg' : HasDerivAt g' g'' 0)
    (hmin : IsLocalMin g 0) : 0 ≤ g'' := by
  by_contra hneg
  push Not at hneg
  have hg'0 : g' 0 = 0 := hmin.hasDerivAt_eq_zero hg.self_of_nhds
  have hsl : Tendsto (fun s : ℝ => s⁻¹ * (g' s - g' 0)) (𝓝[>] 0) (𝓝 g'') := by
    simpa [zero_add] using hg'.tendsto_slope_zero_right
  have hev_neg : ∀ᶠ s in 𝓝[>] (0 : ℝ), g' s < 0 := by
    filter_upwards [hsl.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with s hs hpos
    rw [hg'0, sub_zero] at hs
    have hmul : s * (s⁻¹ * g' s) < s * 0 := mul_lt_mul_of_pos_left hs hpos
    rwa [mul_inv_cancel_left₀ hpos.ne', mul_zero] at hmul
  have hev_all : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt g (g' s) s ∧ g 0 ≤ g s :=
    hg.and hmin
  rw [Metric.eventually_nhds_iff] at hev_all
  obtain ⟨r₁, hr₁, hball⟩ := hev_all
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
  obtain ⟨r₂, hr₂, hball2⟩ := hev_neg
  let ε : ℝ := min r₁ r₂ / 2
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε_lt1 : ε < r₁ := by dsimp only [ε]; linarith [min_le_left r₁ r₂]
  have hε_lt2 : ε < r₂ := by dsimp only [ε]; linarith [min_le_right r₁ r₂]
  have hcont : ContinuousOn g (Set.Icc 0 ε) := fun s hs =>
    (hball (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2])).1.continuousAt.continuousWithinAt
  have hdiff : ∀ s ∈ Set.Ioo 0 ε, HasDerivAt g (g' s) s := fun s hs =>
    (hball (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1.le]
      linarith [hs.2])).1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hε hcont hdiff
  have hge0 : 0 ≤ g' c := by
    rw [hslope]
    have hgε : g 0 ≤ g ε :=
      (hball (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hε.le]; exact hε_lt1)).2
    exact div_nonneg (sub_nonneg.mpr hgε) (by linarith)
  have hlt0 : g' c < 0 :=
    hball2 (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hc.1.le]; linarith [hc.2]) hc.1
  linarith

/-! ## Section 5: Borell's parabolic maximum principle (Ehrhard's inequality for smooth bumps) -/

private lemma ehrhard_bump {n : ℕ} (R R₀ : ℝ) (hR : 0 < R)
    (χA χB χC : (Fin n → ℝ) → ℝ)
    (hχA_cont : Continuous χA) (hχB_cont : Continuous χB) (hχC_cont : Continuous χC)
    (hχA_rng : ∀ x, 0 ≤ χA x ∧ χA x ≤ 1)
    (hχB_rng : ∀ x, 0 ≤ χB x ∧ χB x ≤ 1)
    (hχC_rng : ∀ x, 0 ≤ χC x ∧ χC x ≤ 1)
    (hχA_supp : ∀ x, R₀ < ‖x‖ → χA x = 0)
    (hχB_supp : ∀ x, R₀ < ‖x‖ → χB x = 0)
    (hχC_supp : ∀ x, R₀ < ‖x‖ → χC x = 0)
    (hmid : ∀ x y, 0 < χA x → 0 < χB y → χC ((1 / 2 : ℝ) • (x + y)) = 1) :
    let fA := fun x => Phi (-3 * R + 4 * R * χA x)
    let fB := fun y => Phi (-3 * R + 4 * R * χB y)
    let fC := fun z => Phi (-R + 2 * R * χC z)
    PhiInv (∫ z, fC z ∂standardGaussian n) ≥
      (1 / 2 : ℝ) * PhiInv (∫ x, fA x ∂standardGaussian n) +
      (1 / 2 : ℝ) * PhiInv (∫ y, fB y ∂standardGaussian n) := by
  intro fA fB fC
  have : IsProbabilityMeasure (standardGaussian n) := isProbabilityMeasure_standardGaussian n
  have hfA_cont : Continuous fA := continuous_Phi.comp (by fun_prop)
  have hfB_cont : Continuous fB := continuous_Phi.comp (by fun_prop)
  have hfC_cont : Continuous fC := continuous_Phi.comp (by fun_prop)
  have hfA_rng : ∀ x, Phi (-3 * R) ≤ fA x ∧ fA x ≤ Phi R := fun x =>
    ⟨strictMono_Phi.monotone (by nlinarith [(hχA_rng x).1]),
     strictMono_Phi.monotone (by nlinarith [(hχA_rng x).2])⟩
  have hfB_rng : ∀ y, Phi (-3 * R) ≤ fB y ∧ fB y ≤ Phi R := fun y =>
    ⟨strictMono_Phi.monotone (by nlinarith [(hχB_rng y).1]),
     strictMono_Phi.monotone (by nlinarith [(hχB_rng y).2])⟩
  have hfC_rng : ∀ z, Phi (-R) ≤ fC z ∧ fC z ≤ Phi R := fun z =>
    ⟨strictMono_Phi.monotone (by nlinarith [(hχC_rng z).1]),
     strictMono_Phi.monotone (by nlinarith [(hχC_rng z).2])⟩
  have hfA_supp : ∀ x, R₀ < ‖x‖ → fA x = Phi (-3 * R) := fun x hx => by
    simp [fA, hχA_supp x hx]
  have hfB_supp : ∀ y, R₀ < ‖y‖ → fB y = Phi (-3 * R) := fun y hy => by
    simp [fB, hχB_supp y hy]
  have hfC_supp : ∀ z, R₀ < ‖z‖ → fC z = Phi (-R) := fun z hz => by
    simp [fC, hχC_supp z hz]
  let u := heatFlow fA
  let v := heatFlow fB
  let w := heatFlow fC
  have hu_rng : ∀ t x, Phi (-3 * R) ≤ u t x ∧ u t x ≤ Phi R :=
    fun t x => heatFlow_bounds hfA_cont (fun z => (hfA_rng z).1) (fun z => (hfA_rng z).2) t x
  have hv_rng : ∀ t y, Phi (-3 * R) ≤ v t y ∧ v t y ≤ Phi R :=
    fun t y => heatFlow_bounds hfB_cont (fun z => (hfB_rng z).1) (fun z => (hfB_rng z).2) t y
  have hw_rng : ∀ t z, Phi (-R) ≤ w t z ∧ w t z ≤ Phi R :=
    fun t z => heatFlow_bounds hfC_cont (fun z => (hfC_rng z).1) (fun z => (hfC_rng z).2) t z
  have hu_Ioo : ∀ t x, 0 < u t x ∧ u t x < 1 := fun t x =>
    ⟨lt_of_lt_of_le (Phi_pos _) (hu_rng t x).1, lt_of_le_of_lt (hu_rng t x).2 (Phi_lt_one _)⟩
  have hv_Ioo : ∀ t y, 0 < v t y ∧ v t y < 1 := fun t y =>
    ⟨lt_of_lt_of_le (Phi_pos _) (hv_rng t y).1, lt_of_le_of_lt (hv_rng t y).2 (Phi_lt_one _)⟩
  have hw_Ioo : ∀ t z, 0 < w t z ∧ w t z < 1 := fun t z =>
    ⟨lt_of_lt_of_le (Phi_pos _) (hw_rng t z).1, lt_of_le_of_lt (hw_rng t z).2 (Phi_lt_one _)⟩
  let F := fun t x => PhiInv (u t x)
  let G := fun t y => PhiInv (v t y)
  let H := fun t z => PhiInv (w t z)
  let M := fun t x y => H t ((1 / 2 : ℝ) • (x + y)) - (1 / 2 : ℝ) * F t x - (1 / 2 : ℝ) * G t y
  have hF_rng : ∀ t x, -3 * R ≤ F t x ∧ F t x ≤ R := fun t x => by
    constructor
    · rw [← PhiInv_Phi (-3 * R)]
      exact strictMonoOn_PhiInv.monotoneOn ⟨Phi_pos _, Phi_lt_one _⟩ (hu_Ioo t x) (hu_rng t x).1
    · rw [← PhiInv_Phi R]
      exact strictMonoOn_PhiInv.monotoneOn (hu_Ioo t x) ⟨Phi_pos _, Phi_lt_one _⟩ (hu_rng t x).2
  have hG_rng : ∀ t y, -3 * R ≤ G t y ∧ G t y ≤ R := fun t y => by
    constructor
    · rw [← PhiInv_Phi (-3 * R)]
      exact strictMonoOn_PhiInv.monotoneOn ⟨Phi_pos _, Phi_lt_one _⟩ (hv_Ioo t y) (hv_rng t y).1
    · rw [← PhiInv_Phi R]
      exact strictMonoOn_PhiInv.monotoneOn (hv_Ioo t y) ⟨Phi_pos _, Phi_lt_one _⟩ (hv_rng t y).2
  have hH_rng : ∀ t z, -R ≤ H t z ∧ H t z ≤ R := fun t z => by
    constructor
    · rw [← PhiInv_Phi (-R)]
      exact strictMonoOn_PhiInv.monotoneOn ⟨Phi_pos _, Phi_lt_one _⟩ (hw_Ioo t z) (hw_rng t z).1
    · rw [← PhiInv_Phi R]
      exact strictMonoOn_PhiInv.monotoneOn (hw_Ioo t z) ⟨Phi_pos _, Phi_lt_one _⟩ (hw_rng t z).2
  have hM_one : ∀ x y, 0 ≤ M 1 x y := by
    intro x y
    dsimp only [M, F, G, H, u, v, w]
    rw [heatFlow_one, heatFlow_one, heatFlow_one]
    simp only [fA, fB, fC, PhiInv_Phi]
    by_cases hA : 0 < χA x
    · by_cases hB : 0 < χB y
      · rw [hmid x y hA hB]
        nlinarith [(hχA_rng x).2, (hχB_rng y).2]
      · have hB0 : χB y = 0 := le_antisymm (not_lt.mp hB) (hχB_rng y).1
        rw [hB0]
        nlinarith [(hχA_rng x).2, (hχC_rng ((1 / 2 : ℝ) • (x + y))).1]
    · have hA0 : χA x = 0 := le_antisymm (not_lt.mp hA) (hχA_rng x).1
      rw [hA0]
      nlinarith [(hχB_rng y).2, (hχC_rng ((1 / 2 : ℝ) • (x + y))).1]
  -- Goal is equivalent to `0 ≤ M 0 0 0`
  suffices hM0 : 0 ≤ M 0 0 0 by
    dsimp only [M, F, G, H, u, v, w] at hM0
    rw [show (1 / 2 : ℝ) • ((0 : Fin n → ℝ) + 0) = 0 by simp,
      heatFlow_zero_zero, heatFlow_zero_zero, heatFlow_zero_zero] at hM0
    linarith
  by_contra hneg
  push Not at hneg
  let ε₀ : ℝ := -M 0 0 0 / 2
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; linarith
  let Mη : ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p => M p.1 p.2.1 p.2.2 + ε₀ * (1 - p.1)
  have hMη0 : Mη (0, 0, 0) = -ε₀ := by
    dsimp only [Mη, ε₀]
    ring
  -- Uniform control at infinity
  have hPhi_gap : 0 < Phi (-3 * R + ε₀) - Phi (-3 * R) :=
    sub_pos.mpr (strictMono_Phi (by linarith))
  obtain ⟨LA, hLA⟩ := heatFlow_tendsto_infinity hfA_cont hfA_supp _ hPhi_gap
  obtain ⟨LB, hLB⟩ := heatFlow_tendsto_infinity hfB_cont hfB_supp _ hPhi_gap
  set L := max (max LA LB) 0
  have hL_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin n → ℝ,
      L < ‖x‖ ∨ L < ‖y‖ → -(ε₀ / 2) ≤ Mη (t, x, y) := by
    intro t ht x y hfar
    have hterm : 0 ≤ ε₀ * (1 - t) := mul_nonneg hε₀.le (by linarith [ht.2])
    rcases hfar with hx | hy
    · have hux : u t x ≤ Phi (-3 * R + ε₀) := by
        have h1 := hLA t ht x (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hx)
        linarith [(abs_le.mp h1).2]
      have hFx : F t x ≤ -3 * R + ε₀ := by
        rw [← PhiInv_Phi (-3 * R + ε₀)]
        exact strictMonoOn_PhiInv.monotoneOn (hu_Ioo t x) ⟨Phi_pos _, Phi_lt_one _⟩ hux
      dsimp only [Mη, M]
      linarith [(hH_rng t ((1 / 2 : ℝ) • (x + y))).1, (hG_rng t y).2]
    · have hvy : v t y ≤ Phi (-3 * R + ε₀) := by
        have h1 := hLB t ht y (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hy)
        linarith [(abs_le.mp h1).2]
      have hGy : G t y ≤ -3 * R + ε₀ := by
        rw [← PhiInv_Phi (-3 * R + ε₀)]
        exact strictMonoOn_PhiInv.monotoneOn (hv_Ioo t y) ⟨Phi_pos _, Phi_lt_one _⟩ hvy
      dsimp only [Mη, M]
      linarith [(hH_rng t ((1 / 2 : ℝ) • (x + y))).1, (hF_rng t x).2]
  -- Continuity of Mη
  have hu_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => u p.1 p.2) :=
    continuous_heatFlow hfA_cont (B := 1) fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Phi_pos _)]; exact (Phi_lt_one _).le
  have hv_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => v p.1 p.2) :=
    continuous_heatFlow hfB_cont (B := 1) fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (Phi_pos _)]; exact (Phi_lt_one _).le
  have hw_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => w p.1 p.2) :=
    continuous_heatFlow hfC_cont (B := 1) fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (Phi_pos _)]; exact (Phi_lt_one _).le
  have hF_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => F p.1 p.2) :=
    continuous_iff_continuousAt.mpr fun p =>
      (continuousAt_PhiInv (hu_Ioo p.1 p.2).1 (hu_Ioo p.1 p.2).2).comp
        (f := fun q : ℝ × (Fin n → ℝ) => u q.1 q.2) hu_cont.continuousAt
  have hG_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => G p.1 p.2) :=
    continuous_iff_continuousAt.mpr fun p =>
      (continuousAt_PhiInv (hv_Ioo p.1 p.2).1 (hv_Ioo p.1 p.2).2).comp
        (f := fun q : ℝ × (Fin n → ℝ) => v q.1 q.2) hv_cont.continuousAt
  have hH_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => H p.1 p.2) :=
    continuous_iff_continuousAt.mpr fun p =>
      (continuousAt_PhiInv (hw_Ioo p.1 p.2).1 (hw_Ioo p.1 p.2).2).comp
        (f := fun q : ℝ × (Fin n → ℝ) => w q.1 q.2) hw_cont.continuousAt
  have hMη_cont : Continuous Mη := by
    have hpx : Continuous (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => p.2.1) :=
      continuous_fst.comp continuous_snd
    have hpy : Continuous (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => p.2.2) :=
      continuous_snd.comp continuous_snd
    have h1 : Continuous (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => H p.1 ((1 / 2 : ℝ) • (p.2.1 + p.2.2))) :=
      hH_cont.comp (f := fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => (p.1, (1 / 2 : ℝ) • (p.2.1 + p.2.2)))
        (continuous_fst.prodMk ((hpx.add hpy).const_smul (1 / 2 : ℝ)))
    have h2 : Continuous (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2.1) :=
      hF_cont.comp (f := fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => (p.1, p.2.1))
        (continuous_fst.prodMk hpx)
    have h3 : Continuous (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => G p.1 p.2.2) :=
      hG_cont.comp (f := fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => (p.1, p.2.2))
        (continuous_fst.prodMk hpy)
    exact ((h1.sub (continuous_const.mul h2)).sub (continuous_const.mul h3)).add
      (continuous_const.mul (continuous_const.sub continuous_fst))
  -- Global minimum on [0, 1] × ℝⁿ × ℝⁿ
  let K : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) :=
    Set.Icc (0 : ℝ) 1 ×ˢ (Metric.closedBall (0 : Fin n → ℝ) L ×ˢ Metric.closedBall (0 : Fin n → ℝ) L)
  have hK_comp : IsCompact K :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have h0K : ((0 : ℝ), (0 : Fin n → ℝ), (0 : Fin n → ℝ)) ∈ K :=
    ⟨⟨le_refl 0, zero_le_one⟩,
     ⟨by simp [Metric.mem_closedBall, L], by simp [Metric.mem_closedBall, L]⟩⟩
  obtain ⟨⟨t₀, x₀, y₀⟩, hp₀K, hp₀_min⟩ := hK_comp.exists_isMinOn ⟨_, h0K⟩ hMη_cont.continuousOn
  have hMη_min_val : Mη (t₀, x₀, y₀) ≤ -ε₀ := by
    have h1 : Mη (t₀, x₀, y₀) ≤ Mη (0, 0, 0) := hp₀_min h0K
    rw [hMη0] at h1
    exact h1
  have hglob_min : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin n → ℝ, Mη (t₀, x₀, y₀) ≤ Mη (t, x, y) := by
    intro t ht x y
    by_cases hfar : L < ‖x‖ ∨ L < ‖y‖
    · linarith [hL_ge t ht x y hfar]
    · push Not at hfar
      exact hp₀_min ⟨ht, ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hfar.1,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hfar.2⟩⟩
  have ht₀_lt : t₀ < 1 := by
    refine lt_of_le_of_ne hp₀K.1.2 fun h1 => ?_
    have hge : 0 ≤ Mη (1, x₀, y₀) := by
      dsimp only [Mη]; linarith [hM_one x₀ y₀]
    rw [h1] at hMη_min_val
    linarith
  have hM_val_neg : M t₀ x₀ y₀ < 0 := by
    have : 0 ≤ ε₀ * (1 - t₀) := mul_nonneg hε₀.le (by linarith [hp₀K.1.2])
    dsimp only [Mη] at hMη_min_val
    linarith
  -- Compute time & spatial derivatives at (t₀, x₀, y₀) using the heat PDE!
  set z₀ : Fin n → ℝ := (1 / 2 : ℝ) • (x₀ + y₀)
  let B := Metric.closedBall (0 : Fin n → ℝ) R₀
  -- Helper notation for 1st/2nd derivatives of u, v, w
  let ut := -(∫ y in B, (fA y - Phi (-3 * R)) *
    ((∑ i : Fin n, (((x₀ - y) i) ^ 2 / (2 * (1 - t₀) ^ 2) - 1 / (2 * (1 - t₀)))) *
      heatK (1 - t₀) (x₀ - y)) ∂volume)
  let vt := -(∫ y in B, (fB y - Phi (-3 * R)) *
    ((∑ i : Fin n, (((y₀ - y) i) ^ 2 / (2 * (1 - t₀) ^ 2) - 1 / (2 * (1 - t₀)))) *
      heatK (1 - t₀) (y₀ - y)) ∂volume)
  let wt := -(∫ y in B, (fC y - Phi (-R)) *
    ((∑ i : Fin n, (((z₀ - y) i) ^ 2 / (2 * (1 - t₀) ^ 2) - 1 / (2 * (1 - t₀)))) *
      heatK (1 - t₀) (z₀ - y)) ∂volume)
  let ux (i : Fin n) (x : Fin n → ℝ) := ∫ y in B, (fA y - Phi (-3 * R)) *
    (-((x - y) i / (1 - t₀)) * heatK (1 - t₀) (x - y)) ∂volume
  let vy (i : Fin n) (y' : Fin n → ℝ) := ∫ y in B, (fB y - Phi (-3 * R)) *
    (-((y' - y) i / (1 - t₀)) * heatK (1 - t₀) (y' - y)) ∂volume
  let wz (i : Fin n) (z : Fin n → ℝ) := ∫ y in B, (fC y - Phi (-R)) *
    (-((z - y) i / (1 - t₀)) * heatK (1 - t₀) (z - y)) ∂volume
  let uxx (i : Fin n) := ∫ y in B, (fA y - Phi (-3 * R)) *
    ((((x₀ - y) i) ^ 2 / (1 - t₀) ^ 2 - 1 / (1 - t₀)) * heatK (1 - t₀) (x₀ - y)) ∂volume
  let vyy (i : Fin n) := ∫ y in B, (fB y - Phi (-3 * R)) *
    ((((y₀ - y) i) ^ 2 / (1 - t₀) ^ 2 - 1 / (1 - t₀)) * heatK (1 - t₀) (y₀ - y)) ∂volume
  let wzz (i : Fin n) := ∫ y in B, (fC y - Phi (-R)) *
    ((((z₀ - y) i) ^ 2 / (1 - t₀) ^ 2 - 1 / (1 - t₀)) * heatK (1 - t₀) (z₀ - y)) ∂volume
  -- 1. Time derivative ≥ ε₀
  have hFt : HasDerivAt (fun t => F t x₀) ((phi (F t₀ x₀))⁻¹ * ut) t₀ :=
    (hasDerivAt_PhiInv (hu_Ioo t₀ x₀).1 (hu_Ioo t₀ x₀).2).comp (h := fun t => u t x₀) t₀
      (heatFlow_hasDerivAt_time hfA_cont hfA_supp ht₀_lt x₀)
  have hGt : HasDerivAt (fun t => G t y₀) ((phi (G t₀ y₀))⁻¹ * vt) t₀ :=
    (hasDerivAt_PhiInv (hv_Ioo t₀ y₀).1 (hv_Ioo t₀ y₀).2).comp (h := fun t => v t y₀) t₀
      (heatFlow_hasDerivAt_time hfB_cont hfB_supp ht₀_lt y₀)
  have hHt : HasDerivAt (fun t => H t z₀) ((phi (H t₀ z₀))⁻¹ * wt) t₀ :=
    (hasDerivAt_PhiInv (hw_Ioo t₀ z₀).1 (hw_Ioo t₀ z₀).2).comp (h := fun t => w t z₀) t₀
      (heatFlow_hasDerivAt_time hfC_cont hfC_supp ht₀_lt z₀)
  have hMη_t : HasDerivAt (fun t => Mη (t, x₀, y₀))
      ((phi (H t₀ z₀))⁻¹ * wt - (1 / 2 : ℝ) * ((phi (F t₀ x₀))⁻¹ * ut) -
        (1 / 2 : ℝ) * ((phi (G t₀ y₀))⁻¹ * vt) - ε₀) t₀ := by
    have hlin : HasDerivAt (fun t : ℝ => ε₀ * (1 - t)) (-ε₀) t₀ :=
      (((hasDerivAt_const t₀ (1 : ℝ)).sub (hasDerivAt_id t₀)).const_mul ε₀).congr_deriv (by ring)
    exact (((hHt.sub (hFt.const_mul (1 / 2))).sub (hGt.const_mul (1 / 2))).add hlin).congr_deriv (by ring)
  have htime_ge : ε₀ ≤ (phi (H t₀ z₀))⁻¹ * wt - (1 / 2 : ℝ) * ((phi (F t₀ x₀))⁻¹ * ut) -
      (1 / 2 : ℝ) * ((phi (G t₀ y₀))⁻¹ * vt) := by
    have h0 := deriv_nonneg_of_min_Icc ht₀_lt hMη_t
      (fun t ht => hglob_min t ⟨le_trans hp₀K.1.1 ht.1, ht.2⟩ x₀ y₀)
    linarith
  -- 2. For each coordinate i: first derivatives agree and diagonal 2nd derivative ≥ 0
  have hcoord : ∀ i : Fin n,
      (phi (H t₀ z₀))⁻¹ * wzz i + H t₀ z₀ * ((phi (H t₀ z₀))⁻¹ * wz i z₀) ^ 2 -
        (1 / 2 : ℝ) * ((phi (F t₀ x₀))⁻¹ * uxx i + F t₀ x₀ * ((phi (F t₀ x₀))⁻¹ * ux i x₀) ^ 2) -
        (1 / 2 : ℝ) * ((phi (G t₀ y₀))⁻¹ * vyy i + G t₀ y₀ * ((phi (G t₀ y₀))⁻¹ * vy i y₀) ^ 2) ≥ 0 ∧
      (phi (F t₀ x₀))⁻¹ * ux i x₀ = (phi (H t₀ z₀))⁻¹ * wz i z₀ ∧
      (phi (G t₀ y₀))⁻¹ * vy i y₀ = (phi (H t₀ z₀))⁻¹ * wz i z₀ := by
    intro i
    -- 1st derivatives at x₀, y₀, z₀
    have hFx_d : ∀ x : Fin n → ℝ,
        HasDerivAt (fun δ : ℝ => F t₀ (x + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
          ((phi (F t₀ x))⁻¹ * ux i x) (0 : ℝ) := fun x => by
      have h0 : HasDerivAt PhiInv (phi (F t₀ x))⁻¹ (u t₀ (x + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin n → ℝ))) := by
        rw [zero_smul, add_zero]
        exact hasDerivAt_PhiInv (hu_Ioo t₀ x).1 (hu_Ioo t₀ x).2
      exact h0.comp (h := fun δ : ℝ => u t₀ (x + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ))) (0 : ℝ)
        (heatFlow_hasDerivAt_coord hfA_cont hfA_supp ht₀_lt x i)
    have hGy_d : ∀ y' : Fin n → ℝ,
        HasDerivAt (fun δ : ℝ => G t₀ (y' + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
          ((phi (G t₀ y'))⁻¹ * vy i y') (0 : ℝ) := fun y' => by
      have h0 : HasDerivAt PhiInv (phi (G t₀ y'))⁻¹ (v t₀ (y' + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin n → ℝ))) := by
        rw [zero_smul, add_zero]
        exact hasDerivAt_PhiInv (hv_Ioo t₀ y').1 (hv_Ioo t₀ y').2
      exact h0.comp (h := fun δ : ℝ => v t₀ (y' + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ))) (0 : ℝ)
        (heatFlow_hasDerivAt_coord hfB_cont hfB_supp ht₀_lt y' i)
    have hHz_d : ∀ z : Fin n → ℝ,
        HasDerivAt (fun δ : ℝ => H t₀ (z + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
          ((phi (H t₀ z))⁻¹ * wz i z) (0 : ℝ) := fun z => by
      have h0 : HasDerivAt PhiInv (phi (H t₀ z))⁻¹ (w t₀ (z + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin n → ℝ))) := by
        rw [zero_smul, add_zero]
        exact hasDerivAt_PhiInv (hw_Ioo t₀ z).1 (hw_Ioo t₀ z).2
      exact h0.comp (h := fun δ : ℝ => w t₀ (z + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ))) (0 : ℝ)
        (heatFlow_hasDerivAt_coord hfC_cont hfC_supp ht₀_lt z i)
    -- Variation in x only: ∂_i F = ∂_i H
    have hFx_eq_Hz : (phi (F t₀ x₀))⁻¹ * ux i x₀ = (phi (H t₀ z₀))⁻¹ * wz i z₀ := by
      have hmin_x : IsLocalMin (fun δ : ℝ => Mη (t₀, x₀ + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ), y₀)) 0 :=
        Eventually.of_forall fun δ => by simpa using hglob_min t₀ hp₀K.1 (x₀ + δ • Pi.single i 1) y₀
      have hmid_x : ∀ δ : ℝ, (1 / 2 : ℝ) • ((x₀ + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) + y₀) =
          z₀ + ((1 / 2 : ℝ) * δ) • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
        intro δ; ext j; simp [z₀, smul_add, mul_smul]; ring
      have hHx : HasDerivAt (fun δ : ℝ => H t₀ ((1 / 2 : ℝ) • ((x₀ + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) + y₀)))
          (((phi (H t₀ z₀))⁻¹ * wz i z₀) * (1 / 2 : ℝ)) 0 := by
        simp_rw [hmid_x]
        have hlin : HasDerivAt (fun δ : ℝ => (1 / 2 : ℝ) * δ) (1 / 2) (0 : ℝ) :=
          ((hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
        have h0 : HasDerivAt (fun δ : ℝ => H t₀ (z₀ + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
            ((phi (H t₀ z₀))⁻¹ * wz i z₀) ((1 / 2 : ℝ) * 0) := by
          rw [mul_zero]; exact hHz_d z₀
        exact h0.comp (h := fun δ : ℝ => (1 / 2 : ℝ) * δ) (0 : ℝ) hlin
      have hMx : HasDerivAt (fun δ : ℝ => Mη (t₀, x₀ + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ), y₀))
          (((phi (H t₀ z₀))⁻¹ * wz i z₀) * (1 / 2 : ℝ) -
            (1 / 2 : ℝ) * ((phi (F t₀ x₀))⁻¹ * ux i x₀)) (0 : ℝ) :=
        (((hHx.sub ((hFx_d x₀).const_mul (1 / 2))).sub (hasDerivAt_const (0 : ℝ) (1 / 2 * G t₀ y₀))).add
          (hasDerivAt_const (0 : ℝ) (ε₀ * (1 - t₀)))).congr_deriv (by ring)
      have h0 := hmin_x.hasDerivAt_eq_zero hMx
      linarith
    -- Variation in y only: ∂_i G = ∂_i H
    have hGy_eq_Hz : (phi (G t₀ y₀))⁻¹ * vy i y₀ = (phi (H t₀ z₀))⁻¹ * wz i z₀ := by
      have hmin_y : IsLocalMin (fun δ : ℝ => Mη (t₀, x₀, y₀ + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ))) 0 :=
        Eventually.of_forall fun δ => by simpa using hglob_min t₀ hp₀K.1 x₀ (y₀ + δ • Pi.single i 1)
      have hmid_y : ∀ δ : ℝ, (1 / 2 : ℝ) • (x₀ + (y₀ + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ))) =
          z₀ + ((1 / 2 : ℝ) * δ) • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
        intro δ; ext j; simp [z₀, smul_add, mul_smul]; ring
      have hHy : HasDerivAt (fun δ : ℝ => H t₀ ((1 / 2 : ℝ) • (x₀ + (y₀ + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)))))
          (((phi (H t₀ z₀))⁻¹ * wz i z₀) * (1 / 2 : ℝ)) 0 := by
        simp_rw [hmid_y]
        have hlin : HasDerivAt (fun δ : ℝ => (1 / 2 : ℝ) * δ) (1 / 2) (0 : ℝ) :=
          ((hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
        have h0 : HasDerivAt (fun δ : ℝ => H t₀ (z₀ + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
            ((phi (H t₀ z₀))⁻¹ * wz i z₀) ((1 / 2 : ℝ) * 0) := by
          rw [mul_zero]; exact hHz_d z₀
        exact h0.comp (h := fun δ : ℝ => (1 / 2 : ℝ) * δ) (0 : ℝ) hlin
      have hMy : HasDerivAt (fun δ : ℝ => Mη (t₀, x₀, y₀ + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
          (((phi (H t₀ z₀))⁻¹ * wz i z₀) * (1 / 2 : ℝ) -
            (1 / 2 : ℝ) * ((phi (G t₀ y₀))⁻¹ * vy i y₀)) (0 : ℝ) :=
        (((hHy.sub (hasDerivAt_const (0 : ℝ) (1 / 2 * F t₀ x₀))).sub ((hGy_d y₀).const_mul (1 / 2))).add
          (hasDerivAt_const (0 : ℝ) (ε₀ * (1 - t₀)))).congr_deriv (by ring)
      have h0 := hmin_y.hasDerivAt_eq_zero hMy
      linarith
    -- Diagonal variation (x₀ + s e_i, y₀ + s e_i) ⇒ 2nd derivative ≥ 0
    have hdiag_mid : ∀ s : ℝ,
        (1 / 2 : ℝ) • ((x₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ)) + (y₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))) =
        z₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
      intro s; ext j; simp [z₀]; ring
    let gDiag : ℝ → ℝ := fun s => Mη (t₀, x₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ), y₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))
    let gDiag' : ℝ → ℝ := fun s =>
      (phi (H t₀ (z₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))))⁻¹ * wz i (z₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ)) -
      (1 / 2 : ℝ) * ((phi (F t₀ (x₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))))⁻¹ * ux i (x₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))) -
      (1 / 2 : ℝ) * ((phi (G t₀ (y₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))))⁻¹ * vy i (y₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
    have hgDiag_d : ∀ s : ℝ, HasDerivAt gDiag (gDiag' s) s := by
      intro s
      have h1 : HasDerivAt (fun r => F t₀ (x₀ + r • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
          ((phi (F t₀ (x₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))))⁻¹ * ux i (x₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))) s := by
        have hshift : (fun r => F t₀ (x₀ + r • (Pi.single i (1 : ℝ) : Fin n → ℝ))) =
            fun r => F t₀ ((x₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ)) + (r - s) • (Pi.single i (1 : ℝ) : Fin n → ℝ)) := by
          ext r; congr 1; ext j; simp [sub_smul]
        rw [hshift]
        have hsub : HasDerivAt (fun r : ℝ => r - s) 1 s :=
          ((hasDerivAt_id s).sub_const s).congr_deriv (by ring)
        have h0 : HasDerivAt (fun δ : ℝ => F t₀ ((x₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ)) + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
            ((phi (F t₀ (x₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))))⁻¹ * ux i (x₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))) (s - s) := by
          rw [sub_self]; exact hFx_d (x₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))
        exact (HasDerivAt.comp (h := fun r : ℝ => r - s) s h0 hsub).congr_deriv (by ring)
      have h2 : HasDerivAt (fun r => G t₀ (y₀ + r • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
          ((phi (G t₀ (y₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))))⁻¹ * vy i (y₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))) s := by
        have hshift : (fun r => G t₀ (y₀ + r • (Pi.single i (1 : ℝ) : Fin n → ℝ))) =
            fun r => G t₀ ((y₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ)) + (r - s) • (Pi.single i (1 : ℝ) : Fin n → ℝ)) := by
          ext r; congr 1; ext j; simp [sub_smul]
        rw [hshift]
        have hsub : HasDerivAt (fun r : ℝ => r - s) 1 s :=
          ((hasDerivAt_id s).sub_const s).congr_deriv (by ring)
        have h0 : HasDerivAt (fun δ : ℝ => G t₀ ((y₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ)) + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
            ((phi (G t₀ (y₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))))⁻¹ * vy i (y₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))) (s - s) := by
          rw [sub_self]; exact hGy_d (y₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))
        exact (HasDerivAt.comp (h := fun r : ℝ => r - s) s h0 hsub).congr_deriv (by ring)
      have h3 : HasDerivAt (fun r => H t₀ (z₀ + r • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
          ((phi (H t₀ (z₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))))⁻¹ * wz i (z₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))) s := by
        have hshift : (fun r => H t₀ (z₀ + r • (Pi.single i (1 : ℝ) : Fin n → ℝ))) =
            fun r => H t₀ ((z₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ)) + (r - s) • (Pi.single i (1 : ℝ) : Fin n → ℝ)) := by
          ext r; congr 1; ext j; simp [sub_smul]
        rw [hshift]
        have hsub : HasDerivAt (fun r : ℝ => r - s) 1 s :=
          ((hasDerivAt_id s).sub_const s).congr_deriv (by ring)
        have h0 : HasDerivAt (fun δ : ℝ => H t₀ ((z₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ)) + δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
            ((phi (H t₀ (z₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))))⁻¹ * wz i (z₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))) (s - s) := by
          rw [sub_self]; exact hHz_d (z₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))
        exact (HasDerivAt.comp (h := fun r : ℝ => r - s) s h0 hsub).congr_deriv (by ring)
      have heq_g : gDiag = fun r => H t₀ (z₀ + r • (Pi.single i (1 : ℝ) : Fin n → ℝ)) -
          (1 / 2 : ℝ) * F t₀ (x₀ + r • (Pi.single i (1 : ℝ) : Fin n → ℝ)) -
          (1 / 2 : ℝ) * G t₀ (y₀ + r • (Pi.single i (1 : ℝ) : Fin n → ℝ)) + ε₀ * (1 - t₀) := by
        ext r; dsimp only [gDiag, Mη, M]; rw [hdiag_mid r]
      rw [heq_g]
      exact (((h3.sub (h1.const_mul (1 / 2))).sub (h2.const_mul (1 / 2))).add
        (hasDerivAt_const s (ε₀ * (1 - t₀)))).congr_deriv (by dsimp only [gDiag']; ring)
    -- Helper: 2nd derivative of `(phi (PhiInv (q s)))⁻¹ * q'(s)` at `s = 0`
    have h2nd : ∀ {q q' : ℝ → ℝ} {q'' : ℝ} {x_val : ℝ}
        (hq_eq : q 0 = Phi x_val)
        (hq_d : HasDerivAt q (q' 0) 0)
        (hq'_d : HasDerivAt q' q'' 0),
        HasDerivAt (fun s => (phi (PhiInv (q s)))⁻¹ * q' s)
          ((phi x_val)⁻¹ * q'' + x_val * ((phi x_val)⁻¹ * q' 0) ^ 2) 0 := by
      intro q q' q'' x_val hq_eq hq_d hq'_d
      have hq0_Ioo : 0 < q 0 ∧ q 0 < 1 := by rw [hq_eq]; exact ⟨Phi_pos _, Phi_lt_one _⟩
      have hPhiInv_q : HasDerivAt (fun s => PhiInv (q s)) ((phi x_val)⁻¹ * q' 0) 0 := by
        have h := (hasDerivAt_PhiInv hq0_Ioo.1 hq0_Ioo.2).comp (0 : ℝ) hq_d
        rwa [hq_eq, PhiInv_Phi] at h
      have hphi_q : HasDerivAt (fun s => phi (PhiInv (q s)))
          ((-x_val * phi x_val) * ((phi x_val)⁻¹ * q' 0)) 0 := by
        have h := (hasDerivAt_phi (PhiInv (q 0))).comp (0 : ℝ) hPhiInv_q
        rwa [hq_eq, PhiInv_Phi] at h
      have hinv_phi : HasDerivAt (fun s => (phi (PhiInv (q s)))⁻¹)
          (-((-x_val * phi x_val) * ((phi x_val)⁻¹ * q' 0)) / (phi x_val) ^ 2) 0 := by
        have h := hphi_q.inv (by rw [hq_eq, PhiInv_Phi]; exact (phi_pos _).ne')
        rwa [hq_eq, PhiInv_Phi] at h
      have hmul := hinv_phi.mul hq'_d
      rw [hq_eq, PhiInv_Phi] at hmul
      refine hmul.congr_deriv ?_
      have hne : phi x_val ≠ 0 := (phi_pos x_val).ne'
      field_simp [hne]
      ring
    have hF_2nd := h2nd (q := fun s => u t₀ (x₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
      (q' := fun s => ux i (x₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))) (q'' := uxx i) (x_val := F t₀ x₀)
      (by simp [F, Phi_PhiInv (hu_Ioo t₀ x₀).1 (hu_Ioo t₀ x₀).2])
      (by rw [zero_smul, add_zero]; exact heatFlow_hasDerivAt_coord hfA_cont hfA_supp ht₀_lt x₀ i)
      (heatFlow_hasDerivAt_coord2 hfA_cont hfA_supp ht₀_lt x₀ i)
    have hG_2nd := h2nd (q := fun s => v t₀ (y₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
      (q' := fun s => vy i (y₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))) (q'' := vyy i) (x_val := G t₀ y₀)
      (by simp [G, Phi_PhiInv (hv_Ioo t₀ y₀).1 (hv_Ioo t₀ y₀).2])
      (by rw [zero_smul, add_zero]; exact heatFlow_hasDerivAt_coord hfB_cont hfB_supp ht₀_lt y₀ i)
      (heatFlow_hasDerivAt_coord2 hfB_cont hfB_supp ht₀_lt y₀ i)
    have hH_2nd := h2nd (q := fun s => w t₀ (z₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
      (q' := fun s => wz i (z₀ + s • (Pi.single i (1 : ℝ) : Fin n → ℝ))) (q'' := wzz i) (x_val := H t₀ z₀)
      (by simp [H, Phi_PhiInv (hw_Ioo t₀ z₀).1 (hw_Ioo t₀ z₀).2])
      (by rw [zero_smul, add_zero]; exact heatFlow_hasDerivAt_coord hfC_cont hfC_supp ht₀_lt z₀ i)
      (heatFlow_hasDerivAt_coord2 hfC_cont hfC_supp ht₀_lt z₀ i)
    have hgDiag'' : HasDerivAt gDiag'
        (((phi (H t₀ z₀))⁻¹ * wzz i + H t₀ z₀ * ((phi (H t₀ z₀))⁻¹ * wz i z₀) ^ 2) -
          (1 / 2 : ℝ) * ((phi (F t₀ x₀))⁻¹ * uxx i + F t₀ x₀ * ((phi (F t₀ x₀))⁻¹ * ux i x₀) ^ 2) -
          (1 / 2 : ℝ) * ((phi (G t₀ y₀))⁻¹ * vyy i + G t₀ y₀ * ((phi (G t₀ y₀))⁻¹ * vy i y₀) ^ 2)) (0 : ℝ) := by
      have h1 := (hH_2nd.sub (hF_2nd.const_mul (1 / 2))).sub (hG_2nd.const_mul (1 / 2))
      exact h1.congr_deriv (by simp only [zero_smul, add_zero])
    have hmin_diag : IsLocalMin gDiag 0 :=
      Eventually.of_forall fun s => by
        simpa [gDiag] using hglob_min t₀ hp₀K.1 (x₀ + s • Pi.single i 1) (y₀ + s • Pi.single i 1)
    exact ⟨second_deriv_nonneg_of_isLocalMin (Eventually.of_forall hgDiag_d) hgDiag'' hmin_diag,
      hFx_eq_Hz, hGy_eq_Hz⟩
  -- 3. Combine time derivative + (1/2) ∑_i (diagonal 2nd derivative) with the heat PDE!
  have hsum_ge : 0 ≤ ∑ i : Fin n,
      ((phi (H t₀ z₀))⁻¹ * wzz i + H t₀ z₀ * ((phi (H t₀ z₀))⁻¹ * wz i z₀) ^ 2 -
        (1 / 2 : ℝ) * ((phi (F t₀ x₀))⁻¹ * uxx i + F t₀ x₀ * ((phi (F t₀ x₀))⁻¹ * ux i x₀) ^ 2) -
        (1 / 2 : ℝ) * ((phi (G t₀ y₀))⁻¹ * vyy i + G t₀ y₀ * ((phi (G t₀ y₀))⁻¹ * vy i y₀) ^ 2)) :=
    Finset.sum_nonneg fun i _ => (hcoord i).1
  have hsum_eq : ∑ i : Fin n,
      ((phi (H t₀ z₀))⁻¹ * wzz i + H t₀ z₀ * ((phi (H t₀ z₀))⁻¹ * wz i z₀) ^ 2 -
        (1 / 2 : ℝ) * ((phi (F t₀ x₀))⁻¹ * uxx i + F t₀ x₀ * ((phi (F t₀ x₀))⁻¹ * ux i x₀) ^ 2) -
        (1 / 2 : ℝ) * ((phi (G t₀ y₀))⁻¹ * vyy i + G t₀ y₀ * ((phi (G t₀ y₀))⁻¹ * vy i y₀) ^ 2)) =
      (phi (H t₀ z₀))⁻¹ * (∑ i : Fin n, wzz i) -
        (1 / 2 : ℝ) * ((phi (F t₀ x₀))⁻¹ * (∑ i : Fin n, uxx i)) -
        (1 / 2 : ℝ) * ((phi (G t₀ y₀))⁻¹ * (∑ i : Fin n, vyy i)) +
        M t₀ x₀ y₀ * ∑ i : Fin n, ((phi (H t₀ z₀))⁻¹ * wz i z₀) ^ 2 := by
    have hgrad : ∀ i : Fin n,
        (phi (H t₀ z₀))⁻¹ * wzz i + H t₀ z₀ * ((phi (H t₀ z₀))⁻¹ * wz i z₀) ^ 2 -
          (1 / 2 : ℝ) * ((phi (F t₀ x₀))⁻¹ * uxx i + F t₀ x₀ * ((phi (F t₀ x₀))⁻¹ * ux i x₀) ^ 2) -
          (1 / 2 : ℝ) * ((phi (G t₀ y₀))⁻¹ * vyy i + G t₀ y₀ * ((phi (G t₀ y₀))⁻¹ * vy i y₀) ^ 2) =
        (phi (H t₀ z₀))⁻¹ * wzz i - (1 / 2 : ℝ) * ((phi (F t₀ x₀))⁻¹ * uxx i) -
          (1 / 2 : ℝ) * ((phi (G t₀ y₀))⁻¹ * vyy i) +
          M t₀ x₀ y₀ * ((phi (H t₀ z₀))⁻¹ * wz i z₀) ^ 2 := by
      intro i
      rw [(hcoord i).2.1, (hcoord i).2.2]
      dsimp only [M, z₀]
      ring
    simp_rw [hgrad]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum_eq] at hsum_ge
  have hpde_u := heatFlow_pde hfA_cont hfA_supp ht₀_lt x₀
  have hpde_v := heatFlow_pde hfB_cont hfB_supp ht₀_lt y₀
  have hpde_w := heatFlow_pde hfC_cont hfC_supp ht₀_lt z₀
  have hsq_nonneg : 0 ≤ ∑ i : Fin n, ((phi (H t₀ z₀))⁻¹ * wz i z₀) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hM_mul_nonpos : M t₀ x₀ y₀ * ∑ i : Fin n, ((phi (H t₀ z₀))⁻¹ * wz i z₀) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hM_val_neg.le hsq_nonneg
  have hcancel :
      ((phi (H t₀ z₀))⁻¹ * wt - (1 / 2 : ℝ) * ((phi (F t₀ x₀))⁻¹ * ut) -
        (1 / 2 : ℝ) * ((phi (G t₀ y₀))⁻¹ * vt)) +
      (1 / 2 : ℝ) * ((phi (H t₀ z₀))⁻¹ * (∑ i : Fin n, wzz i) -
        (1 / 2 : ℝ) * ((phi (F t₀ x₀))⁻¹ * (∑ i : Fin n, uxx i)) -
        (1 / 2 : ℝ) * ((phi (G t₀ y₀))⁻¹ * (∑ i : Fin n, vyy i))) = 0 := by
    have h1 : wt + (1 / 2 : ℝ) * ∑ i : Fin n, wzz i = 0 := hpde_w
    have h2 : ut + (1 / 2 : ℝ) * ∑ i : Fin n, uxx i = 0 := hpde_u
    have h3 : vt + (1 / 2 : ℝ) * ∑ i : Fin n, vyy i = 0 := hpde_v
    calc _ = (phi (H t₀ z₀))⁻¹ * (wt + (1 / 2 : ℝ) * ∑ i : Fin n, wzz i) -
            (1 / 2 : ℝ) * (phi (F t₀ x₀))⁻¹ * (ut + (1 / 2 : ℝ) * ∑ i : Fin n, uxx i) -
            (1 / 2 : ℝ) * (phi (G t₀ y₀))⁻¹ * (vt + (1 / 2 : ℝ) * ∑ i : Fin n, vyy i) := by ring
      _ = 0 := by rw [h1, h2, h3]; ring
  linarith

/-! ## Section 6: Bump approximation, tail comparison, and layer-cake proof -/

private def ramp (r : ℝ) : ℝ := max 0 (min 1 r)

private lemma continuous_ramp : Continuous ramp := by
  unfold ramp; fun_prop

private lemma ramp_bounds (r : ℝ) : 0 ≤ ramp r ∧ ramp r ≤ 1 := by
  unfold ramp
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma ramp_eq_one {r : ℝ} (hr : 1 ≤ r) : ramp r = 1 := by
  unfold ramp
  rw [min_eq_left hr, max_eq_right zero_le_one]

private lemma ramp_eq_zero {r : ℝ} (hr : r ≤ 0) : ramp r = 0 := by
  unfold ramp
  rw [min_eq_right (le_trans hr zero_le_one), max_eq_left hr]

private lemma tail_sum_le_one {n : ℕ} {f : (Fin n → ℝ) → ℝ} {m t : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hC_le : standardGaussian n {x | f x < m} ≤ 1 / 2)
    (_ht : 0 < t) :
    standardGaussian n {x | f x < m - t} + standardGaussian n {x | f x < m + t} ≤ 1 := by
  have hf_cont : Continuous f := by
    rw [← continuousOn_univ]
    exact hf_conv.continuousOn isOpen_univ
  have : IsProbabilityMeasure (standardGaussian n) := isProbabilityMeasure_standardGaussian n
  -- Monotone exhaustion by bounded closed sublevel sets
  let Aseq (k : ℕ) : Set (Fin n → ℝ) :=
    {x | ‖x‖ ≤ (k : ℝ) ∧ f x ≤ m - t - 2 / ((k : ℝ) + 1)}
  let Bseq (k : ℕ) : Set (Fin n → ℝ) :=
    {x | ‖x‖ ≤ (k : ℝ) ∧ f x ≤ m + t - 2 / ((k : ℝ) + 1)}
  have hA_mono : Monotone Aseq := by
    intro a b hab x hx
    have hcast : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    have hdiv : 2 / ((b : ℝ) + 1) ≤ 2 / ((a : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith)
    exact ⟨le_trans hx.1 hcast, by linarith [hx.2]⟩
  have hB_mono : Monotone Bseq := by
    intro a b hab x hx
    have hcast : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    have hdiv : 2 / ((b : ℝ) + 1) ≤ 2 / ((a : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith)
    exact ⟨le_trans hx.1 hcast, by linarith [hx.2]⟩
  have hA_union : (⋃ k : ℕ, Aseq k) = {x | f x < m - t} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Aseq]
    constructor
    · rintro ⟨k, _, hfx⟩
      have : (0 : ℝ) < 2 / ((k : ℝ) + 1) := by positivity
      linarith
    · intro hfx
      obtain ⟨k₁, hk₁⟩ := exists_nat_ge ‖x‖
      obtain ⟨k₂, hk₂⟩ := exists_nat_gt (2 / (m - t - f x))
      refine ⟨max k₁ k₂, le_trans hk₁ (Nat.cast_le.mpr (le_max_left _ _)), ?_⟩
      have hpos : 0 < m - t - f x := by linarith
      have hden : 2 / (m - t - f x) < ((max k₁ k₂ : ℕ) : ℝ) + 1 := by
        have : (k₂ : ℝ) ≤ ((max k₁ k₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right k₁ k₂)
        linarith
      have hmul : 2 / (((max k₁ k₂ : ℕ) : ℝ) + 1) < m - t - f x := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hpos).mp hden
        linarith
      linarith
  have hB_union : (⋃ k : ℕ, Bseq k) = {x | f x < m + t} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Bseq]
    constructor
    · rintro ⟨k, _, hfx⟩
      have : (0 : ℝ) < 2 / ((k : ℝ) + 1) := by positivity
      linarith
    · intro hfx
      obtain ⟨k₁, hk₁⟩ := exists_nat_ge ‖x‖
      obtain ⟨k₂, hk₂⟩ := exists_nat_gt (2 / (m + t - f x))
      refine ⟨max k₁ k₂, le_trans hk₁ (Nat.cast_le.mpr (le_max_left _ _)), ?_⟩
      have hpos : 0 < m + t - f x := by linarith
      have hden : 2 / (m + t - f x) < ((max k₁ k₂ : ℕ) : ℝ) + 1 := by
        have : (k₂ : ℝ) ≤ ((max k₁ k₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right k₁ k₂)
        linarith
      have hmul : 2 / (((max k₁ k₂ : ℕ) : ℝ) + 1) < m + t - f x := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hpos).mp hden
        linarith
      linarith
  -- Step 1: For every k, γ_n(Aseq k) + γ_n(Bseq k) ≤ 1
  have hstep : ∀ k : ℕ, standardGaussian n (Aseq k) + standardGaussian n (Bseq k) ≤ 1 := by
    intro k
    set L : ℝ := (k : ℝ)
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let ψL : (Fin n → ℝ) → ℝ := fun x => ramp (L + 1 - ‖x‖)
    let ψL1 : (Fin n → ℝ) → ℝ := fun z => ramp (L + 2 - ‖z‖)
    let χA : (Fin n → ℝ) → ℝ := fun x => ψL x * ramp ((m - t - ε - f x) / ε)
    let χB : (Fin n → ℝ) → ℝ := fun y => ψL y * ramp ((m + t - ε - f y) / ε)
    let χC : (Fin n → ℝ) → ℝ := fun z => ψL1 z * ramp ((m - f z) / ε)
    have hχA_cont : Continuous χA :=
      (continuous_ramp.comp (by fun_prop)).mul (continuous_ramp.comp (by fun_prop))
    have hχB_cont : Continuous χB :=
      (continuous_ramp.comp (by fun_prop)).mul (continuous_ramp.comp (by fun_prop))
    have hχC_cont : Continuous χC :=
      (continuous_ramp.comp (by fun_prop)).mul (continuous_ramp.comp (by fun_prop))
    have hχA_rng : ∀ x, 0 ≤ χA x ∧ χA x ≤ 1 := fun x =>
      ⟨mul_nonneg (ramp_bounds _).1 (ramp_bounds _).1,
       by simpa using mul_le_mul (ramp_bounds _).2 (ramp_bounds _).2 (ramp_bounds _).1 zero_le_one⟩
    have hχB_rng : ∀ y, 0 ≤ χB y ∧ χB y ≤ 1 := fun y =>
      ⟨mul_nonneg (ramp_bounds _).1 (ramp_bounds _).1,
       by simpa using mul_le_mul (ramp_bounds _).2 (ramp_bounds _).2 (ramp_bounds _).1 zero_le_one⟩
    have hχC_rng : ∀ z, 0 ≤ χC z ∧ χC z ≤ 1 := fun z =>
      ⟨mul_nonneg (ramp_bounds _).1 (ramp_bounds _).1,
       by simpa using mul_le_mul (ramp_bounds _).2 (ramp_bounds _).2 (ramp_bounds _).1 zero_le_one⟩
    have hχA_supp : ∀ x, L + 2 < ‖x‖ → χA x = 0 := fun x hx => by
      simp [χA, ψL, ramp_eq_zero (by linarith : L + 1 - ‖x‖ ≤ 0)]
    have hχB_supp : ∀ y, L + 2 < ‖y‖ → χB y = 0 := fun y hy => by
      simp [χB, ψL, ramp_eq_zero (by linarith : L + 1 - ‖y‖ ≤ 0)]
    have hχC_supp : ∀ z, L + 2 < ‖z‖ → χC z = 0 := fun z hz => by
      simp [χC, ψL1, ramp_eq_zero (by linarith : L + 2 - ‖z‖ ≤ 0)]
    have hmid : ∀ x y, 0 < χA x → 0 < χB y → χC ((1 / 2 : ℝ) • (x + y)) = 1 := by
      intro x y hAx hBy
      have hx_norm : ‖x‖ ≤ L + 1 := by
        by_contra h; push Not at h
        have : ψL x = 0 := ramp_eq_zero (by linarith)
        simp [χA, this] at hAx
      have hy_norm : ‖y‖ ≤ L + 1 := by
        by_contra h; push Not at h
        have : ψL y = 0 := ramp_eq_zero (by linarith)
        simp [χB, this] at hBy
      have hfx : f x ≤ m - t - ε := by
        by_contra h; push Not at h
        have : ramp ((m - t - ε - f x) / ε) = 0 := ramp_eq_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
        simp [χA, this] at hAx
      have hfy : f y ≤ m + t - ε := by
        by_contra h; push Not at h
        have : ramp ((m + t - ε - f y) / ε) = 0 := ramp_eq_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
        simp [χB, this] at hBy
      have hznorm : ‖(1 / 2 : ℝ) • (x + y)‖ ≤ L + 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        calc (1 / 2 : ℝ) * ‖x + y‖ ≤ (1 / 2 : ℝ) * (‖x‖ + ‖y‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le x y) (by norm_num)
          _ ≤ L + 1 := by linarith
      have hfmid : f ((1 / 2 : ℝ) • (x + y)) ≤ m - ε := by
        have hconv := hf_conv.2 (Set.mem_univ x) (Set.mem_univ y)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        rw [smul_add]
        simp only [smul_eq_mul] at hconv
        linarith
      have h1 : ψL1 ((1 / 2 : ℝ) • (x + y)) = 1 := ramp_eq_one (by linarith)
      have h2 : ramp ((m - f ((1 / 2 : ℝ) • (x + y))) / ε) = 1 :=
        ramp_eq_one ((one_le_div hε).mpr (by linarith))
      dsimp only [χC]; rw [h1, h2, mul_one]
    -- Convert ENNReal inequality to Real
    set p := (standardGaussian n (Aseq k)).toReal
    set q := (standardGaussian n (Bseq k)).toReal
    have hp_ne : standardGaussian n (Aseq k) ≠ ∞ := measure_ne_top _ _
    have hq_ne : standardGaussian n (Bseq k) ≠ ∞ := measure_ne_top _ _
    suffices hpq : p + q ≤ 1 by
      rw [← ENNReal.ofReal_toReal hp_ne, ← ENNReal.ofReal_toReal hq_ne,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hpq
    by_contra hgt
    push Not at hgt
    have hp_le1 : p ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hq_le1 : q ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hp_pos : 0 < p := by linarith
    have hq_pos : 0 < q := by linarith
    -- Pick p' ∈ (0, p), q' ∈ (0, q) with p' + q' > 1 and p', q' < 1
    let δ : ℝ := (p + q - 1) / 3
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    let p' : ℝ := p - δ
    let q' : ℝ := q - δ
    have hp'_pos : 0 < p' := by dsimp only [p', δ]; linarith
    have hq'_pos : 0 < q' := by dsimp only [q', δ]; linarith
    have hp'_lt1 : p' < 1 := by dsimp only [p', δ]; linarith
    have hq'_lt1 : q' < 1 := by dsimp only [q', δ]; linarith
    have hp'q' : 1 < p' + q' := by dsimp only [p', q', δ]; linarith
    let c₀ : ℝ := (1 / 2 : ℝ) * PhiInv p' + (1 / 2 : ℝ) * PhiInv q'
    have hc₀_pos : 0 < c₀ := by
      have h1 : PhiInv (1 - q') < PhiInv p' :=
        strictMonoOn_PhiInv ⟨by linarith, by linarith⟩ ⟨hp'_pos, hp'_lt1⟩ (by linarith)
      rw [PhiInv_one_sub hq'_pos hq'_lt1] at h1
      dsimp only [c₀]
      linarith
    have hPhi_c₀ : 1 / 2 < Phi c₀ := by
      rw [← Phi_zero]; exact strictMono_Phi hc₀_pos
    -- Pick R > 0 large enough that Phi(R) * p ≥ p', Phi(R) * q ≥ q', and Phi(-R) + 1/2 < Phi(c₀)
    have ht1 := tendsto_Phi_atTop.eventually (lt_mem_nhds (show max (p' / p) (q' / q) < 1 by
      rw [max_lt_iff]
      exact ⟨(div_lt_one hp_pos).mpr (by linarith), (div_lt_one hq_pos).mpr (by linarith)⟩))
    have ht2 := (tendsto_Phi_atBot.comp tendsto_neg_atTop_atBot).eventually
      (gt_mem_nhds (show 0 < Phi c₀ - 1 / 2 by linarith))
    obtain ⟨R, hR_pos, hR1, hR2⟩ :=
      ((eventually_gt_atTop (0 : ℝ)).and (ht1.and ht2)).exists
    have hE := ehrhard_bump R (L + 2) hR_pos χA χB χC hχA_cont hχB_cont hχC_cont
      hχA_rng hχB_rng hχC_rng hχA_supp hχB_supp hχC_supp hmid
    -- Lower bound ∫ fA ≥ Phi(R) * p ≥ p'
    have hA_meas : MeasurableSet (Aseq k) :=
      (isClosed_le continuous_norm continuous_const).measurableSet.inter
        (isClosed_le hf_cont continuous_const).measurableSet
    have hB_meas : MeasurableSet (Bseq k) :=
      (isClosed_le continuous_norm continuous_const).measurableSet.inter
        (isClosed_le hf_cont continuous_const).measurableSet
    have hC_meas : MeasurableSet {z : Fin n → ℝ | f z < m} :=
      (isOpen_lt hf_cont continuous_const).measurableSet
    have hint_A : Integrable (fun x => Phi (-3 * R + 4 * R * χA x)) (standardGaussian n) :=
      Integrable.of_bound (continuous_Phi.comp (by fun_prop)).aestronglyMeasurable 1
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_pos (Phi_pos _)]; exact (Phi_lt_one _).le)
    have hint_B : Integrable (fun y => Phi (-3 * R + 4 * R * χB y)) (standardGaussian n) :=
      Integrable.of_bound (continuous_Phi.comp (by fun_prop)).aestronglyMeasurable 1
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_pos (Phi_pos _)]; exact (Phi_lt_one _).le)
    have hint_C : Integrable (fun z => Phi (-R + 2 * R * χC z)) (standardGaussian n) :=
      Integrable.of_bound (continuous_Phi.comp (by fun_prop)).aestronglyMeasurable 1
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_pos (Phi_pos _)]; exact (Phi_lt_one _).le)
    have hIntA_ge : p' ≤ ∫ x, Phi (-3 * R + 4 * R * χA x) ∂standardGaussian n := by
      have hpt : ∀ x, (Aseq k).indicator (fun _ => Phi R) x ≤ Phi (-3 * R + 4 * R * χA x) := by
        intro x
        by_cases hx : x ∈ Aseq k
        · rw [Set.indicator_of_mem hx]
          have hψ : ψL x = 1 := ramp_eq_one (by linarith [hx.1])
          have hr : ramp ((m - t - ε - f x) / ε) = 1 :=
            ramp_eq_one ((one_le_div hε).mpr (by
              have : 2 * ε = 2 / ((k : ℝ) + 1) := by simp [ε]; ring
              linarith [hx.2]))
          simp [χA, hψ, hr]
          exact strictMono_Phi.monotone (by linarith)
        · rw [Set.indicator_of_notMem hx]
          exact (Phi_pos _).le
      have h1 := integral_mono ((integrable_const (Phi R)).indicator hA_meas) hint_A hpt
      rw [MeasureTheory.integral_indicator hA_meas, setIntegral_const, smul_eq_mul] at h1
      simp only [Measure.real] at h1
      have h2 : p' ≤ p * Phi R := by
        have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_left _ _) hR1) hp_pos
        rw [mul_div_cancel₀ _ hp_pos.ne'] at hlt
        exact hlt.le
      linarith
    have hIntB_ge : q' ≤ ∫ y, Phi (-3 * R + 4 * R * χB y) ∂standardGaussian n := by
      have hpt : ∀ y, (Bseq k).indicator (fun _ => Phi R) y ≤ Phi (-3 * R + 4 * R * χB y) := by
        intro y
        by_cases hy : y ∈ Bseq k
        · rw [Set.indicator_of_mem hy]
          have hψ : ψL y = 1 := ramp_eq_one (by linarith [hy.1])
          have hr : ramp ((m + t - ε - f y) / ε) = 1 :=
            ramp_eq_one ((one_le_div hε).mpr (by
              have : 2 * ε = 2 / ((k : ℝ) + 1) := by simp [ε]; ring
              linarith [hy.2]))
          simp [χB, hψ, hr]
          exact strictMono_Phi.monotone (by linarith)
        · rw [Set.indicator_of_notMem hy]
          exact (Phi_pos _).le
      have h1 := integral_mono ((integrable_const (Phi R)).indicator hB_meas) hint_B hpt
      rw [MeasureTheory.integral_indicator hB_meas, setIntegral_const, smul_eq_mul] at h1
      simp only [Measure.real] at h1
      have h2 : q' ≤ q * Phi R := by
        have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_right _ _) hR1) hq_pos
        rw [mul_div_cancel₀ _ hq_pos.ne'] at hlt
        exact hlt.le
      linarith
    have hIntC_le : ∫ z, Phi (-R + 2 * R * χC z) ∂standardGaussian n ≤ Phi (-R) + 1 / 2 := by
      have hpt : ∀ z, Phi (-R + 2 * R * χC z) ≤
          Phi (-R) + ({w : Fin n → ℝ | f w < m}).indicator (fun _ => (1 : ℝ)) z := by
        intro z
        by_cases hz : f z < m
        · rw [Set.indicator_of_mem (show z ∈ {w : Fin n → ℝ | f w < m} from hz)]
          linarith [Phi_pos (-R), Phi_lt_one (-R + 2 * R * χC z)]
        · rw [Set.indicator_of_notMem (show z ∉ {w : Fin n → ℝ | f w < m} from hz), add_zero]
          have h0 : ramp ((m - f z) / ε) = 0 :=
            ramp_eq_zero (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hz]) hε.le)
          simp [χC, h0]
      have h1 := integral_mono hint_C ((integrable_const (Phi (-R))).add ((integrable_const (1 : ℝ)).indicator hC_meas)) hpt
      simp only [Pi.add_apply] at h1
      have hadd : (∫ z, Phi (-R) + ({w : Fin n → ℝ | f w < m}).indicator (fun _ => (1 : ℝ)) z ∂standardGaussian n) =
          (∫ z, Phi (-R) ∂standardGaussian n) + ∫ z, ({w : Fin n → ℝ | f w < m}).indicator (fun _ => (1 : ℝ)) z ∂standardGaussian n :=
        integral_add (integrable_const (Phi (-R))) ((integrable_const (1 : ℝ)).indicator hC_meas)
      rw [hadd, MeasureTheory.integral_indicator hC_meas, setIntegral_const, smul_eq_mul, mul_one] at h1
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h1
      have hC_real : (standardGaussian n {w | f w < m}).toReal ≤ 1 / 2 :=
        ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hC_le)
      linarith
    have hIntA_lt1 : ∫ x, Phi (-3 * R + 4 * R * χA x) ∂standardGaussian n < 1 := by
      have h := integral_mono hint_A (integrable_const (Phi R))
        (fun x => strictMono_Phi.monotone (by nlinarith [(hχA_rng x).2]))
      simp only [integral_const, probReal_univ, one_smul] at h
      exact lt_of_le_of_lt h (Phi_lt_one R)
    have hIntB_lt1 : ∫ y, Phi (-3 * R + 4 * R * χB y) ∂standardGaussian n < 1 := by
      have h := integral_mono hint_B (integrable_const (Phi R))
        (fun y => strictMono_Phi.monotone (by nlinarith [(hχB_rng y).2]))
      simp only [integral_const, probReal_univ, one_smul] at h
      exact lt_of_le_of_lt h (Phi_lt_one R)
    have hIntC_Ioo : 0 < ∫ z, Phi (-R + 2 * R * χC z) ∂standardGaussian n ∧
        ∫ z, Phi (-R + 2 * R * χC z) ∂standardGaussian n < 1 := by
      constructor
      · have h := integral_mono (integrable_const (Phi (-R))) hint_C
          (fun z => strictMono_Phi.monotone (by nlinarith [(hχC_rng z).1]))
        simp only [integral_const, probReal_univ, one_smul] at h
        exact lt_of_lt_of_le (Phi_pos _) h
      · have h := integral_mono hint_C (integrable_const (Phi R))
          (fun z => strictMono_Phi.monotone (by nlinarith [(hχC_rng z).2]))
        simp only [integral_const, probReal_univ, one_smul] at h
        exact lt_of_le_of_lt h (Phi_lt_one R)
    have hPhiInv_A : PhiInv p' ≤ PhiInv (∫ x, Phi (-3 * R + 4 * R * χA x) ∂standardGaussian n) :=
      strictMonoOn_PhiInv.monotoneOn ⟨hp'_pos, hp'_lt1⟩ ⟨lt_of_lt_of_le hp'_pos hIntA_ge, hIntA_lt1⟩ hIntA_ge
    have hPhiInv_B : PhiInv q' ≤ PhiInv (∫ y, Phi (-3 * R + 4 * R * χB y) ∂standardGaussian n) :=
      strictMonoOn_PhiInv.monotoneOn ⟨hq'_pos, hq'_lt1⟩ ⟨lt_of_lt_of_le hq'_pos hIntB_ge, hIntB_lt1⟩ hIntB_ge
    have hPhiInv_C : c₀ ≤ PhiInv (∫ z, Phi (-R + 2 * R * χC z) ∂standardGaussian n) := by
      dsimp only [c₀]
      linarith
    have hPhi_C : Phi c₀ ≤ ∫ z, Phi (-R + 2 * R * χC z) ∂standardGaussian n := by
      have := strictMono_Phi.monotone hPhiInv_C
      rwa [Phi_PhiInv hIntC_Ioo.1 hIntC_Ioo.2] at this
    dsimp only [Function.comp_apply] at hR2
    linarith [hR2]
  -- Step 2: Take k → ∞
  have htA := MeasureTheory.tendsto_measure_iUnion_atTop (μ := standardGaussian n) hA_mono
  have htB := MeasureTheory.tendsto_measure_iUnion_atTop (μ := standardGaussian n) hB_mono
  rw [hA_union] at htA
  rw [hB_union] at htB
  exact le_of_tendsto (htA.add htB) (Eventually.of_forall hstep)

private lemma main_proof : type_of% @OMA.S_mo_498350.main := by
  intro n f m hf_conv hm
  have : IsProbabilityMeasure (standardGaussian n) := isProbabilityMeasure_standardGaussian n
  have hf_cont : Continuous f := by
    rw [← continuousOn_univ]
    exact hf_conv.continuousOn isOpen_univ
  have hm_ge : (1 / 2 : ENNReal) ≤ standardGaussian n {x | m ≤ f x} := hm.1.2
  have hC_le : standardGaussian n {x | f x < m} ≤ 1 / 2 := by
    have hcompl : {x : Fin n → ℝ | f x < m} = {x : Fin n → ℝ | m ≤ f x}ᶜ := by
      ext x; simp
    rw [hcompl, measure_compl (isClosed_le continuous_const hf_cont).measurableSet (measure_ne_top _ _),
      measure_univ]
    have hhalf : (1 : ENNReal) - 1 / 2 = 1 / 2 := by
      have hne : (1 / 2 : ENNReal) ≠ ⊤ := by simp
      rw [ENNReal.sub_eq_of_eq_add hne]
      exact (ENNReal.add_halves 1).symm
    calc (1 : ENNReal) - standardGaussian n {x | m ≤ f x} ≤ 1 - 1 / 2 := tsub_le_tsub_left hm_ge 1
      _ = 1 / 2 := hhalf
  -- Rewrite both lintegrals via layer-cake
  have hLHS : ∫⁻ x, ENNReal.ofReal (m - f x) ∂standardGaussian n =
      ∫⁻ t in Set.Ioi (0 : ℝ), standardGaussian n {x | f x < m - t} := by
    have heq : (fun x => ENNReal.ofReal (m - f x)) = fun x => ENNReal.ofReal (max (m - f x) 0) := by
      ext x
      by_cases h : 0 ≤ m - f x
      · rw [max_eq_left h]
      · push Not at h; rw [max_eq_right h.le, ENNReal.ofReal_of_nonpos h.le, ENNReal.ofReal_zero]
    have hm1 : AEMeasurable (fun x : Fin n → ℝ => max (m - f x) 0) (standardGaussian n) :=
      ((continuous_const.sub hf_cont).max continuous_const).aemeasurable
    rw [heq, MeasureTheory.lintegral_eq_lintegral_meas_lt (f := fun x => max (m - f x) 0)
      (standardGaussian n) (Eventually.of_forall fun x => le_max_right _ _) hm1]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, lt_max_iff, not_lt.mpr ht0.le, or_false]
    constructor <;> intro h <;> linarith
  have hRHS : ∫⁻ x, ENNReal.ofReal (f x - m) ∂standardGaussian n =
      ∫⁻ t in Set.Ioi (0 : ℝ), standardGaussian n {x | m + t ≤ f x} := by
    have heq : (fun x => ENNReal.ofReal (f x - m)) = fun x => ENNReal.ofReal (max (f x - m) 0) := by
      ext x
      by_cases h : 0 ≤ f x - m
      · rw [max_eq_left h]
      · push Not at h; rw [max_eq_right h.le, ENNReal.ofReal_of_nonpos h.le, ENNReal.ofReal_zero]
    have hm2 : AEMeasurable (fun x : Fin n → ℝ => max (f x - m) 0) (standardGaussian n) :=
      ((hf_cont.sub continuous_const).max continuous_const).aemeasurable
    rw [heq, MeasureTheory.lintegral_eq_lintegral_meas_le (f := fun x => max (f x - m) 0)
      (standardGaussian n) (Eventually.of_forall fun x => le_max_right _ _) hm2]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, le_max_iff, not_le.mpr ht0, or_false]
    constructor <;> intro h <;> linarith
  rw [hLHS, hRHS]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  have hsum := tail_sum_le_one hf_conv hC_le ht
  have hcompl : {x : Fin n → ℝ | m + t ≤ f x} = {x : Fin n → ℝ | f x < m + t}ᶜ := by
    ext x; simp
  rw [hcompl, measure_compl (isOpen_lt hf_cont continuous_const).measurableSet (measure_ne_top _ _),
    measure_univ]
  exact ENNReal.le_sub_of_add_le_right (measure_ne_top _ _) hsum

end OMA_mo_498350

theorem OMA.solution : type_of% @OMA.S_mo_498350.main :=
  OMA_mo_498350.main_proof
