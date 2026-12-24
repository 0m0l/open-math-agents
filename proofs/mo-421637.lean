import OMAStatements.S_mo_421637

/-!
# Disproof of MathOverflow 421637 (rescaling potentials in logarithmic Sobolev inequalities)

Following `@CBaquero` (note `#590515`) and `@intellicoins1` (note `#1028122`), we construct
a one-dimensional measurable potential `V` and exponent `a = 4` such that `gibbs V 1`
satisfies a logarithmic Sobolev inequality while `gibbs V 4` does not:

- Witness: `n = 1`, `a = 4`, `w₁(t) = √(min 1 |t|) * exp(-t²)`, `V(x) = -log(w₁(x 0))`.
- Base LSI (`a = 1`): Weighted Young's inequality on `[0, x]` gives the path bound
  `(f x - f 0)² ≤ 8 exp(2 x²) E` (and `2 e E` on `[-1, 1]`). Integrating the derivative
  of `t exp(-t²) (f t - f 0)²` on `[1, R]` gives `∫ (1 + t²) (f t - f 0)² w₁ ≤ 60 E`.
  Comparing `u log u` with its tangent at `c = f(0)² + E` yields `Ent(f²) ≤ 1208 ∫ (f')² dμ₁`.
- Failure at `a = 4`: The smooth cutoffs `φ_k(t) = smoothTransition ((k + 2) t) *
  smoothTransition (k + 2 - t)` have Dirichlet energy `O(1 / (k + 2)) → 0` (since
  `w₁(t)⁴ ≤ t²` near `0` and `w₁(t)⁴ = exp(-4 t²)` for `t ≥ 1`), while their entropy
  converges by dominated convergence to `(log 2) / 2 > 0`.
-/

namespace MO421637Proof

open MeasureTheory Filter Topology Set
open scoped ContDiff

/-! ## Section 1: 1D Euclidean equivalence and density `w₁` -/

private noncomputable def coordEquiv : OMA.S_mo_421637.Space 1 ≃ₗᵢ[ℝ] ℝ :=
  { toFun := fun x => x 0
    invFun := fun t => (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => t)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun x => by
      ext i
      fin_cases i
      rfl
    right_inv := fun _ => rfl
    norm_map' := fun x => by
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs]
      rfl }

private lemma coordEquiv_measurePreserving :
    MeasurePreserving coordEquiv volume volume :=
  coordEquiv.measurePreserving

private lemma integral_comp_neg_real (g : ℝ → ℝ) :
    ∫ t : ℝ, g (-t) = ∫ t : ℝ, g t :=
  (Measure.measurePreserving_neg volume).integral_comp (Homeomorph.neg ℝ).measurableEmbedding g

private lemma ae_ne_zero_real : ∀ᵐ t : ℝ ∂volume, t ≠ 0 :=
  ae_iff.mpr (by simp)

private noncomputable def w1 (t : ℝ) : ℝ :=
  Real.sqrt (min 1 |t|) * Real.exp (-t ^ 2)

private noncomputable def V1 (t : ℝ) : ℝ :=
  -Real.log (w1 t)

private noncomputable def Vspace (x : OMA.S_mo_421637.Space 1) : ℝ :=
  V1 (coordEquiv x)

private lemma w1_continuous : Continuous w1 := by
  unfold w1
  fun_prop

private lemma w1_nonneg (t : ℝ) : 0 ≤ w1 t := by
  unfold w1
  positivity

private lemma w1_pos {t : ℝ} (ht : t ≠ 0) : 0 < w1 t := by
  unfold w1
  have habs : 0 < |t| := abs_pos.mpr ht
  have hmin : 0 < min 1 |t| := lt_min zero_lt_one habs
  exact mul_pos (Real.sqrt_pos.mpr hmin) (Real.exp_pos _)

private lemma w1_even (t : ℝ) : w1 (-t) = w1 t := by
  simp [w1]

private lemma w1_le_exp (t : ℝ) : w1 t ≤ Real.exp (-t ^ 2) := by
  unfold w1
  have h1 : Real.sqrt (min 1 |t|) ≤ 1 := by
    calc Real.sqrt (min 1 |t|) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (min_le_left _ _)
      _ = 1 := Real.sqrt_one
  have hexp : 0 ≤ Real.exp (-t ^ 2) := le_of_lt (Real.exp_pos _)
  nlinarith

private lemma w1_of_one_le {t : ℝ} (ht : 1 ≤ |t|) : w1 t = Real.exp (-t ^ 2) := by
  unfold w1
  rw [min_eq_left ht, Real.sqrt_one, one_mul]

private lemma w1_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    w1 t = Real.sqrt |t| * Real.exp (-t ^ 2) := by
  unfold w1
  rw [min_eq_right ht]

private lemma w1_pow4_le_exp (t : ℝ) : (w1 t) ^ 4 ≤ Real.exp (-t ^ 2) := by
  have h0 : 0 ≤ w1 t := w1_nonneg t
  have h1 : w1 t ≤ Real.exp (-t ^ 2) := w1_le_exp t
  have h2 : Real.exp (-t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h3 : (w1 t) ^ 4 ≤ w1 t := by
    have : w1 t ≤ 1 := le_trans h1 h2
    calc (w1 t) ^ 4 = w1 t * (w1 t) ^ 3 := by ring
      _ ≤ w1 t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 this) h0
      _ = w1 t := mul_one _
  exact le_trans h3 h1

private lemma exp_neg_V1_ae : (fun t => Real.exp (-V1 t)) =ᵐ[volume] w1 := by
  filter_upwards [ae_ne_zero_real] with t ht
  simp only [V1, neg_neg]
  exact Real.exp_log (w1_pos ht)

private lemma exp_neg_four_V1_ae : (fun t => Real.exp (-(4 : ℝ) * V1 t)) =ᵐ[volume] (fun t => (w1 t) ^ 4) := by
  filter_upwards [ae_ne_zero_real] with t ht
  have hpos : 0 < w1 t := w1_pos ht
  have hrew : -(4 : ℝ) * V1 t = ((4 : ℕ) : ℝ) * Real.log (w1 t) := by
    simp only [V1]; push_cast; ring
  rw [hrew, Real.exp_nat_mul, Real.exp_log hpos]

private lemma measurable_Vspace : Measurable Vspace :=
  w1_continuous.measurable.log.neg.comp coordEquiv.continuous.measurable

private lemma integrable_w1 : Integrable w1 volume :=
  (integrable_exp_neg_mul_sq zero_lt_one).mono' w1_continuous.aestronglyMeasurable
    (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (w1_nonneg t)]
      simpa using w1_le_exp t)

private lemma integrable_w1_pow4 : Integrable (fun t => (w1 t) ^ 4) volume :=
  (integrable_exp_neg_mul_sq zero_lt_one).mono' (w1_continuous.pow 4).aestronglyMeasurable
    (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (pow_nonneg (w1_nonneg t) 4)]
      simpa using w1_pow4_le_exp t)

private lemma integrable_exp_neg_Vspace :
    Integrable (fun x => Real.exp (-Vspace x)) volume := by
  have h1 : Integrable (fun t => Real.exp (-V1 t)) volume :=
    integrable_w1.congr exp_neg_V1_ae.symm
  exact (coordEquiv_measurePreserving.integrable_comp_emb coordEquiv.toHomeomorph.measurableEmbedding).mpr h1

private lemma integrable_exp_neg_four_Vspace :
    Integrable (fun x => Real.exp (-(4 : ℝ) * Vspace x)) volume := by
  have h4 : Integrable (fun t => Real.exp (-(4 : ℝ) * V1 t)) volume :=
    integrable_w1_pow4.congr exp_neg_four_V1_ae.symm
  exact (coordEquiv_measurePreserving.integrable_comp_emb coordEquiv.toHomeomorph.measurableEmbedding).mpr h4

private lemma Z1_pos : 0 < ∫ t : ℝ, w1 t := by
  have hsub : ∫ t in Icc (1 : ℝ) 2, Real.exp (-4) ≤ ∫ t in Icc (1 : ℝ) 2, w1 t := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) integrable_w1.integrableOn
      measurableSet_Icc fun t ht => ?_
    have habs : 1 ≤ |t| := by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1
    rw [w1_of_one_le habs]
    exact Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
  have hle : ∫ t in Icc (1 : ℝ) 2, w1 t ≤ ∫ t : ℝ, w1 t :=
    setIntegral_le_integral integrable_w1 (ae_of_all _ w1_nonneg)
  have hconst : ∫ _t in Icc (1 : ℝ) 2, Real.exp (-4) = Real.exp (-4) := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc]
    norm_num
  have hpos : 0 < Real.exp (-4) := Real.exp_pos _
  linarith

private lemma Z1_le_two : ∫ t : ℝ, w1 t ≤ 2 := by
  have hle : ∫ t : ℝ, w1 t ≤ ∫ t : ℝ, Real.exp (-1 * t ^ 2) :=
    integral_mono integrable_w1 (integrable_exp_neg_mul_sq zero_lt_one)
      fun t => by simpa using w1_le_exp t
  have hgauss : ∫ t : ℝ, Real.exp (-1 * t ^ 2) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  have hsqrt : Real.sqrt Real.pi ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_le_sqrt (le_of_lt Real.pi_lt_four)
  linarith

private lemma Z4_pos : 0 < ∫ t : ℝ, (w1 t) ^ 4 := by
  have hsub : ∫ t in Icc (1 : ℝ) 2, Real.exp (-16) ≤ ∫ t in Icc (1 : ℝ) 2, (w1 t) ^ 4 := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) integrable_w1_pow4.integrableOn
      measurableSet_Icc fun t ht => ?_
    have habs : 1 ≤ |t| := by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1
    rw [w1_of_one_le habs, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; nlinarith [ht.1, ht.2])
  have hle : ∫ t in Icc (1 : ℝ) 2, (w1 t) ^ 4 ≤ ∫ t : ℝ, (w1 t) ^ 4 :=
    setIntegral_le_integral integrable_w1_pow4 (ae_of_all _ fun t => pow_nonneg (w1_nonneg t) 4)
  have hconst : ∫ _t in Icc (1 : ℝ) 2, Real.exp (-16) = Real.exp (-16) := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc]
    norm_num
  have hpos : 0 < Real.exp (-16) := Real.exp_pos _
  linarith

/-! ## Section 2: Pulling back `gibbs Vspace` integrals to 1D `ℝ` -/

private lemma integral_gibbs_eq_1d {a : ℝ} {ρ : ℝ → ℝ}
    (hae : (fun t => Real.exp (-a * V1 t)) =ᵐ[volume] ρ)
    (hρ_meas : Measurable ρ) (hρ_nonneg : ∀ t, 0 ≤ ρ t)
    (hZpos : 0 < ∫ t : ℝ, ρ t)
    (h : ℝ → ℝ) :
    ∫ x, h (coordEquiv x) ∂(OMA.S_mo_421637.gibbs Vspace a) =
      (∫ t : ℝ, ρ t)⁻¹ * ∫ t : ℝ, h t * ρ t := by
  have hZeq : ∫ x, Real.exp (-a * Vspace x) ∂volume = ∫ t : ℝ, ρ t := by
    have hmp := coordEquiv_measurePreserving.integral_comp coordEquiv.toHomeomorph.measurableEmbedding
      (fun t => Real.exp (-a * V1 t))
    exact hmp.trans (integral_congr_ae hae)
  unfold OMA.S_mo_421637.gibbs
  dsimp only
  rw [hZeq]
  set Z : ℝ := ∫ t : ℝ, ρ t
  have hdens_eq : (fun x => ENNReal.ofReal (Real.exp (-a * Vspace x) / Z)) =ᵐ[volume]
      (fun x => ENNReal.ofReal (ρ (coordEquiv x) / Z)) := by
    have hcomp := coordEquiv_measurePreserving.quasiMeasurePreserving.ae_eq_comp hae
    filter_upwards [hcomp] with x hx
    simp only [Vspace, Function.comp_def] at hx ⊢
    rw [hx]
  rw [withDensity_congr_ae hdens_eq]
  have hmeas_d : Measurable fun x : OMA.S_mo_421637.Space 1 =>
      ENNReal.ofReal (ρ (coordEquiv x) / Z) :=
    (hρ_meas.comp coordEquiv.continuous.measurable |>.div_const Z).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_d
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hpt : (fun x : OMA.S_mo_421637.Space 1 =>
      (ENNReal.ofReal (ρ (coordEquiv x) / Z)).toReal • h (coordEquiv x)) =
      (fun x => Z⁻¹ * (h (coordEquiv x) * ρ (coordEquiv x))) := by
    funext x
    rw [ENNReal.toReal_ofReal (div_nonneg (hρ_nonneg _) (le_of_lt hZpos)), smul_eq_mul]
    ring
  rw [hpt, integral_const_mul]
  congr 1
  exact coordEquiv_measurePreserving.integral_comp coordEquiv.toHomeomorph.measurableEmbedding
    (fun t => h t * ρ t)

private lemma norm_fderiv_comp_coordEquiv (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (x : OMA.S_mo_421637.Space 1) :
    ‖fderiv ℝ (fun y => f (coordEquiv y)) x‖ = |deriv f (coordEquiv x)| := by
  have hcomp : fderiv ℝ (fun y => f (coordEquiv y)) x =
      (fderiv ℝ f (coordEquiv x)).comp coordEquiv.toContinuousLinearMap :=
    (hf (coordEquiv x)).hasFDerivAt.comp x coordEquiv.hasFDerivAt |>.fderiv
  have happly : ∀ v : OMA.S_mo_421637.Space 1,
      ‖fderiv ℝ (fun y => f (coordEquiv y)) x v‖ = |deriv f (coordEquiv x)| * ‖v‖ := by
    intro v
    rw [hcomp, ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv,
      smul_eq_mul, Real.norm_eq_abs, abs_mul, mul_comm]
    change |deriv f (coordEquiv x)| * |coordEquiv v| = |deriv f (coordEquiv x)| * ‖v‖
    rw [← Real.norm_eq_abs (coordEquiv v), LinearIsometryEquiv.norm_map]
  refine le_antisymm ?_ ?_
  · exact ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => (happly v).le
  · have hle := ContinuousLinearMap.le_opNorm (fderiv ℝ (fun y => f (coordEquiv y)) x)
      (coordEquiv.symm 1)
    rw [happly, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_one, mul_one] at hle
    simpa using hle

/-! ## Section 3: Base LSI for `w₁` (`a = 1`) -/

private lemma reciprocal_w1_intervalIntegrable (x : ℝ) (hx : 0 ≤ x) :
    IntervalIntegrable (fun t => (w1 t)⁻¹) volume 0 x := by
  have hrpow : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 (min x 1) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hleft : IntervalIntegrable (fun t => (w1 t)⁻¹) volume 0 (min x 1) := by
    have hle : 0 ≤ min x 1 := le_min hx zero_le_one
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at hrpow ⊢
    refine (hrpow.const_mul (Real.exp 1)).mono' ?_ ?_
    · exact w1_continuous.measurable.inv.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t ≤ 1 := le_trans ht.2 (min_le_right x 1)
      have habs : |t| ≤ 1 := by rw [abs_of_pos ht0]; exact ht1
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (w1_nonneg t)), w1_of_abs_le_one habs,
        abs_of_pos ht0, mul_inv, Real.exp_neg, inv_inv, Real.sqrt_eq_rpow,
        ← Real.rpow_neg (le_of_lt ht0)]
      have hexp : Real.exp (t ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by nlinarith)
      have hrp : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt ht0) _
      nlinarith
  by_cases hx1 : x ≤ 1
  · rwa [min_eq_left hx1] at hleft
  · push Not at hx1
    rw [min_eq_right (le_of_lt hx1)] at hleft
    have hright : IntervalIntegrable (fun t => (w1 t)⁻¹) volume 1 x := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.inv₀ w1_continuous.continuousOn fun t ht => ?_
      rw [Set.uIcc_of_le (le_of_lt hx1)] at ht
      exact ne_of_gt (w1_pos (by linarith [ht.1]))
    exact hleft.trans hright

private lemma reciprocal_w1_integral_le_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ t in (0 : ℝ)..x, (w1 t)⁻¹ ≤ 2 * Real.exp 1 := by
  have hrpow : IntervalIntegrable (fun t : ℝ => Real.exp 1 * t ^ (-(1 / 2 : ℝ))) volume 0 x :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have hmono : ∫ t in (0 : ℝ)..x, (w1 t)⁻¹ ≤
      ∫ t in (0 : ℝ)..x, Real.exp 1 * t ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_mono_ae_restrict hx0
      (reciprocal_w1_intervalIntegrable x hx0) hrpow ?_
    filter_upwards [ae_restrict_of_ae ae_ne_zero_real, ae_restrict_mem measurableSet_Icc] with t hne ht
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hne)
    have ht1 : t ≤ 1 := le_trans ht.2 hx1
    have habs : |t| ≤ 1 := by rw [abs_of_pos ht0]; exact ht1
    rw [w1_of_abs_le_one habs, abs_of_pos ht0, mul_inv, Real.exp_neg, inv_inv,
      Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt ht0)]
    have hexp : Real.exp (t ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by nlinarith)
    have hrp : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt ht0) _
    nlinarith
  have heval : ∫ t in (0 : ℝ)..x, Real.exp 1 * t ^ (-(1 / 2 : ℝ)) =
      2 * Real.exp 1 * x ^ (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    have h0 : (0 : ℝ) ^ (-(1 / 2 : ℝ) + 1) = 0 := by
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
      exact Real.zero_rpow (by norm_num)
    rw [h0, sub_zero, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    ring
  have hxpow : x ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hx0 hx1 (by norm_num)
  have hexp0 : 0 ≤ 2 * Real.exp 1 := by positivity
  calc ∫ t in (0 : ℝ)..x, (w1 t)⁻¹
      ≤ 2 * Real.exp 1 * x ^ (1 / 2 : ℝ) := heval ▸ hmono
    _ ≤ 2 * Real.exp 1 * 1 := mul_le_mul_of_nonneg_left hxpow hexp0
    _ = 2 * Real.exp 1 := mul_one _

private lemma reciprocal_w1_integral_le (x : ℝ) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, (w1 t)⁻¹ ≤ 8 * Real.exp (2 * x ^ 2) := by
  have he3 : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
  have hexp_ge1 : 1 ≤ Real.exp (2 * x ^ 2) := Real.one_le_exp (by positivity)
  by_cases hx1 : x ≤ 1
  · have h1 := reciprocal_w1_integral_le_unit hx hx1
    linarith
  · push Not at hx1
    have hsplit : (∫ t in (0 : ℝ)..1, (w1 t)⁻¹) + (∫ t in (1 : ℝ)..x, (w1 t)⁻¹) =
        ∫ t in (0 : ℝ)..x, (w1 t)⁻¹ :=
      intervalIntegral.integral_add_adjacent_intervals
        (reciprocal_w1_intervalIntegrable 1 zero_le_one)
        (by
          refine ContinuousOn.intervalIntegrable ?_
          refine ContinuousOn.inv₀ w1_continuous.continuousOn fun t ht => ?_
          rw [Set.uIcc_of_le (le_of_lt hx1)] at ht
          exact ne_of_gt (w1_pos (by linarith [ht.1])))
    have hleft : ∫ t in (0 : ℝ)..1, (w1 t)⁻¹ ≤ 2 * Real.exp 1 :=
      reciprocal_w1_integral_le_unit zero_le_one le_rfl
    have hright : ∫ t in (1 : ℝ)..x, (w1 t)⁻¹ ≤ (x - 1) * Real.exp (x ^ 2) := by
      have hmono : ∫ t in (1 : ℝ)..x, (w1 t)⁻¹ ≤ ∫ _t in (1 : ℝ)..x, Real.exp (x ^ 2) := by
        refine intervalIntegral.integral_mono_on (le_of_lt hx1) ?_ intervalIntegrable_const
          fun t ht => ?_
        · refine ContinuousOn.intervalIntegrable ?_
          refine ContinuousOn.inv₀ w1_continuous.continuousOn fun t ht => ?_
          rw [Set.uIcc_of_le (le_of_lt hx1)] at ht
          exact ne_of_gt (w1_pos (by linarith [ht.1]))
        · have habs : 1 ≤ |t| := by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1
          rw [w1_of_one_le habs, Real.exp_neg, inv_inv]
          exact Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
      simpa using hmono
    have hx_exp : x - 1 ≤ Real.exp (x ^ 2) := by
      have h1 : x ^ 2 + 1 ≤ Real.exp (x ^ 2) := Real.add_one_le_exp (x ^ 2)
      nlinarith
    have hprod : (x - 1) * Real.exp (x ^ 2) ≤ Real.exp (2 * x ^ 2) := by
      have h2x : Real.exp (x ^ 2) * Real.exp (x ^ 2) = Real.exp (2 * x ^ 2) := by
        rw [← Real.exp_add]; ring_nf
      calc (x - 1) * Real.exp (x ^ 2)
          ≤ Real.exp (x ^ 2) * Real.exp (x ^ 2) :=
            mul_le_mul_of_nonneg_right hx_exp (le_of_lt (Real.exp_pos _))
        _ = Real.exp (2 * x ^ 2) := h2x
    linarith

private lemma path_bound_nonneg (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f)
    {x : ℝ} (hx : 0 ≤ x) :
    (f x - f 0) ^ 2 ≤ (∫ t in (0 : ℝ)..x, (w1 t)⁻¹) * ∫ t : ℝ, (deriv f t) ^ 2 * w1 t := by
  set A : ℝ := ∫ t in (0 : ℝ)..x, (w1 t)⁻¹
  set E : ℝ := ∫ t : ℝ, (deriv f t) ^ 2 * w1 t
  have hA0 : 0 ≤ A :=
    intervalIntegral.integral_nonneg hx fun t _ => inv_nonneg.mpr (w1_nonneg t)
  have hderiv_cont : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hderiv_cs : HasCompactSupport (deriv f) := hcs.deriv
  have hE_int : Integrable (fun t => (deriv f t) ^ 2 * w1 t) volume :=
    ((hderiv_cont.pow 2).mul w1_continuous).integrable_of_hasCompactSupport
      ((hderiv_cs.comp_left (zero_pow two_ne_zero)).mul_right)
  have hE0 : 0 ≤ E := integral_nonneg fun t => mul_nonneg (sq_nonneg _) (w1_nonneg t)
  have hftc : f x - f 0 = ∫ t in (0 : ℝ)..x, deriv f t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hf.differentiable (by simp) t).hasDerivAt)
      (hderiv_cont.intervalIntegrable 0 x)).symm
  have hE_sub : ∫ t in (0 : ℝ)..x, (deriv f t) ^ 2 * w1 t ≤ E := by
    rw [intervalIntegral.integral_of_le hx]
    exact setIntegral_le_integral hE_int (ae_of_all _ fun t => mul_nonneg (sq_nonneg _) (w1_nonneg t))
  have hyoung : ∀ lam : ℝ, 0 < lam → 2 * |f x - f 0| ≤ lam * A + lam⁻¹ * E := by
    intro lam hlam
    have h1 : |f x - f 0| ≤ ∫ t in (0 : ℝ)..x, |deriv f t| := by
      rw [hftc]
      exact intervalIntegral.abs_integral_le_integral_abs hx
    have h_ii_lhs : IntervalIntegrable (fun t => 2 * |deriv f t|) volume 0 x :=
      (continuous_const.mul hderiv_cont.abs).intervalIntegrable 0 x
    have h_ii_e : IntervalIntegrable (fun t => lam⁻¹ * ((deriv f t) ^ 2 * w1 t)) volume 0 x :=
      (continuous_const.mul ((hderiv_cont.pow 2).mul w1_continuous)).intervalIntegrable 0 x
    have h2 : ∫ t in (0 : ℝ)..x, (2 * |deriv f t|) ≤
        ∫ t in (0 : ℝ)..x, (lam * (w1 t)⁻¹ + lam⁻¹ * ((deriv f t) ^ 2 * w1 t)) := by
      refine intervalIntegral.integral_mono_ae_restrict hx h_ii_lhs
        (((reciprocal_w1_intervalIntegrable x hx).const_mul lam).add h_ii_e) ?_
      filter_upwards [ae_restrict_of_ae ae_ne_zero_real, ae_restrict_mem measurableSet_Icc] with t hne _
      have hwt : 0 < w1 t := w1_pos hne
      have hsq : 0 ≤ (lam - |deriv f t| * w1 t) ^ 2 := sq_nonneg _
      have hmul : 2 * lam * |deriv f t| * w1 t ≤ lam ^ 2 + (deriv f t) ^ 2 * (w1 t) ^ 2 := by
        have habs : |deriv f t| ^ 2 = (deriv f t) ^ 2 := sq_abs _
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt (mul_pos hlam hwt))
      have hlhs : 2 * lam * |deriv f t| * w1 t / (lam * w1 t) = 2 * |deriv f t| := by
        field_simp [ne_of_gt hlam, ne_of_gt hwt]
      have hrhs : (lam ^ 2 + (deriv f t) ^ 2 * (w1 t) ^ 2) / (lam * w1 t) =
          lam * (w1 t)⁻¹ + lam⁻¹ * ((deriv f t) ^ 2 * w1 t) := by
        field_simp [ne_of_gt hlam, ne_of_gt hwt]
      linarith
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((reciprocal_w1_intervalIntegrable x hx).const_mul lam) h_ii_e,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h2
    have hlam_inv : 0 ≤ lam⁻¹ := inv_nonneg.mpr (le_of_lt hlam)
    nlinarith
  by_cases hA : A = 0
  · have hzero : |f x - f 0| = 0 := by
      by_contra hne
      have hpos : 0 < |f x - f 0| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      have := hyoung ((E + 1) / |f x - f 0|) (by positivity)
      rw [hA, mul_zero, zero_add, inv_div] at this
      have hlt : |f x - f 0| / (E + 1) * E < |f x - f 0| := by
        have hE1 : E / (E + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        calc |f x - f 0| / (E + 1) * E = |f x - f 0| * (E / (E + 1)) := by ring
          _ < |f x - f 0| * 1 := mul_lt_mul_of_pos_left hE1 hpos
          _ = |f x - f 0| := mul_one _
      linarith
    rw [abs_eq_zero.mp hzero, zero_pow two_ne_zero, hA, zero_mul]
  · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    by_cases hE : E = 0
    · have hzero : |f x - f 0| = 0 := by
        by_contra hne
        have hpos : 0 < |f x - f 0| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
        have := hyoung (|f x - f 0| / A) (by positivity)
        rw [hE, mul_zero, add_zero, div_mul_cancel₀ _ (ne_of_gt hApos)] at this
        linarith
      rw [abs_eq_zero.mp hzero, zero_pow two_ne_zero, hE, mul_zero]
    · have hEpos : 0 < E := lt_of_le_of_ne hE0 (Ne.symm hE)
      set lam : ℝ := Real.sqrt (E / A)
      have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hEpos hApos)
      have hy := hyoung lam hlam_pos
      have hcalc : lam * A + lam⁻¹ * E = 2 * Real.sqrt (A * E) := by
        have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt (le_of_lt hApos)
        have hsqE : Real.sqrt E * Real.sqrt E = E := Real.mul_self_sqrt (le_of_lt hEpos)
        have hlam_eq : lam = Real.sqrt E / Real.sqrt A := Real.sqrt_div (le_of_lt hEpos) A
        rw [hlam_eq, inv_div, Real.sqrt_mul (le_of_lt hApos)]
        have hA' : Real.sqrt A ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hApos)
        have hE' : Real.sqrt E ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hEpos)
        field_simp [hA', hE']
        nlinarith
      rw [hcalc] at hy
      have habs_le : |f x - f 0| ≤ Real.sqrt (A * E) := by linarith
      calc (f x - f 0) ^ 2 = |f x - f 0| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt (A * E)) ^ 2 := by nlinarith [abs_nonneg (f x - f 0)]
        _ = A * E := Real.sq_sqrt (mul_nonneg hA0 hE0)

private lemma energy_even (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∫ t : ℝ, (deriv (fun s => f (-s)) t) ^ 2 * w1 t =
      ∫ t : ℝ, (deriv f t) ^ 2 * w1 t := by
  have hderiv : ∀ t : ℝ, deriv (fun s => f (-s)) t = -deriv f (-t) := fun t => by
    have h := (hf.differentiable (by simp) (-t)).hasDerivAt.comp t (hasDerivAt_id t).neg
    have h' : deriv (f ∘ fun s : ℝ => -s) t = deriv f (-t) * (-1) := h.deriv
    change deriv (f ∘ fun s : ℝ => -s) t = -deriv f (-t)
    linarith
  have hrew : (fun t : ℝ => (deriv (fun s => f (-s)) t) ^ 2 * w1 t) =
      (fun t => (deriv f (-t)) ^ 2 * w1 (-t)) := by
    funext t
    rw [hderiv t, neg_sq, w1_even]
  rw [hrew]
  exact integral_comp_neg_real (fun t => (deriv f t) ^ 2 * w1 t)

private lemma path_bound_unit (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f)
    {x : ℝ} (hx : |x| ≤ 1) :
    (f x - f 0) ^ 2 ≤ 2 * Real.exp 1 * ∫ t : ℝ, (deriv f t) ^ 2 * w1 t := by
  have hE0 : 0 ≤ ∫ t : ℝ, (deriv f t) ^ 2 * w1 t :=
    integral_nonneg fun t => mul_nonneg (sq_nonneg _) (w1_nonneg t)
  by_cases h0 : 0 ≤ x
  · have hx1 : x ≤ 1 := by rwa [abs_of_nonneg h0] at hx
    exact le_trans (path_bound_nonneg f hf hcs h0)
      (mul_le_mul_of_nonneg_right (reciprocal_w1_integral_le_unit h0 hx1) hE0)
  · push Not at h0
    have hneg0 : 0 ≤ -x := by linarith
    have hneg1 : -x ≤ 1 := by rwa [abs_of_neg h0] at hx
    let g : ℝ → ℝ := fun s => f (-s)
    have hg : ContDiff ℝ ∞ g := hf.comp contDiff_neg
    have hgcs : HasCompactSupport g := hcs.comp_homeomorph (Homeomorph.neg ℝ)
    have hb := path_bound_nonneg g hg hgcs hneg0
    have hev := energy_even f hf
    have hval : g (-x) - g 0 = f x - f 0 := by simp [g]
    rw [hval, hev] at hb
    exact le_trans hb (mul_le_mul_of_nonneg_right (reciprocal_w1_integral_le_unit hneg0 hneg1) hE0)

private lemma path_bound_all (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f)
    (x : ℝ) :
    (f x - f 0) ^ 2 ≤ 8 * Real.exp (2 * x ^ 2) * ∫ t : ℝ, (deriv f t) ^ 2 * w1 t := by
  have hE0 : 0 ≤ ∫ t : ℝ, (deriv f t) ^ 2 * w1 t :=
    integral_nonneg fun t => mul_nonneg (sq_nonneg _) (w1_nonneg t)
  by_cases h0 : 0 ≤ x
  · exact le_trans (path_bound_nonneg f hf hcs h0)
      (mul_le_mul_of_nonneg_right (reciprocal_w1_integral_le x h0) hE0)
  · push Not at h0
    let g : ℝ → ℝ := fun s => f (-s)
    have hg : ContDiff ℝ ∞ g := hf.comp contDiff_neg
    have hgcs : HasCompactSupport g := hcs.comp_homeomorph (Homeomorph.neg ℝ)
    have hb := path_bound_nonneg g hg hgcs (by linarith : 0 ≤ -x)
    have hev := energy_even f hf
    have hval : g (-x) - g 0 = f x - f 0 := by simp [g]
    rw [hval, hev] at hb
    have hrec := reciprocal_w1_integral_le (-x) (by linarith)
    rw [neg_sq] at hrec
    exact le_trans hb (mul_le_mul_of_nonneg_right hrec hE0)

private lemma integrable_weighted_diff_sq (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hcs : HasCompactSupport f) :
    Integrable (fun t : ℝ => (1 + t ^ 2) * (f t - f 0) ^ 2 * w1 t) volume := by
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hf.continuous
  have hdom : Integrable (fun t : ℝ => (2 * (M + |f 0|) ^ 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have hcont : Continuous (fun t : ℝ => (1 + t ^ 2) * (f t - f 0) ^ 2 * w1 t) :=
    ((continuous_const.add (continuous_pow 2)).mul ((hf.continuous.sub continuous_const).pow 2)).mul
      w1_continuous
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  refine ae_of_all _ fun t => ?_
  have hft : |f t - f 0| ≤ M + |f 0| := by
    have h1 : |f t| ≤ M := by simpa [Real.norm_eq_abs] using hM t
    have h2 : |f t - f 0| ≤ |f t| + |f 0| := abs_sub _ _
    linarith
  have hsq : (f t - f 0) ^ 2 ≤ (M + |f 0|) ^ 2 := by
    rw [← sq_abs (f t - f 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) hft 2
  have hnn : 0 ≤ (1 + t ^ 2) * (f t - f 0) ^ 2 * w1 t := by
    have := w1_nonneg t; positivity
  rw [Real.norm_of_nonneg hnn]
  have h1t_exp : 1 + t ^ 2 ≤ 2 * Real.exp ((1 / 2 : ℝ) * t ^ 2) := by
    have h1 := Real.add_one_le_exp ((1 / 2 : ℝ) * t ^ 2)
    linarith
  have hexp_mul : Real.exp ((1 / 2 : ℝ) * t ^ 2) * Real.exp (-t ^ 2) =
      Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hw := w1_le_exp t
  have h1t0 : 0 ≤ 1 + t ^ 2 := by positivity
  calc (1 + t ^ 2) * (f t - f 0) ^ 2 * w1 t
      ≤ (1 + t ^ 2) * (M + |f 0|) ^ 2 * Real.exp (-t ^ 2) := by
        calc (1 + t ^ 2) * (f t - f 0) ^ 2 * w1 t
            ≤ (1 + t ^ 2) * (f t - f 0) ^ 2 * Real.exp (-t ^ 2) :=
              mul_le_mul_of_nonneg_left hw (mul_nonneg h1t0 (sq_nonneg _))
          _ ≤ (1 + t ^ 2) * (M + |f 0|) ^ 2 * Real.exp (-t ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq h1t0)
                (le_of_lt (Real.exp_pos _))
    _ ≤ (2 * Real.exp ((1 / 2 : ℝ) * t ^ 2)) * (M + |f 0|) ^ 2 * Real.exp (-t ^ 2) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1t_exp (sq_nonneg _)) (le_of_lt (Real.exp_pos _))
    _ = (2 * (M + |f 0|) ^ 2) * (Real.exp ((1 / 2 : ℝ) * t ^ 2) * Real.exp (-t ^ 2)) := by ring
    _ = (2 * (M + |f 0|) ^ 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by rw [hexp_mul]

private lemma tail_bound_right (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) :
    ∫ t in Ioi (1 : ℝ), (1 + t ^ 2) * (f t - f 0) ^ 2 * w1 t ≤
      16 * ∫ t : ℝ, (deriv f t) ^ 2 * w1 t := by
  set E : ℝ := ∫ t : ℝ, (deriv f t) ^ 2 * w1 t
  have hderiv_cont : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hE_int : Integrable (fun t => (deriv f t) ^ 2 * w1 t) volume :=
    ((hderiv_cont.pow 2).mul w1_continuous).integrable_of_hasCompactSupport
      ((hcs.deriv.comp_left (zero_pow two_ne_zero)).mul_right)
  have hfinite : ∀ R : ℝ, 1 ≤ R →
      ∫ t in (1 : ℝ)..R, (1 + t ^ 2) * (f t - f 0) ^ 2 * w1 t ≤ 16 * E := by
    intro R hR
    let H : ℝ → ℝ := fun t => t * Real.exp (-t ^ 2) * (f t - f 0) ^ 2
    let dH : ℝ → ℝ := fun t =>
      (1 - 2 * t ^ 2) * Real.exp (-t ^ 2) * (f t - f 0) ^ 2 +
        2 * t * Real.exp (-t ^ 2) * (f t - f 0) * deriv f t
    have hH_deriv : ∀ t ∈ Set.uIcc (1 : ℝ) R, HasDerivAt H (dH t) t := by
      intro t _
      have hd1 : HasDerivAt (fun s : ℝ => s * Real.exp (-s ^ 2))
          ((1 - 2 * t ^ 2) * Real.exp (-t ^ 2)) t := by
        have he := ((hasDerivAt_pow 2 t).neg).exp
        exact ((hasDerivAt_id t).mul he).congr_deriv (by norm_num; ring)
      have hd2 : HasDerivAt (fun s : ℝ => (f s - f 0) ^ 2) (2 * (f t - f 0) * deriv f t) t := by
        have hsub : HasDerivAt (fun s : ℝ => f s - f 0) (deriv f t) t :=
          (hf.differentiable (by simp) t).hasDerivAt.sub_const _
        exact (hsub.pow 2).congr_deriv (by ring)
      exact (hd1.mul hd2).congr_deriv (by dsimp only [dH]; ring)
    have hdH_cont : Continuous dH := by
      dsimp only [dH]
      have hfcont := hf.continuous
      fun_prop
    have hftc : ∫ t in (1 : ℝ)..R, dH t = H R - H 1 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hdH_cont.intervalIntegrable 1 R)
    have hpt : ∀ t ∈ Icc (1 : ℝ) R,
        (1 / 4 : ℝ) * ((1 + t ^ 2) * (f t - f 0) ^ 2 * w1 t) ≤
          2 * ((deriv f t) ^ 2 * w1 t) - dH t := by
      intro t ht
      have ht1 : 1 ≤ t := ht.1
      have hw : w1 t = Real.exp (-t ^ 2) := w1_of_one_le (by rw [abs_of_nonneg (by linarith)]; exact ht1)
      rw [hw]
      dsimp only [dH]
      have hexp : 0 < Real.exp (-t ^ 2) := Real.exp_pos _
      have hy : 2 * t * (f t - f 0) * deriv f t ≤
          (1 / 2 : ℝ) * t ^ 2 * (f t - f 0) ^ 2 + 2 * (deriv f t) ^ 2 := by
        nlinarith [sq_nonneg (t * (f t - f 0) - 2 * deriv f t)]
      have hpoly : (1 / 4 : ℝ) * (1 + t ^ 2) ≤ (2 * t ^ 2 - 1) - (1 / 2 : ℝ) * t ^ 2 := by
        nlinarith
      have h1 : (1 / 4 : ℝ) * (1 + t ^ 2) * (f t - f 0) ^ 2 ≤
          2 * (deriv f t) ^ 2 - ((1 - 2 * t ^ 2) * (f t - f 0) ^ 2 +
            2 * t * (f t - f 0) * deriv f t) := by
        nlinarith [sq_nonneg (f t - f 0)]
      nlinarith
    have hcont_lhs : Continuous (fun t => (1 / 4 : ℝ) * ((1 + t ^ 2) * (f t - f 0) ^ 2 * w1 t)) :=
      continuous_const.mul
        (((continuous_const.add (continuous_pow 2)).mul ((hf.continuous.sub continuous_const).pow 2)).mul
          w1_continuous)
    have hcont_rhs1 : Continuous (fun t => 2 * ((deriv f t) ^ 2 * w1 t)) :=
      continuous_const.mul ((hderiv_cont.pow 2).mul w1_continuous)
    have hint_lhs : IntervalIntegrable (fun t => (1 / 4 : ℝ) * ((1 + t ^ 2) * (f t - f 0) ^ 2 * w1 t))
        volume 1 R := hcont_lhs.intervalIntegrable 1 R
    have hint_rhs : IntervalIntegrable (fun t => 2 * ((deriv f t) ^ 2 * w1 t) - dH t) volume 1 R :=
      (hcont_rhs1.sub hdH_cont).intervalIntegrable 1 R
    have hmono := intervalIntegral.integral_mono_on hR hint_lhs hint_rhs hpt
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (hcont_rhs1.intervalIntegrable 1 R) (hdH_cont.intervalIntegrable 1 R),
      intervalIntegral.integral_const_mul, hftc] at hmono
    have hE_le : ∫ t in (1 : ℝ)..R, (deriv f t) ^ 2 * w1 t ≤ E := by
      rw [intervalIntegral.integral_of_le hR]
      exact setIntegral_le_integral hE_int
        (ae_of_all _ fun t => mul_nonneg (sq_nonneg _) (w1_nonneg t))
    have hHR : 0 ≤ H R := by
      dsimp only [H]
      have : 0 ≤ R := by linarith
      positivity
    have hH1 : H 1 ≤ 2 * E := by
      dsimp only [H]
      have hb := path_bound_unit f hf hcs (by norm_num : |(1 : ℝ)| ≤ 1)
      have hcancel : Real.exp (-1 ^ 2) * (2 * Real.exp 1) = 2 := by
        rw [show (-1 ^ 2 : ℝ) = -1 by norm_num]
        calc Real.exp (-1) * (2 * Real.exp 1) = 2 * (Real.exp (-1) * Real.exp 1) := by ring
          _ = 2 * Real.exp (-1 + 1) := by rw [← Real.exp_add]
          _ = 2 := by simp
      have hexp0 : 0 ≤ Real.exp (-1 ^ 2) := le_of_lt (Real.exp_pos _)
      calc 1 * Real.exp (-1 ^ 2) * (f 1 - f 0) ^ 2
          = Real.exp (-1 ^ 2) * (f 1 - f 0) ^ 2 := by ring
        _ ≤ Real.exp (-1 ^ 2) * (2 * Real.exp 1 * E) := mul_le_mul_of_nonneg_left hb hexp0
        _ = (Real.exp (-1 ^ 2) * (2 * Real.exp 1)) * E := by ring
        _ = 2 * E := by rw [hcancel]
    linarith
  have htend : Tendsto (fun R : ℝ => ∫ t in (1 : ℝ)..R, (1 + t ^ 2) * (f t - f 0) ^ 2 * w1 t)
      atTop (𝓝 (∫ t in Ioi (1 : ℝ), (1 + t ^ 2) * (f t - f 0) ^ 2 * w1 t)) :=
    intervalIntegral_tendsto_integral_Ioi 1 (integrable_weighted_diff_sq f hf hcs).integrableOn
      tendsto_id
  refine le_of_tendsto htend ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
  exact hfinite R hR

private lemma anchor_bound (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) :
    ∫ t : ℝ, (1 + t ^ 2) * (f t - f 0) ^ 2 * w1 t ≤ 60 * ∫ t : ℝ, (deriv f t) ^ 2 * w1 t := by
  set E : ℝ := ∫ t : ℝ, (deriv f t) ^ 2 * w1 t
  set Φ : ℝ → ℝ := fun t => (1 + t ^ 2) * (f t - f 0) ^ 2 * w1 t
  have hΦ_int : Integrable Φ volume := integrable_weighted_diff_sq f hf hcs
  have hright : ∫ t in Ioi (1 : ℝ), Φ t ≤ 16 * E := tail_bound_right f hf hcs
  have hleft : ∫ t in Iio (-1 : ℝ), Φ t ≤ 16 * E := by
    let g : ℝ → ℝ := fun s => f (-s)
    have hg : ContDiff ℝ ∞ g := hf.comp contDiff_neg
    have hgcs : HasCompactSupport g := hcs.comp_homeomorph (Homeomorph.neg ℝ)
    have hr := tail_bound_right g hg hgcs
    rw [energy_even f hf] at hr
    have hneg_eq : ∫ t in Ioi (1 : ℝ), (1 + t ^ 2) * (g t - g 0) ^ 2 * w1 t =
        ∫ t in Iio (-1 : ℝ), Φ t := by
      have h1 : ∫ t : ℝ, (Iio (-1 : ℝ)).indicator Φ t =
          ∫ t : ℝ, (Iio (-1 : ℝ)).indicator Φ (-t) := (integral_comp_neg_real _).symm
      have hind : (fun t : ℝ => (Iio (-1 : ℝ)).indicator Φ (-t)) =
          (Ioi (1 : ℝ)).indicator (fun t => (1 + t ^ 2) * (g t - g 0) ^ 2 * w1 t) := by
        funext t
        by_cases ht : 1 < t
        · have hnt : -t < -1 := by linarith
          simp [Set.indicator, ht, hnt, Φ, g, w1_even]
        · have hnt : ¬ (-t < -1) := by linarith
          simp [Set.indicator, ht, hnt]
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi, ← hind]
      exact h1.symm
    linarith
  have hmid : ∫ t in Icc (-1 : ℝ) 1, Φ t ≤ 24 * E := by
    have hE0 : 0 ≤ E := integral_nonneg fun t => mul_nonneg (sq_nonneg _) (w1_nonneg t)
    have hmono : ∫ t in Icc (-1 : ℝ) 1, Φ t ≤ ∫ _t in Icc (-1 : ℝ) 1, (4 * Real.exp 1 * E) := by
      refine setIntegral_mono_on hΦ_int.integrableOn (integrableOn_const (by simp))
        measurableSet_Icc fun t ht => ?_
      have habs : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
      have hb := path_bound_unit f hf hcs habs
      have hw1 : w1 t ≤ 1 := le_trans (w1_le_exp t) (Real.exp_le_one_iff.mpr (by nlinarith))
      have h1t : 1 + t ^ 2 ≤ 2 := by nlinarith [ht.1, ht.2]
      have h1t0 : 0 ≤ 1 + t ^ 2 := by positivity
      calc (1 + t ^ 2) * (f t - f 0) ^ 2 * w1 t
          ≤ (1 + t ^ 2) * (f t - f 0) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hw1 (mul_nonneg h1t0 (sq_nonneg _))
        _ = (1 + t ^ 2) * (f t - f 0) ^ 2 := mul_one _
        _ ≤ 2 * (2 * Real.exp 1 * E) :=
            mul_le_mul h1t hb (sq_nonneg _) (by positivity)
        _ = 4 * Real.exp 1 * E := by ring
    have hconst : ∫ _t in Icc (-1 : ℝ) 1, (4 * Real.exp 1 * E) = 8 * Real.exp 1 * E := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc]
      norm_num
      ring
    have he3 : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    nlinarith
  have hsplit : ∫ t : ℝ, Φ t =
      (∫ t in Iio (-1 : ℝ), Φ t) + (∫ t in Icc (-1 : ℝ) 1, Φ t) + (∫ t in Ioi (1 : ℝ), Φ t) := by
    have hu1 : Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1 = Iic (1 : ℝ) := by
      ext t; simp only [mem_union, mem_Iio, mem_Icc, mem_Iic]; constructor <;> intro h
      · rcases h with h | ⟨_, h⟩ <;> linarith
      · by_cases h1 : t < -1
        · exact Or.inl h1
        · exact Or.inr ⟨by linarith, h⟩
    have hd1 : Disjoint (Iio (-1 : ℝ)) (Icc (-1 : ℝ) 1) := by
      rw [Set.disjoint_left]; intro t h1 h2
      have h1' : t < -1 := h1
      have h2' : -1 ≤ t := h2.1
      linarith
    have hu2 : Iic (1 : ℝ) ∪ Ioi (1 : ℝ) = univ := Iic_union_Ioi
    have hd2 : Disjoint (Iic (1 : ℝ)) (Ioi (1 : ℝ)) := Iic_disjoint_Ioi le_rfl
    rw [← setIntegral_univ, ← hu2,
      setIntegral_union hd2 measurableSet_Ioi hΦ_int.integrableOn hΦ_int.integrableOn,
      ← hu1, setIntegral_union hd1 measurableSet_Icc hΦ_int.integrableOn hΦ_int.integrableOn]
  have hE0 : 0 ≤ E := integral_nonneg fun t => mul_nonneg (sq_nonneg _) (w1_nonneg t)
  linarith

private lemma bregman_nonneg {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c) :
    0 ≤ u * Real.log u - c * Real.log c - (1 + Real.log c) * (u - c) := by
  by_cases hu0 : u = 0
  · subst hu0; simp; linarith
  · have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hlog : Real.log (c / u) ≤ c / u - 1 := Real.log_le_sub_one_of_pos (div_pos hc hupos)
    rw [Real.log_div (ne_of_gt hc) (ne_of_gt hupos)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hupos)
    have hrew : u * (c / u - 1) = c - u := by field_simp [ne_of_gt hupos]
    linarith

private lemma bregman_le_small {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s ^ 2 * Real.log (s ^ 2) - s ^ 2 + 1 ≤ 2 * (s - 1) ^ 2 := by
  by_cases h0 : s = 0
  · subst h0; norm_num
  · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h0)
    let h : ℝ → ℝ := fun t => 3 * t ^ 2 - 4 * t + 1 - 2 * t ^ 2 * Real.log t
    have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (4 * (t - 1 - t * Real.log t)) t := by
      intro t ht
      have htpos : 0 < t := ht
      have h1 : HasDerivAt (fun x : ℝ => 3 * x ^ 2 - 4 * x + 1) (6 * t - 4) t :=
        ((((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_id t).const_mul 4)).add_const 1).congr_deriv
          (by ring)
      have h2 : HasDerivAt (fun x : ℝ => 2 * x ^ 2 * Real.log x)
          (4 * t * Real.log t + 2 * t) t := by
        have ha : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * t) t :=
          ((hasDerivAt_pow 2 t).const_mul 2).congr_deriv (by ring)
        have hb : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (ne_of_gt htpos)
        exact (ha.mul hb).congr_deriv (by field_simp [ne_of_gt htpos])
      exact (h1.sub h2).congr_deriv (by ring)
    have hanti : AntitoneOn h (Ioc (0 : ℝ) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
      · exact ContinuousOn.sub
          (by fun_prop : ContinuousOn (fun x : ℝ => 3 * x ^ 2 - 4 * x + 1) _)
          ((by fun_prop : ContinuousOn (fun x : ℝ => 2 * x ^ 2) _).mul
            (Real.continuousOn_log.mono fun x hx => ne_of_gt hx.1))
      · intro t ht
        exact (hderiv t (interior_subset ht).1).differentiableAt.differentiableWithinAt
      · intro t ht
        have htpos : 0 < t := (interior_subset ht).1
        rw [(hderiv t htpos).deriv]
        have hlog : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr htpos)
        rw [Real.log_inv] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt htpos)
        have hrew : t * (t⁻¹ - 1) = 1 - t := by field_simp [ne_of_gt htpos]
        linarith
    have hge : h 1 ≤ h s := hanti ⟨hspos, hs1⟩ ⟨zero_lt_one, le_rfl⟩ hs1
    have h1 : h 1 = 0 := by dsimp only [h]; norm_num
    have hlog2 : Real.log (s ^ 2) = 2 * Real.log s := by
      rw [Real.log_pow]; norm_num
    rw [hlog2]
    dsimp only [h] at hge h1
    linarith

private lemma bregman_le_large {s : ℝ} (hs1 : 1 ≤ s) :
    s ^ 2 * Real.log (s ^ 2) - s ^ 2 + 1 ≤ 4 * (s - 1) ^ 2 * (1 + Real.log (s ^ 2)) := by
  have hlog2 : Real.log (s ^ 2) = 2 * Real.log s := by
    rw [Real.log_pow]; norm_num
  have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1
  by_cases hs2 : s ≤ 2
  · let k : ℝ → ℝ := fun t => 5 * t ^ 2 - 8 * t + 3 - 2 * t ^ 2 * Real.log t
    have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt k (4 * (2 * t - 2 - t * Real.log t)) t := by
      intro t ht
      have htpos : 0 < t := ht
      have h1 : HasDerivAt (fun x : ℝ => 5 * x ^ 2 - 8 * x + 3) (10 * t - 8) t :=
        ((((hasDerivAt_pow 2 t).const_mul 5).sub ((hasDerivAt_id t).const_mul 8)).add_const 3).congr_deriv
          (by ring)
      have h2 : HasDerivAt (fun x : ℝ => 2 * x ^ 2 * Real.log x)
          (4 * t * Real.log t + 2 * t) t := by
        have ha : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * t) t :=
          ((hasDerivAt_pow 2 t).const_mul 2).congr_deriv (by ring)
        have hb : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (ne_of_gt htpos)
        exact (ha.mul hb).congr_deriv (by field_simp [ne_of_gt htpos])
      exact (h1.sub h2).congr_deriv (by ring)
    have hmono : MonotoneOn k (Icc (1 : ℝ) 2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 2) ?_ ?_ ?_
      · exact ContinuousOn.sub
          (by fun_prop : ContinuousOn (fun x : ℝ => 5 * x ^ 2 - 8 * x + 3) _)
          ((by fun_prop : ContinuousOn (fun x : ℝ => 2 * x ^ 2) _).mul
            (Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)))
      · intro t ht
        have ht' := interior_subset ht
        exact (hderiv t (lt_of_lt_of_le zero_lt_one ht'.1)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht'.1
        rw [(hderiv t htpos).deriv]
        have hlt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos htpos
        have hmul : t * Real.log t ≤ t * (t - 1) := mul_le_mul_of_nonneg_left hlt (le_of_lt htpos)
        nlinarith [ht'.1, ht'.2]
    have hge : k 1 ≤ k s := hmono ⟨le_rfl, by norm_num⟩ ⟨hs1, hs2⟩ hs1
    have hk1 : k 1 = 0 := by dsimp only [k]; norm_num
    rw [hlog2]
    dsimp only [k] at hge hk1
    have hextra : 0 ≤ 4 * (s - 1) ^ 2 * (2 * Real.log s) := by positivity
    linarith
  · push Not at hs2
    rw [hlog2]
    have hs_le : s ≤ 2 * (s - 1) := by linarith
    have hsq : s ^ 2 ≤ 4 * (s - 1) ^ 2 := by nlinarith
    have h1 : 2 * s ^ 2 * Real.log s ≤ 8 * (s - 1) ^ 2 * Real.log s := by nlinarith
    nlinarith

private lemma bregman_pt_bound {x a E t : ℝ} (hEpos : 0 < E)
    (hpath : (x - a) ^ 2 ≤ 8 * Real.exp (2 * t ^ 2) * E) :
    let c := a ^ 2 + E
    x ^ 2 * Real.log (x ^ 2) - c * Real.log c - (1 + Real.log c) * (x ^ 2 - c) ≤
      20 * (1 + t ^ 2) * (x - a) ^ 2 + 4 * E := by
  set c : ℝ := a ^ 2 + E
  have hcpos : 0 < c := by positivity
  set s : ℝ := |x| / Real.sqrt c
  have hsqrtc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hcpos
  have hs0 : 0 ≤ s := div_nonneg (abs_nonneg _) (le_of_lt hsqrtc_pos)
  have hx_sq : x ^ 2 = c * s ^ 2 := by
    dsimp only [s]
    rw [div_pow, sq_abs, Real.sq_sqrt (le_of_lt hcpos)]
    field_simp [ne_of_gt hcpos]
  have hB_eq : x ^ 2 * Real.log (x ^ 2) - c * Real.log c - (1 + Real.log c) * (x ^ 2 - c) =
      c * (s ^ 2 * Real.log (s ^ 2) - s ^ 2 + 1) := by
    by_cases hs_zero : s = 0
    · have hx0 : x = 0 := by
        rcases div_eq_zero_iff.mp hs_zero with h | h
        · exact abs_eq_zero.mp h
        · exact absurd h (ne_of_gt hsqrtc_pos)
      rw [hx0, hs_zero]; simp; ring
    · have hs2_pos : 0 < s ^ 2 := sq_pos_of_ne_zero hs_zero
      rw [hx_sq, Real.log_mul (ne_of_gt hcpos) (ne_of_gt hs2_pos)]
      ring
  have hdiff_s : c * (s - 1) ^ 2 = (|x| - Real.sqrt c) ^ 2 := by
    dsimp only [s]
    have hsq : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt (le_of_lt hcpos)
    calc c * (|x| / Real.sqrt c - 1) ^ 2
        = (Real.sqrt c) ^ 2 * (|x| / Real.sqrt c - 1) ^ 2 := by rw [hsq]
      _ = (|x| - Real.sqrt c) ^ 2 := by field_simp [ne_of_gt hsqrtc_pos]
  dsimp only
  rw [hB_eq]
  by_cases hs1 : s ≤ 1
  · have h1 := bregman_le_small hs0 hs1
    have h2 : c * (s ^ 2 * Real.log (s ^ 2) - s ^ 2 + 1) ≤ 2 * (|x| - Real.sqrt c) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hcpos)
      linarith
    have hsqrt_le : Real.sqrt c ≤ |a| + Real.sqrt E := by
      have : c ≤ (|a| + Real.sqrt E) ^ 2 := by
        dsimp only [c]
        have hEsq : (Real.sqrt E) ^ 2 = E := Real.sq_sqrt (le_of_lt hEpos)
        have hab : 0 ≤ |a| * Real.sqrt E := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
        nlinarith [sq_abs a]
      calc Real.sqrt c ≤ Real.sqrt ((|a| + Real.sqrt E) ^ 2) := Real.sqrt_le_sqrt this
        _ = |a| + Real.sqrt E := Real.sqrt_sq (by positivity)
    have hsqrt_ge : |a| ≤ Real.sqrt c := by
      rw [← Real.sqrt_sq (abs_nonneg a), sq_abs]
      exact Real.sqrt_le_sqrt (by dsimp only [c]; linarith)
    have hgap : (Real.sqrt c - |a|) ^ 2 ≤ E := by
      have h0 : 0 ≤ Real.sqrt c - |a| := by linarith
      have h1' : Real.sqrt c - |a| ≤ Real.sqrt E := by linarith
      calc (Real.sqrt c - |a|) ^ 2 ≤ (Real.sqrt E) ^ 2 := pow_le_pow_left₀ h0 h1' 2
        _ = E := Real.sq_sqrt (le_of_lt hEpos)
    have htri : (|x| - Real.sqrt c) ^ 2 ≤ 2 * (x - a) ^ 2 + 2 * E := by
      have ha : (|x| - |a|) ^ 2 ≤ (x - a) ^ 2 := by
        rw [← sq_abs (|x| - |a|), ← sq_abs (x - a)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) 2
      have hsq2 : 0 ≤ ((|x| - |a|) + (Real.sqrt c - |a|)) ^ 2 := sq_nonneg _
      have hexp : (|x| - Real.sqrt c) ^ 2 + ((|x| - |a|) + (Real.sqrt c - |a|)) ^ 2 =
          2 * (|x| - |a|) ^ 2 + 2 * (Real.sqrt c - |a|) ^ 2 := by ring
      linarith
    have hpos_t : 0 ≤ 20 * t ^ 2 * (x - a) ^ 2 := by positivity
    have hpos_x : 0 ≤ 16 * (x - a) ^ 2 := by positivity
    linarith
  · push Not at hs1
    have h1 := bregman_le_large (le_of_lt hs1)
    have h2 : c * (s ^ 2 * Real.log (s ^ 2) - s ^ 2 + 1) ≤
        4 * (|x| - Real.sqrt c) ^ 2 * (1 + Real.log (s ^ 2)) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hcpos)
      calc c * (s ^ 2 * Real.log (s ^ 2) - s ^ 2 + 1)
          ≤ c * (4 * (s - 1) ^ 2 * (1 + Real.log (s ^ 2))) := hmul
        _ = 4 * (c * (s - 1) ^ 2) * (1 + Real.log (s ^ 2)) := by ring
        _ = 4 * (|x| - Real.sqrt c) ^ 2 * (1 + Real.log (s ^ 2)) := by rw [hdiff_s]
    have hsqrt_ge : |a| ≤ Real.sqrt c := by
      rw [← Real.sqrt_sq (abs_nonneg a), sq_abs]
      exact Real.sqrt_le_sqrt (by dsimp only [c]; linarith)
    have hx_gt : Real.sqrt c < |x| := by rwa [one_lt_div hsqrtc_pos] at hs1
    have hdiff_le : (|x| - Real.sqrt c) ^ 2 ≤ (x - a) ^ 2 := by
      have h0 : 0 ≤ |x| - Real.sqrt c := by linarith
      have h1' : |x| - Real.sqrt c ≤ |x - a| := by
        calc |x| - Real.sqrt c ≤ |x| - |a| := by linarith
          _ ≤ |(|x| - |a|)| := le_abs_self _
          _ ≤ |x - a| := abs_abs_sub_abs_le_abs_sub _ _
      calc (|x| - Real.sqrt c) ^ 2 ≤ |x - a| ^ 2 := pow_le_pow_left₀ h0 h1' 2
        _ = (x - a) ^ 2 := sq_abs _
    have hexp_ge1 : 1 ≤ Real.exp (2 * t ^ 2) := Real.one_le_exp (by positivity)
    have hs2_le : s ^ 2 ≤ 16 * Real.exp (2 * t ^ 2) := by
      have h2sq : x ^ 2 ≤ 2 * a ^ 2 + 2 * (x - a) ^ 2 := by
        have : 0 ≤ (x - 2 * a) ^ 2 := sq_nonneg _
        linarith
      have h2a : 2 * a ^ 2 ≤ 16 * Real.exp (2 * t ^ 2) * a ^ 2 := by
        have h16 : 2 ≤ 16 * Real.exp (2 * t ^ 2) := by linarith
        exact mul_le_mul_of_nonneg_right h16 (sq_nonneg a)
      have hf_le : x ^ 2 ≤ 16 * Real.exp (2 * t ^ 2) * c := by
        dsimp only [c]; linarith
      rw [hx_sq] at hf_le
      exact (mul_le_mul_iff_right₀ hcpos).mp (by linarith)
    have hlog_le : Real.log (s ^ 2) ≤ 4 * (1 + t ^ 2) := by
      have hs2_pos : 0 < s ^ 2 := by positivity
      have hlog16 : Real.log 16 ≤ 4 := by
        have h16 : (16 : ℝ) ≤ Real.exp 4 := by
          have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (16 : ℝ) = 2 ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he2 4
            _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        calc Real.log 16 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h16
          _ = 4 := Real.log_exp 4
      calc Real.log (s ^ 2) ≤ Real.log (16 * Real.exp (2 * t ^ 2)) :=
            Real.log_le_log hs2_pos hs2_le
        _ = Real.log 16 + 2 * t ^ 2 := by
            rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
        _ ≤ 4 * (1 + t ^ 2) := by linarith [sq_nonneg t]
    have h1_le_s2 : 1 ≤ s ^ 2 := by
      have : 1 ≤ s := le_of_lt hs1
      calc (1 : ℝ) = 1 ^ 2 := by norm_num
        _ ≤ s ^ 2 := pow_le_pow_left₀ zero_le_one this 2
    have hlog_nn : 0 ≤ Real.log (s ^ 2) := Real.log_nonneg h1_le_s2
    have hprod1 : 4 * (|x| - Real.sqrt c) ^ 2 * (1 + Real.log (s ^ 2)) ≤
        4 * (x - a) ^ 2 * (1 + 4 * (1 + t ^ 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hdiff_le (by norm_num))
        (by linarith) (by linarith) (by positivity)
    have hprod2 : 4 * (x - a) ^ 2 * (1 + 4 * (1 + t ^ 2)) ≤
        20 * (1 + t ^ 2) * (x - a) ^ 2 + 4 * E := by
      have : 0 ≤ 4 * t ^ 2 * (x - a) ^ 2 := by positivity
      linarith
    linarith

private lemma base_lsi_1d (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) :
    let Z := ∫ t : ℝ, w1 t
    let m := Z⁻¹ * ∫ t : ℝ, (f t) ^ 2 * w1 t
    (Z⁻¹ * ∫ t : ℝ, (f t) ^ 2 * Real.log ((f t) ^ 2) * w1 t) - m * Real.log m ≤
      1208 * (Z⁻¹ * ∫ t : ℝ, (deriv f t) ^ 2 * w1 t) := by
  set Z : ℝ := ∫ t : ℝ, w1 t with hZ_def
  set E : ℝ := ∫ t : ℝ, (deriv f t) ^ 2 * w1 t with hE_def
  set m : ℝ := Z⁻¹ * ∫ t : ℝ, (f t) ^ 2 * w1 t with hm_def
  have hZpos : 0 < Z := Z1_pos
  have hZle2 : Z ≤ 2 := Z1_le_two
  have hE0 : 0 ≤ E := integral_nonneg fun t => mul_nonneg (sq_nonneg _) (w1_nonneg t)
  have hm0 : 0 ≤ m := mul_nonneg (inv_nonneg.mpr (le_of_lt hZpos))
    (integral_nonneg fun t => mul_nonneg (sq_nonneg _) (w1_nonneg t))
  by_cases hE : E = 0
  · have hconst : ∀ t : ℝ, f t = f 0 := fun t => by
      have h0 := path_bound_all f hf hcs t
      have h0' : (f t - f 0) ^ 2 ≤ 0 := by
        rw [← hE_def, hE, mul_zero] at h0
        exact h0
      have hsq : (f t - f 0) ^ 2 = 0 := le_antisymm h0' (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp hsq]
    have hm_eq : m = (f 0) ^ 2 := by
      have hfn : (fun t : ℝ => (f t) ^ 2 * w1 t) = fun t => (f 0) ^ 2 * w1 t :=
        funext fun t => by rw [hconst t]
      rw [hm_def, hfn, integral_const_mul, ← hZ_def]
      field_simp [ne_of_gt hZpos]
    have hlhs : Z⁻¹ * ∫ t : ℝ, (f t) ^ 2 * Real.log ((f t) ^ 2) * w1 t =
        (f 0) ^ 2 * Real.log ((f 0) ^ 2) := by
      have hfn : (fun t : ℝ => (f t) ^ 2 * Real.log ((f t) ^ 2) * w1 t) =
          fun t => ((f 0) ^ 2 * Real.log ((f 0) ^ 2)) * w1 t :=
        funext fun t => by rw [hconst t]
      rw [hfn, integral_const_mul, ← hZ_def]
      field_simp [ne_of_gt hZpos]
    dsimp only
    rw [← hm_def, hlhs, hm_eq, hE, mul_zero, mul_zero, sub_self]
  · have hEpos : 0 < E := lt_of_le_of_ne hE0 (Ne.symm hE)
    set c : ℝ := (f 0) ^ 2 + E
    have hcpos : 0 < c := by positivity
    have hbm := bregman_nonneg hm0 hcpos
    have hf2_int : Integrable (fun t => (f t) ^ 2 * w1 t) volume :=
      ((hf.continuous.pow 2).mul w1_continuous).integrable_of_hasCompactSupport
        ((hcs.comp_left (zero_pow two_ne_zero)).mul_right)
    have hlog_cont : Continuous (fun t => (f t) ^ 2 * Real.log ((f t) ^ 2)) :=
      (Real.continuous_mul_log).comp (hf.continuous.pow 2)
    have hlog_cs : HasCompactSupport (fun t => (f t) ^ 2 * Real.log ((f t) ^ 2)) := by
      refine hcs.mono fun t ht => ?_
      contrapose! ht
      simp [ht]
    have hfl_int : Integrable (fun t => (f t) ^ 2 * Real.log ((f t) ^ 2) * w1 t) volume :=
      (hlog_cont.mul w1_continuous).integrable_of_hasCompactSupport hlog_cs.mul_right
    let B : ℝ → ℝ := fun t =>
      (f t) ^ 2 * Real.log ((f t) ^ 2) - c * Real.log c - (1 + Real.log c) * ((f t) ^ 2 - c)
    have hB_int : Integrable (fun t => B t * w1 t) volume := by
      have hrew : (fun t => B t * w1 t) =
          (fun t => (f t) ^ 2 * Real.log ((f t) ^ 2) * w1 t -
            (1 + Real.log c) * ((f t) ^ 2 * w1 t) +
            c * w1 t) := by
        funext t; dsimp only [B]; ring
      rw [hrew]
      exact (hfl_int.sub (hf2_int.const_mul _)).add (integrable_w1.const_mul _)
    have hB_integral : Z⁻¹ * ∫ t : ℝ, B t * w1 t =
        (Z⁻¹ * ∫ t : ℝ, (f t) ^ 2 * Real.log ((f t) ^ 2) * w1 t) -
          c * Real.log c - (1 + Real.log c) * (m - c) := by
      have hrew : (fun t => B t * w1 t) =
          (fun t => (f t) ^ 2 * Real.log ((f t) ^ 2) * w1 t -
            (1 + Real.log c) * ((f t) ^ 2 * w1 t) +
            c * w1 t) := by
        funext t; dsimp only [B]; ring
      have hsub_int : Integrable (fun t : ℝ =>
          (f t) ^ 2 * Real.log ((f t) ^ 2) * w1 t - (1 + Real.log c) * ((f t) ^ 2 * w1 t)) volume :=
        hfl_int.sub (hf2_int.const_mul _)
      have hI1 : ∫ t : ℝ, (1 + Real.log c) * ((f t) ^ 2 * w1 t) =
          (1 + Real.log c) * ∫ t : ℝ, (f t) ^ 2 * w1 t := integral_const_mul _ _
      have hI2 : ∫ t : ℝ, c * w1 t = c * Z := by
        rw [integral_const_mul, ← hZ_def]
      rw [hrew, integral_add hsub_int (integrable_w1.const_mul _),
        integral_sub hfl_int (hf2_int.const_mul _), hI1, hI2, hm_def]
      field_simp [ne_of_gt hZpos]
      ring
    have hB_pt : ∀ t : ℝ, B t ≤ 20 * (1 + t ^ 2) * (f t - f 0) ^ 2 + 4 * E := fun t =>
      bregman_pt_bound hEpos (path_bound_all f hf hcs t)
    have hrhs_int : Integrable (fun t => (20 * (1 + t ^ 2) * (f t - f 0) ^ 2 + 4 * E) * w1 t)
        volume := by
      have hrew : (fun t => (20 * (1 + t ^ 2) * (f t - f 0) ^ 2 + 4 * E) * w1 t) =
          (fun t => 20 * ((1 + t ^ 2) * (f t - f 0) ^ 2 * w1 t) + (4 * E) * w1 t) := by
        funext t; ring
      rw [hrew]
      exact ((integrable_weighted_diff_sq f hf hcs).const_mul 20).add (integrable_w1.const_mul _)
    have hint_le : ∫ t : ℝ, B t * w1 t ≤
        ∫ t : ℝ, (20 * (1 + t ^ 2) * (f t - f 0) ^ 2 + 4 * E) * w1 t :=
      integral_mono hB_int hrhs_int fun t =>
        mul_le_mul_of_nonneg_right (hB_pt t) (w1_nonneg t)
    have hrhs_eval : ∫ t : ℝ, (20 * (1 + t ^ 2) * (f t - f 0) ^ 2 + 4 * E) * w1 t =
        20 * (∫ t : ℝ, (1 + t ^ 2) * (f t - f 0) ^ 2 * w1 t) + 4 * E * Z := by
      have hrew : (fun t => (20 * (1 + t ^ 2) * (f t - f 0) ^ 2 + 4 * E) * w1 t) =
          (fun t => 20 * ((1 + t ^ 2) * (f t - f 0) ^ 2 * w1 t) + (4 * E) * w1 t) := by
        funext t; ring
      rw [hrew, integral_add ((integrable_weighted_diff_sq f hf hcs).const_mul 20)
        (integrable_w1.const_mul _), integral_const_mul, integral_const_mul, ← hZ_def]
    have hanc : ∫ t : ℝ, (1 + t ^ 2) * (f t - f 0) ^ 2 * w1 t ≤ 60 * E := anchor_bound f hf hcs
    have h4EZ : 4 * E * Z ≤ 8 * E := by nlinarith
    have h1 : ∫ t : ℝ, B t * w1 t ≤ 1208 * E := by
      rw [hrhs_eval] at hint_le
      linarith
    have h2 : Z⁻¹ * ∫ t : ℝ, B t * w1 t ≤ 1208 * (Z⁻¹ * E) := by
      have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hZpos))
      linarith
    dsimp only
    rw [← hm_def]
    linarith

private lemma base_lsi :
    OMA.S_mo_421637.logSobolev (OMA.S_mo_421637.gibbs Vspace 1) (1 / 604) := by
  intro g hg hcs
  let f : ℝ → ℝ := fun t => g (coordEquiv.symm t)
  have hf : ContDiff ℝ ∞ f := hg.comp coordEquiv.symm.toContinuousLinearEquiv.contDiff
  have hfcs : HasCompactSupport f := hcs.comp_homeomorph coordEquiv.symm.toHomeomorph
  have hg_eq : ∀ x, g x = f (coordEquiv x) := fun x => by simp [f]
  have h1 := integral_gibbs_eq_1d (a := 1) (by simpa using exp_neg_V1_ae)
    w1_continuous.measurable w1_nonneg Z1_pos (fun t => (f t) ^ 2)
  have h2 := integral_gibbs_eq_1d (a := 1) (by simpa using exp_neg_V1_ae)
    w1_continuous.measurable w1_nonneg Z1_pos
    (fun t => (f t) ^ 2 * Real.log ((f t) ^ 2))
  have h3 := integral_gibbs_eq_1d (a := 1) (by simpa using exp_neg_V1_ae)
    w1_continuous.measurable w1_nonneg Z1_pos (fun t => (deriv f t) ^ 2)
  have hfderiv : (fun x => ‖fderiv ℝ g x‖ ^ 2) =
      (fun x => (deriv f (coordEquiv x)) ^ 2) := by
    funext x
    have hg' : g = fun y => f (coordEquiv y) := funext hg_eq
    rw [hg', norm_fderiv_comp_coordEquiv f (hf.differentiable (by simp)) x, sq_abs]
  dsimp only
  simp_rw [hg_eq]
  rw [hfderiv]
  rw [h1, h2, h3]
  have hbase := base_lsi_1d f hf hfcs
  dsimp only at hbase
  have hrate : (2 : ℝ) / (1 / 604) = 1208 := by norm_num
  rw [hrate]
  exact hbase

/-! ## Section 4: Failure of LSI at `a = 4` -/

private noncomputable def cutoff (k : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((k + 2 : ℝ) * t) * Real.smoothTransition ((k + 2 : ℝ) - t)

private lemma cutoff_contDiff (k : ℕ) : ContDiff ℝ ∞ (cutoff k) := by
  unfold cutoff
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => (k + 2 : ℝ) * t) := contDiff_const.mul contDiff_id
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => (k + 2 : ℝ) - t) := contDiff_const.sub contDiff_id
  exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)

private lemma cutoff_hasCompactSupport (k : ℕ) : HasCompactSupport (cutoff k) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := k + 2)) ?_
  intro t ht
  simp only [Function.mem_support, cutoff, ne_eq, mul_eq_zero, not_or] at ht
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hk : (0 : ℝ) < (k + 2 : ℝ) := by positivity
    have hle : (k + 2 : ℝ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hk) (le_of_lt hlt)
    exact ht.1 (Real.smoothTransition.zero_of_nonpos hle)
  · by_contra hgt
    push Not at hgt
    have hle : (k + 2 : ℝ) - t ≤ 0 := by linarith
    exact ht.2 (Real.smoothTransition.zero_of_nonpos hle)

private lemma cutoff_nonneg (k : ℕ) (t : ℝ) : 0 ≤ cutoff k t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma cutoff_le_one (k : ℕ) (t : ℝ) : cutoff k t ≤ 1 := by
  unfold cutoff
  have h1 := Real.smoothTransition.le_one ((k + 2 : ℝ) * t)
  have h2 := Real.smoothTransition.le_one ((k + 2 : ℝ) - t)
  have h01 := Real.smoothTransition.nonneg ((k + 2 : ℝ) * t)
  have h02 := Real.smoothTransition.nonneg ((k + 2 : ℝ) - t)
  nlinarith

private lemma cutoff_tendsto_ind (t : ℝ) :
    Tendsto (fun k : ℕ => cutoff k t) atTop (𝓝 (if 0 < t then (1 : ℝ) else 0)) := by
  by_cases ht : 0 < t
  · rw [if_pos ht]
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / t)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (max N₁ N₂)] with k hk
    have hk1 : 1 ≤ (k + 2 : ℝ) * t := by
      have h1 : 1 / t < (k : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast le_trans (le_max_left _ _) hk)
      have h2 : 1 < (k : ℝ) * t := (div_lt_iff₀ ht).mp h1
      nlinarith
    have hk2 : 1 ≤ (k + 2 : ℝ) - t := by
      have h1 : t < (k : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast le_trans (le_max_right _ _) hk)
      linarith
    simp [cutoff, Real.smoothTransition.one_of_one_le hk1, Real.smoothTransition.one_of_one_le hk2]
  · rw [if_neg ht]
    push Not at ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards with k
    have hk : (k + 2 : ℝ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) ht
    simp [cutoff, Real.smoothTransition.zero_of_nonpos hk]

private lemma half_Z4 : ∫ t in Ioi (0 : ℝ), (w1 t) ^ 4 = (1 / 2 : ℝ) * ∫ t : ℝ, (w1 t) ^ 4 := by
  have hneg : ∫ t in Iio (0 : ℝ), (w1 t) ^ 4 = ∫ t in Ioi (0 : ℝ), (w1 t) ^ 4 := by
    have h1 : ∫ t : ℝ, (Iio (0 : ℝ)).indicator (fun s => (w1 s) ^ 4) t =
        ∫ t : ℝ, (Iio (0 : ℝ)).indicator (fun s => (w1 s) ^ 4) (-t) :=
      (integral_comp_neg_real _).symm
    have hind : (fun t : ℝ => (Iio (0 : ℝ)).indicator (fun s => (w1 s) ^ 4) (-t)) =
        (Ioi (0 : ℝ)).indicator (fun s => (w1 s) ^ 4) := by
      funext t
      by_cases ht : 0 < t
      · simp [Set.indicator_of_mem, ht, w1_even]
      · simp [Set.indicator_of_notMem, ht]
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi, ← hind]
    exact h1
  have hsplit : ∫ t : ℝ, (w1 t) ^ 4 =
      (∫ t in Iio (0 : ℝ), (w1 t) ^ 4) + ∫ t in Ioi (0 : ℝ), (w1 t) ^ 4 := by
    have hu : Iio (0 : ℝ) ∪ Ioi (0 : ℝ) = ({0} : Set ℝ)ᶜ := by
      ext t
      simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
      constructor
      · rintro (h | h) <;> linarith
      · exact lt_or_gt_of_ne
    have hd : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) := by
      rw [Set.disjoint_left]; intro t h1 h2
      have h1' : t < 0 := h1
      have h2' : 0 < t := h2
      linarith
    have hcompl : ∫ t in ({0} : Set ℝ)ᶜ, (w1 t) ^ 4 = ∫ t : ℝ, (w1 t) ^ 4 := by
      have hrest : volume.restrict ({0} : Set ℝ)ᶜ = volume :=
        Measure.restrict_eq_self_of_ae_mem ae_ne_zero_real
      rw [hrest]
    rw [← hcompl, ← hu,
      setIntegral_union hd measurableSet_Ioi integrable_w1_pow4.integrableOn integrable_w1_pow4.integrableOn]
  linarith

private lemma smoothTransition_contDiff_top : ContDiff ℝ ∞ Real.smoothTransition :=
  Real.smoothTransition.contDiff

private lemma deriv_smoothTransition_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    smoothTransition_contDiff_top.continuous_deriv (by simp)
  obtain ⟨x0, _, hx0⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont.abs.continuousOn
  refine ⟨|deriv Real.smoothTransition x0|, abs_nonneg _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact hx0 hx
  · have hzero : deriv Real.smoothTransition x = 0 := by
      simp only [mem_Icc, not_and_or, not_le] at hx
      rcases hx with hlt | hgt
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hlt] with y hy
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        rw [hev.deriv_eq, deriv_const]
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hgt] with y hy
          exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [hev.deriv_eq, deriv_const]
    rw [hzero, abs_zero]
    exact abs_nonneg _

private lemma cutoff_energy_tendsto :
    Tendsto (fun k : ℕ => ∫ t : ℝ, (deriv (cutoff k) t) ^ 2 * (w1 t) ^ 4) atTop (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := deriv_smoothTransition_bound
  have hbound : ∀ k : ℕ, ∫ t : ℝ, (deriv (cutoff k) t) ^ 2 * (w1 t) ^ 4 ≤
      M ^ 2 / (k + 2 : ℝ) + M ^ 2 * Real.exp (-4 * ((k + 1 : ℝ) ^ 2)) := by
    intro k
    have hk_pos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
    let L : ℝ := 1 / (k + 2 : ℝ)
    have hL_pos : 0 < L := div_pos zero_lt_one hk_pos
    have hL_le : L ≤ 1 := by
      dsimp only [L]; rw [div_le_one hk_pos]; linarith
    have hderiv_form : ∀ t : ℝ, deriv (cutoff k) t =
        (k + 2 : ℝ) * deriv Real.smoothTransition ((k + 2 : ℝ) * t) *
          Real.smoothTransition ((k + 2 : ℝ) - t) -
        Real.smoothTransition ((k + 2 : ℝ) * t) *
          deriv Real.smoothTransition ((k + 2 : ℝ) - t) := by
      intro t
      have ha : HasDerivAt (fun s : ℝ => Real.smoothTransition ((k + 2 : ℝ) * s))
          (deriv Real.smoothTransition ((k + 2 : ℝ) * t) * (k + 2 : ℝ)) t :=
        (smoothTransition_contDiff_top.differentiable (by simp) _).hasDerivAt.comp t
          (by simpa using (hasDerivAt_id t).const_mul (k + 2 : ℝ))
      have hb : HasDerivAt (fun s : ℝ => Real.smoothTransition ((k + 2 : ℝ) - s))
          (deriv Real.smoothTransition ((k + 2 : ℝ) - t) * (-1)) t :=
        (smoothTransition_contDiff_top.differentiable (by simp) _).hasDerivAt.comp t
          (((hasDerivAt_const t (k + 2 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring))
      have hmul := ha.mul hb
      have hfn : cutoff k = (fun s => Real.smoothTransition ((k + 2 : ℝ) * s)) *
          (fun s => Real.smoothTransition ((k + 2 : ℝ) - s)) := rfl
      rw [hfn, hmul.deriv]
      ring
    have hzero_st : ∀ x : ℝ, x ≤ 0 ∨ 1 ≤ x → deriv Real.smoothTransition x = 0 := by
      intro x hx
      have hcont : Continuous (deriv Real.smoothTransition) :=
        smoothTransition_contDiff_top.continuous_deriv (by simp)
      rcases hx with hle | hge
      · have hlt : ∀ y < (0 : ℝ), deriv Real.smoothTransition y = 0 := fun y hy => by
          have hev : Real.smoothTransition =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds hy] with z hz
            exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
          rw [hev.deriv_eq, deriv_const]
        by_cases h0 : x < 0
        · exact hlt x h0
        · have hx0 : x = 0 := le_antisymm hle (not_lt.mp h0)
          subst hx0
          have ht : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
            have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            simpa using h1.neg
          have hcomp : Tendsto (fun n : ℕ => deriv Real.smoothTransition (-(1 / ((n : ℝ) + 1))))
              atTop (𝓝 (deriv Real.smoothTransition 0)) :=
            hcont.continuousAt.tendsto.comp ht
          have h0seq : (fun n : ℕ => deriv Real.smoothTransition (-(1 / ((n : ℝ) + 1)))) =
              fun _ => 0 := by
            funext n
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            exact hlt _ (by linarith)
          rw [h0seq] at hcomp
          exact tendsto_nhds_unique hcomp tendsto_const_nhds
      · have hgt : ∀ y > (1 : ℝ), deriv Real.smoothTransition y = 0 := fun y hy => by
          have hev : Real.smoothTransition =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
            filter_upwards [Ioi_mem_nhds hy] with z hz
            exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
          rw [hev.deriv_eq, deriv_const]
        by_cases h1 : 1 < x
        · exact hgt x h1
        · have hx1 : x = 1 := le_antisymm (not_lt.mp h1) hge
          subst hx1
          have ht : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
            have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
          have hcomp : Tendsto (fun n : ℕ => deriv Real.smoothTransition (1 + 1 / ((n : ℝ) + 1)))
              atTop (𝓝 (deriv Real.smoothTransition 1)) :=
            hcont.continuousAt.tendsto.comp ht
          have h0seq : (fun n : ℕ => deriv Real.smoothTransition (1 + 1 / ((n : ℝ) + 1))) =
              fun _ => 0 := by
            funext n
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            exact hgt _ (by linarith)
          rw [h0seq] at hcomp
          exact tendsto_nhds_unique hcomp tendsto_const_nhds
    let G : ℝ → ℝ := fun t => (deriv (cutoff k) t) ^ 2 * (w1 t) ^ 4
    let U : ℝ → ℝ := fun t =>
      (Icc 0 L).indicator (fun _ => M ^ 2) t +
      (Icc (k + 1 : ℝ) (k + 2 : ℝ)).indicator (fun _ => M ^ 2 * Real.exp (-4 * ((k + 1 : ℝ) ^ 2))) t
    have hG_int : Integrable G volume :=
      (((cutoff_contDiff k).continuous_deriv (by simp) |>.pow 2).mul (w1_continuous.pow 4)).integrable_of_hasCompactSupport
        ((((cutoff_hasCompactSupport k).deriv).comp_left (zero_pow two_ne_zero)).mul_right)
    have hU1_int : Integrable ((Icc 0 L).indicator (fun _ : ℝ => M ^ 2)) volume :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    have hU2_int : Integrable ((Icc (k + 1 : ℝ) (k + 2 : ℝ)).indicator
        (fun _ : ℝ => M ^ 2 * Real.exp (-4 * ((k + 1 : ℝ) ^ 2)))) volume :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    have hG_le_U : ∀ t : ℝ, G t ≤ U t := by
      intro t
      have hU_nn1 : 0 ≤ (Icc 0 L).indicator (fun _ : ℝ => M ^ 2) t :=
        Set.indicator_nonneg (fun _ _ => sq_nonneg M) t
      have hU_nn2 : 0 ≤ (Icc (k + 1 : ℝ) (k + 2 : ℝ)).indicator
          (fun _ : ℝ => M ^ 2 * Real.exp (-4 * ((k + 1 : ℝ) ^ 2))) t :=
        Set.indicator_nonneg (fun _ _ => by positivity) t
      by_cases ht1 : t ∈ Icc (0 : ℝ) L
      · have hdt : |deriv (cutoff k) t| ≤ (k + 2 : ℝ) * M := by
          rw [hderiv_form t]
          have hge1 : 1 ≤ (k + 2 : ℝ) - t := by
            have := ht1.2; linarith
          rw [Real.smoothTransition.one_of_one_le hge1, hzero_st _ (Or.inr hge1),
            mul_zero, sub_zero, mul_one, abs_mul, abs_of_pos hk_pos]
          exact mul_le_mul_of_nonneg_left (hM _) (le_of_lt hk_pos)
        have hsq_d : (deriv (cutoff k) t) ^ 2 ≤ (k + 2 : ℝ) ^ 2 * M ^ 2 := by
          rw [← sq_abs (deriv (cutoff k) t)]
          calc |deriv (cutoff k) t| ^ 2 ≤ ((k + 2 : ℝ) * M) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hdt 2
            _ = (k + 2 : ℝ) ^ 2 * M ^ 2 := by ring
        have hw4 : (w1 t) ^ 4 ≤ L ^ 2 := by
          have habs : |t| ≤ 1 := by rw [abs_of_nonneg ht1.1]; exact le_trans ht1.2 hL_le
          rw [w1_of_abs_le_one habs, abs_of_nonneg ht1.1]
          have hexp : Real.exp (-t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have hprod : Real.sqrt t * Real.exp (-t ^ 2) ≤ Real.sqrt t := by
            nlinarith [Real.sqrt_nonneg t]
          have hpow4 : (Real.sqrt t * Real.exp (-t ^ 2)) ^ 4 ≤ (Real.sqrt t) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hprod 4
          have hsq4 : (Real.sqrt t) ^ 4 = t ^ 2 := by
            calc (Real.sqrt t) ^ 4 = ((Real.sqrt t) ^ 2) ^ 2 := by ring
              _ = t ^ 2 := by rw [Real.sq_sqrt ht1.1]
          rw [hsq4] at hpow4
          exact le_trans hpow4 (pow_le_pow_left₀ ht1.1 ht1.2 2)
        have hcancel : (k + 2 : ℝ) ^ 2 * M ^ 2 * L ^ 2 = M ^ 2 := by
          dsimp only [L]; field_simp [ne_of_gt hk_pos]
        have hG_le : G t ≤ M ^ 2 := by
          dsimp only [G]
          calc (deriv (cutoff k) t) ^ 2 * (w1 t) ^ 4
              ≤ ((k + 2 : ℝ) ^ 2 * M ^ 2) * L ^ 2 :=
                mul_le_mul hsq_d hw4 (pow_nonneg (w1_nonneg t) 4) (by positivity)
            _ = M ^ 2 := hcancel
        dsimp only [U]
        rw [Set.indicator_of_mem ht1]
        linarith
      · by_cases ht2 : t ∈ Icc (k + 1 : ℝ) (k + 2 : ℝ)
        · have hdt : |deriv (cutoff k) t| ≤ M := by
            rw [hderiv_form t]
            have hge1 : 1 ≤ (k + 2 : ℝ) * t := by
              have : (1 : ℝ) ≤ t := by linarith [ht2.1]
              nlinarith
            rw [Real.smoothTransition.one_of_one_le hge1, hzero_st _ (Or.inr hge1),
              mul_zero, zero_mul, zero_sub, one_mul, abs_neg]
            exact hM _
          have hsq_d : (deriv (cutoff k) t) ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs (deriv (cutoff k) t)]
            exact pow_le_pow_left₀ (abs_nonneg _) hdt 2
          have hw4 : (w1 t) ^ 4 ≤ Real.exp (-4 * ((k + 1 : ℝ) ^ 2)) := by
            have ht1' : 1 ≤ |t| := by
              rw [abs_of_nonneg (by linarith [ht2.1])]; linarith [ht2.1]
            rw [w1_of_one_le ht1', ← Real.exp_nat_mul]
            exact Real.exp_le_exp.mpr (by push_cast; nlinarith [ht2.1])
          have hG_le : G t ≤ M ^ 2 * Real.exp (-4 * ((k + 1 : ℝ) ^ 2)) := by
            dsimp only [G]
            exact mul_le_mul hsq_d hw4 (pow_nonneg (w1_nonneg t) 4) (sq_nonneg M)
          dsimp only [U]
          rw [Set.indicator_of_mem ht2]
          linarith
        · have hzero_d : deriv (cutoff k) t = 0 := by
            rw [hderiv_form t]
            simp only [mem_Icc, not_and_or, not_le] at ht1 ht2
            have ha : deriv Real.smoothTransition ((k + 2 : ℝ) * t) = 0 := by
              rcases ht1 with hlt | hgt
              · exact hzero_st _ (Or.inl (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hk_pos) (le_of_lt hlt)))
              · refine hzero_st _ (Or.inr ?_)
                have : 1 < (k + 2 : ℝ) * t := by
                  dsimp only [L] at hgt
                  exact (div_lt_iff₀ hk_pos).mp hgt |> fun h => by linarith
                linarith
            have hb : deriv Real.smoothTransition ((k + 2 : ℝ) - t) = 0 := by
              rcases ht2 with hlt | hgt
              · exact hzero_st _ (Or.inr (by linarith))
              · exact hzero_st _ (Or.inl (by linarith))
            rw [ha, hb]; ring
          have hG0 : G t = 0 := by simp [G, hzero_d]
          dsimp only [U]
          rw [hG0]
          linarith
    have hint_le : ∫ t : ℝ, G t ≤ ∫ t : ℝ,
        ((Icc 0 L).indicator (fun _ => M ^ 2) t +
          (Icc (k + 1 : ℝ) (k + 2 : ℝ)).indicator
            (fun _ => M ^ 2 * Real.exp (-4 * ((k + 1 : ℝ) ^ 2))) t) :=
      integral_mono hG_int (hU1_int.add hU2_int) hG_le_U
    rw [integral_add hU1_int hU2_int,
      integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
      setIntegral_const, setIntegral_const, Measure.real_def, Measure.real_def,
      Real.volume_Icc, Real.volume_Icc] at hint_le
    simp only [ENNReal.toReal_ofReal (le_of_lt hL_pos),
      ENNReal.toReal_ofReal (show 0 ≤ (k + 2 : ℝ) - (k + 1 : ℝ) by linarith),
      sub_zero, smul_eq_mul] at hint_le
    have hdiff1 : (k + 2 : ℝ) - (k + 1 : ℝ) = 1 := by ring
    rw [hdiff1, one_mul] at hint_le
    dsimp only [L] at hint_le
    have hlhs_eq : (1 / (k + 2 : ℝ)) * M ^ 2 = M ^ 2 / (k + 2 : ℝ) := by ring
    linarith
  refine squeeze_zero (fun k => integral_nonneg fun t =>
    mul_nonneg (sq_nonneg _) (pow_nonneg (w1_nonneg t) 4)) hbound ?_
  have h1 : Tendsto (fun k : ℕ => M ^ 2 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hshift := h0.comp (Filter.tendsto_add_atTop_nat 1)
    have hrew : (fun k : ℕ => M ^ 2 / ((k : ℝ) + 2)) =
        fun k => M ^ 2 * ((1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) := by
      funext k; push_cast; ring
    rw [hrew]
    simpa using tendsto_const_nhds.mul hshift
  have h2 : Tendsto (fun k : ℕ => M ^ 2 * Real.exp (-4 * (((k : ℝ) + 1) ^ 2))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun k : ℕ => Real.exp (-4 * (((k : ℝ) + 1) ^ 2))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      rw [Filter.tendsto_atBot]
      intro b
      obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (-b))
      refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
      have hk1 : -b < (k : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN) (by exact_mod_cast hk)
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    simpa using tendsto_const_nhds.mul hexp
  simpa using h1.add h2

private lemma power_no_lsi (newRate : ℝ) (_hrate : 0 < newRate) :
    ¬ OMA.S_mo_421637.logSobolev (OMA.S_mo_421637.gibbs Vspace 4) newRate := by
  intro hlsi
  set Z4 : ℝ := ∫ t : ℝ, (w1 t) ^ 4
  have hZ4 : 0 < Z4 := Z4_pos
  have hineq : ∀ k : ℕ,
      let m := Z4⁻¹ * ∫ t : ℝ, (cutoff k t) ^ 2 * (w1 t) ^ 4
      (Z4⁻¹ * ∫ t : ℝ, (cutoff k t) ^ 2 * Real.log ((cutoff k t) ^ 2) * (w1 t) ^ 4) -
        m * Real.log m ≤
      (2 / newRate) * (Z4⁻¹ * ∫ t : ℝ, (deriv (cutoff k) t) ^ 2 * (w1 t) ^ 4) := by
    intro k
    let g : OMA.S_mo_421637.Space 1 → ℝ := fun x => cutoff k (coordEquiv x)
    have hg : ContDiff ℝ ∞ g := (cutoff_contDiff k).comp coordEquiv.toContinuousLinearEquiv.contDiff
    have hgcs : HasCompactSupport g := (cutoff_hasCompactSupport k).comp_homeomorph coordEquiv.toHomeomorph
    have hsp := hlsi g hg hgcs
    have h1 := integral_gibbs_eq_1d (a := 4) exp_neg_four_V1_ae
      (w1_continuous.pow 4).measurable (fun t => pow_nonneg (w1_nonneg t) 4)
      Z4_pos (fun t => (cutoff k t) ^ 2)
    have h2 := integral_gibbs_eq_1d (a := 4) exp_neg_four_V1_ae
      (w1_continuous.pow 4).measurable (fun t => pow_nonneg (w1_nonneg t) 4)
      Z4_pos (fun t => (cutoff k t) ^ 2 * Real.log ((cutoff k t) ^ 2))
    have h3 := integral_gibbs_eq_1d (a := 4) exp_neg_four_V1_ae
      (w1_continuous.pow 4).measurable (fun t => pow_nonneg (w1_nonneg t) 4)
      Z4_pos (fun t => (deriv (cutoff k) t) ^ 2)
    have hfderiv : (fun x => ‖fderiv ℝ g x‖ ^ 2) =
        (fun x => (deriv (cutoff k) (coordEquiv x)) ^ 2) := by
      funext x
      rw [norm_fderiv_comp_coordEquiv (cutoff k) ((cutoff_contDiff k).differentiable (by simp)) x,
        sq_abs]
    dsimp only [g] at hsp ⊢
    rw [hfderiv] at hsp
    rw [h1, h2, h3] at hsp
    exact hsp
  have hm_tendsto : Tendsto (fun k : ℕ => Z4⁻¹ * ∫ t : ℝ, (cutoff k t) ^ 2 * (w1 t) ^ 4)
      atTop (𝓝 (1 / 2)) := by
    have hdom : Tendsto (fun k : ℕ => ∫ t : ℝ, (cutoff k t) ^ 2 * (w1 t) ^ 4)
        atTop (𝓝 (∫ t : ℝ, (if 0 < t then (1 : ℝ) else 0) ^ 2 * (w1 t) ^ 4)) := by
      refine tendsto_integral_of_dominated_convergence (fun t => (w1 t) ^ 4) ?_ integrable_w1_pow4 ?_ ?_
      · intro k
        exact (((cutoff_contDiff k).continuous.pow 2).mul (w1_continuous.pow 4)).aestronglyMeasurable
      · intro k
        refine ae_of_all _ fun t => ?_
        have h0 := cutoff_nonneg k t
        have h1 := cutoff_le_one k t
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (w1_nonneg t) 4))]
        have : (cutoff k t) ^ 2 ≤ 1 := by nlinarith
        nlinarith [pow_nonneg (w1_nonneg t) 4]
      · refine ae_of_all _ fun t => ?_
        exact ((cutoff_tendsto_ind t).pow 2).mul tendsto_const_nhds
    have hlim_val : ∫ t : ℝ, (if 0 < t then (1 : ℝ) else 0) ^ 2 * (w1 t) ^ 4 = (1 / 2 : ℝ) * Z4 := by
      have hind : (fun t : ℝ => (if 0 < t then (1 : ℝ) else 0) ^ 2 * (w1 t) ^ 4) =
          (Ioi (0 : ℝ)).indicator (fun t => (w1 t) ^ 4) := by
        funext t
        by_cases ht : 0 < t <;> simp [Set.indicator, ht]
      rw [hind, integral_indicator measurableSet_Ioi]
      exact half_Z4
    rw [hlim_val] at hdom
    have hmul := tendsto_const_nhds (x := Z4⁻¹).mul hdom
    have hcalc : Z4⁻¹ * ((1 / 2 : ℝ) * Z4) = 1 / 2 := by field_simp [ne_of_gt hZ4]
    rwa [hcalc] at hmul
  have hlog_tendsto :
      Tendsto (fun k : ℕ =>
        Z4⁻¹ * ∫ t : ℝ, (cutoff k t) ^ 2 * Real.log ((cutoff k t) ^ 2) * (w1 t) ^ 4)
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun k : ℕ =>
        ∫ t : ℝ, (cutoff k t) ^ 2 * Real.log ((cutoff k t) ^ 2) * (w1 t) ^ 4)
        atTop (𝓝 (∫ t : ℝ, (if 0 < t then (1 : ℝ) else 0) ^ 2 *
          Real.log ((if 0 < t then (1 : ℝ) else 0) ^ 2) * (w1 t) ^ 4)) := by
      refine tendsto_integral_of_dominated_convergence (fun t => (w1 t) ^ 4) ?_ integrable_w1_pow4 ?_ ?_
      · intro k
        exact ((Real.continuous_mul_log.comp ((cutoff_contDiff k).continuous.pow 2)).mul
          (w1_continuous.pow 4)).aestronglyMeasurable
      · intro k
        refine ae_of_all _ fun t => ?_
        have h0 := cutoff_nonneg k t
        have h1 := cutoff_le_one k t
        set u : ℝ := (cutoff k t) ^ 2
        have hu0 : 0 ≤ u := sq_nonneg _
        have hu1 : u ≤ 1 := by dsimp only [u]; nlinarith
        have habs_u : |u * Real.log u| ≤ 1 := by
          by_cases huz : u = 0
          · simp [huz]
          · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm huz)
            have hle0 : u * Real.log u ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hu0 (Real.log_nonpos hu0 hu1)
            have hge : -1 ≤ u * Real.log u := by
              have hinv : Real.log u⁻¹ ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hupos)
              rw [Real.log_inv] at hinv
              have hmul := mul_le_mul_of_nonneg_left hinv (le_of_lt hupos)
              have hrew : u * (u⁻¹ - 1) = 1 - u := by field_simp [ne_of_gt hupos]
              linarith
            rw [abs_of_nonpos hle0]; linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (w1_nonneg t) 4)]
        nlinarith [pow_nonneg (w1_nonneg t) 4]
      · refine ae_of_all _ fun t => ?_
        have h1 := (Real.continuous_mul_log.continuousAt.tendsto.comp ((cutoff_tendsto_ind t).pow 2))
        exact h1.mul tendsto_const_nhds
    have hzero : ∫ t : ℝ, (if 0 < t then (1 : ℝ) else 0) ^ 2 *
        Real.log ((if 0 < t then (1 : ℝ) else 0) ^ 2) * (w1 t) ^ 4 = 0 := by
      have hpt : (fun t : ℝ => (if 0 < t then (1 : ℝ) else 0) ^ 2 *
          Real.log ((if 0 < t then (1 : ℝ) else 0) ^ 2) * (w1 t) ^ 4) = fun _ => 0 := by
        funext t
        by_cases ht : 0 < t <;> simp [ht]
      rw [hpt, integral_zero]
    rw [hzero] at hdom
    simpa using tendsto_const_nhds (x := Z4⁻¹).mul hdom
  have hlhs_tendsto :
      Tendsto (fun k : ℕ =>
        let m := Z4⁻¹ * ∫ t : ℝ, (cutoff k t) ^ 2 * (w1 t) ^ 4
        (Z4⁻¹ * ∫ t : ℝ, (cutoff k t) ^ 2 * Real.log ((cutoff k t) ^ 2) * (w1 t) ^ 4) -
          m * Real.log m)
      atTop (𝓝 (Real.log 2 / 2)) := by
    have hmlog := Real.continuous_mul_log.continuousAt.tendsto.comp hm_tendsto
    have hsub := hlog_tendsto.sub hmlog
    have hlim : (0 : ℝ) - (1 / 2 : ℝ) * Real.log (1 / 2) = Real.log 2 / 2 := by
      rw [one_div, Real.log_inv]
      ring
    rwa [hlim] at hsub
  have hrhs_tendsto :
      Tendsto (fun k : ℕ =>
        (2 / newRate) * (Z4⁻¹ * ∫ t : ℝ, (deriv (cutoff k) t) ^ 2 * (w1 t) ^ 4))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 / newRate)).mul
      ((tendsto_const_nhds (x := Z4⁻¹)).mul cutoff_energy_tendsto)
  have hle_lim : Real.log 2 / 2 ≤ 0 := le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto
    (Eventually.of_forall hineq)
  have hpos : 0 < Real.log 2 / 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  linarith

end MO421637Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421637.main) := by
  intro hmain
  obtain ⟨newRate, hnewRate, hlsi4⟩ :=
    hmain 1 zero_lt_one MO421637Proof.Vspace 4 (1 / 604)
      MO421637Proof.measurable_Vspace (by norm_num) (by norm_num)
      MO421637Proof.integrable_exp_neg_Vspace
      MO421637Proof.integrable_exp_neg_four_Vspace
      MO421637Proof.base_lsi
  exact MO421637Proof.power_no_lsi newRate hnewRate hlsi4
