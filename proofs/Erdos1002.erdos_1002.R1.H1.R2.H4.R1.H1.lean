import OMAReductions.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1
import Mathlib

open Filter Finset MeasureTheory ProbabilityTheory Set BigOperators
open scoped Topology ENNReal NNReal Real

namespace Erdos1002Proof

private noncomputable def cfAlpha : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun _ x => Int.fract (1 / x))
private noncomputable def cfDigit : ℝ → ℕ → ℕ := fun α j => ⌊1 / cfAlpha α j⌋₊
private noncomputable def convPair2 : ℝ → ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun α =>
  Nat.rec ((0, 1), (1, cfDigit α 0)) (fun j st =>
    (st.2, (cfDigit α (j + 1) * st.2.1 + st.1.1, cfDigit α (j + 1) * st.2.2 + st.1.2)))
private noncomputable def convPair : ℝ → ℕ → ℕ × ℕ := fun α j => (convPair2 α j).1
private noncomputable def convP : ℝ → ℕ → ℕ := fun α j => (convPair α j).1
private noncomputable def convQ : ℝ → ℕ → ℕ := fun α j => (convPair α j).2
private noncomputable def convQPrev : ℝ → ℕ → ℕ := fun α => Nat.rec 0 (fun j _ => convQ α j)
private noncomputable def convTheta : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun j th => cfAlpha α (j + 1) * th)
private noncomputable def convThetaPrev : ℝ → ℕ → ℝ := fun α => Nat.rec 1 (fun j _ => convTheta α j)
private noncomputable def sawSum : ℝ → ℕ → ℝ := fun α n => ∑ k ∈ Finset.Icc 1 n, ((1 : ℝ) / 2 - Int.fract (α * k))
private noncomputable def recN : ℝ → ℕ → ℕ → ℕ := fun α n => Nat.rec n (fun j k => ⌊(k : ℝ) * cfAlpha α j⌋₊)
private noncomputable def recU : ℝ → ℕ → ℕ → ℝ := fun α n j => Int.fract (Nat.cast (recN α n j) * cfAlpha α j)
private noncomputable def recErr : ℝ → ℕ → ℕ → ℝ := fun α n j => (n : ℝ) * convThetaPrev α j - Nat.cast (recN α n j)
private noncomputable def recTerm : ℝ → ℕ → ℕ → ℝ := fun α n j => (1 / 2 : ℝ) * (recU α n j / cfAlpha α j) * (1 - recU α n j) - recU α n j / 2
private noncomputable def gaussMap : ℝ → ℝ := fun x => Int.fract (1 / x)
private noncomputable def gaussDensity : ℝ → ℝ := fun x => (Real.log 2)⁻¹ * (1 + x)⁻¹
private noncomputable def gaussMeasure : Measure ℝ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (gaussDensity x))
private def cylTuple : List ℕ → ℕ × ℕ × ℕ × ℕ := List.rec (0, 1, 1, 0) (fun d _ st =>
  let (p, q, p', q') := st; (q, d * q + p, q', d * q' + p'))
private noncomputable def cylMap : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; ((p : ℝ) + (p' : ℝ) * y) / ((q : ℝ) + (q' : ℝ) * y)
private noncomputable def cylWeight : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; (1 + y) / (((q + p : ℝ) + (q' + p' : ℝ) * y) * ((q : ℝ) + (q' : ℝ) * y))
private noncomputable def transferOp : (ℝ → ℝ) → ℝ → ℝ := fun g x => ∑' d : ℕ, cylWeight [d + 1] x * g (cylMap [d + 1] x)
private noncomputable def gaussDelta : ℝ := (1 / 4 : ℝ) * Real.exp (-3 / 2)
private noncomputable def renormP2 : (ℝ → ℝ) → ℝ → ℝ := fun g x => (transferOp (transferOp g) x - gaussDelta) / (1 - gaussDelta)
private noncomputable def gaussMixRho : ℝ := Real.sqrt (1 - gaussDelta)
private noncomputable def gaussMixC : ℝ := (Real.exp 2 - 1) / gaussMixRho
private def InCone2 : (ℝ → ℝ) → Prop := fun g => (∀ x ∈ Icc (0 : ℝ) 1, 0 < g x) ∧ Measurable g ∧ (∫ x, g x ∂gaussMeasure = 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, g x ≤ Real.exp (2 * |x - y|) * g y
private noncomputable def gaussInvDensity : ℝ → ℝ := fun x => Real.log 2 * (1 + x)
private noncomputable def cylSet : List ℕ → Set ℝ := fun w => cylMap w '' Ioo (0 : ℝ) 1
private noncomputable def truncNegLog : ℝ → ℝ → ℝ := fun L x => 1 + min (-Real.log x) L
private noncomputable def eChar : ℤ → ℝ → ℂ := fun k u => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))
private noncomputable def fcoeff : (ℝ → ℂ) → ℤ → ℂ := fun g k => ∫ u in (0 : ℝ)..1, g u * eChar (-k) u
private noncomputable def fejerKernel : ℕ → ℝ → ℝ := fun K x => (1 / (K : ℝ)) * ‖∑ j ∈ Finset.range K, eChar (j : ℤ) x‖ ^ 2
private noncomputable def periodicBump : ℝ → ℝ → ℝ := fun δ t => max 0 (min 1 ((2 * δ - min (Int.fract t) (1 - Int.fract t)) / δ))
private lemma integrableOn_neg_log_Ioc : IntegrableOn (fun x : ℝ => -Real.log x) (Ioc 0 1) volume := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.integrableOn_neg_log_Ioc
private lemma cylTuple_nil_eq : cylTuple [] = (0, 1, 1, 0) := rfl
private lemma cylTuple_cons_eq (d : ℕ) (r : List ℕ) : cylTuple (d :: r) = (let (p, q, p', q') := cylTuple r; (q, d * q + p, q', d * q' + p')) := rfl

private lemma isProb_gaussMeasure : IsProbabilityMeasure gaussMeasure := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.1
private instance : IsProbabilityMeasure gaussMeasure := isProb_gaussMeasure
private lemma eChar_norm : ∀ (k : ℤ) (u : ℝ), ‖eChar k u‖ = 1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle.1
private lemma eChar_continuous : ∀ (k : ℤ), Continuous (eChar k) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle.2.2.2.2.1
private lemma eChar_sub_norm_le : ∀ (x y : ℝ), ‖eChar 1 x - eChar 1 y‖ ≤ 2 * Real.pi * |x - y| := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle.2.1

private lemma geom_approx_int_eval {t ε ρ : ℝ} {J : ℕ} (hε : 0 < ε) (hρ : 1 < ρ) (hJ : 1 ≤ J) (sgn : ℝ) (hsgn : |sgn| = 1) :
    let u : ℕ → ℝ := fun r => ε * ρ ^ r
    let M_hi : ℝ := u J
    let fp : ℝ → ℂ := fun y =>
      ∫ v in (0 : ℝ)..1, (eChar 1 ((t / (2 * Real.pi)) * sgn * (1 / 2) * y * v * (1 - v)) - 1)
    ‖(∑ r ∈ Finset.range J, ((1 / u r - 1 / u (r + 1) : ℝ) : ℂ) * fp (u r)) -
        ∫ y in Ioo ε M_hi, fp y / ((y ^ 2 : ℝ) : ℂ)‖ ≤
      |t| * (ρ - 1) * Real.log (M_hi / ε) := by
  intro u M_hi fp
  have hu_pos : ∀ r : ℕ, 0 < u r := fun r => mul_pos hε (pow_pos (by linarith) r)
  have hu_lt : ∀ r : ℕ, u r < u (r + 1) := fun r => by
    dsimp [u]; rw [pow_succ]; nlinarith [mul_pos hε (pow_pos (by linarith : 0 < ρ) r)]
  have hu_mono : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → u r₁ ≤ u r₂ := fun r₁ r₂ h => by
    dsimp [u]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ.le h) hε.le
  have hfp_bd : ∀ y : ℝ, ‖fp y‖ ≤ 2 := fun y => by
    simpa [fp] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 2)
      (f := fun v => eChar 1 ((t / (2 * Real.pi)) * sgn * (1 / 2) * y * v * (1 - v)) - 1)
      fun v _ => (norm_sub_le _ _).trans (by rw [eChar_norm, norm_one]; norm_num)
  have hfp_lip : ∀ y₁ y₂ : ℝ, ‖fp y₁ - fp y₂‖ ≤ |t| * |y₁ - y₂| := fun y₁ y₂ => by
    have hi : ∀ y : ℝ, IntervalIntegrable (fun v : ℝ => eChar 1 ((t / (2 * Real.pi)) * sgn * (1 / 2) * y * v * (1 - v)) - 1) volume 0 1 :=
      fun y => (((eChar_continuous 1).comp ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))).sub continuous_const).intervalIntegrable _ _
    dsimp [fp]; rw [← intervalIntegral.integral_sub (hi y₁) (hi y₂)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := |t| * |y₁ - y₂|) fun v hv => ?_).trans_eq (by simp)
    rw [Set.uIoc_of_le zero_le_one] at hv
    rw [sub_sub_sub_cancel_right]
    have h1 := eChar_sub_norm_le ((t / (2 * Real.pi)) * sgn * (1 / 2) * y₁ * v * (1 - v))
      ((t / (2 * Real.pi)) * sgn * (1 / 2) * y₂ * v * (1 - v))
    rw [show (t / (2 * Real.pi)) * sgn * (1 / 2) * y₁ * v * (1 - v) -
        (t / (2 * Real.pi)) * sgn * (1 / 2) * y₂ * v * (1 - v) =
        (t / (2 * Real.pi)) * sgn * (1 / 2) * (y₁ - y₂) * (v * (1 - v)) by ring,
      abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      hsgn, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (mul_nonneg hv.1.le (by linarith [hv.2]))] at h1
    have hq : v * (1 - v) ≤ 1 := by nlinarith [hv.1, hv.2]
    have hstep : 2 * Real.pi * (|t| / (2 * Real.pi) * (1 / 2) * |y₁ - y₂| * (v * (1 - v))) ≤
        2 * Real.pi * (|t| / (2 * Real.pi) * (1 / 2) * |y₁ - y₂| * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by positivity)) (by positivity)
    exact (h1.trans hstep).trans (by
      rw [show 2 * Real.pi * (|t| / (2 * Real.pi) * (1 / 2) * |y₁ - y₂| * 1) = |t| / 2 * |y₁ - y₂| by
        field_simp [Real.pi_ne_zero]]
      nlinarith [abs_nonneg t, abs_nonneg (y₁ - y₂)])
  have hfp_cont : Continuous fp :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal |t|) fun y₁ y₂ => by
      simpa [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal |t| (abs_nonneg t)] using hfp_lip y₁ y₂).continuous
  have hinv_sq_int : ∀ r : ℕ, ∫ y in Ioc (u r) (u (r + 1)), (1 / y ^ 2 : ℝ) = 1 / u r - 1 / u (r + 1) := fun r => by
    rw [← intervalIntegral.integral_of_le (hu_lt r).le]
    have hd : ∀ y ∈ Set.uIcc (u r) (u (r + 1)), HasDerivAt (fun x : ℝ => -(1 / x)) (1 / y ^ 2) y := fun y hy => by
      rw [Set.uIcc_of_le (hu_lt r).le] at hy
      have hyp : y ≠ 0 := (lt_of_lt_of_le (hu_pos r) hy.1).ne'
      have h1 : HasDerivAt (fun x : ℝ => -x⁻¹) (-(-(y ^ 2)⁻¹)) y := (hasDerivAt_inv hyp).neg
      simpa [one_div, neg_neg] using h1
    have hc : ContinuousOn (fun y : ℝ => 1 / y ^ 2) (Set.uIcc (u r) (u (r + 1))) := by
      rw [Set.uIcc_of_le (hu_lt r).le]
      exact continuousOn_const.div (continuousOn_id.pow 2) fun y hy => pow_ne_zero 2 (lt_of_lt_of_le (hu_pos r) hy.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]; ring
  have hpiece_eq : ∀ k : ℕ,
      ∫ y in Ioc ε (u k), fp y / ((y ^ 2 : ℝ) : ℂ) =
        ∑ r ∈ Finset.range k, ∫ y in Ioc (u r) (u (r + 1)), fp y / ((y ^ 2 : ℝ) : ℂ) := fun k => by
    induction k with
    | zero => simp [u]
    | succ k ihk =>
        rw [Finset.sum_range_succ, ← ihk]
        have hu1 : Ioc ε (u (k + 1)) = Ioc ε (u k) ∪ Ioc (u k) (u (k + 1)) :=
          (Ioc_union_Ioc_eq_Ioc (by simpa [u] using hu_mono 0 k (Nat.zero_le k)) (hu_lt k).le).symm
        have hd : Disjoint (Ioc ε (u k)) (Ioc (u k) (u (k + 1))) :=
          Set.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt h2.1 h1.2
        have hint : ∀ a b : ℝ, ε ≤ a → IntegrableOn (fun y : ℝ => fp y / ((y ^ 2 : ℝ) : ℂ)) (Ioc a b) volume :=
          fun a b ha => Integrable.of_bound
            ((hfp_cont.measurable.div (Complex.measurable_ofReal.comp (measurable_id.pow_const 2))).aestronglyMeasurable)
            (2 / ε ^ 2) (by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
              rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos (lt_of_lt_of_le hε (ha.trans hy.1.le)))]
              exact div_le_div₀ (by norm_num) (hfp_bd y) (sq_pos_of_pos hε) (pow_le_pow_left₀ hε.le (ha.trans hy.1.le) 2))
        rw [hu1, setIntegral_union hd measurableSet_Ioc (hint ε (u k) le_rfl) (hint (u k) (u (k + 1)) (by simpa [u] using hu_mono 0 k (Nat.zero_le k)))]
  rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, hpiece_eq J, ← Finset.sum_sub_distrib]
  have hlog_sp : Real.log (M_hi / ε) = ∑ r ∈ Finset.range J, ∫ y in Ioc (u r) (u (r + 1)), (1 / y : ℝ) := by
    have hsp : ∀ k : ℕ, ∫ y in Ioc ε (u k), (1 / y : ℝ) = ∑ r ∈ Finset.range k, ∫ y in Ioc (u r) (u (r + 1)), (1 / y : ℝ) := fun k => by
      induction k with
      | zero => simp [u]
      | succ k ihk =>
          rw [Finset.sum_range_succ, ← ihk]
          have hu1 : Ioc ε (u (k + 1)) = Ioc ε (u k) ∪ Ioc (u k) (u (k + 1)) :=
            (Ioc_union_Ioc_eq_Ioc (by simpa [u] using hu_mono 0 k (Nat.zero_le k)) (hu_lt k).le).symm
          have hd : Disjoint (Ioc ε (u k)) (Ioc (u k) (u (k + 1))) :=
            Set.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt h2.1 h1.2
          have hi : ∀ a b : ℝ, ε ≤ a → IntegrableOn (fun y : ℝ => 1 / y) (Ioc a b) volume := fun a b ha =>
            Integrable.of_bound (measurable_const.div measurable_id).aestronglyMeasurable (1 / ε) (by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
              rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (lt_of_lt_of_le hε (ha.trans hy.1.le)))]
              exact one_div_le_one_div_of_le hε (ha.trans hy.1.le))
          rw [hu1, setIntegral_union hd measurableSet_Ioc (hi ε (u k) le_rfl) (hi (u k) (u (k + 1)) (by simpa [u] using hu_mono 0 k (Nat.zero_le k)))]
    rw [← hsp J, ← intervalIntegral.integral_of_le (by simpa [u] using hu_mono 0 J (Nat.zero_le J)),
      show (fun y : ℝ => (1 : ℝ) / y) = fun y => y⁻¹ from funext fun _ => one_div _,
      integral_inv_of_pos hε (hu_pos J)]
  rw [hlog_sp, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  have h1 : ((1 / u r - 1 / u (r + 1) : ℝ) : ℂ) * fp (u r) =
      ∫ y in Ioc (u r) (u (r + 1)), fp (u r) / ((y ^ 2 : ℝ) : ℂ) := by
    rw [← hinv_sq_int r, show (∫ y in Ioc (u r) (u (r + 1)), fp (u r) / ((y ^ 2 : ℝ) : ℂ)) =
        ∫ y in Ioc (u r) (u (r + 1)), (((1 / y ^ 2 : ℝ) : ℂ) * fp (u r)) from
        setIntegral_congr_fun measurableSet_Ioc fun _ _ => by push_cast; ring,
      integral_mul_const]
    congr 1; exact (integral_ofReal).symm
  have hi_c : ∀ c : ℝ, IntegrableOn (fun y : ℝ => fp c / ((y ^ 2 : ℝ) : ℂ)) (Ioc (u r) (u (r + 1))) volume := fun c =>
    Integrable.of_bound (measurable_const.div (Complex.measurable_ofReal.comp (measurable_id.pow_const 2))).aestronglyMeasurable
      (2 / (u r) ^ 2) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos ((hu_pos r).trans hy.1))]
        exact div_le_div₀ (by norm_num) (hfp_bd c) (sq_pos_of_pos (hu_pos r)) (pow_le_pow_left₀ (hu_pos r).le hy.1.le 2))
  have hi_v : IntegrableOn (fun y : ℝ => fp y / ((y ^ 2 : ℝ) : ℂ)) (Ioc (u r) (u (r + 1))) volume :=
    Integrable.of_bound (hfp_cont.measurable.div (Complex.measurable_ofReal.comp (measurable_id.pow_const 2))).aestronglyMeasurable
      (2 / (u r) ^ 2) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos ((hu_pos r).trans hy.1))]
        exact div_le_div₀ (by norm_num) (hfp_bd y) (sq_pos_of_pos (hu_pos r)) (pow_le_pow_left₀ (hu_pos r).le hy.1.le 2))
  have hi_inv : IntegrableOn (fun y : ℝ => (1 / y : ℝ)) (Ioc (u r) (u (r + 1))) volume :=
    Integrable.of_bound (measurable_const.div measurable_id).aestronglyMeasurable (1 / u r) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr ((hu_pos r).trans hy.1))]
      exact one_div_le_one_div_of_le (hu_pos r) hy.1.le)
  rw [h1, ← integral_sub (hi_c (u r)) hi_v, ← integral_const_mul]
  calc ‖∫ y in Ioc (u r) (u (r + 1)), (fp (u r) / ((y ^ 2 : ℝ) : ℂ) - fp y / ((y ^ 2 : ℝ) : ℂ))‖
      ≤ ∫ y in Ioc (u r) (u (r + 1)), ‖fp (u r) / ((y ^ 2 : ℝ) : ℂ) - fp y / ((y ^ 2 : ℝ) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in Ioc (u r) (u (r + 1)), |t| * (ρ - 1) * (1 / y) :=
        setIntegral_mono_on ((hi_c (u r)).sub hi_v).norm (hi_inv.const_mul _) measurableSet_Ioc fun y hy => by
          have hyp : 0 < y := (hu_pos r).trans hy.1
          rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hyp)]
          have hdy : |u r - y| ≤ (ρ - 1) * y := by
            rw [abs_of_neg (by linarith [hy.1])]
            have hhi : y ≤ u (r + 1) := hy.2
            have hur1 : u (r + 1) = ρ * u r := by dsimp [u]; rw [pow_succ]; ring
            have h1 : y - u r ≤ (ρ - 1) * u r := by linarith [hhi, hur1]
            have h2 : (ρ - 1) * u r ≤ (ρ - 1) * y := mul_le_mul_of_nonneg_left hy.1.le (by linarith)
            linarith
          calc ‖fp (u r) - fp y‖ / y ^ 2 ≤ (|t| * |u r - y|) / y ^ 2 :=
                div_le_div_of_nonneg_right (hfp_lip (u r) y) (sq_nonneg _)
            _ ≤ (|t| * ((ρ - 1) * y)) / y ^ 2 :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdy (abs_nonneg _)) (sq_nonneg _)
            _ = |t| * (ρ - 1) * (1 / y) := by field_simp [hyp.ne']

end Erdos1002Proof

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.H1 := by intro t ε ρ J hε hρ hJ sgn hsgn; exact Erdos1002Proof.geom_approx_int_eval hε hρ hJ sgn hsgn
