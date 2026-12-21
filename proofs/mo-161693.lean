import OMAStatements.S_mo_161693
open Filter renaming Tendsto → 𝒳,atTop → 𝒸,eventually_ge_atTop → 𝓈,atBot → 𝓔,tendsto_pow_atTop → 𝓙,tendsto_neg_atBot_atTop → 𝓺,tendsto_id → 𝓻
open Filter.Eventually renaming of_forall → 𝒥
open Function renaming uncurry → 𝒹,IsFixedPt → 𝓸
open MeasureTheory renaming integral_const_mul → 𝒢,norm_integral_le_integral_norm → 𝒩,integral_add → 𝒱,setIntegral_congr_fun → 𝒲,integral_sub → 𝒵,integral_mono → 𝒶,setIntegral_mono_on → 𝒻,integral_Ioc_eq_integral_Ioo → 𝒿,continuous_of_dominated → 𝓀,integral_Ioi_of_hasDerivAt_of_tendsto → 𝓃,integral_add_left_eq_self → 𝓊,integral_indicator → 𝓐,setIntegral_nonneg → 𝓫,setIntegral_mono_set → 𝓬,setIntegral_indicator → 𝓭,integral_sub_right_eq_self → 𝓮,integral_of_hasDerivAt_of_tendsto → 𝓯,integral_neg → 𝓰,integral_mul_const → 𝓱,integral_integral_swap → 𝓲,integral_add_compl → 𝓳,integral_Iic_eq_integral_Iio → 𝓴,integrable_prod_iff' → 𝓵,integrable_indicator_iff → 𝓶
open Real renaming sqrt → 𝒜,exp → 𝒞,norm_eq_abs → 𝒦,sqrt_nonneg → 𝒪,norm_of_nonneg → 𝒬,sqrt_pos → 𝒯,exp_pos → 𝒰,exp_le_one_iff → 𝒴,exp_add → 𝒷,dist_eq → 𝒽,sqrt_le_sqrt → 𝒾,exp_le_exp → 𝓁,sq_sqrt → 𝓂,sqrt_mul → 𝓅,mul_rpow → 𝓆,continuous_exp → 𝓇,mul_self_sqrt → 𝓉,sqrt_eq_rpow → 𝓋,rpow_neg_one → 𝓌,rpow_le_rpow → 𝓍,rpow_add → 𝓎,exp_zero → 𝓏,continuous_sqrt → 𝓑,add_one_le_exp → 𝓓,rpow_le_rpow_of_exponent_ge' → 𝓖,exp_neg → 𝓗,zero_rpow → 𝓘,sqrt_div → 𝓚,rpow_one → 𝓛,rpow_neg → 𝓜,rpow_mul → 𝓠,pi_pos → 𝓦,rpow_pos_of_pos → 𝓧,log → 𝓨,div_rpow → 𝓩,sqrt_sq → 𝓪,sqrt_le_one → 𝓼,rpow_nonneg → 𝓽,rpow_natCast → 𝓾,rpow_le_rpow_of_nonpos → 𝓿,rpow_le_rpow_of_exponent_ge → 𝔀,rpow_le_one → 𝔁,pi_gt_three → 𝔂,one_rpow → 𝔃,one_le_exp → 𝔄,log_nonneg → 𝔅,log_mul → 𝔇,log_exp → 𝔈,hasDerivAt_log → 𝔉,geom_mean_le_arith_mean2_weighted → 𝔊,exp_nat_mul → 𝔍,exp_lt_one_iff → 𝔎,exp_log → 𝔏
open Set renaming indicator_of_mem → 𝓒,indicator_of_notMem → 𝓢,Ioo_subset_Ioo_left → 𝓣,Ioc_subset_Ioc_left → 𝓥


open MeasureTheory OMA.S_mo_161693

/-!
## Gaussian Density Moments, Integrability, and Change-of-Variables Helpers
-/

private lemma stdGauss_nonneg (z : ℝ) : 0 ≤ stdGauss z := by
  unfold stdGauss; positivity

private lemma stdGauss_pos (z : ℝ) : 0 < stdGauss z := by
  unfold stdGauss; positivity

private lemma stdGauss_neg (z : ℝ) : stdGauss (-z) = stdGauss z := by
  unfold stdGauss; simp

private lemma continuous_stdGauss : Continuous stdGauss := by
  unfold stdGauss; fun_prop

private lemma measurable_stdGauss : Measurable stdGauss :=
  continuous_stdGauss.measurable

private lemma integrable_exp_neg_mul_sq_shift {c : ℝ} (hc : 0 < c) (x₀ : ℝ) :
    Integrable (fun y : ℝ => 𝒞        (-(c * (y - x₀) ^ 2))) := by
  have h0 : Integrable (fun y : ℝ => 𝒞        (-c * y ^ 2)) := integrable_exp_neg_mul_sq hc
  have h1 : Integrable (fun y : ℝ => 𝒞        (-c * (y - x₀) ^ 2)) := h0.comp_sub_right x₀
  simpa [neg_mul] using h1

private lemma poly_mul_exp_bound (c : ℝ) (hc : 0 < c) (w : ℝ) :
    𝒞        (-(c * w ^ 2)) ≤ 𝒞        (-(c / 2 * w ^ 2)) ∧
    |w| * 𝒞        (-(c * w ^ 2)) ≤ (1 + 2 / c) * 𝒞        (-(c / 2 * w ^ 2)) ∧
    w ^ 2 * 𝒞        (-(c * w ^ 2)) ≤ (2 / c) * 𝒞        (-(c / 2 * w ^ 2)) ∧
    |w| ^ 3 * 𝒞        (-(c * w ^ 2)) ≤ (4 / c + 16 / c ^ 2) * 𝒞        (-(c / 2 * w ^ 2)) := by
  have h1 : 𝒞        (-(c * w ^ 2)) = 𝒞        (-(c / 2 * w ^ 2)) * 𝒞        (-(c / 2 * w ^ 2)) := by
    rw [← 𝒷           ]; congr 1; ring
  have hge1 : 1 + c / 2 * w ^ 2 ≤ 𝒞        (c / 2 * w ^ 2) := by
    linarith [𝓓                   (c / 2 * w ^ 2)]
  have hsq : w ^ 2 * 𝒞        (-(c / 2 * w ^ 2)) ≤ 2 / c := by
    rw [𝓗           , ← div_eq_mul_inv, div_le_iff₀ (𝒰            _)]
    have hmul : c / 2 * w ^ 2 ≤ 𝒞        (c / 2 * w ^ 2) := by linarith
    have hmul' := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 / c by positivity)
    have hcancel : (2 / c) * (c / 2 * w ^ 2) = w ^ 2 := by field_simp
    linarith
  have hle1 : 𝒞        (-(c / 2 * w ^ 2)) ≤ 1 := 𝒴.mpr                   (by nlinarith [sq_nonneg w])
  have habs : |w| ≤ 1 + w ^ 2 := by
    nlinarith [sq_nonneg (|w| - 1), sq_abs w]
  have h4 : w ^ 4 * 𝒞        (-(c / 2 * w ^ 2)) ≤ 16 / c ^ 2 := by
    have hsq4 : w ^ 2 * 𝒞        (-(c / 4 * w ^ 2)) ≤ 4 / c := by
      rw [𝓗           , ← div_eq_mul_inv, div_le_iff₀ (𝒰            _)]
      have hge4 : c / 4 * w ^ 2 ≤ 𝒞        (c / 4 * w ^ 2) := by
        linarith [𝓓                   (c / 4 * w ^ 2)]
      have hmul' := mul_le_mul_of_nonneg_left hge4 (show 0 ≤ 4 / c by positivity)
      have hcancel : (4 / c) * (c / 4 * w ^ 2) = w ^ 2 := by field_simp
      linarith
    have hpow : (w ^ 2 * 𝒞        (-(c / 4 * w ^ 2))) ^ 2 = w ^ 4 * 𝒞        (-(c / 2 * w ^ 2)) := by
      rw [mul_pow, ← 𝔍               ]; congr 1 <;> ring
    rw [← hpow]
    have hnn : 0 ≤ w ^ 2 * 𝒞        (-(c / 4 * w ^ 2)) := by positivity
    have hsqle : (w ^ 2 * 𝒞        (-(c / 4 * w ^ 2))) ^ 2 ≤ (4 / c) ^ 2 :=
      pow_le_pow_left₀ hnn hsq4 2
    have h16 : (4 / c) ^ 2 = 16 / c ^ 2 := by rw [div_pow]; norm_num
    linarith
  have h3 : |w| ^ 3 ≤ w ^ 2 + w ^ 4 := by
    have hstep : |w| ^ 3 = |w| ^ 2 * |w| := by ring
    rw [hstep, sq_abs]
    nlinarith [sq_nonneg (|w| - 1), sq_abs w, sq_nonneg w]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact 𝓁.mpr               (by nlinarith [sq_nonneg w])
  · rw [h1, ← mul_assoc]
    have hle : |w| * 𝒞        (-(c / 2 * w ^ 2)) ≤ 1 + 2 / c := by
      calc |w| * 𝒞        (-(c / 2 * w ^ 2))
          ≤ (1 + w ^ 2) * 𝒞        (-(c / 2 * w ^ 2)) :=
            mul_le_mul_of_nonneg_right habs (𝒰            _).le
        _ = 𝒞        (-(c / 2 * w ^ 2)) + w ^ 2 * 𝒞        (-(c / 2 * w ^ 2)) := by ring
        _ ≤ 1 + 2 / c := by linarith
    exact mul_le_mul_of_nonneg_right hle (𝒰            _).le
  · rw [h1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsq (𝒰            _).le
  · rw [h1, ← mul_assoc]
    have hle : |w| ^ 3 * 𝒞        (-(c / 2 * w ^ 2)) ≤ 4 / c + 16 / c ^ 2 := by
      calc |w| ^ 3 * 𝒞        (-(c / 2 * w ^ 2))
          ≤ (w ^ 2 + w ^ 4) * 𝒞        (-(c / 2 * w ^ 2)) :=
            mul_le_mul_of_nonneg_right h3 (𝒰            _).le
        _ = w ^ 2 * 𝒞        (-(c / 2 * w ^ 2)) + w ^ 4 * 𝒞        (-(c / 2 * w ^ 2)) := by ring
        _ ≤ 2 / c + 16 / c ^ 2 := by linarith
        _ ≤ 4 / c + 16 / c ^ 2 := by
            have h2c : 2 / c ≤ 4 / c := div_le_div_of_nonneg_right (by norm_num) hc.le
            linarith
    exact mul_le_mul_of_nonneg_right hle (𝒰            _).le

private lemma integrable_stdGauss : Integrable stdGauss := by
  have h : Integrable (fun z : ℝ => 𝒞        (-(1 / 2 : ℝ) * z ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have heq : stdGauss = fun z => (𝒜         (2 * Real.pi))⁻¹ * 𝒞        (-(1 / 2 : ℝ) * z ^ 2) := by
    ext z; unfold stdGauss; congr 2; ring
  rw [heq]
  exact h.const_mul _

private lemma integrable_abs_mul_stdGauss : Integrable (fun z : ℝ => |z| * stdGauss z) := by
  have hdom : Integrable (fun z : ℝ =>
      ((𝒜         (2 * Real.pi))⁻¹ * (1 + 2 / (1 / 2 : ℝ))) * 𝒞        (-(1 / 4 : ℝ) * z ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  refine hdom.mono' (continuous_abs.mul continuous_stdGauss).aestronglyMeasurable
    (𝒥                           fun z => ?_)
  rw [𝒬                   (mul_nonneg (abs_nonneg z) (stdGauss_nonneg z))]
  unfold stdGauss
  have hb := (poly_mul_exp_bound (1 / 2) (by norm_num) z).2.1
  have hrew : -(z ^ 2 / 2) = -((1 / 2 : ℝ) * z ^ 2) := by ring
  have hrew2 : -(1 / 2 / 2 * z ^ 2) = -(1 / 4 : ℝ) * z ^ 2 := by ring
  rw [hrew]
  rw [hrew2] at hb
  calc |z| * ((𝒜         (2 * Real.pi))⁻¹ * 𝒞        (-((1 / 2 : ℝ) * z ^ 2)))
      = (𝒜         (2 * Real.pi))⁻¹ * (|z| * 𝒞        (-((1 / 2 : ℝ) * z ^ 2))) := by ring
    _ ≤ (𝒜         (2 * Real.pi))⁻¹ * ((1 + 2 / (1 / 2 : ℝ)) * 𝒞        (-(1 / 4 : ℝ) * z ^ 2)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ((𝒜         (2 * Real.pi))⁻¹ * (1 + 2 / (1 / 2 : ℝ))) * 𝒞        (-(1 / 4 : ℝ) * z ^ 2) := by ring

private lemma integrable_mul_stdGauss : Integrable (fun z : ℝ => z * stdGauss z) := by
  refine integrable_abs_mul_stdGauss.mono'
    (continuous_id.mul continuous_stdGauss).aestronglyMeasurable
    (𝒥                           fun z => ?_)
  rw [𝒦               , abs_mul, abs_of_nonneg (stdGauss_nonneg z)]

private lemma integrable_sq_mul_stdGauss : Integrable (fun z : ℝ => z ^ 2 * stdGauss z) := by
  have hdom : Integrable (fun z : ℝ =>
      ((𝒜         (2 * Real.pi))⁻¹ * (2 / (1 / 2 : ℝ))) * 𝒞        (-(1 / 4 : ℝ) * z ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  refine hdom.mono' ((continuous_pow 2).mul continuous_stdGauss).aestronglyMeasurable
    (𝒥                           fun z => ?_)
  rw [𝒬                   (mul_nonneg (sq_nonneg z) (stdGauss_nonneg z))]
  unfold stdGauss
  have hb := (poly_mul_exp_bound (1 / 2) (by norm_num) z).2.2.1
  have hrew : -(z ^ 2 / 2) = -((1 / 2 : ℝ) * z ^ 2) := by ring
  have hrew2 : -(1 / 2 / 2 * z ^ 2) = -(1 / 4 : ℝ) * z ^ 2 := by ring
  rw [hrew]
  rw [hrew2] at hb
  calc z ^ 2 * ((𝒜         (2 * Real.pi))⁻¹ * 𝒞        (-((1 / 2 : ℝ) * z ^ 2)))
      = (𝒜         (2 * Real.pi))⁻¹ * (z ^ 2 * 𝒞        (-((1 / 2 : ℝ) * z ^ 2))) := by ring
    _ ≤ (𝒜         (2 * Real.pi))⁻¹ * ((2 / (1 / 2 : ℝ)) * 𝒞        (-(1 / 4 : ℝ) * z ^ 2)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ((𝒜         (2 * Real.pi))⁻¹ * (2 / (1 / 2 : ℝ))) * 𝒞        (-(1 / 4 : ℝ) * z ^ 2) := by ring

private lemma integrable_cube_abs_mul_stdGauss : Integrable (fun z : ℝ => |z| ^ 3 * stdGauss z) := by
  have hdom : Integrable (fun z : ℝ =>
      ((𝒜         (2 * Real.pi))⁻¹ * (4 / (1 / 2 : ℝ) + 16 / (1 / 2 : ℝ) ^ 2)) *
        𝒞        (-(1 / 4 : ℝ) * z ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  refine hdom.mono' (((continuous_pow 3).comp continuous_abs).mul continuous_stdGauss).aestronglyMeasurable
    (𝒥                           fun z => ?_)
  rw [𝒬                   (mul_nonneg (pow_nonneg (abs_nonneg z) 3) (stdGauss_nonneg z))]
  unfold stdGauss
  have hb := (poly_mul_exp_bound (1 / 2) (by norm_num) z).2.2.2
  have hrew : -(z ^ 2 / 2) = -((1 / 2 : ℝ) * z ^ 2) := by ring
  have hrew2 : -(1 / 2 / 2 * z ^ 2) = -(1 / 4 : ℝ) * z ^ 2 := by ring
  rw [hrew]
  rw [hrew2] at hb
  calc |z| ^ 3 * ((𝒜         (2 * Real.pi))⁻¹ * 𝒞        (-((1 / 2 : ℝ) * z ^ 2)))
      = (𝒜         (2 * Real.pi))⁻¹ * (|z| ^ 3 * 𝒞        (-((1 / 2 : ℝ) * z ^ 2))) := by ring
    _ ≤ (𝒜         (2 * Real.pi))⁻¹ *
          ((4 / (1 / 2 : ℝ) + 16 / (1 / 2 : ℝ) ^ 2) * 𝒞        (-(1 / 4 : ℝ) * z ^ 2)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ((𝒜         (2 * Real.pi))⁻¹ * (4 / (1 / 2 : ℝ) + 16 / (1 / 2 : ℝ) ^ 2)) *
          𝒞        (-(1 / 4 : ℝ) * z ^ 2) := by ring

private lemma integral_stdGauss : (∫ z : ℝ, stdGauss z) = 1 := by
  unfold stdGauss
  rw [𝒢                               ]
  have h : (∫ z : ℝ, 𝒞        (-(z ^ 2 / 2))) = 𝒜         (2 * Real.pi) := by
    have heq : (fun z : ℝ => 𝒞        (-(z ^ 2 / 2))) = fun z => 𝒞        (-(1 / 2 : ℝ) * z ^ 2) := by
      ext z; congr 1; ring
    rw [heq, integral_gaussian]
    congr 1; ring
  rw [h, inv_mul_cancel₀ (𝒯.mpr             (by positivity)).ne']

private lemma integral_comp_neg_real (g : ℝ → ℝ) : (∫ z : ℝ, g (-z)) = ∫ z : ℝ, g z := by
  have h := Measure.integral_comp_mul_left g (-1)
  simpa using h

private lemma integral_even_eq_two_mul_Ioi {g : ℝ → ℝ} (hint : Integrable g)
    (heven : ∀ z, g (-z) = g z) :
    (∫ z : ℝ, g z) = 2 * ∫ z in Set.Ioi (0 : ℝ), g z := by
  have hsplit := 𝓳                                (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint
  have hcompl : (∫ z in (Set.Ioi (0 : ℝ))ᶜ, g z) = ∫ z in Set.Ioi (0 : ℝ), g z := by
    have hc : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := Set.compl_Ioi
    rw [hc, 𝓴                                         ,
      ← 𝓐                                measurableSet_Iio,
      ← 𝓐                                measurableSet_Ioi,
      ← integral_comp_neg_real]
    congr 1; ext z
    by_cases hz : 0 < z
    · have hneg : -z ∈ Set.Iio (0 : ℝ) := by simp [hz]
      have hpos : z ∈ Set.Ioi (0 : ℝ) := hz
      rw [𝓒                    hneg, 𝓒                    hpos, heven z]
    · have hnot : -z ∉ Set.Iio (0 : ℝ) := by simp [hz]
      have hnpos : z ∉ Set.Ioi (0 : ℝ) := hz
      rw [𝓢                       hnot, 𝓢                       hnpos]
  linarith

private lemma integral_mul_stdGauss : (∫ z : ℝ, z * stdGauss z) = 0 := by
  have hneg := integral_comp_neg_real (fun z => z * stdGauss z)
  simp only [stdGauss_neg, neg_mul, 𝓰                         ] at hneg
  linarith

private lemma tendsto_poly_exp_neg_sq_atTop :
    𝒳              (fun z : ℝ => z * 𝒞        (-(z ^ 2 / 2))) 𝒸            (nhds 0) ∧
    𝒳              (fun z : ℝ => z * 𝒞        (-(z ^ 2 / 2))) 𝓔            (nhds 0) ∧
    𝒳              (fun z : ℝ => 𝒞        (-(z ^ 2 / 2))) 𝒸            (nhds 0) ∧
    𝒳              (fun z : ℝ => (z ^ 2 + 2) * 𝒞        (-(z ^ 2 / 2))) 𝒸            (nhds 0) := by
  have hbound : ∀ z : ℝ, |z| ^ 3 * 𝒞        (-(z ^ 2 / 2)) ≤ 72 := by
    intro z
    have hb := (poly_mul_exp_bound (1 / 2) (by norm_num) z).2.2.2
    have hrew : -(z ^ 2 / 2) = -((1 / 2 : ℝ) * z ^ 2) := by ring
    rw [hrew]
    have hexp : 𝒞        (-(1 / 2 / 2 * z ^ 2)) ≤ 1 :=
      𝒴.mpr                   (by nlinarith [sq_nonneg z])
    calc |z| ^ 3 * 𝒞        (-((1 / 2 : ℝ) * z ^ 2))
        ≤ (4 / (1 / 2 : ℝ) + 16 / (1 / 2 : ℝ) ^ 2) * 𝒞        (-(1 / 2 / 2 * z ^ 2)) := hb
      _ ≤ (4 / (1 / 2 : ℝ) + 16 / (1 / 2 : ℝ) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ = 72 := by norm_num
  have h0_top : 𝒳              (fun z : ℝ => 𝒞        (-(z ^ 2 / 2))) 𝒸            (nhds 0) := by
    refine squeeze_zero_norm' (a := fun z : ℝ => 2 / z ^ 2) ?_ ?_
    · filter_upwards [𝓈                          (1 : ℝ)] with z hz
      rw [𝒬                   (𝒰            _).le]
      have hpos : 0 < z ^ 2 := by positivity
      have he : z ^ 2 / 2 ≤ 𝒞        (z ^ 2 / 2) := by linarith [𝓓                   (z ^ 2 / 2)]
      rw [𝓗           , inv_eq_one_div, div_le_div_iff₀ (𝒰            _) hpos]
      linarith
    · simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (𝓙                        (show (2 : ℕ) ≠ 0 by norm_num))
  have h1_top : 𝒳              (fun z : ℝ => z * 𝒞        (-(z ^ 2 / 2))) 𝒸            (nhds 0) := by
    refine squeeze_zero_norm' (a := fun z : ℝ => 72 / z ^ 2) ?_ ?_
    · filter_upwards [𝓈                          (1 : ℝ)] with z hz
      rw [𝒦               , abs_mul, abs_of_pos (by linarith : 0 < z),
        abs_of_pos (𝒰            _), le_div_iff₀ (by positivity)]
      have hb := hbound z
      rw [abs_of_pos (by linarith : 0 < z)] at hb
      nlinarith
    · simpa using (tendsto_const_nhds (x := (72 : ℝ))).div_atTop
        (𝓙                        (show (2 : ℕ) ≠ 0 by norm_num))
  have h1_bot : 𝒳              (fun z : ℝ => z * 𝒞        (-(z ^ 2 / 2))) 𝓔            (nhds 0) := by
    have hcomp : 𝒳              (fun z : ℝ => -((-z) * 𝒞        (-((-z) ^ 2 / 2)))) 𝓔            (nhds (-0)) :=
      (h1_top.comp 𝓺                             ).neg
    simpa using hcomp
  have h2_top : 𝒳              (fun z : ℝ => (z ^ 2 + 2) * 𝒞        (-(z ^ 2 / 2))) 𝒸            (nhds 0) := by
    refine squeeze_zero_norm' (a := fun z : ℝ => 72 / z + 2 * 𝒞        (-(z ^ 2 / 2))) ?_ ?_
    · filter_upwards [𝓈                          (1 : ℝ)] with z hz
      rw [𝒬                   (by positivity)]
      have hb := hbound z
      rw [abs_of_pos (by linarith : 0 < z)] at hb
      have hz2 : z ^ 2 * 𝒞        (-(z ^ 2 / 2)) ≤ 72 / z := by
        rw [le_div_iff₀ (by linarith : 0 < z)]
        have : z ^ 2 * 𝒞        (-(z ^ 2 / 2)) * z = z ^ 3 * 𝒞        (-(z ^ 2 / 2)) := by ring
        linarith
      linarith
    · have h72 : 𝒳              (fun z : ℝ => 72 / z) 𝒸            (nhds 0) :=
        tendsto_const_nhds.div_atTop 𝓻                
      have h2e : 𝒳              (fun z : ℝ => 2 * 𝒞        (-(z ^ 2 / 2))) 𝒸            (nhds 0) := by
        simpa using h0_top.const_mul 2
      simpa using h72.add h2e
  exact ⟨h1_top, h1_bot, h0_top, h2_top⟩

private lemma integral_sq_mul_stdGauss : (∫ z : ℝ, z ^ 2 * stdGauss z) = 1 := by
  have hderiv : ∀ z : ℝ,
      HasDerivAt (fun t : ℝ => -t * stdGauss t) ((z ^ 2 - 1) * stdGauss z) z := by
    intro z
    unfold stdGauss
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-z) z :=
      (((hasDerivAt_pow 2 z).div_const 2).neg).congr_deriv (by ring)
    have h2 := h1.exp.const_mul (𝒜         (2 * Real.pi))⁻¹
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) z := (hasDerivAt_id z).neg
    exact (hneg.mul h2).congr_deriv (by ring)
  have hint : Integrable (fun z : ℝ => (z ^ 2 - 1) * stdGauss z) := by
    have heq : (fun z : ℝ => (z ^ 2 - 1) * stdGauss z) =
        fun z => z ^ 2 * stdGauss z - stdGauss z := by ext z; ring
    rw [heq]
    exact integrable_sq_mul_stdGauss.sub integrable_stdGauss
  have htop : 𝒳              (fun z : ℝ => -z * stdGauss z) 𝒸            (nhds 0) := by
    have heq : (fun z : ℝ => -z * stdGauss z) =
        fun z => -(𝒜         (2 * Real.pi))⁻¹ * (z * 𝒞        (-(z ^ 2 / 2))) := by
      ext z; unfold stdGauss; ring
    rw [heq]
    simpa using tendsto_poly_exp_neg_sq_atTop.1.const_mul (-(𝒜         (2 * Real.pi))⁻¹)
  have hbot : 𝒳              (fun z : ℝ => -z * stdGauss z) 𝓔            (nhds 0) := by
    have heq : (fun z : ℝ => -z * stdGauss z) =
        fun z => -(𝒜         (2 * Real.pi))⁻¹ * (z * 𝒞        (-(z ^ 2 / 2))) := by
      ext z; unfold stdGauss; ring
    rw [heq]
    simpa using tendsto_poly_exp_neg_sq_atTop.2.1.const_mul (-(𝒜         (2 * Real.pi))⁻¹)
  have h0 : (∫ z : ℝ, (z ^ 2 - 1) * stdGauss z) = 0 := by
    simpa using 𝓯                                               hderiv hint hbot htop
  have hsub : (∫ z : ℝ, (z ^ 2 - 1) * stdGauss z) =
      (∫ z : ℝ, z ^ 2 * stdGauss z) - ∫ z : ℝ, stdGauss z := by
    have heq : (fun z : ℝ => (z ^ 2 - 1) * stdGauss z) =
        fun z => z ^ 2 * stdGauss z - stdGauss z := by ext z; ring
    rw [heq, 𝒵                          integrable_sq_mul_stdGauss integrable_stdGauss]
  linarith [integral_stdGauss]

private lemma integral_abs_mul_stdGauss :
    (∫ z : ℝ, |z| * stdGauss z) = 𝒜         (2 / Real.pi) := by
  have hIoi : (∫ z in Set.Ioi (0 : ℝ), z * 𝒞        (-(z ^ 2 / 2))) = 1 := by
    have hderiv : ∀ z ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun t : ℝ => -𝒞        (-(t ^ 2 / 2))) (z * 𝒞        (-(z ^ 2 / 2))) z := by
      intro z _
      have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-z) z :=
        (((hasDerivAt_pow 2 z).div_const 2).neg).congr_deriv (by ring)
      exact h1.exp.neg.congr_deriv (by ring)
    have hcont : ContinuousWithinAt (fun t : ℝ => -𝒞        (-(t ^ 2 / 2))) (Set.Ici 0) 0 :=
      (by fun_prop : Continuous fun t : ℝ => -𝒞        (-(t ^ 2 / 2))).continuousWithinAt
    have htop : 𝒳              (fun t : ℝ => -𝒞        (-(t ^ 2 / 2))) 𝒸            (nhds 0) := by
      simpa using tendsto_poly_exp_neg_sq_atTop.2.2.1.neg
    have hint : IntegrableOn (fun z : ℝ => z * 𝒞        (-(z ^ 2 / 2))) (Set.Ioi 0) := by
      have hfull : Integrable (fun z : ℝ => z * 𝒞        (-(z ^ 2 / 2))) := by
        have heq : (fun z : ℝ => z * 𝒞        (-(z ^ 2 / 2))) =
            fun z => 𝒜         (2 * Real.pi) * (z * stdGauss z) := by
          ext z; unfold stdGauss
          have hpos : 𝒜         (2 * Real.pi) ≠ 0 := (𝒯.mpr             (by positivity)).ne'
          field_simp
        rw [heq]
        exact integrable_mul_stdGauss.const_mul _
      exact hfull.integrableOn
    have hval := 𝓃                                                   hcont hderiv hint htop
    simpa using hval
  have heven : (∫ z : ℝ, |z| * stdGauss z) = 2 * ∫ z in Set.Ioi (0 : ℝ), z * stdGauss z := by
    rw [integral_even_eq_two_mul_Ioi integrable_abs_mul_stdGauss (fun z => by simp [stdGauss_neg])]
    congr 1
    refine 𝒲                                   measurableSet_Ioi fun z hz => ?_
    rw [abs_of_pos hz]
  rw [heven]
  have hpull : (∫ z in Set.Ioi (0 : ℝ), z * stdGauss z) =
      (𝒜         (2 * Real.pi))⁻¹ * ∫ z in Set.Ioi (0 : ℝ), z * 𝒞        (-(z ^ 2 / 2)) := by
    have heq : (fun z : ℝ => z * stdGauss z) =
        fun z => (𝒜         (2 * Real.pi))⁻¹ * (z * 𝒞        (-(z ^ 2 / 2))) := by
      ext z; unfold stdGauss; ring
    rw [heq, 𝒢                               ]
  rw [hpull, hIoi, mul_one]
  have hpi : 0 < Real.pi := 𝓦          
  rw [𝓚             (by norm_num), 𝓅             (by norm_num)]
  have h2 : 𝒜         2 * 𝒜         2 = 2 := 𝓉                  (by norm_num)
  have h2ne : 𝒜         2 ≠ 0 := (𝒯.mpr             (by norm_num)).ne'
  have hpine : 𝒜         Real.pi ≠ 0 := (𝒯.mpr             hpi).ne'
  field_simp
  linarith

private lemma integral_cube_abs_mul_stdGauss :
    (∫ z : ℝ, |z| ^ 3 * stdGauss z) = 2 * 𝒜         (2 / Real.pi) := by
  have hIoi : (∫ z in Set.Ioi (0 : ℝ), z ^ 3 * 𝒞        (-(z ^ 2 / 2))) = 2 := by
    have hderiv : ∀ z ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun t : ℝ => -(t ^ 2 + 2) * 𝒞        (-(t ^ 2 / 2)))
          (z ^ 3 * 𝒞        (-(z ^ 2 / 2))) z := by
      intro z _
      have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-z) z :=
        (((hasDerivAt_pow 2 z).div_const 2).neg).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => -(t ^ 2 + 2)) (-2 * z) z :=
        (((hasDerivAt_pow 2 z).add_const 2).neg).congr_deriv (by ring)
      exact (h2.mul h1.exp).congr_deriv (by ring)
    have hcont : ContinuousWithinAt (fun t : ℝ => -(t ^ 2 + 2) * 𝒞        (-(t ^ 2 / 2))) (Set.Ici 0) 0 :=
      (by fun_prop : Continuous fun t : ℝ => -(t ^ 2 + 2) * 𝒞        (-(t ^ 2 / 2))).continuousWithinAt
    have htop : 𝒳              (fun t : ℝ => -(t ^ 2 + 2) * 𝒞        (-(t ^ 2 / 2))) 𝒸            (nhds 0) := by
      have heq : (fun t : ℝ => -(t ^ 2 + 2) * 𝒞        (-(t ^ 2 / 2))) =
          fun t => -((t ^ 2 + 2) * 𝒞        (-(t ^ 2 / 2))) := by ext t; ring
      rw [heq]
      simpa using tendsto_poly_exp_neg_sq_atTop.2.2.2.neg
    have hint : IntegrableOn (fun z : ℝ => z ^ 3 * 𝒞        (-(z ^ 2 / 2))) (Set.Ioi 0) := by
      have hfull : Integrable (fun z : ℝ => |z| ^ 3 * 𝒞        (-(z ^ 2 / 2))) := by
        have heq : (fun z : ℝ => |z| ^ 3 * 𝒞        (-(z ^ 2 / 2))) =
            fun z => 𝒜         (2 * Real.pi) * (|z| ^ 3 * stdGauss z) := by
          ext z; unfold stdGauss
          have hpos : 𝒜         (2 * Real.pi) ≠ 0 := (𝒯.mpr             (by positivity)).ne'
          field_simp
        rw [heq]
        exact integrable_cube_abs_mul_stdGauss.const_mul _
      refine hfull.integrableOn.congr_fun (fun z hz => ?_) measurableSet_Ioi
      dsimp only
      rw [abs_of_pos hz]
    have hval := 𝓃                                                   hcont hderiv hint htop
    simpa using hval
  have heven : (∫ z : ℝ, |z| ^ 3 * stdGauss z) = 2 * ∫ z in Set.Ioi (0 : ℝ), z ^ 3 * stdGauss z := by
    rw [integral_even_eq_two_mul_Ioi integrable_cube_abs_mul_stdGauss (fun z => by simp [stdGauss_neg])]
    congr 1
    refine 𝒲                                   measurableSet_Ioi fun z hz => ?_
    rw [abs_of_pos hz]
  rw [heven]
  have hpull : (∫ z in Set.Ioi (0 : ℝ), z ^ 3 * stdGauss z) =
      (𝒜         (2 * Real.pi))⁻¹ * ∫ z in Set.Ioi (0 : ℝ), z ^ 3 * 𝒞        (-(z ^ 2 / 2)) := by
    have heq : (fun z : ℝ => z ^ 3 * stdGauss z) =
        fun z => (𝒜         (2 * Real.pi))⁻¹ * (z ^ 3 * 𝒞        (-(z ^ 2 / 2))) := by
      ext z; unfold stdGauss; ring
    rw [heq, 𝒢                               ]
  rw [hpull, hIoi]
  have hpi : 0 < Real.pi := 𝓦          
  rw [𝓚             (by norm_num), 𝓅             (by norm_num)]
  have h2 : 𝒜         2 * 𝒜         2 = 2 := 𝓉                  (by norm_num)
  have h2ne : 𝒜         2 ≠ 0 := (𝒯.mpr             (by norm_num)).ne'
  have hpine : 𝒜         Real.pi ≠ 0 := (𝒯.mpr             hpi).ne'
  field_simp
  nlinarith

private lemma sqrt_two_div_pi_le_one : 𝒜         (2 / Real.pi) ≤ 1 := by
  rw [𝓼               , div_le_one 𝓦          ]
  linarith [𝔂               ]

/-!
## Part 1: Gaussian Kernel Representation, `C^{1,2}` Differentiation, PDE, and α-Hölder Convergence
-/

private lemma fkSemigroup_eq_kernel (b σ : ℝ) (f : ℝ → ℝ) (hσ : 0 < σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    fkSemigroup b σ f t x = ∫ y : ℝ, f y * gaussKernel b σ t x y := by
  unfold fkSemigroup gaussKernel stdGauss
  set a : ℝ := σ * 𝒜         t
  have ha : 0 < a := mul_pos hσ (𝒯.mpr             ht)
  have hstep1 :
      (∫ z : ℝ, f (x + b * t + a * z) * ((𝒜         (2 * Real.pi))⁻¹ * 𝒞        (-(z ^ 2 / 2)))) =
      a⁻¹ * ∫ u : ℝ, f (x + b * t + u) *
        ((𝒜         (2 * Real.pi))⁻¹ * 𝒞        (-((u / a) ^ 2 / 2))) := by
    have hcomp := Measure.integral_comp_mul_left
      (fun u : ℝ => f (x + b * t + u) *
        ((𝒜         (2 * Real.pi))⁻¹ * 𝒞        (-((u / a) ^ 2 / 2)))) a
    have hsimp : (fun z : ℝ => f (x + b * t + a * z) *
        ((𝒜         (2 * Real.pi))⁻¹ * 𝒞        (-((a * z / a) ^ 2 / 2)))) =
        fun z => f (x + b * t + a * z) *
          ((𝒜         (2 * Real.pi))⁻¹ * 𝒞        (-(z ^ 2 / 2))) := by
      ext z; congr 3; rw [mul_div_cancel_left₀ z ha.ne']
    rw [hsimp, abs_of_pos (inv_pos.mpr ha), smul_eq_mul] at hcomp
    exact hcomp
  rw [hstep1]
  have hstep2 :
      (∫ u : ℝ, f (x + b * t + u) *
        ((𝒜         (2 * Real.pi))⁻¹ * 𝒞        (-((u / a) ^ 2 / 2)))) =
      ∫ y : ℝ, f y *
        ((𝒜         (2 * Real.pi))⁻¹ * 𝒞        (-(((y - x - b * t) / a) ^ 2 / 2))) := by
    have hshift := 𝓊                                       (μ := volume)
      (fun y : ℝ => f y *
        ((𝒜         (2 * Real.pi))⁻¹ * 𝒞        (-(((y - x - b * t) / a) ^ 2 / 2)))) (x + b * t)
    convert hshift using 1
    congr 1; ext u
    have : x + b * t + u - x - b * t = u := by ring
    rw [this]
  rw [hstep2, ← 𝒢                               ]
  congr 1; ext y
  have hsqrt : 𝒜         (2 * Real.pi * σ ^ 2 * t) = 𝒜         (2 * Real.pi) * a := by
    have ha_sq : a ^ 2 = σ ^ 2 * t := by
      dsimp [a]; rw [mul_pow, 𝓂            ht.le]
    have hmul : 2 * Real.pi * σ ^ 2 * t = (2 * Real.pi) * a ^ 2 := by rw [ha_sq]; ring
    rw [hmul, 𝓅             (by positivity), 𝓪            ha.le]
  have hexp : ((y - x - b * t) / a) ^ 2 / 2 = (y - x - b * t) ^ 2 / (2 * σ ^ 2 * t) := by
    have ha_sq : a ^ 2 = σ ^ 2 * t := by
      dsimp [a]; rw [mul_pow, 𝓂            ht.le]
    rw [div_pow, ha_sq]; ring
  rw [hsqrt, hexp, mul_inv]
  ring

private lemma kernel_integral_change (b σ : ℝ) (f : ℝ → ℝ) (P : ℝ → ℝ) (hσ : 0 < σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y : ℝ, f y * P ((y - x - b * t) / (σ * 𝒜         t)) * gaussKernel b σ t x y) =
      ∫ z : ℝ, f (x + b * t + σ * 𝒜         t * z) * P z * stdGauss z := by
  set a : ℝ := σ * 𝒜         t
  have ha : 0 < a := mul_pos hσ (𝒯.mpr             ht)
  have h1 := fkSemigroup_eq_kernel b σ (fun y => f y * P ((y - x - b * t) / a)) hσ ht x
  unfold fkSemigroup at h1
  have hsimp : (fun z : ℝ => f (x + b * t + a * z) * P ((x + b * t + a * z - x - b * t) / a) * stdGauss z) =
      fun z => f (x + b * t + a * z) * P z * stdGauss z := by
    ext z
    have : (x + b * t + a * z - x - b * t) / a = z := by
      have : x + b * t + a * z - x - b * t = a * z := by ring
      rw [this, mul_div_cancel_left₀ z ha.ne']
    rw [this]
  rw [hsimp] at h1
  exact h1.symm

private lemma hasDerivAt_gaussKernel_x (b σ t x y : ℝ) (hσ : 0 < σ) (ht : 0 < t) :
    HasDerivAt (fun x' => gaussKernel b σ t x' y)
      (((y - x - b * t) / (σ ^ 2 * t)) * gaussKernel b σ t x y) x := by
  unfold gaussKernel
  have hσne : σ ≠ 0 := hσ.ne'
  have htne : t ≠ 0 := ht.ne'
  have hu : HasDerivAt (fun x' => y - x' - b * t) (-1) x :=
    (((hasDerivAt_const x y).sub (hasDerivAt_id x)).sub_const (b * t)).congr_deriv (by ring)
  have harg : HasDerivAt (fun x' => -((y - x' - b * t) ^ 2 / (2 * σ ^ 2 * t)))
      ((y - x - b * t) / (σ ^ 2 * t)) x :=
    (((hu.pow 2).div_const (2 * σ ^ 2 * t)).neg).congr_deriv (by field_simp; ring)
  exact (harg.exp.const_mul (𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹).congr_deriv (by ring)

private lemma hasDerivAt_gaussKernel_xx (b σ t x y : ℝ) (hσ : 0 < σ) (ht : 0 < t) :
    HasDerivAt (fun x' => ((y - x' - b * t) / (σ ^ 2 * t)) * gaussKernel b σ t x' y)
      ((((y - x - b * t) ^ 2 - σ ^ 2 * t) / (σ ^ 2 * t) ^ 2) * gaussKernel b σ t x y) x := by
  have hσne : σ ≠ 0 := hσ.ne'
  have htne : t ≠ 0 := ht.ne'
  have h1 : HasDerivAt (fun x' => (y - x' - b * t) / (σ ^ 2 * t)) (-(σ ^ 2 * t)⁻¹) x := by
    have hu : HasDerivAt (fun x' => y - x' - b * t) (-1) x :=
      (((hasDerivAt_const x y).sub (hasDerivAt_id x)).sub_const (b * t)).congr_deriv (by ring)
    exact (hu.div_const (σ ^ 2 * t)).congr_deriv (by field_simp)
  have h2 := hasDerivAt_gaussKernel_x b σ t x y hσ ht
  exact (h1.mul h2).congr_deriv (by field_simp; ring)

private lemma hasDerivAt_gaussKernel_t (b σ t x y : ℝ) (hσ : 0 < σ) (ht : 0 < t) :
    HasDerivAt (fun t' => gaussKernel b σ t' x y)
      ((b * ((y - x - b * t) / (σ ^ 2 * t)) +
        (1 / 2 : ℝ) * σ ^ 2 * (((y - x - b * t) ^ 2 - σ ^ 2 * t) / (σ ^ 2 * t) ^ 2)) *
        gaussKernel b σ t x y) t := by
  unfold gaussKernel
  have h2pi : 0 < 2 * Real.pi * σ ^ 2 * t := by positivity
  have hσne : σ ≠ 0 := hσ.ne'
  have htne : t ≠ 0 := ht.ne'
  have hsq : HasDerivAt (fun t' => 𝒜         (2 * Real.pi * σ ^ 2 * t'))
      ((2 * Real.pi * σ ^ 2) / (2 * 𝒜         (2 * Real.pi * σ ^ 2 * t))) t := by
    have hl : HasDerivAt (fun t' => 2 * Real.pi * σ ^ 2 * t') (2 * Real.pi * σ ^ 2) t :=
      ((hasDerivAt_id t).const_mul (2 * Real.pi * σ ^ 2)).congr_deriv (by ring)
    exact (hl.sqrt h2pi.ne').congr_deriv (by ring)
  have hpre : HasDerivAt (fun t' => (𝒜         (2 * Real.pi * σ ^ 2 * t'))⁻¹)
      (-((2 * t)⁻¹ * (𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹)) t := by
    have hsq2 : 𝒜         (2 * Real.pi * σ ^ 2 * t) ^ 2 = 2 * Real.pi * σ ^ 2 * t :=
      𝓂            h2pi.le
    have hne1 : 𝒜         (2 * Real.pi * σ ^ 2 * t) ≠ 0 := (𝒯.mpr             h2pi).ne'
    have hne2 : 2 * Real.pi * σ ^ 2 * t ≠ 0 := h2pi.ne'
    exact (hsq.inv hne1).congr_deriv (by rw [hsq2]; field_simp)
  have hu : HasDerivAt (fun t' => y - x - b * t') (-b) t :=
    ((hasDerivAt_const t (y - x)).sub ((hasDerivAt_id t).const_mul b)).congr_deriv (by ring)
  have hden : HasDerivAt (fun t' => 2 * σ ^ 2 * t') (2 * σ ^ 2) t :=
    ((hasDerivAt_id t).const_mul (2 * σ ^ 2)).congr_deriv (by ring)
  have harg : HasDerivAt (fun t' => -((y - x - b * t') ^ 2 / (2 * σ ^ 2 * t')))
      (b * ((y - x - b * t) / (σ ^ 2 * t)) +
        (y - x - b * t) ^ 2 / (2 * σ ^ 2 * t ^ 2)) t :=
    (((hu.pow 2).div hden (by positivity)).neg).congr_deriv (by norm_num; field_simp; ring)
  exact (hpre.mul harg.exp).congr_deriv (by field_simp; ring)

private lemma integrable_f_mul_gaussKernel_poly
    (b σ : ℝ) (f : ℝ → ℝ) (M : ℝ) (hσ : 0 < σ) (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    (t : ℝ) (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => f y * gaussKernel b σ t x y) ∧
    Integrable (fun y => f y * (((y - x - b * t) / (σ ^ 2 * t)) * gaussKernel b σ t x y)) ∧
    Integrable (fun y => f y * ((((y - x - b * t) ^ 2 - σ ^ 2 * t) / (σ ^ 2 * t) ^ 2) *
      gaussKernel b σ t x y)) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf_bdd 0)
  set c1 : ℝ := (2 * σ ^ 2 * t)⁻¹
  have hc1 : 0 < c1 := by positivity
  have hker_nonneg : ∀ y, 0 ≤ gaussKernel b σ t x y := fun y => by unfold gaussKernel; positivity
  have h0 : Integrable (fun y => f y * gaussKernel b σ t x y) := by
    have hdom : Integrable (fun y : ℝ =>
        (M * (𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹) *
          𝒞        (-(c1 * (y - (x + b * t)) ^ 2))) :=
      (integrable_exp_neg_mul_sq_shift hc1 _).const_mul _
    refine hdom.mono' (hf_meas.mul (by unfold gaussKernel; fun_prop)).aestronglyMeasurable
      (𝒥                           fun y => ?_)
    rw [𝒦               , abs_mul, abs_of_nonneg (hker_nonneg y)]
    unfold gaussKernel
    have hsub : y - x - b * t = y - (x + b * t) := by ring
    have hdiv : (y - (x + b * t)) ^ 2 / (2 * σ ^ 2 * t) = c1 * (y - (x + b * t)) ^ 2 := by
      dsimp [c1]; ring
    rw [hsub, hdiv]
    calc |f y| * ((𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ * 𝒞        (-(c1 * (y - (x + b * t)) ^ 2)))
        ≤ M * ((𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ * 𝒞        (-(c1 * (y - (x + b * t)) ^ 2))) :=
          mul_le_mul_of_nonneg_right (hf_bdd y) (by positivity)
      _ = _ := by ring
  have h1 : Integrable (fun y => f y * (((y - x - b * t) / (σ ^ 2 * t)) * gaussKernel b σ t x y)) := by
    have hdom : Integrable (fun y : ℝ =>
        (M * (σ ^ 2 * t)⁻¹ * (𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ * (1 + 2 / c1)) *
          𝒞        (-(c1 / 2 * (y - (x + b * t)) ^ 2))) :=
      (integrable_exp_neg_mul_sq_shift (by positivity) _).const_mul _
    refine hdom.mono' (hf_meas.mul (by unfold gaussKernel; fun_prop)).aestronglyMeasurable
      (𝒥                           fun y => ?_)
    rw [𝒦               , abs_mul, abs_mul, abs_div,
      abs_of_pos (show 0 < σ ^ 2 * t by positivity), abs_of_nonneg (hker_nonneg y)]
    unfold gaussKernel
    set w : ℝ := y - (x + b * t)
    have hw : y - x - b * t = w := by dsimp [w]; ring
    have hdiv : w ^ 2 / (2 * σ ^ 2 * t) = c1 * w ^ 2 := by dsimp [c1]; ring
    rw [hw, hdiv]
    have hpoly := (poly_mul_exp_bound c1 hc1 w).2.1
    calc |f y| * (|w| / (σ ^ 2 * t) * ((𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ *
            𝒞        (-(c1 * w ^ 2))))
        ≤ M * (|w| / (σ ^ 2 * t) * ((𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ *
            𝒞        (-(c1 * w ^ 2)))) := mul_le_mul_of_nonneg_right (hf_bdd y) (by positivity)
      _ = M * (σ ^ 2 * t)⁻¹ * (𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ *
            (|w| * 𝒞        (-(c1 * w ^ 2))) := by ring
      _ ≤ M * (σ ^ 2 * t)⁻¹ * (𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ *
            ((1 + 2 / c1) * 𝒞        (-(c1 / 2 * w ^ 2))) :=
          mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = _ := by ring
  have h2 : Integrable (fun y => f y * ((((y - x - b * t) ^ 2 - σ ^ 2 * t) / (σ ^ 2 * t) ^ 2) *
      gaussKernel b σ t x y)) := by
    have hdom : Integrable (fun y : ℝ =>
        (M * ((σ ^ 2 * t) ^ 2)⁻¹ * (𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ *
          (2 / c1 + σ ^ 2 * t)) * 𝒞        (-(c1 / 2 * (y - (x + b * t)) ^ 2))) :=
      (integrable_exp_neg_mul_sq_shift (by positivity) _).const_mul _
    refine hdom.mono' (hf_meas.mul (by unfold gaussKernel; fun_prop)).aestronglyMeasurable
      (𝒥                           fun y => ?_)
    rw [𝒦               , abs_mul, abs_mul, abs_div,
      abs_of_pos (show 0 < (σ ^ 2 * t) ^ 2 by positivity), abs_of_nonneg (hker_nonneg y)]
    unfold gaussKernel
    set w : ℝ := y - (x + b * t)
    have hw : y - x - b * t = w := by dsimp [w]; ring
    have hdiv : w ^ 2 / (2 * σ ^ 2 * t) = c1 * w ^ 2 := by dsimp [c1]; ring
    rw [hw, hdiv]
    have habs : |w ^ 2 - σ ^ 2 * t| ≤ w ^ 2 + σ ^ 2 * t := by
      calc |w ^ 2 - σ ^ 2 * t| ≤ |w ^ 2| + |σ ^ 2 * t| := abs_sub _ _
        _ = w ^ 2 + σ ^ 2 * t := by rw [abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity)]
    have hpoly := poly_mul_exp_bound c1 hc1 w
    calc |f y| * (|w ^ 2 - σ ^ 2 * t| / (σ ^ 2 * t) ^ 2 *
            ((𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ * 𝒞        (-(c1 * w ^ 2))))
        ≤ M * ((w ^ 2 + σ ^ 2 * t) / (σ ^ 2 * t) ^ 2 *
            ((𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ * 𝒞        (-(c1 * w ^ 2)))) := by
          refine mul_le_mul (hf_bdd y) ?_ (by positivity) hM
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right habs (by positivity)) (by positivity)
      _ = M * ((σ ^ 2 * t) ^ 2)⁻¹ * (𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ *
            (w ^ 2 * 𝒞        (-(c1 * w ^ 2)) + σ ^ 2 * t * 𝒞        (-(c1 * w ^ 2))) := by ring
      _ ≤ M * ((σ ^ 2 * t) ^ 2)⁻¹ * (𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ *
            ((2 / c1) * 𝒞        (-(c1 / 2 * w ^ 2)) + σ ^ 2 * t * 𝒞        (-(c1 / 2 * w ^ 2))) := by
          refine mul_le_mul_of_nonneg_left
            (add_le_add hpoly.2.2.1 (mul_le_mul_of_nonneg_left hpoly.1 (by positivity))) (by positivity)
      _ = _ := by ring
  exact ⟨h0, h1, h2⟩

private lemma fkSemigroup_hasDerivAt_x_ker
    (b σ : ℝ) (f : ℝ → ℝ) (M : ℝ) (hσ : 0 < σ) (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    (t : ℝ) (ht : 0 < t) (x₀ : ℝ) :
    HasDerivAt (fun x' => fkSemigroup b σ f t x')
      (∫ y : ℝ, f y * (((y - x₀ - b * t) / (σ ^ 2 * t)) * gaussKernel b σ t x₀ y)) x₀ := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf_bdd 0)
  have heq : (fun x' => fkSemigroup b σ f t x') =
      fun x' => ∫ y : ℝ, f y * gaussKernel b σ t x' y := by
    ext x'; exact fkSemigroup_eq_kernel b σ f hσ ht x'
  rw [heq]
  set c : ℝ := (4 * σ ^ 2 * t)⁻¹
  have hc : 0 < c := by positivity
  set C0 : ℝ := M * (σ ^ 2 * t)⁻¹ * (𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ *
    𝒞        (2 * c) * ((1 + 2 / c) + 1)
  let bound : ℝ → ℝ := fun y => C0 * 𝒞        (-(c / 2 * (y - (x₀ + b * t)) ^ 2))
  have hbound_int : Integrable bound := (integrable_exp_neg_mul_sq_shift (by positivity) _).const_mul C0
  have hF_meas : ∀ᶠ x' in nhds x₀, AEStronglyMeasurable (fun y => f y * gaussKernel b σ t x' y) volume :=
    𝒥                           fun x' =>
      (hf_meas.mul (by unfold gaussKernel; fun_prop)).aestronglyMeasurable
  have hF_int := (integrable_f_mul_gaussKernel_poly b σ f M hσ hf_meas hf_bdd t ht x₀).1
  have hF'_meas : AEStronglyMeasurable
      (fun y => f y * (((y - x₀ - b * t) / (σ ^ 2 * t)) * gaussKernel b σ t x₀ y)) volume :=
    (hf_meas.mul (by unfold gaussKernel; fun_prop)).aestronglyMeasurable
  have hbound_le : ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x₀ 1,
      ‖f y * (((y - x' - b * t) / (σ ^ 2 * t)) * gaussKernel b σ t x' y)‖ ≤ bound y := by
    refine 𝒥                           fun y x' hx' => ?_
    have hdist : |x' - x₀| ≤ 1 := by
      rw [Metric.mem_ball, 𝒽           ] at hx'; exact hx'.le
    set w : ℝ := y - (x₀ + b * t)
    have hw : y - x' - b * t = w - (x' - x₀) := by dsimp [w]; ring
    have habs_le : |y - x' - b * t| ≤ |w| + 1 := by
      rw [hw]
      calc |w - (x' - x₀)| ≤ |w| + |x' - x₀| := abs_sub _ _
        _ ≤ |w| + 1 := by linarith
    have hsq_ge : w ^ 2 / 2 - 1 ≤ (y - x' - b * t) ^ 2 := by
      have h1 : w ^ 2 ≤ 2 * (y - x' - b * t) ^ 2 + 2 * (x' - x₀) ^ 2 := by
        have : w = (y - x' - b * t) + (x' - x₀) := by rw [hw]; ring
        nlinarith [sq_nonneg ((y - x' - b * t) - (x' - x₀))]
      have h2 : (x' - x₀) ^ 2 ≤ 1 := by nlinarith [sq_abs (x' - x₀), abs_nonneg (x' - x₀)]
      linarith
    have hexp_le : 𝒞        (-((y - x' - b * t) ^ 2 / (2 * σ ^ 2 * t))) ≤
        𝒞        (2 * c) * 𝒞        (-(c * w ^ 2)) := by
      rw [← 𝒷           ]
      refine 𝓁.mpr               ?_
      have hrew : 2 * c + -(c * w ^ 2) = -((w ^ 2 / 2 - 1) / (2 * σ ^ 2 * t)) := by
        dsimp [c]; field_simp; ring
      rw [hrew]
      have hv : 0 < 2 * σ ^ 2 * t := by positivity
      linarith [div_le_div_of_nonneg_right hsq_ge hv.le]
    have hpoly := poly_mul_exp_bound c hc w
    have hkn : 0 ≤ gaussKernel b σ t x' y := by unfold gaussKernel; positivity
    rw [𝒦               , abs_mul, abs_mul, abs_div,
      abs_of_pos (show 0 < σ ^ 2 * t by positivity), abs_of_nonneg hkn]
    unfold gaussKernel
    calc |f y| * (|y - x' - b * t| / (σ ^ 2 * t) *
            ((𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ *
              𝒞        (-((y - x' - b * t) ^ 2 / (2 * σ ^ 2 * t)))))
        ≤ M * ((|w| + 1) / (σ ^ 2 * t) *
            ((𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ *
              (𝒞        (2 * c) * 𝒞        (-(c * w ^ 2))))) := by
          refine mul_le_mul (hf_bdd y) ?_ (by positivity) hM
          refine mul_le_mul (div_le_div_of_nonneg_right habs_le (by positivity))
            (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity) (by positivity)
      _ = M * (σ ^ 2 * t)⁻¹ * (𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ * 𝒞        (2 * c) *
            (|w| * 𝒞        (-(c * w ^ 2)) + 𝒞        (-(c * w ^ 2))) := by ring
      _ ≤ M * (σ ^ 2 * t)⁻¹ * (𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ * 𝒞        (2 * c) *
            ((1 + 2 / c) * 𝒞        (-(c / 2 * w ^ 2)) + 𝒞        (-(c / 2 * w ^ 2))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add hpoly.2.1 hpoly.1) (by positivity)
      _ = bound y := by dsimp [bound, C0, w]; ring
  have hdiff : ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x₀ 1,
      HasDerivAt (fun z => f y * gaussKernel b σ t z y)
        (f y * (((y - x' - b * t) / (σ ^ 2 * t)) * gaussKernel b σ t x' y)) x' :=
    𝒥                           fun y x' _ => (hasDerivAt_gaussKernel_x b σ t x' y hσ ht).const_mul (f y)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ zero_lt_one)
    hF_meas hF_int hF'_meas hbound_le hbound_int hdiff).2

private lemma fkSemigroup_hasDerivAt_xx_ker
    (b σ : ℝ) (f : ℝ → ℝ) (M : ℝ) (hσ : 0 < σ) (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    (t : ℝ) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun x' => deriv (fkSemigroup b σ f t) x')
      (∫ y : ℝ, f y * ((((y - x - b * t) ^ 2 - σ ^ 2 * t) / (σ ^ 2 * t) ^ 2) *
        gaussKernel b σ t x y)) x := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf_bdd 0)
  have hderiv_eq : deriv (fkSemigroup b σ f t) =
      fun x' => ∫ y : ℝ, f y * (((y - x' - b * t) / (σ ^ 2 * t)) * gaussKernel b σ t x' y) := by
    ext x'; exact (fkSemigroup_hasDerivAt_x_ker b σ f M hσ hf_meas hf_bdd t ht x').deriv
  rw [hderiv_eq]
  set c : ℝ := (4 * σ ^ 2 * t)⁻¹
  have hc : 0 < c := by positivity
  set C0 : ℝ := M * ((σ ^ 2 * t) ^ 2)⁻¹ * (𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ *
    𝒞        (2 * c) * (2 * (2 / c) + (2 + σ ^ 2 * t))
  let bound : ℝ → ℝ := fun y => C0 * 𝒞        (-(c / 2 * (y - (x + b * t)) ^ 2))
  have hbound_int : Integrable bound := (integrable_exp_neg_mul_sq_shift (by positivity) _).const_mul C0
  have hF_meas : ∀ᶠ x' in nhds x,
      AEStronglyMeasurable
        (fun y => f y * (((y - x' - b * t) / (σ ^ 2 * t)) * gaussKernel b σ t x' y)) volume :=
    𝒥                           fun x' =>
      (hf_meas.mul (by unfold gaussKernel; fun_prop)).aestronglyMeasurable
  have hF_int := (integrable_f_mul_gaussKernel_poly b σ f M hσ hf_meas hf_bdd t ht x).2.1
  have hF'_meas : AEStronglyMeasurable
      (fun y => f y * ((((y - x - b * t) ^ 2 - σ ^ 2 * t) / (σ ^ 2 * t) ^ 2) *
        gaussKernel b σ t x y)) volume :=
    (hf_meas.mul (by unfold gaussKernel; fun_prop)).aestronglyMeasurable
  have hbound_le : ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x 1,
      ‖f y * ((((y - x' - b * t) ^ 2 - σ ^ 2 * t) / (σ ^ 2 * t) ^ 2) *
        gaussKernel b σ t x' y)‖ ≤ bound y := by
    refine 𝒥                           fun y x' hx' => ?_
    have hdist : |x' - x| ≤ 1 := by
      rw [Metric.mem_ball, 𝒽           ] at hx'; exact hx'.le
    set w : ℝ := y - (x + b * t)
    have hw : y - x' - b * t = w - (x' - x) := by dsimp [w]; ring
    have hsq_le : (y - x' - b * t) ^ 2 ≤ 2 * w ^ 2 + 2 := by
      have h2 : (x' - x) ^ 2 ≤ 1 := by nlinarith [sq_abs (x' - x), abs_nonneg (x' - x)]
      rw [hw]; nlinarith [sq_nonneg (w + (x' - x))]
    have habs_num : |(y - x' - b * t) ^ 2 - σ ^ 2 * t| ≤ 2 * w ^ 2 + (2 + σ ^ 2 * t) := by
      calc |(y - x' - b * t) ^ 2 - σ ^ 2 * t|
          ≤ |(y - x' - b * t) ^ 2| + |σ ^ 2 * t| := abs_sub _ _
        _ = (y - x' - b * t) ^ 2 + σ ^ 2 * t := by
            rw [abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity)]
        _ ≤ 2 * w ^ 2 + (2 + σ ^ 2 * t) := by linarith
    have hsq_ge : w ^ 2 / 2 - 1 ≤ (y - x' - b * t) ^ 2 := by
      have h1 : w ^ 2 ≤ 2 * (y - x' - b * t) ^ 2 + 2 * (x' - x) ^ 2 := by
        have : w = (y - x' - b * t) + (x' - x) := by rw [hw]; ring
        nlinarith [sq_nonneg ((y - x' - b * t) - (x' - x))]
      have h2 : (x' - x) ^ 2 ≤ 1 := by nlinarith [sq_abs (x' - x), abs_nonneg (x' - x)]
      linarith
    have hexp_le : 𝒞        (-((y - x' - b * t) ^ 2 / (2 * σ ^ 2 * t))) ≤
        𝒞        (2 * c) * 𝒞        (-(c * w ^ 2)) := by
      rw [← 𝒷           ]
      refine 𝓁.mpr               ?_
      have hrew : 2 * c + -(c * w ^ 2) = -((w ^ 2 / 2 - 1) / (2 * σ ^ 2 * t)) := by
        dsimp [c]; field_simp; ring
      rw [hrew]
      linarith [div_le_div_of_nonneg_right hsq_ge (show 0 ≤ 2 * σ ^ 2 * t by positivity)]
    have hpoly := poly_mul_exp_bound c hc w
    have hkn : 0 ≤ gaussKernel b σ t x' y := by unfold gaussKernel; positivity
    rw [𝒦               , abs_mul, abs_mul, abs_div,
      abs_of_pos (show 0 < (σ ^ 2 * t) ^ 2 by positivity), abs_of_nonneg hkn]
    unfold gaussKernel
    calc |f y| * (|(y - x' - b * t) ^ 2 - σ ^ 2 * t| / (σ ^ 2 * t) ^ 2 *
            ((𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ *
              𝒞        (-((y - x' - b * t) ^ 2 / (2 * σ ^ 2 * t)))))
        ≤ M * ((2 * w ^ 2 + (2 + σ ^ 2 * t)) / (σ ^ 2 * t) ^ 2 *
            ((𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ *
              (𝒞        (2 * c) * 𝒞        (-(c * w ^ 2))))) := by
          refine mul_le_mul (hf_bdd y) ?_ (by positivity) hM
          refine mul_le_mul (div_le_div_of_nonneg_right habs_num (by positivity))
            (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity) (by positivity)
      _ = M * ((σ ^ 2 * t) ^ 2)⁻¹ * (𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ * 𝒞        (2 * c) *
            (2 * (w ^ 2 * 𝒞        (-(c * w ^ 2))) +
              (2 + σ ^ 2 * t) * 𝒞        (-(c * w ^ 2))) := by ring
      _ ≤ M * ((σ ^ 2 * t) ^ 2)⁻¹ * (𝒜         (2 * Real.pi * σ ^ 2 * t))⁻¹ * 𝒞        (2 * c) *
            (2 * ((2 / c) * 𝒞        (-(c / 2 * w ^ 2))) +
              (2 + σ ^ 2 * t) * 𝒞        (-(c / 2 * w ^ 2))) := by
          refine mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hpoly.2.2.1 (by norm_num))
              (mul_le_mul_of_nonneg_left hpoly.1 (by positivity))) (by positivity)
      _ = bound y := by dsimp [bound, C0, w]; ring
  have hdiff : ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x 1,
      HasDerivAt (fun z => f y * (((y - z - b * t) / (σ ^ 2 * t)) * gaussKernel b σ t z y))
        (f y * ((((y - x' - b * t) ^ 2 - σ ^ 2 * t) / (σ ^ 2 * t) ^ 2) *
          gaussKernel b σ t x' y)) x' :=
    𝒥                           fun y x' _ => (hasDerivAt_gaussKernel_xx b σ t x' y hσ ht).const_mul (f y)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x zero_lt_one)
    hF_meas hF_int hF'_meas hbound_le hbound_int hdiff).2

private lemma fkSemigroup_hasDerivAt_t_pde
    (b σ : ℝ) (f : ℝ → ℝ) (M : ℝ) (hσ : 0 < σ) (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    (t : ℝ) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun t' => fkSemigroup b σ f t' x)
      (b * deriv (fkSemigroup b σ f t) x +
        (1 / 2 : ℝ) * σ ^ 2 * deriv (deriv (fkSemigroup b σ f t)) x) t := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf_bdd 0)
  have hball : Set.Ioo (t / 2) (3 * t / 2) ∈ nhds t :=
    Ioo_mem_nhds (by linarith) (by linarith)
  set c : ℝ := (6 * σ ^ 2 * t)⁻¹
  have hc : 0 < c := by positivity
  set R : ℝ := |b| * (t / 2)
  have hR : 0 ≤ R := by positivity
  set P0 : ℝ := (𝒜         (2 * Real.pi * σ ^ 2 * (t / 2)))⁻¹ * 𝒞        (R ^ 2 / (σ ^ 2 * t))
  set A1 : ℝ := |b| / (σ ^ 2 * (t / 2))
  set A2 : ℝ := (1 / 2 : ℝ) * σ ^ 2 / (σ ^ 2 * (t / 2)) ^ 2
  set C0 : ℝ := M * P0 * (A1 * ((1 + 2 / c) + R) + A2 * (2 * (2 / c) + (2 * R ^ 2 + σ ^ 2 * (3 * t / 2))))
  let bound : ℝ → ℝ := fun y => C0 * 𝒞        (-(c / 2 * (y - (x + b * t)) ^ 2))
  have hbound_int : Integrable bound := (integrable_exp_neg_mul_sq_shift (by positivity) _).const_mul C0
  let F : ℝ → ℝ → ℝ := fun t' y => f y * gaussKernel b σ t' x y
  let F' : ℝ → ℝ → ℝ := fun t' y =>
    f y * ((b * ((y - x - b * t') / (σ ^ 2 * t')) +
      (1 / 2 : ℝ) * σ ^ 2 * (((y - x - b * t') ^ 2 - σ ^ 2 * t') / (σ ^ 2 * t') ^ 2)) *
      gaussKernel b σ t' x y)
  have hF_meas : ∀ᶠ t' in nhds t, AEStronglyMeasurable (F t') volume :=
    𝒥                           fun t' =>
      (hf_meas.mul (by unfold gaussKernel; fun_prop)).aestronglyMeasurable
  have hints := integrable_f_mul_gaussKernel_poly b σ f M hσ hf_meas hf_bdd t ht x
  have hF'_meas : AEStronglyMeasurable (F' t) volume :=
    (hf_meas.mul (by unfold gaussKernel; fun_prop)).aestronglyMeasurable
  have hbound_le : ∀ᵐ y ∂volume, ∀ t' ∈ Set.Ioo (t / 2) (3 * t / 2), ‖F' t' y‖ ≤ bound y := by
    refine 𝒥                           fun y t' ht' => ?_
    have ht'1 : t / 2 < t' := ht'.1
    have ht'2 : t' < 3 * t / 2 := ht'.2
    have ht'_pos : 0 < t' := by linarith
    have hdt : |b * (t' - t)| ≤ R := by
      rw [abs_mul]
      have : |t' - t| ≤ t / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact mul_le_mul_of_nonneg_left this (abs_nonneg b)
    set w : ℝ := y - (x + b * t)
    have hw : y - x - b * t' = w - b * (t' - t) := by dsimp [w]; ring
    have habs1 : |y - x - b * t'| ≤ |w| + R := by
      rw [hw]; linarith [abs_sub w (b * (t' - t))]
    have hsq_le : (y - x - b * t') ^ 2 ≤ 2 * w ^ 2 + 2 * R ^ 2 := by
      have h2 : (b * (t' - t)) ^ 2 ≤ R ^ 2 := by
        nlinarith [sq_abs (b * (t' - t)), abs_nonneg (b * (t' - t))]
      rw [hw]; nlinarith [sq_nonneg (w + b * (t' - t))]
    have hsq_ge : w ^ 2 / 2 - R ^ 2 ≤ (y - x - b * t') ^ 2 := by
      have h1 : w ^ 2 ≤ 2 * (y - x - b * t') ^ 2 + 2 * (b * (t' - t)) ^ 2 := by
        have : w = (y - x - b * t') + b * (t' - t) := by rw [hw]; ring
        nlinarith [sq_nonneg ((y - x - b * t') - b * (t' - t))]
      have h2 : (b * (t' - t)) ^ 2 ≤ R ^ 2 := by
        nlinarith [sq_abs (b * (t' - t)), abs_nonneg (b * (t' - t))]
      linarith
    have hker_le : gaussKernel b σ t' x y ≤ P0 * 𝒞        (-(c * w ^ 2)) := by
      unfold gaussKernel
      have hpre_le : (𝒜         (2 * Real.pi * σ ^ 2 * t'))⁻¹ ≤
          (𝒜         (2 * Real.pi * σ ^ 2 * (t / 2)))⁻¹ := by
        refine inv_anti₀ (𝒯.mpr             (by positivity)) (𝒾                 ?_)
        have hpiσ : 0 < 2 * Real.pi * σ ^ 2 := by positivity
        nlinarith
      have hexp_le : 𝒞        (-((y - x - b * t') ^ 2 / (2 * σ ^ 2 * t'))) ≤
          𝒞        (R ^ 2 / (σ ^ 2 * t)) * 𝒞        (-(c * w ^ 2)) := by
        rw [← 𝒷           ]
        refine 𝓁.mpr               ?_
        have h1 : (y - x - b * t') ^ 2 / (2 * σ ^ 2 * t') ≥
            (w ^ 2 / 2 - R ^ 2) / (2 * σ ^ 2 * t') :=
          div_le_div_of_nonneg_right hsq_ge (by positivity)
        have h2 : w ^ 2 / 2 / (2 * σ ^ 2 * t') ≥ c * w ^ 2 := by
          have hden : 2 * σ ^ 2 * t' ≤ 3 * σ ^ 2 * t := by nlinarith [sq_nonneg σ]
          have : (3 * σ ^ 2 * t)⁻¹ ≤ (2 * σ ^ 2 * t')⁻¹ :=
            inv_anti₀ (by positivity) hden
          have hrew : c * w ^ 2 = (w ^ 2 / 2) * (3 * σ ^ 2 * t)⁻¹ := by
            dsimp [c]; field_simp; ring
          rw [hrew, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left this (by positivity)
        have h3 : R ^ 2 / (2 * σ ^ 2 * t') ≤ R ^ 2 / (σ ^ 2 * t) := by
          have hden : σ ^ 2 * t ≤ 2 * σ ^ 2 * t' := by nlinarith [sq_nonneg σ]
          exact div_le_div_of_nonneg_left (sq_nonneg R) (by positivity) hden
        have hsplit : (w ^ 2 / 2 - R ^ 2) / (2 * σ ^ 2 * t') =
            w ^ 2 / 2 / (2 * σ ^ 2 * t') - R ^ 2 / (2 * σ ^ 2 * t') := sub_div _ _ _
        linarith
      calc (𝒜         (2 * Real.pi * σ ^ 2 * t'))⁻¹ *
            𝒞        (-((y - x - b * t') ^ 2 / (2 * σ ^ 2 * t')))
          ≤ (𝒜         (2 * Real.pi * σ ^ 2 * (t / 2)))⁻¹ *
            (𝒞        (R ^ 2 / (σ ^ 2 * t)) * 𝒞        (-(c * w ^ 2))) :=
            mul_le_mul hpre_le hexp_le (𝒰            _).le (by positivity)
        _ = P0 * 𝒞        (-(c * w ^ 2)) := by dsimp [P0]; ring
    have hfac1 : |b * ((y - x - b * t') / (σ ^ 2 * t'))| ≤ A1 * (|w| + R) := by
      rw [abs_mul, abs_div, abs_of_pos (show 0 < σ ^ 2 * t' by positivity)]
      have hden : σ ^ 2 * (t / 2) ≤ σ ^ 2 * t' := by nlinarith [sq_nonneg σ]
      calc |b| * (|y - x - b * t'| / (σ ^ 2 * t'))
          ≤ |b| * ((|w| + R) / (σ ^ 2 * (t / 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg b)
            exact div_le_div₀ (by positivity) habs1 (by positivity) hden
        _ = A1 * (|w| + R) := by dsimp [A1]; ring
    have hfac2 : |(1 / 2 : ℝ) * σ ^ 2 * (((y - x - b * t') ^ 2 - σ ^ 2 * t') / (σ ^ 2 * t') ^ 2)| ≤
        A2 * (2 * w ^ 2 + (2 * R ^ 2 + σ ^ 2 * (3 * t / 2))) := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < (1 / 2 : ℝ) * σ ^ 2 by positivity),
        abs_div, abs_of_pos (show 0 < (σ ^ 2 * t') ^ 2 by positivity)]
      have hnum : |(y - x - b * t') ^ 2 - σ ^ 2 * t'| ≤
          2 * w ^ 2 + (2 * R ^ 2 + σ ^ 2 * (3 * t / 2)) := by
        calc |(y - x - b * t') ^ 2 - σ ^ 2 * t'|
            ≤ |(y - x - b * t') ^ 2| + |σ ^ 2 * t'| := abs_sub _ _
          _ = (y - x - b * t') ^ 2 + σ ^ 2 * t' := by
              rw [abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity)]
          _ ≤ 2 * w ^ 2 + (2 * R ^ 2 + σ ^ 2 * (3 * t / 2)) := by
              nlinarith [sq_nonneg σ]
      have hden : (σ ^ 2 * (t / 2)) ^ 2 ≤ (σ ^ 2 * t') ^ 2 := by
        have : σ ^ 2 * (t / 2) ≤ σ ^ 2 * t' := by nlinarith [sq_nonneg σ]
        exact pow_le_pow_left₀ (by positivity) this 2
      calc (1 / 2 : ℝ) * σ ^ 2 * (|(y - x - b * t') ^ 2 - σ ^ 2 * t'| / (σ ^ 2 * t') ^ 2)
          ≤ (1 / 2 : ℝ) * σ ^ 2 *
              ((2 * w ^ 2 + (2 * R ^ 2 + σ ^ 2 * (3 * t / 2))) / (σ ^ 2 * (t / 2)) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = A2 * (2 * w ^ 2 + (2 * R ^ 2 + σ ^ 2 * (3 * t / 2))) := by dsimp [A2]; ring
    have hpoly := poly_mul_exp_bound c hc w
    have hkn : 0 ≤ gaussKernel b σ t' x y := by unfold gaussKernel; positivity
    dsimp [F']
    rw [abs_mul, abs_mul, abs_of_nonneg hkn]
    have hsum_fac :
        |b * ((y - x - b * t') / (σ ^ 2 * t')) +
          (1 / 2 : ℝ) * σ ^ 2 * (((y - x - b * t') ^ 2 - σ ^ 2 * t') / (σ ^ 2 * t') ^ 2)| ≤
        A1 * (|w| + R) + A2 * (2 * w ^ 2 + (2 * R ^ 2 + σ ^ 2 * (3 * t / 2))) :=
      le_trans (abs_add_le _ _) (add_le_add hfac1 hfac2)
    have hA_nonneg : 0 ≤ A1 * (|w| + R) + A2 * (2 * w ^ 2 + (2 * R ^ 2 + σ ^ 2 * (3 * t / 2))) := by
      positivity
    calc |f y| * (|b * ((y - x - b * t') / (σ ^ 2 * t')) +
            (1 / 2 : ℝ) * σ ^ 2 * (((y - x - b * t') ^ 2 - σ ^ 2 * t') / (σ ^ 2 * t') ^ 2)| *
            gaussKernel b σ t' x y)
        ≤ M * ((A1 * (|w| + R) + A2 * (2 * w ^ 2 + (2 * R ^ 2 + σ ^ 2 * (3 * t / 2)))) *
            (P0 * 𝒞        (-(c * w ^ 2)))) := by
          refine mul_le_mul (hf_bdd y)
            (mul_le_mul hsum_fac hker_le (by unfold gaussKernel; positivity) hA_nonneg)
            (by unfold gaussKernel; positivity) hM
      _ = M * P0 * (A1 * (|w| * 𝒞        (-(c * w ^ 2)) + R * 𝒞        (-(c * w ^ 2))) +
            A2 * (2 * (w ^ 2 * 𝒞        (-(c * w ^ 2))) +
              (2 * R ^ 2 + σ ^ 2 * (3 * t / 2)) * 𝒞        (-(c * w ^ 2)))) := by ring
      _ ≤ M * P0 * (A1 * ((1 + 2 / c) * 𝒞        (-(c / 2 * w ^ 2)) + R * 𝒞        (-(c / 2 * w ^ 2))) +
            A2 * (2 * ((2 / c) * 𝒞        (-(c / 2 * w ^ 2))) +
              (2 * R ^ 2 + σ ^ 2 * (3 * t / 2)) * 𝒞        (-(c / 2 * w ^ 2)))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · exact mul_le_mul_of_nonneg_left
              (add_le_add hpoly.2.1 (mul_le_mul_of_nonneg_left hpoly.1 hR)) (by positivity)
          · exact mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hpoly.2.2.1 (by norm_num))
                (mul_le_mul_of_nonneg_left hpoly.1 (by positivity))) (by positivity)
      _ = bound y := by dsimp [bound, C0, w]; ring
  have hdiff : ∀ᵐ y ∂volume, ∀ t' ∈ Set.Ioo (t / 2) (3 * t / 2),
      HasDerivAt (fun s => F s y) (F' t' y) t' :=
    𝒥                           fun y t' ht' =>
      (hasDerivAt_gaussKernel_t b σ t' x y hσ (by linarith [ht'.1])).const_mul (f y)
  have hdt_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball
    hF_meas hints.1 hF'_meas hbound_le hbound_int hdiff).2
  have hcongr : (fun t' => fkSemigroup b σ f t' x) =ᶠ[nhds t] (fun t' => ∫ y, F t' y) := by
    filter_upwards [Ioi_mem_nhds ht] with t' ht'
    exact fkSemigroup_eq_kernel b σ f hσ ht' x
  have hdt_fk := hdt_int.congr_of_eventuallyEq hcongr
  have hsplit : (∫ y : ℝ, F' t y) =
      b * deriv (fkSemigroup b σ f t) x +
      (1 / 2 : ℝ) * σ ^ 2 * deriv (deriv (fkSemigroup b σ f t)) x := by
    rw [(fkSemigroup_hasDerivAt_x_ker b σ f M hσ hf_meas hf_bdd t ht x).deriv,
      (fkSemigroup_hasDerivAt_xx_ker b σ f M hσ hf_meas hf_bdd t ht x).deriv]
    have heq_f' : F' t = fun y =>
        b * (f y * (((y - x - b * t) / (σ ^ 2 * t)) * gaussKernel b σ t x y)) +
        ((1 / 2 : ℝ) * σ ^ 2) *
          (f y * ((((y - x - b * t) ^ 2 - σ ^ 2 * t) / (σ ^ 2 * t) ^ 2) * gaussKernel b σ t x y)) := by
      ext y; dsimp [F']; ring
    rw [heq_f', 𝒱                          (hints.2.1.const_mul b) (hints.2.2.const_mul _),
      𝒢                               , 𝒢                               ]
  rwa [hsplit] at hdt_fk

private lemma fkSemigroup_smooth_and_pde
    (b σ : ℝ) (f : ℝ → ℝ) (M : ℝ)
    (hσ : 0 < σ) (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    (t : ℝ) (ht : 0 < t) (x : ℝ) :
    fkSemigroup b σ f t x = ∫ y : ℝ, f y * gaussKernel b σ t x y ∧
    HasDerivAt (fun x' => fkSemigroup b σ f t x')
      ((σ * 𝒜         t)⁻¹ *
        ∫ z : ℝ, f (x + b * t + σ * 𝒜         t * z) * z * stdGauss z) x ∧
    HasDerivAt (fun x' => deriv (fkSemigroup b σ f t) x')
      ((σ ^ 2 * t)⁻¹ *
        ∫ z : ℝ, f (x + b * t + σ * 𝒜         t * z) * (z ^ 2 - 1) * stdGauss z) x ∧
    HasDerivAt (fun t' => fkSemigroup b σ f t' x)
      (b * deriv (fkSemigroup b σ f t) x +
        (1 / 2 : ℝ) * σ ^ 2 * deriv (deriv (fkSemigroup b σ f t)) x) t := by
  have hx1 := fkSemigroup_hasDerivAt_x_ker b σ f M hσ hf_meas hf_bdd t ht x
  have hx1_val :
      (∫ y : ℝ, f y * (((y - x - b * t) / (σ ^ 2 * t)) * gaussKernel b σ t x y)) =
      (σ * 𝒜         t)⁻¹ * ∫ z : ℝ, f (x + b * t + σ * 𝒜         t * z) * z * stdGauss z := by
    rw [← kernel_integral_change b σ f (fun z => z) hσ ht x, ← 𝒢                               ]
    congr 1; ext y
    have hsq : (σ * 𝒜         t) * (σ * 𝒜         t) = σ ^ 2 * t := by
      calc (σ * 𝒜         t) * (σ * 𝒜         t)
          = σ ^ 2 * (𝒜         t * 𝒜         t) := by ring
        _ = σ ^ 2 * t := by rw [𝓉                  ht.le]
    have hne : σ * 𝒜         t ≠ 0 := by positivity
    have hσne : σ ≠ 0 := hσ.ne'
    have htne : t ≠ 0 := ht.ne'
    have hst : 𝒜         t ≠ 0 := (𝒯.mpr             ht).ne'
    have h1 : (y - x - b * t) / (σ ^ 2 * t) = (σ * 𝒜         t)⁻¹ * ((y - x - b * t) / (σ * 𝒜         t)) := by
      rw [← hsq]; field_simp
    rw [h1]; ring
  have hx2 := fkSemigroup_hasDerivAt_xx_ker b σ f M hσ hf_meas hf_bdd t ht x
  have hx2_val :
      (∫ y : ℝ, f y * ((((y - x - b * t) ^ 2 - σ ^ 2 * t) / (σ ^ 2 * t) ^ 2) *
        gaussKernel b σ t x y)) =
      (σ ^ 2 * t)⁻¹ *
        ∫ z : ℝ, f (x + b * t + σ * 𝒜         t * z) * (z ^ 2 - 1) * stdGauss z := by
    rw [← kernel_integral_change b σ f (fun z => z ^ 2 - 1) hσ ht x,
      ← 𝒢                               ]
    congr 1; ext y
    have hsq : (σ * 𝒜         t) ^ 2 = σ ^ 2 * t := by
      rw [mul_pow, 𝓂            ht.le]
    have hne : σ ^ 2 * t ≠ 0 := by positivity
    rw [div_pow, hsq]
    field_simp
  exact ⟨fkSemigroup_eq_kernel b σ f hσ ht x,
    hx1_val ▸ hx1, hx2_val ▸ hx2,
    fkSemigroup_hasDerivAt_t_pde b σ f M hσ hf_meas hf_bdd t ht x⟩

private lemma rpow_add_le_add_rpow {u v α : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (u + v) ^ α ≤ u ^ α + v ^ α := by
  by_cases huv : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, 𝓘              hα0.ne']
  · have hpos : 0 < u + v := lt_of_le_of_ne (by linarith) (Ne.symm huv)
    have h1 : u / (u + v) ≤ (u / (u + v)) ^ α := by
      have hle1 : u / (u + v) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hnn : 0 ≤ u / (u + v) := div_nonneg hu hpos.le
      calc u / (u + v) = (u / (u + v)) ^ (1 : ℝ) := (𝓛             _).symm
        _ ≤ (u / (u + v)) ^ α := 𝓖                                 hnn hle1 hα0.le hα1
    have h2 : v / (u + v) ≤ (v / (u + v)) ^ α := by
      have hle1 : v / (u + v) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hnn : 0 ≤ v / (u + v) := div_nonneg hv hpos.le
      calc v / (u + v) = (v / (u + v)) ^ (1 : ℝ) := (𝓛             _).symm
        _ ≤ (v / (u + v)) ^ α := 𝓖                                 hnn hle1 hα0.le hα1
    have hsum : (1 : ℝ) ≤ (u / (u + v)) ^ α + (v / (u + v)) ^ α := by
      have : u / (u + v) + v / (u + v) = 1 := by rw [← add_div, div_self hpos.ne']
      linarith
    rw [𝓩             hu hpos.le, 𝓩             hv hpos.le, ← add_div,
      one_le_div (𝓧                    hpos α)] at hsum
    exact hsum

private lemma rpow_le_linear_one {r α : ℝ} (hr : 0 ≤ r) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    r ^ α ≤ α * r + (1 - α) := by
  by_cases h1 : α = 1
  · subst h1; simp
  · have hlt1 : α < 1 := lt_of_le_of_ne hα1 h1
    have hq : 0 < 1 - α := by linarith
    have hy := 𝔊                                      hα0.le hq.le hr zero_le_one (by linarith)
    simpa [𝔃            ] using hy

private lemma fkSemigroup_holder_init
    (b σ L α : ℝ) (f : ℝ → ℝ)
    (hσ : 0 < σ) (hL : 0 ≤ L) (hα0 : 0 < α) (hα1 : α ≤ 1) (hf_meas : Measurable f)
    (hf_hol : ∀ x y, |f x - f y| ≤ L * |x - y| ^ α)
    (t : ℝ) (ht : 0 < t) (x : ℝ) :
    |fkSemigroup b σ f t x - f x| ≤ L * ((|b| * t) ^ α + (σ * 𝒜         t) ^ α) := by
  have hsub : fkSemigroup b σ f t x - f x =
      ∫ z : ℝ, (f (x + b * t + σ * 𝒜         t * z) - f x) * stdGauss z := by
    unfold fkSemigroup
    have hfx : f x = ∫ z : ℝ, f x * stdGauss z := by
      rw [𝒢                               , integral_stdGauss, mul_one]
    have hint1 : Integrable (fun z : ℝ => (f (x + b * t + σ * 𝒜         t * z) - f x) * stdGauss z) := by
      have hdom : Integrable (fun z : ℝ =>
          (L * (|b| * t) ^ α) * stdGauss z + (L * (σ * 𝒜         t) ^ α) * (stdGauss z + |z| * stdGauss z)) :=
        (integrable_stdGauss.const_mul _).add
          ((integrable_stdGauss.add integrable_abs_mul_stdGauss).const_mul _)
      refine hdom.mono'
        (((hf_meas.comp (by fun_prop)).sub measurable_const).mul measurable_stdGauss).aestronglyMeasurable
        (𝒥                           fun z => ?_)
      rw [𝒦               , abs_mul, abs_of_nonneg (stdGauss_nonneg z)]
      have h1 : |f (x + b * t + σ * 𝒜         t * z) - f x| ≤
          L * ((|b| * t) ^ α + (σ * 𝒜         t) ^ α * (1 + |z|)) := by
        calc |f (x + b * t + σ * 𝒜         t * z) - f x|
            ≤ L * |x + b * t + σ * 𝒜         t * z - x| ^ α := hf_hol _ _
          _ = L * |b * t + σ * 𝒜         t * z| ^ α := by congr 2; ring
          _ ≤ L * (|b| * t + σ * 𝒜         t * |z|) ^ α := by
              refine mul_le_mul_of_nonneg_left (𝓍                 (abs_nonneg _) ?_ hα0.le) hL
              calc |b * t + σ * 𝒜         t * z|
                  ≤ |b * t| + |σ * 𝒜         t * z| := abs_add_le _ _
                _ = |b| * t + σ * 𝒜         t * |z| := by
                    rw [abs_mul, abs_mul, abs_mul, abs_of_pos ht, abs_of_pos hσ,
                      abs_of_nonneg (𝒪                t)]
          _ ≤ L * ((|b| * t) ^ α + (σ * 𝒜         t * |z|) ^ α) :=
              mul_le_mul_of_nonneg_left (rpow_add_le_add_rpow (by positivity) (by positivity) hα0 hα1) hL
          _ = L * ((|b| * t) ^ α + (σ * 𝒜         t) ^ α * |z| ^ α) := by
              rw [𝓆             (by positivity) (abs_nonneg z)]
          _ ≤ L * ((|b| * t) ^ α + (σ * 𝒜         t) ^ α * (1 + |z|)) := by
              have hzα : |z| ^ α ≤ 1 + |z| := by
                have := rpow_le_linear_one (abs_nonneg z) hα0 hα1
                nlinarith [abs_nonneg z]
              refine mul_le_mul_of_nonneg_left
                (add_le_add le_rfl (mul_le_mul_of_nonneg_left hzα (by positivity))) hL
      calc |f (x + b * t + σ * 𝒜         t * z) - f x| * stdGauss z
          ≤ L * ((|b| * t) ^ α + (σ * 𝒜         t) ^ α * (1 + |z|)) * stdGauss z :=
            mul_le_mul_of_nonneg_right h1 (stdGauss_nonneg z)
        _ = (L * (|b| * t) ^ α) * stdGauss z +
              (L * (σ * 𝒜         t) ^ α) * (stdGauss z + |z| * stdGauss z) := by ring
    have hint2 : Integrable (fun z : ℝ => f x * stdGauss z) := integrable_stdGauss.const_mul _
    have hint3 : Integrable (fun z : ℝ => f (x + b * t + σ * 𝒜         t * z) * stdGauss z) := by
      have heq : (fun z : ℝ => f (x + b * t + σ * 𝒜         t * z) * stdGauss z) =
          fun z => (f (x + b * t + σ * 𝒜         t * z) - f x) * stdGauss z + f x * stdGauss z := by
        ext z; ring
      rw [heq]; exact hint1.add hint2
    conv_lhs => rw [hfx]
    rw [← 𝒵                          hint3 hint2]
    congr 1; ext z; ring
  rw [hsub]
  have hdom : Integrable (fun z : ℝ =>
      L * ((|b| * t) ^ α * stdGauss z +
        (σ * 𝒜         t) ^ α * (α * (|z| * stdGauss z) + (1 - α) * stdGauss z))) :=
    ((integrable_stdGauss.const_mul _).add
      (((integrable_abs_mul_stdGauss.const_mul _).add (integrable_stdGauss.const_mul _)).const_mul _)).const_mul _
  have hpoint : ∀ z : ℝ,
      ‖(f (x + b * t + σ * 𝒜         t * z) - f x) * stdGauss z‖ ≤
        L * ((|b| * t) ^ α * stdGauss z +
          (σ * 𝒜         t) ^ α * (α * (|z| * stdGauss z) + (1 - α) * stdGauss z)) := by
    intro z
    rw [𝒦               , abs_mul, abs_of_nonneg (stdGauss_nonneg z)]
    have h1 : |f (x + b * t + σ * 𝒜         t * z) - f x| ≤
        L * ((|b| * t) ^ α + (σ * 𝒜         t) ^ α * (α * |z| + (1 - α))) := by
      calc |f (x + b * t + σ * 𝒜         t * z) - f x|
          ≤ L * |x + b * t + σ * 𝒜         t * z - x| ^ α := hf_hol _ _
        _ = L * |b * t + σ * 𝒜         t * z| ^ α := by congr 2; ring
        _ ≤ L * (|b| * t + σ * 𝒜         t * |z|) ^ α := by
            refine mul_le_mul_of_nonneg_left (𝓍                 (abs_nonneg _) ?_ hα0.le) hL
            calc |b * t + σ * 𝒜         t * z|
                ≤ |b * t| + |σ * 𝒜         t * z| := abs_add_le _ _
              _ = |b| * t + σ * 𝒜         t * |z| := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_pos ht, abs_of_pos hσ,
                    abs_of_nonneg (𝒪                t)]
        _ ≤ L * ((|b| * t) ^ α + (σ * 𝒜         t * |z|) ^ α) :=
            mul_le_mul_of_nonneg_left (rpow_add_le_add_rpow (by positivity) (by positivity) hα0 hα1) hL
        _ = L * ((|b| * t) ^ α + (σ * 𝒜         t) ^ α * |z| ^ α) := by
            rw [𝓆             (by positivity) (abs_nonneg z)]
        _ ≤ L * ((|b| * t) ^ α + (σ * 𝒜         t) ^ α * (α * |z| + (1 - α))) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left
                (rpow_le_linear_one (abs_nonneg z) hα0 hα1) (by positivity))) hL
    calc |f (x + b * t + σ * 𝒜         t * z) - f x| * stdGauss z
        ≤ L * ((|b| * t) ^ α + (σ * 𝒜         t) ^ α * (α * |z| + (1 - α))) * stdGauss z :=
          mul_le_mul_of_nonneg_right h1 (stdGauss_nonneg z)
      _ = _ := by ring
  calc |∫ z : ℝ, (f (x + b * t + σ * 𝒜         t * z) - f x) * stdGauss z|
      = ‖∫ z : ℝ, (f (x + b * t + σ * 𝒜         t * z) - f x) * stdGauss z‖ := rfl
    _ ≤ ∫ z : ℝ, ‖(f (x + b * t + σ * 𝒜         t * z) - f x) * stdGauss z‖ :=
        𝒩                                            _
    _ ≤ ∫ z : ℝ, L * ((|b| * t) ^ α * stdGauss z +
          (σ * 𝒜         t) ^ α * (α * (|z| * stdGauss z) + (1 - α) * stdGauss z)) := by
        refine 𝒶                           ?_ hdom hpoint
        refine hdom.mono'
          ((((hf_meas.comp (by fun_prop)).sub measurable_const).mul
            measurable_stdGauss).norm).aestronglyMeasurable
          (𝒥                           fun z => ?_)
        rw [𝒬                   (norm_nonneg _)]
        exact hpoint z
    _ = L * ((|b| * t) ^ α * 1 +
          (σ * 𝒜         t) ^ α * (α * 𝒜         (2 / Real.pi) + (1 - α) * 1)) := by
        have hintA : Integrable (fun z : ℝ => (|b| * t) ^ α * stdGauss z) :=
          integrable_stdGauss.const_mul _
        have hintB1 : Integrable (fun z : ℝ => α * (|z| * stdGauss z)) :=
          integrable_abs_mul_stdGauss.const_mul _
        have hintB2 : Integrable (fun z : ℝ => (1 - α) * stdGauss z) :=
          integrable_stdGauss.const_mul _
        have hintB : Integrable (fun z : ℝ => (σ * 𝒜         t) ^ α * (α * (|z| * stdGauss z) + (1 - α) * stdGauss z)) :=
          (hintB1.add hintB2).const_mul _
        rw [𝒢                               ,
          𝒱                          hintA hintB,
          𝒢                               , 𝒢                               ,
          𝒱                          hintB1 hintB2,
          𝒢                               , 𝒢                               ,
          integral_stdGauss, integral_abs_mul_stdGauss]
    _ ≤ L * ((|b| * t) ^ α + (σ * 𝒜         t) ^ α) := by
        have h1 : α * 𝒜         (2 / Real.pi) + (1 - α) * 1 ≤ 1 := by
          nlinarith [sqrt_two_div_pi_le_one]
        have h2 : (σ * 𝒜         t) ^ α * (α * 𝒜         (2 / Real.pi) + (1 - α) * 1) ≤
            (σ * 𝒜         t) ^ α * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        nlinarith

/-!
## Part 2: Bismut–Elworthy–Li Bounds, α-Hölder Schauder Rates, and Integrability Threshold
-/

private lemma bel_bounded_bounds
    (b σ M : ℝ) (f : ℝ → ℝ)
    (hσ : 0 < σ) (hM : 0 ≤ M) (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    (t : ℝ) (ht : 0 < t) (x : ℝ) :
    |deriv (fkSemigroup b σ f t) x| ≤ M * 𝒜         (2 / Real.pi) / (σ * 𝒜         t) ∧
    |deriv (deriv (fkSemigroup b σ f t)) x| ≤ 2 * M / (σ ^ 2 * t) := by
  have hp := fkSemigroup_smooth_and_pde b σ f M hσ hf_meas hf_bdd t ht x
  rw [hp.2.1.deriv, hp.2.2.1.deriv]
  constructor
  · rw [abs_mul, abs_of_pos (show 0 < (σ * 𝒜         t)⁻¹ by positivity)]
    have hdom : Integrable (fun z : ℝ => M * (|z| * stdGauss z)) :=
      integrable_abs_mul_stdGauss.const_mul M
    have hpoint : ∀ z : ℝ, ‖f (x + b * t + σ * 𝒜         t * z) * z * stdGauss z‖ ≤
        M * (|z| * stdGauss z) := fun z => by
      rw [𝒦               , abs_mul, abs_mul, abs_of_nonneg (stdGauss_nonneg z), mul_assoc]
      exact mul_le_mul_of_nonneg_right (hf_bdd _) (mul_nonneg (abs_nonneg z) (stdGauss_nonneg z))
    have hint : Integrable (fun z : ℝ => ‖f (x + b * t + σ * 𝒜         t * z) * z * stdGauss z‖) :=
      hdom.mono'
        ((((hf_meas.comp (by fun_prop)).mul measurable_id).mul measurable_stdGauss).norm).aestronglyMeasurable
        (𝒥                           fun z => by rw [𝒬                   (norm_nonneg _)]; exact hpoint z)
    have hle : |∫ z : ℝ, f (x + b * t + σ * 𝒜         t * z) * z * stdGauss z| ≤
        M * 𝒜         (2 / Real.pi) := by
      calc |∫ z : ℝ, f (x + b * t + σ * 𝒜         t * z) * z * stdGauss z|
          = ‖∫ z : ℝ, f (x + b * t + σ * 𝒜         t * z) * z * stdGauss z‖ := (𝒦                _).symm
        _ ≤ ∫ z : ℝ, ‖f (x + b * t + σ * 𝒜         t * z) * z * stdGauss z‖ :=
            𝒩                                            _
        _ ≤ ∫ z : ℝ, M * (|z| * stdGauss z) := 𝒶                           hint hdom hpoint
        _ = M * 𝒜         (2 / Real.pi) := by
            rw [𝒢                               , integral_abs_mul_stdGauss]
    calc (σ * 𝒜         t)⁻¹ * |∫ z : ℝ, f (x + b * t + σ * 𝒜         t * z) * z * stdGauss z|
        ≤ (σ * 𝒜         t)⁻¹ * (M * 𝒜         (2 / Real.pi)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = M * 𝒜         (2 / Real.pi) / (σ * 𝒜         t) := by ring
  · rw [abs_mul, abs_of_pos (show 0 < (σ ^ 2 * t)⁻¹ by positivity)]
    have hdom : Integrable (fun z : ℝ => M * (z ^ 2 * stdGauss z + stdGauss z)) :=
      (integrable_sq_mul_stdGauss.add integrable_stdGauss).const_mul M
    have hpoint : ∀ z : ℝ, ‖f (x + b * t + σ * 𝒜         t * z) * (z ^ 2 - 1) * stdGauss z‖ ≤
        M * (z ^ 2 * stdGauss z + stdGauss z) := fun z => by
      rw [𝒦               , abs_mul, abs_mul, abs_of_nonneg (stdGauss_nonneg z)]
      have h1 : |z ^ 2 - 1| ≤ z ^ 2 + 1 := by
        calc |z ^ 2 - 1| ≤ |z ^ 2| + |1| := abs_sub _ _
          _ = z ^ 2 + 1 := by rw [abs_of_nonneg (sq_nonneg z), abs_one]
      calc |f (x + b * t + σ * 𝒜         t * z)| * |z ^ 2 - 1| * stdGauss z
          ≤ M * (z ^ 2 + 1) * stdGauss z :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hf_bdd _) h1 (abs_nonneg _) hM) (stdGauss_nonneg z)
        _ = M * (z ^ 2 * stdGauss z + stdGauss z) := by ring
    have hint : Integrable (fun z : ℝ => ‖f (x + b * t + σ * 𝒜         t * z) * (z ^ 2 - 1) * stdGauss z‖) :=
      hdom.mono'
        ((((hf_meas.comp (by fun_prop)).mul (by fun_prop)).mul measurable_stdGauss).norm).aestronglyMeasurable
        (𝒥                           fun z => by rw [𝒬                   (norm_nonneg _)]; exact hpoint z)
    have hle : |∫ z : ℝ, f (x + b * t + σ * 𝒜         t * z) * (z ^ 2 - 1) * stdGauss z| ≤ 2 * M := by
      calc |∫ z : ℝ, f (x + b * t + σ * 𝒜         t * z) * (z ^ 2 - 1) * stdGauss z|
          = ‖∫ z : ℝ, f (x + b * t + σ * 𝒜         t * z) * (z ^ 2 - 1) * stdGauss z‖ := (𝒦                _).symm
        _ ≤ ∫ z : ℝ, ‖f (x + b * t + σ * 𝒜         t * z) * (z ^ 2 - 1) * stdGauss z‖ :=
            𝒩                                            _
        _ ≤ ∫ z : ℝ, M * (z ^ 2 * stdGauss z + stdGauss z) := 𝒶                           hint hdom hpoint
        _ = M * (1 + 1) := by
            rw [𝒢                               ,
              𝒱                          integrable_sq_mul_stdGauss integrable_stdGauss,
              integral_sq_mul_stdGauss, integral_stdGauss]
        _ = 2 * M := by ring
    calc (σ ^ 2 * t)⁻¹ * |∫ z : ℝ, f (x + b * t + σ * 𝒜         t * z) * (z ^ 2 - 1) * stdGauss z|
        ≤ (σ ^ 2 * t)⁻¹ * (2 * M) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 * M / (σ ^ 2 * t) := by ring

private lemma bel_schauder_bounds
    (b σ L α M : ℝ) (f : ℝ → ℝ)
    (hσ : 0 < σ) (hL : 0 ≤ L) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    (hf_hol : ∀ x y, |f x - f y| ≤ L * |x - y| ^ α)
    (t : ℝ) (ht : 0 < t) (x : ℝ) :
    |deriv (fkSemigroup b σ f t) x| ≤ 2 * L * σ ^ (α - 1) * t ^ ((α - 1) / 2) ∧
    |deriv (deriv (fkSemigroup b σ f t)) x| ≤ 5 * L * σ ^ (α - 2) * t ^ ((α - 2) / 2) := by
  have hp := fkSemigroup_smooth_and_pde b σ f M hσ hf_meas hf_bdd t ht x
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf_bdd 0)
  rw [hp.2.1.deriv, hp.2.2.1.deriv]
  set c0 : ℝ := x + b * t
  constructor
  · have hcenter :
        (∫ z : ℝ, f (c0 + σ * 𝒜         t * z) * z * stdGauss z) =
        ∫ z : ℝ, (f (c0 + σ * 𝒜         t * z) - f c0) * z * stdGauss z := by
      have hint1 : Integrable (fun z : ℝ => f (c0 + σ * 𝒜         t * z) * z * stdGauss z) := by
        refine (integrable_abs_mul_stdGauss.const_mul M).mono'
          (((hf_meas.comp (by fun_prop)).mul measurable_id).mul measurable_stdGauss).aestronglyMeasurable
          (𝒥                           fun z => ?_)
        rw [𝒦               , abs_mul, abs_mul, abs_of_nonneg (stdGauss_nonneg z), mul_assoc]
        exact mul_le_mul_of_nonneg_right (hf_bdd _) (mul_nonneg (abs_nonneg z) (stdGauss_nonneg z))
      have hint2 : Integrable (fun z : ℝ => f c0 * (z * stdGauss z)) :=
        integrable_mul_stdGauss.const_mul _
      have h0 : (∫ z : ℝ, f c0 * (z * stdGauss z)) = 0 := by
        rw [𝒢                               , integral_mul_stdGauss, mul_zero]
      have heq : (fun z : ℝ => (f (c0 + σ * 𝒜         t * z) - f c0) * z * stdGauss z) =
          fun z => f (c0 + σ * 𝒜         t * z) * z * stdGauss z - f c0 * (z * stdGauss z) := by
        ext z; ring
      rw [heq, 𝒵                          hint1 hint2, h0, sub_zero]
    rw [hcenter, abs_mul, abs_of_pos (show 0 < (σ * 𝒜         t)⁻¹ by positivity)]
    have hdom : Integrable (fun z : ℝ =>
        (L * (σ * 𝒜         t) ^ α) * (|z| * stdGauss z + z ^ 2 * stdGauss z)) :=
      (integrable_abs_mul_stdGauss.add integrable_sq_mul_stdGauss).const_mul _
    have hpoint : ∀ z : ℝ,
        ‖(f (c0 + σ * 𝒜         t * z) - f c0) * z * stdGauss z‖ ≤
          (L * (σ * 𝒜         t) ^ α) * (|z| * stdGauss z + z ^ 2 * stdGauss z) := fun z => by
      rw [𝒦               , abs_mul, abs_mul, abs_of_nonneg (stdGauss_nonneg z)]
      have h1 : |f (c0 + σ * 𝒜         t * z) - f c0| ≤ L * (σ * 𝒜         t) ^ α * (1 + |z|) := by
        calc |f (c0 + σ * 𝒜         t * z) - f c0|
            ≤ L * |c0 + σ * 𝒜         t * z - c0| ^ α := hf_hol _ _
          _ = L * (σ * 𝒜         t * |z|) ^ α := by
              congr 2
              have : c0 + σ * 𝒜         t * z - c0 = σ * 𝒜         t * z := by ring
              rw [this, abs_mul, abs_mul, abs_of_pos hσ, abs_of_nonneg (𝒪                t)]
          _ = L * (σ * 𝒜         t) ^ α * |z| ^ α := by
              rw [𝓆             (by positivity) (abs_nonneg z), mul_assoc]
          _ ≤ L * (σ * 𝒜         t) ^ α * (1 + |z|) := by
              have hzα : |z| ^ α ≤ 1 + |z| := by
                have := rpow_le_linear_one (abs_nonneg z) hα0 hα1
                nlinarith [abs_nonneg z]
              exact mul_le_mul_of_nonneg_left hzα (by positivity)
      calc |f (c0 + σ * 𝒜         t * z) - f c0| * |z| * stdGauss z
          ≤ L * (σ * 𝒜         t) ^ α * (1 + |z|) * |z| * stdGauss z :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (abs_nonneg z)) (stdGauss_nonneg z)
        _ = (L * (σ * 𝒜         t) ^ α) * (|z| * stdGauss z + z ^ 2 * stdGauss z) := by
            have hsq : |z| * |z| = z ^ 2 := by rw [← sq, sq_abs]
            calc L * (σ * 𝒜         t) ^ α * (1 + |z|) * |z| * stdGauss z
                = (L * (σ * 𝒜         t) ^ α) * (|z| * stdGauss z + (|z| * |z|) * stdGauss z) := by ring
              _ = (L * (σ * 𝒜         t) ^ α) * (|z| * stdGauss z + z ^ 2 * stdGauss z) := by rw [hsq]
    have hint : Integrable (fun z : ℝ => ‖(f (c0 + σ * 𝒜         t * z) - f c0) * z * stdGauss z‖) :=
      hdom.mono'
        (((((hf_meas.comp (by fun_prop)).sub measurable_const).mul measurable_id).mul
          measurable_stdGauss).norm).aestronglyMeasurable
        (𝒥                           fun z => by rw [𝒬                   (norm_nonneg _)]; exact hpoint z)
    have hle : |∫ z : ℝ, (f (c0 + σ * 𝒜         t * z) - f c0) * z * stdGauss z| ≤
        2 * (L * (σ * 𝒜         t) ^ α) := by
      calc |∫ z : ℝ, (f (c0 + σ * 𝒜         t * z) - f c0) * z * stdGauss z|
          = ‖∫ z : ℝ, (f (c0 + σ * 𝒜         t * z) - f c0) * z * stdGauss z‖ := (𝒦                _).symm
        _ ≤ ∫ z : ℝ, ‖(f (c0 + σ * 𝒜         t * z) - f c0) * z * stdGauss z‖ :=
            𝒩                                            _
        _ ≤ ∫ z : ℝ, (L * (σ * 𝒜         t) ^ α) * (|z| * stdGauss z + z ^ 2 * stdGauss z) :=
            𝒶                           hint hdom hpoint
        _ = (L * (σ * 𝒜         t) ^ α) * (𝒜         (2 / Real.pi) + 1) := by
            rw [𝒢                               ,
              𝒱                          integrable_abs_mul_stdGauss integrable_sq_mul_stdGauss,
              integral_abs_mul_stdGauss, integral_sq_mul_stdGauss]
        _ ≤ 2 * (L * (σ * 𝒜         t) ^ α) := by
            nlinarith [sqrt_two_div_pi_le_one,
              show 0 ≤ L * (σ * 𝒜         t) ^ α by positivity]
    have hpow : (σ * 𝒜         t)⁻¹ * (σ * 𝒜         t) ^ α = σ ^ (α - 1) * t ^ ((α - 1) / 2) := by
      rw [𝓆             hσ.le (𝒪                t), 𝓋                , ← 𝓠             ht.le, mul_inv]
      have h1 : σ⁻¹ * σ ^ α = σ ^ (α - 1) := by
        rw [← 𝓌                , ← 𝓎             hσ]; congr 1; ring
      have h2 : (t ^ ((1 : ℝ) / 2))⁻¹ * t ^ ((1 : ℝ) / 2 * α) = t ^ ((α - 1) / 2) := by
        rw [← 𝓜             ht.le, ← 𝓎             ht]; congr 1; ring
      calc σ⁻¹ * (t ^ ((1 : ℝ) / 2))⁻¹ * (σ ^ α * t ^ ((1 : ℝ) / 2 * α))
          = (σ⁻¹ * σ ^ α) * ((t ^ ((1 : ℝ) / 2))⁻¹ * t ^ ((1 : ℝ) / 2 * α)) := by ring
        _ = σ ^ (α - 1) * t ^ ((α - 1) / 2) := by rw [h1, h2]
    calc (σ * 𝒜         t)⁻¹ * |∫ z : ℝ, (f (c0 + σ * 𝒜         t * z) - f c0) * z * stdGauss z|
        ≤ (σ * 𝒜         t)⁻¹ * (2 * (L * (σ * 𝒜         t) ^ α)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 * L * ((σ * 𝒜         t)⁻¹ * (σ * 𝒜         t) ^ α) := by ring
      _ = 2 * L * σ ^ (α - 1) * t ^ ((α - 1) / 2) := by rw [hpow]; ring
  · have hcenter :
        (∫ z : ℝ, f (c0 + σ * 𝒜         t * z) * (z ^ 2 - 1) * stdGauss z) =
        ∫ z : ℝ, (f (c0 + σ * 𝒜         t * z) - f c0) * (z ^ 2 - 1) * stdGauss z := by
      have hint1 : Integrable (fun z : ℝ => f (c0 + σ * 𝒜         t * z) * (z ^ 2 - 1) * stdGauss z) := by
        refine ((integrable_sq_mul_stdGauss.add integrable_stdGauss).const_mul M).mono'
          (((hf_meas.comp (by fun_prop)).mul (by fun_prop)).mul measurable_stdGauss).aestronglyMeasurable
          (𝒥                           fun z => ?_)
        rw [𝒦               , abs_mul, abs_mul, abs_of_nonneg (stdGauss_nonneg z)]
        have h1 : |z ^ 2 - 1| ≤ z ^ 2 + 1 := by
          calc |z ^ 2 - 1| ≤ |z ^ 2| + |1| := abs_sub _ _
            _ = z ^ 2 + 1 := by rw [abs_of_nonneg (sq_nonneg z), abs_one]
        calc |f (c0 + σ * 𝒜         t * z)| * |z ^ 2 - 1| * stdGauss z
            ≤ M * (z ^ 2 + 1) * stdGauss z :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (hf_bdd _) h1 (abs_nonneg _) hM) (stdGauss_nonneg z)
          _ = M * (z ^ 2 * stdGauss z + stdGauss z) := by ring
      have hint2 : Integrable (fun z : ℝ => f c0 * ((z ^ 2 - 1) * stdGauss z)) := by
        have heq : (fun z : ℝ => f c0 * ((z ^ 2 - 1) * stdGauss z)) =
            fun z => f c0 * (z ^ 2 * stdGauss z - stdGauss z) := by ext z; ring
        rw [heq]
        exact (integrable_sq_mul_stdGauss.sub integrable_stdGauss).const_mul _
      have h0 : (∫ z : ℝ, f c0 * ((z ^ 2 - 1) * stdGauss z)) = 0 := by
        have heq : (fun z : ℝ => (z ^ 2 - 1) * stdGauss z) =
            fun z => z ^ 2 * stdGauss z - stdGauss z := by ext z; ring
        rw [𝒢                               , heq,
          𝒵                          integrable_sq_mul_stdGauss integrable_stdGauss,
          integral_sq_mul_stdGauss, integral_stdGauss, sub_self, mul_zero]
      have heq : (fun z : ℝ => (f (c0 + σ * 𝒜         t * z) - f c0) * (z ^ 2 - 1) * stdGauss z) =
          fun z => f (c0 + σ * 𝒜         t * z) * (z ^ 2 - 1) * stdGauss z -
            f c0 * ((z ^ 2 - 1) * stdGauss z) := by
        ext z; ring
      rw [heq, 𝒵                          hint1 hint2, h0, sub_zero]
    rw [hcenter, abs_mul, abs_of_pos (show 0 < (σ ^ 2 * t)⁻¹ by positivity)]
    have hdom : Integrable (fun z : ℝ =>
        (L * (σ * 𝒜         t) ^ α) *
          (stdGauss z + |z| * stdGauss z + z ^ 2 * stdGauss z + |z| ^ 3 * stdGauss z)) :=
      (((integrable_stdGauss.add integrable_abs_mul_stdGauss).add integrable_sq_mul_stdGauss).add
        integrable_cube_abs_mul_stdGauss).const_mul _
    have hpoint : ∀ z : ℝ,
        ‖(f (c0 + σ * 𝒜         t * z) - f c0) * (z ^ 2 - 1) * stdGauss z‖ ≤
          (L * (σ * 𝒜         t) ^ α) *
            (stdGauss z + |z| * stdGauss z + z ^ 2 * stdGauss z + |z| ^ 3 * stdGauss z) := fun z => by
      rw [𝒦               , abs_mul, abs_mul, abs_of_nonneg (stdGauss_nonneg z)]
      have h1 : |f (c0 + σ * 𝒜         t * z) - f c0| ≤ L * (σ * 𝒜         t) ^ α * (1 + |z|) := by
        calc |f (c0 + σ * 𝒜         t * z) - f c0|
            ≤ L * |c0 + σ * 𝒜         t * z - c0| ^ α := hf_hol _ _
          _ = L * (σ * 𝒜         t * |z|) ^ α := by
              congr 2
              have : c0 + σ * 𝒜         t * z - c0 = σ * 𝒜         t * z := by ring
              rw [this, abs_mul, abs_mul, abs_of_pos hσ, abs_of_nonneg (𝒪                t)]
          _ = L * (σ * 𝒜         t) ^ α * |z| ^ α := by
              rw [𝓆             (by positivity) (abs_nonneg z), mul_assoc]
          _ ≤ L * (σ * 𝒜         t) ^ α * (1 + |z|) := by
              have hzα : |z| ^ α ≤ 1 + |z| := by
                have := rpow_le_linear_one (abs_nonneg z) hα0 hα1
                nlinarith [abs_nonneg z]
              exact mul_le_mul_of_nonneg_left hzα (by positivity)
      have h2 : |z ^ 2 - 1| ≤ z ^ 2 + 1 := by
        calc |z ^ 2 - 1| ≤ |z ^ 2| + |1| := abs_sub _ _
          _ = z ^ 2 + 1 := by rw [abs_of_nonneg (sq_nonneg z), abs_one]
      have h3 : (1 + |z|) * (z ^ 2 + 1) = 1 + |z| + z ^ 2 + |z| ^ 3 := by
        have : |z| * z ^ 2 = |z| ^ 3 := by rw [← sq_abs z]; ring
        linarith
      calc |f (c0 + σ * 𝒜         t * z) - f c0| * |z ^ 2 - 1| * stdGauss z
          ≤ (L * (σ * 𝒜         t) ^ α * (1 + |z|)) * (z ^ 2 + 1) * stdGauss z :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) (stdGauss_nonneg z)
        _ = (L * (σ * 𝒜         t) ^ α) * ((1 + |z|) * (z ^ 2 + 1)) * stdGauss z := by ring
        _ = (L * (σ * 𝒜         t) ^ α) *
              (stdGauss z + |z| * stdGauss z + z ^ 2 * stdGauss z + |z| ^ 3 * stdGauss z) := by
            rw [h3]; ring
    have hint : Integrable (fun z : ℝ => ‖(f (c0 + σ * 𝒜         t * z) - f c0) * (z ^ 2 - 1) * stdGauss z‖) :=
      hdom.mono'
        (((((hf_meas.comp (by fun_prop)).sub measurable_const).mul (by fun_prop)).mul
          measurable_stdGauss).norm).aestronglyMeasurable
        (𝒥                           fun z => by rw [𝒬                   (norm_nonneg _)]; exact hpoint z)
    have hle : |∫ z : ℝ, (f (c0 + σ * 𝒜         t * z) - f c0) * (z ^ 2 - 1) * stdGauss z| ≤
        5 * (L * (σ * 𝒜         t) ^ α) := by
      calc |∫ z : ℝ, (f (c0 + σ * 𝒜         t * z) - f c0) * (z ^ 2 - 1) * stdGauss z|
          = ‖∫ z : ℝ, (f (c0 + σ * 𝒜         t * z) - f c0) * (z ^ 2 - 1) * stdGauss z‖ := (𝒦                _).symm
        _ ≤ ∫ z : ℝ, ‖(f (c0 + σ * 𝒜         t * z) - f c0) * (z ^ 2 - 1) * stdGauss z‖ :=
            𝒩                                            _
        _ ≤ ∫ z : ℝ, (L * (σ * 𝒜         t) ^ α) *
              (stdGauss z + |z| * stdGauss z + z ^ 2 * stdGauss z + |z| ^ 3 * stdGauss z) :=
            𝒶                           hint hdom hpoint
        _ = (L * (σ * 𝒜         t) ^ α) *
              (1 + 𝒜         (2 / Real.pi) + 1 + 2 * 𝒜         (2 / Real.pi)) := by
            have h12 : Integrable (fun z : ℝ => stdGauss z + |z| * stdGauss z) :=
              integrable_stdGauss.add integrable_abs_mul_stdGauss
            have h123 : Integrable (fun z : ℝ => stdGauss z + |z| * stdGauss z + z ^ 2 * stdGauss z) :=
              h12.add integrable_sq_mul_stdGauss
            rw [𝒢                               ,
              𝒱                          h123 integrable_cube_abs_mul_stdGauss,
              𝒱                          h12 integrable_sq_mul_stdGauss,
              𝒱                          integrable_stdGauss integrable_abs_mul_stdGauss,
              integral_stdGauss, integral_abs_mul_stdGauss, integral_sq_mul_stdGauss,
              integral_cube_abs_mul_stdGauss]
        _ ≤ 5 * (L * (σ * 𝒜         t) ^ α) := by
            nlinarith [sqrt_two_div_pi_le_one,
              show 0 ≤ L * (σ * 𝒜         t) ^ α by positivity]
    have hpow : (σ ^ 2 * t)⁻¹ * (σ * 𝒜         t) ^ α = σ ^ (α - 2) * t ^ ((α - 2) / 2) := by
      rw [𝓆             hσ.le (𝒪                t), 𝓋                , ← 𝓠             ht.le, mul_inv]
      have h1 : (σ ^ 2)⁻¹ * σ ^ α = σ ^ (α - 2) := by
        rw [← 𝓾                 σ 2, ← 𝓜             hσ.le, ← 𝓎             hσ]
        congr 1; norm_num; ring
      have h2 : t⁻¹ * t ^ ((1 : ℝ) / 2 * α) = t ^ ((α - 2) / 2) := by
        rw [← 𝓌                , ← 𝓎             ht]; congr 1; ring
      calc (σ ^ 2)⁻¹ * t⁻¹ * (σ ^ α * t ^ ((1 : ℝ) / 2 * α))
          = ((σ ^ 2)⁻¹ * σ ^ α) * (t⁻¹ * t ^ ((1 : ℝ) / 2 * α)) := by ring
        _ = σ ^ (α - 2) * t ^ ((α - 2) / 2) := by rw [h1, h2]
    calc (σ ^ 2 * t)⁻¹ * |∫ z : ℝ, (f (c0 + σ * 𝒜         t * z) - f c0) * (z ^ 2 - 1) * stdGauss z|
        ≤ (σ ^ 2 * t)⁻¹ * (5 * (L * (σ * 𝒜         t) ^ α)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 5 * L * ((σ ^ 2 * t)⁻¹ * (σ * 𝒜         t) ^ α) := by ring
      _ = 5 * L * σ ^ (α - 2) * t ^ ((α - 2) / 2) := by rw [hpow]; ring

private lemma schauder_time_integrable_iff (T α : ℝ) (hT : 0 < T) :
    IntervalIntegrable (fun t : ℝ => t ^ ((α - 2) / 2)) volume 0 T ↔ 0 < α := by
  constructor
  · intro hint
    by_contra hle
    push Not at hle
    set c : ℝ := min T 1
    have hc_pos : 0 < c := lt_min hT zero_lt_one
    have hc_le_T : c ≤ T := min_le_left _ _
    have hc_le_1 : c ≤ 1 := min_le_right _ _
    have hint_c : IntegrableOn (fun t : ℝ => t ^ ((α - 2) / 2)) (Set.Ioc 0 c) volume :=
      hint.1.mono_set (Set.Ioc_subset_Ioc_right hc_le_T)
    have hinv_int : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc 0 c) volume := by
      refine hint_c.mono' (by fun_prop : Measurable fun t : ℝ => t⁻¹).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [𝒬                   (inv_nonneg.mpr ht.1.le)]
      calc t⁻¹ = t ^ (-1 : ℝ) := (𝓌                 t).symm
        _ ≤ t ^ ((α - 2) / 2) :=
            𝔀                                ht.1 (le_trans ht.2 hc_le_1) (by linarith)
    set I : ℝ := ∫ t in Set.Ioc (0 : ℝ) c, t⁻¹
    have hI_nonneg : 0 ≤ I :=
      𝓫                                measurableSet_Ioc (fun t ht => inv_nonneg.mpr ht.1.le)
    set ε : ℝ := c * 𝒞        (-(I + 1))
    have hε_pos : 0 < ε := by positivity
    have hε_lt_c : ε < c := by
      have hexp : 𝒞        (-(I + 1)) < 1 := 𝔎.mpr                   (by linarith)
      nlinarith
    have hlog : (∫ t in Set.Ioc ε c, t⁻¹) = I + 1 := by
      rw [← intervalIntegral.integral_of_le hε_lt_c.le]
      have hderiv : ∀ t ∈ Set.uIcc ε c, HasDerivAt 𝓨        t⁻¹ t := fun t ht => by
        rw [Set.uIcc_of_le hε_lt_c.le] at ht
        exact 𝔉                   (by linarith [ht.1])
      have hci : IntervalIntegrable (fun t : ℝ => t⁻¹) volume ε c :=
        ⟨hinv_int.mono_set (𝓥                       hε_pos.le),
          by rw [Set.Ioc_eq_empty (not_lt.mpr hε_lt_c.le)]; exact integrableOn_empty⟩
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci]
      dsimp [ε]
      rw [𝔇            hc_pos.ne' (𝒰            _).ne', 𝔈           ]
      ring
    have hmono : (∫ t in Set.Ioc ε c, t⁻¹) ≤ I := by
      refine 𝓬                                  hinv_int ?_
        (𝒥                           (𝓥                       hε_pos.le))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact inv_nonneg.mpr ht.1.le
    linarith
  · intro hα
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)

/-!
## Part 3: Sharpness of Uniform Ellipticity (`σ = 0`) vs `C²` Flow Differentiation
-/

private lemma fkSemigroup_zero_sigma (b : ℝ) (f : ℝ → ℝ) (t x : ℝ) :
    fkSemigroup b 0 f t x = f (x + b * t) := by
  unfold fkSemigroup
  simp only [zero_mul, add_zero, 𝒢                               , integral_stdGauss, mul_one]

private lemma sigma_zero_counterexample (α b t : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ y, |holderCusp α y| ≤ 1) ∧
    (∀ x y, |holderCusp α x - holderCusp α y| ≤ |x - y| ^ α) ∧
    ¬ DifferentiableAt ℝ (fun x => fkSemigroup b 0 (holderCusp α) t x) (-b * t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    unfold holderCusp
    rw [abs_of_nonneg (le_min (𝓽                (abs_nonneg y) α) zero_le_one)]
    exact min_le_right _ _
  · intro x y
    unfold holderCusp
    have hmin : |min (|x| ^ α) 1 - min (|y| ^ α) 1| ≤ abs (|x| ^ α - |y| ^ α) := by
      rw [abs_le]
      constructor
      · rcases le_total (|x| ^ α) 1 with hx | hx <;>
        rcases le_total (|y| ^ α) 1 with hy | hy <;>
        simp [hx, hy] <;>
        linarith [neg_abs_le (|x| ^ α - |y| ^ α), le_abs_self (|x| ^ α - |y| ^ α)]
      · rcases le_total (|x| ^ α) 1 with hx | hx <;>
        rcases le_total (|y| ^ α) 1 with hy | hy <;>
        simp [hx, hy] <;>
        linarith [neg_abs_le (|x| ^ α - |y| ^ α), le_abs_self (|x| ^ α - |y| ^ α)]
    have hrpow : abs (|x| ^ α - |y| ^ α) ≤ |x - y| ^ α := by
      have h1 : |x| ^ α ≤ |y| ^ α + |x - y| ^ α := by
        have htri : |x| ≤ |y| + |x - y| := by
          have : x = y + (x - y) := by ring
          calc |x| = |y + (x - y)| := by rw [← this]
            _ ≤ |y| + |x - y| := abs_add_le _ _
        calc |x| ^ α ≤ (|y| + |x - y|) ^ α := 𝓍                 (abs_nonneg x) htri hα0.le
          _ ≤ |y| ^ α + |x - y| ^ α := rpow_add_le_add_rpow (abs_nonneg y) (abs_nonneg _) hα0 hα1.le
      have h2 : |y| ^ α ≤ |x| ^ α + |x - y| ^ α := by
        have htri : |y| ≤ |x| + |x - y| := by
          have : y = x - (x - y) := by ring
          calc |y| = |x - (x - y)| := by rw [← this]
            _ ≤ |x| + |x - y| := abs_sub _ _
        calc |y| ^ α ≤ (|x| + |x - y|) ^ α := 𝓍                 (abs_nonneg y) htri hα0.le
          _ ≤ |x| ^ α + |x - y| ^ α := rpow_add_le_add_rpow (abs_nonneg x) (abs_nonneg _) hα0 hα1.le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact le_trans hmin hrpow
  · intro hdiff
    have heq : (fun x => fkSemigroup b 0 (holderCusp α) t x) = fun x => holderCusp α (x + b * t) := by
      ext x; exact fkSemigroup_zero_sigma b _ t x
    rw [heq] at hdiff
    set d : ℝ := deriv (fun x => holderCusp α (x + b * t)) (-b * t)
    have hd : HasDerivAt (fun x => holderCusp α (x + b * t)) d (-b * t) := hdiff.hasDerivAt
    have hsl := hd.tendsto_slope_zero_right
    have hlt := (Metric.tendsto_nhds.mp hsl) 1 zero_lt_one
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlt
    obtain ⟨δ, hδ, hball⟩ := hlt
    set h : ℝ := min (min (δ / 2) (1 / 2)) ((|d| + 2) ^ ((α - 1)⁻¹))
    have hh_pos : 0 < h := by
      have : 0 < (|d| + 2) ^ ((α - 1)⁻¹) := 𝓧                    (by positivity) _
      positivity
    have hh_lt_δ : h < δ := by
      have : h ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    have hh_lt_1 : h < 1 := by
      have : h ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    have hh_le_p : h ≤ (|d| + 2) ^ ((α - 1)⁻¹) := min_le_right _ _
    have hclose := hball (by rw [𝒽           , sub_zero, abs_of_pos hh_pos]; exact hh_lt_δ) hh_pos
    have hslope_val : h⁻¹ • (holderCusp α (-b * t + h + b * t) - holderCusp α (-b * t + b * t)) =
        h ^ (α - 1) := by
      have harg1 : -b * t + h + b * t = h := by ring
      have harg2 : -b * t + b * t = 0 := by ring
      rw [harg1, harg2]
      unfold holderCusp
      rw [abs_zero, 𝓘              hα0.ne', min_eq_left zero_le_one, sub_zero, abs_of_pos hh_pos]
      have hpow_le : h ^ α ≤ 1 := 𝔁                hh_pos.le hh_lt_1.le hα0.le
      rw [min_eq_left hpow_le, smul_eq_mul, ← 𝓌                , ← 𝓎             hh_pos]
      congr 1; ring
    rw [hslope_val, 𝒽           ] at hclose
    have hbig : |d| + 2 ≤ h ^ (α - 1) := by
      have hneg : α - 1 < 0 := by linarith
      have h1 : ((|d| + 2) ^ ((α - 1)⁻¹)) ^ (α - 1) ≤ h ^ (α - 1) :=
        𝓿                           hh_pos hh_le_p hneg.le
      rw [← 𝓠             (by positivity : (0 : ℝ) ≤ |d| + 2), inv_mul_cancel₀ hneg.ne,
        𝓛            ] at h1
      exact h1
    have habs_le : h ^ (α - 1) - d ≤ |h ^ (α - 1) - d| := le_abs_self _
    have hd_le : d ≤ |d| := le_abs_self d
    linarith

private lemma sigma_zero_smooth_flow (b : ℝ) (f : ℝ → ℝ)
    (hf : ∀ y, DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ (deriv f) y) (t x : ℝ) :
    HasDerivAt (fun x' => fkSemigroup b 0 f t x') (deriv f (x + b * t)) x ∧
    HasDerivAt (fun x' => deriv (fkSemigroup b 0 f t) x') (deriv (deriv f) (x + b * t)) x ∧
    HasDerivAt (fun t' => fkSemigroup b 0 f t' x) (b * deriv (fkSemigroup b 0 f t) x) t := by
  have hfun : ∀ t' x', fkSemigroup b 0 f t' x' = f (x' + b * t') := fkSemigroup_zero_sigma b f
  have hx1_all : ∀ x', HasDerivAt (fun z => fkSemigroup b 0 f t z) (deriv f (x' + b * t)) x' := by
    intro x'
    have heq : (fun z => fkSemigroup b 0 f t z) = fun z => f (z + b * t) := by
      ext z; exact hfun t z
    rw [heq]
    have hcomp := ((hf (x' + b * t)).1.hasDerivAt.comp x'
      ((hasDerivAt_id x').add_const (b * t))).congr_deriv (by ring)
    exact hcomp
  have hderiv_eq : deriv (fkSemigroup b 0 f t) = fun z => deriv f (z + b * t) := by
    ext z; exact (hx1_all z).deriv
  have hx2 : HasDerivAt (fun x' => deriv (fkSemigroup b 0 f t) x') (deriv (deriv f) (x + b * t)) x := by
    rw [hderiv_eq]
    exact ((hf (x + b * t)).2.hasDerivAt.comp x
      ((hasDerivAt_id x).add_const (b * t))).congr_deriv (by ring)
  have ht1 : HasDerivAt (fun t' => fkSemigroup b 0 f t' x) (b * deriv (fkSemigroup b 0 f t) x) t := by
    have heq : (fun t' => fkSemigroup b 0 f t' x) = fun t' => f (x + b * t') := by
      ext t'; exact hfun t' x
    rw [heq, (hx1_all x).deriv]
    have hl : HasDerivAt (fun t' => x + b * t') b t :=
      ((hasDerivAt_const t x).add ((hasDerivAt_id t).const_mul b)).congr_deriv (by ring)
    exact ((hf (x + b * t)).1.hasDerivAt.comp t hl).congr_deriv (by ring)
  exact ⟨hx1_all x, hx2, ht1⟩

/-!
## Part 4: Parabolic Maximum Principle, Chapman–Kolmogorov, and Phragmén–Lindelöf Uniqueness
-/

private lemma second_deriv_nonpos_of_max_on_Ioo {g : ℝ → ℝ} {a c x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a c) (hmax : ∀ x ∈ Set.Icc a c, g x ≤ g x₀)
    (hdiff : ∀ x ∈ Set.Ioo a c, DifferentiableAt ℝ g x)
    (h2 : DifferentiableAt ℝ (deriv g) x₀) :
    deriv (deriv g) x₀ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hloc : IsLocalMax g x₀ := by
    filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with y hy
    exact hmax y ⟨hy.1.le, hy.2.le⟩
  have hd0 : deriv g x₀ = 0 := hloc.deriv_eq_zero
  have hsl := h2.hasDerivAt.tendsto_slope_zero_right
  have hlt := (Metric.tendsto_nhds.mp hsl) (deriv (deriv g) x₀ / 2) (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlt
  obtain ⟨δ₁, hδ₁, hball₁⟩ := hlt
  set δ : ℝ := min (δ₁ / 2) ((c - x₀) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith [hx₀.2])
  have hsub : Set.Icc x₀ (x₀ + δ) ⊆ Set.Ioo a c := by
    intro y hy
    exact ⟨lt_of_lt_of_le hx₀.1 hy.1, by linarith [hy.2, min_le_right (δ₁ / 2) ((c - x₀) / 2)]⟩
  have hcont : ContinuousOn g (Set.Icc x₀ (x₀ + δ)) :=
    fun y hy => (hdiff y (hsub hy)).continuousAt.continuousWithinAt
  have hdiffOn : DifferentiableOn ℝ g (Set.Ioo x₀ (x₀ + δ)) :=
    fun y hy => (hdiff y (hsub ⟨hy.1.le, hy.2.le⟩)).differentiableWithinAt
  obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope g (show x₀ < x₀ + δ by linarith) hcont hdiffOn
  have hξ_pos : 0 < ξ - x₀ := sub_pos.mpr hξ.1
  have hξ_lt : ξ - x₀ < δ₁ := by
    have : δ ≤ δ₁ / 2 := min_le_left _ _
    linarith [hξ.2]
  have hclose := hball₁ (by rw [𝒽           , sub_zero, abs_of_pos hξ_pos]; exact hξ_lt) hξ_pos
  rw [𝒽           , hd0, sub_zero, smul_eq_mul, show x₀ + (ξ - x₀) = ξ by ring] at hclose
  have hd_pos : 0 < deriv g ξ := by
    have hgt : deriv (deriv g) x₀ / 2 < (ξ - x₀)⁻¹ * deriv g ξ := by
      linarith [neg_abs_le ((ξ - x₀)⁻¹ * deriv g ξ - deriv (deriv g) x₀)]
    have : 0 < (ξ - x₀)⁻¹ * deriv g ξ := by linarith
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hξ_pos)).mp this
  have hgx_gt : g x₀ < g (x₀ + δ) := by
    rw [hmvt] at hd_pos
    have : x₀ + δ - x₀ = δ := by ring
    rw [this, div_pos_iff_of_pos_right hδ] at hd_pos
    linarith
  have hle := hmax (x₀ + δ) ⟨(hsub ⟨by linarith, le_rfl⟩).1.le, (hsub ⟨by linarith, le_rfl⟩).2.le⟩
  linarith

private lemma left_deriv_nonneg_of_max_on_Icc {g : ℝ → ℝ} {T t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioc 0 T) (hmax : ∀ t ∈ Set.Icc 0 T, g t ≤ g t₀)
    (hdiff : DifferentiableAt ℝ g t₀) :
    0 ≤ deriv g t₀ := by
  by_contra hneg
  push Not at hneg
  have hsl := hdiff.hasDerivAt.tendsto_slope_zero_left
  have hlt := (Metric.tendsto_nhds.mp hsl) (-deriv g t₀ / 2) (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlt
  obtain ⟨δ, hδ, hball⟩ := hlt
  set h : ℝ := -min (δ / 2) (t₀ / 2)
  have hh_neg : h < 0 := by
    have : 0 < min (δ / 2) (t₀ / 2) := lt_min (by linarith) (by linarith [ht₀.1])
    linarith
  have hclose := hball (by
    rw [𝒽           , sub_zero, abs_of_neg hh_neg]
    have : min (δ / 2) (t₀ / 2) ≤ δ / 2 := min_le_left _ _
    linarith) hh_neg
  rw [𝒽           , smul_eq_mul] at hclose
  have ht_mem : t₀ + h ∈ Set.Icc 0 T := by
    have : min (δ / 2) (t₀ / 2) ≤ t₀ / 2 := min_le_right _ _
    exact ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hle : g (t₀ + h) - g t₀ ≤ 0 := sub_nonpos.mpr (hmax (t₀ + h) ht_mem)
  have hnonneg : 0 ≤ h⁻¹ * (g (t₀ + h) - g t₀) :=
    mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hh_neg.le) hle
  have hupper : h⁻¹ * (g (t₀ + h) - g t₀) < deriv g t₀ / 2 := by
    linarith [le_abs_self (h⁻¹ * (g (t₀ + h) - g t₀) - deriv g t₀)]
  linarith

private lemma parabolic_max_principle
    (b σ : ℝ → ℝ) (T a c M : ℝ) (u : ℝ → ℝ → ℝ)
    (hT : 0 < T) (hac : a < c)
    (hcont : ContinuousOn (𝒹                u) (Set.Icc 0 T ×ˢ Set.Icc a c))
    (hpde : ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Set.Ioo a c,
      DifferentiableAt ℝ (fun t' => u t' x) t ∧
      DifferentiableAt ℝ (fun x' => u t x') x ∧
      DifferentiableAt ℝ (fun x' => deriv (u t) x') x ∧
      deriv (fun t' => u t' x) t ≤
        b x * deriv (u t) x + (1 / 2 : ℝ) * (σ x) ^ 2 * deriv (deriv (u t)) x)
    (hinit : ∀ x ∈ Set.Icc a c, u 0 x ≤ M)
    (hbdy : ∀ t ∈ Set.Icc 0 T, u t a ≤ M ∧ u t c ≤ M) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc a c, u t x ≤ M := by
  intro t ht x hx
  have h_eps : ∀ ε : ℝ, 0 < ε → u t x - ε * t ≤ M := by
    intro ε hε
    let K : Set (ℝ × ℝ) := Set.Icc 0 T ×ˢ Set.Icc a c
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hK_ne : K.Nonempty := ⟨(0, a), ⟨le_rfl, hT.le⟩, ⟨le_rfl, hac.le⟩⟩
    let w : ℝ × ℝ → ℝ := fun p => u p.1 p.2 - ε * p.1
    have hw_cont : ContinuousOn w K :=
      hcont.sub (continuous_const.mul continuous_fst).continuousOn
    obtain ⟨⟨t₀, x₀⟩, hp₀, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hw_cont
    have hle_max : u t x - ε * t ≤ u t₀ x₀ - ε * t₀ := hmax (show (t, x) ∈ K from ⟨ht, hx⟩)
    by_cases ht0 : t₀ = 0
    · subst ht0
      have := hinit x₀ hp₀.2
      linarith
    · by_cases hxa : x₀ = a
      · subst hxa
        have := (hbdy t₀ hp₀.1).1
        nlinarith [hp₀.1.1]
      · by_cases hxc : x₀ = c
        · subst hxc
          have := (hbdy t₀ hp₀.1).2
          nlinarith [hp₀.1.1]
        · exfalso
          have ht₀_Ioc : t₀ ∈ Set.Ioc 0 T := ⟨lt_of_le_of_ne hp₀.1.1 (Ne.symm ht0), hp₀.1.2⟩
          have hx₀_Ioo : x₀ ∈ Set.Ioo a c :=
            ⟨lt_of_le_of_ne hp₀.2.1 (Ne.symm hxa), lt_of_le_of_ne hp₀.2.2 hxc⟩
          have hP := hpde t₀ ht₀_Ioc x₀ hx₀_Ioo
          have hdt_ge : ε ≤ deriv (fun t' => u t' x₀) t₀ := by
            have hd_w : HasDerivAt (fun t' => u t' x₀ - ε * t')
                (deriv (fun t' => u t' x₀) t₀ - ε) t₀ := by
              have h1 := hP.1.hasDerivAt
              have h2 : HasDerivAt (fun t' => ε * t') ε t₀ :=
                ((hasDerivAt_id t₀).const_mul ε).congr_deriv (by ring)
              exact h1.sub h2
            have hnn := left_deriv_nonneg_of_max_on_Icc (g := fun t' => u t' x₀ - ε * t') ht₀_Ioc
              (fun t' ht' => hmax (show (t', x₀) ∈ K from ⟨ht', hp₀.2⟩)) hd_w.differentiableAt
            rw [hd_w.deriv] at hnn
            linarith
          have hdx_eq : deriv (u t₀) x₀ = 0 := by
            have hloc : IsLocalMax (u t₀) x₀ := by
              filter_upwards [Ioo_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2] with y hy
              have h : w (t₀, y) ≤ w (t₀, x₀) :=
                hmax (show (t₀, y) ∈ K from ⟨hp₀.1, ⟨hy.1.le, hy.2.le⟩⟩)
              dsimp [w] at h
              linarith
            exact hloc.deriv_eq_zero
          have hdxx_le : deriv (deriv (u t₀)) x₀ ≤ 0 := by
            refine second_deriv_nonpos_of_max_on_Ioo hx₀_Ioo (fun y hy => ?_)
              (fun y hy => (hpde t₀ ht₀_Ioc y hy).2.1) hP.2.2.1
            have h : w (t₀, y) ≤ w (t₀, x₀) := hmax (show (t₀, y) ∈ K from ⟨hp₀.1, hy⟩)
            dsimp [w] at h
            linarith
          have hrhs : b x₀ * deriv (u t₀) x₀ + (1 / 2 : ℝ) * (σ x₀) ^ 2 * deriv (deriv (u t₀)) x₀ ≤ 0 := by
            rw [hdx_eq, mul_zero, zero_add]
            exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hdxx_le
          linarith [hP.2.2.2]
  by_contra hgt
  push Not at hgt
  have h1 := h_eps ((u t x - M) / (2 * (t + 1))) (by
    have : 0 < t + 1 := by linarith [ht.1]
    positivity)
  have h2 : (u t x - M) / (2 * (t + 1)) * t < u t x - M := by
    have ht1 : 0 < t + 1 := by linarith [ht.1]
    have hlt : t / (2 * (t + 1)) < 1 := by
      rw [div_lt_one (by linarith)]; linarith [ht.1]
    have hmul : (u t x - M) * (t / (2 * (t + 1))) < (u t x - M) * 1 :=
      mul_lt_mul_of_pos_left hlt (by linarith)
    nlinarith [show (u t x - M) / (2 * (t + 1)) * t = (u t x - M) * (t / (2 * (t + 1))) by ring]
  linarith

private lemma chapman_kolmogorov
    (b σ M : ℝ) (f : ℝ → ℝ)
    (_hσ : 0 < σ) (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    (t s : ℝ) (ht : 0 < t) (hs : 0 < s) (x : ℝ) :
    fkSemigroup b σ (fkSemigroup b σ f s) t x = fkSemigroup b σ f (t + s) x := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf_bdd 0)
  set c : ℝ := 𝒜         (t / (t + s))
  set d : ℝ := 𝒜         (s / (t + s))
  have hc : 0 < c := 𝒯.mpr             (by positivity)
  have hd : 0 < d := 𝒯.mpr             (by positivity)
  have hcd : c ^ 2 + d ^ 2 = 1 := by
    dsimp [c, d]
    rw [𝓂            (by positivity), 𝓂            (by positivity), ← add_div,
      div_self (by positivity)]
  have hrt : c * 𝒜         (t + s) = 𝒜         t := by
    dsimp [c]; rw [← 𝓅             (by positivity), div_mul_cancel₀ t (by positivity)]
  have hrs : d * 𝒜         (t + s) = 𝒜         s := by
    dsimp [d]; rw [← 𝓅             (by positivity), div_mul_cancel₀ s (by positivity)]
  unfold fkSemigroup
  have hpull : (∫ z₁ : ℝ, (∫ z₂ : ℝ, f (x + b * t + σ * 𝒜         t * z₁ + b * s + σ * 𝒜         s * z₂) *
      stdGauss z₂) * stdGauss z₁) =
      ∫ z₁ : ℝ, ∫ z₂ : ℝ, f (x + b * (t + s) + σ * 𝒜         (t + s) * (c * z₁ + d * z₂)) *
        stdGauss z₁ * stdGauss z₂ := by
    congr 1; ext z₁
    rw [← 𝓱                               ]
    congr 1; ext z₂
    have harg : x + b * t + σ * 𝒜         t * z₁ + b * s + σ * 𝒜         s * z₂ =
        x + b * (t + s) + σ * 𝒜         (t + s) * (c * z₁ + d * z₂) := by
      rw [← hrt, ← hrs]; ring
    rw [harg]; ring
  rw [hpull]
  have hinner : ∀ z₁ : ℝ,
      (∫ z₂ : ℝ, f (x + b * (t + s) + σ * 𝒜         (t + s) * (c * z₁ + d * z₂)) *
        stdGauss z₁ * stdGauss z₂) =
      ∫ w : ℝ, f (x + b * (t + s) + σ * 𝒜         (t + s) * w) * stdGauss w *
        (d⁻¹ * stdGauss ((z₁ - c * w) / d)) := by
    intro z₁
    have h1 := Measure.integral_comp_mul_left
      (fun u : ℝ => f (x + b * (t + s) + σ * 𝒜         (t + s) * (c * z₁ + u)) *
        stdGauss z₁ * stdGauss (u / d)) d
    have h1' : (∫ z₂ : ℝ, f (x + b * (t + s) + σ * 𝒜         (t + s) * (c * z₁ + d * z₂)) *
        stdGauss z₁ * stdGauss z₂) =
        d⁻¹ * ∫ u : ℝ, f (x + b * (t + s) + σ * 𝒜         (t + s) * (c * z₁ + u)) *
          stdGauss z₁ * stdGauss (u / d) := by
      have hsimp : (fun z₂ : ℝ => f (x + b * (t + s) + σ * 𝒜         (t + s) * (c * z₁ + d * z₂)) *
          stdGauss z₁ * stdGauss (d * z₂ / d)) =
          fun z₂ => f (x + b * (t + s) + σ * 𝒜         (t + s) * (c * z₁ + d * z₂)) *
            stdGauss z₁ * stdGauss z₂ := by
        ext z₂; rw [mul_div_cancel_left₀ z₂ hd.ne']
      rw [hsimp, abs_of_pos (inv_pos.mpr hd), smul_eq_mul] at h1
      exact h1
    rw [h1']
    have h2 := 𝓊                                       (μ := volume)
      (fun w : ℝ => f (x + b * (t + s) + σ * 𝒜         (t + s) * w) *
        stdGauss z₁ * stdGauss ((w - c * z₁) / d)) (c * z₁)
    have h2' : (∫ u : ℝ, f (x + b * (t + s) + σ * 𝒜         (t + s) * (c * z₁ + u)) *
        stdGauss z₁ * stdGauss (u / d)) =
        ∫ w : ℝ, f (x + b * (t + s) + σ * 𝒜         (t + s) * w) *
          stdGauss z₁ * stdGauss ((w - c * z₁) / d) := by
      convert h2 using 1
      congr 1; ext u; rw [add_sub_cancel_left]
    rw [h2', ← 𝒢                               ]
    congr 1; ext w
    have hgauss : stdGauss z₁ * stdGauss ((w - c * z₁) / d) =
        stdGauss w * stdGauss ((z₁ - c * w) / d) := by
      unfold stdGauss
      have hexp : -(z₁ ^ 2 / 2) + -(((w - c * z₁) / d) ^ 2 / 2) =
          -(w ^ 2 / 2) + -(((z₁ - c * w) / d) ^ 2 / 2) := by
        have hd2 : d ^ 2 ≠ 0 := (pow_pos hd 2).ne'
        field_simp
        nlinarith [hcd]
      calc (𝒜         (2 * Real.pi))⁻¹ * 𝒞        (-(z₁ ^ 2 / 2)) *
            ((𝒜         (2 * Real.pi))⁻¹ * 𝒞        (-(((w - c * z₁) / d) ^ 2 / 2)))
          = (𝒜         (2 * Real.pi))⁻¹ * (𝒜         (2 * Real.pi))⁻¹ *
              𝒞        (-(z₁ ^ 2 / 2) + -(((w - c * z₁) / d) ^ 2 / 2)) := by
            rw [𝒷           ]; ring
        _ = (𝒜         (2 * Real.pi))⁻¹ * (𝒜         (2 * Real.pi))⁻¹ *
              𝒞        (-(w ^ 2 / 2) + -(((z₁ - c * w) / d) ^ 2 / 2)) := by rw [hexp]
        _ = (𝒜         (2 * Real.pi))⁻¹ * 𝒞        (-(w ^ 2 / 2)) *
              ((𝒜         (2 * Real.pi))⁻¹ * 𝒞        (-(((z₁ - c * w) / d) ^ 2 / 2))) := by
            rw [𝒷           ]; ring
    calc d⁻¹ * (f (x + b * (t + s) + σ * 𝒜         (t + s) * w) * stdGauss z₁ *
            stdGauss ((w - c * z₁) / d))
        = d⁻¹ * (f (x + b * (t + s) + σ * 𝒜         (t + s) * w) *
            (stdGauss z₁ * stdGauss ((w - c * z₁) / d))) := by ring
      _ = d⁻¹ * (f (x + b * (t + s) + σ * 𝒜         (t + s) * w) *
            (stdGauss w * stdGauss ((z₁ - c * w) / d))) := by rw [hgauss]
      _ = f (x + b * (t + s) + σ * 𝒜         (t + s) * w) * stdGauss w *
            (d⁻¹ * stdGauss ((z₁ - c * w) / d)) := by ring
  simp_rw [hinner]
  have hinner_one : ∀ w : ℝ, (∫ z₁ : ℝ, d⁻¹ * stdGauss ((z₁ - c * w) / d)) = 1 := by
    intro w
    rw [𝒢                               ]
    have hsh := 𝓮                                        (μ := volume) (fun u => stdGauss (u / d)) (c * w)
    rw [hsh]
    have hsc := Measure.integral_comp_div stdGauss d
    rw [hsc, abs_of_pos hd, smul_eq_mul, integral_stdGauss, mul_one, inv_mul_cancel₀ hd.ne']
  have hprod_int : Integrable (𝒹                fun z₁ w : ℝ =>
      f (x + b * (t + s) + σ * 𝒜         (t + s) * w) * stdGauss w *
        (d⁻¹ * stdGauss ((z₁ - c * w) / d))) (volume.prod volume) := by
    have hdom_int : Integrable (𝒹                fun z₁ w : ℝ =>
        M * stdGauss w * (d⁻¹ * stdGauss ((z₁ - c * w) / d))) (volume.prod volume) := by
      have hmeas_dom : Measurable (𝒹                fun z₁ w : ℝ =>
          M * stdGauss w * (d⁻¹ * stdGauss ((z₁ - c * w) / d))) :=
        ((measurable_const.mul (measurable_stdGauss.comp measurable_snd)).mul
          (measurable_const.mul (measurable_stdGauss.comp (by fun_prop))))
      rw [𝓵                                  hmeas_dom.aestronglyMeasurable]
      have hinner_int : ∀ w : ℝ, Integrable (fun z₁ : ℝ => d⁻¹ * stdGauss ((z₁ - c * w) / d)) := by
        intro w
        have h1 : Integrable (fun u : ℝ => stdGauss (u / d)) := by
          have := integrable_stdGauss.comp_mul_left' (inv_ne_zero hd.ne')
          simpa [div_eq_inv_mul] using this
        exact (h1.comp_sub_right (c * w)).const_mul d⁻¹
      refine ⟨𝒥                           fun w => (hinner_int w).const_mul (M * stdGauss w), ?_⟩
      have heq : (fun w : ℝ => ∫ z₁ : ℝ,
          ‖𝒹                (fun z₁ w => M * stdGauss w * (d⁻¹ * stdGauss ((z₁ - c * w) / d))) (z₁, w)‖) =
          fun w => M * stdGauss w := by
        ext w
        dsimp [𝒹               ]
        have hnn : (fun z₁ : ℝ => |M * stdGauss w * (d⁻¹ * stdGauss ((z₁ - c * w) / d))|) =
            fun z₁ => (M * stdGauss w) * (d⁻¹ * stdGauss ((z₁ - c * w) / d)) := by
          ext z₁
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg hM (stdGauss_nonneg w))
            (mul_nonneg (inv_nonneg.mpr hd.le) (stdGauss_nonneg _)))]
        rw [hnn, 𝒢                               , hinner_one w, mul_one]
      rw [heq]
      exact integrable_stdGauss.const_mul M
    have hmeas_f : Measurable (𝒹                fun z₁ w : ℝ =>
        f (x + b * (t + s) + σ * 𝒜         (t + s) * w) * stdGauss w *
          (d⁻¹ * stdGauss ((z₁ - c * w) / d))) :=
      (((hf_meas.comp (by fun_prop)).mul (measurable_stdGauss.comp measurable_snd)).mul
        (measurable_const.mul (measurable_stdGauss.comp (by fun_prop))))
    refine hdom_int.mono' hmeas_f.aestronglyMeasurable
      (𝒥                           fun ⟨z₁, w⟩ => ?_)
    dsimp [𝒹               ]
    rw [abs_mul, abs_mul,
      abs_of_nonneg (stdGauss_nonneg w),
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hd.le) (stdGauss_nonneg _))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hf_bdd _) (stdGauss_nonneg w))
      (mul_nonneg (inv_nonneg.mpr hd.le) (stdGauss_nonneg _))
  rw [𝓲                                    hprod_int]
  congr 1; ext w
  rw [𝒢                               , hinner_one w, mul_one]

private lemma phragmen_lindelof_uniqueness
    (b σ : ℝ → ℝ) (B S T M : ℝ) (u₁ u₂ : ℝ → ℝ → ℝ)
    (hT : 0 < T)
    (hb : ∀ x, |b x| ≤ B) (hσ : ∀ x, |σ x| ≤ S)
    (hu₁ : IsClassicalParabolicSol b σ T u₁)
    (hu₂ : IsClassicalParabolicSol b σ T u₂)
    (hbdd : ∀ t ∈ Set.Icc 0 T, ∀ x, |u₁ t x - u₂ t x| ≤ M)
    (hinit : ∀ x, u₁ 0 x = u₂ 0 x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, u₁ t x = u₂ t x := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hb 0)
  have hS : 0 ≤ S := le_trans (abs_nonneg _) (hσ 0)
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hbdd 0 ⟨le_rfl, hT.le⟩ 0)
  have hle : ∀ (v₁ v₂ : ℝ → ℝ → ℝ),
      IsClassicalParabolicSol b σ T v₁ → IsClassicalParabolicSol b σ T v₂ →
      (∀ t ∈ Set.Icc 0 T, ∀ x, |v₁ t x - v₂ t x| ≤ M) →
      (∀ x, v₁ 0 x = v₂ 0 x) →
      ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, v₁ t x ≤ v₂ t x := by
    intro v₁ v₂ hv₁ hv₂ hvb hv0 t ht x
    set L : ℝ := B + S ^ 2 + 1
    have hL : 0 < L := by positivity
    have h_eps : ∀ ε : ℝ, 0 < ε → v₁ t x - v₂ t x ≤ ε * ((x ^ 2 + 1) * 𝒞        (L * t)) := by
      intro ε hε
      set R : ℝ := max |x| (𝒜         (M / ε)) + 1
      have hR_pos : 0 < R := by
        have : 0 ≤ max |x| (𝒜         (M / ε)) := le_trans (abs_nonneg x) (le_max_left _ _)
        linarith
      have hx_mem : x ∈ Set.Icc (-R) R := by
        have : |x| ≤ R := by linarith [le_max_left |x| (𝒜         (M / ε))]
        exact abs_le.mp this
      let w : ℝ → ℝ → ℝ := fun t' x' => v₁ t' x' - v₂ t' x' - ε * ((x' ^ 2 + 1) * 𝒞        (L * t'))
      have hw_le : ∀ t' ∈ Set.Icc 0 T, ∀ x' ∈ Set.Icc (-R) R, w t' x' ≤ 0 := by
        refine parabolic_max_principle b σ T (-R) R 0 w hT (by linarith) ?_ ?_ ?_ ?_
        · have hsub : Set.Icc 0 T ×ˢ Set.Icc (-R) R ⊆ Set.Icc 0 T ×ˢ Set.univ :=
            Set.prod_mono Set.Subset.rfl (Set.subset_univ _)
          exact ((hv₁.1.mono hsub).sub (hv₂.1.mono hsub)).sub
            (by fun_prop : Continuous fun p : ℝ × ℝ => ε * ((p.2 ^ 2 + 1) * 𝒞        (L * p.1))).continuousOn
        · intro t' ht' x' _
          have h1 := hv₁.2 t' ht' x'
          have h2 := hv₂.2 t' ht' x'
          have hdt_psi : HasDerivAt (fun s => ε * ((x' ^ 2 + 1) * 𝒞        (L * s)))
              (ε * L * (x' ^ 2 + 1) * 𝒞        (L * t')) t' := by
            have hl : HasDerivAt (fun s => L * s) L t' :=
              ((hasDerivAt_id t').const_mul L).congr_deriv (by ring)
            exact ((hl.exp.const_mul (x' ^ 2 + 1)).const_mul ε).congr_deriv (by ring)
          have hdx_psi_all : ∀ y, HasDerivAt (fun z => ε * ((z ^ 2 + 1) * 𝒞        (L * t')))
              (ε * (2 * y) * 𝒞        (L * t')) y := by
            intro y
            have hsq := ((hasDerivAt_pow 2 y).add_const 1).mul_const (𝒞        (L * t'))
            exact (hsq.const_mul ε).congr_deriv (by ring)
          have hdx_w_all : ∀ y, HasDerivAt (fun z => w t' z)
              (deriv (v₁ t') y - deriv (v₂ t') y - ε * (2 * y) * 𝒞        (L * t')) y := by
            intro y
            have hy1 := (hv₁.2 t' ht' y).2.1.hasDerivAt
            have hy2 := (hv₂.2 t' ht' y).2.1.hasDerivAt
            exact (hy1.sub hy2).sub (hdx_psi_all y)
          have hderiv_w : deriv (w t') =
              fun y => deriv (v₁ t') y - deriv (v₂ t') y - ε * (2 * y) * 𝒞        (L * t') := by
            ext y; exact (hdx_w_all y).deriv
          have hdxx_w : HasDerivAt (fun y => deriv (w t') y)
              (deriv (deriv (v₁ t')) x' - deriv (deriv (v₂ t')) x' - 2 * ε * 𝒞        (L * t')) x' := by
            rw [hderiv_w]
            have hlin : HasDerivAt (fun y => ε * (2 * y) * 𝒞        (L * t'))
                (2 * ε * 𝒞        (L * t')) x' :=
              ((((hasDerivAt_id x').const_mul 2).const_mul ε).mul_const (𝒞        (L * t'))).congr_deriv
                (by ring)
            exact (h1.2.2.1.hasDerivAt.sub h2.2.2.1.hasDerivAt).sub hlin
          have hdt_w : HasDerivAt (fun s => w s x')
              (deriv (fun s => v₁ s x') t' - deriv (fun s => v₂ s x') t' -
                ε * L * (x' ^ 2 + 1) * 𝒞        (L * t')) t' :=
            (h1.1.hasDerivAt.sub h2.1.hasDerivAt).sub hdt_psi
          refine ⟨hdt_w.differentiableAt, (hdx_w_all x').differentiableAt, hdxx_w.differentiableAt, ?_⟩
          rw [hdt_w.deriv, (hdx_w_all x').deriv, hdxx_w.deriv, h1.2.2.2, h2.2.2.2]
          have hbx : |b x' * (2 * x')| ≤ B * (x' ^ 2 + 1) := by
            rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
            have h2x : 2 * |x'| ≤ x' ^ 2 + 1 := by nlinarith [sq_nonneg (|x'| - 1), sq_abs x']
            exact mul_le_mul (hb x') h2x (by positivity) hB
          have hbx_ge : -(B * (x' ^ 2 + 1)) ≤ b x' * (2 * x') := (abs_le.mp hbx).1
          have hsig : (σ x') ^ 2 ≤ S ^ 2 := by
            have := hσ x'; nlinarith [sq_abs (σ x'), abs_nonneg (σ x')]
          have hexp : 0 < 𝒞        (L * t') := 𝒰            _
          have hineq : -(L * (x' ^ 2 + 1)) ≤ -(b x' * (2 * x') + (σ x') ^ 2) := by
            have hbx_le : b x' * (2 * x') ≤ B * (x' ^ 2 + 1) := (abs_le.mp hbx).2
            nlinarith [sq_nonneg x']
          have hmul := mul_le_mul_of_nonneg_left hineq (mul_nonneg hε.le hexp.le)
          linarith
        · intro x' _
          dsimp [w]
          rw [hv0 x', sub_self, zero_sub]
          have : 0 ≤ ε * ((x' ^ 2 + 1) * 𝒞        (L * 0)) := by positivity
          linarith
        · intro t' ht'
          have hR2 : M / ε ≤ R ^ 2 := by
            have h1 : 𝒜         (M / ε) ≤ R := by linarith [le_max_right |x| (𝒜         (M / ε))]
            calc M / ε = (𝒜         (M / ε)) ^ 2 := (𝓂            (by positivity)).symm
              _ ≤ R ^ 2 := pow_le_pow_left₀ (𝒪                _) h1 2
          have hMR : M ≤ ε * R ^ 2 := (div_le_iff₀ hε).mp hR2 |>.trans_eq (mul_comm _ _)
          have hexp : 1 ≤ 𝒞        (L * t') := 𝔄               (mul_nonneg hL.le ht'.1)
          have hbound : M ≤ ε * ((R ^ 2 + 1) * 𝒞        (L * t')) := by nlinarith
          constructor
          · dsimp [w]
            have h1 : v₁ t' (-R) - v₂ t' (-R) ≤ M := (abs_le.mp (hvb t' ht' (-R))).2
            have : ((-R) ^ 2 + 1) = R ^ 2 + 1 := by ring
            rw [this]; linarith
          · dsimp [w]
            have h1 : v₁ t' R - v₂ t' R ≤ M := (abs_le.mp (hvb t' ht' R)).2
            linarith
      have := hw_le t ht x hx_mem
      dsimp [w] at this
      linarith
    by_contra hgt
    push Not at hgt
    set K : ℝ := (x ^ 2 + 1) * 𝒞        (L * t)
    have hK : 0 < K := by positivity
    have h1 := h_eps ((v₁ t x - v₂ t x) / (2 * K)) (by positivity)
    have h2 : (v₁ t x - v₂ t x) / (2 * K) * K = (v₁ t x - v₂ t x) / 2 := by field_simp
    rw [h2] at h1
    linarith
  intro t ht x
  refine le_antisymm (hle u₁ u₂ hu₁ hu₂ hbdd hinit t ht x) ?_
  refine hle u₂ u₁ hu₂ hu₁ (fun t' ht' y => ?_) (fun y => (hinit y).symm) t ht x
  rw [abs_sub_comm]; exact hbdd t' ht' y

/-!
## Part 5: Global Variable-Drift Duhamel / Parametrix Fixed-Point Existence on `[0, T] × ℝ`
-/

private lemma integral_Ioo_inv_sqrt_one_sub (a : ℝ) (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IntegrableOn (fun u : ℝ => (𝒜         (1 - u))⁻¹) (Set.Ioo a 1) volume ∧
    (∫ u in Set.Ioo a 1, (𝒜         (1 - u))⁻¹) = 2 * 𝒜         (1 - a) := by
  have hint_iv : IntervalIntegrable (fun u : ℝ => (1 - u) ^ (-(1 / 2 : ℝ))) volume a 1 := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - a)
      (r := -(1 / 2 : ℝ)) (by norm_num)
    have hcomp := h.comp_sub_left 1
    simpa [sub_self, sub_sub_cancel] using hcomp.symm
  have hcongr_on : ∀ u ∈ Set.Ioo a 1, (𝒜         (1 - u))⁻¹ = (1 - u) ^ (-(1 / 2 : ℝ)) := by
    intro u hu
    rw [𝓋                , ← 𝓜             (by linarith [hu.2])]
  have hint_Ioo : IntegrableOn (fun u : ℝ => (𝒜         (1 - u))⁻¹) (Set.Ioo a 1) volume := by
    have h1 : IntegrableOn (fun u : ℝ => (1 - u) ^ (-(1 / 2 : ℝ))) (Set.Ioo a 1) volume :=
      hint_iv.1.mono_set Set.Ioo_subset_Ioc_self
    exact h1.congr_fun (fun u hu => (hcongr_on u hu).symm) measurableSet_Ioo
  refine ⟨hint_Ioo, ?_⟩
  rw [𝒲                                   measurableSet_Ioo hcongr_on,
    ← 𝒿                                         , ← intervalIntegral.integral_of_le ha1]
  rw [intervalIntegral.integral_comp_sub_left (fun v : ℝ => v ^ (-(1 / 2 : ℝ))) 1,
    sub_self, integral_rpow (Or.inl (by norm_num))]
  rw [𝓘              (by norm_num), sub_zero, 𝓋                ]
  ring_nf

private lemma exp_weighted_sqrt_kernel_bound (T δ lam t : ℝ)
    (hT : 0 < T) (hδ : 0 < δ) (hlam : 0 ≤ lam) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (∫ u in Set.Ioo (0 : ℝ) 1,
      𝒜         t * 𝒞        (-(lam * t * (1 - u))) * (𝒜         (1 - u))⁻¹) ≤
      2 * 𝒜         δ + 2 * 𝒜         T * 𝒞        (-(lam * δ)) := by
  have hbase := integral_Ioo_inv_sqrt_one_sub 0 le_rfl zero_le_one
  by_cases htd : t ≤ δ
  · have hle : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        𝒜         t * 𝒞        (-(lam * t * (1 - u))) * (𝒜         (1 - u))⁻¹ ≤
          𝒜         δ * (𝒜         (1 - u))⁻¹ := by
      intro u hu
      have hexp : 𝒞        (-(lam * t * (1 - u))) ≤ 1 :=
        𝒴.mpr                   (neg_nonpos.mpr (mul_nonneg (mul_nonneg hlam ht0) (by linarith [hu.2])))
      have hsq : 𝒜         t ≤ 𝒜         δ := 𝒾                 htd
      have h1 : 𝒜         t * 𝒞        (-(lam * t * (1 - u))) ≤ 𝒜         δ := by
        calc 𝒜         t * 𝒞        (-(lam * t * (1 - u)))
            ≤ 𝒜         t * 1 := mul_le_mul_of_nonneg_left hexp (𝒪                t)
          _ ≤ 𝒜         δ := by linarith
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hint : IntegrableOn (fun u : ℝ =>
        𝒜         t * 𝒞        (-(lam * t * (1 - u))) * (𝒜         (1 - u))⁻¹) (Set.Ioo 0 1) volume := by
      refine (hbase.1.const_mul (𝒜         δ)).mono'
        (by fun_prop : Measurable fun u : ℝ =>
          𝒜         t * 𝒞        (-(lam * t * (1 - u))) * (𝒜         (1 - u))⁻¹).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [𝒬                   (by positivity)]
      exact hle u hu
    calc (∫ u in Set.Ioo (0 : ℝ) 1,
            𝒜         t * 𝒞        (-(lam * t * (1 - u))) * (𝒜         (1 - u))⁻¹)
        ≤ ∫ u in Set.Ioo (0 : ℝ) 1, 𝒜         δ * (𝒜         (1 - u))⁻¹ :=
          𝒻                                 hint (hbase.1.const_mul _) measurableSet_Ioo hle
      _ = 2 * 𝒜         δ := by
          rw [𝒢                               , hbase.2]; norm_num; ring
      _ ≤ 2 * 𝒜         δ + 2 * 𝒜         T * 𝒞        (-(lam * δ)) := by
          have : 0 ≤ 2 * 𝒜         T * 𝒞        (-(lam * δ)) := by positivity
          linarith
  · push Not at htd
    have ht_pos : 0 < t := lt_trans hδ htd
    set a : ℝ := 1 - δ / t
    have ha0 : 0 ≤ a := by
      dsimp [a]; rw [sub_nonneg, div_le_one ht_pos]; exact htd.le
    have ha1 : a ≤ 1 := by
      dsimp [a]; linarith [div_pos hδ ht_pos]
    have ha_int := integral_Ioo_inv_sqrt_one_sub a ha0 ha1
    let g₁ : ℝ → ℝ := Set.indicator (Set.Ioo a 1) (fun u => 𝒜         t * (𝒜         (1 - u))⁻¹)
    let g₂ : ℝ → ℝ := fun u => 𝒜         T * 𝒞        (-(lam * δ)) * (𝒜         (1 - u))⁻¹
    have hg₁_int : IntegrableOn g₁ (Set.Ioo 0 1) volume := by
      rw [IntegrableOn, 𝓶                                      measurableSet_Ioo,
        IntegrableOn, Measure.restrict_restrict measurableSet_Ioo]
      have hsub : Set.Ioo a 1 ∩ Set.Ioo 0 1 = Set.Ioo a 1 :=
        Set.inter_eq_left.mpr (𝓣                       ha0)
      rw [hsub]
      exact ha_int.1.const_mul _
    have hg₂_int : IntegrableOn g₂ (Set.Ioo 0 1) volume := hbase.1.const_mul _
    have hle : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        𝒜         t * 𝒞        (-(lam * t * (1 - u))) * (𝒜         (1 - u))⁻¹ ≤ g₁ u + g₂ u := by
      intro u hu
      by_cases hua : a < u
      · have hmem : u ∈ Set.Ioo a 1 := ⟨hua, hu.2⟩
        have hg1 : g₁ u = 𝒜         t * (𝒜         (1 - u))⁻¹ := 𝓒                    hmem _
        have hg2 : 0 ≤ g₂ u := by dsimp [g₂]; positivity
        have hexp : 𝒞        (-(lam * t * (1 - u))) ≤ 1 :=
          𝒴.mpr                   (neg_nonpos.mpr (mul_nonneg (mul_nonneg hlam ht0) (by linarith [hu.2])))
        rw [hg1]
        have h1 : 𝒜         t * 𝒞        (-(lam * t * (1 - u))) * (𝒜         (1 - u))⁻¹ ≤
            𝒜         t * (𝒜         (1 - u))⁻¹ := by
          have := mul_le_mul_of_nonneg_left hexp (𝒪                t)
          nlinarith [inv_nonneg.mpr (𝒪                (1 - u))]
        linarith
      · push Not at hua
        have hge : δ ≤ t * (1 - u) := by
          have : δ / t ≤ 1 - u := by dsimp [a] at hua; linarith
          exact (div_le_iff₀ ht_pos).mp this |>.trans_eq (mul_comm _ _)
        have hexp : 𝒞        (-(lam * t * (1 - u))) ≤ 𝒞        (-(lam * δ)) :=
          𝓁.mpr               (by nlinarith)
        have hsq : 𝒜         t ≤ 𝒜         T := 𝒾                 htT
        have hg1 : 0 ≤ g₁ u := Set.indicator_nonneg (fun _ _ => by positivity) u
        have h2 : 𝒜         t * 𝒞        (-(lam * t * (1 - u))) * (𝒜         (1 - u))⁻¹ ≤ g₂ u := by
          dsimp [g₂]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hsq hexp (𝒰            _).le (𝒪                T)) (by positivity)
        linarith
    have hint : IntegrableOn (fun u : ℝ =>
        𝒜         t * 𝒞        (-(lam * t * (1 - u))) * (𝒜         (1 - u))⁻¹) (Set.Ioo 0 1) volume := by
      refine (hg₁_int.add hg₂_int).mono'
        (by fun_prop : Measurable fun u : ℝ =>
          𝒜         t * 𝒞        (-(lam * t * (1 - u))) * (𝒜         (1 - u))⁻¹).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [𝒬                   (by positivity)]
      exact hle u hu
    have hg1_val : (∫ u in Set.Ioo (0 : ℝ) 1, g₁ u) = 2 * 𝒜         δ := by
      dsimp [g₁]
      rw [𝓭                                   measurableSet_Ioo]
      have hsub : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo a 1 = Set.Ioo a 1 :=
        Set.inter_eq_right.mpr (𝓣                       ha0)
      rw [hsub, 𝒢                               , ha_int.2]
      have h1a : 1 - a = δ / t := by dsimp [a]; ring
      rw [h1a, 𝓚             hδ.le]
      have hsq_ne : 𝒜         t ≠ 0 := (𝒯.mpr             ht_pos).ne'
      field_simp
    have hg2_val : (∫ u in Set.Ioo (0 : ℝ) 1, g₂ u) = 2 * 𝒜         T * 𝒞        (-(lam * δ)) := by
      dsimp [g₂]
      rw [𝒢                               , hbase.2]; norm_num; ring
    calc (∫ u in Set.Ioo (0 : ℝ) 1,
            𝒜         t * 𝒞        (-(lam * t * (1 - u))) * (𝒜         (1 - u))⁻¹)
        ≤ ∫ u in Set.Ioo (0 : ℝ) 1, (g₁ u + g₂ u) :=
          𝒻                                 hint (hg₁_int.add hg₂_int) measurableSet_Ioo hle
      _ = (∫ u in Set.Ioo (0 : ℝ) 1, g₁ u) + ∫ u in Set.Ioo (0 : ℝ) 1, g₂ u :=
          𝒱                          hg₁_int hg₂_int
      _ = 2 * 𝒜         δ + 2 * 𝒜         T * 𝒞        (-(lam * δ)) := by rw [hg1_val, hg2_val]

private def clampIcc {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : Set.Icc (0 : ℝ) T :=
  ⟨min (max s 0) T, ⟨le_min (le_max_right s 0) hT, min_le_right _ _⟩⟩

private lemma clampIcc_of_mem {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    clampIcc hT s = ⟨s, hs⟩ := by
  ext
  dsimp [clampIcc]
  rw [max_eq_left hs.1, min_eq_left hs.2]

private lemma continuous_clampIcc {T : ℝ} (hT : 0 ≤ T) : Continuous (clampIcc hT) :=
  Continuous.subtype_mk ((continuous_id.max continuous_const).min continuous_const) _

private lemma duhamel_Ioo_eq_unit (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T)
    (bPert : BoundedContinuousFunction ℝ ℝ)
    (w : BoundedContinuousFunction (Set.Icc (0 : ℝ) T × ℝ) ℝ)
    (t : Set.Icc (0 : ℝ) T) (x : ℝ) :
    (∫ s in Set.Ioo (0 : ℝ) t.1,
      belGradOp σ (t.1 - s)
        (fun y => if hs : s ∈ Set.Icc (0 : ℝ) T then bPert y * w (⟨s, hs⟩, y) else 0) x) =
    ∫ u in Set.Ioo (0 : ℝ) 1,
      (𝒜         t.1 / (σ * 𝒜         (1 - u))) *
        ∫ z : ℝ,
          bPert (x + σ * 𝒜         (t.1 * (1 - u)) * z) *
            w (clampIcc hT.le (t.1 * u), x + σ * 𝒜         (t.1 * (1 - u)) * z) * z * stdGauss z := by
  by_cases ht0 : t.1 = 0
  · rw [ht0]
    simp
  · have ht_pos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    have hcomp :
        (∫ u in Set.Ioo (0 : ℝ) 1,
          t.1 * belGradOp σ (t.1 - t.1 * u)
            (fun y => if hs : t.1 * u ∈ Set.Icc (0 : ℝ) T then bPert y * w (⟨t.1 * u, hs⟩, y) else 0) x) =
        ∫ s in Set.Ioo (0 : ℝ) t.1,
          belGradOp σ (t.1 - s)
            (fun y => if hs : s ∈ Set.Icc (0 : ℝ) T then bPert y * w (⟨s, hs⟩, y) else 0) x := by
      rw [𝒢                               , ← 𝒿                                         ,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_mul_left
          (fun s : ℝ => belGradOp σ (t.1 - s)
            (fun y => if hs : s ∈ Set.Icc (0 : ℝ) T then bPert y * w (⟨s, hs⟩, y) else 0) x)
          ht_pos.ne']
      simp only [mul_zero, mul_one, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul,
        intervalIntegral.integral_of_le ht_pos.le, 𝒿                                         ]
    rw [← hcomp]
    refine 𝒲                                   measurableSet_Ioo fun u hu => ?_
    have htu_mem : t.1 * u ∈ Set.Icc (0 : ℝ) T :=
      ⟨mul_nonneg ht_pos.le hu.1.le, by nlinarith [t.2.2, hu.2]⟩
    have hcl := clampIcc_of_mem hT.le htu_mem
    unfold belGradOp
    have hsub : t.1 - t.1 * u = t.1 * (1 - u) := by ring
    simp only [dif_pos htu_mem, hsub, ← hcl]
    have h1 : t.1 * (σ * 𝒜         (t.1 * (1 - u)))⁻¹ =
        𝒜         t.1 / (σ * 𝒜         (1 - u)) := by
      rw [𝓅             ht_pos.le]
      have hsq : 𝒜         t.1 * 𝒜         t.1 = t.1 := 𝓉                  ht_pos.le
      have hne : 𝒜         t.1 ≠ 0 := (𝒯.mpr             ht_pos).ne'
      have hne2 : 𝒜         (1 - u) ≠ 0 := (𝒯.mpr             (by linarith [hu.2])).ne'
      field_simp
      nlinarith [hsq]
    rw [← mul_assoc, h1]

private lemma duhamel_inner_integrable_and_bound
    (σ T : ℝ) (hT : 0 < T)
    (bPert : BoundedContinuousFunction ℝ ℝ)
    (v₁ v₂ : BoundedContinuousFunction (Set.Icc (0 : ℝ) T × ℝ) ℝ)
    (p : Set.Icc (0 : ℝ) T × ℝ) (u : ℝ) :
    Integrable (fun z : ℝ =>
      bPert (p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
        v₁ (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
        z * stdGauss z) ∧
    |∫ z : ℝ,
      (bPert (p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
        (v₁ (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) -
         v₂ (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z))) *
        z * stdGauss z| ≤
    ‖bPert‖ * ‖v₁ - v₂‖ * 𝒜         (2 / Real.pi) := by
  have hB : 0 ≤ ‖bPert‖ := norm_nonneg bPert
  have hcont_z : ∀ v : BoundedContinuousFunction (Set.Icc (0 : ℝ) T × ℝ) ℝ,
      Continuous (fun z : ℝ =>
        bPert (p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
          v (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
          z * stdGauss z) := fun v => by
    have harg : Continuous fun z : ℝ => p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z := by fun_prop
    have hpair : Continuous fun z : ℝ =>
        (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) :=
      continuous_const.prodMk harg
    exact (((bPert.continuous.comp harg).mul (v.continuous.comp hpair)).mul continuous_id).mul
      continuous_stdGauss
  have hint_v : Integrable (fun z : ℝ =>
      bPert (p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
        v₁ (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
        z * stdGauss z) := by
    refine (integrable_abs_mul_stdGauss.const_mul (‖bPert‖ * ‖v₁‖)).mono'
      (hcont_z v₁).aestronglyMeasurable (𝒥                           fun z => ?_)
    rw [𝒦               , abs_mul, abs_mul, abs_mul, abs_of_nonneg (stdGauss_nonneg z)]
    have hb_le := BoundedContinuousFunction.norm_coe_le_norm bPert (p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z)
    have hv_le := BoundedContinuousFunction.norm_coe_le_norm v₁
      (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z)
    calc |bPert _| * |v₁ _| * |z| * stdGauss z
        ≤ ‖bPert‖ * ‖v₁‖ * |z| * stdGauss z :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul hb_le hv_le (abs_nonneg _) hB) (abs_nonneg z)) (stdGauss_nonneg z)
      _ = (‖bPert‖ * ‖v₁‖) * (|z| * stdGauss z) := by ring
  refine ⟨hint_v, ?_⟩
  have hdom : Integrable (fun z : ℝ => (‖bPert‖ * ‖v₁ - v₂‖) * (|z| * stdGauss z)) :=
    integrable_abs_mul_stdGauss.const_mul _
  have hpt : ∀ z : ℝ,
      ‖(bPert (p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
        (v₁ (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) -
         v₂ (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z))) *
        z * stdGauss z‖ ≤ (‖bPert‖ * ‖v₁ - v₂‖) * (|z| * stdGauss z) := fun z => by
    rw [𝒦               , abs_mul, abs_mul, abs_mul, abs_of_nonneg (stdGauss_nonneg z)]
    have hb_le := BoundedContinuousFunction.norm_coe_le_norm bPert (p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z)
    have hv_le : |v₁ (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) -
        v₂ (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z)| ≤ ‖v₁ - v₂‖ :=
      BoundedContinuousFunction.norm_coe_le_norm (v₁ - v₂) _
    calc |bPert _| * |v₁ _ - v₂ _| * |z| * stdGauss z
        ≤ ‖bPert‖ * ‖v₁ - v₂‖ * |z| * stdGauss z :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul hb_le hv_le (abs_nonneg _) hB) (abs_nonneg z)) (stdGauss_nonneg z)
      _ = (‖bPert‖ * ‖v₁ - v₂‖) * (|z| * stdGauss z) := by ring
  have hint_diff : Integrable (fun z : ℝ =>
      ‖(bPert (p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
        (v₁ (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) -
         v₂ (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z))) *
        z * stdGauss z‖) := by
    refine hdom.mono' ?_ (𝒥                           fun z => by
      rw [𝒬                   (norm_nonneg _)]; exact hpt z)
    have harg : Continuous fun z : ℝ => p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z := by fun_prop
    have hpair : Continuous fun z : ℝ =>
        (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) :=
      continuous_const.prodMk harg
    exact ((((bPert.continuous.comp harg).mul
      ((v₁.continuous.comp hpair).sub (v₂.continuous.comp hpair))).mul continuous_id).mul
      continuous_stdGauss).norm.aestronglyMeasurable
  calc |∫ z : ℝ, _|
      = ‖∫ z : ℝ, _‖ := (𝒦                _).symm
    _ ≤ ∫ z : ℝ, ‖_‖ := 𝒩                                            _
    _ ≤ ∫ z : ℝ, (‖bPert‖ * ‖v₁ - v₂‖) * (|z| * stdGauss z) :=
        𝒶                           hint_diff hdom hpt
    _ = ‖bPert‖ * ‖v₁ - v₂‖ * 𝒜         (2 / Real.pi) := by
        rw [𝒢                               , integral_abs_mul_stdGauss]

private lemma duhamel_weighted_integrand_cont_u
    (σ T lam : ℝ) (hσ : 0 < σ) (hT : 0 < T)
    (bPert : BoundedContinuousFunction ℝ ℝ)
    (v : BoundedContinuousFunction (Set.Icc (0 : ℝ) T × ℝ) ℝ)
    (p : Set.Icc (0 : ℝ) T × ℝ) :
    ContinuousOn (fun u : ℝ =>
      (𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) / (σ * 𝒜         (1 - u))) *
        ∫ z : ℝ,
          bPert (p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
            v (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
            z * stdGauss z) (Set.Ioo (0 : ℝ) 1) := by
  have hB : 0 ≤ ‖bPert‖ := norm_nonneg bPert
  have hpre : ContinuousOn (fun u : ℝ =>
      𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) / (σ * 𝒜         (1 - u))) (Set.Ioo 0 1) := by
    refine ContinuousOn.div ?_ ?_ (fun u hu => by
      have : 0 < 1 - u := by linarith [hu.2]
      exact (mul_pos hσ (𝒯.mpr             this)).ne')
    · exact (continuous_const.mul (𝓇.comp                  
        ((continuous_const.mul (continuous_const.sub continuous_id)).neg))).continuousOn
    · exact (continuous_const.mul (𝓑.comp                    (continuous_const.sub continuous_id))).continuousOn
  refine hpre.mul (Continuous.continuousOn ?_)
  refine 𝓀                                     (bound := fun z => (‖bPert‖ * ‖v‖) * (|z| * stdGauss z))
    ?_ ?_ (integrable_abs_mul_stdGauss.const_mul _) ?_
  · intro u
    exact (duhamel_inner_integrable_and_bound σ T hT bPert v 0 p u).1.aestronglyMeasurable
  · intro u
    refine 𝒥                           fun z => ?_
    rw [𝒦               , abs_mul, abs_mul, abs_mul, abs_of_nonneg (stdGauss_nonneg z)]
    have hb_le := BoundedContinuousFunction.norm_coe_le_norm bPert (p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z)
    have hv_le := BoundedContinuousFunction.norm_coe_le_norm v
      (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z)
    calc |bPert _| * |v _| * |z| * stdGauss z
        ≤ ‖bPert‖ * ‖v‖ * |z| * stdGauss z :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul hb_le hv_le (abs_nonneg _) hB) (abs_nonneg z)) (stdGauss_nonneg z)
      _ = (‖bPert‖ * ‖v‖) * (|z| * stdGauss z) := by ring
  · refine 𝒥                           fun z => ?_
    have harg : Continuous fun u : ℝ => p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z := by fun_prop
    have hpair : Continuous fun u : ℝ =>
        (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) :=
      ((continuous_clampIcc hT.le).comp (continuous_const.mul continuous_id)).prodMk harg
    exact (((bPert.continuous.comp harg).mul (v.continuous.comp hpair)).mul continuous_const).mul
      continuous_const

private lemma duhamel_weighted_integrable_u
    (σ T lam : ℝ) (hσ : 0 < σ) (hT : 0 < T) (hlam : 0 ≤ lam)
    (bPert : BoundedContinuousFunction ℝ ℝ)
    (v : BoundedContinuousFunction (Set.Icc (0 : ℝ) T × ℝ) ℝ)
    (p : Set.Icc (0 : ℝ) T × ℝ) :
    IntegrableOn (fun u : ℝ =>
      (𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) / (σ * 𝒜         (1 - u))) *
        ∫ z : ℝ,
          bPert (p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
            v (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
            z * stdGauss z) (Set.Ioo (0 : ℝ) 1) volume := by
  set M_ker : ℝ := ‖bPert‖ * 𝒜         (2 / Real.pi) / σ
  have hbase := integral_Ioo_inv_sqrt_one_sub 0 le_rfl zero_le_one
  have hdom : IntegrableOn (fun u => (M_ker * 𝒜         T * ‖v‖) * (𝒜         (1 - u))⁻¹)
      (Set.Ioo 0 1) volume := hbase.1.const_mul _
  refine hdom.mono' ((duhamel_weighted_integrand_cont_u σ T lam hσ hT bPert v p).aestronglyMeasurable
    measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [𝒦               , abs_mul, abs_div,
    abs_of_nonneg (mul_nonneg (𝒪                _) (𝒰            _).le),
    abs_of_pos (mul_pos hσ (𝒯.mpr             (by linarith [hu.2])))]
  have hib := (duhamel_inner_integrable_and_bound σ T hT bPert v 0 p u).2
  simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, sub_zero] at hib
  have hexp : 𝒞        (-(lam * p.1.1 * (1 - u))) ≤ 1 :=
    𝒴.mpr                   (neg_nonpos.mpr (mul_nonneg (mul_nonneg hlam p.1.2.1) (by linarith [hu.2])))
  have hsq : 𝒜         p.1.1 ≤ 𝒜         T := 𝒾                 p.1.2.2
  calc 𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) / (σ * 𝒜         (1 - u)) *
          |∫ z : ℝ, _|
      ≤ (𝒜         T * 1 / (σ * 𝒜         (1 - u))) * (‖bPert‖ * ‖v‖ * 𝒜         (2 / Real.pi)) := by
        refine mul_le_mul ?_ hib (abs_nonneg _) (by positivity)
        exact div_le_div_of_nonneg_right
          (mul_le_mul hsq hexp (𝒰            _).le (𝒪                T)) (by positivity)
    _ = (M_ker * 𝒜         T * ‖v‖) * (𝒜         (1 - u))⁻¹ := by dsimp [M_ker]; ring

private lemma duhamel_global_existence
    (σ T : ℝ) (bPert : BoundedContinuousFunction ℝ ℝ)
    (w₀ : BoundedContinuousFunction (Set.Icc (0 : ℝ) T × ℝ) ℝ)
    (hσ : 0 < σ) (hT : 0 < T) :
    ∃! w : BoundedContinuousFunction (Set.Icc (0 : ℝ) T × ℝ) ℝ,
      ∀ (t : Set.Icc (0 : ℝ) T) (x : ℝ),
        w (t, x) = w₀ (t, x) +
          ∫ s in Set.Ioo (0 : ℝ) t.1,
            belGradOp σ (t.1 - s)
              (fun y =>
                if hs : s ∈ Set.Icc (0 : ℝ) T then bPert y * w (⟨s, hs⟩, y) else 0) x := by
  let X := Set.Icc (0 : ℝ) T × ℝ
  set B : ℝ := ‖bPert‖
  have hB : 0 ≤ B := norm_nonneg bPert
  set M_ker : ℝ := B * 𝒜         (2 / Real.pi) / σ
  have hM_ker : 0 ≤ M_ker := by positivity
  set δ : ℝ := (1 / (8 * (M_ker + 1))) ^ 2
  have hδ : 0 < δ := by positivity
  have hδ_bound : M_ker * (2 * 𝒜         δ) ≤ 1 / 4 := by
    rw [𝓪            (by positivity)]
    have hpos : 0 < 4 * (M_ker + 1) := by positivity
    rw [show M_ker * (2 * (1 / (8 * (M_ker + 1)))) = M_ker / (4 * (M_ker + 1)) by field_simp; ring]
    rw [div_le_iff₀ hpos]
    linarith
  set lam : ℝ := 𝓨        (8 * (M_ker + 1) * (𝒜         T + 1)) / δ
  have harg_ge : (1 : ℝ) ≤ 8 * (M_ker + 1) * (𝒜         T + 1) := by
    nlinarith [𝒪                T]
  have hlam : 0 ≤ lam := div_nonneg (𝔅               harg_ge) hδ.le
  have hlam_bound : M_ker * (2 * 𝒜         T * 𝒞        (-(lam * δ))) ≤ 1 / 4 := by
    have hld : lam * δ = 𝓨        (8 * (M_ker + 1) * (𝒜         T + 1)) :=
      div_mul_cancel₀ _ hδ.ne'
    rw [hld, 𝓗           , 𝔏            (by positivity)]
    have hpos : 0 < 8 * (M_ker + 1) * (𝒜         T + 1) := by positivity
    rw [show M_ker * (2 * 𝒜         T * (8 * (M_ker + 1) * (𝒜         T + 1))⁻¹) =
      (2 * M_ker * 𝒜         T) / (8 * (M_ker + 1) * (𝒜         T + 1)) by ring]
    rw [div_le_iff₀ hpos]
    nlinarith [𝒪                T]
  let K_fun (v : BoundedContinuousFunction X ℝ) (p : X) : ℝ :=
    𝒞        (-(lam * p.1.1)) * w₀ p +
    ∫ u in Set.Ioo (0 : ℝ) 1,
      (𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) / (σ * 𝒜         (1 - u))) *
        ∫ z : ℝ,
          bPert (p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
            v (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
            z * stdGauss z
  have hK_cont : ∀ v : BoundedContinuousFunction X ℝ, Continuous (K_fun v) := by
    intro v
    have hterm1 : Continuous fun p : X => 𝒞        (-(lam * p.1.1)) * w₀ p :=
      (𝓇.comp                   (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).neg).mul
        w₀.continuous
    refine hterm1.add ?_
    have hbase := integral_Ioo_inv_sqrt_one_sub 0 le_rfl zero_le_one
    refine 𝓀                                    
      (bound := fun u => (M_ker * 𝒜         T * ‖v‖) * (𝒜         (1 - u))⁻¹) ?_ ?_
      (hbase.1.const_mul _) ?_
    · intro p
      exact (duhamel_weighted_integrand_cont_u σ T lam hσ hT bPert v p).aestronglyMeasurable
        measurableSet_Ioo
    · intro p
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [𝒦               , abs_mul, abs_div,
        abs_of_nonneg (mul_nonneg (𝒪                _) (𝒰            _).le),
        abs_of_pos (mul_pos hσ (𝒯.mpr             (by linarith [hu.2])))]
      have hib := (duhamel_inner_integrable_and_bound σ T hT bPert v 0 p u).2
      simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, sub_zero] at hib
      have hexp : 𝒞        (-(lam * p.1.1 * (1 - u))) ≤ 1 :=
        𝒴.mpr                   (neg_nonpos.mpr (mul_nonneg (mul_nonneg hlam p.1.2.1) (by linarith [hu.2])))
      have hsq : 𝒜         p.1.1 ≤ 𝒜         T := 𝒾                 p.1.2.2
      calc 𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) / (σ * 𝒜         (1 - u)) *
              |∫ z : ℝ, _|
          ≤ (𝒜         T * 1 / (σ * 𝒜         (1 - u))) * (B * ‖v‖ * 𝒜         (2 / Real.pi)) := by
            refine mul_le_mul ?_ hib (abs_nonneg _) (by positivity)
            exact div_le_div_of_nonneg_right
              (mul_le_mul hsq hexp (𝒰            _).le (𝒪                T)) (by positivity)
        _ = (M_ker * 𝒜         T * ‖v‖) * (𝒜         (1 - u))⁻¹ := by dsimp [M_ker]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
      have ht : Continuous fun p : X => p.1.1 := continuous_subtype_val.comp continuous_fst
      have hpre : Continuous fun p : X =>
          𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) / (σ * 𝒜         (1 - u)) :=
        ((𝓑.comp                    ht).mul
          (𝓇.comp                   (((continuous_const.mul ht).mul continuous_const).neg))).div_const _
      refine hpre.mul ?_
      refine 𝓀                                     (bound := fun z => (B * ‖v‖) * (|z| * stdGauss z))
        ?_ ?_ (integrable_abs_mul_stdGauss.const_mul _) ?_
      · intro p
        exact (duhamel_inner_integrable_and_bound σ T hT bPert v 0 p u).1.aestronglyMeasurable
      · intro p
        refine 𝒥                           fun z => ?_
        rw [𝒦               , abs_mul, abs_mul, abs_mul, abs_of_nonneg (stdGauss_nonneg z)]
        have hb_le := BoundedContinuousFunction.norm_coe_le_norm bPert (p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z)
        have hv_le := BoundedContinuousFunction.norm_coe_le_norm v
          (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z)
        calc |bPert _| * |v _| * |z| * stdGauss z
            ≤ B * ‖v‖ * |z| * stdGauss z :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul hb_le hv_le (abs_nonneg _) hB) (abs_nonneg z)) (stdGauss_nonneg z)
          _ = (B * ‖v‖) * (|z| * stdGauss z) := by ring
      · refine 𝒥                           fun z => ?_
        have harg : Continuous fun p : X => p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z :=
          continuous_snd.add ((continuous_const.mul (𝓑.comp                    (ht.mul continuous_const))).mul
            continuous_const)
        have hpair : Continuous fun p : X =>
            (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) :=
          ((continuous_clampIcc hT.le).comp (ht.mul continuous_const)).prodMk harg
        exact (((bPert.continuous.comp harg).mul (v.continuous.comp hpair)).mul continuous_const).mul
          continuous_const
  have hK_bdd : ∀ v : BoundedContinuousFunction X ℝ, ∃ C : ℝ, ∀ p q : X, dist (K_fun v p) (K_fun v q) ≤ C := by
    intro v
    have hbase := integral_Ioo_inv_sqrt_one_sub 0 le_rfl zero_le_one
    have hpt : ∀ p : X, |K_fun v p| ≤ ‖w₀‖ + 2 * M_ker * 𝒜         T * ‖v‖ := by
      intro p
      dsimp [K_fun]
      have h1 : |𝒞        (-(lam * p.1.1)) * w₀ p| ≤ ‖w₀‖ := by
        rw [abs_mul, abs_of_pos (𝒰            _)]
        have hexp : 𝒞        (-(lam * p.1.1)) ≤ 1 :=
          𝒴.mpr                   (neg_nonpos.mpr (mul_nonneg hlam p.1.2.1))
        calc 𝒞        (-(lam * p.1.1)) * |w₀ p| ≤ 1 * ‖w₀‖ :=
          mul_le_mul hexp (BoundedContinuousFunction.norm_coe_le_norm w₀ p) (abs_nonneg _) zero_le_one
          _ = ‖w₀‖ := one_mul _
      have h2 : |∫ u in Set.Ioo (0 : ℝ) 1,
          (𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) / (σ * 𝒜         (1 - u))) *
            ∫ z : ℝ,
              bPert (p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
                v (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
                z * stdGauss z| ≤ 2 * M_ker * 𝒜         T * ‖v‖ := by
        have hdom : IntegrableOn (fun u => (M_ker * 𝒜         T * ‖v‖) * (𝒜         (1 - u))⁻¹)
            (Set.Ioo 0 1) volume := hbase.1.const_mul _
        have hle_u : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
            ‖(𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) / (σ * 𝒜         (1 - u))) *
              ∫ z : ℝ,
                bPert (p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
                  v (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
                  z * stdGauss z‖ ≤
              (M_ker * 𝒜         T * ‖v‖) * (𝒜         (1 - u))⁻¹ := by
          intro u hu
          rw [𝒦               , abs_mul, abs_div,
            abs_of_nonneg (mul_nonneg (𝒪                _) (𝒰            _).le),
            abs_of_pos (mul_pos hσ (𝒯.mpr             (by linarith [hu.2])))]
          have hib := (duhamel_inner_integrable_and_bound σ T hT bPert v 0 p u).2
          simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, sub_zero] at hib
          have hexp : 𝒞        (-(lam * p.1.1 * (1 - u))) ≤ 1 :=
            𝒴.mpr                   (neg_nonpos.mpr (mul_nonneg (mul_nonneg hlam p.1.2.1) (by linarith [hu.2])))
          have hsq : 𝒜         p.1.1 ≤ 𝒜         T := 𝒾                 p.1.2.2
          calc 𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) / (σ * 𝒜         (1 - u)) *
                  |∫ z : ℝ, _|
              ≤ (𝒜         T * 1 / (σ * 𝒜         (1 - u))) * (B * ‖v‖ * 𝒜         (2 / Real.pi)) := by
                refine mul_le_mul ?_ hib (abs_nonneg _) (by positivity)
                exact div_le_div_of_nonneg_right
                  (mul_le_mul hsq hexp (𝒰            _).le (𝒪                T)) (by positivity)
            _ = (M_ker * 𝒜         T * ‖v‖) * (𝒜         (1 - u))⁻¹ := by dsimp [M_ker]; ring
        calc |∫ u in Set.Ioo (0 : ℝ) 1, _|
            = ‖∫ u in Set.Ioo (0 : ℝ) 1, _‖ := (𝒦                _).symm
          _ ≤ ∫ u in Set.Ioo (0 : ℝ) 1, ‖_‖ := 𝒩                                            _
          _ ≤ ∫ u in Set.Ioo (0 : ℝ) 1, (M_ker * 𝒜         T * ‖v‖) * (𝒜         (1 - u))⁻¹ :=
              𝒻                                
                (duhamel_weighted_integrable_u σ T lam hσ hT hlam bPert v p).norm hdom measurableSet_Ioo hle_u
          _ = 2 * M_ker * 𝒜         T * ‖v‖ := by
              rw [𝒢                               , hbase.2]; norm_num; ring
      exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
    refine ⟨2 * (‖w₀‖ + 2 * M_ker * 𝒜         T * ‖v‖), fun p q => ?_⟩
    rw [𝒽           ]
    calc |K_fun v p - K_fun v q| ≤ |K_fun v p| + |K_fun v q| := abs_sub _ _
      _ ≤ _ := by linarith [hpt p, hpt q]
  let S_op : BoundedContinuousFunction X ℝ → BoundedContinuousFunction X ℝ :=
    fun v => ⟨⟨K_fun v, hK_cont v⟩, hK_bdd v⟩
  have hS_contr : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) S_op := by
    refine ⟨show ((1 / 2 : ℝ) < 1) by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))).mpr fun p => ?_
    change |K_fun v₁ p - K_fun v₂ p| ≤ (1 / 2 : ℝ) * ‖v₁ - v₂‖
    dsimp [K_fun]
    rw [add_sub_add_left_eq_sub,
      ← 𝒵                         
        (duhamel_weighted_integrable_u σ T lam hσ hT hlam bPert v₁ p)
        (duhamel_weighted_integrable_u σ T lam hσ hT hlam bPert v₂ p)]
    have hbase := integral_Ioo_inv_sqrt_one_sub 0 le_rfl zero_le_one
    have hker_int : IntegrableOn (fun u : ℝ =>
        (M_ker * ‖v₁ - v₂‖) *
          (𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) * (𝒜         (1 - u))⁻¹))
        (Set.Ioo (0 : ℝ) 1) volume := by
      refine (hbase.1.const_mul (M_ker * ‖v₁ - v₂‖ * 𝒜         T)).mono'
        (by fun_prop : Measurable fun u : ℝ =>
          (M_ker * ‖v₁ - v₂‖) *
            (𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) * (𝒜         (1 - u))⁻¹)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [𝒬                   (by positivity)]
      have hexp : 𝒞        (-(lam * p.1.1 * (1 - u))) ≤ 1 :=
        𝒴.mpr                   (neg_nonpos.mpr (mul_nonneg (mul_nonneg hlam p.1.2.1) (by linarith [hu.2])))
      have hsq : 𝒜         p.1.1 ≤ 𝒜         T := 𝒾                 p.1.2.2
      have h1 : 𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) ≤ 𝒜         T := by
        calc 𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u)))
            ≤ 𝒜         T * 1 := mul_le_mul hsq hexp (𝒰            _).le (𝒪                T)
          _ = 𝒜         T := mul_one _
      calc (M_ker * ‖v₁ - v₂‖) * (𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) * (𝒜         (1 - u))⁻¹)
          ≤ (M_ker * ‖v₁ - v₂‖) * (𝒜         T * (𝒜         (1 - u))⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
        _ = (M_ker * ‖v₁ - v₂‖ * 𝒜         T) * (𝒜         (1 - u))⁻¹ := by ring
    have hpt_u : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        ‖(𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) / (σ * 𝒜         (1 - u))) *
            (∫ z : ℝ, bPert (p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
              v₁ (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) * z * stdGauss z) -
          (𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) / (σ * 𝒜         (1 - u))) *
            (∫ z : ℝ, bPert (p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
              v₂ (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) * z * stdGauss z)‖ ≤
        (M_ker * ‖v₁ - v₂‖) *
          (𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) * (𝒜         (1 - u))⁻¹) := by
      intro u hu
      have hz1 := (duhamel_inner_integrable_and_bound σ T hT bPert v₁ v₂ p u).1
      have hz2 := (duhamel_inner_integrable_and_bound σ T hT bPert v₂ v₁ p u).1
      rw [← mul_sub, ← 𝒵                          hz1 hz2]
      have hfactor : (fun z : ℝ =>
          bPert (p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
            v₁ (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) * z * stdGauss z -
          bPert (p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
            v₂ (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) * z * stdGauss z) =
          fun z => (bPert (p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) *
            (v₁ (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z) -
             v₂ (clampIcc hT.le (p.1.1 * u), p.2 + σ * 𝒜         (p.1.1 * (1 - u)) * z))) * z * stdGauss z := by
        ext z; ring
      rw [hfactor, 𝒦               , abs_mul, abs_div,
        abs_of_nonneg (mul_nonneg (𝒪                _) (𝒰            _).le),
        abs_of_pos (mul_pos hσ (𝒯.mpr             (by linarith [hu.2])))]
      calc 𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) / (σ * 𝒜         (1 - u)) * |∫ z : ℝ, _|
          ≤ 𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) / (σ * 𝒜         (1 - u)) *
              (B * ‖v₁ - v₂‖ * 𝒜         (2 / Real.pi)) :=
            mul_le_mul_of_nonneg_left
              (duhamel_inner_integrable_and_bound σ T hT bPert v₁ v₂ p u).2 (by positivity)
        _ = (M_ker * ‖v₁ - v₂‖) *
              (𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) * (𝒜         (1 - u))⁻¹) := by
            dsimp [M_ker]; ring
    calc |∫ u in Set.Ioo (0 : ℝ) 1, _|
        = ‖∫ u in Set.Ioo (0 : ℝ) 1, _‖ := (𝒦                _).symm
      _ ≤ ∫ u in Set.Ioo (0 : ℝ) 1, ‖_‖ := 𝒩                                            _
      _ ≤ ∫ u in Set.Ioo (0 : ℝ) 1,
            (M_ker * ‖v₁ - v₂‖) *
              (𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) * (𝒜         (1 - u))⁻¹) :=
          𝒻                                
            ((duhamel_weighted_integrable_u σ T lam hσ hT hlam bPert v₁ p).sub
              (duhamel_weighted_integrable_u σ T lam hσ hT hlam bPert v₂ p)).norm
            hker_int measurableSet_Ioo (fun u hu => hpt_u u hu)
      _ = (M_ker * ‖v₁ - v₂‖) *
            ∫ u in Set.Ioo (0 : ℝ) 1,
              𝒜         p.1.1 * 𝒞        (-(lam * p.1.1 * (1 - u))) * (𝒜         (1 - u))⁻¹ :=
          𝒢                                _ _
      _ ≤ (M_ker * ‖v₁ - v₂‖) * (2 * 𝒜         δ + 2 * 𝒜         T * 𝒞        (-(lam * δ))) :=
          mul_le_mul_of_nonneg_left
            (exp_weighted_sqrt_kernel_bound T δ lam p.1.1 hT hδ hlam p.1.2.1 p.1.2.2) (by positivity)
      _ = (M_ker * (2 * 𝒜         δ) + M_ker * (2 * 𝒜         T * 𝒞        (-(lam * δ)))) * ‖v₁ - v₂‖ := by ring
      _ ≤ (1 / 4 + 1 / 4) * ‖v₁ - v₂‖ :=
          mul_le_mul_of_nonneg_right (add_le_add hδ_bound hlam_bound) (norm_nonneg _)
      _ = (1 / 2 : ℝ) * ‖v₁ - v₂‖ := by ring
  obtain ⟨v_star, hv_fix, _, _⟩ := hS_contr.exists_fixedPoint 0 (edist_ne_top _ _)
  let mulExp (c : ℝ) (v : BoundedContinuousFunction X ℝ) : BoundedContinuousFunction X ℝ :=
    ⟨⟨fun p => 𝒞        (c * p.1.1) * v p,
      (𝓇.comp                   (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
        v.continuous⟩, by
      refine ⟨2 * (max (𝒞        (c * T)) 1 * ‖v‖), fun p q => ?_⟩
      have hbd : ∀ r : X, |𝒞        (c * r.1.1) * v r| ≤ max (𝒞        (c * T)) 1 * ‖v‖ := fun r => by
        rw [abs_mul, abs_of_pos (𝒰            _)]
        have hexp : 𝒞        (c * r.1.1) ≤ max (𝒞        (c * T)) 1 := by
          by_cases hc : 0 ≤ c
          · exact le_trans (𝓁.mpr               (mul_le_mul_of_nonneg_left r.1.2.2 hc)) (le_max_left _ _)
          · push Not at hc
            exact le_trans (𝒴.mpr                   (mul_nonpos_of_nonpos_of_nonneg hc.le r.1.2.1))
              (le_max_right _ _)
        exact mul_le_mul hexp (BoundedContinuousFunction.norm_coe_le_norm v r) (abs_nonneg _)
          (le_trans zero_le_one (le_max_right _ _))
      rw [𝒽           ]
      calc |𝒞        (c * p.1.1) * v p - 𝒞        (c * q.1.1) * v q|
          ≤ |𝒞        (c * p.1.1) * v p| + |𝒞        (c * q.1.1) * v q| := abs_sub _ _
        _ ≤ _ := by linarith [hbd p, hbd q]⟩
  let w_star : BoundedContinuousFunction X ℝ := mulExp lam v_star
  have heq_iff : ∀ w : BoundedContinuousFunction X ℝ,
      (∀ (t : Set.Icc (0 : ℝ) T) (x : ℝ),
        w (t, x) = w₀ (t, x) +
          ∫ s in Set.Ioo (0 : ℝ) t.1,
            belGradOp σ (t.1 - s)
              (fun y =>
                if hs : s ∈ Set.Icc (0 : ℝ) T then bPert y * w (⟨s, hs⟩, y) else 0) x) ↔
      S_op (mulExp (-lam) w) = mulExp (-lam) w := by
    intro w
    constructor
    · intro hw
      ext ⟨t, x⟩
      change K_fun (mulExp (-lam) w) (t, x) = 𝒞        (-lam * t.1) * w (t, x)
      rw [hw t x, duhamel_Ioo_eq_unit σ T hσ hT bPert w t x]
      dsimp [K_fun, mulExp]
      rw [mul_add, ← 𝒢                               ]
      have hneg : -lam * t.1 = -(lam * t.1) := by ring
      rw [hneg]
      congr 1
      refine 𝒲                                   measurableSet_Ioo fun u hu => ?_
      have htu : t.1 * u ∈ Set.Icc (0 : ℝ) T :=
        ⟨mul_nonneg t.2.1 hu.1.le, by nlinarith [t.2.1, t.2.2, hu.1, hu.2]⟩
      have hcl : (clampIcc hT.le (t.1 * u)).1 = t.1 * u := by
        rw [clampIcc_of_mem hT.le htu]
      rw [← mul_assoc, ← 𝒢                               , ← 𝒢                               ]
      congr 1; ext z
      rw [hcl]
      have hexp : 𝒞        (-(lam * t.1 * (1 - u))) * 𝒞        (-lam * (t.1 * u)) =
          𝒞        (-(lam * t.1)) := by
        rw [← 𝒷           ]; congr 1; ring
      calc 𝒜         t.1 * 𝒞        (-(lam * t.1 * (1 - u))) / (σ * 𝒜         (1 - u)) *
              (bPert _ * (𝒞        (-lam * (t.1 * u)) * w _) * z * stdGauss z)
          = (𝒜         t.1 / (σ * 𝒜         (1 - u))) *
              (𝒞        (-(lam * t.1 * (1 - u))) * 𝒞        (-lam * (t.1 * u))) *
              (bPert _ * w _ * z * stdGauss z) := by ring
        _ = (𝒜         t.1 / (σ * 𝒜         (1 - u))) * 𝒞        (-(lam * t.1)) *
              (bPert _ * w _ * z * stdGauss z) := by rw [hexp]
        _ = 𝒞        (-(lam * t.1)) * (𝒜         t.1 / (σ * 𝒜         (1 - u))) *
              (bPert _ * w _ * z * stdGauss z) := by ring
    · intro hfix t x
      have hpt := congr_arg (fun f : BoundedContinuousFunction X ℝ => f (t, x)) hfix
      change K_fun (mulExp (-lam) w) (t, x) = 𝒞        (-lam * t.1) * w (t, x) at hpt
      have hmul := congr_arg (fun r => 𝒞        (lam * t.1) * r) hpt
      have hlhs : 𝒞        (lam * t.1) * (𝒞        (-lam * t.1) * w (t, x)) = w (t, x) := by
        rw [← mul_assoc, ← 𝒷           ]
        have : lam * t.1 + -lam * t.1 = 0 := by ring
        rw [this, 𝓏            , one_mul]
      rw [hlhs] at hmul
      rw [← hmul, duhamel_Ioo_eq_unit σ T hσ hT bPert w t x]
      dsimp [K_fun, mulExp]
      rw [mul_add, ← mul_assoc, ← 𝒷           , add_neg_cancel, 𝓏            , one_mul,
        ← 𝒢                               ]
      congr 1
      refine 𝒲                                   measurableSet_Ioo fun u hu => ?_
      have htu : t.1 * u ∈ Set.Icc (0 : ℝ) T :=
        ⟨mul_nonneg t.2.1 hu.1.le, by nlinarith [t.2.1, t.2.2, hu.1, hu.2]⟩
      have hcl : (clampIcc hT.le (t.1 * u)).1 = t.1 * u := by
        rw [clampIcc_of_mem hT.le htu]
      rw [← mul_assoc, ← 𝒢                               , ← 𝒢                               ]
      congr 1; ext z
      rw [hcl]
      have hexp : 𝒞        (lam * t.1) * 𝒞        (-(lam * t.1 * (1 - u))) * 𝒞        (-lam * (t.1 * u)) = 1 := by
        rw [← 𝒷           , ← 𝒷           ]
        have : lam * t.1 + -(lam * t.1 * (1 - u)) + -lam * (t.1 * u) = 0 := by ring
        rw [this, 𝓏            ]
      calc 𝒞        (lam * t.1) * (𝒜         t.1 * 𝒞        (-(lam * t.1 * (1 - u))) / (σ * 𝒜         (1 - u))) *
              (bPert _ * (𝒞        (-lam * (t.1 * u)) * w _) * z * stdGauss z)
          = (𝒞        (lam * t.1) * 𝒞        (-(lam * t.1 * (1 - u))) * 𝒞        (-lam * (t.1 * u))) *
              (𝒜         t.1 / (σ * 𝒜         (1 - u))) * (bPert _ * w _ * z * stdGauss z) := by ring
        _ = (𝒜         t.1 / (σ * 𝒜         (1 - u))) * (bPert _ * w _ * z * stdGauss z) := by rw [hexp, one_mul]
  have hinv_l : ∀ v : BoundedContinuousFunction X ℝ, mulExp (-lam) (mulExp lam v) = v := by
    intro v; ext p
    change 𝒞        (-lam * p.1.1) * (𝒞        (lam * p.1.1) * v p) = v p
    rw [← mul_assoc, ← 𝒷           ]
    have : -lam * p.1.1 + lam * p.1.1 = 0 := by ring
    rw [this, 𝓏            , one_mul]
  have hinv_r : ∀ w : BoundedContinuousFunction X ℝ, mulExp lam (mulExp (-lam) w) = w := by
    intro w; ext p
    change 𝒞        (lam * p.1.1) * (𝒞        (-lam * p.1.1) * w p) = w p
    rw [← mul_assoc, ← 𝒷           ]
    have : lam * p.1.1 + -lam * p.1.1 = 0 := by ring
    rw [this, 𝓏            , one_mul]
  refine ⟨w_star, ?_, ?_⟩
  · dsimp only
    rw [heq_iff w_star]
    dsimp [w_star]
    rw [hinv_l v_star]
    exact hv_fix
  · intro w hw
    have hvw : 𝓸                  S_op (mulExp (-lam) w) := (heq_iff w).mp hw
    have heq_v : mulExp (-lam) w = v_star :=
      (hS_contr.fixedPoint_unique hvw).trans (hS_contr.fixedPoint_unique hv_fix).symm
    calc w = mulExp lam (mulExp (-lam) w) := (hinv_r w).symm
      _ = mulExp lam v_star := by rw [heq_v]

theorem OMA.solution : type_of% @OMA.S_mo_161693.main :=
  ⟨⟨fkSemigroup_smooth_and_pde, fkSemigroup_holder_init⟩,
   ⟨bel_bounded_bounds, bel_schauder_bounds, schauder_time_integrable_iff⟩,
   ⟨sigma_zero_counterexample, sigma_zero_smooth_flow⟩,
   ⟨parabolic_max_principle, chapman_kolmogorov, phragmen_lindelof_uniqueness⟩,
   duhamel_global_existence⟩
