import OMAStatements.S_mo_199031
open Complex renaming continuous_re → 𝒜,norm_real → 𝒩,mul_re → 𝒰,continuous_conj → 𝒱,abs_re_le_norm → 𝒴,ofReal_one → 𝒸,ofReal_re → 𝒹,ofReal_pow → 𝒿,ofReal_im → 𝓁,ofRealCLM_apply → 𝓂,conj_ofReal → 𝓃,ofRealCLM → 𝓅,exp → 𝓇,norm_exp_ofReal_mul_I → 𝓉,I_sq → 𝓍,normSq_nonneg → 𝓒,normSq_apply → 𝓓,ofReal_inv → 𝓗,mul_conj → 𝓙,sub_re → 𝓠,normSq → 𝓢,add_re → 𝓣,zero_re → 𝓯,ofReal_neg → 𝓰,ofReal_mul → 𝓱,normSq_zero → 𝓲,normSq_eq_zero → 𝓳,normSq_eq_norm_sq → 𝓴,mul_im → 𝓵,exp_ofReal_mul_I_re → 𝓶,exp_ofReal_mul_I_im → 𝓷,exp_conj → 𝓸,exp_add → 𝓹,continuous_ofReal → 𝓺,continuous_normSq → 𝓻,conj_I → 𝓼,I_re → 𝓽,I_im → 𝓾
open Finset renaming range → 𝒞,sum_range_succ → 𝒢,sum_add_distrib → 𝒻,mem_range → 𝒽,sum_le_sum → 𝓆,sum_range_succ' → 𝓑,range_zero → 𝓘,sum_empty → 𝓚,sum_range_reflect → 𝓿,sum_le_sum_of_subset_of_nonneg → 𝔀,sum_eq_zero → 𝔁,sum_const_zero → 𝔂,sum_congr → 𝔃,range_mono → 𝔄,prod_range_succ → 𝔅,prod_congr → 𝔇,mul_sum → 𝔈
open Function renaming update → 𝒥,update_self → 𝒪,comp_apply → 𝒬,update_of_ne → 𝒯,comp_def → 𝓀,update_idem → 𝓮
open List renaming reverse_append → 𝒷,range_succ → 𝒾,foldl_cons → 𝓊,reverse_singleton → 𝓖,cons_append → 𝓥,nil_append → 𝓨,range → 𝓭,reverse_cons → 𝔛,range_succ_eq_map → 𝔜,map_reverse → 𝔞,foldl_map → 𝔟,foldl_append → 𝔡
open Nat renaming add_sub_cancel → 𝓜,zero_sub → 𝓪,sub_self → 𝓫,mul_zero → 𝓬
open Real renaming sqrt → 𝒦,norm_eq_abs → 𝒲,cos → 𝒳,sin → 𝒵,rpow_natCast → 𝓈,log → 𝓋,exp → 𝓌,sqrt_pos → 𝓎,sqrt_one → 𝓏,rpow_neg → 𝓐,sq_sqrt → 𝓔,sqrt_le_sqrt → 𝓛,exp_nonneg → 𝓦,cos_le_one → 𝓧,sin_zero → 𝓩,tendsto_sqrt_atTop → 𝔊,tendsto_log_atTop → 𝔍,sqrt_nonneg → 𝔎,sin_eq_zero_iff → 𝔏,neg_one_le_cos → 𝔐,log_inv → 𝔑,hasDerivAt_sqrt → 𝔒,exp_zero → 𝔓,exp_add → 𝔔,cos_zero → 𝔖,cos_neg → 𝔗,continuous_sqrt → 𝔘,continuous_cos → 𝔙,abs_sin_le_one → 𝔚

/- References:
Zurab Silagadze, Trigonometric multiple integral identity, 2015, https://mathoverflow.net/questions/199031
A. L. Kholodenko and Z. K. Silagadze, When physics helps mathematics: calculation of the sophisticated multiple integral, 2012, https://arxiv.org/abs/1201.1975
-/

-- Problem: Trigonometric multiple integral identity
-- Upstream: formal-conjectures statements/mo-199031.lean:0 (declaration OMA.S_mo_199031.main)

/- Fresnel primitive and its negative-tail estimate -/
noncomputable section
open Filter MeasureTheory Set Complex
open scoped Topology

namespace MO199031

def wave (x : ℝ) : ℂ := 𝓇           ((x : ℂ) ^ 2 * I)

lemma wave_norm (x : ℝ) : ‖wave x‖ = 1 := by
  rw [wave, ← 𝒿                 ]
  exact 𝓉                             (x ^ 2)

lemma wave_neg (x : ℝ) : wave (-x) = wave x := by
  simp [wave]

lemma wave_deriv (x : ℝ) :
    HasDerivAt wave (2 * (x : ℂ) * I * wave x) x := by
  unfold wave
  convert (((𝓅.hasDerivAt                 (x := x)).pow 2).mul_const I).cexp using 1
  · funext t
    change 𝓇           ((t : ℂ)^2 * I) = 𝓇           ((t : ℂ)^2 * I)
    rfl
  · simp only [Pi.pow_apply, 𝓂                      , 𝒸                 ]
    norm_num
    ring

lemma wave_cont : Continuous wave := Differentiable.continuous (fun x => (wave_deriv x).differentiableAt)

def approx (x : ℝ) : ℂ :=
  wave x / (2 * I * (x : ℂ)) - wave x / (4 * (x : ℂ)^3)

lemma approx_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt approx (wave x + wave x * (3 / (4 * (x : ℂ)^4))) x := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have H := 𝓅.hasDerivAt                 (x := x)
  have h1 := (wave_deriv x).div (H.const_mul (2 * I)) (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hx')
  have h2 := (wave_deriv x).div ((H.pow 3).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hx'))
  convert h1.sub h2 using 1 <;> try rfl
  simp only [Pi.pow_apply, 𝓂                      , 𝒸                 ]
  norm_num
  simp only [mul_pow, 𝓍           ]
  field_simp [hx']
  ring_nf
  rw [𝓍           ]
  ring


lemma integrable_power_tail {p : ℕ} (hp : 1 < p) {t : ℝ} (ht : t < 0) :
    IntegrableOn (fun x : ℝ => 1 / (-x) ^ p) (Iic t) := by
  have hr : -(p : ℝ) < -1 := by exact_mod_cast (show -(p : ℤ) < -1 by omega)
  have h := integrableOn_Ioi_rpow_of_lt hr (neg_pos.mpr ht)
  have hn := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding).2 h
  rw [show Neg.neg ⁻¹' Ioi (-t) = Iio t by ext x; simp [Set.mem_preimage]] at hn
  apply (integrableOn_Iic_iff_integrableOn_Iio (f := fun x : ℝ => 1 / (-x) ^ p)).mpr
  refine hn.congr_fun ?_ measurableSet_Iio
  intro x hx
  have hx' : x < t := hx
  simp [𝒬                  , 𝓐             (by linarith : 0 ≤ -x), 𝓈                , one_div]

lemma integral_power_tail {p : ℕ} (hp : 1 < p) {t : ℝ} (ht : t < 0) :
    ∫ x in Iic t, 1 / (-x) ^ p = 1 / (((p - 1 : ℕ) : ℝ) * (-t) ^ (p - 1)) := by
  have hr : -(p : ℝ) < -1 := by exact_mod_cast (show -(p : ℤ) < -1 by omega)
  rw [← neg_neg t, ← integral_comp_neg_Ioi]
  simp only [neg_neg]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ => x ^ (-(p : ℝ)))]
  · rw [integral_Ioi_rpow_of_lt hr (neg_pos.mpr ht)]
    have hp' : -(p : ℝ) + 1 = -(((p - 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]
      push_cast
      ring
    rw [hp', 𝓐             (by linarith : 0 ≤ -t), 𝓈                ]
    ring
  · intro x hx
    have hx' : -t < x := hx
    simp [𝓐             (by linarith : 0 ≤ x), 𝓈                , one_div]

lemma integral_tail_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t C : ℝ} {p : ℕ} (hp : 1 < p) (ht : t < 0)
    (hf : AEStronglyMeasurable f (volume.restrict (Iic t)))
    (hb : ∀ x ≤ t, ‖f x‖ ≤ C / (-x) ^ p) :
    IntegrableOn f (Iic t) ∧
      ‖∫ x in Iic t, f x‖ ≤ C / (((p - 1 : ℕ) : ℝ) * (-t) ^ (p - 1)) := by
  have hg : IntegrableOn (fun x : ℝ => C / (-x)^p) (Iic t) := by
    change Integrable _ (volume.restrict (Iic t))
    simpa only [mul_one_div] using (integrable_power_tail hp ht).const_mul C
  have hb' : ∀ᵐ x ∂volume.restrict (Iic t), ‖f x‖ ≤ C / (-x)^p :=
    (ae_restrict_mem measurableSet_Iic).mono (fun x hx => hb x hx)
  refine ⟨hg.mono' hf hb', ?_⟩
  calc
    ‖∫ x in Iic t, f x‖ ≤ ∫ x in Iic t, ‖f x‖ := norm_integral_le_integral_norm f
    _ ≤ ∫ x in Iic t, C / (-x)^p := integral_mono_ae (hg.mono' hf hb').norm hg hb'
    _ = C / (((p - 1 : ℕ) : ℝ) * (-t) ^ (p - 1)) := by
      simp only [← mul_one_div C, integral_const_mul, integral_power_tail hp ht]

def errorWave (x : ℝ) : ℂ := -wave x * (3 / (4 * (x : ℂ)^4))

lemma errorWave_cont : ContinuousOn errorWave (Iio 0) := by
  apply wave_cont.neg.continuousOn.mul
  apply continuousOn_const.div ((continuous_const.mul (continuous_ofReal.pow 4)).continuousOn)
  intro x hx
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast (ne_of_lt hx)))

lemma errorWave_bound (x : ℝ) : ‖errorWave x‖ = (3 / 4 : ℝ) / (-x)^4 := by
  have h : |x| ^ 4 = (-x)^4 := by
    rw [← abs_pow, abs_of_nonneg (by positivity), neg_pow]
    norm_num
  simp [errorWave, norm_mul, norm_div, norm_pow, wave_norm, 𝒩                , h]
  ring

lemma errorWave_tail {x : ℝ} (hx : x < 0) :
    IntegrableOn errorWave (Iic x) ∧
      ‖∫ y in Iic x, errorWave y‖ ≤ 1 / (4 * (-x)^3) := by
  convert integral_tail_bound (p := 4) (C := 3 / 4) (by decide) hx
    ((errorWave_cont.mono (fun _ hy => lt_of_le_of_lt hy hx)).aestronglyMeasurable measurableSet_Iic)
    (fun y _ => (errorWave_bound y).le) using 2
  norm_num
  ring

lemma approx_lim : Tendsto approx atBot (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) atBot (𝓝 0) := by
    simpa [𝓀                , 𝓗                 ] using
      𝓺.continuousAt.tendsto.comp                         (tendsto_inv_atBot_zero (𝕜 := ℝ))
  have h1 := hi.const_mul (2 * I)⁻¹
  have h2 := (hi.pow 3).const_mul (4 : ℂ)⁻¹
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (h1.sub h2).norm
  simp only [mul_zero, zero_pow (by decide : 3 ≠ 0), sub_self, norm_zero] at h
  convert h using 1
  funext x
  simp only [approx, div_eq_mul_inv, mul_inv, inv_pow]
  rw [← mul_sub, norm_mul, wave_norm, one_mul]


def primitiveWave (x : ℝ) : ℂ :=
  (∫ y in (-1 : ℝ)..x, wave y) + approx (-1) + ∫ y in Iic (-1 : ℝ), errorWave y

lemma primitiveWave_eq {x : ℝ} (hx : x ≤ -1) :
    primitiveWave x = approx x + ∫ y in Iic x, errorWave y := by
  have hsub : uIcc (-1 : ℝ) x ⊆ Iio 0 := by
    rw [uIcc_comm, uIcc_of_le hx]
    intro z hz
    have hz' : z ≤ -1 := hz.2
    exact show z < 0 from by linarith
  have hcont := errorWave_cont.mono hsub
  have hint : IntervalIntegrable errorWave volume (-1) x := hcont.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz => by
      have hh : z < 0 := hsub hz
      simpa only [errorWave, neg_mul, sub_neg_eq_add] using approx_deriv (ne_of_lt hh))
    ((wave_cont.intervalIntegrable _ _).sub hint)
  rw [intervalIntegral.integral_sub (wave_cont.intervalIntegrable _ _) hint] at hFTC
  have hset : (∫ y in -1..x, errorWave y) =
      (∫ y in Iic x, errorWave y) - (∫ y in Iic (-1 : ℝ), errorWave y) := by
    have ht := intervalIntegral_tendsto_integral_Iic x
      (errorWave_tail (by linarith : x < 0)).1 tendsto_id
    have ht' := intervalIntegral_tendsto_integral_Iic (-1)
      (errorWave_tail (by norm_num : (-1 : ℝ) < 0)).1 tendsto_id
    have hu := (ht.sub ht').congr' (show ∀ᶠ a in atBot,
        (∫ y in a..x, errorWave y) - (∫ y in a..(-1), errorWave y) =
          ∫ y in (-1 : ℝ)..x, errorWave y from by
      filter_upwards [eventually_le_atBot x] with a ha
      have ha' : a ≤ -1 := ha.trans hx
      apply intervalIntegral.integral_interval_sub_left
      · exact ((errorWave_cont.mono (t := uIcc a x) (by
          rw [uIcc_of_le ha]; exact fun z hz => lt_of_le_of_lt hz.2 (by linarith))).intervalIntegrable)
      · exact ((errorWave_cont.mono (t := uIcc a (-1 : ℝ)) (by
          rw [uIcc_of_le ha']; exact fun z hz => lt_of_le_of_lt hz.2 (by norm_num))).intervalIntegrable))
    exact tendsto_nhds_unique tendsto_const_nhds hu
  unfold primitiveWave
  linear_combination hFTC + hset

lemma primitiveWave_deriv (x : ℝ) : HasDerivAt primitiveWave (wave x) x := by
  exact ((intervalIntegral.integral_hasDerivAt_right (wave_cont.intervalIntegrable (-1) x)
    wave_cont.stronglyMeasurable.stronglyMeasurableAtFilter wave_cont.continuousAt).add_const _).add_const _

lemma primitiveWave_cont : Continuous primitiveWave :=
  Differentiable.continuous (fun x => (primitiveWave_deriv x).differentiableAt)

lemma primitiveWave_lim : Tendsto primitiveWave atBot (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 1 / (4 * (-x)^3)) atBot (𝓝 0) := by
    have hneg : Tendsto (fun x : ℝ => (-x)⁻¹) atBot (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop
    simpa only [one_div, mul_inv, inv_pow, mul_zero, zero_pow (by decide : 3 ≠ 0)] using
      (hneg.pow 3).const_mul (4 : ℝ)⁻¹
  have he : Tendsto (fun x : ℝ => ∫ y in Iic x, errorWave y) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun x => norm_nonneg _)) ?_ h
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
    exact (errorWave_tail (lt_of_le_of_lt hx (by norm_num))).2
  have ha := approx_lim.add he
  simp only [add_zero] at ha
  exact ha.congr' (by filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
                      exact (primitiveWave_eq hx).symm)

lemma tendsto_interval_primitiveWave (t : ℝ) :
    Tendsto (fun a : ℝ => ∫ x in a..t, wave x) atBot (𝓝 (primitiveWave t)) := by
  have h := (tendsto_const_nhds (x := primitiveWave t)).sub primitiveWave_lim
  simp only [sub_zero] at h
  apply h.congr' (Eventually.of_forall fun a => ?_)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => primitiveWave_deriv x) (wave_cont.intervalIntegrable a t)).symm


def carrier (x : ℝ) : ℂ := wave x / (2 * I * (x : ℂ))

lemma carrier_norm {x : ℝ} (hx : x < 0) : ‖carrier x‖ = 1 / (2 * (-x)) := by
  simp [carrier, norm_div, norm_mul, wave_norm, 𝒩                , abs_of_neg hx]

lemma primitiveWave_carrier {x : ℝ} (hx : x ≤ -1) :
    ‖primitiveWave x - carrier x‖ ≤ 1 / (2 * (-x)^3) := by
  have hx' : x < 0 := by linarith
  have h : |x| = -x := abs_of_neg hx'
  rw [primitiveWave_eq hx, add_comm, add_sub_assoc]
  apply (norm_add_le _ _).trans
  have he := (errorWave_tail hx').2
  have ha : ‖approx x - carrier x‖ = 1 / (4 * (-x)^3) := by
    unfold approx carrier
    rw [sub_sub_cancel_left]
    simp [norm_div, norm_pow, wave_norm, 𝒩                , h]
  rw [ha]
  refine (add_le_add he le_rfl).trans_eq ?_
  ring

lemma primitiveWave_norm {x : ℝ} (hx : x ≤ -1) :
    ‖primitiveWave x‖ ≤ 1 / (-x) := by
  have h : 0 < -x := by linarith
  calc
    ‖primitiveWave x‖ = ‖(primitiveWave x - carrier x) + carrier x‖ := by rw [sub_add_cancel]
    _ ≤ ‖primitiveWave x - carrier x‖ + ‖carrier x‖ := norm_add_le _ _
    _ ≤ 1 / (2 * (-x)^3) + 1 / (2 * (-x)) :=
      add_le_add (primitiveWave_carrier hx) (carrier_norm (by linarith)).le
    _ ≤ 1 / (-x) := by
      have hpow : -x ≤ (-x)^3 := by
        nlinarith [mul_nonneg (sq_nonneg (-x)) (show 0 ≤ -x - 1 by linarith),
          mul_nonneg (show 0 ≤ -x by linarith) (show 0 ≤ -x - 1 by linarith)]
      have hdiv : 1 / (2 * (-x)^3) ≤ 1 / (2 * (-x)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact (add_le_add hdiv le_rfl).trans_eq (by ring)

end MO199031

/- The alternating integrand has a divergent inner limit -/
namespace MO199031
open OMA.S_mo_199031

def phase (a : ℝ) : ℂ := 𝓇           ((a : ℂ) * I)

lemma phase_norm (a : ℝ) : ‖phase a‖ = 1 := 𝓉                             a

lemma wave_phase (u : ℝ) : wave u = phase (u^2) := by rw [wave, phase, 𝒿                 ]

lemma phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  simp [phase, add_mul, 𝓹              ]

lemma phase_neg (a : ℝ) : phase (-a) = star (phase a) := by
  simp [phase, ← 𝓸               ]

lemma phase_re (a : ℝ) : (phase a).re = 𝒳        a := by
  simp [phase, 𝓶                          ]

lemma phase_im (a : ℝ) : (phase a).im = 𝒵        a := by
  simp [phase, 𝓷                          ]

lemma phase_integral (θ t : ℝ) :
    J (fun u => 𝒳        (θ + t^2 - u^2)) t =
      (phase θ * wave t * star (primitiveWave t)).re := by
  have hcont : Continuous (fun u => phase θ * wave t * star (wave u)) :=
    continuous_const.mul (𝒱.comp                       wave_cont)
  have heq (u : ℝ) :
      𝒳        (θ + t^2 - u^2) = (phase θ * wave t * star (wave u)).re := by
    rw [sub_eq_add_neg, ← phase_re, phase_add, phase_add, phase_neg, wave_phase, wave_phase]
  have hf (a : ℝ) : (∫ u in a..t, 𝒳        (θ + t^2 - u^2)) =
      (phase θ * wave t * star (∫ u in a..t, wave u)).re := by
    simp_rw [heq]
    change (∫ u in a..t, reCLM (phase θ * wave t * star (wave u))) = _
    rw [reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    have hstar := conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (wave_cont.intervalIntegrable (μ := volume) a t)
    change (∫ x in a..t, star (wave x)) = star (∫ x in a..t, wave x) at hstar
    rw [hstar]
    rfl
  simp_rw [J, hf]
  apply Tendsto.limUnder_eq
  exact 𝒜.continuousAt.tendsto.comp                    
    ((tendsto_interval_primitiveWave t).star.const_mul (phase θ * wave t))

lemma carrier_phase {x : ℝ} (hx : x ≠ 0) :
    wave x * star (carrier x) = I / (2 * (x : ℂ)) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hw : wave x * starRingEnd ℂ (wave x) = 1 := by
    rw [𝓙               , 𝓴                        , wave_norm]
    norm_num
  change wave x * starRingEnd ℂ (wave x / (2 * I * (x : ℂ))) = _
  rw [map_div₀, ← mul_div_assoc, hw]
  simp only [map_mul, map_ofNat, 𝓼             , 𝓃                  ]
  field_simp [hx', Complex.I_ne_zero]
  ring_nf
  rw [𝓍           ]

def oscillatoryError (θ x : ℝ) : ℝ :=
  (phase θ * wave x * star (primitiveWave x - carrier x)).re

lemma oscillatoryError_bound {x : ℝ} (θ : ℝ) (hx : x ≤ -1) :
    ‖oscillatoryError θ x‖ ≤ (1 / 2 : ℝ) / (-x)^3 := by
  unfold oscillatoryError
  refine (𝒴                      _).trans ?_
  rw [norm_mul, norm_mul, phase_norm, wave_norm, norm_star, one_mul, div_div]
  simpa only [one_mul] using primitiveWave_carrier hx

lemma carrier_cont : ContinuousOn carrier (Iio 0) := by
  apply wave_cont.continuousOn.div (continuous_const.mul continuous_ofReal).continuousOn
  intro x hx
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (by exact_mod_cast (ne_of_lt hx))

lemma oscillatoryError_cont (θ : ℝ) : ContinuousOn (oscillatoryError θ) (Iio 0) := by
  apply 𝒜.comp_continuousOn                    
  apply ((continuous_const.mul wave_cont).continuousOn).mul
  exact 𝒱.comp_continuousOn                      
    (primitiveWave_cont.continuousOn.sub carrier_cont)

lemma phase_split (θ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    (phase θ * wave x * star (primitiveWave x)).re =
      (-𝒵        θ / 2) * x⁻¹ + oscillatoryError θ x := by
  have h := congrArg (fun z : ℂ => (phase θ * z).re) (carrier_phase hx)
  have h' : (phase θ * (I / (2 * (x : ℂ)))).re = (-𝒵        θ / 2) * x⁻¹ := by
    have hcast : ((2 * x : ℝ) : ℂ) = 2 * (x : ℂ) := by push_cast; rfl
    rw [← hcast, div_eq_mul_inv, ← 𝓗                 , ← mul_assoc]
    rw [𝒰             , 𝒹                , 𝓁                , mul_zero, sub_zero,
      𝒰             , 𝓽           , 𝓾           ]
    simp only [mul_zero, zero_mul, zero_sub, add_zero, mul_one, phase_im]
    field_simp [hx]
    <;> ring
  change (phase θ * (wave x * star (carrier x))).re = _ at h
  rw [h'] at h
  unfold oscillatoryError
  change _ = _ + (phase θ * wave x * starRingEnd ℂ (primitiveWave x - carrier x)).re
  rw [← mul_assoc] at h
  change (phase θ * wave x * starRingEnd ℂ (carrier x)).re = _ at h
  rw [map_sub, mul_sub, 𝓠             , ← h]
  change (phase θ * wave x * starRingEnd ℂ (primitiveWave x)).re = _
  ring

lemma phase_no_limit (θ t : ℝ) (hθ : 𝒵        θ ≠ 0) :
    ¬ ∃ v : ℝ, Tendsto
      (fun a : ℝ => ∫ x in a..t, (phase θ * wave x * star (primitiveWave x)).re)
        atBot (𝓝 v) := by
  let F : ℝ → ℝ := fun x => (phase θ * wave x * star (primitiveWave x)).re
  have hF : Continuous F := 𝒜.comp                    
    ((continuous_const.mul wave_cont).mul (𝒱.comp                       primitiveWave_cont))
  have hI := (integral_tail_bound (p := 3) (C := 1 / 2) (f := oscillatoryError θ)
    (by decide) (by norm_num : (-1 : ℝ) < 0)
    (((oscillatoryError_cont θ).mono (show Iic (-1 : ℝ) ⊆ Iio 0 from
      fun x hx => show x < 0 from lt_of_le_of_lt (show x ≤ -1 from hx) (by norm_num))).aestronglyMeasurable measurableSet_Iic)
    (fun x hx => oscillatoryError_bound θ hx)).1
  let L := ∫ x in Iic (-1 : ℝ), oscillatoryError θ x
  have hE : Tendsto (fun a : ℝ => ∫ x in a..(-1 : ℝ), oscillatoryError θ x) atBot (𝓝 L) :=
    intervalIntegral_tendsto_integral_Iic _ hI tendsto_id
  have hA : ∀ᶠ a : ℝ in atBot,
      (∫ x in a..t, F x) =
        (𝒵        θ / 2) * 𝓋        (-a) +
          ((∫ x in a..(-1 : ℝ), oscillatoryError θ x) + ∫ x in (-1 : ℝ)..t, F x) := by
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with a ha
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable a (-1)) (hF.intervalIntegrable (-1) t)]
    have hs : uIcc a (-1) ⊆ Iio (0 : ℝ) := by
      rw [uIcc_of_le ha]
      exact fun x hx => lt_of_le_of_lt hx.2 (by norm_num)
    have hc₁ : ContinuousOn (fun x : ℝ => (-𝒵        θ / 2) * x⁻¹) (uIcc a (-1)) :=
      continuousOn_const.mul (continuous_id.continuousOn.inv₀
        (fun x hx => ne_of_lt (hs hx)))
    have hc₂ := (oscillatoryError_cont θ).mono hs
    have he : (∫ x in a..(-1 : ℝ), F x) =
        ∫ x in a..(-1 : ℝ), (-𝒵        θ / 2) * x⁻¹ + oscillatoryError θ x :=
      intervalIntegral.integral_congr fun x hx => phase_split θ (ne_of_lt (hs hx))
    rw [he, intervalIntegral.integral_add hc₁.intervalIntegrable hc₂.intervalIntegrable,
      intervalIntegral.integral_const_mul]
    have he' : (∫ x in a..(-1 : ℝ), x⁻¹) = -𝓋        (-a) := by
      simp_rw [← one_div]
      rw [integral_one_div (fun h => (lt_irrefl (0 : ℝ)) (hs h))]
      have ha' : 0 < -a := by linarith
      rw [show -1 / a = (-a)⁻¹ by ring, 𝔑           ]
    rw [he']
    ring
  rintro ⟨v, hv⟩
  have hcomp : Tendsto (fun a : ℝ => (𝒵        θ / 2) * 𝓋        (-a)) atBot
      (𝓝 (v - (L + ∫ x in (-1 : ℝ)..t, F x))) := by
    apply (hv.sub (hE.add_const (∫ x in (-1 : ℝ)..t, F x))).congr'
    filter_upwards [hA] with a ha
    change (∫ x in a..t, F x) - _ = _
    rw [ha]
    ring
  have ht : Tendsto (fun a : ℝ => (𝒵        θ / 2) * 𝓋        (-a)) atBot atTop ∨
      Tendsto (fun a : ℝ => (𝒵        θ / 2) * 𝓋        (-a)) atBot atBot := by
    have hl := 𝔍.comp                      (tendsto_neg_atBot_atTop (G := ℝ))
    rcases lt_or_gt_of_ne hθ with h | h
    · exact Or.inr (hl.const_mul_atTop_of_neg (by linarith))
    · exact Or.inl (hl.const_mul_atTop (by linarith))
  let B := v - (L + ∫ x in (-1 : ℝ)..t, F x)
  rcases ht with ht | ht
  · have h := (tendsto_atTop.1 ht (B+1)).and ((tendsto_order.1 hcomp).2 (B+1) (lt_add_one B))
    obtain ⟨a, ha, hb⟩ := h.exists
    exact (not_lt_of_ge ha) hb
  · have h := (tendsto_atBot.1 ht (B-1)).and ((tendsto_order.1 hcomp).1 (B-1) (sub_one_lt B))
    obtain ⟨a, ha, hb⟩ := h.exists
    exact (not_lt_of_ge ha) hb

def fallback : ℝ := Classical.choice (inferInstance : Nonempty ℝ)

lemma limUnder_fallback {f : ℝ → ℝ} (h : ¬ ∃ v, Tendsto f atBot (𝓝 v)) :
    limUnder atBot f = fallback := by
  unfold limUnder Filter.lim Classical.epsilon Classical.strongIndefiniteDescription fallback
  have hn : ¬ ∃ v, map f atBot ≤ 𝓝 v := h
  rw [dif_neg hn]

lemma J_const_val (t : ℝ) : J (fun _ => fallback) t = fallback := by
  by_cases h : fallback = 0
  · rw [h]
    exact Tendsto.limUnder_eq (by simpa using (tendsto_const_nhds (x := (0 : ℝ)) (f := atBot)))
  unfold J
  apply limUnder_fallback
  rintro ⟨v, hv⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hv
  have hh := hv.const_mul fallback⁻¹
  have ht : Tendsto (fun a : ℝ => t - a) atBot (𝓝 (fallback⁻¹ * v)) := by
    refine hh.congr' (Eventually.of_forall fun a => ?_)
    rw [mul_left_comm, inv_mul_cancel₀ h, mul_one]
  have hu := (tendsto_neg_atBot_atTop (G := ℝ)).atTop_add (tendsto_const_nhds (x := t))
  have hu' : Tendsto (fun a : ℝ => t - a) atBot atTop := by simpa [sub_eq_add_neg, add_comm] using hu
  obtain ⟨a, ha, hb⟩ := ((tendsto_atTop.1 hu' _).and
    ((tendsto_order.1 ht).2 _ (lt_add_one _))).exists
  exact (not_lt_of_ge ha) hb

lemma sin_square_exception (c : ℝ) : {x : ℝ | 𝒵        (c - x^2) = 0}.Countable := by
  have h (d : ℝ) : {x : ℝ | x^2 = d}.Finite := by
    refine ((Set.finite_singleton (-𝒦         d)).insert (𝒦         d)).subset ?_
    intro x hx
    change x^2 = d at hx
    have hs := 𝓔            (show 0 ≤ d by rw [← hx]; positivity)
    have ho : (x - 𝒦         d) * (x + 𝒦         d) = 0 := by nlinarith
    rcases mul_eq_zero.mp ho with ho | ho
    · exact Or.inl (sub_eq_zero.mp ho)
    · exact Or.inr (eq_neg_of_add_eq_zero_left ho)
  refine (Set.countable_iUnion fun k : ℤ => (h (c - k * Real.pi)).countable).mono ?_
  intro x hx
  obtain ⟨k, hk⟩ := 𝔏.mp                    hx
  exact mem_iUnion.mpr ⟨k, by change x^2 = c - k * Real.pi; linarith⟩


lemma J_ae {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) (t : ℝ) : J f t = J g t := by
  unfold J
  congr 1
  funext a
  exact intervalIntegral.integral_congr_ae (h.mono (fun _ he _ => he))

lemma elim_fallback (i : ℕ) : elim (fun _ => fallback) i = fun _ => fallback := by
  funext s
  exact J_const_val (s (i-1))

lemma fold_fallback (l : List ℕ) :
    l.foldl (fun F i => elim F (i+1)) (fun _ => fallback) = fun _ => fallback := by
  induction l with
  | nil => rfl
  | cons i l ih => simpa only [𝓊              , elim_fallback] using ih

lemma gAlt_fallback (k : ℕ) : total (k + 2) (gAlt (k + 2)) = fallback := by
  let m := 2*k
  let p : (ℕ → ℝ) → ℝ := fun s => ∑ j ∈ 𝒞            (m+1), (-1)^j * s j^2
  have hp (s : ℕ → ℝ) (i : ℕ) (hi : m < i) (x : ℝ) : p (𝒥               s i x) = p s := by
    apply 𝔃                rfl
    intro j hj
    have hmj := 𝒽.mp                hj
    rw [𝒯                     (by omega : j ≠ i)]
  have hsign : (-1 : ℝ)^m = 1 := by
    dsimp [m]
    rw [pow_mul]
    norm_num
  have hrange : 2*(k+2) = m+1+1+1+1 := by dsimp [m]; omega
  have h0 (s : ℕ → ℝ) :
      gAlt (k+2) s = 𝒳        (p s - s (m+1)^2 + s (m+2)^2 - s (m+3)^2) := by
    rw [gAlt, hrange, 𝒢                    , 𝒢                    , 𝒢                    ]
    simp only [p, pow_succ, hsign, one_mul, mul_neg, neg_mul, neg_neg]
    congr 1
  have h1 (s : ℕ → ℝ) :
      elim (gAlt (k+2)) (m+3) s =
        (phase (p s - s (m+1)^2) * wave (s (m+2)) * star (primitiveWave (s (m+2)))).re := by
    unfold elim
    rw [show m+3-1 = m+2 by omega]
    conv_lhs =>
      arg 1
      intro u
      rw [h0, hp _ _ (by omega), 𝒪                   ,
        𝒯                     (by omega : m+1 ≠ m+3),
        𝒯                     (by omega : m+2 ≠ m+3)]
    exact phase_integral _ _
  have h2 (s : ℕ → ℝ) (hs : 𝒵        (p s - s (m+1)^2) ≠ 0) :
      elim (elim (gAlt (k+2)) (m+3)) (m+2) s = fallback := by
    change J (fun x => elim (gAlt (k+2)) (m+3) (𝒥               s (m+2) x)) (s (m+2-1)) = _
    rw [show m+2-1 = m+1 by omega]
    conv_lhs =>
      arg 1
      intro x
      rw [h1, hp _ _ (by omega), 𝒪                   ,
        𝒯                     (by omega : m+1 ≠ m+2)]
    exact limUnder_fallback (phase_no_limit _ _ hs)
  have h3 : elim (elim (elim (gAlt (k+2)) (m+3)) (m+2)) (m+1) = fun _ => fallback := by
    funext s
    change J (fun x => elim (elim (gAlt (k+2)) (m+3)) (m+2)
      (𝒥               s (m+1) x)) (s (m+1-1)) = _
    rw [J_ae (g := fun _ => fallback) (t := s (m+1-1))]
    · exact J_const_val _
    · filter_upwards [(sin_square_exception (p s)).ae_notMem volume] with x hx
      apply h2
      rw [hp _ _ (by omega), 𝒪                   ]
      exact hx
  unfold total
  rw [show 2*(k+2)-1 = m+1+1+1 by omega,
      𝒾              , 𝒾              , 𝒾              ,
      𝒷                  , 𝒷                  , 𝒷                  ]
  simp only [𝓖                     , 𝓥               , 𝓨              , 𝓊              ]
  rw [show m+1+1+1 = m+3 by omega, show m+1+1 = m+2 by omega, h3, fold_fallback]
  simp_rw [J_const_val]
  exact tendsto_const_nhds.limUnder_eq

end MO199031

/- Conserved pairings for the product integrand -/
namespace MO199031

abbrev V := ℂ × ℝ

def unitV : V := (0, 1)

def rhs (x : ℝ) (u : V) : V :=
  (wave x * (u.2 : ℂ), -(wave x * star u.1).re)

def dot (u v : V) : ℝ := (u.1 * star v.1).re + u.2 * v.2

def reflect (u : V) : V := (-u.1, u.2)

lemma rhs_neg (x : ℝ) (u : V) : rhs (-x) u = rhs x u := by
  simp only [rhs, wave_neg]

lemma dot_comm (u v : V) : dot u v = dot v u := by
  rcases u with ⟨u,s⟩
  rcases v with ⟨v,t⟩
  simp [dot, 𝒰             ]
  ring

lemma skew_rhs (t : ℝ) (u v : V) : dot (rhs t u) v + dot u (rhs t v) = 0 := by
  rcases u with ⟨u,s⟩
  rcases v with ⟨v,r⟩
  simp [dot, rhs, 𝒰             , 𝓵             ]
  ring

lemma reflect_rhs (t : ℝ) (u : V) : reflect (-rhs (-t) u) = rhs t (reflect u) := by
  simp [reflect, rhs, wave_neg]

lemma rhs_norm (t : ℝ) (u : V) : ‖rhs t u‖ ≤ ‖u‖ := by
  change max ‖wave t * (u.2 : ℂ)‖ ‖-(wave t * star u.1).re‖ ≤ max ‖u.1‖ ‖u.2‖
  apply max_le
  · rw [norm_mul, wave_norm, one_mul, 𝒩                ]
    exact le_max_right .. 
  · rw [norm_neg, 𝒲               ]
    refine (𝒴                      _).trans ?_
    simp only [norm_mul, wave_norm, one_mul, norm_star]
    exact le_max_left ..

lemma dot_bound (u v : V) : ‖dot u v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  have h1 (x : V) : ‖x.1‖ ≤ ‖x‖ := le_max_left .. 
  have h2 (x : V) : ‖x.2‖ ≤ ‖x‖ := le_max_right ..
  calc
    ‖dot u v‖ ≤ ‖(u.1 * star v.1).re‖ + ‖u.2 * v.2‖ := norm_add_le _ _
    _ ≤ ‖u.1‖ * ‖v.1‖ + ‖u.2‖ * ‖v.2‖ := by
      exact add_le_add ((𝒴                      _).trans_eq (by simp)) (norm_mul _ _).le
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ :=
      add_le_add (mul_le_mul (h1 u) (h1 v) (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (h2 u) (h2 v) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

lemma rhs_cont {F : ℝ → V} (hF : Continuous F) : Continuous (fun t => rhs t (F t)) := by
  exact (wave_cont.mul (continuous_ofReal.comp hF.snd)).prodMk
    (𝒜.comp                     (wave_cont.mul (𝒱.comp                       hF.fst))).neg

lemma hasDerivAt_dot {f g : ℝ → V} {x : ℝ} {f' g' : V}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => dot (f y) (g y)) (dot f' (g x) + dot (f x) g') x := by
  have hf₁ : HasDerivAt (fun x => (f x).1) f'.1 x := hf.fst
  have hg₁ : HasDerivAt (fun x => (g x).1) g'.1 x := hg.fst
  have hf₂ : HasDerivAt (fun x => (f x).2) f'.2 x := hf.snd
  have hg₂ : HasDerivAt (fun x => (g x).2) g'.2 x := hg.snd
  have hc := conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hg₁
  have h := reCLM.hasFDerivAt.comp_hasDerivAt x (hf₁.mul hc)
  have hh := h.add (hf₂.mul hg₂)
  convert hh using 1 <;> try rfl
  simp [dot, 𝓣             ]
  ring

lemma zero_derivFlow {F : ℕ → ℝ → V} (h : F 0 = fun _ => unitV) (x : ℝ) :
    HasDerivAt (F 0) 0 x := by rw [h]; exact hasDerivAt_const _ _

def pairSum (F G : ℕ → ℝ → V) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ 𝒞            (n+1), dot (F i x) (G (n-i) x)

lemma pairSum_deriv (F G : ℕ → ℝ → V)
    (F0 : F 0 = fun _ => unitV) (G0 : G 0 = fun _ => unitV)
    (hF : ∀ k x, HasDerivAt (F (k+1)) (rhs x (F k x)) x)
    (hG : ∀ k x, HasDerivAt (G (k+1)) (rhs x (G k x)) x) (n : ℕ) (x : ℝ) :
    HasDerivAt (pairSum F G n) 0 x := by
  let d (H : ℕ → ℝ → V) (i : ℕ) := if i = 0 then 0 else rhs x (H (i-1) x)
  have hder (H : ℕ → ℝ → V) (H0 : H 0 = fun _ => unitV)
      (Hder : ∀ k x, HasDerivAt (H (k+1)) (rhs x (H k x)) x) (i : ℕ) :
      HasDerivAt (H i) (d H i) x := by
    cases i with
    | zero => simpa [d] using zero_derivFlow H0 x
    | succ i => simpa [d] using Hder i x
  have hd (u : V) : dot 0 u = 0 := by simp [dot]
  have hd' (u : V) : dot u 0 = 0 := by rw [dot_comm]; exact hd _
  have hb := HasDerivAt.fun_sum (u := 𝒞            (n+1)) fun i _ =>
    hasDerivAt_dot (hder F F0 hF i) (hder G G0 hG (n-i))
  change HasDerivAt (pairSum F G n)
    (∑ i ∈ 𝒞            (n+1), (dot (d F i) (G (n-i) x) + dot (F i x) (d G (n-i)))) x at hb
  rw [𝒻                     , 𝓑                      (f := fun i => dot (d F i) (G (n-i) x)),
    𝒢                     (f := fun i => dot (F i x) (d G (n-i))),
    𝓫           , show d F 0 = 0 by simp [d], show d G 0 = 0 by simp [d], hd, hd',
    add_zero, add_zero, ← 𝒻                     ] at hb
  have H : ∑ i ∈ 𝒞            n,
      (dot (d F (i+1)) (G (n-(i+1)) x) + dot (F i x) (d G (n-i))) = 0 := by
    apply 𝔁                 
    intro i hi
    have hi' := 𝒽.mp                hi
    simp only [d, Nat.succ_ne_zero, if_false, 𝓜                 , show n-i ≠ 0 by omega,
      show n-(i+1) = n-i-1 by omega]
    exact skew_rhs x _ _
  rw [H] at hb
  exact hb

lemma pairSum_constant (F G : ℕ → ℝ → V)
    (F0 : F 0 = fun _ => unitV) (G0 : G 0 = fun _ => unitV)
    (hF : ∀ k x, HasDerivAt (F (k+1)) (rhs x (F k x)) x)
    (hG : ∀ k x, HasDerivAt (G (k+1)) (rhs x (G k x)) x) (n : ℕ) (a b : ℝ) :
    pairSum F G n a = pairSum F G n b := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => pairSum_deriv F G F0 G0 hF hG n x)
    (continuous_const.intervalIntegrable a b)
  simpa [sub_eq_zero, eq_comm] using hi.symm

end MO199031

/- Coefficients of the product integral -/
namespace MO199031

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def tailPrimitive (f : ℝ → E) (x : ℝ) : E :=
  (∫ t in Iic (-1 : ℝ), f t) + ∫ t in (-1 : ℝ)..x, f t

lemma tailPrimitive_deriv {f : ℝ → E} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (tailPrimitive f) (f x) x :=
  (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (-1) x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_add _

lemma tailPrimitive_cont {f : ℝ → E} (hf : Continuous f) : Continuous (tailPrimitive f) :=
  Differentiable.continuous (fun x => (tailPrimitive_deriv hf x).differentiableAt)

lemma setIntegral_Iic_add_interval {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (ha : IntegrableOn f (Iic a)) (hab' : IntervalIntegrable f volume a b) :
    (∫ t in Iic a, f t) + ∫ t in a..b, f t = ∫ t in Iic b, f t := by
  rw [intervalIntegral.integral_of_le hab]
  have hs : Iic a ∪ Ioc a b = Iic b := by
    ext x
    simp only [mem_union, mem_Iic, mem_Ioc]
    constructor
    · rintro (h | h)
      · exact h.trans hab
      · exact h.2
    · intro h
      exact (le_or_gt x a).imp_right fun h' => ⟨h',h⟩
  rw [← hs]
  exact (setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc ha hab'.1).symm

lemma tailPrimitive_eq {f : ℝ → E} (hf : Continuous f) (hfi : IntegrableOn f (Iic (-1 : ℝ)))
    (x : ℝ) : tailPrimitive f x = ∫ t in Iic x, f t := by
  rcases le_total (-1 : ℝ) x with h | h
  · exact setIntegral_Iic_add_interval h hfi (hf.intervalIntegrable _ _)
  · unfold tailPrimitive
    rw [intervalIntegral.integral_symm x (-1),
      ← setIntegral_Iic_add_interval h (hfi.mono_set (Iic_subset_Iic.mpr h))
         (hf.intervalIntegrable _ _), add_assoc, add_neg_cancel, add_zero]

lemma tailPrimitive_bound {f : ℝ → E} {p : ℕ} (hp : 1 < p) {C : ℝ}
    (hf : Continuous f) (h : ∀ x ≤ -1, ‖f x‖ ≤ C / (-x)^p)
    {x : ℝ} (hx : x ≤ -1) :
    ‖tailPrimitive f x‖ ≤ C / (((p-1 : ℕ) : ℝ) * (-x)^(p-1)) := by
  have hi := (integral_tail_bound hp (by norm_num : (-1 : ℝ) < 0)
    hf.aestronglyMeasurable h).1
  rw [tailPrimitive_eq hf hi]
  exact (integral_tail_bound hp (show x < 0 by linarith)
    hf.aestronglyMeasurable (fun y hy => h y (hy.trans hx))).2
end

lemma carrier_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt carrier (wave x - carrier x / (x : ℂ)) x := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have H := 𝓅.hasDerivAt                 (x := x)
  have h1 := (wave_deriv x).div (H.const_mul (2 * I))
    (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hx')
  convert h1 using 1 <;> try rfl
  simp only [𝓂                      , 𝒸                 , mul_one, carrier]
  field_simp [hx', Complex.I_ne_zero]

def sequence : ℕ → (ℝ → ℝ) × (ℝ → ℂ)
  | 0 => (fun _ => 1, primitiveWave)
  | n+1 =>
    let v := tailPrimitive (fun x => -(wave x * star ((sequence n).2 x)).re)
    (v, tailPrimitive (fun x => wave x * (v x : ℂ)))

def level (n : ℕ) := (sequence n).1

def horizontal (n : ℕ) := (sequence n).2

lemma level_zero (x : ℝ) : level 0 x = 1 := rfl
lemma horizontal_zero (x : ℝ) : horizontal 0 x = primitiveWave x := rfl

lemma level_succ (n : ℕ) :
    level (n+1) = tailPrimitive (fun x => -(wave x * star (horizontal n x)).re) := rfl
lemma horizontal_succ (n : ℕ) :
    horizontal (n+1) = tailPrimitive (fun x => wave x * (level (n+1) x : ℂ)) := rfl

lemma level_cont_aux {z : ℝ → ℂ} (h : Continuous z) :
    Continuous (fun x => -(wave x * star (z x)).re) :=
  (𝒜.comp                     (wave_cont.mul (𝒱.comp                       h))).neg

lemma horizontal_cont_aux {v : ℝ → ℝ} (h : Continuous v) :
    Continuous (fun x => wave x * (v x : ℂ)) :=
  wave_cont.mul (continuous_ofReal.comp h)

lemma horizontal_cont (n : ℕ) : Continuous (horizontal n) := by
  induction n with
  | zero => exact primitiveWave_cont
  | succ n ih =>
    rw [horizontal_succ, level_succ]
    exact tailPrimitive_cont (horizontal_cont_aux (tailPrimitive_cont (level_cont_aux ih)))

lemma level_cont (n : ℕ) : Continuous (level n) := by
  cases n with
  | zero => exact continuous_const
  | succ n =>
    rw [level_succ]
    exact tailPrimitive_cont (level_cont_aux (horizontal_cont n))

lemma level_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (level (n+1)) (-(wave x * star (horizontal n x)).re) x := by
  rw [level_succ]
  exact tailPrimitive_deriv (level_cont_aux (horizontal_cont n)) x

lemma horizontal_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (horizontal n) (wave x * (level n x : ℂ)) x := by
  cases n with
  | zero =>
    rw [level_zero, 𝒸                 , mul_one]
    exact primitiveWave_deriv x
  | succ n =>
    rw [horizontal_succ]
    exact tailPrimitive_deriv (horizontal_cont_aux (level_cont (n+1))) x

lemma pow_inv_atBot (p : ℕ) (hp : 0 < p) (C : ℝ) :
    Tendsto (fun x : ℝ => C / (-x)^p) atBot (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => (-x)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop
  simpa only [div_eq_mul_inv, inv_pow, zero_pow (ne_of_gt hp), mul_zero] using (hi.pow p).const_mul C

lemma horizontal_estimate {v v' : ℝ → ℝ} (hvc : Continuous v) (hvc' : Continuous v')
    (hd : ∀ x, HasDerivAt v (v' x) x) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ≤ -1, ‖v x‖ ≤ C / (-x)^2)
    (h' : ∀ x ≤ -1, ‖v' x‖ ≤ (2*C) / (-x)^3)
    {x : ℝ} (hx : x ≤ -1) :
    ‖tailPrimitive (fun y => wave y * (v y : ℂ)) x‖ ≤ C / (-x)^3 := by
  let F : ℝ → ℂ := fun y => wave y * (v y : ℂ)
  let H : ℝ → ℂ := fun y => carrier y * (v y : ℂ)
  let R : ℝ → ℂ := fun y => carrier y / (y : ℂ) * (v y : ℂ) - carrier y * (v' y : ℂ)
  have hH (y : ℝ) (hy : y ≤ -1) : ‖H y‖ ≤ (C/2) / (-y)^3 := by
    have hn : 0 < -y := by linarith
    dsimp [H]
    rw [norm_mul, carrier_norm (by linarith), 𝒩                ]
    apply (mul_le_mul_of_nonneg_left (h y hy) (by positivity)).trans_eq
    field_simp
  have hR (y : ℝ) (hy : y ≤ -1) : ‖R y‖ ≤ (3*C/2) / (-y)^4 := by
    have hn : 0 < -y := by linarith
    dsimp [R]
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_div, carrier_norm (by linarith), norm_mul, 𝒩                ,
      𝒩                , 𝒩                , 𝒲                y, abs_of_neg (by linarith)]
    apply (add_le_add
      (mul_le_mul_of_nonneg_left (h y hy) (by positivity))
      (mul_le_mul_of_nonneg_left (h' y hy) (by positivity))).trans_eq
    rw [carrier_norm (by linarith)]
    ring
  have hRc : ContinuousOn R (Iio 0) := (carrier_cont.div continuous_ofReal.continuousOn
    (fun y hy => by exact_mod_cast ne_of_lt (show y < 0 from hy))).mul
      (continuous_ofReal.comp hvc).continuousOn |>.sub
      (carrier_cont.mul (continuous_ofReal.comp hvc').continuousOn)
  have hFi : IntegrableOn F (Iic (-1 : ℝ)) := (integral_tail_bound (p := 2) (C := C)
    (by decide) (by norm_num) (horizontal_cont_aux hvc).aestronglyMeasurable
    (fun y hy => by simpa [F, wave_norm, norm_mul] using h y hy)).1
  have hRi := integral_tail_bound (p := 4) (C := 3*C/2) (by decide)
    (show x < 0 by linarith) ((hRc.mono (fun y hy => show y < 0 from
      lt_of_le_of_lt (show y ≤ x from hy) (by linarith))).aestronglyMeasurable measurableSet_Iic)
    (fun y hy => hR y (hy.trans hx))
  have hlim := intervalIntegral_tendsto_integral_Iic x (hFi.mono_set (Iic_subset_Iic.mpr hx)) tendsto_id
  have hlimR := intervalIntegral_tendsto_integral_Iic x hRi.1 tendsto_id
  have hlimH : Tendsto H atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ (pow_inv_atBot 3 (by decide) (C/2))
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with y hy
    exact hH y hy
  have hh := (((tendsto_const_nhds (x := H x)).sub hlimH).add hlimR)
  have hEq : ∫ y in Iic x, F y = H x + ∫ y in Iic x, R y := by
    simpa only [sub_zero] using (tendsto_nhds_unique hlim (hh.congr' (by
      filter_upwards [eventually_le_atBot x] with a ha
      have hs : uIcc a x ⊆ Iio 0 := by
        rw [uIcc_of_le ha]
        exact fun y hy => lt_of_le_of_lt hy.2 (by linarith)
      have hInt : IntervalIntegrable R volume a x := (hRc.mono hs).intervalIntegrable
      have hFTC : (∫ y in a..x, F y - R y) = H x - H a := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro y hy
          have hy' : y < 0 := hs hy
          have hh0 := (carrier_deriv (ne_of_lt hy')).mul
            (ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hd y))
          convert hh0 using 1 <;> try rfl
          simp only [F, R, 𝒬                  , ofRealCLM_apply]
          ring
        · exact (horizontal_cont_aux hvc).intervalIntegrable a x |>.sub hInt
      rw [intervalIntegral.integral_sub ((horizontal_cont_aux hvc).intervalIntegrable _ _) hInt] at hFTC
      dsimp only [id_eq]
      linear_combination -hFTC)))
  rw [tailPrimitive_eq (horizontal_cont_aux hvc) hFi, hEq]
  refine (norm_add_le _ _).trans ((add_le_add (hH x hx) hRi.2).trans_eq ?_)
  norm_num
  ring

lemma sequence_tail (n : ℕ) : ∀ x ≤ -1,
    ‖level (n+1) x‖ ≤ ((1/2 : ℝ)^n/4) / (-x)^2 ∧
    ‖(wave x * star (horizontal n x)).re‖ ≤ (2*((1/2 : ℝ)^n/4)) / (-x)^3 := by
  induction n with
  | zero =>
    have hh (x : ℝ) (hx : x ≤ -1) : ‖(wave x * star (horizontal 0 x)).re‖ ≤ (1/2) / (-x)^3 := by
      have h := phase_split 0 (show x ≠ 0 by linarith)
      have hθ : phase 0 = 1 := by simp [phase]
      rw [horizontal_zero, show (wave x * star (primitiveWave x)).re =
        oscillatoryError 0 x by simpa only [hθ, one_mul, 𝓩            , neg_zero, zero_div, zero_mul, zero_add] using h]
      exact oscillatoryError_bound 0 hx
    intro x hx
    refine ⟨?_, ?_⟩
    swap
    · convert hh x hx using 1 <;> norm_num
    rw [level_succ]
    have hb := tailPrimitive_bound (p := 3) (C := 1 / 2) (by decide)
      (level_cont_aux (horizontal_cont 0)) (fun y hy => by simpa only [norm_neg] using hh y hy) hx
    convert hb using 1
    norm_num
    ring
  | succ n ih =>
    let C : ℝ := (1/2)^n/4
    have hW (x : ℝ) (hx : x ≤ -1) : ‖horizontal (n+1) x‖ ≤ C / (-x)^3 := by
      rw [horizontal_succ]
      exact horizontal_estimate (level_cont _) (level_cont_aux (horizontal_cont n))
        (level_deriv n) (by positivity) (fun y hy => (ih y hy).1)
        (fun y hy => by simpa only [norm_neg] using (ih y hy).2) hx
    have hv (x : ℝ) (hx : x ≤ -1) :
        ‖(wave x * star (horizontal (n+1) x)).re‖ ≤ C / (-x)^3 :=
      (𝒴                      _).trans (by simpa [norm_mul, wave_norm, norm_star] using hW x hx)
    intro x hx
    refine ⟨?_, ?_⟩
    swap
    · convert hv x hx using 1
      dsimp only [C]
      rw [pow_succ]
      ring
    rw [level_succ]
    have hb := tailPrimitive_bound (p := 3) (C := C) (by decide)
      (level_cont_aux (horizontal_cont (n+1))) (fun y hy => by simpa only [norm_neg] using hv y hy) hx
    convert hb using 1
    norm_num [C, pow_succ]
    ring

def infiniteFlow (k : ℕ) (x : ℝ) : V :=
  if k % 2 = 0 then (0, level (k/2) x) else (horizontal (k/2) x, 0)

lemma infiniteFlow_even (n : ℕ) (x : ℝ) : infiniteFlow (2*n) x = (0, level n x) := by
  simp only [infiniteFlow, show (2*n)%2 = 0 by omega, show 2*n/2 = n by omega, if_true]
lemma infiniteFlow_odd (n : ℕ) (x : ℝ) : infiniteFlow (2*n+1) x = (horizontal n x, 0) := by
  simp only [infiniteFlow, show (2*n+1)%2 ≠ 0 by omega, show (2*n+1)/2 = n by omega, if_false]

lemma infiniteFlow_zero : infiniteFlow 0 = fun _ => unitV := rfl

lemma infiniteFlow_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (infiniteFlow (k+1)) (rhs x (infiniteFlow k x)) x := by
  by_cases hk : k % 2 = 0
  · let n := k / 2
    rw [show k = 2*n by dsimp [n]; omega]
    simp only [infiniteFlow_even]
    rw [show infiniteFlow (2*n+1) = (fun y => (horizontal n y, (0 : ℝ))) from funext (infiniteFlow_odd n)]
    simpa [rhs] using (horizontal_deriv n x).prodMk (hasDerivAt_const x (0 : ℝ))
  · let n := k / 2
    rw [show k = 2*n+1 by dsimp [n]; omega, show 2*n+1+1 = 2*(n+1) by omega]
    simp only [infiniteFlow_odd]
    rw [show infiniteFlow (2*(n+1)) = (fun y => ((0 : ℂ), level (n+1) y)) from funext (infiniteFlow_even (n+1))]
    simpa [rhs] using (hasDerivAt_const x (0 : ℂ)).prodMk (level_deriv n x)

end MO199031

/- Reflection and the limit at the positive endpoint -/
namespace MO199031

def velocity : ℕ → ℝ → V
  | 0 => fun _ => 0
  | n+1 => fun x => rhs x (infiniteFlow n x)

lemma flow_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (infiniteFlow n) (velocity n x) x := by
  cases n with
  | zero => exact zero_derivFlow infiniteFlow_zero x
  | succ n => exact infiniteFlow_deriv n x

lemma flow_cont (n : ℕ) : Continuous (infiniteFlow n) :=
  Differentiable.continuous (fun x => (flow_deriv n x).differentiableAt)

lemma velocity_cont (n : ℕ) : Continuous (velocity n) := by
  cases n with
  | zero => exact continuous_const
  | succ n => exact rhs_cont (flow_cont n)

def action (z : ℂ) (u : V) : V := (z * (u.2 : ℂ), -(z * star u.1).re)

lemma action_bound (z : ℂ) (u : V) : ‖action z u‖ ≤ ‖z‖ * ‖u‖ := by
  change max ‖z * (u.2 : ℂ)‖ ‖-(z * star u.1).re‖ ≤ _
  apply max_le
  · rw [norm_mul, 𝒩                ]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (norm_nonneg _)
  · rw [norm_neg, 𝒲               ]
    apply (𝒴                      _).trans
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) (norm_nonneg _)

lemma action_deriv {z : ℝ → ℂ} {u : ℝ → V} {x : ℝ} {z' : ℂ} {u' : V}
    (hz : HasDerivAt z z' x) (hu : HasDerivAt u u' x) :
    HasDerivAt (fun t => action (z t) (u t))
      (action z' (u x) + action (z x) u') x := by
  have hf : HasDerivAt (fun x => (u x).1) u'.1 x := hu.fst
  have hg : HasDerivAt (fun x => (u x).2) u'.2 x := hu.snd
  have h₁ := hz.mul (ofRealCLM.hasFDerivAt.comp_hasDerivAt x hg)
  have h₂ := (reCLM.hasFDerivAt.comp_hasDerivAt x
    (hz.mul (conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hf))).neg
  convert h₁.prodMk h₂ using 1 <;> try rfl
  simp [action, 𝒬                  , 𝓣             ]
  ring

lemma action_cont {z : ℝ → ℂ} {u : ℝ → V} {s : Set ℝ}
    (hz : ContinuousOn z s) (hu : ContinuousOn u s) :
    ContinuousOn (fun x => action (z x) (u x)) s :=
  (hz.mul (continuous_ofReal.comp_continuousOn hu.snd)).prodMk
    (𝒜.comp_continuousOn                     (hz.mul (continuous_conj.comp_continuousOn hu.fst))).neg

lemma carrier_cont_pos : ContinuousOn carrier (Ioi 0) := by
  apply wave_cont.continuousOn.div (continuous_const.mul continuous_ofReal).continuousOn
  intro x hx
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (by exact_mod_cast (ne_of_gt hx))

lemma carrier_norm_pos {x : ℝ} (hx : 0 < x) : ‖carrier x‖ = 1 / (2 * x) := by
  simp [carrier, 𝒩                , wave_norm, abs_of_pos hx]

lemma flow_growth (n : ℕ) : ∃ C ≥ 0, ∀ x ≥ 1,
    ‖infiniteFlow n x‖ ≤ C * 𝒦         x ∧ ‖velocity n x‖ ≤ C * 𝒦         x := by
  induction n with
  | zero =>
    refine ⟨1, by norm_num, fun x hx => ?_⟩
    have hs : 1 ≤ 𝒦         x := by simpa only [𝓏            ] using 𝓛                 hx
    simp only [infiniteFlow_zero, unitV, velocity, Prod.norm_def, norm_zero, norm_one,
      zero_le_one, max_eq_right, one_mul]
    exact ⟨hs, le_trans zero_le_one hs⟩
  | succ n ih =>
    obtain ⟨C, hC, ih⟩ := ih
    let A x := action (carrier x) (infiniteFlow n x)
    let F x := infiniteFlow (n+1) x - A x
    let R x := action (carrier x / (x : ℂ)) (infiniteFlow n x) -
      action (carrier x) (velocity n x)
    have hR : ContinuousOn R (Ioi 0) :=
      (action_cont (carrier_cont_pos.div continuous_ofReal.continuousOn
        (fun x hx => by exact_mod_cast ne_of_gt (show 0 < x from hx)))
        (flow_cont n).continuousOn).sub
        (action_cont carrier_cont_pos (velocity_cont n).continuousOn)
    have hA (x : ℝ) (hx : 1 ≤ x) : ‖A x‖ ≤ C * 𝒦         x := by
      have hx' : 0 < x := by linarith
      refine (action_bound _ _).trans ?_
      rw [carrier_norm_pos hx']
      refine (mul_le_mul_of_nonneg_left (ih x hx).1 (by positivity)).trans ?_
      exact mul_le_of_le_one_left (by positivity)
        ((div_le_iff₀ (by positivity : 0 < 2*x)).2 (by linarith))
    have hRnorm (x : ℝ) (hx : 1 ≤ x) : ‖R x‖ ≤ C / 𝒦         x := by
      have hx' : 0 < x := by linarith
      have hs := 𝓎.2             hx'
      have hxd : 1 / (2*x) / x ≤ 1/(2*x) :=
        div_le_self (by positivity) hx
      calc
        ‖R x‖ ≤ ‖action (carrier x / (x : ℂ)) (infiniteFlow n x)‖ +
          ‖action (carrier x) (velocity n x)‖ := norm_sub_le _ _
        _ ≤ (1/(2*x)) * (C * 𝒦         x) + (1/(2*x)) * (C * 𝒦         x) := by
          apply add_le_add
          · exact (action_bound _ _).trans (mul_le_mul (by simpa [carrier_norm_pos hx', abs_of_pos hx'] using hxd)
              (ih x hx).1 (norm_nonneg _) (by positivity))
          · refine (action_bound _ _).trans ?_
            rw [carrier_norm_pos hx']
            exact mul_le_mul_of_nonneg_left (ih x hx).2 (by positivity)
        _ = C / 𝒦         x := by
          field_simp
          rw [𝓔            hx'.le]
          ring
    have hFder (x : ℝ) (hx : 0 < x) : HasDerivAt F (R x) x := by
      have h := (infiniteFlow_deriv n x).sub
        (action_deriv (carrier_deriv hx.ne') (flow_deriv n x))
      convert h using 1 <;> try rfl
      ext <;> simp [R, action, rhs, 𝓠             , sub_mul] <;> ring
    have hF (x : ℝ) (hx : 1 ≤ x) : ‖F x‖ ≤ ‖F 1‖ + 2*C * (𝒦         x - 1) := by
      have hs : uIcc (1 : ℝ) x ⊆ Ioi 0 := by
        rw [uIcc_of_le hx]
        exact fun y hy => zero_lt_one.trans_le hy.1
      have hInt : IntervalIntegrable R volume 1 x := (hR.mono hs).intervalIntegrable
      have hc : ContinuousOn (fun t : ℝ => C / 𝒦         t) (uIcc 1 x) :=
        continuousOn_const.div 𝔘.continuousOn                   
          (fun y hy => (𝓎.2             (hs hy)).ne')
      have hcomparison : (∫ y in (1 : ℝ)..x, C / 𝒦         y) = 2*C*(𝒦         x - 1) := by
        have hd (y : ℝ) (hy : y ∈ uIcc (1 : ℝ) x) :
            HasDerivAt (fun t => (2*C)*𝒦         t) (C / 𝒦         y) y := by
          have hy' : 0 < y := hs hy
          convert (𝔒                    hy'.ne').const_mul (2*C) using 1 <;> try rfl
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, 𝓏            ]
        ring
      have hm := intervalIntegral.integral_mono_on hx ((hR.norm.mono hs).intervalIntegrable)
        (hc.intervalIntegrable (μ := volume))
        (fun y hy => hRnorm y hy.1)
      rw [hcomparison] at hm
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hFder t (hs ht)) hInt
      rw [show F x = F 1 + ∫ t in (1 : ℝ)..x, R t by rw [hFTC]; abel]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ((intervalIntegral.norm_integral_le_integral_norm hx).trans hm))
    refine ⟨‖F 1‖+3*C, by positivity, fun x hx => ⟨?_, ?_⟩⟩
    · have he : infiniteFlow (n+1) x = F x + A x := by dsimp [F]; abel
      have hs : 1 ≤ 𝒦         x := by simpa only [𝓏            ] using 𝓛                 hx
      rw [he]
      exact (norm_add_le _ _).trans ((add_le_add (hF x hx) (hA x hx)).trans (by
        nlinarith [mul_nonneg (norm_nonneg (F 1)) (sub_nonneg.mpr hs)]))
    · exact (rhs_norm _ _).trans ((ih x hx).1.trans (mul_le_mul_of_nonneg_right
        (by linarith [norm_nonneg (F 1)]) (𝔎                _)))

lemma horizontal_tail (n : ℕ) {x : ℝ} (hx : x ≤ -1) :
    ‖horizontal (n+1) x‖ ≤ ((1/2 : ℝ)^n/4) / (-x)^3 := by
  rw [horizontal_succ]
  exact horizontal_estimate (level_cont _) (level_cont_aux (horizontal_cont n))
    (level_deriv n) (by positivity) (fun y hy => (sequence_tail n y hy).1)
    (fun y hy => by simpa only [norm_neg] using (sequence_tail n y hy).2) hx

lemma flow_decay (k : ℕ) (hk : 0 < k) : ∃ C ≥ 0, ∀ x ≤ -1,
    ‖infiniteFlow k x‖ ≤ C / (-x) := by
  have div_pow (p : ℕ) (hp : 1 ≤ p) {x C : ℝ} (hx : x ≤ -1) (hC : 0 ≤ C) :
      C / (-x)^p ≤ C / (-x) := by
    apply div_le_div_of_nonneg_left hC (by linarith)
    calc -x = (-x)^1 := (pow_one _).symm
         _ ≤ (-x)^p := pow_le_pow_right₀ (by linarith) hp
  by_cases he : k % 2 = 0
  · obtain ⟨j, hj⟩ : ∃ j, k = 2*(j+1) := ⟨k/2-1, by omega⟩
    refine ⟨(1/2 : ℝ)^j/4, by positivity, fun x hx => ?_⟩
    rw [hj, infiniteFlow_even, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact ((sequence_tail j x hx).1).trans (div_pow 2 (by decide) hx (by positivity))
  · obtain ⟨j, hj⟩ : ∃ j, k = 2*j+1 := ⟨k/2, by omega⟩
    rw [hj]
    cases j with
    | zero =>
      refine ⟨1, by norm_num, fun x hx => ?_⟩
      simpa only [infiniteFlow_odd, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
        horizontal_zero] using primitiveWave_norm hx
    | succ j =>
      refine ⟨(1/2 : ℝ)^j/4, by positivity, fun x hx => ?_⟩
      rw [infiniteFlow_odd, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact (horizontal_tail j hx).trans (div_pow 3 (by decide) hx (by positivity))

lemma flow_atBot (k : ℕ) (hk : 0 < k) : Tendsto (infiniteFlow k) atBot (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := flow_decay k hk
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (pow_inv_atBot 1 (by decide) C)
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
  simpa only [pow_one] using hC x hx

def backwards (k : ℕ) (x : ℝ) : V := reflect (infiniteFlow k (-x))

lemma backwards_zero : backwards 0 = fun _ => unitV := by
  funext x
  simp [backwards, infiniteFlow_zero, reflect, unitV]

lemma backwards_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (backwards (k+1)) (rhs x (backwards k x)) x := by
  have hf : HasDerivAt (fun t => infiniteFlow (k+1) (-t))
      (-rhs (-x) (infiniteFlow k (-x))) x := by
    simpa only [neg_one_smul, 𝓀                ] using! (infiniteFlow_deriv k (-x)).scomp x (hasDerivAt_id x).neg
  have h₁ : HasDerivAt (fun t => (infiniteFlow (k+1) (-t)).1)
      (-(rhs (-x) (infiniteFlow k (-x))).1) x := hf.fst
  have h₂ : HasDerivAt (fun t => (infiniteFlow (k+1) (-t)).2)
      (-(rhs (-x) (infiniteFlow k (-x))).2) x := hf.snd
  change HasDerivAt (backwards (k+1)) (rhs x (reflect (infiniteFlow k (-x)))) x
  rw [← reflect_rhs]
  exact h₁.neg.prodMk h₂

lemma norm_reflect (u : V) : ‖reflect u‖ = ‖u‖ := by simp [reflect, Prod.norm_def]

lemma crossed_limit (i j : ℕ) (hj : 0 < j) :
    Tendsto (fun x => dot (infiniteFlow i x) (backwards j x)) atTop (𝓝 0) := by
  obtain ⟨A, hA, h₁⟩ := flow_growth i
  obtain ⟨B, hB, h₂⟩ := flow_decay j hj
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun x : ℝ => (2*A*B) / 𝒦         x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, 𝒬                  ] using
      (tendsto_inv_atTop_zero.comp 𝔊                      ).const_mul (2*A*B)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx' : 0 < x := by linarith
  refine (dot_bound _ _).trans ?_
  rw [backwards, norm_reflect]
  have hB' : ‖infiniteFlow j (-x)‖ ≤ B/x := by simpa only [neg_neg] using h₂ (-x) (by linarith)
  calc
    2 * ‖infiniteFlow i x‖ * ‖infiniteFlow j (-x)‖ ≤
        2 * (A*𝒦         x) * (B/x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (h₁ x hx).1 (by norm_num)) hB'
        (norm_nonneg _) (by positivity)
    _ = _ := by
      field_simp [hx'.ne', (𝓎.2             hx').ne']
      rw [𝓔            hx'.le]
      ring

def coefficient (k : ℕ) := pairSum infiniteFlow backwards k 0

lemma positive_limit (k : ℕ) :
    Tendsto (fun x => (infiniteFlow k x).2) atTop (𝓝 (coefficient k)) := by
  have hsmall : Tendsto (fun x => ∑ i ∈ 𝒞            k, dot (infiniteFlow i x) (backwards (k-i) x))
      atTop (𝓝 0) := by
    simpa only [𝔂                    ] using
      (tendsto_finsetSum (𝒞            k) (a := fun _ => (0 : ℝ))
        (fun i hi => crossed_limit i (k-i) (by have := 𝒽.mp                hi; omega)))
  have ht := (tendsto_const_nhds (x := coefficient k)).sub hsmall
  simp only [sub_zero] at ht
  apply ht.congr'
  filter_upwards with x
  have h := pairSum_constant infiniteFlow backwards infiniteFlow_zero backwards_zero
      infiniteFlow_deriv backwards_deriv k x 0
  rw [pairSum, 𝒢                    , 𝓫           , backwards_zero] at h
  change (∑ i ∈ 𝒞            k, dot (infiniteFlow i x) (backwards (k-i) x)) +
      dot (infiniteFlow k x) unitV = coefficient k at h
  rw [show dot (infiniteFlow k x) unitV = (infiniteFlow k x).2 by simp [dot, unitV]] at h
  linarith

end MO199031

/- Identification with the original nested integrals -/
namespace MO199031
open OMA.S_mo_199031

def unsignedLevel (n : ℕ) (x : ℝ) : ℝ := (-1)^n * level n x
def unsignedHorizontal (n : ℕ) (x : ℝ) : ℂ := (-1)^n * horizontal n x

lemma unsignedLevel_zero (x : ℝ) : unsignedLevel 0 x = 1 := by simp [unsignedLevel, level_zero]

lemma unsignedLevel_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (unsignedLevel (n+1)) (wave x * star (unsignedHorizontal n x)).re x := by
  have ha := (level_deriv n x).const_mul ((-1 : ℝ)^(n+1))
  convert ha using 1 <;> try rfl
  simp only [unsignedHorizontal, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by push_cast; rfl,
    ← 𝒿                 , show star (↑((-1 : ℝ)^n) : ℂ) = ↑((-1 : ℝ)^n) by simp,
    star_mul, mul_comm (star (horizontal n x)), ← mul_assoc]
  rw [mul_comm (wave x), mul_assoc, 𝒰             , 𝒹                , 𝓁                ,
    zero_mul, sub_zero, pow_succ]
  ring

lemma unsignedHorizontal_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (unsignedHorizontal n) (wave x * (unsignedLevel n x : ℂ)) x := by
  have ha := (horizontal_deriv n x).const_mul ((-1 : ℂ)^n)
  convert ha using 1 <;> try rfl
  simp only [unsignedLevel, 𝓱                 , 𝒿                 , 𝓰                 , 𝒸                 ]
  ring

lemma unsignedLevel_cont (n : ℕ) : Continuous (unsignedLevel n) :=
  continuous_const.mul (level_cont n)

lemma unsignedHorizontal_cont (n : ℕ) : Continuous (unsignedHorizontal n) :=
  continuous_const.mul (horizontal_cont n)

lemma unsignedLevel_lim (n : ℕ) : Tendsto (unsignedLevel (n+1)) atBot (𝓝 0) := by
  have h₀ := continuous_snd.continuousAt.tendsto.comp (flow_atBot (2*(n+1)) (by omega))
  have h₁ := h₀.const_mul ((-1 : ℝ)^(n+1))
  change Tendsto (fun x => (-1)^(n+1) * (infiniteFlow (2*(n+1)) x).2) atBot (𝓝 ((-1)^(n+1)*0)) at h₁
  unfold unsignedLevel
  simpa only [mul_zero, infiniteFlow_even] using h₁

lemma unsignedHorizontal_lim (n : ℕ) : Tendsto (unsignedHorizontal n) atBot (𝓝 0) := by
  have h₀ := continuous_fst.continuousAt.tendsto.comp (flow_atBot (2*n+1) (by omega))
  have h₁ := h₀.const_mul ((-1 : ℂ)^n)
  change Tendsto (fun x => (-1)^n * (infiniteFlow (2*n+1) x).1) atBot (𝓝 ((-1)^n*0)) at h₁
  unfold unsignedHorizontal
  simpa only [mul_zero, infiniteFlow_odd] using h₁

lemma J_of_deriv {f U : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, HasDerivAt U (f t) t)
    (hU : Tendsto U atBot (𝓝 0)) (t : ℝ) : J f t = U t := by
  unfold J
  apply Tendsto.limUnder_eq
  have ht := (tendsto_const_nhds (x := U t)).sub hU
  simp only [sub_zero] at ht
  exact ht.congr' (Eventually.of_forall (fun a =>
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
      (hf.intervalIntegrable a t)).symm))

lemma J_unsigned_even (n : ℕ) (a t : ℝ) :
    J (fun x => a * (wave x * star (unsignedHorizontal n x)).re) t =
      a * unsignedLevel (n+1) t := by
  apply J_of_deriv (continuous_const.mul (𝒜.comp                     (wave_cont.mul
    (𝒱.comp                       (unsignedHorizontal_cont n)))))
  · exact fun x => (unsignedLevel_deriv n x).const_mul a
  · simpa only [mul_zero] using (unsignedLevel_lim n).const_mul a

lemma wave_dot (t x : ℝ) : (wave t * star (wave x)).re = 𝒳        (t^2-x^2) := by
  rw [sub_eq_add_neg, ← phase_re, phase_add, phase_neg, ← wave_phase, ← wave_phase]

lemma J_unsigned_odd (n : ℕ) (a t : ℝ) :
    J (fun x => a * 𝒳        (t^2-x^2) * unsignedLevel n x) t =
      a * (wave t * star (unsignedHorizontal n t)).re := by
  have hc : Continuous (fun x => a * 𝒳        (t^2-x^2) * unsignedLevel n x) :=
    (continuous_const.mul (𝔙.comp                   (continuous_const.sub (continuous_id.pow 2)))).mul
      (unsignedLevel_cont n)
  apply J_of_deriv (U := fun x => a * (wave t * star (unsignedHorizontal n x)).re) hc
  · intro x
    have hh := conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (unsignedHorizontal_deriv n x)
    have ht : HasDerivAt (fun y => a * (wave t * star (unsignedHorizontal n y)).re)
        (a * (wave t * starRingEnd ℂ (wave x * (unsignedLevel n x : ℂ))).re) x :=
      (reCLM.hasFDerivAt.comp_hasDerivAt x (hh.const_mul (wave t))).const_mul a
    have he : (wave t * starRingEnd ℂ (wave x * (unsignedLevel n x : ℂ))).re =
        𝒳        (t^2-x^2) * unsignedLevel n x := by
      rw [map_mul, 𝓃                  , ← mul_assoc, 𝒰             ,
        𝒹                , 𝓁                , mul_zero, sub_zero]
      change (wave t * star (wave x)).re * _ = _
      rw [wave_dot]
    rw [he, ← mul_assoc] at ht
    exact ht
  · have hh := (unsignedHorizontal_lim n).star.const_mul (wave t)
    have hh' := (𝒜.continuousAt.tendsto.comp                     hh).const_mul a
    simpa only [star_zero, mul_zero, 𝓯              , 𝒬                  ] using hh'

lemma gProd_update (r : ℕ) (s : ℕ → ℝ) {i : ℕ} (hi : 2*r ≤ i) (x : ℝ) :
    gProd r (𝒥               s i x) = gProd r s := by
  apply 𝔇                 rfl
  intro j hj
  have h := 𝒽.mp                hj
  rw [𝒯                     (by omega : 2*j ≠ i), 𝒯                     (by omega : 2*j+1 ≠ i)]

def productState (n r : ℕ) (s : ℕ → ℝ) := gProd r s * unsignedLevel n (s (2*r-1))

lemma productState_step (n r : ℕ) :
    elim (elim (productState n (r+1)) (2*r+1)) (2*r) = productState (n+1) r := by
  have he (s : ℕ → ℝ) : elim (productState n (r+1)) (2*r+1) s =
      gProd r s * (wave (s (2*r)) * star (unsignedHorizontal n (s (2*r)))).re := by
    unfold elim
    rw [show 2*r+1-1 = 2*r by omega]
    conv_lhs =>
      arg 1
      intro x
      rw [productState, show 2*(r+1)-1 = 2*r+1 by omega, 𝒪                   ,
        show gProd (r+1) (𝒥               s (2*r+1) x) =
          gProd r (𝒥               s (2*r+1) x) *
            𝒳        ((𝒥               s (2*r+1) x (2*r))^2 -
              (𝒥               s (2*r+1) x (2*r+1))^2) by
            unfold gProd; rw [𝔅                     ],
        gProd_update _ _ (by omega), 𝒪                   ,
        𝒯                     (by omega : 2*r ≠ 2*r+1)]
    exact J_unsigned_odd _ _ _
  funext s
  change J (fun x => elim (productState n (r+1)) (2*r+1) (𝒥               s (2*r) x))
    (s (2*r-1)) = _
  conv_lhs =>
    arg 1
    intro x
    rw [he, gProd_update _ _ le_rfl, 𝒪                   ]
  exact J_unsigned_even _ _ _

lemma productState_fold (n r : ℕ) :
    (𝓭          (2*r)).reverse.foldl elim (productState n r) = productState (n+r) 0 := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    rw [show 2*(r+1) = 2*r+1+1 by omega, 𝒾              , 𝒾              ,
      𝒷                  , 𝒷                  ]
    simp only [𝓖                     , 𝓥               , 𝓨              , 𝓊              ]
    rw [productState_step, ih, show n+1+r = n+(r+1) by omega]

def prodInner (n : ℕ) : (ℕ → ℝ) → ℝ :=
  (𝓭          (2*n-1)).reverse.foldl (fun F i => elim F (i+1)) (gProd n)

lemma prodInner_eq (n : ℕ) (hn : 0 < n) :
    elim (prodInner n) 0 = productState n 0 := by
  have hstart : productState 0 n = gProd n := by
    funext s
    simp only [productState, unsignedLevel_zero, mul_one]
  have hfold := productState_fold 0 n
  rw [hstart, Nat.zero_add, show 2*n = (2*n-1)+1 by omega, 𝔜                     ,
    𝔛                , 𝔡                , ← 𝔞               , 𝔟             ] at hfold
  exact hfold

lemma elim_at_zero (F : (ℕ → ℝ) → ℝ) (b : ℝ) :
    elim F 0 (𝒥               (fun _ => 0) 0 b) =
      J (fun x => F (𝒥               (fun _ => 0) 0 x)) b := by
  simp only [elim, 𝓮                   , 𝓪           , 𝒪                   ]

lemma prod_primitive (n : ℕ) (hn : 0 < n) (b : ℝ) :
    J (fun x => prodInner n (𝒥               (fun _ => 0) 0 x)) b = unsignedLevel n b := by
  rw [← elim_at_zero, prodInner_eq n hn]
  simp only [productState, 𝓬           , 𝓪           , 𝒪                   ]
  rw [show ∀ s, gProd 0 s = 1 from fun s => by simp [gProd], one_mul]

lemma total_prod (n : ℕ) (hn : 0 < n) :
    total n (gProd n) = (-1)^n * coefficient (2*n) := by
  change limUnder atTop (fun b => J (fun x => prodInner n (𝒥               (fun _ => 0) 0 x)) b) = _
  simp_rw [prod_primitive n hn]
  apply Tendsto.limUnder_eq
  unfold unsignedLevel
  simpa only [infiniteFlow_even] using (positive_limit (2*n)).const_mul ((-1 : ℝ)^n)

end MO199031

/- Decay as the number of pairs increases -/
namespace MO199031

lemma negative_sum_bound (n : ℕ) :
    ∑ i ∈ 𝒞            (2*n+2), ‖infiniteFlow i (-1)‖ ≤ 3 - (1/2 : ℝ)^n := by
  induction n with
  | zero =>
    have hp := primitiveWave_norm (le_rfl : (-1 : ℝ) ≤ -1)
    have h1 : infiniteFlow 1 (-1) = (primitiveWave (-1), 0) := by
      change infiniteFlow (2*0+1) (-1) = _
      rw [infiniteFlow_odd, horizontal_zero]
    simp only [𝓬           , zero_add, 𝒢                    , 𝓘                ,
      𝓚               , infiniteFlow_zero, h1, unitV, Prod.norm_def, norm_zero, norm_one,
      max_eq_left (norm_nonneg (primitiveWave (-1)))]
    norm_num at hp ⊢
    linarith
  | succ n ih =>
    rw [show 2*(n+1)+2 = (2*n+2)+1+1 by omega,
      𝒢                    , 𝒢                    , show 2*n+2 = 2*(n+1) by omega, show 2*n+3 = 2*(n+1)+1 by omega,
      infiniteFlow_odd, infiniteFlow_even]
    have h₁ := (sequence_tail n (-1) le_rfl).1
    have h₂ := horizontal_tail n (x := -1) le_rfl
    simp only [Prod.norm_def, norm_zero,
      max_eq_left (norm_nonneg (horizontal (n+1) (-1))),
      max_eq_right (norm_nonneg (level (n+1) (-1)))]
    rw [show 2*(n+1) = 2*n+2 by omega] at *
    norm_num at h₁ h₂
    rw [pow_succ]
    simp only [Prod.norm_def] at ih
    simp only [𝒲               ] at h₁ ih ⊢
    linarith

lemma negative_sum_bound_all (n : ℕ) :
    ∑ i ∈ 𝒞            n, ‖infiniteFlow i (-1)‖ ≤ 3 := by
  refine (𝔀                                    
    (𝔄                 (show n ≤ 2*n+2 by omega)) (fun _ _ _ => norm_nonneg _)).trans ?_
  exact (negative_sum_bound n).trans (sub_le_self _ (by positivity))

lemma flow_summable : Summable (fun n => ‖infiniteFlow n 0‖) := by
  apply summable_of_sum_range_le (c := 3*𝓌        1) (fun _ => norm_nonneg _)
  intro n
  let S (x : ℝ) := ∑ i ∈ 𝒞            n, ‖infiniteFlow i x‖
  let R (x : ℝ) := 3 + ∫ t in (-1 : ℝ)..x, S t
  have hS : Continuous S := continuous_finsetSum _ fun i _ => (flow_cont i).norm
  have hR (x : ℝ) : HasDerivAt R (S x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hS.intervalIntegrable (-1) x)
      hS.stronglyMeasurable.stronglyMeasurableAtFilter hS.continuousAt).const_add 3
  have hs (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 0) : S x ≤ R x := by
    have hv (t : ℝ) :
        ∑ i ∈ 𝒞            n, ‖velocity i t‖ ≤ S t := by
      cases n with
      | zero => simp [S]
      | succ n =>
        rw [𝓑                      (f := fun i => ‖velocity i t‖), show velocity 0 t = 0 by rfl,
          norm_zero, add_zero]
        refine (𝓆                 (fun i _ => rhs_norm t (infiniteFlow i t))).trans ?_
        unfold S
        rw [𝒢                    ]
        exact le_add_of_nonneg_right (norm_nonneg _)
    have h₁ (i : ℕ) :
        ‖infiniteFlow i x‖ ≤ ‖infiniteFlow i (-1)‖ + ∫ t in (-1 : ℝ)..x, ‖velocity i t‖ := by
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => flow_deriv i t) ((velocity_cont i).intervalIntegrable (-1) x)
      rw [show infiniteFlow i x = infiniteFlow i (-1) + ∫ t in (-1 : ℝ)..x, velocity i t by rw [hi]; abel]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hx.1))
    have h₂ := 𝓆                 (s := 𝒞            n) (fun i _ => h₁ i)
    simp only [𝒻                     ] at h₂
    rw [← intervalIntegral.integral_finsetSum (fun i _ => (velocity_cont i).norm.intervalIntegrable (-1) x)] at h₂
    apply h₂.trans
    refine add_le_add (negative_sum_bound_all n) ?_
    exact intervalIntegral.integral_mono_on hx.1
      ((continuous_finsetSum _ fun i _ => (velocity_cont i).norm).intervalIntegrable (-1) x)
      (hS.intervalIntegrable (-1) x) (fun t _ => hv t)
  have hF (x : ℝ) : HasDerivAt (fun t => 𝓌        (-t-1) * R t)
      (𝓌        (-x-1) * (S x - R x)) x := by
    have h := (((hasDerivAt_id x).neg.sub_const 1).exp).mul (hR x)
    convert h using 1 <;> try rfl
    simp only [Pi.neg_apply, id_eq]
    ring
  have hanti : AntitoneOn (fun t => 𝓌        (-t-1) * R t) (Icc (-1 : ℝ) 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (Differentiable.continuous (fun x => (hF x).differentiableAt)).continuousOn
      (fun x _ => (hF x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hF x).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (𝓦               _) (sub_nonpos.mpr (hs x (interior_subset hx)))
  have h0 := hanti (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 0 by norm_num)
    (show (0 : ℝ) ∈ Icc (-1 : ℝ) 0 by norm_num) (show (-1 : ℝ) ≤ 0 by norm_num)
  have h0' : 𝓌        (-1) * R 0 ≤ 3 := by simpa [R] using h0
  have hh := mul_le_mul_of_nonneg_left h0' (𝓦               1)
  rw [← mul_assoc, ← 𝔔           , add_neg_cancel, 𝔓            , one_mul, mul_comm] at hh
  exact (hs 0 (by norm_num)).trans hh

lemma coefficient_tendsto_zero : Tendsto coefficient atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let μ := ∑' i : ℕ, ‖infiniteFlow i 0‖
  have hμ : 0 ≤ μ := tsum_nonneg (fun _ => norm_nonneg _)
  let δ := ε/(8*(μ+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (flow_summable.tendsto_atTop_zero.eventually_lt_const hδ)
  filter_upwards [eventually_ge_atTop (2*N)] with k hk
  have hentry (i : ℕ) (hi : i < k+1) :
      ‖dot (infiniteFlow i 0) (backwards (k-i) 0)‖ ≤
        2*δ * (‖infiniteFlow i 0‖ + ‖infiniteFlow (k-i) 0‖) := by
    rw [backwards, neg_zero]
    refine (dot_bound _ _).trans ?_
    rw [norm_reflect]
    by_cases h : N ≤ i
    · have hh := (hN i h).le
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (norm_nonneg (infiniteFlow (k-i) 0)),
        mul_nonneg hδ.le (norm_nonneg (infiniteFlow i 0))]
    · have hh := (hN (k-i) (by omega)).le
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (norm_nonneg (infiniteFlow i 0)),
        mul_nonneg hδ.le (norm_nonneg (infiniteFlow (k-i) 0))]
  rw [dist_zero_right]
  calc
    ‖coefficient k‖ ≤ ∑ i ∈ 𝒞            (k+1), ‖dot (infiniteFlow i 0) (backwards (k-i) 0)‖ :=
      by unfold coefficient pairSum; exact norm_sum_le _ _
    _ ≤ ∑ i ∈ 𝒞            (k+1), (2*δ * (‖infiniteFlow i 0‖ + ‖infiniteFlow (k-i) 0‖)) :=
      𝓆                 (fun i hi => hentry i (𝒽.mp                hi))
    _ ≤ 4*δ*μ := by
      rw [← 𝔈             , 𝒻                     ]
      have hh : (∑ i ∈ 𝒞            (k+1), ‖infiniteFlow (k-i) 0‖) =
          ∑ i ∈ 𝒞            (k+1), ‖infiniteFlow i 0‖ := by
        simpa only [𝓜                 ] using 𝓿                       
          (fun i => ‖infiniteFlow i 0‖) (k+1)
      rw [hh]
      have hs := flow_summable.sum_le_tsum (𝒞            (k+1)) (fun i _ => norm_nonneg _)
      change (∑ i ∈ 𝒞            (k+1), ‖infiniteFlow i 0‖) ≤ μ at hs
      nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hs)]
    _ < ε := by
      dsimp [δ]
      have hh : 0 < 8*(μ+1) := by positivity
      field_simp
      nlinarith [mul_nonneg hε.le hμ]

end MO199031

/- Strict positivity for two pairs -/
namespace MO199031
open OMA.S_mo_199031

lemma realPair_deriv (z : ℂ) {F : ℝ → ℂ} {d : ℂ} {x : ℝ}
    (h : HasDerivAt F d x) :
    HasDerivAt (fun y => (z * star (F y)).re) (z * star d).re x := by
  exact reCLM.hasFDerivAt.comp_hasDerivAt x
    ((conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h).const_mul z)

lemma endpoint_nonneg {F F' : ℝ → ℝ} {b : ℝ} (hF : Tendsto F atBot (𝓝 0))
    (hd : ∀ x ≤ b, HasDerivAt F (F' x) x) (hn : ∀ x ≤ b, 0 ≤ F' x) : 0 ≤ F b := by
  have hm : MonotoneOn F (Iic b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    · intro x hx
      exact (hd x (mem_Iic.mp (interior_subset hx : x ∈ Iic b))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (mem_Iic.mp (interior_subset hx : x ∈ Iic b))).deriv]
      exact hn x (mem_Iic.mp (interior_subset hx : x ∈ Iic b))
  exact le_of_tendsto hF ((eventually_le_atBot b).mono fun x hx => hm (show x ∈ Iic b from hx) (mem_Iic.mpr (le_rfl : b ≤ b)) hx)

def cosineCorrection (t y : ℝ) :=
  𝒵        (y^2-t^2)/(2*y) + (1-𝒳        (y^2-t^2))/(4*y^3)

lemma cosineCorrection_deriv (t : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (cosineCorrection t)
      (𝒳        (y^2-t^2) - 3*(1-𝒳        (y^2-t^2))/(4*y^4)) y := by
  have hp := ((hasDerivAt_id y).pow 2).sub_const (t^2)
  have ht := (hp.sin.div ((hasDerivAt_id y).const_mul 2) (by simpa using hy)).add
    ((hp.cos.const_sub 1).div (((hasDerivAt_id y).pow 3).const_mul 4) (by simp [hy]))
  convert ht using 1 <;> try rfl
  simp only [Pi.pow_apply, id_eq]
  norm_num
  field_simp [hy]
  ring

lemma cosineCorrection_lim (t : ℝ) : Tendsto (cosineCorrection t) atBot (𝓝 0) := by
  have h₁ : Tendsto (fun x : ℝ => 𝒵        (x^2-t^2)/(2*x)) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (pow_inv_atBot 1 (by decide) (1/2))
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
    have hx' : x < 0 := by linarith
    rw [norm_div, 𝒲               , 𝒲               , abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_neg hx', pow_one]
    exact (div_le_div_of_nonneg_right (𝔚                   _) (show 0 ≤ 2*(-x) by linarith)).trans_eq (by ring)
  have h₂ : Tendsto (fun x : ℝ => (1-𝒳        (x^2-t^2))/(4*x^3)) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (pow_inv_atBot 3 (by decide) (1/2))
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
    have hx' : x < 0 := by linarith
    rw [norm_div, norm_mul, norm_pow, 𝒲                x, abs_of_neg hx',
      𝒲               , show ‖(4 : ℝ)‖ = 4 by norm_num, abs_of_nonneg (sub_nonneg.mpr (𝓧               _))]
    refine (div_le_div_of_nonneg_right (show 1-𝒳        (x^2-t^2) ≤ 2 by
      linarith [𝔐                   (x^2-t^2)])
      (show 0 ≤ 4*(-x)^3 from mul_nonneg (by norm_num) (pow_nonneg (by linarith) _))).trans_eq ?_
    ring
  unfold cosineCorrection
  simpa only [add_zero] using h₁.add h₂

lemma nonneg_realPair (x : ℝ) (hx : x < 0) : 0 ≤ (wave x * star (primitiveWave x)).re := by
  let F := fun y => (wave x * star (primitiveWave y)).re - cosineCorrection x y
  have hP := 𝒜.continuousAt.tendsto.comp                    
    (primitiveWave_lim.star.const_mul (wave x))
  have hF : Tendsto F atBot (𝓝 0) := by
    simpa only [star_zero, mul_zero, zero_re, sub_zero, F, 𝒬                  ] using
      hP.sub (cosineCorrection_lim x)
  have h := endpoint_nonneg hF (F' := fun y => 3*(1-𝒳        (y^2-x^2))/(4*y^4))
    (b := x) (fun y hy => ?_) (fun y hy => ?_)
  · simpa only [F, cosineCorrection, sub_self, 𝓩            , 𝔖            ,
      zero_div, add_zero, sub_zero] using h
  · have hy' := lt_of_le_of_lt hy hx
    have h := (realPair_deriv (wave x) (primitiveWave_deriv y)).sub (cosineCorrection_deriv x hy'.ne)
    convert h using 1 <;> try rfl
    rw [wave_dot, show x^2-y^2 = -(y^2-x^2) by ring, 𝔗           ]
    ring
  · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (𝓧               _))) (by positivity)

def powerPrimitive (x : ℝ) := 𝓢              (primitiveWave x) / 2

lemma powerPrimitive_nonneg (x : ℝ) : 0 ≤ powerPrimitive x := by
  exact div_nonneg (𝓒                     _) (by norm_num)

lemma powerPrimitive_lim : Tendsto powerPrimitive atBot (𝓝 0) := by
  have h := 𝓻.continuousAt.tendsto.comp                         primitiveWave_lim
  unfold powerPrimitive
  simpa only [𝓲                  , zero_div, 𝒬                  ] using h.div_const 2

lemma powerPrimitive_deriv (x : ℝ) :
    HasDerivAt powerPrimitive (wave x * star (primitiveWave x)).re x := by
  have hr := reCLM.hasFDerivAt.comp_hasDerivAt x (primitiveWave_deriv x)
  have hi := imCLM.hasFDerivAt.comp_hasDerivAt x (primitiveWave_deriv x)
  have hh := ((hr.pow 2).add (hi.pow 2)).div_const 2
  convert hh using 1 <;> try rfl
  · funext t
    simp [powerPrimitive, 𝓓                   , pow_two]
  · simp [𝒰             , 𝒬                  ]
    ring

lemma powerPrimitive_cont : Continuous powerPrimitive :=
  Differentiable.continuous (fun x => (powerPrimitive_deriv x).differentiableAt)

lemma nonneg_realPair_at_zero (x : ℝ) (hx : x ≤ 0) :
    0 ≤ (wave x * star (primitiveWave x)).re := by
  have hC : Continuous (fun x => (wave x * star (primitiveWave x)).re) :=
    𝒜.comp                     (wave_cont.mul (continuous_conj.comp primitiveWave_cont))
  have hc : IsClosed {x : ℝ | 0 ≤ (wave x * star (primitiveWave x)).re} :=
    isClosed_le continuous_const hC
  have hs : Iio (0 : ℝ) ⊆ {x : ℝ | 0 ≤ (wave x * star (primitiveWave x)).re} :=
    fun y hy => nonneg_realPair y hy
  exact closure_minimal hs hc (by simpa only [closure_Iio, mem_Iic] using hx)

lemma powerPrimitive_pos : 0 < powerPrimitive 0 := by
  have hm : MonotoneOn powerPrimitive (Iic 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _) powerPrimitive_cont.continuousOn
      (fun x _ => (powerPrimitive_deriv x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(powerPrimitive_deriv x).deriv]
    exact nonneg_realPair_at_zero x (mem_Iic.mp (interior_subset hx : x ∈ Iic 0))
  by_contra! h
  have hp : ∀ x < 0, primitiveWave x = 0 := by
    intro x hx
    have hh := (hm (show x ∈ Iic 0 from hx.le) (show (0:ℝ) ∈ Iic 0 from show (0:ℝ) ≤ 0 from le_rfl) hx.le).trans h
    have hn : 𝓢              (primitiveWave x) = 0 := by
      unfold powerPrimitive at hh
      linarith [𝓒                     (primitiveWave x)]
    exact 𝓳.mp                      hn
  have he : primitiveWave =ᶠ[𝓝 (-1 : ℝ)] fun _ => (0 : ℂ) := by
    filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with y hy
    exact hp y hy
  have h0 := ((hasDerivAt_const (-1 : ℝ) (0 : ℂ)).congr_of_eventuallyEq he).unique
    (primitiveWave_deriv (-1))
  have := wave_norm (-1)
  rw [← h0, norm_zero] at this
  exact zero_ne_one this

lemma first_unsignedLevel (x : ℝ) : unsignedLevel 1 x = powerPrimitive x := by
  have hh := J_unsigned_even 0 1 x
  have hC : Continuous (fun x => (wave x * star (primitiveWave x)).re) :=
    𝒜.comp                     (wave_cont.mul (continuous_conj.comp primitiveWave_cont))
  rw [show (fun t => (1:ℝ) * (wave t * star (unsignedHorizontal 0 t)).re) =
    (fun t => (wave t * star (primitiveWave t)).re) by
      funext t; simp only [unsignedHorizontal, horizontal_zero, pow_zero, one_mul],
      one_mul, J_of_deriv hC powerPrimitive_deriv powerPrimitive_lim] at hh
  exact hh.symm

lemma first_dot_pos :
    0 < (primitiveWave 0 * star (unsignedHorizontal 1 0)).re := by
  let Q := powerPrimitive
  let E := fun x => (primitiveWave 0 * star (primitiveWave x)).re
  let M := fun x => (primitiveWave 0 * star (unsignedHorizontal 1 x)).re
  let H := fun x => M x - E x * Q x + Q 0 * Q x + Q x ^ 2 / 2
  let G := fun x => (primitiveWave 0 * star (wave x)).re
  let D := fun x => (wave x * star (primitiveWave x)).re
  have he (x : ℝ) : HasDerivAt E (G x) x :=
    realPair_deriv (primitiveWave 0) (primitiveWave_deriv x)
  have hm (x : ℝ) : HasDerivAt M (G x * Q x) x := by
    have h := realPair_deriv (primitiveWave 0) (unsignedHorizontal_deriv 1 x)
    simp only [first_unsignedLevel] at h
    convert h using 1
    change G x * Q x =
      (primitiveWave 0 * starRingEnd ℂ (wave x * (Q x : ℂ))).re
    rw [map_mul, 𝓃                  , ← mul_assoc, 𝒰             , 𝒹                ,
      𝓁                , mul_zero, sub_zero]
    rfl
  have hd (x : ℝ) : HasDerivAt H ((Q 0 + Q x - E x) * D x) x := by
    have hq := powerPrimitive_deriv x
    have hh := (((hm x).sub ((he x).mul hq)).add (hq.const_mul (Q 0))).add ((hq.pow 2).div_const 2)
    convert hh using 1 <;> try rfl
    simp only [Q, D, Pi.pow_apply]
    ring
  have hlim (F : ℝ → ℂ) (hF : Tendsto F atBot (𝓝 0)) :
      Tendsto (fun x => (primitiveWave 0 * star (F x)).re) atBot (𝓝 0) := by
    simpa only [star_zero, mul_zero, zero_re, 𝓀                ] using
      𝒜.continuousAt.tendsto.comp                     (hF.star.const_mul (primitiveWave 0))
  have hH : Tendsto H atBot (𝓝 0) := by
    simpa only [H, E, M, Q, mul_zero, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0), zero_div] using
      (((hlim _ (unsignedHorizontal_lim 1)).sub ((hlim _ primitiveWave_lim).mul powerPrimitive_lim)).add
        (powerPrimitive_lim.const_mul (Q 0))).add ((powerPrimitive_lim.pow 2).div_const 2)
  have hE (x : ℝ) : E x ≤ Q 0 + Q x := by
    have h₁ := sq_nonneg ((primitiveWave 0).re - (primitiveWave x).re)
    have h₂ := sq_nonneg ((primitiveWave 0).im - (primitiveWave x).im)
    dsimp only [E,Q,powerPrimitive]
    simp [𝓓                   , 𝒰             ]
    nlinarith
  have hh := endpoint_nonneg hH (b := 0) (fun x _ => hd x)
    (fun x hx => mul_nonneg (sub_nonneg.mpr (hE x)) (nonneg_realPair_at_zero x hx))
  have hE₀ : E 0 = 2*Q 0 := by
    change (primitiveWave 0 * starRingEnd ℂ (primitiveWave 0)).re = _
    rw [𝓙               , 𝒹                ]
    simp only [Q, powerPrimitive]
    ring
  have hQ := powerPrimitive_pos
  change 0 ≤ M 0 - E 0 * Q 0 + Q 0 * Q 0 + Q 0^2/2 at hh
  rw [hE₀] at hh
  change 0 < M 0
  have hs : 0 < Q 0 ^ 2 := pow_pos hQ 2
  nlinarith

lemma self_coefficient_four :
    pairSum infiniteFlow infiniteFlow 4 0 = 0 := by
  have hunit (k : ℕ) :
      Tendsto (infiniteFlow k) atBot (𝓝 (if k = 0 then unitV else 0)) := by
    by_cases hk : k=0
    · simp only [hk, infiniteFlow_zero, if_true]; exact tendsto_const_nhds
    · simp only [hk, if_false]; exact flow_atBot k (Nat.pos_of_ne_zero hk)
  have hc {U W : ℝ → V} {u w : V} (hU : Tendsto U atBot (𝓝 u)) (hW : Tendsto W atBot (𝓝 w)) :
      Tendsto (fun x => dot (U x) (W x)) atBot (𝓝 (dot u w)) :=
    (𝒜.continuousAt.tendsto.comp                    
      ((continuous_fst.continuousAt.tendsto.comp hU).mul
        (continuous_fst.continuousAt.tendsto.comp hW).star)).add
      ((continuous_snd.continuousAt.tendsto.comp hU).mul
        (continuous_snd.continuousAt.tendsto.comp hW))
  have ht := tendsto_finsetSum (𝒞            5) fun i _ => hc (hunit i) (hunit (4-i))
  have hzero : (∑ i ∈ 𝒞            5,
    dot (if i = 0 then unitV else 0) (if 4-i = 0 then unitV else 0)) = 0 := by
    norm_num [𝒢                    , dot, unitV]
  rw [hzero] at ht
  have hconst : Tendsto (pairSum infiniteFlow infiniteFlow 4) atBot
      (𝓝 (pairSum infiniteFlow infiniteFlow 4 0)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall (fun x =>
      (pairSum_constant _ _ infiniteFlow_zero infiniteFlow_zero
        infiniteFlow_deriv infiniteFlow_deriv 4 x 0).symm))
  have hh : Tendsto (pairSum infiniteFlow infiniteFlow 4) atBot (𝓝 0) := by
    exact ht
  exact tendsto_nhds_unique hconst hh

lemma coefficient_four_pos : 0 < coefficient 4 := by
  have h := self_coefficient_four
  have he : coefficient 4 - pairSum infiniteFlow infiniteFlow 4 0 =
      4 * (primitiveWave 0 * star (unsignedHorizontal 1 0)).re := by
    unfold coefficient pairSum
    simp only [𝒢                    , 𝓘                , 𝓚               , zero_add, backwards, neg_zero]
    norm_num
    have h0 : infiniteFlow 0 0 = (0, level 0 0) := infiniteFlow_even 0 0
    have h1 : infiniteFlow 1 0 = (horizontal 0 0, 0) := infiniteFlow_odd 0 0
    have h2 : infiniteFlow 2 0 = (0, level 1 0) := infiniteFlow_even 1 0
    have h3 : infiniteFlow 3 0 = (horizontal 1 0, 0) := infiniteFlow_odd 1 0
    have h4 : infiniteFlow 4 0 = (0, level 2 0) := infiniteFlow_even 2 0
    simp only [h0, h1, h2, h3, h4, reflect, horizontal_zero, unsignedHorizontal]
    simp [dot, 𝒰             ]
    ring
  rw [h, sub_zero] at he
  rw [he]
  positivity [first_dot_pos]

end MO199031

end

open Filter OMA.S_mo_199031 MO199031
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199031.main) := by
  intro h
  have hn : Tendsto (fun k : ℕ => 2*(k+2)) atTop atTop := by
    exact tendsto_atTop.2 (fun m => (eventually_ge_atTop m).mono (fun k hk => by omega))
  have hlim : Tendsto (fun k : ℕ => ‖(-1 : ℝ)^(k+2) * coefficient (2*(k+2))‖) atTop (𝓝 0) := by
    simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_zero, 𝓀                ]
      using (coefficient_tendsto_zero.comp hn).norm
  have he (k : ℕ) : ‖(-1 : ℝ)^(k+2) * coefficient (2*(k+2))‖ = ‖fallback‖ := by
    rw [← total_prod (k+2) (by omega), h (k+2) (by omega), gAlt_fallback]
  have hf : ‖fallback‖ = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (Eventually.of_forall fun k => (he k).symm)) hlim
  have hh := he 0
  norm_num at hh
  change ‖coefficient 4‖ = ‖fallback‖ at hh
  rw [hf] at hh
  exact (ne_of_gt coefficient_four_pos) (norm_eq_zero.mp hh)
