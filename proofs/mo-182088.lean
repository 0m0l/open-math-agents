import OMAStatements.S_mo_182088
open ArithmeticFunction renaming vonMangoldt → 𝒥,vonMangoldt_nonneg → 𝔔,vonMangoldt_le_log → 𝔖,LSeries_vonMangoldt_eq_deriv_riemannZeta_div → 𝕺
open Complex renaming Gamma → 𝒞,exp → 𝒩,norm_cpow_eq_rpow_re_of_pos → 𝒪,norm_real → 𝒱,re → 𝒳,cpow_def_of_ne_zero → 𝒴,ofReal_re → 𝒵,continuous_ofReal → 𝒶,ofReal_im → 𝒸,add_re → 𝒻,ext → 𝒿,add_im → 𝓀,abs_re_le_norm → 𝓁,abs_im_le_norm → 𝓂,norm_natCast_cpow_of_pos → 𝓃,normSq_apply → 𝓆,cos → 𝓈,mul_im → 𝓋,mul_re → 𝓐,I_re → 𝓓,I_im → 𝓔,continuous_re → 𝓘,norm_deriv_le_of_forall_mem_sphere_norm_le → 𝓠,norm_le_abs_re_add_abs_im → 𝓢,sq_norm → 𝓣,ofReal_zero → 𝓩,sub_re → 𝓪,norm_ofNat → 𝓱,smul_re → 𝓹,im → 𝓺,ofReal_sub → 𝓻,ofReal_one → 𝓼,ofReal_log → 𝓽,sub_im → 𝓿,zero_cpow → 𝔀,continuous_im → 𝔄,norm_exp → 𝔅,exp_zero → 𝔇,one_re → 𝔑,sin → 𝔗,norm_le_of_forall_mem_frontier_norm_le → 𝔚,div_ofReal_re → 𝔡,Gamma_add_one → 𝔢,one_im → 𝔦,norm_natCast → 𝔧,exp_ne_zero → 𝔨,summable_one_div_nat_cpow → 𝔯,norm_conj → 𝔲,Gamma_ne_zero_of_re_pos → 𝔳,Gamma_mul_Gamma_one_sub → 𝔴,borelCaratheodory_zero → 𝔵,log → 𝔶,exp_add → 𝔹,neg_re → 𝕂,ofReal_ofNat → 𝕔,norm_intCast → 𝕕,cpow_natCast → 𝕖,ofReal_neg → 𝕟,ofReal_mul → 𝕠,ofReal_div → 𝕡,ofReal_add → 𝕢,Gamma_conj → 𝕣,real_smul → 𝕧,norm_def → 𝕫,cpow_neg → 𝕬,I_mul_I → 𝕰,norm_I → 𝕴,neg_im → 𝕵,smul_im → 𝖌,sin_mul_I → 𝖍,sin_add_pi_div_two → 𝖎,re_tsum → 𝖏,re_ofReal_mul → 𝖐,one_cpow → 𝖑,ofReal_sinh → 𝖒,ofReal_natCast → 𝖓,ofReal_cosh → 𝖔,ofRealCLM → 𝖕,integral_boundary_rect_eq_zero_of_differentiableOn → 𝖖,exp_sub → 𝖗,exp_neg → 𝖘,exp_bound → 𝖙,differentiable_exp → 𝖚,differentiableAt_Gamma → 𝖛,cpow_add → 𝖜,cos_sub_pi_div_two → 𝖝,cos_mul_I → 𝖞,continuous_conj → 𝖟,conj_ofReal → Ā,conj_conj → ā,Gamma_one → ă,Gamma_nat_eq_factorial → Ą,Gamma_eq_integral → ą,GammaIntegral → Ć
open Filter renaming EventuallyEq → 𝓫,eventually_atTop → 𝓭,eventually_ge_atTop → ě,disjoint_principal_right → Ĝ
open Filter.Eventually renaming of_forall → 𝓇
open Finset renaming mem_insert_of_mem → 𝒷,Icc → 𝓉,mem_insert_self → 𝓖,range → 𝓥,sum_le_sum → 𝓦,sum_congr → 𝓬,sum_insert → 𝓵,mem_image → 𝓷,mem_Icc → 𝔁,mem_erase → 𝔈,mem_filter → 𝔙,mem_of_mem_erase → 𝔜,sum_range_succ → 𝔣,sum_le_sum_of_subset_of_nonneg → 𝔩,induction_on → 𝔪,finite_toSet → 𝔫,sum_mul → 𝕃,mul_sum → 𝕄,prod_ne_zero_iff → 𝕎,prod_insert → 𝕦,mem_insert → 𝕪,sum_image → 𝕯,sum_sub_distrib → ć,sum_range_zero → Ĉ,sum_range_sub' → ĉ,sum_range_one → Ċ,sum_nonneg → ċ,sum_map → Č,sum_filter_add_sum_filter_not → č,sum_fiberwise_of_maps_to → Ď,sum_attach → ď,range_eq_Ico → Đ,prod_le_prod → đ,ne_of_mem_erase → Ē,mem_range → ē,mem_image_of_mem → Ĕ,mem_Ico → ĕ,exists_mem_notMem_of_card_lt_card → Ė,card_range → ė,card_image_le → Ę,add_sum_erase → ę,Ico → Ě
open Function renaming mem_support → 𝒹,comp_def → 𝓒,comp_apply → 𝔏,mem_mulSupport → 𝕆,mulSupport → 𝖈,Injective → 𝖉,HasFiniteMulSupport → 𝖊
open Int renaming cast_ne_zero → 𝕁,lt_floor_add_one → 𝕩,floor_le → 𝖆
open Nat renaming ceil → 𝓊,cast_nonneg → 𝓍,succ_ne_zero → 𝓎,succ_eq_add_one → 𝓯,succ_le_succ → 𝓰,succ_pos → 𝓲,succ_injective → 𝓳,zero_le → 𝔐,cast_add → 𝔓,cast_one → 𝔤,le_ceil → 𝔬,ceil_lt_add_one → 𝕮,pos_of_ne_zero → 𝕲,add_sub_cancel → 𝕳,cast_ne_zero → 𝕽,cast_ofNat → 𝖀,cast_pos → 𝖅
open Real renaming log → 𝒜,exp → 𝒢,arctan → 𝒦,norm_eq_abs → 𝒬,rpow_le_rpow_of_exponent_le → 𝒯,sqrt → 𝒰,log_nonneg → 𝒲,log_pos → 𝒽,Gamma → 𝒾,log_le_log → 𝓅,norm_of_nonneg → 𝓏,one_le_rpow → 𝓑,pi_pos → 𝓗,GammaIntegral_convergent → 𝓙,exp_add → 𝓛,rpow_neg → 𝓜,exp_pos → 𝓨,zero_rpow → 𝓮,exp_le_exp → 𝓴,rpow_natCast → 𝓶,summable_nat_rpow_inv → 𝓸,rpow_two → 𝓾,arctan_inv_of_pos → 𝔂,Gamma_eq_integral → 𝔃,rpow_add → 𝔉,mul_rpow → 𝔊,log_rpow → 𝔍,exp_zero → 𝔎,sinh → 𝔒,rpow_zero → 𝔘,rpow_le_rpow → 𝔛,pi_gt_three → 𝔞,log_le_self → 𝔟,arctan_neg → 𝔥,add_one_le_exp → 𝔭,rpow_le_one_of_one_le_of_nonpos → 𝔮,sqrt_mul → 𝔰,rpow_mul → 𝔱,sqrt_le_sqrt → 𝔷,rpow_le_rpow_of_exponent_ge → 𝔸,rpow_nonneg → 𝔾,summable_one_div_nat_rpow → 𝕀,log_le_sub_one_of_pos → 𝕊,tendsto_arctan_atTop → 𝕌,tendsto_arctan_atBot → 𝕍,sqrt_pos → 𝕏,rpow_sub → 𝕐,rpow_one → 𝕒,cosh → 𝕓,sqrt_sq → 𝕗,sq_sqrt → 𝕘,log_pow → 𝕙,log_mul → 𝕚,log_div → 𝕛,Gamma_pos_of_pos → 𝕞,rpow_pos_of_pos → 𝕤,rpow_def_of_pos → 𝕥,mul_self_sqrt → 𝕭,sqrt_nonneg → 𝕷,exp_nat_mul → 𝕸,one_le_exp → 𝕻,log_nonpos → 𝕼,cosh_pos → 𝕿,log_one → 𝖁,log_exp → 𝖂,exp_neg → 𝖃,exp_mul → 𝖄,tendsto_exp_atBot → ĝ,summable_nat_pow_inv → Ğ,sqrt_eq_rpow → ğ,sinh_pos_iff → Ġ,sinh_nonpos_iff → ġ,sinh_nonneg_iff → Ģ,sinh_neg → ģ,sinh_eq → Ĥ,rpow_le_one → ĥ,pi_lt_d2 → Ħ,one_le_sqrt → ħ,le_log_iff_exp_le → Ĩ,hasDerivAt_arctan → ĩ,exp_one_lt_d9 → Ī,exp_log → ī,dist_eq → Ĭ,differentiableAt_Gamma → ĭ,cosh_eq → Į,continuousAt_log → į,Gamma_nat_eq_factorial → İ
open Set renaming uIcc → 𝓚,indicator_of_notMem → 𝕝,indicator_of_mem → 𝕨,right_mem_uIcc → 𝕱,left_mem_uIcc → 𝕶,uIcc_of_le → 𝕾


/-!
# Proof of MO-182088: Cesàro summation of a Dirichlet series associated with ζ(s)

This file gives a complete, unconditional proof without assuming the
Riemann Hypothesis.
-/

namespace OMA.P_mo_182088

open OMA.S_mo_182088

section Part12

open Complex Real Filter MeasureTheory Set Metric Topology Asymptotics
open scoped ComplexConjugate

/-! ## Section 1: Elementary complex / real helpers -/

/-- `‖Gamma z‖ ≤ Real.Gamma z.re` for `0 < z.re`. -/
lemma norm_Gamma_le_real_Gamma {z : ℂ} (hz : 0 < z.re) :
    ‖𝒞             z‖ ≤ 𝒾          z.re := by
  rw [ą                         hz, 𝔃                      hz]
  rw [Ć                    ]
  calc ‖∫ t in Ioi (0 : ℝ), (𝒢        (-t) : ℂ) * (t : ℂ) ^ (z - 1)‖
      ≤ ∫ t in Ioi (0 : ℝ), ‖(𝒢        (-t) : ℂ) * (t : ℂ) ^ (z - 1)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t in Ioi (0 : ℝ), 𝒢        (-t) * t ^ (z.re - 1) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [norm_mul, 𝒱                , 𝓏                   (𝓨            _).le,
          𝒪                                   ht, sub_re, one_re]

/-- `‖cos (π * z / 2)‖ ≤ Real.exp (π * |z.im| / 2)`. -/
lemma norm_cos_pi_div_two_le (z : ℂ) :
    ‖𝓈           (Real.pi * z / 2)‖ ≤ 𝒢        (Real.pi * |z.im| / 2) := by
  rw [𝓈          ]
  have h1 : ‖𝒩           (Real.pi * z / 2 * I)‖ = 𝒢        (-(Real.pi * z.im / 2)) := by
    rw [𝔅               ]
    congr 1
    simp [𝓐             , 𝒵                , 𝒸                ]
  have h2 : ‖𝒩           (-(Real.pi * z / 2) * I)‖ = 𝒢        (Real.pi * z.im / 2) := by
    rw [𝔅               ]
    congr 1
    simp [𝓐             , 𝒵                , 𝒸                ]
  have hle1 : 𝒢        (-(Real.pi * z.im / 2)) ≤ 𝒢        (Real.pi * |z.im| / 2) := by
    apply 𝓴.mpr              
    have : -z.im ≤ |z.im| := neg_le_abs z.im
    nlinarith [𝓗          ]
  have hle2 : 𝒢        (Real.pi * z.im / 2) ≤ 𝒢        (Real.pi * |z.im| / 2) := by
    apply 𝓴.mpr              
    have : z.im ≤ |z.im| := le_abs_self z.im
    nlinarith [𝓗          ]
  calc ‖(𝒩           (Real.pi * z / 2 * I) + 𝒩           (-(Real.pi * z / 2) * I)) / 2‖
      = ‖𝒩           (Real.pi * z / 2 * I) + 𝒩           (-(Real.pi * z / 2) * I)‖ / 2 := by
        rw [norm_div, 𝓱                 ]
    _ ≤ (‖𝒩           (Real.pi * z / 2 * I)‖ + ‖𝒩           (-(Real.pi * z / 2) * I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ (𝒢        (Real.pi * |z.im| / 2) + 𝒢        (Real.pi * |z.im| / 2)) / 2 := by
        rw [h1, h2]; linarith
    _ = 𝒢        (Real.pi * |z.im| / 2) := by ring

/-- `‖sin (π * z / 2)‖ ≤ Real.exp (π * |z.im| / 2)`. -/
lemma norm_sin_pi_div_two_le (z : ℂ) :
    ‖𝔗           (Real.pi * z / 2)‖ ≤ 𝒢        (Real.pi * |z.im| / 2) := by
  have h : 𝔗           (Real.pi * z / 2) = 𝓈           (Real.pi * (z - 1) / 2) := by
    rw [show Real.pi * (z - 1) / 2 = Real.pi * z / 2 - Real.pi / 2 by ring, 𝖝                         ]
  rw [h]
  simpa using norm_cos_pi_div_two_le (z - 1)

/-- `‖Gamma (1/2 + I * t)‖ ^ 2 = π / Real.cosh (π * t)`. -/
lemma norm_Gamma_half_add_I_sq (t : ℝ) :
    ‖𝒞             ((1 / 2 : ℂ) + I * t)‖ ^ 2 = Real.pi / 𝕓         (Real.pi * t) := by
  have h1 : 𝒞             ((1 / 2 : ℂ) + I * t) * 𝒞             ((1 / 2 : ℂ) - I * t) =
      Real.pi / 𝔗           (Real.pi * ((1 / 2 : ℂ) + I * t)) := by
    have := 𝔴                               ((1 / 2 : ℂ) + I * t)
    convert this using 2
    ring
  have hconj : 𝒞             ((1 / 2 : ℂ) - I * t) = conj (𝒞             ((1 / 2 : ℂ) + I * t)) := by
    rw [← 𝕣                 ]
    congr 1
    apply 𝒿           <;> simp
  have hsin : 𝔗           (Real.pi * ((1 / 2 : ℂ) + I * t)) = (𝕓         (Real.pi * t) : ℂ) := by
    rw [show Real.pi * ((1 / 2 : ℂ) + I * t) = ((Real.pi * t : ℝ) : ℂ) * I + Real.pi / 2 by push_cast; ring]
    rw [𝖎                         , 𝖞                , 𝖔                  ]
  rw [hconj, hsin] at h1
  have h2 := congrArg (‖·‖) h1
  rw [norm_mul, 𝔲                , ← sq, norm_div, 𝒱                , 𝒱                ,
    𝓏                   𝓗.le          , 𝓏                   (𝕿             _).le] at h2
  exact h2

/-- `‖Gamma (1/2 + I * t)‖ ≤ √(2 * π) * Real.exp (-Real.pi * |t| / 2)`. -/
lemma norm_Gamma_half_add_I_le (t : ℝ) :
    ‖𝒞             ((1 / 2 : ℂ) + I * t)‖ ≤ 𝒰         (2 * Real.pi) * 𝒢        (-(Real.pi * |t| / 2)) := by
  have hsq := norm_Gamma_half_add_I_sq t
  have hcosh : 𝒢        (Real.pi * |t|) / 2 ≤ 𝕓         (Real.pi * t) := by
    rw [Į           ]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      have : 0 < 𝒢        (-(Real.pi * t)) := 𝓨            _
      linarith
    · rw [abs_of_neg ht]
      have hpos : 0 < 𝒢        (Real.pi * t) := 𝓨            _
      have heq : Real.pi * (-t) = -(Real.pi * t) := by ring
      rw [heq]; linarith
  have hle : ‖𝒞             ((1 / 2 : ℂ) + I * t)‖ ^ 2 ≤
      (𝒰         (2 * Real.pi) * 𝒢        (-(Real.pi * |t| / 2))) ^ 2 := by
    rw [hsq, mul_pow, 𝕘            (by positivity), ← 𝕸               ]
    rw [show (2 : ℕ) * -(Real.pi * |t| / 2) = -(Real.pi * |t|) by push_cast; ring]
    rw [𝖃           , ← div_eq_mul_inv]
    rw [div_le_div_iff₀ (𝕿             _) (𝓨            _)]
    have h1 : 𝒢        (Real.pi * |t|) ≤ 2 * 𝕓         (Real.pi * t) := by linarith
    nlinarith [𝓗          ]
  exact le_of_sq_le_sq hle (by positivity)

/-- `‖Gamma (1 + I * t)‖ ^ 2 ≤ 2 * π * (1 + |t|) * Real.exp (-π * |t|)`. -/
lemma norm_Gamma_one_add_I_le (t : ℝ) :
    ‖𝒞             (1 + I * t)‖ ≤ 𝒰         (2 * Real.pi * (1 + |t|)) * 𝒢        (-(Real.pi * |t| / 2)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [ofReal_zero, mul_zero, add_zero, ă                , norm_one, abs_zero,
      neg_zero, zero_div, 𝔎            , mul_one]
    have h1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [𝔞               ]
    exact ħ.mpr                h1
  · have h1 : 𝒞             (1 + I * t) * 𝒞             (1 - I * t) =
        (I * t) * (Real.pi / 𝔗           (Real.pi * (I * t))) := by
      have hG : 𝒞             (1 + I * t) = (I * t) * 𝒞             (I * t) := by
        rw [add_comm, 𝔢                     _ (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ht))]
      rw [hG, mul_assoc, 𝔴                               (I * t)]
    have hconj : 𝒞             (1 - I * t) = conj (𝒞             (1 + I * t)) := by
      rw [← 𝕣                 ]; congr 1; simp [sub_eq_add_neg]
    have hsin : 𝔗           (Real.pi * (I * t)) = I * (𝔒         (Real.pi * t) : ℂ) := by
      rw [show Real.pi * (I * t) = ((Real.pi * t : ℝ) : ℂ) * I by push_cast; ring, 𝖍                ,
        𝖒                  , mul_comm]
    rw [hconj, hsin] at h1
    have h2 := congrArg (‖·‖) h1
    rw [norm_mul, 𝔲                , ← sq, norm_mul, norm_mul, norm_I, one_mul,
      𝒱                , 𝒬               , norm_div, 𝒱                ,
      𝓏                   𝓗.le          , norm_mul, norm_I, one_mul,
      𝒱                , 𝒬               ] at h2
    -- Now `‖Gamma (1 + I*t)‖^2 = |t| * (π / |sinh (π * t)|) = π * |t| / sinh (π * |t|)`
    have hsinh_abs : |𝔒         (Real.pi * t)| = 𝔒         (Real.pi * |t|) := by
      rcases le_or_gt 0 t with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Ģ.mpr                    (by positivity))]
      · rw [abs_of_neg h, show Real.pi * (-t) = -(Real.pi * t) by ring, ģ            ,
          abs_of_nonpos (ġ.mpr                    (by nlinarith [𝓗          ]))]
    rw [hsinh_abs] at h2
    -- Prove `π * |t| / sinh (π * |t|) ≤ 2 * π * (1 + |t|) * exp (-π * |t|)`
    have hu : 0 < Real.pi * |t| := mul_pos 𝓗           (abs_pos.mpr ht)
    have hsinh_pos : 0 < 𝔒         (Real.pi * |t|) := Ġ.mpr                 hu
    have hbound : |t| * (Real.pi / 𝔒         (Real.pi * |t|)) ≤
        2 * Real.pi * (1 + |t|) * 𝒢        (-(Real.pi * |t|)) := by
      -- For u = π |t| > 0:
      -- If u ≥ 1: sinh u = (e^u - e^{-u})/2 ≥ e^u / 3 (since e^{-2} < 1/3), actually
      -- even simpler: for ALL u > 0, u / sinh u ≤ 2 (1 + u / π) e^{-u}?
      -- Wait: e^u * u / sinh u = 2 u / (1 - e^{-2u}).
      -- For u ≥ 1/2: 1 - e^{-2u} ≥ 1 - e^{-1} > 1/2, so 2 u / (1 - e^{-2u}) ≤ 4 u.
      -- Better: for ALL u > 0, (1 - e^{-2u}) / (2u) ≥ 1 / (1 + 2u) -> wait:
      -- Check `e^u - e^{-u} ≥ u * e^u / (1 + u)`!
      -- Wait: `e^u * (1 - e^{-2u}) * (1 + u) = e^u * (1 + u - e^{-2u} - u e^{-2u})`.
      -- Since `e^{2u} ≥ 1 + 2u`, `e^{-2u} ≤ 1 / (1 + 2u)`, so
      -- `1 - e^{-2u} ≥ 2u / (1 + 2u) ≥ u / (1 + u)` (since `2(1+u) ≥ 1+2u`)!
      -- Thus `sinh u = (e^u / 2) * (1 - e^{-2u}) ≥ (e^u / 2) * (u / (1 + u))`!
      -- Wait: then `|t| * π / sinh (π |t|) = u / sinh u ≤ 2 * (1 + u) * e^{-u}`
      -- `= 2 * (1 + π * |t|) * e^{-π|t|} ≤ 2 * π * (1 + |t|) * e^{-π|t|}` (since π ≥ 1)!!
      have h1_le : 1 + 2 * (Real.pi * |t|) ≤ 𝒢        (2 * (Real.pi * |t|)) := by
        linarith [𝔭                   (2 * (Real.pi * |t|))]
      have hsinh_ge : 𝒢        (Real.pi * |t|) * (Real.pi * |t|) / (2 * (1 + Real.pi * |t|)) ≤
          𝔒         (Real.pi * |t|) := by
        rw [Ĥ           ]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hexp_mul : 𝒢        (-(Real.pi * |t|)) * 𝒢        (2 * (Real.pi * |t|)) =
            𝒢        (Real.pi * |t|) := by
          rw [← 𝓛           ]; congr 1; ring
        have h_inv : 𝒢        (-(Real.pi * |t|)) * (1 + 2 * (Real.pi * |t|)) ≤
            𝒢        (Real.pi * |t|) := by
          calc 𝒢        (-(Real.pi * |t|)) * (1 + 2 * (Real.pi * |t|))
              ≤ 𝒢        (-(Real.pi * |t|)) * 𝒢        (2 * (Real.pi * |t|)) := by
                gcongr
            _ = 𝒢        (Real.pi * |t|) := hexp_mul
        nlinarith [𝓨            (Real.pi * |t|), 𝓨            (-(Real.pi * |t|))]
      have hmain : |t| * (Real.pi / 𝔒         (Real.pi * |t|)) ≤
          2 * (1 + Real.pi * |t|) * 𝒢        (-(Real.pi * |t|)) := by
        rw [← mul_div_assoc, mul_comm |t| Real.pi, 𝖃           , ← div_eq_mul_inv]
        rw [div_le_div_iff₀ hsinh_pos (𝓨            _)]
        have := mul_le_mul_of_nonneg_right hsinh_ge (by positivity : (0 : ℝ) ≤ 2 * (1 + Real.pi * |t|))
        rw [div_mul_cancel₀ _ (by positivity)] at this
        linarith
      calc |t| * (Real.pi / 𝔒         (Real.pi * |t|))
          ≤ 2 * (1 + Real.pi * |t|) * 𝒢        (-(Real.pi * |t|)) := hmain
        _ ≤ 2 * Real.pi * (1 + |t|) * 𝒢        (-(Real.pi * |t|)) := by
            have : 2 * (1 + Real.pi * |t|) ≤ 2 * Real.pi * (1 + |t|) := by
              nlinarith [𝔞               , abs_nonneg t]
            exact mul_le_mul_of_nonneg_right this (𝓨            _).le
    have hle : ‖𝒞             (1 + I * t)‖ ^ 2 ≤
        (𝒰         (2 * Real.pi * (1 + |t|)) * 𝒢        (-(Real.pi * |t| / 2))) ^ 2 := by
      rw [h2, mul_pow, 𝕘            (by positivity), ← 𝕸               ]
      rw [show (2 : ℕ) * -(Real.pi * |t| / 2) = -(Real.pi * |t|) by push_cast; ring]
      exact hbound
    exact le_of_sq_le_sq hle (by positivity)

/-! ## Section 2: Gaussian-damped maximum modulus interpolation on a vertical strip -/

/-- If `f` is differentiable on an open neighborhood of the vertical strip `a ≤ z.re ≤ b`,
satisfies `‖f (a + I * y)‖ ≤ M * (1 + |y|) ^ α`, `‖f (b + I * y)‖ ≤ M * (1 + |y|) ^ β`,
and has sub-Gaussian vertical growth `‖f (x + I * y)‖ ≤ C * exp (K * |y|)` on the strip,
then for every `z` with `a ≤ z.re ≤ b` and `θ = (z.re - a) / (b - a)`,
we have `‖f z‖ ≤ C' * (1 + |z.im|) ^ ((1 - θ) * α + θ * β)`. -/
lemma vertical_strip_poly_interp {f : ℂ → ℂ} {a b α β M C K : ℝ}
    (hab : a < b) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hM : 0 ≤ M) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hf : DifferentiableOn ℂ f {z : ℂ | a ≤ z.re ∧ z.re ≤ b})
    (hleft : ∀ y : ℝ, ‖f (a + I * y)‖ ≤ M * (1 + |y|) ^ α)
    (hright : ∀ y : ℝ, ‖f (b + I * y)‖ ≤ M * (1 + |y|) ^ β)
    (hstrip : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖f z‖ ≤ C * 𝒢        (K * |z.im|)) :
    ∃ D > 0, ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖f z‖ ≤ D * (1 + |z.im|) ^ ((1 - (z.re - a) / (b - a)) * α + ((z.re - a) / (b - a)) * β) := by
  -- Define an explicit constant D
  set L := max α β
  have hL : 0 ≤ L := le_max_of_le_left hα
  -- For any u ≥ 0, (1 + u)^L * exp(-u^2) is bounded by some constant B
  -- Even simpler: (1 + u) ≤ exp(u), so (1 + u)^L * exp(-u^2) ≤ exp(L*u - u^2) ≤ exp(L^2 / 4)!
  have hgauss : ∀ u : ℝ, 0 ≤ u → (1 + u) ^ L * 𝒢        (-(u ^ 2)) ≤ 𝒢        (L ^ 2 / 4) := by
    intro u hu
    have h1 : (1 + u) ^ L ≤ 𝒢        (L * u) := by
      calc (1 + u) ^ L ≤ (𝒢        u) ^ L := by
            gcongr; linarith [𝔭                   u]
        _ = 𝒢        (u * L) := (𝖄            u L).symm
        _ = 𝒢        (L * u) := by ring_nf
    calc (1 + u) ^ L * 𝒢        (-(u ^ 2))
        ≤ 𝒢        (L * u) * 𝒢        (-(u ^ 2)) := by gcongr
      _ = 𝒢        (L * u - u ^ 2) := by rw [← 𝓛           ]; ring_nf
      _ ≤ 𝒢        (L ^ 2 / 4) := by
          apply 𝓴.mpr              
          nlinarith [sq_nonneg (u - L / 2)]
  set D := max 1 (M * 𝒢        ((b - a) ^ 2) * 𝒢        (L ^ 2 / 4))
  refine ⟨D, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro z₀ ha₀ hb₀
  set t₀ := z₀.im
  set B₀ : ℝ := 1 + |t₀|
  have hB₀ : 1 ≤ B₀ := by linarith [abs_nonneg t₀]
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB₀
  -- Define exponent function e(z) = ((1 - (z - a)/(b - a)) * α + ((z - a)/(b - a)) * β)
  -- and g(z) = f(z) * B₀ ^ (-e(z)) * exp ((z - z₀)^2)
  let e : ℂ → ℂ := fun z => (1 - (z - a) / (b - a)) * α + ((z - a) / (b - a)) * β
  let g : ℂ → ℂ := fun z => f z * (B₀ : ℂ) ^ (-(e z)) * 𝒩           ((z - z₀) ^ 2)
  have he_re : ∀ z : ℂ, (e z).re = (1 - (z.re - a) / (b - a)) * α + ((z.re - a) / (b - a)) * β := by
    intro z
    have hdiv : ((z - ↑a) / (↑b - ↑a)).re = (z.re - a) / (b - a) := by
      rw [← 𝓻                 , 𝔡                    , 𝓪             , 𝒵                ]
    simp [e, hdiv]
  have hnorm_B : ∀ z : ℂ, ‖(B₀ : ℂ) ^ (-(e z))‖ = B₀ ^ (-(e z).re) := by
    intro z
    rw [𝒪                                   hB₀_pos, neg_re]
  have hnorm_exp : ∀ z : ℂ, ‖𝒩           ((z - z₀) ^ 2)‖ =
      𝒢        ((z.re - z₀.re) ^ 2 - (z.im - t₀) ^ 2) := by
    intro z
    rw [𝔅               ]
    congr 1
    simp [sq, 𝓐             , sub_re, sub_im, t₀]
  have hnorm_g : ∀ z : ℂ, ‖g z‖ = ‖f z‖ * B₀ ^ (-(e z).re) *
      𝒢        ((z.re - z₀.re) ^ 2 - (z.im - t₀) ^ 2) := by
    intro z
    simp only [g, norm_mul, hnorm_B, hnorm_exp]
  -- Bound on left and right edges of strip: ‖g z‖ ≤ D
  have h_edge_left : ∀ y : ℝ, ‖g (a + I * y)‖ ≤ D := by
    intro y
    rw [hnorm_g]
    have hre : (a + I * y : ℂ).re = a := by simp
    have him : (a + I * y : ℂ).im = y := by simp
    have here : (e (a + I * y)).re = α := by rw [he_re, hre]; simp
    rw [here, hre, him]
    have hsq : (a - z₀.re) ^ 2 ≤ (b - a) ^ 2 := by
      have : |a - z₀.re| ≤ b - a := by rw [abs_le]; constructor <;> linarith
      nlinarith [sq_abs (a - z₀.re)]
    -- 1 + |y| ≤ (1 + |t₀|) * (1 + |y - t₀|)
    have htri : 1 + |y| ≤ B₀ * (1 + |y - t₀|) := by
      have : |y| ≤ |y - t₀| + |t₀| := by
        simpa [sub_add_cancel] using abs_add_le (y - t₀) t₀
      nlinarith [abs_nonneg t₀, abs_nonneg (y - t₀)]
    have hpow : (1 + |y|) ^ α ≤ B₀ ^ α * (1 + |y - t₀|) ^ L := by
      have h1y : 1 ≤ 1 + |y - t₀| := by linarith [abs_nonneg (y - t₀)]
      calc (1 + |y|) ^ α ≤ (B₀ * (1 + |y - t₀|)) ^ α := by gcongr
        _ = B₀ ^ α * (1 + |y - t₀|) ^ α := 𝔊             (by positivity) (by positivity)
        _ ≤ B₀ ^ α * (1 + |y - t₀|) ^ L := by
            exact mul_le_mul_of_nonneg_left
              (𝒯                                h1y (le_max_left α β)) (by positivity)
    calc ‖f (a + I * y)‖ * B₀ ^ (-α) * 𝒢        ((a - z₀.re) ^ 2 - (y - t₀) ^ 2)
        ≤ (M * (1 + |y|) ^ α) * B₀ ^ (-α) * 𝒢        ((b - a) ^ 2 - (y - t₀) ^ 2) := by
          gcongr; exact hleft y
      _ ≤ (M * (B₀ ^ α * (1 + |y - t₀|) ^ L)) * B₀ ^ (-α) *
            (𝒢        ((b - a) ^ 2) * 𝒢        (-((y - t₀) ^ 2))) := by
          rw [← 𝓛           , sub_eq_add_neg]; gcongr
      _ = M * 𝒢        ((b - a) ^ 2) * ((1 + |y - t₀|) ^ L * 𝒢        (-(|y - t₀| ^ 2))) := by
          rw [sq_abs]
          have : B₀ ^ α * B₀ ^ (-α) = 1 := by rw [← 𝔉             hB₀_pos, add_neg_cancel, 𝔘             ]
          calc M * (B₀ ^ α * (1 + |y - t₀|) ^ L) * B₀ ^ (-α) *
                (𝒢        ((b - a) ^ 2) * 𝒢        (-((y - t₀) ^ 2)))
              = M * (B₀ ^ α * B₀ ^ (-α)) * 𝒢        ((b - a) ^ 2) *
                  ((1 + |y - t₀|) ^ L * 𝒢        (-((y - t₀) ^ 2))) := by ring
            _ = _ := by rw [this, mul_one]
      _ ≤ M * 𝒢        ((b - a) ^ 2) * 𝒢        (L ^ 2 / 4) := by
          gcongr; exact hgauss |y - t₀| (abs_nonneg _)
      _ ≤ D := le_max_right _ _
  have h_edge_right : ∀ y : ℝ, ‖g (b + I * y)‖ ≤ D := by
    intro y
    rw [hnorm_g]
    have hre : (b + I * y : ℂ).re = b := by simp
    have him : (b + I * y : ℂ).im = y := by simp
    have here : (e (b + I * y)).re = β := by
      rw [he_re, hre, div_self (sub_ne_zero.mpr hab.ne')]; ring
    rw [here, hre, him]
    have hsq : (b - z₀.re) ^ 2 ≤ (b - a) ^ 2 := by
      have : |b - z₀.re| ≤ b - a := by rw [abs_le]; constructor <;> linarith
      nlinarith [sq_abs (b - z₀.re)]
    have htri : 1 + |y| ≤ B₀ * (1 + |y - t₀|) := by
      have : |y| ≤ |y - t₀| + |t₀| := by
        simpa [sub_add_cancel] using abs_add_le (y - t₀) t₀
      nlinarith [abs_nonneg t₀, abs_nonneg (y - t₀)]
    have hpow : (1 + |y|) ^ β ≤ B₀ ^ β * (1 + |y - t₀|) ^ L := by
      have h1y : 1 ≤ 1 + |y - t₀| := by linarith [abs_nonneg (y - t₀)]
      calc (1 + |y|) ^ β ≤ (B₀ * (1 + |y - t₀|)) ^ β := by gcongr
        _ = B₀ ^ β * (1 + |y - t₀|) ^ β := 𝔊             (by positivity) (by positivity)
        _ ≤ B₀ ^ β * (1 + |y - t₀|) ^ L := by
            exact mul_le_mul_of_nonneg_left
              (𝒯                                h1y (le_max_right α β)) (by positivity)
    calc ‖f (b + I * y)‖ * B₀ ^ (-β) * 𝒢        ((b - z₀.re) ^ 2 - (y - t₀) ^ 2)
        ≤ (M * (1 + |y|) ^ β) * B₀ ^ (-β) * 𝒢        ((b - a) ^ 2 - (y - t₀) ^ 2) := by
          gcongr; exact hright y
      _ ≤ (M * (B₀ ^ β * (1 + |y - t₀|) ^ L)) * B₀ ^ (-β) *
            (𝒢        ((b - a) ^ 2) * 𝒢        (-((y - t₀) ^ 2))) := by
          rw [← 𝓛           , sub_eq_add_neg]; gcongr
      _ = M * 𝒢        ((b - a) ^ 2) * ((1 + |y - t₀|) ^ L * 𝒢        (-(|y - t₀| ^ 2))) := by
          rw [sq_abs]
          have : B₀ ^ β * B₀ ^ (-β) = 1 := by rw [← 𝔉             hB₀_pos, add_neg_cancel, 𝔘             ]
          calc M * (B₀ ^ β * (1 + |y - t₀|) ^ L) * B₀ ^ (-β) *
                (𝒢        ((b - a) ^ 2) * 𝒢        (-((y - t₀) ^ 2)))
              = M * (B₀ ^ β * B₀ ^ (-β)) * 𝒢        ((b - a) ^ 2) *
                  ((1 + |y - t₀|) ^ L * 𝒢        (-((y - t₀) ^ 2))) := by ring
            _ = _ := by rw [this, mul_one]
      _ ≤ M * 𝒢        ((b - a) ^ 2) * 𝒢        (L ^ 2 / 4) := by
          gcongr; exact hgauss |y - t₀| (abs_nonneg _)
      _ ≤ D := le_max_right _ _
  -- Choose Y > |t₀| large enough that on im = ±Y, ‖g z‖ ≤ D
  have h_top_bot : ∃ Y : ℝ, |t₀| + 1 ≤ Y ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| = Y → ‖g z‖ ≤ D := by
    -- On the strip, -(e z).re ≤ 0 so B₀ ^ (-(e z).re) ≤ 1
    -- ‖g z‖ ≤ C * exp(K * Y + (b - a)^2 - (Y - |t₀|)^2) → 0 as Y → ∞
    have hlim : Tendsto (fun Y : ℝ => C * 𝒢        (K * Y + (b - a) ^ 2 - (Y - |t₀|) ^ 2)) atTop (𝓝 0) := by
      have harg : Tendsto (fun Y : ℝ => K * Y + (b - a) ^ 2 - (Y - |t₀|) ^ 2) atTop atBot := by
        have : (fun Y : ℝ => K * Y + (b - a) ^ 2 - (Y - |t₀|) ^ 2) =
            (fun Y : ℝ => -(Y * (Y - (K + 2 * |t₀|))) + ((b - a) ^ 2 - |t₀| ^ 2)) := by
          ext Y; ring
        rw [this]
        have h1 : Tendsto (fun Y : ℝ => Y * (Y - (K + 2 * |t₀|))) atTop atTop :=
          Tendsto.atTop_mul_atTop₀ tendsto_id (tendsto_id.atTop_add tendsto_const_nhds)
        have h2 : Tendsto (fun Y : ℝ => -(Y * (Y - (K + 2 * |t₀|)))) atTop atBot :=
          tendsto_neg_atTop_atBot.comp h1
        exact h2.atBot_add tendsto_const_nhds
      simpa using (ĝ.comp                      harg).const_mul C
    have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨Y₀, hY₀⟩ := (Metric.tendsto_atTop.mp hlim) D hD_pos
    refine ⟨max (|t₀| + 1) Y₀, le_max_left _ _, ?_⟩
    intro z haz hbz him
    set Y := max (|t₀| + 1) Y₀
    have hY_ge : Y₀ ≤ Y := le_max_right _ _
    have hY_pos : 0 ≤ Y := by linarith [abs_nonneg t₀, le_max_left (|t₀| + 1) Y₀]
    rw [hnorm_g]
    have here_nonneg : 0 ≤ (e z).re := by
      rw [he_re]
      have hθ0 : 0 ≤ (z.re - a) / (b - a) := div_nonneg (by linarith) (by linarith)
      have hθ1 : (z.re - a) / (b - a) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
    have hB_le : B₀ ^ (-(e z).re) ≤ 1 := by
      rw [𝓜             hB₀_pos.le]
      exact inv_le_one_of_one_le₀ (𝓑                hB₀ here_nonneg)
    have hsq_re : (z.re - z₀.re) ^ 2 ≤ (b - a) ^ 2 := by
      have : |z.re - z₀.re| ≤ b - a := by rw [abs_le]; constructor <;> linarith
      nlinarith [sq_abs (z.re - z₀.re)]
    have hsq_im : (Y - |t₀|) ^ 2 ≤ (z.im - t₀) ^ 2 := by
      have h1 : Y - |t₀| ≤ |z.im - t₀| := by
        calc Y - |t₀| = |z.im| - |t₀| := by rw [him]
          _ ≤ |z.im - t₀| := abs_sub_abs_le_abs_sub _ _
      have h2 : 0 ≤ Y - |t₀| := by linarith [le_max_left (|t₀| + 1) Y₀]
      nlinarith [sq_abs (z.im - t₀)]
    calc ‖f z‖ * B₀ ^ (-(e z).re) * 𝒢        ((z.re - z₀.re) ^ 2 - (z.im - t₀) ^ 2)
        ≤ (C * 𝒢        (K * |z.im|)) * 1 * 𝒢        ((b - a) ^ 2 - (Y - |t₀|) ^ 2) := by
          gcongr
          exact hstrip z haz hbz
      _ = C * 𝒢        (K * Y + (b - a) ^ 2 - (Y - |t₀|) ^ 2) := by
          rw [him, mul_one, mul_assoc, ← 𝓛           ]; congr 2; ring
      _ ≤ D := by
          have := hY₀ Y hY_ge
          rw [Ĭ           , sub_zero, abs_of_nonneg (by positivity)] at this
          exact this.le
  obtain ⟨Y, hY_gt, hY_bound⟩ := h_top_bot
  -- Apply maximum modulus principle on the open rectangle U = (a, b) × (-Y, Y)
  let U : Set ℂ := {z : ℂ | a < z.re ∧ z.re < b ∧ -Y < z.im ∧ z.im < Y}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const 𝓘                    ).inter <|
    (isOpen_lt 𝓘                     continuous_const).inter <|
    (isOpen_lt continuous_const 𝔄                    ).inter
      (isOpen_lt 𝔄                     continuous_const)
  have hU_cl : closure U ⊆ {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ -Y ≤ z.im ∧ z.im ≤ Y} := by
    apply closure_minimal
    · intro z ⟨h1, h2, h3, h4⟩; exact ⟨h1.le, h2.le, h3.le, h4.le⟩
    · exact (isClosed_le continuous_const 𝓘                    ).inter <|
        (isClosed_le 𝓘                     continuous_const).inter <|
        (isClosed_le continuous_const 𝔄                    ).inter
          (isClosed_le 𝔄                     continuous_const)
  have hU_bdd : Bornology.IsBounded U := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨|a| + |b| + Y + 1, fun z ⟨h1, h2, h3, h4⟩ => ?_⟩
    simp only [mem_closedBall, dist_zero_right]
    calc ‖z‖ ≤ |z.re| + |z.im| := 𝓢                                 z
      _ ≤ (|a| + |b|) + Y := by
          have hre : |z.re| ≤ |a| + |b| := by
            rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self a, neg_abs_le b, le_abs_self b]
          have him : |z.im| ≤ Y := abs_le.mpr ⟨h3.le, h4.le⟩
          linarith
      _ ≤ |a| + |b| + Y + 1 := by linarith
  have hgz₀_le : ‖g z₀‖ ≤ D := by
    rcases eq_or_lt_of_le ha₀ with ha_eq | ha₀'
    · have : z₀ = a + I * z₀.im := by apply 𝒿           <;> simp [ha_eq]
      rw [this]; exact h_edge_left z₀.im
    rcases eq_or_lt_of_le hb₀ with hb_eq | hb₀'
    · have : z₀ = b + I * z₀.im := by apply 𝒿           <;> simp [hb_eq]
      rw [this]; exact h_edge_right z₀.im
    have hz₀_mem : z₀ ∈ closure U := subset_closure ⟨ha₀', hb₀', by linarith [neg_abs_le t₀], by linarith [le_abs_self t₀]⟩
    have hg_diff : DifferentiableOn ℂ g {z : ℂ | a ≤ z.re ∧ z.re ≤ b} := by
      have he_diff : Differentiable ℂ e := by
        intro z; simp only [e]; fun_prop
      have hB_diff : Differentiable ℂ (fun z => (B₀ : ℂ) ^ (-(e z))) := by
        intro z
        exact (hasDerivAt_const z (B₀ : ℂ)).cpow (he_diff z).neg.hasDerivAt
          (Or.inl (by exact_mod_cast hB₀_pos)) |>.differentiableAt
      have hexp_diff : Differentiable ℂ (fun z => 𝒩           ((z - z₀) ^ 2)) := by
        intro z; fun_prop
      exact (hf.mul hB_diff.differentiableOn).mul hexp_diff.differentiableOn
    have hg_diff_cl : DiffContOnCl ℂ g U :=
      ⟨(hg_diff.mono fun z hz => ⟨hz.1.le, hz.2.1.le⟩),
       (hg_diff.continuousOn.mono fun z hz => ⟨(hU_cl hz).1, (hU_cl hz).2.1⟩)⟩
    refine 𝔚                                              hU_bdd hg_diff_cl (fun z hz => ?_) hz₀_mem
    have hcl := hU_cl hz.1
    have hnot : ¬ (a < z.re ∧ z.re < b ∧ -Y < z.im ∧ z.im < Y) := by
      intro hmem; exact hz.2 (hU_open.interior_eq.symm ▸ hmem)
    by_cases h1 : z.re = a
    · have : z = a + I * z.im := by apply 𝒿           <;> simp [h1]
      rw [this]; exact h_edge_left z.im
    by_cases h2 : z.re = b
    · have : z = b + I * z.im := by apply 𝒿           <;> simp [h2]
      rw [this]; exact h_edge_right z.im
    have h1' : a < z.re := lt_of_le_of_ne hcl.1 (Ne.symm h1)
    have h2' : z.re < b := lt_of_le_of_ne hcl.2.1 h2
    have h34 : z.im = -Y ∨ z.im = Y := by
      by_contra hc
      push Not at hc
      exact hnot ⟨h1', h2', lt_of_le_of_ne hcl.2.2.1 (Ne.symm hc.1), lt_of_le_of_ne hcl.2.2.2 hc.2⟩
    have himY : |z.im| = Y := by
      rcases h34 with h | h <;> rw [h]
      · rw [abs_neg, abs_of_nonneg (by linarith [abs_nonneg t₀])]
      · rw [abs_of_nonneg (by linarith [abs_nonneg t₀])]
    exact hY_bound z hcl.1 hcl.2.1 himY
  -- Unpack ‖g z₀‖ ≤ D
  rw [hnorm_g] at hgz₀_le
  simp only [t₀, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    𝔎            , mul_one] at hgz₀_le
  rw [he_re] at hgz₀_le
  have hmul := mul_le_mul_of_nonneg_right hgz₀_le
    (𝔾                hB₀_pos.le ((1 - (z₀.re - a) / (b - a)) * α + (z₀.re - a) / (b - a) * β))
  rw [mul_assoc, ← 𝔉             hB₀_pos, neg_add_cancel, 𝔘             , mul_one] at hmul
  exact hmul



/-! ## Section 3: Euler-Maclaurin bound for `riemannZeta₁` on `Re(s) ≥ δ > 0` -/

noncomputable def emTerm (n : ℕ) (s : ℂ) : ℂ :=
  ∫ x in (n : ℝ)..(n + 1 : ℝ), ((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))

lemma emTerm_eq {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    emTerm n s = (((n + 1 : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) - (n + 1 : ℂ) ^ (-s)) / s := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  let F : ℝ → ℂ := fun x =>
    ((x : ℂ) ^ (1 - s) / (1 - s) - ((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-s)) / s
  have hF : ∀ x ∈ uIcc (n : ℝ) (n + 1 : ℝ),
      HasDerivAt F (((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) x := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (by exact_mod_cast hn) hx.1
    have hx_slit : (x : ℂ) ∈ slitPlane := Or.inl (by exact_mod_cast hx_pos)
    have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := 𝖕.hasDerivAt                
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s)) ((1 - s) * (x : ℂ) ^ (1 - s - 1)) x := by
      have hc := ((hasDerivAt_id (x : ℂ)).cpow_const (c := 1 - s) hx_slit).comp_ofReal
      simpa using hc
    have h1' : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := by
      have hdiv := h1.div_const (1 - s)
      have hsimp : (1 - s) * (x : ℂ) ^ (1 - s - 1) / (1 - s) = (x : ℂ) ^ (-s) := by
        rw [show (1 - s - 1 : ℂ) = -s by ring, mul_div_cancel_left₀ _ h1s]
      rwa [hsimp] at hdiv
    have h2 : HasDerivAt (fun t : ℝ => ((t - n : ℝ) : ℂ)) 1 x := by
      have : (fun t : ℝ => ((t - n : ℝ) : ℂ)) = fun t : ℝ => (t : ℂ) - (n : ℂ) := by
        ext t; push_cast; rfl
      rw [this]
      simpa using hof.sub_const (n : ℂ)
    have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x := by
      have hc := ((hasDerivAt_id (x : ℂ)).cpow_const (c := -s) hx_slit).comp_ofReal
      simpa using hc
    have h23 : HasDerivAt (fun t : ℝ => ((t - n : ℝ) : ℂ) * (t : ℂ) ^ (-s))
        (1 * (x : ℂ) ^ (-s) + ((x - n : ℝ) : ℂ) * ((-s) * (x : ℂ) ^ (-s - 1))) x :=
      h2.mul h3
    have hfinal := (h1'.sub h23).div_const s
    have hsimp2 : ((x : ℂ) ^ (-s) - (1 * (x : ℂ) ^ (-s) + ((x - n : ℝ) : ℂ) * (-s * (x : ℂ) ^ (-s - 1)))) / s =
        ((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
      rw [show (-s - 1 : ℂ) = -(s + 1) by ring]
      field_simp [hs0]
      ring
    rwa [hsimp2] at hfinal
  have hint : IntervalIntegrable (fun x : ℝ => ((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) volume n (n + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    refine ContinuousOn.integrableOn_Icc fun x hx => ?_
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (by exact_mod_cast hn) hx.1
    have h1 : ContinuousAt (fun t : ℝ => ((t - n : ℝ) : ℂ)) x := by fun_prop
    have h2 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) x :=
      (continuousAt_cpow_const (Or.inl (by exact_mod_cast hx_pos))).comp 𝒶.continuousAt                        
    exact (h1.mul h2).continuousWithinAt
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  rw [emTerm, heq]
  simp only [F]
  have hcast : ((n + 1 : ℝ) : ℂ) = (n + 1 : ℂ) := by push_cast; rfl
  have hcastn : (((n : ℝ) : ℂ)) = (n : ℂ) := by push_cast; rfl
  rw [hcast, hcastn]
  simp only [sub_self, 𝓩                  , zero_mul, sub_zero,
    show ((n + 1 - (n : ℝ) : ℝ) : ℂ) = 1 by push_cast; ring, one_mul]
  field_simp [hs0, h1s]
  ring

lemma norm_emTerm_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    ‖emTerm n s‖ ≤ (n : ℝ) ^ (-(s.re + 1)) := by
  rw [emTerm]
  have hle : ∀ x ∈ uIoc (n : ℝ) (n + 1 : ℝ),
      ‖((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ ≤ (n : ℝ) ^ (-(s.re + 1)) := by
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hx_pos : (0 : ℝ) < x := lt_trans hn_pos hx.1
    rw [norm_mul, 𝒱                , 𝓏                   (by linarith [hx.1]),
      𝒪                                   hx_pos, neg_re, add_re, one_re]
    calc (x - n) * x ^ (-(s.re + 1))
        ≤ 1 * x ^ (-(s.re + 1)) := by
          gcongr; linarith [hx.2]
      _ = x ^ (-(s.re + 1)) := one_mul _
      _ ≤ (n : ℝ) ^ (-(s.re + 1)) := by
          rw [𝓜             hx_pos.le, 𝓜             hn_pos.le]
          exact inv_anti₀ (𝕤                    hn_pos _)
            (𝔛                 hn_pos.le hx.1.le (by linarith))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hle
  simpa [show |(n + 1 : ℝ) - n| = 1 by norm_num] using h

lemma riemannZeta₁_eq_emTerm_tsum {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta₁ s = s - s * (s - 1) * ∑' n : ℕ, emTerm (n + 1) s := by
  -- First prove for 1 < s.re
  have hgt1 : ∀ z : ℂ, 1 < z.re →
      riemannZeta₁ z = z - z * (z - 1) * ∑' n : ℕ, emTerm (n + 1) z := by
    intro z hz
    have hz0 : z ≠ 0 := fun h => by subst h; simp at hz; linarith
    have hz1 : z ≠ 1 := fun h => by subst h; simp at hz
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have hsum_em : Summable (fun n : ℕ => emTerm (n + 1) z) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => ((n + 1 : ℝ) ^ (-(z.re + 1)))) ?_ ?_
      · have := (𝓸.mpr                          (show 1 < z.re + 1 by linarith)).comp_injective
          𝓳                 
        refine this.congr fun n => ?_
        simp only [𝔏                  , 𝓯                  , 𝔓           , 𝔤           ,
          𝓜             (by positivity : (0 : ℝ) ≤ n + 1)]
      · intro n; exact_mod_cast norm_emTerm_le (𝓰                (𝔐           n)) (by linarith)
    -- Partial sums telescope
    have hpart : ∀ N : ℕ, ∑ n ∈ 𝓥            N, emTerm (n + 1) z =
        ((((N + 1 : ℂ) ^ (1 - z) - 1) / (1 - z)) - ∑ n ∈ 𝓥            N, ((n + 2 : ℂ) ^ (-z))) / z := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [𝔣                    , ih, emTerm_eq (𝓰                (𝔐           N)) hz0 hz1,
          𝔣                    ]
        push_cast
        ring
    have hpow_lim : Tendsto (fun N : ℕ => ((N + 1 : ℂ) ^ (1 - z))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hre : (1 - z).re < 0 := by simp [sub_re]; linarith
      have : (fun N : ℕ => ‖((N + 1 : ℂ) ^ (1 - z))‖) = fun N : ℕ => ((N + 1 : ℝ) ^ (1 - z).re) := by
        ext N
        have hpos : (0 : ℝ) < N + 1 := by positivity
        simpa using 𝒪                                   hpos (1 - z)
      rw [this]
      have hadd : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
      exact ((tendsto_rpow_neg_atTop (neg_pos.mpr hre)).comp hadd).congr fun N => by simp
    have hzeta_sum : HasSum (fun n : ℕ => ((n + 2 : ℂ) ^ (-z))) (riemannZeta z - 1) := by
      have h1 : HasSum (fun n : ℕ => 1 / (n + 1 : ℂ) ^ z) (riemannZeta z) := by
        rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
        have hs' : Summable (fun n : ℕ => 1 / (n : ℂ) ^ z) := by
          rwa [𝔯                                ]
        have hs'' : Summable (fun n : ℕ => 1 / (n + 1 : ℂ) ^ z) :=
          (hs'.comp_injective 𝓳                 ).congr fun n => by simp [𝓯                  ]
        exact hs''.hasSum
      have h2 := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => 1 / (n + 1 : ℂ) ^ z)).mpr h1
      simpa [Ċ                   , 𝕬               , one_div, add_assoc, one_add_one_eq_two] using h2
    have hlim1 : Tendsto (fun N : ℕ => ∑ n ∈ 𝓥            N, emTerm (n + 1) z) atTop
        (𝓝 (∑' n : ℕ, emTerm (n + 1) z)) := hsum_em.hasSum.tendsto_sum_nat
    have hlim2 : Tendsto (fun N : ℕ =>
        ((((N + 1 : ℂ) ^ (1 - z) - 1) / (1 - z)) - ∑ n ∈ 𝓥            N, ((n + 2 : ℂ) ^ (-z))) / z)
        atTop (𝓝 (((((0 : ℂ) - 1) / (1 - z)) - (riemannZeta z - 1)) / z)) :=
      (((hpow_lim.sub_const 1).div_const (1 - z)).sub hzeta_sum.tendsto_sum_nat).div_const z
    have heq := tendsto_nhds_unique hlim1 (hlim2.congr (fun N => (hpart N).symm))
    rw [heq]
    have hrz : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1, mul_inv_cancel_left₀ (sub_ne_zero.mpr hz1)]
    rw [hrz]
    field_simp [hz0, h1z, sub_ne_zero.mpr hz1]
    ring
  -- Extend from 1 < z.re to {z | 0 < z.re ∧ z ≠ 1} by identity theorem!
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const 𝓘                    ).inter isOpen_ne
  have hU_conn : IsPreconnected U := by
    have hU_pc : IsPathConnected U := by
      refine ⟨(2 : ℂ), ⟨by norm_num, by norm_num⟩, ?_⟩
      intro z hz
      by_cases him : z.im = 0
      · have h1 : JoinedIn U (2 : ℂ) (2 + I) := by
          refine JoinedIn.of_segment_subset ?_
          rintro w ⟨a, b, ha, hb, hab, rfl⟩
          refine ⟨?_, ?_⟩
          · simp [𝒻             , 𝓹              ]; linarith
          · intro h
            have := congrArg 𝒳          h
            simp [𝒻             , 𝓹              ] at this
            linarith
        have h2 : JoinedIn U (2 + I) (z.re + I) := by
          refine JoinedIn.of_segment_subset ?_
          rintro w ⟨a, b, ha, hb, hab, rfl⟩
          refine ⟨?_, ?_⟩
          · simp [𝒻             ]; rcases eq_or_lt_of_le hb with rfl | hb' <;> nlinarith [hz.1]
          · intro h
            have := congrArg 𝓺          h
            simp [𝓀             ] at this
            linarith
        have h3 : JoinedIn U (z.re + I) z := by
          refine JoinedIn.of_segment_subset ?_
          rintro w ⟨a, b, ha, hb, hab, rfl⟩
          refine ⟨?_, ?_⟩
          · simp [𝒻             , 𝓹              ]; nlinarith [hz.1]
          · intro h
            have hre := congrArg 𝒳          h
            have him' := congrArg 𝓺          h
            simp [𝒻             , 𝓹              , 𝓀             , 𝖌              , him] at hre him'
            have hzr : z.re = 1 := by nlinarith
            exact hz.2 (𝒿           hzr him)
        exact (h1.trans h2).trans h3
      · have h1 : JoinedIn U (2 : ℂ) (2 + I * z.im) := by
          refine JoinedIn.of_segment_subset ?_
          rintro w ⟨a, b, ha, hb, hab, rfl⟩
          refine ⟨?_, ?_⟩
          · simp [𝒻             , 𝓹              ]; linarith
          · intro h
            have := congrArg 𝒳          h
            simp [𝒻             , 𝓹              ] at this
            linarith
        have h2 : JoinedIn U (2 + I * z.im) z := by
          refine JoinedIn.of_segment_subset ?_
          rintro w ⟨a, b, ha, hb, hab, rfl⟩
          refine ⟨?_, ?_⟩
          · simp [𝒻             ]; rcases eq_or_lt_of_le hb with rfl | hb' <;> nlinarith [hz.1]
          · intro h
            have := congrArg 𝓺          h
            simp [𝓀             ] at this
            exact him (by nlinarith)
        exact h1.trans h2
    exact hU_pc.isConnected.isPreconnected
  have hRHS_diff : DifferentiableOn ℂ (fun z => z - z * (z - 1) * ∑' n : ℕ, emTerm (n + 1) z) U := by
    -- Show DifferentiableAt at each z₀ ∈ U by taking δ = z₀.re / 2
    intro z₀ hz₀
    apply DifferentiableAt.differentiableWithinAt
    set δ := z₀.re / 2
    have hδ : 0 < δ := half_pos hz₀.1
    let V : Set ℂ := {z : ℂ | δ < z.re ∧ z ≠ 1}
    have hV_open : IsOpen V := (isOpen_lt continuous_const 𝓘                    ).inter isOpen_ne
    have hz₀_V : z₀ ∈ V := ⟨by simp only [δ]; linarith [hz₀.1], hz₀.2⟩
    have htsum_diff : DifferentiableOn ℂ (fun z => ∑' n : ℕ, emTerm (n + 1) z) V := by
      refine differentiableOn_tsum_of_summable_norm (u := fun n : ℕ => ((n + 1 : ℝ) ^ (-(δ + 1)))) ?_ ?_ hV_open ?_
      · have := (𝓸.mpr                          (show 1 < δ + 1 by linarith)).comp_injective
          𝓳                 
        refine this.congr fun n => ?_
        simp only [𝔏                  , 𝓯                  , 𝔓           , 𝔤           ,
          𝓜             (by positivity : (0 : ℝ) ≤ n + 1)]
      · intro n
        refine DifferentiableOn.congr (f := fun z =>
            (((n + 2 : ℂ) ^ (1 - z) - (n + 1 : ℂ) ^ (1 - z)) / (1 - z) - (n + 2 : ℂ) ^ (-z)) / z) ?_ ?_
        · intro z hz
          have hz0 : z ≠ 0 := fun h => by subst h; simp [V] at hz; linarith
          have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.2.symm
          have h1 : DifferentiableAt ℂ (fun w => (n + 2 : ℂ) ^ (1 - w)) z :=
            (hasDerivAt_const z (n + 2 : ℂ)).cpow ((hasDerivAt_const z 1).sub (hasDerivAt_id z))
              (Or.inl (by norm_cast; positivity)) |>.differentiableAt
          have h2 : DifferentiableAt ℂ (fun w => (n + 1 : ℂ) ^ (1 - w)) z :=
            (hasDerivAt_const z (n + 1 : ℂ)).cpow ((hasDerivAt_const z 1).sub (hasDerivAt_id z))
              (Or.inl (by norm_cast; positivity)) |>.differentiableAt
          have h3 : DifferentiableAt ℂ (fun w => (n + 2 : ℂ) ^ (-w)) z :=
            (hasDerivAt_const z (n + 2 : ℂ)).cpow (hasDerivAt_id z).neg
              (Or.inl (by norm_cast; positivity)) |>.differentiableAt
          exact (((h1.sub h2).div ((differentiableAt_const 1).sub differentiableAt_id) h1z).sub h3).div
            differentiableAt_id hz0 |>.differentiableWithinAt
        · intro z hz
          have hz0 : z ≠ 0 := fun h => by subst h; simp [V] at hz; linarith
          rw [emTerm_eq (𝓰                (𝔐           n)) hz0 hz.2]
          push_cast; ring_nf
      · intro n z hz
        calc ‖emTerm (n + 1) z‖
            ≤ ((n + 1 : ℕ) : ℝ) ^ (-(z.re + 1)) :=
              norm_emTerm_le (𝓰                (𝔐           n)) (lt_trans hδ hz.1)
          _ = ((n + 1 : ℝ)) ^ (-(z.re + 1)) := by push_cast; rfl
          _ ≤ ((n + 1 : ℝ)) ^ (-(δ + 1)) := by
              have h1 : (1 : ℝ) ≤ n + 1 := by linarith [𝓍               (α := ℝ) n]
              exact 𝒯                                h1 (by linarith [hz.1])
    have hd := (htsum_diff z₀ hz₀_V).differentiableAt (hV_open.mem_nhds hz₀_V)
    exact differentiableAt_id.sub ((differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))).mul hd)
  have heq : EqOn riemannZeta₁ (fun z => z - z * (z - 1) * ∑' n : ℕ, emTerm (n + 1) z) U := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU_open)
      (hRHS_diff.analyticOnNhd hU_open) hU_conn (z₀ := (2 : ℂ)) ⟨by norm_num, by norm_num⟩ ?_
    refine eventuallyEq_of_mem ((isOpen_lt continuous_const 𝓘                    ).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)) ?_
    intro z hz
    exact hgt1 z hz
  exact heq ⟨hs, hs1⟩

lemma norm_riemannZeta₁_le_of_pos_re {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ s : ℂ, δ ≤ s.re → ‖riemannZeta₁ s‖ ≤ C * (1 + ‖s‖) ^ 2 := by
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-(δ + 1)))) := by
    have := (𝓸.mpr                          (show 1 < δ + 1 by linarith)).comp_injective 𝓳                 
    refine this.congr fun n => ?_
    simp only [𝔏                  , 𝓯                  , 𝔓           , 𝔤           ,
      𝓜             (by positivity : (0 : ℝ) ≤ n + 1)]
  set S := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(δ + 1)))
  have hS : 0 ≤ S := tsum_nonneg fun n => by positivity
  refine ⟨1 + S, by linarith, ?_⟩
  intro s hs
  rcases eq_or_ne s 1 with rfl | hs1
  · simp only [riemannZeta₁_one, norm_one]
    have : (1 : ℝ) ≤ (1 + 1) ^ 2 := by norm_num
    nlinarith
  · rw [riemannZeta₁_eq_emTerm_tsum (lt_of_lt_of_le hδ hs) hs1]
    have htsum_norm : ‖∑' n : ℕ, emTerm (n + 1) s‖ ≤ S := by
      calc ‖∑' n : ℕ, emTerm (n + 1) s‖
          ≤ ∑' n : ℕ, ‖emTerm (n + 1) s‖ := norm_tsum_le_tsum_norm <|
            hsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
              calc ‖emTerm (n + 1) s‖ ≤ ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) :=
                    norm_emTerm_le (𝓰                (𝔐           n)) (lt_of_lt_of_le hδ hs)
                _ = ((n + 1 : ℝ)) ^ (-(s.re + 1)) := by push_cast; rfl
                _ ≤ ((n + 1 : ℝ)) ^ (-(δ + 1)) :=
                    𝒯                                (by linarith [𝓍               (α := ℝ) n]) (by linarith)
        _ ≤ S := Summable.tsum_le_tsum (fun n => by
              calc ‖emTerm (n + 1) s‖ ≤ ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) :=
                    norm_emTerm_le (𝓰                (𝔐           n)) (lt_of_lt_of_le hδ hs)
                _ = ((n + 1 : ℝ)) ^ (-(s.re + 1)) := by push_cast; rfl
                _ ≤ ((n + 1 : ℝ)) ^ (-(δ + 1)) :=
                    𝒯                                (by linarith [𝓍               (α := ℝ) n]) (by linarith))
            (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
              calc ‖emTerm (n + 1) s‖ ≤ ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) :=
                    norm_emTerm_le (𝓰                (𝔐           n)) (lt_of_lt_of_le hδ hs)
                _ = ((n + 1 : ℝ)) ^ (-(s.re + 1)) := by push_cast; rfl
                _ ≤ ((n + 1 : ℝ)) ^ (-(δ + 1)) :=
                    𝒯                                (by linarith [𝓍               (α := ℝ) n]) (by linarith))
            hsum
    have hs1_le : ‖s - 1‖ ≤ 1 + ‖s‖ := by
      calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le s 1
        _ = 1 + ‖s‖ := by rw [norm_one, add_comm]
    calc ‖s - s * (s - 1) * ∑' n : ℕ, emTerm (n + 1) s‖
        ≤ ‖s‖ + ‖s * (s - 1) * ∑' n : ℕ, emTerm (n + 1) s‖ := norm_sub_le _ _
      _ = ‖s‖ + ‖s‖ * ‖s - 1‖ * ‖∑' n : ℕ, emTerm (n + 1) s‖ := by rw [norm_mul, norm_mul]
      _ ≤ (1 + ‖s‖) ^ 2 + (1 + ‖s‖) * (1 + ‖s‖) * S := by
          have h1 : ‖s‖ ≤ (1 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]
          have h2 : ‖s‖ * ‖s - 1‖ * ‖∑' n : ℕ, emTerm (n + 1) s‖ ≤ (1 + ‖s‖) * (1 + ‖s‖) * S := by
            gcongr; linarith [norm_nonneg s]
          linarith
      _ = (1 + S) * (1 + ‖s‖) ^ 2 := by ring




/-! ## Section 4: Bounds on `Gamma z * cos (π * z / 2)`, `riemannZeta`, `riemannZeta₁`, `riemannZeta₀` -/

noncomputable def H_gamma (z : ℂ) : ℂ := 𝒞             z * 𝓈           (Real.pi * z / 2)

lemma differentiableOn_H_gamma {a b : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ H_gamma {z : ℂ | a ≤ z.re ∧ z.re ≤ b} := by
  intro z hz
  have hG : DifferentiableAt ℂ 𝒞             z := by
    refine 𝖛                              z ?_
    intro m hm
    have := congrArg 𝒳          hm
    simp at this
    linarith [hz.1, 𝓍               (α := ℝ) m]
  have hC : DifferentiableAt ℂ (fun w : ℂ => 𝓈           (Real.pi * w / 2)) z := by fun_prop
  exact (hG.mul hC).differentiableWithinAt

lemma norm_H_gamma_strip_exp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖H_gamma z‖ ≤ C * 𝒢        (Real.pi / 2 * |z.im|) := by
  -- Real.Gamma is continuous on [a, b], hence bounded
  have hcont : ContinuousOn 𝒾          (Icc a b) := by
    intro x hx
    refine (ĭ                           ?_).continuousAt.continuousWithinAt
    intro m hm
    linarith [hx.1, 𝓍               (α := ℝ) m]
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.subset_closedBall 0
  refine ⟨max 1 M, by positivity, fun z haz hbz => ?_⟩
  rw [H_gamma, norm_mul]
  have hG : ‖𝒞             z‖ ≤ max 1 M := by
    calc ‖𝒞             z‖ ≤ 𝒾          z.re := norm_Gamma_le_real_Gamma (lt_of_lt_of_le ha haz)
      _ ≤ |𝒾          z.re| := le_abs_self _
      _ ≤ M := by
          have := hM (mem_image_of_mem 𝒾          ⟨haz, hbz⟩)
          simpa [mem_closedBall, dist_zero_right] using this
      _ ≤ max 1 M := le_max_right _ _
  have hC : ‖𝓈           (Real.pi * z / 2)‖ ≤ 𝒢        (Real.pi / 2 * |z.im|) := by
    simpa [mul_div_assoc, div_mul_eq_mul_div] using norm_cos_pi_div_two_le z
  exact mul_le_mul hG hC (norm_nonneg _) (by positivity)

lemma norm_H_gamma_five_quarters :
    ∃ C > 0, ∀ t : ℝ, ‖H_gamma ((5 / 4 : ℂ) + I * t)‖ ≤ C * (1 + |t|) ^ (3 / 4 : ℝ) := by
  -- Interpolate on [1, 3/2] with α = 1/2, β = 1
  obtain ⟨C0, hC0, hstrip⟩ := norm_H_gamma_strip_exp (a := 1) (b := 3 / 2) (by norm_num) (by norm_num)
  have hleft : ∀ y : ℝ, ‖H_gamma ((1 : ℝ) + I * y)‖ ≤ (2 * 𝒰         (2 * Real.pi)) * (1 + |y|) ^ (1 / 2 : ℝ) := by
    intro y
    rw [H_gamma, norm_mul]
    have h1 := norm_Gamma_one_add_I_le y
    have h2 := norm_cos_pi_div_two_le ((1 : ℝ) + I * y)
    simp only [𝓀             , 𝒸                , 𝓋             , 𝓓           , 𝓔           ,
      𝒵                , zero_mul, one_mul, add_zero, zero_add] at h2
    calc ‖𝒞             ((1 : ℝ) + I * y)‖ * ‖𝓈           (Real.pi * ((1 : ℝ) + I * y) / 2)‖
        ≤ (𝒰         (2 * Real.pi * (1 + |y|)) * 𝒢        (-(Real.pi * |y| / 2))) *
            𝒢        (Real.pi * |y| / 2) := by
          gcongr; simpa using h1
      _ = 𝒰         (2 * Real.pi * (1 + |y|)) := by
          rw [mul_assoc, ← 𝓛           , neg_add_cancel, 𝔎            , mul_one]
      _ = 𝒰         (2 * Real.pi) * 𝒰         (1 + |y|) := 𝔰             (by positivity) _
      _ ≤ 2 * 𝒰         (2 * Real.pi) * (1 + |y|) ^ (1 / 2 : ℝ) := by
          rw [ğ                 (1 + |y|)]
          have : 0 ≤ 𝒰         (2 * Real.pi) * (1 + |y|) ^ (1 / 2 : ℝ) := by positivity
          linarith
  have hright : ∀ y : ℝ, ‖H_gamma (((3 / 2 : ℝ) : ℂ) + I * y)‖ ≤
      (2 * 𝒰         (2 * Real.pi)) * (1 + |y|) ^ (1 : ℝ) := by
    intro y
    rw [H_gamma, norm_mul]
    have hG : 𝒞             (((3 / 2 : ℝ) : ℂ) + I * y) =
        ((1 / 2 : ℂ) + I * y) * 𝒞             ((1 / 2 : ℂ) + I * y) := by
      have hne : (1 / 2 : ℂ) + I * y ≠ 0 := by
        intro h; have := congrArg 𝒳          h; norm_num at this
      have := 𝔢                     ((1 / 2 : ℂ) + I * y) hne
      convert this using 2
      push_cast; ring
    have hnorm_fac : ‖(1 / 2 : ℂ) + I * y‖ ≤ 1 + |y| := by
      calc ‖(1 / 2 : ℂ) + I * y‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖I * y‖ := norm_add_le _ _
        _ = 1 / 2 + |y| := by simp [norm_mul, 𝒱                ]
        _ ≤ 1 + |y| := by linarith
    have h1 := norm_Gamma_half_add_I_le y
    have h2 := norm_cos_pi_div_two_le (((3 / 2 : ℝ) : ℂ) + I * y)
    simp only [𝓀             , 𝒸                , 𝓋             , 𝓓           , 𝓔           ,
      𝒵                , zero_mul, one_mul, add_zero, zero_add] at h2
    calc ‖𝒞             (((3 / 2 : ℝ) : ℂ) + I * y)‖ * ‖𝓈           (Real.pi * (((3 / 2 : ℝ) : ℂ) + I * y) / 2)‖
        = ‖(1 / 2 : ℂ) + I * y‖ * ‖𝒞             ((1 / 2 : ℂ) + I * y)‖ *
            ‖𝓈           (Real.pi * (((3 / 2 : ℝ) : ℂ) + I * y) / 2)‖ := by rw [hG, norm_mul]
      _ ≤ (1 + |y|) * (𝒰         (2 * Real.pi) * 𝒢        (-(Real.pi * |y| / 2))) *
            𝒢        (Real.pi * |y| / 2) := by gcongr
      _ = 𝒰         (2 * Real.pi) * (1 + |y|) := by
          rw [mul_assoc, mul_assoc, ← 𝓛           , neg_add_cancel, 𝔎            , mul_one]; ring
      _ ≤ 2 * 𝒰         (2 * Real.pi) * (1 + |y|) ^ (1 : ℝ) := by
          rw [𝕒            ]
          have : 0 ≤ 𝒰         (2 * Real.pi) * (1 + |y|) := by positivity
          linarith
  obtain ⟨D, hD, hbound⟩ := vertical_strip_poly_interp (a := 1) (b := 3 / 2)
    (α := 1 / 2) (β := 1) (M := 2 * 𝒰         (2 * Real.pi)) (C := C0) (K := Real.pi / 2)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) hC0.le (by positivity)
    (differentiableOn_H_gamma (by norm_num)) hleft hright hstrip
  refine ⟨D, hD, fun t => ?_⟩
  have hz := hbound ((5 / 4 : ℂ) + I * t) (by norm_num) (by norm_num)
  have hre : ((5 / 4 : ℂ) + I * t).re = 5 / 4 := by norm_num
  have him : ((5 / 4 : ℂ) + I * t).im = t := by simp
  rw [hre, him] at hz
  convert hz using 2
  norm_num

lemma norm_H_gamma_half_to_seven :
    ∃ C > 0, ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 7 → ‖H_gamma z‖ ≤ C * (1 + |z.im|) ^ (7 : ℝ) := by
  obtain ⟨C0, hC0, hstrip⟩ := norm_H_gamma_strip_exp (a := 1 / 2) (b := 7) (by norm_num) (by norm_num)
  have hleft : ∀ y : ℝ, ‖H_gamma (((1 / 2 : ℝ) : ℂ) + I * y)‖ ≤
      (7 ^ 6 * 𝒰         (2 * Real.pi)) * (1 + |y|) ^ (0 : ℝ) := by
    intro y
    rw [H_gamma, norm_mul, 𝔘             , mul_one]
    have h1 := norm_Gamma_half_add_I_le y
    have h2 := norm_cos_pi_div_two_le (((1 / 2 : ℝ) : ℂ) + I * y)
    simp only [𝓀             , 𝒸                , 𝓋             , 𝓓           , 𝓔           ,
      𝒵                , zero_mul, one_mul, add_zero, zero_add] at h2
    calc ‖𝒞             (((1 / 2 : ℝ) : ℂ) + I * y)‖ * ‖𝓈           (Real.pi * (((1 / 2 : ℝ) : ℂ) + I * y) / 2)‖
        ≤ (𝒰         (2 * Real.pi) * 𝒢        (-(Real.pi * |y| / 2))) *
            𝒢        (Real.pi * |y| / 2) := by
          gcongr; simpa using h1
      _ = 𝒰         (2 * Real.pi) := by
          rw [mul_assoc, ← 𝓛           , neg_add_cancel, 𝔎            , mul_one]
      _ ≤ 7 ^ 6 * 𝒰         (2 * Real.pi) := by nlinarith [𝕷                (2 * Real.pi)]
  have hright : ∀ y : ℝ, ‖H_gamma (((7 : ℝ) : ℂ) + I * y)‖ ≤
      (7 ^ 6 * 𝒰         (2 * Real.pi)) * (1 + |y|) ^ (7 : ℝ) := by
    intro y
    -- Gamma (7 + Iy) = (6+Iy)(5+Iy)(4+Iy)(3+Iy)(2+Iy)(1+Iy) Gamma(1+Iy)
    have hstep : ∀ k : ℕ, 1 ≤ k →
        ‖𝒞             ((k + 1 : ℂ) + I * y)‖ ≤ (k + |y|) * ‖𝒞             ((k : ℂ) + I * y)‖ := by
      intro k hk
      have hne : (k : ℂ) + I * y ≠ 0 := by
        intro h; have := congrArg 𝒳          h; simp at this; linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
      have hG := 𝔢                     ((k : ℂ) + I * y) hne
      rw [show (k + 1 : ℂ) + I * y = (k : ℂ) + I * y + 1 by ring, hG, norm_mul]
      gcongr
      calc ‖(k : ℂ) + I * y‖ ≤ ‖(k : ℂ)‖ + ‖I * y‖ := norm_add_le _ _
        _ = k + |y| := by simp [norm_mul, 𝒱                ]
    have hG7 : ‖𝒞             ((7 : ℂ) + I * y)‖ ≤
        (7 * (1 + |y|)) ^ 6 * ‖𝒞             ((1 : ℂ) + I * y)‖ := by
      have h6 := hstep 6 (by omega)
      have h5 := hstep 5 (by omega)
      have h4 := hstep 4 (by omega)
      have h3 := hstep 3 (by omega)
      have h2 := hstep 2 (by omega)
      have h1 := hstep 1 (by omega)
      norm_num at h6 h5 h4 h3 h2 h1
      have hle1 : (1 : ℝ) + |y| ≤ 7 * (1 + |y|) := by linarith [abs_nonneg y]
      have hle2 : (2 : ℝ) + |y| ≤ 7 * (1 + |y|) := by linarith [abs_nonneg y]
      have hle3 : (3 : ℝ) + |y| ≤ 7 * (1 + |y|) := by linarith [abs_nonneg y]
      have hle4 : (4 : ℝ) + |y| ≤ 7 * (1 + |y|) := by linarith [abs_nonneg y]
      have hle5 : (5 : ℝ) + |y| ≤ 7 * (1 + |y|) := by linarith [abs_nonneg y]
      have hle6 : (6 : ℝ) + |y| ≤ 7 * (1 + |y|) := by linarith [abs_nonneg y]
      have hg0 : 0 ≤ ‖𝒞             (1 + I * y)‖ := norm_nonneg _
      have hg1 : ‖𝒞             (2 + I * y)‖ ≤ 7 * (1 + |y|) * ‖𝒞             (1 + I * y)‖ := by
        calc ‖𝒞             (2 + I * y)‖ ≤ (1 + |y|) * ‖𝒞             (1 + I * y)‖ := h1
          _ ≤ 7 * (1 + |y|) * ‖𝒞             (1 + I * y)‖ := by gcongr
      have hg2 : ‖𝒞             (3 + I * y)‖ ≤ (7 * (1 + |y|)) ^ 2 * ‖𝒞             (1 + I * y)‖ := by
        calc ‖𝒞             (3 + I * y)‖ ≤ (2 + |y|) * ‖𝒞             (2 + I * y)‖ := h2
          _ ≤ 7 * (1 + |y|) * (7 * (1 + |y|) * ‖𝒞             (1 + I * y)‖) := by gcongr
          _ = (7 * (1 + |y|)) ^ 2 * ‖𝒞             (1 + I * y)‖ := by ring
      have hg3 : ‖𝒞             (4 + I * y)‖ ≤ (7 * (1 + |y|)) ^ 3 * ‖𝒞             (1 + I * y)‖ := by
        calc ‖𝒞             (4 + I * y)‖ ≤ (3 + |y|) * ‖𝒞             (3 + I * y)‖ := h3
          _ ≤ 7 * (1 + |y|) * ((7 * (1 + |y|)) ^ 2 * ‖𝒞             (1 + I * y)‖) := by gcongr
          _ = (7 * (1 + |y|)) ^ 3 * ‖𝒞             (1 + I * y)‖ := by ring
      have hg4 : ‖𝒞             (5 + I * y)‖ ≤ (7 * (1 + |y|)) ^ 4 * ‖𝒞             (1 + I * y)‖ := by
        calc ‖𝒞             (5 + I * y)‖ ≤ (4 + |y|) * ‖𝒞             (4 + I * y)‖ := h4
          _ ≤ 7 * (1 + |y|) * ((7 * (1 + |y|)) ^ 3 * ‖𝒞             (1 + I * y)‖) := by gcongr
          _ = (7 * (1 + |y|)) ^ 4 * ‖𝒞             (1 + I * y)‖ := by ring
      have hg5 : ‖𝒞             (6 + I * y)‖ ≤ (7 * (1 + |y|)) ^ 5 * ‖𝒞             (1 + I * y)‖ := by
        calc ‖𝒞             (6 + I * y)‖ ≤ (5 + |y|) * ‖𝒞             (5 + I * y)‖ := h5
          _ ≤ 7 * (1 + |y|) * ((7 * (1 + |y|)) ^ 4 * ‖𝒞             (1 + I * y)‖) := by gcongr
          _ = (7 * (1 + |y|)) ^ 5 * ‖𝒞             (1 + I * y)‖ := by ring
      calc ‖𝒞             (7 + I * y)‖ ≤ (6 + |y|) * ‖𝒞             (6 + I * y)‖ := h6
        _ ≤ 7 * (1 + |y|) * ((7 * (1 + |y|)) ^ 5 * ‖𝒞             (1 + I * y)‖) := by gcongr
        _ = (7 * (1 + |y|)) ^ 6 * ‖𝒞             (1 + I * y)‖ := by ring
    rw [H_gamma, norm_mul]
    have h2 := norm_cos_pi_div_two_le (((7 : ℝ) : ℂ) + I * y)
    simp only [𝓀             , 𝒸                , 𝓋             , 𝓓           , 𝓔           ,
      𝒵                , zero_mul, one_mul, add_zero, zero_add] at h2
    have h1 := norm_Gamma_one_add_I_le y
    have hsqrt : 𝒰         (1 + |y|) ≤ 1 + |y| := by
      calc 𝒰         (1 + |y|) ≤ 𝒰         ((1 + |y|) ^ 2) := by
            gcongr; nlinarith [abs_nonneg y]
        _ = 1 + |y| := 𝕗            (by positivity)
    calc ‖𝒞             (((7 : ℝ) : ℂ) + I * y)‖ * ‖𝓈           (Real.pi * (((7 : ℝ) : ℂ) + I * y) / 2)‖
        ≤ ((7 * (1 + |y|)) ^ 6 * (𝒰         (2 * Real.pi * (1 + |y|)) * 𝒢        (-(Real.pi * |y| / 2)))) *
            𝒢        (Real.pi * |y| / 2) := by
          gcongr
          calc ‖𝒞             (((7 : ℝ) : ℂ) + I * y)‖
              ≤ (7 * (1 + |y|)) ^ 6 * ‖𝒞             ((1 : ℂ) + I * y)‖ := by simpa using hG7
            _ ≤ (7 * (1 + |y|)) ^ 6 * (𝒰         (2 * Real.pi * (1 + |y|)) * 𝒢        (-(Real.pi * |y| / 2))) := by
                gcongr
      _ = (7 * (1 + |y|)) ^ 6 * 𝒰         (2 * Real.pi * (1 + |y|)) := by
          rw [mul_assoc, mul_assoc, ← 𝓛           , neg_add_cancel, 𝔎            , mul_one]
      _ = 7 ^ 6 * 𝒰         (2 * Real.pi) * ((1 + |y|) ^ 6 * 𝒰         (1 + |y|)) := by
          rw [mul_pow, 𝔰             (by positivity)]; ring
      _ ≤ 7 ^ 6 * 𝒰         (2 * Real.pi) * ((1 + |y|) ^ 6 * (1 + |y|)) := by gcongr
      _ = 7 ^ 6 * 𝒰         (2 * Real.pi) * (1 + |y|) ^ (7 : ℝ) := by
          rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, 𝓶                ]; ring
  obtain ⟨D, hD, hbound⟩ := vertical_strip_poly_interp (a := 1 / 2) (b := 7)
    (α := 0) (β := 7) (M := 7 ^ 6 * 𝒰         (2 * Real.pi)) (C := C0) (K := Real.pi / 2)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) hC0.le (by positivity)
    (differentiableOn_H_gamma (by norm_num)) hleft hright hstrip
  refine ⟨D, hD, fun z haz hbz => ?_⟩
  have h1 := hbound z haz hbz
  have hexp : (1 - (z.re - 1 / 2) / (7 - 1 / 2)) * 0 + (z.re - 1 / 2) / (7 - 1 / 2) * 7 ≤ 7 := by
    have : (z.re - 1 / 2) / (7 - 1 / 2) ≤ 1 := (div_le_one (by norm_num)).mpr (by linarith)
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left
    (𝒯                                (by linarith [abs_nonneg z.im]) hexp) hD.le)

lemma norm_riemannZeta_le_of_re_ge {σ : ℝ} (hσ : 1 < σ) :
    ∃ C > 0, ∀ z : ℂ, σ ≤ z.re → ‖riemannZeta z‖ ≤ C := by
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) := 𝓸.mpr                          hσ
  refine ⟨max 1 (∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹), by positivity, fun z hz => ?_⟩
  rw [zeta_eq_tsum_one_div_nat_cpow (lt_of_lt_of_le hσ hz)]
  have hterm : ∀ n : ℕ, ‖1 / (n : ℂ) ^ z‖ ≤ ((n : ℝ) ^ σ)⁻¹ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz; linarith
      simp [𝔀                 hz0, 𝓮              (by linarith : σ ≠ 0)]
    · have hn_pos : (0 : ℝ) < n := 𝖅.mpr            (𝕲                  hn)
      rw [one_div, norm_inv, ← 𝖓                     , 𝒪                                   hn_pos]
      exact inv_anti₀ (𝕤                    hn_pos _)
        (𝒯                                (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hz)
  have hsum_n : Summable (fun n : ℕ => ‖1 / (n : ℂ) ^ z‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  calc ‖∑' n : ℕ, 1 / (n : ℂ) ^ z‖ ≤ ∑' n : ℕ, ‖1 / (n : ℂ) ^ z‖ := norm_tsum_le_tsum_norm hsum_n
    _ ≤ ∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹ := hsum_n.tsum_le_tsum hterm hsum
    _ ≤ max 1 (∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹) := le_max_right _ _

lemma norm_riemannZeta_neg_quarter :
    ∃ C > 0, ∀ t : ℝ, ‖riemannZeta ((-1 / 4 : ℂ) + I * t)‖ ≤ C * (1 + |t|) ^ (3 / 4 : ℝ) := by
  obtain ⟨C1, hC1, hH⟩ := norm_H_gamma_five_quarters
  obtain ⟨C2, hC2, hZ⟩ := norm_riemannZeta_le_of_re_ge (σ := 5 / 4) (by norm_num)
  refine ⟨2 * (2 * Real.pi) ^ (-5 / 4 : ℝ) * C1 * C2, by positivity, fun t => ?_⟩
  set w : ℂ := (5 / 4 : ℂ) - I * t
  have h1w : 1 - w = (-1 / 4 : ℂ) + I * t := by simp only [w]; ring
  have hw_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := by
    intro n h; have := congrArg 𝒳          h; simp [w] at this; linarith [𝓍               (α := ℝ) n]
  have hw_one : w ≠ 1 := by
    intro h; have := congrArg 𝒳          h; norm_num [w] at this
  rw [← h1w, riemannZeta_one_sub hw_neg hw_one]
  have h2pi : ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ = (2 * Real.pi) ^ (-5 / 4 : ℝ) := by
    have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hcast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, 𝒪                                   hpos]
    congr 1; simp [w]; ring
  have hHw : ‖𝒞             w * 𝓈           (Real.pi * w / 2)‖ ≤ C1 * (1 + |t|) ^ (3 / 4 : ℝ) := by
    have hw' : w = (5 / 4 : ℂ) + I * (-t : ℝ) := by simp [w, sub_eq_add_neg]
    rw [hw']
    simpa [H_gamma, abs_neg] using hH (-t)
  have hZw : ‖riemannZeta w‖ ≤ C2 := hZ w (by simp [w])
  calc ‖2 * (2 * ↑Real.pi) ^ (-w) * 𝒞             w * 𝓈           (↑Real.pi * w / 2) * riemannZeta w‖
      = 2 * ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ * ‖𝒞             w * 𝓈           (Real.pi * w / 2)‖ *
          ‖riemannZeta w‖ := by
        simp only [norm_mul, 𝓱                 ]; ring
    _ ≤ 2 * (2 * Real.pi) ^ (-5 / 4 : ℝ) * (C1 * (1 + |t|) ^ (3 / 4 : ℝ)) * C2 := by
        rw [h2pi]; gcongr
    _ = 2 * (2 * Real.pi) ^ (-5 / 4 : ℝ) * C1 * C2 * (1 + |t|) ^ (3 / 4 : ℝ) := by ring

lemma norm_riemannZeta₁_strip :
    ∃ C > 0, ∀ z : ℂ, -6 ≤ z.re → z.re ≤ 10 → ‖riemannZeta₁ z‖ ≤ C * (1 + |z.im|) ^ (10 : ℝ) := by
  -- 1. Compact box [-6, 10] × [-1, 1]
  let K : Set ℂ := {z : ℂ | -6 ≤ z.re ∧ z.re ≤ 10 ∧ -1 ≤ z.im ∧ z.im ≤ 1}
  have hK_cpct : IsCompact K := by
    have hK_eq : K = (fun p : ℝ × ℝ => (p.1 : ℂ) + I * p.2) '' (Icc (-6 : ℝ) 10 ×ˢ Icc (-1 : ℝ) 1) := by
      ext z; simp only [K, mem_setOf_eq, mem_image, mem_prod, mem_Icc]
      constructor
      · intro ⟨h1, h2, h3, h4⟩; exact ⟨(z.re, z.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by apply 𝒿           <;> simp⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩; simp [h1, h2, h3, h4]
    rw [hK_eq]
    exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨M0, hM0⟩ := (hK_cpct.image differentiable_riemannZeta₁.continuous).isBounded.subset_closedBall 0
  -- 2. Right half [1/2, 10] via Euler-Maclaurin
  obtain ⟨C1, hC1, hEM⟩ := norm_riemannZeta₁_le_of_pos_re (δ := 1 / 2) (by norm_num)
  -- 3. Left half [-6, 1/2] with |z.im| ≥ 1 via functional equation + H_gamma on [1/2, 7]
  obtain ⟨C2, hC2, hH⟩ := norm_H_gamma_half_to_seven
  refine ⟨max 1 (max M0 (max (121 * C1) (2 * 8 * C2 * (64 * C1)))), by positivity, ?_⟩
  intro z hz1 hz2
  by_cases him : |z.im| ≤ 1
  · have hzK : z ∈ K := ⟨hz1, hz2, (abs_le.mp him).1, (abs_le.mp him).2⟩
    have hle : ‖riemannZeta₁ z‖ ≤ M0 := by
      have := hM0 (mem_image_of_mem riemannZeta₁ hzK)
      simpa [mem_closedBall, dist_zero_right] using this
    have h1 : (1 : ℝ) ≤ (1 + |z.im|) ^ (10 : ℝ) :=
      𝓑                (by linarith [abs_nonneg z.im]) (by norm_num)
    calc ‖riemannZeta₁ z‖ ≤ M0 := hle
      _ ≤ max 1 (max M0 (max (121 * C1) (2 * 8 * C2 * (64 * C1)))) :=
          le_trans (le_max_left _ _) (le_max_right _ _)
      _ ≤ max 1 (max M0 (max (121 * C1) (2 * 8 * C2 * (64 * C1)))) * (1 + |z.im|) ^ (10 : ℝ) :=
          le_mul_of_one_le_right (by positivity) h1
  · push Not at him
    by_cases hre : 1 / 2 ≤ z.re
    · have hnormz : 1 + ‖z‖ ≤ 11 * (1 + |z.im|) := by
        have h1 : ‖z‖ ≤ |z.re| + |z.im| := 𝓢                                 z
        have h2 : |z.re| ≤ 10 := abs_le.mpr ⟨by linarith, hz2⟩
        linarith [abs_nonneg z.im]
      calc ‖riemannZeta₁ z‖ ≤ C1 * (1 + ‖z‖) ^ 2 := hEM z hre
        _ ≤ C1 * (11 * (1 + |z.im|)) ^ 2 := by gcongr
        _ = 121 * C1 * (1 + |z.im|) ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, 𝓶                ]; ring
        _ ≤ 121 * C1 * (1 + |z.im|) ^ (10 : ℝ) := by
            have h1y : (1 : ℝ) ≤ 1 + |z.im| := by linarith [abs_nonneg z.im]
            exact mul_le_mul_of_nonneg_left
              (𝒯                                h1y (by norm_num)) (by positivity)
        _ ≤ max 1 (max M0 (max (121 * C1) (2 * 8 * C2 * (64 * C1)))) * (1 + |z.im|) ^ (10 : ℝ) := by
            gcongr; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    · push Not at hre
      set w : ℂ := 1 - z
      have hw_re1 : 1 / 2 ≤ w.re := by simp [w]; linarith
      have hw_re2 : w.re ≤ 7 := by simp [w]; linarith
      have hw_im : |w.im| = |z.im| := by simp [w]
      have hz1_ne : z ≠ 1 := fun h => by subst h; simp at him; linarith
      have hw_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h => by
        have := congrArg 𝒳          h; simp [w] at this; linarith [𝓍               (α := ℝ) n]
      have hw_one : w ≠ 1 := fun h => by
        have h' := congrArg 𝓺          h; simp [w] at h'
        have : |z.im| = 0 := by rw [h', abs_zero]
        linarith
      have h1w : 1 - w = z := by simp [w]
      have hrz1 : riemannZeta₁ z = (z - 1) * riemannZeta z := by
        rw [riemannZeta_eq_inv_sub_mul hz1_ne, mul_inv_cancel_left₀ (sub_ne_zero.mpr hz1_ne)]
      have hrz_fe : riemannZeta z = 2 * (2 * ↑Real.pi) ^ (-w) * 𝒞             w *
          𝓈           (↑Real.pi * w / 2) * riemannZeta w := by
        rw [← h1w]; exact riemannZeta_one_sub hw_neg hw_one
      have hrzw : riemannZeta w = (w - 1)⁻¹ * riemannZeta₁ w := riemannZeta_eq_inv_sub_mul hw_one
      rw [hrz1, hrz_fe, hrzw]
      have h2pi : ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ ≤ 1 := by
        have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
        have hcast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, 𝒪                                   hpos, neg_re, 𝓜             hpos.le]
        exact inv_le_one_of_one_le₀ (𝓑                (by linarith [𝔞               ]) (by linarith))
      have hzw_inv : ‖(w - 1)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        apply inv_le_one_of_one_le₀
        have : |w.im| ≤ ‖w - 1‖ := by
          have := 𝓂                      (w - 1)
          simpa [w] using this
        linarith [hw_im]
      have hzsub1 : ‖z - 1‖ ≤ 8 * (1 + |z.im|) := by
        have h1 : ‖z - 1‖ ≤ |(z - 1).re| + |(z - 1).im| := 𝓢                                 (z - 1)
        have h2 : |(z - 1).re| ≤ 7 := by
          rw [𝓪             , 𝔑             , abs_le]; constructor <;> linarith
        have h3 : (z - 1).im = z.im := by simp
        rw [h3] at h1; linarith [abs_nonneg z.im]
      have hnormw : 1 + ‖w‖ ≤ 8 * (1 + |z.im|) := by
        have h1 : ‖w‖ ≤ |w.re| + |w.im| := 𝓢                                 w
        have h2 : |w.re| ≤ 7 := abs_le.mpr ⟨by linarith, hw_re2⟩
        rw [hw_im] at h1; linarith [abs_nonneg z.im]
      have hHw : ‖𝒞             w * 𝓈           (Real.pi * w / 2)‖ ≤ C2 * (1 + |z.im|) ^ (7 : ℝ) := by
        simpa [H_gamma, hw_im] using hH w hw_re1 hw_re2
      have hZw : ‖riemannZeta₁ w‖ ≤ 64 * C1 * (1 + |z.im|) ^ (2 : ℝ) := by
        calc ‖riemannZeta₁ w‖ ≤ C1 * (1 + ‖w‖) ^ 2 := hEM w hw_re1
          _ ≤ C1 * (8 * (1 + |z.im|)) ^ 2 := by gcongr
          _ = 64 * C1 * (1 + |z.im|) ^ (2 : ℝ) := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, 𝓶                ]; ring
      calc ‖(z - 1) * (2 * (2 * ↑Real.pi) ^ (-w) * 𝒞             w *
              𝓈           (↑Real.pi * w / 2) * ((w - 1)⁻¹ * riemannZeta₁ w))‖
          = ‖z - 1‖ * 2 * ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ *
              ‖𝒞             w * 𝓈           (Real.pi * w / 2)‖ *
              ‖(w - 1)⁻¹‖ * ‖riemannZeta₁ w‖ := by
            simp only [norm_mul, 𝓱                 ]; ring
        _ ≤ (8 * (1 + |z.im|)) * 2 * 1 * (C2 * (1 + |z.im|) ^ (7 : ℝ)) * 1 *
              (64 * C1 * (1 + |z.im|) ^ (2 : ℝ)) := by gcongr
        _ = (2 * 8 * C2 * (64 * C1)) * ((1 + |z.im|) ^ (1 : ℝ) * (1 + |z.im|) ^ (7 : ℝ) *
              (1 + |z.im|) ^ (2 : ℝ)) := by rw [𝕒            ]; ring
        _ = (2 * 8 * C2 * (64 * C1)) * (1 + |z.im|) ^ (10 : ℝ) := by
            have hpos : (0 : ℝ) < 1 + |z.im| := by linarith [abs_nonneg z.im]
            rw [← 𝔉             hpos, ← 𝔉             hpos]; norm_num
        _ ≤ max 1 (max M0 (max (121 * C1) (2 * 8 * C2 * (64 * C1)))) * (1 + |z.im|) ^ (10 : ℝ) := by
            gcongr; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

lemma norm_riemannZeta₀_strip :
    ∃ C > 0, ∀ z : ℂ, -1 / 4 ≤ z.re → z.re ≤ 3 → ‖riemannZeta₀ z‖ ≤ C * (1 + |z.im|) ^ (3 / 4 : ℝ) := by
  obtain ⟨C1, hC1, hneg⟩ := norm_riemannZeta_neg_quarter
  obtain ⟨C2, hC2, hpos⟩ := norm_riemannZeta_le_of_re_ge (σ := 3) (by norm_num)
  obtain ⟨C3, hC3, hZ1⟩ := norm_riemannZeta₁_strip
  let K : Set ℂ := {z : ℂ | -1 / 4 ≤ z.re ∧ z.re ≤ 3 ∧ -1 ≤ z.im ∧ z.im ≤ 1}
  have hK_cpct : IsCompact K := by
    have hK_eq : K = (fun p : ℝ × ℝ => (p.1 : ℂ) + I * p.2) '' (Icc (-1 / 4 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
      ext z; simp only [K, mem_setOf_eq, mem_image, mem_prod, mem_Icc]
      constructor
      · intro ⟨h1, h2, h3, h4⟩; exact ⟨(z.re, z.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by apply 𝒿           <;> simp⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩; simp [h1, h2, h3, h4]
    rw [hK_eq]
    exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨M0, hM0⟩ := (hK_cpct.image differentiable_riemannZeta₀.continuous).isBounded.subset_closedBall 0
  set M := max (C1 + 1) (C2 + 1)
  have hleft : ∀ y : ℝ, ‖riemannZeta₀ (((-1 / 4 : ℝ) : ℂ) + I * y)‖ ≤ M * (1 + |y|) ^ (3 / 4 : ℝ) := by
    intro y
    have hne : ((-1 / 4 : ℝ) : ℂ) + I * y ≠ 1 := by
      intro h; have := congrArg 𝒳          h; simp at this; norm_num at this
    have hsub : riemannZeta₀ (((-1 / 4 : ℝ) : ℂ) + I * y) =
        riemannZeta (((-1 / 4 : ℝ) : ℂ) + I * y) - (((-1 / 4 : ℝ) : ℂ) + I * y - 1)⁻¹ := by
      rw [riemannZeta₀, if_neg hne]
    rw [hsub]
    have hinv : ‖(((-1 / 4 : ℝ) : ℂ) + I * y - 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]; apply inv_le_one_of_one_le₀
      have h := 𝓁                      (((-1 / 4 : ℝ) : ℂ) + I * y - 1)
      have hre : (((-1 / 4 : ℝ) : ℂ) + I * y - 1).re = -5 / 4 := by simp; norm_num
      rw [hre] at h
      have h54 : (5 / 4 : ℝ) = |-5 / 4| := by norm_num
      linarith
    have h1 : (1 : ℝ) ≤ (1 + |y|) ^ (3 / 4 : ℝ) :=
      𝓑                (by linarith [abs_nonneg y]) (by norm_num)
    have hneg' : ‖riemannZeta (((-1 / 4 : ℝ) : ℂ) + I * y)‖ ≤ C1 * (1 + |y|) ^ (3 / 4 : ℝ) := by
      have : (((-1 / 4 : ℝ) : ℂ) + I * y) = (-1 / 4 : ℂ) + I * y := by push_cast; ring
      rw [this]; exact hneg y
    calc ‖riemannZeta (((-1 / 4 : ℝ) : ℂ) + I * y) - (((-1 / 4 : ℝ) : ℂ) + I * y - 1)⁻¹‖
        ≤ ‖riemannZeta (((-1 / 4 : ℝ) : ℂ) + I * y)‖ + ‖(((-1 / 4 : ℝ) : ℂ) + I * y - 1)⁻¹‖ := norm_sub_le _ _
      _ ≤ C1 * (1 + |y|) ^ (3 / 4 : ℝ) + 1 := add_le_add hneg' hinv
      _ ≤ (C1 + 1) * (1 + |y|) ^ (3 / 4 : ℝ) := by nlinarith
      _ ≤ M * (1 + |y|) ^ (3 / 4 : ℝ) := by gcongr; exact le_max_left _ _
  have hright : ∀ y : ℝ, ‖riemannZeta₀ (((3 : ℝ) : ℂ) + I * y)‖ ≤ M * (1 + |y|) ^ (0 : ℝ) := by
    intro y
    rw [𝔘             , mul_one]
    have hne : ((3 : ℝ) : ℂ) + I * y ≠ 1 := by
      intro h; have := congrArg 𝒳          h; simp at this
    have hsub : riemannZeta₀ (((3 : ℝ) : ℂ) + I * y) =
        riemannZeta (((3 : ℝ) : ℂ) + I * y) - (((3 : ℝ) : ℂ) + I * y - 1)⁻¹ := by
      rw [riemannZeta₀, if_neg hne]
    rw [hsub]
    have hinv : ‖(((3 : ℝ) : ℂ) + I * y - 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]; apply inv_le_one_of_one_le₀
      have h := 𝓁                      (((3 : ℝ) : ℂ) + I * y - 1)
      have hre : (((3 : ℝ) : ℂ) + I * y - 1).re = 2 := by simp; norm_num
      rw [hre] at h
      have h2 : (2 : ℝ) = |2| := by norm_num
      linarith
    calc ‖riemannZeta (((3 : ℝ) : ℂ) + I * y) - (((3 : ℝ) : ℂ) + I * y - 1)⁻¹‖
        ≤ ‖riemannZeta (((3 : ℝ) : ℂ) + I * y)‖ + ‖(((3 : ℝ) : ℂ) + I * y - 1)⁻¹‖ := norm_sub_le _ _
      _ ≤ C2 + 1 := add_le_add (hpos _ (by simp)) hinv
      _ ≤ M := le_max_right _ _
  -- Sub-Gaussian bound on [-1/4, 3]: polynomial ≤ C' * exp(10 * |z.im|)
  have hstrip : ∀ z : ℂ, -1 / 4 ≤ z.re → z.re ≤ 3 →
      ‖riemannZeta₀ z‖ ≤ (max 1 (max M0 (C3 + 1))) * 𝒢        (10 * |z.im|) := by
    intro z hz1 hz2
    by_cases him : |z.im| ≤ 1
    · have hzK : z ∈ K := ⟨hz1, hz2, (abs_le.mp him).1, (abs_le.mp him).2⟩
      have hle : ‖riemannZeta₀ z‖ ≤ M0 := by
        have := hM0 (mem_image_of_mem riemannZeta₀ hzK)
        simpa [mem_closedBall, dist_zero_right] using this
      calc ‖riemannZeta₀ z‖ ≤ M0 := hle
        _ ≤ max 1 (max M0 (C3 + 1)) := le_trans (le_max_left _ _) (le_max_right _ _)
        _ ≤ max 1 (max M0 (C3 + 1)) * 𝒢        (10 * |z.im|) :=
            le_mul_of_one_le_right (by positivity) (𝕻               (by positivity))
    · push Not at him
      have hne : z ≠ 1 := fun h => by subst h; simp at him; linarith
      have hrel : riemannZeta₀ z = (riemannZeta₁ z - 1) / (z - 1) := by
        rw [riemannZeta₁, add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]
      rw [hrel, norm_div]
      have hden : 1 ≤ ‖z - 1‖ := by
        have := 𝓂                      (z - 1); simp at this; linarith
      have hpow_exp : (1 + |z.im|) ^ (10 : ℝ) ≤ 𝒢        (10 * |z.im|) := by
        calc (1 + |z.im|) ^ (10 : ℝ) ≤ (𝒢        |z.im|) ^ (10 : ℝ) := by
              gcongr; linarith [𝔭                   |z.im|]
          _ = 𝒢        (|z.im| * 10) := (𝖄            |z.im| 10).symm
          _ = 𝒢        (10 * |z.im|) := by ring_nf
      calc ‖riemannZeta₁ z - 1‖ / ‖z - 1‖
          ≤ ‖riemannZeta₁ z - 1‖ := div_le_self (norm_nonneg _) hden
        _ ≤ ‖riemannZeta₁ z‖ + 1 := by simpa using norm_sub_le (riemannZeta₁ z) 1
        _ ≤ C3 * (1 + |z.im|) ^ (10 : ℝ) + 1 := by gcongr; exact hZ1 z (by linarith) (by linarith)
        _ ≤ (C3 + 1) * 𝒢        (10 * |z.im|) := by
            have := 𝕻               (by positivity : (0 : ℝ) ≤ 10 * |z.im|)
            nlinarith
        _ ≤ max 1 (max M0 (C3 + 1)) * 𝒢        (10 * |z.im|) := by
            gcongr; exact le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨D, hD, hbound⟩ := vertical_strip_poly_interp (a := -1 / 4) (b := 3)
    (α := 3 / 4) (β := 0) (M := M) (C := max 1 (max M0 (C3 + 1))) (K := 10)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity) (by norm_num)
    differentiable_riemannZeta₀.differentiableOn hleft hright hstrip
  refine ⟨D, hD, fun z hz1 hz2 => ?_⟩
  have h1 := hbound z hz1 hz2
  have hexp : (1 - (z.re - -1 / 4) / (3 - -1 / 4)) * (3 / 4) + (z.re - -1 / 4) / (3 - -1 / 4) * 0 ≤ 3 / 4 := by
    have : 0 ≤ (z.re - -1 / 4) / (3 - -1 / 4) := div_nonneg (by linarith) (by norm_num)
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left
    (𝒯                                (by linarith [abs_nonneg z.im]) hexp) hD.le)

/-! ## Section 5: Existence of a nontrivial zero of `ζ` -/

noncomputable def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma differentiable_xi : Differentiable ℂ xi := by
  unfold xi
  exact ((differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul
    differentiable_completedZeta₀).add (differentiable_const 1)

lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  simp only [xi, completedRiemannZeta₀_one_sub]
  ring

lemma xi_eq_mul_zeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    xi s = s * (Real.pi : ℂ) ^ (-s / 2) * 𝒞             (s / 2) * riemannZeta₁ s := by
  have hs0 : s ≠ 0 := fun h => by subst h; simp at hs
  have h1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hs1, mul_inv_cancel_left₀ (sub_ne_zero.mpr hs1)]
  rw [h1, riemannZeta_eq_completedRiemannZeta₀ hs0]
  have hG : 𝒞             (s / 2) ≠ 0 := 𝔳                               (by simp; linarith)
  have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [𝒴                           (by exact_mod_cast 𝓗.ne'          )]
    exact 𝔨                   _
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  simp only [xi]
  field_simp [hs0, h1s, hG, hpi]
  ring

lemma xi_eq_zero_iff_of_pos_re {s : ℂ} (hs : 0 < s.re) :
    xi s = 0 ↔ riemannZeta s = 0 ∧ s ≠ 1 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · simp [xi]
  · rw [xi_eq_mul_zeta hs hs1]
    have hs0 : s ≠ 0 := fun h => by subst h; simp at hs
    have hG : 𝒞             (s / 2) ≠ 0 := 𝔳                               (by simp; linarith)
    have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
      rw [𝒴                           (by exact_mod_cast 𝓗.ne'          )]
      exact 𝔨                   _
    have h1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul hs1, mul_inv_cancel_left₀ (sub_ne_zero.mpr hs1)]
    rw [h1]
    simp [hs0, hG, hpi, hs1, sub_eq_zero]

/-- Growth bound on `xi` over all of `ℂ`: `‖xi s‖ ≤ exp (C * (1 + ‖s‖) * log (2 + ‖s‖))`. -/
lemma norm_xi_le : ∃ C > 0, ∀ s : ℂ, ‖xi s‖ ≤ 𝒢        (C * (1 + ‖s‖) * 𝒜        (2 + ‖s‖)) := by
  obtain ⟨C1, hC1, hZ1⟩ := norm_riemannZeta₁_le_of_pos_re (δ := 1 / 2) (by norm_num)
  have hpos_half : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖xi s‖ ≤
      (1 + C1) * (1 + ‖s‖) ^ 3 * (𝒾          (1 / 4) + (‖s‖ + 2) ^ (𝓊        (s.re / 2) + 1)) := by
    intro s hs
    rcases eq_or_ne s 1 with rfl | hs1
    · simp only [xi, sub_self, mul_zero, zero_mul, zero_add, norm_one]
      have hG4 : 0 < 𝒾          (1 / 4) := 𝕞                     (by norm_num)
      have h2 : (1 : ℝ) ≤ (1 + C1) * (1 + 1) ^ 3 := by nlinarith
      have h3 : (1 : ℝ) ≤ 𝒾          (1 / 4) + (1 + 2) ^ (𝓊        ((1 : ℂ).re / 2) + 1) := by
        have hpow : (1 : ℝ) ≤ (1 + 2) ^ (𝓊        ((1 : ℂ).re / 2) + 1) := one_le_pow₀ (by norm_num)
        linarith
      nlinarith
    · rw [xi_eq_mul_zeta (by linarith) hs1]
      have hpi : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
        rw [𝒪                                   𝓗          ]
        have hre : (-s / 2).re = -(s.re / 2) := by
          rw [show (-s / 2 : ℂ) = (-s) / ((2 : ℝ) : ℂ) by norm_num, 𝔡                    ,
            𝕂             , neg_div]
        rw [hre, 𝓜             𝓗.le          ]
        exact inv_le_one_of_one_le₀ (𝓑                (by linarith [𝔞               ]) (by linarith))
      have hG_le : ‖𝒞             (s / 2)‖ ≤
          𝒾          (1 / 4) + (‖s‖ + 2) ^ (𝓊        (s.re / 2) + 1) := by
        set u := s.re / 2
        set n := 𝓊        u
        have hu : 1 / 4 ≤ u := by simp only [u]; linarith
        have hu_le : u ≤ n := 𝔬           u
        have hG1 : ‖𝒞             (s / 2)‖ ≤ 𝒾          u := by
          have hre : (s / 2).re = u := by
            rw [show (s / 2 : ℂ) = s / ((2 : ℝ) : ℂ) by norm_num, 𝔡                    ]
          rw [← hre]
          exact norm_Gamma_le_real_Gamma (by linarith)
        have hG2 : 𝒾          u ≤ 𝒾          (1 / 4) + 𝒾          (n + 1 : ℝ) := by
          rw [𝔃                      (by linarith), 𝔃                      (by norm_num),
            𝔃                      (by positivity)]
          rw [← integral_add (𝓙                             (by norm_num))
            (𝓙                             (by positivity))]
          refine setIntegral_mono_on (𝓙                             (by linarith))
            ((𝓙                             (by norm_num)).add
              (𝓙                             (by positivity))) measurableSet_Ioi fun t ht => ?_
          rw [← mul_add]
          gcongr
          rcases le_or_gt t 1 with ht1 | ht1
          · have : t ^ (u - 1) ≤ t ^ ((1 / 4 : ℝ) - 1) :=
              𝔸                                ht ht1 (by linarith)
            linarith [𝔾                ht.le ((n + 1 : ℝ) - 1)]
          · have : t ^ (u - 1) ≤ t ^ ((n + 1 : ℝ) - 1) :=
              𝒯                                ht1.le (by linarith)
            linarith [𝔾                ht.le ((1 / 4 : ℝ) - 1)]
        have hG3 : 𝒾          (n + 1 : ℝ) ≤ (‖s‖ + 2) ^ (n + 1) := by
          rw [İ                          ]
          have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
            exact_mod_cast Nat.factorial_le_pow n
          have hn_le : (n : ℝ) ≤ ‖s‖ + 2 := by
            have h1 : u ≤ ‖s‖ := by
              have := 𝓁                      s
              simp only [u]; linarith [le_abs_self s.re]
            have h2 : (n : ℝ) < u + 1 := 𝕮                   (by linarith)
            linarith
          calc (n.factorial : ℝ) ≤ (n : ℝ) ^ n := hfac
            _ ≤ (‖s‖ + 2) ^ n := pow_le_pow_left₀ (𝓍               n) hn_le n
            _ ≤ (‖s‖ + 2) ^ (n + 1) := by
                rw [pow_succ]
                exact le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg s])
        linarith
      calc ‖s * (Real.pi : ℂ) ^ (-s / 2) * 𝒞             (s / 2) * riemannZeta₁ s‖
          = ‖s‖ * ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖𝒞             (s / 2)‖ * ‖riemannZeta₁ s‖ := by
            simp only [norm_mul]
        _ ≤ (1 + ‖s‖) * 1 * (𝒾          (1 / 4) + (‖s‖ + 2) ^ (𝓊        (s.re / 2) + 1)) *
              (C1 * (1 + ‖s‖) ^ 2) := by
            gcongr
            · linarith
            · exact hZ1 s hs
        _ = C1 * (1 + ‖s‖) ^ 3 * (𝒾          (1 / 4) + (‖s‖ + 2) ^ (𝓊        (s.re / 2) + 1)) := by ring
        _ ≤ (1 + C1) * (1 + ‖s‖) ^ 3 * (𝒾          (1 / 4) + (‖s‖ + 2) ^ (𝓊        (s.re / 2) + 1)) := by
            gcongr; linarith
  set K0 := max 1 ((1 + C1) * (𝒾          (1 / 4) + 1))
  have hK0 : 1 ≤ K0 := le_max_left _ _
  set C := max 20 (4 * 𝒜        K0 / 𝒜        2 + 20)
  have hC_pos : 0 < C := by positivity
  have hhalf_exp : ∀ w : ℂ, 1 / 2 ≤ w.re →
      ‖xi w‖ ≤ 𝒢        ((C / 2) * (1 + ‖w‖) * 𝒜        (2 + ‖w‖)) := by
    intro w hw
    have h1 := hpos_half w hw
    set r := ‖w‖
    have hr : 0 ≤ r := norm_nonneg w
    have hlog2 : 0 < 𝒜        2 := 𝒽            (by norm_num)
    have hlog_ge : 𝒜        2 ≤ 𝒜        (2 + r) := 𝓅               (by norm_num) (by linarith)
    have hn_le : (𝓊        (w.re / 2) + 1 : ℝ) ≤ r + 2 := by
      have hre : w.re / 2 ≤ r := by
        have := 𝓁                      w; linarith [le_abs_self w.re]
      have hceil : (𝓊        (w.re / 2) : ℝ) < w.re / 2 + 1 := 𝕮                   (by linarith)
      linarith
    have hpow_ge1 : (1 : ℝ) ≤ (r + 2) ^ (𝓊        (w.re / 2) + 1) := one_le_pow₀ (by linarith)
    have hG4 : 0 < 𝒾          (1 / 4) := 𝕞                     (by norm_num)
    have hstep1 : ‖xi w‖ ≤ K0 * (2 + r) ^ 3 * (2 + r) ^ (𝓊        (w.re / 2) + 1) := by
      have h1' : (1 + r) ^ 3 ≤ (2 + r) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      have h2' : 𝒾          (1 / 4) + (r + 2) ^ (𝓊        (w.re / 2) + 1) ≤
          (𝒾          (1 / 4) + 1) * (2 + r) ^ (𝓊        (w.re / 2) + 1) := by
        have : (r + 2) ^ (𝓊        (w.re / 2) + 1) = (2 + r) ^ (𝓊        (w.re / 2) + 1) := by ring
        rw [this]
        have hpow' : (1 : ℝ) ≤ (2 + r) ^ (𝓊        (w.re / 2) + 1) := one_le_pow₀ (by linarith)
        nlinarith
      calc ‖xi w‖ ≤ (1 + C1) * (1 + r) ^ 3 * (𝒾          (1 / 4) + (r + 2) ^ (𝓊        (w.re / 2) + 1)) := h1
        _ ≤ (1 + C1) * (2 + r) ^ 3 * ((𝒾          (1 / 4) + 1) * (2 + r) ^ (𝓊        (w.re / 2) + 1)) := by
            gcongr
        _ = ((1 + C1) * (𝒾          (1 / 4) + 1)) * (2 + r) ^ 3 * (2 + r) ^ (𝓊        (w.re / 2) + 1) := by ring
        _ ≤ K0 * (2 + r) ^ 3 * (2 + r) ^ (𝓊        (w.re / 2) + 1) := by gcongr; exact le_max_right _ _
    have h2r_pos : 0 < 2 + r := by linarith
    have hlogK0 : 𝒜        K0 ≤ (C / 4) * 𝒜        (2 + r) := by
      have h1' : 4 * 𝒜        K0 / 𝒜        2 ≤ C := by
        have := le_max_right 20 (4 * 𝒜        K0 / 𝒜        2 + 20); linarith
      have h2' : 𝒜        K0 ≤ (C / 4) * 𝒜        2 := by
        rw [div_le_iff₀ hlog2] at h1'; linarith
      have hC4 : 0 ≤ C / 4 := by positivity
      calc 𝒜        K0 ≤ (C / 4) * 𝒜        2 := h2'
        _ ≤ (C / 4) * 𝒜        (2 + r) := by gcongr
    have hexp_eq : K0 * (2 + r) ^ 3 * (2 + r) ^ (𝓊        (w.re / 2) + 1) =
        𝒢        (𝒜        K0 + (3 + (𝓊        (w.re / 2) + 1 : ℝ)) * 𝒜        (2 + r)) := by
      rw [𝓛           , ī            (by linarith), add_mul, 𝓛           , mul_assoc]
      congr 1
      have h3 : (2 + r) ^ (3 : ℕ) = 𝒢        (3 * 𝒜        (2 + r)) := by
        rw [← 𝓶                , 𝕥                    h2r_pos]; ring_nf
      have hn : (2 + r) ^ (𝓊        (w.re / 2) + 1) =
          𝒢        ((𝓊        (w.re / 2) + 1 : ℝ) * 𝒜        (2 + r)) := by
        rw [← 𝓶                , 𝕥                    h2r_pos]; push_cast; ring_nf
      rw [h3, hn]
    rw [hexp_eq] at hstep1
    refine hstep1.trans (𝓴.mpr               ?_)
    have hC20 : 20 ≤ C := le_max_left _ _
    have hlog_pos : 0 < 𝒜        (2 + r) := lt_of_lt_of_le hlog2 hlog_ge
    have hpart1 : 𝒜        K0 ≤ (C / 4) * (1 + r) * 𝒜        (2 + r) := by
      have h1r : (1 : ℝ) ≤ 1 + r := by linarith
      have hmul : (C / 4) * 𝒜        (2 + r) ≤ (C / 4) * (1 + r) * 𝒜        (2 + r) := by
        calc (C / 4) * 𝒜        (2 + r) = (C / 4) * 1 * 𝒜        (2 + r) := by ring
          _ ≤ (C / 4) * (1 + r) * 𝒜        (2 + r) := by gcongr
      exact hlogK0.trans hmul
    have hpart2 : (3 + (𝓊        (w.re / 2) + 1 : ℝ)) * 𝒜        (2 + r) ≤
        (C / 4) * (1 + r) * 𝒜        (2 + r) := by
      gcongr; nlinarith
    linarith
  refine ⟨2 * C, by positivity, fun s => ?_⟩
  by_cases hs : 1 / 2 ≤ s.re
  · exact (hhalf_exp s hs).trans (𝓴.mpr               (by
      have hlog : 0 ≤ 𝒜        (2 + ‖s‖) := 𝒲               (by linarith [norm_nonneg s])
      have h1s : 0 ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
      have hC_le : C / 2 ≤ 2 * C := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le h1s) hlog))
  · rw [← xi_one_sub s]
    have h1s : 1 / 2 ≤ (1 - s).re := by simp; linarith
    have hnorm : ‖1 - s‖ ≤ 1 + ‖s‖ := by
      calc ‖1 - s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_sub_le 1 s
        _ = 1 + ‖s‖ := by rw [norm_one]
    have h1 := hhalf_exp (1 - s) h1s
    refine h1.trans (𝓴.mpr               ?_)
    have hlog1 : 𝒜        (2 + ‖1 - s‖) ≤ 𝒜        (3 + ‖s‖) :=
      𝓅               (by linarith [norm_nonneg (1 - s)]) (by linarith)
    have hlog2 : 𝒜        (3 + ‖s‖) ≤ 2 * 𝒜        (2 + ‖s‖) := by
      have : (3 + ‖s‖) ≤ (2 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]
      calc 𝒜        (3 + ‖s‖) ≤ 𝒜        ((2 + ‖s‖) ^ 2) := 𝓅               (by linarith [norm_nonneg s]) this
        _ = 2 * 𝒜        (2 + ‖s‖) := by rw [𝕙           ]; norm_num
    have hlog_nn : 0 ≤ 𝒜        (2 + ‖s‖) := 𝒲               (by linarith [norm_nonneg s])
    have hlog1_nn : 0 ≤ 𝒜        (2 + ‖1 - s‖) := 𝒲               (by linarith [norm_nonneg (1 - s)])
    have h1plus : 1 + ‖1 - s‖ ≤ 2 * (1 + ‖s‖) := by linarith [norm_nonneg s]
    have hmul : (1 + ‖1 - s‖) * 𝒜        (2 + ‖1 - s‖) ≤
        (2 * (1 + ‖s‖)) * (2 * 𝒜        (2 + ‖s‖)) :=
      mul_le_mul h1plus (hlog1.trans hlog2) hlog1_nn (by positivity)
    nlinarith [hC_pos]

/-- `xi` has at least one zero in `ℂ`, hence `ζ` has a nontrivial zero. -/
lemma exists_nontrivialZero : ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 := by
  by_contra hno
  push Not at hno
  -- Show xi has NO zeros anywhere on ℂ
  have hxi_ne : ∀ z : ℂ, xi z ≠ 0 := by
    intro z hz
    by_cases hre1 : 1 ≤ z.re
    · have := (xi_eq_zero_iff_of_pos_re (by linarith)).mp hz
      exact riemannZeta_ne_zero_of_one_le_re hre1 this.1
    · by_cases hre0 : z.re ≤ 0
      · have h1z : 1 ≤ (1 - z).re := by simp; linarith
        have hz' : xi (1 - z) = 0 := by rwa [xi_one_sub]
        have := (xi_eq_zero_iff_of_pos_re (by linarith)).mp hz'
        exact riemannZeta_ne_zero_of_one_le_re h1z this.1
      · push Not at hre1 hre0
        have := (xi_eq_zero_iff_of_pos_re hre0).mp hz
        exact (hno z this.1 hre0).not_gt hre1
  -- Since xi is entire and nonvanishing, construct an entire logarithm g with exp ∘ g = xi and g 0 = 0
  -- using Complex.isOpen_univ / convex_univ primitive of deriv xi / xi!
  have hld_diff : Differentiable ℂ (fun z => deriv xi z / xi z) := fun z =>
    ((differentiable_xi.analyticAt z).deriv.differentiableAt).div
      (differentiable_xi z) (hxi_ne z)
  obtain ⟨g₀, hg₀⟩ := hld_diff.isExactOn_univ
  let g : ℂ → ℂ := fun z => g₀ z - g₀ 0
  have hg_deriv : ∀ z : ℂ, HasDerivAt g (deriv xi z / xi z) z := fun z =>
    (hg₀ z (mem_univ z)).sub_const (g₀ 0)
  have hg_zero : g 0 = 0 := sub_self _
  have hxi_eq_exp : ∀ z : ℂ, xi z = 𝒩           (g z) := by
    -- d/dz (xi z * exp (-g z)) = 0
    have hconst : ∀ z : ℂ, xi z * 𝒩           (-g z) = xi 0 * 𝒩           (-g 0) := by
      intro z
      refine is_const_of_deriv_eq_zero (f := fun w => xi w * 𝒩           (-g w)) ?_ (fun w => ?_) z 0
      · exact differentiable_xi.mul (𝖚.comp                          (fun w => (hg_deriv w).differentiableAt.neg))
      · have hd := (differentiable_xi w).hasDerivAt.mul ((hg_deriv w).neg.cexp)
        have hdeq : deriv (fun u => xi u * 𝒩           (-g u)) w =
            deriv xi w * 𝒩           (-g w) + xi w * (𝒩           (-g w) * -(deriv xi w / xi w)) :=
          hd.deriv
        rw [hdeq]
        have hne := hxi_ne w
        field_simp [hne]
        ring
    intro z
    have h0 := hconst z
    have hxi0 : xi 0 = 1 := by simp [xi]
    rw [hxi0, hg_zero, neg_zero, 𝔇               , mul_one] at h0
    calc xi z = xi z * 𝒩           (-g z) * 𝒩           (g z) := by
          rw [mul_assoc, ← 𝔹              , neg_add_cancel, 𝔇               , mul_one]
      _ = 𝒩           (g z) := by rw [h0, one_mul]
  -- Now (g z).re = log ‖xi z‖ ≤ C * (1 + ‖z‖) * log (2 + ‖z‖)
  obtain ⟨C, hC, hxi_bound⟩ := norm_xi_le
  have hg_re : ∀ z : ℂ, (g z).re ≤ C * (1 + ‖z‖) * 𝒜        (2 + ‖z‖) := by
    intro z
    have h1 : 𝒢        (g z).re = ‖xi z‖ := by rw [hxi_eq_exp z, 𝔅               ]
    rw [← 𝓴              , h1]
    exact hxi_bound z
  -- By Borel-Carathéodory on ball 0 (2*R), for ‖z‖ ≤ R: ‖g z‖ ≤ 2 * M(2R)
  have hg_norm : ∀ R : ℝ, 1 ≤ R → ∀ z : ℂ, ‖z‖ ≤ R →
      ‖g z‖ ≤ 2 * (C * (1 + 2 * R) * 𝒜        (2 + 2 * R)) := by
    intro R hR z hz
    set M := C * (1 + 2 * R) * 𝒜        (2 + 2 * R)
    have hM : 0 < M := mul_pos (mul_pos hC (by linarith)) (𝒽            (by linarith))
    have hbc := 𝔵                              hM
      (fun w _ => (hg_deriv w).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        simp only [mem_ball_zero_iff] at hw
        calc (g w).re ≤ C * (1 + ‖w‖) * 𝒜        (2 + ‖w‖) := hg_re w
          _ ≤ C * (1 + 2 * R) * 𝒜        (2 + 2 * R) := by
              have hwle : ‖w‖ ≤ 2 * R := hw.le
              gcongr
              exact 𝒲               (by linarith [norm_nonneg w]))
      (by linarith) (mem_ball_zero_iff.mpr (by linarith)) hg_zero
    have hfrac : ‖z‖ / (2 * R - ‖z‖) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc ‖g z‖ ≤ 2 * M * ‖z‖ / (2 * R - ‖z‖) := hbc
      _ = 2 * M * (‖z‖ / (2 * R - ‖z‖)) := by ring
      _ ≤ 2 * M * 1 := by gcongr
      _ = 2 * M := mul_one _
  -- Hence deriv (deriv g) = 0 everywhere!
  -- First, for any z and R ≥ 1, |deriv g z| ≤ (1/R) * sup_{|w-z|=R} |g w| ≤ 2/R * M(2*(‖z‖+R))
  -- Second, for any z₀ and R ≥ 1, |deriv (deriv g) z₀| ≤ (1/R) * sup_{|w-z₀|=R} |deriv g w|
  -- ≤ (1/R) * (1/R) * sup_{|u-z₀|≤2R} |g u| ≤ (2/R^2) * C * (1 + 4*(‖z₀‖+R)) * log(2 + 4*(‖z₀‖+R)) → 0!
  have hg_diff : Differentiable ℂ g := fun z => (hg_deriv z).differentiableAt
  have hderiv_g_bound : ∀ z : ℂ, ∀ R : ℝ, 1 ≤ R →
      ‖deriv g z‖ ≤ 2 * (C * (1 + 2 * (‖z‖ + R)) * 𝒜        (2 + 2 * (‖z‖ + R))) / R := by
    intro z R hR
    refine 𝓠                                                  (by linarith)
      hg_diff.diffContOnCl (fun w hw => ?_)
    have hw_le : ‖w‖ ≤ ‖z‖ + R := by
      have hdist : ‖w - z‖ = R := by simpa [mem_sphere_iff_norm] using hw
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ = ‖z‖ + R := by rw [hdist]; ring
    exact hg_norm (‖z‖ + R) (by linarith [norm_nonneg z]) w hw_le
  have hderiv2_zero : ∀ z₀ : ℂ, deriv (deriv g) z₀ = 0 := by
    intro z₀
    have hdg_diff : Differentiable ℂ (deriv g) := fun z =>
      (hg_diff.analyticAt z).deriv.differentiableAt
    have hbound : ∀ R : ℝ, 1 ≤ R →
        ‖deriv (deriv g) z₀‖ ≤
          2 * (C * (1 + 2 * (‖z₀‖ + 2 * R)) * 𝒜        (2 + 2 * (‖z₀‖ + 2 * R))) / R ^ 2 := by
      intro R hR
      have h1 := 𝓠                                                  (by linarith : 0 < R)
        hdg_diff.diffContOnCl (C := 2 * (C * (1 + 2 * (‖z₀‖ + 2 * R)) * 𝒜        (2 + 2 * (‖z₀‖ + 2 * R))) / R)
        (fun w hw => by
          have hw_le : ‖w‖ ≤ ‖z₀‖ + R := by
            have hdist : ‖w - z₀‖ = R := by simpa [mem_sphere_iff_norm] using hw
            calc ‖w‖ = ‖(w - z₀) + z₀‖ := by ring_nf
              _ ≤ ‖w - z₀‖ + ‖z₀‖ := norm_add_le _ _
              _ = ‖z₀‖ + R := by rw [hdist]; ring
          calc ‖deriv g w‖
              ≤ 2 * (C * (1 + 2 * (‖w‖ + R)) * 𝒜        (2 + 2 * (‖w‖ + R))) / R :=
                hderiv_g_bound w R hR
            _ ≤ 2 * (C * (1 + 2 * (‖z₀‖ + 2 * R)) * 𝒜        (2 + 2 * (‖z₀‖ + 2 * R))) / R := by
                have hwr : ‖w‖ + R ≤ ‖z₀‖ + 2 * R := by linarith
                gcongr
                exact 𝒲               (by linarith [norm_nonneg w]))
      simpa [div_div, sq] using h1
    -- Show RHS → 0 as R → ∞ using log(u) ≤ √u (or log(u) ≤ u^(1/2))!
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    -- For large R ≥ max 1 (‖z₀‖ + 1): 2 + 2*(‖z₀‖ + 2*R) ≤ 8*R, so log ≤ √(8*R) (since log x ≤ 2*√x)
    -- Wait: log x ≤ 2 * (x^(1/2) - 1) ≤ 2 * √x for x > 0!
    -- Even simpler: log(u) = 2 * log(√u) ≤ 2 * √u (since log y ≤ y)!
    -- Then RHS ≤ 2 * C * (8 * R) * (2 * √(8 * R)) / R^2 = 32 * C * √8 / √R!
    set R := max (max 1 (‖z₀‖ + 1)) ((32 * C * 𝒰         8 / ε) ^ 2 + 1)
    have hR1 : 1 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
    have hRz : ‖z₀‖ + 1 ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
    have hRε : (32 * C * 𝒰         8 / ε) ^ 2 < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have harg : 2 + 2 * (‖z₀‖ + 2 * R) ≤ 8 * R := by linarith
    have hlog_sqrt : 𝒜        (8 * R) ≤ 2 * 𝒰         (8 * R) := by
      have hpos : 0 < 𝒰         (8 * R) := 𝕏.mpr             (by linarith)
      calc 𝒜        (8 * R) = 𝒜        ((𝒰         (8 * R)) ^ 2) := by
            rw [𝕘            (by linarith)]
        _ = 2 * 𝒜        (𝒰         (8 * R)) := by rw [𝕙           ]; norm_num
        _ ≤ 2 * 𝒰         (8 * R) := by
            gcongr; linarith [𝕊                          hpos]
    calc ‖deriv (deriv g) z₀‖
        ≤ 2 * (C * (1 + 2 * (‖z₀‖ + 2 * R)) * 𝒜        (2 + 2 * (‖z₀‖ + 2 * R))) / R ^ 2 :=
          hbound R hR1
      _ ≤ 2 * (C * (8 * R) * (2 * 𝒰         (8 * R))) / R ^ 2 := by
          gcongr
          · exact 𝒲               (by linarith [norm_nonneg z₀])
          · linarith
          · exact (𝓅               (by linarith [norm_nonneg z₀]) harg).trans hlog_sqrt
      _ = 32 * C * 𝒰         8 / 𝒰         R := by
          rw [𝔰             (by norm_num : (0 : ℝ) ≤ 8)]
          have hRpos : 0 < R := by linarith
          have hspos : 0 < 𝒰         R := 𝕏.mpr             hRpos
          have hsq : 𝒰         R * 𝒰         R = R := 𝕭                  hRpos.le
          field_simp [hRpos.ne', hspos.ne']
          nlinarith [hsq]
      _ ≤ ε := by
          rw [div_le_iff₀ (𝕏.mpr             (by linarith))]
          have h1 : 32 * C * 𝒰         8 / ε ≤ 𝒰         R := by
            rw [← 𝕗            (by positivity : 0 ≤ 32 * C * 𝒰         8 / ε)]
            exact 𝔷                 hRε.le
          rw [div_le_iff₀ hε] at h1
          linarith
  -- So deriv g is constant = a, hence g z = a * z
  have hdg_const : ∀ z : ℂ, deriv g z = deriv g 0 := fun z =>
    is_const_of_deriv_eq_zero (fun w => (hg_diff.analyticAt w).deriv.differentiableAt)
      hderiv2_zero z 0
  set a := deriv g 0
  have hg_lin : ∀ z : ℂ, g z = a * z := by
    intro z
    have hdiff : ∀ w : ℂ, deriv (fun u => g u - a * u) w = 0 := by
      intro w
      have hd := (hg_diff w).hasDerivAt.sub ((hasDerivAt_id w).const_mul a)
      have hdeq : deriv (fun u => g u - a * u) w = deriv g w - a * 1 := hd.deriv
      rw [hdeq, mul_one, hdg_const w, sub_self]
    have h0 := is_const_of_deriv_eq_zero
      (hg_diff.sub ((differentiable_const a).mul differentiable_id)) hdiff z 0
    have h0' : g z - a * z = g 0 - a * 0 := h0
    rw [hg_zero, mul_zero, sub_zero] at h0'
    exact sub_eq_zero.mp h0'
  -- From xi (1 - z) = xi z, we get exp (a * (1 - 2z)) = 1 for all z, so a = 0!
  have ha_zero : a = 0 := by
    have h1 : ∀ z : ℂ, 𝒩           (a * (1 - 2 * z)) = 1 := by
      intro z
      have h := xi_one_sub z
      rw [hxi_eq_exp, hxi_eq_exp, hg_lin, hg_lin] at h
      have hne := 𝔨                   (a * z)
      calc 𝒩           (a * (1 - 2 * z))
          = 𝒩           (a * (1 - z)) * (𝒩           (a * z))⁻¹ := by
            rw [← 𝖘              , ← 𝔹              ]; congr 1; ring
        _ = 𝒩           (a * z) * (𝒩           (a * z))⁻¹ := by rw [h]
        _ = 1 := mul_inv_cancel₀ hne
    -- Differentiate exp(a * (1 - 2z)) = 1 at z = 0!
    have hd1 : deriv (fun z : ℂ => 𝒩           (a * (1 - 2 * z))) 0 = 0 := by
      have : (fun z : ℂ => 𝒩           (a * (1 - 2 * z))) = fun _ => 1 := funext h1
      rw [this, deriv_const]
    have hd2 : HasDerivAt (fun z : ℂ => 𝒩           (a * (1 - 2 * z)))
        (𝒩           (a * (1 - 2 * 0)) * (a * (-2))) 0 := by
      have hinner : HasDerivAt (fun z : ℂ => a * (1 - 2 * z)) (a * (-2)) 0 := by
        simpa using ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub ((hasDerivAt_id (0 : ℂ)).const_mul 2)).const_mul a
      exact hinner.cexp
    rw [hd2.deriv, h1 0, one_mul] at hd1
    exact (mul_eq_zero.mp hd1).resolve_right (by norm_num)
  -- Therefore xi z = 1 for ALL z!
  have hxi_one : ∀ z : ℂ, xi z = 1 := fun z => by
    rw [hxi_eq_exp z, hg_lin z, ha_zero, zero_mul, 𝔇               ]
  -- Contradiction at z = 4: ‖xi 4‖ = 12 / π^2 * ‖ζ 4‖ > 1!
  have hxi4 : xi 4 = 1 := hxi_one 4
  have hxi4_val : xi 4 = (12 : ℂ) / ((Real.pi : ℂ) ^ 2) * riemannZeta 4 := by
    have h4eq := xi_eq_mul_zeta (s := 4) (by norm_num) (by norm_num)
    have hrz1 : riemannZeta₁ 4 = 3 * riemannZeta 4 := by
      rw [riemannZeta_eq_inv_sub_mul (by norm_num : (4 : ℂ) ≠ 1)]
      ring
    rw [h4eq, hrz1]
    have hG2 : 𝒞             ((4 : ℂ) / 2) = 1 := by
      rw [show (4 : ℂ) / 2 = 2 by norm_num, show (2 : ℂ) = ((1 : ℕ) + 1 : ℂ) by norm_num,
        Ą                             ]; simp
    have hpi2 : (Real.pi : ℂ) ^ (-(4 : ℂ) / 2) = ((Real.pi : ℂ) ^ 2)⁻¹ := by
      rw [show -(4 : ℂ) / 2 = -((2 : ℕ) : ℂ) by norm_num, 𝕬               , 𝕖                   ]
    rw [hG2, hpi2]; ring
  -- Show (riemannZeta 4).re ≥ 1 (from Dirichlet series!)
  have hzeta4_re : 1 ≤ (riemannZeta 4).re := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : 1 < (4 : ℂ).re)]
    have hsum : Summable (fun n : ℕ => (1 : ℂ) / (n + 1 : ℂ) ^ (4 : ℂ)) := by
      have hs := 𝔯.mpr                                 (by norm_num : 1 < (4 : ℂ).re)
      exact (hs.comp_injective 𝓳                 ).congr fun n => by simp [𝓯                  ]
    rw [𝖏               hsum]
    have hterm_re : ∀ n : ℕ, ((1 : ℂ) / (n + 1 : ℂ) ^ (4 : ℂ)).re = 1 / (n + 1 : ℝ) ^ 4 := by
      intro n
      have hpow : (n + 1 : ℂ) ^ (4 : ℂ) = (((n + 1 : ℝ) ^ 4 : ℝ) : ℂ) := by
        rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, 𝕖                   ]; push_cast; rfl
      rw [hpow, ← 𝓼                 , ← 𝕡                 , 𝒵                ]
    simp_rw [hterm_re]
    have hsum_r : Summable (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ) ^ 4) := by
      have := (Ğ.mpr                         (by norm_num : 1 < 4)).comp_injective 𝓳                 
      exact this.congr fun n => by simp [𝓯                  , one_div]
    calc (1 : ℝ) = (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ 4 := by norm_num
      _ ≤ ∑' n : ℕ, (1 : ℝ) / (n + 1 : ℝ) ^ 4 :=
          Summable.le_tsum hsum_r 0 (fun k _ => by positivity)
  have hre4 := congrArg 𝒳          (hxi4.symm.trans hxi4_val)
  have hre4' : (1 : ℝ) = 12 / Real.pi ^ 2 * (riemannZeta 4).re := by
    have h1 : ((12 : ℂ) / (Real.pi : ℂ) ^ 2 * riemannZeta 4).re =
        12 / Real.pi ^ 2 * (riemannZeta 4).re := by
      have hc : (12 : ℂ) / (Real.pi : ℂ) ^ 2 = ((12 / Real.pi ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, 𝖐                    ]
    simpa [h1] using hre4
  have hpi_lt : Real.pi ^ 2 < 10 := by nlinarith [Ħ            , 𝓗          ]
  have hgt : 1 < 12 / Real.pi ^ 2 * (riemannZeta 4).re := by
    have : 1 < 12 / Real.pi ^ 2 := by rw [one_lt_div (sq_pos_of_pos 𝓗          )]; linarith
    nlinarith
  linarith

/-- If `Re ρ ≤ Re s` for every nontrivial zero `ρ`, then `1 / 2 ≤ Re s`. -/
lemma one_half_le_re_of_ge_zeros {s : ℂ}
    (hs : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re ≤ s.re) :
    1 / 2 ≤ s.re := by
  obtain ⟨ρ, hζ, h0, h1⟩ := exists_nontrivialZero
  have h1ρ_ζ : riemannZeta (1 - ρ) = 0 := by
    have hxi0 : xi ρ = 0 := (xi_eq_zero_iff_of_pos_re h0).mpr ⟨hζ, fun h => by subst h; simp at h1⟩
    have hxi1 : xi (1 - ρ) = 0 := by rwa [xi_one_sub]
    exact ((xi_eq_zero_iff_of_pos_re (by simp; linarith)).mp hxi1).1
  have hle1 : ρ.re ≤ s.re := hs ρ hζ h0 h1
  have hle2 : (1 - ρ).re ≤ s.re := hs (1 - ρ) h1ρ_ζ (by simp; linarith) (by simp; linarith)
  simp at hle2
  linarith

end Part12

section Part3

open Complex MeasureTheory Metric Set Filter Topology
open scoped Real Topology


/-! ### 1. Lower bound on `riemannZeta₁ (2 + I * T)` -/

lemma sum_inv_sq_tail_le : ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℝ) ^ 2) ≤ 3 / 4 := by
  have hsumm : Summable (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℝ) ^ 2)) := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by simp
    have h2 := h1.comp_injective (add_left_injective 2)
    simpa [𝓒                , 𝔓           , 𝖀             ] using h2
  have hsplit : ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℝ) ^ 2) =
      (1 : ℝ) / ((0 + 2 : ℝ) ^ 2) + ∑' n : ℕ, (1 : ℝ) / ((n + 1 + 2 : ℝ) ^ 2) := by
    simpa [𝔓           ] using hsumm.tsum_eq_zero_add
  rw [hsplit]
  have htail : ∑' n : ℕ, (1 : ℝ) / ((n + 1 + 2 : ℝ) ^ 2) ≤ 1 / 2 := by
    have hsumm2 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 + 2 : ℝ) ^ 2)) := by
      have h := hsumm.comp_injective (add_left_injective 1)
      simpa [𝓒                , 𝔓           , add_assoc] using h
    refine hsumm2.tsum_le_of_sum_range_le (fun N => ?_)
    have htel : ∀ k : ℕ, (1 : ℝ) / ((k + 1 + 2 : ℝ) ^ 2) ≤
        (1 : ℝ) / (k + 2 : ℝ) - (1 : ℝ) / (k + 3 : ℝ) := by
      intro k
      have hk1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
      have heq : (1 : ℝ) / (k + 2 : ℝ) - (1 : ℝ) / (k + 3 : ℝ) =
          1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
        field_simp; ring
      rw [heq]
      have hle : ((k : ℝ) + 2) * ((k : ℝ) + 3) ≤ ((k : ℝ) + 1 + 2) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) hle
    calc ∑ k ∈ 𝓥            N, (1 : ℝ) / ((k + 1 + 2 : ℝ) ^ 2)
        ≤ ∑ k ∈ 𝓥            N, ((1 : ℝ) / (k + 2 : ℝ) - (1 : ℝ) / (k + 3 : ℝ)) :=
          𝓦                 (fun k _ => htel k)
      _ = (1 : ℝ) / (0 + 2 : ℝ) - (1 : ℝ) / (N + 2 : ℝ) := by
          have h3 : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 3) = (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 2) := by
            intro k; push_cast; ring
          simp_rw [h3]
          simpa using ĉ                     (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) N
      _ ≤ 1 / 2 := by
          have : (0 : ℝ) ≤ (1 : ℝ) / (N + 2 : ℝ) := by positivity
          linarith
  linarith

lemma norm_riemannZeta_two_add_I_ge (T : ℝ) : (1 / 4 : ℝ) ≤ ‖riemannZeta (2 + (T : ℂ) * I)‖ := by
  set c : ℂ := 2 + (T : ℂ) * I
  have hre : 1 < c.re := by simp [c]
  rw [zeta_eq_tsum_one_div_nat_cpow hre]
  have hc0 : c ≠ 0 := by intro h; have := congr_arg 𝒳          h; simp [c] at this
  have hnorm_term : ∀ n : ℕ, ‖(1 : ℂ) / (n : ℂ) ^ c‖ = (1 : ℝ) / (n : ℝ) ^ 2 := by
    intro n
    cases n with
    | zero => simp [𝔀                 hc0]
    | succ m =>
      rw [norm_div, norm_one, 𝓃                                (𝓲            m)]
      have hcre : c.re = 2 := by simp [c]
      rw [hcre, 𝓾            ]
  have hsumm_norm : Summable (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ c‖) := by
    simp_rw [hnorm_term]
    simp
  have hsumm : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ c) := hsumm_norm.of_norm
  have h1 : ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ c =
      (1 : ℂ) / ((0 : ℕ) : ℂ) ^ c + ∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ c :=
    hsumm.tsum_eq_zero_add
  have hsumm1 : Summable (fun n : ℕ => (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ c) :=
    hsumm.comp_injective (add_left_injective 1)
  have h2 : ∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ c =
      (1 : ℂ) / ((0 + 1 : ℕ) : ℂ) ^ c + ∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ c := by
    simpa [add_assoc] using hsumm1.tsum_eq_zero_add
  have hzero : (1 : ℂ) / ((0 : ℕ) : ℂ) ^ c = 0 := by simp [𝔀                 hc0]
  have hone : (1 : ℂ) / ((0 + 1 : ℕ) : ℂ) ^ c = 1 := by simp
  rw [h1, h2, hzero, hone, zero_add]
  have htail_norm : ‖∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ c‖ ≤ 3 / 4 := by
    have hsumm2 : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ c‖) := by
      have h := hsumm_norm.comp_injective (add_left_injective 2)
      simpa [𝓒                ] using h
    calc ‖∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ c‖
        ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ c‖ := norm_tsum_le_tsum_norm hsumm2
      _ = ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℝ) ^ 2) := by
          congr 1; ext n
          rw [hnorm_term (n + 2)]
          push_cast; rfl
      _ ≤ 3 / 4 := sum_inv_sq_tail_le
  have hrev := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ c))
  simp only [sub_neg_eq_add, norm_one, norm_neg] at hrev
  linarith

lemma norm_riemannZeta₁_two_add_I_ge (T : ℝ) : (1 / 4 : ℝ) ≤ ‖riemannZeta₁ (2 + (T : ℂ) * I)‖ := by
  set c : ℂ := 2 + (T : ℂ) * I
  have hc1 : c ≠ 1 := by intro h; have := congr_arg 𝒳          h; simp [c] at this
  have hrel : riemannZeta₁ c = (c - 1) * riemannZeta c := by
    rw [riemannZeta_eq_inv_sub_mul hc1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hc1), one_mul]
  rw [hrel, norm_mul]
  have h1 : (1 : ℝ) ≤ ‖c - 1‖ := by
    have := 𝓁                      (c - 1)
    have hre : (c - 1).re = 1 := by simp [c]; norm_num
    rw [hre, abs_of_pos one_pos] at this
    exact this
  have h2 := norm_riemannZeta_two_add_I_ge T
  nlinarith

/-! ### 2. Zero locations, conjugation symmetry, and non-identically-zero properties of `riemannZeta₁` -/

lemma riemannZeta₁_ne_zero_of_one_le_re {z : ℂ} (hz : 1 ≤ z.re) : riemannZeta₁ z ≠ 0 := by
  by_cases h1 : z = 1
  · subst h1; simp [riemannZeta₁_one]
  · intro h0
    have h := riemannZeta_eq_inv_sub_mul h1
    rw [h0, mul_zero] at h
    exact riemannZeta_ne_zero_of_one_le_re hz h

lemma riemannZeta₁_ne_zero_of_neg_one_lt_re_le_zero {z : ℂ} (h1 : -1 < z.re) (h2 : z.re ≤ 0) :
    riemannZeta₁ z ≠ 0 := by
  have hz1 : z ≠ 1 := by intro h; subst h; simp at h2; linarith
  intro h0
  have hζ : riemannZeta z = 0 := by rw [riemannZeta_eq_inv_sub_mul hz1, h0, mul_zero]
  by_cases hz0 : z = 0
  · subst hz0; rw [riemannZeta_zero] at hζ; norm_num at hζ
  · have hnat : ∀ n : ℕ, z ≠ -n := by
      intro n hn
      cases n with
      | zero => exact hz0 (by simpa using hn)
      | succ m =>
        have := congr_arg 𝒳          hn
        simp at this
        linarith
    have hfe := riemannZeta_one_sub hnat hz1
    rw [hζ, mul_zero] at hfe
    exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith) hfe

lemma riemannZeta₁_zero_re_cases {ρ : ℂ} (hρ : riemannZeta₁ ρ = 0) :
    ρ.re ≤ -1 ∨ (0 < ρ.re ∧ ρ.re < 1) := by
  by_cases h1 : ρ.re ≤ -1
  · exact Or.inl h1
  · right
    push Not at h1
    by_contra h
    have hcases : ρ.re ≤ 0 ∨ 1 ≤ ρ.re := by
      by_cases h0 : 0 < ρ.re
      · right; by_contra hlt; push Not at hlt; exact h ⟨h0, hlt⟩
      · left; linarith
    rcases hcases with hle0 | hge1
    · exact riemannZeta₁_ne_zero_of_neg_one_lt_re_le_zero h1 hle0 hρ
    · exact riemannZeta₁_ne_zero_of_one_le_re hge1 hρ

lemma analyticOrderAt_riemannZeta₁_ne_top (z : ℂ) : analyticOrderAt riemannZeta₁ z ≠ ⊤ := by
  intro htop
  rw [analyticOrderAt_eq_top] at htop
  have han : AnalyticOnNhd ℂ riemannZeta₁ univ := fun w _ => differentiable_riemannZeta₁.analyticAt w
  have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z) htop
  have h1 := heq (mem_univ (1 : ℂ))
  simp [riemannZeta₁_one] at h1

lemma meromorphicOrderAt_riemannZeta₁_ne_top (z : ℂ) : meromorphicOrderAt riemannZeta₁ z ≠ ⊤ := by
  have han : AnalyticAt ℂ riemannZeta₁ z := differentiable_riemannZeta₁.analyticAt z
  rw [han.meromorphicOrderAt_eq]
  intro h
  have htop : analyticOrderAt riemannZeta₁ z = ⊤ := by
    cases hord : analyticOrderAt riemannZeta₁ z with
    | top => rfl
    | coe n => simp [hord] at h
  exact analyticOrderAt_riemannZeta₁_ne_top z htop

lemma divisor_riemannZeta₁_apply {U : Set ℂ} {z : ℂ} (hz : z ∈ U) :
    MeromorphicOn.divisor riemannZeta₁ U z = ((analyticOrderAt riemannZeta₁ z).toNat : ℤ) := by
  have han : AnalyticOnNhd ℂ riemannZeta₁ U := fun w _ => differentiable_riemannZeta₁.analyticAt w
  rw [han.meromorphicOn.divisor_apply hz, (han z hz).meromorphicOrderAt_eq]
  have hne := analyticOrderAt_riemannZeta₁_ne_top z
  cases hord : analyticOrderAt riemannZeta₁ z with
  | top => exact absurd hord hne
  | coe n => simp

lemma riemannZeta₁_conj (z : ℂ) :
    riemannZeta₁ (starRingEnd ℂ z) = starRingEnd ℂ (riemannZeta₁ z) := by
  by_cases h1 : z = 1
  · subst h1; simp [riemannZeta₁_one]
  · have h1' : starRingEnd ℂ z ≠ 1 := by
      intro h; apply h1; simpa using congr_arg (starRingEnd ℂ) h
    have hrel : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul h1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr h1), one_mul]
    have hrel' : riemannZeta₁ (starRingEnd ℂ z) = (starRingEnd ℂ z - 1) * riemannZeta (starRingEnd ℂ z) := by
      rw [riemannZeta_eq_inv_sub_mul h1', ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr h1'), one_mul]
    rw [hrel', hrel, riemannZeta_conj, map_mul, map_sub, map_one]

lemma deriv_conj_eq_conj_deriv {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hconj : ∀ z, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) (z : ℂ) :
    deriv f (starRingEnd ℂ z) = starRingEnd ℂ (deriv f z) := by
  have hd : HasDerivAt f (deriv f z) z := (hf z).hasDerivAt
  have hd_conj : HasDerivAt f (starRingEnd ℂ (deriv f z)) (starRingEnd ℂ z) := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
    have hcont : Continuous (starRingEnd ℂ) := 𝖟                      
    have h1 := (hcont.tendsto (deriv f z)).comp hd
    have h2 : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).trans (by simp), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
    have h3 := h1.comp h2
    refine h3.congr (fun t => ?_)
    simp only [𝔏                  , smul_eq_mul, map_mul, map_inv₀, map_sub, ← hconj, map_add,
      ā                ]
  exact hd_conj.deriv

lemma norm_logDeriv_riemannZeta₁_conj (z : ℂ) :
    ‖deriv riemannZeta₁ (starRingEnd ℂ z) / riemannZeta₁ (starRingEnd ℂ z)‖ =
      ‖deriv riemannZeta₁ z / riemannZeta₁ z‖ := by
  rw [deriv_conj_eq_conj_deriv differentiable_riemannZeta₁ riemannZeta₁_conj,
      riemannZeta₁_conj, ← map_div₀, 𝔲                ]

/-! ### 3. Local zero count via Jensen's formula -/

lemma local_zero_count_bound
    (hZ1_strip : ∃ C > 0, ∀ z : ℂ, -6 ≤ z.re → z.re ≤ 10 →
      ‖riemannZeta₁ z‖ ≤ C * (1 + |z.im|) ^ (10 : ℝ)) :
    ∃ C₁ > 0, ∀ T : ℝ,
      ∑ᶠ u, (MeromorphicOn.divisor riemannZeta₁ (closedBall (2 + (T : ℂ) * I) 4) u : ℝ) ≤
        C₁ * 𝒜        (2 + |T|) := by
  obtain ⟨C, hC, hstrip⟩ := hZ1_strip
  set C' : ℝ := max 1 (C * (9 : ℝ) ^ (10 : ℝ))
  have hC'1 : 1 ≤ C' := le_max_left _ _
  have hC1_pos : 0 < (𝒜        (4 * C') / 𝒜        2 + 10) / 𝒜        2 + 1 := by
    have hlog2 : 0 < 𝒜        2 := 𝒽            (by norm_num)
    have h4C' : 1 ≤ 4 * C' := by linarith
    have hlog4C' : 0 ≤ 𝒜        (4 * C') := 𝒲               h4C'
    positivity
  refine ⟨(𝒜        (4 * C') / 𝒜        2 + 10) / 𝒜        2 + 1, hC1_pos, fun T => ?_⟩
  set c : ℂ := 2 + (T : ℂ) * I
  set M : ℝ := C' * (2 + |T|) ^ (10 : ℝ)
  have h2T : (2 : ℝ) ≤ 2 + |T| := by linarith [abs_nonneg T]
  have hM1 : 1 ≤ M := by
    have hpow : (1 : ℝ) ≤ (2 + |T|) ^ (10 : ℝ) := 𝓑                (by linarith) (by norm_num)
    nlinarith
  have hfc_ge : (1 / 4 : ℝ) ≤ ‖riemannZeta₁ c‖ := norm_riemannZeta₁_two_add_I_ge T
  have hfc_ne : riemannZeta₁ c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hfc_ge; norm_num at hfc_ge
  have hbound : ∀ z ∈ sphere c |(8 : ℝ)|, ‖riemannZeta₁ z‖ ≤ M := by
    intro z hz
    rw [mem_sphere_iff_norm, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at hz
    have hre_abs : |z.re - 2| ≤ 8 := by
      have := 𝓁                      (z - c)
      simpa [c, hz] using this
    have him_abs : |z.im - T| ≤ 8 := by
      have := 𝓂                      (z - c)
      simpa [c, hz] using this
    have hre1 : -6 ≤ z.re := by linarith [(abs_le.mp hre_abs).1]
    have hre2 : z.re ≤ 10 := by linarith [(abs_le.mp hre_abs).2]
    have him_le : 1 + |z.im| ≤ 9 * (2 + |T|) := by
      have h1 : |z.im| ≤ |T| + 8 := by linarith [abs_sub_abs_le_abs_sub z.im T]
      linarith [abs_nonneg T]
    calc ‖riemannZeta₁ z‖
        ≤ C * (1 + |z.im|) ^ (10 : ℝ) := hstrip z hre1 hre2
      _ ≤ C * (9 * (2 + |T|)) ^ (10 : ℝ) := by gcongr
      _ = (C * (9 : ℝ) ^ (10 : ℝ)) * (2 + |T|) ^ (10 : ℝ) := by
          rw [𝔊             (by norm_num) (by positivity)]; ring
      _ ≤ C' * (2 + |T|) ^ (10 : ℝ) := by
          gcongr; exact le_max_right _ _
  have hjensen := AnalyticOnNhd.sum_divisor_le (c := c) (r := 4) (R := 8) (M := M)
    (by norm_num) (by norm_num) hM1
    (fun z _ => differentiable_riemannZeta₁.analyticAt z) hfc_ne hbound
  have hcast : ∑ᶠ u, (MeromorphicOn.divisor riemannZeta₁ (closedBall c 4) u : ℝ) =
      ((∑ᶠ u, MeromorphicOn.divisor riemannZeta₁ (closedBall c 4) u : ℤ) : ℝ) := by
    exact (map_finsum (Int.castRingHom ℝ)
      ((MeromorphicOn.divisor riemannZeta₁ (closedBall c 4)).finiteSupport
        (isCompact_closedBall c 4))).symm
  rw [hcast]
  have h4abs : |(4 : ℝ)| = 4 := by norm_num
  rw [h4abs] at hjensen
  have hlog2_pos : 0 < 𝒜        2 := 𝒽            (by norm_num)
  have hlogT_ge : 𝒜        2 ≤ 𝒜        (2 + |T|) := 𝓅               (by norm_num) h2T
  have h8div4 : (8 : ℝ) / 4 = 2 := by norm_num
  rw [h8div4] at hjensen
  have hdiv_le : M / ‖riemannZeta₁ c‖ ≤ 4 * C' * (2 + |T|) ^ (10 : ℝ) := by
    have : M / ‖riemannZeta₁ c‖ ≤ M / (1 / 4) := by gcongr
    linarith [show M / (1 / 4 : ℝ) = 4 * C' * (2 + |T|) ^ (10 : ℝ) by ring]
  have hlog_le : 𝒜        (M / ‖riemannZeta₁ c‖) ≤ 𝒜        (4 * C') + 10 * 𝒜        (2 + |T|) := by
    calc 𝒜        (M / ‖riemannZeta₁ c‖)
        ≤ 𝒜        (4 * C' * (2 + |T|) ^ (10 : ℝ)) :=
          𝓅               (by positivity) hdiv_le
      _ = 𝒜        (4 * C') + 𝒜        ((2 + |T|) ^ (10 : ℝ)) :=
          𝕚            (by positivity) (by positivity)
      _ = 𝒜        (4 * C') + 10 * 𝒜        (2 + |T|) := by
          rw [𝔍             (by positivity)]
  have h4C'_nonneg : 0 ≤ 𝒜        (4 * C') := 𝒲               (by linarith)
  have hstep : 𝒜        (4 * C') ≤ (𝒜        (4 * C') / 𝒜        2) * 𝒜        (2 + |T|) := by
    calc 𝒜        (4 * C') = (𝒜        (4 * C') / 𝒜        2) * 𝒜        2 := by
          field_simp [hlog2_pos.ne']
      _ ≤ (𝒜        (4 * C') / 𝒜        2) * 𝒜        (2 + |T|) := by gcongr
  calc ((∑ᶠ u, MeromorphicOn.divisor riemannZeta₁ (closedBall c 4) u : ℤ) : ℝ)
      ≤ 𝒜        (M / ‖riemannZeta₁ c‖) / 𝒜        2 := hjensen
    _ ≤ (𝒜        (4 * C') + 10 * 𝒜        (2 + |T|)) / 𝒜        2 := by gcongr
    _ ≤ ((𝒜        (4 * C') / 𝒜        2 + 10) * 𝒜        (2 + |T|)) / 𝒜        2 := by
        gcongr; linarith
    _ = ((𝒜        (4 * C') / 𝒜        2 + 10) / 𝒜        2) * 𝒜        (2 + |T|) := by ring
    _ ≤ ((𝒜        (4 * C') / 𝒜        2 + 10) / 𝒜        2 + 1) * 𝒜        (2 + |T|) := by
        nlinarith

/-! ### 4. Logarithmic derivative of a finite polynomial product -/

lemma hasDerivAt_finset_prod_sub_pow (S : Finset ℂ) (m : ℂ → ℕ) (z : ℂ)
    (hz : ∀ ρ ∈ S, z ≠ ρ) :
    HasDerivAt (fun w => ∏ ρ ∈ S, (w - ρ) ^ m ρ)
      ((∏ ρ ∈ S, (z - ρ) ^ m ρ) * ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)) z := by
  classical
  induction S using 𝔪                   with
  | empty =>
    simpa using hasDerivAt_const z (1 : ℂ)
  | @insert a s ha ih =>
    have ha_ne : z ≠ a := hz a (𝓖                      a s)
    have hs_ne : ∀ ρ ∈ s, z ≠ ρ := fun ρ hρ => hz ρ (𝒷                        hρ)
    have h1 : HasDerivAt (fun w => (w - a) ^ m a) ((m a : ℂ) * (z - a) ^ (m a - 1)) z := by
      have hsub : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
      simpa using hsub.fun_pow (m a)
    have h2 := ih hs_ne
    have hprod := h1.mul h2
    have hfun : (fun w => ∏ ρ ∈ insert a s, (w - ρ) ^ m ρ) =
        (fun w => (w - a) ^ m a * ∏ ρ ∈ s, (w - ρ) ^ m ρ) := by
      ext w; rw [𝕦                  ha]
    rw [hfun]
    refine hprod.congr_deriv ?_
    rw [𝕦                  ha, 𝓵                 ha]
    have hza : z - a ≠ 0 := sub_ne_zero.mpr ha_ne
    have hpow : (m a : ℂ) * (z - a) ^ (m a - 1) = (z - a) ^ m a * ((m a : ℂ) / (z - a)) := by
      cases hm : m a with
      | zero => simp
      | succ k =>
        simp only [𝕳                 , pow_succ]
        field_simp [hza]
    rw [hpow]
    ring

/-! ### 5. Helper: `ball z ε ∩ ball c R` is nonempty whenever `z ∈ closedBall c R` and `ε, R > 0` -/

lemma inter_ball_nonempty_of_mem_closedBall {z c : ℂ} {ε R : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hz : z ∈ closedBall c R) :
    (ball z ε ∩ ball c R).Nonempty := by
  by_cases hlt : dist z c < R
  · exact ⟨z, mem_ball_self hε, hlt⟩
  · have hdistR : dist z c = R := le_antisymm (mem_closedBall.mp hz) (not_lt.mp hlt)
    set t : ℝ := min (ε / 2) (R / 2) / R
    have hmin_pos : 0 < min (ε / 2) (R / 2) := lt_min (by linarith) (by linarith)
    have ht0 : 0 < t := div_pos hmin_pos hR
    have ht1 : t ≤ 1 / 2 := by
      have : min (ε / 2) (R / 2) ≤ R / 2 := min_le_right _ _
      rw [div_le_iff₀ hR]; linarith
    refine ⟨(1 - t : ℝ) • z + (t : ℝ) • c, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]
      have hsub : (1 - t : ℝ) • z + (t : ℝ) • c - z = (t : ℝ) • (c - z) := by
        simp only [𝕧                ]; push_cast; ring
      rw [hsub, norm_smul, 𝓏                   ht0.le, ← dist_eq_norm, dist_comm, hdistR]
      have : t * R = min (ε / 2) (R / 2) := div_mul_cancel₀ _ hR.ne'
      rw [this]
      have : min (ε / 2) (R / 2) ≤ ε / 2 := min_le_left _ _
      linarith
    · rw [mem_ball, dist_eq_norm]
      have hsub : (1 - t : ℝ) • z + (t : ℝ) • c - c = (1 - t : ℝ) • (z - c) := by
        simp only [𝕧                ]; push_cast; ring
      rw [hsub, norm_smul, 𝓏                   (by linarith), ← dist_eq_norm, hdistR]
      nlinarith

/-! ### 6. Landau's local partial fraction bound on `closedBall (2 + I * T) 3` -/

lemma landau_local_partial_fraction
    (hZ1_strip : ∃ C > 0, ∀ z : ℂ, -6 ≤ z.re → z.re ≤ 10 →
      ‖riemannZeta₁ z‖ ≤ C * (1 + |z.im|) ^ (10 : ℝ)) :
    ∃ C > 0, ∀ T : ℝ,
      let c : ℂ := 2 + (T : ℂ) * I
      let D := MeromorphicOn.divisor riemannZeta₁ (closedBall c 4)
      let S : Finset ℂ := (D.finiteSupport (isCompact_closedBall c 4)).toFinset
      ∀ z ∈ closedBall c 3, riemannZeta₁ z ≠ 0 →
        ‖deriv riemannZeta₁ z / riemannZeta₁ z -
          ∑ ρ ∈ S, ((D ρ : ℂ) / (z - ρ))‖ ≤ C * 𝒜        (2 + |T|) := by
  classical
  obtain ⟨C, hC, hstrip⟩ := hZ1_strip
  set C' : ℝ := max 1 (C * (9 : ℝ) ^ (10 : ℝ))
  have hC'1 : 1 ≤ C' := le_max_left _ _
  have hlog2_pos : 0 < 𝒜        2 := 𝒽            (by norm_num)
  have hC_out_pos : 0 < 28 * (𝒜        (4 * C') / 𝒜        2 + 10) + 1 := by
    have : 0 ≤ 𝒜        (4 * C') := 𝒲               (by linarith)
    positivity
  refine ⟨28 * (𝒜        (4 * C') / 𝒜        2 + 10) + 1, hC_out_pos, fun T => ?_⟩
  dsimp only
  set c : ℂ := 2 + (T : ℂ) * I
  set D := MeromorphicOn.divisor riemannZeta₁ (closedBall c 4)
  set hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c 4)
  set S : Finset ℂ := hfin.toFinset
  set m : ℂ → ℕ := fun ρ => (D ρ).toNat
  have hD_nonneg : ∀ ρ, 0 ≤ D ρ := by
    intro ρ
    by_cases hmem : ρ ∈ closedBall c 4
    · rw [divisor_riemannZeta₁_apply hmem]; positivity
    · have : ρ ∉ D.support := fun h => hmem (D.supportWithinDomain h)
      simp only [𝒹                   , ne_eq, not_not] at this
      rw [this]
  have hm_cast : ∀ ρ, (m ρ : ℤ) = D ρ := fun ρ => Int.toNat_of_nonneg (hD_nonneg ρ)
  have hm_castC : ∀ ρ, (m ρ : ℂ) = (D ρ : ℂ) := fun ρ => by exact_mod_cast hm_cast ρ
  set P : ℂ → ℂ := fun w => ∏ ρ ∈ S, (w - ρ) ^ m ρ
  have hP_diff : Differentiable ℂ P := by
    intro w
    change DifferentiableAt ℂ (fun x => ∏ ρ ∈ S, (x - ρ) ^ m ρ) w
    exact DifferentiableAt.fun_finsetProd (fun ρ _ => by fun_prop)
  -- Extract zeros on closedBall c 4
  have hZ1_an : AnalyticOnNhd ℂ riemannZeta₁ (closedBall c 4) :=
    fun z _ => differentiable_riemannZeta₁.analyticAt z
  have hZ1_mero : MeromorphicOn riemannZeta₁ (closedBall c 4) := hZ1_an.meromorphicOn
  obtain ⟨g₁, hg₁_an, hg₁_ne, hfac⟩ :=
    hZ1_mero.extract_zeros_poles (fun u => meromorphicOrderAt_riemannZeta₁_ne_top u.1) hfin
  -- Relate the finprod in extract_zeros_poles to our polynomial P
  have hfinprod_eq : ∀ w : ℂ, (∏ᶠ u, (fun x => x - u) ^ D u) w = P w := by
    intro w
    have hmul_supp_fn : 𝖊                            (fun u => (fun x : ℂ => x - u) ^ D u) := by
      refine hfin.subset (fun u hu => ?_)
      simp only [𝕆                      ] at hu
      rw [𝒹                   ]
      intro h0
      apply hu
      simp [h0]
    have hfn : ∀ u : ℂ, ((fun x : ℂ => x - u) ^ D u) w = (w - u) ^ m u := by
      intro u
      rw [← hm_cast u, zpow_natCast]
      simp [Pi.pow_apply]
    rw [finprod_apply hmul_supp_fn]
    simp_rw [hfn]
    have hsupp : 𝖈                   (fun u => (w - u) ^ m u) ⊆ (S : Set ℂ) := by
      intro u hu
      simp only [𝕆                      ] at hu
      have hDu : D u ≠ 0 := by
        intro h0
        apply hu
        have hm0 : m u = 0 := by simp [m, h0]
        simp [hm0]
      exact hfin.mem_toFinset.mpr hDu
    exact finprod_eq_prod_of_mulSupport_subset _ hsupp
  -- Define global entire function g extending g₁
  let g : ℂ → ℂ := fun w => if w ∈ closedBall c 4 then g₁ w else riemannZeta₁ w / P w
  have hP_ne_outside : ∀ w, w ∉ closedBall c 4 → P w ≠ 0 := by
    intro w hw
    apply 𝕎.mpr                      
    intro ρ hρ
    apply pow_ne_zero
    apply sub_ne_zero.mpr
    intro heq
    subst heq
    have hmem : w ∈ D.support := hfin.mem_toFinset.mp hρ
    exact hw (D.supportWithinDomain hmem)
  -- Key identity: riemannZeta₁ = P * g₁ on closedBall c 4
  have hfac_on_cb : ∀ z ∈ closedBall c 4, riemannZeta₁ z = P z * g₁ z := by
    intro z hz
    have hcont1 : ContinuousOn riemannZeta₁ (closedBall c 4) :=
      differentiable_riemannZeta₁.continuous.continuousOn
    have hcont2 : ContinuousOn (fun w => P w * g₁ w) (closedBall c 4) :=
      hP_diff.continuous.continuousOn.mul hg₁_an.continuousOn
    have hEqCod : riemannZeta₁ =ᶠ[codiscreteWithin (closedBall c 4)] (fun w => P w * g₁ w) := by
      filter_upwards [hfac] with w hw
      have hw' : riemannZeta₁ w = (∏ᶠ u, (fun x => x - u) ^ D u) w * g₁ w := by
        simpa [Pi.smul_apply, smul_eq_mul] using hw
      rw [hw', hfinprod_eq w]
    have hmem_cl : z ∈ closure {w ∈ closedBall c 4 | riemannZeta₁ w = P w * g₁ w} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨w₀, hw₀z, hw₀c⟩ := inter_ball_nonempty_of_mem_closedBall hε (by norm_num : (0 : ℝ) < 4) hz
      have hopen : IsOpen (ball z ε ∩ ball c 4) := isOpen_ball.inter isOpen_ball
      have hsub_cb : ball z ε ∩ ball c 4 ⊆ closedBall c 4 :=
        inter_subset_right.trans ball_subset_closedBall
      have hcod_mem : {w | riemannZeta₁ w = P w * g₁ w} ∈ codiscreteWithin (closedBall c 4) := hEqCod
      rw [mem_codiscreteWithin] at hcod_mem
      have hdisj := hcod_mem w₀ (hsub_cb ⟨hw₀z, hw₀c⟩)
      rw [Ĝ                              ] at hdisj
      rw [mem_nhdsWithin] at hdisj
      obtain ⟨V, hVopen, hw₀V, hVsub⟩ := hdisj
      have hUopen : IsOpen (V ∩ (ball z ε ∩ ball c 4)) := hVopen.inter hopen
      have hUw₀ : w₀ ∈ V ∩ (ball z ε ∩ ball c 4) := ⟨hw₀V, hw₀z, hw₀c⟩
      obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hUopen w₀ hUw₀
      set w := w₀ + ((δ / 2 : ℝ) : ℂ)
      have hw_mem : w ∈ V ∩ (ball z ε ∩ ball c 4) := by
        apply hδball
        rw [mem_ball, dist_eq_norm]
        simp only [w, add_sub_cancel_left, 𝒱                , 𝒬               ,
          abs_of_pos (half_pos hδpos)]
        linarith
      have hw_ne : w ≠ w₀ := by
        intro h; have := congr_arg 𝒳          h; simp [w] at this; linarith
      have hw_eq : riemannZeta₁ w = P w * g₁ w := by
        have hnot := hVsub ⟨hw_mem.1, hw_ne⟩
        simp only [mem_compl_iff, Set.mem_sdiff, mem_ofPred_eq, not_and, not_not] at hnot
        exact hnot (hsub_cb hw_mem.2)
      refine ⟨w, ⟨hsub_cb hw_mem.2, hw_eq⟩, ?_⟩
      exact dist_comm w z ▸ hw_mem.2.1
    have hlim1 : Tendsto riemannZeta₁ (𝓝[{w ∈ closedBall c 4 | riemannZeta₁ w = P w * g₁ w}] z)
        (𝓝 (riemannZeta₁ z)) :=
      (hcont1 z hz).mono_left (nhdsWithin_mono z (fun w hw => hw.1))
    have hlim2 : Tendsto (fun w => P w * g₁ w) (𝓝[{w ∈ closedBall c 4 | riemannZeta₁ w = P w * g₁ w}] z)
        (𝓝 (P z * g₁ z)) :=
      (hcont2 z hz).mono_left (nhdsWithin_mono z (fun w hw => hw.1))
    have hlim1' : Tendsto riemannZeta₁ (𝓝[{w ∈ closedBall c 4 | riemannZeta₁ w = P w * g₁ w}] z)
        (𝓝 (P z * g₁ z)) :=
      hlim2.congr' (by filter_upwards [self_mem_nhdsWithin] with w hw; exact hw.2.symm)
    have : (𝓝[{w ∈ closedBall c 4 | riemannZeta₁ w = P w * g₁ w}] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
    exact tendsto_nhds_unique hlim1 hlim1'
  -- Prove g is entire and riemannZeta₁ = P * g everywhere
  have hg_entire : Differentiable ℂ g := by
    intro z
    by_cases hz : z ∈ closedBall c 4
    · have hg₁z : AnalyticAt ℂ g₁ z := hg₁_an z hz
      obtain ⟨r, hr_pos, hr_an⟩ := Metric.eventually_nhds_iff.mp hg₁z.eventually_analyticAt
      have hball_eq : ∀ w ∈ ball z r, riemannZeta₁ w = P w * g₁ w := by
        have h1 : AnalyticOnNhd ℂ (fun w => riemannZeta₁ w - P w * g₁ w) (ball z r) := by
          intro w hw
          exact (differentiable_riemannZeta₁.analyticAt w).sub
            ((hP_diff.analyticAt w).mul (hr_an (mem_ball.mp hw)))
        obtain ⟨w₀, hw₀r, hw₀c⟩ := inter_ball_nonempty_of_mem_closedBall hr_pos (by norm_num : (0 : ℝ) < 4) hz
        have hev0 : (fun w => riemannZeta₁ w - P w * g₁ w) =ᶠ[𝓝 w₀] 0 := by
          filter_upwards [(isOpen_ball.inter isOpen_ball).mem_nhds ⟨hw₀r, hw₀c⟩] with w hw
          simp [hfac_on_cb w (ball_subset_closedBall hw.2)]
        have hzero := h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball z r).isPreconnected hw₀r hev0
        intro w hw
        exact sub_eq_zero.mp (hzero hw)
      have hg_eq : g =ᶠ[𝓝 z] g₁ := by
        filter_upwards [ball_mem_nhds z hr_pos] with w hw
        by_cases hwc : w ∈ closedBall c 4
        · dsimp only [g]; rw [if_pos hwc]
        · dsimp only [g]; rw [if_neg hwc, hball_eq w hw, mul_div_cancel_left₀ _ (hP_ne_outside w hwc)]
      exact hg₁z.differentiableAt.congr_of_eventuallyEq hg_eq
    · have hopen : IsOpen (closedBall c 4)ᶜ := isClosed_closedBall.isOpen_compl
      have hg_eq : g =ᶠ[𝓝 z] (fun w => riemannZeta₁ w / P w) := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        dsimp only [g]; rw [if_neg hw]
      exact ((differentiable_riemannZeta₁ z).div (hP_diff z) (hP_ne_outside z hz)).congr_of_eventuallyEq hg_eq
  have hg_ne_cb : ∀ w ∈ closedBall c 4, g w ≠ 0 := by
    intro w hw; dsimp only [g]; rw [if_pos hw]; exact hg₁_ne ⟨w, hw⟩
  have hZ1_eq_Pg : ∀ w : ℂ, riemannZeta₁ w = P w * g w := by
    intro w
    by_cases hw : w ∈ closedBall c 4
    · dsimp only [g]; rw [if_pos hw]; exact hfac_on_cb w hw
    · dsimp only [g]; rw [if_neg hw, mul_div_cancel₀ _ (hP_ne_outside w hw)]
  -- Normalize h(w) = g(w) / g(c)
  have hgc_ne : g c ≠ 0 := hg_ne_cb c (mem_closedBall_self (by norm_num))
  let h : ℂ → ℂ := fun w => g w / g c
  have hh_diff : Differentiable ℂ h := hg_entire.div_const (g c)
  have hh_c : h c = 1 := div_self hgc_ne
  have hh_ne_cb : ∀ w ∈ closedBall c 4, h w ≠ 0 := fun w hw => div_ne_zero (hg_ne_cb w hw) hgc_ne
  -- Maximum modulus bound on h on closedBall c 8
  set M : ℝ := C' * (2 + |T|) ^ (10 : ℝ)
  have h2T : (2 : ℝ) ≤ 2 + |T| := by linarith [abs_nonneg T]
  have hM1 : 1 ≤ M := by
    have hpow : (1 : ℝ) ≤ (2 + |T|) ^ (10 : ℝ) := 𝓑                (by linarith) (by norm_num)
    nlinarith
  have hfc_ge : (1 / 4 : ℝ) ≤ ‖riemannZeta₁ c‖ := norm_riemannZeta₁_two_add_I_ge T
  have hfc_ne : riemannZeta₁ c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hfc_ge; norm_num at hfc_ge
  have hPc_ne : P c ≠ 0 := by
    intro h0; apply hfc_ne; rw [hZ1_eq_Pg c, h0, zero_mul]
  have hh_sphere8 : ∀ w ∈ sphere c 8, ‖h w‖ ≤ 4 * M := by
    intro w hw
    have hw_dist : ‖w - c‖ = 8 := by simpa [mem_sphere_iff_norm] using hw
    have hw_out : w ∉ closedBall c 4 := by
      rw [mem_closedBall, dist_eq_norm, hw_dist]; norm_num
    have hPw_ne : P w ≠ 0 := hP_ne_outside w hw_out
    have hh_eq : h w = (riemannZeta₁ w / riemannZeta₁ c) * (P c / P w) := by
      simp only [h]
      rw [hZ1_eq_Pg w, hZ1_eq_Pg c]
      field_simp [hPw_ne, hPc_ne, hgc_ne]
    have hP_ratio : ‖P c / P w‖ ≤ 1 := by
      rw [norm_div]
      refine div_le_one_of_le₀ ?_ (norm_nonneg _)
      simp only [P, norm_prod, norm_pow]
      refine đ                   (fun ρ _ => by positivity) (fun ρ hρ => ?_)
      have hρ_cb : ρ ∈ closedBall c 4 := D.supportWithinDomain (hfin.mem_toFinset.mp hρ)
      have hρ_dist : ‖c - ρ‖ ≤ 4 := by
        rw [← dist_eq_norm, dist_comm]; exact mem_closedBall.mp hρ_cb
      have hwρ_ge : 4 ≤ ‖w - ρ‖ := by
        have htri : ‖w - c‖ ≤ ‖w - ρ‖ + ‖ρ - c‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (w - ρ) (ρ - c)
        rw [hw_dist, norm_sub_rev ρ c] at htri
        linarith
      gcongr
      linarith
    have hZ1_w : ‖riemannZeta₁ w‖ ≤ M := by
      have hre_abs : |w.re - 2| ≤ 8 := by
        have := 𝓁                      (w - c); simpa [c, hw_dist] using this
      have him_abs : |w.im - T| ≤ 8 := by
        have := 𝓂                      (w - c); simpa [c, hw_dist] using this
      have hre1 : -6 ≤ w.re := by linarith [(abs_le.mp hre_abs).1]
      have hre2 : w.re ≤ 10 := by linarith [(abs_le.mp hre_abs).2]
      have him_le : 1 + |w.im| ≤ 9 * (2 + |T|) := by
        have h1 : |w.im| ≤ |T| + 8 := by linarith [abs_sub_abs_le_abs_sub w.im T]
        linarith [abs_nonneg T]
      calc ‖riemannZeta₁ w‖
          ≤ C * (1 + |w.im|) ^ (10 : ℝ) := hstrip w hre1 hre2
        _ ≤ C * (9 * (2 + |T|)) ^ (10 : ℝ) := by gcongr
        _ = (C * (9 : ℝ) ^ (10 : ℝ)) * (2 + |T|) ^ (10 : ℝ) := by
            rw [𝔊             (by norm_num) (by positivity)]; ring
        _ ≤ C' * (2 + |T|) ^ (10 : ℝ) := by gcongr; exact le_max_right _ _
    rw [hh_eq, norm_mul, norm_div]
    calc (‖riemannZeta₁ w‖ / ‖riemannZeta₁ c‖) * ‖P c / P w‖
        ≤ (M / (1 / 4)) * 1 := by gcongr
      _ = 4 * M := by ring
  have hh_bound_ball4 : ∀ w ∈ ball c 4, ‖h w‖ ≤ 4 * M := by
    intro w hw
    have hw_cb8 : w ∈ closedBall c 8 := by
      rw [mem_closedBall]; linarith [mem_ball.mp hw]
    exact 𝔚                                              isBounded_ball
      hh_diff.diffContOnCl (fun u hu => by
        rw [frontier_ball c (by norm_num : (8 : ℝ) ≠ 0)] at hu
        exact hh_sphere8 u hu)
      (by rwa [closure_ball c (by norm_num : (8 : ℝ) ≠ 0)])
  -- Holomorphic logarithm L of h on ball c 4
  have hlogderiv_diff : DifferentiableOn ℂ (fun w => deriv h w / h w) (ball c 4) := by
    intro w hw
    exact (((hh_diff.analyticAt w).deriv.differentiableAt).div (hh_diff w)
      (hh_ne_cb w (ball_subset_closedBall hw))).differentiableWithinAt
  obtain ⟨L₀, hL₀⟩ := hlogderiv_diff.isExactOn_ball
  let L : ℂ → ℂ := fun w => L₀ w - L₀ c
  have hLc : L c = 0 := sub_self _
  have hL_deriv : ∀ w ∈ ball c 4, HasDerivAt L (deriv h w / h w) w := by
    intro w hw
    simpa [L] using (hL₀ w hw).sub_const (L₀ c)
  have hh_eq_expL : ∀ w ∈ ball c 4, h w = 𝒩           (L w) := by
    let φ : ℂ → ℂ := fun w => h w * 𝒩           (-L w)
    have hφ_deriv : ∀ w ∈ ball c 4, deriv φ w = 0 := by
      intro w hw
      have hd1 : HasDerivAt h (deriv h w) w := (hh_diff w).hasDerivAt
      have hd2 : HasDerivAt (fun u => 𝒩           (-L u))
          (𝒩           (-L w) * -(deriv h w / h w)) w := by
        simpa [mul_comm] using ((hL_deriv w hw).neg).cexp
      have hdφ : HasDerivAt φ
          (deriv h w * 𝒩           (-L w) + h w * (𝒩           (-L w) * -(deriv h w / h w))) w :=
        hd1.mul hd2
      rw [hdφ.deriv]
      have hhw : h w ≠ 0 := hh_ne_cb w (ball_subset_closedBall hw)
      field_simp [hhw]
      ring
    have hφ_diff : DifferentiableOn ℂ φ (ball c 4) := by
      intro w hw
      have hd1 : DifferentiableAt ℂ h w := hh_diff w
      have hd2 : DifferentiableAt ℂ (fun u => 𝒩           (-L u)) w :=
        ((hL_deriv w hw).differentiableAt.neg).cexp
      exact (hd1.mul hd2).differentiableWithinAt
    intro w hw
    have heq := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c 4).isPreconnected hφ_diff
      hφ_deriv hw (mem_ball_self (by norm_num : (0 : ℝ) < 4))
    simp only [φ, hh_c, hLc, neg_zero, 𝔇               , mul_one] at heq
    calc h w = (h w * 𝒩           (-L w)) * 𝒩           (L w) := by
          rw [mul_assoc, ← 𝔹              , neg_add_cancel, 𝔇               , mul_one]
      _ = 𝒩           (L w) := by rw [heq, one_mul]
  -- Apply Borel-Carathéodory to w ↦ L (c + w) on ball 0 4
  set M_bc : ℝ := 𝒜        (4 * M)
  have hM_bc_pos : 0 < M_bc := 𝒽            (by linarith)
  have hL_bc : ∀ w ∈ closedBall c (7 / 2), ‖L w‖ ≤ 14 * M_bc := by
    intro w hw
    have hshift_diff : DifferentiableOn ℂ (fun u => L (c + u)) (ball 0 4) := by
      intro u hu
      have hcu : c + u ∈ ball c 4 := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact mem_ball_zero_iff.mp hu
      have hd : HasDerivAt (fun v => L (c + v)) (deriv h (c + u) / h (c + u)) u := by
        simpa [𝓒                ] using (hL_deriv (c + u) hcu).comp u ((hasDerivAt_id u).const_add c)
      exact hd.differentiableAt.differentiableWithinAt
    have hshift_re : Set.MapsTo (fun u => L (c + u)) (ball 0 4) {z | z.re ≤ M_bc} := by
      intro u hu
      simp only [Set.mem_ofPred_eq]
      have hcu : c + u ∈ ball c 4 := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact mem_ball_zero_iff.mp hu
      have hexp : 𝒢        (L (c + u)).re ≤ 4 * M := by
        rw [← 𝔅               , ← hh_eq_expL (c + u) hcu]
        exact hh_bound_ball4 (c + u) hcu
      exact (Ĩ                      (by positivity)).mpr hexp
    have hu_mem : w - c ∈ ball (0 : ℂ) 4 := by
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      linarith [mem_closedBall.mp hw]
    have hbc := 𝔵                              hM_bc_pos hshift_diff hshift_re
      (by norm_num : (0 : ℝ) < 4) hu_mem (by simp [hLc])
    simp only [add_sub_cancel] at hbc
    have hwc_le : ‖w - c‖ ≤ 7 / 2 := by rw [← dist_eq_norm]; exact mem_closedBall.mp hw
    have hdenom : (1 / 2 : ℝ) ≤ 4 - ‖w - c‖ := by linarith
    calc ‖L w‖ ≤ 2 * M_bc * ‖w - c‖ / (4 - ‖w - c‖) := hbc
      _ ≤ 2 * M_bc * (7 / 2) / (1 / 2) := by gcongr
      _ = 14 * M_bc := by ring
  -- Apply Cauchy derivative bound at z ∈ closedBall c 3 with radius 1 / 2
  intro z hz hZ1_ne
  have hz_ball4 : z ∈ ball c 4 := by rw [mem_ball]; linarith [mem_closedBall.mp hz]
  have hL_diff_cl : DiffContOnCl ℂ L (ball z (1 / 2)) := by
    have hsub : closedBall z (1 / 2) ⊆ ball c 4 := by
      intro w hw
      rw [mem_ball]
      calc dist w c ≤ dist w z + dist z c := dist_triangle w z c
        _ ≤ 1 / 2 + 3 := add_le_add (mem_closedBall.mp hw) (mem_closedBall.mp hz)
        _ < 4 := by norm_num
    have hdiff_on : DifferentiableOn ℂ L (closedBall z (1 / 2)) :=
      fun w hw => (hL_deriv w (hsub hw)).differentiableAt.differentiableWithinAt
    rw [← closure_ball z (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hdiff_on
    exact ⟨hdiff_on.mono subset_closure, hdiff_on.continuousOn⟩
  have hL_sphere : ∀ w ∈ sphere z (1 / 2), ‖L w‖ ≤ 14 * M_bc := by
    intro w hw
    apply hL_bc w
    rw [mem_closedBall]
    calc dist w c ≤ dist w z + dist z c := dist_triangle w z c
      _ ≤ 1 / 2 + 3 := add_le_add (mem_sphere.mp hw).le (mem_closedBall.mp hz)
      _ = 7 / 2 := by norm_num
  have hderivL_le : ‖deriv L z‖ ≤ 28 * M_bc := by
    have h := 𝓠                                                  (by norm_num : (0 : ℝ) < 1 / 2)
      hL_diff_cl hL_sphere
    linarith
  -- Identify deriv L z = deriv riemannZeta₁ z / riemannZeta₁ z - ∑ ρ ∈ S, D ρ / (z - ρ)
  have hz_not_in_S : ∀ ρ ∈ S, z ≠ ρ := by
    intro ρ hρ heq
    subst heq
    have hD_pos : 0 < D z := lt_of_le_of_ne (hD_nonneg z) (Ne.symm (hfin.mem_toFinset.mp hρ))
    have hmem : z ∈ closedBall c 4 := ball_subset_closedBall hz_ball4
    rw [divisor_riemannZeta₁_apply hmem] at hD_pos
    have hord_ne0 : analyticOrderAt riemannZeta₁ z ≠ 0 := by
      intro h0; simp [h0] at hD_pos
    have h0 := ((differentiable_riemannZeta₁.analyticAt z).analyticOrderAt_ne_zero).mp hord_ne0
    exact hZ1_ne h0
  have hPz_ne : P z ≠ 0 :=
    𝕎.mpr                       (fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hz_not_in_S ρ hρ)))
  have hgz_ne : g z ≠ 0 := hg_ne_cb z (ball_subset_closedBall hz_ball4)
  have hderiv_Z1 : deriv riemannZeta₁ z =
      (P z * ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)) * g z + P z * deriv g z := by
    have h1 := hasDerivAt_finset_prod_sub_pow S m z hz_not_in_S
    have h2 := (hg_entire z).hasDerivAt
    have h3 := h1.mul h2
    have hfun : riemannZeta₁ = fun w => P w * g w := funext hZ1_eq_Pg
    rw [hfun]
    exact h3.deriv
  have hderiv_h : deriv h z = deriv g z / g c := ((hg_entire z).hasDerivAt.div_const (g c)).deriv
  have hderivL_eq : deriv L z = deriv riemannZeta₁ z / riemannZeta₁ z -
      ∑ ρ ∈ S, (D ρ : ℂ) / (z - ρ) := by
    rw [(hL_deriv z hz_ball4).deriv, hderiv_h, hderiv_Z1, hZ1_eq_Pg z]
    simp only [h]
    have hsum_eq : (∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)) = ∑ ρ ∈ S, (D ρ : ℂ) / (z - ρ) :=
      𝓬                rfl (fun ρ _ => by rw [hm_castC ρ])
    rw [hsum_eq]
    field_simp [hPz_ne, hgz_ne, hgc_ne]
    ring
  rw [← hderivL_eq]
  have hlogT_ge : 𝒜        2 ≤ 𝒜        (2 + |T|) := 𝓅               (by norm_num) h2T
  have hM_bc_le : M_bc ≤ (𝒜        (4 * C') / 𝒜        2 + 10) * 𝒜        (2 + |T|) := by
    have hlogM : M_bc = 𝒜        (4 * C') + 10 * 𝒜        (2 + |T|) := by
      simp only [M_bc, M]
      rw [show 4 * (C' * (2 + |T|) ^ (10 : ℝ)) = (4 * C') * (2 + |T|) ^ (10 : ℝ) by ring,
          𝕚            (by positivity) (by positivity), 𝔍             (by positivity)]
    rw [hlogM]
    have h4C'_nonneg : 0 ≤ 𝒜        (4 * C') := 𝒲               (by linarith)
    have hstep : 𝒜        (4 * C') ≤ (𝒜        (4 * C') / 𝒜        2) * 𝒜        (2 + |T|) := by
      calc 𝒜        (4 * C') = (𝒜        (4 * C') / 𝒜        2) * 𝒜        2 := by
            field_simp [hlog2_pos.ne']
        _ ≤ (𝒜        (4 * C') / 𝒜        2) * 𝒜        (2 + |T|) := by gcongr
    linarith
  calc ‖deriv L z‖ ≤ 28 * M_bc := hderivL_le
    _ ≤ 28 * ((𝒜        (4 * C') / 𝒜        2 + 10) * 𝒜        (2 + |T|)) := by gcongr
    _ ≤ (28 * (𝒜        (4 * C') / 𝒜        2 + 10) + 1) * 𝒜        (2 + |T|) := by
        nlinarith

/-! ### 7. Corollary 3a: Left vertical line bound at `Re z = -1/4` -/

lemma norm_logDeriv_zeta1_neg_quarter
    (hZ1_strip : ∃ C > 0, ∀ z : ℂ, -6 ≤ z.re → z.re ≤ 10 →
      ‖riemannZeta₁ z‖ ≤ C * (1 + |z.im|) ^ (10 : ℝ)) :
    ∃ C > 0, ∀ t : ℝ,
      riemannZeta₁ (-1 / 4 + (t : ℂ) * I) ≠ 0 ∧
      ‖deriv riemannZeta₁ (-1 / 4 + (t : ℂ) * I) / riemannZeta₁ (-1 / 4 + (t : ℂ) * I)‖ ≤
        C * 𝒜        (2 + |t|) := by
  obtain ⟨C₁, hC₁, hcount⟩ := local_zero_count_bound hZ1_strip
  obtain ⟨C₂, hC₂, hlandau⟩ := landau_local_partial_fraction hZ1_strip
  refine ⟨C₂ + 4 * C₁, by positivity, fun t => ?_⟩
  set z : ℂ := -1 / 4 + (t : ℂ) * I
  have hz_ne : riemannZeta₁ z ≠ 0 := by
    apply riemannZeta₁_ne_zero_of_neg_one_lt_re_le_zero
    · simp [z]; norm_num
    · simp [z]; norm_num
  refine ⟨hz_ne, ?_⟩
  set c : ℂ := 2 + (t : ℂ) * I
  set D := MeromorphicOn.divisor riemannZeta₁ (closedBall c 4)
  set hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c 4)
  set S : Finset ℂ := hfin.toFinset
  have hz_cb3 : z ∈ closedBall c 3 := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : z - c = (-9 / 4 : ℂ) := by simp [z, c]; ring
    rw [hsub]
    norm_num
  have h1 := hlandau t z hz_cb3 hz_ne
  have hD_nonneg : ∀ ρ, 0 ≤ D ρ := by
    intro ρ
    by_cases hmem : ρ ∈ closedBall c 4
    · rw [divisor_riemannZeta₁_apply hmem]; positivity
    · have : ρ ∉ D.support := fun h => hmem (D.supportWithinDomain h)
      simp only [𝒹                   , ne_eq, not_not] at this
      rw [this]
  have hsum_le : ‖∑ ρ ∈ S, (D ρ : ℂ) / (z - ρ)‖ ≤ 4 * C₁ * 𝒜        (2 + |t|) := by
    calc ‖∑ ρ ∈ S, (D ρ : ℂ) / (z - ρ)‖
        ≤ ∑ ρ ∈ S, ‖(D ρ : ℂ) / (z - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, (D ρ : ℝ) * 4 := by
          refine 𝓦                 (fun ρ hρ => ?_)
          have hρ_supp : D ρ ≠ 0 := hfin.mem_toFinset.mp hρ
          have hρ_cb : ρ ∈ closedBall c 4 := D.supportWithinDomain hρ_supp
          have hD_pos : 0 < D ρ := lt_of_le_of_ne (hD_nonneg ρ) (Ne.symm hρ_supp)
          have hρ_zero : riemannZeta₁ ρ = 0 := by
            rw [divisor_riemannZeta₁_apply hρ_cb] at hD_pos
            have hord : analyticOrderAt riemannZeta₁ ρ ≠ 0 := by intro h0; simp [h0] at hD_pos
            exact ((differentiable_riemannZeta₁.analyticAt ρ).analyticOrderAt_ne_zero).mp hord
          have hdist : (1 / 4 : ℝ) ≤ ‖z - ρ‖ := by
            have hre := 𝓁                      (z - ρ)
            have hzre : (z - ρ).re = -1 / 4 - ρ.re := by simp [z]
            rw [hzre] at hre
            rcases riemannZeta₁_zero_re_cases hρ_zero with hle | ⟨hgt0, _⟩
            · have : 3 / 4 ≤ |-1 / 4 - ρ.re| := by rw [abs_of_nonneg (by linarith)]; linarith
              linarith
            · have : 1 / 4 ≤ |-1 / 4 - ρ.re| := by rw [abs_of_neg (by linarith)]; linarith
              linarith
          rw [norm_div, 𝕕                   , abs_of_nonneg (by exact_mod_cast hD_pos.le)]
          calc (D ρ : ℝ) / ‖z - ρ‖ ≤ (D ρ : ℝ) / (1 / 4) := by gcongr
            _ = (D ρ : ℝ) * 4 := by ring
      _ = (∑ ρ ∈ S, (D ρ : ℝ)) * 4 := (𝕃              _ _ _).symm
      _ = (∑ᶠ u, (D u : ℝ)) * 4 := by
          congr 1
          symm
          apply finsum_eq_sum_of_support_subset
          intro u hu
          simp only [𝒹                   ] at hu
          exact hfin.mem_toFinset.mpr (𝒹.mpr                    (𝕁.mp                hu))
      _ ≤ (C₁ * 𝒜        (2 + |t|)) * 4 := by gcongr; exact hcount t
      _ = 4 * C₁ * 𝒜        (2 + |t|) := by ring
  have htri := norm_le_norm_sub_add (deriv riemannZeta₁ z / riemannZeta₁ z) (∑ ρ ∈ S, (D ρ : ℂ) / (z - ρ))
  linarith

/-! ### 8. Corollary 3b: Good horizontal heights `T ∈ [k, k + 1]` -/

lemma exists_good_horizontal_height
    (hZ1_strip : ∃ C > 0, ∀ z : ℂ, -6 ≤ z.re → z.re ≤ 10 →
      ‖riemannZeta₁ z‖ ≤ C * (1 + |z.im|) ^ (10 : ℝ)) :
    ∃ C > 0, ∀ k : ℕ, 2 ≤ k → ∃ T ∈ Icc (k : ℝ) (k + 1),
      ∀ σ ∈ Icc (-1 / 4 : ℝ) 3,
        riemannZeta₁ (↑σ + ↑T * I) ≠ 0 ∧
        riemannZeta₁ (↑σ - ↑T * I) ≠ 0 ∧
        ‖deriv riemannZeta₁ (↑σ + ↑T * I) / riemannZeta₁ (↑σ + ↑T * I)‖ ≤
          C * (𝒜        (2 + k)) ^ 2 ∧
        ‖deriv riemannZeta₁ (↑σ - ↑T * I) / riemannZeta₁ (↑σ - ↑T * I)‖ ≤
          C * (𝒜        (2 + k)) ^ 2 := by
  obtain ⟨C₁, hC₁, hcount⟩ := local_zero_count_bound hZ1_strip
  obtain ⟨C₂, hC₂, hlandau⟩ := landau_local_partial_fraction hZ1_strip
  set C_out : ℝ := 2 * C₂ + 8 * C₁ * (2 * C₁ + 1) + 1
  have hC_out_pos : 0 < C_out := by positivity
  refine ⟨C_out, hC_out_pos, fun k hk => ?_⟩
  set T₀ : ℝ := (k : ℝ) + 1 / 2
  set c : ℂ := 2 + (T₀ : ℂ) * I
  set D := MeromorphicOn.divisor riemannZeta₁ (closedBall c 4)
  set hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c 4)
  set S : Finset ℂ := hfin.toFinset
  set N : ℕ := S.card
  -- Pigeonhole in Finset.range (N + 1)
  let bucket : ℂ → ℕ := fun ρ => ⌊(ρ.im - (k : ℝ)) * ((N : ℝ) + 1)⌋₊
  have hcard : (S.image bucket).card < (𝓥            (N + 1)).card := by
    rw [ė                ]
    exact lt_of_le_of_lt Ę                    (Nat.lt_succ_self N)
  obtain ⟨j, hj_range, hj_not⟩ := Ė                                        hcard
  have hj_lt : j < N + 1 := ē.mp                hj_range
  set T : ℝ := (k : ℝ) + (2 * (j : ℝ) + 1) / (2 * ((N : ℝ) + 1))
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hT_mem : T ∈ Icc (k : ℝ) (k + 1) := by
    constructor
    · have : (0 : ℝ) ≤ (2 * (j : ℝ) + 1) / (2 * ((N : ℝ) + 1)) := by positivity
      linarith
    · have hj_le : (j : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt hj_lt
      have : (2 * (j : ℝ) + 1) / (2 * ((N : ℝ) + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
  refine ⟨T, hT_mem, fun σ hσ => ?_⟩
  have hsep : ∀ ρ ∈ S, (1 : ℝ) / (2 * ((N : ℝ) + 1)) ≤ |T - ρ.im| := by
    intro ρ hρ
    by_contra hlt
    push Not at hlt
    have habs := abs_lt.mp hlt
    have hlow : (k : ℝ) + (j : ℝ) / ((N : ℝ) + 1) < ρ.im := by
      have : T - 1 / (2 * ((N : ℝ) + 1)) = (k : ℝ) + (j : ℝ) / ((N : ℝ) + 1) := by
        simp only [T]; field_simp [hN1_pos.ne']; ring
      linarith
    have hhigh : ρ.im < (k : ℝ) + ((j : ℝ) + 1) / ((N : ℝ) + 1) := by
      have : T + 1 / (2 * ((N : ℝ) + 1)) = (k : ℝ) + ((j : ℝ) + 1) / ((N : ℝ) + 1) := by
        simp only [T]; field_simp [hN1_pos.ne']; ring
      linarith
    have hprod_ge : (j : ℝ) ≤ (ρ.im - (k : ℝ)) * ((N : ℝ) + 1) := by
      have h1 : (j : ℝ) / ((N : ℝ) + 1) ≤ ρ.im - (k : ℝ) := by linarith
      exact (div_le_iff₀ hN1_pos).mp h1
    have hprod_lt : (ρ.im - (k : ℝ)) * ((N : ℝ) + 1) < (j : ℝ) + 1 := by
      have h1 : ρ.im - (k : ℝ) < ((j : ℝ) + 1) / ((N : ℝ) + 1) := by linarith
      exact (lt_div_iff₀ hN1_pos).mp h1
    have hprod_nn : 0 ≤ (ρ.im - (k : ℝ)) * ((N : ℝ) + 1) := le_trans (𝓍               j) hprod_ge
    have hfl : bucket ρ = j := by
      simp only [bucket]
      exact (Nat.floor_eq_iff hprod_nn).mpr ⟨hprod_ge, hprod_lt⟩
    exact hj_not (𝓷.mpr                ⟨ρ, hρ, hfl⟩)
  set z : ℂ := (σ : ℂ) + (T : ℂ) * I
  have hz_cb3 : z ∈ closedBall c 3 := by
    rw [mem_closedBall, dist_eq_norm]
    have hre : |(z - c).re| ≤ 9 / 4 := by
      have : (z - c).re = σ - 2 := by simp [z, c]
      rw [this, abs_le]; constructor <;> linarith [hσ.1, hσ.2]
    have him : |(z - c).im| ≤ 1 / 2 := by
      have : (z - c).im = T - T₀ := by simp [z, c]
      rw [this, abs_le]; constructor <;> linarith [hT_mem.1, hT_mem.2, show T₀ = (k : ℝ) + 1 / 2 from rfl]
    have hsq : ‖z - c‖ ^ 2 ≤ 3 ^ 2 := by
      rw [𝓣              , 𝓆                   ]
      have h1 : (z - c).re * (z - c).re ≤ (9 / 4 : ℝ) ^ 2 := by
        nlinarith [abs_le.mp hre]
      have h2 : (z - c).im * (z - c).im ≤ (1 / 2 : ℝ) ^ 2 := by
        nlinarith [abs_le.mp him]
      nlinarith
    nlinarith [norm_nonneg (z - c)]
  have hz_cb4 : z ∈ closedBall c 4 := by
    rw [mem_closedBall]; linarith [mem_closedBall.mp hz_cb3]
  have hz_ne : riemannZeta₁ z ≠ 0 := by
    intro h0
    have hord_ne0 : analyticOrderAt riemannZeta₁ z ≠ 0 :=
      ((differentiable_riemannZeta₁.analyticAt z).analyticOrderAt_ne_zero).mpr h0
    have hord_ne_top := analyticOrderAt_riemannZeta₁_ne_top z
    have hD_ne0 : D z ≠ 0 := by
      rw [divisor_riemannZeta₁_apply hz_cb4]
      cases hord : analyticOrderAt riemannZeta₁ z with
      | top => exact absurd hord hord_ne_top
      | coe n =>
        simp only [ENat.toNat_natCast]
        intro hn; apply hord_ne0; rw [hord]; exact_mod_cast hn
    have hzS : z ∈ S := hfin.mem_toFinset.mpr hD_ne0
    have hbad := hsep z hzS
    have hzim : z.im = T := by simp [z]
    rw [hzim, sub_self, abs_zero] at hbad
    have : (0 : ℝ) < 1 / (2 * ((N : ℝ) + 1)) := by positivity
    linarith
  have hz_conj : starRingEnd ℂ z = (σ : ℂ) - (T : ℂ) * I := by
    simp [z, map_add, map_mul, Ā                  , sub_eq_add_neg]
  have hz_conj_ne : riemannZeta₁ ((σ : ℂ) - (T : ℂ) * I) ≠ 0 := by
    rw [← hz_conj, riemannZeta₁_conj]
    exact fun h => hz_ne (by simpa using congr_arg (starRingEnd ℂ) h)
  have hD_nonneg : ∀ ρ, 0 ≤ D ρ := by
    intro ρ
    by_cases hmem : ρ ∈ closedBall c 4
    · rw [divisor_riemannZeta₁_apply hmem]; positivity
    · have : ρ ∉ D.support := fun h => hmem (D.supportWithinDomain h)
      simp only [𝒹                   , ne_eq, not_not] at this
      rw [this]
  have hsumD_eq : ∑ ρ ∈ S, (D ρ : ℝ) = ∑ᶠ u, (D u : ℝ) := by
    symm
    apply finsum_eq_sum_of_support_subset
    intro u hu
    simp only [𝒹                   ] at hu
    exact hfin.mem_toFinset.mpr (𝒹.mpr                    (𝕁.mp                hu))
  have hlogT0_le : 𝒜        (2 + |T₀|) ≤ 2 * 𝒜        (2 + (k : ℝ)) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hT0_pos : 0 ≤ T₀ := by positivity
    rw [abs_of_nonneg hT0_pos]
    have hle : 2 + T₀ ≤ (2 + (k : ℝ)) ^ 2 := by
      simp only [T₀]; nlinarith
    calc 𝒜        (2 + T₀) ≤ 𝒜        ((2 + (k : ℝ)) ^ 2) :=
          𝓅               (by positivity) hle
      _ = 2 * 𝒜        (2 + (k : ℝ)) := by rw [𝕙           ]; ring
  have hlogk_ge1 : (1 : ℝ) ≤ 𝒜        (2 + (k : ℝ)) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : 𝒢        1 ≤ 2 + (k : ℝ) := by linarith [Ī                 ]
    calc (1 : ℝ) = 𝒜        (𝒢        1) := (𝖂            1).symm
      _ ≤ 𝒜        (2 + (k : ℝ)) := 𝓅               (𝓨            1) this
  have hsumD_le : ∑ ρ ∈ S, (D ρ : ℝ) ≤ 2 * C₁ * 𝒜        (2 + (k : ℝ)) := by
    rw [hsumD_eq]
    calc ∑ᶠ u, (D u : ℝ) ≤ C₁ * 𝒜        (2 + |T₀|) := hcount T₀
      _ ≤ C₁ * (2 * 𝒜        (2 + (k : ℝ))) := by gcongr
      _ = 2 * C₁ * 𝒜        (2 + (k : ℝ)) := by ring
  have hN_le : (N : ℝ) ≤ 2 * C₁ * 𝒜        (2 + (k : ℝ)) := by
    have h1 : (N : ℝ) ≤ ∑ ρ ∈ S, (D ρ : ℝ) := by
      have : (N : ℝ) = ∑ _ρ ∈ S, (1 : ℝ) := by simp [N]
      rw [this]
      refine 𝓦                 (fun ρ hρ => ?_)
      have hne : D ρ ≠ 0 := hfin.mem_toFinset.mp hρ
      have hpos : 1 ≤ D ρ := Int.add_one_le_iff.mpr (lt_of_le_of_ne (hD_nonneg ρ) (Ne.symm hne))
      exact_mod_cast hpos
    linarith
  have hland := hlandau T₀ z hz_cb3 hz_ne
  have hpole_le : ‖∑ ρ ∈ S, (D ρ : ℂ) / (z - ρ)‖ ≤
      8 * C₁ * (2 * C₁ + 1) * (𝒜        (2 + (k : ℝ))) ^ 2 := by
    calc ‖∑ ρ ∈ S, (D ρ : ℂ) / (z - ρ)‖
        ≤ ∑ ρ ∈ S, ‖(D ρ : ℂ) / (z - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, (D ρ : ℝ) * (2 * ((N : ℝ) + 1)) := by
          refine 𝓦                 (fun ρ hρ => ?_)
          have hdist : 1 / (2 * ((N : ℝ) + 1)) ≤ ‖z - ρ‖ := by
            have := 𝓂                      (z - ρ)
            have hzim : (z - ρ).im = T - ρ.im := by simp [z]
            rw [hzim] at this
            exact (hsep ρ hρ).trans this
          rw [norm_div, 𝕕                   , abs_of_nonneg (by exact_mod_cast hD_nonneg ρ)]
          calc (D ρ : ℝ) / ‖z - ρ‖
              ≤ (D ρ : ℝ) / (1 / (2 * ((N : ℝ) + 1))) :=
                div_le_div_of_nonneg_left (by exact_mod_cast hD_nonneg ρ) (by positivity) hdist
            _ = (D ρ : ℝ) * (2 * ((N : ℝ) + 1)) := by rw [one_div, div_inv_eq_mul]
      _ = (∑ ρ ∈ S, (D ρ : ℝ)) * (2 * ((N : ℝ) + 1)) := (𝕃              _ _ _).symm
      _ ≤ (2 * C₁ * 𝒜        (2 + (k : ℝ))) * (2 * (2 * C₁ * 𝒜        (2 + (k : ℝ)) + 1)) := by
          gcongr
      _ ≤ (2 * C₁ * 𝒜        (2 + (k : ℝ))) * (2 * ((2 * C₁ + 1) * 𝒜        (2 + (k : ℝ)))) := by
          gcongr
          nlinarith
      _ = 4 * C₁ * (2 * C₁ + 1) * (𝒜        (2 + (k : ℝ))) ^ 2 := by ring
      _ ≤ 8 * C₁ * (2 * C₁ + 1) * (𝒜        (2 + (k : ℝ))) ^ 2 := by
          have : 0 ≤ C₁ * (2 * C₁ + 1) * (𝒜        (2 + (k : ℝ))) ^ 2 := by positivity
          linarith
  have hnorm_z : ‖deriv riemannZeta₁ z / riemannZeta₁ z‖ ≤ C_out * (𝒜        (2 + (k : ℝ))) ^ 2 := by
    have htri := norm_le_norm_sub_add (deriv riemannZeta₁ z / riemannZeta₁ z) (∑ ρ ∈ S, (D ρ : ℂ) / (z - ρ))
    have hland2 : C₂ * 𝒜        (2 + |T₀|) ≤ 2 * C₂ * (𝒜        (2 + (k : ℝ))) ^ 2 := by
      have : 𝒜        (2 + |T₀|) ≤ 2 * (𝒜        (2 + (k : ℝ))) ^ 2 := by nlinarith
      nlinarith
    have hsq_pos : 0 ≤ (𝒜        (2 + (k : ℝ))) ^ 2 := sq_nonneg _
    calc ‖deriv riemannZeta₁ z / riemannZeta₁ z‖
        ≤ C₂ * 𝒜        (2 + |T₀|) + 8 * C₁ * (2 * C₁ + 1) * (𝒜        (2 + (k : ℝ))) ^ 2 := by
          linarith
      _ ≤ (2 * C₂ + 8 * C₁ * (2 * C₁ + 1)) * (𝒜        (2 + (k : ℝ))) ^ 2 := by linarith
      _ ≤ C_out * (𝒜        (2 + (k : ℝ))) ^ 2 := by
          simp only [C_out]; nlinarith
  have hnorm_conj : ‖deriv riemannZeta₁ ((σ : ℂ) - (T : ℂ) * I) / riemannZeta₁ ((σ : ℂ) - (T : ℂ) * I)‖ ≤
      C_out * (𝒜        (2 + (k : ℝ))) ^ 2 := by
    rw [← hz_conj, norm_logDeriv_riemannZeta₁_conj]
    exact hnorm_z
  exact ⟨hz_ne, hz_conj_ne, hnorm_z, hnorm_conj⟩

/-! ### 9. Corollary 3c: Summability of `m(ρ) / ‖ρ - s‖ ^ 2` over nontrivial zeros -/

lemma analyticOrderAt_toNat_pos_of_isNontrivialZero {ρ : ℂ} (hρ : IsNontrivialZero ρ) :
    (analyticOrderAt riemannZeta₁ ρ).toNat ≠ 0 := by
  have hne1 : ρ ≠ 1 := by
    intro h; have := congr_arg 𝒳          h; simp at this; linarith [hρ.2.2]
  have hZ1_0 : riemannZeta₁ ρ = 0 := by
    have hrel := riemannZeta_eq_inv_sub_mul hne1
    rw [hρ.1] at hrel
    exact (mul_eq_zero.mp hrel.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hne1))
  have hord_ne0 : analyticOrderAt riemannZeta₁ ρ ≠ 0 :=
    ((differentiable_riemannZeta₁.analyticAt ρ).analyticOrderAt_ne_zero).mpr hZ1_0
  cases hord : analyticOrderAt riemannZeta₁ ρ with
  | top => exact absurd hord (analyticOrderAt_riemannZeta₁_ne_top ρ)
  | coe m =>
    simp only [ENat.toNat_natCast]
    intro hm; apply hord_ne0; rw [hord]; simp [hm]

lemma mem_closedBall_slice_of_isNontrivialZero {ρ : ℂ} {n : ℤ}
    (hρ : IsNontrivialZero ρ) (hn : ⌊ρ.im⌋ = n) :
    ρ ∈ closedBall (2 + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) 4 := by
  rw [mem_closedBall, dist_eq_norm]
  have hre : (ρ - (2 + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).re = ρ.re - 2 := by simp
  have him : (ρ - (2 + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im = ρ.im - ((n : ℝ) + 1 / 2) := by simp
  have h1 : (ρ.re - 2) ^ 2 ≤ 4 := by nlinarith [hρ.2.1, hρ.2.2]
  have hfl1 : (n : ℝ) ≤ ρ.im := hn ▸ 𝖆            ρ.im
  have hfl2 : ρ.im < (n : ℝ) + 1 := hn ▸ 𝕩                    ρ.im
  have h2 : (ρ.im - ((n : ℝ) + 1 / 2)) ^ 2 ≤ 1 / 4 := by nlinarith
  have hsq : ‖ρ - (2 + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 ≤ 4 ^ 2 := by
    rw [𝓣              , 𝓆                   , hre, him]
    nlinarith
  nlinarith [norm_nonneg (ρ - (2 + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I))]

lemma slice_multiplicity_sum_le
    {C₁ : ℝ}
    (hcount : ∀ T : ℝ,
      ∑ᶠ u, (MeromorphicOn.divisor riemannZeta₁ (closedBall (2 + (T : ℂ) * I) 4) u : ℝ) ≤
        C₁ * 𝒜        (2 + |T|))
    (n : ℤ) (Fn : Finset ℂ)
    (hFn : ∀ z ∈ Fn, IsNontrivialZero z ∧ ⌊z.im⌋ = n) :
    ∑ z ∈ Fn, ((analyticOrderAt riemannZeta₁ z).toNat : ℝ) ≤
      C₁ * 𝒜        (2 + |(n : ℝ) + 1 / 2|) := by
  classical
  set c_n : ℂ := 2 + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I
  set Dn := MeromorphicOn.divisor riemannZeta₁ (closedBall c_n 4)
  have hfin_n := Dn.finiteSupport (isCompact_closedBall c_n 4)
  have hsub : Fn ⊆ hfin_n.toFinset := by
    intro z hz
    have ⟨hz0, hfl⟩ := hFn z hz
    have hcb : z ∈ closedBall c_n 4 := mem_closedBall_slice_of_isNontrivialZero hz0 hfl
    refine hfin_n.mem_toFinset.mpr ?_
    rw [𝒹                   , divisor_riemannZeta₁_apply hcb]
    exact_mod_cast analyticOrderAt_toNat_pos_of_isNontrivialZero hz0
  have heq : ∑ z ∈ Fn, ((analyticOrderAt riemannZeta₁ z).toNat : ℝ) = ∑ z ∈ Fn, (Dn z : ℝ) := by
    refine 𝓬                rfl (fun z hz => ?_)
    have ⟨hz0, hfl⟩ := hFn z hz
    have hcb : z ∈ closedBall c_n 4 := mem_closedBall_slice_of_isNontrivialZero hz0 hfl
    rw [divisor_riemannZeta₁_apply hcb]
    simp
  rw [heq]
  calc ∑ z ∈ Fn, (Dn z : ℝ)
      ≤ ∑ z ∈ hfin_n.toFinset, (Dn z : ℝ) := by
        refine 𝔩                                     hsub (fun z hz _ => ?_)
        have hcb : z ∈ closedBall c_n 4 := Dn.supportWithinDomain (hfin_n.mem_toFinset.mp hz)
        rw [divisor_riemannZeta₁_apply hcb]; positivity
    _ = ∑ᶠ u, (Dn u : ℝ) := by
        symm
        apply finsum_eq_sum_of_support_subset
        intro u hu
        simp only [𝒹                   ] at hu
        exact hfin_n.mem_toFinset.mpr (𝒹.mpr                    (𝕁.mp                hu))
    _ ≤ C₁ * 𝒜        (2 + |(n : ℝ) + 1 / 2|) := hcount ((n : ℝ) + 1 / 2)

lemma summable_zero_inv_sq
    (hZ1_strip : ∃ C > 0, ∀ z : ℂ, -6 ≤ z.re → z.re ≤ 10 →
      ‖riemannZeta₁ z‖ ≤ C * (1 + |z.im|) ^ (10 : ℝ))
    (s : ℂ) :
    Summable (fun ρ : {ρ : ℂ // IsNontrivialZero ρ ∧ ρ ≠ s} =>
      ((analyticOrderAt riemannZeta₁ ρ.1).toNat : ℝ) / ‖ρ.1 - s‖ ^ 2) := by
  classical
  obtain ⟨C₁, hC₁, hcount⟩ := local_zero_count_bound hZ1_strip
  set K : ℕ := ⌈|s.im|⌉₊ + 2
  let Z := {ρ : ℂ // IsNontrivialZero ρ ∧ ρ ≠ s}
  let f : Z → ℝ := fun ρ => ((analyticOrderAt riemannZeta₁ ρ.1).toNat : ℝ) / ‖ρ.1 - s‖ ^ 2
  have hf_nonneg : ∀ ρ : Z, 0 ≤ f ρ := fun ρ => by positivity
  have hnear_fin : {ρ : Z | |⌊ρ.1.im⌋| ≤ (2 * K : ℤ)}.Finite := by
    have hsub : Subtype.val '' {ρ : Z | |⌊ρ.1.im⌋| ≤ (2 * K : ℤ)} ⊆
        (⋃ n ∈ 𝓉          (-(2 * K : ℤ)) (2 * K : ℤ),
          (MeromorphicOn.divisor riemannZeta₁ (closedBall (2 + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) 4)).support) := by
      rintro _ ⟨ρ, hρmem, rfl⟩
      simp only [mem_iUnion, 𝔁             ]
      refine ⟨⌊ρ.1.im⌋, abs_le.mp hρmem, ?_⟩
      have hcb := mem_closedBall_slice_of_isNontrivialZero ρ.2.1 rfl
      rw [𝒹                   , divisor_riemannZeta₁_apply hcb]
      exact_mod_cast analyticOrderAt_toNat_pos_of_isNontrivialZero ρ.2.1
    have hunion_fin : (⋃ n ∈ 𝓉          (-(2 * K : ℤ)) (2 * K : ℤ),
        (MeromorphicOn.divisor riemannZeta₁ (closedBall (2 + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) 4)).support).Finite :=
      (𝔫                   _).biUnion (fun n _ =>
        (MeromorphicOn.divisor riemannZeta₁ (closedBall (2 + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) 4)).finiteSupport
          (isCompact_closedBall _ _))
    exact (hunion_fin.subset hsub).of_finite_image Subtype.val_injective.injOn
  let g : ℤ → ℝ := fun n =>
    if |n| ≤ (2 * K : ℤ) then 0
    else 16 * C₁ * 𝒜        (3 + |(n : ℝ)|) / ((n : ℝ) ^ 2)
  have hg_nonneg : ∀ n : ℤ, 0 ≤ g n := by
    intro n
    simp only [g]
    split_ifs
    · exact le_rfl
    · have hlog : 0 ≤ 𝒜        (3 + |(n : ℝ)|) := 𝒲               (by linarith [abs_nonneg (n : ℝ)])
      positivity
  have hg_summ : Summable g := by
    have hnat : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) ^ (3 / 2 : ℝ))) := by
      simpa using 𝕀.mpr                              (by norm_num : (1 : ℝ) < 3 / 2)
    have hint : Summable (fun n : ℤ => (1 : ℝ) / ((n.natAbs : ℝ) ^ (3 / 2 : ℝ))) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hnat, by simpa using hnat⟩
    refine Summable.of_nonneg_of_le hg_nonneg (fun n => ?_) (hint.mul_left (64 * C₁))
    simp only [g]
    split_ifs with hle
    · positivity
    · push Not at hle
      have hn_ge : (4 : ℝ) ≤ |(n : ℝ)| := by
        have hK : 2 ≤ K := by omega
        have h1 : (4 : ℤ) ≤ |n| := by omega
        have : (4 : ℝ) ≤ (|n| : ℝ) := by exact_mod_cast h1
        simpa using this
      have hn_abs : (n.natAbs : ℝ) = |(n : ℝ)| := by simp [Int.cast_abs]
      have hlog_le : 𝒜        (3 + |(n : ℝ)|) ≤ 4 * (n.natAbs : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : 𝒜        (3 + |(n : ℝ)|) = 2 * 𝒜        ((3 + |(n : ℝ)|) ^ (1 / 2 : ℝ)) := by
          rw [𝔍             (by positivity)]; ring
        have h2 : 𝒜        ((3 + |(n : ℝ)|) ^ (1 / 2 : ℝ)) ≤ (3 + |(n : ℝ)|) ^ (1 / 2 : ℝ) :=
          𝔟                (by positivity)
        have h3 : 3 + |(n : ℝ)| ≤ 4 * (n.natAbs : ℝ) := by rw [hn_abs]; linarith
        have h4 : (3 + |(n : ℝ)|) ^ (1 / 2 : ℝ) ≤ (4 * (n.natAbs : ℝ)) ^ (1 / 2 : ℝ) :=
          𝔛                 (by positivity) h3 (by norm_num)
        have h5 : (4 * (n.natAbs : ℝ)) ^ (1 / 2 : ℝ) = 2 * (n.natAbs : ℝ) ^ (1 / 2 : ℝ) := by
          rw [𝔊             (by norm_num) (by positivity)]
          have : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← 𝔱             (by norm_num)]
            norm_num
          rw [this]
        linarith
      have hn_pos : (0 : ℝ) < (n.natAbs : ℝ) := by rw [hn_abs]; linarith
      have hsq : ((n : ℝ) ^ 2) = (n.natAbs : ℝ) ^ (2 : ℝ) := by
        rw [← sq_abs (n : ℝ), ← hn_abs, 𝓾            ]
      rw [hsq]
      calc 16 * C₁ * 𝒜        (3 + |(n : ℝ)|) / (n.natAbs : ℝ) ^ (2 : ℝ)
          ≤ 16 * C₁ * (4 * (n.natAbs : ℝ) ^ (1 / 2 : ℝ)) / (n.natAbs : ℝ) ^ (2 : ℝ) := by gcongr
        _ = 64 * C₁ * ((n.natAbs : ℝ) ^ (1 / 2 : ℝ) / (n.natAbs : ℝ) ^ (2 : ℝ)) := by ring
        _ = 64 * C₁ * (1 / (n.natAbs : ℝ) ^ (3 / 2 : ℝ)) := by
            congr 1
            rw [← 𝕐             hn_pos,
              show (1 : ℝ) / (n.natAbs : ℝ) ^ (3 / 2 : ℝ) = (n.natAbs : ℝ) ^ (-(3 / 2 : ℝ)) by
                rw [𝓜             hn_pos.le, one_div]]
            congr 1; norm_num
  set B : ℝ := (∑ ρ ∈ hnear_fin.toFinset, f ρ) + ∑' n : ℤ, g n
  refine summable_of_sum_le (c := B) hf_nonneg (fun F => ?_)
  set F_near := F.filter (fun ρ => |⌊ρ.1.im⌋| ≤ (2 * K : ℤ))
  set F_far := F.filter (fun ρ => ¬(|⌊ρ.1.im⌋| ≤ (2 * K : ℤ)))
  have hsplit : ∑ ρ ∈ F, f ρ = ∑ ρ ∈ F_near, f ρ + ∑ ρ ∈ F_far, f ρ :=
    (č                                    F _ f).symm
  rw [hsplit]
  have hnear_le : ∑ ρ ∈ F_near, f ρ ≤ ∑ ρ ∈ hnear_fin.toFinset, f ρ := by
    refine 𝔩                                     (fun ρ hρ => ?_) (fun ρ _ _ => hf_nonneg ρ)
    exact hnear_fin.mem_toFinset.mpr (𝔙.mp                 hρ).2
  have hfar_le : ∑ ρ ∈ F_far, f ρ ≤ ∑' n : ℤ, g n := by
    rw [← Ď                               (g := fun ρ : Z => ⌊ρ.1.im⌋)
      (t := F_far.image (fun ρ : Z => ⌊ρ.1.im⌋)) (fun ρ hρ => Ĕ                       _ hρ)]
    calc ∑ n ∈ F_far.image (fun ρ : Z => ⌊ρ.1.im⌋), ∑ ρ ∈ F_far.filter (fun ρ => ⌊ρ.1.im⌋ = n), f ρ
        ≤ ∑ n ∈ F_far.image (fun ρ : Z => ⌊ρ.1.im⌋), g n := by
          refine 𝓦                 (fun n hn => ?_)
          obtain ⟨ρ₀, hρ₀_far, hρ₀_eq⟩ := 𝓷.mp                hn
          have hn_gt : ¬(|n| ≤ (2 * K : ℤ)) := by
            rw [← hρ₀_eq]; exact (𝔙.mp                 hρ₀_far).2
          have hg_eq : g n = 16 * C₁ * 𝒜        (3 + |(n : ℝ)|) / ((n : ℝ) ^ 2) := by
            simp [g, hn_gt]
          rw [hg_eq]
          set Fn := F_far.filter (fun ρ => ⌊ρ.1.im⌋ = n)
          have hnge : (2 * K : ℝ) < |(n : ℝ)| := by
            push Not at hn_gt
            have : ((2 * K : ℤ) : ℝ) < (|n| : ℝ) := by exact_mod_cast hn_gt
            simpa using this
          have hn_pos : 0 < |(n : ℝ)| := by
            have hK : (0 : ℝ) ≤ (2 * K : ℝ) := by positivity
            linarith
          have hn_ne : (n : ℝ) ≠ 0 := abs_pos.mp hn_pos
          have hnorm_ge : ∀ ρ ∈ Fn, |(n : ℝ)| / 4 ≤ ‖ρ.1 - s‖ := by
            intro ρ hρ
            have hfl : ⌊ρ.1.im⌋ = n := (𝔙.mp                 hρ).2
            have hfl1 : (n : ℝ) ≤ ρ.1.im := hfl ▸ 𝖆            ρ.1.im
            have hfl2 : ρ.1.im < (n : ℝ) + 1 := hfl ▸ 𝕩                    ρ.1.im
            have hsim : |s.im| ≤ (K : ℝ) - 2 := by
              have := 𝔬           |s.im|
              have : (K : ℝ) = (⌈|s.im|⌉₊ : ℝ) + 2 := by simp [K]
              linarith
            have him_ge : |(n : ℝ)| / 4 ≤ |ρ.1.im - s.im| := by
              have h1 : |(n : ℝ)| - 1 ≤ |ρ.1.im| := by
                rcases le_or_gt 0 (n : ℝ) with hnn | hneg
                · rw [abs_of_nonneg hnn, abs_of_nonneg (by linarith)]; linarith
                · rw [abs_of_neg hneg]
                  have hn_lt0 : n < 0 := by exact_mod_cast hneg
                  have hn_le_neg1 : n ≤ -1 := by omega
                  have hn_le_neg1R : (n : ℝ) ≤ -1 := by exact_mod_cast hn_le_neg1
                  have hle0 : ρ.1.im ≤ 0 := by linarith
                  rw [abs_of_nonpos hle0]; linarith
              have h2 : |ρ.1.im| - |s.im| ≤ |ρ.1.im - s.im| := abs_sub_abs_le_abs_sub ρ.1.im s.im
              linarith
            exact him_ge.trans (by simpa using 𝓂                      (ρ.1 - s))
          calc ∑ ρ ∈ Fn, f ρ
              ≤ ∑ ρ ∈ Fn, ((analyticOrderAt riemannZeta₁ ρ.1).toNat : ℝ) * (16 / (n : ℝ) ^ 2) := by
                refine 𝓦                 (fun ρ hρ => ?_)
                have hdist := hnorm_ge ρ hρ
                have hsq_ge : (n : ℝ) ^ 2 / 16 ≤ ‖ρ.1 - s‖ ^ 2 := by
                  have h1 : (|(n : ℝ)| / 4) ^ 2 ≤ ‖ρ.1 - s‖ ^ 2 := by gcongr
                  have h2 : (|(n : ℝ)| / 4) ^ 2 = (n : ℝ) ^ 2 / 16 := by
                    rw [div_pow, sq_abs]; norm_num
                  linarith
                simp only [f]
                calc ((analyticOrderAt riemannZeta₁ ρ.1).toNat : ℝ) / ‖ρ.1 - s‖ ^ 2
                    ≤ ((analyticOrderAt riemannZeta₁ ρ.1).toNat : ℝ) / ((n : ℝ) ^ 2 / 16) :=
                      div_le_div_of_nonneg_left (𝓍               _) (by positivity) hsq_ge
                  _ = ((analyticOrderAt riemannZeta₁ ρ.1).toNat : ℝ) * (16 / (n : ℝ) ^ 2) := by ring
            _ = (∑ ρ ∈ Fn, ((analyticOrderAt riemannZeta₁ ρ.1).toNat : ℝ)) * (16 / (n : ℝ) ^ 2) :=
                (𝕃              _ _ _).symm
            _ = (∑ z ∈ Fn.image Subtype.val, ((analyticOrderAt riemannZeta₁ z).toNat : ℝ)) *
                  (16 / (n : ℝ) ^ 2) := by
                rw [𝕯                (fun _ _ _ _ h => Subtype.ext h)]
            _ ≤ (C₁ * 𝒜        (2 + |(n : ℝ) + 1 / 2|)) * (16 / (n : ℝ) ^ 2) := by
                gcongr
                refine slice_multiplicity_sum_le hcount n (Fn.image Subtype.val) (fun z hz => ?_)
                obtain ⟨ρ, hρFn, rfl⟩ := 𝓷.mp                hz
                exact ⟨ρ.2.1, (𝔙.mp                 hρFn).2⟩
            _ ≤ (C₁ * 𝒜        (3 + |(n : ℝ)|)) * (16 / (n : ℝ) ^ 2) := by
                have hlog_step : 𝒜        (2 + |(n : ℝ) + 1 / 2|) ≤ 𝒜        (3 + |(n : ℝ)|) := by
                  refine 𝓅               (by positivity) ?_
                  have h1 : |(n : ℝ) + 1 / 2| ≤ |(n : ℝ)| + |(1 / 2 : ℝ)| := abs_add_le _ _
                  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
                  linarith
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hlog_step hC₁.le) (by positivity)
            _ = 16 * C₁ * 𝒜        (3 + |(n : ℝ)|) / (n : ℝ) ^ 2 := by ring
      _ ≤ ∑' n : ℤ, g n := hg_summ.sum_le_tsum _ (fun n _ => hg_nonneg n)
  linarith


end Part3

section Part4

open Complex Real Filter MeasureTheory Set Metric Topology Asymptotics
open scoped ComplexConjugate Interval


/-! ## Section 1: Boundary rectangle integrals of `(w - w₀)⁻¹`, `(w - w₀)⁻²`, `(w - w₀)⁻³` -/

/-- The counterclockwise boundary integral of `f` on the rectangle `[a, b] × [c, d]`,
matching `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`. -/
noncomputable def rectIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (↑x + ↑c * I)) - (∫ x : ℝ in a..b, f (↑x + ↑d * I)) +
    I * (∫ y : ℝ in c..d, f (↑b + ↑y * I)) -
    I * (∫ y : ℝ in c..d, f (↑a + ↑y * I))

lemma rectIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : DifferentiableOn ℂ f ([[a, b]] ×ℂ [[c, d]])) :
    rectIntegral f a b c d = 0 := by
  have h := 𝖖                                                          f (↑a + ↑c * I) (↑b + ↑d * I)
  simp only [𝒻             , 𝒵                , 𝓐             , 𝓓           , 𝒸                ,
    𝓔           , mul_zero, mul_one, sub_zero, add_zero, 𝓀             , 𝓋             ,
    zero_add] at h
  exact h hf

lemma rectIntegral_add {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f (↑x + ↑c * I)) volume a b)
    (hf2 : IntervalIntegrable (fun x : ℝ => f (↑x + ↑d * I)) volume a b)
    (hf3 : IntervalIntegrable (fun y : ℝ => f (↑b + ↑y * I)) volume c d)
    (hf4 : IntervalIntegrable (fun y : ℝ => f (↑a + ↑y * I)) volume c d)
    (hg1 : IntervalIntegrable (fun x : ℝ => g (↑x + ↑c * I)) volume a b)
    (hg2 : IntervalIntegrable (fun x : ℝ => g (↑x + ↑d * I)) volume a b)
    (hg3 : IntervalIntegrable (fun y : ℝ => g (↑b + ↑y * I)) volume c d)
    (hg4 : IntervalIntegrable (fun y : ℝ => g (↑a + ↑y * I)) volume c d) :
    rectIntegral (fun w => f w + g w) a b c d = rectIntegral f a b c d + rectIntegral g a b c d := by
  simp only [rectIntegral,
    intervalIntegral.integral_add hf1 hg1,
    intervalIntegral.integral_add hf2 hg2,
    intervalIntegral.integral_add hf3 hg3,
    intervalIntegral.integral_add hf4 hg4]
  ring

lemma rectIntegral_sub {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f (↑x + ↑c * I)) volume a b)
    (hf2 : IntervalIntegrable (fun x : ℝ => f (↑x + ↑d * I)) volume a b)
    (hf3 : IntervalIntegrable (fun y : ℝ => f (↑b + ↑y * I)) volume c d)
    (hf4 : IntervalIntegrable (fun y : ℝ => f (↑a + ↑y * I)) volume c d)
    (hg1 : IntervalIntegrable (fun x : ℝ => g (↑x + ↑c * I)) volume a b)
    (hg2 : IntervalIntegrable (fun x : ℝ => g (↑x + ↑d * I)) volume a b)
    (hg3 : IntervalIntegrable (fun y : ℝ => g (↑b + ↑y * I)) volume c d)
    (hg4 : IntervalIntegrable (fun y : ℝ => g (↑a + ↑y * I)) volume c d) :
    rectIntegral (fun w => f w - g w) a b c d = rectIntegral f a b c d - rectIntegral g a b c d := by
  simp only [rectIntegral,
    intervalIntegral.integral_sub hf1 hg1,
    intervalIntegral.integral_sub hf2 hg2,
    intervalIntegral.integral_sub hf3 hg3,
    intervalIntegral.integral_sub hf4 hg4]
  ring

lemma rectIntegral_const_mul {f : ℂ → ℂ} {k : ℂ} {a b c d : ℝ} :
    rectIntegral (fun w => k * f w) a b c d = k * rectIntegral f a b c d := by
  simp only [rectIntegral, intervalIntegral.integral_const_mul]
  ring

/-- If `F` has complex derivative `f` on the boundary of `[a, b] × [c, d]`, then `rectIntegral f = 0`. -/
lemma rectIntegral_eq_zero_of_primitive {f F : ℂ → ℂ} {a b c d : ℝ}
    (h1 : ∀ x ∈ uIcc a b, HasDerivAt F (f (↑x + ↑c * I)) (↑x + ↑c * I))
    (h2 : ∀ x ∈ uIcc a b, HasDerivAt F (f (↑x + ↑d * I)) (↑x + ↑d * I))
    (h3 : ∀ y ∈ uIcc c d, HasDerivAt F (f (↑b + ↑y * I)) (↑b + ↑y * I))
    (h4 : ∀ y ∈ uIcc c d, HasDerivAt F (f (↑a + ↑y * I)) (↑a + ↑y * I))
    (hi1 : IntervalIntegrable (fun x : ℝ => f (↑x + ↑c * I)) volume a b)
    (hi2 : IntervalIntegrable (fun x : ℝ => f (↑x + ↑d * I)) volume a b)
    (hi3 : IntervalIntegrable (fun y : ℝ => f (↑b + ↑y * I)) volume c d)
    (hi4 : IntervalIntegrable (fun y : ℝ => f (↑a + ↑y * I)) volume c d) :
    rectIntegral f a b c d = 0 := by
  have hd1 : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ => F (↑t + ↑c * I)) (f (↑x + ↑c * I)) x := by
    intro x hx
    have h := ((h1 x hx).comp (↑x : ℂ) ((hasDerivAt_id (↑x : ℂ)).add_const ((↑c : ℂ) * I))).comp_ofReal
    simpa [𝓒                ] using h
  have hd2 : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ => F (↑t + ↑d * I)) (f (↑x + ↑d * I)) x := by
    intro x hx
    have h := ((h2 x hx).comp (↑x : ℂ) ((hasDerivAt_id (↑x : ℂ)).add_const ((↑d : ℂ) * I))).comp_ofReal
    simpa [𝓒                ] using h
  have hd3 : ∀ y ∈ uIcc c d, HasDerivAt (fun t : ℝ => F (↑b + ↑t * I)) (I * f (↑b + ↑y * I)) y := by
    intro y hy
    have h := ((h3 y hy).comp (↑y : ℂ) (((hasDerivAt_id (↑y : ℂ)).mul_const I).const_add (↑b : ℂ))).comp_ofReal
    simpa [𝓒                , mul_comm] using h
  have hd4 : ∀ y ∈ uIcc c d, HasDerivAt (fun t : ℝ => F (↑a + ↑t * I)) (I * f (↑a + ↑y * I)) y := by
    intro y hy
    have h := ((h4 y hy).comp (↑y : ℂ) (((hasDerivAt_id (↑y : ℂ)).mul_const I).const_add (↑a : ℂ))).comp_ofReal
    simpa [𝓒                , mul_comm] using h
  unfold rectIntegral
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hi1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hi2,
    ← intervalIntegral.integral_const_mul I,
    ← intervalIntegral.integral_const_mul I,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd3 (hi3.const_mul I),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd4 (hi4.const_mul I)]
  ring

/-- `rectIntegral (fun w => ((w - w₀) ^ k)⁻¹) a b c d = 0` for `k ≥ 2` when `w₀` is not on the boundary. -/
lemma rectIntegral_inv_pow_eq_zero {w₀ : ℂ} {a b c d : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (h1 : ∀ x ∈ uIcc a b, (↑x + ↑c * I : ℂ) ≠ w₀)
    (h2 : ∀ x ∈ uIcc a b, (↑x + ↑d * I : ℂ) ≠ w₀)
    (h3 : ∀ y ∈ uIcc c d, (↑b + ↑y * I : ℂ) ≠ w₀)
    (h4 : ∀ y ∈ uIcc c d, (↑a + ↑y * I : ℂ) ≠ w₀) :
    rectIntegral (fun w => ((w - w₀) ^ k)⁻¹) a b c d = 0 := by
  have hk1 : (k - 1 : ℂ) ≠ 0 := by
    have : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    intro h; have := congrArg 𝒳          h; simp at this; linarith
  let F : ℂ → ℂ := fun w => -(((k - 1 : ℂ) * (w - w₀) ^ (k - 1))⁻¹)
  have hderiv : ∀ w : ℂ, w ≠ w₀ → HasDerivAt F (((w - w₀) ^ k)⁻¹) w := by
    intro w hw
    have hne : w - w₀ ≠ 0 := sub_ne_zero.mpr hw
    have hd1 : HasDerivAt (fun u => (u - w₀) ^ (k - 1)) ((k - 1 : ℕ) * (w - w₀) ^ (k - 1 - 1) * 1) w :=
      ((hasDerivAt_id w).sub_const w₀).pow (k - 1)
    have hd2 : HasDerivAt F
        (-(-((k - 1 : ℂ) * ((k - 1 : ℕ) * (w - w₀) ^ (k - 1 - 1) * 1)) /
          ((k - 1 : ℂ) * (w - w₀) ^ (k - 1)) ^ 2)) w :=
      (hd1.const_mul (k - 1 : ℂ)).inv (mul_ne_zero hk1 (pow_ne_zero _ hne)) |>.neg
    have hval : -(-((k - 1 : ℂ) * ((k - 1 : ℕ) * (w - w₀) ^ (k - 1 - 1) * 1)) /
        ((k - 1 : ℂ) * (w - w₀) ^ (k - 1)) ^ 2) = ((w - w₀) ^ k)⁻¹ := by
      have hcast : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), 𝔤           ]
      rw [hcast, mul_one]
      have hpow : (w - w₀) ^ (k - 1) = (w - w₀) ^ (k - 1 - 1) * (w - w₀) := by
        rw [← pow_succ]; congr 1; omega
      have hpow2 : (w - w₀) ^ k = (w - w₀) ^ (k - 1) * (w - w₀) := by
        rw [← pow_succ]; congr 1; omega
      rw [hpow2, hpow]
      have hne' : (w - w₀) ^ (k - 1 - 1) ≠ 0 := pow_ne_zero _ hne
      field_simp [hk1, hne, hne']
    rwa [hval] at hd2
  have hcont : ∀ (γ : ℝ → ℂ) (u v : ℝ), Continuous γ → (∀ t ∈ uIcc u v, γ t ≠ w₀) →
      IntervalIntegrable (fun t => ((γ t - w₀) ^ k)⁻¹) volume u v := by
    intro γ u v hγ hne
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    exact ((((hγ.continuousAt.sub continuousAt_const).pow k).inv₀
      (pow_ne_zero _ (sub_ne_zero.mpr (hne t ht))))).continuousWithinAt
  exact rectIntegral_eq_zero_of_primitive
    (fun x hx => hderiv _ (h1 x hx))
    (fun x hx => hderiv _ (h2 x hx))
    (fun y hy => hderiv _ (h3 y hy))
    (fun y hy => hderiv _ (h4 y hy))
    (hcont _ a b (by fun_prop) h1)
    (hcont _ a b (by fun_prop) h2)
    (hcont _ c d (by fun_prop) h3)
    (hcont _ c d (by fun_prop) h4)

/-- Explicit horizontal integral of `(x + I*y)⁻¹` for `y ≠ 0`. -/
lemma integral_inv_add_mul_I {a b y : ℝ} (hy : y ≠ 0) :
    ∫ x : ℝ in a..b, ((↑x : ℂ) + ↑y * I)⁻¹ =
      ((𝒜        (b ^ 2 + y ^ 2) - 𝒜        (a ^ 2 + y ^ 2)) / 2 : ℝ) -
        I * ((𝒦           (b / y) - 𝒦           (a / y) : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun x =>
    ((𝒜        (x ^ 2 + y ^ 2) / 2 : ℝ) : ℂ) - I * ((𝒦           (x / y) : ℝ) : ℂ)
  have hF : ∀ x ∈ uIcc a b, HasDerivAt F (((↑x : ℂ) + ↑y * I)⁻¹) x := by
    intro x _
    have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
    have hd_re : HasDerivAt (fun t : ℝ => 𝒜        (t ^ 2 + y ^ 2) / 2) (x / (x ^ 2 + y ^ 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * x) x := by
        simpa using ((hasDerivAt_pow 2 x).add_const (y ^ 2))
      have h2 := (h1.log hpos.ne').div_const 2
      have hval : 2 * x / (x ^ 2 + y ^ 2) / 2 = x / (x ^ 2 + y ^ 2) := by ring
      rwa [hval] at h2
    have hd_im : HasDerivAt (fun t : ℝ => 𝒦           (t / y)) (y / (x ^ 2 + y ^ 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ => t / y) (1 / y) x := (hasDerivAt_id x).div_const y
      have h2 := h1.arctan
      have hval : 1 / (1 + (x / y) ^ 2) * (1 / y) = y / (x ^ 2 + y ^ 2) := by
        field_simp [hy, hpos.ne']; ring
      rwa [hval] at h2
    have hd : HasDerivAt F
        (((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) - I * ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) x :=
      hd_re.ofReal_comp.sub (hd_im.ofReal_comp.const_mul I)
    have hval : ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) - I * ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) =
        ((↑x : ℂ) + ↑y * I)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      apply 𝒿          
      · simp only [𝓐             , 𝓪             , 𝒻             , 𝒵                ,
          𝒸                , 𝓓           , 𝓔           , 𝓋             , 𝓿             ,
          𝓀             , zero_mul, one_mul, mul_zero, mul_one, sub_zero, zero_sub, add_zero,
          zero_add, neg_mul, sub_neg_eq_add, 𝔑             ]
        field_simp [hpos.ne']
      · simp only [𝓐             , 𝓪             , 𝒻             , 𝒵                ,
          𝒸                , 𝓓           , 𝓔           , 𝓋             , 𝓿             ,
          𝓀             , zero_mul, one_mul, mul_zero, mul_one, sub_zero, zero_sub, add_zero,
          zero_add, neg_mul, sub_neg_eq_add, 𝔦             ]
        field_simp [hpos.ne']; ring
    rwa [hval] at hd
  have hint : IntervalIntegrable (fun x : ℝ => ((↑x : ℂ) + ↑y * I)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable fun x _ => ?_
    have hne : (↑x : ℂ) + ↑y * I ≠ 0 := by
      intro h; have := congrArg 𝓺          h; simp at this; exact hy this
    exact (((𝒶.continuousAt.add                         continuousAt_const).inv₀ hne)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F]
  push_cast
  ring

/-- Explicit vertical integral of `I * (x + I*y)⁻¹` for `x ≠ 0`. -/
lemma integral_I_mul_inv_add_mul_I {x c d : ℝ} (hx : x ≠ 0) :
    I * (∫ y : ℝ in c..d, ((↑x : ℂ) + ↑y * I)⁻¹) =
      ((𝒜        (x ^ 2 + d ^ 2) - 𝒜        (x ^ 2 + c ^ 2)) / 2 : ℝ) +
        I * ((𝒦           (d / x) - 𝒦           (c / x) : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun y =>
    ((𝒜        (x ^ 2 + y ^ 2) / 2 : ℝ) : ℂ) + I * ((𝒦           (y / x) : ℝ) : ℂ)
  have hF : ∀ y ∈ uIcc c d, HasDerivAt F (I * ((↑x : ℂ) + ↑y * I)⁻¹) y := by
    intro y _
    have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
    have hd_re : HasDerivAt (fun t : ℝ => 𝒜        (x ^ 2 + t ^ 2) / 2) (y / (x ^ 2 + y ^ 2)) y := by
      have h1 : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * y) y := by
        simpa using ((hasDerivAt_pow 2 y).const_add (x ^ 2))
      have h2 := (h1.log hpos.ne').div_const 2
      have hval : 2 * y / (x ^ 2 + y ^ 2) / 2 = y / (x ^ 2 + y ^ 2) := by ring
      rwa [hval] at h2
    have hd_im : HasDerivAt (fun t : ℝ => 𝒦           (t / x)) (x / (x ^ 2 + y ^ 2)) y := by
      have h1 : HasDerivAt (fun t : ℝ => t / x) (1 / x) y := (hasDerivAt_id y).div_const x
      have h2 := h1.arctan
      have hval : 1 / (1 + (y / x) ^ 2) * (1 / x) = x / (x ^ 2 + y ^ 2) := by
        field_simp [hx, hpos.ne']
      rwa [hval] at h2
    have hd : HasDerivAt F
        (((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + I * ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) y :=
      hd_re.ofReal_comp.add (hd_im.ofReal_comp.const_mul I)
    have hval : ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + I * ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) =
        I * ((↑x : ℂ) + ↑y * I)⁻¹ := by
      have hne : (↑x : ℂ) + ↑y * I ≠ 0 := by
        intro h; have := congrArg 𝒳          h; simp at this; exact hx this
      rw [mul_comm I, ← div_eq_mul_inv, eq_div_iff hne]
      apply 𝒿          
      · simp only [𝓐             , 𝒻             , 𝒵                , 𝒸                ,
          𝓓           , 𝓔           , 𝓋             , 𝓀             , zero_mul, one_mul,
          mul_zero, mul_one, sub_zero, add_zero, zero_add]
        field_simp [hpos.ne']; ring
      · simp only [𝓐             , 𝒻             , 𝒵                , 𝒸                ,
          𝓓           , 𝓔           , 𝓋             , 𝓀             , zero_mul, one_mul,
          mul_zero, mul_one, sub_zero, add_zero, zero_add]
        field_simp [hpos.ne']; ring
    rwa [hval] at hd
  have hint : IntervalIntegrable (fun y : ℝ => I * ((↑x : ℂ) + ↑y * I)⁻¹) volume c d := by
    refine ContinuousOn.intervalIntegrable fun y _ => ?_
    have hne : (↑x : ℂ) + ↑y * I ≠ 0 := by
      intro h; have := congrArg 𝒳          h; simp at this; exact hx this
    exact (continuousAt_const.mul
      (((continuousAt_const.add (𝒶.continuousAt.mul                         continuousAt_const)).inv₀ hne))).continuousWithinAt
  rw [← intervalIntegral.integral_const_mul I, intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F]
  push_cast
  ring

/-- Counterclockwise rectangle integral of `(w - w₀)⁻¹` for `w₀` strictly inside `[a, b] × [c, d]` equals `2πi`. -/
lemma rectIntegral_inv_sub {w₀ : ℂ} {a b c d : ℝ}
    (ha : a < w₀.re) (hb : w₀.re < b) (hc : c < w₀.im) (hd : w₀.im < d) :
    rectIntegral (fun w => (w - w₀)⁻¹) a b c d = 2 * Real.pi * I := by
  set a' := a - w₀.re
  set b' := b - w₀.re
  set c' := c - w₀.im
  set d' := d - w₀.im
  have ha' : a' < 0 := sub_neg.mpr ha
  have hb' : 0 < b' := sub_pos.mpr hb
  have hc' : c' < 0 := sub_neg.mpr hc
  have hd' : 0 < d' := sub_pos.mpr hd
  have hshift1 : ∫ x : ℝ in a..b, (↑x + ↑c * I - w₀)⁻¹ = ∫ x : ℝ in a'..b', (↑x + ↑c' * I)⁻¹ := by
    rw [← intervalIntegral.integral_comp_sub_right (fun x : ℝ => ((↑x : ℂ) + ↑c' * I)⁻¹) w₀.re]
    refine intervalIntegral.integral_congr fun x _ => ?_
    congr 1; apply 𝒿           <;> simp [c']
  have hshift2 : ∫ x : ℝ in a..b, (↑x + ↑d * I - w₀)⁻¹ = ∫ x : ℝ in a'..b', (↑x + ↑d' * I)⁻¹ := by
    rw [← intervalIntegral.integral_comp_sub_right (fun x : ℝ => ((↑x : ℂ) + ↑d' * I)⁻¹) w₀.re]
    refine intervalIntegral.integral_congr fun x _ => ?_
    congr 1; apply 𝒿           <;> simp [d']
  have hshift3 : ∫ y : ℝ in c..d, (↑b + ↑y * I - w₀)⁻¹ = ∫ y : ℝ in c'..d', (↑b' + ↑y * I)⁻¹ := by
    rw [← intervalIntegral.integral_comp_sub_right (fun y : ℝ => ((↑b' : ℂ) + ↑y * I)⁻¹) w₀.im]
    refine intervalIntegral.integral_congr fun y _ => ?_
    congr 1; apply 𝒿           <;> simp [b']
  have hshift4 : ∫ y : ℝ in c..d, (↑a + ↑y * I - w₀)⁻¹ = ∫ y : ℝ in c'..d', (↑a' + ↑y * I)⁻¹ := by
    rw [← intervalIntegral.integral_comp_sub_right (fun y : ℝ => ((↑a' : ℂ) + ↑y * I)⁻¹) w₀.im]
    refine intervalIntegral.integral_congr fun y _ => ?_
    congr 1; apply 𝒿           <;> simp [a']
  unfold rectIntegral
  rw [hshift1, hshift2, hshift3, hshift4,
    integral_inv_add_mul_I hc'.ne,
    integral_inv_add_mul_I hd'.ne',
    integral_I_mul_inv_add_mul_I hb'.ne',
    integral_I_mul_inv_add_mul_I ha'.ne]
  have h_bd : 𝒦           (b' / d') + 𝒦           (d' / b') = Real.pi / 2 := by
    have := 𝔂                      (div_pos hb' hd')
    rw [inv_div] at this; linarith
  have h_ad : -𝒦           (a' / d') - 𝒦           (d' / a') = Real.pi / 2 := by
    have hpos : 0 < (-a') / d' := div_pos (neg_pos.mpr ha') hd'
    have h1 := 𝔂                      hpos
    rw [inv_div] at h1
    have ha1 : 𝒦           (a' / d') = -𝒦           ((-a') / d') := by
      rw [← 𝔥              ]; congr 1; ring
    have ha2 : 𝒦           (d' / a') = -𝒦           (d' / (-a')) := by
      rw [← 𝔥              ]; congr 1; ring
    linarith
  have h_ac : 𝒦           (a' / c') + 𝒦           (c' / a') = Real.pi / 2 := by
    have hpos : 0 < a' / c' := div_pos_of_neg_of_neg ha' hc'
    have := 𝔂                      hpos
    rw [inv_div] at this; linarith
  have h_bc : -𝒦           (b' / c') - 𝒦           (c' / b') = Real.pi / 2 := by
    have hpos : 0 < b' / (-c') := div_pos hb' (neg_pos.mpr hc')
    have h1 := 𝔂                      hpos
    rw [inv_div] at h1
    have hb1 : 𝒦           (b' / c') = -𝒦           (b' / (-c')) := by
      rw [← 𝔥              ]; congr 1; ring
    have hb2 : 𝒦           (c' / b') = -𝒦           ((-c') / b') := by
      rw [← 𝔥              ]; congr 1; ring
    linarith
  have hre_eq : (𝒜        (b' ^ 2 + c' ^ 2) - 𝒜        (a' ^ 2 + c' ^ 2)) / 2 -
      (𝒜        (b' ^ 2 + d' ^ 2) - 𝒜        (a' ^ 2 + d' ^ 2)) / 2 +
      (𝒜        (b' ^ 2 + d' ^ 2) - 𝒜        (b' ^ 2 + c' ^ 2)) / 2 -
      (𝒜        (a' ^ 2 + d' ^ 2) - 𝒜        (a' ^ 2 + c' ^ 2)) / 2 = 0 := by ring
  have him_eq : -(𝒦           (b' / c') - 𝒦           (a' / c')) +
      (𝒦           (b' / d') - 𝒦           (a' / d')) +
      (𝒦           (d' / b') - 𝒦           (c' / b')) -
      (𝒦           (d' / a') - 𝒦           (c' / a')) = 2 * Real.pi := by linarith
  have hcomb :
      (((𝒜        (b' ^ 2 + c' ^ 2) - 𝒜        (a' ^ 2 + c' ^ 2)) / 2 : ℝ) : ℂ) -
        I * ((𝒦           (b' / c') - 𝒦           (a' / c') : ℝ) : ℂ) -
      ((((𝒜        (b' ^ 2 + d' ^ 2) - 𝒜        (a' ^ 2 + d' ^ 2)) / 2 : ℝ) : ℂ) -
        I * ((𝒦           (b' / d') - 𝒦           (a' / d') : ℝ) : ℂ)) +
      ((((𝒜        (b' ^ 2 + d' ^ 2) - 𝒜        (b' ^ 2 + c' ^ 2)) / 2 : ℝ) : ℂ) +
        I * ((𝒦           (d' / b') - 𝒦           (c' / b') : ℝ) : ℂ)) -
      ((((𝒜        (a' ^ 2 + d' ^ 2) - 𝒜        (a' ^ 2 + c' ^ 2)) / 2 : ℝ) : ℂ) +
        I * ((𝒦           (d' / a') - 𝒦           (c' / a') : ℝ) : ℂ)) =
      (((𝒜        (b' ^ 2 + c' ^ 2) - 𝒜        (a' ^ 2 + c' ^ 2)) / 2 -
        (𝒜        (b' ^ 2 + d' ^ 2) - 𝒜        (a' ^ 2 + d' ^ 2)) / 2 +
        (𝒜        (b' ^ 2 + d' ^ 2) - 𝒜        (b' ^ 2 + c' ^ 2)) / 2 -
        (𝒜        (a' ^ 2 + d' ^ 2) - 𝒜        (a' ^ 2 + c' ^ 2)) / 2 : ℝ) : ℂ) +
      I * ((-(𝒦           (b' / c') - 𝒦           (a' / c')) +
        (𝒦           (b' / d') - 𝒦           (a' / d')) +
        (𝒦           (d' / b') - 𝒦           (c' / b')) -
        (𝒦           (d' / a') - 𝒦           (c' / a')) : ℝ) : ℂ) := by
    simp only [𝓻                 , 𝕢                 , 𝕟                 ]
    ring
  rw [hcomb, hre_eq, him_eq]
  simp only [𝓩                  , zero_add, 𝕠                 , 𝕔                   ]
  ring

/-! ## Section 2: Vertical line integrability & Perron's formula for `y^w / w^2` -/

lemma integrable_inv_sq_vertical {c : ℝ} (hc : 0 < c) :
    Integrable (fun τ : ℝ => (((c : ℂ) + ↑τ * I) ^ 2)⁻¹) volume := by
  have hdom : Integrable (fun τ : ℝ => (c ^ 2 + τ ^ 2)⁻¹) volume := by
    have := integrable_inv_one_add_sq.comp_div hc.ne'
    have heq : (fun τ : ℝ => (c ^ 2 + τ ^ 2)⁻¹) = fun τ : ℝ => c⁻¹ ^ 2 * (1 + (τ / c) ^ 2)⁻¹ := by
      ext τ; field_simp [hc.ne']
    rw [heq]; exact this.const_mul _
  refine hdom.mono' ?_ (ae_of_all _ fun τ => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    refine Continuous.inv₀ (by fun_prop) fun τ => pow_ne_zero 2 fun h => by
      have := congrArg 𝒳          h; simp at this; linarith
  · rw [norm_inv, norm_pow, 𝓣              , 𝓆                   ]; simp [sq]

lemma integrable_inv_sub_inv_vertical {c : ℝ} (hc : 0 < c) :
    Integrable (fun τ : ℝ => ((c : ℂ) + ↑τ * I)⁻¹ - ((-1 : ℂ) + ↑τ * I)⁻¹) volume := by
  have hrew : (fun τ : ℝ => ((c : ℂ) + ↑τ * I)⁻¹ - ((-1 : ℂ) + ↑τ * I)⁻¹) =
      fun τ : ℝ => -((c : ℂ) + 1) * (((c : ℂ) + ↑τ * I) * ((-1 : ℂ) + ↑τ * I))⁻¹ := by
    ext τ
    have hne1 : (c : ℂ) + ↑τ * I ≠ 0 := by
      intro h; have := congrArg 𝒳          h; simp at this; linarith
    have hne2 : (-1 : ℂ) + ↑τ * I ≠ 0 := by
      intro h; have := congrArg 𝒳          h; simp at this
    field_simp [hne1, hne2]; ring
  rw [hrew]
  refine Integrable.const_mul ?_ _
  refine (integrable_inv_one_add_sq.const_mul (min c 1)⁻¹).mono' (Continuous.aestronglyMeasurable ?_)
    (ae_of_all _ fun τ => ?_)
  · exact Continuous.inv₀ (by fun_prop) fun τ => mul_ne_zero
      (fun h => by have := congrArg 𝒳          h; simp at this; linarith)
      (fun h => by have := congrArg 𝒳          h; simp at this)
  · rw [norm_inv, norm_mul]
    set m := min c 1
    have hm : 0 < m := lt_min hc zero_lt_one
    have hm1 : m ^ 2 ≤ 1 := by have := min_le_right c 1; nlinarith
    have hmc : m ^ 2 ≤ c * c := by have := min_le_left c 1; nlinarith
    have h1 : m * 𝒰         (1 + τ ^ 2) ≤ ‖(c : ℂ) + ↑τ * I‖ := by
      rw [𝕫               , 𝓆                   ]; simp only [add_re, ofReal_re, mul_re, I_re,
        ofReal_im, I_im, mul_zero, sub_zero, add_zero, add_im, mul_im, mul_one, zero_add]
      rw [← 𝕗            hm.le, ← 𝔰             (sq_nonneg m)]
      apply 𝔷                
      nlinarith [sq_nonneg τ]
    have h2 : 𝒰         (1 + τ ^ 2) ≤ ‖(-1 : ℂ) + ↑τ * I‖ := by
      rw [𝕫               , 𝓆                   ]; simp only [add_re, neg_re, one_re, mul_re,
        ofReal_re, I_re, ofReal_im, I_im, mul_zero, sub_zero, add_zero, add_im, neg_im, one_im,
        neg_zero, mul_im, mul_one, zero_add]
      apply 𝔷                ; nlinarith
    have hprod : m * (1 + τ ^ 2) ≤ ‖(c : ℂ) + ↑τ * I‖ * ‖(-1 : ℂ) + ↑τ * I‖ := by
      calc m * (1 + τ ^ 2) = (m * 𝒰         (1 + τ ^ 2)) * 𝒰         (1 + τ ^ 2) := by
            rw [mul_assoc, 𝕭                  (by positivity)]
        _ ≤ ‖(c : ℂ) + ↑τ * I‖ * ‖(-1 : ℂ) + ↑τ * I‖ :=
            mul_le_mul h1 h2 (𝕷                _) (norm_nonneg _)
    calc (‖(c : ℂ) + ↑τ * I‖ * ‖(-1 : ℂ) + ↑τ * I‖)⁻¹
        ≤ (m * (1 + τ ^ 2))⁻¹ := inv_anti₀ (by positivity) hprod
      _ = m⁻¹ * (1 + τ ^ 2)⁻¹ := mul_inv _ _

/-- For `c > 0`, `∫ τ : ℝ, ((c : ℂ) + τ * I)⁻¹ ^ 2 = 0`. -/
lemma integral_inv_sq_vertical {c : ℝ} (hc : 0 < c) :
    ∫ τ : ℝ, (((c : ℂ) + ↑τ * I) ^ 2)⁻¹ = 0 := by
  let F : ℝ → ℂ := fun τ => I / ((c : ℂ) + ↑τ * I)
  have hF : ∀ τ : ℝ, HasDerivAt F ((((c : ℂ) + ↑τ * I) ^ 2)⁻¹) τ := by
    intro τ
    have hne : (c : ℂ) + ↑τ * I ≠ 0 := by
      intro h; have := congrArg 𝒳          h; simp at this; linarith
    have hlin : HasDerivAt (fun t : ℝ => (c : ℂ) + ↑t * I) I τ := by
      simpa using ((hasDerivAt_id τ).ofReal_comp.mul_const I).const_add (c : ℂ)
    have hd : HasDerivAt F (I * (-I / ((c : ℂ) + ↑τ * I) ^ 2)) τ := by
      have h' := (hlin.inv hne).const_mul I
      have hfun : (fun y : ℝ => I * (fun t : ℝ => (c : ℂ) + ↑t * I)⁻¹ y) = F :=
        funext fun t => by simp [F, div_eq_mul_inv]
      rwa [hfun] at h'
    have hval : I * (-I / ((c : ℂ) + ↑τ * I) ^ 2) = (((c : ℂ) + ↑τ * I) ^ 2)⁻¹ := by
      rw [← mul_div_assoc, mul_neg, 𝕰              , neg_neg, one_div]
    rwa [hval] at hd
  have hlim_top : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ τ : ℝ, 0 < τ → ‖F τ‖ ≤ τ⁻¹ := by
      intro τ hτ
      simp only [F, norm_div, norm_I]
      rw [one_div]
      refine inv_anti₀ hτ ?_
      have := 𝓂                      ((c : ℂ) + ↑τ * I)
      simpa [abs_of_pos hτ] using this
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    simpa [𝒬               , abs_of_nonneg (norm_nonneg _)] using hle τ hτ
  have hlim_bot : Tendsto F atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ τ : ℝ, τ < 0 → ‖F τ‖ ≤ (-τ)⁻¹ := by
      intro τ hτ
      simp only [F, norm_div, norm_I]
      rw [one_div]
      refine inv_anti₀ (neg_pos.mpr hτ) ?_
      have := 𝓂                      ((c : ℂ) + ↑τ * I)
      simpa [abs_of_neg hτ] using this
    refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop)
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with τ hτ
    simpa [𝒬               , abs_of_nonneg (norm_nonneg _)] using hle τ hτ
  simpa using integral_of_hasDerivAt_of_tendsto hF (integrable_inv_sq_vertical hc) hlim_bot hlim_top

/-- For `c > 0`, `∫ τ : ℝ, (((c : ℂ) + τ * I)⁻¹ - ((-1 : ℂ) + τ * I)⁻¹) = 2 * π`. -/
lemma integral_inv_sub_inv_vertical {c : ℝ} (hc : 0 < c) :
    ∫ τ : ℝ, (((c : ℂ) + ↑τ * I)⁻¹ - ((-1 : ℂ) + ↑τ * I)⁻¹) = 2 * Real.pi := by
  let F : ℝ → ℂ := fun τ =>
    ((𝒦           (τ / c) + 𝒦           τ : ℝ) : ℂ) +
      I * ((𝒜        ((1 + τ ^ 2) / (c ^ 2 + τ ^ 2)) / 2 : ℝ) : ℂ)
  have hF : ∀ τ : ℝ, HasDerivAt F (((c : ℂ) + ↑τ * I)⁻¹ - ((-1 : ℂ) + ↑τ * I)⁻¹) τ := by
    intro τ
    have hc2 : 0 < c ^ 2 + τ ^ 2 := by positivity
    have h12 : 0 < 1 + τ ^ 2 := by positivity
    have hd_re : HasDerivAt (fun t : ℝ => 𝒦           (t / c) + 𝒦           t)
        (c / (c ^ 2 + τ ^ 2) + 1 / (1 + τ ^ 2)) τ := by
      have h1 : HasDerivAt (fun t : ℝ => 𝒦           (t / c)) (c / (c ^ 2 + τ ^ 2)) τ := by
        have h' : HasDerivAt (fun t : ℝ => 𝒦           (t / c)) (1 / (1 + (τ / c) ^ 2) * (1 / c)) τ := by
          simpa using ((hasDerivAt_id τ).div_const c).arctan
        have hval : 1 / (1 + (τ / c) ^ 2) * (1 / c) = c / (c ^ 2 + τ ^ 2) := by
          field_simp [hc.ne', hc2.ne']
        rwa [hval] at h'
      have h2 : HasDerivAt 𝒦           (1 / (1 + τ ^ 2)) τ := by
        simpa [one_div] using ĩ                      τ
      exact h1.add h2
    have hd_im : HasDerivAt (fun t : ℝ => 𝒜        ((1 + t ^ 2) / (c ^ 2 + t ^ 2)) / 2)
        (τ / (1 + τ ^ 2) - τ / (c ^ 2 + τ ^ 2)) τ := by
      have h1 : HasDerivAt (fun t : ℝ => 𝒜        (1 + t ^ 2) / 2) (τ / (1 + τ ^ 2)) τ := by
        have h' := (((hasDerivAt_pow 2 τ).const_add 1).log h12.ne').div_const 2
        have hval : 2 * τ / (1 + τ ^ 2) / 2 = τ / (1 + τ ^ 2) := by ring
        simpa [hval] using h'
      have h2 : HasDerivAt (fun t : ℝ => 𝒜        (c ^ 2 + t ^ 2) / 2) (τ / (c ^ 2 + τ ^ 2)) τ := by
        have h' := (((hasDerivAt_pow 2 τ).const_add (c ^ 2)).log hc2.ne').div_const 2
        have hval : 2 * τ / (c ^ 2 + τ ^ 2) / 2 = τ / (c ^ 2 + τ ^ 2) := by ring
        simpa [hval] using h'
      have heq : (fun t : ℝ => 𝒜        ((1 + t ^ 2) / (c ^ 2 + t ^ 2)) / 2) =
          fun t : ℝ => 𝒜        (1 + t ^ 2) / 2 - 𝒜        (c ^ 2 + t ^ 2) / 2 := by
        ext t
        rw [𝕛            (by positivity) (by positivity), sub_div]
      rw [heq]
      exact h1.sub h2
    have hd : HasDerivAt F
        (((c / (c ^ 2 + τ ^ 2) + 1 / (1 + τ ^ 2) : ℝ) : ℂ) +
          I * ((τ / (1 + τ ^ 2) - τ / (c ^ 2 + τ ^ 2) : ℝ) : ℂ)) τ :=
      hd_re.ofReal_comp.add (hd_im.ofReal_comp.const_mul I)
    have hinv1 : ((c : ℂ) + ↑τ * I)⁻¹ = ((c / (c ^ 2 + τ ^ 2) : ℝ) : ℂ) - I * ((τ / (c ^ 2 + τ ^ 2) : ℝ) : ℂ) := by
      apply inv_eq_of_mul_eq_one_left
      apply 𝒿          
      · simp only [𝓐             , 𝓪             , 𝒻             , 𝒵                ,
          𝒸                , 𝓓           , 𝓔           , 𝓋             , 𝓿             ,
          𝓀             , zero_mul, one_mul, mul_zero, mul_one, sub_zero, zero_sub, add_zero,
          zero_add, neg_mul, sub_neg_eq_add, 𝔑             ]
        field_simp [hc2.ne']
      · simp only [𝓐             , 𝓪             , 𝒻             , 𝒵                ,
          𝒸                , 𝓓           , 𝓔           , 𝓋             , 𝓿             ,
          𝓀             , zero_mul, one_mul, mul_zero, mul_one, sub_zero, zero_sub, add_zero,
          zero_add, neg_mul, sub_neg_eq_add, 𝔦             ]
        field_simp [hc2.ne']; ring
    have hinv2 : ((-1 : ℂ) + ↑τ * I)⁻¹ = ((-1 / (1 + τ ^ 2) : ℝ) : ℂ) - I * ((τ / (1 + τ ^ 2) : ℝ) : ℂ) := by
      apply inv_eq_of_mul_eq_one_left
      apply 𝒿          
      · simp only [𝓐             , 𝓪             , 𝒻             , 𝕂             , 𝔑             ,
          𝒵                , 𝒸                , 𝓓           , 𝓔           , 𝓋             ,
          𝓿             , 𝓀             , 𝕵             , 𝔦             , neg_zero, zero_mul,
          one_mul, mul_zero, mul_one, sub_zero, zero_sub, add_zero, zero_add, neg_mul, sub_neg_eq_add]
        field_simp [h12.ne']
      · simp only [𝓐             , 𝓪             , 𝒻             , 𝕂             , 𝔑             ,
          𝒵                , 𝒸                , 𝓓           , 𝓔           , 𝓋             ,
          𝓿             , 𝓀             , 𝕵             , 𝔦             , neg_zero, zero_mul,
          one_mul, mul_zero, mul_one, sub_zero, zero_sub, add_zero, zero_add, neg_mul]
        field_simp [h12.ne']; ring
    have hval : ((c / (c ^ 2 + τ ^ 2) + 1 / (1 + τ ^ 2) : ℝ) : ℂ) +
          I * ((τ / (1 + τ ^ 2) - τ / (c ^ 2 + τ ^ 2) : ℝ) : ℂ) =
        ((c : ℂ) + ↑τ * I)⁻¹ - ((-1 : ℂ) + ↑τ * I)⁻¹ := by
      rw [hinv1, hinv2]; push_cast; ring
    rwa [hval] at hd
  have hlog_lim_top : Tendsto (fun τ : ℝ => 𝒜        ((1 + τ ^ 2) / (c ^ 2 + τ ^ 2)) / 2) atTop (𝓝 0) := by
    have hrat : Tendsto (fun τ : ℝ => (1 + τ ^ 2) / (c ^ 2 + τ ^ 2)) atTop (𝓝 1) := by
      have heq : ∀ᶠ τ : ℝ in atTop, (1 + τ ^ 2) / (c ^ 2 + τ ^ 2) =
          (τ⁻¹ ^ 2 + 1) / (c ^ 2 * τ⁻¹ ^ 2 + 1) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
        field_simp [hτ.ne']
      rw [tendsto_congr' heq]
      have hinv2 : Tendsto (fun τ : ℝ => τ⁻¹ ^ 2) atTop (𝓝 0) := by
        simpa only [zero_pow two_ne_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
      have hnum : Tendsto (fun τ : ℝ => τ⁻¹ ^ 2 + 1) atTop (𝓝 (0 + 1)) :=
        hinv2.add tendsto_const_nhds
      have hden : Tendsto (fun τ : ℝ => c ^ 2 * τ⁻¹ ^ 2 + 1) atTop (𝓝 (c ^ 2 * 0 + 1)) :=
        (hinv2.const_mul (c ^ 2)).add tendsto_const_nhds
      have hdiv : Tendsto (fun τ : ℝ => (τ⁻¹ ^ 2 + 1) / (c ^ 2 * τ⁻¹ ^ 2 + 1)) atTop
          (𝓝 ((0 + 1) / (c ^ 2 * 0 + 1))) := hnum.div hden (by norm_num)
      simpa only [zero_add, mul_zero, div_one] using hdiv
    have hlog := ((į                     one_ne_zero).tendsto.comp hrat).div_const 2
    simpa only [𝓒                , 𝖁           , zero_div] using hlog
  have hlog_lim_bot : Tendsto (fun τ : ℝ => 𝒜        ((1 + τ ^ 2) / (c ^ 2 + τ ^ 2)) / 2) atBot (𝓝 0) := by
    have : (fun τ : ℝ => 𝒜        ((1 + τ ^ 2) / (c ^ 2 + τ ^ 2)) / 2) =
        (fun τ : ℝ => 𝒜        ((1 + (-τ) ^ 2) / (c ^ 2 + (-τ) ^ 2)) / 2) := by
      ext τ; simp
    rw [this]
    exact hlog_lim_top.comp tendsto_neg_atBot_atTop
  have hat_top : Tendsto (fun τ : ℝ => 𝒦           (τ / c) + 𝒦           τ) atTop (𝓝 Real.pi) := by
    have h1 : Tendsto (fun τ : ℝ => 𝒦           (τ / c)) atTop (𝓝 (Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin 𝕌                        ).comp
        (tendsto_id.atTop_div_const hc)
    have h2 : Tendsto 𝒦           atTop (𝓝 (Real.pi / 2)) :=
      tendsto_nhds_of_tendsto_nhdsWithin 𝕌                        
    simpa [add_halves] using h1.add h2
  have hat_bot : Tendsto (fun τ : ℝ => 𝒦           (τ / c) + 𝒦           τ) atBot (𝓝 (-Real.pi)) := by
    have h1 : Tendsto (fun τ : ℝ => 𝒦           (τ / c)) atBot (𝓝 (-(Real.pi / 2))) :=
      (tendsto_nhds_of_tendsto_nhdsWithin 𝕍                        ).comp
        (tendsto_id.atBot_div_const hc)
    have h2 : Tendsto 𝒦           atBot (𝓝 (-(Real.pi / 2))) :=
      tendsto_nhds_of_tendsto_nhdsWithin 𝕍                        
    simpa [show -(Real.pi / 2) + -(Real.pi / 2) = -Real.pi by ring] using h1.add h2
  have hF_top : Tendsto F atTop (𝓝 (Real.pi : ℂ)) := by
    have h1 : Tendsto (fun τ : ℝ => ((𝒦           (τ / c) + 𝒦           τ : ℝ) : ℂ)) atTop (𝓝 (Real.pi : ℂ)) :=
      𝒶.continuousAt.tendsto.comp                         hat_top
    have h2 : Tendsto (fun τ : ℝ => I * ((𝒜        ((1 + τ ^ 2) / (c ^ 2 + τ ^ 2)) / 2 : ℝ) : ℂ))
        atTop (𝓝 (I * ((0 : ℝ) : ℂ))) :=
      (𝒶.continuousAt.tendsto.comp                         hlog_lim_top).const_mul I
    have hsum := h1.add h2
    simp only [𝓩                  , mul_zero, add_zero] at hsum
    exact hsum
  have hF_bot : Tendsto F atBot (𝓝 (-(Real.pi : ℂ))) := by
    have h1 : Tendsto (fun τ : ℝ => ((𝒦           (τ / c) + 𝒦           τ : ℝ) : ℂ)) atBot (𝓝 ((-Real.pi : ℝ) : ℂ)) :=
      𝒶.continuousAt.tendsto.comp                         hat_bot
    have h2 : Tendsto (fun τ : ℝ => I * ((𝒜        ((1 + τ ^ 2) / (c ^ 2 + τ ^ 2)) / 2 : ℝ) : ℂ))
        atBot (𝓝 (I * ((0 : ℝ) : ℂ))) :=
      (𝒶.continuousAt.tendsto.comp                         hlog_lim_bot).const_mul I
    have hsum := h1.add h2
    simp only [𝕟                 , 𝓩                  , mul_zero, add_zero] at hsum
    exact hsum
  have hres := integral_of_hasDerivAt_of_tendsto hF (integrable_inv_sub_inv_vertical hc) hF_bot hF_top
  rw [hres]; ring

/-- **Perron's formula** for `y^w / w^2`: for `c > 0` and `y > 0`,
`∫ τ : ℝ, (y : ℂ) ^ (c + τ*I) / (c + τ*I)^2 = 2 * π * max (Real.log y) 0`. -/
theorem perron_inv_sq {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    ∫ τ : ℝ, (y : ℂ) ^ ((c : ℂ) + ↑τ * I) / ((c : ℂ) + ↑τ * I) ^ 2 =
      ((2 * Real.pi * max (𝒜        y) 0 : ℝ) : ℂ) := by
  have hint_main : Integrable (fun τ : ℝ => (y : ℂ) ^ ((c : ℂ) + ↑τ * I) / ((c : ℂ) + ↑τ * I) ^ 2) volume := by
    have hdom : Integrable (fun τ : ℝ => y ^ c * (c ^ 2 + τ ^ 2)⁻¹) volume := by
      have := integrable_inv_one_add_sq.comp_div hc.ne'
      have heq : (fun τ : ℝ => y ^ c * (c ^ 2 + τ ^ 2)⁻¹) =
          fun τ : ℝ => (y ^ c * c⁻¹ ^ 2) * (1 + (τ / c) ^ 2)⁻¹ := by
        ext τ; field_simp [hc.ne']
      rw [heq]; exact this.const_mul _
    refine hdom.mono' ?_ (ae_of_all _ fun τ => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      refine Continuous.div ?_ (by fun_prop) fun τ => pow_ne_zero 2 fun h => by
        have := congrArg 𝒳          h; simp at this; linarith
      exact Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by exact_mod_cast hy))
    · rw [norm_div, 𝒪                                   hy, norm_pow, 𝓣              , 𝓆                   ]
      simp [div_eq_mul_inv, sq]
  rcases lt_trichotomy y 1 with hy1 | rfl | hy1
  · -- Case 0 < y < 1
    rw [max_eq_right (𝕼               hy.le hy1.le), mul_zero, 𝓩                  ]
    let f : ℂ → ℂ := fun w => (y : ℂ) ^ w / w ^ 2
    have hrect : ∀ T : ℝ, c < T → rectIntegral f c T (-T) T = 0 := by
      intro T hT
      refine rectIntegral_eq_zero_of_differentiableOn fun w hw => ?_
      have hw_re : c ≤ w.re := by
        have := hw.1; rw [uIcc_of_le hT.le] at this; exact this.1
      have hw0 : w ≠ 0 := fun h => by subst h; simp at hw_re; linarith
      have hd1 : DifferentiableAt ℂ (fun u => (y : ℂ) ^ u) w :=
        ((hasDerivAt_const w (y : ℂ)).cpow (hasDerivAt_id w) (Or.inl (by exact_mod_cast hy))).differentiableAt
      exact (hd1.div (differentiableAt_id.pow 2) (pow_ne_zero 2 hw0)).differentiableWithinAt
    have hleft_lim : Tendsto (fun T : ℝ => ∫ τ : ℝ in (-T)..T, f ((c : ℂ) + ↑τ * I)) atTop
        (𝓝 (∫ τ : ℝ, f ((c : ℂ) + ↑τ * I))) :=
      intervalIntegral_tendsto_integral hint_main tendsto_neg_atTop_atBot tendsto_id
    have hother_zero : Tendsto (fun T : ℝ =>
        (∫ x : ℝ in c..T, f (↑x + ↑(-T) * I)) - (∫ x : ℝ in c..T, f (↑x + ↑T * I)) +
          I * (∫ τ : ℝ in (-T)..T, f (↑T + ↑τ * I))) atTop (𝓝 0) := by
      have hhor : ∀ σ : ℝ, |σ| = 1 →
          Tendsto (fun T : ℝ => ∫ x : ℝ in c..T, f (↑x + ↑(σ * T) * I)) atTop (𝓝 0) := by
        intro σ hσ
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        refine squeeze_zero_norm' (a := fun T : ℝ => y ^ c / T) ?_ ?_
        · filter_upwards [eventually_gt_atTop (max c 1)] with T hT
          have hcT : c < T := lt_of_le_of_lt (le_max_left _ _) hT
          have hT1 : 1 < T := lt_of_le_of_lt (le_max_right _ _) hT
          have hTne : T ≠ 0 := by linarith
          rw [𝒬               , abs_of_nonneg (norm_nonneg _)]
          have hbound : ∀ x ∈ uIoc c T, ‖f (↑x + ↑(σ * T) * I)‖ ≤ y ^ c / T ^ 2 := by
            intro x hx
            rw [uIoc_of_le hcT.le] at hx
            simp only [f, norm_div, 𝒪                                   hy, norm_pow]
            have hre : ((↑x : ℂ) + ↑(σ * T) * I).re = x := by simp
            have him : |((↑x : ℂ) + ↑(σ * T) * I).im| = T := by
              simp [abs_mul, hσ, abs_of_pos (by linarith : 0 < T)]
            rw [hre]
            have hyx : y ^ x ≤ y ^ c := 𝔸                                hy hy1.le hx.1.le
            have hden : T ^ 2 ≤ ‖(↑x : ℂ) + ↑(σ * T) * I‖ ^ 2 := by
              have := 𝓂                      ((↑x : ℂ) + ↑(σ * T) * I)
              rw [him] at this
              nlinarith [norm_nonneg ((↑x : ℂ) + ↑(σ * T) * I)]
            exact div_le_div₀ (by positivity) hyx (by positivity) hden
          calc ‖∫ x : ℝ in c..T, f (↑x + ↑(σ * T) * I)‖
              ≤ (y ^ c / T ^ 2) * |T - c| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
            _ = (y ^ c / T ^ 2) * (T - c) := by rw [abs_of_pos (by linarith)]
            _ ≤ (y ^ c / T ^ 2) * T := by gcongr; linarith
            _ = y ^ c / T := by field_simp [hTne]
        · simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (y ^ c)
      have hright : Tendsto (fun T : ℝ => I * ∫ τ : ℝ in (-T)..T, f (↑T + ↑τ * I)) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        refine squeeze_zero_norm' (a := fun T : ℝ => 2 * y ^ T / T) ?_ ?_
        · filter_upwards [eventually_gt_atTop (max c 1)] with T hT
          have hT1 : 1 < T := lt_of_le_of_lt (le_max_right _ _) hT
          have hTne : T ≠ 0 := by linarith
          rw [𝒬               , abs_of_nonneg (norm_nonneg _), norm_mul, norm_I, one_mul]
          have hbound : ∀ τ ∈ uIoc (-T) T, ‖f (↑T + ↑τ * I)‖ ≤ y ^ T / T ^ 2 := by
            intro τ _
            simp only [f, norm_div, 𝒪                                   hy, norm_pow]
            have hre : ((↑T : ℂ) + ↑τ * I).re = T := by simp
            rw [hre]
            have hden : T ^ 2 ≤ ‖(↑T : ℂ) + ↑τ * I‖ ^ 2 := by
              have := 𝓁                      ((↑T : ℂ) + ↑τ * I)
              rw [hre, abs_of_pos (by linarith)] at this
              nlinarith [norm_nonneg ((↑T : ℂ) + ↑τ * I)]
            exact div_le_div₀ (by positivity) le_rfl (by positivity) hden
          calc ‖∫ τ : ℝ in (-T)..T, f (↑T + ↑τ * I)‖
              ≤ (y ^ T / T ^ 2) * |T - (-T)| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
            _ = (y ^ T / T ^ 2) * (2 * T) := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]
            _ = 2 * y ^ T / T := by field_simp [hTne]
        · have hy_le : ∀ᶠ T : ℝ in atTop, 2 * y ^ T / T ≤ 2 / T := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
            have hyt : y ^ T ≤ 1 := ĥ                hy.le hy1.le hT.le
            have h2t : 2 * y ^ T ≤ 2 := by linarith
            exact div_le_div_of_nonneg_right h2t hT.le
          have h2lim : Tendsto (fun T : ℝ => 2 / T) atTop (𝓝 0) := by
            have := tendsto_inv_atTop_zero.const_mul (2 : ℝ)
            simpa only [mul_zero, div_eq_mul_inv] using this
          refine squeeze_zero' ?_ hy_le h2lim
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
          positivity
      have h1 := hhor (-1) (by norm_num)
      have h2 := hhor 1 (by norm_num)
      have h1' : Tendsto (fun T : ℝ => ∫ x : ℝ in c..T, f (↑x + ↑(-T) * I)) atTop (𝓝 0) := by
        simpa using h1
      have h2' : Tendsto (fun T : ℝ => ∫ x : ℝ in c..T, f (↑x + ↑T * I)) atTop (𝓝 0) := by
        simpa using h2
      simpa using ((h1'.sub h2').add hright)
    have hlim_I : Tendsto (fun T : ℝ => I * ∫ τ : ℝ in (-T)..T, f ((c : ℂ) + ↑τ * I)) atTop (𝓝 0) := by
      refine hother_zero.congr' ?_
      filter_upwards [eventually_gt_atTop c] with T hT
      have hr := hrect T hT
      simp only [rectIntegral] at hr
      linear_combination hr
    have hlim_I2 : Tendsto (fun T : ℝ => I * ∫ τ : ℝ in (-T)..T, f ((c : ℂ) + ↑τ * I)) atTop
        (𝓝 (I * ∫ τ : ℝ, f ((c : ℂ) + ↑τ * I))) := hleft_lim.const_mul I
    have heq := tendsto_nhds_unique hlim_I2 hlim_I
    exact (mul_eq_zero.mp heq).resolve_left I_ne_zero
  · -- Case y = 1
    simp only [𝓼                 , 𝖑               , one_div, 𝖁           , max_self, mul_zero,
      𝓩                  ]
    exact integral_inv_sq_vertical hc
  · -- Case y > 1
    rw [max_eq_left (𝒽            hy1).le]
    let k : ℂ → ℂ := fun w =>
      if w = 0 then ((𝒜        y : ℂ) ^ 2 / 2) + (𝒜        y : ℂ) / (-(c + 1 : ℂ))
      else (y : ℂ) ^ w / w ^ 2 - 1 / w ^ 2 - (𝒜        y : ℂ) * (w⁻¹ - (w - (c + 1 : ℂ))⁻¹)
    have hk_diff : DifferentiableOn ℂ k {w : ℂ | w.re ≤ c} := by
      intro w₀ hw₀
      apply DifferentiableAt.differentiableWithinAt
      by_cases h0 : w₀ = 0
      · subst h0
        have hdiff_ne : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ k w := by
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (isOpen_ne.mem_nhds (show (0 : ℂ) ≠ ((c : ℂ) + 1) by
              intro h; have := congrArg 𝒳          h; simp at this; linarith))] with w hw0 hwc
          have hw0' : w ≠ 0 := hw0
          have heq : k =ᶠ[𝓝 w] fun u =>
              (y : ℂ) ^ u / u ^ 2 - 1 / u ^ 2 - (𝒜        y : ℂ) * (u⁻¹ - (u - ((c : ℂ) + 1))⁻¹) := by
            filter_upwards [isOpen_ne.mem_nhds hw0'] with u hu
            simp [k, hu]
          rw [heq.differentiableAt_iff]
          have h1 : DifferentiableAt ℂ (fun u => (y : ℂ) ^ u) w :=
            ((hasDerivAt_const w (y : ℂ)).cpow (hasDerivAt_id w) (Or.inl (by exact_mod_cast hy))).differentiableAt
          have h2 : DifferentiableAt ℂ (fun u => (u - ((c : ℂ) + 1))⁻¹) w :=
            (differentiableAt_id.sub (differentiableAt_const _)).inv (sub_ne_zero.mpr hwc)
          exact ((h1.div (differentiableAt_id.pow 2) (pow_ne_zero 2 hw0')).sub
            ((differentiableAt_const 1).div (differentiableAt_id.pow 2) (pow_ne_zero 2 hw0'))).sub
            ((differentiableAt_const _).mul ((differentiableAt_id.inv hw0').sub h2))
        have hcont0 : ContinuousAt k 0 := by
          rw [continuousAt_iff_punctured_nhds]
          have hexp_lim : Tendsto (fun w : ℂ => ((y : ℂ) ^ w - 1 - (𝒜        y : ℂ) * w) / w ^ 2)
              (𝓝[≠] 0) (𝓝 ((𝒜        y : ℂ) ^ 2 / 2)) := by
            set a : ℂ := (𝒜        y : ℂ)
            have hy_exp : ∀ w : ℂ, (y : ℂ) ^ w = 𝒩           (a * w) := by
              intro w
              rw [𝒴                           (by exact_mod_cast hy.ne'), ← 𝓽                  hy.le]
            have hbound : ∀ᶠ w : ℂ in 𝓝[≠] 0,
                ‖((y : ℂ) ^ w - 1 - a * w) / w ^ 2 - a ^ 2 / 2‖ ≤ ‖a‖ ^ 3 * ‖w‖ := by
              have hball : ∀ᶠ w : ℂ in 𝓝[≠] 0, ‖a * w‖ ≤ 1 := by
                have hc' : ContinuousAt (fun w : ℂ => ‖a * w‖) 0 := by fun_prop
                have hlt : ∀ᶠ w : ℂ in 𝓝 (0 : ℂ), ‖a * w‖ < 1 :=
                  hc'.eventually (Iio_mem_nhds (by simp))
                exact (hlt.filter_mono nhdsWithin_le_nhds).mono fun w hw => hw.le
              filter_upwards [self_mem_nhdsWithin, hball] with w hw hle
              have hw' : w ≠ 0 := hw
              rw [hy_exp w]
              have heb := 𝖙                 (x := a * w) hle (n := 3) (by norm_num)
              simp only [𝔣                    , Ĉ                    , zero_add, pow_zero,
                Nat.factorial_zero, 𝔤           , div_one, pow_one, Nat.factorial_one,
                Nat.factorial_two, 𝖀             ] at heb
              have hfac : ((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ)) ≤ 1 := by
                norm_num [Nat.factorial]
              have hdiff : (𝒩           (a * w) - 1 - a * w) / w ^ 2 - a ^ 2 / 2 =
                  (𝒩           (a * w) - (1 + a * w + (a * w) ^ 2 / 2)) / w ^ 2 := by
                field_simp [hw']; ring
              rw [hdiff, norm_div, norm_pow]
              have hnum : ‖𝒩           (a * w) - (1 + a * w + (a * w) ^ 2 / 2)‖ ≤ ‖a * w‖ ^ 3 :=
                heb.trans (mul_le_of_le_one_right (by positivity) hfac)
              calc ‖𝒩           (a * w) - (1 + a * w + (a * w) ^ 2 / 2)‖ / ‖w‖ ^ 2
                  ≤ ‖a * w‖ ^ 3 / ‖w‖ ^ 2 := by gcongr
                _ = ‖a‖ ^ 3 * ‖w‖ := by
                    rw [norm_mul, mul_pow]
                    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw'
                    field_simp [hw_pos.ne']
            rw [tendsto_iff_norm_sub_tendsto_zero]
            refine squeeze_zero_norm' (a := fun w : ℂ => ‖a‖ ^ 3 * ‖w‖) ?_ ?_
            · filter_upwards [hbound] with w hw
              simpa [𝒬               , abs_of_nonneg (norm_nonneg _)] using hw
            · have hc' : Tendsto (fun w : ℂ => ‖a‖ ^ 3 * ‖w‖) (𝓝[≠] 0) (𝓝 (‖a‖ ^ 3 * ‖(0 : ℂ)‖)) :=
                (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
              simpa using hc'
          have h2_lim : Tendsto (fun w : ℂ => (𝒜        y : ℂ) * (w - ((c : ℂ) + 1))⁻¹)
              (𝓝[≠] 0) (𝓝 ((𝒜        y : ℂ) / (-((c : ℂ) + 1)))) := by
            have hne : (0 : ℂ) - ((c : ℂ) + 1) ≠ 0 := by
              intro h; have := congrArg 𝒳          h; simp at this; linarith
            have hc' : ContinuousAt (fun w : ℂ => (𝒜        y : ℂ) * (w - ((c : ℂ) + 1))⁻¹) 0 :=
              continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ hne)
            simpa [div_eq_mul_inv] using hc'.tendsto.mono_left nhdsWithin_le_nhds
          have hsum := hexp_lim.add h2_lim
          have hk0 : k 0 = (𝒜        y : ℂ) ^ 2 / 2 + (𝒜        y : ℂ) / (-((c : ℂ) + 1)) := by
            simp [k]
          rw [hk0]
          refine hsum.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with w hw
          have hw' : w ≠ 0 := hw
          simp only [k, if_neg hw']
          field_simp [hw']; ring
        exact (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff_ne hcont0).differentiableAt
      · have hwc : w₀ ≠ ((c : ℂ) + 1) := by
          intro h; subst h; simp at hw₀; linarith
        have heq : k =ᶠ[𝓝 w₀] fun u =>
            (y : ℂ) ^ u / u ^ 2 - 1 / u ^ 2 - (𝒜        y : ℂ) * (u⁻¹ - (u - ((c : ℂ) + 1))⁻¹) := by
          filter_upwards [isOpen_ne.mem_nhds h0] with u hu
          simp [k, hu]
        rw [heq.differentiableAt_iff]
        have h1 : DifferentiableAt ℂ (fun u => (y : ℂ) ^ u) w₀ :=
          ((hasDerivAt_const w₀ (y : ℂ)).cpow (hasDerivAt_id w₀) (Or.inl (by exact_mod_cast hy))).differentiableAt
        have h2 : DifferentiableAt ℂ (fun u => (u - ((c : ℂ) + 1))⁻¹) w₀ :=
          (differentiableAt_id.sub (differentiableAt_const _)).inv (sub_ne_zero.mpr hwc)
        exact ((h1.div (differentiableAt_id.pow 2) (pow_ne_zero 2 h0)).sub
          ((differentiableAt_const 1).div (differentiableAt_id.pow 2) (pow_ne_zero 2 h0))).sub
          ((differentiableAt_const _).mul ((differentiableAt_id.inv h0).sub h2))
    have heq_k : (fun τ : ℝ => k ((c : ℂ) + ↑τ * I)) = fun τ : ℝ =>
        ((y : ℂ) ^ ((c : ℂ) + ↑τ * I) / ((c : ℂ) + ↑τ * I) ^ 2 - (((c : ℂ) + ↑τ * I) ^ 2)⁻¹) -
        (𝒜        y : ℂ) * (((c : ℂ) + ↑τ * I)⁻¹ - ((-1 : ℂ) + ↑τ * I)⁻¹) := by
      ext τ
      have hne : (c : ℂ) + ↑τ * I ≠ 0 := by
        intro h; have := congrArg 𝒳          h; simp at this; linarith
      simp only [k, if_neg hne, one_div]
      congr 2; congr 1; ring
    have hint_k : Integrable (fun τ : ℝ => k ((c : ℂ) + ↑τ * I)) volume := by
      rw [heq_k]
      exact (hint_main.sub (integrable_inv_sq_vertical hc)).sub
        ((integrable_inv_sub_inv_vertical hc).const_mul _)
    have hk_int : ∫ τ : ℝ, k ((c : ℂ) + ↑τ * I) = 0 := by
      have hbound_k : ∀ w : ℂ, w.re ≤ c → 2 * (c + 1) ≤ ‖w‖ →
          ‖k w‖ ≤ (y ^ c + 1 + 2 * 𝒜        y * (c + 1)) / ‖w‖ ^ 2 := by
        intro w hw_re hw_norm
        have hw0 : w ≠ 0 := by intro h; subst h; simp at hw_norm; linarith
        have hcc : ‖((c : ℂ) + 1)‖ = c + 1 := by
          rw [← 𝓼                 , ← 𝕢                 , 𝒱                ,
            𝓏                   (by linarith)]
        have hwc : ‖w‖ / 2 ≤ ‖w - ((c : ℂ) + 1)‖ := by
          have h2 : ‖w‖ - ‖((c : ℂ) + 1)‖ ≤ ‖w - ((c : ℂ) + 1)‖ := norm_sub_norm_le w _
          linarith
        have hwc_ne : w - ((c : ℂ) + 1) ≠ 0 := by
          intro h; rw [h, norm_zero] at hwc; linarith
        have hterm : w⁻¹ - (w - ((c : ℂ) + 1))⁻¹ = -(((c : ℂ) + 1) / (w * (w - ((c : ℂ) + 1)))) := by
          field_simp [hw0, hwc_ne]; ring
        simp only [k, if_neg hw0]
        rw [hterm]
        have hyw : ‖(y : ℂ) ^ w‖ ≤ y ^ c := by
          rw [𝒪                                   hy]
          exact 𝒯                                hy1.le hw_re
        have h1 : ‖(y : ℂ) ^ w / w ^ 2‖ ≤ y ^ c / ‖w‖ ^ 2 := by rw [norm_div, norm_pow]; gcongr
        have h2 : ‖(1 : ℂ) / w ^ 2‖ = 1 / ‖w‖ ^ 2 := by rw [norm_div, norm_one, norm_pow]
        have h3 : ‖(𝒜        y : ℂ) * -(((c : ℂ) + 1) / (w * (w - ((c : ℂ) + 1))))‖ ≤
            2 * 𝒜        y * (c + 1) / ‖w‖ ^ 2 := by
          rw [norm_mul, norm_neg, norm_div, norm_mul, 𝒱                ,
            𝓏                   (𝒽            hy1).le, hcc]
          have hden : ‖w‖ ^ 2 / 2 ≤ ‖w‖ * ‖w - ((c : ℂ) + 1)‖ := by
            have := mul_le_mul_of_nonneg_left hwc (norm_nonneg w)
            linarith [sq ‖w‖]
          have hpos_w : 0 < ‖w‖ ^ 2 / 2 := by positivity
          have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
          calc 𝒜        y * ((c + 1) / (‖w‖ * ‖w - ((c : ℂ) + 1)‖))
              ≤ 𝒜        y * ((c + 1) / (‖w‖ ^ 2 / 2)) := by
                gcongr
                exact (𝒽            hy1).le
            _ = 2 * 𝒜        y * (c + 1) / ‖w‖ ^ 2 := by field_simp [hw_ne]
        calc ‖(y : ℂ) ^ w / w ^ 2 - 1 / w ^ 2 - (𝒜        y : ℂ) * -(((c : ℂ) + 1) / (w * (w - ((c : ℂ) + 1))))‖
            ≤ ‖(y : ℂ) ^ w / w ^ 2 - 1 / w ^ 2‖ +
                ‖(𝒜        y : ℂ) * -(((c : ℂ) + 1) / (w * (w - ((c : ℂ) + 1))))‖ := norm_sub_le _ _
          _ ≤ (‖(y : ℂ) ^ w / w ^ 2‖ + ‖(1 : ℂ) / w ^ 2‖) +
                ‖(𝒜        y : ℂ) * -(((c : ℂ) + 1) / (w * (w - ((c : ℂ) + 1))))‖ := by
              gcongr; exact norm_sub_le _ _
          _ ≤ (y ^ c / ‖w‖ ^ 2 + 1 / ‖w‖ ^ 2) + 2 * 𝒜        y * (c + 1) / ‖w‖ ^ 2 := by
              rw [h2]; linarith
          _ = (y ^ c + 1 + 2 * 𝒜        y * (c + 1)) / ‖w‖ ^ 2 := by ring
      set Ck := y ^ c + 1 + 2 * 𝒜        y * (c + 1)
      have hCk : 0 < Ck := by have := 𝒽            hy1; positivity
      have hother : Tendsto (fun T : ℝ =>
          (∫ x : ℝ in (-T)..c, k (↑x + ↑(-T) * I)) - (∫ x : ℝ in (-T)..c, k (↑x + ↑T * I)) -
            I * (∫ τ : ℝ in (-T)..T, k (↑(-T) + ↑τ * I))) atTop (𝓝 0) := by
        have hhor : ∀ σ : ℝ, |σ| = 1 →
            Tendsto (fun T : ℝ => ∫ x : ℝ in (-T)..c, k (↑x + ↑(σ * T) * I)) atTop (𝓝 0) := by
          intro σ hσ
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          refine squeeze_zero_norm' (a := fun T : ℝ => 2 * Ck / T) ?_ ?_
          · filter_upwards [eventually_gt_atTop (max (2 * (c + 1)) c)] with T hT
            have hT1 : 2 * (c + 1) < T := lt_of_le_of_lt (le_max_left _ _) hT
            have hcT : c < T := lt_of_le_of_lt (le_max_right _ _) hT
            have hTpos : 0 < T := by linarith
            rw [𝒬               , abs_of_nonneg (norm_nonneg _)]
            have hbound : ∀ x ∈ uIoc (-T) c, ‖k (↑x + ↑(σ * T) * I)‖ ≤ Ck / T ^ 2 := by
              intro x hx
              rw [uIoc_of_le (by linarith)] at hx
              have hnorm : T ≤ ‖(↑x : ℂ) + ↑(σ * T) * I‖ := by
                have := 𝓂                      ((↑x : ℂ) + ↑(σ * T) * I)
                simpa [abs_mul, hσ, abs_of_pos hTpos] using this
              calc ‖k (↑x + ↑(σ * T) * I)‖ ≤ Ck / ‖(↑x : ℂ) + ↑(σ * T) * I‖ ^ 2 :=
                    hbound_k _ (by simp [hx.2]) (by linarith)
                _ ≤ Ck / T ^ 2 := by gcongr
            calc ‖∫ x : ℝ in (-T)..c, k (↑x + ↑(σ * T) * I)‖
                ≤ (Ck / T ^ 2) * |c - (-T)| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
              _ = (Ck / T ^ 2) * (c + T) := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]
              _ ≤ (Ck / T ^ 2) * (2 * T) := by gcongr; linarith
              _ = 2 * Ck / T := by field_simp [hTpos.ne']
          · simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (2 * Ck)
        have hleft_side : Tendsto (fun T : ℝ => I * ∫ τ : ℝ in (-T)..T, k (↑(-T) + ↑τ * I)) atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          refine squeeze_zero_norm' (a := fun T : ℝ => 2 * Ck / T) ?_ ?_
          · filter_upwards [eventually_gt_atTop (max (2 * (c + 1)) c)] with T hT
            have hT1 : 2 * (c + 1) < T := lt_of_le_of_lt (le_max_left _ _) hT
            have hTpos : 0 < T := by linarith
            rw [𝒬               , abs_of_nonneg (norm_nonneg _), norm_mul, norm_I, one_mul]
            have hbound : ∀ τ ∈ uIoc (-T) T, ‖k (↑(-T) + ↑τ * I)‖ ≤ Ck / T ^ 2 := by
              intro τ _
              have hnorm : T ≤ ‖(↑(-T) : ℂ) + ↑τ * I‖ := by
                have := 𝓁                      ((↑(-T) : ℂ) + ↑τ * I)
                simpa [abs_of_pos hTpos] using this
              calc ‖k (↑(-T) + ↑τ * I)‖ ≤ Ck / ‖(↑(-T) : ℂ) + ↑τ * I‖ ^ 2 :=
                    hbound_k _ (by simp; linarith) (by linarith)
                _ ≤ Ck / T ^ 2 := by gcongr
            calc ‖∫ τ : ℝ in (-T)..T, k (↑(-T) + ↑τ * I)‖
                ≤ (Ck / T ^ 2) * |T - (-T)| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
              _ = (Ck / T ^ 2) * (2 * T) := by
                  rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]
              _ = 2 * Ck / T := by field_simp [hTpos.ne']
          · simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (2 * Ck)
        have h1 := hhor (-1) (by norm_num)
        have h2 := hhor 1 (by norm_num)
        have h1' : Tendsto (fun T : ℝ => ∫ x : ℝ in (-T)..c, k (↑x + ↑(-T) * I)) atTop (𝓝 0) := by
          simpa using h1
        have h2' : Tendsto (fun T : ℝ => ∫ x : ℝ in (-T)..c, k (↑x + ↑T * I)) atTop (𝓝 0) := by
          simpa using h2
        simpa using ((h1'.sub h2').sub hleft_side)
      have hright_lim : Tendsto (fun T : ℝ => I * ∫ τ : ℝ in (-T)..T, k ((c : ℂ) + ↑τ * I)) atTop
          (𝓝 (I * ∫ τ : ℝ, k ((c : ℂ) + ↑τ * I))) :=
        (intervalIntegral_tendsto_integral hint_k tendsto_neg_atTop_atBot tendsto_id).const_mul I
      have hright_zero : Tendsto (fun T : ℝ => I * ∫ τ : ℝ in (-T)..T, k ((c : ℂ) + ↑τ * I)) atTop (𝓝 0) := by
        have hneg : Tendsto (fun T : ℝ => -((∫ x : ℝ in (-T)..c, k (↑x + ↑(-T) * I)) -
            (∫ x : ℝ in (-T)..c, k (↑x + ↑T * I)) -
            I * (∫ τ : ℝ in (-T)..T, k (↑(-T) + ↑τ * I)))) atTop (𝓝 0) := by
          simpa using hother.neg
        refine hneg.congr' ?_
        filter_upwards [eventually_gt_atTop c] with T hT
        have hrect : rectIntegral k (-T) c (-T) T = 0 := by
          refine rectIntegral_eq_zero_of_differentiableOn (hk_diff.mono fun w hw => ?_)
          have := hw.1; rw [uIcc_of_le (by linarith)] at this; exact this.2
        simp only [rectIntegral] at hrect
        linear_combination -hrect
      have heq := tendsto_nhds_unique hright_lim hright_zero
      exact (mul_eq_zero.mp heq).resolve_left I_ne_zero
    rw [heq_k] at hk_int
    have hsplit1 : ∫ τ : ℝ, (((y : ℂ) ^ ((c : ℂ) + ↑τ * I) / ((c : ℂ) + ↑τ * I) ^ 2 -
          (((c : ℂ) + ↑τ * I) ^ 2)⁻¹) -
          (𝒜        y : ℂ) * (((c : ℂ) + ↑τ * I)⁻¹ - ((-1 : ℂ) + ↑τ * I)⁻¹)) =
        (∫ τ : ℝ, ((y : ℂ) ^ ((c : ℂ) + ↑τ * I) / ((c : ℂ) + ↑τ * I) ^ 2 - (((c : ℂ) + ↑τ * I) ^ 2)⁻¹)) -
        ∫ τ : ℝ, (𝒜        y : ℂ) * (((c : ℂ) + ↑τ * I)⁻¹ - ((-1 : ℂ) + ↑τ * I)⁻¹) :=
      integral_sub (hint_main.sub (integrable_inv_sq_vertical hc))
        ((integrable_inv_sub_inv_vertical hc).const_mul (𝒜        y : ℂ))
    have hsplit2 : ∫ τ : ℝ, ((y : ℂ) ^ ((c : ℂ) + ↑τ * I) / ((c : ℂ) + ↑τ * I) ^ 2 - (((c : ℂ) + ↑τ * I) ^ 2)⁻¹) =
        (∫ τ : ℝ, (y : ℂ) ^ ((c : ℂ) + ↑τ * I) / ((c : ℂ) + ↑τ * I) ^ 2) -
        ∫ τ : ℝ, (((c : ℂ) + ↑τ * I) ^ 2)⁻¹ :=
      integral_sub hint_main (integrable_inv_sq_vertical hc)
    rw [hsplit1, hsplit2, integral_const_mul,
      integral_inv_sq_vertical hc, integral_inv_sub_inv_vertical hc, sub_zero] at hk_int
    have hres := sub_eq_zero.mp hk_int
    rw [hres]; push_cast; ring


end Part4

section Part5

open Complex MeasureTheory Metric Set Filter Topology
open scoped Real Topology


noncomputable def F_clean (z : ℂ) : ℂ :=
  -deriv riemannZeta₁ z / riemannZeta₁ z - riemannZeta₀ z

/-! ### 1. Identity `F_clean z = -ζ'(z)/ζ(z) - ζ(z)` and Dirichlet series for `Re z > 1` -/

lemma F_clean_eq_neg_logDeriv_sub_zeta {z : ℂ} (hz1 : z ≠ 1) (hζ : riemannZeta z ≠ 0) :
    F_clean z = -deriv riemannZeta z / riemannZeta z - riemannZeta z := by
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hinv : (z - 1)⁻¹ ≠ 0 := inv_ne_zero hsub
  have h1 : riemannZeta z = (z - 1)⁻¹ + riemannZeta₀ z := riemannZeta_eq_inv_sub_add hz1
  have h2 : riemannZeta z = (z - 1)⁻¹ * riemannZeta₁ z := riemannZeta_eq_inv_sub_mul hz1
  have hZ1 : riemannZeta₁ z ≠ 0 := by
    intro h0; apply hζ; rw [h2, h0, mul_zero]
  have hd : deriv riemannZeta z =
      -((z - 1)⁻¹) ^ 2 * riemannZeta₁ z + (z - 1)⁻¹ * deriv riemannZeta₁ z :=
    deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hz1
  have hlogd : deriv riemannZeta z / riemannZeta z =
      -(z - 1)⁻¹ + deriv riemannZeta₁ z / riemannZeta₁ z := by
    rw [hd, h2]
    field_simp [hinv, hZ1]
  unfold F_clean
  rw [neg_div, neg_div, hlogd, h1]
  ring

lemma summable_log_pow_div_rpow {σ : ℝ} (hσ : 1 < σ) (k : ℕ) :
    Summable (fun n : ℕ => (𝒜        (n : ℝ) + 1) ^ k / (n : ℝ) ^ σ) := by
  set ε : ℝ := (σ - 1) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  have hp : 1 < σ - ε := by simp only [ε]; linarith
  have hbase : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (σ - ε)) := by
    simpa using 𝕀.mpr                              hp
  -- There exists C > 0 such that for all n ≥ 1, (log n + 1)^k ≤ C * n^ε
  have hC : ∃ C > 0, ∀ n : ℕ, 1 ≤ n → (𝒜        (n : ℝ) + 1) ^ k ≤ C * (n : ℝ) ^ ε := by
    by_cases hk : k = 0
    · subst hk
      refine ⟨1, one_pos, fun n hn => ?_⟩
      simp only [pow_zero, one_mul]
      exact 𝓑                (by exact_mod_cast hn) hε.le
    · set δ : ℝ := ε / (k : ℝ)
      have hδ : 0 < δ := div_pos hε (𝖅.mpr            (𝕲                  hk))
      refine ⟨(1 / δ + 1) ^ k, by positivity, fun n hn => ?_⟩
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hlog : 𝒜        (n : ℝ) ≤ (1 / δ) * (n : ℝ) ^ δ := by
        have h1 : 𝒜        ((n : ℝ) ^ δ) ≤ (n : ℝ) ^ δ := 𝔟                (by positivity)
        rw [𝔍             hn_pos] at h1
        have h2 : 𝒜        (n : ℝ) = (1 / δ) * (δ * 𝒜        (n : ℝ)) := by
          field_simp [hδ.ne']
        rw [h2]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have h1le : (1 : ℝ) ≤ (n : ℝ) ^ δ := 𝓑                hn1 hδ.le
      have hsum_le : 𝒜        (n : ℝ) + 1 ≤ (1 / δ + 1) * (n : ℝ) ^ δ := by nlinarith
      calc (𝒜        (n : ℝ) + 1) ^ k
          ≤ ((1 / δ + 1) * (n : ℝ) ^ δ) ^ k := by gcongr
        _ = (1 / δ + 1) ^ k * ((n : ℝ) ^ δ) ^ k := mul_pow _ _ _
        _ = (1 / δ + 1) ^ k * (n : ℝ) ^ ε := by
            congr 1
            rw [← 𝓶                , ← 𝔱             hn_pos.le]
            congr 1
            simp only [δ]
            have hk_ne : (k : ℝ) ≠ 0 := 𝕽.mpr                hk
            field_simp [hk_ne]
  obtain ⟨C, hCpos, hCbound⟩ := hC
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hbase.mul_left C)
  · cases n with
    | zero => simp [𝓮              (by linarith : σ ≠ 0)]
    | succ m =>
      have : (0 : ℝ) ≤ 𝒜        ((m + 1 : ℕ) : ℝ) := 𝒲               (by norm_cast; omega)
      positivity
  · cases n with
    | zero =>
      simp [𝓮              (by linarith : σ ≠ 0)]
      positivity
    | succ m =>
      have hn : 1 ≤ m + 1 := 𝓲            m
      have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      calc (𝒜        ((m + 1 : ℕ) : ℝ) + 1) ^ k / ((m + 1 : ℕ) : ℝ) ^ σ
          ≤ (C * ((m + 1 : ℕ) : ℝ) ^ ε) / ((m + 1 : ℕ) : ℝ) ^ σ := by
            gcongr; exact hCbound (m + 1) hn
        _ = C * (((m + 1 : ℕ) : ℝ) ^ ε / ((m + 1 : ℕ) : ℝ) ^ σ) := by ring
        _ = C * (1 / ((m + 1 : ℕ) : ℝ) ^ (σ - ε)) := by
            congr 1
            rw [← 𝕐             hn_pos,
              show (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (σ - ε) = ((m + 1 : ℕ) : ℝ) ^ (-(σ - ε)) by
                rw [𝓜             hn_pos.le, one_div]]
            congr 1; ring

lemma abs_vonMangoldt_sub_one_le (n : ℕ) :
    |𝒥                              n - 1| ≤ 𝒜        (n : ℝ) + 1 := by
  have hnn : 0 ≤ 𝒥                              n := 𝔔                                    
  have hle : 𝒥                              n ≤ 𝒜        (n : ℝ) := 𝔖                                    
  rw [abs_le]
  cases n with
  | zero => simp
  | succ m =>
    have hlog_nn : 0 ≤ 𝒜        ((m + 1 : ℕ) : ℝ) := 𝒲               (by norm_cast; omega)
    constructor <;> linarith

lemma summable_dirichlet_coeff {z : ℂ} (hz : 1 < z.re) :
    Summable (fun n : ℕ =>
      if n = 0 then (0 : ℂ) else ((𝒥                              n - 1 : ℝ) : ℂ) / (n : ℂ) ^ z) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (summable_log_pow_div_rpow hz 1)
  cases n with
  | zero => simp [𝓮              (by linarith : z.re ≠ 0)]
  | succ m =>
    simp only [𝓎               , ↓reduceIte, norm_div, 𝒱                , 𝒬               ,
      𝓃                                (𝓲            m), pow_one]
    exact div_le_div_of_nonneg_right (abs_vonMangoldt_sub_one_le (m + 1)) (by positivity)

lemma F_clean_eq_tsum {z : ℂ} (hz : 1 < z.re) :
    F_clean z = ∑' n : ℕ,
      if n = 0 then (0 : ℂ) else ((𝒥                              n - 1 : ℝ) : ℂ) / (n : ℂ) ^ z := by
  have hz1 : z ≠ 1 := by intro h; subst h; simp at hz
  have hζ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re hz.le
  rw [F_clean_eq_neg_logDeriv_sub_zeta hz1 hζ]
  have h1 : -deriv riemannZeta z / riemannZeta z = LSeries (fun n => (𝒥                              n : ℂ)) z :=
    (𝕺                                                               hz).symm
  have h2 : riemannZeta z = ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ z := zeta_eq_tsum_one_div_nat_cpow hz
  have hsumm_Λ : Summable (fun n : ℕ => LSeries.term (fun k => (𝒥                              k : ℂ)) z n) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (summable_log_pow_div_rpow hz 1)
    cases n with
    | zero => simp [LSeries.term, 𝓮              (by linarith : z.re ≠ 0)]
    | succ m =>
      simp only [LSeries.term, 𝓎               , ↓reduceIte, norm_div, 𝒱                ,
        𝒬               , 𝓃                                (𝓲            m), pow_one]
      have hnn : 0 ≤ 𝒥                              (m + 1) := 𝔔                                    
      rw [abs_of_nonneg hnn]
      exact div_le_div_of_nonneg_right (by linarith [𝔖                                     (n := m + 1)])
        (by positivity)
  have hsumm_1 : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ z) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (summable_log_pow_div_rpow hz 1)
    cases n with
    | zero =>
      have hz0 : z ≠ 0 := by intro h; subst h; simp at hz; norm_num at hz
      simp [𝔀                 hz0, 𝓮              (by linarith : z.re ≠ 0)]
    | succ m =>
      simp only [norm_div, norm_one, 𝓃                                (𝓲            m), pow_one]
      have hlog : 0 ≤ 𝒜        ((m + 1 : ℕ) : ℝ) := 𝒲               (by norm_cast; omega)
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [h1, h2, LSeries, ← hsumm_Λ.tsum_sub hsumm_1]
  congr 1; ext n
  cases n with
  | zero =>
    have hz0 : z ≠ 0 := by intro h; subst h; simp at hz; norm_num at hz
    simp [LSeries.term, 𝔀                 hz0]
  | succ m =>
    simp only [LSeries.term, 𝓎               , ↓reduceIte, 𝓻                 , 𝓼                 ]
    ring

/-! ### 2. Easy Case: `1 < s.re` -/

lemma main_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    (riemannZeta s ≠ 0 →
      (fun x : ℝ => cesaroSum s x - (-deriv riemannZeta s / riemannZeta s - riemannZeta s))
        =O[atTop] (fun x : ℝ => (1 : ℝ) / 𝒜        x)) ∧
    (riemannZeta s = 0 →
      cesaroSum s =Θ[atTop] 𝒜       ) := by
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  refine ⟨fun _ => ?_, fun h0 => absurd h0 hζ_ne⟩
  have hs1 : s ≠ 1 := by intro h; subst h; simp at hs
  rw [← F_clean_eq_neg_logDeriv_sub_zeta hs1 hζ_ne]
  let a : ℕ → ℂ := fun n =>
    if n = 0 then 0 else ((𝒥                              n - 1 : ℝ) : ℂ) / (n : ℂ) ^ s
  have ha_summ : Summable a := summable_dirichlet_coeff hs
  have ha_norm : Summable (fun n : ℕ => ‖a n‖) := ha_summ.norm
  have hlog_summ : Summable (fun n : ℕ => 𝒜        (n : ℝ) * ‖a n‖) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (summable_log_pow_div_rpow hs 2)
    · cases n with
      | zero => simp [a]
      | succ m =>
        have : 0 ≤ 𝒜        ((m + 1 : ℕ) : ℝ) := 𝒲               (by norm_cast; omega)
        positivity
    · cases n with
      | zero => simp [a, 𝓮              (by linarith : s.re ≠ 0)]
      | succ m =>
        simp only [a, 𝓎               , ↓reduceIte, norm_div, 𝒱                , 𝒬               ,
          𝓃                                (𝓲            m)]
        have hlog_nn : 0 ≤ 𝒜        ((m + 1 : ℕ) : ℝ) := 𝒲               (by norm_cast; omega)
        have h1 : 𝒜        ((m + 1 : ℕ) : ℝ) * |𝒥                              (m + 1) - 1| ≤
            (𝒜        ((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          have := abs_vonMangoldt_sub_one_le (m + 1)
          nlinarith
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right h1 (by positivity)
  set C : ℝ := ∑' n : ℕ, 𝒜        (n : ℝ) * ‖a n‖
  have hC_nn : 0 ≤ C := tsum_nonneg (fun n => by
    cases n with
    | zero => simp [a]
    | succ m =>
      have : 0 ≤ 𝒜        ((m + 1 : ℕ) : ℝ) := 𝒲               (by norm_cast; omega)
      positivity)
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * C + 1, 𝓭.mpr                       ⟨2, fun x hx => ?_⟩⟩
  have hx1 : 1 < x := by linarith
  have hlogx_pos : 0 < 𝒜        x := 𝒽            hx1
  set N : ℕ := ⌊x⌋₊
  -- Express cesaroSum s x - F_clean s
  have hF_split : F_clean s = (∑ n ∈ 𝓥            (N + 1), a n) + ∑' n : ℕ, a (n + (N + 1)) := by
    rw [F_clean_eq_tsum hs]
    exact (ha_summ.sum_add_tsum_nat_add (N + 1)).symm
  have hsum_Icc : ∑ n ∈ 𝓉          1 N, a n = ∑ n ∈ 𝓥            (N + 1), a n := by
    have h0 : a 0 = 0 := by simp [a]
    have h0_not : (0 : ℕ) ∉ 𝓉          1 N := by simp
    have hEq : insert 0 (𝓉          1 N) = Ě          0 (N + 1) := by
      ext k; simp only [𝕪                , 𝔁             , ĕ             ]; omega
    rw [Đ                  , ← hEq, 𝓵                 h0_not, h0, zero_add]
  have hces_eq : cesaroSum s x =
      (∑ n ∈ 𝓉          1 N, a n) -
        ((1 / 𝒜        x : ℝ) : ℂ) * ∑ n ∈ 𝓉          1 N, ((𝒜        (n : ℝ) : ℝ) : ℂ) * a n := by
    unfold cesaroSum
    rw [𝕄             , ← ć                     ]
    refine 𝓬                rfl (fun n hn => ?_)
    have hn0 : n ≠ 0 := by have := (𝔁.mp              hn).1; omega
    simp only [a, hn0, ↓reduceIte, 𝓻                 , 𝓼                 , 𝕡                 ]
    ring
  have hdiff : cesaroSum s x - F_clean s =
      -((1 / 𝒜        x : ℝ) : ℂ) * (∑ n ∈ 𝓉          1 N, ((𝒜        (n : ℝ) : ℝ) : ℂ) * a n) -
        ∑' n : ℕ, a (n + (N + 1)) := by
    rw [hces_eq, hF_split, ← hsum_Icc]; ring
  have hterm1 : ‖((1 / 𝒜        x : ℝ) : ℂ) *
      ∑ n ∈ 𝓉          1 N, ((𝒜        (n : ℝ) : ℝ) : ℂ) * a n‖ ≤ C / 𝒜        x := by
    rw [norm_mul, 𝒱                , 𝒬               , abs_of_pos (one_div_pos.mpr hlogx_pos)]
    have hsum_le : ‖∑ n ∈ 𝓉          1 N, ((𝒜        (n : ℝ) : ℝ) : ℂ) * a n‖ ≤ C := by
      calc ‖∑ n ∈ 𝓉          1 N, ((𝒜        (n : ℝ) : ℝ) : ℂ) * a n‖
          ≤ ∑ n ∈ 𝓉          1 N, ‖((𝒜        (n : ℝ) : ℝ) : ℂ) * a n‖ := norm_sum_le _ _
        _ = ∑ n ∈ 𝓉          1 N, 𝒜        (n : ℝ) * ‖a n‖ := by
            refine 𝓬                rfl (fun n hn => ?_)
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (𝔁.mp              hn).1
            rw [norm_mul, 𝒱                , 𝒬               , abs_of_nonneg (𝒲               hn1)]
        _ ≤ ∑' n : ℕ, 𝒜        (n : ℝ) * ‖a n‖ :=
            hlog_summ.sum_le_tsum _ (fun n _ => by
              cases n with
              | zero => simp [a]
              | succ m =>
                have : 0 ≤ 𝒜        ((m + 1 : ℕ) : ℝ) := 𝒲               (by norm_cast; omega)
                positivity)
    calc (1 / 𝒜        x) * ‖∑ n ∈ 𝓉          1 N, ((𝒜        (n : ℝ) : ℝ) : ℂ) * a n‖
        ≤ (1 / 𝒜        x) * C := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = C / 𝒜        x := by ring
  have hterm2 : ‖∑' n : ℕ, a (n + (N + 1))‖ ≤ C / 𝒜        x := by
    have hsumm_shift : Summable (fun n : ℕ => ‖a (n + (N + 1))‖) :=
      ha_norm.comp_injective (add_left_injective (N + 1))
    have hlog_shift : Summable (fun n : ℕ => 𝒜        ((n + (N + 1) : ℕ) : ℝ) * ‖a (n + (N + 1))‖) :=
      hlog_summ.comp_injective (add_left_injective (N + 1))
    calc ‖∑' n : ℕ, a (n + (N + 1))‖
        ≤ ∑' n : ℕ, ‖a (n + (N + 1))‖ := norm_tsum_le_tsum_norm hsumm_shift
      _ ≤ ∑' n : ℕ, (1 / 𝒜        x) * (𝒜        ((n + (N + 1) : ℕ) : ℝ) * ‖a (n + (N + 1))‖) := by
          refine hsumm_shift.tsum_le_tsum (fun n => ?_) (hlog_shift.mul_left _)
          have hx_lt : x < ((n + (N + 1) : ℕ) : ℝ) := by
            have h1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
            have h2 : (N : ℝ) + 1 ≤ ((n + (N + 1) : ℕ) : ℝ) := by push_cast; linarith
            linarith
          have hlog_le : 𝒜        x ≤ 𝒜        ((n + (N + 1) : ℕ) : ℝ) :=
            𝓅               (by linarith) hx_lt.le
          have h1le : 1 ≤ (1 / 𝒜        x) * 𝒜        ((n + (N + 1) : ℕ) : ℝ) := by
            rw [one_div, inv_mul_eq_div, one_le_div hlogx_pos]; exact hlog_le
          calc ‖a (n + (N + 1))‖ = 1 * ‖a (n + (N + 1))‖ := (one_mul _).symm
            _ ≤ ((1 / 𝒜        x) * 𝒜        ((n + (N + 1) : ℕ) : ℝ)) * ‖a (n + (N + 1))‖ :=
                mul_le_mul_of_nonneg_right h1le (norm_nonneg _)
            _ = (1 / 𝒜        x) * (𝒜        ((n + (N + 1) : ℕ) : ℝ) * ‖a (n + (N + 1))‖) := by ring
      _ = (1 / 𝒜        x) * ∑' n : ℕ, 𝒜        ((n + (N + 1) : ℕ) : ℝ) * ‖a (n + (N + 1))‖ :=
          tsum_mul_left
      _ ≤ (1 / 𝒜        x) * C := by
          gcongr
          have hsplit_log := hlog_summ.sum_add_tsum_nat_add (N + 1)
          have hpart_nn : 0 ≤ ∑ n ∈ 𝓥            (N + 1), 𝒜        (n : ℝ) * ‖a n‖ := by
            refine ċ                 (fun n _ => ?_)
            cases n with
            | zero => simp [a]
            | succ m =>
              have : 0 ≤ 𝒜        ((m + 1 : ℕ) : ℝ) := 𝒲               (by norm_cast; omega)
              positivity
          linarith
      _ = C / 𝒜        x := by ring
  rw [hdiff]
  have hnorm_rhs : ‖(1 : ℝ) / 𝒜        x‖ = 1 / 𝒜        x := by
    rw [𝒬               , abs_of_pos (one_div_pos.mpr hlogx_pos)]
  rw [hnorm_rhs]
  calc ‖-((1 / 𝒜        x : ℝ) : ℂ) * (∑ n ∈ 𝓉          1 N, ((𝒜        (n : ℝ) : ℝ) : ℂ) * a n) -
          ∑' n : ℕ, a (n + (N + 1))‖
      ≤ ‖-((1 / 𝒜        x : ℝ) : ℂ) * (∑ n ∈ 𝓉          1 N, ((𝒜        (n : ℝ) : ℝ) : ℂ) * a n)‖ +
          ‖∑' n : ℕ, a (n + (N + 1))‖ := norm_sub_le _ _
    _ = ‖((1 / 𝒜        x : ℝ) : ℂ) * (∑ n ∈ 𝓉          1 N, ((𝒜        (n : ℝ) : ℝ) : ℂ) * a n)‖ +
          ‖∑' n : ℕ, a (n + (N + 1))‖ := by rw [neg_mul, norm_neg]
    _ ≤ C / 𝒜        x + C / 𝒜        x := add_le_add hterm1 hterm2
    _ = (2 * C) * (1 / 𝒜        x) := by ring
    _ ≤ (2 * C + 1) * (1 / 𝒜        x) := by
        have : 0 ≤ 1 / 𝒜        x := by positivity
        nlinarith

/-! ### 3. Perron-Fubini identity on the vertical line `Re w = 2` -/

lemma cpow_div_nat_eq {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    (x : ℂ) ^ w / (n : ℂ) ^ w = ((x / (n : ℝ) : ℝ) : ℂ) ^ w := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hn_ne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  have hxn_ne : ((x / (n : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos hx hn_pos).ne'
  have hnat : (n : ℂ) = ((n : ℝ) : ℂ) := by simp
  rw [hnat, 𝒴                           hx_ne, 𝒴                           hn_ne,
      𝒴                           hxn_ne, ← 𝖗              ]
  congr 1
  rw [← 𝓽                  hx.le, ← 𝓽                  hn_pos.le,
      ← 𝓽                  (div_pos hx hn_pos).le, 𝕛            hx.ne' hn_pos.ne',
      𝓻                 ]
  ring

lemma perron_fubini_cesaroSum
    (hperron : ∀ {c y : ℝ}, 0 < c → 0 < y →
      ∫ τ : ℝ, (y : ℂ) ^ ((c : ℂ) + (τ : ℂ) * I) / ((c : ℂ) + (τ : ℂ) * I) ^ 2 =
        ((2 * Real.pi * max (𝒜        y) 0 : ℝ) : ℂ))
    {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) {x : ℝ} (hx : 1 < x) :
    ∫ τ : ℝ, F_clean (s + ((2 : ℂ) + (τ : ℂ) * I)) * (x : ℂ) ^ ((2 : ℂ) + (τ : ℂ) * I) /
        ((2 : ℂ) + (τ : ℂ) * I) ^ 2 =
      ((2 * Real.pi * 𝒜        x : ℝ) : ℂ) * cesaroSum s x := by
  have hx0 : 0 < x := by linarith
  let term : ℕ → ℝ → ℂ := fun n τ =>
    if n = 0 then 0
    else (((𝒥                              n - 1 : ℝ) : ℂ) / (n : ℂ) ^ s) *
      (((x / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (τ : ℂ) * I) / ((2 : ℂ) + (τ : ℂ) * I) ^ 2)
  have hpointwise : ∀ τ : ℝ,
      F_clean (s + ((2 : ℂ) + (τ : ℂ) * I)) * (x : ℂ) ^ ((2 : ℂ) + (τ : ℂ) * I) /
          ((2 : ℂ) + (τ : ℂ) * I) ^ 2 =
        ∑' n : ℕ, term n τ := by
    intro τ
    set w : ℂ := (2 : ℂ) + (τ : ℂ) * I
    have hre : 1 < (s + w).re := by simp [w]; linarith
    rw [F_clean_eq_tsum hre, ← tsum_mul_right, ← tsum_div_const]
    congr 1; ext n
    cases n with
    | zero => simp [term]
    | succ m =>
      simp only [term, 𝓎               , ↓reduceIte]
      have hn_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := 𝕽.mpr                (𝓎                m)
      have hcpow_add : ((m + 1 : ℕ) : ℂ) ^ (s + w) = ((m + 1 : ℕ) : ℂ) ^ s * ((m + 1 : ℕ) : ℂ) ^ w :=
        𝖜                _ _ hn_ne
      rw [hcpow_add, ← cpow_div_nat_eq hx0 (𝓲            m) w]
      ring
  have hnorm_term : ∀ n : ℕ, ∀ τ : ℝ,
      ‖term n τ‖ =
        (if n = 0 then 0 else |𝒥                              n - 1| * x ^ 2 / (n : ℝ) ^ (s.re + 2)) *
          (1 / (4 + τ ^ 2)) := by
    intro n τ
    cases n with
    | zero => simp [term]
    | succ m =>
      simp only [term, 𝓎               , ↓reduceIte, norm_mul, norm_div, 𝒱                ,
        𝒬               , norm_pow]
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hxm_pos : 0 < x / ((m + 1 : ℕ) : ℝ) := div_pos hx0 hm_pos
      have h1 : ‖((m + 1 : ℕ) : ℂ) ^ s‖ = ((m + 1 : ℕ) : ℝ) ^ s.re :=
        𝓃                                (𝓲            m) s
      have h2 : ‖((x / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (τ : ℂ) * I)‖ =
          (x / ((m + 1 : ℕ) : ℝ)) ^ (2 : ℝ) := by
        rw [𝒪                                   hxm_pos]
        simp
      have h3 : ‖(2 : ℂ) + (τ : ℂ) * I‖ ^ 2 = 4 + τ ^ 2 := by
        rw [𝓣              , 𝓆                   ]; simp; ring
      rw [h1, h2, h3, 𝓾            , div_pow, 𝔉             hm_pos, 𝓾            ]
      ring
  have hint_inv : Integrable (fun τ : ℝ => (1 : ℝ) / (4 + τ ^ 2)) := by
    have h1 : Integrable (fun τ : ℝ => (1 + τ ^ 2)⁻¹) := integrable_inv_one_add_sq
    have hmeas : AEStronglyMeasurable (fun τ : ℝ => (1 : ℝ) / (4 + τ ^ 2)) volume :=
      (continuous_const.div (by fun_prop) (fun τ => by positivity)).aestronglyMeasurable
    refine h1.mono' hmeas (𝓇                           fun τ => ?_)
    rw [𝒬               , abs_of_pos (by positivity), one_div]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hF_int : ∀ n : ℕ, Integrable (term n) := by
    intro n
    have hcont : Continuous (term n) := by
      cases n with
      | zero => simp only [term, ↓reduceIte]; exact continuous_const
      | succ m =>
        simp only [term, 𝓎               , ↓reduceIte]
        have hxm_ne : ((x / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (div_pos hx0 (by positivity)).ne'
        have hcpow_cont : Continuous (fun τ : ℝ => ((x / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (τ : ℂ) * I)) := by
          have : (fun τ : ℝ => ((x / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (τ : ℂ) * I)) =
              (fun τ : ℝ => 𝒩           (𝔶           ((x / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((2 : ℂ) + (τ : ℂ) * I))) := by
            ext τ; exact 𝒴                           hxm_ne _
          rw [this]; fun_prop
        have hden_ne : ∀ τ : ℝ, ((2 : ℂ) + (τ : ℂ) * I) ^ 2 ≠ 0 := by
          intro τ h0
          have h := sq_eq_zero_iff.mp h0
          have := congr_arg 𝒳          h; simp at this
        exact continuous_const.mul (hcpow_cont.div (by fun_prop) hden_ne)
    refine (hint_inv.const_mul (if n = 0 then 0 else |𝒥                              n - 1| * x ^ 2 / (n : ℝ) ^ (s.re + 2))).mono'
      hcont.aestronglyMeasurable (𝓇                           fun τ => ?_)
    rw [hnorm_term n τ]
  have hF_sum : Summable (fun n : ℕ => ∫ τ : ℝ, ‖term n τ‖) := by
    have hrew : ∀ n : ℕ, (∫ τ : ℝ, ‖term n τ‖) =
        (if n = 0 then 0 else |𝒥                              n - 1| * x ^ 2 / (n : ℝ) ^ (s.re + 2)) *
          (∫ τ : ℝ, (1 : ℝ) / (4 + τ ^ 2)) := by
      intro n
      simp_rw [hnorm_term n]
      exact integral_const_mul _ _
    simp_rw [hrew]
    apply Summable.mul_right
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
      ((summable_log_pow_div_rpow (by linarith : 1 < s.re + 2) 1).mul_left (x ^ 2))
    cases n with
    | zero =>
      simp only [↓reduceIte]
      have : (0 : ℝ) ^ (s.re + 2) = 0 := 𝓮              (by linarith)
      simp [this]
    | succ m =>
      simp only [𝓎               , ↓reduceIte, pow_one]
      have h1 := abs_vonMangoldt_sub_one_le (m + 1)
      calc |𝒥                              (m + 1) - 1| * x ^ 2 / ((m + 1 : ℕ) : ℝ) ^ (s.re + 2)
          = x ^ 2 * (|𝒥                              (m + 1) - 1| / ((m + 1 : ℕ) : ℝ) ^ (s.re + 2)) := by ring
        _ ≤ x ^ 2 * ((𝒜        ((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) ^ (s.re + 2)) := by gcongr
  simp_rw [hpointwise]
  rw [← (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq]
  -- Evaluate each integral via perron_inv_sq
  have heval : ∀ n : ℕ, (∫ τ : ℝ, term n τ) =
      if n ∈ 𝓉          1 ⌊x⌋₊ then
        ((2 * Real.pi * 𝒜        x : ℝ) : ℂ) *
          (((1 - 𝒜        (n : ℝ) / 𝒜        x : ℝ) : ℂ) *
            (((𝒥                              n - 1 : ℝ) : ℂ) / (n : ℂ) ^ s))
      else 0 := by
    intro n
    cases n with
    | zero => simp [term]
    | succ m =>
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      simp only [term, 𝓎               , ↓reduceIte, integral_const_mul]
      have hp := hperron (c := 2) (y := x / ((m + 1 : ℕ) : ℝ)) (by norm_num) (div_pos hx0 hm_pos)
      simp only [𝕔                   ] at hp
      rw [hp]
      by_cases hmem : m + 1 ∈ 𝓉          1 ⌊x⌋₊
      · rw [if_pos hmem]
        have hle_x : ((m + 1 : ℕ) : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).mp (𝔁.mp              hmem).2
        have hlog_ge : 0 ≤ 𝒜        (x / ((m + 1 : ℕ) : ℝ)) :=
          𝒲               ((one_le_div hm_pos).mpr hle_x)
        rw [max_eq_left hlog_ge, 𝕛            hx0.ne' hm_pos.ne']
        have hlogx_ne : 𝒜        x ≠ 0 := (𝒽            hx).ne'
        have hreal : 2 * Real.pi * (𝒜        x - 𝒜        ((m + 1 : ℕ) : ℝ)) =
            (2 * Real.pi * 𝒜        x) * (1 - 𝒜        ((m + 1 : ℕ) : ℝ) / 𝒜        x) := by
          field_simp [hlogx_ne]
        rw [hreal, 𝕠                 ]
        ring
      · rw [if_neg hmem]
        have hgt_floor : ⌊x⌋₊ < m + 1 := by
          simp only [𝔁             ] at hmem
          omega
        have hgt_x : x < ((m + 1 : ℕ) : ℝ) := (Nat.floor_lt hx0.le).mp hgt_floor
        have hlog_le : 𝒜        (x / ((m + 1 : ℕ) : ℝ)) ≤ 0 :=
          𝕼               (div_pos hx0 hm_pos).le ((div_le_one hm_pos).mpr hgt_x.le)
        rw [max_eq_right hlog_le]
        simp
  simp_rw [heval]
  rw [tsum_eq_sum (s := 𝓉          1 ⌊x⌋₊) (fun n hn => by simp [hn])]
  unfold cesaroSum
  rw [𝕄             ]
  refine 𝓬                rfl (fun n hn => by simp [hn])

/-! ### 4. Residue formula for `rectIntegral` with poles of order ≤ 3 -/

lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using 𝔪                   with
  | empty => simp [intervalIntegrable_const]
  | @insert j t hj ih =>
    have hfun : (fun x => ∑ i ∈ insert j t, f i x) = fun x => f j x + ∑ i ∈ t, f i x := by
      ext x; rw [𝓵                 hj]
    rw [hfun]
    exact (hf j (𝓖                      j t)).add (ih (fun i hi => hf i (𝒷                        hi)))

lemma rectIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (a b c d : ℝ)
    (hrect_add : ∀ {f₁ f₂ : ℂ → ℂ},
      IntervalIntegrable (fun x : ℝ => f₁ (↑x + ↑c * I)) volume a b →
      IntervalIntegrable (fun x : ℝ => f₁ (↑x + ↑d * I)) volume a b →
      IntervalIntegrable (fun y : ℝ => f₁ (↑b + ↑y * I)) volume c d →
      IntervalIntegrable (fun y : ℝ => f₁ (↑a + ↑y * I)) volume c d →
      IntervalIntegrable (fun x : ℝ => f₂ (↑x + ↑c * I)) volume a b →
      IntervalIntegrable (fun x : ℝ => f₂ (↑x + ↑d * I)) volume a b →
      IntervalIntegrable (fun y : ℝ => f₂ (↑b + ↑y * I)) volume c d →
      IntervalIntegrable (fun y : ℝ => f₂ (↑a + ↑y * I)) volume c d →
      rectIntegral (fun z => f₁ z + f₂ z) a b c d =
        rectIntegral f₁ a b c d + rectIntegral f₂ a b c d)
    (hf1 : ∀ i ∈ s, IntervalIntegrable (fun x : ℝ => f i (↑x + ↑c * I)) volume a b)
    (hf2 : ∀ i ∈ s, IntervalIntegrable (fun x : ℝ => f i (↑x + ↑d * I)) volume a b)
    (hf3 : ∀ i ∈ s, IntervalIntegrable (fun y : ℝ => f i (↑b + ↑y * I)) volume c d)
    (hf4 : ∀ i ∈ s, IntervalIntegrable (fun y : ℝ => f i (↑a + ↑y * I)) volume c d) :
    rectIntegral (fun z => ∑ i ∈ s, f i z) a b c d = ∑ i ∈ s, rectIntegral (f i) a b c d := by
  classical
  induction s using 𝔪                   with
  | empty =>
    simp [rectIntegral]
  | @insert j t hj ih =>
    have hfun : (fun z => ∑ i ∈ insert j t, f i z) = fun z => f j z + ∑ i ∈ t, f i z := by
      ext z; rw [𝓵                 hj]
    rw [hfun, hrect_add
      (hf1 j (𝓖                      j t))
      (hf2 j (𝓖                      j t))
      (hf3 j (𝓖                      j t))
      (hf4 j (𝓖                      j t))
      (intervalIntegrable_finset_sum t _ a b (fun i hi => hf1 i (𝒷                        hi)))
      (intervalIntegrable_finset_sum t _ a b (fun i hi => hf2 i (𝒷                        hi)))
      (intervalIntegrable_finset_sum t _ c d (fun i hi => hf3 i (𝒷                        hi)))
      (intervalIntegrable_finset_sum t _ c d (fun i hi => hf4 i (𝒷                        hi)))]
    rw [ih
      (fun i hi => hf1 i (𝒷                        hi))
      (fun i hi => hf2 i (𝒷                        hi))
      (fun i hi => hf3 i (𝒷                        hi))
      (fun i hi => hf4 i (𝒷                        hi)), 𝓵                 hj]

lemma rectIntegral_eq_two_pi_I_mul_sum_residues
    (hrect_zero : ∀ {f : ℂ → ℂ} {a b c d : ℝ},
      DifferentiableOn ℂ f (𝓚        a b ×ℂ 𝓚        c d) → rectIntegral f a b c d = 0)
    (hrect_add : ∀ {f g : ℂ → ℂ} {a b c d : ℝ},
      IntervalIntegrable (fun x : ℝ => f (↑x + ↑c * I)) volume a b →
      IntervalIntegrable (fun x : ℝ => f (↑x + ↑d * I)) volume a b →
      IntervalIntegrable (fun y : ℝ => f (↑b + ↑y * I)) volume c d →
      IntervalIntegrable (fun y : ℝ => f (↑a + ↑y * I)) volume c d →
      IntervalIntegrable (fun x : ℝ => g (↑x + ↑c * I)) volume a b →
      IntervalIntegrable (fun x : ℝ => g (↑x + ↑d * I)) volume a b →
      IntervalIntegrable (fun y : ℝ => g (↑b + ↑y * I)) volume c d →
      IntervalIntegrable (fun y : ℝ => g (↑a + ↑y * I)) volume c d →
      rectIntegral (fun z => f z + g z) a b c d =
        rectIntegral f a b c d + rectIntegral g a b c d)
    (hrect_cmul : ∀ {f : ℂ → ℂ} {k : ℂ} {a b c d : ℝ},
      rectIntegral (fun z => k * f z) a b c d = k * rectIntegral f a b c d)
    (hrect_inv_pow : ∀ {w₀ : ℂ} {a b c d : ℝ} {k : ℕ}, 2 ≤ k →
      a < w₀.re → w₀.re < b → c < w₀.im → w₀.im < d →
      rectIntegral (fun w => (w - w₀)⁻¹ ^ k) a b c d = 0)
    (hrect_inv_sub : ∀ {w₀ : ℂ} {a b c d : ℝ},
      a < w₀.re → w₀.re < b → c < w₀.im → w₀.im < d →
      rectIntegral (fun w => (w - w₀)⁻¹) a b c d = 2 * Real.pi * I)
    {f : ℂ → ℂ} {a b c d : ℝ} (_hab : a < b) (_hcd : c < d)
    (P : Finset ℂ) (r₁ r₂ r₃ : ℂ → ℂ)
    (hP_int : ∀ p ∈ P, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d)
    (hf_diff : ∀ w ∈ (𝓚        a b ×ℂ 𝓚        c d), w ∉ P → DifferentiableAt ℂ f w)
    (hf_poles : ∀ p ∈ P, ∃ h : ℂ → ℂ, DifferentiableAt ℂ h p ∧
      (fun w => f w - (r₁ p * (w - p)⁻¹ + r₂ p * (w - p)⁻¹ ^ 2 + r₃ p * (w - p)⁻¹ ^ 3))
        =ᶠ[𝓝[≠] p] h) :
    rectIntegral f a b c d = 2 * Real.pi * I * ∑ p ∈ P, r₁ p := by
  classical
  let q : ℂ → ℂ → ℂ := fun p w =>
    r₁ p * (w - p)⁻¹ + r₂ p * (w - p)⁻¹ ^ 2 + r₃ p * (w - p)⁻¹ ^ 3
  let Q : ℂ → ℂ := fun w => ∑ p ∈ P, q p w
  have hq_diff : ∀ p w, w ≠ p → DifferentiableAt ℂ (q p) w := by
    intro p w hw
    have hsub : w - p ≠ 0 := sub_ne_zero.mpr hw
    have hinv : DifferentiableAt ℂ (fun u : ℂ => (u - p)⁻¹) w :=
      ((differentiableAt_id.sub_const p).inv hsub)
    exact ((hinv.const_mul (r₁ p)).add ((hinv.pow 2).const_mul (r₂ p))).add
      ((hinv.pow 3).const_mul (r₃ p))
  choose h_loc hh_diff hh_eq using hf_poles
  let g : ℂ → ℂ := fun w =>
    if hw : w ∈ P then h_loc w hw w - ∑ p ∈ P.erase w, q p w
    else f w - Q w
  have hg_diff : DifferentiableOn ℂ g (𝓚        a b ×ℂ 𝓚        c d) := by
    intro w hw
    by_cases hwP : w ∈ P
    · have hopen : IsOpen ((P.erase w : Set ℂ)ᶜ) := (𝔫                   _).isClosed.isOpen_compl
      have hw_not_erase : w ∈ (P.erase w : Set ℂ)ᶜ := by simp
      have hev_eq : g =ᶠ[𝓝 w] (fun u => h_loc w hwP u - ∑ p ∈ P.erase w, q p u) := by
        have h1 := hh_eq w hwP
        rw [𝓫                  , eventually_nhdsWithin_iff] at h1
        filter_upwards [h1, hopen.mem_nhds hw_not_erase] with u hu1 hu2
        by_cases huw : u = w
        · subst huw; dsimp only [g]; rw [dif_pos hwP]
        · have hu_notP : u ∉ P := by
            intro huP
            have : u ∈ P.erase w := 𝔈.mpr                ⟨huw, huP⟩
            exact hu2 this
          dsimp only [g]
          rw [dif_neg hu_notP]
          have hQ_split : Q u = q w u + ∑ p ∈ P.erase w, q p u :=
            (ę                    P (fun p => q p u) hwP).symm
          rw [hQ_split]
          have hsub := hu1 huw
          dsimp only [q] at hsub ⊢
          rw [← hsub]
          ring
      have hsum_diff : DifferentiableAt ℂ (fun u => ∑ p ∈ P.erase w, q p u) w :=
        DifferentiableAt.fun_sum (fun p hp => hq_diff p w (Ē                      hp).symm)
      exact ((hh_diff w hwP).sub hsum_diff).congr_of_eventuallyEq hev_eq |>.differentiableWithinAt
    · have hopen : IsOpen ((P : Set ℂ)ᶜ) := (𝔫                   P).isClosed.isOpen_compl
      have hev_eq : g =ᶠ[𝓝 w] (fun u => f u - Q u) := by
        filter_upwards [hopen.mem_nhds hwP] with u hu
        have hu' : u ∉ P := by simpa using hu
        dsimp only [g]; rw [dif_neg hu']
      have hQ_diff : DifferentiableAt ℂ Q w :=
        DifferentiableAt.fun_sum (fun p hp => hq_diff p w (fun heq => hwP (heq ▸ hp)))
      exact ((hf_diff w hw hwP).sub hQ_diff).congr_of_eventuallyEq hev_eq |>.differentiableWithinAt
  have hg_zero : rectIntegral g a b c d = 0 := hrect_zero hg_diff
  have hnotP_bot : ∀ x ∈ 𝓚        a b, (↑x + ↑c * I : ℂ) ∉ P := fun x _ hP => by
    have := (hP_int _ hP).2.2.1; simp at this
  have hnotP_top : ∀ x ∈ 𝓚        a b, (↑x + ↑d * I : ℂ) ∉ P := fun x _ hP => by
    have := (hP_int _ hP).2.2.2; simp at this
  have hnotP_right : ∀ y ∈ 𝓚        c d, (↑b + ↑y * I : ℂ) ∉ P := fun y _ hP => by
    have := (hP_int _ hP).2.1; simp at this
  have hnotP_left : ∀ y ∈ 𝓚        c d, (↑a + ↑y * I : ℂ) ∉ P := fun y _ hP => by
    have := (hP_int _ hP).1; simp at this
  have hrect_f_eq : rectIntegral f a b c d = rectIntegral (fun w => g w + Q w) a b c d := by
    unfold rectIntegral
    have h1 : (∫ x : ℝ in a..b, f (↑x + ↑c * I)) = ∫ x : ℝ in a..b, (g (↑x + ↑c * I) + Q (↑x + ↑c * I)) :=
      intervalIntegral.integral_congr (fun x hx => by
        dsimp only [g]; rw [dif_neg (hnotP_bot x hx)]; ring)
    have h2 : (∫ x : ℝ in a..b, f (↑x + ↑d * I)) = ∫ x : ℝ in a..b, (g (↑x + ↑d * I) + Q (↑x + ↑d * I)) :=
      intervalIntegral.integral_congr (fun x hx => by
        dsimp only [g]; rw [dif_neg (hnotP_top x hx)]; ring)
    have h3 : (∫ y : ℝ in c..d, f (↑b + ↑y * I)) = ∫ y : ℝ in c..d, (g (↑b + ↑y * I) + Q (↑b + ↑y * I)) :=
      intervalIntegral.integral_congr (fun y hy => by
        dsimp only [g]; rw [dif_neg (hnotP_right y hy)]; ring)
    have h4 : (∫ y : ℝ in c..d, f (↑a + ↑y * I)) = ∫ y : ℝ in c..d, (g (↑a + ↑y * I) + Q (↑a + ↑y * I)) :=
      intervalIntegral.integral_congr (fun y hy => by
        dsimp only [g]; rw [dif_neg (hnotP_left y hy)]; ring)
    rw [h1, h2, h3, h4]
  have hg_cont : ContinuousOn g (𝓚        a b ×ℂ 𝓚        c d) := hg_diff.continuousOn
  have hg_i1 : IntervalIntegrable (fun x : ℝ => g (↑x + ↑c * I)) volume a b :=
    (hg_cont.comp (by fun_prop) (fun x hx => ⟨by simpa using hx, by simp [𝕶                ]⟩)).intervalIntegrable
  have hg_i2 : IntervalIntegrable (fun x : ℝ => g (↑x + ↑d * I)) volume a b :=
    (hg_cont.comp (by fun_prop) (fun x hx => ⟨by simpa using hx, by simp [𝕱                 ]⟩)).intervalIntegrable
  have hg_i3 : IntervalIntegrable (fun y : ℝ => g (↑b + ↑y * I)) volume c d :=
    (hg_cont.comp (by fun_prop) (fun y hy => ⟨by simp [𝕱                 ], by simpa using hy⟩)).intervalIntegrable
  have hg_i4 : IntervalIntegrable (fun y : ℝ => g (↑a + ↑y * I)) volume c d :=
    (hg_cont.comp (by fun_prop) (fun y hy => ⟨by simp [𝕶                ], by simpa using hy⟩)).intervalIntegrable
  have hpow_int : ∀ (p : ℂ) (k : ℕ), p ∈ P →
      IntervalIntegrable (fun x : ℝ => ((↑x + ↑c * I : ℂ) - p)⁻¹ ^ k) volume a b ∧
      IntervalIntegrable (fun x : ℝ => ((↑x + ↑d * I : ℂ) - p)⁻¹ ^ k) volume a b ∧
      IntervalIntegrable (fun y : ℝ => ((↑b + ↑y * I : ℂ) - p)⁻¹ ^ k) volume c d ∧
      IntervalIntegrable (fun y : ℝ => ((↑a + ↑y * I : ℂ) - p)⁻¹ ^ k) volume c d := by
    intro p k hp
    have ⟨h1, h2, h3, h4⟩ := hP_int p hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ContinuousOn.intervalIntegrable (fun x _ => ?_)
      have hne : (↑x + ↑c * I : ℂ) - p ≠ 0 := by
        intro h; have := congr_arg 𝓺          h; simp at this; linarith
      exact (((((𝒶.add                         continuous_const).sub continuous_const).continuousAt).inv₀ hne).pow k).continuousWithinAt
    · refine ContinuousOn.intervalIntegrable (fun x _ => ?_)
      have hne : (↑x + ↑d * I : ℂ) - p ≠ 0 := by
        intro h; have := congr_arg 𝓺          h; simp at this; linarith
      exact (((((𝒶.add                         continuous_const).sub continuous_const).continuousAt).inv₀ hne).pow k).continuousWithinAt
    · refine ContinuousOn.intervalIntegrable (fun y _ => ?_)
      have hne : (↑b + ↑y * I : ℂ) - p ≠ 0 := by
        intro h; have := congr_arg 𝒳          h; simp at this; linarith
      exact (((((continuous_const.add (𝒶.mul                         continuous_const)).sub continuous_const).continuousAt).inv₀ hne).pow k).continuousWithinAt
    · refine ContinuousOn.intervalIntegrable (fun y _ => ?_)
      have hne : (↑a + ↑y * I : ℂ) - p ≠ 0 := by
        intro h; have := congr_arg 𝒳          h; simp at this; linarith
      exact (((((continuous_const.add (𝒶.mul                         continuous_const)).sub continuous_const).continuousAt).inv₀ hne).pow k).continuousWithinAt
  have hq_int : ∀ p ∈ P,
      IntervalIntegrable (fun x : ℝ => q p (↑x + ↑c * I)) volume a b ∧
      IntervalIntegrable (fun x : ℝ => q p (↑x + ↑d * I)) volume a b ∧
      IntervalIntegrable (fun y : ℝ => q p (↑b + ↑y * I)) volume c d ∧
      IntervalIntegrable (fun y : ℝ => q p (↑a + ↑y * I)) volume c d := by
    intro p hp
    have ⟨a1, a2, a3, a4⟩ := hpow_int p 1 hp
    have ⟨b1, b2, b3, b4⟩ := hpow_int p 2 hp
    have ⟨c1, c2, c3, c4⟩ := hpow_int p 3 hp
    simp only [pow_one] at a1 a2 a3 a4
    exact ⟨((a1.const_mul _).add (b1.const_mul _)).add (c1.const_mul _),
           ((a2.const_mul _).add (b2.const_mul _)).add (c2.const_mul _),
           ((a3.const_mul _).add (b3.const_mul _)).add (c3.const_mul _),
           ((a4.const_mul _).add (b4.const_mul _)).add (c4.const_mul _)⟩
  have hQ_i1 : IntervalIntegrable (fun x : ℝ => Q (↑x + ↑c * I)) volume a b :=
    intervalIntegrable_finset_sum P _ a b (fun p hp => (hq_int p hp).1)
  have hQ_i2 : IntervalIntegrable (fun x : ℝ => Q (↑x + ↑d * I)) volume a b :=
    intervalIntegrable_finset_sum P _ a b (fun p hp => (hq_int p hp).2.1)
  have hQ_i3 : IntervalIntegrable (fun y : ℝ => Q (↑b + ↑y * I)) volume c d :=
    intervalIntegrable_finset_sum P _ c d (fun p hp => (hq_int p hp).2.2.1)
  have hQ_i4 : IntervalIntegrable (fun y : ℝ => Q (↑a + ↑y * I)) volume c d :=
    intervalIntegrable_finset_sum P _ c d (fun p hp => (hq_int p hp).2.2.2)
  rw [hrect_f_eq, hrect_add hg_i1 hg_i2 hg_i3 hg_i4 hQ_i1 hQ_i2 hQ_i3 hQ_i4, hg_zero, zero_add]
  rw [rectIntegral_sum P q a b c d (fun hf1 hf2 hf3 hf4 hg1 hg2 hg3 hg4 =>
        hrect_add hf1 hf2 hf3 hf4 hg1 hg2 hg3 hg4)
      (fun p hp => (hq_int p hp).1) (fun p hp => (hq_int p hp).2.1)
      (fun p hp => (hq_int p hp).2.2.1) (fun p hp => (hq_int p hp).2.2.2)]
  rw [𝕄             ]
  refine 𝓬                rfl (fun p hp => ?_)
  have ⟨h1, h2, h3, h4⟩ := hP_int p hp
  have ⟨a1, a2, a3, a4⟩ := hpow_int p 1 hp
  have ⟨b1, b2, b3, b4⟩ := hpow_int p 2 hp
  have ⟨c1, c2, c3, c4⟩ := hpow_int p 3 hp
  simp only [pow_one] at a1 a2 a3 a4
  dsimp only [q]
  rw [hrect_add ((a1.const_mul _).add (b1.const_mul _)) ((a2.const_mul _).add (b2.const_mul _))
        ((a3.const_mul _).add (b3.const_mul _)) ((a4.const_mul _).add (b4.const_mul _))
        (c1.const_mul _) (c2.const_mul _) (c3.const_mul _) (c4.const_mul _)]
  rw [hrect_add (a1.const_mul _) (a2.const_mul _) (a3.const_mul _) (a4.const_mul _)
        (b1.const_mul _) (b2.const_mul _) (b3.const_mul _) (b4.const_mul _)]
  rw [hrect_cmul, hrect_cmul, hrect_cmul,
      hrect_inv_sub h1 h2 h3 h4,
      hrect_inv_pow (by norm_num : 2 ≤ 2) h1 h2 h3 h4,
      hrect_inv_pow (by norm_num : 2 ≤ 3) h1 h2 h3 h4]
  ring

/-! ### 5. Local principal parts using `dslope` and `AnalyticAt.analyticOrderAt_eq_natCast` -/

lemma analyticAt_dslope {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) :
    AnalyticAt ℂ (dslope f a) a := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩

lemma logDeriv_riemannZeta₁_principal_part
    (hord_ne_top : ∀ z : ℂ, analyticOrderAt riemannZeta₁ z ≠ ⊤) (z₀ : ℂ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧
      (fun z => -deriv riemannZeta₁ z / riemannZeta₁ z +
        ((analyticOrderAt riemannZeta₁ z₀).toNat : ℂ) * (z - z₀)⁻¹) =ᶠ[𝓝[≠] z₀] g := by
  set m : ℕ := (analyticOrderAt riemannZeta₁ z₀).toNat
  have hord_eq : analyticOrderAt riemannZeta₁ z₀ = (m : ℕ∞) :=
    (ENat.natCast_toNat (hord_ne_top z₀)).symm
  have han : AnalyticAt ℂ riemannZeta₁ z₀ := differentiable_riemannZeta₁.analyticAt z₀
  obtain ⟨q, hq_an, hq_ne, hq_eq⟩ := han.analyticOrderAt_eq_natCast.mp hord_eq
  refine ⟨fun z => -deriv q z / q z, (hq_an.deriv.neg).div hq_an hq_ne, ?_⟩
  have hq_ev_ne : ∀ᶠ z in 𝓝 z₀, q z ≠ 0 := hq_an.continuousAt.eventually_ne hq_ne
  have hq_ev_diff : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ q z :=
    hq_an.eventually_analyticAt.mono (fun z hz => hz.differentiableAt)
  have hq_ev_deriv : ∀ᶠ z in 𝓝 z₀,
      deriv riemannZeta₁ z = (m : ℂ) * (z - z₀) ^ (m - 1) * q z + (z - z₀) ^ m * deriv q z := by
    filter_upwards [hq_eq.eventually_nhds, hq_ev_diff] with z hz hqd
    have h1 : HasDerivAt (fun w => (w - z₀) ^ m * q w)
        ((m : ℂ) * (z - z₀) ^ (m - 1) * q z + (z - z₀) ^ m * deriv q z) z := by
      have ha : HasDerivAt (fun w : ℂ => (w - z₀) ^ m) ((m : ℂ) * (z - z₀) ^ (m - 1)) z := by
        simpa using ((hasDerivAt_id z).sub_const z₀).fun_pow m
      exact ha.mul hqd.hasDerivAt
    have hEq : riemannZeta₁ =ᶠ[𝓝 z] (fun w => (w - z₀) ^ m * q w) := by
      filter_upwards [hz] with w hw
      simpa [smul_eq_mul] using hw
    rw [hEq.deriv_eq, h1.deriv]
  rw [𝓫                  , eventually_nhdsWithin_iff]
  filter_upwards [hq_eq, hq_ev_ne, hq_ev_deriv] with z hzeq hqne hzd hzne
  have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
  have hpow_ne : (z - z₀) ^ m ≠ 0 := pow_ne_zero m hsub
  simp only [smul_eq_mul] at hzeq
  rw [hzd, hzeq]
  have hm_pow : (m : ℂ) * (z - z₀) ^ (m - 1) = (z - z₀) ^ m * ((m : ℂ) * (z - z₀)⁻¹) := by
    cases m with
    | zero => simp
    | succ k =>
      simp only [𝕳                 , pow_succ]
      field_simp [hsub]
  rw [hm_pow]
  field_simp [hpow_ne, hqne, hsub]
  ring

lemma analyticAt_div_sub_sq_principal_part {φ : ℂ → ℂ} {a : ℂ} (hφ : AnalyticAt ℂ φ a) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h a ∧
      (fun w => φ w * (w - a)⁻¹ ^ 2 - (deriv φ a * (w - a)⁻¹ + φ a * (w - a)⁻¹ ^ 2)) =ᶠ[𝓝[≠] a] h := by
  let ψ := dslope (dslope φ a) a
  have hψ : AnalyticAt ℂ ψ a := analyticAt_dslope (analyticAt_dslope hφ)
  refine ⟨ψ, hψ.differentiableAt, ?_⟩
  rw [𝓫                  , eventually_nhdsWithin_iff]
  filter_upwards with w hw
  have hsub : w - a ≠ 0 := sub_ne_zero.mpr hw
  have h1 : dslope φ a w = (φ w - φ a) / (w - a) := by
    rw [dslope_of_ne _ hw, slope_def_field]
  have h2 : dslope φ a a = deriv φ a := dslope_same φ a
  have h3 : ψ w = (dslope φ a w - dslope φ a a) / (w - a) := by
    simp only [ψ]; rw [dslope_of_ne _ hw, slope_def_field]
  rw [h3, h1, h2]
  field_simp [hsub]
  ring

lemma analyticAt_exp_div_cube_principal_part (α : ℂ) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h 0 ∧
      (fun w : ℂ => 𝒩           (α * w) * w⁻¹ ^ 3 -
        ((α ^ 2 / 2) * w⁻¹ + α * w⁻¹ ^ 2 + 1 * w⁻¹ ^ 3)) =ᶠ[𝓝[≠] (0 : ℂ)] h := by
  let ψ : ℂ → ℂ := fun w => 𝒩           (α * w) - 1 - α * w - (α ^ 2 / 2) * w ^ 2
  have hψ_an : AnalyticAt ℂ ψ 0 := by
    have : Differentiable ℂ ψ := by unfold ψ; fun_prop
    exact this.analyticAt 0
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ_d1 : ∀ w : ℂ, HasDerivAt ψ (α * 𝒩           (α * w) - α - α ^ 2 * w) w := by
    intro w
    have h1 : HasDerivAt (fun u : ℂ => 𝒩           (α * u)) (𝒩           (α * w) * α) w := by
      simpa using ((hasDerivAt_id w).const_mul α).cexp
    have h2 : HasDerivAt (fun u : ℂ => α * u) α w := by simpa using (hasDerivAt_id w).const_mul α
    have h3 : HasDerivAt (fun u : ℂ => (α ^ 2 / 2) * u ^ 2) ((α ^ 2 / 2) * (2 * w)) w := by
      have hp : HasDerivAt (fun u : ℂ => u ^ 2) (2 * w) w := by
        simpa using (hasDerivAt_id w).fun_pow 2
      exact hp.const_mul (α ^ 2 / 2)
    exact (((h1.sub_const 1).sub h2).sub h3).congr_deriv (by ring)
  have hψ'_0 : deriv ψ 0 = 0 := by rw [(hψ_d1 0).deriv]; simp
  let ψ₁ := dslope ψ 0
  have hψ₁_an : AnalyticAt ℂ ψ₁ 0 := analyticAt_dslope hψ_an
  have hψ₁_0 : ψ₁ 0 = 0 := by simp [ψ₁, dslope_same, hψ'_0]
  have hψ_eq : ∀ w : ℂ, ψ w = w * ψ₁ w := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp [hψ0]
    · simp only [ψ₁, dslope_of_ne _ hw, slope_def_field, sub_zero, hψ0]
      field_simp [hw]
  have hψ₁'_0 : deriv ψ₁ 0 = 0 := by
    -- deriv ψ w = ψ₁ w + w * deriv ψ₁ w near 0
    have hev : ∀ᶠ w in 𝓝 (0 : ℂ), deriv ψ w = ψ₁ w + w * deriv ψ₁ w := by
      filter_upwards [hψ₁_an.eventually_analyticAt] with w hw
      have hd : HasDerivAt (fun u => u * ψ₁ u) (1 * ψ₁ w + w * deriv ψ₁ w) w :=
        (hasDerivAt_id w).mul hw.differentiableAt.hasDerivAt
      have hfun : ψ = fun u => u * ψ₁ u := funext hψ_eq
      rw [hfun, hd.deriv, one_mul]
    have hLHS : HasDerivAt (deriv ψ) (α ^ 2 - α ^ 2) 0 := by
      have hfun : deriv ψ = fun w => α * 𝒩           (α * w) - α - α ^ 2 * w :=
        funext (fun w => (hψ_d1 w).deriv)
      rw [hfun]
      have h1 : HasDerivAt (fun u : ℂ => α * 𝒩           (α * u)) (α * (𝒩           (α * 0) * α)) 0 := by
        have := ((hasDerivAt_id (0 : ℂ)).const_mul α).cexp
        exact (this.const_mul α).congr_deriv (by simp only [id_eq, mul_zero]; ring)
      have h2 : HasDerivAt (fun u : ℂ => α ^ 2 * u) (α ^ 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (α ^ 2)
      exact ((h1.sub_const α).sub h2).congr_deriv (by simp; ring)
    have hRHS : HasDerivAt (fun w => ψ₁ w + w * deriv ψ₁ w) (deriv ψ₁ 0 + deriv ψ₁ 0) 0 := by
      have hd1 : HasDerivAt ψ₁ (deriv ψ₁ 0) 0 := hψ₁_an.differentiableAt.hasDerivAt
      have hd2 : HasDerivAt (fun w => w * deriv ψ₁ w) (1 * deriv ψ₁ 0 + 0 * deriv (deriv ψ₁) 0) 0 :=
        (hasDerivAt_id (0 : ℂ)).mul hψ₁_an.deriv.differentiableAt.hasDerivAt
      exact (hd1.add hd2).congr_deriv (by ring)
    have hEq := (hRHS.congr_of_eventuallyEq hev).unique hLHS
    have h2 : (2 : ℂ) * deriv ψ₁ 0 = 0 := by linear_combination hEq
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  let ψ₂ := dslope ψ₁ 0
  have hψ₂_an : AnalyticAt ℂ ψ₂ 0 := analyticAt_dslope hψ₁_an
  have hψ₂_0 : ψ₂ 0 = 0 := by simp [ψ₂, dslope_same, hψ₁'_0]
  let ψ₃ := dslope ψ₂ 0
  have hψ₃_an : AnalyticAt ℂ ψ₃ 0 := analyticAt_dslope hψ₂_an
  refine ⟨ψ₃, hψ₃_an.differentiableAt, ?_⟩
  rw [𝓫                  , eventually_nhdsWithin_iff]
  filter_upwards with w hw
  have h1 : ψ₁ w = ψ w / w := by
    simp only [ψ₁, dslope_of_ne _ hw, slope_def_field, sub_zero, hψ0]
  have h2 : ψ₂ w = ψ₁ w / w := by
    simp only [ψ₂, dslope_of_ne _ hw, slope_def_field, sub_zero, hψ₁_0]
  have h3 : ψ₃ w = ψ₂ w / w := by
    simp only [ψ₃, dslope_of_ne _ hw, slope_def_field, sub_zero, hψ₂_0]
  rw [h3, h2, h1]
  dsimp only [ψ]
  field_simp [hw]
  ring

/-! ### 6. Contour shift bound for `1/2 ≤ s.re ≤ 1` -/

lemma dom_left_integrable (C_L C₀ : ℝ) (hC_L : 0 < C_L) (hC₀ : 0 < C₀) (y₀ : ℝ) :
    Integrable (fun τ : ℝ =>
      (C_L * 𝒜        (2 + |y₀ + τ|) + C₀ * (1 + |y₀ + τ|) ^ (3 / 4 : ℝ)) /
        ((3 / 4 : ℝ) ^ 2 + τ ^ 2)) := by
  have hbase : Integrable (fun τ : ℝ => (1 + |τ|) ^ (-(5 / 4 : ℝ))) := by
    have h1 : IntegrableOn (fun τ : ℝ => (1 + τ) ^ (-(5 / 4 : ℝ))) (Ioi 0) := by
      have hIoi1 : IntegrableOn (fun t : ℝ => t ^ (-(5 / 4 : ℝ))) (Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (a := -(5 / 4 : ℝ)) (c := 1) (by norm_num) (by norm_num)
      rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioi] at hIoi1 ⊢
      have hshift := hIoi1.comp_add_right 1
      refine hshift.congr (𝓇                           fun τ => ?_)
      by_cases hτ : 0 < τ
      · have hτ1 : τ + 1 ∈ Ioi (1 : ℝ) := by simp [hτ]
        have hτ0 : τ ∈ Ioi (0 : ℝ) := hτ
        dsimp only
        rw [𝕨                    hτ1, 𝕨                    hτ0, add_comm]
      · have hτ1 : τ + 1 ∉ Ioi (1 : ℝ) := by simp [hτ]
        have hτ0 : τ ∉ Ioi (0 : ℝ) := hτ
        dsimp only
        rw [𝕝                       hτ1, 𝕝                       hτ0]
    have h2 : IntegrableOn (fun τ : ℝ => (1 + |τ|) ^ (-(5 / 4 : ℝ))) (Ioi 0) :=
      h1.congr_fun (fun τ hτ => by rw [abs_of_pos (mem_Ioi.mp hτ)]) measurableSet_Ioi
    have h3 : IntegrableOn (fun τ : ℝ => (1 + |τ|) ^ (-(5 / 4 : ℝ))) (Iic 0) := by
      have h := h2.comp_neg
      have hpre : -(Ioi (0 : ℝ)) = Iio 0 := by ext τ; simp
      rw [hpre] at h
      have h4 : IntegrableOn (fun τ : ℝ => (1 + |τ|) ^ (-(5 / 4 : ℝ))) (Iio 0) :=
        h.congr_fun (fun τ _ => by simp) measurableSet_Iio
      have hU : Iio (0 : ℝ) ∪ {0} = Iic 0 := by ext τ; simp [le_iff_lt_or_eq]
      rw [← hU]
      exact h4.union (integrableOn_singleton (hx := by simp))
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact h3.union h2
  set K_dom : ℝ := 4 * (C_L * (4 + |y₀|) + C₀ * (1 + |y₀|) ^ (3 / 4 : ℝ) + 1)
  have hK_pos : 0 < K_dom := by positivity
  have hdom_meas : AEStronglyMeasurable (fun τ : ℝ =>
      (C_L * 𝒜        (2 + |y₀ + τ|) + C₀ * (1 + |y₀ + τ|) ^ (3 / 4 : ℝ)) /
        ((3 / 4 : ℝ) ^ 2 + τ ^ 2)) volume := by
    have hnum_cont : Continuous (fun τ : ℝ =>
        C_L * 𝒜        (2 + |y₀ + τ|) + C₀ * (1 + |y₀ + τ|) ^ (3 / 4 : ℝ)) := by
      have hlog : Continuous (fun τ : ℝ => 𝒜        (2 + |y₀ + τ|)) :=
        Continuous.log (by fun_prop) (fun τ => by linarith [abs_nonneg (y₀ + τ)])
      have hrp : Continuous (fun τ : ℝ => (1 + |y₀ + τ|) ^ (3 / 4 : ℝ)) :=
        Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by norm_num))
      exact (continuous_const.mul hlog).add (continuous_const.mul hrp)
    exact (hnum_cont.div (by fun_prop) (fun τ => by positivity)).aestronglyMeasurable
  refine (hbase.const_mul K_dom).mono' hdom_meas (𝓇                           fun τ => ?_)
  have hdom_nn : 0 ≤ (C_L * 𝒜        (2 + |y₀ + τ|) + C₀ * (1 + |y₀ + τ|) ^ (3 / 4 : ℝ)) /
      ((3 / 4 : ℝ) ^ 2 + τ ^ 2) := by
    have hlog : 0 ≤ 𝒜        (2 + |y₀ + τ|) := 𝒲               (by linarith [abs_nonneg (y₀ + τ)])
    positivity
  rw [𝒬               , abs_of_nonneg hdom_nn]
  have hden_ge : (1 / 4 : ℝ) * (1 + |τ|) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 + τ ^ 2 := by
    have hsq : τ ^ 2 = |τ| ^ 2 := (sq_abs τ).symm
    rw [hsq]
    nlinarith [sq_nonneg (|τ| - 1)]
  have hnum_le : C_L * 𝒜        (2 + |y₀ + τ|) + C₀ * (1 + |y₀ + τ|) ^ (3 / 4 : ℝ) ≤
      (K_dom / 4) * (1 + |τ|) ^ (3 / 4 : ℝ) := by
    have htri : |y₀ + τ| ≤ |y₀| + |τ| := abs_add_le _ _
    have h1 : 1 + |y₀ + τ| ≤ (1 + |y₀|) * (1 + |τ|) := by
      have := abs_nonneg y₀; have := abs_nonneg τ; nlinarith
    have h2 : (1 + |y₀ + τ|) ^ (3 / 4 : ℝ) ≤ (1 + |y₀|) ^ (3 / 4 : ℝ) * (1 + |τ|) ^ (3 / 4 : ℝ) := by
      rw [← 𝔊             (by positivity) (by positivity)]
      exact 𝔛                 (by positivity) h1 (by norm_num)
    have hlog_le : 𝒜        (2 + |y₀ + τ|) ≤ (4 + |y₀|) * (1 + |τ|) ^ (3 / 4 : ℝ) := by
      have ha1 : 2 + |y₀ + τ| ≤ (2 + |y₀|) * (1 + |τ|) := by
        have := abs_nonneg y₀; have := abs_nonneg τ; nlinarith
      have hb1 : 𝒜        (2 + |y₀ + τ|) ≤ 𝒜        (2 + |y₀|) + 𝒜        (1 + |τ|) := by
        calc 𝒜        (2 + |y₀ + τ|)
            ≤ 𝒜        ((2 + |y₀|) * (1 + |τ|)) := 𝓅               (by positivity) ha1
          _ = 𝒜        (2 + |y₀|) + 𝒜        (1 + |τ|) :=
              𝕚            (by positivity) (by positivity)
      have hc1 : 𝒜        (2 + |y₀|) ≤ 2 + |y₀| := 𝔟                (by positivity)
      have hd1 : 𝒜        (1 + |τ|) ≤ 2 * (1 + |τ|) ^ (3 / 4 : ℝ) := by
        have h1' : 𝒜        (1 + |τ|) = (4 / 3) * 𝒜        ((1 + |τ|) ^ (3 / 4 : ℝ)) := by
          rw [𝔍             (by positivity)]; ring
        have h2' : 𝒜        ((1 + |τ|) ^ (3 / 4 : ℝ)) ≤ (1 + |τ|) ^ (3 / 4 : ℝ) :=
          𝔟                (by positivity)
        have hnn : 0 ≤ (1 + |τ|) ^ (3 / 4 : ℝ) := by positivity
        linarith
      have hge1 : (1 : ℝ) ≤ (1 + |τ|) ^ (3 / 4 : ℝ) :=
        𝓑                (by linarith [abs_nonneg τ]) (by norm_num)
      nlinarith [abs_nonneg y₀]
    have : C_L * (4 + |y₀|) * (1 + |τ|) ^ (3 / 4 : ℝ) + C₀ * (1 + |y₀|) ^ (3 / 4 : ℝ) * (1 + |τ|) ^ (3 / 4 : ℝ) ≤
        (K_dom / 4) * (1 + |τ|) ^ (3 / 4 : ℝ) := by
      have hnn : 0 ≤ (1 + |τ|) ^ (3 / 4 : ℝ) := by positivity
      have hcoef : C_L * (4 + |y₀|) + C₀ * (1 + |y₀|) ^ (3 / 4 : ℝ) ≤ K_dom / 4 := by
        simp only [K_dom]; linarith
      nlinarith
    nlinarith
  calc (C_L * 𝒜        (2 + |y₀ + τ|) + C₀ * (1 + |y₀ + τ|) ^ (3 / 4 : ℝ)) / ((3 / 4 : ℝ) ^ 2 + τ ^ 2)
      ≤ ((K_dom / 4) * (1 + |τ|) ^ (3 / 4 : ℝ)) / ((1 / 4 : ℝ) * (1 + |τ|) ^ 2) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = K_dom * ((1 + |τ|) ^ (3 / 4 : ℝ) / (1 + |τ|) ^ (2 : ℝ)) := by
        rw [𝓾            ]
        have hne : (1 + |τ|) ^ 2 ≠ 0 := by positivity
        field_simp [hne]
    _ = K_dom * (1 + |τ|) ^ (-(5 / 4 : ℝ)) := by
        congr 1
        rw [← 𝕐             (by positivity)]
        congr 1; norm_num

lemma right_vertical_integrable
    (hZ1_ne_ge1 : ∀ {z : ℂ}, 1 ≤ z.re → riemannZeta₁ z ≠ 0)
    {s : ℂ} (hs_lo : (1 / 2 : ℝ) ≤ s.re) {x : ℝ} (hx0 : 0 < x) :
    Integrable (fun τ : ℝ =>
      F_clean (s + ((2 : ℂ) + (τ : ℂ) * I)) * (x : ℂ) ^ ((2 : ℂ) + (τ : ℂ) * I) /
        ((2 : ℂ) + (τ : ℂ) * I) ^ 2) := by
  have hbound_F : ∃ M > 0, ∀ τ : ℝ, ‖F_clean (s + ((2 : ℂ) + (τ : ℂ) * I))‖ ≤ M := by
    have htsum_nn : 0 ≤ ∑' n : ℕ, ‖if n = 0 then (0 : ℂ) else
        ((𝒥                              n - 1 : ℝ) : ℂ) / (n : ℂ) ^ ((s.re + 2 : ℝ) : ℂ)‖ :=
      tsum_nonneg (fun _ => norm_nonneg _)
    refine ⟨(∑' n : ℕ, ‖if n = 0 then (0 : ℂ) else
        ((𝒥                              n - 1 : ℝ) : ℂ) / (n : ℂ) ^ ((s.re + 2 : ℝ) : ℂ)‖) + 1,
      by linarith, fun τ => ?_⟩
    have hre : 1 < (s + ((2 : ℂ) + (τ : ℂ) * I)).re := by simp; linarith
    rw [F_clean_eq_tsum hre]
    have hsumm_τ := (summable_dirichlet_coeff hre).norm
    calc ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else
            ((𝒥                              n - 1 : ℝ) : ℂ) / (n : ℂ) ^ (s + ((2 : ℂ) + (τ : ℂ) * I))‖
        ≤ ∑' n : ℕ, ‖if n = 0 then (0 : ℂ) else
            ((𝒥                              n - 1 : ℝ) : ℂ) / (n : ℂ) ^ (s + ((2 : ℂ) + (τ : ℂ) * I))‖ :=
          norm_tsum_le_tsum_norm hsumm_τ
      _ = ∑' n : ℕ, ‖if n = 0 then (0 : ℂ) else
            ((𝒥                              n - 1 : ℝ) : ℂ) / (n : ℂ) ^ ((s.re + 2 : ℝ) : ℂ)‖ := by
          congr 1; ext n
          cases n with
          | zero => simp
          | succ m =>
            simp only [𝓎               , ↓reduceIte, norm_div,
              𝓃                                (𝓲            m)]
            simp
      _ ≤ _ := by linarith
  obtain ⟨M, hMpos, hM⟩ := hbound_F
  have hcont : Continuous (fun τ : ℝ =>
      F_clean (s + ((2 : ℂ) + (τ : ℂ) * I)) * (x : ℂ) ^ ((2 : ℂ) + (τ : ℂ) * I) /
        ((2 : ℂ) + (τ : ℂ) * I) ^ 2) := by
    have hF_cont : Continuous (fun τ : ℝ => F_clean (s + ((2 : ℂ) + (τ : ℂ) * I))) := by
      unfold F_clean
      have hne : ∀ τ : ℝ, riemannZeta₁ (s + ((2 : ℂ) + (τ : ℂ) * I)) ≠ 0 := fun τ =>
        hZ1_ne_ge1 (by simp; linarith)
      have h1 : Continuous (fun τ : ℝ => deriv riemannZeta₁ (s + ((2 : ℂ) + (τ : ℂ) * I))) :=
        (differentiable_riemannZeta₁.contDiff.continuous_deriv le_rfl).comp (by fun_prop)
      have h2 : Continuous (fun τ : ℝ => riemannZeta₁ (s + ((2 : ℂ) + (τ : ℂ) * I))) :=
        differentiable_riemannZeta₁.continuous.comp (by fun_prop)
      have h3 : Continuous (fun τ : ℝ => riemannZeta₀ (s + ((2 : ℂ) + (τ : ℂ) * I))) :=
        differentiable_riemannZeta₀.continuous.comp (by fun_prop)
      exact (h1.neg.div h2 hne).sub h3
    have hcpow_cont : Continuous (fun τ : ℝ => (x : ℂ) ^ ((2 : ℂ) + (τ : ℂ) * I)) := by
      have : (fun τ : ℝ => (x : ℂ) ^ ((2 : ℂ) + (τ : ℂ) * I)) =
          (fun τ : ℝ => 𝒩           (𝔶           (x : ℂ) * ((2 : ℂ) + (τ : ℂ) * I))) := by
        ext τ; exact 𝒴                           (Complex.ofReal_ne_zero.mpr hx0.ne') _
      rw [this]; fun_prop
    have hden_ne : ∀ τ : ℝ, ((2 : ℂ) + (τ : ℂ) * I) ^ 2 ≠ 0 := fun τ h0 => by
      have := congr_arg 𝒳          (sq_eq_zero_iff.mp h0); simp at this
    exact (hF_cont.mul hcpow_cont).div (by fun_prop) hden_ne
  have hint_inv : Integrable (fun τ : ℝ => (M * x ^ 2) * (1 + τ ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  refine hint_inv.mono' hcont.aestronglyMeasurable (𝓇                           fun τ => ?_)
  simp only [norm_div, norm_mul, norm_pow]
  have hxw : ‖(x : ℂ) ^ ((2 : ℂ) + (τ : ℂ) * I)‖ = x ^ 2 := by
    rw [𝒪                                   hx0]; simp
  have hden : ‖(2 : ℂ) + (τ : ℂ) * I‖ ^ 2 = 4 + τ ^ 2 := by
    rw [𝓣              , 𝓆                   ]; simp; ring
  rw [hxw, hden]
  calc ‖F_clean (s + ((2 : ℂ) + (τ : ℂ) * I))‖ * x ^ 2 / (4 + τ ^ 2)
      ≤ M * x ^ 2 / (1 + τ ^ 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hM τ) (by positivity))
          (by positivity) (by linarith)
    _ = (M * x ^ 2) * (1 + τ ^ 2)⁻¹ := by rw [div_eq_mul_inv]

lemma horiz_integral_tendsto_zero
    {C₀ C_H : ℝ} (hC₀ : 0 < C₀) (hC_H : 0 < C_H)
    (hZ0 : ∀ z : ℂ, -1 / 4 ≤ z.re → z.re ≤ 3 → ‖riemannZeta₀ z‖ ≤ C₀ * (1 + |z.im|) ^ (3 / 4 : ℝ))
    {s : ℂ} (hs_lo : (1 / 2 : ℝ) ≤ s.re) (hs_hi : s.re ≤ 1)
    {x : ℝ} (hx : 2 ≤ x)
    (T_seq : ℕ → ℝ) (K₀ : ℕ) (hK₀_2 : 2 ≤ K₀) (hK₀_im : 2 * (⌈|s.im|⌉₊ + 2) ≤ K₀)
    (hT_seq : ∀ k : ℕ, K₀ ≤ k → T_seq k ∈ Icc (k : ℝ) (k + 1) ∧
      ∀ σ ∈ Icc (-1 / 4 : ℝ) 3,
        riemannZeta₁ (↑σ + ↑(T_seq k) * I) ≠ 0 ∧
        riemannZeta₁ (↑σ - ↑(T_seq k) * I) ≠ 0 ∧
        ‖deriv riemannZeta₁ (↑σ + ↑(T_seq k) * I) / riemannZeta₁ (↑σ + ↑(T_seq k) * I)‖ ≤
          C_H * (𝒜        (2 + k)) ^ 2 ∧
        ‖deriv riemannZeta₁ (↑σ - ↑(T_seq k) * I) / riemannZeta₁ (↑σ - ↑(T_seq k) * I)‖ ≤
          C_H * (𝒜        (2 + k)) ^ 2)
    (sign : ℝ) (hsign : sign = 1 ∨ sign = -1) :
    Tendsto (fun k : ℕ =>
        ‖∫ u : ℝ in (-1 / 4 - s.re)..2,
          F_clean (s + (↑u + ↑(sign * T_seq k - s.im) * I)) *
            (x : ℂ) ^ (↑u + ↑(sign * T_seq k - s.im) * I) /
            (↑u + ↑(sign * T_seq k - s.im) * I) ^ 2‖)
      atTop (𝓝 0) := by
  have hx0 : 0 < x := by linarith
  set a : ℝ := -1 / 4 - s.re
  have hab : a ≤ 2 := by simp only [a]; linarith
  have hbound : ∀ᶠ k : ℕ in atTop,
      ‖∫ u : ℝ in a..2,
        F_clean (s + (↑u + ↑(sign * T_seq k - s.im) * I)) *
          (x : ℂ) ^ (↑u + ↑(sign * T_seq k - s.im) * I) /
          (↑u + ↑(sign * T_seq k - s.im) * I) ^ 2‖ ≤
        (16 * x ^ 2 * (C_H * 4 + C₀ * 4)) / (k : ℝ) := by
    filter_upwards [ě                          K₀] with k hk
    have ⟨hTk_mem, hTk_prop⟩ := hT_seq k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans hK₀_2 hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    set y_k : ℝ := sign * T_seq k - s.im
    have hyk_ge : (k : ℝ) / 2 ≤ |y_k| := by
      have h1 : (2 * (⌈|s.im|⌉₊ + 2) : ℕ) ≤ k := le_trans hK₀_im hk
      have h2 : (2 * (⌈|s.im|⌉₊ + 2) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
      have h3 : |s.im| ≤ (⌈|s.im|⌉₊ : ℝ) := 𝔬           |s.im|
      have h4 : |sign * T_seq k| = T_seq k := by
        rw [abs_mul]
        rcases hsign with rfl | rfl <;> simp [abs_of_pos (by linarith [hTk_mem.1] : 0 < T_seq k)]
      have h5 : |sign * T_seq k| - |s.im| ≤ |sign * T_seq k - s.im| := abs_sub_abs_le_abs_sub _ _
      linarith [hTk_mem.1]
    have hpt : ∀ u ∈ uIoc a 2,
        ‖F_clean (s + (↑u + ↑y_k * I)) * (x : ℂ) ^ (↑u + ↑y_k * I) / (↑u + ↑y_k * I) ^ 2‖ ≤
          (4 * x ^ 2 * (C_H * 4 + C₀ * 4)) / (k : ℝ) := by
      intro u hu
      rw [uIoc_of_le hab] at hu
      have hσ_mem : s.re + u ∈ Icc (-1 / 4 : ℝ) 3 := by
        constructor <;> linarith [hu.1, hu.2, show a = -1 / 4 - s.re from rfl]
      have hsw_eq : s + (↑u + ↑y_k * I) =
          ((s.re + u : ℝ) : ℂ) + ((sign * T_seq k : ℝ) : ℂ) * I := by
        apply 𝒿           <;> simp [y_k]
      have hlogD_le : ‖deriv riemannZeta₁ (s + (↑u + ↑y_k * I)) /
          riemannZeta₁ (s + (↑u + ↑y_k * I))‖ ≤ C_H * (𝒜        (2 + (k : ℝ))) ^ 2 := by
        rw [hsw_eq]
        rcases hsign with rfl | rfl
        · simpa using (hTk_prop (s.re + u) hσ_mem).2.2.1
        · have : ((s.re + u : ℝ) : ℂ) + ((-1 * T_seq k : ℝ) : ℂ) * I =
              ((s.re + u : ℝ) : ℂ) - (T_seq k : ℂ) * I := by push_cast; ring
          rw [this]
          exact (hTk_prop (s.re + u) hσ_mem).2.2.2
      have hZ0_le : ‖riemannZeta₀ (s + (↑u + ↑y_k * I))‖ ≤
          C₀ * (1 + T_seq k) ^ (3 / 4 : ℝ) := by
        rw [hsw_eq]
        have h1 := hZ0 (((s.re + u : ℝ) : ℂ) + ((sign * T_seq k : ℝ) : ℂ) * I)
          (by simpa using hσ_mem.1) (by simpa using hσ_mem.2)
        have him : |(((s.re + u : ℝ) : ℂ) + ((sign * T_seq k : ℝ) : ℂ) * I).im| = T_seq k := by
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add]
          rcases hsign with rfl | rfl <;> simp [abs_of_pos (by linarith [hTk_mem.1] : 0 < T_seq k)]
        rwa [him] at h1
      have hF_le : ‖F_clean (s + (↑u + ↑y_k * I))‖ ≤ (C_H * 4 + C₀ * 4) * (k : ℝ) := by
        unfold F_clean
        have hlog_sq : (𝒜        (2 + (k : ℝ))) ^ 2 ≤ 4 * (k : ℝ) := by
          have h1 : 𝒜        (2 + (k : ℝ)) = 2 * 𝒜        ((2 + (k : ℝ)) ^ (1 / 2 : ℝ)) := by
            rw [𝔍             (by positivity)]; ring
          have h2' : 𝒜        ((2 + (k : ℝ)) ^ (1 / 2 : ℝ)) ≤ (2 + (k : ℝ)) ^ (1 / 2 : ℝ) - 1 :=
            𝕊                          (by positivity)
          have hrt_ge2 : (2 : ℝ) ≤ (2 + (k : ℝ)) ^ (1 / 2 : ℝ) := by
            have h4 : (4 : ℝ) ≤ 2 + (k : ℝ) := by linarith
            calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
                  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← 𝔱             (by norm_num)]
                  norm_num
              _ ≤ (2 + (k : ℝ)) ^ (1 / 2 : ℝ) := 𝔛                 (by norm_num) h4 (by norm_num)
          have hnn : 0 ≤ 𝒜        (2 + (k : ℝ)) := 𝒲               (by linarith)
          have hsq : (𝒜        (2 + (k : ℝ))) ^ 2 ≤ (2 * ((2 + (k : ℝ)) ^ (1 / 2 : ℝ) - 1)) ^ 2 := by
            gcongr; linarith
          have hrt_sq : ((2 + (k : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 = 2 + (k : ℝ) := by
            rw [← 𝓾            , ← 𝔱             (by positivity)]; norm_num
          nlinarith
        have hrpow_le : (1 + T_seq k) ^ (3 / 4 : ℝ) ≤ 4 * (k : ℝ) := by
          have hle1 : (1 + T_seq k) ^ (3 / 4 : ℝ) ≤ (1 + T_seq k) ^ (1 : ℝ) :=
            𝒯                                (by linarith [hTk_mem.1]) (by norm_num)
          rw [𝕒            ] at hle1
          linarith [hTk_mem.2]
        calc ‖-deriv riemannZeta₁ (s + (↑u + ↑y_k * I)) / riemannZeta₁ (s + (↑u + ↑y_k * I)) -
                riemannZeta₀ (s + (↑u + ↑y_k * I))‖
            ≤ ‖deriv riemannZeta₁ (s + (↑u + ↑y_k * I)) / riemannZeta₁ (s + (↑u + ↑y_k * I))‖ +
                ‖riemannZeta₀ (s + (↑u + ↑y_k * I))‖ := by
              rw [neg_div]
              exact (norm_sub_le _ _).trans (by rw [norm_neg])
          _ ≤ C_H * (4 * (k : ℝ)) + C₀ * (4 * (k : ℝ)) :=
              add_le_add (hlogD_le.trans (mul_le_mul_of_nonneg_left hlog_sq hC_H.le))
                (hZ0_le.trans (mul_le_mul_of_nonneg_left hrpow_le hC₀.le))
          _ = (C_H * 4 + C₀ * 4) * (k : ℝ) := by ring
      have hxw_le : ‖(x : ℂ) ^ (↑u + ↑y_k * I)‖ ≤ x ^ 2 := by
        rw [𝒪                                   hx0]
        have hre : (↑u + ↑y_k * I : ℂ).re = u := by simp
        rw [hre, ← 𝓾            ]
        exact 𝒯                                (by linarith) hu.2
      have hden_ge : (k : ℝ) ^ 2 / 4 ≤ ‖(↑u + ↑y_k * I : ℂ)‖ ^ 2 := by
        rw [𝓣              , 𝓆                   ]; simp
        have hsq : ((k : ℝ) / 2) ^ 2 ≤ |y_k| ^ 2 := by gcongr
        rw [sq_abs] at hsq
        nlinarith [sq_nonneg u]
      simp only [norm_div, norm_mul, norm_pow]
      calc ‖F_clean (s + (↑u + ↑y_k * I))‖ * ‖(x : ℂ) ^ (↑u + ↑y_k * I)‖ / ‖(↑u + ↑y_k * I : ℂ)‖ ^ 2
          ≤ ((C_H * 4 + C₀ * 4) * (k : ℝ) * x ^ 2) / ((k : ℝ) ^ 2 / 4) :=
            div_le_div₀ (by positivity) (mul_le_mul hF_le hxw_le (norm_nonneg _) (by positivity))
              (by positivity) hden_ge
        _ = (4 * x ^ 2 * (C_H * 4 + C₀ * 4)) / (k : ℝ) := by
            field_simp [hk_pos.ne']
    calc ‖∫ u : ℝ in a..2,
            F_clean (s + (↑u + ↑y_k * I)) * (x : ℂ) ^ (↑u + ↑y_k * I) / (↑u + ↑y_k * I) ^ 2‖
        ≤ ((4 * x ^ 2 * (C_H * 4 + C₀ * 4)) / (k : ℝ)) * |2 - a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ ≤ ((4 * x ^ 2 * (C_H * 4 + C₀ * 4)) / (k : ℝ)) * 4 := by
          have h2a : |2 - a| ≤ 4 := by
            rw [abs_of_nonneg (by linarith)]; simp only [a]; linarith
          gcongr
      _ = (16 * x ^ 2 * (C_H * 4 + C₀ * 4)) / (k : ℝ) := by ring
  have hzero_lim : Tendsto (fun k : ℕ => (16 * x ^ 2 * (C_H * 4 + C₀ * 4)) / (k : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact squeeze_zero' (𝓇                           fun _ => norm_nonneg _) hbound hzero_lim

lemma contour_shift_bound
    (hZ0_strip : ∃ C > 0, ∀ z : ℂ, -1 / 4 ≤ z.re → z.re ≤ 3 →
      ‖riemannZeta₀ z‖ ≤ C * (1 + |z.im|) ^ (3 / 4 : ℝ))
    (hZ1_ne_neg1 : ∀ {z : ℂ}, -1 < z.re → z.re ≤ 0 → riemannZeta₁ z ≠ 0)
    (hZ1_ne_ge1 : ∀ {z : ℂ}, 1 ≤ z.re → riemannZeta₁ z ≠ 0)
    (hord_ne_top : ∀ z : ℂ, analyticOrderAt riemannZeta₁ z ≠ ⊤)
    (hneg_q : ∃ C > 0, ∀ t : ℝ,
      riemannZeta₁ (-1 / 4 + (t : ℂ) * I) ≠ 0 ∧
      ‖deriv riemannZeta₁ (-1 / 4 + (t : ℂ) * I) / riemannZeta₁ (-1 / 4 + (t : ℂ) * I)‖ ≤
        C * 𝒜        (2 + |t|))
    (hhoriz : ∃ C > 0, ∀ k : ℕ, 2 ≤ k → ∃ T ∈ Icc (k : ℝ) (k + 1),
      ∀ σ ∈ Icc (-1 / 4 : ℝ) 3,
        riemannZeta₁ (↑σ + ↑T * I) ≠ 0 ∧
        riemannZeta₁ (↑σ - ↑T * I) ≠ 0 ∧
        ‖deriv riemannZeta₁ (↑σ + ↑T * I) / riemannZeta₁ (↑σ + ↑T * I)‖ ≤
          C * (𝒜        (2 + k)) ^ 2 ∧
        ‖deriv riemannZeta₁ (↑σ - ↑T * I) / riemannZeta₁ (↑σ - ↑T * I)‖ ≤
          C * (𝒜        (2 + k)) ^ 2)
    (hsumm_zeros : ∀ s : ℂ, Summable (fun ρ : {ρ : ℂ // IsNontrivialZero ρ ∧ ρ ≠ s} =>
      ((analyticOrderAt riemannZeta₁ ρ.1).toNat : ℝ) / ‖ρ.1 - s‖ ^ 2))
    (hperron : ∀ {c y : ℝ}, 0 < c → 0 < y →
      ∫ τ : ℝ, (y : ℂ) ^ ((c : ℂ) + (τ : ℂ) * I) / ((c : ℂ) + (τ : ℂ) * I) ^ 2 =
        ((2 * Real.pi * max (𝒜        y) 0 : ℝ) : ℂ))
    (hrect_zero : ∀ {f : ℂ → ℂ} {a b c d : ℝ},
      DifferentiableOn ℂ f (𝓚        a b ×ℂ 𝓚        c d) → rectIntegral f a b c d = 0)
    (hrect_add : ∀ {f g : ℂ → ℂ} {a b c d : ℝ},
      IntervalIntegrable (fun x : ℝ => f (↑x + ↑c * I)) volume a b →
      IntervalIntegrable (fun x : ℝ => f (↑x + ↑d * I)) volume a b →
      IntervalIntegrable (fun y : ℝ => f (↑b + ↑y * I)) volume c d →
      IntervalIntegrable (fun y : ℝ => f (↑a + ↑y * I)) volume c d →
      IntervalIntegrable (fun x : ℝ => g (↑x + ↑c * I)) volume a b →
      IntervalIntegrable (fun x : ℝ => g (↑x + ↑d * I)) volume a b →
      IntervalIntegrable (fun y : ℝ => g (↑b + ↑y * I)) volume c d →
      IntervalIntegrable (fun y : ℝ => g (↑a + ↑y * I)) volume c d →
      rectIntegral (fun z => f z + g z) a b c d =
        rectIntegral f a b c d + rectIntegral g a b c d)
    (hrect_cmul : ∀ {f : ℂ → ℂ} {k : ℂ} {a b c d : ℝ},
      rectIntegral (fun z => k * f z) a b c d = k * rectIntegral f a b c d)
    (hrect_inv_pow : ∀ {w₀ : ℂ} {a b c d : ℝ} {k : ℕ}, 2 ≤ k →
      a < w₀.re → w₀.re < b → c < w₀.im → w₀.im < d →
      rectIntegral (fun w => (w - w₀)⁻¹ ^ k) a b c d = 0)
    (hrect_inv_sub : ∀ {w₀ : ℂ} {a b c d : ℝ},
      a < w₀.re → w₀.re < b → c < w₀.im → w₀.im < d →
      rectIntegral (fun w => (w - w₀)⁻¹) a b c d = 2 * Real.pi * I)
    {s : ℂ} (hs_lo : (1 / 2 : ℝ) ≤ s.re) (hs_hi : s.re ≤ 1)
    (hzeros : ∀ ρ : ℂ, IsNontrivialZero ρ → ρ.re ≤ s.re) :
    ∃ (c₀ c₁ : ℂ) (B : ℝ),
      (riemannZeta₁ s ≠ 0 → c₀ = F_clean s) ∧
      (∀ x : ℝ, 2 ≤ x →
        ‖((𝒜        x : ℝ) : ℂ) * cesaroSum s x -
          (-((analyticOrderAt riemannZeta₁ s).toNat : ℂ) / 2 * ((𝒜        x : ℝ) : ℂ) ^ 2 +
            c₀ * ((𝒜        x : ℝ) : ℂ) + c₁)‖ ≤ B) := by
  classical
  obtain ⟨C₀, hC₀, hZ0⟩ := hZ0_strip
  obtain ⟨C_L, hC_L, hneg⟩ := hneg_q
  obtain ⟨C_H, hC_H, hhor⟩ := hhoriz
  -- Regular part of F_clean at s: F_clean (s + w) + m_s / w = H_s w near w = 0
  set m_s : ℕ := (analyticOrderAt riemannZeta₁ s).toNat
  obtain ⟨g_s, hg_s_an, hg_s_eq⟩ := logDeriv_riemannZeta₁_principal_part hord_ne_top s
  let H_s : ℂ → ℂ := fun w => g_s (s + w) - riemannZeta₀ (s + w)
  have hH_s_an : AnalyticAt ℂ H_s 0 := by
    have hshift : AnalyticAt ℂ (fun w : ℂ => s + w) 0 := analyticAt_const.add analyticAt_id
    have hgs0 : AnalyticAt ℂ g_s (s + 0) := by simpa using hg_s_an
    have h1 : AnalyticAt ℂ (fun w : ℂ => g_s (s + w)) 0 := hgs0.comp hshift
    have h2 : AnalyticAt ℂ (fun w : ℂ => riemannZeta₀ (s + w)) 0 :=
      (differentiable_riemannZeta₀.analyticAt (s + 0)).comp hshift
    exact h1.sub h2
  have hH_s_eq_F : riemannZeta₁ s ≠ 0 → H_s 0 = F_clean s := by
    intro hne
    have hm0 : m_s = 0 := by
      simp only [m_s]
      have : analyticOrderAt riemannZeta₁ s = 0 :=
        ((differentiable_riemannZeta₁.analyticAt s).analyticOrderAt_eq_zero).mpr hne
      simp [this]
    have hev : (fun z => -deriv riemannZeta₁ z / riemannZeta₁ z) =ᶠ[𝓝[≠] s] g_s := by
      filter_upwards [hg_s_eq] with z hz
      simpa [m_s, hm0] using hz
    have hcont1 : ContinuousAt (fun z => -deriv riemannZeta₁ z / riemannZeta₁ z) s :=
      ((differentiable_riemannZeta₁.analyticAt s).deriv.continuousAt.neg).div
        differentiable_riemannZeta₁.continuous.continuousAt hne
    have hcont2 : ContinuousAt g_s s := hg_s_an.continuousAt
    have hlim1 : Tendsto (fun z => -deriv riemannZeta₁ z / riemannZeta₁ z) (𝓝[≠] s)
        (𝓝 (-deriv riemannZeta₁ s / riemannZeta₁ s)) :=
      hcont1.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto g_s (𝓝[≠] s) (𝓝 (g_s s)) :=
      hcont2.tendsto.mono_left nhdsWithin_le_nhds
    have hgs_eq : g_s s = -deriv riemannZeta₁ s / riemannZeta₁ s :=
      tendsto_nhds_unique hlim2 (hlim1.congr' hev)
    simp only [H_s, add_zero, hgs_eq, F_clean]
  -- Left vertical line dominating function (independent of x ≥ 2)
  set a : ℝ := -1 / 4 - s.re
  have ha_le : a ≤ -3 / 4 := by simp only [a]; linarith
  have ha_neg : a < 0 := by linarith
  let dom_left : ℝ → ℝ := fun τ =>
    (C_L * 𝒜        (2 + |s.im + τ|) + C₀ * (1 + |s.im + τ|) ^ (3 / 4 : ℝ)) / ((3 / 4 : ℝ) ^ 2 + τ ^ 2)
  have hdom_int : Integrable dom_left := dom_left_integrable C_L C₀ hC_L hC₀ s.im
  set C_left : ℝ := ∫ τ : ℝ, dom_left τ
  set S_zeros : ℝ := ∑' ρ : {ρ : ℂ // IsNontrivialZero ρ ∧ ρ ≠ s},
    ((analyticOrderAt riemannZeta₁ ρ.1).toNat : ℝ) / ‖ρ.1 - s‖ ^ 2
  refine ⟨H_s 0, deriv H_s 0, C_left / (2 * Real.pi) + S_zeros, hH_s_eq_F, fun x hx => ?_⟩
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hlogx_pos : 0 < 𝒜        x := 𝒽            hx1
  let f : ℂ → ℂ := fun w => F_clean (s + w) * (x : ℂ) ^ w / w ^ 2
  have hright_full : ∫ τ : ℝ, f ((2 : ℂ) + (τ : ℂ) * I) =
      ((2 * Real.pi * 𝒜        x : ℝ) : ℂ) * cesaroSum s x :=
    perron_fubini_cesaroSum hperron hs_lo hx1
  have hright_int : Integrable (fun τ : ℝ => f ((2 : ℂ) + (τ : ℂ) * I)) :=
    right_vertical_integrable hZ1_ne_ge1 hs_lo hx0
  -- Choose sequence of good heights T_k ∈ [k, k + 1] for k ≥ K₀
  set K₀ : ℕ := max 2 (2 * (⌈|s.im|⌉₊ + 2))
  have hT_exists : ∀ k : ℕ, ∃ T : ℝ,
      (K₀ ≤ k → T ∈ Icc (k : ℝ) (k + 1) ∧
        ∀ σ ∈ Icc (-1 / 4 : ℝ) 3,
          riemannZeta₁ (↑σ + ↑T * I) ≠ 0 ∧
          riemannZeta₁ (↑σ - ↑T * I) ≠ 0 ∧
          ‖deriv riemannZeta₁ (↑σ + ↑T * I) / riemannZeta₁ (↑σ + ↑T * I)‖ ≤
            C_H * (𝒜        (2 + k)) ^ 2 ∧
          ‖deriv riemannZeta₁ (↑σ - ↑T * I) / riemannZeta₁ (↑σ - ↑T * I)‖ ≤
            C_H * (𝒜        (2 + k)) ^ 2) := by
    intro k
    by_cases hk : K₀ ≤ k
    · have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
      obtain ⟨T, hT1, hT2⟩ := hhor k hk2
      exact ⟨T, fun _ => ⟨hT1, hT2⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose T_seq hT_seq using hT_exists
  -- For each k ≥ K₀, apply residue theorem on R_k = [a, 2] × [-T_k - s.im, T_k - s.im]
  set target : ℂ := -((m_s : ℂ) / 2) * ((𝒜        x : ℝ) : ℂ) ^ 2 +
    H_s 0 * ((𝒜        x : ℝ) : ℂ) + deriv H_s 0
  have hstep_k : ∀ k : ℕ, K₀ ≤ k →
      let c_k : ℝ := -T_seq k - s.im
      let d_k : ℝ := T_seq k - s.im
      ‖(∫ y : ℝ in c_k..d_k, f (↑(2 : ℝ) + ↑y * I)) - 2 * Real.pi * target‖ ≤
        C_left + 2 * Real.pi * S_zeros +
          ‖∫ u : ℝ in a..2, f (↑u + ↑c_k * I)‖ +
          ‖∫ u : ℝ in a..2, f (↑u + ↑d_k * I)‖ := by
    intro k hk
    dsimp only
    set Tk := T_seq k
    have ⟨hTk_mem, hTk_prop⟩ := hT_seq k hk
    set c_k : ℝ := -Tk - s.im
    set d_k : ℝ := Tk - s.im
    have hTk_gt : |s.im| + 1 < Tk := by
      have h1 : (2 * (⌈|s.im|⌉₊ + 2) : ℕ) ≤ k := le_trans (le_max_right _ _) hk
      have h2 : (2 * (⌈|s.im|⌉₊ + 2) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
      have h3 : |s.im| ≤ (⌈|s.im|⌉₊ : ℝ) := 𝔬           |s.im|
      linarith [hTk_mem.1]
    have hck_neg : c_k < 0 := by
      have := neg_le_abs s.im
      simp only [c_k]; linarith
    have hdk_pos : 0 < d_k := by
      have := le_abs_self s.im
      simp only [d_k]; linarith
    have hab : a < 2 := by linarith
    have hcd : c_k < d_k := by linarith
    -- Identify finite set of poles P_k ⊆ [a, 2] × [c_k, d_k]
    set box : Set ℂ := Icc (-1 / 4 : ℝ) 3 ×ℂ Icc (-Tk) Tk
    have hbox_cpct : IsCompact box :=
      (isCompact_Icc.reProdIm isCompact_Icc)
    set D_k := MeromorphicOn.divisor riemannZeta₁ box
    have hfin_k : D_k.support.Finite := D_k.finiteSupport hbox_cpct
    set Z_k : Finset ℂ := hfin_k.toFinset
    -- Every ρ ∈ Z_k is a nontrivial zero with |ρ.im| < Tk
    have hZk_props : ∀ ρ ∈ Z_k, IsNontrivialZero ρ ∧ -Tk < ρ.im ∧ ρ.im < Tk := by
      intro ρ hρ
      have hsupp : D_k ρ ≠ 0 := hfin_k.mem_toFinset.mp hρ
      have hmem_box : ρ ∈ box := D_k.supportWithinDomain hsupp
      have han_box : AnalyticOnNhd ℂ riemannZeta₁ box := fun z _ => differentiable_riemannZeta₁.analyticAt z
      have hD_eq : D_k ρ = ((analyticOrderAt riemannZeta₁ ρ).toNat : ℤ) := by
        rw [han_box.meromorphicOn.divisor_apply hmem_box, (han_box ρ hmem_box).meromorphicOrderAt_eq]
        cases hord : analyticOrderAt riemannZeta₁ ρ with
        | top => exact absurd hord (hord_ne_top ρ)
        | coe n => simp
      have hord_ne0 : analyticOrderAt riemannZeta₁ ρ ≠ 0 := by
        intro h0; rw [hD_eq, h0] at hsupp; simp at hsupp
      have hZ1_0 : riemannZeta₁ ρ = 0 :=
        ((differentiable_riemannZeta₁.analyticAt ρ).analyticOrderAt_ne_zero).mp hord_ne0
      have hre_gt : 0 < ρ.re := by
        by_contra hle; push Not at hle
        exact hZ1_ne_neg1 (by linarith [hmem_box.1.1]) hle hZ1_0
      have hre_lt : ρ.re < 1 := by
        by_contra hge; push Not at hge
        exact hZ1_ne_ge1 hge hZ1_0
      have hne1 : ρ ≠ 1 := by intro h; subst h; simp at hre_lt
      have hζ0 : riemannZeta ρ = 0 := by rw [riemannZeta_eq_inv_sub_mul hne1, hZ1_0, mul_zero]
      have him_lt : ρ.im < Tk := by
        apply lt_of_le_of_ne hmem_box.2.2
        intro heq
        have hρeq : ρ = (ρ.re : ℂ) + (Tk : ℂ) * I := by
          apply 𝒿           <;> simp [heq]
        have := (hTk_prop ρ.re hmem_box.1).1
        rw [← hρeq] at this
        exact this hZ1_0
      have him_gt : -Tk < ρ.im := by
        apply lt_of_le_of_ne hmem_box.2.1
        intro heq
        have hρeq : ρ = (ρ.re : ℂ) - (Tk : ℂ) * I := by
          apply 𝒿           <;> simp [heq]
        have := (hTk_prop ρ.re hmem_box.1).2.1
        rw [← hρeq] at this
        exact this hZ1_0
      exact ⟨⟨hζ0, hre_gt, hre_lt⟩, him_gt, him_lt⟩
    -- Define P_k := insert 0 ((Z_k.erase s).image (fun ρ => ρ - s))
    set Z_k' : Finset ℂ := Z_k.erase s
    set P_k : Finset ℂ := insert (0 : ℂ) (Z_k'.image (fun ρ => ρ - s))
    have h0_not_img : (0 : ℂ) ∉ Z_k'.image (fun ρ => ρ - s) := by
      intro hmem
      obtain ⟨ρ, hρ, hsub⟩ := 𝓷.mp                hmem
      have : ρ = s := sub_eq_zero.mp hsub
      exact (𝔈.mp                hρ).1 this
    -- Define residue coefficients r₁, r₂, r₃ on P_k
    let r₁ : ℂ → ℂ := fun p =>
      if p = 0 then target
      else -((analyticOrderAt riemannZeta₁ (s + p)).toNat : ℂ) * (x : ℂ) ^ p / p ^ 2
    let r₂ : ℂ → ℂ := fun p =>
      if p = 0 then -((m_s : ℂ) * ((𝒜        x : ℝ) : ℂ)) + H_s 0
      else 0
    let r₃ : ℂ → ℂ := fun p =>
      if p = 0 then -(m_s : ℂ) else 0
    -- Verify P_k ⊆ interior of R_k
    have hPk_int : ∀ p ∈ P_k, a < p.re ∧ p.re < 2 ∧ c_k < p.im ∧ p.im < d_k := by
      intro p hp
      rcases 𝕪.mp                 hp with rfl | hmem
      · exact ⟨ha_neg, by norm_num, hck_neg, hdk_pos⟩
      · obtain ⟨ρ, hρ, rfl⟩ := 𝓷.mp                hmem
        have ⟨hnt, hgt, hlt⟩ := hZk_props ρ (𝔜                       hρ)
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [sub_re, a]; linarith [hnt.2.1]
        · simp only [sub_re]; linarith [hnt.2.2]
        · simp only [sub_im, c_k]; linarith
        · simp only [sub_im, d_k]; linarith
    -- Verify f is differentiable on R_k \ P_k
    have hf_diff : ∀ w ∈ (𝓚        a 2 ×ℂ 𝓚        c_k d_k), w ∉ P_k → DifferentiableAt ℂ f w := by
      intro w hw hw_notP
      have hw_ne0 : w ≠ 0 := fun h => hw_notP (h ▸ 𝓖                      _ _)
      have hw_box : s + w ∈ box := by
        rw [𝕾              hab.le, 𝕾              hcd.le] at hw
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · simp only [add_re]; linarith [hw.1.1, show a = -1 / 4 - s.re from rfl]
        · simp only [add_re]; linarith [hw.1.2]
        · simp only [add_im]; linarith [hw.2.1, show c_k = -Tk - s.im from rfl]
        · simp only [add_im]; linarith [hw.2.2, show d_k = Tk - s.im from rfl]
      have hZ1_ne : riemannZeta₁ (s + w) ≠ 0 := by
        intro h0
        have hord_ne0 : analyticOrderAt riemannZeta₁ (s + w) ≠ 0 :=
          ((differentiable_riemannZeta₁.analyticAt (s + w)).analyticOrderAt_ne_zero).mpr h0
        have hD_ne0 : D_k (s + w) ≠ 0 := by
          have han_box : AnalyticOnNhd ℂ riemannZeta₁ box :=
            fun z _ => differentiable_riemannZeta₁.analyticAt z
          rw [han_box.meromorphicOn.divisor_apply hw_box, (han_box (s + w) hw_box).meromorphicOrderAt_eq]
          cases hord : analyticOrderAt riemannZeta₁ (s + w) with
          | top => exact absurd hord (hord_ne_top (s + w))
          | coe n =>
            simp only [ENat.map_natCast, WithTop.untop₀_coe]
            intro hn; apply hord_ne0; rw [hord]; exact_mod_cast hn
        have hmemZ : s + w ∈ Z_k := hfin_k.mem_toFinset.mpr hD_ne0
        have hne_s : s + w ≠ s := by intro h; apply hw_ne0; linear_combination h
        have hmemP : w ∈ P_k := 𝒷                       
          (𝓷.mpr                ⟨s + w, 𝔈.mpr                ⟨hne_s, hmemZ⟩, by ring⟩)
        exact hw_notP hmemP
      have hF_diff : DifferentiableAt ℂ (fun u => F_clean (s + u)) w := by
        unfold F_clean
        have hshift : DifferentiableAt ℂ (fun u : ℂ => s + u) w := differentiableAt_const s |>.add differentiableAt_id
        have h1 : DifferentiableAt ℂ (fun u => deriv riemannZeta₁ (s + u)) w :=
          ((differentiable_riemannZeta₁.analyticAt (s + w)).deriv.differentiableAt).comp w hshift
        have h2 : DifferentiableAt ℂ (fun u => riemannZeta₁ (s + u)) w :=
          (differentiable_riemannZeta₁ (s + w)).comp w hshift
        have h3 : DifferentiableAt ℂ (fun u => riemannZeta₀ (s + u)) w :=
          (differentiable_riemannZeta₀ (s + w)).comp w hshift
        exact ((h1.neg).div h2 hZ1_ne).sub h3
      have hcpow_diff : DifferentiableAt ℂ (fun u => (x : ℂ) ^ u) w := by
        have hfun : (fun u : ℂ => (x : ℂ) ^ u) = fun u => 𝒩           (𝔶           (x : ℂ) * u) :=
          funext (fun u => 𝒴                           (Complex.ofReal_ne_zero.mpr hx0.ne') u)
        rw [hfun]; fun_prop
      exact (hF_diff.mul hcpow_diff).div (differentiableAt_id.pow 2) (pow_ne_zero 2 hw_ne0)
    -- Verify local principal parts at each p ∈ P_k
    have hf_poles : ∀ p ∈ P_k, ∃ h : ℂ → ℂ, DifferentiableAt ℂ h p ∧
        (fun w => f w - (r₁ p * (w - p)⁻¹ + r₂ p * (w - p)⁻¹ ^ 2 + r₃ p * (w - p)⁻¹ ^ 3))
          =ᶠ[𝓝[≠] p] h := by
      intro p hp
      have hcpow_exp : ∀ w : ℂ, (x : ℂ) ^ w = 𝒩           (((𝒜        x : ℝ) : ℂ) * w) := by
        intro w
        rw [𝒴                           (Complex.ofReal_ne_zero.mpr hx0.ne'),
            ← 𝓽                  hx0.le]
      by_cases hp0 : p = 0
      · subst hp0
        have hF_split : (fun w : ℂ => F_clean (s + w)) =ᶠ[𝓝[≠] (0 : ℂ)]
            (fun w => -(m_s : ℂ) * w⁻¹ + H_s w) := by
          have h1 := hg_s_eq
          rw [𝓫                  , eventually_nhdsWithin_iff] at h1 ⊢
          have hshift_tend : Tendsto (fun w : ℂ => s + w) (𝓝 (0 : ℂ)) (𝓝 s) := by
            have hcont : Continuous (fun w : ℂ => s + w) := continuous_const.add continuous_id
            simpa using (hcont.continuousAt (x := (0 : ℂ))).tendsto
          filter_upwards [hshift_tend.eventually h1] with w hw hwne
          have hwne' : w ≠ 0 := mem_compl_singleton_iff.mp hwne
          have hsw_ne : s + w ≠ s := by intro h; apply hwne'; linear_combination h
          have heq := hw hsw_ne
          simp only [add_sub_cancel_left] at heq
          simp only [F_clean, H_s]
          linear_combination heq
        let φ : ℂ → ℂ := fun w => H_s w * 𝒩           (((𝒜        x : ℝ) : ℂ) * w)
        have hφ_an : AnalyticAt ℂ φ 0 :=
          hH_s_an.mul ((differentiable_id.const_mul _).cexp.analyticAt 0)
        have hφ0 : φ 0 = H_s 0 := by simp [φ]
        have hdφ0 : deriv φ 0 = H_s 0 * ((𝒜        x : ℝ) : ℂ) + deriv H_s 0 := by
          have h1 : HasDerivAt H_s (deriv H_s 0) 0 := hH_s_an.differentiableAt.hasDerivAt
          have h2 : HasDerivAt (fun w : ℂ => 𝒩           (((𝒜        x : ℝ) : ℂ) * w))
              (𝒩           (((𝒜        x : ℝ) : ℂ) * 0) * ((𝒜        x : ℝ) : ℂ)) 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).const_mul ((𝒜        x : ℝ) : ℂ)).cexp
          have h3 : HasDerivAt φ
              (deriv H_s 0 * 𝒩           (((𝒜        x : ℝ) : ℂ) * 0) +
                H_s 0 * (𝒩           (((𝒜        x : ℝ) : ℂ) * 0) * ((𝒜        x : ℝ) : ℂ))) 0 :=
            h1.mul h2
          rw [h3.deriv]; simp; ring
        obtain ⟨hA, hhA_diff, hhA_eq⟩ := analyticAt_div_sub_sq_principal_part hφ_an
        obtain ⟨hB, hhB_diff, hhB_eq⟩ := analyticAt_exp_div_cube_principal_part ((𝒜        x : ℝ) : ℂ)
        refine ⟨fun w => hA w - (m_s : ℂ) * hB w, hhA_diff.sub (hhB_diff.const_mul _), ?_⟩
        filter_upwards [hF_split, hhA_eq, hhB_eq, self_mem_nhdsWithin] with w hFw hAw hBw hwne
        have hwne' : w ≠ 0 := mem_compl_singleton_iff.mp hwne
        simp only [f, r₁, r₂, r₃, ↓reduceIte, sub_zero, target, hcpow_exp]
        rw [hFw]
        simp only [sub_zero, hφ0, hdφ0, φ] at hAw
        rw [← hAw, ← hBw]
        field_simp [hwne']
        ring
      · obtain ⟨g_p, hg_p_an, hg_p_eq⟩ := logDeriv_riemannZeta₁_principal_part hord_ne_top (s + p)
        set m_p : ℕ := (analyticOrderAt riemannZeta₁ (s + p)).toNat
        let ψ : ℂ → ℂ := fun w => 𝒩           (((𝒜        x : ℝ) : ℂ) * w) / w ^ 2
        have hψ_an : AnalyticAt ℂ ψ p :=
          ((differentiable_id.const_mul _).cexp.analyticAt p).div
            (analyticAt_id.pow 2) (pow_ne_zero 2 hp0)
        let h_reg : ℂ → ℂ := fun w =>
          (g_p (s + w) - riemannZeta₀ (s + w)) * ψ w - (m_p : ℂ) * dslope ψ p w
        have hh_reg_diff : DifferentiableAt ℂ h_reg p := by
          have hshift : AnalyticAt ℂ (fun w : ℂ => s + w) p := analyticAt_const.add analyticAt_id
          have h1 : AnalyticAt ℂ (fun w => g_p (s + w)) p := hg_p_an.comp hshift
          have h2 : AnalyticAt ℂ (fun w => riemannZeta₀ (s + w)) p :=
            (differentiable_riemannZeta₀.analyticAt (s + p)).comp hshift
          have h3 : AnalyticAt ℂ (dslope ψ p) p := analyticAt_dslope hψ_an
          exact (((h1.sub h2).mul hψ_an).sub (analyticAt_const.mul h3)).differentiableAt
        refine ⟨h_reg, hh_reg_diff, ?_⟩
        have hshift_tend : Tendsto (fun w : ℂ => s + w) (𝓝 p) (𝓝 (s + p)) :=
          ((continuous_const.add continuous_id).continuousAt (x := p)).tendsto
        rw [𝓫                  , eventually_nhdsWithin_iff] at hg_p_eq ⊢
        filter_upwards [hshift_tend.eventually hg_p_eq] with w hw hwp
        have hwp' : w ≠ p := mem_compl_singleton_iff.mp hwp
        have hsw_ne : s + w ≠ s + p := by intro h; apply hwp'; linear_combination h
        have heq := hw hsw_ne
        have hsub : s + w - (s + p) = w - p := by ring
        rw [hsub] at heq
        have hdslope : dslope ψ p w = (ψ w - ψ p) / (w - p) := by
          rw [dslope_of_ne _ hwp', slope_def_field]
        have hwp_sub : w - p ≠ 0 := sub_ne_zero.mpr hwp'
        simp only [f, r₁, r₂, r₃, hp0, ↓reduceIte, zero_mul, add_zero, h_reg, hdslope, F_clean]
        have hfw_eq : (-deriv riemannZeta₁ (s + w) / riemannZeta₁ (s + w) - riemannZeta₀ (s + w)) *
            (x : ℂ) ^ w / w ^ 2 =
            (-deriv riemannZeta₁ (s + w) / riemannZeta₁ (s + w) - riemannZeta₀ (s + w)) * ψ w := by
          simp only [ψ, hcpow_exp]; ring
        have hψp : -(m_p : ℂ) * (x : ℂ) ^ p / p ^ 2 = -(m_p : ℂ) * ψ p := by
          simp only [ψ, hcpow_exp]; ring
        rw [hfw_eq, hψp]
        have h1 : -deriv riemannZeta₁ (s + w) / riemannZeta₁ (s + w) =
            g_p (s + w) - (m_p : ℂ) * (w - p)⁻¹ := by linear_combination heq
        rw [h1]
        field_simp [hwp_sub]
        ring
    -- Apply our residue theorem!
    have hres := rectIntegral_eq_two_pi_I_mul_sum_residues hrect_zero hrect_add hrect_cmul
      hrect_inv_pow hrect_inv_sub hab hcd P_k r₁ r₂ r₃ hPk_int hf_diff hf_poles
    -- Compute ∑ p ∈ P_k, r₁ p = target + ∑ ρ ∈ Z_k', -m_ρ * x^(ρ - s) / (ρ - s)^2
    have hsum_res : ∑ p ∈ P_k, r₁ p =
        target + ∑ ρ ∈ Z_k', -((analyticOrderAt riemannZeta₁ ρ).toNat : ℂ) *
          (x : ℂ) ^ (ρ - s) / (ρ - s) ^ 2 := by
      rw [𝓵                 h0_not_img]
      have hr1_0 : r₁ 0 = target := by simp [r₁]
      rw [hr1_0]
      congr 1
      rw [𝕯                (fun ρ₁ _ ρ₂ _ h => by linear_combination h)]
      refine 𝓬                rfl (fun ρ hρ => ?_)
      have hne : ρ - s ≠ 0 := sub_ne_zero.mpr (𝔈.mp                hρ).1
      simp only [r₁, hne, ↓reduceIte, add_sub_cancel]
    -- Rearrange rectIntegral f a 2 c_k d_k = 2πi * ∑ r₁
    have hrearr : (∫ y : ℝ in c_k..d_k, f (↑(2 : ℝ) + ↑y * I)) - 2 * Real.pi * target =
        (∫ y : ℝ in c_k..d_k, f (↑a + ↑y * I)) +
          I * (∫ u : ℝ in a..2, f (↑u + ↑c_k * I)) -
          I * (∫ u : ℝ in a..2, f (↑u + ↑d_k * I)) +
          2 * Real.pi * ∑ ρ ∈ Z_k', -((analyticOrderAt riemannZeta₁ ρ).toNat : ℂ) *
            (x : ℂ) ^ (ρ - s) / (ρ - s) ^ 2 := by
      unfold rectIntegral at hres
      rw [hsum_res] at hres
      have hI : I ≠ 0 := Complex.I_ne_zero
      apply mul_left_cancel₀ hI
      have hI2 : I * I = -1 := 𝕰              
      linear_combination hres - ((∫ u : ℝ in a..2, f (↑u + ↑c_k * I)) -
        (∫ u : ℝ in a..2, f (↑u + ↑d_k * I))) * hI2
    rw [hrearr]
    -- Bound left vertical integral by C_left
    have hleft_le : ‖∫ y : ℝ in c_k..d_k, f (↑a + ↑y * I)‖ ≤ C_left := by
      rw [intervalIntegral.integral_of_le hcd.le]
      calc ‖∫ y : ℝ in Ioc c_k d_k, f (↑a + ↑y * I)‖
          ≤ ∫ y : ℝ in Ioc c_k d_k, ‖f (↑a + ↑y * I)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y : ℝ in Ioc c_k d_k, dom_left y := by
            refine setIntegral_mono_on ?_ hdom_int.integrableOn measurableSet_Ioc (fun y _ => ?_)
            · -- integrability of ‖f(a + iy)‖ on Ioc c_k d_k (continuous on Icc c_k d_k)
              have hcont : Continuous (fun y : ℝ => ‖f (↑a + ↑y * I)‖) := by
                apply Continuous.norm
                have hne_Z1 : ∀ y : ℝ, riemannZeta₁ (s + (↑a + ↑y * I)) ≠ 0 := by
                  intro y
                  have heq : s + (↑a + ↑y * I) = -1 / 4 + ((s.im + y : ℝ) : ℂ) * I := by
                    apply 𝒿           <;> simp [a]
                  rw [heq]; exact (hneg (s.im + y)).1
                have hF_cont : Continuous (fun y : ℝ => F_clean (s + (↑a + ↑y * I))) := by
                  unfold F_clean
                  have h1 : Continuous (fun y : ℝ => deriv riemannZeta₁ (s + (↑a + ↑y * I))) :=
                    (differentiable_riemannZeta₁.contDiff.continuous_deriv le_rfl).comp (by fun_prop)
                  have h2 : Continuous (fun y : ℝ => riemannZeta₁ (s + (↑a + ↑y * I))) :=
                    differentiable_riemannZeta₁.continuous.comp (by fun_prop)
                  have h3 : Continuous (fun y : ℝ => riemannZeta₀ (s + (↑a + ↑y * I))) :=
                    differentiable_riemannZeta₀.continuous.comp (by fun_prop)
                  exact (h1.neg.div h2 hne_Z1).sub h3
                have hcpow : Continuous (fun y : ℝ => (x : ℂ) ^ (↑a + ↑y * I)) := by
                  have : (fun y : ℝ => (x : ℂ) ^ (↑a + ↑y * I)) =
                      fun y : ℝ => 𝒩           (𝔶           (x : ℂ) * (↑a + ↑y * I)) :=
                    funext (fun y => 𝒴                           (Complex.ofReal_ne_zero.mpr hx0.ne') _)
                  rw [this]; fun_prop
                have hden : ∀ y : ℝ, (↑a + ↑y * I : ℂ) ^ 2 ≠ 0 := fun y h0 => by
                  have := congr_arg 𝒳          (sq_eq_zero_iff.mp h0); simp at this; linarith
                exact (hF_cont.mul hcpow).div (by fun_prop) hden
              exact hcont.integrableOn_Ioc
            · -- pointwise bound ‖f(a + iy)‖ ≤ dom_left y
              simp only [f, norm_div, norm_mul, norm_pow]
              have hzw : s + (↑a + ↑y * I) = -1 / 4 + ((s.im + y : ℝ) : ℂ) * I := by
                apply 𝒿           <;> simp [a]
              have hF_le : ‖F_clean (s + (↑a + ↑y * I))‖ ≤
                  C_L * 𝒜        (2 + |s.im + y|) + C₀ * (1 + |s.im + y|) ^ (3 / 4 : ℝ) := by
                rw [hzw]
                unfold F_clean
                have h1 := (hneg (s.im + y)).2
                have h2 := hZ0 (-1 / 4 + ((s.im + y : ℝ) : ℂ) * I) (by simp) (by simp; norm_num)
                simp only [add_im, neg_im, one_im, div_ofNat_im, ofReal_im, mul_im, I_re, I_im,
                  mul_zero, mul_one, zero_add, add_zero, neg_zero, zero_div] at h2
                calc ‖-deriv riemannZeta₁ (-1 / 4 + ↑(s.im + y) * I) /
                          riemannZeta₁ (-1 / 4 + ↑(s.im + y) * I) -
                        riemannZeta₀ (-1 / 4 + ↑(s.im + y) * I)‖
                    ≤ ‖-deriv riemannZeta₁ (-1 / 4 + ↑(s.im + y) * I) /
                          riemannZeta₁ (-1 / 4 + ↑(s.im + y) * I)‖ +
                        ‖riemannZeta₀ (-1 / 4 + ↑(s.im + y) * I)‖ := norm_sub_le _ _
                  _ = ‖deriv riemannZeta₁ (-1 / 4 + ↑(s.im + y) * I) /
                          riemannZeta₁ (-1 / 4 + ↑(s.im + y) * I)‖ +
                        ‖riemannZeta₀ (-1 / 4 + ↑(s.im + y) * I)‖ := by rw [neg_div, norm_neg]
                  _ ≤ _ := add_le_add h1 h2
              have hxw : ‖(x : ℂ) ^ (↑a + ↑y * I)‖ ≤ 1 := by
                rw [𝒪                                   hx0]
                have hre : (↑a + ↑y * I : ℂ).re = a := by simp
                rw [hre]
                exact 𝔮                                    (by linarith) ha_neg.le
              have hden : (3 / 4 : ℝ) ^ 2 + y ^ 2 ≤ ‖(↑a + ↑y * I : ℂ)‖ ^ 2 := by
                rw [𝓣              , 𝓆                   ]; simp; nlinarith
              have hnum_le : ‖F_clean (s + (↑a + ↑y * I))‖ * ‖(x : ℂ) ^ (↑a + ↑y * I)‖ ≤
                  C_L * 𝒜        (2 + |s.im + y|) + C₀ * (1 + |s.im + y|) ^ (3 / 4 : ℝ) := by
                calc ‖F_clean (s + (↑a + ↑y * I))‖ * ‖(x : ℂ) ^ (↑a + ↑y * I)‖
                    ≤ ‖F_clean (s + (↑a + ↑y * I))‖ * 1 :=
                      mul_le_mul_of_nonneg_left hxw (norm_nonneg _)
                  _ = ‖F_clean (s + (↑a + ↑y * I))‖ := mul_one _
                  _ ≤ _ := hF_le
              exact div_le_div₀ (by
                have : 0 ≤ 𝒜        (2 + |s.im + y|) := 𝒲               (by linarith [abs_nonneg (s.im + y)])
                positivity) hnum_le (by positivity) hden
        _ ≤ ∫ y : ℝ, dom_left y :=
            setIntegral_le_integral hdom_int (𝓇                           fun y => by
              have : 0 ≤ 𝒜        (2 + |s.im + y|) := 𝒲               (by linarith [abs_nonneg (s.im + y)])
              positivity)
    -- Bound zero sum by S_zeros
    have hzero_sum_le :
        ‖∑ ρ ∈ Z_k', -((analyticOrderAt riemannZeta₁ ρ).toNat : ℂ) *
          (x : ℂ) ^ (ρ - s) / (ρ - s) ^ 2‖ ≤ S_zeros := by
      let Z := {ρ : ℂ // IsNontrivialZero ρ ∧ ρ ≠ s}
      let f_lift : {ρ // ρ ∈ Z_k'} → Z := fun ρ =>
        ⟨ρ.1, (hZk_props ρ.1 (𝔜                       ρ.2)).1, (𝔈.mp                ρ.2).1⟩
      have hf_inj : 𝖉                  f_lift := fun _ _ h =>
        Subtype.ext (congr_arg (fun z : Z => z.1) h)
      let lift : Finset Z := Z_k'.attach.map ⟨f_lift, hf_inj⟩
      calc ‖∑ ρ ∈ Z_k', -((analyticOrderAt riemannZeta₁ ρ).toNat : ℂ) *
              (x : ℂ) ^ (ρ - s) / (ρ - s) ^ 2‖
          ≤ ∑ ρ ∈ Z_k', ‖-((analyticOrderAt riemannZeta₁ ρ).toNat : ℂ) *
              (x : ℂ) ^ (ρ - s) / (ρ - s) ^ 2‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ Z_k', ((analyticOrderAt riemannZeta₁ ρ).toNat : ℝ) / ‖ρ - s‖ ^ 2 := by
            refine 𝓦                 (fun ρ hρ => ?_)
            rw [norm_div, norm_mul, norm_neg, 𝔧                   , norm_pow,
                𝒪                                   hx0]
            have hnt := (hZk_props ρ (𝔜                       hρ)).1
            have hre_le : (ρ - s).re ≤ 0 := by simp [sub_re]; linarith [hzeros ρ hnt]
            have hpow_le : x ^ (ρ - s).re ≤ 1 :=
              𝔮                                    (by linarith) hre_le
            have hmul : ((analyticOrderAt riemannZeta₁ ρ).toNat : ℝ) * x ^ (ρ - s).re ≤
                ((analyticOrderAt riemannZeta₁ ρ).toNat : ℝ) := by
              calc _ ≤ ((analyticOrderAt riemannZeta₁ ρ).toNat : ℝ) * 1 :=
                    mul_le_mul_of_nonneg_left hpow_le (𝓍               _)
                _ = _ := mul_one _
            exact div_le_div_of_nonneg_right hmul (sq_nonneg _)
        _ = ∑ ρ ∈ lift, ((analyticOrderAt riemannZeta₁ ρ.1).toNat : ℝ) / ‖ρ.1 - s‖ ^ 2 := by
            rw [Č             ]
            simp only [Function.Embedding.coeFn_mk, f_lift]
            exact (ď                 Z_k' _).symm
        _ ≤ S_zeros := (hsumm_zeros s).sum_le_tsum lift (fun _ _ => by positivity)
    -- Triangle inequality
    have h1 := norm_add_le
      ((∫ y : ℝ in c_k..d_k, f (↑a + ↑y * I)) +
        I * (∫ u : ℝ in a..2, f (↑u + ↑c_k * I)) -
        I * (∫ u : ℝ in a..2, f (↑u + ↑d_k * I)))
      (2 * Real.pi * ∑ ρ ∈ Z_k', -((analyticOrderAt riemannZeta₁ ρ).toNat : ℂ) *
        (x : ℂ) ^ (ρ - s) / (ρ - s) ^ 2)
    have h2 := norm_sub_le
      ((∫ y : ℝ in c_k..d_k, f (↑a + ↑y * I)) + I * (∫ u : ℝ in a..2, f (↑u + ↑c_k * I)))
      (I * (∫ u : ℝ in a..2, f (↑u + ↑d_k * I)))
    have h3 := norm_add_le (∫ y : ℝ in c_k..d_k, f (↑a + ↑y * I))
      (I * (∫ u : ℝ in a..2, f (↑u + ↑c_k * I)))
    have h4 : ‖I * (∫ u : ℝ in a..2, f (↑u + ↑c_k * I))‖ = ‖∫ u : ℝ in a..2, f (↑u + ↑c_k * I)‖ := by
      rw [norm_mul, 𝕴             , one_mul]
    have h5 : ‖I * (∫ u : ℝ in a..2, f (↑u + ↑d_k * I))‖ = ‖∫ u : ℝ in a..2, f (↑u + ↑d_k * I)‖ := by
      rw [norm_mul, 𝕴             , one_mul]
    have h6 : ‖(2 : ℂ) * Real.pi * ∑ ρ ∈ Z_k', -((analyticOrderAt riemannZeta₁ ρ).toNat : ℂ) *
        (x : ℂ) ^ (ρ - s) / (ρ - s) ^ 2‖ ≤ 2 * Real.pi * S_zeros := by
      have h2pi_norm : ‖(2 : ℂ) * Real.pi‖ = 2 * Real.pi := by
        rw [norm_mul, 𝓱                 , 𝒱                , 𝒬               , abs_of_pos 𝓗          ]
      rw [norm_mul, h2pi_norm]
      exact mul_le_mul_of_nonneg_left hzero_sum_le (by positivity)
    linarith
  -- Show horizontal integrals → 0 and right integral → 2 * π * log x * cesaroSum s x as k → ∞
  have hT_atTop : Tendsto T_seq atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨max K₀ ⌈M⌉₊, fun k hk => ?_⟩
    have hk1 : K₀ ≤ k := le_trans (le_max_left _ _) hk
    have hk2 : ⌈M⌉₊ ≤ k := le_trans (le_max_right _ _) hk
    have h1 : M ≤ (⌈M⌉₊ : ℝ) := 𝔬           M
    have h2 : (⌈M⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith [(hT_seq k hk1).1.1]
  have hck_atBot : Tendsto (fun k => -T_seq k - s.im) atTop atBot := by
    have h1 : Tendsto (fun k => -T_seq k) atTop atBot := tendsto_neg_atTop_atBot.comp hT_atTop
    simpa [sub_eq_add_neg] using h1.atBot_add tendsto_const_nhds
  have hdk_atTop : Tendsto (fun k => T_seq k - s.im) atTop atTop := by
    simpa [sub_eq_add_neg] using hT_atTop.atTop_add tendsto_const_nhds
  have hright_lim : Tendsto
      (fun k => ‖(∫ y : ℝ in (-T_seq k - s.im)..(T_seq k - s.im), f (↑(2 : ℝ) + ↑y * I)) -
        2 * Real.pi * target‖)
      atTop (𝓝 ‖((2 * Real.pi * 𝒜        x : ℝ) : ℂ) * cesaroSum s x - 2 * Real.pi * target‖) := by
    have h1 := intervalIntegral_tendsto_integral hright_int hck_atBot hdk_atTop
    rw [hright_full] at h1
    exact (h1.sub tendsto_const_nhds).norm
  have hhoriz_lim : ∀ sign : ℝ, sign = 1 ∨ sign = -1 →
      Tendsto (fun k : ℕ => ‖∫ u : ℝ in a..2, f (↑u + ↑(sign * T_seq k - s.im) * I)‖)
        atTop (𝓝 0) := fun sign hsign =>
    horiz_integral_tendsto_zero hC₀ hC_H hZ0 hs_lo hs_hi hx T_seq K₀ (le_max_left _ _)
      (le_max_right _ _) hT_seq sign hsign
  have hrhs_lim : Tendsto
      (fun k : ℕ => C_left + 2 * Real.pi * S_zeros +
        ‖∫ u : ℝ in a..2, f (↑u + ↑(-T_seq k - s.im) * I)‖ +
        ‖∫ u : ℝ in a..2, f (↑u + ↑(T_seq k - s.im) * I)‖)
      atTop (𝓝 (C_left + 2 * Real.pi * S_zeros)) := by
    have hbot : Tendsto (fun k => ‖∫ u : ℝ in a..2, f (↑u + ↑(-T_seq k - s.im) * I)‖) atTop (𝓝 0) := by
      simpa using hhoriz_lim (-1) (Or.inr rfl)
    have htop : Tendsto (fun k => ‖∫ u : ℝ in a..2, f (↑u + ↑(T_seq k - s.im) * I)‖) atTop (𝓝 0) := by
      simpa using hhoriz_lim 1 (Or.inl rfl)
    simpa using ((tendsto_const_nhds.add hbot).add htop)
  have hlim_bound : ‖((2 * Real.pi * 𝒜        x : ℝ) : ℂ) * cesaroSum s x - 2 * Real.pi * target‖ ≤
      C_left + 2 * Real.pi * S_zeros :=
    le_of_tendsto_of_tendsto hright_lim hrhs_lim
      (𝓭.mpr                       ⟨K₀, fun k hk => hstep_k k hk⟩)
  -- Divide by 2 * π > 0
  have hfac : ((2 * Real.pi * 𝒜        x : ℝ) : ℂ) * cesaroSum s x - 2 * Real.pi * target =
      ((2 * Real.pi : ℝ) : ℂ) * (((𝒜        x : ℝ) : ℂ) * cesaroSum s x - target) := by
    push_cast; ring
  rw [hfac, norm_mul, 𝒱                , 𝒬               , abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    at hlim_bound
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdiv : ‖((𝒜        x : ℝ) : ℂ) * cesaroSum s x - target‖ ≤
      (C_left + 2 * Real.pi * S_zeros) / (2 * Real.pi) :=
    (le_div_iff₀' h2pi_pos).mpr hlim_bound
  have hrhs_eq : (C_left + 2 * Real.pi * S_zeros) / (2 * Real.pi) =
      C_left / (2 * Real.pi) + S_zeros := by
    field_simp [h2pi_pos.ne']
  rw [hrhs_eq] at hdiv
  simpa [target, neg_div] using hdiv

/-! ### 7. Assemble final theorem from `contour_shift_bound` + `main_of_one_lt_re` -/

theorem main_from_parts
    (hZ0_strip : ∃ C > 0, ∀ z : ℂ, -1 / 4 ≤ z.re → z.re ≤ 3 →
      ‖riemannZeta₀ z‖ ≤ C * (1 + |z.im|) ^ (3 / 4 : ℝ))
    (hone_half : ∀ {s : ℂ}, (∀ ρ : ℂ, IsNontrivialZero ρ → ρ.re ≤ s.re) → (1 / 2 : ℝ) ≤ s.re)
    (hZ1_ne_neg1 : ∀ {z : ℂ}, -1 < z.re → z.re ≤ 0 → riemannZeta₁ z ≠ 0)
    (hZ1_ne_ge1 : ∀ {z : ℂ}, 1 ≤ z.re → riemannZeta₁ z ≠ 0)
    (hord_ne_top : ∀ z : ℂ, analyticOrderAt riemannZeta₁ z ≠ ⊤)
    (hneg_q : ∃ C > 0, ∀ t : ℝ,
      riemannZeta₁ (-1 / 4 + (t : ℂ) * I) ≠ 0 ∧
      ‖deriv riemannZeta₁ (-1 / 4 + (t : ℂ) * I) / riemannZeta₁ (-1 / 4 + (t : ℂ) * I)‖ ≤
        C * 𝒜        (2 + |t|))
    (hhoriz : ∃ C > 0, ∀ k : ℕ, 2 ≤ k → ∃ T ∈ Icc (k : ℝ) (k + 1),
      ∀ σ ∈ Icc (-1 / 4 : ℝ) 3,
        riemannZeta₁ (↑σ + ↑T * I) ≠ 0 ∧
        riemannZeta₁ (↑σ - ↑T * I) ≠ 0 ∧
        ‖deriv riemannZeta₁ (↑σ + ↑T * I) / riemannZeta₁ (↑σ + ↑T * I)‖ ≤
          C * (𝒜        (2 + k)) ^ 2 ∧
        ‖deriv riemannZeta₁ (↑σ - ↑T * I) / riemannZeta₁ (↑σ - ↑T * I)‖ ≤
          C * (𝒜        (2 + k)) ^ 2)
    (hsumm_zeros : ∀ s : ℂ, Summable (fun ρ : {ρ : ℂ // IsNontrivialZero ρ ∧ ρ ≠ s} =>
      ((analyticOrderAt riemannZeta₁ ρ.1).toNat : ℝ) / ‖ρ.1 - s‖ ^ 2))
    (hperron : ∀ {c y : ℝ}, 0 < c → 0 < y →
      ∫ τ : ℝ, (y : ℂ) ^ ((c : ℂ) + (τ : ℂ) * I) / ((c : ℂ) + (τ : ℂ) * I) ^ 2 =
        ((2 * Real.pi * max (𝒜        y) 0 : ℝ) : ℂ))
    (hrect_zero : ∀ {f : ℂ → ℂ} {a b c d : ℝ},
      DifferentiableOn ℂ f (𝓚        a b ×ℂ 𝓚        c d) → rectIntegral f a b c d = 0)
    (hrect_add : ∀ {f g : ℂ → ℂ} {a b c d : ℝ},
      IntervalIntegrable (fun x : ℝ => f (↑x + ↑c * I)) volume a b →
      IntervalIntegrable (fun x : ℝ => f (↑x + ↑d * I)) volume a b →
      IntervalIntegrable (fun y : ℝ => f (↑b + ↑y * I)) volume c d →
      IntervalIntegrable (fun y : ℝ => f (↑a + ↑y * I)) volume c d →
      IntervalIntegrable (fun x : ℝ => g (↑x + ↑c * I)) volume a b →
      IntervalIntegrable (fun x : ℝ => g (↑x + ↑d * I)) volume a b →
      IntervalIntegrable (fun y : ℝ => g (↑b + ↑y * I)) volume c d →
      IntervalIntegrable (fun y : ℝ => g (↑a + ↑y * I)) volume c d →
      rectIntegral (fun z => f z + g z) a b c d =
        rectIntegral f a b c d + rectIntegral g a b c d)
    (hrect_cmul : ∀ {f : ℂ → ℂ} {k : ℂ} {a b c d : ℝ},
      rectIntegral (fun z => k * f z) a b c d = k * rectIntegral f a b c d)
    (hrect_inv_pow : ∀ {w₀ : ℂ} {a b c d : ℝ} {k : ℕ}, 2 ≤ k →
      a < w₀.re → w₀.re < b → c < w₀.im → w₀.im < d →
      rectIntegral (fun w => (w - w₀)⁻¹ ^ k) a b c d = 0)
    (hrect_inv_sub : ∀ {w₀ : ℂ} {a b c d : ℝ},
      a < w₀.re → w₀.re < b → c < w₀.im → w₀.im < d →
      rectIntegral (fun w => (w - w₀)⁻¹) a b c d = 2 * Real.pi * I) :
    ∀ s : ℂ, s ≠ 1 → (∀ ρ : ℂ, IsNontrivialZero ρ → ρ.re ≤ s.re) →
      (riemannZeta s ≠ 0 →
        (fun x : ℝ => cesaroSum s x - (-deriv riemannZeta s / riemannZeta s - riemannZeta s))
          =O[atTop] (fun x : ℝ => (1 : ℝ) / 𝒜        x)) ∧
      (riemannZeta s = 0 →
        cesaroSum s =Θ[atTop] 𝒜       ) := by
  intro s hs1 hzeros
  by_cases hs_gt : 1 < s.re
  · exact main_of_one_lt_re hs_gt
  · push Not at hs_gt
    have hs_lo : (1 / 2 : ℝ) ≤ s.re := hone_half hzeros
    obtain ⟨c₀, c₁, B, hc₀_eq, hbound⟩ :=
      contour_shift_bound hZ0_strip hZ1_ne_neg1 hZ1_ne_ge1 hord_ne_top hneg_q hhoriz
        hsumm_zeros hperron hrect_zero hrect_add hrect_cmul hrect_inv_pow hrect_inv_sub
        hs_lo hs_gt hzeros
    constructor
    · intro hζ_ne
      rw [← F_clean_eq_neg_logDeriv_sub_zeta hs1 hζ_ne]
      have hZ1_ne : riemannZeta₁ s ≠ 0 := by
        intro h0; apply hζ_ne; rw [riemannZeta_eq_inv_sub_mul hs1, h0, mul_zero]
      have hm0 : (analyticOrderAt riemannZeta₁ s).toNat = 0 := by
        have : analyticOrderAt riemannZeta₁ s = 0 :=
          ((differentiable_riemannZeta₁.analyticAt s).analyticOrderAt_eq_zero).mpr hZ1_ne
        simp [this]
      rw [hc₀_eq hZ1_ne, hm0] at hbound
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖c₁‖ + max B 0, 𝓭.mpr                       ⟨2, fun x hx => ?_⟩⟩
      have hlog_pos : 0 < 𝒜        x := 𝒽            (by linarith)
      have hb := hbound x hx
      simp only [Nat.cast_zero, zero_div, neg_zero, zero_mul, zero_add] at hb
      have h1 : ‖((𝒜        x : ℝ) : ℂ) * (cesaroSum s x - F_clean s)‖ ≤ ‖c₁‖ + max B 0 := by
        have htri := norm_le_norm_sub_add (((𝒜        x : ℝ) : ℂ) * (cesaroSum s x - F_clean s)) c₁
        have hrew : ((𝒜        x : ℝ) : ℂ) * (cesaroSum s x - F_clean s) - c₁ =
            ((𝒜        x : ℝ) : ℂ) * cesaroSum s x - (F_clean s * ((𝒜        x : ℝ) : ℂ) + c₁) := by
          ring
        rw [hrew] at htri
        linarith [le_max_left B 0]
      rw [norm_mul, 𝒱                , 𝒬               , abs_of_pos hlog_pos] at h1
      rw [𝒬               , abs_of_pos (one_div_pos.mpr hlog_pos)]
      have hdiv := (le_div_iff₀' hlog_pos).mpr h1
      linarith [show (‖c₁‖ + max B 0) / 𝒜        x = (‖c₁‖ + max B 0) * (1 / 𝒜        x) by ring]
    · intro hζ_0
      have hZ1_0 : riemannZeta₁ s = 0 := by
        have hrel := riemannZeta_eq_inv_sub_mul hs1
        rw [hζ_0] at hrel
        exact (mul_eq_zero.mp hrel.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hs1))
      set m_s : ℕ := (analyticOrderAt riemannZeta₁ s).toNat
      have hm_pos : 1 ≤ m_s := by
        have hord_ne0 : analyticOrderAt riemannZeta₁ s ≠ 0 :=
          ((differentiable_riemannZeta₁.analyticAt s).analyticOrderAt_ne_zero).mpr hZ1_0
        cases hord : analyticOrderAt riemannZeta₁ s with
        | top => exact absurd hord (hord_ne_top s)
        | coe n =>
          have hn0 : n ≠ 0 := by intro h; apply hord_ne0; rw [hord, h]; rfl
          simp only [m_s, hord, ENat.toNat_natCast]
          omega
      have hm_Rpos : (0 : ℝ) < (m_s : ℝ) / 2 := by
        have : (1 : ℝ) ≤ (m_s : ℝ) := by exact_mod_cast hm_pos
        linarith
      -- For x ≥ 2, ‖cesaroSum s x - (-(m_s / 2) * log x)‖ ≤ C_err
      set C_err : ℝ := ‖c₀‖ + (‖c₁‖ + max B 0) / 𝒜        2
      have hC_err_nn : 0 ≤ C_err := by
        have : 0 < 𝒜        2 := 𝒽            (by norm_num)
        have : 0 ≤ max B 0 := le_max_right _ _
        positivity
      have hdiff_le : ∀ x : ℝ, 2 ≤ x →
          ‖cesaroSum s x - (-((m_s : ℂ) / 2) * ((𝒜        x : ℝ) : ℂ))‖ ≤ C_err := by
        intro x hx
        have hlog_pos : 0 < 𝒜        x := 𝒽            (by linarith)
        have hlog_ge : 𝒜        2 ≤ 𝒜        x := 𝓅               (by norm_num) hx
        have hb : ‖((𝒜        x : ℝ) : ℂ) * cesaroSum s x -
            (-((m_s : ℂ) / 2) * ((𝒜        x : ℝ) : ℂ) ^ 2 + c₀ * ((𝒜        x : ℝ) : ℂ) + c₁)‖ ≤ B := by
          simpa [neg_div] using hbound x hx
        have hrew : ((𝒜        x : ℝ) : ℂ) * (cesaroSum s x - (-((m_s : ℂ) / 2) * ((𝒜        x : ℝ) : ℂ))) =
            (((𝒜        x : ℝ) : ℂ) * cesaroSum s x -
              (-((m_s : ℂ) / 2) * ((𝒜        x : ℝ) : ℂ) ^ 2 + c₀ * ((𝒜        x : ℝ) : ℂ) + c₁)) +
              c₀ * ((𝒜        x : ℝ) : ℂ) + c₁ := by ring
        have h1 : ‖((𝒜        x : ℝ) : ℂ) * (cesaroSum s x - (-((m_s : ℂ) / 2) * ((𝒜        x : ℝ) : ℂ)))‖ ≤
            max B 0 + ‖c₀‖ * 𝒜        x + ‖c₁‖ := by
          rw [hrew]
          have ht1 := norm_add_le
            (((𝒜        x : ℝ) : ℂ) * cesaroSum s x -
              (-((m_s : ℂ) / 2) * ((𝒜        x : ℝ) : ℂ) ^ 2 + c₀ * ((𝒜        x : ℝ) : ℂ) + c₁) +
              c₀ * ((𝒜        x : ℝ) : ℂ)) c₁
          have ht2 := norm_add_le
            (((𝒜        x : ℝ) : ℂ) * cesaroSum s x -
              (-((m_s : ℂ) / 2) * ((𝒜        x : ℝ) : ℂ) ^ 2 + c₀ * ((𝒜        x : ℝ) : ℂ) + c₁))
            (c₀ * ((𝒜        x : ℝ) : ℂ))
          have hnorm_c0 : ‖c₀ * ((𝒜        x : ℝ) : ℂ)‖ = ‖c₀‖ * 𝒜        x := by
            rw [norm_mul, 𝒱                , 𝒬               , abs_of_pos hlog_pos]
          linarith [le_max_left B 0]
        rw [norm_mul, 𝒱                , 𝒬               , abs_of_pos hlog_pos] at h1
        have hdiv := (le_div_iff₀' hlog_pos).mpr h1
        have hstep : (max B 0 + ‖c₀‖ * 𝒜        x + ‖c₁‖) / 𝒜        x =
            ‖c₀‖ + (‖c₁‖ + max B 0) / 𝒜        x := by
          field_simp [hlog_pos.ne']; ring
        rw [hstep] at hdiv
        have hmon : (‖c₁‖ + max B 0) / 𝒜        x ≤ (‖c₁‖ + max B 0) / 𝒜        2 :=
          div_le_div_of_nonneg_left (by linarith [norm_nonneg c₁, le_max_right B 0])
            (𝒽            (by norm_num)) hlog_ge
        linarith
      -- Deduce cesaroSum s =Θ[atTop] Real.log
      set X₀ : ℝ := max 2 (𝒢        (4 * C_err / ((m_s : ℝ) / 2) + 1))
      refine ⟨?_, ?_⟩
      · -- Upper bound: cesaroSum s =O[atTop] Real.log
        rw [Asymptotics.isBigO_iff]
        refine ⟨(m_s : ℝ) / 2 + C_err / 𝒜        2, 𝓭.mpr                       ⟨2, fun x hx => ?_⟩⟩
        have hlog_pos : 0 < 𝒜        x := 𝒽            (by linarith)
        have hlog_ge : 𝒜        2 ≤ 𝒜        x := 𝓅               (by norm_num) hx
        have hmain : ‖-((m_s : ℂ) / 2) * ((𝒜        x : ℝ) : ℂ)‖ = ((m_s : ℝ) / 2) * 𝒜        x := by
          rw [norm_mul, norm_neg, norm_div, 𝔧                   , 𝓱                 ,
              𝒱                , 𝒬               , abs_of_pos hlog_pos]
        have htri := norm_le_norm_sub_add (cesaroSum s x) (-((m_s : ℂ) / 2) * ((𝒜        x : ℝ) : ℂ))
        rw [𝒬               , abs_of_pos hlog_pos]
        have hC_step : C_err ≤ (C_err / 𝒜        2) * 𝒜        x := by
          have hlog2_pos : 0 < 𝒜        2 := 𝒽            (by norm_num)
          calc C_err = (C_err / 𝒜        2) * 𝒜        2 := by field_simp [hlog2_pos.ne']
            _ ≤ (C_err / 𝒜        2) * 𝒜        x := by gcongr
        have hd := hdiff_le x hx
        linarith
      · -- Lower bound: Real.log =O[atTop] cesaroSum s
        rw [Asymptotics.isBigO_iff]
        refine ⟨4 / (m_s : ℝ), 𝓭.mpr                       ⟨X₀, fun x hx => ?_⟩⟩
        have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
        have hx_exp : 𝒢        (4 * C_err / ((m_s : ℝ) / 2) + 1) ≤ x :=
          le_trans (le_max_right _ _) hx
        have hlog_pos : 0 < 𝒜        x := 𝒽            (by linarith)
        have hlog_big : 4 * C_err / ((m_s : ℝ) / 2) + 1 ≤ 𝒜        x := by
          calc 4 * C_err / ((m_s : ℝ) / 2) + 1
              = 𝒜        (𝒢        (4 * C_err / ((m_s : ℝ) / 2) + 1)) := (𝖂            _).symm
            _ ≤ 𝒜        x := 𝓅               (𝓨            _) hx_exp
        have hCerr_le : C_err ≤ ((m_s : ℝ) / 4) * 𝒜        x := by
          have h1 : 4 * C_err ≤ ((m_s : ℝ) / 2) * 𝒜        x := by
            have := (div_le_iff₀ hm_Rpos).mp (by linarith : 4 * C_err / ((m_s : ℝ) / 2) ≤ 𝒜        x)
            linarith
          linarith
        have hmain : ‖-((m_s : ℂ) / 2) * ((𝒜        x : ℝ) : ℂ)‖ = ((m_s : ℝ) / 2) * 𝒜        x := by
          rw [norm_mul, norm_neg, norm_div, 𝔧                   , 𝓱                 ,
              𝒱                , 𝒬               , abs_of_pos hlog_pos]
        have hrev := norm_sub_norm_le (-((m_s : ℂ) / 2) * ((𝒜        x : ℝ) : ℂ)) (cesaroSum s x)
        rw [norm_sub_rev] at hrev
        have hd := hdiff_le x hx2
        have hces_ge : ((m_s : ℝ) / 4) * 𝒜        x ≤ ‖cesaroSum s x‖ := by linarith
        rw [𝒬               , abs_of_pos hlog_pos]
        have hm_posR : (0 : ℝ) < (m_s : ℝ) := by linarith
        calc 𝒜        x = (4 / (m_s : ℝ)) * (((m_s : ℝ) / 4) * 𝒜        x) := by
              field_simp [hm_posR.ne']
          _ ≤ (4 / (m_s : ℝ)) * ‖cesaroSum s x‖ := by gcongr


theorem main_proof :
    ∀ s : ℂ, s ≠ 1 → (∀ ρ : ℂ, IsNontrivialZero ρ → ρ.re ≤ s.re) →
      (riemannZeta s ≠ 0 →
        (fun x : ℝ => cesaroSum s x - (-deriv riemannZeta s / riemannZeta s - riemannZeta s))
          =O[atTop] (fun x : ℝ => (1 : ℝ) / 𝒜        x)) ∧
      (riemannZeta s = 0 →
        cesaroSum s =Θ[atTop] 𝒜       ) :=
  main_from_parts
    norm_riemannZeta₀_strip
    (fun h => one_half_le_re_of_ge_zeros (fun ρ h1 h2 h3 => h ρ ⟨h1, h2, h3⟩))
    (fun h1 h2 => riemannZeta₁_ne_zero_of_neg_one_lt_re_le_zero h1 h2)
    (fun h => riemannZeta₁_ne_zero_of_one_le_re h)
    analyticOrderAt_riemannZeta₁_ne_top
    (norm_logDeriv_zeta1_neg_quarter norm_riemannZeta₁_strip)
    (exists_good_horizontal_height norm_riemannZeta₁_strip)
    (summable_zero_inv_sq norm_riemannZeta₁_strip)
    (fun hc hy => perron_inv_sq hc hy)
    (fun hf => rectIntegral_eq_zero_of_differentiableOn hf)
    (fun hf1 hf2 hf3 hf4 hg1 hg2 hg3 hg4 => rectIntegral_add hf1 hf2 hf3 hf4 hg1 hg2 hg3 hg4)
    rectIntegral_const_mul
    (fun hk ha hb hc hd => by
      simp_rw [inv_pow]
      exact rectIntegral_inv_pow_eq_zero hk
        (fun x _ h => by have := congr_arg 𝓺          h; simp at this; linarith)
        (fun x _ h => by have := congr_arg 𝓺          h; simp at this; linarith)
        (fun y _ h => by have := congr_arg 𝒳          h; simp at this; linarith)
        (fun y _ h => by have := congr_arg 𝒳          h; simp at this; linarith))
    (fun ha hb hc hd => rectIntegral_inv_sub ha hb hc hd)

end Part5

end OMA.P_mo_182088

theorem OMA.solution : type_of% @OMA.S_mo_182088.main :=
  OMA.P_mo_182088.main_proof
