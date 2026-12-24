import OMAStatements.S_mo_412961
open Complex renaming exp → 𝒞,continuous_ofReal → 𝒥,norm_exp_ofReal_mul_I → 𝒯,continuous_exp → 𝒲,norm_real → 𝒳,ofRealCLM → 𝓅,ofReal_sum → 𝓗,exp_add → 𝓯,ofReal_zero → 𝔈,ofReal_exp → 𝔍,ofReal_cos → 𝔎,ofReal_re → 𝔏,exp_zero → 𝔔,cos → 𝔚,sub_re → 𝔰,reCLM → 𝔱,ofReal_sub → 𝔲,ofReal_pow → 𝔳,ofReal_one → 𝔴,ofReal_neg → 𝔵,ofReal_mul → 𝔶,ofReal_injective → 𝔷,ofReal_cpow → 𝔸,norm_I → 𝔹,exp_sum → 𝔾,exp_int_mul_two_pi_mul_I → 𝕀,abs_re_le_norm → 𝕁
open ENNReal renaming ofReal → 𝒬,ofReal_rpow_of_nonneg → 𝓎,ofReal_le_ofReal → 𝓖,ofReal_eq_zero → 𝓚,toReal_ofReal → 𝓠,ofReal_ne_top → 𝓢,zero_rpow_of_pos → 𝓩,ofReal_mul → 𝓶,lintegral_mul_le_Lp_mul_Lq → 𝓷,toReal_nonneg → 𝔂,rpow_le_rpow → 𝔄,rpow_mul → 𝔓,rpow_lt_top_of_nonneg → 𝔬,one_rpow → 𝔭,ofReal_toReal → 𝔮,ofReal_le_ofReal_iff → 𝔯
open Filter renaming Tendsto → 𝓃,atTop → 𝓛,atBot → 𝓮,tendsto_atTop_atTop → 𝕛,tendsto_atBot_atTop → 𝕝
open Filter.Eventually renaming of_forall → 𝒦
open Finset renaming range → 𝒜,univ → 𝒰,mem_filter → 𝒱,sum_congr → 𝒴,mul_sum → 𝒶,sum_le_sum → 𝒹,mem_univ → 𝓀,sum_nonneg → 𝓒,sum_le_sum_of_subset_of_nonneg → 𝓓,sum_filter_add_sum_filter_not → 𝓔,sum_mul → 𝓦,mem_range → 𝓬,sum_sub_distrib → 𝓰,sum_add_distrib → 𝓱,card_filter_le → 𝔃,disjoint_left → 𝔇,sum_insert → 𝔒,sum_singleton → 𝕃,sum_range_succ' → 𝕄,sum_image → 𝕆,sum_fiberwise_of_maps_to → 𝕊,sum_empty → 𝕌,sum_const → 𝕍,sum_boole → 𝕎,mem_union → 𝕏,mem_singleton → 𝕐,mem_image → 𝕒,mem_biUnion → 𝕓,induction_on → 𝕔,filter_subset → 𝕕,card_univ → 𝕖,card_union_of_disjoint → 𝕗,card_range → 𝕘,card_le_card → 𝕙,card_biUnion → 𝕚
open Fintype renaming card → 𝒿,card_fin → 𝓪,equivFinOfCardEq → 𝓽,equivOfCardEq → 𝔁,card_congr → 𝔊,card_coe → 𝔑,sum_prod_type → 𝔤,sum_pow → 𝔥,sum_bool → 𝔦,card_subtype → 𝔧,card_prod → 𝔨,card_perm → 𝔩,card_le_of_injective → 𝔪,card_fun → 𝔫
open Function renaming uncurry → 𝒸,comp_apply → 𝓌,onFun → 𝔢,Injective → 𝔣
open MeasureTheory renaming integral_integral_swap → 𝒾
open Nat renaming ceil → 𝓴,cast_nonneg → 𝓼,cast_pow → 𝔉,le_ceil → 𝔡
open Real renaming exp → 𝒩,norm_eq_abs → 𝒪,rpow_nonneg → 𝒵,cos → 𝒷,rpow_natCast → 𝒻,rpow_le_rpow → 𝒽,rpow_one → 𝓁,continuous_exp → 𝓂,exp_le_one_iff → 𝓆,rpow_mul → 𝓇,rpow_lt_one_of_one_lt_of_neg → 𝓈,dist_eq → 𝓉,rpow_pos_of_pos → 𝓊,rpow_le_rpow_of_exponent_le → 𝓋,rpow_add → 𝓍,exp_pos → 𝓐,one_rpow → 𝓑,rpow_neg → 𝓘,pi_pos → 𝓙,rpow_le_rpow_of_exponent_ge' → 𝓜,continuous_cos → 𝓣,add_one_le_exp → 𝓥,sqrt → 𝓧,volume_real_Icc_of_le → 𝓨,mul_rpow → 𝓫,neg_one_le_cos → 𝓸,div_rpow → 𝓹,exp_le_exp → 𝓺,cos_le_one → 𝓻,rpow_two → 𝓾,inv_rpow → 𝓿,holderConjugate_iff → 𝔀,fourierChar_apply → 𝔅,abs_cos_le_one → 𝔐,rpow_le_one → 𝔖,one_le_rpow → 𝔗,zero_rpow → 𝔙,exp_neg → 𝔜,volume_Icc → 𝕞,sqrt_sq → 𝕟,sqrt_eq_rpow → 𝕠,sin → 𝕡,rpow_zero → 𝕢,rpow_neg_one → 𝕣,rpow_le_rpow_of_nonpos → 𝕤,one_lt_rpow → 𝕥,fourier_real_eq → 𝕦,fourierInv_eq → 𝕧,exp_nat_mul → 𝕨,exp_lt_one_iff → 𝕩,exp_add → 𝕪,enorm_eq_ofReal → 𝕫,cos_neg → 𝕬,abs_sin_le_one → 𝕭,abs_cos_sub_cos_le → 𝕮
open Set renaming Ioc_union_Ioi_eq_Ioi → 𝓭,indicator_of_notMem → 𝓲,indicator_of_mem → 𝓵,uIcc → 𝔛,mem_Ioc → 𝔞,mem_Icc → 𝔟


namespace OMA.P_mo_412961

open MeasureTheory OMA.S_mo_412961
open scoped ContDiff FourierTransform

/-! ### Section 1: Elementary 1D Fourier & Schwartz Helpers -/

private lemma fourier_apply_eq (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = ∫ x : ℝ, 𝒞           (-((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) * f x := by
  rw [𝕦                   ]
  congr 1; ext x
  rw [Circle.smul_def, 𝔅                     ]
  simp only [smul_eq_mul, mul_neg, 𝔵                 , neg_mul]

private lemma fourierInv_apply_eq (f : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ f x = ∫ ξ : ℝ, 𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) * f ξ := by
  rw [𝕧                 ]
  congr 1; ext ξ
  rw [Circle.smul_def, 𝔅                     , RCLike.inner_apply, conj_trivial]
  simp only [smul_eq_mul, mul_comm x ξ]

private lemma fourier_even {f : ℝ → ℂ} (heven : ∀ x : ℝ, f (-x) = f x) (ξ : ℝ) :
    𝓕 f (-ξ) = 𝓕 f ξ := by
  rw [fourier_apply_eq, fourier_apply_eq]
  have h1 : ∫ x : ℝ, 𝒞           (-((2 * Real.pi * (x * -ξ) : ℝ) : ℂ) * Complex.I) * f x =
      ∫ x : ℝ, 𝒞           (-((2 * Real.pi * (-x * -ξ) : ℝ) : ℂ) * Complex.I) * f (-x) :=
    (integral_neg_eq_self (fun x : ℝ =>
      𝒞           (-((2 * Real.pi * (x * -ξ) : ℝ) : ℂ) * Complex.I) * f x) volume).symm
  rw [h1]
  congr 1; ext x
  rw [heven x, neg_mul_neg]

private lemma fourier_odd_zero {f : ℝ → ℂ} (hodd : ∀ x : ℝ, f (-x) = -f x) :
    𝓕 f 0 = 0 := by
  rw [fourier_apply_eq]
  simp only [mul_zero, 𝔈                  , neg_zero, zero_mul, 𝔔               , one_mul]
  have h1 : ∫ x : ℝ, f x = ∫ x : ℝ, f (-x) := (integral_neg_eq_self f volume).symm
  have h2 : ∫ x : ℝ, f (-x) = -(∫ x : ℝ, f x) := by
    simp_rw [hodd, integral_neg]
  have h3 : ∫ x : ℝ, f x = -(∫ x : ℝ, f x) := h1.trans h2
  have h4 : (2 : ℂ) * ∫ x : ℝ, f x = 0 := by linear_combination h3
  exact (mul_eq_zero.mp h4).resolve_left (by norm_num)

private lemma fourier_mul_cos {g : ℝ → ℂ} (hg : Integrable g volume) (freq ξ : ℝ) :
    𝓕 (fun x => g x * ((𝒷        (2 * Real.pi * freq * x) : ℝ) : ℂ)) ξ =
      (1 / 2 : ℂ) * (𝓕 g (ξ - freq) + 𝓕 g (ξ + freq)) := by
  rw [fourier_apply_eq, fourier_apply_eq, fourier_apply_eq]
  have hcos : ∀ x : ℝ, ((𝒷        (2 * Real.pi * freq * x) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (𝒞           (((2 * Real.pi * (x * freq) : ℝ) : ℂ) * Complex.I) +
        𝒞           (-((2 * Real.pi * (x * freq) : ℝ) : ℂ) * Complex.I)) := by
    intro x
    rw [𝔎                 , 𝔚          ]
    have h1 : ((2 * Real.pi * freq * x : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * (x * freq) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : -((2 * Real.pi * freq * x : ℝ) : ℂ) * Complex.I =
        -((2 * Real.pi * (x * freq) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, h2]; ring
  have hpt : ∀ x : ℝ,
      𝒞           (-((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) *
        (g x * ((𝒷        (2 * Real.pi * freq * x) : ℝ) : ℂ)) =
      (1 / 2 : ℂ) *
        (𝒞           (-((2 * Real.pi * (x * (ξ - freq)) : ℝ) : ℂ) * Complex.I) * g x +
         𝒞           (-((2 * Real.pi * (x * (ξ + freq)) : ℝ) : ℂ) * Complex.I) * g x) := by
    intro x
    rw [hcos x]
    have h1 : 𝒞           (-((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) *
        𝒞           (((2 * Real.pi * (x * freq) : ℝ) : ℂ) * Complex.I) =
        𝒞           (-((2 * Real.pi * (x * (ξ - freq)) : ℝ) : ℂ) * Complex.I) := by
      rw [← 𝓯              ]; congr 1; push_cast; ring
    have h2 : 𝒞           (-((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) *
        𝒞           (-((2 * Real.pi * (x * freq) : ℝ) : ℂ) * Complex.I) =
        𝒞           (-((2 * Real.pi * (x * (ξ + freq)) : ℝ) : ℂ) * Complex.I) := by
      rw [← 𝓯              ]; congr 1; push_cast; ring
    calc 𝒞           (-((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) *
            (g x * ((1 / 2 : ℂ) * (𝒞           (((2 * Real.pi * (x * freq) : ℝ) : ℂ) * Complex.I) +
              𝒞           (-((2 * Real.pi * (x * freq) : ℝ) : ℂ) * Complex.I))))
        = (1 / 2 : ℂ) * ((𝒞           (-((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) *
              𝒞           (((2 * Real.pi * (x * freq) : ℝ) : ℂ) * Complex.I)) * g x +
            (𝒞           (-((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) *
              𝒞           (-((2 * Real.pi * (x * freq) : ℝ) : ℂ) * Complex.I)) * g x) := by ring
      _ = _ := by rw [h1, h2]
  simp_rw [hpt, integral_const_mul]
  have hint : ∀ c : ℝ, Integrable (fun x : ℝ =>
      𝒞           (-((2 * Real.pi * (x * c) : ℝ) : ℂ) * Complex.I) * g x) volume := by
    intro c
    refine hg.norm.mono' ?_ (𝒦                           fun x => ?_)
    · exact (𝒲.comp                      (((𝒥.comp                         (continuous_const.mul (continuous_id.mul continuous_const))).neg).mul continuous_const)).aestronglyMeasurable.mul
        hg.aestronglyMeasurable
    · rw [norm_mul, show -((2 * Real.pi * (x * c) : ℝ) : ℂ) * Complex.I =
        ((-(2 * Real.pi * (x * c)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        𝒯                            , one_mul]
  rw [integral_add (hint (ξ - freq)) (hint (ξ + freq))]

private lemma schwartz_decay_inv_sq_sq (f : SchwartzMap ℝ ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, ‖f ξ‖ ≤ C / (1 + ξ ^ 2) ^ 2 := by
  obtain ⟨C0, hC0⟩ := f.decay' 0 0
  obtain ⟨C4, hC4⟩ := f.decay' 4 0
  refine ⟨2 * (max C0 0 + max C4 0), by positivity, fun ξ => ?_⟩
  have h0 : ‖f ξ‖ ≤ max C0 0 := by
    have := hC0 ξ
    simp only [pow_zero, one_mul, iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_map,
      𝓌                  ] at this
    exact this.trans (le_max_left _ _)
  have h4 : ξ ^ 4 * ‖f ξ‖ ≤ max C4 0 := by
    have := hC4 ξ
    simp only [𝒪               , iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_map,
      𝓌                  ] at this
    have habs : |ξ| ^ 4 = ξ ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [habs] at this
    exact this.trans (le_max_left _ _)
  have hden : 0 < (1 + ξ ^ 2) ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hineq : (1 + ξ ^ 2) ^ 2 ≤ 2 * (1 + ξ ^ 4) := by nlinarith [sq_nonneg (1 - ξ ^ 2)]
  calc ‖f ξ‖ * (1 + ξ ^ 2) ^ 2 ≤ ‖f ξ‖ * (2 * (1 + ξ ^ 4)) :=
        mul_le_mul_of_nonneg_left hineq (norm_nonneg _)
    _ = 2 * (‖f ξ‖ + ξ ^ 4 * ‖f ξ‖) := by ring
    _ ≤ 2 * (max C0 0 + max C4 0) := by linarith

private lemma schwartz_fourier_decay (f : SchwartzMap ℝ ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, ‖𝓕 (⇑f) ξ‖ ≤ C / (1 + ξ ^ 2) ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := schwartz_decay_inv_sq_sq (𝓕 f)
  refine ⟨C, hC, fun ξ => ?_⟩
  have hcoe : 𝓕 (⇑f) ξ = (𝓕 f) ξ := by rw [← SchwartzMap.fourier_coe]
  rw [hcoe]
  exact hbd ξ

private lemma integrable_rpow_mul_schwartz_fourier (f : SchwartzMap ℝ ℂ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs2 : s ≤ 2) :
    Integrable (fun ξ : ℝ => ((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑f) ξ) volume := by
  obtain ⟨C, hC, hbd⟩ := schwartz_fourier_decay f
  have hcont : Continuous (fun ξ : ℝ => ((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑f) ξ) := by
    have h1 : Continuous (fun ξ : ℝ => |ξ| ^ s) :=
      continuous_abs.rpow_const fun _ => Or.inr hs0
    have h2 : Continuous (𝓕 (⇑f)) := by
      rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).continuous
    exact (𝒥.comp                         h1).mul h2
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (𝒦                           fun ξ => ?_)
  rw [norm_mul, 𝒳                , 𝒪               , abs_of_nonneg (𝒵                (abs_nonneg _) _)]
  have hpow_le : |ξ| ^ s ≤ 1 + ξ ^ 2 := by
    by_cases h1 : |ξ| ≤ 1
    · calc |ξ| ^ s ≤ 1 ^ s := 𝒽                 (abs_nonneg _) h1 hs0
        _ = 1 := 𝓑             s
        _ ≤ 1 + ξ ^ 2 := by nlinarith [sq_nonneg ξ]
    · push Not at h1
      calc |ξ| ^ s ≤ |ξ| ^ (2 : ℝ) := 𝓋                                h1.le hs2
        _ = ξ ^ 2 := by rw [𝓾            , sq_abs]
        _ ≤ 1 + ξ ^ 2 := by linarith
  have hpos : 0 < 1 + ξ ^ 2 := by positivity
  calc |ξ| ^ s * ‖𝓕 (⇑f) ξ‖ ≤ (1 + ξ ^ 2) * (C / (1 + ξ ^ 2) ^ 2) :=
        mul_le_mul hpow_le (hbd ξ) (norm_nonneg _) hpos.le
    _ = C * (1 + ξ ^ 2)⁻¹ := by field_simp [hpos.ne']

private lemma plancherel_schwartz_even (f g : SchwartzMap ℝ ℂ)
    (hg_even : ∀ x : ℝ, g (-x) = g x) :
    ∫ ξ : ℝ, 𝓕 (⇑f) ξ * 𝓕 (⇑g) ξ = ∫ x : ℝ, f x * g x := by
  have hf_int : Integrable (⇑f) volume := f.integrable
  have hfg_int : Integrable (𝓕 (⇑g)) volume := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 g).integrable
  have hjoint : Integrable (𝒸                fun (ξ x : ℝ) =>
      𝒞           (-((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) * f x * 𝓕 (⇑g) ξ)
      (volume.prod volume) := by
    have hcont : Continuous (𝒸                fun (ξ x : ℝ) =>
        𝒞           (-((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) * f x * 𝓕 (⇑g) ξ) := by
      have h1 : Continuous (fun p : ℝ × ℝ =>
          𝒞           (-((2 * Real.pi * (p.2 * p.1) : ℝ) : ℂ) * Complex.I)) :=
        𝒲.comp                     
          ((𝒥.comp                         (continuous_const.mul (continuous_snd.mul continuous_fst))).neg.mul
            continuous_const)
      have h2 : Continuous (fun p : ℝ × ℝ => f p.2) := f.continuous.comp continuous_snd
      have h3 : Continuous (fun p : ℝ × ℝ => 𝓕 (⇑g) p.1) := by
        rw [← SchwartzMap.fourier_coe]; exact (𝓕 g).continuous.comp continuous_fst
      exact (h1.mul h2).mul h3
    refine (hfg_int.norm.mul_prod hf_int.norm).mono' hcont.aestronglyMeasurable
      (𝒦                           fun p => ?_)
    dsimp [𝒸               ]
    rw [norm_mul, norm_mul, show -((2 * Real.pi * (p.2 * p.1) : ℝ) : ℂ) * Complex.I =
      ((-(2 * Real.pi * (p.2 * p.1)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      𝒯                            , one_mul, mul_comm]
  calc ∫ ξ : ℝ, 𝓕 (⇑f) ξ * 𝓕 (⇑g) ξ
      = ∫ ξ : ℝ, ∫ x : ℝ,
          𝒞           (-((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) * f x * 𝓕 (⇑g) ξ := by
        congr 1; ext ξ
        rw [fourier_apply_eq, ← integral_mul_const]
    _ = ∫ x : ℝ, ∫ ξ : ℝ,
          𝒞           (-((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) * f x * 𝓕 (⇑g) ξ :=
        𝒾                                    hjoint
    _ = ∫ x : ℝ, f x * g x := by
        congr 1; ext x
        have hpull : (fun ξ : ℝ =>
            𝒞           (-((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) * f x * 𝓕 (⇑g) ξ) =
            fun ξ : ℝ => f x * (𝒞           (-((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) * 𝓕 (⇑g) ξ) := by
          ext ξ; ring
        rw [hpull, integral_const_mul]
        congr 1
        have hneg : ∫ ξ : ℝ, 𝒞           (-((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) * 𝓕 (⇑g) ξ =
            ∫ ξ : ℝ, 𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) * 𝓕 (⇑g) ξ := by
          rw [← integral_neg_eq_self (fun ξ : ℝ =>
            𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) * 𝓕 (⇑g) ξ) volume]
          congr 1; ext ξ
          rw [fourier_even hg_even]
          congr 2; push_cast; ring
        rw [hneg, ← fourierInv_apply_eq, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
          FourierPair.fourierInv_fourier_eq]

private lemma integral_rieszDeriv_mul (f ψ : SchwartzMap ℝ ℂ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (hψ_even : ∀ x : ℝ, ψ (-x) = ψ x) :
    ∫ x : ℝ, rieszDeriv s (⇑f) x * ψ x =
      ∫ ξ : ℝ, ((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑f) ξ * 𝓕 (⇑ψ) ξ := by
  have h1 := integrable_rpow_mul_schwartz_fourier f hs0 hs2
  have h2 : Integrable (⇑ψ) volume := ψ.integrable
  have hjoint : Integrable (𝒸                fun (x ξ : ℝ) =>
      𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
        (((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑f) ξ) * ψ x) (volume.prod volume) := by
    have hcont : Continuous (𝒸                fun (x ξ : ℝ) =>
        𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
          (((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑f) ξ) * ψ x) := by
      have hc1 : Continuous (fun p : ℝ × ℝ =>
          𝒞           (((2 * Real.pi * (p.2 * p.1) : ℝ) : ℂ) * Complex.I)) :=
        𝒲.comp                     
          ((𝒥.comp                         (continuous_const.mul (continuous_snd.mul continuous_fst))).mul
            continuous_const)
      have hc2 : Continuous (fun p : ℝ × ℝ => ((|p.2| ^ s : ℝ) : ℂ) * 𝓕 (⇑f) p.2) := by
        have ha : Continuous (fun p : ℝ × ℝ => ((|p.2| ^ s : ℝ) : ℂ)) :=
          𝒥.comp                         ((continuous_abs.comp continuous_snd).rpow_const fun _ => Or.inr hs0)
        have hb : Continuous (fun p : ℝ × ℝ => 𝓕 (⇑f) p.2) := by
          rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).continuous.comp continuous_snd
        exact ha.mul hb
      exact (hc1.mul hc2).mul (ψ.continuous.comp continuous_fst)
    refine (h2.norm.mul_prod h1.norm).mono' hcont.aestronglyMeasurable
      (𝒦                           fun p => ?_)
    dsimp [𝒸               ]
    rw [norm_mul, norm_mul, 𝒯                            , one_mul, mul_comm]
  calc ∫ x : ℝ, rieszDeriv s (⇑f) x * ψ x
      = ∫ x : ℝ, ∫ ξ : ℝ,
          𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
            (((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑f) ξ) * ψ x := by
        congr 1; ext x
        rw [rieszDeriv, fourierInv_apply_eq, ← integral_mul_const]
    _ = ∫ ξ : ℝ, ∫ x : ℝ,
          𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
            (((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑f) ξ) * ψ x :=
        𝒾                                    hjoint
    _ = ∫ ξ : ℝ, ((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑f) ξ * 𝓕 (⇑ψ) ξ := by
        congr 1; ext ξ
        have hpull : (fun x : ℝ =>
            𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
              (((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑f) ξ) * ψ x) =
            fun x : ℝ => (((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑f) ξ) *
              (𝒞           (-((2 * Real.pi * (x * -ξ) : ℝ) : ℂ) * Complex.I) * ψ x) := by
          ext x
          have he : ((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I =
              -((2 * Real.pi * (x * -ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [he]; ring
        rw [hpull, integral_const_mul, ← fourier_apply_eq, fourier_even hψ_even]

private lemma integral_rieszDeriv_symm (f ψ : SchwartzMap ℝ ℂ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (hψ_even : ∀ x : ℝ, ψ (-x) = ψ x) :
    ∫ x : ℝ, rieszDeriv s (⇑f) x * ψ x = ∫ x : ℝ, f x * rieszDeriv s (⇑ψ) x := by
  rw [integral_rieszDeriv_mul f ψ hs0 hs2 hψ_even]
  have h1 := integrable_rpow_mul_schwartz_fourier ψ hs0 hs2
  have h2 : Integrable (⇑f) volume := f.integrable
  have hjoint : Integrable (𝒸                fun (x ξ : ℝ) =>
      f x * (𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
        (((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑ψ) ξ))) (volume.prod volume) := by
    have hcont : Continuous (𝒸                fun (x ξ : ℝ) =>
        f x * (𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
          (((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑ψ) ξ))) := by
      have hc1 : Continuous (fun p : ℝ × ℝ =>
          𝒞           (((2 * Real.pi * (p.2 * p.1) : ℝ) : ℂ) * Complex.I)) :=
        𝒲.comp                     
          ((𝒥.comp                         (continuous_const.mul (continuous_snd.mul continuous_fst))).mul
            continuous_const)
      have hc2 : Continuous (fun p : ℝ × ℝ => ((|p.2| ^ s : ℝ) : ℂ) * 𝓕 (⇑ψ) p.2) := by
        have ha : Continuous (fun p : ℝ × ℝ => ((|p.2| ^ s : ℝ) : ℂ)) :=
          𝒥.comp                         ((continuous_abs.comp continuous_snd).rpow_const fun _ => Or.inr hs0)
        have hb : Continuous (fun p : ℝ × ℝ => 𝓕 (⇑ψ) p.2) := by
          rw [← SchwartzMap.fourier_coe]; exact (𝓕 ψ).continuous.comp continuous_snd
        exact ha.mul hb
      exact (f.continuous.comp continuous_fst).mul (hc1.mul hc2)
    refine (h2.norm.mul_prod h1.norm).mono' hcont.aestronglyMeasurable
      (𝒦                           fun p => ?_)
    dsimp [𝒸               ]
    rw [norm_mul, norm_mul, 𝒯                            , one_mul]
  symm
  calc ∫ x : ℝ, f x * rieszDeriv s (⇑ψ) x
      = ∫ x : ℝ, ∫ ξ : ℝ,
          f x * (𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
            (((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑ψ) ξ)) := by
        congr 1; ext x
        rw [rieszDeriv, fourierInv_apply_eq, ← integral_const_mul]
    _ = ∫ ξ : ℝ, ∫ x : ℝ,
          f x * (𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
            (((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑ψ) ξ)) :=
        𝒾                                    hjoint
    _ = ∫ ξ : ℝ, ((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑f) ξ * 𝓕 (⇑ψ) ξ := by
        have hstep : ∀ ξ : ℝ,
            ∫ x : ℝ, f x * (𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
              (((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑ψ) ξ)) =
            ((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑f) (-ξ) * 𝓕 (⇑ψ) ξ := by
          intro ξ
          have hpull : (fun x : ℝ =>
              f x * (𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
                (((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑ψ) ξ))) =
              fun x : ℝ => (((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑ψ) ξ) *
                (𝒞           (-((2 * Real.pi * (x * -ξ) : ℝ) : ℂ) * Complex.I) * f x) := by
            ext x
            have he : ((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I =
                -((2 * Real.pi * (x * -ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [he]; ring
          rw [hpull, integral_const_mul, ← fourier_apply_eq]
          ring
        simp_rw [hstep]
        rw [← integral_neg_eq_self (fun ξ : ℝ => ((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑f) ξ * 𝓕 (⇑ψ) ξ) volume]
        congr 1; ext ξ
        rw [abs_neg, fourier_even hψ_even]

/-! ### Section 2: Fixed Odd Smooth Bump `u₀` and Finiteness of `‖D_x^1 u₀‖_{L^q}` -/

private noncomputable def χBump : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩

private noncomputable def u₀ (x : ℝ) : ℂ := ((x * χBump x : ℝ) : ℂ)

private lemma u₀_contDiff : ContDiff ℝ ∞ u₀ := by
  have hr : ContDiff ℝ ∞ (fun x : ℝ => x * χBump x) := contDiff_id.mul χBump.contDiff
  exact 𝓅.contDiff.comp                 hr

private lemma u₀_hasCompactSupport : HasCompactSupport u₀ := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-3 : ℝ)) (b := 3)) ?_
  intro x hx
  have hχ : χBump x ≠ 0 := by
    intro h0; apply hx; simp [u₀, h0]
  have hmem : x ∈ Metric.ball (0 : ℝ) 3 := by
    change x ∈ Metric.ball (0 : ℝ) χBump.rOut
    rw [← χBump.support_eq]; exact hχ
  rw [Metric.mem_ball, 𝓉           , sub_zero, abs_lt] at hmem
  exact ⟨hmem.1.le, hmem.2.le⟩

private lemma u₀_eq_of_abs_le_two {x : ℝ} (hx : |x| ≤ 2) : u₀ x = (x : ℂ) := by
  have h1 : χBump x = 1 := χBump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, 𝓉           , sub_zero]; exact hx)
  simp [u₀, h1]

private lemma u₀_odd (x : ℝ) : u₀ (-x) = -u₀ x := by
  have heven : χBump (-x) = χBump x := by
    simpa using χBump.neg x
  simp [u₀, heven]

private lemma u₀_schwartz_exists : ∃ S : SchwartzMap ℝ ℂ, ⇑S = u₀ :=
  ⟨u₀_hasCompactSupport.toSchwartzMap u₀_contDiff, rfl⟩

private lemma ibp_exp_Ioi {g g' : ℝ → ℂ} {c : ℂ} (hc : ∃ a : ℝ, c = (a : ℂ) * Complex.I)
    (hg0 : g 0 = 0)
    (hderiv : ∀ ξ : ℝ, HasDerivAt g (g' ξ) ξ)
    (htop : 𝓃              g 𝓛            (nhds 0))
    (hg_int : Integrable g volume) (hg'_int : Integrable g' volume) :
    c * ∫ ξ : ℝ in Set.Ioi 0, 𝒞           (c * (ξ : ℂ)) * g ξ =
      -(∫ ξ : ℝ in Set.Ioi 0, 𝒞           (c * (ξ : ℂ)) * g' ξ) := by
  obtain ⟨a, rfl⟩ := hc
  have hnorm_exp : ∀ ξ : ℝ, ‖𝒞           (((a : ℂ) * Complex.I) * (ξ : ℂ))‖ = 1 := fun ξ => by
    have h1 : ((a : ℂ) * Complex.I) * (ξ : ℂ) = ((a * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, 𝒯                            ]
  have hexp_deriv : ∀ ξ : ℝ, HasDerivAt (fun t : ℝ => 𝒞           (((a : ℂ) * Complex.I) * (t : ℂ)))
      (((a : ℂ) * Complex.I) * 𝒞           (((a : ℂ) * Complex.I) * (ξ : ℂ))) ξ := by
    intro ξ
    have hlin : HasDerivAt (fun t : ℝ => ((a : ℂ) * Complex.I) * (t : ℂ)) ((a : ℂ) * Complex.I) ξ := by
      simpa using ((hasDerivAt_id ξ).ofReal_comp).const_mul ((a : ℂ) * Complex.I)
    simpa [mul_comm] using hlin.cexp
  have hprod_deriv : ∀ ξ : ℝ, HasDerivAt (fun t : ℝ => 𝒞           (((a : ℂ) * Complex.I) * (t : ℂ)) * g t)
      (((a : ℂ) * Complex.I) * 𝒞           (((a : ℂ) * Complex.I) * (ξ : ℂ)) * g ξ +
        𝒞           (((a : ℂ) * Complex.I) * (ξ : ℂ)) * g' ξ) ξ :=
    fun ξ => (hexp_deriv ξ).fun_mul (hderiv ξ)
  have hint1 : Integrable (fun ξ : ℝ => ((a : ℂ) * Complex.I) * 𝒞           (((a : ℂ) * Complex.I) * (ξ : ℂ)) * g ξ) volume := by
    refine (hg_int.norm.const_mul ‖(a : ℂ) * Complex.I‖).mono' ?_ (𝒦                           fun ξ => ?_)
    · have hc1 : Continuous (fun ξ : ℝ => ((a : ℂ) * Complex.I) * 𝒞           (((a : ℂ) * Complex.I) * (ξ : ℂ))) :=
        continuous_const.mul (𝒲.comp                      (continuous_const.mul 𝒥                        ))
      exact hc1.aestronglyMeasurable.mul hg_int.aestronglyMeasurable
    · rw [norm_mul, norm_mul, hnorm_exp, mul_one]
  have hint2 : Integrable (fun ξ : ℝ => 𝒞           (((a : ℂ) * Complex.I) * (ξ : ℂ)) * g' ξ) volume := by
    refine hg'_int.norm.mono' ?_ (𝒦                           fun ξ => ?_)
    · have hc1 : Continuous (fun ξ : ℝ => 𝒞           (((a : ℂ) * Complex.I) * (ξ : ℂ))) :=
        𝒲.comp                      (continuous_const.mul 𝒥                        )
      exact hc1.aestronglyMeasurable.mul hg'_int.aestronglyMeasurable
    · rw [norm_mul, hnorm_exp, one_mul]
  have hprod_top : 𝓃              (fun t : ℝ => 𝒞           (((a : ℂ) * Complex.I) * (t : ℂ)) * g t)
      𝓛            (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hgn : 𝓃              (fun t : ℝ => ‖g t‖) 𝓛            (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp htop
    simpa [norm_mul, hnorm_exp] using hgn
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := (0 : ℂ))
    (hprod_deriv 0).continuousAt.continuousWithinAt
    (fun ξ _ => hprod_deriv ξ)
    (hint1.add hint2).integrableOn
    hprod_top
  rw [hg0, mul_zero, sub_self, integral_add hint1.integrableOn hint2.integrableOn] at hftc
  have hpull : ∫ ξ : ℝ in Set.Ioi 0, ((a : ℂ) * Complex.I) * 𝒞           (((a : ℂ) * Complex.I) * (ξ : ℂ)) * g ξ =
      ((a : ℂ) * Complex.I) * ∫ ξ : ℝ in Set.Ioi 0, 𝒞           (((a : ℂ) * Complex.I) * (ξ : ℂ)) * g ξ := by
    rw [← integral_const_mul]; congr 1; ext ξ; ring
  rw [hpull] at hftc
  exact eq_neg_of_add_eq_zero_left hftc

private lemma ibp_exp_Iic {g g' : ℝ → ℂ} {c : ℂ} (hc : ∃ a : ℝ, c = (a : ℂ) * Complex.I)
    (hg0 : g 0 = 0)
    (hderiv : ∀ ξ : ℝ, HasDerivAt g (g' ξ) ξ)
    (hbot : 𝓃              g 𝓮            (nhds 0))
    (hg_int : Integrable g volume) (hg'_int : Integrable g' volume) :
    c * ∫ ξ : ℝ in Set.Iic 0, 𝒞           (c * (ξ : ℂ)) * g ξ =
      -(∫ ξ : ℝ in Set.Iic 0, 𝒞           (c * (ξ : ℂ)) * g' ξ) := by
  obtain ⟨a, rfl⟩ := hc
  have hnorm_exp : ∀ ξ : ℝ, ‖𝒞           (((a : ℂ) * Complex.I) * (ξ : ℂ))‖ = 1 := fun ξ => by
    have h1 : ((a : ℂ) * Complex.I) * (ξ : ℂ) = ((a * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, 𝒯                            ]
  have hexp_deriv : ∀ ξ : ℝ, HasDerivAt (fun t : ℝ => 𝒞           (((a : ℂ) * Complex.I) * (t : ℂ)))
      (((a : ℂ) * Complex.I) * 𝒞           (((a : ℂ) * Complex.I) * (ξ : ℂ))) ξ := by
    intro ξ
    have hlin : HasDerivAt (fun t : ℝ => ((a : ℂ) * Complex.I) * (t : ℂ)) ((a : ℂ) * Complex.I) ξ := by
      simpa using ((hasDerivAt_id ξ).ofReal_comp).const_mul ((a : ℂ) * Complex.I)
    simpa [mul_comm] using hlin.cexp
  have hprod_deriv : ∀ ξ : ℝ, HasDerivAt (fun t : ℝ => 𝒞           (((a : ℂ) * Complex.I) * (t : ℂ)) * g t)
      (((a : ℂ) * Complex.I) * 𝒞           (((a : ℂ) * Complex.I) * (ξ : ℂ)) * g ξ +
        𝒞           (((a : ℂ) * Complex.I) * (ξ : ℂ)) * g' ξ) ξ :=
    fun ξ => (hexp_deriv ξ).fun_mul (hderiv ξ)
  have hint1 : Integrable (fun ξ : ℝ => ((a : ℂ) * Complex.I) * 𝒞           (((a : ℂ) * Complex.I) * (ξ : ℂ)) * g ξ) volume := by
    refine (hg_int.norm.const_mul ‖(a : ℂ) * Complex.I‖).mono' ?_ (𝒦                           fun ξ => ?_)
    · have hc1 : Continuous (fun ξ : ℝ => ((a : ℂ) * Complex.I) * 𝒞           (((a : ℂ) * Complex.I) * (ξ : ℂ))) :=
        continuous_const.mul (𝒲.comp                      (continuous_const.mul 𝒥                        ))
      exact hc1.aestronglyMeasurable.mul hg_int.aestronglyMeasurable
    · rw [norm_mul, norm_mul, hnorm_exp, mul_one]
  have hint2 : Integrable (fun ξ : ℝ => 𝒞           (((a : ℂ) * Complex.I) * (ξ : ℂ)) * g' ξ) volume := by
    refine hg'_int.norm.mono' ?_ (𝒦                           fun ξ => ?_)
    · have hc1 : Continuous (fun ξ : ℝ => 𝒞           (((a : ℂ) * Complex.I) * (ξ : ℂ))) :=
        𝒲.comp                      (continuous_const.mul 𝒥                        )
      exact hc1.aestronglyMeasurable.mul hg'_int.aestronglyMeasurable
    · rw [norm_mul, hnorm_exp, one_mul]
  have hprod_bot : 𝓃              (fun t : ℝ => 𝒞           (((a : ℂ) * Complex.I) * (t : ℂ)) * g t)
      𝓮            (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hgn : 𝓃              (fun t : ℝ => ‖g t‖) 𝓮            (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hbot
    simpa [norm_mul, hnorm_exp] using hgn
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto (a := 0) (m := (0 : ℂ))
    (hprod_deriv 0).continuousAt.continuousWithinAt
    (fun ξ _ => hprod_deriv ξ)
    (hint1.add hint2).integrableOn
    hprod_bot
  rw [hg0, mul_zero, sub_self, integral_add hint1.integrableOn hint2.integrableOn] at hftc
  have hpull : ∫ ξ : ℝ in Set.Iic 0, ((a : ℂ) * Complex.I) * 𝒞           (((a : ℂ) * Complex.I) * (ξ : ℂ)) * g ξ =
      ((a : ℂ) * Complex.I) * ∫ ξ : ℝ in Set.Iic 0, 𝒞           (((a : ℂ) * Complex.I) * (ξ : ℂ)) * g ξ := by
    rw [← integral_const_mul]; congr 1; ext ξ; ring
  rw [hpull] at hftc
  exact eq_neg_of_add_eq_zero_left hftc

private lemma rieszDeriv_one_u₀_decay :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖rieszDeriv 1 u₀ x‖ ≤ M / (1 + x ^ 2) := by
  obtain ⟨Su, hSu⟩ := u₀_schwartz_exists
  let Fu : SchwartzMap ℝ ℂ := 𝓕 Su
  have hFu_coe : ∀ ξ, Fu ξ = 𝓕 u₀ ξ := fun ξ => by rw [← hSu, ← SchwartzMap.fourier_coe]
  have hFu0 : Fu 0 = 0 := by rw [hFu_coe]; exact fourier_odd_zero u₀_odd
  let h : ℝ → ℂ := fun ξ => (ξ : ℂ) * Fu ξ
  let h' : ℝ → ℂ := fun ξ => Fu ξ + (ξ : ℂ) * deriv (⇑Fu) ξ
  let h'' : ℝ → ℂ := fun ξ => 2 * deriv (⇑Fu) ξ + (ξ : ℂ) * deriv (deriv (⇑Fu)) ξ
  have hh0 : h 0 = 0 := by simp [h]
  have hh'0 : h' 0 = 0 := by simp [h', hFu0]
  have hcd_Fu1 : ContDiff ℝ ∞ (deriv (⇑Fu)) := by
    have hd : ContDiff ℝ ∞ (fderiv ℝ (⇑Fu)) := (Fu.smooth ⊤).fderiv_right (m := ∞) (by simp)
    have heq : deriv (⇑Fu) = fun t => fderiv ℝ (⇑Fu) t 1 := funext fun t => rfl
    rw [heq]; exact hd.clm_apply contDiff_const
  have hh_deriv : ∀ ξ : ℝ, HasDerivAt h (h' ξ) ξ := by
    intro ξ
    have hd1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) ξ := by
      simpa using (hasDerivAt_id ξ).ofReal_comp
    have hd2 : HasDerivAt (⇑Fu) (deriv (⇑Fu) ξ) ξ :=
      ((Fu.smooth ⊤).differentiable (by simp) ξ).hasDerivAt
    have := hd1.fun_mul hd2
    simpa [h, h', one_mul] using this
  have hh'_deriv : ∀ ξ : ℝ, HasDerivAt h' (h'' ξ) ξ := by
    intro ξ
    have hd1 : HasDerivAt (⇑Fu) (deriv (⇑Fu) ξ) ξ :=
      ((Fu.smooth ⊤).differentiable (by simp) ξ).hasDerivAt
    have hd2 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) ξ := by
      simpa using (hasDerivAt_id ξ).ofReal_comp
    have hd3 : HasDerivAt (deriv (⇑Fu)) (deriv (deriv (⇑Fu)) ξ) ξ :=
      (hcd_Fu1.differentiable (by simp) ξ).hasDerivAt
    have hsum := hd1.fun_add (hd2.fun_mul hd3)
    have hder : deriv (⇑Fu) ξ + ((1 : ℂ) * deriv (⇑Fu) ξ + (ξ : ℂ) * deriv (deriv (⇑Fu)) ξ) = h'' ξ := by
      dsimp only [h'']; ring
    rw [← hder]
    exact hsum
  -- Decay bounds for `Fu`, `deriv Fu`, `deriv (deriv Fu)`
  have hdec_h : ∃ C, 0 ≤ C ∧ ∀ ξ : ℝ, (1 + ξ ^ 2) * ‖h ξ‖ ≤ C := by
    obtain ⟨C1, h1⟩ := Fu.decay' 1 0
    obtain ⟨C3, h3⟩ := Fu.decay' 3 0
    refine ⟨max C1 0 + max C3 0, by positivity, fun ξ => ?_⟩
    have a1 := h1 ξ; have a3 := h3 ξ
    simp only [pow_one, 𝒪               , iteratedFDeriv_zero_eq_comp,
      LinearIsometryEquiv.norm_map, 𝓌                  ] at a1 a3
    have hcube : |ξ| ^ 3 = ξ ^ 2 * |ξ| := by rw [pow_succ', sq_abs, mul_comm]
    rw [hcube] at a3
    have hnh : ‖h ξ‖ = |ξ| * ‖Fu ξ‖ := by simp [h]
    rw [hnh]
    have hsum := add_le_add (a1.trans (le_max_left C1 0)) (a3.trans (le_max_left C3 0))
    have hEq : (1 + ξ ^ 2) * (|ξ| * ‖Fu ξ‖) = |ξ| * ‖Fu.toFun ξ‖ + ξ ^ 2 * |ξ| * ‖Fu.toFun ξ‖ := by
      change (1 + ξ ^ 2) * (|ξ| * ‖Fu.toFun ξ‖) = _
      ring
    linarith
  have hdec_h' : ∃ C, 0 ≤ C ∧ ∀ ξ : ℝ, (1 + ξ ^ 2) * ‖h' ξ‖ ≤ C := by
    obtain ⟨C0, h0⟩ := Fu.decay' 0 0
    obtain ⟨C2, h2⟩ := Fu.decay' 2 0
    obtain ⟨C1, h1⟩ := Fu.decay' 1 1
    obtain ⟨C3, h3⟩ := Fu.decay' 3 1
    refine ⟨max C0 0 + max C2 0 + max C1 0 + max C3 0, by positivity, fun ξ => ?_⟩
    have a0 := h0 ξ; have a2 := h2 ξ; have a1 := h1 ξ; have a3 := h3 ξ
    simp only [pow_zero, one_mul, 𝒪               , sq_abs, iteratedFDeriv_zero_eq_comp,
      LinearIsometryEquiv.norm_map, 𝓌                  ] at a0 a2
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] at a1 a3
    simp only [pow_one, 𝒪               ] at a1 a3
    have hcube : |ξ| ^ 3 = ξ ^ 2 * |ξ| := by rw [pow_succ', sq_abs, mul_comm]
    rw [hcube] at a3
    have htri : ‖h' ξ‖ ≤ ‖Fu ξ‖ + |ξ| * ‖deriv (⇑Fu) ξ‖ := by
      calc ‖h' ξ‖ ≤ ‖Fu ξ‖ + ‖(ξ : ℂ) * deriv (⇑Fu) ξ‖ := norm_add_le _ _
        _ = ‖Fu ξ‖ + |ξ| * ‖deriv (⇑Fu) ξ‖ := by simp
    have hpos : 0 ≤ 1 + ξ ^ 2 := by positivity
    have hle := mul_le_mul_of_nonneg_left htri hpos
    have s0 : (1 + ξ ^ 2) * ‖Fu ξ‖ ≤ max C0 0 + max C2 0 := by
      have := add_le_add (a0.trans (le_max_left C0 0)) (a2.trans (le_max_left C2 0))
      have hEq : (1 + ξ ^ 2) * ‖Fu ξ‖ = ‖Fu.toFun ξ‖ + ξ ^ 2 * ‖Fu.toFun ξ‖ := by
        change (1 + ξ ^ 2) * ‖Fu.toFun ξ‖ = _; ring
      linarith
    have s1 : (1 + ξ ^ 2) * (|ξ| * ‖deriv (⇑Fu) ξ‖) ≤ max C1 0 + max C3 0 := by
      have := add_le_add (a1.trans (le_max_left C1 0)) (a3.trans (le_max_left C3 0))
      have hEq : (1 + ξ ^ 2) * (|ξ| * ‖deriv (⇑Fu) ξ‖) = |ξ| * ‖deriv Fu.toFun ξ‖ + ξ ^ 2 * |ξ| * ‖deriv Fu.toFun ξ‖ := by
        change (1 + ξ ^ 2) * (|ξ| * ‖deriv Fu.toFun ξ‖) = _; ring
      linarith
    linarith
  have hdec_h'' : ∃ C, 0 ≤ C ∧ ∀ ξ : ℝ, (1 + ξ ^ 2) * ‖h'' ξ‖ ≤ C := by
    obtain ⟨C0, h0⟩ := Fu.decay' 0 1
    obtain ⟨C2, h2⟩ := Fu.decay' 2 1
    obtain ⟨C1, h1⟩ := Fu.decay' 1 2
    obtain ⟨C3, h3⟩ := Fu.decay' 3 2
    refine ⟨2 * (max C0 0 + max C2 0) + (max C1 0 + max C3 0), by positivity, fun ξ => ?_⟩
    have a0 := h0 ξ; have a2 := h2 ξ; have a1 := h1 ξ; have a3 := h3 ξ
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] at a0 a2
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ, iteratedDeriv_one] at a1 a3
    simp only [pow_zero, pow_one, one_mul, 𝒪               , sq_abs] at a0 a2 a1 a3
    have hcube : |ξ| ^ 3 = ξ ^ 2 * |ξ| := by rw [pow_succ', sq_abs, mul_comm]
    rw [hcube] at a3
    have htri : ‖h'' ξ‖ ≤ 2 * ‖deriv (⇑Fu) ξ‖ + |ξ| * ‖deriv (deriv (⇑Fu)) ξ‖ := by
      calc ‖h'' ξ‖ ≤ ‖(2 : ℂ) * deriv (⇑Fu) ξ‖ + ‖(ξ : ℂ) * deriv (deriv (⇑Fu)) ξ‖ := norm_add_le _ _
        _ = 2 * ‖deriv (⇑Fu) ξ‖ + |ξ| * ‖deriv (deriv (⇑Fu)) ξ‖ := by simp
    have hpos : 0 ≤ 1 + ξ ^ 2 := by positivity
    have hle := mul_le_mul_of_nonneg_left htri hpos
    have s0 : (1 + ξ ^ 2) * ‖deriv (⇑Fu) ξ‖ ≤ max C0 0 + max C2 0 := by
      have := add_le_add (a0.trans (le_max_left C0 0)) (a2.trans (le_max_left C2 0))
      have hEq : (1 + ξ ^ 2) * ‖deriv (⇑Fu) ξ‖ = ‖deriv Fu.toFun ξ‖ + ξ ^ 2 * ‖deriv Fu.toFun ξ‖ := by
        change (1 + ξ ^ 2) * ‖deriv Fu.toFun ξ‖ = _; ring
      linarith
    have s1 : (1 + ξ ^ 2) * (|ξ| * ‖deriv (deriv (⇑Fu)) ξ‖) ≤ max C1 0 + max C3 0 := by
      have := add_le_add (a1.trans (le_max_left C1 0)) (a3.trans (le_max_left C3 0))
      have hEq : (1 + ξ ^ 2) * (|ξ| * ‖deriv (deriv (⇑Fu)) ξ‖) =
          |ξ| * ‖deriv (deriv Fu.toFun) ξ‖ + ξ ^ 2 * |ξ| * ‖deriv (deriv Fu.toFun) ξ‖ := by
        change (1 + ξ ^ 2) * (|ξ| * ‖deriv (deriv Fu.toFun) ξ‖) = _; ring
      linarith
    linarith
  obtain ⟨Dh, hDh0, hDh⟩ := hdec_h
  obtain ⟨Dh', hDh'0, hDh'⟩ := hdec_h'
  obtain ⟨Dh'', hDh''0, hDh''⟩ := hdec_h''
  have hcont_h : Continuous h := 𝒥.mul                         Fu.continuous
  have hcont_h' : Continuous h' := (Fu.continuous).add (𝒥.mul                         hcd_Fu1.continuous)
  have hcont_h'' : Continuous h'' := by
    have hcd_Fu2 : ContDiff ℝ ∞ (deriv (deriv (⇑Fu))) := by
      have hd : ContDiff ℝ ∞ (fderiv ℝ (deriv (⇑Fu))) := hcd_Fu1.fderiv_right (m := ∞) (by simp)
      have heq : deriv (deriv (⇑Fu)) = fun t => fderiv ℝ (deriv (⇑Fu)) t 1 := funext fun t => rfl
      rw [heq]; exact hd.clm_apply contDiff_const
    exact (continuous_const.mul hcd_Fu1.continuous).add (𝒥.mul                         hcd_Fu2.continuous)
  have hint_from_dec : ∀ {g : ℝ → ℂ} {D : ℝ}, Continuous g → (∀ ξ, (1 + ξ ^ 2) * ‖g ξ‖ ≤ D) →
      Integrable g volume := fun {g D} hcg hDg => by
    refine (integrable_inv_one_add_sq.const_mul D).mono' hcg.aestronglyMeasurable
      (𝒦                           fun ξ => ?_)
    have hpos : 0 < 1 + ξ ^ 2 := by positivity
    rw [mul_comm, ← div_eq_inv_mul, le_div_iff₀ hpos]
    simpa [mul_comm] using hDg ξ
  have hh_int : Integrable h volume := hint_from_dec hcont_h hDh
  have hh'_int : Integrable h' volume := hint_from_dec hcont_h' hDh'
  have hh''_int : Integrable h'' volume := hint_from_dec hcont_h'' hDh''
  have htendsto_of_dec : ∀ {g : ℝ → ℂ} {D : ℝ}, (∀ ξ, (1 + ξ ^ 2) * ‖g ξ‖ ≤ D) →
      𝓃              g 𝓛            (nhds 0) ∧ 𝓃              g 𝓮            (nhds 0) := by
    intro g D hDg
    have hsq_top : 𝓃              (fun ξ : ℝ => 1 + ξ ^ 2) 𝓛            𝓛            := by
      rw [𝕛                         ]
      intro b; refine ⟨max 1 b, fun x hx => ?_⟩
      have h1 : 1 ≤ x := (le_max_left 1 b).trans hx
      have h2 : b ≤ x := (le_max_right 1 b).trans hx
      nlinarith
    have hsq_bot : 𝓃              (fun ξ : ℝ => 1 + ξ ^ 2) 𝓮            𝓛            := by
      rw [𝕝                         ]
      intro b; refine ⟨min (-1) (-b), fun x hx => ?_⟩
      have h1 : x ≤ -1 := hx.trans (min_le_left (-1) (-b))
      have h2 : x ≤ -b := hx.trans (min_le_right (-1) (-b))
      nlinarith
    have hbd : ∀ ξ : ℝ, ‖g ξ‖ ≤ D / (1 + ξ ^ 2) := fun ξ => by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + ξ ^ 2)]
      simpa [mul_comm] using hDg ξ
    exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) hbd (tendsto_const_nhds.div_atTop hsq_top)),
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) hbd (tendsto_const_nhds.div_atTop hsq_bot))⟩
  have hh_tend := htendsto_of_dec hDh
  have hh'_tend := htendsto_of_dec hDh'
  -- Uniform bound `M₀` and `x^2`-weighted bound `M₂`
  let M₀ : ℝ := ∫ ξ : ℝ, ‖h ξ‖
  let M₂ : ℝ := (2 / (2 * Real.pi) ^ 2) * ∫ ξ : ℝ, ‖h'' ξ‖
  have hM₀_nonneg : 0 ≤ M₀ := integral_nonneg fun _ => norm_nonneg _
  have hM₂_nonneg : 0 ≤ M₂ := mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨M₀ + M₂, by linarith, fun x => ?_⟩
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + x ^ 2)]
  have hM₀_bd : ‖rieszDeriv 1 u₀ x‖ ≤ M₀ := by
    rw [rieszDeriv, fourierInv_apply_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1; ext ξ
    rw [norm_mul, 𝒯                            , one_mul, norm_mul, 𝓁            ,
      𝒳                , 𝒪               , abs_abs, ← hFu_coe ξ]
    simp [h]
  by_cases hx0 : x = 0
  · subst hx0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_one]
    linarith
  have hsplit : rieszDeriv 1 u₀ x =
      (∫ ξ : ℝ in Set.Ioi 0, 𝒞           ((((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) * (ξ : ℂ)) * h ξ) -
      (∫ ξ : ℝ in Set.Iic 0, 𝒞           ((((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) * (ξ : ℂ)) * h ξ) := by
    rw [rieszDeriv, fourierInv_apply_eq]
    have hint_all : Integrable (fun ξ : ℝ =>
        𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) * (((|ξ| ^ (1 : ℝ) : ℝ) : ℂ) * 𝓕 u₀ ξ)) volume := by
      have h1 := integrable_rpow_mul_schwartz_fourier Su (s := 1) (by norm_num) (by norm_num)
      rw [hSu] at h1
      refine h1.norm.mono' ?_ (𝒦                           fun ξ => ?_)
      · exact (𝒲.comp                     
          ((𝒥.comp                         (continuous_const.mul (continuous_id.mul continuous_const))).mul
            continuous_const)).aestronglyMeasurable.mul h1.aestronglyMeasurable
      · rw [norm_mul, 𝒯                            , one_mul]
    rw [← integral_add_compl measurableSet_Ioi hint_all]
    have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := Set.compl_Ioi
    rw [hcompl, sub_eq_add_neg]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
      have habs : |ξ| ^ (1 : ℝ) = ξ := by rw [𝓁            , abs_of_pos hξ]
      rw [habs, ← hFu_coe ξ]
      have he : ((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I =
          (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) * (ξ : ℂ) := by push_cast; ring
      rw [he]
    · rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Iic fun ξ hξ => ?_
      have habs : |ξ| ^ (1 : ℝ) = -ξ := by rw [𝓁            , abs_of_nonpos hξ]
      rw [habs, ← hFu_coe ξ]
      have he : ((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I =
          (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) * (ξ : ℂ) := by push_cast; ring
      rw [he]; simp [h]
  set c : ℂ := ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I
  have hc_ex : ∃ a : ℝ, c = (a : ℂ) * Complex.I := ⟨2 * Real.pi * x, rfl⟩
  have hIoi_eq : c ^ 2 * ∫ ξ : ℝ in Set.Ioi 0, 𝒞           (c * (ξ : ℂ)) * h ξ =
      ∫ ξ : ℝ in Set.Ioi 0, 𝒞           (c * (ξ : ℂ)) * h'' ξ := by
    calc c ^ 2 * ∫ ξ : ℝ in Set.Ioi 0, 𝒞           (c * (ξ : ℂ)) * h ξ
        = c * (c * ∫ ξ : ℝ in Set.Ioi 0, 𝒞           (c * (ξ : ℂ)) * h ξ) := by ring
      _ = c * -(∫ ξ : ℝ in Set.Ioi 0, 𝒞           (c * (ξ : ℂ)) * h' ξ) := by
            rw [ibp_exp_Ioi hc_ex hh0 hh_deriv hh_tend.1 hh_int hh'_int]
      _ = -(c * ∫ ξ : ℝ in Set.Ioi 0, 𝒞           (c * (ξ : ℂ)) * h' ξ) := by ring
      _ = -(-(∫ ξ : ℝ in Set.Ioi 0, 𝒞           (c * (ξ : ℂ)) * h'' ξ)) := by
            rw [ibp_exp_Ioi hc_ex hh'0 hh'_deriv hh'_tend.1 hh'_int hh''_int]
      _ = ∫ ξ : ℝ in Set.Ioi 0, 𝒞           (c * (ξ : ℂ)) * h'' ξ := neg_neg _
  have hIic_eq : c ^ 2 * ∫ ξ : ℝ in Set.Iic 0, 𝒞           (c * (ξ : ℂ)) * h ξ =
      ∫ ξ : ℝ in Set.Iic 0, 𝒞           (c * (ξ : ℂ)) * h'' ξ := by
    calc c ^ 2 * ∫ ξ : ℝ in Set.Iic 0, 𝒞           (c * (ξ : ℂ)) * h ξ
        = c * (c * ∫ ξ : ℝ in Set.Iic 0, 𝒞           (c * (ξ : ℂ)) * h ξ) := by ring
      _ = c * -(∫ ξ : ℝ in Set.Iic 0, 𝒞           (c * (ξ : ℂ)) * h' ξ) := by
            rw [ibp_exp_Iic hc_ex hh0 hh_deriv hh_tend.2 hh_int hh'_int]
      _ = -(c * ∫ ξ : ℝ in Set.Iic 0, 𝒞           (c * (ξ : ℂ)) * h' ξ) := by ring
      _ = -(-(∫ ξ : ℝ in Set.Iic 0, 𝒞           (c * (ξ : ℂ)) * h'' ξ)) := by
            rw [ibp_exp_Iic hc_ex hh'0 hh'_deriv hh'_tend.2 hh'_int hh''_int]
      _ = ∫ ξ : ℝ in Set.Iic 0, 𝒞           (c * (ξ : ℂ)) * h'' ξ := neg_neg _
  have hc2_norm : ‖c ^ 2‖ = (2 * Real.pi) ^ 2 * x ^ 2 := by
    rw [norm_pow, norm_mul, 𝒳                , 𝒪               , 𝔹             , mul_one,
      sq_abs]; ring
  have hnorm_set : ∀ {s : Set ℝ}, MeasurableSet s →
      ‖∫ ξ : ℝ in s, 𝒞           (c * (ξ : ℂ)) * h'' ξ‖ ≤ ∫ ξ : ℝ, ‖h'' ξ‖ := by
    intro s hs
    calc ‖∫ ξ : ℝ in s, 𝒞           (c * (ξ : ℂ)) * h'' ξ‖
        ≤ ∫ ξ : ℝ in s, ‖𝒞           (c * (ξ : ℂ)) * h'' ξ‖ := norm_integral_le_integral_norm _
      _ = ∫ ξ : ℝ in s, ‖h'' ξ‖ := by
            refine setIntegral_congr_fun hs fun ξ _ => ?_
            have he : c * (ξ : ℂ) = ((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I := by
              dsimp [c]; push_cast; ring
            rw [norm_mul, he, 𝒯                            , one_mul]
      _ ≤ ∫ ξ : ℝ, ‖h'' ξ‖ :=
            setIntegral_le_integral hh''_int.norm (𝒦                           fun _ => norm_nonneg _)
  have hM₂_bd : x ^ 2 * ‖rieszDeriv 1 u₀ x‖ ≤ M₂ := by
    have hmul : c ^ 2 * rieszDeriv 1 u₀ x =
        (∫ ξ : ℝ in Set.Ioi 0, 𝒞           (c * (ξ : ℂ)) * h'' ξ) -
        (∫ ξ : ℝ in Set.Iic 0, 𝒞           (c * (ξ : ℂ)) * h'' ξ) := by
      rw [hsplit, mul_sub, hIoi_eq, hIic_eq]
    have hnorm_le : (2 * Real.pi) ^ 2 * x ^ 2 * ‖rieszDeriv 1 u₀ x‖ ≤ 2 * ∫ ξ : ℝ, ‖h'' ξ‖ := by
      calc (2 * Real.pi) ^ 2 * x ^ 2 * ‖rieszDeriv 1 u₀ x‖
          = ‖c ^ 2 * rieszDeriv 1 u₀ x‖ := by rw [norm_mul, hc2_norm]
        _ ≤ ‖∫ ξ : ℝ in Set.Ioi 0, 𝒞           (c * (ξ : ℂ)) * h'' ξ‖ +
            ‖∫ ξ : ℝ in Set.Iic 0, 𝒞           (c * (ξ : ℂ)) * h'' ξ‖ := by
              rw [hmul]; exact norm_sub_le _ _
        _ ≤ (∫ ξ : ℝ, ‖h'' ξ‖) + (∫ ξ : ℝ, ‖h'' ξ‖) :=
              add_le_add (hnorm_set measurableSet_Ioi) (hnorm_set measurableSet_Iic)
        _ = 2 * ∫ ξ : ℝ, ‖h'' ξ‖ := by ring
    have hpi2 : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
    dsimp only [M₂]
    calc x ^ 2 * ‖rieszDeriv 1 u₀ x‖
        = ((2 * Real.pi) ^ 2 * x ^ 2 * ‖rieszDeriv 1 u₀ x‖) / (2 * Real.pi) ^ 2 := by
            field_simp [hpi2.ne']
      _ ≤ (2 * ∫ ξ : ℝ, ‖h'' ξ‖) / (2 * Real.pi) ^ 2 := div_le_div_of_nonneg_right hnorm_le hpi2.le
      _ = (2 / (2 * Real.pi) ^ 2) * ∫ ξ : ℝ, ‖h'' ξ‖ := by ring
  nlinarith

private lemma eLpNorm_rieszDeriv_one_u₀_lt_top {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (rieszDeriv 1 u₀) (𝒬              q) volume < ⊤ := by
  obtain ⟨M, hM0, hM⟩ := rieszDeriv_one_u₀_decay
  have hq_pos : 0 < q := by linarith
  have hp0 : 𝒬              q ≠ 0 := by
    rw [ne_eq, 𝓚                     ]; linarith
  have hptop : 𝒬              q ≠ ⊤ := 𝓢                    
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop, 𝓠                     hq_pos.le]
  refine 𝔬                             (by positivity) ?_
  have hint : Integrable (fun x : ℝ => M ^ q * (1 + x ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul (M ^ q)
  have hle : ∫⁻ x : ℝ, ‖rieszDeriv 1 u₀ x‖ₑ ^ q ∂volume ≤
      ∫⁻ x : ℝ, 𝒬              (M ^ q * (1 + x ^ 2)⁻¹) ∂volume := by
    refine lintegral_mono fun x => ?_
    rw [← ofReal_norm, 𝓎                             (norm_nonneg _) hq_pos.le]
    refine 𝓖                        ?_
    have hinv_le1 : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
    have hinv_nonneg : 0 ≤ (1 + x ^ 2)⁻¹ := by positivity
    calc ‖rieszDeriv 1 u₀ x‖ ^ q
        ≤ (M / (1 + x ^ 2)) ^ q := 𝒽                 (norm_nonneg _) (hM x) hq_pos.le
      _ = M ^ q * ((1 + x ^ 2)⁻¹) ^ q := by
            rw [div_eq_mul_inv, 𝓫             hM0 hinv_nonneg]
      _ ≤ M ^ q * (1 + x ^ 2)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (𝒵                hM0 q)
            calc ((1 + x ^ 2)⁻¹) ^ q ≤ ((1 + x ^ 2)⁻¹) ^ (1 : ℝ) :=
                  𝓜                                 hinv_nonneg hinv_le1 zero_le_one hq
              _ = (1 + x ^ 2)⁻¹ := 𝓁             _
  have hfin : ∫⁻ x : ℝ, 𝒬              (M ^ q * (1 + x ^ 2)⁻¹) ∂volume < ⊤ := by
    have heq : (fun x : ℝ => 𝒬              (M ^ q * (1 + x ^ 2)⁻¹)) =
        fun x : ℝ => ‖M ^ q * (1 + x ^ 2)⁻¹‖ₑ := by
      ext x
      rw [𝕫                    (by positivity)]
    rw [heq]
    exact hint.hasFiniteIntegral
  exact ne_of_lt (lt_of_le_of_lt hle hfin)

/-! ### Section 3: Finite Weierstrass Function `W_N` and Uniform `α`-Hölder Bound -/

private noncomputable def W (α : ℝ) (b N : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ 𝒜            N,
    (((((b : ℝ) ^ (k + 1)) ^ (-α)) * (1 - 𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * z.re)) : ℝ) : ℂ)

private lemma W_contDiff (α : ℝ) (b N : ℕ) : ContDiff ℝ ∞ (W α b N) := by
  refine ContDiff.sum fun k _ => ?_
  have h1 : ContDiff ℝ ∞ (fun z : ℂ => 2 * Real.pi * (b : ℝ) ^ (k + 1) * z.re) :=
    contDiff_const.mul 𝔱.contDiff            
  have h2 : ContDiff ℝ ∞ (fun z : ℂ =>
      (((b : ℝ) ^ (k + 1)) ^ (-α)) * (1 - 𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * z.re))) :=
    contDiff_const.mul (contDiff_const.sub h1.cos)
  exact 𝓅.contDiff.comp                 h2

private lemma W_zero (α : ℝ) (b N : ℕ) : W α b N 0 = 0 := by
  simp [W]

private lemma W_norm_le {α : ℝ} (hα : 0 < α) {b : ℕ} (hb : 3 ≤ b) (N : ℕ) (z : ℂ) :
    ‖W α b N z‖ ≤ 2 / (1 - (b : ℝ) ^ (-α)) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hr_pos : 0 < (b : ℝ) ^ (-α) := 𝓊                    (by linarith) _
  have hr_lt1 : (b : ℝ) ^ (-α) < 1 := 𝓈                                 hb1 (by linarith)
  have hpow : ∀ k : ℕ, ((b : ℝ) ^ (k + 1)) ^ (-α) = ((b : ℝ) ^ (-α)) ^ (k + 1) := fun k => by
    rw [← 𝒻                 (b : ℝ) (k + 1), ← 𝓇             (by linarith),
      mul_comm, 𝓇             (by linarith), 𝒻                ]
  calc ‖W α b N z‖
      ≤ ∑ k ∈ 𝒜            N, ‖(((((b : ℝ) ^ (k + 1)) ^ (-α)) *
          (1 - 𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * z.re)) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ 𝒜            N, 2 * ((b : ℝ) ^ (-α)) ^ (k + 1) := by
        refine 𝒹                 fun k _ => ?_
        rw [𝒳                , 𝒪               , abs_mul, hpow k,
          abs_of_nonneg (pow_nonneg hr_pos.le _)]
        have hcos : |1 - 𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * z.re)| ≤ 2 := by
          rw [abs_le]; constructor <;> linarith [𝓸                   (2 * Real.pi * (b : ℝ) ^ (k + 1) * z.re),
            𝓻               (2 * Real.pi * (b : ℝ) ^ (k + 1) * z.re)]
        nlinarith [pow_nonneg hr_pos.le (k + 1)]
    _ = 2 * ((b : ℝ) ^ (-α)) * ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (-α)) ^ k := by
        rw [𝒶             ]
        refine 𝒴                rfl fun k _ => ?_
        rw [pow_succ']; ring
    _ ≤ 2 * 1 * (1 / (1 - (b : ℝ) ^ (-α))) := by
        have hsum : ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (-α)) ^ k ≤ 1 / (1 - (b : ℝ) ^ (-α)) := by
          rw [geom_sum_eq hr_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le N]) (by linarith)
        have h1 : 2 * (b : ℝ) ^ (-α) ≤ 2 * 1 := by linarith
        have h2 : 0 ≤ ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (-α)) ^ k :=
          𝓒                 fun k _ => pow_nonneg hr_pos.le k
        exact mul_le_mul h1 hsum h2 (by norm_num)
    _ = 2 / (1 - (b : ℝ) ^ (-α)) := by ring

private lemma W_holder {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {b : ℕ} (hb : 3 ≤ b) :
    ∃ L : ℝ, 0 < L ∧ ∀ (N : ℕ) (z w : ℂ), ‖W α b N z - W α b N w‖ ≤ L * ‖z - w‖ ^ α := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hr_pos : 0 < (b : ℝ) ^ (-α) := 𝓊                    hb_pos _
  have hr_lt1 : (b : ℝ) ^ (-α) < 1 := 𝓈                                 hb1 (by linarith)
  have hq_gt1 : 1 < (b : ℝ) ^ (1 - α) := 𝕥                hb1 (by linarith)
  let L : ℝ := 2 * Real.pi * (b : ℝ) ^ (1 - α) / ((b : ℝ) ^ (1 - α) - 1) + 2 / (1 - (b : ℝ) ^ (-α))
  have hL_pos : 0 < L := by
    have h1 : 0 < 2 * Real.pi * (b : ℝ) ^ (1 - α) / ((b : ℝ) ^ (1 - α) - 1) :=
      div_pos (mul_pos (mul_pos (by norm_num) 𝓙          ) (𝓊                    hb_pos _)) (by linarith)
    have h2 : 0 < 2 / (1 - (b : ℝ) ^ (-α)) := div_pos (by norm_num) (by linarith)
    linarith
  refine ⟨L, hL_pos, fun N z w => ?_⟩
  set h : ℝ := |z.re - w.re|
  have hh_le : h ≤ ‖z - w‖ := by
    simpa [h, 𝔰             ] using 𝕁                      (z - w)
  have hh_rpow : h ^ α ≤ ‖z - w‖ ^ α := 𝒽                 (abs_nonneg _) hh_le hα0.le
  suffices hmain : ‖W α b N z - W α b N w‖ ≤ L * h ^ α by
    exact hmain.trans (mul_le_mul_of_nonneg_left hh_rpow hL_pos.le)
  have hpow_neg : ∀ k : ℕ, ((b : ℝ) ^ (k + 1)) ^ (-α) = ((b : ℝ) ^ (-α)) ^ (k + 1) := fun k => by
    rw [← 𝒻                 (b : ℝ) (k + 1), ← 𝓇             hb_pos.le,
      mul_comm, 𝓇             hb_pos.le, 𝒻                ]
  have hterm_lip : ∀ k : ℕ,
      |𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * z.re) -
        𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * w.re)| ≤
      2 * Real.pi * (b : ℝ) ^ (k + 1) * h := fun k => by
    have h1 := 𝕮                       (2 * Real.pi * (b : ℝ) ^ (k + 1) * z.re)
      (2 * Real.pi * (b : ℝ) ^ (k + 1) * w.re)
    have h2 : |2 * Real.pi * (b : ℝ) ^ (k + 1) * z.re - 2 * Real.pi * (b : ℝ) ^ (k + 1) * w.re| =
        2 * Real.pi * (b : ℝ) ^ (k + 1) * h := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    linarith
  have hterm_two : ∀ k : ℕ,
      |𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * z.re) -
        𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * w.re)| ≤ 2 := fun k => by
    rw [abs_le]; constructor <;>
      linarith [𝓸                   (2 * Real.pi * (b : ℝ) ^ (k + 1) * z.re),
        𝓻               (2 * Real.pi * (b : ℝ) ^ (k + 1) * z.re),
        𝓸                   (2 * Real.pi * (b : ℝ) ^ (k + 1) * w.re),
        𝓻               (2 * Real.pi * (b : ℝ) ^ (k + 1) * w.re)]
  have hdiff_le : ‖W α b N z - W α b N w‖ ≤ ∑ k ∈ 𝒜            N,
      ((b : ℝ) ^ (-α)) ^ (k + 1) *
        |𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * z.re) -
          𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * w.re)| := by
    rw [W, W, ← 𝓰                     ]
    refine (norm_sum_le _ _).trans (𝒹                 fun k _ => ?_)
    rw [← 𝔲                 , 𝒳                , 𝒪               , hpow_neg k]
    have heq : ((b : ℝ) ^ (-α)) ^ (k + 1) * (1 - 𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * z.re)) -
        ((b : ℝ) ^ (-α)) ^ (k + 1) * (1 - 𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * w.re)) =
        -((b : ℝ) ^ (-α)) ^ (k + 1) * (𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * z.re) -
          𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * w.re)) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (pow_nonneg hr_pos.le _)]
  by_cases hh0 : h = 0
  · have hre : z.re = w.re := sub_eq_zero.mp (abs_eq_zero.mp hh0)
    have hW : W α b N z = W α b N w := by simp [W, hre]
    rw [hW, sub_self, norm_zero]
    positivity
  have hh_pos : 0 < h := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hh0)
  by_cases hh1 : 1 ≤ h
  · have h1 : (1 : ℝ) ≤ h ^ α := by
      calc (1 : ℝ) = 1 ^ α := (𝓑             α).symm
        _ ≤ h ^ α := 𝒽                 zero_le_one hh1 hα0.le
    have hsum : ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (-α)) ^ (k + 1) * 2 ≤ 2 / (1 - (b : ℝ) ^ (-α)) := by
      have hgeom : ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (-α)) ^ k ≤ 1 / (1 - (b : ℝ) ^ (-α)) := by
        rw [geom_sum_eq hr_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le N]) (by linarith)
      have hrewrite : ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (-α)) ^ (k + 1) * 2 =
          2 * (b : ℝ) ^ (-α) * ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (-α)) ^ k := by
        rw [𝒶             ]; refine 𝒴                rfl fun k _ => ?_; rw [pow_succ']; ring
      rw [hrewrite]
      have hpos_sum : 0 ≤ ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (-α)) ^ k :=
        𝓒                 fun k _ => pow_nonneg hr_pos.le k
      calc 2 * (b : ℝ) ^ (-α) * ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (-α)) ^ k
          ≤ 2 * 1 * (1 / (1 - (b : ℝ) ^ (-α))) := mul_le_mul (by linarith) hgeom hpos_sum (by norm_num)
        _ = 2 / (1 - (b : ℝ) ^ (-α)) := by ring
    calc ‖W α b N z - W α b N w‖
        ≤ ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (-α)) ^ (k + 1) * 2 :=
          hdiff_le.trans (𝒹                 fun k _ => mul_le_mul_of_nonneg_left (hterm_two k) (pow_nonneg hr_pos.le _))
      _ ≤ 2 / (1 - (b : ℝ) ^ (-α)) := hsum
      _ ≤ L := by
          have : 0 ≤ 2 * Real.pi * (b : ℝ) ^ (1 - α) / ((b : ℝ) ^ (1 - α) - 1) :=
            div_nonneg (mul_nonneg (mul_nonneg (by norm_num) 𝓙.le          ) (𝒵                hb_pos.le _)) (by linarith)
          dsimp [L]; linarith
      _ ≤ L * h ^ α := by nlinarith
  · push Not at hh1
    -- `0 < h < 1`: pick `K : ℕ` with `(b : ℝ) ^ (-(K + 1 : ℤ)) ≤ h < (b : ℝ) ^ (-(K : ℤ))`,
    -- i.e. `(b : ℝ) ^ K < h⁻¹ ≤ (b : ℝ) ^ (K + 1)`
    have hinv_gt1 : 1 < h⁻¹ := one_lt_inv_iff₀.mpr ⟨hh_pos, hh1⟩
    have hex_K : ∃ K : ℕ, (b : ℝ) ^ K < h⁻¹ ∧ h⁻¹ ≤ (b : ℝ) ^ (K + 1) := by
      have hex_gt : ∃ m : ℕ, h⁻¹ ≤ (b : ℝ) ^ m := by
        have ht := tendsto_pow_atTop_atTop_of_one_lt hb1
        obtain ⟨m, hm⟩ := (ht.eventually_ge_atTop h⁻¹).exists
        exact ⟨m, hm⟩
      classical
      let m := Nat.find hex_gt
      have hm_spec : h⁻¹ ≤ (b : ℝ) ^ m := Nat.find_spec hex_gt
      have hm_pos : 0 < m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
        rw [hm0, pow_zero] at hm_spec; linarith
      refine ⟨m - 1, ?_, ?_⟩
      · have hlt : m - 1 < m := Nat.sub_lt hm_pos Nat.one_pos
        have := Nat.find_min hex_gt hlt
        push Not at this; exact this
      · rwa [Nat.sub_add_cancel hm_pos]
    obtain ⟨K, hK_lt, hK_le⟩ := hex_K
    -- Split `Finset.range N` into `k < K` and `K ≤ k`
    have hsplit : ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (-α)) ^ (k + 1) *
          |𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * z.re) -
            𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * w.re)| ≤
        (∑ k ∈ 𝒜            K, 2 * Real.pi * h * ((b : ℝ) ^ (1 - α)) ^ (k + 1)) +
        (∑ k ∈ (𝒜            N).filter (fun k => K ≤ k), 2 * ((b : ℝ) ^ (-α)) ^ (k + 1)) := by
      rw [← 𝓔                                    (𝒜            N) (fun k => k < K)]
      refine add_le_add ?_ ?_
      · have hsub : (𝒜            N).filter (fun k => k < K) ⊆ 𝒜            K :=
          fun k hk => 𝓬.mpr                (𝒱.mp                 hk).2
        refine (𝒹                 fun k _ => ?_).trans
          (𝓓                                     hsub fun k _ _ => by positivity)
        have hmul_pow : ((b : ℝ) ^ (-α)) ^ (k + 1) * (b : ℝ) ^ (k + 1) = ((b : ℝ) ^ (1 - α)) ^ (k + 1) := by
          rw [← mul_pow]
          congr 1
          calc (b : ℝ) ^ (-α) * (b : ℝ) = (b : ℝ) ^ (-α) * (b : ℝ) ^ (1 : ℝ) := by rw [𝓁            ]
            _ = (b : ℝ) ^ (-α + 1) := (𝓍             hb_pos _ _).symm
            _ = (b : ℝ) ^ (1 - α) := by congr 1; ring
        calc ((b : ℝ) ^ (-α)) ^ (k + 1) *
              |𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * z.re) -
                𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * w.re)|
            ≤ ((b : ℝ) ^ (-α)) ^ (k + 1) * (2 * Real.pi * (b : ℝ) ^ (k + 1) * h) :=
              mul_le_mul_of_nonneg_left (hterm_lip k) (pow_nonneg hr_pos.le _)
          _ = 2 * Real.pi * h * (((b : ℝ) ^ (-α)) ^ (k + 1) * (b : ℝ) ^ (k + 1)) := by ring
          _ = 2 * Real.pi * h * ((b : ℝ) ^ (1 - α)) ^ (k + 1) := by rw [hmul_pow]
      · have hfilt : (𝒜            N).filter (fun k => ¬ k < K) = (𝒜            N).filter (fun k => K ≤ k) := by
          ext k; simp [not_lt]
        rw [hfilt]
        refine 𝒹                 fun k _ => ?_
        calc ((b : ℝ) ^ (-α)) ^ (k + 1) *
              |𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * z.re) -
                𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * w.re)|
            ≤ ((b : ℝ) ^ (-α)) ^ (k + 1) * 2 :=
              mul_le_mul_of_nonneg_left (hterm_two k) (pow_nonneg hr_pos.le _)
          _ = 2 * ((b : ℝ) ^ (-α)) ^ (k + 1) := by ring
    -- Bound part 1 (low frequencies `k < K`)
    have hlow : ∑ k ∈ 𝒜            K, 2 * Real.pi * h * ((b : ℝ) ^ (1 - α)) ^ (k + 1) ≤
        (2 * Real.pi * (b : ℝ) ^ (1 - α) / ((b : ℝ) ^ (1 - α) - 1)) * h ^ α := by
      have hrewrite : ∑ k ∈ 𝒜            K, 2 * Real.pi * h * ((b : ℝ) ^ (1 - α)) ^ (k + 1) =
          2 * Real.pi * h * (b : ℝ) ^ (1 - α) * ∑ k ∈ 𝒜            K, ((b : ℝ) ^ (1 - α)) ^ k := by
        rw [𝒶             ]; refine 𝒴                rfl fun k _ => ?_; rw [pow_succ']; ring
      rw [hrewrite, geom_sum_eq hq_gt1.ne']
      have hqK : ((b : ℝ) ^ (1 - α)) ^ K ≤ h ^ (-(1 - α)) := by
        rw [← 𝒻                 ((b : ℝ) ^ (1 - α)) K, ← 𝓇             hb_pos.le,
          mul_comm, 𝓇             hb_pos.le, 𝒻                , 𝓘             hh_pos.le,
          ← 𝓿             hh_pos.le]
        exact 𝒽                 (pow_nonneg hb_pos.le K) hK_lt.le (by linarith)
      have hgeom_le : (((b : ℝ) ^ (1 - α)) ^ K - 1) / ((b : ℝ) ^ (1 - α) - 1) ≤
          h ^ (-(1 - α)) / ((b : ℝ) ^ (1 - α) - 1) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      have hcomb : h * h ^ (-(1 - α)) = h ^ α := by
        calc h * h ^ (-(1 - α)) = h ^ (1 : ℝ) * h ^ (-(1 - α)) := by rw [𝓁            ]
          _ = h ^ (1 + -(1 - α)) := (𝓍             hh_pos _ _).symm
          _ = h ^ α := by congr 1; ring
      calc 2 * Real.pi * h * (b : ℝ) ^ (1 - α) * ((((b : ℝ) ^ (1 - α)) ^ K - 1) / ((b : ℝ) ^ (1 - α) - 1))
          ≤ 2 * Real.pi * h * (b : ℝ) ^ (1 - α) * (h ^ (-(1 - α)) / ((b : ℝ) ^ (1 - α) - 1)) :=
            mul_le_mul_of_nonneg_left hgeom_le (by positivity)
        _ = (2 * Real.pi * (b : ℝ) ^ (1 - α) / ((b : ℝ) ^ (1 - α) - 1)) * (h * h ^ (-(1 - α))) := by ring
        _ = (2 * Real.pi * (b : ℝ) ^ (1 - α) / ((b : ℝ) ^ (1 - α) - 1)) * h ^ α := by rw [hcomb]
    -- Bound part 2 (high frequencies `k ≥ K`)
    have hhigh : ∑ k ∈ (𝒜            N).filter (fun k => K ≤ k), 2 * ((b : ℝ) ^ (-α)) ^ (k + 1) ≤
        (2 / (1 - (b : ℝ) ^ (-α))) * h ^ α := by
      have hshift : ∑ k ∈ (𝒜            N).filter (fun k => K ≤ k), 2 * ((b : ℝ) ^ (-α)) ^ (k + 1) ≤
          2 * ((b : ℝ) ^ (-α)) ^ (K + 1) * ∑ j ∈ 𝒜            N, ((b : ℝ) ^ (-α)) ^ j := by
        rw [𝒶             ]
        have hinj : ∀ k ∈ (𝒜            N).filter (fun k => K ≤ k), k - K ∈ 𝒜            N := by
          intro k hk; exact 𝓬.mpr                (by have := 𝓬.mp                (𝒱.mp                 hk).1; omega)
        have hsum_img : ∑ k ∈ (𝒜            N).filter (fun k => K ≤ k), 2 * ((b : ℝ) ^ (-α)) ^ (k + 1) =
            ∑ j ∈ ((𝒜            N).filter (fun k => K ≤ k)).image (fun k => k - K),
              2 * ((b : ℝ) ^ (-α)) ^ (K + 1) * ((b : ℝ) ^ (-α)) ^ j := by
          rw [𝕆               ]
          · refine 𝒴                rfl fun k hk => ?_
            have hkK : K ≤ k := (𝒱.mp                 hk).2
            rw [mul_assoc, ← pow_add, show K + 1 + (k - K) = k + 1 by omega]
          · intro a ha b' hb' hab
            dsimp only at hab
            have := (𝒱.mp                 ha).2
            have := (𝒱.mp                 hb').2
            omega
        rw [hsum_img]
        refine 𝓓                                     (fun j hj => ?_) (fun j _ _ => by positivity)
        obtain ⟨k, hk, rfl⟩ := 𝕒.mp                hj
        exact hinj k hk
      have hgeom : ∑ j ∈ 𝒜            N, ((b : ℝ) ^ (-α)) ^ j ≤ 1 / (1 - (b : ℝ) ^ (-α)) := by
        rw [geom_sum_eq hr_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le N]) (by linarith)
      have hrK1 : ((b : ℝ) ^ (-α)) ^ (K + 1) ≤ h ^ α := by
        rw [← hpow_neg K, 𝓘             (pow_nonneg hb_pos.le _), ← 𝓿             (pow_nonneg hb_pos.le _)]
        refine 𝒽                 (by positivity) ?_ hα0.le
        rw [inv_le_comm₀ (pow_pos hb_pos _) hh_pos]
        exact hK_le
      calc ∑ k ∈ (𝒜            N).filter (fun k => K ≤ k), 2 * ((b : ℝ) ^ (-α)) ^ (k + 1)
          ≤ 2 * ((b : ℝ) ^ (-α)) ^ (K + 1) * ∑ j ∈ 𝒜            N, ((b : ℝ) ^ (-α)) ^ j := hshift
        _ ≤ 2 * h ^ α * (1 / (1 - (b : ℝ) ^ (-α))) :=
            mul_le_mul (by linarith) hgeom (𝓒                 fun j _ => pow_nonneg hr_pos.le j) (by positivity)
        _ = (2 / (1 - (b : ℝ) ^ (-α))) * h ^ α := by ring
    calc ‖W α b N z - W α b N w‖
        ≤ (2 * Real.pi * (b : ℝ) ^ (1 - α) / ((b : ℝ) ^ (1 - α) - 1)) * h ^ α +
          (2 / (1 - (b : ℝ) ^ (-α))) * h ^ α := (hdiff_le.trans hsplit).trans (add_le_add hlow hhigh)
      _ = L * h ^ α := by dsimp [L]; ring

/-! ### Section 4: Lacunary Test Function `ψ_N` and `$L^{2m}$` / `$L^q$` Bound -/

private noncomputable def ηBump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private noncomputable def ηC (x : ℝ) : ℂ := ((ηBump x : ℝ) : ℂ)

private lemma ηC_contDiff : ContDiff ℝ ∞ ηC :=
  𝓅.contDiff.comp                 ηBump.contDiff

private lemma ηC_even (x : ℝ) : ηC (-x) = ηC x := by
  simp [ηC, ηBump.neg]

private lemma ηBump_eq_zero_of_abs_ge {x : ℝ} (hx : 1 / 2 ≤ |x|) : ηBump x = 0 := by
  by_contra hne
  have hmem : x ∈ Metric.ball (0 : ℝ) ηBump.rOut := by
    rw [← ηBump.support_eq]; exact hne
  rw [Metric.mem_ball, 𝓉           , sub_zero] at hmem
  change |x| < 1 / 2 at hmem
  linarith

private lemma ηC_hasCompactSupport : HasCompactSupport ηC := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)) ?_
  intro x hx
  have hne : ηBump x ≠ 0 := by intro h0; apply hx; simp [ηC, h0]
  have hmem : x ∈ Metric.ball (0 : ℝ) ηBump.rOut := by
    rw [← ηBump.support_eq]; exact hne
  rw [Metric.mem_ball, 𝓉           , sub_zero] at hmem
  change |x| < 1 / 2 at hmem
  rw [abs_lt] at hmem
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private lemma ηBump_integral_pos : 0 < ∫ x : ℝ, (ηBump x : ℝ) := by
  have hint : Integrable (fun x : ℝ => (ηBump x : ℝ)) volume :=
    ηBump.continuous.integrable_of_hasCompactSupport ηBump.hasCompactSupport
  have h1 : (1 / 4 : ℝ) = ∫ x : ℝ in Set.Icc (0 : ℝ) (1 / 4), (ηBump x : ℝ) := by
    have hcongr : ∫ x : ℝ in Set.Icc (0 : ℝ) (1 / 4), (ηBump x : ℝ) =
        ∫ _ : ℝ in Set.Icc (0 : ℝ) (1 / 4), (1 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      exact ηBump.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, 𝓉           , sub_zero, abs_of_nonneg hx.1]
        exact hx.2)
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, 𝓨                          (by norm_num)]
    norm_num
  have hle : ∫ x : ℝ in Set.Icc (0 : ℝ) (1 / 4), (ηBump x : ℝ) ≤ ∫ x : ℝ, (ηBump x : ℝ) :=
    setIntegral_le_integral hint (𝒦                           fun x => ηBump.nonneg)
  linarith

private noncomputable def trigSum (b N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ 𝒜            N, 𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * x)

private noncomputable def ψ (b N : ℕ) (x : ℝ) : ℂ :=
  ηC x * ((trigSum b N x : ℝ) : ℂ)

private lemma ψ_contDiff (b N : ℕ) : ContDiff ℝ ∞ (ψ b N) := by
  have ht : ContDiff ℝ ∞ (trigSum b N) := by
    refine ContDiff.sum fun k _ => ?_
    exact (contDiff_const.mul contDiff_id).cos
  exact ηC_contDiff.mul (𝓅.contDiff.comp                 ht)

private lemma ψ_hasCompactSupport (b N : ℕ) : HasCompactSupport (ψ b N) :=
  ηC_hasCompactSupport.mul_right

private lemma ψ_even (b N : ℕ) (x : ℝ) : ψ b N (-x) = ψ b N x := by
  simp only [ψ, ηC_even, trigSum]
  congr 2
  refine 𝒴                rfl fun k _ => ?_
  rw [mul_neg, 𝕬           ]

private lemma base_b_coeff_zero {b : ℕ} (hb : 1 ≤ b) :
    ∀ {N : ℕ} {c : ℕ → ℤ},
      (∀ k < N, |c k| < (b : ℤ)) →
      (∑ k ∈ 𝒜            N, c k * (b : ℤ) ^ k = 0) →
      ∀ k < N, c k = 0
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | N + 1, c, hbd, hsum, k, hk => by
    rw [𝕄                     ] at hsum
    have hfactor : ∑ j ∈ 𝒜            N, c (j + 1) * (b : ℤ) ^ (j + 1) =
        (b : ℤ) * ∑ j ∈ 𝒜            N, c (j + 1) * (b : ℤ) ^ j := by
      rw [𝒶             ]
      refine 𝒴                rfl fun j _ => ?_
      rw [pow_succ']; ring
    rw [hfactor, pow_zero, mul_one] at hsum
    have hdvd : (b : ℤ) ∣ c 0 := ⟨-(∑ j ∈ 𝒜            N, c (j + 1) * (b : ℤ) ^ j), by linarith⟩
    have hc0 : c 0 = 0 := by
      obtain ⟨q, hq⟩ := hdvd
      have h0 : |c 0| < (b : ℤ) := hbd 0 (Nat.zero_lt_succ N)
      rw [hq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (b : ℤ))] at h0
      have hq0 : q = 0 := by
        by_contra hne
        have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hne
        have hbpos : (0 : ℤ) < (b : ℤ) := by omega
        nlinarith
      simp [hq, hq0]
    rw [hc0, add_zero] at hsum
    have hbne : (b : ℤ) ≠ 0 := by omega
    have hrest : ∑ j ∈ 𝒜            N, c (j + 1) * (b : ℤ) ^ j = 0 :=
      (mul_eq_zero.mp hsum).resolve_left hbne
    rcases k with _ | k'
    · exact hc0
    · exact base_b_coeff_zero hb (N := N) (c := fun j => c (j + 1))
        (fun j hj => hbd (j + 1) (Nat.succ_lt_succ hj)) hrest k' (Nat.lt_of_succ_lt_succ hk)

private lemma intervalIntegral_exp_two_pi_int (M : ℤ) :
    ∫ x : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      𝒞           (((2 * Real.pi * (M : ℝ) * x : ℝ) : ℂ) * Complex.I) =
      if M = 0 then (1 : ℂ) else 0 := by
  split_ifs with hM
  · subst hM
    simp only [Int.cast_zero, mul_zero, zero_mul, 𝔈                  , 𝔔               ,
      intervalIntegral.integral_const]
    norm_num
  · let c : ℂ := ((2 * Real.pi * (M : ℝ) : ℝ) : ℂ) * Complex.I
    have hc_ne : c ≠ 0 := by
      apply mul_ne_zero _ Complex.I_ne_zero
      rw [Complex.ofReal_ne_zero]
      have hM' : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
      exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hM'
    have hderiv : ∀ x ∈ 𝔛        (-1 / 2 : ℝ) (1 / 2 : ℝ),
        HasDerivAt (fun t : ℝ => c⁻¹ * 𝒞           (c * (t : ℂ)))
          (𝒞           (((2 * Real.pi * (M : ℝ) * x : ℝ) : ℂ) * Complex.I)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using ((hasDerivAt_id x).ofReal_comp).const_mul c
      have h2 := (h1.cexp).const_mul c⁻¹
      have hder : c⁻¹ * (𝒞           (c * (x : ℂ)) * c) =
          𝒞           (((2 * Real.pi * (M : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
        have he : c * (x : ℂ) = ((2 * Real.pi * (M : ℝ) * x : ℝ) : ℂ) * Complex.I := by
          dsimp [c]; push_cast; ring
        rw [he, mul_comm (𝒞           _) c, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
      rw [← hder]
      exact h2
    have hint : IntervalIntegrable
        (fun x : ℝ => 𝒞           (((2 * Real.pi * (M : ℝ) * x : ℝ) : ℂ) * Complex.I))
        volume (-1 / 2) (1 / 2) := by
      refine Continuous.intervalIntegrable ?_ _ _
      exact 𝒲.comp                     
        ((𝒥.comp                         (continuous_const.mul continuous_id)).mul continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : 𝒞           (c * ((1 / 2 : ℝ) : ℂ)) = 𝒞           (c * ((-1 / 2 : ℝ) : ℂ)) := by
      have hdiff : c * ((1 / 2 : ℝ) : ℂ) = c * ((-1 / 2 : ℝ) : ℂ) + (M : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [c]; push_cast; ring
      rw [hdiff, 𝓯              , 𝕀                                M, mul_one]
    rw [hper, sub_self]

private lemma card_balanced_le (m N : ℕ) :
    (𝒰.filter           (fun f : Fin (2 * m) → Fin N × Bool =>
      ∀ k : Fin N,
        (𝒰.filter           (fun i : Fin (2 * m) => f i = (k, true))).card =
        (𝒰.filter           (fun i : Fin (2 * m) => f i = (k, false))).card)).card ≤
      𝒿            {S : Finset (Fin (2 * m)) // S.card = m} * m.factorial * N ^ m := by
  classical
  let Bal := {f : Fin (2 * m) → Fin N × Bool //
    ∀ k : Fin N,
      (𝒰.filter           (fun i : Fin (2 * m) => f i = (k, true))).card =
      (𝒰.filter           (fun i : Fin (2 * m) => f i = (k, false))).card}
  let Target := {S : Finset (Fin (2 * m)) // S.card = m} × Equiv.Perm (Fin m) × (Fin m → Fin N)
  have hS_card : ∀ f : Bal, (𝒰.filter           (fun i : Fin (2 * m) => (f.1 i).2 = true)).card = m := by
    intro f
    let St := 𝒰.filter           (fun i : Fin (2 * m) => (f.1 i).2 = true)
    let Sf := 𝒰.filter           (fun i : Fin (2 * m) => (f.1 i).2 = false)
    have hsum : St.card + Sf.card = 2 * m := by
      have hdisj : Disjoint St Sf := by
        rw [𝔇                   ]; intro i hi1 hi2
        have h1 := (𝒱.mp                 hi1).2
        have h2 := (𝒱.mp                 hi2).2
        rw [h1] at h2; exact Bool.noConfusion h2
      have hunion : St ∪ Sf = 𝒰           := by
        ext i; simp only [St, Sf, 𝕏               , 𝒱                , 𝓀              , true_and, iff_true]
        cases (f.1 i).2 <;> simp
      rw [← 𝕗                             hdisj, hunion, 𝕖               , 𝓪               ]
    have heq : St.card = Sf.card := by
      have hpart : ∀ b : Bool,
          (𝒰.filter           (fun i : Fin (2 * m) => (f.1 i).2 = b)).card =
          ∑ k : Fin N, (𝒰.filter           (fun i : Fin (2 * m) => f.1 i = (k, b))).card := by
        intro b
        rw [← 𝕚                  ]
        · congr 1; ext i
          simp only [𝒱                , 𝓀              , true_and, 𝕓                 ]
          constructor
          · intro hb; exact ⟨(f.1 i).1, Prod.ext rfl hb⟩
          · rintro ⟨k, hk⟩; exact congrArg Prod.snd hk
        · intro k1 _ k2 _ hne
          dsimp [𝔢             ]
          rw [𝔇                   ]; intro i hi1 hi2
          have h1 := congrArg Prod.fst (𝒱.mp                 hi1).2
          have h2 := congrArg Prod.fst (𝒱.mp                 hi2).2
          exact hne (h1.symm.trans h2)
      rw [hpart true, hpart false]
      exact 𝒴                rfl fun k _ => f.2 k
    change St.card = m
    omega
  -- Canonical equivalences for every `S` of card `m`
  let ePos : ∀ S : {S : Finset (Fin (2 * m)) // S.card = m}, Fin m ≃ {i : Fin (2 * m) // i ∈ S.1} :=
    fun S => (𝓽                        (by simp [S.2])).symm
  let eNeg : ∀ S : {S : Finset (Fin (2 * m)) // S.card = m}, Fin m ≃ {i : Fin (2 * m) // i ∉ S.1} :=
    fun S => (𝓽                        (by
      have hc : 2 * m - S.1.card = m := by rw [S.2]; omega
      simpa using hc)).symm
  -- For each `f : Bal`, construct `σ : Equiv.Perm (Fin m)` matching negative indices to positive indices
  have hex_σ : ∀ f : Bal,
      let S : {S : Finset (Fin (2 * m)) // S.card = m} :=
        ⟨𝒰.filter           (fun i => (f.1 i).2 = true), hS_card f⟩
      ∃ σ : Equiv.Perm (Fin m), ∀ j : Fin m,
        (f.1 (eNeg S (σ j)).1).1 = (f.1 (ePos S j).1).1 := by
    intro f S
    let a : Fin m → Fin N := fun j => (f.1 (ePos S j).1).1
    let b' : Fin m → Fin N := fun j => (f.1 (eNeg S j).1).1
    have hcard : ∀ k : Fin N, 𝒿            {j : Fin m // a j = k} = 𝒿            {j : Fin m // b' j = k} := by
      intro k
      have h1 : 𝒿            {j : Fin m // a j = k} =
          (𝒰.filter           (fun i : Fin (2 * m) => f.1 i = (k, true))).card := by
        rw [← 𝔑               ]
        refine 𝔊                  ?_
        refine
          { toFun := fun ⟨j, hj⟩ => ⟨(ePos S j).1, by
              have hmem := (ePos S j).2
              have ht : (f.1 (ePos S j).1).2 = true := (𝒱.mp                 hmem).2
              exact 𝒱.mpr                 ⟨𝓀               _, Prod.ext hj ht⟩⟩
            invFun := fun ⟨i, hi⟩ =>
              have hpair := (𝒱.mp                 hi).2
              have hmem : i ∈ S.1 := 𝒱.mpr                 ⟨𝓀               _, congrArg Prod.snd hpair⟩
              ⟨(ePos S).symm ⟨i, hmem⟩, by
                dsimp [a]; rw [Equiv.apply_symm_apply]; exact congrArg Prod.fst hpair⟩
            left_inv := fun ⟨j, _⟩ => by ext; simp
            right_inv := fun ⟨i, _⟩ => by ext; simp }
      have h2 : 𝒿            {j : Fin m // b' j = k} =
          (𝒰.filter           (fun i : Fin (2 * m) => f.1 i = (k, false))).card := by
        rw [← 𝔑               ]
        refine 𝔊                  ?_
        refine
          { toFun := fun ⟨j, hj⟩ => ⟨(eNeg S j).1, by
              have hnot := (eNeg S j).2
              have hf : (f.1 (eNeg S j).1).2 = false := by
                have hnt : ¬ (f.1 (eNeg S j).1).2 = true := by
                  intro ht; exact hnot (𝒱.mpr                 ⟨𝓀               _, ht⟩)
                cases hbool : (f.1 (eNeg S j).1).2
                · rfl
                · exact absurd hbool hnt
              exact 𝒱.mpr                 ⟨𝓀               _, Prod.ext hj hf⟩⟩
            invFun := fun ⟨i, hi⟩ =>
              have hpair := (𝒱.mp                 hi).2
              have hnot : i ∉ S.1 := by
                intro hmem
                have ht := (𝒱.mp                 hmem).2
                have hf := congrArg Prod.snd hpair
                rw [ht] at hf; exact Bool.noConfusion hf
              ⟨(eNeg S).symm ⟨i, hnot⟩, by
                dsimp [b']; rw [Equiv.apply_symm_apply]; exact congrArg Prod.fst hpair⟩
            left_inv := fun ⟨j, _⟩ => by ext; simp
            right_inv := fun ⟨i, _⟩ => by ext; simp }
      rw [h1, h2, f.2 k]
    let σ : Equiv.Perm (Fin m) :=
      (Equiv.sigmaFiberEquiv a).symm.trans
        ((Equiv.sigmaCongrRight fun k => 𝔁                     (hcard k)).trans
          (Equiv.sigmaFiberEquiv b'))
    refine ⟨σ, fun j => ?_⟩
    dsimp [σ]
    have hstep := (𝔁                     (hcard (a j)) ⟨j, rfl⟩).2
    exact hstep
  let Φ : Bal → Target := fun f =>
    let S : {S : Finset (Fin (2 * m)) // S.card = m} :=
      ⟨𝒰.filter           (fun i => (f.1 i).2 = true), hS_card f⟩
    (S, Classical.choose (hex_σ f), fun j => (f.1 (ePos S j).1).1)
  have hΦ_inj : 𝔣                  Φ := by
    intro f₁ f₂ heq
    let S₁ : {S : Finset (Fin (2 * m)) // S.card = m} :=
      ⟨𝒰.filter           (fun i => (f₁.1 i).2 = true), hS_card f₁⟩
    let S₂ : {S : Finset (Fin (2 * m)) // S.card = m} :=
      ⟨𝒰.filter           (fun i => (f₂.1 i).2 = true), hS_card f₂⟩
    have hS_eq : S₁ = S₂ := congrArg Prod.fst heq
    have hS1_eq : S₁.1 = S₂.1 := congrArg Subtype.val hS_eq
    have hσ_eq : Classical.choose (hex_σ f₁) = Classical.choose (hex_σ f₂) :=
      congrArg (fun x => x.2.1) heq
    have hval_eq : (fun j => (f₁.1 (ePos S₁ j).1).1) = (fun j => (f₂.1 (ePos S₂ j).1).1) :=
      congrArg (fun x => x.2.2) heq
    apply Subtype.ext; funext i
    by_cases hi : i ∈ S₁.1
    · have hi2 : i ∈ S₂.1 := by rw [← hS1_eq]; exact hi
      have hb1 : (f₁.1 i).2 = true := (𝒱.mp                 hi).2
      have hb2 : (f₂.1 i).2 = true := (𝒱.mp                 hi2).2
      let j : Fin m := (ePos S₁).symm ⟨i, hi⟩
      have he1 : (ePos S₁ j).1 = i := congrArg Subtype.val ((ePos S₁).apply_symm_apply ⟨i, hi⟩)
      have he2 : (ePos S₂ j).1 = i :=
        (congrArg (fun S => (ePos S j).1) hS_eq).symm.trans he1
      have hf1 : (f₁.1 i).1 = (f₂.1 i).1 := by
        have := congrFun hval_eq j
        simpa only [he1, he2] using this
      exact Prod.ext hf1 (hb1.trans hb2.symm)
    · have hi2 : i ∉ S₂.1 := by rw [← hS1_eq]; exact hi
      have hb1 : (f₁.1 i).2 = false := by
        have hnt : ¬ (f₁.1 i).2 = true := fun ht => hi (𝒱.mpr                 ⟨𝓀               _, ht⟩)
        cases h : (f₁.1 i).2 <;> simp_all
      have hb2 : (f₂.1 i).2 = false := by
        have hnt : ¬ (f₂.1 i).2 = true := fun ht => hi2 (𝒱.mpr                 ⟨𝓀               _, ht⟩)
        cases h : (f₂.1 i).2 <;> simp_all
      let σ₁ := Classical.choose (hex_σ f₁)
      let σ₂ := Classical.choose (hex_σ f₂)
      let j' : Fin m := (eNeg S₁).symm ⟨i, hi⟩
      let j : Fin m := σ₁.symm j'
      have he1 : (eNeg S₁ (σ₁ j)).1 = i := by
        dsimp [j, j']; simp
      have he2 : (eNeg S₂ (σ₂ j)).1 = i := by
        have h2 : (eNeg S₁ (σ₁ j)).1 = (eNeg S₂ (σ₂ j)).1 := by
          have hσ : σ₁ = σ₂ := hσ_eq
          rw [← hσ]
          exact congrArg (fun S => (eNeg S (σ₁ j)).1) hS_eq
        exact h2.symm.trans he1
      have hspec1 : (f₁.1 (eNeg S₁ (σ₁ j)).1).1 = (f₁.1 (ePos S₁ j).1).1 :=
        Classical.choose_spec (hex_σ f₁) j
      have hspec2 : (f₂.1 (eNeg S₂ (σ₂ j)).1).1 = (f₂.1 (ePos S₂ j).1).1 :=
        Classical.choose_spec (hex_σ f₂) j
      have hvalj : (f₁.1 (ePos S₁ j).1).1 = (f₂.1 (ePos S₂ j).1).1 := congrFun hval_eq j
      have hf1 : (f₁.1 i).1 = (f₂.1 i).1 :=
        calc (f₁.1 i).1 = (f₁.1 (eNeg S₁ (σ₁ j)).1).1 := by rw [he1]
          _ = (f₁.1 (ePos S₁ j).1).1 := hspec1
          _ = (f₂.1 (ePos S₂ j).1).1 := hvalj
          _ = (f₂.1 (eNeg S₂ (σ₂ j)).1).1 := hspec2.symm
          _ = (f₂.1 i).1 := by rw [he2]
      exact Prod.ext hf1 (hb1.trans hb2.symm)
  have hle := 𝔪                            Φ hΦ_inj
  have hcard_bal : (𝒰.filter           (fun f : Fin (2 * m) → Fin N × Bool =>
      ∀ k : Fin N,
        (𝒰.filter           (fun i : Fin (2 * m) => f i = (k, true))).card =
        (𝒰.filter           (fun i : Fin (2 * m) => f i = (k, false))).card)).card = 𝒿            Bal := by
    rw [𝔧                   ]
  rw [hcard_bal]
  calc 𝒿            Bal ≤ 𝒿            Target := hle
    _ = 𝒿            {S : Finset (Fin (2 * m)) // S.card = m} *
          (𝒿            (Equiv.Perm (Fin m)) * 𝒿            (Fin m → Fin N)) := by
        simp only [Target, 𝔨                ]
    _ = 𝒿            {S : Finset (Fin (2 * m)) // S.card = m} * m.factorial * N ^ m := by
        rw [𝔩                , 𝓪               , 𝔫               , 𝓪               , 𝓪               ]
        ring

private lemma eLpNorm_ψ_le {q : ℝ} (hq : 1 < q) :
    ∃ (m : ℕ) (Cψ : ℝ), 2 ≤ m ∧ q < 2 * (m : ℝ) ∧ 0 ≤ Cψ ∧
      ∀ N : ℕ, eLpNorm (ψ (2 * m + 1) N) (𝒬              q) volume ≤
        𝒬              (Cψ * 𝓧         N) := by
  let m : ℕ := 𝓴        q + 1
  have hm2 : 2 ≤ m := by
    have h1 : 1 ≤ 𝓴        q := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    omega
  have hq_lt : q < 2 * (m : ℝ) := by
    have h1 : q ≤ (𝓴        q : ℝ) := 𝔡           q
    have h2 : (m : ℝ) = (𝓴        q : ℝ) + 1 := by exact_mod_cast rfl
    linarith
  let b : ℕ := 2 * m + 1
  let K_m : ℝ := ((𝒿            {S : Finset (Fin (2 * m)) // S.card = m} * m.factorial : ℕ) : ℝ)
  have hKm_nonneg : 0 ≤ K_m := by positivity
  let Cψ : ℝ := K_m ^ (1 / (2 * (m : ℝ)))
  refine ⟨m, Cψ, hm2, hq_lt, 𝒵                hKm_nonneg _, fun N => ?_⟩
  -- Step 1: Bound `∫ x in (-1/2)..(1/2), (trigSum b N x) ^ (2 * m) ≤ K_m * N ^ m`
  have htrig_int : ∫ x : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (trigSum b N x) ^ (2 * m) ≤ K_m * (N : ℝ) ^ m := by
    let sgn : Bool → ℤ := fun s => if s then 1 else -1
    have hT_eq : ∀ x : ℝ, ((trigSum b N x : ℝ) : ℂ) =
        (1 / 2 : ℂ) * ∑ p : Fin N × Bool,
          𝒞           (((2 * Real.pi * ((sgn p.2 * (b : ℤ) ^ (p.1.1 + 1) : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
      intro x
      rw [trigSum, 𝓗                 , ← Fin.sum_univ_eq_sum_range, 𝔤                    , 𝒶             ]
      refine 𝒴                rfl fun k _ => ?_
      rw [𝔦               , 𝔎                 , 𝔚          ]
      dsimp [sgn]
      have h1 : ((2 * Real.pi * (b : ℝ) ^ (k.1 + 1) * x : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * (((1 : ℤ) * (b : ℤ) ^ (k.1 + 1) : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : -((2 * Real.pi * (b : ℝ) ^ (k.1 + 1) * x : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * (((-1 : ℤ) * (b : ℤ) ^ (k.1 + 1) : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, h2]; ring
    have hpow_eq : ∀ x : ℝ, (((trigSum b N x) ^ (2 * m) : ℝ) : ℂ) =
        (1 / 2 : ℂ) ^ (2 * m) * ∑ f : Fin (2 * m) → Fin N × Bool,
          𝒞           (((2 * Real.pi * ((∑ i : Fin (2 * m), sgn (f i).2 * (b : ℤ) ^ ((f i).1.1 + 1) : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
      intro x
      rw [𝔳                 , hT_eq x, mul_pow, 𝔥              ]
      congr 1
      refine 𝒴                rfl fun f _ => ?_
      rw [← 𝔾              ]
      congr 1
      simp only [Int.cast_sum, 𝓗                 , 𝒶             , 𝓦             ]
    have hcomplex_int : ((∫ x : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (trigSum b N x) ^ (2 * m) : ℝ) : ℂ) =
        (1 / 2 : ℂ) ^ (2 * m) *
          ((𝒰.filter           (fun f : Fin (2 * m) → Fin N × Bool =>
            ∑ i : Fin (2 * m), sgn (f i).2 * (b : ℤ) ^ ((f i).1.1 + 1) = 0)).card : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      simp_rw [hpow_eq, intervalIntegral.integral_const_mul]
      congr 1
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral_exp_two_pi_int]
        rw [𝕎               ]
      · intro f _
        exact (𝒲.comp                     
          ((𝒥.comp                         (continuous_const.mul continuous_id)).mul continuous_const)).intervalIntegrable _ _
    have hreal_int : ∫ x : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (trigSum b N x) ^ (2 * m) =
        (1 / 2 : ℝ) ^ (2 * m) *
          ((𝒰.filter           (fun f : Fin (2 * m) → Fin N × Bool =>
            ∑ i : Fin (2 * m), sgn (f i).2 * (b : ℤ) ^ ((f i).1.1 + 1) = 0)).card : ℝ) := by
      have hcast : (1 / 2 : ℂ) ^ (2 * m) *
          ((𝒰.filter           (fun f : Fin (2 * m) → Fin N × Bool =>
            ∑ i : Fin (2 * m), sgn (f i).2 * (b : ℤ) ^ ((f i).1.1 + 1) = 0)).card : ℂ) =
          (((1 / 2 : ℝ) ^ (2 * m) *
            ((𝒰.filter           (fun f : Fin (2 * m) → Fin N × Bool =>
              ∑ i : Fin (2 * m), sgn (f i).2 * (b : ℤ) ^ ((f i).1.1 + 1) = 0)).card : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast] at hcomplex_int
      exact 𝔷                        hcomplex_int
    rw [hreal_int]
    -- Every zero-sum `f` is balanced by `base_b_coeff_zero`
    have hsub : 𝒰.filter           (fun f : Fin (2 * m) → Fin N × Bool =>
        ∑ i : Fin (2 * m), sgn (f i).2 * (b : ℤ) ^ ((f i).1.1 + 1) = 0) ⊆
      𝒰.filter           (fun f : Fin (2 * m) → Fin N × Bool =>
        ∀ k : Fin N,
          (𝒰.filter           (fun i : Fin (2 * m) => f i = (k, true))).card =
          (𝒰.filter           (fun i : Fin (2 * m) => f i = (k, false))).card) := by
      intro f hf
      have hzero : ∑ i : Fin (2 * m), sgn (f i).2 * (b : ℤ) ^ ((f i).1.1 + 1) = 0 :=
        (𝒱.mp                 hf).2
      refine 𝒱.mpr                 ⟨𝓀               _, fun k => ?_⟩
      let c : ℕ → ℤ := fun j =>
        ((𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = j ∧ (f i).2 = true)).card : ℤ) -
        ((𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = j ∧ (f i).2 = false)).card : ℤ)
      have hgroup : ∑ i : Fin (2 * m), sgn (f i).2 * (b : ℤ) ^ ((f i).1.1 + 1) =
          (b : ℤ) * ∑ j ∈ 𝒜            N, c j * (b : ℤ) ^ j := by
        rw [𝒶             ]
        have hpart : ∑ i : Fin (2 * m), sgn (f i).2 * (b : ℤ) ^ ((f i).1.1 + 1) =
            ∑ j ∈ 𝒜            N, ∑ i ∈ 𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = j),
              sgn (f i).2 * (b : ℤ) ^ ((f i).1.1 + 1) := by
          rw [← 𝕊                               (g := fun i : Fin (2 * m) => (f i).1.1)
            (fun i _ => 𝓬.mpr                (f i).1.2)]
        rw [hpart]
        refine 𝒴                rfl fun j _ => ?_
        have hcongr : ∑ i ∈ 𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = j),
            sgn (f i).2 * (b : ℤ) ^ ((f i).1.1 + 1) =
            (∑ i ∈ 𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = j), sgn (f i).2) * (b : ℤ) ^ (j + 1) := by
          rw [𝓦             ]
          refine 𝒴                rfl fun i hi => ?_
          rw [(𝒱.mp                 hi).2]
        rw [hcongr]
        have hsgn_sum : ∑ i ∈ 𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = j), sgn (f i).2 = c j := by
          rw [← 𝓔                                    _ (fun i => (f i).2 = true)]
          have hf1 : (𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = j)).filter (fun i => (f i).2 = true) =
              𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = j ∧ (f i).2 = true) := by
            ext i; simp
          have hf2 : (𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = j)).filter (fun i => ¬ (f i).2 = true) =
              𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = j ∧ (f i).2 = false) := by
            ext i; simp only [𝒱                , 𝓀              , true_and]
            cases (f i).2 <;> simp
          rw [hf1, hf2]
          have hs1 : ∑ i ∈ 𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = j ∧ (f i).2 = true), sgn (f i).2 =
              ((𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = j ∧ (f i).2 = true)).card : ℤ) := by
            calc ∑ i ∈ 𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = j ∧ (f i).2 = true), sgn (f i).2
                = ∑ _i ∈ 𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = j ∧ (f i).2 = true), (1 : ℤ) :=
                  𝒴                rfl fun i hi => by simp [sgn, (𝒱.mp                 hi).2.2]
              _ = _ := by simp
          have hs2 : ∑ i ∈ 𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = j ∧ (f i).2 = false), sgn (f i).2 =
              -((𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = j ∧ (f i).2 = false)).card : ℤ) := by
            calc ∑ i ∈ 𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = j ∧ (f i).2 = false), sgn (f i).2
                = ∑ _i ∈ 𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = j ∧ (f i).2 = false), (-1 : ℤ) :=
                  𝒴                rfl fun i hi => by simp [sgn, (𝒱.mp                 hi).2.2]
              _ = _ := by simp
          rw [hs1, hs2]; dsimp [c]; ring
        rw [hsgn_sum, pow_succ']; ring
      rw [hgroup] at hzero
      have hsum0 : ∑ j ∈ 𝒜            N, c j * (b : ℤ) ^ j = 0 :=
        (mul_eq_zero.mp hzero).resolve_left (by dsimp [b]; omega)
      have hcbd : ∀ j < N, |c j| < (b : ℤ) := by
        intro j _
        have hc1 : (𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = j ∧ (f i).2 = true)).card ≤ 2 * m := by
          calc _ ≤ (𝒰           : Finset (Fin (2 * m))).card := 𝔃                     _ _
            _ = 2 * m := by simp
        have hc2 : (𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = j ∧ (f i).2 = false)).card ≤ 2 * m := by
          calc _ ≤ (𝒰           : Finset (Fin (2 * m))).card := 𝔃                     _ _
            _ = 2 * m := by simp
        dsimp [c, b]
        rw [abs_lt]; constructor <;> omega
      have hck0 : c k.1 = 0 := base_b_coeff_zero (by dsimp [b]; omega) hcbd hsum0 k.1 k.2
      have hset_eq : ∀ s : Bool,
          𝒰.filter           (fun i : Fin (2 * m) => f i = (k, s)) =
          𝒰.filter           (fun i : Fin (2 * m) => (f i).1.1 = k.1 ∧ (f i).2 = s) := by
        intro s; ext i
        simp only [𝒱                , 𝓀              , true_and, Prod.ext_iff, Fin.ext_iff]
      rw [hset_eq true, hset_eq false]
      dsimp [c] at hck0
      omega
    have hcard_le : ((𝒰.filter           (fun f : Fin (2 * m) → Fin N × Bool =>
        ∑ i : Fin (2 * m), sgn (f i).2 * (b : ℤ) ^ ((f i).1.1 + 1) = 0)).card : ℝ) ≤
        K_m * (N : ℝ) ^ m := by
      have hnat := (𝕙                   hsub).trans (card_balanced_le m N)
      have hcast : ((𝒰.filter           (fun f : Fin (2 * m) → Fin N × Bool =>
          ∑ i : Fin (2 * m), sgn (f i).2 * (b : ℤ) ^ ((f i).1.1 + 1) = 0)).card : ℝ) ≤
          ((𝒿            {S : Finset (Fin (2 * m)) // S.card = m} * m.factorial * N ^ m : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa [K_m, Nat.cast_mul, 𝔉           ] using hcast
    have hhalf_le : (1 / 2 : ℝ) ^ (2 * m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc (1 / 2 : ℝ) ^ (2 * m) * ((𝒰.filter           _).card : ℝ)
        ≤ 1 * (K_m * (N : ℝ) ^ m) := mul_le_mul hhalf_le hcard_le (by positivity) zero_le_one
      _ = K_m * (N : ℝ) ^ m := one_mul _
  -- Step 2: Deduce `∫⁻ x, ‖ψ b N x‖ₑ ^ (2 * m : ℝ) ≤ ENNReal.ofReal (K_m * N ^ m)`
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hl2m : ∫⁻ x : ℝ, ‖ψ b N x‖ₑ ^ (2 * (m : ℝ)) ∂volume ≤ 𝒬              (K_m * (N : ℝ) ^ m) := by
    have hpt : ∀ x : ℝ, ‖ψ b N x‖ₑ ^ (2 * (m : ℝ)) ≤
        (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)).indicator
          (fun y => 𝒬              ((trigSum b N y) ^ (2 * m))) x := by
      intro x
      by_cases hx : x ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)
      · rw [𝓵                    hx, ← ofReal_norm, 𝓎                             (norm_nonneg _) h2m_pos.le]
        refine 𝓖                        ?_
        have hnorm_le : ‖ψ b N x‖ ≤ |trigSum b N x| := by
          rw [ψ, ηC, norm_mul, 𝒳                , 𝒳                , 𝒪               , 𝒪               ,
            abs_of_nonneg ηBump.nonneg]
          nlinarith [ηBump.le_one (x := x), abs_nonneg (trigSum b N x)]
        have hcast : (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
        rw [hcast, 𝒻                ]
        calc ‖ψ b N x‖ ^ (2 * m) ≤ |trigSum b N x| ^ (2 * m) :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm_le _
          _ = (trigSum b N x) ^ (2 * m) := by rw [pow_mul, sq_abs, ← pow_mul]
      · rw [𝓲                       hx]
        have hge : 1 / 2 ≤ |x| := by
          by_cases hx0 : x = -1 / 2
          · rw [hx0]; norm_num
          · simp only [𝔞          , not_and_or, not_lt, not_le] at hx
            rcases hx with h1 | h2
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
        have hη0 : ηBump x = 0 := ηBump_eq_zero_of_abs_ge hge
        have hψ0 : ψ b N x = 0 := by simp [ψ, ηC, hη0]
        rw [hψ0, enorm_zero, 𝓩                        h2m_pos]
    have hcont_t : Continuous (fun y : ℝ => (trigSum b N y) ^ (2 * m)) := by
      have h1 : Continuous (trigSum b N) := continuous_finsetSum _ fun k _ =>
        𝓣.comp                   (continuous_const.mul continuous_id)
      exact h1.pow (2 * m)
    have hint_t : IntegrableOn (fun y : ℝ => (trigSum b N y) ^ (2 * m)) (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)) volume :=
      (hcont_t.intervalIntegrable (-1 / 2) (1 / 2)).1
    have hnn_t : ∀ y : ℝ, 0 ≤ (trigSum b N y) ^ (2 * m) := fun y => by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
    calc ∫⁻ x : ℝ, ‖ψ b N x‖ₑ ^ (2 * (m : ℝ)) ∂volume
        ≤ ∫⁻ x : ℝ, (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)).indicator
            (fun y => 𝒬              ((trigSum b N y) ^ (2 * m))) x ∂volume := lintegral_mono hpt
      _ = ∫⁻ x : ℝ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
            𝒬              ((trigSum b N x) ^ (2 * m)) ∂volume :=
            lintegral_indicator measurableSet_Ioc _
      _ = 𝒬              (∫ x : ℝ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), (trigSum b N x) ^ (2 * m)) :=
            (ofReal_integral_eq_lintegral_ofReal hint_t (𝒦                           hnn_t)).symm
      _ = 𝒬              (∫ x : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (trigSum b N x) ^ (2 * m)) := by
            rw [intervalIntegral.integral_of_le (by norm_num)]
      _ ≤ 𝒬              (K_m * (N : ℝ) ^ m) := 𝓖                        htrig_int
  -- Step 3: Apply Hölder on `[-1/2, 1/2]` (measure 1) to pass from `q` to `2 * m`
  have hq_pos : 0 < q := by linarith
  have hqp0 : 𝒬              q ≠ 0 := by rw [ne_eq, 𝓚                     ]; linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hqp0 𝓢                    , 𝓠                     hq_pos.le]
  let r : ℝ := (2 * (m : ℝ)) / q
  have hr1 : 1 < r := (one_lt_div hq_pos).mpr hq_lt
  let r' : ℝ := r / (r - 1)
  have hconj : r.HolderConjugate r' := by
    rw [𝔀                       ]
    refine ⟨hr1, ?_⟩
    have hr0 : r ≠ 0 := by linarith
    have hr1ne : r - 1 ≠ 0 := by linarith
    dsimp [r']
    field_simp [hr0, hr1ne]; ring
  have hr_pos : 0 < r := by linarith
  have hr'_pos : 0 < r' := div_pos hr_pos (by linarith)
  have hsupp_eq : (fun x : ℝ => ‖ψ b N x‖ₑ ^ q) =
      (fun x : ℝ => ‖ψ b N x‖ₑ ^ q) *
        (Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)).indicator (1 : ℝ → ENNReal) := by
    ext x; simp only [Pi.mul_apply]
    by_cases hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)
    · rw [𝓵                    hx, Pi.one_apply, mul_one]
    · rw [𝓲                       hx, mul_zero]
      have hge : 1 / 2 ≤ |x| := by
        simp only [𝔟          , not_and_or, not_le] at hx
        rcases hx with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hψ0 : ψ b N x = 0 := by simp [ψ, ηC, ηBump_eq_zero_of_abs_ge hge]
      rw [hψ0, enorm_zero, 𝓩                        hq_pos]
  have hf_meas : AEMeasurable (fun x : ℝ => ‖ψ b N x‖ₑ ^ q) volume :=
    ((ψ_contDiff b N).continuous.enorm.measurable.pow_const q).aemeasurable
  have hg_meas : AEMeasurable ((Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)).indicator (1 : ℝ → ENNReal)) volume :=
    (measurable_const.indicator measurableSet_Icc).aemeasurable
  have hholder := 𝓷                                  volume hconj hf_meas hg_meas
  rw [← hsupp_eq] at hholder
  have hind_int : (∫⁻ x : ℝ, ((Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)).indicator (1 : ℝ → ENNReal) x) ^ r' ∂volume) ^ (1 / r') = 1 := by
    have hpow_ind : ∀ x : ℝ, ((Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)).indicator (1 : ℝ → ENNReal) x) ^ r' =
        (Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)).indicator (1 : ℝ → ENNReal) x := by
      intro x
      by_cases hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)
      · rw [𝓵                    hx, Pi.one_apply, 𝔭               ]
      · rw [𝓲                       hx, 𝓩                        hr'_pos]
    simp_rw [hpow_ind]
    rw [lintegral_indicator_one measurableSet_Icc, 𝕞              ]
    norm_num
  rw [hind_int, mul_one] at hholder
  have hqr : q * r = 2 * (m : ℝ) := mul_div_cancel₀ (2 * (m : ℝ)) hq_pos.ne'
  have hpow_merge : ∀ x : ℝ, (‖ψ b N x‖ₑ ^ q) ^ r = ‖ψ b N x‖ₑ ^ (2 * (m : ℝ)) := fun x => by
    rw [← 𝔓               , hqr]
  simp_rw [hpow_merge] at hholder
  have hexp : (1 / r) * (1 / q) = 1 / (2 * (m : ℝ)) := by
    dsimp [r]; field_simp [hq_pos.ne', h2m_pos.ne']
  calc (∫⁻ x : ℝ, ‖ψ b N x‖ₑ ^ q ∂volume) ^ (1 / q)
      ≤ ((∫⁻ x : ℝ, ‖ψ b N x‖ₑ ^ (2 * (m : ℝ)) ∂volume) ^ (1 / r)) ^ (1 / q) :=
        𝔄                    hholder (by positivity)
    _ = (∫⁻ x : ℝ, ‖ψ b N x‖ₑ ^ (2 * (m : ℝ)) ∂volume) ^ (1 / (2 * (m : ℝ))) := by
        rw [← 𝔓               , hexp]
    _ ≤ (𝒬              (K_m * (N : ℝ) ^ m)) ^ (1 / (2 * (m : ℝ))) :=
        𝔄                    hl2m (by positivity)
    _ = 𝒬              ((K_m * (N : ℝ) ^ m) ^ (1 / (2 * (m : ℝ)))) :=
        𝓎                             (by positivity) (by positivity)
    _ = 𝒬              (Cψ * 𝓧         N) := by
        congr 1
        rw [𝓫             hKm_nonneg (by positivity)]
        congr 1
        rw [← 𝒻                 (N : ℝ) m, ← 𝓇             (𝓼               N), 𝕠                ]
        congr 1
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        field_simp [hm0]

/-! ### Section 5: Gaussian Heat-Kernel Subordination and Tail Pairing Bound -/

private noncomputable def heatConst (α : ℝ) : ℝ :=
  ∫ t : ℝ in Set.Ioi 0, (1 - 𝒩        (-4 * Real.pi ^ 2 * t)) * t ^ (-1 - α / 2)

private lemma heatConst_integrable {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun t : ℝ => (1 - 𝒩        (-4 * Real.pi ^ 2 * t)) * t ^ (-1 - α / 2))
      (Set.Ioi 0) volume := by
  rw [← 𝓭                        (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun t : ℝ => (4 * Real.pi ^ 2) * t ^ (-α / 2)) (Set.Ioc 0 1) volume :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -α / 2) (by linarith)).1).const_mul _
    refine hdom.mono' ?_ ?_
    · refine ((ContinuousOn.sub continuousOn_const
        (𝓂.comp                   (continuous_const.mul continuous_id)).continuousOn).mul ?_).aestronglyMeasurable
        measurableSet_Ioc
      exact continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht.1)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_pos : 0 < t := ht.1
      have hexp_le : 𝒩        (-4 * Real.pi ^ 2 * t) ≤ 1 :=
        𝓆.mpr                   (by nlinarith [𝓙          , ht_pos])
      have hexp_ge : 1 - 4 * Real.pi ^ 2 * t ≤ 𝒩        (-4 * Real.pi ^ 2 * t) := by
        linarith [𝓥                   (-4 * Real.pi ^ 2 * t)]
      rw [𝒪               , abs_of_nonneg (mul_nonneg (by linarith) (𝒵                ht_pos.le _))]
      have hrpow_mul : t * t ^ (-1 - α / 2) = t ^ (-α / 2) := by
        calc t * t ^ (-1 - α / 2) = t ^ (1 : ℝ) * t ^ (-1 - α / 2) := by rw [𝓁            ]
          _ = t ^ (1 + (-1 - α / 2)) := (𝓍             ht_pos _ _).symm
          _ = t ^ (-α / 2) := by congr 1; ring
      calc (1 - 𝒩        (-4 * Real.pi ^ 2 * t)) * t ^ (-1 - α / 2)
          ≤ (4 * Real.pi ^ 2 * t) * t ^ (-1 - α / 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (𝒵                ht_pos.le _)
        _ = (4 * Real.pi ^ 2) * (t * t ^ (-1 - α / 2)) := by ring
        _ = (4 * Real.pi ^ 2) * t ^ (-α / 2) := by rw [hrpow_mul]
  · have hdom : IntegrableOn (fun t : ℝ => t ^ (-1 - α / 2)) (Set.Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hdom.mono' ?_ ?_
    · refine ((ContinuousOn.sub continuousOn_const
        (𝓂.comp                   (continuous_const.mul continuous_id)).continuousOn).mul ?_).aestronglyMeasurable
        measurableSet_Ioi
      exact continuousOn_id.rpow_const fun t ht => Or.inl (by change t ≠ 0; linarith [ht.out])
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := by linarith [ht.out]
      have hexp_le : 𝒩        (-4 * Real.pi ^ 2 * t) ≤ 1 :=
        𝓆.mpr                   (by nlinarith [𝓙          , ht_pos])
      have hexp_pos : 0 < 𝒩        (-4 * Real.pi ^ 2 * t) := 𝓐            _
      rw [𝒪               , abs_of_nonneg (mul_nonneg (by linarith) (𝒵                ht_pos.le _))]
      nlinarith [𝒵                ht_pos.le (-1 - α / 2)]

private lemma heatConst_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < heatConst α := by
  let c : ℝ := (1 - 𝒩        (-4 * Real.pi ^ 2)) * (2 : ℝ) ^ (-1 - α / 2)
  have hc_pos : 0 < c := by
    have h1 : 𝒩        (-4 * Real.pi ^ 2) < 1 :=
      𝕩.mpr                   (by nlinarith [𝓙          ])
    exact mul_pos (by linarith) (𝓊                    (by norm_num) _)
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun t ht => by show (0 : ℝ) < t; linarith [ht.1]
  have hint := heatConst_integrable hα0 hα1
  have h1 : c ≤ ∫ t : ℝ in Set.Icc (1 : ℝ) 2, (1 - 𝒩        (-4 * Real.pi ^ 2 * t)) * t ^ (-1 - α / 2) := by
    have hconst : c = ∫ _ : ℝ in Set.Icc (1 : ℝ) 2, c := by
      rw [setIntegral_const, smul_eq_mul, 𝓨                          (by norm_num)]; ring
    rw [hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub) measurableSet_Icc fun t ht => ?_
    have hexp : 𝒩        (-4 * Real.pi ^ 2 * t) ≤ 𝒩        (-4 * Real.pi ^ 2) :=
      𝓺.mpr               (by nlinarith [𝓙          , ht.1])
    have hrpow : (2 : ℝ) ^ (-1 - α / 2) ≤ t ^ (-1 - α / 2) :=
      𝕤                           (by linarith [ht.1]) ht.2 (by linarith)
    exact mul_le_mul (by linarith) hrpow (𝒵                (by norm_num) _) (by
      have := 𝓆.mpr                   (show -4 * Real.pi ^ 2 * t ≤ 0 by nlinarith [𝓙          , ht.1])
      linarith)
  have h2 : ∫ t : ℝ in Set.Icc (1 : ℝ) 2, (1 - 𝒩        (-4 * Real.pi ^ 2 * t)) * t ^ (-1 - α / 2) ≤
      heatConst α := by
    refine setIntegral_mono_set hint ?_ (𝒦                           hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    have hexp_le : 𝒩        (-4 * Real.pi ^ 2 * t) ≤ 1 :=
      𝓆.mpr                   (by nlinarith [𝓙          , ht_pos])
    exact mul_nonneg (by linarith) (𝒵                ht_pos.le _)
  linarith

private lemma rpow_eq_heat_subord {α : ℝ} (hα0 : 0 < α) (ξ : ℝ) :
    heatConst α * |ξ| ^ α =
      ∫ t : ℝ in Set.Ioi 0, (1 - 𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2)) * t ^ (-1 - α / 2) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [𝔙              hα0.ne']
  have hc : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ
  have hscale := integral_comp_mul_left_Ioi
    (fun u : ℝ => (1 - 𝒩        (-4 * Real.pi ^ 2 * u)) * u ^ (-1 - α / 2)) 0 hc
  rw [mul_zero, smul_eq_mul] at hscale
  have hrewrite : ∀ t ∈ Set.Ioi (0 : ℝ),
      (1 - 𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2)) * t ^ (-1 - α / 2) =
      (ξ ^ 2) ^ (1 + α / 2) *
        ((1 - 𝒩        (-4 * Real.pi ^ 2 * (ξ ^ 2 * t))) * (ξ ^ 2 * t) ^ (-1 - α / 2)) := by
    intro t ht
    have ht_pos : 0 < t := ht
    rw [𝓫             hc.le ht_pos.le]
    have hmul : (ξ ^ 2) ^ (1 + α / 2) * (ξ ^ 2) ^ (-1 - α / 2) = 1 := by
      rw [← 𝓍             hc, show (1 + α / 2) + (-1 - α / 2) = 0 by ring, 𝕢             ]
    have harg : -4 * Real.pi ^ 2 * t * ξ ^ 2 = -4 * Real.pi ^ 2 * (ξ ^ 2 * t) := by ring
    rw [harg]
    calc (1 - 𝒩        (-4 * Real.pi ^ 2 * (ξ ^ 2 * t))) * t ^ (-1 - α / 2)
        = ((ξ ^ 2) ^ (1 + α / 2) * (ξ ^ 2) ^ (-1 - α / 2)) *
            ((1 - 𝒩        (-4 * Real.pi ^ 2 * (ξ ^ 2 * t))) * t ^ (-1 - α / 2)) := by
          rw [hmul, one_mul]
      _ = _ := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrewrite, integral_const_mul, hscale]
  have hpow : (ξ ^ 2) ^ (1 + α / 2) * (ξ ^ 2)⁻¹ = |ξ| ^ α := by
    calc (ξ ^ 2) ^ (1 + α / 2) * (ξ ^ 2)⁻¹
        = (ξ ^ 2) ^ (1 + α / 2) * (ξ ^ 2) ^ (-1 : ℝ) := by rw [𝕣                ]
      _ = (ξ ^ 2) ^ (1 + α / 2 + (-1)) := (𝓍             hc _ _).symm
      _ = (|ξ| ^ (2 : ℝ)) ^ (α / 2) := by
            rw [show 1 + α / 2 + (-1 : ℝ) = α / 2 by ring, 𝓾            , sq_abs]
      _ = |ξ| ^ (2 * (α / 2)) := (𝓇             (abs_nonneg ξ) _ _).symm
      _ = |ξ| ^ α := by congr 1; ring
  calc heatConst α * |ξ| ^ α = |ξ| ^ α * heatConst α := mul_comm _ _
    _ = ((ξ ^ 2) ^ (1 + α / 2) * (ξ ^ 2)⁻¹) * heatConst α := by rw [hpow]
    _ = (ξ ^ 2) ^ (1 + α / 2) * ((ξ ^ 2)⁻¹ * heatConst α) := by ring

private lemma integrableOn_heat_far_kernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun t : ℝ => t ^ (-1 - α / 2) * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * 𝒩        (-1 / (32 * t)))
      (Set.Ioi 0) volume := by
  rw [← 𝓭                        (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · -- On `(0, 1]`, `exp(-1/(32t)) ≤ (96t)^3` kills `t^(-3/2 - α/2)` leaving a bounded function
    have hdom : IntegrableOn (fun _ : ℝ => (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * (96 : ℝ) ^ 3) (Set.Ioc 0 1) volume :=
      integrableOn_const (by simp)
    refine hdom.mono' ?_ ?_
    · have h1 : ContinuousOn (fun t : ℝ => t ^ (-1 - α / 2)) (Set.Ioc 0 1) :=
        continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht.1)
      have h2 : ContinuousOn (fun t : ℝ => (4 * Real.pi * t) ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) :=
        (continuousOn_const.mul continuousOn_id).rpow_const fun t ht =>
          Or.inl (ne_of_gt (mul_pos (by positivity) ht.1))
      have h3 : ContinuousOn (fun t : ℝ => 𝒩        (-1 / (32 * t))) (Set.Ioc 0 1) :=
        𝓂.comp_continuousOn                  
          (continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun t ht =>
            ne_of_gt (mul_pos (by norm_num) ht.1))
      exact ((h1.mul h2).mul h3).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_pos : 0 < t := ht.1
      have ht_le1 : t ≤ 1 := ht.2
      have hpi4 : (0 : ℝ) < 4 * Real.pi := by positivity
      have hexp_bd : 𝒩        (-1 / (32 * t)) ≤ (96 * t) ^ 3 := by
        have hu : 0 < 1 / (96 * t) := by positivity
        have hstep : 1 / (96 * t) ≤ 𝒩        (1 / (96 * t)) := by
          linarith [𝓥                   (1 / (96 * t))]
        have hcube : (1 / (96 * t)) ^ 3 ≤ (𝒩        (1 / (96 * t))) ^ 3 :=
          pow_le_pow_left₀ hu.le hstep 3
        have hexp3 : (𝒩        (1 / (96 * t))) ^ 3 = 𝒩        (1 / (32 * t)) := by
          rw [← 𝕨               ]; congr 1; push_cast; ring
        rw [hexp3] at hcube
        have hinv : 𝒩        (-1 / (32 * t)) = (𝒩        (1 / (32 * t)))⁻¹ := by
          rw [← 𝔜           ]; congr 1; ring
        rw [hinv]
        have h1 : (𝒩        (1 / (32 * t)))⁻¹ ≤ ((1 / (96 * t)) ^ 3)⁻¹ :=
          inv_anti₀ (pow_pos hu 3) hcube
        calc (𝒩        (1 / (32 * t)))⁻¹ ≤ ((1 / (96 * t)) ^ 3)⁻¹ := h1
          _ = (96 * t) ^ 3 := by field_simp [ht_pos.ne']
      rw [𝒪               , abs_of_nonneg (by positivity)]
      rw [𝓫             hpi4.le ht_pos.le]
      have hpow_merge : t ^ (-1 - α / 2) * t ^ (-(1 / 2 : ℝ)) * t ^ (3 : ℕ) = t ^ (3 / 2 - α / 2) := by
        rw [← 𝒻                 t 3, ← 𝓍             ht_pos, ← 𝓍             ht_pos]
        congr 1; ring
      have ht_pow_le1 : t ^ (3 / 2 - α / 2) ≤ 1 :=
        𝔖                ht_pos.le ht_le1 (by linarith)
      calc t ^ (-1 - α / 2) * ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) * 𝒩        (-1 / (32 * t))
          ≤ t ^ (-1 - α / 2) * ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) * (96 * t) ^ 3 :=
            mul_le_mul_of_nonneg_left hexp_bd (by positivity)
        _ = (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * (96 : ℝ) ^ 3 * (t ^ (-1 - α / 2) * t ^ (-(1 / 2 : ℝ)) * t ^ (3 : ℕ)) := by
            rw [mul_pow]; ring
        _ = (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * (96 : ℝ) ^ 3 * t ^ (3 / 2 - α / 2) := by rw [hpow_merge]
        _ ≤ (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * (96 : ℝ) ^ 3 * 1 :=
            mul_le_mul_of_nonneg_left ht_pow_le1 (by positivity)
        _ = (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * (96 : ℝ) ^ 3 := mul_one _
  · -- On `(1, ∞)`, `exp(-1/(32t)) ≤ 1` leaves `(4π)^(-1/2) * t^(-3/2 - α/2)`
    have hdom : IntegrableOn (fun t : ℝ => (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * t ^ (-3 / 2 - α / 2))
        (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    refine hdom.mono' ?_ ?_
    · have h1 : ContinuousOn (fun t : ℝ => t ^ (-1 - α / 2)) (Set.Ioi 1) :=
        continuousOn_id.rpow_const fun t ht => Or.inl (by change t ≠ 0; linarith [ht.out])
      have h2 : ContinuousOn (fun t : ℝ => (4 * Real.pi * t) ^ (-(1 / 2 : ℝ))) (Set.Ioi 1) :=
        (continuousOn_const.mul continuousOn_id).rpow_const fun t ht =>
          Or.inl (by change 4 * Real.pi * t ≠ 0; exact ne_of_gt (mul_pos (by positivity) (by linarith [ht.out])))
      have h3 : ContinuousOn (fun t : ℝ => 𝒩        (-1 / (32 * t))) (Set.Ioi 1) :=
        𝓂.comp_continuousOn                  
          (continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun t ht =>
            by change 32 * t ≠ 0; exact ne_of_gt (mul_pos (by norm_num) (by linarith [ht.out])))
      exact ((h1.mul h2).mul h3).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := by linarith [ht.out]
      have hpi4 : (0 : ℝ) < 4 * Real.pi := by positivity
      have hexp_le1 : 𝒩        (-1 / (32 * t)) ≤ 1 :=
        𝓆.mpr                   (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
      rw [𝒪               , abs_of_nonneg (by positivity), 𝓫             hpi4.le ht_pos.le]
      have hpow_merge : t ^ (-1 - α / 2) * t ^ (-(1 / 2 : ℝ)) = t ^ (-3 / 2 - α / 2) := by
        rw [← 𝓍             ht_pos]; congr 1; ring
      calc t ^ (-1 - α / 2) * ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) * 𝒩        (-1 / (32 * t))
          ≤ t ^ (-1 - α / 2) * ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
        _ = (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * (t ^ (-1 - α / 2) * t ^ (-(1 / 2 : ℝ))) := by ring
        _ = (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * t ^ (-3 / 2 - α / 2) := by rw [hpow_merge]

private lemma rieszDeriv_eta_cos_far_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ Cfar : ℝ, 0 ≤ Cfar ∧ ∀ (freq : ℝ), 1 ≤ freq → ∀ x : ℝ, 1 ≤ |x| →
      ‖rieszDeriv α (fun y => ηC y * ((𝒷        (2 * Real.pi * freq * y) : ℝ) : ℂ)) x‖ ≤ Cfar / freq := by
  have hI_pos : 0 < heatConst α := heatConst_pos hα0 hα1
  have hkern_int := integrableOn_heat_far_kernel hα0 hα1
  -- Uniform bound `M₁` on `|deriv ηBump y|` over `[-1/2, 1/2]`
  have hη_cd : ContDiff ℝ ∞ (⇑ηBump) := ηBump.contDiff
  have hη'_cont : Continuous (deriv (⇑ηBump)) := by
    have hd : ContDiff ℝ ∞ (fderiv ℝ (⇑ηBump)) := hη_cd.fderiv_right (m := ∞) (by simp)
    have heq : deriv (⇑ηBump) = fun y => fderiv ℝ (⇑ηBump) y 1 := funext fun _ => rfl
    rw [heq]; exact (hd.clm_apply contDiff_const).continuous
  obtain ⟨M₁_raw, hM₁_raw⟩ := (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
    hη'_cont.continuousOn
  let M₁ : ℝ := max M₁_raw 0
  have hM₁_nonneg : 0 ≤ M₁ := le_max_right _ _
  have hM₁_bd : ∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), |deriv (⇑ηBump) y| ≤ M₁ := fun y hy =>
    le_trans (by simpa [𝒪               ] using hM₁_raw y hy) (le_max_left _ _)
  let Jα : ℝ := ∫ t : ℝ in Set.Ioi 0,
    t ^ (-1 - α / 2) * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * 𝒩        (-1 / (32 * t))
  have hJα_nonneg : 0 ≤ Jα := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    positivity
  let Cfar : ℝ := ((M₁ + 8) / (2 * Real.pi * heatConst α)) * Jα
  refine ⟨Cfar, by positivity, fun freq hfreq x hx => ?_⟩
  have hfreq_pos : 0 < freq := by linarith
  let f : ℝ → ℂ := fun y => ηC y * ((𝒷        (2 * Real.pi * freq * y) : ℝ) : ℂ)
  have hf_cd : ContDiff ℝ ∞ f :=
    ηC_contDiff.mul (𝓅.contDiff.comp                 ((contDiff_const.mul contDiff_id).cos))
  have hf_supp : HasCompactSupport f := ηC_hasCompactSupport.mul_right
  let Sf : SchwartzMap ℝ ℂ := hf_supp.toSchwartzMap hf_cd
  have hSf_coe : ⇑Sf = f := rfl
  -- Step 1: Express `heatConst α * rieszDeriv α f x` as a double integral over `(ξ, t)` and swap via Fubini
  have hstep1_all : ((heatConst α : ℝ) : ℂ) * rieszDeriv α f x =
      (∫ t : ℝ in Set.Ioi 0,
        ((t ^ (-1 - α / 2) : ℝ) : ℂ) *
          ∫ ξ : ℝ, 𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
            ((1 - 𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2) : ℝ) : ℂ) * 𝓕 f ξ) ∧
      IntegrableOn (fun t : ℝ =>
        ((t ^ (-1 - α / 2) : ℝ) : ℂ) *
          ∫ ξ : ℝ, 𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
            ((1 - 𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2) : ℝ) : ℂ) * 𝓕 f ξ)
        (Set.Ioi 0) volume := by
    have hsub : ∀ ξ : ℝ,
        ((heatConst α : ℝ) : ℂ) *
          (𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) * (((|ξ| ^ α : ℝ) : ℂ) * 𝓕 f ξ)) =
        ∫ t : ℝ in Set.Ioi 0,
          ((t ^ (-1 - α / 2) : ℝ) : ℂ) *
            (𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
              ((1 - 𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2) : ℝ) : ℂ) * 𝓕 f ξ) := by
      intro ξ
      have hreal := rpow_eq_heat_subord hα0 ξ
      have hcast : (((heatConst α * |ξ| ^ α : ℝ) : ℂ)) =
          ∫ t : ℝ in Set.Ioi 0,
            (((1 - 𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2)) * t ^ (-1 - α / 2) : ℝ) : ℂ) := by
        rw [hreal]
        exact (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi 0))).symm
      calc ((heatConst α : ℝ) : ℂ) *
            (𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) * (((|ξ| ^ α : ℝ) : ℂ) * 𝓕 f ξ))
          = (𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ) *
              (((heatConst α * |ξ| ^ α : ℝ) : ℂ)) := by push_cast; ring
        _ = (𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ) *
              ∫ t : ℝ in Set.Ioi 0,
                (((1 - 𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2)) * t ^ (-1 - α / 2) : ℝ) : ℂ) := by rw [hcast]
        _ = ∫ t : ℝ in Set.Ioi 0,
              (𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ) *
                (((1 - 𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2)) * t ^ (-1 - α / 2) : ℝ) : ℂ) :=
              (integral_const_mul _ _).symm
        _ = _ := by
              refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
              push_cast; ring
    obtain ⟨Cf, hCf0, hCf⟩ := schwartz_fourier_decay Sf
    have hh_int : Integrable (fun ξ : ℝ => (1 + ξ ^ 2) * ‖𝓕 f ξ‖) volume := by
      refine (integrable_inv_one_add_sq.const_mul Cf).mono' ?_ (𝒦                           fun ξ => ?_)
      · have hc : Continuous (𝓕 f) := by rw [← hSf_coe, ← SchwartzMap.fourier_coe]; exact (𝓕 Sf).continuous
        exact ((continuous_const.add (continuous_id.pow 2)).mul hc.norm).aestronglyMeasurable
      · rw [𝒪               , abs_of_nonneg (by positivity)]
        have hpos : 0 < 1 + ξ ^ 2 := by positivity
        have hbd : ‖𝓕 f ξ‖ ≤ Cf / (1 + ξ ^ 2) ^ 2 := by simpa [hSf_coe] using hCf ξ
        calc (1 + ξ ^ 2) * ‖𝓕 f ξ‖ ≤ (1 + ξ ^ 2) * (Cf / (1 + ξ ^ 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hbd hpos.le
          _ = Cf * (1 + ξ ^ 2)⁻¹ := by field_simp [hpos.ne']
    let gt : ℝ → ℝ := fun t => if t ≤ 1 then 4 * Real.pi ^ 2 * t ^ (-α / 2) else t ^ (-1 - α / 2)
    have hgt_int : Integrable gt (volume.restrict (Set.Ioi 0)) := by
      change IntegrableOn gt (Set.Ioi 0) volume
      rw [← 𝓭                        (zero_le_one : (0 : ℝ) ≤ 1)]
      refine IntegrableOn.union ?_ ?_
      · have h1 : IntegrableOn (fun t : ℝ => 4 * Real.pi ^ 2 * t ^ (-α / 2)) (Set.Ioc 0 1) volume :=
          ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -α / 2) (by linarith)).1).const_mul _
        exact h1.congr_fun (fun t ht => by simp [gt, ht.2]) measurableSet_Ioc
      · have h2 : IntegrableOn (fun t : ℝ => t ^ (-1 - α / 2)) (Set.Ioi 1) volume :=
          integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
        exact h2.congr_fun (fun t ht => by simp [gt, not_le.mpr ht.out]) measurableSet_Ioi
    have hjoint : Integrable (𝒸                fun (ξ t : ℝ) =>
        ((t ^ (-1 - α / 2) : ℝ) : ℂ) *
          (𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
            ((1 - 𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2) : ℝ) : ℂ) * 𝓕 f ξ))
        (volume.prod (volume.restrict (Set.Ioi 0))) := by
      refine (hh_int.mul_prod hgt_int).mono' ?_ ?_
      · have hcf : Continuous (𝓕 f) := by rw [← hSf_coe, ← SchwartzMap.fourier_coe]; exact (𝓕 Sf).continuous
        have hm1 : AEMeasurable (fun p : ℝ × ℝ => ((p.2 ^ (-1 - α / 2) : ℝ) : ℂ))
            (volume.prod (volume.restrict (Set.Ioi 0))) :=
          (𝒥.measurable.comp                         ((measurable_snd.pow_const _))).aemeasurable
        have hm2 : Continuous (fun p : ℝ × ℝ =>
            𝒞           (((2 * Real.pi * (p.1 * x) : ℝ) : ℂ) * Complex.I) *
              ((1 - 𝒩        (-4 * Real.pi ^ 2 * p.2 * p.1 ^ 2) : ℝ) : ℂ) * 𝓕 f p.1) := by
          have hc1 : Continuous (fun p : ℝ × ℝ => 𝒞           (((2 * Real.pi * (p.1 * x) : ℝ) : ℂ) * Complex.I)) :=
            𝒲.comp                     
              ((𝒥.comp                         (continuous_const.mul (continuous_fst.mul continuous_const))).mul
                continuous_const)
          have hc2 : Continuous (fun p : ℝ × ℝ => ((1 - 𝒩        (-4 * Real.pi ^ 2 * p.2 * p.1 ^ 2) : ℝ) : ℂ)) :=
            𝒥.comp                        
              (continuous_const.sub (𝓂.comp                  
                (((continuous_const.mul continuous_snd).mul (continuous_fst.pow 2)))))
          exact (hc1.mul hc2).mul (hcf.comp continuous_fst)
        exact (hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable)
      · have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Set.Ioi 0))), 0 < p.2 :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
        filter_upwards [hae] with p hp
        dsimp [𝒸               ]
        have ht_pos : 0 < p.2 := hp
        have harg_nonpos : -4 * Real.pi ^ 2 * p.2 * p.1 ^ 2 ≤ 0 := by
          have : 0 ≤ 4 * Real.pi ^ 2 * p.2 * p.1 ^ 2 := by positivity
          linarith
        have hexp_le : 𝒩        (-4 * Real.pi ^ 2 * p.2 * p.1 ^ 2) ≤ 1 :=
          𝓆.mpr                   harg_nonpos
        have hexp_pos : 0 < 𝒩        (-4 * Real.pi ^ 2 * p.2 * p.1 ^ 2) := 𝓐            _
        rw [norm_mul, norm_mul, norm_mul, 𝒯                            , one_mul,
          𝒳                , 𝒳                , 𝒪               , 𝒪               ,
          abs_of_nonneg (𝒵                ht_pos.le _), abs_of_nonneg (by linarith)]
        by_cases ht1 : p.2 ≤ 1
        · have hexp_ge : 1 - 4 * Real.pi ^ 2 * p.2 * p.1 ^ 2 ≤ 𝒩        (-4 * Real.pi ^ 2 * p.2 * p.1 ^ 2) := by
            linarith [𝓥                   (-4 * Real.pi ^ 2 * p.2 * p.1 ^ 2)]
          have hrpow : p.2 ^ (-1 - α / 2) * p.2 = p.2 ^ (-α / 2) := by
            calc p.2 ^ (-1 - α / 2) * p.2 = p.2 ^ (-1 - α / 2) * p.2 ^ (1 : ℝ) := by rw [𝓁            ]
              _ = p.2 ^ ((-1 - α / 2) + 1) := (𝓍             ht_pos _ _).symm
              _ = p.2 ^ (-α / 2) := by congr 1; ring
          have hgt_eq : gt p.2 = 4 * Real.pi ^ 2 * p.2 ^ (-α / 2) := if_pos ht1
          rw [hgt_eq]
          calc p.2 ^ (-1 - α / 2) * ((1 - 𝒩        (-4 * Real.pi ^ 2 * p.2 * p.1 ^ 2)) * ‖𝓕 f p.1‖)
              ≤ p.2 ^ (-1 - α / 2) * ((4 * Real.pi ^ 2 * p.2 * p.1 ^ 2) * ‖𝓕 f p.1‖) := by
                refine mul_le_mul_of_nonneg_left ?_ (𝒵                ht_pos.le _)
                exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            _ = (p.2 ^ (-1 - α / 2) * p.2) * (4 * Real.pi ^ 2 * p.1 ^ 2 * ‖𝓕 f p.1‖) := by ring
            _ = p.2 ^ (-α / 2) * (4 * Real.pi ^ 2 * p.1 ^ 2 * ‖𝓕 f p.1‖) := by rw [hrpow]
            _ = (p.1 ^ 2 * ‖𝓕 f p.1‖) * (4 * Real.pi ^ 2 * p.2 ^ (-α / 2)) := by ring
            _ ≤ ((1 + p.1 ^ 2) * ‖𝓕 f p.1‖) * (4 * Real.pi ^ 2 * p.2 ^ (-α / 2)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                nlinarith [norm_nonneg (𝓕 f p.1)]
        · have hgt_eq : gt p.2 = p.2 ^ (-1 - α / 2) := if_neg ht1
          rw [hgt_eq]
          calc p.2 ^ (-1 - α / 2) * ((1 - 𝒩        (-4 * Real.pi ^ 2 * p.2 * p.1 ^ 2)) * ‖𝓕 f p.1‖)
              ≤ p.2 ^ (-1 - α / 2) * (1 * ‖𝓕 f p.1‖) := by
                refine mul_le_mul_of_nonneg_left ?_ (𝒵                ht_pos.le _)
                exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            _ = ‖𝓕 f p.1‖ * p.2 ^ (-1 - α / 2) := by ring
            _ ≤ ((1 + p.1 ^ 2) * ‖𝓕 f p.1‖) * p.2 ^ (-1 - α / 2) := by
                refine mul_le_mul_of_nonneg_right ?_ (𝒵                ht_pos.le _)
                nlinarith [sq_nonneg p.1, norm_nonneg (𝓕 f p.1)]
    refine ⟨?_, ?_⟩
    · rw [rieszDeriv, fourierInv_apply_eq, ← integral_const_mul]
      simp_rw [hsub]
      rw [𝒾                                    hjoint]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [integral_const_mul]
    · have hright := hjoint.integral_prod_right
      refine hright.congr (𝒦                           fun t => ?_)
      dsimp [𝒸               ]
      rw [integral_const_mul]
  have hstep1 := hstep1_all.1
  have hstep1_int := hstep1_all.2
  -- Step 2: For each `t > 0`, evaluate the inner `ξ`-integral using `fourierIntegral_gaussian` and `f x = 0`
  have hinner : ∀ t : ℝ, 0 < t →
      ∫ ξ : ℝ, 𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
          ((1 - 𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2) : ℝ) : ℂ) * 𝓕 f ξ =
        -(((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((∫ y : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            (ηBump y * 𝒩        (-(x - y) ^ 2 / (4 * t))) * 𝒷        (2 * Real.pi * freq * y) : ℝ) : ℂ) := by
    intro t ht
    have hFf_int : Integrable (𝓕 f) volume := by
      rw [← hSf_coe, ← SchwartzMap.fourier_coe]; exact (𝓕 Sf).integrable
    have hint_a : Integrable (fun ξ : ℝ =>
        𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ) volume := by
      refine hFf_int.norm.mono' ?_ (𝒦                           fun ξ => ?_)
      · exact (𝒲.comp                     
          ((𝒥.comp                         (continuous_const.mul (continuous_id.mul continuous_const))).mul
            continuous_const)).aestronglyMeasurable.mul hFf_int.aestronglyMeasurable
      · rw [norm_mul, 𝒯                            , one_mul]
    have hint_b : Integrable (fun ξ : ℝ =>
        𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
          ((𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2) : ℝ) : ℂ) * 𝓕 f ξ) volume := by
      refine hFf_int.norm.mono' ?_ (𝒦                           fun ξ => ?_)
      · have hc1 : Continuous (fun ξ : ℝ =>
            𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
              ((𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2) : ℝ) : ℂ)) :=
          (𝒲.comp                     
            ((𝒥.comp                         (continuous_const.mul (continuous_id.mul continuous_const))).mul
              continuous_const)).mul
            (𝒥.comp                         (𝓂.comp                   (continuous_const.mul (continuous_id.pow 2))))
        exact hc1.aestronglyMeasurable.mul hFf_int.aestronglyMeasurable
      · rw [norm_mul, norm_mul, 𝒯                            , one_mul, 𝒳                ,
          𝒪               , abs_of_pos (𝓐            _)]
        have harg_nonpos : -4 * Real.pi ^ 2 * t * ξ ^ 2 ≤ 0 := by
          have : 0 ≤ 4 * Real.pi ^ 2 * t * ξ ^ 2 := by positivity
          linarith
        have hexp_le : 𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2) ≤ 1 :=
          𝓆.mpr                   harg_nonpos
        nlinarith [norm_nonneg (𝓕 f ξ)]
    have hsplit : (fun ξ : ℝ =>
        𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
          ((1 - 𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2) : ℝ) : ℂ) * 𝓕 f ξ) =
        fun ξ : ℝ =>
          (𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ) -
          (𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
            ((𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2) : ℝ) : ℂ) * 𝓕 f ξ) := by
      ext ξ; push_cast; ring
    rw [hsplit, integral_sub hint_a hint_b]
    -- First integral = `𝓕⁻¹ (𝓕 Sf) x = f x = 0` since `|x| ≥ 1 ≥ 1/2`
    have hfirst : ∫ ξ : ℝ, 𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ = 0 := by
      rw [← fourierInv_apply_eq, ← hSf_coe, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
        FourierPair.fourierInv_fourier_eq]
      change f x = 0
      simp [f, ηC, ηBump_eq_zero_of_abs_ge (by linarith : 1 / 2 ≤ |x|)]
    rw [hfirst, zero_sub]
    -- Second integral: expand `𝓕 f ξ`, swap `ξ` and `y`, apply `fourierIntegral_gaussian`
    have hgauss_int : Integrable (fun ξ : ℝ => 𝒩        (-(4 * Real.pi ^ 2 * t) * ξ ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    have hf_int : Integrable f volume := Sf.integrable
    have hjoint2 : Integrable (𝒸                fun (ξ y : ℝ) =>
        𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
          ((𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2) : ℝ) : ℂ) *
          (𝒞           (-((2 * Real.pi * (y * ξ) : ℝ) : ℂ) * Complex.I) * f y)) (volume.prod volume) := by
      refine (hgauss_int.mul_prod hf_int.norm).mono' ?_ (𝒦                           fun p => ?_)
      · have hc1 : Continuous (fun p : ℝ × ℝ =>
            𝒞           (((2 * Real.pi * (p.1 * x) : ℝ) : ℂ) * Complex.I) *
              ((𝒩        (-4 * Real.pi ^ 2 * t * p.1 ^ 2) : ℝ) : ℂ)) :=
          (𝒲.comp                     
            ((𝒥.comp                         (continuous_const.mul (continuous_fst.mul continuous_const))).mul
              continuous_const)).mul
            (𝒥.comp                         (𝓂.comp                   (continuous_const.mul (continuous_fst.pow 2))))
        have hc2 : Continuous (fun p : ℝ × ℝ =>
            𝒞           (-((2 * Real.pi * (p.2 * p.1) : ℝ) : ℂ) * Complex.I) * f p.2) :=
          (𝒲.comp                     
            ((𝒥.comp                         (continuous_const.mul (continuous_snd.mul continuous_fst))).neg.mul
              continuous_const)).mul (hf_cd.continuous.comp continuous_snd)
        exact (hc1.mul hc2).aestronglyMeasurable
      · dsimp [𝒸               ]
        rw [norm_mul, norm_mul, norm_mul, 𝒯                            , one_mul,
          show -((2 * Real.pi * (p.2 * p.1) : ℝ) : ℂ) * Complex.I =
            ((-(2 * Real.pi * (p.2 * p.1)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          𝒯                            , one_mul, 𝒳                , 𝒪               ,
          abs_of_pos (𝓐            _)]
        have harg : -4 * Real.pi ^ 2 * t * p.1 ^ 2 = -(4 * Real.pi ^ 2 * t) * p.1 ^ 2 := by ring
        rw [harg]
    have hsec : ∫ ξ : ℝ, 𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
          ((𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2) : ℝ) : ℂ) * 𝓕 f ξ =
        (((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((∫ y : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            (ηBump y * 𝒩        (-(x - y) ^ 2 / (4 * t))) * 𝒷        (2 * Real.pi * freq * y) : ℝ) : ℂ) := by
      have hexpand : ∫ ξ : ℝ, 𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
            ((𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2) : ℝ) : ℂ) * 𝓕 f ξ =
          ∫ ξ : ℝ, ∫ y : ℝ, 𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
            ((𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2) : ℝ) : ℂ) *
            (𝒞           (-((2 * Real.pi * (y * ξ) : ℝ) : ℂ) * Complex.I) * f y) := by
        congr 1; ext ξ; rw [fourier_apply_eq, ← integral_const_mul]
      rw [hexpand, 𝒾                                    hjoint2]
      have hinner_y : ∀ y : ℝ,
          ∫ ξ : ℝ, 𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
              ((𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2) : ℝ) : ℂ) *
              (𝒞           (-((2 * Real.pi * (y * ξ) : ℝ) : ℂ) * Complex.I) * f y) =
            (((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              (((𝒩        (-(x - y) ^ 2 / (4 * t)) : ℝ) : ℂ) * f y) := by
        intro y
        have hpull : (fun ξ : ℝ =>
            𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
              ((𝒩        (-4 * Real.pi ^ 2 * t * ξ ^ 2) : ℝ) : ℂ) *
              (𝒞           (-((2 * Real.pi * (y * ξ) : ℝ) : ℂ) * Complex.I) * f y)) =
            fun ξ : ℝ =>
              (𝒞           (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ) * (ξ : ℂ)) *
                𝒞           (-((4 * Real.pi ^ 2 * t : ℝ) : ℂ) * (ξ : ℂ) ^ 2)) * f y := by
          ext ξ
          rw [𝔍                 ]
          have h1 : 𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
              𝒞           (-((2 * Real.pi * (y * ξ) : ℝ) : ℂ) * Complex.I) =
              𝒞           (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ) * (ξ : ℂ)) := by
            rw [← 𝓯              ]; congr 1; push_cast; ring
          have h2 : ((-4 * Real.pi ^ 2 * t * ξ ^ 2 : ℝ) : ℂ) =
              -((4 * Real.pi ^ 2 * t : ℝ) : ℂ) * (ξ : ℂ) ^ 2 := by push_cast; ring
          rw [h2]
          calc 𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
                  𝒞           (-((4 * Real.pi ^ 2 * t : ℝ) : ℂ) * (ξ : ℂ) ^ 2) *
                  (𝒞           (-((2 * Real.pi * (y * ξ) : ℝ) : ℂ) * Complex.I) * f y)
              = (𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
                  𝒞           (-((2 * Real.pi * (y * ξ) : ℝ) : ℂ) * Complex.I)) *
                  𝒞           (-((4 * Real.pi ^ 2 * t : ℝ) : ℂ) * (ξ : ℂ) ^ 2) * f y := by ring
            _ = _ := by rw [h1]
        rw [hpull, integral_mul_const]
        have hb_re : (0 : ℝ) < (((4 * Real.pi ^ 2 * t : ℝ) : ℂ)).re := by
          rw [𝔏                ]; positivity
        have hg := fourierIntegral_gaussian hb_re ((2 * Real.pi * (x - y) : ℝ) : ℂ)
        rw [hg]
        have hpref : ((Real.pi : ℂ) / ((4 * Real.pi ^ 2 * t : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
            (((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
          have hpos : (0 : ℝ) < 4 * Real.pi * t := by positivity
          have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          have hdiv : (Real.pi : ℂ) / ((4 * Real.pi ^ 2 * t : ℝ) : ℂ) = (((4 * Real.pi * t)⁻¹ : ℝ) : ℂ) := by
            push_cast; field_simp [hpi_ne, (Complex.ofReal_ne_zero.mpr ht.ne')]
          rw [hdiv, show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
            ← 𝔸                   (inv_nonneg.mpr hpos.le), 𝓿             hpos.le, 𝓘             hpos.le]
        have hexp_eq : 𝒞           (-(((2 * Real.pi * (x - y) : ℝ) : ℂ)) ^ 2 / (4 * ((4 * Real.pi ^ 2 * t : ℝ) : ℂ))) =
            ((𝒩        (-(x - y) ^ 2 / (4 * t)) : ℝ) : ℂ) := by
          rw [𝔍                 ]
          congr 1
          have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
          push_cast; field_simp [hpi_ne, ht_ne]; ring
        rw [hpref, hexp_eq]; ring
      simp_rw [hinner_y]
      rw [integral_const_mul]
      congr 1
      have hreal_y : (fun y : ℝ => ((𝒩        (-(x - y) ^ 2 / (4 * t)) : ℝ) : ℂ) * f y) =
          fun y : ℝ => (((ηBump y * 𝒩        (-(x - y) ^ 2 / (4 * t))) * 𝒷        (2 * Real.pi * freq * y) : ℝ) : ℂ) := by
        ext y; simp only [f, ηC]; push_cast; ring
      rw [hreal_y]
      trans ((∫ y : ℝ, (ηBump y * 𝒩        (-(x - y) ^ 2 / (4 * t))) * 𝒷        (2 * Real.pi * freq * y) : ℝ) : ℂ)
      · exact integral_ofReal (𝕜 := ℂ)
      · congr 1
        rw [intervalIntegral.integral_of_le (by norm_num)]
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
        have hge : 1 / 2 ≤ |y| := by
          by_cases hy0 : y = -1 / 2
          · rw [hy0]; norm_num
          · simp only [𝔞          , not_and_or, not_lt, not_le] at hy
            rcases hy with h1 | h2
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
        simp [ηBump_eq_zero_of_abs_ge hge]
    rw [hsec]; ring
  -- Step 3: For each `t > 0`, 1D IBP on `[-1/2, 1/2]` gives `O(freq⁻¹ * exp(-1/(32t)))`
  have hibp_bd : ∀ t : ℝ, 0 < t →
      |∫ y : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (ηBump y * 𝒩        (-(x - y) ^ 2 / (4 * t))) * 𝒷        (2 * Real.pi * freq * y)| ≤
        ((M₁ + 8) / (2 * Real.pi * freq)) * 𝒩        (-1 / (32 * t)) := by
    intro t ht
    let u : ℝ → ℝ := fun y => ηBump y * 𝒩        (-(x - y) ^ 2 / (4 * t))
    let u' : ℝ → ℝ := fun y =>
      deriv (⇑ηBump) y * 𝒩        (-(x - y) ^ 2 / (4 * t)) +
        ηBump y * (((x - y) / (2 * t)) * 𝒩        (-(x - y) ^ 2 / (4 * t)))
    let v : ℝ → ℝ := fun y => 𝕡        (2 * Real.pi * freq * y) / (2 * Real.pi * freq)
    let v' : ℝ → ℝ := fun y => 𝒷        (2 * Real.pi * freq * y)
    have hu_deriv : ∀ y ∈ 𝔛        (-1 / 2 : ℝ) (1 / 2 : ℝ), HasDerivAt u (u' y) y := by
      intro y _
      have h1 : HasDerivAt (⇑ηBump) (deriv (⇑ηBump) y) y :=
        (hη_cd.differentiable (by simp) y).hasDerivAt
      have h2 : HasDerivAt (fun z : ℝ => -(x - z) ^ 2 / (4 * t)) ((x - y) / (2 * t)) y := by
        have ha : HasDerivAt (fun z : ℝ => x - z) (-1) y := by
          simpa using (hasDerivAt_const y x).fun_sub (hasDerivAt_id y)
        have hb : HasDerivAt (fun z : ℝ => (x - z) ^ 2) ((y - x) + (y - x)) y := by
          have hmul := ha.fun_mul ha
          have hder : (-1) * (x - y) + (x - y) * (-1) = (y - x) + (y - x) := by ring
          rw [hder] at hmul
          simpa only [sq] using hmul
        have hc := (hb.neg).div_const (4 * t)
        have hd : -((y - x) + (y - x)) / (4 * t) = (x - y) / (2 * t) := by
          field_simp [ht.ne']; ring
        rwa [hd] at hc
      have h3 : HasDerivAt (fun z : ℝ => 𝒩        (-(x - z) ^ 2 / (4 * t)))
          (((x - y) / (2 * t)) * 𝒩        (-(x - y) ^ 2 / (4 * t))) y := by
        simpa [mul_comm] using h2.exp
      exact h1.fun_mul h3
    have hv_deriv : ∀ y ∈ 𝔛        (-1 / 2 : ℝ) (1 / 2 : ℝ), HasDerivAt v (v' y) y := by
      intro y _
      have h1 : HasDerivAt (fun z : ℝ => 2 * Real.pi * freq * z) (2 * Real.pi * freq) y := by
        simpa using (hasDerivAt_id y).const_mul (2 * Real.pi * freq)
      have h2 := (h1.sin).div_const (2 * Real.pi * freq)
      have hd : 𝒷        (2 * Real.pi * freq * y) * (2 * Real.pi * freq) / (2 * Real.pi * freq) = v' y := by
        have hne : 2 * Real.pi * freq ≠ 0 := by positivity
        dsimp [v']
        field_simp [hne]
      rwa [hd] at h2
    have hu'_int : IntervalIntegrable u' volume (-1 / 2) (1 / 2) := by
      have hc : Continuous u' := by
        have he : Continuous (fun y : ℝ => 𝒩        (-(x - y) ^ 2 / (4 * t))) :=
          𝓂.comp                   (((continuous_const.sub continuous_id).pow 2).neg.div_const _)
        exact (hη'_cont.mul he).add (ηBump.continuous.mul (((continuous_const.sub continuous_id).div_const _).mul he))
      exact hc.intervalIntegrable _ _
    have hv'_int : IntervalIntegrable v' volume (-1 / 2) (1 / 2) :=
      (𝓣.comp                   (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
    have hu_hi : u (1 / 2) = 0 := by
      have h0 : ηBump (1 / 2) = 0 := ηBump_eq_zero_of_abs_ge (by norm_num)
      simp only [u, h0, zero_mul]
    have hu_lo : u (-1 / 2) = 0 := by
      have h0 : ηBump (-1 / 2) = 0 := ηBump_eq_zero_of_abs_ge (by norm_num)
      simp only [u, h0, zero_mul]
    rw [hu_hi, hu_lo, zero_mul, zero_mul, sub_self, zero_sub] at hibp
    change |∫ y : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), u y * v' y| ≤ _
    rw [hibp, abs_neg]
    have hbd_integrand : ∀ y ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        ‖u' y * v y‖ ≤ ((M₁ + 8) / (2 * Real.pi * freq)) * 𝒩        (-1 / (32 * t)) := by
      intro y hy
      rw [Set.uIoc_of_le (by norm_num)] at hy
      have hy_icc : y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) := ⟨hy.1.le, hy.2⟩
      have hy_abs : |y| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hy_icc.1], hy_icc.2⟩
      have hd_ge : 1 / 2 ≤ |x - y| := by
        have htri := abs_sub_abs_le_abs_sub x y
        linarith
      have hd_pos : 0 < |x - y| := by linarith
      set d : ℝ := |x - y|
      set s : ℝ := d ^ 2 / (4 * t)
      have hs_pos : 0 < s := by positivity
      have hexp_eq : 𝒩        (-(x - y) ^ 2 / (4 * t)) = 𝒩        (-s) := by
        congr 1; dsimp [s, d]; rw [sq_abs]; ring
      have hexp_half : 𝒩        (-s / 2) ≤ 𝒩        (-1 / (32 * t)) := by
        refine 𝓺.mpr               ?_
        have hd2 : (1 / 4 : ℝ) ≤ d ^ 2 := by nlinarith
        dsimp [s]
        have hpos32 : (0 : ℝ) < 32 * t := by positivity
        have hpos8 : (0 : ℝ) < 8 * t := by positivity
        rw [show -(d ^ 2 / (4 * t)) / 2 = -(d ^ 2) / (8 * t) by ring]
        rw [div_le_div_iff₀ hpos8 hpos32]
        nlinarith
      have hexp_le_half : 𝒩        (-s) ≤ 𝒩        (-1 / (32 * t)) := by
        refine (𝓺.mpr               (by linarith)).trans hexp_half
      have hs_exp : s * 𝒩        (-s / 2) ≤ 2 := by
        have h1 : s / 2 ≤ 𝒩        (s / 2) := by linarith [𝓥                   (s / 2)]
        have hpos_e : 0 < 𝒩        (s / 2) := 𝓐            _
        have h2 : 𝒩        (-s / 2) = (𝒩        (s / 2))⁻¹ := by rw [← 𝔜           ]; congr 1; ring
        rw [h2, ← div_eq_mul_inv, div_le_iff₀ hpos_e]
        linarith
      have hterm2 : |((x - y) / (2 * t)) * 𝒩        (-(x - y) ^ 2 / (4 * t))| ≤ 8 * 𝒩        (-1 / (32 * t)) := by
        rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * t),
          abs_of_pos (𝓐            _), hexp_eq]
        have hsplit_e : 𝒩        (-s) = 𝒩        (-s / 2) * 𝒩        (-s / 2) := by
          rw [← 𝕪           ]; congr 1; ring
        have hratio : d / (2 * t) = (2 / d) * s := by dsimp [s]; field_simp [ht.ne', hd_pos.ne']; ring
        have h2d : 2 / d ≤ 4 := by rw [div_le_iff₀ hd_pos]; linarith
        rw [hratio, hsplit_e]
        calc (2 / d) * s * (𝒩        (-s / 2) * 𝒩        (-s / 2))
            = (2 / d) * (s * 𝒩        (-s / 2)) * 𝒩        (-s / 2) := by ring
          _ ≤ 4 * 2 * 𝒩        (-1 / (32 * t)) := by
              have h1 : (2 / d) * (s * 𝒩        (-s / 2)) ≤ 4 * 2 :=
                mul_le_mul h2d hs_exp (by positivity) (by norm_num)
              exact mul_le_mul h1 hexp_half (𝓐            _).le (by norm_num)
          _ = 8 * 𝒩        (-1 / (32 * t)) := by ring
      have hu'_bd : |u' y| ≤ (M₁ + 8) * 𝒩        (-1 / (32 * t)) := by
        have h1 : |deriv (⇑ηBump) y * 𝒩        (-(x - y) ^ 2 / (4 * t))| ≤ M₁ * 𝒩        (-1 / (32 * t)) := by
          rw [abs_mul, abs_of_pos (𝓐            _), hexp_eq]
          exact mul_le_mul (hM₁_bd y hy_icc) hexp_le_half (𝓐            _).le hM₁_nonneg
        have h2 : |ηBump y * (((x - y) / (2 * t)) * 𝒩        (-(x - y) ^ 2 / (4 * t)))| ≤ 8 * 𝒩        (-1 / (32 * t)) := by
          rw [abs_mul, abs_of_nonneg ηBump.nonneg]
          calc ηBump y * |((x - y) / (2 * t)) * 𝒩        (-(x - y) ^ 2 / (4 * t))|
              ≤ 1 * (8 * 𝒩        (-1 / (32 * t))) :=
                mul_le_mul ηBump.le_one hterm2 (abs_nonneg _) zero_le_one
            _ = 8 * 𝒩        (-1 / (32 * t)) := one_mul _
        calc |u' y| ≤ |deriv (⇑ηBump) y * 𝒩        (-(x - y) ^ 2 / (4 * t))| +
              |ηBump y * (((x - y) / (2 * t)) * 𝒩        (-(x - y) ^ 2 / (4 * t)))| := abs_add_le _ _
          _ ≤ M₁ * 𝒩        (-1 / (32 * t)) + 8 * 𝒩        (-1 / (32 * t)) := add_le_add h1 h2
          _ = (M₁ + 8) * 𝒩        (-1 / (32 * t)) := by ring
      have hv_bd : |v y| ≤ 1 / (2 * Real.pi * freq) := by
        dsimp [v]
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi * freq)]
        exact div_le_div_of_nonneg_right (𝕭                   _) (by positivity)
      rw [𝒪               , abs_mul]
      calc |u' y| * |v y| ≤ ((M₁ + 8) * 𝒩        (-1 / (32 * t))) * (1 / (2 * Real.pi * freq)) :=
            mul_le_mul hu'_bd hv_bd (abs_nonneg _) (by positivity)
        _ = ((M₁ + 8) / (2 * Real.pi * freq)) * 𝒩        (-1 / (32 * t)) := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd_integrand
    have hlen : |(1 / 2 : ℝ) - (-1 / 2 : ℝ)| = 1 := by norm_num
    rw [𝒪               , hlen, mul_one] at hnorm
    exact hnorm
  -- Step 4: Combine Steps 1, 2, 3 and divide by `heatConst α > 0`
  have hnorm_prod : heatConst α * ‖rieszDeriv α f x‖ ≤ ((M₁ + 8) / (2 * Real.pi * freq)) * Jα := by
    have hrew : ((heatConst α : ℝ) : ℂ) * rieszDeriv α f x =
        ∫ t : ℝ in Set.Ioi 0,
          ((t ^ (-1 - α / 2) : ℝ) : ℂ) *
            (-(((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((∫ y : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
                (ηBump y * 𝒩        (-(x - y) ^ 2 / (4 * t))) * 𝒷        (2 * Real.pi * freq * y) : ℝ) : ℂ)) := by
      rw [hstep1]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [hinner t ht]
    have hlhs : heatConst α * ‖rieszDeriv α f x‖ = ‖((heatConst α : ℝ) : ℂ) * rieszDeriv α f x‖ := by
      rw [norm_mul, 𝒳                , 𝒪               , abs_of_pos hI_pos]
    rw [hlhs, hrew]
    calc ‖∫ t : ℝ in Set.Ioi 0, _‖
        ≤ ∫ t : ℝ in Set.Ioi 0,
            ‖((t ^ (-1 - α / 2) : ℝ) : ℂ) *
              (-(((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                ((∫ y : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
                  (ηBump y * 𝒩        (-(x - y) ^ 2 / (4 * t))) * 𝒷        (2 * Real.pi * freq * y) : ℝ) : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ in Set.Ioi 0,
            ((M₁ + 8) / (2 * Real.pi * freq)) *
              (t ^ (-1 - α / 2) * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * 𝒩        (-1 / (32 * t))) := by
          have hint_lhs : IntegrableOn (fun t : ℝ =>
              ‖((t ^ (-1 - α / 2) : ℝ) : ℂ) *
                (-(((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                  ((∫ y : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
                    (ηBump y * 𝒩        (-(x - y) ^ 2 / (4 * t))) * 𝒷        (2 * Real.pi * freq * y) : ℝ) : ℂ))‖)
              (Set.Ioi 0) volume :=
            IntegrableOn.congr_fun hstep1_int.norm (fun t ht => by rw [hinner t ht]) measurableSet_Ioi
          refine setIntegral_mono_on hint_lhs (hkern_int.const_mul _) measurableSet_Ioi fun t ht => ?_
          have ht_pos : 0 < t := ht
          rw [norm_mul, norm_mul, norm_neg, 𝒳                , 𝒳                , 𝒳                ,
            𝒪               , 𝒪               , 𝒪               ,
            abs_of_nonneg (𝒵                ht_pos.le _),
            abs_of_nonneg (𝒵                (by positivity) _)]
          calc t ^ (-1 - α / 2) * ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * |∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), _|)
              ≤ t ^ (-1 - α / 2) * ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
                  (((M₁ + 8) / (2 * Real.pi * freq)) * 𝒩        (-1 / (32 * t)))) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hibp_bd t ht_pos) (by positivity))
                  (𝒵                ht_pos.le _)
            _ = ((M₁ + 8) / (2 * Real.pi * freq)) *
                  (t ^ (-1 - α / 2) * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * 𝒩        (-1 / (32 * t))) := by ring
      _ = ((M₁ + 8) / (2 * Real.pi * freq)) * Jα := integral_const_mul _ _
  calc ‖rieszDeriv α f x‖ = (heatConst α * ‖rieszDeriv α f x‖) / heatConst α := by
        field_simp [hI_pos.ne']
    _ ≤ (((M₁ + 8) / (2 * Real.pi * freq)) * Jα) / heatConst α :=
        div_le_div_of_nonneg_right hnorm_prod hI_pos.le
    _ = Cfar / freq := by dsimp [Cfar]; field_simp [hI_pos.ne', hfreq_pos.ne', Real.pi_ne_zero]

private lemma rieszDeriv_const_mul (s : ℝ) (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    rieszDeriv s (fun y => c * f y) x = c * rieszDeriv s f x := by
  simp only [rieszDeriv, fourierInv_apply_eq, fourier_apply_eq]
  have h1 : ∀ ξ : ℝ,
      ∫ y : ℝ, 𝒞           (-((2 * Real.pi * (y * ξ) : ℝ) : ℂ) * Complex.I) * (c * f y) =
      c * ∫ y : ℝ, 𝒞           (-((2 * Real.pi * (y * ξ) : ℝ) : ℂ) * Complex.I) * f y := by
    intro ξ
    rw [← integral_const_mul]; congr 1; ext y; ring
  simp_rw [h1]
  rw [← integral_const_mul]
  congr 1; ext ξ; ring

private lemma rieszDeriv_add (f g : SchwartzMap ℝ ℂ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (x : ℝ) :
    rieszDeriv s (fun y => f y + g y) x = rieszDeriv s (⇑f) x + rieszDeriv s (⇑g) x := by
  have hf_int : Integrable (⇑f) volume := f.integrable
  have hg_int : Integrable (⇑g) volume := g.integrable
  have hF_add : ∀ ξ : ℝ, 𝓕 (fun y => f y + g y) ξ = 𝓕 (⇑f) ξ + 𝓕 (⇑g) ξ := by
    intro ξ
    simp only [fourier_apply_eq, mul_add]
    have hmul : ∀ {h : ℝ → ℂ}, Integrable h volume →
        Integrable (fun y : ℝ => 𝒞           (-((2 * Real.pi * (y * ξ) : ℝ) : ℂ) * Complex.I) * h y) volume := by
      intro h hh
      refine hh.norm.mono' ?_ (𝒦                           fun y => ?_)
      · exact (𝒲.comp                     
          ((𝒥.comp                         (continuous_const.mul (continuous_id.mul continuous_const))).neg.mul
            continuous_const)).aestronglyMeasurable.mul hh.aestronglyMeasurable
      · rw [norm_mul, show -((2 * Real.pi * (y * ξ) : ℝ) : ℂ) * Complex.I =
          ((-(2 * Real.pi * (y * ξ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          𝒯                            , one_mul]
    exact integral_add (hmul hf_int) (hmul hg_int)
  simp only [rieszDeriv, fourierInv_apply_eq, hF_add, mul_add]
  have hinv_int : ∀ (S : SchwartzMap ℝ ℂ),
      Integrable (fun ξ : ℝ => 𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
        (((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑S) ξ)) volume := by
    intro S
    have h1 := integrable_rpow_mul_schwartz_fourier S hs0 hs2
    refine h1.norm.mono' ?_ (𝒦                           fun ξ => ?_)
    · exact (𝒲.comp                     
        ((𝒥.comp                         (continuous_const.mul (continuous_id.mul continuous_const))).mul
          continuous_const)).aestronglyMeasurable.mul h1.aestronglyMeasurable
    · rw [norm_mul, 𝒯                            , one_mul]
  exact integral_add (hinv_int f) (hinv_int g)

private lemma rieszDeriv_finsetSum {ι : Type*} (S : Finset ι) (F : ι → SchwartzMap ℝ ℂ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (x : ℝ) :
    rieszDeriv s (fun y => ∑ i ∈ S, F i y) x = ∑ i ∈ S, rieszDeriv s (⇑(F i)) x := by
  classical
  induction S using 𝕔                   with
  | empty =>
    simp only [𝕌               , rieszDeriv, fourierInv_apply_eq, fourier_apply_eq, mul_zero, integral_zero]
  | insert a t ha ih =>
    have hsum_fn : (fun y => ∑ i ∈ insert a t, F i y) = fun y => F a y + (∑ i ∈ t, F i) y := by
      ext y; simp [𝔒                 ha]
    rw [hsum_fn, rieszDeriv_add (F a) (∑ i ∈ t, F i) hs0 hs2 x, 𝔒                 ha]
    congr 1
    have hcoe : (⇑(∑ i ∈ t, F i) : ℝ → ℂ) = fun y => ∑ i ∈ t, F i y := by
      ext y; simp
    rw [hcoe, ih]

private lemma rieszDeriv_continuous (S : SchwartzMap ℝ ℂ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) :
    Continuous (rieszDeriv s (⇑S)) := by
  have h1 := integrable_rpow_mul_schwartz_fourier S hs0 hs2
  have heq : rieszDeriv s (⇑S) = fun x : ℝ =>
      ∫ ξ : ℝ, 𝒞           (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
        (((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑S) ξ) := funext fun x => by rw [rieszDeriv, fourierInv_apply_eq]
  rw [heq]
  refine continuous_of_dominated (bound := fun ξ => ‖((|ξ| ^ s : ℝ) : ℂ) * 𝓕 (⇑S) ξ‖) ?_ ?_ h1.norm ?_
  · intro x
    exact (𝒲.comp                     
      ((𝒥.comp                         (continuous_const.mul (continuous_id.mul continuous_const))).mul
        continuous_const)).aestronglyMeasurable.mul h1.aestronglyMeasurable
  · intro x
    refine 𝒦                           fun ξ => ?_
    rw [norm_mul, 𝒯                            , one_mul]
  · refine 𝒦                           fun ξ => ?_
    exact (𝒲.comp                     
      ((𝒥.comp                         (continuous_const.mul (continuous_const.mul continuous_id))).mul
        continuous_const)).mul continuous_const

private noncomputable def χ₁Bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def χ₁C (x : ℝ) : ℂ := ((χ₁Bump x : ℝ) : ℂ)

private lemma χ₁C_contDiff : ContDiff ℝ ∞ χ₁C :=
  𝓅.contDiff.comp                 χ₁Bump.contDiff

private lemma χ₁C_even (x : ℝ) : χ₁C (-x) = χ₁C x := by
  simp [χ₁C, χ₁Bump.neg]

private lemma χ₁Bump_eq_one_of_abs_le {x : ℝ} (hx : |x| ≤ 1) : χ₁Bump x = 1 :=
  χ₁Bump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, 𝓉           , sub_zero]; exact hx)

private lemma χ₁Bump_eq_zero_of_abs_ge {x : ℝ} (hx : 2 ≤ |x|) : χ₁Bump x = 0 := by
  by_contra hne
  have hmem : x ∈ Metric.ball (0 : ℝ) χ₁Bump.rOut := by
    rw [← χ₁Bump.support_eq]; exact hne
  rw [Metric.mem_ball, 𝓉           , sub_zero] at hmem
  change |x| < 2 at hmem
  linarith

private lemma χ₁C_hasCompactSupport : HasCompactSupport χ₁C := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) ?_
  intro x hx
  have hne : χ₁Bump x ≠ 0 := by intro h0; apply hx; simp [χ₁C, h0]
  have hmem : x ∈ Metric.ball (0 : ℝ) χ₁Bump.rOut := by
    rw [← χ₁Bump.support_eq]; exact hne
  rw [Metric.mem_ball, 𝓉           , sub_zero] at hmem
  change |x| < 2 at hmem
  rw [abs_lt] at hmem
  exact ⟨hmem.1.le, hmem.2.le⟩

private noncomputable def G_N (α : ℝ) (b N : ℕ) (x : ℝ) : ℂ :=
  χ₁C x * W α b N (x : ℂ)

private noncomputable def R_N (α : ℝ) (b N : ℕ) (x : ℝ) : ℂ :=
  W α b N (u₀ x) - G_N α b N x

private lemma G_N_contDiff (α : ℝ) (b N : ℕ) : ContDiff ℝ ∞ (G_N α b N) :=
  χ₁C_contDiff.mul ((W_contDiff α b N).comp 𝓅.contDiff                )

private lemma G_N_hasCompactSupport (α : ℝ) (b N : ℕ) : HasCompactSupport (G_N α b N) :=
  χ₁C_hasCompactSupport.mul_right

private lemma W_comp_u₀_contDiff (α : ℝ) (b N : ℕ) : ContDiff ℝ ∞ (W α b N ∘ u₀) :=
  (W_contDiff α b N).comp u₀_contDiff

private lemma W_comp_u₀_hasCompactSupport (α : ℝ) (b N : ℕ) : HasCompactSupport (W α b N ∘ u₀) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-3 : ℝ)) (b := 3)) ?_
  intro x hx
  have hu : u₀ x ≠ 0 := by
    intro h0; apply hx; simp [𝓌                  , h0, W_zero]
  have hχ : χBump x ≠ 0 := by
    intro h0; apply hu; simp [u₀, h0]
  have hmem : x ∈ Metric.ball (0 : ℝ) χBump.rOut := by
    rw [← χBump.support_eq]; exact hχ
  rw [Metric.mem_ball, 𝓉           , sub_zero] at hmem
  change |x| < 3 at hmem
  rw [abs_lt] at hmem
  exact ⟨hmem.1.le, hmem.2.le⟩

private lemma R_N_contDiff (α : ℝ) (b N : ℕ) : ContDiff ℝ ∞ (R_N α b N) :=
  (W_comp_u₀_contDiff α b N).sub (G_N_contDiff α b N)

private lemma R_N_hasCompactSupport (α : ℝ) (b N : ℕ) : HasCompactSupport (R_N α b N) :=
  (W_comp_u₀_hasCompactSupport α b N).sub (G_N_hasCompactSupport α b N)

private lemma R_N_eq_zero_of_abs_le_one (α : ℝ) (b N : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    R_N α b N x = 0 := by
  have hu : u₀ x = (x : ℂ) := u₀_eq_of_abs_le_two (by linarith)
  have hχ : χ₁Bump x = 1 := χ₁Bump_eq_one_of_abs_le hx
  simp [R_N, G_N, χ₁C, hu, hχ]

private lemma R_N_eq_zero_of_abs_ge_three (α : ℝ) (b N : ℕ) {x : ℝ} (hx : 3 ≤ |x|) :
    R_N α b N x = 0 := by
  have hχ0 : χBump x = 0 := by
    by_contra hne
    have hmem : x ∈ Metric.ball (0 : ℝ) χBump.rOut := by
      rw [← χBump.support_eq]; exact hne
    rw [Metric.mem_ball, 𝓉           , sub_zero] at hmem
    change |x| < 3 at hmem; linarith
  have hχ1 : χ₁Bump x = 0 := χ₁Bump_eq_zero_of_abs_ge (by linarith)
  simp [R_N, G_N, χ₁C, u₀, hχ0, hχ1, W_zero]

private lemma tail_pairing_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {b : ℕ} (hb : 3 ≤ b) :
    ∃ CR : ℝ, 0 ≤ CR ∧ ∀ N : ℕ, ‖∫ x : ℝ, rieszDeriv α (R_N α b N) x * ψ b N x‖ ≤ CR := by
  obtain ⟨Cfar, hCfar0, hCfar⟩ := rieszDeriv_eta_cos_far_bound hα0 hα1
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hr_lt1 : (b : ℝ) ^ (-α) < 1 := 𝓈                                 hb1 (by linarith)
  let MW : ℝ := 2 / (1 - (b : ℝ) ^ (-α))
  have hMW0 : 0 ≤ MW := div_nonneg (by norm_num) (by linarith)
  let CR : ℝ := 6 * (2 * MW) * (Cfar / ((b : ℝ) - 1))
  refine ⟨CR, by positivity, fun N => ?_⟩
  let SR : SchwartzMap ℝ ℂ := (R_N_hasCompactSupport α b N).toSchwartzMap (R_N_contDiff α b N)
  let Sψ : SchwartzMap ℝ ℂ := (ψ_hasCompactSupport b N).toSchwartzMap (ψ_contDiff b N)
  have hSR : ⇑SR = R_N α b N := rfl
  have hSψ : ⇑Sψ = ψ b N := rfl
  have hsymm := integral_rieszDeriv_symm SR Sψ hα0.le (by linarith) (ψ_even b N)
  rw [hSR, hSψ] at hsymm
  rw [hsymm]
  -- Pointwise bound on `rieszDeriv α (ψ b N) x` for `|x| ≥ 1`
  have hψ_far : ∀ x : ℝ, 1 ≤ |x| → ‖rieszDeriv α (ψ b N) x‖ ≤ Cfar / ((b : ℝ) - 1) := by
    intro x hx
    let F : ℕ → SchwartzMap ℝ ℂ := fun k =>
      (ηC_hasCompactSupport.mul_right (f' := fun y : ℝ =>
        ((𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * y) : ℝ) : ℂ))).toSchwartzMap
        (ηC_contDiff.mul (𝓅.contDiff.comp                
          ((contDiff_const.mul contDiff_id).cos)))
    have hF_coe : ∀ k : ℕ, ⇑(F k) = fun y : ℝ =>
        ηC y * ((𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * y) : ℝ) : ℂ) := fun _ => rfl
    have hψ_sum : ψ b N = fun y => ∑ k ∈ 𝒜            N, F k y := by
      ext y
      simp only [ψ, trigSum, 𝓗                 , 𝒶             ]
      refine 𝒴                rfl fun k _ => ?_
      rw [hF_coe]
    rw [hψ_sum, rieszDeriv_finsetSum (𝒜            N) F hα0.le (by linarith) x]
    have hgeom : ∑ k ∈ 𝒜            N, ((b : ℝ)⁻¹) ^ (k + 1) ≤ 1 / ((b : ℝ) - 1) := by
      have hinv_lt1 : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb1
      have hsum : ∑ k ∈ 𝒜            N, ((b : ℝ)⁻¹) ^ k ≤ 1 / (1 - (b : ℝ)⁻¹) := by
        rw [geom_sum_eq hinv_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (inv_nonneg.mpr hb_pos.le) N]) (by linarith)
      have hrew : ∑ k ∈ 𝒜            N, ((b : ℝ)⁻¹) ^ (k + 1) =
          (b : ℝ)⁻¹ * ∑ k ∈ 𝒜            N, ((b : ℝ)⁻¹) ^ k := by
        rw [𝒶             ]; refine 𝒴                rfl fun k _ => ?_; rw [pow_succ']
      rw [hrew]
      calc (b : ℝ)⁻¹ * ∑ k ∈ 𝒜            N, ((b : ℝ)⁻¹) ^ k
          ≤ (b : ℝ)⁻¹ * (1 / (1 - (b : ℝ)⁻¹)) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 / ((b : ℝ) - 1) := by
            have hne1 : (b : ℝ) - 1 ≠ 0 := by linarith
            have hne2 : 1 - (b : ℝ)⁻¹ ≠ 0 := by linarith
            field_simp [hb_pos.ne', hne1, hne2]
    calc ‖∑ k ∈ 𝒜            N, rieszDeriv α (⇑(F k)) x‖
        ≤ ∑ k ∈ 𝒜            N, ‖rieszDeriv α (⇑(F k)) x‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ 𝒜            N, Cfar / (b : ℝ) ^ (k + 1) := by
          refine 𝒹                 fun k _ => ?_
          have hfreq1 : (1 : ℝ) ≤ (b : ℝ) ^ (k + 1) := one_le_pow₀ hb1.le
          exact hCfar ((b : ℝ) ^ (k + 1)) hfreq1 x hx
      _ = Cfar * ∑ k ∈ 𝒜            N, ((b : ℝ)⁻¹) ^ (k + 1) := by
          rw [𝒶             ]; refine 𝒴                rfl fun k _ => ?_
          rw [div_eq_mul_inv, inv_pow]
      _ ≤ Cfar * (1 / ((b : ℝ) - 1)) := mul_le_mul_of_nonneg_left hgeom hCfar0
      _ = Cfar / ((b : ℝ) - 1) := by ring
  -- Pointwise bound on `R_N α b N x * rieszDeriv α (ψ b N) x` for all `x`, supported in `[-3, 3]`
  have hpt_bd : ∀ x : ℝ, ‖R_N α b N x * rieszDeriv α (ψ b N) x‖ ≤ (2 * MW) * (Cfar / ((b : ℝ) - 1)) := by
    intro x
    by_cases hx1 : |x| ≤ 1
    · rw [R_N_eq_zero_of_abs_le_one α b N hx1, zero_mul, norm_zero]
      positivity
    · push Not at hx1
      rw [norm_mul]
      have hR_bd : ‖R_N α b N x‖ ≤ 2 * MW := by
        calc ‖R_N α b N x‖ ≤ ‖W α b N (u₀ x)‖ + ‖χ₁C x * W α b N (x : ℂ)‖ := norm_sub_le _ _
          _ ≤ MW + 1 * MW := by
              refine add_le_add (W_norm_le hα0 hb N (u₀ x)) ?_
              rw [norm_mul, χ₁C, 𝒳                , 𝒪               , abs_of_nonneg χ₁Bump.nonneg]
              exact mul_le_mul χ₁Bump.le_one (W_norm_le hα0 hb N (x : ℂ)) (norm_nonneg _) zero_le_one
          _ = 2 * MW := by ring
      exact mul_le_mul hR_bd (hψ_far x hx1.le) (norm_nonneg _) (by positivity)
  have hsupp_int : ∫ x : ℝ, R_N α b N x * rieszDeriv α (ψ b N) x =
      ∫ x : ℝ in Set.Icc (-3 : ℝ) 3, R_N α b N x * rieszDeriv α (ψ b N) x := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hge3 : 3 ≤ |x| := by
      simp only [𝔟          , not_and_or, not_le] at hx
      rcases hx with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [R_N_eq_zero_of_abs_ge_three α b N hge3, zero_mul]
  rw [hsupp_int]
  have hcont_prod : Continuous (fun x : ℝ => R_N α b N x * rieszDeriv α (ψ b N) x) :=
    (R_N_contDiff α b N).continuous.mul (by rw [← hSψ]; exact rieszDeriv_continuous Sψ hα0.le (by linarith))
  calc ‖∫ x : ℝ in Set.Icc (-3 : ℝ) 3, R_N α b N x * rieszDeriv α (ψ b N) x‖
      ≤ ∫ x : ℝ in Set.Icc (-3 : ℝ) 3, ‖R_N α b N x * rieszDeriv α (ψ b N) x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ in Set.Icc (-3 : ℝ) 3, (2 * MW) * (Cfar / ((b : ℝ) - 1)) := by
        refine setIntegral_mono_on (hcont_prod.norm.integrableOn_Icc) (integrableOn_const (by simp))
          measurableSet_Icc fun x _ => hpt_bd x
    _ = CR := by
        rw [setIntegral_const, smul_eq_mul, 𝓨                          (by norm_num)]
        dsimp [CR]; ring

/-! ### Section 6: Main Fourier Pairing, Hölder Contradiction, and Final Disproof -/

private lemma rpow_add_le_add_rpow {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ α ≤ a ^ α + b ^ α := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    simp [𝔙              hα0.ne']
  have hab_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
  have h1 : a / (a + b) ≤ (a / (a + b)) ^ α := by
    have hle1 : a / (a + b) ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
    calc a / (a + b) = (a / (a + b)) ^ (1 : ℝ) := (𝓁             _).symm
      _ ≤ (a / (a + b)) ^ α := 𝓜                                 (by positivity) hle1 hα0.le hα1.le
  have h2 : b / (a + b) ≤ (b / (a + b)) ^ α := by
    have hle1 : b / (a + b) ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
    calc b / (a + b) = (b / (a + b)) ^ (1 : ℝ) := (𝓁             _).symm
      _ ≤ (b / (a + b)) ^ α := 𝓜                                 (by positivity) hle1 hα0.le hα1.le
  have hsum : (1 : ℝ) ≤ (a ^ α + b ^ α) / (a + b) ^ α := by
    rw [𝓹             ha hab_pos.le] at h1
    rw [𝓹             hb hab_pos.le] at h2
    have h12 : a / (a + b) + b / (a + b) = 1 := by field_simp [hab_pos.ne']
    linarith [show a ^ α / (a + b) ^ α + b ^ α / (a + b) ^ α = (a ^ α + b ^ α) / (a + b) ^ α by ring]
  have hden : 0 < (a + b) ^ α := 𝓊                    hab_pos α
  rwa [one_le_div hden] at hsum

private lemma rpow_sub_one_abs_le {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) :
    |t ^ α - 1| ≤ |t - 1| ^ α := by
  by_cases h1 : 1 ≤ t
  · have htα : 1 ≤ t ^ α := by
      calc (1 : ℝ) = 1 ^ α := (𝓑             α).symm
        _ ≤ t ^ α := 𝒽                 zero_le_one h1 hα0.le
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have hadd := rpow_add_le_add_rpow hα0 hα1 zero_le_one (show 0 ≤ t - 1 by linarith)
    rw [show (1 : ℝ) + (t - 1) = t by ring, 𝓑            ] at hadd
    linarith
  · push Not at h1
    have htα : t ^ α ≤ 1 := 𝔖                ht h1.le hα0.le
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), show -(t - 1) = 1 - t by ring]
    have hadd := rpow_add_le_add_rpow hα0 hα1 ht (show 0 ≤ 1 - t by linarith)
    rw [show t + (1 - t) = 1 by ring, 𝓑            ] at hadd
    linarith

private lemma separated_fourier_integral_bound {α A₁ A₂ u v : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    {f g : ℝ → ℂ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_bd : ∀ ξ : ℝ, ‖f ξ‖ ≤ A₁ / (1 + ξ ^ 2) ^ 2)
    (hg_bd : ∀ ξ : ℝ, ‖g ξ‖ ≤ A₂ / (1 + ξ ^ 2) ^ 2)
    (hM3 : 3 ≤ max |u| |v|) (hsep : (2 / 3 : ℝ) * max |u| |v| ≤ |u - v|) :
    ‖∫ ξ : ℝ, ((|ξ| ^ α : ℝ) : ℂ) * f (ξ - u) * g (ξ - v)‖ ≤
      (486 * A₁ * A₂ * ∫ t : ℝ, (1 + t ^ 2)⁻¹) / (max |u| |v|) ^ 3 := by
  set M : ℝ := max |u| |v|
  have hM_pos : 0 < M := by linarith
  have hdom_pt : ∀ ξ : ℝ,
      ‖((|ξ| ^ α : ℝ) : ℂ) * f (ξ - u) * g (ξ - v)‖ ≤
        (243 * A₁ * A₂ / M ^ 3) * ((1 + (ξ - u) ^ 2)⁻¹ + (1 + (ξ - v) ^ 2)⁻¹) := by
    intro ξ
    rw [norm_mul, norm_mul, 𝒳                , 𝒪               ,
      abs_of_nonneg (𝒵                (abs_nonneg _) _)]
    have hα_le : |ξ| ^ α ≤ 1 + |ξ| := by
      by_cases h1 : |ξ| ≤ 1
      · calc |ξ| ^ α ≤ 1 ^ α := 𝒽                 (abs_nonneg _) h1 hα0.le
          _ = 1 := 𝓑             α
          _ ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
      · push Not at h1
        calc |ξ| ^ α ≤ |ξ| ^ (1 : ℝ) := 𝓋                                h1.le hα1.le
          _ = |ξ| := 𝓁             _
          _ ≤ 1 + |ξ| := by linarith
    have hcase : M / 3 ≤ |ξ - u| ∨ M / 3 ≤ |ξ - v| := by
      have htri : |u - v| ≤ |ξ - u| + |ξ - v| := by
        have : u - v = (ξ - v) - (ξ - u) := by ring
        rw [this]
        calc |(ξ - v) - (ξ - u)| ≤ |ξ - v| + |ξ - u| := abs_sub _ _
          _ = |ξ - u| + |ξ - v| := add_comm _ _
      by_contra h
      push Not at h
      linarith
    have hstep_sym : ∀ {a b' : ℝ}, |b'| ≤ M → M / 3 ≤ |ξ - a| →
        |ξ| ^ α * (A₁ / (1 + (ξ - a) ^ 2) ^ 2) * (A₂ / (1 + (ξ - b') ^ 2) ^ 2) ≤
          (243 * A₁ * A₂ / M ^ 3) * (1 + (ξ - b') ^ 2)⁻¹ := by
      intro a b' hb'M ha_ge
      have hsq_a : M ^ 2 / 9 ≤ 1 + (ξ - a) ^ 2 := by
        have h1 : (M / 3) ^ 2 ≤ |ξ - a| ^ 2 := pow_le_pow_left₀ (by positivity) ha_ge 2
        rw [sq_abs] at h1
        nlinarith
      have hinv_a : 1 / (1 + (ξ - a) ^ 2) ^ 2 ≤ 81 / M ^ 4 := by
        have hsq4 : M ^ 4 / 81 ≤ (1 + (ξ - a) ^ 2) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hsq_a 2
          linarith [show (M ^ 2 / 9) ^ 2 = M ^ 4 / 81 by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hlin : |ξ| ^ α ≤ 3 * M * (1 + (ξ - b') ^ 2) := by
        have htri : |ξ| ≤ |b'| + |ξ - b'| := by
          have : ξ = b' + (ξ - b') := by ring
          conv_lhs => rw [this]
          exact abs_add_le _ _
        have hquad : |ξ - b'| ≤ 1 + (ξ - b') ^ 2 := by
          have h1 := sq_nonneg (|ξ - b'| - 1)
          have h2 := sq_abs (ξ - b')
          nlinarith
        nlinarith [sq_nonneg (ξ - b')]
      have hden_b : 0 < 1 + (ξ - b') ^ 2 := by positivity
      calc |ξ| ^ α * (A₁ / (1 + (ξ - a) ^ 2) ^ 2) * (A₂ / (1 + (ξ - b') ^ 2) ^ 2)
          = A₁ * A₂ * (|ξ| ^ α / (1 + (ξ - b') ^ 2) ^ 2) * (1 / (1 + (ξ - a) ^ 2) ^ 2) := by ring
        _ ≤ A₁ * A₂ * ((3 * M * (1 + (ξ - b') ^ 2)) / (1 + (ξ - b') ^ 2) ^ 2) * (81 / M ^ 4) := by
            have h1 : |ξ| ^ α / (1 + (ξ - b') ^ 2) ^ 2 ≤ (3 * M * (1 + (ξ - b') ^ 2)) / (1 + (ξ - b') ^ 2) ^ 2 :=
              div_le_div_of_nonneg_right hlin (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hinv_a (by positivity) (by positivity)
        _ = (243 * A₁ * A₂ / M ^ 3) * (1 + (ξ - b') ^ 2)⁻¹ := by
            field_simp [hM_pos.ne', hden_b.ne']; ring
    have hprod_le : |ξ| ^ α * ‖f (ξ - u)‖ * ‖g (ξ - v)‖ ≤
        |ξ| ^ α * (A₁ / (1 + (ξ - u) ^ 2) ^ 2) * (A₂ / (1 + (ξ - v) ^ 2) ^ 2) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hf_bd _) (𝒵                (abs_nonneg _) _))
        (hg_bd _) (norm_nonneg _) (by positivity)
    rcases hcase with hu_ge | hv_ge
    · have h1 := hstep_sym (le_max_right |u| |v|) hu_ge
      have hpos : 0 ≤ (1 + (ξ - u) ^ 2)⁻¹ := by positivity
      calc |ξ| ^ α * ‖f (ξ - u)‖ * ‖g (ξ - v)‖
          ≤ (243 * A₁ * A₂ / M ^ 3) * (1 + (ξ - v) ^ 2)⁻¹ := hprod_le.trans h1
        _ ≤ (243 * A₁ * A₂ / M ^ 3) * ((1 + (ξ - u) ^ 2)⁻¹ + (1 + (ξ - v) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have h1 := hstep_sym (le_max_left |u| |v|) hv_ge
      have hcomm : |ξ| ^ α * (A₁ / (1 + (ξ - u) ^ 2) ^ 2) * (A₂ / (1 + (ξ - v) ^ 2) ^ 2) =
          |ξ| ^ α * (A₁ / (1 + (ξ - v) ^ 2) ^ 2) * (A₂ / (1 + (ξ - u) ^ 2) ^ 2) := by ring
      rw [hcomm] at hprod_le
      have hpos : 0 ≤ (1 + (ξ - v) ^ 2)⁻¹ := by positivity
      calc |ξ| ^ α * ‖f (ξ - u)‖ * ‖g (ξ - v)‖
          ≤ (243 * A₁ * A₂ / M ^ 3) * (1 + (ξ - u) ^ 2)⁻¹ := hprod_le.trans h1
        _ ≤ (243 * A₁ * A₂ / M ^ 3) * ((1 + (ξ - u) ^ 2)⁻¹ + (1 + (ξ - v) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hint_shift : ∀ c : ℝ, Integrable (fun ξ : ℝ => (1 + (ξ - c) ^ 2)⁻¹) volume := fun c =>
    integrable_inv_one_add_sq.comp_sub_right c
  have hdom_int : Integrable (fun ξ : ℝ =>
      (243 * A₁ * A₂ / M ^ 3) * ((1 + (ξ - u) ^ 2)⁻¹ + (1 + (ξ - v) ^ 2)⁻¹)) volume :=
    ((hint_shift u).add (hint_shift v)).const_mul _
  have hcont_lhs : Continuous (fun ξ : ℝ => ((|ξ| ^ α : ℝ) : ℂ) * f (ξ - u) * g (ξ - v)) := by
    have hc1 : Continuous (fun ξ : ℝ => ((|ξ| ^ α : ℝ) : ℂ)) :=
      𝒥.comp                         (continuous_abs.rpow_const fun _ => Or.inr hα0.le)
    exact (hc1.mul (hf_cont.comp (continuous_id.sub continuous_const))).mul
      (hg_cont.comp (continuous_id.sub continuous_const))
  have hlhs_int : Integrable (fun ξ : ℝ => ((|ξ| ^ α : ℝ) : ℂ) * f (ξ - u) * g (ξ - v)) volume :=
    hdom_int.mono' hcont_lhs.aestronglyMeasurable (𝒦                           hdom_pt)
  calc ‖∫ ξ : ℝ, ((|ξ| ^ α : ℝ) : ℂ) * f (ξ - u) * g (ξ - v)‖
      ≤ ∫ ξ : ℝ, ‖((|ξ| ^ α : ℝ) : ℂ) * f (ξ - u) * g (ξ - v)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : ℝ, (243 * A₁ * A₂ / M ^ 3) * ((1 + (ξ - u) ^ 2)⁻¹ + (1 + (ξ - v) ^ 2)⁻¹) :=
        integral_mono hlhs_int.norm hdom_int hdom_pt
    _ = (243 * A₁ * A₂ / M ^ 3) * ((∫ ξ : ℝ, (1 + (ξ - u) ^ 2)⁻¹) + (∫ ξ : ℝ, (1 + (ξ - v) ^ 2)⁻¹)) := by
        rw [integral_const_mul, integral_add (hint_shift u) (hint_shift v)]
    _ = (243 * A₁ * A₂ / M ^ 3) * ((∫ t : ℝ, (1 + t ^ 2)⁻¹) + (∫ t : ℝ, (1 + t ^ 2)⁻¹)) := by
        rw [integral_sub_right_eq_self (fun t : ℝ => (1 + t ^ 2)⁻¹) u,
          integral_sub_right_eq_self (fun t : ℝ => (1 + t ^ 2)⁻¹) v]
    _ = (486 * A₁ * A₂ * ∫ t : ℝ, (1 + t ^ 2)⁻¹) / M ^ 3 := by ring

private lemma diagonal_fourier_integral_approx {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ Cdiag : ℝ, 0 ≤ Cdiag ∧ ∀ freq : ℝ, 1 ≤ freq →
      ‖((freq ^ (-α) : ℝ) : ℂ) *
          (∫ ξ : ℝ, ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - freq) * 𝓕 ηC (ξ - freq)) -
        ((∫ x : ℝ, (ηBump x : ℝ) : ℝ) : ℂ)‖ ≤ Cdiag * freq ^ (-α) := by
  let Sχ : SchwartzMap ℝ ℂ := χ₁C_hasCompactSupport.toSchwartzMap χ₁C_contDiff
  let Sη : SchwartzMap ℝ ℂ := ηC_hasCompactSupport.toSchwartzMap ηC_contDiff
  have hSχ : ⇑Sχ = χ₁C := rfl
  have hSη : ⇑Sη = ηC := rfl
  obtain ⟨A₁, hA₁, hbd₁⟩ := schwartz_fourier_decay Sχ
  obtain ⟨A₂, hA₂, hbd₂⟩ := schwartz_fourier_decay Sη
  rw [hSχ] at hbd₁
  rw [hSη] at hbd₂
  let Cdiag : ℝ := A₁ * A₂ * ∫ ζ : ℝ, (1 + ζ ^ 2)⁻¹
  have hCinv_nonneg : 0 ≤ ∫ ζ : ℝ, (1 + ζ ^ 2)⁻¹ := integral_nonneg fun _ => by positivity
  refine ⟨Cdiag, by positivity, fun freq hfreq => ?_⟩
  have hfreq_pos : 0 < freq := by linarith
  -- Step 1: By Plancherel, `∫ ζ, 𝓕 χ₁C ζ * 𝓕 ηC ζ = ∫ x, ηBump x`
  have hplanch : ∫ ζ : ℝ, 𝓕 χ₁C ζ * 𝓕 ηC ζ = ((∫ x : ℝ, (ηBump x : ℝ) : ℝ) : ℂ) := by
    have hp := plancherel_schwartz_even Sχ Sη ηC_even
    rw [hSχ, hSη] at hp
    rw [hp]
    have hprod : (fun x : ℝ => χ₁C x * ηC x) = fun x : ℝ => ((ηBump x : ℝ) : ℂ) := by
      ext x
      by_cases hx : |x| ≤ 1 / 2
      · have h1 : χ₁Bump x = 1 := χ₁Bump_eq_one_of_abs_le (by linarith)
        simp [χ₁C, ηC, h1]
      · push Not at hx
        have h0 : ηBump x = 0 := ηBump_eq_zero_of_abs_ge hx.le
        simp [χ₁C, ηC, h0]
    rw [hprod]
    exact integral_ofReal (𝕜 := ℂ)
  -- Step 2: Shift `ξ = ζ + freq` in the LHS integral
  have hshift : ((freq ^ (-α) : ℝ) : ℂ) *
      (∫ ξ : ℝ, ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - freq) * 𝓕 ηC (ξ - freq)) =
      ∫ ζ : ℝ, ((((|ζ + freq| / freq) ^ α : ℝ) : ℂ)) * (𝓕 χ₁C ζ * 𝓕 ηC ζ) := by
    rw [← integral_const_mul, ← integral_add_right_eq_self _ freq]
    congr 1; ext ζ
    simp only [add_sub_cancel_right]
    have hpow : freq ^ (-α) * |ζ + freq| ^ α = (|ζ + freq| / freq) ^ α := by
      rw [𝓹             (abs_nonneg _) hfreq_pos.le, 𝓘             hfreq_pos.le,
        div_eq_mul_inv, mul_comm]
    calc ((freq ^ (-α) : ℝ) : ℂ) * (((|ζ + freq| ^ α : ℝ) : ℂ) * 𝓕 χ₁C ζ * 𝓕 ηC ζ)
        = (((freq ^ (-α) * |ζ + freq| ^ α : ℝ) : ℂ)) * (𝓕 χ₁C ζ * 𝓕 ηC ζ) := by push_cast; ring
      _ = ((((|ζ + freq| / freq) ^ α : ℝ) : ℂ)) * (𝓕 χ₁C ζ * 𝓕 ηC ζ) := by rw [hpow]
  rw [hshift, ← hplanch]
  have hcont1 : Continuous (𝓕 χ₁C) := by rw [← hSχ, ← SchwartzMap.fourier_coe]; exact (𝓕 Sχ).continuous
  have hcont2 : Continuous (𝓕 ηC) := by rw [← hSη, ← SchwartzMap.fourier_coe]; exact (𝓕 Sη).continuous
  have hint_prod : Integrable (fun ζ : ℝ => 𝓕 χ₁C ζ * 𝓕 ηC ζ) volume := by
    refine (integrable_inv_one_add_sq.const_mul (A₁ * A₂)).mono' (hcont1.mul hcont2).aestronglyMeasurable
      (𝒦                           fun ζ => ?_)
    have hpos : 0 < 1 + ζ ^ 2 := by positivity
    have hge1 : 1 ≤ 1 + ζ ^ 2 := by nlinarith [sq_nonneg ζ]
    rw [norm_mul]
    calc ‖𝓕 χ₁C ζ‖ * ‖𝓕 ηC ζ‖
        ≤ (A₁ / (1 + ζ ^ 2) ^ 2) * (A₂ / (1 + ζ ^ 2) ^ 2) :=
          mul_le_mul (hbd₁ ζ) (hbd₂ ζ) (norm_nonneg _) (by positivity)
      _ = A₁ * A₂ * (1 + ζ ^ 2)⁻¹ * ((1 + ζ ^ 2) ^ 3)⁻¹ := by field_simp [hpos.ne']
      _ ≤ A₁ * A₂ * (1 + ζ ^ 2)⁻¹ * 1 := by
          refine mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (one_le_pow₀ hge1)) (by positivity)
      _ = A₁ * A₂ * (1 + ζ ^ 2)⁻¹ := mul_one _
  have hdiff_pt : ∀ ζ : ℝ,
      ‖((((|ζ + freq| / freq) ^ α - 1 : ℝ) : ℂ)) * (𝓕 χ₁C ζ * 𝓕 ηC ζ)‖ ≤
        (A₁ * A₂ * freq ^ (-α)) * (1 + ζ ^ 2)⁻¹ := by
    intro ζ
    rw [norm_mul, norm_mul, 𝒳                , 𝒪               ]
    have hsub_le : |(|ζ + freq| / freq) ^ α - 1| ≤ freq ^ (-α) * |ζ| ^ α := by
      have h1 := rpow_sub_one_abs_le hα0 hα1 (show 0 ≤ |ζ + freq| / freq by positivity)
      have h2 : |(|ζ + freq| / freq) - 1| ≤ |ζ| / freq := by
        rw [show (|ζ + freq| / freq) - 1 = (|ζ + freq| - |freq|) / freq by
          rw [abs_of_pos hfreq_pos]; field_simp [hfreq_pos.ne']]
        rw [abs_div, abs_of_pos hfreq_pos]
        refine div_le_div_of_nonneg_right ?_ hfreq_pos.le
        simpa [abs_of_pos hfreq_pos] using abs_abs_sub_abs_le_abs_sub (ζ + freq) freq
      have h3 : |(|ζ + freq| / freq) - 1| ^ α ≤ (|ζ| / freq) ^ α :=
        𝒽                 (abs_nonneg _) h2 hα0.le
      have h4 : (|ζ| / freq) ^ α = freq ^ (-α) * |ζ| ^ α := by
        rw [𝓹             (abs_nonneg _) hfreq_pos.le, 𝓘             hfreq_pos.le,
          div_eq_mul_inv, mul_comm]
      linarith
    have hα_le : |ζ| ^ α ≤ 1 + ζ ^ 2 := by
      by_cases h1 : |ζ| ≤ 1
      · calc |ζ| ^ α ≤ 1 ^ α := 𝒽                 (abs_nonneg _) h1 hα0.le
          _ = 1 := 𝓑             α
          _ ≤ 1 + ζ ^ 2 := by nlinarith [sq_nonneg ζ]
      · push Not at h1
        calc |ζ| ^ α ≤ |ζ| ^ (2 : ℝ) := 𝓋                                h1.le (by linarith)
          _ = ζ ^ 2 := by rw [𝓾            , sq_abs]
          _ ≤ 1 + ζ ^ 2 := by linarith
    have hpos : 0 < 1 + ζ ^ 2 := by positivity
    have hge1 : 1 ≤ 1 + ζ ^ 2 := by nlinarith [sq_nonneg ζ]
    calc |(|ζ + freq| / freq) ^ α - 1| * (‖𝓕 χ₁C ζ‖ * ‖𝓕 ηC ζ‖)
        ≤ (freq ^ (-α) * (1 + ζ ^ 2)) * ((A₁ / (1 + ζ ^ 2) ^ 2) * (A₂ / (1 + ζ ^ 2) ^ 2)) := by
          refine mul_le_mul (hsub_le.trans (mul_le_mul_of_nonneg_left hα_le (by positivity)))
            (mul_le_mul (hbd₁ ζ) (hbd₂ ζ) (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = (A₁ * A₂ * freq ^ (-α)) * (1 + ζ ^ 2)⁻¹ * ((1 + ζ ^ 2) ^ 2)⁻¹ := by
          field_simp [hpos.ne']
      _ ≤ (A₁ * A₂ * freq ^ (-α)) * (1 + ζ ^ 2)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (one_le_pow₀ hge1)) (by positivity)
      _ = (A₁ * A₂ * freq ^ (-α)) * (1 + ζ ^ 2)⁻¹ := mul_one _
  have hint_diff : Integrable (fun ζ : ℝ =>
      ((((|ζ + freq| / freq) ^ α - 1 : ℝ) : ℂ)) * (𝓕 χ₁C ζ * 𝓕 ηC ζ)) volume := by
    refine (integrable_inv_one_add_sq.const_mul (A₁ * A₂ * freq ^ (-α))).mono' ?_
      (𝒦                           hdiff_pt)
    have hc : Continuous (fun ζ : ℝ => ((((|ζ + freq| / freq) ^ α - 1 : ℝ) : ℂ))) :=
      𝒥.comp                        
        ((((continuous_abs.comp (continuous_id.add continuous_const)).div_const freq).rpow_const
          fun _ => Or.inr hα0.le).sub continuous_const)
    exact (hc.mul (hcont1.mul hcont2)).aestronglyMeasurable
  have hint_lhs : Integrable (fun ζ : ℝ =>
      ((((|ζ + freq| / freq) ^ α : ℝ) : ℂ)) * (𝓕 χ₁C ζ * 𝓕 ηC ζ)) volume := by
    have heq : (fun ζ : ℝ => ((((|ζ + freq| / freq) ^ α : ℝ) : ℂ)) * (𝓕 χ₁C ζ * 𝓕 ηC ζ)) =
        fun ζ : ℝ => ((((|ζ + freq| / freq) ^ α - 1 : ℝ) : ℂ)) * (𝓕 χ₁C ζ * 𝓕 ηC ζ) +
          𝓕 χ₁C ζ * 𝓕 ηC ζ := by ext ζ; push_cast; ring
    rw [heq]; exact hint_diff.add hint_prod
  rw [← integral_sub hint_lhs hint_prod]
  have hsub_eq : (fun ζ : ℝ =>
      ((((|ζ + freq| / freq) ^ α : ℝ) : ℂ)) * (𝓕 χ₁C ζ * 𝓕 ηC ζ) - 𝓕 χ₁C ζ * 𝓕 ηC ζ) =
      fun ζ : ℝ => ((((|ζ + freq| / freq) ^ α - 1 : ℝ) : ℂ)) * (𝓕 χ₁C ζ * 𝓕 ηC ζ) := by
    ext ζ; push_cast; ring
  rw [hsub_eq]
  calc ‖∫ ζ : ℝ, ((((|ζ + freq| / freq) ^ α - 1 : ℝ) : ℂ)) * (𝓕 χ₁C ζ * 𝓕 ηC ζ)‖
      ≤ ∫ ζ : ℝ, ‖((((|ζ + freq| / freq) ^ α - 1 : ℝ) : ℂ)) * (𝓕 χ₁C ζ * 𝓕 ηC ζ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ζ : ℝ, (A₁ * A₂ * freq ^ (-α)) * (1 + ζ ^ 2)⁻¹ :=
        integral_mono hint_diff.norm (integrable_inv_one_add_sq.const_mul _) hdiff_pt
    _ = Cdiag * freq ^ (-α) := by rw [integral_const_mul]; dsimp [Cdiag]; ring

private noncomputable def pairShift (α u v : ℝ) : ℂ :=
  ∫ ξ : ℝ, ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - u) * 𝓕 ηC (ξ - v)

private lemma pairShift_integrable {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (u v : ℝ) :
    Integrable (fun ξ : ℝ => ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - u) * 𝓕 ηC (ξ - v)) volume := by
  let Sχ : SchwartzMap ℝ ℂ := χ₁C_hasCompactSupport.toSchwartzMap χ₁C_contDiff
  let Sη : SchwartzMap ℝ ℂ := ηC_hasCompactSupport.toSchwartzMap ηC_contDiff
  have hSχ : ⇑Sχ = χ₁C := rfl
  have hSη : ⇑Sη = ηC := rfl
  obtain ⟨A₁, hA₁, hbd₁⟩ := schwartz_fourier_decay Sχ
  obtain ⟨A₂, hA₂, hbd₂⟩ := schwartz_fourier_decay Sη
  rw [hSχ] at hbd₁; rw [hSη] at hbd₂
  have hcont1 : Continuous (𝓕 χ₁C) := by rw [← hSχ, ← SchwartzMap.fourier_coe]; exact (𝓕 Sχ).continuous
  have hcont2 : Continuous (𝓕 ηC) := by rw [← hSη, ← SchwartzMap.fourier_coe]; exact (𝓕 Sη).continuous
  have hcont : Continuous (fun ξ : ℝ => ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - u) * 𝓕 ηC (ξ - v)) :=
    ((𝒥.comp                         (continuous_abs.rpow_const fun _ => Or.inr hα0.le)).mul
      (hcont1.comp (continuous_id.sub continuous_const))).mul
      (hcont2.comp (continuous_id.sub continuous_const))
  refine ((integrable_inv_one_add_sq.comp_sub_right u).const_mul (2 * A₁ * A₂ * (1 + |u|))).mono'
    hcont.aestronglyMeasurable (𝒦                           fun ξ => ?_)
  rw [norm_mul, norm_mul, 𝒳                , 𝒪               ,
    abs_of_nonneg (𝒵                (abs_nonneg _) _)]
  have hα_le : |ξ| ^ α ≤ 1 + |ξ| := by
    by_cases h1 : |ξ| ≤ 1
    · calc |ξ| ^ α ≤ 1 ^ α := 𝒽                 (abs_nonneg _) h1 hα0.le
        _ = 1 := 𝓑             α
        _ ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
    · push Not at h1
      calc |ξ| ^ α ≤ |ξ| ^ (1 : ℝ) := 𝓋                                h1.le hα1.le
        _ = |ξ| := 𝓁             _
        _ ≤ 1 + |ξ| := by linarith
  have htri : |ξ| ≤ |u| + |ξ - u| := by simpa [add_sub_cancel] using abs_add_le u (ξ - u)
  have hq : |ξ - u| ≤ 1 + (ξ - u) ^ 2 := by
    have h1 := sq_nonneg (|ξ - u| - 1); have h2 := sq_abs (ξ - u); nlinarith
  have hquad : 1 + |ξ| ≤ 2 * (1 + |u|) * (1 + (ξ - u) ^ 2) := by
    nlinarith [abs_nonneg u, sq_nonneg (ξ - u)]
  have hpos_u : 0 < 1 + (ξ - u) ^ 2 := by positivity
  have hge1_v : 1 ≤ (1 + (ξ - v) ^ 2) ^ 2 := one_le_pow₀ (by nlinarith [sq_nonneg (ξ - v)])
  have hv_le : A₂ / (1 + (ξ - v) ^ 2) ^ 2 ≤ A₂ := div_le_self hA₂ hge1_v
  calc |ξ| ^ α * ‖𝓕 χ₁C (ξ - u)‖ * ‖𝓕 ηC (ξ - v)‖
      ≤ (2 * (1 + |u|) * (1 + (ξ - u) ^ 2)) * (A₁ / (1 + (ξ - u) ^ 2) ^ 2) * A₂ := by
        refine mul_le_mul (mul_le_mul (hα_le.trans hquad) (hbd₁ _) (norm_nonneg _) (by positivity))
          ((hbd₂ _).trans hv_le) (norm_nonneg _) (by positivity)
    _ = 2 * A₁ * A₂ * (1 + |u|) * (1 + (ξ - u) ^ 2)⁻¹ := by field_simp [hpos_u.ne']

private lemma pairShift_neg (α u v : ℝ) : pairShift α (-u) (-v) = pairShift α u v := by
  dsimp [pairShift]
  rw [← integral_neg_eq_self _ volume]
  congr 1; ext ξ
  rw [abs_neg]
  have h1 : -ξ - -u = -(ξ - u) := by ring
  have h2 : -ξ - -v = -(ξ - v) := by ring
  rw [h1, h2, fourier_even χ₁C_even, fourier_even ηC_even]

private lemma main_pairing_expand {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (b N : ℕ) :
    ∫ ξ : ℝ, ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 (G_N α b N) ξ * 𝓕 (ψ b N) ξ =
      ((∑ j ∈ 𝒜            N, ((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) *
        (∑ k ∈ 𝒜            N, pairShift α 0 ((b : ℝ) ^ (k + 1))) -
      (1 / 2 : ℂ) * (∑ k ∈ 𝒜            N, ((((b : ℝ) ^ (k + 1)) ^ (-α) : ℝ) : ℂ) *
        pairShift α ((b : ℝ) ^ (k + 1)) ((b : ℝ) ^ (k + 1))) -
      (1 / 2 : ℂ) * (∑ j ∈ 𝒜            N, ∑ k ∈ (𝒜            N).filter (fun k => k ≠ j),
        ((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) * pairShift α ((b : ℝ) ^ (j + 1)) ((b : ℝ) ^ (k + 1))) -
      (1 / 2 : ℂ) * (∑ j ∈ 𝒜            N, ∑ k ∈ 𝒜            N,
        ((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) * pairShift α ((b : ℝ) ^ (j + 1)) (-((b : ℝ) ^ (k + 1)))) := by
  let Sχ : SchwartzMap ℝ ℂ := χ₁C_hasCompactSupport.toSchwartzMap χ₁C_contDiff
  let Sη : SchwartzMap ℝ ℂ := ηC_hasCompactSupport.toSchwartzMap ηC_contDiff
  have hχ_int : Integrable χ₁C volume := Sχ.integrable
  have hη_int : Integrable ηC volume := Sη.integrable
  have hP_int := fun u v => pairShift_integrable hα0 hα1 u v
  let cN : ℝ := ∑ j ∈ 𝒜            N, ((b : ℝ) ^ (j + 1)) ^ (-α)
  have hFG : ∀ ξ : ℝ, 𝓕 (G_N α b N) ξ =
      ((cN : ℝ) : ℂ) * 𝓕 χ₁C ξ -
      ∑ j ∈ 𝒜            N,
        ((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) *
          ((1 / 2 : ℂ) * (𝓕 χ₁C (ξ - (b : ℝ) ^ (j + 1)) + 𝓕 χ₁C (ξ + (b : ℝ) ^ (j + 1)))) := by
    intro ξ
    have hG_eq : G_N α b N = fun x =>
        ((cN : ℝ) : ℂ) * χ₁C x -
        ∑ j ∈ 𝒜            N,
          ((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) *
            (χ₁C x * ((𝒷        (2 * Real.pi * (b : ℝ) ^ (j + 1) * x) : ℝ) : ℂ)) := by
      ext x
      simp only [G_N, W, cN, 𝓗                 , 𝒶             , 𝓦             ,
        ← 𝓰                     ]
      refine 𝒴                rfl fun j _ => ?_
      simp only [𝔏                ]; push_cast; ring
    rw [hG_eq, fourier_apply_eq]
    have hexp_int : ∀ {h : ℝ → ℂ}, Integrable h volume →
        Integrable (fun x : ℝ => 𝒞           (-((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) * h x) volume := by
      intro h hh
      refine hh.norm.mono' ?_ (𝒦                           fun x => ?_)
      · exact (𝒲.comp                     
          ((𝒥.comp                         (continuous_const.mul (continuous_id.mul continuous_const))).neg.mul
            continuous_const)).aestronglyMeasurable.mul hh.aestronglyMeasurable
      · rw [norm_mul, show -((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I =
          ((-(2 * Real.pi * (x * ξ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          𝒯                            , one_mul]
    have hterm_int : ∀ j : ℕ, Integrable (fun x : ℝ =>
        ((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) *
          (χ₁C x * ((𝒷        (2 * Real.pi * (b : ℝ) ^ (j + 1) * x) : ℝ) : ℂ))) volume := by
      intro j
      refine (hχ_int.norm.const_mul (((b : ℝ) ^ (j + 1)) ^ (-α))).mono' ?_
        (𝒦                           fun x => ?_)
      · exact (continuous_const.mul (χ₁C_contDiff.continuous.mul
          (𝒥.comp                         (𝓣.comp                   (continuous_const.mul continuous_id))))).aestronglyMeasurable
      · rw [norm_mul, norm_mul, 𝒳                , 𝒳                , 𝒪               , 𝒪               ,
          abs_of_nonneg (𝒵                (by positivity) _)]
        have hcos := 𝔐                   (2 * Real.pi * (b : ℝ) ^ (j + 1) * x)
        have h1 : ‖χ₁C x‖ * |𝒷        (2 * Real.pi * (b : ℝ) ^ (j + 1) * x)| ≤ ‖χ₁C x‖ * 1 :=
          mul_le_mul_of_nonneg_left hcos (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (by linarith) (𝒵                (by positivity) _)
    have hsum_int : Integrable (fun x : ℝ => ∑ j ∈ 𝒜            N,
        ((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) *
          (χ₁C x * ((𝒷        (2 * Real.pi * (b : ℝ) ^ (j + 1) * x) : ℝ) : ℂ))) volume :=
      integrable_finsetSum _ fun j _ => hterm_int j
    simp_rw [mul_sub]
    rw [integral_sub (hexp_int (hχ_int.const_mul _)) (hexp_int hsum_int)]
    congr 1
    · have h1 : (fun x : ℝ => 𝒞           (-((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) *
          (((cN : ℝ) : ℂ) * χ₁C x)) =
          fun x : ℝ => ((cN : ℝ) : ℂ) * (𝒞           (-((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) * χ₁C x) := by
        ext x; ring
      rw [h1, integral_const_mul, ← fourier_apply_eq]
    · simp_rw [𝒶             ]
      rw [integral_finsetSum _ fun j _ => hexp_int (hterm_int j)]
      refine 𝒴                rfl fun j _ => ?_
      have h1 : (fun x : ℝ => 𝒞           (-((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) *
          (((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) *
            (χ₁C x * ((𝒷        (2 * Real.pi * (b : ℝ) ^ (j + 1) * x) : ℝ) : ℂ)))) =
          fun x : ℝ => ((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) *
            (𝒞           (-((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) *
              (χ₁C x * ((𝒷        (2 * Real.pi * (b : ℝ) ^ (j + 1) * x) : ℝ) : ℂ))) := by
        ext x; ring
      rw [h1, integral_const_mul, ← fourier_apply_eq, fourier_mul_cos hχ_int]
  have hFψ : ∀ ξ : ℝ, 𝓕 (ψ b N) ξ =
      ∑ k ∈ 𝒜            N, (1 / 2 : ℂ) * (𝓕 ηC (ξ - (b : ℝ) ^ (k + 1)) + 𝓕 ηC (ξ + (b : ℝ) ^ (k + 1))) := by
    intro ξ
    have hψ_eq : ψ b N = fun x =>
        ∑ k ∈ 𝒜            N, ηC x * ((𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * x) : ℝ) : ℂ) := by
      ext x; simp only [ψ, trigSum, 𝓗                 , 𝒶             ]
    rw [hψ_eq, fourier_apply_eq]
    simp_rw [𝒶             ]
    have hterm_int : ∀ k : ℕ, Integrable (fun x : ℝ =>
        𝒞           (-((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) *
          (ηC x * ((𝒷        (2 * Real.pi * (b : ℝ) ^ (k + 1) * x) : ℝ) : ℂ))) volume := by
      intro k
      refine hη_int.norm.mono' ?_ (𝒦                           fun x => ?_)
      · exact ((𝒲.comp                     
          ((𝒥.comp                         (continuous_const.mul (continuous_id.mul continuous_const))).neg.mul
            continuous_const)).mul (ηC_contDiff.continuous.mul
          (𝒥.comp                         (𝓣.comp                   (continuous_const.mul continuous_id))))).aestronglyMeasurable
      · rw [norm_mul, norm_mul, show -((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I =
          ((-(2 * Real.pi * (x * ξ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          𝒯                            , one_mul, 𝒳                , 𝒪               ]
        have hcos := 𝔐                   (2 * Real.pi * (b : ℝ) ^ (k + 1) * x)
        nlinarith [norm_nonneg (ηC x)]
    rw [integral_finsetSum _ fun k _ => hterm_int k]
    refine 𝒴                rfl fun k _ => ?_
    rw [← fourier_apply_eq, fourier_mul_cos hη_int]
  let f_j : ℕ → ℝ → ℂ := fun j ξ =>
    ((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) *
      ((1 / 2 : ℂ) * (𝓕 χ₁C (ξ - (b : ℝ) ^ (j + 1)) + 𝓕 χ₁C (ξ + (b : ℝ) ^ (j + 1))))
  let g_k : ℕ → ℝ → ℂ := fun k ξ =>
    (1 / 2 : ℂ) * (𝓕 ηC (ξ - (b : ℝ) ^ (k + 1)) + 𝓕 ηC (ξ + (b : ℝ) ^ (k + 1)))
  have hconst_int : ∀ k : ℕ, Integrable (fun ξ : ℝ => ((|ξ| ^ α : ℝ) : ℂ) * (((cN : ℝ) : ℂ) * 𝓕 χ₁C ξ) * g_k k ξ) volume := by
    intro k
    have heq : (fun ξ : ℝ => ((|ξ| ^ α : ℝ) : ℂ) * (((cN : ℝ) : ℂ) * 𝓕 χ₁C ξ) * g_k k ξ) =
        fun ξ : ℝ => (((cN : ℝ) : ℂ) * (1 / 2 : ℂ)) *
          (((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - 0) * 𝓕 ηC (ξ - (b : ℝ) ^ (k + 1)) +
           ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - 0) * 𝓕 ηC (ξ - -((b : ℝ) ^ (k + 1)))) := by
      ext ξ; simp only [g_k, sub_zero, sub_neg_eq_add]; ring
    rw [heq]
    exact ((hP_int 0 ((b : ℝ) ^ (k + 1))).add (hP_int 0 (-((b : ℝ) ^ (k + 1))))).const_mul _
  have hjk_int : ∀ j k : ℕ, Integrable (fun ξ : ℝ => ((|ξ| ^ α : ℝ) : ℂ) * f_j j ξ * g_k k ξ) volume := by
    intro j k
    have heq : (fun ξ : ℝ => ((|ξ| ^ α : ℝ) : ℂ) * f_j j ξ * g_k k ξ) =
        fun ξ : ℝ => (((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) * (1 / 4 : ℂ)) *
          (((((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - (b : ℝ) ^ (j + 1)) * 𝓕 ηC (ξ - (b : ℝ) ^ (k + 1)) +
             ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - -((b : ℝ) ^ (j + 1))) * 𝓕 ηC (ξ - -((b : ℝ) ^ (k + 1)))) +
            ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - (b : ℝ) ^ (j + 1)) * 𝓕 ηC (ξ - -((b : ℝ) ^ (k + 1)))) +
           ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - -((b : ℝ) ^ (j + 1))) * 𝓕 ηC (ξ - (b : ℝ) ^ (k + 1))) := by
      ext ξ; simp only [f_j, g_k, sub_neg_eq_add]; ring
    rw [heq]
    have h12 : Integrable (fun ξ : ℝ =>
        ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - (b : ℝ) ^ (j + 1)) * 𝓕 ηC (ξ - (b : ℝ) ^ (k + 1)) +
        ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - -((b : ℝ) ^ (j + 1))) * 𝓕 ηC (ξ - -((b : ℝ) ^ (k + 1)))) volume :=
      (hP_int _ _).add (hP_int _ _)
    have h123 : Integrable (fun ξ : ℝ =>
        (((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - (b : ℝ) ^ (j + 1)) * 𝓕 ηC (ξ - (b : ℝ) ^ (k + 1)) +
         ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - -((b : ℝ) ^ (j + 1))) * 𝓕 ηC (ξ - -((b : ℝ) ^ (k + 1)))) +
        ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - (b : ℝ) ^ (j + 1)) * 𝓕 ηC (ξ - -((b : ℝ) ^ (k + 1)))) volume :=
      h12.add (hP_int _ _)
    exact (h123.add (hP_int _ _)).const_mul _
  have hconst_val : ∀ k : ℕ,
      ∫ ξ : ℝ, ((|ξ| ^ α : ℝ) : ℂ) * (((cN : ℝ) : ℂ) * 𝓕 χ₁C ξ) * g_k k ξ =
      ((cN : ℝ) : ℂ) * pairShift α 0 ((b : ℝ) ^ (k + 1)) := by
    intro k
    have heq : (fun ξ : ℝ => ((|ξ| ^ α : ℝ) : ℂ) * (((cN : ℝ) : ℂ) * 𝓕 χ₁C ξ) * g_k k ξ) =
        fun ξ : ℝ => (((cN : ℝ) : ℂ) * (1 / 2 : ℂ)) *
          (((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - 0) * 𝓕 ηC (ξ - (b : ℝ) ^ (k + 1)) +
           ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - 0) * 𝓕 ηC (ξ - -((b : ℝ) ^ (k + 1)))) := by
      ext ξ; simp only [g_k, sub_zero, sub_neg_eq_add]; ring
    rw [heq, integral_const_mul, integral_add (hP_int 0 _) (hP_int 0 _)]
    change (((cN : ℝ) : ℂ) * (1 / 2 : ℂ)) * (pairShift α 0 ((b : ℝ) ^ (k + 1)) + pairShift α 0 (-((b : ℝ) ^ (k + 1)))) = _
    have hsym : pairShift α 0 (-((b : ℝ) ^ (k + 1))) = pairShift α 0 ((b : ℝ) ^ (k + 1)) := by
      simpa using pairShift_neg α 0 ((b : ℝ) ^ (k + 1))
    rw [hsym]; ring
  have hjk_val : ∀ j k : ℕ,
      ∫ ξ : ℝ, ((|ξ| ^ α : ℝ) : ℂ) * f_j j ξ * g_k k ξ =
      (1 / 2 : ℂ) * ((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) *
        (pairShift α ((b : ℝ) ^ (j + 1)) ((b : ℝ) ^ (k + 1)) +
         pairShift α ((b : ℝ) ^ (j + 1)) (-((b : ℝ) ^ (k + 1)))) := by
    intro j k
    set u := (b : ℝ) ^ (j + 1)
    set v := (b : ℝ) ^ (k + 1)
    have h12 : Integrable (fun ξ : ℝ =>
        ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - u) * 𝓕 ηC (ξ - v) +
        ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - -u) * 𝓕 ηC (ξ - -v)) volume :=
      (hP_int u v).add (hP_int (-u) (-v))
    have h123 : Integrable (fun ξ : ℝ =>
        (((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - u) * 𝓕 ηC (ξ - v) +
         ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - -u) * 𝓕 ηC (ξ - -v)) +
        ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - u) * 𝓕 ηC (ξ - -v)) volume :=
      h12.add (hP_int u (-v))
    have heq : (fun ξ : ℝ => ((|ξ| ^ α : ℝ) : ℂ) * f_j j ξ * g_k k ξ) =
        fun ξ : ℝ => ((((u ^ (-α) : ℝ) : ℂ)) * (1 / 4 : ℂ)) *
          (((((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - u) * 𝓕 ηC (ξ - v) +
             ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - -u) * 𝓕 ηC (ξ - -v)) +
            ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - u) * 𝓕 ηC (ξ - -v)) +
           ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 χ₁C (ξ - -u) * 𝓕 ηC (ξ - v)) := by
      ext ξ; simp only [f_j, g_k, u, v, sub_neg_eq_add]; ring
    rw [heq, integral_const_mul, integral_add h123 (hP_int (-u) v),
      integral_add h12 (hP_int u (-v)), integral_add (hP_int u v) (hP_int (-u) (-v))]
    change (((u ^ (-α) : ℝ) : ℂ) * (1 / 4 : ℂ)) *
      (((pairShift α u v + pairShift α (-u) (-v)) + pairShift α u (-v)) + pairShift α (-u) v) = _
    have hs1 : pairShift α (-u) (-v) = pairShift α u v := pairShift_neg α u v
    have hs2 : pairShift α (-u) v = pairShift α u (-v) := by simpa using pairShift_neg α u (-v)
    rw [hs1, hs2]; ring
  have hfull_eq : (fun ξ : ℝ => ((|ξ| ^ α : ℝ) : ℂ) * 𝓕 (G_N α b N) ξ * 𝓕 (ψ b N) ξ) =
      fun ξ : ℝ =>
        (∑ k ∈ 𝒜            N, ((|ξ| ^ α : ℝ) : ℂ) * (((cN : ℝ) : ℂ) * 𝓕 χ₁C ξ) * g_k k ξ) -
        (∑ j ∈ 𝒜            N, ∑ k ∈ 𝒜            N, ((|ξ| ^ α : ℝ) : ℂ) * f_j j ξ * g_k k ξ) := by
    ext ξ
    rw [hFG ξ, hFψ ξ]
    change ((|ξ| ^ α : ℝ) : ℂ) * (((cN : ℝ) : ℂ) * 𝓕 χ₁C ξ - ∑ j ∈ 𝒜            N, f_j j ξ) *
        (∑ k ∈ 𝒜            N, g_k k ξ) = _
    rw [mul_sub, sub_mul]
    congr 1
    · exact 𝒶              _ _ _
    · have h1 : ((|ξ| ^ α : ℝ) : ℂ) * (∑ j ∈ 𝒜            N, f_j j ξ) =
          ∑ j ∈ 𝒜            N, ((|ξ| ^ α : ℝ) : ℂ) * f_j j ξ := 𝒶              _ _ _
      calc ((|ξ| ^ α : ℝ) : ℂ) * (∑ j ∈ 𝒜            N, f_j j ξ) * (∑ k ∈ 𝒜            N, g_k k ξ)
          = (∑ j ∈ 𝒜            N, ((|ξ| ^ α : ℝ) : ℂ) * f_j j ξ) * (∑ k ∈ 𝒜            N, g_k k ξ) := by
              rw [h1]
        _ = ∑ j ∈ 𝒜            N, (((|ξ| ^ α : ℝ) : ℂ) * f_j j ξ) * (∑ k ∈ 𝒜            N, g_k k ξ) :=
              𝓦              _ _ _
        _ = ∑ j ∈ 𝒜            N, ∑ k ∈ 𝒜            N, ((|ξ| ^ α : ℝ) : ℂ) * f_j j ξ * g_k k ξ := by
              refine 𝒴                rfl fun j _ => 𝒶              _ _ _
  rw [hfull_eq, integral_sub
    (integrable_finsetSum _ fun k _ => hconst_int k)
    (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hjk_int j k),
    integral_finsetSum _ fun k _ => hconst_int k,
    integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hjk_int j k]
  have hfirst_part : ∑ k ∈ 𝒜            N, ∫ ξ : ℝ, ((|ξ| ^ α : ℝ) : ℂ) * (((cN : ℝ) : ℂ) * 𝓕 χ₁C ξ) * g_k k ξ =
      ((cN : ℝ) : ℂ) * ∑ k ∈ 𝒜            N, pairShift α 0 ((b : ℝ) ^ (k + 1)) := by
    rw [𝒴                rfl fun k _ => hconst_val k, ← 𝒶             ]
  have hdouble : ∑ j ∈ 𝒜            N, ∫ ξ : ℝ, ∑ k ∈ 𝒜            N, ((|ξ| ^ α : ℝ) : ℂ) * f_j j ξ * g_k k ξ =
      (1 / 2 : ℂ) * (∑ k ∈ 𝒜            N, ((((b : ℝ) ^ (k + 1)) ^ (-α) : ℝ) : ℂ) *
        pairShift α ((b : ℝ) ^ (k + 1)) ((b : ℝ) ^ (k + 1))) +
      (1 / 2 : ℂ) * (∑ j ∈ 𝒜            N, ∑ k ∈ (𝒜            N).filter (fun k => k ≠ j),
        ((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) * pairShift α ((b : ℝ) ^ (j + 1)) ((b : ℝ) ^ (k + 1))) +
      (1 / 2 : ℂ) * (∑ j ∈ 𝒜            N, ∑ k ∈ 𝒜            N,
        ((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) * pairShift α ((b : ℝ) ^ (j + 1)) (-((b : ℝ) ^ (k + 1)))) := by
    have hrew : ∀ j ∈ 𝒜            N,
        ∫ ξ : ℝ, ∑ k ∈ 𝒜            N, ((|ξ| ^ α : ℝ) : ℂ) * f_j j ξ * g_k k ξ =
        (1 / 2 : ℂ) * (∑ k ∈ 𝒜            N, ((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) *
          pairShift α ((b : ℝ) ^ (j + 1)) ((b : ℝ) ^ (k + 1))) +
        (1 / 2 : ℂ) * (∑ k ∈ 𝒜            N, ((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) *
          pairShift α ((b : ℝ) ^ (j + 1)) (-((b : ℝ) ^ (k + 1)))) := by
      intro j _
      rw [integral_finsetSum _ fun k _ => hjk_int j k]
      simp_rw [hjk_val, mul_add, 𝓱                     , 𝒶             ]
      congr 1 <;> refine 𝒴                rfl fun k _ => by ring
    rw [𝒴                rfl hrew, 𝓱                     , ← 𝒶             , ← 𝒶             ]
    have hdiag_split : ∑ j ∈ 𝒜            N, ∑ k ∈ 𝒜            N,
          ((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) * pairShift α ((b : ℝ) ^ (j + 1)) ((b : ℝ) ^ (k + 1)) =
        (∑ k ∈ 𝒜            N, ((((b : ℝ) ^ (k + 1)) ^ (-α) : ℝ) : ℂ) *
          pairShift α ((b : ℝ) ^ (k + 1)) ((b : ℝ) ^ (k + 1))) +
        (∑ j ∈ 𝒜            N, ∑ k ∈ (𝒜            N).filter (fun k => k ≠ j),
          ((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) * pairShift α ((b : ℝ) ^ (j + 1)) ((b : ℝ) ^ (k + 1))) := by
      rw [← 𝓱                     ]
      refine 𝒴                rfl fun j hj => ?_
      rw [← 𝓔                                    (𝒜            N) (fun k => k = j)]
      have hf1 : (𝒜            N).filter (fun k => k = j) = {j} := by
        ext k; simp only [𝒱                , 𝕐                   ]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hj, h⟩⟩
      rw [hf1, 𝕃                   ]
    rw [hdiag_split]; ring
  rw [hfirst_part, hdouble]; dsimp [cN]; ring

private lemma norm_lower_of_four_errors {a m e1 e2 e3 e4 : ℝ}
    {A B C D M : ℂ} (hA : ‖A‖ ≤ e1) (hB : ‖-B - M‖ ≤ e4) (hC : ‖C‖ ≤ e2) (hD : ‖D‖ ≤ e3)
    (hM : ‖M‖ = m) (hsum : a = m - (e1 + e2 + e3 + e4)) :
    a ≤ ‖A - B - C - D‖ := by
  have hdiff : A - B - C - D - M = A + (-B - M) - C - D := by ring
  have herr : ‖A - B - C - D - M‖ ≤ e1 + e2 + e3 + e4 := by
    rw [hdiff]
    have h1 := norm_sub_le (A + (-B - M) - C) D
    have h2 := norm_sub_le (A + (-B - M)) C
    have h3 := norm_add_le A (-B - M)
    linarith
  have hrev := norm_sub_le (A - B - C - D) (A - B - C - D - M)
  rw [sub_sub_cancel] at hrev
  linarith

private lemma main_pairing_lower {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {b : ℕ} (hb : 3 ≤ b) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ N : ℕ,
      (1 / 2 : ℝ) * (∫ x : ℝ, (ηBump x : ℝ)) * (N : ℝ) - CG ≤
        ‖∫ x : ℝ, rieszDeriv α (G_N α b N) x * ψ b N x‖ := by
  let Sχ : SchwartzMap ℝ ℂ := χ₁C_hasCompactSupport.toSchwartzMap χ₁C_contDiff
  let Sη : SchwartzMap ℝ ℂ := ηC_hasCompactSupport.toSchwartzMap ηC_contDiff
  have hSχ : ⇑Sχ = χ₁C := rfl
  have hSη : ⇑Sη = ηC := rfl
  obtain ⟨A₁, hA₁, hbd₁⟩ := schwartz_fourier_decay Sχ
  obtain ⟨A₂, hA₂, hbd₂⟩ := schwartz_fourier_decay Sη
  rw [hSχ] at hbd₁; rw [hSη] at hbd₂
  have hcont1 : Continuous (𝓕 χ₁C) := by rw [← hSχ, ← SchwartzMap.fourier_coe]; exact (𝓕 Sχ).continuous
  have hcont2 : Continuous (𝓕 ηC) := by rw [← hSη, ← SchwartzMap.fourier_coe]; exact (𝓕 Sη).continuous
  obtain ⟨Cdiag, hCdiag0, hCdiag⟩ := diagonal_fourier_integral_approx hα0 hα1
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hb3 : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hr_pos : 0 < (b : ℝ) ^ (-α) := 𝓊                    hb_pos _
  have hr_lt1 : (b : ℝ) ^ (-α) < 1 := 𝓈                                 hb1 (by linarith)
  have hCinv_nonneg : 0 ≤ ∫ t : ℝ, (1 + t ^ 2)⁻¹ := integral_nonneg fun _ => by positivity
  let Ksep : ℝ := 486 * A₁ * A₂ * ∫ t : ℝ, (1 + t ^ 2)⁻¹
  have hKsep0 : 0 ≤ Ksep := by positivity
  let CG : ℝ := (1 / (1 - (b : ℝ) ^ (-α))) * Ksep + (1 / 2 : ℝ) * Ksep + (1 / 2 : ℝ) * Ksep +
    (1 / 2 : ℝ) * Cdiag / (1 - (b : ℝ) ^ (-α))
  have hCG0 : 0 ≤ CG := by
    have h1 : 0 < 1 - (b : ℝ) ^ (-α) := by linarith
    positivity
  refine ⟨CG, hCG0, fun N => ?_⟩
  let SG : SchwartzMap ℝ ℂ := (G_N_hasCompactSupport α b N).toSchwartzMap (G_N_contDiff α b N)
  let Sψ : SchwartzMap ℝ ℂ := (ψ_hasCompactSupport b N).toSchwartzMap (ψ_contDiff b N)
  have hSG : ⇑SG = G_N α b N := rfl
  have hSψ : ⇑Sψ = ψ b N := rfl
  have hmul := integral_rieszDeriv_mul SG Sψ hα0.le (by linarith) (ψ_even b N)
  rw [hSG, hSψ] at hmul
  rw [hmul, main_pairing_expand hα0 hα1 b N]
  have hgeom_α : ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (k + 1)) ^ (-α) ≤ 1 / (1 - (b : ℝ) ^ (-α)) := by
    have hpow : ∀ k : ℕ, ((b : ℝ) ^ (k + 1)) ^ (-α) = ((b : ℝ) ^ (-α)) ^ (k + 1) := fun k => by
      rw [← 𝒻                 (b : ℝ) (k + 1), ← 𝓇             hb_pos.le,
        mul_comm, 𝓇             hb_pos.le, 𝒻                ]
    simp_rw [hpow]
    have hrew : ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (-α)) ^ (k + 1) =
        (b : ℝ) ^ (-α) * ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (-α)) ^ k := by
      rw [𝒶             ]; refine 𝒴                rfl fun k _ => by rw [pow_succ']
    rw [hrew]
    have hg : ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (-α)) ^ k ≤ 1 / (1 - (b : ℝ) ^ (-α)) := by
      rw [geom_sum_eq hr_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le N]) (by linarith)
    calc (b : ℝ) ^ (-α) * ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (-α)) ^ k
        ≤ 1 * (1 / (1 - (b : ℝ) ^ (-α))) :=
          mul_le_mul hr_lt1.le hg (𝓒                 fun k _ => pow_nonneg hr_pos.le k) zero_le_one
      _ = 1 / (1 - (b : ℝ) ^ (-α)) := one_mul _
  have hgeom_b : ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (k + 1))⁻¹ ≤ 1 := by
    have hinv_lt1 : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb1
    have hg : ∑ k ∈ 𝒜            N, ((b : ℝ)⁻¹) ^ k ≤ 1 / (1 - (b : ℝ)⁻¹) := by
      rw [geom_sum_eq hinv_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (inv_nonneg.mpr hb_pos.le) N]) (by linarith)
    have hrew : ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (k + 1))⁻¹ =
        (b : ℝ)⁻¹ * ∑ k ∈ 𝒜            N, ((b : ℝ)⁻¹) ^ k := by
      rw [𝒶             ]; refine 𝒴                rfl fun k _ => by rw [← inv_pow, pow_succ']
    rw [hrew]
    calc (b : ℝ)⁻¹ * ∑ k ∈ 𝒜            N, ((b : ℝ)⁻¹) ^ k
        ≤ (b : ℝ)⁻¹ * (1 / (1 - (b : ℝ)⁻¹)) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = 1 / ((b : ℝ) - 1) := by
          have hne1 : (b : ℝ) - 1 ≠ 0 := by linarith
          have hne2 : 1 - (b : ℝ)⁻¹ ≠ 0 := by linarith
          field_simp [hb_pos.ne', hne1, hne2]
      _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hdouble_sum_le : ∑ j ∈ 𝒜            N, ∑ k ∈ 𝒜            N,
      Ksep * (((b : ℝ) ^ (j + 1))⁻¹ * ((b : ℝ) ^ (k + 1))⁻¹) ≤ Ksep := by
    have hfac : ∑ j ∈ 𝒜            N, ∑ k ∈ 𝒜            N,
        Ksep * (((b : ℝ) ^ (j + 1))⁻¹ * ((b : ℝ) ^ (k + 1))⁻¹) =
        Ksep * ((∑ j ∈ 𝒜            N, ((b : ℝ) ^ (j + 1))⁻¹) *
          (∑ k ∈ 𝒜            N, ((b : ℝ) ^ (k + 1))⁻¹)) := by
      calc ∑ j ∈ 𝒜            N, ∑ k ∈ 𝒜            N,
            Ksep * (((b : ℝ) ^ (j + 1))⁻¹ * ((b : ℝ) ^ (k + 1))⁻¹)
          = ∑ j ∈ 𝒜            N, (Ksep * ((b : ℝ) ^ (j + 1))⁻¹) *
              ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (k + 1))⁻¹ := by
            refine 𝒴                rfl fun j _ => ?_
            rw [𝒶             ]; refine 𝒴                rfl fun k _ => by ring
        _ = (∑ j ∈ 𝒜            N, Ksep * ((b : ℝ) ^ (j + 1))⁻¹) *
              ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (k + 1))⁻¹ := (𝓦              _ _ _).symm
        _ = Ksep * ((∑ j ∈ 𝒜            N, ((b : ℝ) ^ (j + 1))⁻¹) *
              ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (k + 1))⁻¹) := by
            rw [← 𝒶             , mul_assoc]
    rw [hfac]
    calc Ksep * ((∑ j ∈ 𝒜            N, ((b : ℝ) ^ (j + 1))⁻¹) * (∑ k ∈ 𝒜            N, ((b : ℝ) ^ (k + 1))⁻¹))
        ≤ Ksep * (1 * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul hgeom_b hgeom_b (𝓒                 fun _ _ => by positivity) zero_le_one) hKsep0
      _ = Ksep := by ring
  have herr1 : ‖((∑ j ∈ 𝒜            N, ((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) *
      (∑ k ∈ 𝒜            N, pairShift α 0 ((b : ℝ) ^ (k + 1)))‖ ≤
      (1 / (1 - (b : ℝ) ^ (-α))) * Ksep := by
    have hcN_nonneg : 0 ≤ ∑ j ∈ 𝒜            N, ((b : ℝ) ^ (j + 1)) ^ (-α) :=
      𝓒                 fun j _ => 𝒵                (by positivity) _
    rw [norm_mul, 𝒳                , 𝒪               , abs_of_nonneg hcN_nonneg]
    have hsum_le : ‖∑ k ∈ 𝒜            N, pairShift α 0 ((b : ℝ) ^ (k + 1))‖ ≤ Ksep := by
      calc ‖∑ k ∈ 𝒜            N, pairShift α 0 ((b : ℝ) ^ (k + 1))‖
          ≤ ∑ k ∈ 𝒜            N, ‖pairShift α 0 ((b : ℝ) ^ (k + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ 𝒜            N, Ksep * ((b : ℝ) ^ (k + 1))⁻¹ := by
            refine 𝒹                 fun k _ => ?_
            have hbk3 : (3 : ℝ) ≤ (b : ℝ) ^ (k + 1) :=
              (show (3 : ℝ) ≤ (b : ℝ) ^ 1 by simpa using hb3).trans (pow_le_pow_right₀ hb1.le (by omega))
            have hmax : max |(0 : ℝ)| |(b : ℝ) ^ (k + 1)| = (b : ℝ) ^ (k + 1) := by
              rw [abs_zero, abs_of_pos (by positivity), max_eq_right (by positivity)]
            have hbd := separated_fourier_integral_bound hα0 hα1 hA₁ hA₂ hcont1 hcont2 hbd₁ hbd₂
              (u := 0) (v := (b : ℝ) ^ (k + 1)) (by rw [hmax]; exact hbk3)
              (by rw [hmax, zero_sub, abs_neg, abs_of_pos (by positivity)]; linarith)
            rw [hmax] at hbd
            have hcube : (b : ℝ) ^ (k + 1) ≤ ((b : ℝ) ^ (k + 1)) ^ 3 := by
              calc (b : ℝ) ^ (k + 1) = ((b : ℝ) ^ (k + 1)) ^ 1 := (pow_one _).symm
                _ ≤ ((b : ℝ) ^ (k + 1)) ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
            calc ‖pairShift α 0 ((b : ℝ) ^ (k + 1))‖ ≤ Ksep / ((b : ℝ) ^ (k + 1)) ^ 3 := hbd
              _ ≤ Ksep / (b : ℝ) ^ (k + 1) :=
                  div_le_div_of_nonneg_left hKsep0 (by positivity) hcube
              _ = Ksep * ((b : ℝ) ^ (k + 1))⁻¹ := div_eq_mul_inv _ _
        _ = Ksep * ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (k + 1))⁻¹ := (𝒶              _ _ _).symm
        _ ≤ Ksep * 1 := mul_le_mul_of_nonneg_left hgeom_b hKsep0
        _ = Ksep := mul_one _
    exact mul_le_mul hgeom_α hsum_le (norm_nonneg _) (by positivity)
  have herr2 : ‖(1 / 2 : ℂ) * (∑ j ∈ 𝒜            N, ∑ k ∈ (𝒜            N).filter (fun k => k ≠ j),
        ((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) * pairShift α ((b : ℝ) ^ (j + 1)) ((b : ℝ) ^ (k + 1)))‖ ≤
      (1 / 2 : ℝ) * Ksep := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hterm : ∀ j k : ℕ, k ≠ j →
        ‖((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) * pairShift α ((b : ℝ) ^ (j + 1)) ((b : ℝ) ^ (k + 1))‖ ≤
        Ksep * (((b : ℝ) ^ (j + 1))⁻¹ * ((b : ℝ) ^ (k + 1))⁻¹) := by
      intro j k hne
      have hbj3 : (3 : ℝ) ≤ (b : ℝ) ^ (j + 1) :=
        (show (3 : ℝ) ≤ (b : ℝ) ^ 1 by simpa using hb3).trans (pow_le_pow_right₀ hb1.le (by omega))
      have hbk3 : (3 : ℝ) ≤ (b : ℝ) ^ (k + 1) :=
        (show (3 : ℝ) ≤ (b : ℝ) ^ 1 by simpa using hb3).trans (pow_le_pow_right₀ hb1.le (by omega))
      have hmax_eq : max |(b : ℝ) ^ (j + 1)| |(b : ℝ) ^ (k + 1)| = max ((b : ℝ) ^ (j + 1)) ((b : ℝ) ^ (k + 1)) := by
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
      have hsep : (2 / 3 : ℝ) * max |(b : ℝ) ^ (j + 1)| |(b : ℝ) ^ (k + 1)| ≤
          |(b : ℝ) ^ (j + 1) - (b : ℝ) ^ (k + 1)| := by
        rw [hmax_eq]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle_step : (b : ℝ) ^ (k + 1) * (b : ℝ) ≤ (b : ℝ) ^ (j + 1) := by
            rw [← pow_succ]; exact pow_le_pow_right₀ hb1.le (by omega)
          have hle_third : (b : ℝ) ^ (k + 1) ≤ (1 / 3 : ℝ) * (b : ℝ) ^ (j + 1) := by nlinarith
          have hle : (b : ℝ) ^ (k + 1) ≤ (b : ℝ) ^ (j + 1) := by linarith
          rw [max_eq_left hle, abs_of_nonneg (by linarith)]; linarith
        · have hle_step : (b : ℝ) ^ (j + 1) * (b : ℝ) ≤ (b : ℝ) ^ (k + 1) := by
            rw [← pow_succ]; exact pow_le_pow_right₀ hb1.le (by omega)
          have hle_third : (b : ℝ) ^ (j + 1) ≤ (1 / 3 : ℝ) * (b : ℝ) ^ (k + 1) := by nlinarith
          have hle : (b : ℝ) ^ (j + 1) ≤ (b : ℝ) ^ (k + 1) := by linarith
          rw [max_eq_right hle, abs_of_nonpos (by linarith)]; linarith
      have hbd := separated_fourier_integral_bound hα0 hα1 hA₁ hA₂ hcont1 hcont2 hbd₁ hbd₂
        (by rw [hmax_eq]; exact hbj3.trans (le_max_left _ _)) hsep
      rw [hmax_eq] at hbd
      have hpow_le1 : ((b : ℝ) ^ (j + 1)) ^ (-α) ≤ 1 := by
        rw [𝓘             (by positivity)]
        exact inv_le_one_of_one_le₀ (𝔗                (by linarith) hα0.le)
      have hprod_le_cube : (b : ℝ) ^ (j + 1) * (b : ℝ) ^ (k + 1) ≤ (max ((b : ℝ) ^ (j + 1)) ((b : ℝ) ^ (k + 1))) ^ 3 := by
        set M := max ((b : ℝ) ^ (j + 1)) ((b : ℝ) ^ (k + 1))
        have h1 : (b : ℝ) ^ (j + 1) ≤ M := le_max_left _ _
        have h2 : (b : ℝ) ^ (k + 1) ≤ M := le_max_right _ _
        have hM1 : 1 ≤ M := by linarith
        have hsq : (b : ℝ) ^ (j + 1) * (b : ℝ) ^ (k + 1) ≤ M ^ 2 := by
          rw [sq]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
        have hcu : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM1 (by omega)
        linarith
      rw [norm_mul, 𝒳                , 𝒪               , abs_of_nonneg (𝒵                (by positivity) _)]
      calc ((b : ℝ) ^ (j + 1)) ^ (-α) * ‖pairShift α ((b : ℝ) ^ (j + 1)) ((b : ℝ) ^ (k + 1))‖
          ≤ 1 * (Ksep / (max ((b : ℝ) ^ (j + 1)) ((b : ℝ) ^ (k + 1))) ^ 3) :=
            mul_le_mul hpow_le1 hbd (norm_nonneg _) zero_le_one
        _ = Ksep / (max ((b : ℝ) ^ (j + 1)) ((b : ℝ) ^ (k + 1))) ^ 3 := one_mul _
        _ ≤ Ksep / ((b : ℝ) ^ (j + 1) * (b : ℝ) ^ (k + 1)) :=
            div_le_div_of_nonneg_left hKsep0 (by positivity) hprod_le_cube
        _ = Ksep * (((b : ℝ) ^ (j + 1))⁻¹ * ((b : ℝ) ^ (k + 1))⁻¹) := by
            rw [div_eq_mul_inv, mul_inv]
    calc ‖∑ j ∈ 𝒜            N, ∑ k ∈ (𝒜            N).filter (fun k => k ≠ j), _‖
        ≤ ∑ j ∈ 𝒜            N, ‖∑ k ∈ (𝒜            N).filter (fun k => k ≠ j), _‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ 𝒜            N, ∑ k ∈ (𝒜            N).filter (fun k => k ≠ j),
            Ksep * (((b : ℝ) ^ (j + 1))⁻¹ * ((b : ℝ) ^ (k + 1))⁻¹) :=
          𝒹                 fun j _ => (norm_sum_le _ _).trans
            (𝒹                 fun k hk => hterm j k (𝒱.mp                 hk).2)
      _ ≤ ∑ j ∈ 𝒜            N, ∑ k ∈ 𝒜            N,
            Ksep * (((b : ℝ) ^ (j + 1))⁻¹ * ((b : ℝ) ^ (k + 1))⁻¹) :=
          𝒹                 fun j _ =>
            𝓓                                     (𝕕                    _ _) fun _ _ _ => by positivity
      _ ≤ Ksep := hdouble_sum_le
  have herr3 : ‖(1 / 2 : ℂ) * (∑ j ∈ 𝒜            N, ∑ k ∈ 𝒜            N,
        ((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) * pairShift α ((b : ℝ) ^ (j + 1)) (-((b : ℝ) ^ (k + 1))))‖ ≤
      (1 / 2 : ℝ) * Ksep := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hterm : ∀ j k : ℕ,
        ‖((((b : ℝ) ^ (j + 1)) ^ (-α) : ℝ) : ℂ) * pairShift α ((b : ℝ) ^ (j + 1)) (-((b : ℝ) ^ (k + 1)))‖ ≤
        Ksep * (((b : ℝ) ^ (j + 1))⁻¹ * ((b : ℝ) ^ (k + 1))⁻¹) := by
      intro j k
      have hbj3 : (3 : ℝ) ≤ (b : ℝ) ^ (j + 1) :=
        (show (3 : ℝ) ≤ (b : ℝ) ^ 1 by simpa using hb3).trans (pow_le_pow_right₀ hb1.le (by omega))
      have hbk3 : (3 : ℝ) ≤ (b : ℝ) ^ (k + 1) :=
        (show (3 : ℝ) ≤ (b : ℝ) ^ 1 by simpa using hb3).trans (pow_le_pow_right₀ hb1.le (by omega))
      have hmax_eq : max |(b : ℝ) ^ (j + 1)| |-((b : ℝ) ^ (k + 1))| = max ((b : ℝ) ^ (j + 1)) ((b : ℝ) ^ (k + 1)) := by
        rw [abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      have hsep : (2 / 3 : ℝ) * max |(b : ℝ) ^ (j + 1)| |-((b : ℝ) ^ (k + 1))| ≤
          |(b : ℝ) ^ (j + 1) - -((b : ℝ) ^ (k + 1))| := by
        rw [hmax_eq, sub_neg_eq_add, abs_of_pos (by positivity)]
        have h1 : max ((b : ℝ) ^ (j + 1)) ((b : ℝ) ^ (k + 1)) ≤ (b : ℝ) ^ (j + 1) + (b : ℝ) ^ (k + 1) :=
          max_le (by linarith) (by linarith)
        linarith
      have hbd := separated_fourier_integral_bound hα0 hα1 hA₁ hA₂ hcont1 hcont2 hbd₁ hbd₂
        (by rw [hmax_eq]; exact hbj3.trans (le_max_left _ _)) hsep
      rw [hmax_eq] at hbd
      have hpow_le1 : ((b : ℝ) ^ (j + 1)) ^ (-α) ≤ 1 := by
        rw [𝓘             (by positivity)]
        exact inv_le_one_of_one_le₀ (𝔗                (by linarith) hα0.le)
      have hprod_le_cube : (b : ℝ) ^ (j + 1) * (b : ℝ) ^ (k + 1) ≤ (max ((b : ℝ) ^ (j + 1)) ((b : ℝ) ^ (k + 1))) ^ 3 := by
        set M := max ((b : ℝ) ^ (j + 1)) ((b : ℝ) ^ (k + 1))
        have h1 : (b : ℝ) ^ (j + 1) ≤ M := le_max_left _ _
        have h2 : (b : ℝ) ^ (k + 1) ≤ M := le_max_right _ _
        have hM1 : 1 ≤ M := by linarith
        have hsq : (b : ℝ) ^ (j + 1) * (b : ℝ) ^ (k + 1) ≤ M ^ 2 := by
          rw [sq]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
        have hcu : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM1 (by omega)
        linarith
      rw [norm_mul, 𝒳                , 𝒪               , abs_of_nonneg (𝒵                (by positivity) _)]
      calc ((b : ℝ) ^ (j + 1)) ^ (-α) * ‖pairShift α ((b : ℝ) ^ (j + 1)) (-((b : ℝ) ^ (k + 1)))‖
          ≤ 1 * (Ksep / (max ((b : ℝ) ^ (j + 1)) ((b : ℝ) ^ (k + 1))) ^ 3) :=
            mul_le_mul hpow_le1 hbd (norm_nonneg _) zero_le_one
        _ = Ksep / (max ((b : ℝ) ^ (j + 1)) ((b : ℝ) ^ (k + 1))) ^ 3 := one_mul _
        _ ≤ Ksep / ((b : ℝ) ^ (j + 1) * (b : ℝ) ^ (k + 1)) :=
            div_le_div_of_nonneg_left hKsep0 (by positivity) hprod_le_cube
        _ = Ksep * (((b : ℝ) ^ (j + 1))⁻¹ * ((b : ℝ) ^ (k + 1))⁻¹) := by
            rw [div_eq_mul_inv, mul_inv]
    calc ‖∑ j ∈ 𝒜            N, ∑ k ∈ 𝒜            N, _‖
        ≤ ∑ j ∈ 𝒜            N, ‖∑ k ∈ 𝒜            N, _‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ 𝒜            N, ∑ k ∈ 𝒜            N,
            Ksep * (((b : ℝ) ^ (j + 1))⁻¹ * ((b : ℝ) ^ (k + 1))⁻¹) :=
          𝒹                 fun j _ => (norm_sum_le _ _).trans (𝒹                 fun k _ => hterm j k)
      _ ≤ Ksep := hdouble_sum_le
  let mainTerm : ℂ := -(((1 / 2 : ℝ) * (∫ x : ℝ, (ηBump x : ℝ)) * (N : ℝ) : ℝ) : ℂ)
  have herr4 : ‖-((1 / 2 : ℂ) * (∑ k ∈ 𝒜            N,
        ((((b : ℝ) ^ (k + 1)) ^ (-α) : ℝ) : ℂ) * pairShift α ((b : ℝ) ^ (k + 1)) ((b : ℝ) ^ (k + 1)))) - mainTerm‖ ≤
      (1 / 2 : ℝ) * Cdiag / (1 - (b : ℝ) ^ (-α)) := by
    have hdiff : -((1 / 2 : ℂ) * (∑ k ∈ 𝒜            N,
          ((((b : ℝ) ^ (k + 1)) ^ (-α) : ℝ) : ℂ) * pairShift α ((b : ℝ) ^ (k + 1)) ((b : ℝ) ^ (k + 1)))) - mainTerm =
        -(1 / 2 : ℂ) * ∑ k ∈ 𝒜            N,
          (((((b : ℝ) ^ (k + 1)) ^ (-α) : ℝ) : ℂ) * pairShift α ((b : ℝ) ^ (k + 1)) ((b : ℝ) ^ (k + 1)) -
            ((∫ x : ℝ, (ηBump x : ℝ) : ℝ) : ℂ)) := by
      rw [𝓰                     , 𝕍               , 𝕘                , nsmul_eq_mul]
      dsimp [mainTerm]; push_cast; ring
    rw [hdiff, norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    calc (1 / 2 : ℝ) * ‖∑ k ∈ 𝒜            N, _‖
        ≤ (1 / 2 : ℝ) * ∑ k ∈ 𝒜            N,
            ‖((((b : ℝ) ^ (k + 1)) ^ (-α) : ℝ) : ℂ) * pairShift α ((b : ℝ) ^ (k + 1)) ((b : ℝ) ^ (k + 1)) -
              ((∫ x : ℝ, (ηBump x : ℝ) : ℝ) : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑ k ∈ 𝒜            N, Cdiag * ((b : ℝ) ^ (k + 1)) ^ (-α) := by
          refine mul_le_mul_of_nonneg_left (𝒹                 fun k _ => ?_) (by norm_num)
          exact hCdiag ((b : ℝ) ^ (k + 1)) (one_le_pow₀ hb1.le)
      _ = (1 / 2 : ℝ) * Cdiag * ∑ k ∈ 𝒜            N, ((b : ℝ) ^ (k + 1)) ^ (-α) := by
          rw [← 𝒶             ]; ring
      _ ≤ (1 / 2 : ℝ) * Cdiag * (1 / (1 - (b : ℝ) ^ (-α))) :=
          mul_le_mul_of_nonneg_left hgeom_α (by positivity)
      _ = (1 / 2 : ℝ) * Cdiag / (1 - (b : ℝ) ^ (-α)) := by ring
  have hmain_norm : ‖mainTerm‖ = (1 / 2 : ℝ) * (∫ x : ℝ, (ηBump x : ℝ)) * (N : ℝ) := by
    dsimp [mainTerm]
    rw [norm_neg, 𝒳                , 𝒪               ,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) ηBump_integral_pos.le) (𝓼               N))]
  exact norm_lower_of_four_errors herr1 herr4 herr2 herr3 hmain_norm rfl

end OMA.P_mo_412961

open MeasureTheory OMA.S_mo_412961 OMA.P_mo_412961
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412961.main) := by
  rintro ⟨α, p, C, hα0, hα1, hp1, hαp, hC0, hbound⟩
  have hp_pos : 0 < p := by linarith
  let q : ℝ := p / (p - 1)
  have hq1 : 1 < q := by
    dsimp [q]; rw [one_lt_div (by linarith)]; linarith
  have hq_pos : 0 < q := by linarith
  have hpq : p.HolderConjugate q := by
    rw [𝔀                       ]
    refine ⟨hp1, ?_⟩
    dsimp [q]
    have hp0 : p ≠ 0 := by linarith
    have hp1' : p - 1 ≠ 0 := by linarith
    field_simp [hp0, hp1']; ring
  obtain ⟨m, Cψ, hm2, _, hCψ0, hψ_bd⟩ := eLpNorm_ψ_le hq1
  let b : ℕ := 2 * m + 1
  have hb3 : 3 ≤ b := by dsimp [b]; omega
  obtain ⟨L, hL0, hW_hold⟩ := W_holder hα0 hα1 hb3
  obtain ⟨CR, hCR0, hCR⟩ := tail_pairing_bound hα0 hα1 hb3
  obtain ⟨CG, hCG0, hCG⟩ := main_pairing_lower hα0 hα1 hb3
  have hu0_fin : eLpNorm (rieszDeriv 1 u₀) (𝒬              (α * p)) volume < ⊤ :=
    eLpNorm_rieszDeriv_one_u₀_lt_top hαp
  let M_u0 : ℝ := (eLpNorm (rieszDeriv 1 u₀) (𝒬              (α * p)) volume).toReal
  have hMu0_eq : eLpNorm (rieszDeriv 1 u₀) (𝒬              (α * p)) volume = 𝒬              M_u0 :=
    (𝔮                     hu0_fin.ne).symm
  let M_rhs : ℝ := C * M_u0 ^ α
  have hMrhs_nonneg : 0 ≤ M_rhs := mul_nonneg hC0.le (𝒵                𝔂                     _)
  let c₀ : ℝ := (1 / 2 : ℝ) * ∫ x : ℝ, (ηBump x : ℝ)
  have hc₀_pos : 0 < c₀ := mul_pos (by norm_num) ηBump_integral_pos
  -- Derive the contradictory upper bound `c₀ * N ≤ (L * M_rhs * Cψ) * √N + CG + CR` for EVERY `N : ℕ`
  have hkey : ∀ N : ℕ, c₀ * (N : ℝ) ≤ (L * M_rhs * Cψ) * 𝓧         N + CG + CR := by
    intro N
    let FN : ℂ → ℂ := fun z => ((L⁻¹ : ℝ) : ℂ) * W α b N z
    have hFN_cd : ContDiff ℝ ∞ FN := contDiff_const.mul (W_contDiff α b N)
    have hFN_zero : FN 0 = 0 := by simp [FN, W_zero]
    have hFN_hold : ∀ z w : ℂ, ‖FN z - FN w‖ ≤ ‖z - w‖ ^ α := by
      intro z w
      have heq : FN z - FN w = ((L⁻¹ : ℝ) : ℂ) * (W α b N z - W α b N w) := by dsimp [FN]; ring
      rw [heq, norm_mul, 𝒳                , 𝒪               , abs_of_pos (inv_pos.mpr hL0)]
      calc L⁻¹ * ‖W α b N z - W α b N w‖ ≤ L⁻¹ * (L * ‖z - w‖ ^ α) :=
            mul_le_mul_of_nonneg_left (hW_hold N z w) (inv_nonneg.mpr hL0.le)
        _ = ‖z - w‖ ^ α := by field_simp [hL0.ne']
    have hmain_est := hbound FN hFN_cd hFN_zero hFN_hold u₀ u₀_contDiff u₀_hasCompactSupport
    have hrhs_eq : 𝒬              C * (eLpNorm (rieszDeriv 1 u₀) (𝒬              (α * p)) volume) ^ α =
        𝒬              M_rhs := by
      rw [hMu0_eq, 𝓎                             𝔂                     hα0.le,
        ← 𝓶                  hC0.le]
    rw [hrhs_eq] at hmain_est
    -- Scale back by `L` to get `eLpNorm (rieszDeriv α (W α b N ∘ u₀)) p ≤ ENNReal.ofReal (L * M_rhs)`
    have hW_lp : eLpNorm (rieszDeriv α (W α b N ∘ u₀)) (𝒬              p) volume ≤
        𝒬              (L * M_rhs) := by
      have hscale : rieszDeriv α (W α b N ∘ u₀) = ((L : ℝ) : ℂ) • rieszDeriv α (FN ∘ u₀) := by
        ext x
        have hcomp : W α b N ∘ u₀ = fun y => ((L : ℝ) : ℂ) * (FN ∘ u₀) y := by
          ext y; simp only [𝓌                  , FN]
          rw [← mul_assoc, ← 𝔶                 , mul_inv_cancel₀ hL0.ne', 𝔴                 , one_mul]
        rw [hcomp, rieszDeriv_const_mul, Pi.smul_apply, smul_eq_mul]
      rw [hscale, eLpNorm_const_smul]
      have hLenorm : ‖((L : ℝ) : ℂ)‖ₑ = 𝒬              L := by
        rw [← ofReal_norm, 𝒳                , 𝒪               , abs_of_pos hL0]
      rw [hLenorm, 𝓶                  hL0.le]
      exact mul_le_mul_right hmain_est _
    -- Upper bound `‖∫ rieszDeriv α (W ∘ u₀) * ψ‖ ≤ (L * M_rhs * Cψ) * √N` via Hölder
    let SWu : SchwartzMap ℝ ℂ := (W_comp_u₀_hasCompactSupport α b N).toSchwartzMap (W_comp_u₀_contDiff α b N)
    have hSWu : ⇑SWu = W α b N ∘ u₀ := rfl
    have hcont_rd : Continuous (rieszDeriv α (W α b N ∘ u₀)) := by
      rw [← hSWu]; exact rieszDeriv_continuous SWu hα0.le (by linarith)
    have hpair_int : Integrable (fun x : ℝ => rieszDeriv α (W α b N ∘ u₀) x * ψ b N x) volume :=
      (hcont_rd.mul (ψ_contDiff b N).continuous).integrable_of_hasCompactSupport
        (ψ_hasCompactSupport b N).mul_left
    have hupper : ‖∫ x : ℝ, rieszDeriv α (W α b N ∘ u₀) x * ψ b N x‖ ≤ (L * M_rhs * Cψ) * 𝓧         N := by
      have h1 : 𝒬              ‖∫ x : ℝ, rieszDeriv α (W α b N ∘ u₀) x * ψ b N x‖ ≤
          𝒬              ((L * M_rhs * Cψ) * 𝓧         N) := by
        have hp0 : 𝒬              p ≠ 0 := by rw [ne_eq, 𝓚                     ]; linarith
        have hq0 : 𝒬              q ≠ 0 := by rw [ne_eq, 𝓚                     ]; linarith
        have hlp_p : (∫⁻ x : ℝ, ‖rieszDeriv α (W α b N ∘ u₀) x‖ₑ ^ p ∂volume) ^ (1 / p) =
            eLpNorm (rieszDeriv α (W α b N ∘ u₀)) (𝒬              p) volume := by
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 𝓢                    ,
            𝓠                     hp_pos.le]
        have hlp_q : (∫⁻ x : ℝ, ‖ψ b N x‖ₑ ^ q ∂volume) ^ (1 / q) =
            eLpNorm (ψ b N) (𝒬              q) volume := by
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 𝓢                    ,
            𝓠                     hq_pos.le]
        calc 𝒬              ‖∫ x : ℝ, rieszDeriv α (W α b N ∘ u₀) x * ψ b N x‖
            ≤ 𝒬              (∫ x : ℝ, ‖rieszDeriv α (W α b N ∘ u₀) x * ψ b N x‖) :=
              𝓖                        (norm_integral_le_integral_norm _)
          _ = ∫⁻ x : ℝ, ‖rieszDeriv α (W α b N ∘ u₀) x * ψ b N x‖ₑ ∂volume :=
              ofReal_integral_norm_eq_lintegral_enorm hpair_int
          _ = ∫⁻ x : ℝ, ((fun y => ‖rieszDeriv α (W α b N ∘ u₀) y‖ₑ) * (fun y => ‖ψ b N y‖ₑ)) x ∂volume := by
              congr 1; ext x; simp [enorm_mul]
          _ ≤ (∫⁻ x : ℝ, ‖rieszDeriv α (W α b N ∘ u₀) x‖ₑ ^ p ∂volume) ^ (1 / p) *
                (∫⁻ x : ℝ, ‖ψ b N x‖ₑ ^ q ∂volume) ^ (1 / q) :=
              𝓷                                  volume hpq
                hcont_rd.enorm.measurable.aemeasurable
                (ψ_contDiff b N).continuous.enorm.measurable.aemeasurable
          _ = eLpNorm (rieszDeriv α (W α b N ∘ u₀)) (𝒬              p) volume *
                eLpNorm (ψ b N) (𝒬              q) volume := by rw [hlp_p, hlp_q]
          _ ≤ 𝒬              (L * M_rhs) * 𝒬              (Cψ * 𝓧         N) :=
              mul_le_mul' hW_lp (hψ_bd N)
          _ = 𝒬              ((L * M_rhs * Cψ) * 𝓧         N) := by
              rw [← 𝓶                  (by positivity)]; congr 1; ring
      exact (𝔯                            (by positivity)).mp h1
    -- Lower bound from `W ∘ u₀ = G_N + R_N`
    have hlower : c₀ * (N : ℝ) - CG - CR ≤ ‖∫ x : ℝ, rieszDeriv α (W α b N ∘ u₀) x * ψ b N x‖ := by
      let SG : SchwartzMap ℝ ℂ := (G_N_hasCompactSupport α b N).toSchwartzMap (G_N_contDiff α b N)
      let SR : SchwartzMap ℝ ℂ := (R_N_hasCompactSupport α b N).toSchwartzMap (R_N_contDiff α b N)
      have hSG : ⇑SG = G_N α b N := rfl
      have hSR : ⇑SR = R_N α b N := rfl
      have hdecomp : W α b N ∘ u₀ = fun x => SG x + SR x := by
        ext x; simp [hSG, hSR, R_N]
      have hrd_add : ∀ x : ℝ, rieszDeriv α (W α b N ∘ u₀) x =
          rieszDeriv α (G_N α b N) x + rieszDeriv α (R_N α b N) x := fun x => by
        rw [hdecomp, rieszDeriv_add SG SR hα0.le (by linarith) x, hSG, hSR]
      have hG_cont : Continuous (rieszDeriv α (G_N α b N)) := by
        rw [← hSG]; exact rieszDeriv_continuous SG hα0.le (by linarith)
      have hR_cont : Continuous (rieszDeriv α (R_N α b N)) := by
        rw [← hSR]; exact rieszDeriv_continuous SR hα0.le (by linarith)
      have hG_int : Integrable (fun x : ℝ => rieszDeriv α (G_N α b N) x * ψ b N x) volume :=
        (hG_cont.mul (ψ_contDiff b N).continuous).integrable_of_hasCompactSupport
          (ψ_hasCompactSupport b N).mul_left
      have hR_int : Integrable (fun x : ℝ => rieszDeriv α (R_N α b N) x * ψ b N x) volume :=
        (hR_cont.mul (ψ_contDiff b N).continuous).integrable_of_hasCompactSupport
          (ψ_hasCompactSupport b N).mul_left
      have hint_split : ∫ x : ℝ, rieszDeriv α (W α b N ∘ u₀) x * ψ b N x =
          (∫ x : ℝ, rieszDeriv α (G_N α b N) x * ψ b N x) +
          (∫ x : ℝ, rieszDeriv α (R_N α b N) x * ψ b N x) := by
        simp_rw [hrd_add, add_mul]
        exact integral_add hG_int hR_int
      rw [hint_split]
      have htri : ‖∫ x : ℝ, rieszDeriv α (G_N α b N) x * ψ b N x‖ -
            ‖∫ x : ℝ, rieszDeriv α (R_N α b N) x * ψ b N x‖ ≤
          ‖(∫ x : ℝ, rieszDeriv α (G_N α b N) x * ψ b N x) +
            (∫ x : ℝ, rieszDeriv α (R_N α b N) x * ψ b N x)‖ := by
        have h := norm_add_le
          ((∫ x : ℝ, rieszDeriv α (G_N α b N) x * ψ b N x) +
            (∫ x : ℝ, rieszDeriv α (R_N α b N) x * ψ b N x))
          (-(∫ x : ℝ, rieszDeriv α (R_N α b N) x * ψ b N x))
        rw [add_neg_cancel_right, norm_neg] at h
        linarith
      have h1 := hCG N
      have h2 := hCR N
      dsimp [c₀]
      linarith
    linarith
  -- Choose `N = K ^ 2` with `K` large enough to get a contradiction
  let B : ℝ := L * M_rhs * Cψ
  let D : ℝ := CG + CR
  let K : ℕ := 𝓴        ((B + D + 1) / c₀) + 1
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by
    have : 1 ≤ K := by omega
    exact_mod_cast this
  have hK_large : (B + D + 1) / c₀ ≤ (K : ℝ) := by
    have h1 : (B + D + 1) / c₀ ≤ (𝓴        ((B + D + 1) / c₀) : ℝ) := 𝔡           _
    have h2 : (K : ℝ) = (𝓴        ((B + D + 1) / c₀) : ℝ) + 1 := by exact_mod_cast rfl
    linarith
  have hcK : B + D + 1 ≤ c₀ * (K : ℝ) := by
    rwa [div_le_iff₀ hc₀_pos, mul_comm] at hK_large
  have hspec := hkey (K ^ 2)
  have hsqrt : 𝓧         ((K ^ 2 : ℕ) : ℝ) = (K : ℝ) := by
    rw [𝔉           , 𝕟            (𝓼               K)]
  rw [hsqrt, 𝔉           ] at hspec
  have hD_nonneg : 0 ≤ D := by dsimp [D]; linarith
  have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
  nlinarith
