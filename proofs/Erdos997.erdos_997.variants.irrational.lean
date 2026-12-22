import FormalConjectures.ErdosProblems.«997»
import Mathlib
open Complex renaming exp → 𝔩,ofReal_ofNat → 𝕎,ofReal_pow → 𝕟,ofReal_mul → 𝕠,norm_ofNat → 𝕡,norm_real → 𝕧,exp_neg → 𝕰,norm_I → 𝕴,I_sq → 𝕼,sin → 𝖐,ofReal_sub → 𝖑,ofReal_sin → 𝖒,ofReal_prod → 𝖓,ofReal_one → 𝖔,ofReal_div → 𝖕,ofReal_add → 𝖖,ofRealCLM → 𝖗,norm_exp_ofReal_mul_I → 𝖘,exp_ne_zero → 𝖙,exp_int_mul_two_pi_mul_I → 𝖚,exp_add → 𝖛
open Finset renaming mem_filter → 𝒜,Icc → 𝒢,mem_coe → 𝒥,sum_congr → 𝒦,mem_Icc → 𝒩,range → 𝒪,mem_product → 𝒰,sum_le_sum → 𝒱,mem_range → 𝒲,sum_le_sum_of_subset_of_nonneg → 𝒳,mem_powerset → 𝒴,union_sdiff_of_subset → 𝒹,card_le_card_of_injOn → 𝒻,sum_filter → 𝒾,mem_univ → 𝒿,dvd_prod_of_mem → 𝓁,prod_const → 𝓂,prod_pos → 𝓃,mul_sum → 𝓇,prod_insert → 𝓈,univ → 𝓉,prod_div_distrib → 𝓋,prod_le_prod → 𝓎,sum_mul_sum → 𝓐,sum_comm → 𝓒,sum_product' → 𝓔,mem_image → 𝓖,sum_mul → 𝓜,sum_const → 𝓠,union_subset → 𝓣,sdiff_subset → 𝓥,induction_on → 𝓦,card_le_card → 𝓧,mem_insert_of_mem → 𝓩,sum_bij → 𝓪,sdiff_eq_empty_iff_subset → 𝓫,disjoint_sdiff → 𝓭,prod_le_prod' → 𝓯,prod_one_add → 𝓰,abs_sum_le_sum_abs → 𝓲,sum_insert → 𝓴,mem_insert → 𝓵,sdiff_union_inter → 𝓶,sum_image → 𝓸,mem_sdiff → 𝓹,prod_mul_distrib → 𝓺,sum_sub_distrib → 𝓼,mem_insert_self → 𝓽,card_pos → 𝓿,card_filter_le → 𝔃,mem_Ioc → 𝔇,inter_eq_left → 𝔈,filter_subset → 𝔉,Ioc → 𝔏,prod_nonneg → 𝔑,disjoint_iff_inter_eq_empty → 𝔒,card_eq_sum_card_fiberwise → 𝔗,sum_nonneg → 𝔙,prod_union → 𝔚,prod_sdiff → 𝔛,prod_empty → 𝔜,prod_congr → 𝔞,card_range → 𝔟,card_empty → 𝔡,union_inter_distrib_right → 𝔢,card_univ → 𝔪,union_sdiff_cancel_left → 𝔫,card_union_of_disjoint → 𝔯,nonempty_iff_ne_empty → 𝔰,union_sdiff_distrib → 𝔴,filter_eq_empty_iff → 𝔵,inter_subset_right → 𝔷,subset_union_left → 𝔸,prod_union_inter → 𝕀,prod_ne_zero_iff → 𝕁,sum_add_distrib → 𝕊,prod_const_one → 𝕍,sum_singleton → 𝕖,sum_range_sub → 𝕗,sum_eq_single → 𝕘,empty_subset → 𝕝,card_product → 𝕞,union_empty → 𝕢,sum_eq_zero → 𝕣,subset_univ → 𝕤,prod_filter → 𝕥,empty_union → 𝕦,sum_subset → 𝕫,mem_union → 𝕯,prod_pow → 𝕳,sum_div → 𝕶,union_subset_union_left → 𝖜,sum_sigma' → 𝖝,sum_range_sub' → 𝖞,sum_pow' → 𝖟,sum_pair → Ā,sum_map → ā,sum_le_univ_sum_of_nonneg → Ă,sum_image_le_of_nonneg → ă,sum_add_sum_compl → Ą,subset_inter_iff → ą,single_le_sum → Ć,sdiff_subset_sdiff → ć,prod_filter_mul_prod_filter_not → Ĉ,prod_dvd_prod_of_subset → ĉ,one_le_prod → Ċ,notMem_empty → ċ,mem_union_right → Č,mem_union_left → č,mem_singleton_self → Ď,mem_singleton → ď,mem_sigma → Đ,mem_inter → đ,mem_compl → Ē,mem_biUnion → ē,inter_subset_left → Ĕ,disjoint_sdiff_inter → ĕ,disjoint_of_subset_right → Ė,disjoint_of_subset_left → ė,card_union_le → Ę,card_sdiff_add_card_inter → ę,card_sdiff → Ě,card_insert_of_notMem → ě,card_image_of_injective → Ĝ,card_image_le → ĝ,card_filter_add_card_filter_not → Ğ,card_eq_one → ğ,card_bij → Ġ,card_biUnion_le → ġ,biUnion_subset → Ģ,Icc_subset_Icc_right → ģ
open Fintype renaming mem_piFinset → 𝓆,prod_sum → 𝔤,piFinset → 𝔥,card_fin → 𝔦,sum_pow → 𝖎,card_piFinset → 𝖏
open Int renaming fract → 𝓾,natCast_nonneg → 𝔣,cast_add → 𝖇
open MeasureTheory renaming volume → 𝔳
open Nat renaming Prime → 𝒯,cast_nonneg → 𝒶,mem_divisors → 𝒷,mod_eq_of_lt → 𝒸,infinite_setOfPred_prime → 𝒽,prod_primeFactors_of_squarefree → 𝓅,prime_of_mem_primeFactors → 𝓌,floor_le → 𝓏,pos_of_ne_zero → 𝓑,lt_floor_add_one → 𝓓,mod_mod_of_dvd → 𝓚,mod_lt → 𝓢,nth_strictMono → 𝓳,succ_le_of_lt → 𝓷,cast_prod → 𝓻,nth_mem_of_infinite → 𝔀,le_mul_of_pos_left → 𝔅,mul_pos → 𝔍,pow_le_pow_right → 𝔎,add_le_add_left → 𝔔,prod_factorization_pow_eq_self → 𝔧,mod_self → 𝔬,le_floor → 𝔭,lt_succ_of_le → 𝔮,lt_of_not_ge → 𝔱,div_add_mod → 𝔶,mul_le_mul → 𝔹,eq_of_mul_eq_mul_right → 𝔾,eq_of_mul_eq_mul_left → 𝕆,nth_count → 𝕌,count → 𝕏,le_mul_of_pos_right → 𝕓,dvd_of_mem_divisors → 𝕔,dvd_iff_mod_eq_zero → 𝕕,sub_zero → 𝕙,divisors → 𝕚,cast_sum → 𝕛,cast_pow → 𝕜,zero_le → 𝕨,mem_primeFactors → 𝕪,mul_le_mul_left → 𝕭,div_mul_le_self → 𝕮,succ_le_succ → 𝕺,le_of_not_lt → 𝕻,lt_succ_iff → 𝕽,le_of_dvd → 𝖂,cast_zero → 𝖃,add_assoc → 𝖄,cast_sub → 𝖅,cast_mul → 𝖆,dvd_mul → 𝖉,add_mod → 𝖊
open Nat.Coprime renaming prod_right → 𝔲
open Real renaming log → 𝒞,sqrt → 𝒬,exp → 𝒵,tendsto_pow_log_div_mul_add_atTop → 𝓀,log_nonneg → 𝓍,sin → 𝓗,lt_log_iff_exp_lt → 𝓘,log_le_log → 𝓛,log_pos → 𝓬,exp_nat_mul → 𝓮,log_pow → 𝓱,exp_pos → 𝔁,tendsto_log_atTop → 𝔂,exp_le_exp → 𝔄,pi_pos → 𝔊,add_one_le_exp → 𝔐,rpow_one → 𝔓,exp_one_lt_d9 → 𝔘,sq_sqrt → 𝔨,sqrt_pos → 𝕃,log_rpow → 𝕄,log_mul → 𝕐,log_lt_iff_lt_exp → 𝕒,neg_one_le_sin → 𝕩,exp_one_gt_d9 → 𝕬,sqrt_le_sqrt → 𝕱,rpow_natCast → 𝕲,norm_eq_abs → 𝕵,log_lt_log → 𝕹,sqrt_one → 𝕾,rpow_mul → 𝕿,log_div → 𝖀,exp_log → 𝖁,cos → 𝖋,sqrt_sq → ĥ,sqrt_nonneg → Ħ,sqrt_mul → ħ,sin_sub_pi → Ĩ,sin_nonneg_of_nonneg_of_le_pi → ĩ,sin_le_one → Ī,sin_add_pi_div_two → ī,sin_add_int_mul_two_pi → Ĭ,rpow_le_rpow_of_exponent_le → ĭ,rpow_add → Į,pi_lt_d2 → į,one_sub_sq_div_two_le_cos → İ,log_le_sub_one_of_pos → ı,dist_eq → Ĳ
open Set renaming MapsTo → 𝓙,InjOn → 𝓨


/-!
Elementary proof of Erdős Problem 997 (irrational variant):
there exists an irrational `α` such that `n ↦ fract (α * p_n)` is not well-distributed.
-/

namespace OMA_Erdos997

open scoped BigOperators
open Filter Set

noncomputable section

/- Section 1: Trigonometric polynomial Q_R, interval integrals, and Baire category -/

def eC (t : ℝ) : ℂ := 𝔩           (2 * Real.pi * Complex.I * (t : ℂ))

lemma eC_zero : eC 0 = 1 := by simp [eC]

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; push_cast; rw [mul_add, 𝖛              ]

lemma eC_neg (x : ℝ) : eC (-x) = (eC x)⁻¹ := by
  unfold eC; push_cast; rw [mul_neg, 𝕰              ]

lemma norm_eC (t : ℝ) : ‖eC t‖ = 1 := by
  unfold eC
  have h : (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, 𝖘                            ]

lemma continuous_eC_mul (ξ : ℝ) : Continuous (fun x : ℝ => eC (ξ * x)) := by
  unfold eC; fun_prop

lemma integral_eC_eq (ξ a b : ℝ) (hξ : ξ ≠ 0) :
    ∫ x in a..b, eC (ξ * x) = (eC (ξ * b) - eC (ξ * a)) / (2 * Real.pi * Complex.I * (ξ : ℂ)) := by
  set c : ℂ := 2 * Real.pi * Complex.I * (ξ : ℂ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hξ)
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => eC (ξ * t) / c) (eC (ξ * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
      simpa using (𝖗.hasDerivAt                 (x := x)).const_mul c
    have h2 : HasDerivAt (fun t : ℝ => 𝔩           (c * (t : ℂ))) (𝔩           (c * (x : ℂ)) * c) x :=
      h1.cexp
    have h3 : ∀ t : ℝ, eC (ξ * t) = 𝔩           (c * (t : ℂ)) := by
      intro t; unfold eC; dsimp [c]; push_cast; ring_nf
    simp_rw [h3]
    simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
  have hint : IntervalIntegrable (fun x : ℝ => eC (ξ * x)) 𝔳                    a b :=
    (continuous_eC_mul ξ).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

lemma norm_integral_eC_le (ξ a b : ℝ) (hξ : ξ ≠ 0) :
    ‖∫ x in a..b, eC (ξ * x)‖ ≤ 1 / (Real.pi * |ξ|) := by
  rw [integral_eC_eq ξ a b hξ, norm_div]
  have hnum : ‖eC (ξ * b) - eC (ξ * a)‖ ≤ 2 := by
    calc ‖eC (ξ * b) - eC (ξ * a)‖ ≤ ‖eC (ξ * b)‖ + ‖eC (ξ * a)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_eC, norm_eC]; norm_num
  have hden : ‖(2 : ℂ) * Real.pi * Complex.I * (ξ : ℂ)‖ = 2 * Real.pi * |ξ| := by
    simp only [norm_mul, 𝕡                 , 𝕧                , 𝕵               ,
      𝕴             , mul_one, abs_of_pos 𝔊          ]
  rw [hden]
  have hpos : 0 < 2 * Real.pi * |ξ| := by positivity
  calc ‖eC (ξ * b) - eC (ξ * a)‖ / (2 * Real.pi * |ξ|) ≤ 2 / (2 * Real.pi * |ξ|) :=
        div_le_div_of_nonneg_right hnum hpos.le
    _ = 1 / (Real.pi * |ξ|) := by field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hξ]

lemma integral_eC_unit_int (n : ℤ) :
    ∫ x in (0 : ℝ)..1, eC ((n : ℝ) * x) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp [eC_zero]
  · rw [if_neg hn, integral_eC_eq (n : ℝ) 0 1 (Int.cast_ne_zero.mpr hn)]
    have h1 : eC ((n : ℝ) * 1) = 1 := by
      rw [mul_one]; unfold eC; push_cast
      have : (2 : ℂ) * Real.pi * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [this]; exact 𝖚                                n
    rw [h1, mul_zero, eC_zero, sub_self, zero_div]

def qPoly (R : ℕ) (x : ℝ) : ℝ := ((1 + 𝓗        (2 * Real.pi * x)) / 2) ^ R

lemma qPoly_bounds (R : ℕ) (x : ℝ) : 0 ≤ qPoly R x ∧ qPoly R x ≤ 1 := by
  have h1 := 𝕩                   (2 * Real.pi * x)
  have h2 := Ī               (2 * Real.pi * x)
  exact ⟨pow_nonneg (by linarith) R, pow_le_one₀ (by linarith) (by linarith)⟩

lemma qPoly_le_half_pow (R : ℕ) {x : ℝ} (h : 𝓗        (2 * Real.pi * x) ≤ 0) :
    qPoly R x ≤ (1 / 2 : ℝ) ^ R := by
  have h1 := 𝕩                   (2 * Real.pi * x)
  exact pow_le_pow_left₀ (by linarith) (by linarith) R

lemma sin_gt_zero_of_qPoly_gt (R : ℕ) {x : ℝ} (h : (1 / 2 : ℝ) ^ R < qPoly R x) :
    0 < 𝓗        (2 * Real.pi * x) := by
  by_contra hle; push Not at hle
  linarith [qPoly_le_half_pow R hle]

lemma cos_ge_one_sub_sq_div_two (t : ℝ) : 1 - t ^ 2 / 2 ≤ 𝖋        t :=
  İ                              (x := t)

lemma qPoly_integral_lb (k R : ℕ) (hk : 1 ≤ k) :
    (1 / (4 * (k : ℝ))) * (1 - 1 / (6 * (k : ℝ))) ^ R ≤ ∫ x in (0 : ℝ)..1, qPoly R x := by
  have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set ε : ℝ := 1 / (8 * (k : ℝ))
  have hε : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 8 := by
    dsimp [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have ha0 : 0 ≤ (1 / 4 : ℝ) - ε := by linarith
  have hb1 : (1 / 4 : ℝ) + ε ≤ 1 := by linarith
  have hab : (1 / 4 : ℝ) - ε ≤ (1 / 4 : ℝ) + ε := by linarith
  have hcont : Continuous (qPoly R) := by unfold qPoly; fun_prop
  have hpt : ∀ x ∈ Set.Icc ((1 / 4 : ℝ) - ε) ((1 / 4 : ℝ) + ε),
      (1 - 1 / (6 * (k : ℝ))) ^ R ≤ qPoly R x := by
    intro x hx
    have hsin : 𝓗        (2 * Real.pi * x) = 𝖋        (2 * Real.pi * (x - 1 / 4)) := by
      have : 2 * Real.pi * x = 2 * Real.pi * (x - 1 / 4) + Real.pi / 2 := by ring
      rw [this, ī                      ]
    have hcos := cos_ge_one_sub_sq_div_two (2 * Real.pi * (x - 1 / 4))
    have hdx : |x - 1 / 4| ≤ ε := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hpi : Real.pi < 3.2 := lt_trans į             (by norm_num)
    have hsq : (2 * Real.pi * (x - 1 / 4)) ^ 2 / 2 ≤ 1 / (3 * (k : ℝ)) := by
      have h1 : |2 * Real.pi * (x - 1 / 4)| ≤ 2 * Real.pi * ε := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        exact mul_le_mul_of_nonneg_left hdx (by positivity)
      have h2 : (2 * Real.pi * (x - 1 / 4)) ^ 2 ≤ (2 * Real.pi * ε) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h3 : (2 * Real.pi * ε) ^ 2 / 2 = Real.pi ^ 2 / (32 * (k : ℝ) ^ 2) := by
        dsimp [ε]; field_simp; ring
      have h4 : Real.pi ^ 2 / (32 * (k : ℝ) ^ 2) ≤ 1 / (3 * (k : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpi2 : Real.pi ^ 2 ≤ 10.24 := by nlinarith [𝔊          ]
        nlinarith
      linarith
    have hbase : 1 - 1 / (6 * (k : ℝ)) ≤ (1 + 𝓗        (2 * Real.pi * x)) / 2 := by
      have hdiv : (1 / (3 * (k : ℝ))) / 2 = 1 / (6 * (k : ℝ)) := by ring
      rw [hsin]; linarith
    exact pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one (by positivity)]; linarith) hbase R
  have h1 : ∫ x in (0 : ℝ)..((1 / 4 : ℝ) - ε), qPoly R x ≥ 0 :=
    intervalIntegral.integral_nonneg ha0 (fun x _ => (qPoly_bounds R x).1)
  have h2 : ∫ x in ((1 / 4 : ℝ) + ε)..1, qPoly R x ≥ 0 :=
    intervalIntegral.integral_nonneg hb1 (fun x _ => (qPoly_bounds R x).1)
  have h3 : ∫ x in ((1 / 4 : ℝ) - ε)..((1 / 4 : ℝ) + ε), (1 - 1 / (6 * (k : ℝ))) ^ R ≤
      ∫ x in ((1 / 4 : ℝ) - ε)..((1 / 4 : ℝ) + ε), qPoly R x :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const (hcont.intervalIntegrable _ _) hpt
  have h3c : ∫ _ in ((1 / 4 : ℝ) - ε)..((1 / 4 : ℝ) + ε), (1 - 1 / (6 * (k : ℝ))) ^ R =
      (1 / (4 * (k : ℝ))) * (1 - 1 / (6 * (k : ℝ))) ^ R := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have : ((1 / 4 : ℝ) + ε) - ((1 / 4 : ℝ) - ε) = 1 / (4 * (k : ℝ)) := by
      dsimp [ε]; field_simp; ring
    rw [this]
  have hsplit : (∫ x in (0 : ℝ)..((1 / 4 : ℝ) - ε), qPoly R x) +
      (∫ x in ((1 / 4 : ℝ) - ε)..((1 / 4 : ℝ) + ε), qPoly R x) +
      (∫ x in ((1 / 4 : ℝ) + ε)..1, qPoly R x) = ∫ x in (0 : ℝ)..1, qPoly R x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  linarith

lemma qPoly_choose_R (k : ℕ) (hk : 1 ≤ k) :
    ∃ R : ℕ, (1 / 2 : ℝ) ^ R < (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, qPoly R x) ^ k := by
  have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hbern : (5 / 6 : ℝ) ≤ (1 - 1 / (6 * (k : ℝ))) ^ k := by
    have h1 := one_add_mul_le_pow (a := -(1 / (6 * (k : ℝ)))) (by
      have : 1 / (6 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith) k
    have h2 : (1 : ℝ) + (k : ℝ) * -(1 / (6 * (k : ℝ))) = 5 / 6 := by
      field_simp; ring
    rw [sub_eq_add_neg]; linarith
  have h53 : (1 : ℝ) < 5 / 3 := by norm_num
  obtain ⟨R, hR⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h53).eventually_gt_atTop (2 * (4 * (k : ℝ)) ^ k)).exists
  refine ⟨R, ?_⟩
  have hlb := qPoly_integral_lb k R hk
  have hnn : 0 ≤ (1 / (4 * (k : ℝ))) * (1 - 1 / (6 * (k : ℝ))) ^ R := by
    have : 0 ≤ 1 - 1 / (6 * (k : ℝ)) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
    positivity
  have hpow : ((1 / (4 * (k : ℝ))) * (1 - 1 / (6 * (k : ℝ))) ^ R) ^ k ≤
      (∫ x in (0 : ℝ)..1, qPoly R x) ^ k := pow_le_pow_left₀ hnn hlb k
  have hpow2 : (1 / (4 * (k : ℝ)) ^ k) * (5 / 6 : ℝ) ^ R ≤
      ((1 / (4 * (k : ℝ))) * (1 - 1 / (6 * (k : ℝ))) ^ R) ^ k := by
    rw [mul_pow (1 / (4 * (k : ℝ))), one_div_pow, ← pow_mul, mul_comm R k, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hbern R) (by positivity)
  have hstrict : (1 / 2 : ℝ) ^ R < (1 / 2 : ℝ) * ((1 / (4 * (k : ℝ)) ^ k) * (5 / 6 : ℝ) ^ R) := by
    have hpos : (0 : ℝ) < (4 * (k : ℝ)) ^ k := by positivity
    have hpos2 : (0 : ℝ) < (1 / 2 : ℝ) ^ R := by positivity
    have h53eq : (5 / 3 : ℝ) ^ R = (5 / 6 : ℝ) ^ R / (1 / 2 : ℝ) ^ R := by
      rw [← div_pow]; norm_num
    rw [h53eq, lt_div_iff₀ hpos2] at hR
    have : (1 / 2 : ℝ) ^ R * (2 * (4 * (k : ℝ)) ^ k) < (5 / 6 : ℝ) ^ R := by linarith
    have := div_lt_div_of_pos_right this (show (0 : ℝ) < 2 * (4 * (k : ℝ)) ^ k by positivity)
    rw [mul_div_cancel_right₀ _ (by positivity)] at this
    calc (1 / 2 : ℝ) ^ R < (5 / 6 : ℝ) ^ R / (2 * (4 * (k : ℝ)) ^ k) := this
      _ = (1 / 2 : ℝ) * ((1 / (4 * (k : ℝ)) ^ k) * (5 / 6 : ℝ) ^ R) := by field_simp
  linarith

def w3 (u : Fin 3) : ℂ := match u.1 with | 0 => 1 / 2 | 1 => -Complex.I / 4 | _ => Complex.I / 4
def v3 (u : Fin 3) : ℤ := match u.1 with | 0 => 0 | 1 => 1 | _ => -1

lemma sum_norm_w3 : ∑ u : Fin 3, ‖w3 u‖ = 1 := by
  rw [Fin.sum_univ_three]
  simp only [w3, Fin.val_zero, Fin.val_one, Fin.val_two, norm_div, norm_neg, 𝕴             ,
    norm_one, 𝕡                 ]
  norm_num

lemma qPoly_one_expand (x : ℝ) :
    (((1 + 𝓗        (2 * Real.pi * x)) / 2 : ℝ) : ℂ) = ∑ u : Fin 3, w3 u * eC ((v3 u : ℝ) * x) := by
  rw [Fin.sum_univ_three]
  simp only [w3, v3, Fin.val_zero, Fin.val_one, Fin.val_two, Int.cast_zero, zero_mul, eC_zero,
    mul_one, Int.cast_one, one_mul, Int.cast_neg, neg_mul, eC_neg]
  have hsin : (𝓗        (2 * Real.pi * x) : ℂ) = (eC x - (eC x)⁻¹) / (2 * Complex.I) := by
    rw [𝖒                 , 𝖐          ]
    unfold eC
    rw [𝕠                 , 𝕠                 , 𝕎                   ]
    have h1' : (2 : ℂ) * (Real.pi : ℂ) * (x : ℂ) * Complex.I = (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) := by ring
    have h2' : -((2 : ℂ) * (Real.pi : ℂ) * (x : ℂ)) * Complex.I = -((2 : ℂ) * Real.pi * Complex.I * (x : ℂ)) := by ring
    rw [h1', h2', 𝕰              ]
    field_simp [Complex.I_ne_zero]
    ring_nf; rw [𝕼           ]; ring
  rw [𝖕                 , 𝖖                 , 𝖔                 , 𝕎                   , hsin]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have heC : eC x ≠ 0 := 𝖙                   _
  field_simp [hI, heC]
  ring_nf; rw [𝕼           ]; ring

lemma qPoly_expand (R : ℕ) (x : ℝ) :
    (qPoly R x : ℂ) = ∑ σ : Fin R → Fin 3, (∏ r : Fin R, w3 (σ r)) * eC (((∑ r : Fin R, v3 (σ r) : ℤ) : ℝ) * x) := by
  unfold qPoly; rw [𝕟                 , qPoly_one_expand, 𝖎              ]
  apply 𝒦                rfl; intro σ _
  rw [𝓺                      ]
  congr 1
  have hprod : ∀ (s : Finset (Fin R)),
      ∏ r ∈ s, eC ((v3 (σ r) : ℝ) * x) = eC (((∑ r ∈ s, v3 (σ r) : ℤ) : ℝ) * x) := by
    intro s; induction s using 𝓦                   with
    | empty => simp [eC_zero]
    | insert a s ha ih =>
      rw [𝓈                  ha, 𝓴                 ha, ih, 𝖇           , add_mul, eC_add]
  exact hprod 𝓉          

lemma qPoly_integral_eq_zero_freq (R : ℕ) :
    ((∫ x in (0 : ℝ)..1, qPoly R x : ℝ) : ℂ) =
      ∑ σ ∈ 𝓉.filter           (fun σ : Fin R → Fin 3 => ∑ r : Fin R, v3 (σ r) = 0),
        ∏ r : Fin R, w3 (σ r) := by
  have h1 : ((∫ x in (0 : ℝ)..1, qPoly R x : ℝ) : ℂ) = ∫ x in (0 : ℝ)..1, (qPoly R x : ℂ) :=
    (intervalIntegral.integral_ofReal).symm
  rw [h1]
  simp_rw [qPoly_expand R]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_eC_unit_int]
    rw [𝒾                ]
    apply 𝒦                rfl; intro σ _
    split_ifs <;> simp
  · intro σ _; exact ((continuous_eC_mul _).const_mul _).intervalIntegrable 0 1

lemma dense_U_of_no_small_rel
    (hNoRel : ∀ (k H M : ℕ), 1 ≤ k → ∃ m : ℕ, ∀ h : Fin k → ℤ,
      (∀ j, |h j| ≤ (H : ℤ)) → h ≠ 0 →
      (M : ℤ) < |∑ j : Fin k, h j * (Nat.nth 𝒯         (m + 1 + j.1) : ℤ)|)
    (k : ℕ) (hk : 1 ≤ k) :
    Dense (⋃ m : ℕ, ⋂ j ∈ 𝔏          m (m + k),
      {α : ℝ | 0 < 𝓗        (2 * Real.pi * (α * (Nat.nth 𝒯         j : ℝ)))}) := by
  rw [Metric.dense_iff]
  intro α₀ δ hδ
  obtain ⟨R, hR⟩ := qPoly_choose_R k hk
  set I0 : ℝ := ∫ x in (0 : ℝ)..1, qPoly R x
  have hI0_pos : 0 < I0 := by
    have h1 := qPoly_integral_lb k R hk
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2 : 0 < 1 - 1 / (6 * (k : ℝ)) := by
      have : 1 / (6 * (k : ℝ)) ≤ 1 / 6 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have : 0 < (1 / (4 * (k : ℝ))) * (1 - 1 / (6 * (k : ℝ))) ^ R := by positivity
    linarith
  set gap : ℝ := I0 ^ k - (1 / 2 : ℝ) ^ R
  have hgap : 0 < gap := by dsimp [gap]; linarith [pow_pos hI0_pos k]
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / (Real.pi * δ * gap))
  obtain ⟨m, hm⟩ := hNoRel k R M hk
  let p := Nat.nth 𝒯        
  set a : ℝ := α₀ - δ / 2; set b : ℝ := α₀ + δ / 2
  have hab : a < b := by dsimp [a, b]; linarith
  have hba : b - a = δ := by dsimp [a, b]; ring
  let F : ℝ → ℝ := fun α => ∏ j : Fin k, qPoly R (α * (p (m + 1 + j.1) : ℝ))
  have hF_expand : ∀ α : ℝ, (F α : ℂ) =
      ∑ τ : Fin k → (Fin R → Fin 3),
        (∏ j : Fin k, ∏ r : Fin R, w3 (τ j r)) *
        eC ((∑ j : Fin k, (∑ r : Fin R, v3 (τ j r)) * (p (m + 1 + j.1) : ℤ) : ℤ) * α) := by
    intro α
    dsimp [F]; rw [𝖓                  ]
    simp_rw [qPoly_expand R]
    rw [𝔤               ]
    apply 𝒦                rfl; intro τ _
    rw [𝓺                      ]
    congr 1
    have hprod : ∀ s : Finset (Fin k),
        ∏ j ∈ s, eC (((∑ r : Fin R, v3 (τ j r) : ℤ) : ℝ) * (α * (p (m + 1 + j.1) : ℝ))) =
        eC (((∑ j ∈ s, (∑ r : Fin R, v3 (τ j r)) * (p (m + 1 + j.1) : ℤ) : ℤ) : ℝ) * α) := by
      intro s; induction s using 𝓦                   with
      | empty => simp [eC_zero]
      | insert j s hj ih =>
        rw [𝓈                  hj, 𝓴                 hj, ih, 𝖇           , add_mul, eC_add]
        congr 1; congr 1; push_cast; ring
    exact hprod 𝓉          
  have hInt_F : ((∫ α in a..b, F α : ℝ) : ℂ) =
      ∑ τ : Fin k → (Fin R → Fin 3),
        (∏ j : Fin k, ∏ r : Fin R, w3 (τ j r)) *
        (∫ α in a..b, eC (((∑ j : Fin k, (∑ r : Fin R, v3 (τ j r)) * (p (m + 1 + j.1) : ℤ) : ℤ) : ℝ) * α)) := by
    rw [(intervalIntegral.integral_ofReal).symm]
    simp_rw [hF_expand]
    rw [intervalIntegral.integral_finsetSum]
    · apply 𝒦                rfl; intro τ _; rw [intervalIntegral.integral_const_mul]
    · intro τ _; exact ((continuous_eC_mul _).const_mul _).intervalIntegrable a b
  let Z : Finset (Fin k → Fin R → Fin 3) :=
    𝓉.filter           (fun τ => ∀ j : Fin k, ∑ r : Fin R, v3 (τ j r) = 0)
  have hZ_sum : ∑ τ ∈ Z, (∏ j : Fin k, ∏ r : Fin R, w3 (τ j r)) = ((I0 ^ k : ℝ) : ℂ) := by
    have h1 : (I0 ^ k : ℂ) = (∑ σ ∈ 𝓉.filter           (fun σ : Fin R → Fin 3 => ∑ r : Fin R, v3 (σ r) = 0),
        ∏ r : Fin R, w3 (σ r)) ^ k := by
      rw [← qPoly_integral_eq_zero_freq R]
    rw [𝕟                 , h1, 𝖟              ]
    symm
    refine 𝓪              (fun τ _ => τ) ?_ ?_ ?_ ?_
    · intro τ hτ; simp only [Z, 𝒜                , 𝒿              , true_and]
      intro j; exact (𝒜.mp                 (𝓆.mp                    hτ j)).2
    · intro _ _ _ _ h; exact h
    · intro τ hτ; refine ⟨τ, ?_, rfl⟩
      rw [𝓆                   ]; intro j
      exact 𝒜.mpr                 ⟨𝒿               _, (𝒜.mp                 hτ).2 j⟩
    · intro _ _; rfl
  have h1norm : ∑ σ : Fin R → Fin 3, ∏ r : Fin R, ‖w3 (σ r)‖ = 1 := by
    rw [← 𝔤                (f := fun (_ : Fin R) (u : Fin 3) => ‖w3 u‖)]
    simp [sum_norm_w3]
  have hsum_norm : ∑ τ : Fin k → (Fin R → Fin 3), ‖∏ j : Fin k, ∏ r : Fin R, w3 (τ j r)‖ = 1 := by
    simp_rw [norm_prod]
    rw [← 𝔤                (f := fun (_ : Fin k) (σ : Fin R → Fin 3) => ∏ r : Fin R, ‖w3 (σ r)‖)]
    simp [h1norm]
  have hsplit : ((∫ α in a..b, F α : ℝ) : ℂ) - ((δ * I0 ^ k : ℝ) : ℂ) =
      ∑ τ ∈ Zᶜ, (∏ j : Fin k, ∏ r : Fin R, w3 (τ j r)) *
        (∫ α in a..b, eC (((∑ j : Fin k, (∑ r : Fin R, v3 (τ j r)) * (p (m + 1 + j.1) : ℤ) : ℤ) : ℝ) * α)) := by
    rw [hInt_F, ← Ą                        Z]
    have hmain : ∑ τ ∈ Z, (∏ j : Fin k, ∏ r : Fin R, w3 (τ j r)) *
        (∫ α in a..b, eC (((∑ j : Fin k, (∑ r : Fin R, v3 (τ j r)) * (p (m + 1 + j.1) : ℤ) : ℤ) : ℝ) * α)) =
        ((δ * I0 ^ k : ℝ) : ℂ) := by
      have hterm : ∀ τ ∈ Z,
          (∫ α in a..b, eC (((∑ j : Fin k, (∑ r : Fin R, v3 (τ j r)) * (p (m + 1 + j.1) : ℤ) : ℤ) : ℝ) * α)) = (δ : ℂ) := by
        intro τ hτ
        have hz : ∀ j : Fin k, ∑ r : Fin R, v3 (τ j r) = 0 := (𝒜.mp                 hτ).2
        simp [hz, eC_zero, hba]
      rw [𝒦                rfl (fun τ hτ => by rw [hterm τ hτ]), ← 𝓜             , hZ_sum]
      push_cast; ring
    rw [hmain]; ring
  have herr : |(∫ α in a..b, F α) - δ * I0 ^ k| ≤ 1 / (Real.pi * (M : ℝ)) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM
    have hcast : |(∫ α in a..b, F α) - δ * I0 ^ k| = ‖((∫ α in a..b, F α : ℝ) : ℂ) - ((δ * I0 ^ k : ℝ) : ℂ)‖ := by
      rw [← 𝖑                 , 𝕧                , 𝕵               ]
    rw [hcast, hsplit]
    calc ‖∑ τ ∈ Zᶜ, _‖ ≤ ∑ τ ∈ Zᶜ, ‖(∏ j : Fin k, ∏ r : Fin R, w3 (τ j r)) *
            (∫ α in a..b, eC (((∑ j : Fin k, (∑ r : Fin R, v3 (τ j r)) * (p (m + 1 + j.1) : ℤ) : ℤ) : ℝ) * α))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ τ ∈ Zᶜ, ‖∏ j : Fin k, ∏ r : Fin R, w3 (τ j r)‖ * (1 / (Real.pi * (M : ℝ))) := by
          apply 𝒱                ; intro τ hτ
          rw [norm_mul]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          let h : Fin k → ℤ := fun j => ∑ r : Fin R, v3 (τ j r)
          have hh_ne : h ≠ 0 := by
            intro h0; apply (Ē.mp                hτ)
            exact 𝒜.mpr                 ⟨𝒿               _, fun j => congrFun h0 j⟩
          have hh_bd : ∀ j : Fin k, |h j| ≤ (R : ℤ) := fun j => by
            calc |∑ r : Fin R, v3 (τ j r)| ≤ ∑ r : Fin R, |v3 (τ j r)| := 𝓲                         _ _
              _ ≤ ∑ _ : Fin R, (1 : ℤ) := 𝒱                 fun r _ => by
                  rcases τ j r with ⟨u, hu⟩; interval_cases u <;> norm_num [v3]
              _ = R := by simp
          have hξ_gt : (M : ℤ) < |∑ j : Fin k, h j * (p (m + 1 + j.1) : ℤ)| := hm h hh_bd hh_ne
          have hξ_r : (M : ℝ) < |((∑ j : Fin k, h j * (p (m + 1 + j.1) : ℤ) : ℤ) : ℝ)| := by
            exact_mod_cast hξ_gt
          have hξ_ne : ((∑ j : Fin k, h j * (p (m + 1 + j.1) : ℤ) : ℤ) : ℝ) ≠ 0 := by
            intro h0; rw [h0, abs_zero] at hξ_r; linarith
          calc ‖∫ α in a..b, eC (((∑ j : Fin k, h j * (p (m + 1 + j.1) : ℤ) : ℤ) : ℝ) * α)‖
              ≤ 1 / (Real.pi * |((∑ j : Fin k, h j * (p (m + 1 + j.1) : ℤ) : ℤ) : ℝ)|) :=
                norm_integral_eC_le _ a b hξ_ne
            _ ≤ 1 / (Real.pi * (M : ℝ)) := by
                apply one_div_le_one_div_of_le (by positivity)
                exact mul_le_mul_of_nonneg_left hξ_r.le 𝔊.le          
      _ ≤ (∑ τ : Fin k → (Fin R → Fin 3), ‖∏ j : Fin k, ∏ r : Fin R, w3 (τ j r)‖) * (1 / (Real.pi * (M : ℝ))) := by
          rw [← 𝓜             ]
          exact mul_le_mul_of_nonneg_right
            (Ă                                fun _ => norm_nonneg _) (by positivity)
      _ = 1 / (Real.pi * (M : ℝ)) := by rw [hsum_norm, one_mul]
  have herr_lt : 1 / (Real.pi * (M : ℝ)) < δ * gap / 2 := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM
    rw [div_lt_iff₀ (by positivity)] at hM
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hint_gt : δ * (1 / 2 : ℝ) ^ R < ∫ α in a..b, F α := by
    have := (abs_le.mp herr).1
    dsimp [gap] at herr_lt; nlinarith
  have hex : ∃ α ∈ Set.Icc a b, (1 / 2 : ℝ) ^ R < F α := by
    by_contra hall; push Not at hall
    have hF_cont : Continuous F := by
      dsimp [F]; apply continuous_finsetProd; intro j _; unfold qPoly; fun_prop
    have hle := intervalIntegral.integral_mono_on (μ := 𝔳                   ) hab.le
      (hF_cont.intervalIntegrable a b) (continuous_const.intervalIntegrable a b) hall
    rw [intervalIntegral.integral_const, smul_eq_mul, hba] at hle
    linarith
  obtain ⟨α, hα_mem, hF_gt⟩ := hex
  refine ⟨α, ?_, ?_⟩
  · rw [Metric.mem_ball, Ĳ           , abs_lt]
    dsimp [a, b] at hα_mem; constructor <;> linarith [hα_mem.1, hα_mem.2]
  · refine mem_iUnion.mpr ⟨m, mem_iInter₂.mpr fun j hj => ?_⟩
    have hj_b := 𝔇.mp              hj
    let idx : Fin k := ⟨j - (m + 1), by omega⟩
    have hj_eq : m + 1 + idx.1 = j := by dsimp [idx]; omega
    have hq_gt : (1 / 2 : ℝ) ^ R < qPoly R (α * (p j : ℝ)) := by
      by_contra hle; push Not at hle
      have hF_le : F α ≤ (1 / 2 : ℝ) ^ R := by
        dsimp [F]
        calc ∏ i : Fin k, qPoly R (α * (p (m + 1 + i.1) : ℝ))
            ≤ ∏ i : Fin k, (if i = idx then (1 / 2 : ℝ) ^ R else 1) := by
              apply 𝓎                   (fun i _ => (qPoly_bounds R _).1)
              intro i _; split_ifs with hi
              · subst hi; rw [hj_eq]; exact hle
              · exact (qPoly_bounds R _).2
          _ = (1 / 2 : ℝ) ^ R := by simp
      linarith
    exact sin_gt_zero_of_qPoly_gt R hq_gt

lemma irrational_of_dense_U
    (hDense : ∀ k : ℕ, 1 ≤ k →
      Dense (⋃ m : ℕ, ⋂ j ∈ 𝔏          m (m + k),
        {α : ℝ | 0 < 𝓗        (2 * Real.pi * (α * (Nat.nth 𝒯         j : ℝ)))})) :
    ∃ α : ℝ, Irrational α ∧
      ¬ Erdos997.IsWellDistributed (fun n ↦ 𝓾         (α * (n.nth 𝒯        ))) := by
  let p := Nat.nth 𝒯        
  let U (k : ℕ) : Set ℝ := ⋃ m : ℕ, ⋂ j ∈ 𝔏          m (m + (k + 1)),
    {α : ℝ | 0 < 𝓗        (2 * Real.pi * (α * (p j : ℝ)))}
  have ho (k : ℕ) : IsOpen (U k) :=
    isOpen_iUnion fun _ => isOpen_biInter_finset fun _ _ =>
      isOpen_lt continuous_const (by fun_prop)
  have hd (k : ℕ) : Dense (U k) := hDense (k + 1) (by omega)
  have hres := dense_irrational.inter_of_Gδ IsGδ.setOfPred_irrational
    (IsGδ.iInter_of_isOpen ho) (dense_iInter_of_isOpen ho hd)
  obtain ⟨α, hα_irr, hα_U⟩ := hres.nonempty
  refine ⟨α, hα_irr, fun hwell => ?_⟩
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hwell (1 / 4) (by norm_num))
  let K := k + 1
  obtain ⟨m, hm⟩ := mem_iUnion.mp (mem_iInter.mp hα_U k)
  have hmissed : ((𝔏          m (m + K)).filter
      (fun j => 𝓾         (α * (p j : ℝ)) ∈ Set.Ico (1 / 2 : ℝ) 1)) = ∅ := by
    rw [𝔵                         ]
    intro j hj hmem
    have hsin : 0 < 𝓗        (2 * Real.pi * (α * (p j : ℝ))) := mem_iInter₂.mp hm j hj
    have hper : 𝓗        (2 * Real.pi * (α * (p j : ℝ))) =
        𝓗        (2 * Real.pi * 𝓾         (α * (p j : ℝ))) := by
      have h1 : 2 * Real.pi * (α * (p j : ℝ)) =
          2 * Real.pi * 𝓾         (α * (p j : ℝ)) + (⌊α * (p j : ℝ)⌋ : ℤ) * (2 * Real.pi) := by
        unfold 𝓾        ; ring
      rw [h1, Ĭ                          ]
    rw [hper] at hsin
    have hle : 𝓗        (2 * Real.pi * 𝓾         (α * (p j : ℝ))) ≤ 0 := by
      have hsub : 𝓗        (2 * Real.pi * 𝓾         (α * (p j : ℝ)) - Real.pi) ≥ 0 :=
        ĩ                                 
          (by nlinarith [hmem.1, 𝔊          ]) (by nlinarith [hmem.2, 𝔊          ])
      rw [Ĩ              ] at hsub; linarith
    linarith
  have hw := hk K (by dsimp [K]; omega) m (1 / 2) 1 (by norm_num) (by norm_num) le_rfl
  dsimp only at hw
  rw [hmissed, 𝔡                , 𝖃            , zero_sub, abs_neg,
    abs_of_nonneg (show 0 ≤ (1 - 1 / 2 : ℝ) * (K : ℝ) by positivity)] at hw
  have hK : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
  linarith

/- Section 2: Chebyshev lower bound and Markov gap bound -/

lemma chebyshev_prime_lb :
    ∀ᶠ X : ℝ in atTop, X / (8 * 𝒞        X) ≤ (((𝒢          1 ⌊X⌋₊).filter 𝒯        ).card : ℝ) := by
  have hlog : Tendsto (fun X : ℝ => 𝒞        X / X) atTop (nhds 0) := by
    simpa [𝔓            ] using 𝓀                                      1 0 1 one_ne_zero
  filter_upwards [eventually_ge_atTop (100 : ℝ), hlog.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))]
    with X hX hlogX
  set n : ℕ := ⌊X⌋₊ / 2
  have hX_fl : X - 1 < (⌊X⌋₊ : ℝ) := Nat.sub_one_lt_floor X
  have hn_ge : 4 ≤ n := by
    have : (100 : ℕ) ≤ ⌊X⌋₊ := 𝔭            hX
    dsimp [n]; omega
  have h2n_le : 2 * n ≤ ⌊X⌋₊ := Nat.mul_div_le ⌊X⌋₊ 2
  have h4pow := Nat.four_pow_lt_mul_centralBinom n hn_ge
  have hprod := Nat.prod_pow_factorization_centralBinom n
  set P := (𝒢          1 ⌊X⌋₊).filter 𝒯        
  have hcb_le : n.centralBinom ≤ (2 * n) ^ P.card := by
    rw [← hprod]
    have hsub : (𝒪            (2 * n + 1)).filter 𝒯         ⊆ P := by
      intro p hp; rw [𝒜                ] at hp ⊢
      exact ⟨𝒩.mpr              ⟨hp.2.one_le, by have := 𝒲.mp                hp.1; omega⟩, hp.2⟩
    have hfilt : ∏ p ∈ 𝒪            (2 * n + 1), p ^ n.centralBinom.factorization p =
        ∏ p ∈ (𝒪            (2 * n + 1)).filter 𝒯        , p ^ n.centralBinom.factorization p := by
      rw [𝕥                 ]
      apply 𝔞                 rfl; intro p _
      split_ifs with hp
      · rfl
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]
    rw [hfilt]
    calc ∏ p ∈ (𝒪            (2 * n + 1)).filter 𝒯        , p ^ n.centralBinom.factorization p
        ≤ ∏ _ ∈ (𝒪            (2 * n + 1)).filter 𝒯        , (2 * n) := by
          apply 𝓯                   
          intro p _
          simpa [Nat.centralBinom_eq_two_mul_choose] using
            Nat.pow_factorization_choose_le (p := p) (n := 2 * n) (k := n) (by omega)
      _ = (2 * n) ^ ((𝒪            (2 * n + 1)).filter 𝒯        ).card := 𝓂                 _
      _ ≤ (2 * n) ^ P.card := 𝔎                    (by omega) (𝓧                   hsub)
  have hlt : (4 : ℝ) ^ n < (n : ℝ) * (2 * (n : ℝ)) ^ P.card := by
    have : 4 ^ n < n * (2 * n) ^ P.card := lt_of_lt_of_le h4pow (𝕭                   n hcb_le)
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have h2n_leX : 2 * (n : ℝ) ≤ X := by
    have : (2 * n : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast h2n_le
    exact this.trans (𝓏            (by linarith))
  have hlog_lt := 𝕹               (by positivity) hlt
  rw [𝓱           , 𝕐            hn_pos.ne' (by positivity), 𝓱           ] at hlog_lt
  have hlog2n : 𝒞        (2 * (n : ℝ)) ≤ 𝒞        X := 𝓛               h2n_pos h2n_leX
  have hlogn : 𝒞        (n : ℝ) ≤ 𝒞        X := 𝓛               hn_pos (by linarith)
  have hlog4 : (1 : ℝ) < 𝒞        4 := by
    have h1 : 𝒵        1 < 4 := lt_trans 𝔘                  (by norm_num)
    exact (𝓘                      (by norm_num)).mpr h1
  have hn_lb : X / 2 - 1 ≤ (n : ℝ) := by
    have : (⌊X⌋₊ : ℝ) ≤ 2 * (n : ℝ) + 1 := by
      have : ⌊X⌋₊ ≤ 2 * n + 1 := by dsimp [n]; omega
      exact_mod_cast this
    linarith
  have hlogX_pos : 0 < 𝒞        X := 𝓬            (by linarith)
  have hlogX_lt : 𝒞        X < X / 8 := by
    have : 𝒞        X / X < 1 / 8 := hlogX
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < X)).mp this
    linarith
  have hnum : X / 8 ≤ (P.card : ℝ) * 𝒞        X := by
    have h1 : (n : ℝ) < (n : ℝ) * 𝒞        4 := by nlinarith
    have h2 : (P.card : ℝ) * 𝒞        (2 * (n : ℝ)) ≤ (P.card : ℝ) * 𝒞        X :=
      mul_le_mul_of_nonneg_left hlog2n (𝒶               _)
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/- Section 2B: Markov gap bound for good prime blocks -/

def goodPrimes (k : ℕ) (X : ℝ) : Finset ℕ :=
  let L := ⌊64 * (k : ℝ) * 𝒞        X⌋₊
  (𝒪            (⌊X⌋₊ + 1)).filter (fun m =>
    Nat.nth 𝒯         (m + k) ≤ ⌊X⌋₊ ∧
    Nat.nth 𝒯         (m + k) - Nat.nth 𝒯         (m + 1) ≤ L ∧
    X / (𝒞        X) ^ 2 < (Nat.nth 𝒯         (m + 1) : ℝ))

lemma nth_prime_le_of_lt_pi (X : ℕ) (i : ℕ)
    (hi : i < ((𝒢          1 X).filter 𝒯        ).card) :
    Nat.nth 𝒯         i ≤ X := by
  by_contra hgt; push Not at hgt
  set P := (𝒢          1 X).filter 𝒯        
  have hmono : StrictMono (Nat.nth 𝒯        ) := 𝓳                  𝒽                           
  have hinj : 𝓨         (𝕏         𝒯        ) (P : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a.Prime := (𝒜.mp                 ha).2
    have hb' : b.Prime := (𝒜.mp                 hb).2
    rw [← 𝕌             ha', ← 𝕌             hb', hab]
  have hmaps : 𝓙          (𝕏         𝒯        ) (P : Set ℕ) (𝒪            i : Set ℕ) := by
    intro q hq
    have hq_le : q ≤ X := (𝒩.mp              (𝒜.mp                 hq).1).2
    have hq_pr : q.Prime := (𝒜.mp                 hq).2
    have hlt : Nat.nth 𝒯         (𝕏         𝒯         q) < Nat.nth 𝒯         i := by
      rw [𝕌             hq_pr]; exact lt_of_le_of_lt hq_le hgt
    exact 𝒥.mpr              (𝒲.mpr                (hmono.lt_iff_lt.mp hlt))
  have hcard : P.card ≤ (𝒪            i).card :=
    𝒻                            (𝕏         𝒯        ) hmaps hinj
  rw [𝔟                ] at hcard
  omega

lemma markov_good_primes (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ X : ℝ in atTop, X / (32 * 𝒞        X) ≤ ((goodPrimes k X).card : ℝ) := by
  have hcheb := chebyshev_prime_lb
  have hlog : ∀ᶠ X : ℝ in atTop, 𝒞        X / X < 1 / (64 * (k : ℝ)) := by
    have ht : Tendsto (fun X : ℝ => 𝒞        X / X) atTop (nhds 0) := by
      simpa [𝔓            ] using 𝓀                                      1 0 1 one_ne_zero
    exact (tendsto_order.mp ht).2 _ (by positivity)
  have hlog64 : ∀ᶠ X : ℝ in atTop, (64 : ℝ) ≤ 𝒞        X :=
    (tendsto_atTop.mp 𝔂                     ) 64
  filter_upwards [hcheb, hlog, hlog64, eventually_ge_atTop (100 : ℝ)] with X hπ hlogX hlog64 hX100
  set p := Nat.nth 𝒯        
  set L := ⌊64 * (k : ℝ) * 𝒞        X⌋₊
  set P := (𝒢          1 ⌊X⌋₊).filter 𝒯        
  set N := P.card
  have hmono : StrictMono p := 𝓳                  𝒽                           
  have hlogX_pos : 0 < 𝒞        X := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hN_le : N ≤ ⌊X⌋₊ := by
    calc N ≤ (𝒢          1 ⌊X⌋₊).card := 𝔃                     _ _
      _ = ⌊X⌋₊ := by simp
  have hM_def : (k : ℝ) ≤ X / (64 * 𝒞        X) := by
    have h0 := (div_lt_iff₀ (by linarith : (0 : ℝ) < X)).mp hlogX
    rw [le_div_iff₀ (by positivity)]
    have h2 := mul_lt_mul_of_pos_right h0 (show (0 : ℝ) < 64 * (k : ℝ) by positivity)
    have h3 : (1 / (64 * (k : ℝ))) * X * (64 * (k : ℝ)) = X := by field_simp [hk_pos.ne']
    linarith
  have hk_le_N : k ≤ N := by
    have : (k : ℝ) ≤ (N : ℝ) := by
      have : X / (64 * 𝒞        X) ≤ X / (8 * 𝒞        X) := by
        apply div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
      linarith
    exact_mod_cast this
  set M := N - k
  set I := 𝒪            M
  have hp_leX : ∀ i < N, p i ≤ ⌊X⌋₊ := fun i hi => nth_prime_le_of_lt_pi ⌊X⌋₊ i hi
  set Bgap := I.filter (fun m => L < p (m + k) - p (m + 1))
  set Bsmall := I.filter (fun m => (p (m + 1) : ℝ) ≤ X / (𝒞        X) ^ 2)
  have hsub : I \ (Bgap ∪ Bsmall) ⊆ goodPrimes k X := by
    intro m hm
    rw [𝓹               , 𝕯               ] at hm
    obtain ⟨hmI, hnot⟩ := hm
    have hmM : m < M := 𝒲.mp                hmI
    have hmk : m + k < N := by dsimp [M] at hmM; omega
    have hle1 : m < ⌊X⌋₊ + 1 := by omega
    have hle2 : p (m + k) ≤ ⌊X⌋₊ := hp_leX (m + k) hmk
    have hnot1 : ¬ L < p (m + k) - p (m + 1) := fun h => hnot (Or.inl (𝒜.mpr                 ⟨hmI, h⟩))
    have hnot2 : ¬ (p (m + 1) : ℝ) ≤ X / (𝒞        X) ^ 2 :=
      fun h => hnot (Or.inr (𝒜.mpr                 ⟨hmI, h⟩))
    simp only [goodPrimes, 𝒜                , 𝒲               ]
    exact ⟨hle1, hle2, 𝕻                hnot1, lt_of_not_ge hnot2⟩
  have hBgap_bound : (Bgap.card : ℝ) ≤ X / (64 * 𝒞        X) := by
    have hsum_le : ∑ m ∈ I, ((p (m + k) : ℝ) - (p (m + 1) : ℝ)) ≤ (k : ℝ) * X := by
      have hterm : ∀ m ∈ I, (p (m + k) : ℝ) - (p (m + 1) : ℝ) ≤
          ∑ j ∈ 𝒪            k, ((p (m + j + 1) : ℝ) - (p (m + j) : ℝ)) := by
        intro m _
        have htel : ∑ j ∈ 𝒪            k, ((p (m + (j + 1)) : ℝ) - (p (m + j) : ℝ)) =
            (p (m + k) : ℝ) - (p (m + 0) : ℝ) :=
          𝕗                    (fun j => (p (m + j) : ℝ)) k
        have htel' : ∑ j ∈ 𝒪            k, ((p (m + j + 1) : ℝ) - (p (m + j) : ℝ)) =
            (p (m + k) : ℝ) - (p m : ℝ) := by
          simpa [𝖄            ] using htel
        rw [htel']
        have : (p m : ℝ) ≤ (p (m + 1) : ℝ) := by exact_mod_cast (hmono (Nat.lt_succ_self m)).le
        linarith
      calc ∑ m ∈ I, ((p (m + k) : ℝ) - (p (m + 1) : ℝ))
          ≤ ∑ m ∈ I, ∑ j ∈ 𝒪            k, ((p (m + j + 1) : ℝ) - (p (m + j) : ℝ)) :=
            𝒱                 hterm
        _ = ∑ j ∈ 𝒪            k, ∑ m ∈ I, ((p (m + 1 + j) : ℝ) - (p (m + j) : ℝ)) := by
            rw [𝓒              ]
            apply 𝒦                rfl; intro j _
            apply 𝒦                rfl; intro m _
            rw [show m + j + 1 = m + 1 + j by omega]
        _ = ∑ j ∈ 𝒪            k, ((p (M + j) : ℝ) - (p j : ℝ)) := by
            apply 𝒦                rfl; intro j _
            simpa using 𝕗                    (fun m => (p (m + j) : ℝ)) M
        _ ≤ ∑ _ ∈ 𝒪            k, X := by
            apply 𝒱                ; intro j hj
            have hj_lt : j < k := 𝒲.mp                hj
            have hMj : M + j < N := by dsimp [M]; omega
            have h1 : (p (M + j) : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hp_leX (M + j) hMj
            have h2 : (⌊X⌋₊ : ℝ) ≤ X := 𝓏            (by linarith)
            have h3 : (0 : ℝ) ≤ (p j : ℝ) := 𝒶               _
            linarith
        _ = (k : ℝ) * X := by simp
    have hsum_lb : (Bgap.card : ℝ) * (64 * (k : ℝ) * 𝒞        X) ≤
        ∑ m ∈ I, ((p (m + k) : ℝ) - (p (m + 1) : ℝ)) := by
      have hterm_ge : ∀ m ∈ Bgap, 64 * (k : ℝ) * 𝒞        X ≤ (p (m + k) : ℝ) - (p (m + 1) : ℝ) := by
        intro m hm
        have hlt : L < p (m + k) - p (m + 1) := (𝒜.mp                 hm).2
        have hle : p (m + 1) ≤ p (m + k) := hmono.monotone (by omega)
        have h1 : 64 * (k : ℝ) * 𝒞        X < (L + 1 : ℝ) := 𝓓                    _
        have h2 : (L + 1 : ℝ) ≤ ((p (m + k) - p (m + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [𝖅            hle] at h2
        linarith
      calc (Bgap.card : ℝ) * (64 * (k : ℝ) * 𝒞        X)
          = ∑ _ ∈ Bgap, (64 * (k : ℝ) * 𝒞        X) := by simp
        _ ≤ ∑ m ∈ Bgap, ((p (m + k) : ℝ) - (p (m + 1) : ℝ)) := 𝒱                 hterm_ge
        _ ≤ ∑ m ∈ I, ((p (m + k) : ℝ) - (p (m + 1) : ℝ)) := by
            apply 𝒳                                     (𝔉                    _ _)
            intro m _ _
            have : (p (m + 1) : ℝ) ≤ (p (m + k) : ℝ) := by exact_mod_cast hmono.monotone (by omega)
            linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hBsmall_bound : (Bsmall.card : ℝ) ≤ X / (𝒞        X) ^ 2 := by
    let B := ⌊X / (𝒞        X) ^ 2⌋₊
    have hmaps : 𝓙          (fun m => p (m + 1)) (Bsmall : Set ℕ) (𝒢          1 B : Set ℕ) := by
      intro m hm
      have hle : (p (m + 1) : ℝ) ≤ X / (𝒞        X) ^ 2 := (𝒜.mp                 hm).2
      have hge1 : 1 ≤ p (m + 1) := (𝔀                       𝒽                            (m + 1)).one_lt.le
      exact 𝒥.mpr              (𝒩.mpr              ⟨hge1, 𝔭            hle⟩)
    have hinj : 𝓨         (fun m => p (m + 1)) (Bsmall : Set ℕ) := by
      intro a _ b _ hab
      have := hmono.injective hab; omega
    have hcard : Bsmall.card ≤ (𝒢          1 B).card := 𝒻                            _ hmaps hinj
    simp only [Nat.card_Icc, add_tsub_cancel_right] at hcard
    exact (Nat.cast_le.mpr hcard).trans (𝓏            (by positivity))
  have hBsmall_le : (Bsmall.card : ℝ) ≤ X / (64 * 𝒞        X) := by
    calc (Bsmall.card : ℝ) ≤ X / (𝒞        X) ^ 2 := hBsmall_bound
      _ ≤ X / (64 * 𝒞        X) := by
        apply div_le_div_of_nonneg_left (by linarith) (by positivity)
        nlinarith
  have hcard_ge : ((I \ (Bgap ∪ Bsmall)).card : ℝ) ≤ ((goodPrimes k X).card : ℝ) := by
    exact_mod_cast 𝓧                   hsub
  have hsdiff : I.card ≤ (I \ (Bgap ∪ Bsmall)).card + Bgap.card + Bsmall.card := by
    have h1 : I.card ≤ (I \ (Bgap ∪ Bsmall)).card + (Bgap ∪ Bsmall).card := by
      have := ę                                I (Bgap ∪ Bsmall)
      have h2 := 𝓧                   (𝔷                         (s₁ := I) (s₂ := Bgap ∪ Bsmall))
      omega
    have h3 := Ę                    Bgap Bsmall
    omega
  have hsdiff_r : (M : ℝ) ≤ ((I \ (Bgap ∪ Bsmall)).card : ℝ) + (Bgap.card : ℝ) + (Bsmall.card : ℝ) := by
    have hIcard : I.card = M := 𝔟                 M
    rw [hIcard] at hsdiff
    exact_mod_cast hsdiff
  have hM_eq : (M : ℝ) = (N : ℝ) - (k : ℝ) := by
    dsimp [M]; exact 𝖅            hk_le_N
  have h64 : X / (8 * 𝒞        X) - 3 * (X / (64 * 𝒞        X)) ≥ X / (32 * 𝒞        X) := by
    have : X / (8 * 𝒞        X) - 3 * (X / (64 * 𝒞        X)) = 5 * (X / (64 * 𝒞        X)) := by ring
    have : X / (32 * 𝒞        X) = 2 * (X / (64 * 𝒞        X)) := by ring
    have : 0 ≤ X / (64 * 𝒞        X) := by positivity
    linarith
  linarith

/- Section 3: Inductive divisor function, squarefree harmonic lower bound, and singular series -/

def divCount : ℕ → ℕ → ℕ
  | 0, m => if m = 1 then 1 else 0
  | s + 1, m => ∑ u ∈ m.divisors, divCount s u

lemma divCount_one (s : ℕ) : divCount s 1 = 1 := by
  induction s with
  | zero => simp [divCount]
  | succ s ih => simp [divCount, ih]

lemma divCount_prime (s p : ℕ) (hp : p.Prime) : divCount s p = s := by
  induction s with
  | zero => simp [divCount, hp.ne_one]
  | succ s ih =>
    simp [divCount, hp.divisors, Ā               hp.ne_one.symm, divCount_one, ih]
    omega

lemma divCount_mul_coprime (s : ℕ) :
    ∀ a b : ℕ, Nat.Coprime a b → divCount s (a * b) = divCount s a * divCount s b := by
  induction s with
  | zero =>
    intro a b _
    simp only [divCount, mul_eq_one]
    split_ifs <;> simp_all
  | succ s ih =>
    intro a b hcop
    simp only [divCount]
    rw [𝓐                 , ← 𝓔                  ]
    symm
    refine 𝓪              (fun x _ => x.1 * x.2) ?_ ?_ ?_ ?_
    · intro x hx
      rw [𝒰                 ] at hx
      have hx1 := 𝒷.mp                hx.1
      have hx2 := 𝒷.mp                hx.2
      exact 𝒷.mpr                ⟨mul_dvd_mul hx1.1 hx2.1, mul_ne_zero hx1.2 hx2.2⟩
    · intro x hx y hy hxy
      rw [𝒰                 ] at hx hy
      have hx1 := 𝒷.mp                hx.1
      have hx2 := 𝒷.mp                hx.2
      have hy1 := 𝒷.mp                hy.1
      have hy2 := 𝒷.mp                hy.2
      have h12 : x.1 ∣ y.1 := (hcop.coprime_dvd_left hx1.1 |>.coprime_dvd_right hy2.1).dvd_of_dvd_mul_right
        ⟨x.2, hxy.symm⟩
      have h21 : y.1 ∣ x.1 := (hcop.coprime_dvd_left hy1.1 |>.coprime_dvd_right hx2.1).dvd_of_dvd_mul_right
        ⟨y.2, hxy⟩
      have hfst : x.1 = y.1 := Nat.dvd_antisymm h12 h21
      have hx1_ne : x.1 ≠ 0 := ne_zero_of_dvd_ne_zero hx1.2 hx1.1
      have hsnd : x.2 = y.2 := 𝕆                         (𝓑                  hx1_ne) (by rwa [← hfst] at hxy)
      exact Prod.ext hfst hsnd
    · intro d hd
      rw [𝒷               ] at hd
      obtain ⟨u, v, hu, hv, rfl⟩ := 𝖉.mp           hd.1
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hd.2
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hd.2
      exact ⟨(u, v), 𝒰.mpr                  ⟨𝒷.mpr                ⟨hu, ha0⟩, 𝒷.mpr                ⟨hv, hb0⟩⟩, rfl⟩
    · intro x hx
      rw [𝒰                 ] at hx
      have hcop' : Nat.Coprime x.1 x.2 :=
        (hcop.coprime_dvd_left (𝕔                       hx.1)).coprime_dvd_right
          (𝕔                       hx.2)
      exact (ih x.1 x.2 hcop').symm

lemma divCount_mul_le (s : ℕ) : ∀ a b : ℕ, divCount s (a * b) ≤ divCount s a * divCount s b := by
  induction s with
  | zero =>
    intro a b
    simp only [divCount, mul_eq_one]
    split_ifs <;> simp_all
  | succ s ih =>
    intro a b
    simp only [divCount]
    rw [𝓐                 , ← 𝓔                  ]
    have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun x => x.1 * x.2) := by
      intro d hd
      rw [𝒷               ] at hd
      obtain ⟨u, v, hu, hv, rfl⟩ := 𝖉.mp           hd.1
      exact 𝓖.mpr                ⟨(u, v), 𝒰.mpr                 
        ⟨𝒷.mpr                ⟨hu, left_ne_zero_of_mul hd.2⟩,
         𝒷.mpr                ⟨hv, right_ne_zero_of_mul hd.2⟩⟩, rfl⟩
    calc ∑ d ∈ (a * b).divisors, divCount s d
        ≤ ∑ d ∈ (a.divisors ×ˢ b.divisors).image (fun x => x.1 * x.2), divCount s d :=
          𝒳                                     hsub (fun _ _ _ => 𝕨           _)
      _ ≤ ∑ x ∈ a.divisors ×ˢ b.divisors, divCount s (x.1 * x.2) :=
          ă                             (fun _ _ => 𝕨           _)
      _ ≤ ∑ x ∈ a.divisors ×ˢ b.divisors, divCount s x.1 * divCount s x.2 :=
          𝒱                 (fun x _ => ih x.1 x.2)

lemma divCount_prod_primes (s : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    divCount s (∏ p ∈ S, p) = s ^ S.card := by
  induction S using 𝓦                   with
  | empty => simp [divCount_one]
  | insert p S hp ih =>
    rw [𝓈                  hp, ě                            hp, pow_succ']
    have hp_pr : p.Prime := hS p (𝓽                      p S)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      refine 𝔲                      fun q hq => ?_
      have hq_pr : q.Prime := hS q (𝓩                        hq)
      exact (hp_pr.coprime_iff_not_dvd).mpr (fun hdvd => hp ((hq_pr.dvd_iff_eq hp_pr.ne_one).mp hdvd ▸ hq))
    rw [divCount_mul_coprime s p _ hcop, divCount_prime s p hp_pr,
      ih (fun q hq => hS q (𝓩                        hq))]

lemma divCount_sqfree (s n : ℕ) (hn : Squarefree n) :
    divCount s n = s ^ n.primeFactors.card := by
  have hprod : ∏ p ∈ n.primeFactors, p = n := 𝓅                                   hn
  conv_lhs => rw [← hprod]
  exact divCount_prod_primes s n.primeFactors (fun p hp => 𝓌                             hp)

lemma divCount_prime_pow_le (s p : ℕ) (hp : p.Prime) :
    ∀ e : ℕ, divCount s (p ^ e) ≤ (e + 1) ^ s := by
  induction s with
  | zero =>
    intro e; simp [divCount]; split_ifs <;> omega
  | succ s ih =>
    intro e
    simp only [divCount]
    rw [Nat.divisors_prime_pow hp, ā             ]
    simp only [Function.Embedding.coeFn_mk]
    calc ∑ k ∈ 𝒪            (e + 1), divCount s (p ^ k)
        ≤ ∑ k ∈ 𝒪            (e + 1), (k + 1) ^ s := 𝒱                 (fun k _ => ih k)
      _ ≤ ∑ _ ∈ 𝒪            (e + 1), (e + 1) ^ s := by
          apply 𝒱                ; intro k hk
          exact Nat.pow_le_pow_left (𝕺                (𝕽.mp               (𝒲.mp                hk))) s
      _ = (e + 1) ^ (s + 1) := by simp [pow_succ']

lemma divCount_pow_four_le (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ((divCount s m : ℝ)) ^ 4 ≤ C * (m : ℝ) := by
  set P0 := ⌊𝒵        (4 * (s : ℝ))⌋₊
  set a : ℝ := 𝒞        2 / (4 * (s : ℝ) + 1)
  have ha_pos : 0 < a := div_pos (𝓬            one_lt_two) (by positivity)
  have ha_le1 : a ≤ 1 := by
    have hlog2 : 𝒞        2 < 1 := by
      have : (2 : ℝ) < 𝒵        1 := lt_trans (by norm_num) 𝕬                 
      exact (𝕒                      (by norm_num)).mpr this
    rw [div_le_one (by positivity)]
    linarith
  set K : ℝ := (1 / a) ^ (4 * s)
  have hK_ge1 : 1 ≤ K := one_le_pow₀ ((one_le_div ha_pos).mpr ha_le1)
  refine ⟨K ^ (P0 + 1), by positivity, fun m hm => ?_⟩
  have hm_ne : m ≠ 0 := by omega
  have hprod_le : divCount s m ≤ ∏ p ∈ m.primeFactors, divCount s (p ^ m.factorization p) := by
    have hfac : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
      𝔧                                  hm_ne
    conv_lhs => rw [← hfac]
    have hgen : ∀ S : Finset ℕ, ∀ f : ℕ → ℕ, divCount s (∏ p ∈ S, f p) ≤ ∏ p ∈ S, divCount s (f p) := by
      intro S f
      induction S using 𝓦                   with
      | empty => simp [divCount_one]
      | insert q S hq ih =>
        rw [𝓈                  hq, 𝓈                  hq]
        exact (divCount_mul_le s _ _).trans (𝕭                   _ ih)
    exact hgen m.primeFactors (fun p => p ^ m.factorization p)
  have hterm : ∀ p ∈ m.primeFactors,
      ((divCount s (p ^ m.factorization p) : ℝ)) ^ 4 ≤
        (if p ≤ P0 then K else 1) * ((p ^ m.factorization p : ℕ) : ℝ) := by
    intro p hp
    have hp_pr : p.Prime := 𝓌                             hp
    set e := m.factorization p
    have h1 : (divCount s (p ^ e) : ℝ) ≤ ((e + 1 : ℕ) : ℝ) ^ s := by
      exact_mod_cast divCount_prime_pow_le s p hp_pr e
    have h2 : ((divCount s (p ^ e) : ℝ)) ^ 4 ≤ ((e : ℝ) + 1) ^ (4 * s) := by
      calc ((divCount s (p ^ e) : ℝ)) ^ 4
          ≤ (((e + 1 : ℕ) : ℝ) ^ s) ^ 4 := pow_le_pow_left₀ (𝒶               _) h1 4
        _ = ((e : ℝ) + 1) ^ (4 * s) := by rw [← pow_mul, mul_comm s 4]; push_cast; rfl
    split_ifs with hle
    · have hlin : (e : ℝ) + 1 ≤ (1 / a) * 𝒵        (a * (e : ℝ)) := by
        have hexp : a * (e : ℝ) + 1 ≤ 𝒵        (a * (e : ℝ)) := 𝔐                   _
        have hmul : (e : ℝ) + 1 ≤ (1 / a) * (a * (e : ℝ) + 1) := by
          field_simp [ha_pos.ne']
          have : 1 ≤ 1 / a := (one_le_div ha_pos).mpr ha_le1
          nlinarith
        exact hmul.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      calc ((divCount s (p ^ e) : ℝ)) ^ 4
          ≤ ((e : ℝ) + 1) ^ (4 * s) := h2
        _ ≤ ((1 / a) * 𝒵        (a * (e : ℝ))) ^ (4 * s) := pow_le_pow_left₀ (by positivity) hlin _
        _ = K * (𝒵        (a * (e : ℝ))) ^ (4 * s) := by rw [mul_pow]
        _ = K * 𝒵        ((4 * (s : ℝ) * a) * (e : ℝ)) := by
            rw [← 𝓮               ]; push_cast; ring_nf
        _ ≤ K * 𝒵        (𝒞        2 * (e : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply 𝔄.mpr              
            have h4sa : 4 * (s : ℝ) * a ≤ 𝒞        2 := by
              dsimp [a]
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              have : 0 ≤ 𝒞        2 := (𝓬            one_lt_two).le
              nlinarith
            exact mul_le_mul_of_nonneg_right h4sa (𝒶               e)
        _ = K * (2 : ℝ) ^ e := by
            rw [mul_comm (𝒞        2), 𝓮               , 𝖁            (by norm_num)]
        _ ≤ K * ((p ^ e : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [𝕜           ]
            exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp_pr.two_le) e
    · rw [one_mul]
      have hp_gt : 𝒵        (4 * (s : ℝ)) < (p : ℝ) := by
        have hlt : P0 + 1 ≤ p := 𝔱                hle
        have h1 : (P0 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hlt
        exact lt_of_lt_of_le (𝓓                    _) h1
      have hlogp : 4 * (s : ℝ) ≤ 𝒞        (p : ℝ) := by
        exact ((𝓘                      (by exact_mod_cast hp_pr.pos)).mpr hp_gt).le
      calc ((divCount s (p ^ e) : ℝ)) ^ 4
          ≤ ((e : ℝ) + 1) ^ (4 * s) := h2
        _ ≤ (𝒵        (e : ℝ)) ^ (4 * s) := pow_le_pow_left₀ (by positivity) (𝔐                   _) _
        _ = 𝒵        ((4 * (s : ℝ)) * (e : ℝ)) := by rw [← 𝓮               ]; push_cast; ring_nf
        _ ≤ 𝒵        (𝒞        (p : ℝ) * (e : ℝ)) :=
            𝔄.mpr               (mul_le_mul_of_nonneg_right hlogp (𝒶               e))
        _ = ((p ^ e : ℕ) : ℝ) := by
            rw [mul_comm (𝒞        _), 𝓮               , 𝖁            (by exact_mod_cast hp_pr.pos), 𝕜           ]
  have hprod_r : ((divCount s m : ℝ)) ^ 4 ≤
      (∏ p ∈ m.primeFactors, (if p ≤ P0 then K else 1)) * (m : ℝ) := by
    have hm_eq : (m : ℝ) = ∏ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℝ) := by
      exact_mod_cast (𝔧                                  hm_ne).symm
    calc ((divCount s m : ℝ)) ^ 4
        ≤ (∏ p ∈ m.primeFactors, (divCount s (p ^ m.factorization p) : ℝ)) ^ 4 := by
          apply pow_le_pow_left₀ (𝒶               _)
          exact_mod_cast hprod_le
      _ = ∏ p ∈ m.primeFactors, ((divCount s (p ^ m.factorization p) : ℝ)) ^ 4 := (𝕳               _ _ _).symm
      _ ≤ ∏ p ∈ m.primeFactors, ((if p ≤ P0 then K else 1) * ((p ^ m.factorization p : ℕ) : ℝ)) :=
          𝓎                   (fun _ _ => by positivity) hterm
      _ = (∏ p ∈ m.primeFactors, (if p ≤ P0 then K else 1)) * (m : ℝ) := by
          rw [𝓺                      , ← hm_eq]
  have hK_prod : ∏ p ∈ m.primeFactors, (if p ≤ P0 then K else 1) ≤ K ^ (P0 + 1) := by
    have hfilt : ∏ p ∈ m.primeFactors, (if p ≤ P0 then K else 1) =
        ∏ _ ∈ m.primeFactors.filter (· ≤ P0), K := by
      rw [← 𝕥                 ]
    rw [hfilt, 𝓂                ]
    have hsub : m.primeFactors.filter (· ≤ P0) ⊆ 𝒪            (P0 + 1) := by
      intro p hp; exact 𝒲.mpr                (𝔮                 (𝒜.mp                 hp).2)
    have hcard : (m.primeFactors.filter (· ≤ P0)).card ≤ P0 + 1 := by
      simpa using 𝓧                   hsub
    exact pow_le_pow_right₀ hK_ge1 hcard
  exact hprod_r.trans (mul_le_mul_of_nonneg_right hK_prod (𝒶               m))

lemma sum_inv_mul_sqrt_le (N : ℕ) :
    ∑ t ∈ 𝒢          1 N, (1 : ℝ) / ((t : ℝ) * 𝒬         (t : ℝ)) ≤ 3 := by
  induction N with
  | zero => norm_num
  | succ N _ =>
    cases N with
    | zero => simp
    | succ N =>
      have htel : ∀ n : ℕ, ∑ k ∈ 𝒪            n,
          (2 / 𝒬         ((k + 1 : ℕ) : ℝ) - 2 / 𝒬         ((k + 2 : ℕ) : ℝ)) =
          2 / 𝒬         1 - 2 / 𝒬         ((n + 1 : ℕ) : ℝ) := by
        intro n
        have h := 𝖞                     (fun k => 2 / 𝒬         ((k + 1 : ℕ) : ℝ)) n
        simpa [𝖄            ] using h
      have hsplit : ∑ t ∈ 𝒢          1 (N + 2), (1 : ℝ) / ((t : ℝ) * 𝒬         (t : ℝ)) =
          1 + ∑ k ∈ 𝒪            (N + 1), (1 : ℝ) / (((k + 2 : ℕ) : ℝ) * 𝒬         ((k + 2 : ℕ) : ℝ)) := by
        have h1 : 𝒢          1 (N + 2) = insert 1 (𝒢          2 (N + 2)) := by
          ext x; simp only [𝒩             , 𝓵                ]; omega
        rw [h1, 𝓴                 (by simp)]
        simp only [Nat.cast_one, 𝕾            , mul_one, div_one]
        congr 1
        refine 𝓪              (fun t _ => t - 2) ?_ ?_ ?_ ?_
        · intro t ht; simp only [𝒩             , 𝒲               ] at ht ⊢; omega
        · intro a ha b hb hab; simp only [𝒩             ] at ha hb; omega
        · intro k hk; refine ⟨k + 2, 𝒩.mpr              ⟨by omega, by simp only [𝒲               ] at hk; omega⟩, by omega⟩
        · intro t ht; simp only [𝒩             ] at ht
          have : t - 2 + 2 = t := by omega
          rw [this]
      rw [hsplit]
      have hterm : ∀ k ∈ 𝒪            (N + 1),
          (1 : ℝ) / (((k + 2 : ℕ) : ℝ) * 𝒬         ((k + 2 : ℕ) : ℝ)) ≤
            2 / 𝒬         ((k + 1 : ℕ) : ℝ) - 2 / 𝒬         ((k + 2 : ℕ) : ℝ) := by
        intro k _
        set u : ℝ := 𝒬         ((k + 1 : ℕ) : ℝ)
        set v : ℝ := 𝒬         ((k + 2 : ℕ) : ℝ)
        have hu_pos : 0 < u := 𝕃.mpr             (by positivity)
        have hv_pos : 0 < v := 𝕃.mpr             (by positivity)
        have hu_le_v : u ≤ v := 𝕱                 (by exact_mod_cast Nat.le_succ (k + 1))
        have hdiff : v ^ 2 - u ^ 2 = 1 := by
          rw [𝔨            (by positivity), 𝔨            (by positivity)]; push_cast; ring
        have hprod_diff : (v - u) * (v + u) = 1 := by linarith
        have hv2 : ((k + 2 : ℕ) : ℝ) = v ^ 2 := (𝔨            (by positivity)).symm
        rw [hv2, div_sub_div _ _ hu_pos.ne' hv_pos.ne']
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : u * v * (v + u) ≤ 2 * v ^ 3 := by nlinarith
        have hvu_nn : 0 ≤ v - u := by linarith
        have h5 := mul_le_mul_of_nonneg_left h3 hvu_nn
        have h6 : (v - u) * (u * v * (v + u)) = u * v := by
          calc (v - u) * (u * v * (v + u)) = ((v - u) * (v + u)) * (u * v) := by ring
            _ = 1 * (u * v) := by rw [hprod_diff]
            _ = u * v := one_mul _
        linarith [show (v - u) * (2 * v ^ 3) = (2 * v - 2 * u) * (v ^ 2 * v) by ring]
      calc 1 + ∑ k ∈ 𝒪            (N + 1), (1 : ℝ) / (((k + 2 : ℕ) : ℝ) * 𝒬         ((k + 2 : ℕ) : ℝ))
          ≤ 1 + ∑ k ∈ 𝒪            (N + 1),
              (2 / 𝒬         ((k + 1 : ℕ) : ℝ) - 2 / 𝒬         ((k + 2 : ℕ) : ℝ)) := by
            linarith [𝒱                 hterm]
        _ = 1 + (2 / 𝒬         1 - 2 / 𝒬         ((N + 2 : ℕ) : ℝ)) := by rw [htel]
        _ ≤ 3 := by
            have : 0 ≤ 2 / 𝒬         ((N + 2 : ℕ) : ℝ) := by positivity
            rw [𝕾            ]; linarith

lemma sum_divCount_sq_div_le (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ t ∈ 𝒢          1 N, (divCount s (t ^ 2) : ℝ) / ((t : ℝ) ^ 2) ≤ C := by
  obtain ⟨C0, hC0, hbound⟩ := divCount_pow_four_le s
  refine ⟨3 * 𝒬         C0, by positivity, fun N => ?_⟩
  have hterm : ∀ t ∈ 𝒢          1 N,
      (divCount s (t ^ 2) : ℝ) / ((t : ℝ) ^ 2) ≤ 𝒬         C0 * (1 / ((t : ℝ) * 𝒬         (t : ℝ))) := by
    intro t ht
    have ht1 : 1 ≤ t := (𝒩.mp              ht).1
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have h1 : (divCount s (t ^ 2) : ℝ) ≤ ((divCount s t : ℝ)) ^ 2 := by
      have := divCount_mul_le s t t
      rw [sq, sq]; exact_mod_cast this
    have h2 : ((divCount s t : ℝ)) ^ 2 ≤ 𝒬         C0 * 𝒬         (t : ℝ) := by
      have hsq : (((divCount s t : ℝ)) ^ 2) ^ 2 ≤ C0 * (t : ℝ) := by
        simpa [← pow_mul] using hbound t ht1
      calc ((divCount s t : ℝ)) ^ 2
          = 𝒬         ((((divCount s t : ℝ)) ^ 2) ^ 2) := (ĥ            (by positivity)).symm
        _ ≤ 𝒬         (C0 * (t : ℝ)) := 𝕱                 hsq
        _ = 𝒬         C0 * 𝒬         (t : ℝ) := ħ             hC0.le _
    have h3 : (divCount s (t ^ 2) : ℝ) ≤ 𝒬         C0 * 𝒬         (t : ℝ) := h1.trans h2
    calc (divCount s (t ^ 2) : ℝ) / ((t : ℝ) ^ 2)
        ≤ (𝒬         C0 * 𝒬         (t : ℝ)) / ((t : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right h3 (by positivity)
      _ = 𝒬         C0 * (1 / ((t : ℝ) * 𝒬         (t : ℝ))) := by
          have hsqt : (𝒬         (t : ℝ)) ^ 2 = (t : ℝ) := 𝔨            ht_pos.le
          field_simp [ht_pos.ne', (𝕃.mpr             ht_pos).ne']
          nlinarith
  calc ∑ t ∈ 𝒢          1 N, (divCount s (t ^ 2) : ℝ) / ((t : ℝ) ^ 2)
      ≤ ∑ t ∈ 𝒢          1 N, 𝒬         C0 * (1 / ((t : ℝ) * 𝒬         (t : ℝ))) :=
        𝒱                 hterm
    _ = 𝒬         C0 * ∑ t ∈ 𝒢          1 N, (1 : ℝ) / ((t : ℝ) * 𝒬         (t : ℝ)) := by
        rw [← 𝓇             ]
    _ ≤ 𝒬         C0 * 3 := mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le N) (Ħ                _)
    _ = 3 * 𝒬         C0 := by ring

lemma harmonic_log_lb (M : ℕ) : 𝒞        ((M + 1 : ℕ) : ℝ) ≤ ∑ n ∈ 𝒢          1 M, (1 : ℝ) / (n : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : 𝒢          1 (M + 1) = insert (M + 1) (𝒢          1 M) := by
      ext x; simp only [𝒩             , 𝓵                ]; omega
    rw [hIcc, 𝓴                 (by simp)]
    have hstep : 𝒞        ((M + 2 : ℕ) : ℝ) - 𝒞        ((M + 1 : ℕ) : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by
      rw [← 𝖀            (by positivity) (by positivity)]
      have h1 := ı                          (show (0 : ℝ) < ((M + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) by positivity)
      have h2 : ((M + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) - 1 = 1 / ((M + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [show (M : ℝ) + 1 ≠ 0 by positivity]; ring
      linarith
    linarith

lemma divCount_harmonic_pow_lb (s B : ℕ) :
    (𝒞        ((B + 1 : ℕ) : ℝ)) ^ s ≤ ∑ m ∈ 𝒢          1 (B ^ s), (divCount s m : ℝ) / (m : ℝ) := by
  induction s with
  | zero => simp [divCount_one]
  | succ s ih =>
    have hlog_nn : 0 ≤ 𝒞        ((B + 1 : ℕ) : ℝ) := 𝓍               (by exact_mod_cast 𝕺                (𝕨           B))
    calc (𝒞        ((B + 1 : ℕ) : ℝ)) ^ (s + 1)
        = (𝒞        ((B + 1 : ℕ) : ℝ)) ^ s * 𝒞        ((B + 1 : ℕ) : ℝ) := pow_succ _ _
      _ ≤ (∑ u ∈ 𝒢          1 (B ^ s), (divCount s u : ℝ) / (u : ℝ)) *
          (∑ v ∈ 𝒢          1 B, (1 : ℝ) / (v : ℝ)) :=
          mul_le_mul ih (harmonic_log_lb B) hlog_nn
            (𝔙                 fun _ _ => by positivity)
      _ = ∑ x ∈ 𝒢          1 (B ^ s) ×ˢ 𝒢          1 B,
            (divCount s x.1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) := by
          rw [𝓐                 , ← 𝓔                  ]
          apply 𝒦                rfl; intro x _
          rw [𝖆           ]; ring
      _ ≤ ∑ m ∈ 𝒢          1 (B ^ (s + 1)), ∑ u ∈ m.divisors, (divCount s u : ℝ) / (m : ℝ) := by
          have hsig : ∑ m ∈ 𝒢          1 (B ^ (s + 1)), ∑ u ∈ m.divisors, (divCount s u : ℝ) / (m : ℝ) =
              ∑ y ∈ (𝒢          1 (B ^ (s + 1))).sigma 𝕚           , (divCount s y.2 : ℝ) / (y.1 : ℝ) :=
            𝖝                 _ _ (fun (m : ℕ) (u : ℕ) => (divCount s u : ℝ) / (m : ℝ))
          rw [hsig]
          let f : ℕ × ℕ → Σ m : ℕ, ℕ := fun x => ⟨x.1 * x.2, x.1⟩
          have hmaps : 𝓙          f (↑(𝒢          1 (B ^ s) ×ˢ 𝒢          1 B) : Set (ℕ × ℕ))
              (↑((𝒢          1 (B ^ (s + 1))).sigma 𝕚           ) : Set (Σ m : ℕ, ℕ)) := by
            intro x hx
            rw [𝒥             , 𝒰                 , 𝒩             , 𝒩             ] at hx
            rw [𝒥             , Đ               , 𝒩             , 𝒷               ]
            refine ⟨⟨𝔍           hx.1.1 hx.2.1, ?_⟩, ⟨x.2, rfl⟩, (𝔍           hx.1.1 hx.2.1).ne'⟩
            calc x.1 * x.2 ≤ B ^ s * B := 𝔹              hx.1.2 hx.2.2
              _ = B ^ (s + 1) := (pow_succ B s).symm
          have hinj : 𝓨         f (↑(𝒢          1 (B ^ s) ×ˢ 𝒢          1 B) : Set (ℕ × ℕ)) := by
            intro x hx y hy hxy
            have h1 : x.1 = y.1 := by simpa [f] using congrArg Sigma.snd hxy
            have h2 : x.1 * x.2 = y.1 * y.2 := by simpa [f] using congrArg Sigma.fst hxy
            rw [𝒥             , 𝒰                 , 𝒩             ] at hx
            have h3 : x.2 = y.2 := 𝕆                         hx.1.1 (by rwa [← h1] at h2)
            exact Prod.ext h1 h3
          calc ∑ x ∈ 𝒢          1 (B ^ s) ×ˢ 𝒢          1 B,
                (divCount s x.1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)
              = ∑ y ∈ (𝒢          1 (B ^ s) ×ˢ 𝒢          1 B).image f,
                  (divCount s y.2 : ℝ) / (y.1 : ℝ) := by
                rw [𝓸                (fun a ha b hb hab => hinj ha hb hab)]
            _ ≤ ∑ y ∈ (𝒢          1 (B ^ (s + 1))).sigma 𝕚           ,
                  (divCount s y.2 : ℝ) / (y.1 : ℝ) := by
                apply 𝒳                                    
                · intro y hy
                  obtain ⟨x, hx, rfl⟩ := 𝓖.mp                hy
                  exact 𝒥.mp              (hmaps (𝒥.mpr              hx))
                · intro _ _ _; positivity
      _ = ∑ m ∈ 𝒢          1 (B ^ (s + 1)), (divCount (s + 1) m : ℝ) / (m : ℝ) := by
          apply 𝒦                rfl; intro m _
          simp only [divCount, 𝕛           , 𝕶             ]

lemma exists_sqfree_mul_sq (m : ℕ) (hm : 1 ≤ m) :
    ∃ n t : ℕ, m = n * t ^ 2 ∧ Squarefree n ∧ 1 ≤ n ∧ 1 ≤ t := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hsq : Squarefree m
    · exact ⟨m, 1, by ring, hsq, hm, le_rfl⟩
    · simp only [Squarefree, not_forall] at hsq
      obtain ⟨p, hdvd, hnotu⟩ := hsq
      have hp2 : 2 ≤ p := by
        rcases eq_or_ne p 0 with rfl | hp0
        · simp at hdvd; omega
        · rcases eq_or_ne p 1 with rfl | hp1
          · exact False.elim (hnotu isUnit_one)
          · omega
      obtain ⟨m', hm'⟩ := hdvd
      have hm'_pos : 1 ≤ m' := by
        by_contra h0; push Not at h0
        have : m' = 0 := by omega
        subst this; simp at hm'; omega
      have hm'_lt : m' < m := by
        have : 4 ≤ p * p := by nlinarith
        nlinarith
      obtain ⟨n, t, hnt, hnsq, hn1, ht1⟩ := ih m' hm'_lt hm'_pos
      refine ⟨n, t * p, ?_, hnsq, hn1, 𝔍           ht1 (by omega)⟩
      rw [hm', hnt]; ring

lemma sqfree_div_sum_lb (s : ℕ) (hs : 1 ≤ s) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      c * (𝒞        (N : ℝ)) ^ s ≤
        ∑ n ∈ (𝒢          1 N).filter Squarefree, ((s : ℝ) ^ n.primeFactors.card) / (n : ℝ) := by
  obtain ⟨Csq, hCsq_pos, hCsq⟩ := sum_divCount_sq_div_le s
  refine ⟨1 / ((s : ℝ) ^ s * Csq), by positivity, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  set B := ⌊(N : ℝ) ^ ((1 : ℝ) / (s : ℝ))⌋₊
  have hBs_le : B ^ s ≤ N := by
    have h1 : (B : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (s : ℝ)) := 𝓏            (by positivity)
    have h2 : ((B ^ s : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [𝕜           ]
      calc (B : ℝ) ^ s ≤ ((N : ℝ) ^ ((1 : ℝ) / (s : ℝ))) ^ s := pow_le_pow_left₀ (𝒶               B) h1 s
        _ = (N : ℝ) ^ (((1 : ℝ) / (s : ℝ)) * (s : ℝ)) := by rw [← 𝕲                , ← 𝕿             hN_pos.le]
        _ = (N : ℝ) := by rw [one_div_mul_cancel hs_pos.ne', 𝔓            ]
    exact_mod_cast h2
  have hlog_B : 𝒞        (N : ℝ) / (s : ℝ) ≤ 𝒞        ((B + 1 : ℕ) : ℝ) := by
    have hlt : (N : ℝ) ^ ((1 : ℝ) / (s : ℝ)) < ((B + 1 : ℕ) : ℝ) := by
      push_cast; exact 𝓓                    _
    have hlog := (𝕹               (by positivity) hlt).le
    rw [𝕄             hN_pos, one_div_mul_eq_div] at hlog
    exact hlog
  have hharm : (𝒞        (N : ℝ) / (s : ℝ)) ^ s ≤
      ∑ m ∈ 𝒢          1 N, (divCount s m : ℝ) / (m : ℝ) := by
    have hlog_nn : 0 ≤ 𝒞        (N : ℝ) / (s : ℝ) :=
      div_nonneg (𝓍               (by exact_mod_cast hN)) hs_pos.le
    calc (𝒞        (N : ℝ) / (s : ℝ)) ^ s
        ≤ (𝒞        ((B + 1 : ℕ) : ℝ)) ^ s := pow_le_pow_left₀ hlog_nn hlog_B s
      _ ≤ ∑ m ∈ 𝒢          1 (B ^ s), (divCount s m : ℝ) / (m : ℝ) := divCount_harmonic_pow_lb s B
      _ ≤ ∑ m ∈ 𝒢          1 N, (divCount s m : ℝ) / (m : ℝ) :=
          𝒳                                     (ģ                           hBs_le)
            (fun _ _ _ => by positivity)
  have hdecomp : ∑ m ∈ 𝒢          1 N, (divCount s m : ℝ) / (m : ℝ) ≤
      (∑ n ∈ (𝒢          1 N).filter Squarefree, (divCount s n : ℝ) / (n : ℝ)) *
      (∑ t ∈ 𝒢          1 N, (divCount s (t ^ 2) : ℝ) / ((t : ℝ) ^ 2)) := by
    let g : ℕ → ℕ × ℕ := fun m =>
      if h : 1 ≤ m then
        let n := Classical.choose (exists_sqfree_mul_sq m h)
        let t := Classical.choose (Classical.choose_spec (exists_sqfree_mul_sq m h))
        (n, t)
      else (1, 1)
    have hg_spec : ∀ m ∈ 𝒢          1 N,
        m = (g m).1 * (g m).2 ^ 2 ∧ Squarefree (g m).1 ∧ 1 ≤ (g m).1 ∧ 1 ≤ (g m).2 := by
      intro m hm
      have hm1 : 1 ≤ m := (𝒩.mp              hm).1
      simpa [g, hm1] using Classical.choose_spec (Classical.choose_spec (exists_sqfree_mul_sq m hm1))
    have hmaps : 𝓙          g (𝒢          1 N : Set ℕ)
        (↑((𝒢          1 N).filter Squarefree ×ˢ 𝒢          1 N) : Set (ℕ × ℕ)) := by
      intro m hm
      have hm_b := 𝒩.mp              (𝒥.mp              hm)
      obtain ⟨heq, hsq, hn1, ht1⟩ := hg_spec m (𝒥.mp              hm)
      have hn_le : (g m).1 ≤ N := by
        calc (g m).1 ≤ (g m).1 * (g m).2 ^ 2 := 𝕓                       _ (by positivity)
          _ = m := heq.symm
          _ ≤ N := hm_b.2
      have ht_le : (g m).2 ≤ N := by
        calc (g m).2 ≤ (g m).2 ^ 2 := Nat.le_self_pow (by norm_num) _
          _ ≤ (g m).1 * (g m).2 ^ 2 := 𝔅                      _ hn1
          _ = m := heq.symm
          _ ≤ N := hm_b.2
      rw [𝒥             , 𝒰                 , 𝒜                , 𝒩             , 𝒩             ]
      exact ⟨⟨⟨hn1, hn_le⟩, hsq⟩, ⟨ht1, ht_le⟩⟩
    have hinj : 𝓨         g (𝒢          1 N : Set ℕ) := by
      intro a ha b hb hab
      have ha' := (hg_spec a (𝒥.mp              ha)).1
      have hb' := (hg_spec b (𝒥.mp              hb)).1
      rw [ha', hb', hab]
    rw [𝓐                 , ← 𝓔                  ]
    calc ∑ m ∈ 𝒢          1 N, (divCount s m : ℝ) / (m : ℝ)
        ≤ ∑ m ∈ 𝒢          1 N,
            ((divCount s (g m).1 : ℝ) / ((g m).1 : ℝ)) *
            ((divCount s ((g m).2 ^ 2) : ℝ) / (((g m).2 : ℝ) ^ 2)) := by
          apply 𝒱                ; intro m hm
          obtain ⟨heq, _, _, _⟩ := hg_spec m hm
          have hsub : (divCount s m : ℝ) ≤ (divCount s (g m).1 : ℝ) * (divCount s ((g m).2 ^ 2) : ℝ) := by
            conv_lhs => rw [heq]
            exact_mod_cast divCount_mul_le s (g m).1 ((g m).2 ^ 2)
          have hmeq_r : (m : ℝ) = ((g m).1 : ℝ) * (((g m).2 : ℝ) ^ 2) := by
            conv_lhs => rw [heq]
            push_cast; rfl
          rw [hmeq_r, ← mul_div_mul_comm]
          exact div_le_div_of_nonneg_right hsub (by positivity)
      _ = ∑ x ∈ (𝒢          1 N).image g,
            ((divCount s x.1 : ℝ) / (x.1 : ℝ)) * ((divCount s (x.2 ^ 2) : ℝ) / ((x.2 : ℝ) ^ 2)) := by
          rw [𝓸                (fun a ha b hb hab => hinj ha hb hab)]
      _ ≤ ∑ x ∈ (𝒢          1 N).filter Squarefree ×ˢ 𝒢          1 N,
            ((divCount s x.1 : ℝ) / (x.1 : ℝ)) * ((divCount s (x.2 ^ 2) : ℝ) / ((x.2 : ℝ) ^ 2)) := by
          apply 𝒳                                    
          · intro x hx
            obtain ⟨m, hm, rfl⟩ := 𝓖.mp                hx
            exact 𝒥.mp              (hmaps (𝒥.mpr              hm))
          · intro _ _ _; positivity
  have hsum_eq : ∑ n ∈ (𝒢          1 N).filter Squarefree, (divCount s n : ℝ) / (n : ℝ) =
      ∑ n ∈ (𝒢          1 N).filter Squarefree, ((s : ℝ) ^ n.primeFactors.card) / (n : ℝ) := by
    apply 𝒦                rfl; intro n hn
    rw [divCount_sqfree s n (𝒜.mp                 hn).2]
    push_cast; rfl
  have hcomb : (𝒞        (N : ℝ)) ^ s / (s : ℝ) ^ s ≤
      (∑ n ∈ (𝒢          1 N).filter Squarefree, ((s : ℝ) ^ n.primeFactors.card) / (n : ℝ)) * Csq := by
    rw [← div_pow]
    calc (𝒞        (N : ℝ) / (s : ℝ)) ^ s
        ≤ ∑ m ∈ 𝒢          1 N, (divCount s m : ℝ) / (m : ℝ) := hharm
      _ ≤ (∑ n ∈ (𝒢          1 N).filter Squarefree, ((s : ℝ) ^ n.primeFactors.card) / (n : ℝ)) *
          (∑ t ∈ 𝒢          1 N, (divCount s (t ^ 2) : ℝ) / ((t : ℝ) ^ 2)) := by
            rw [← hsum_eq]; exact hdecomp
      _ ≤ (∑ n ∈ (𝒢          1 N).filter Squarefree, ((s : ℝ) ^ n.primeFactors.card) / (n : ℝ)) * Csq :=
          mul_le_mul_of_nonneg_left (hCsq N) (𝔙                 fun _ _ => by positivity)
  have hdiv := div_le_div_of_nonneg_right hcomb hCsq_pos.le
  rw [mul_div_cancel_right₀ _ hCsq_pos.ne'] at hdiv
  calc 1 / ((s : ℝ) ^ s * Csq) * (𝒞        (N : ℝ)) ^ s
      = (𝒞        (N : ℝ)) ^ s / (s : ℝ) ^ s / Csq := by ring
    _ ≤ _ := hdiv

lemma prod_one_add_inv_Icc (M : ℕ) :
    ∏ n ∈ 𝒢          1 M, (1 + (1 : ℝ) / (n : ℝ)) = ((M + 1 : ℕ) : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : 𝒢          1 (M + 1) = insert (M + 1) (𝒢          1 M) := by
      ext x; simp only [𝒩             , 𝓵                ]; omega
    rw [hIcc, 𝓈                  (by simp), ih]
    push_cast
    field_simp [show (M : ℝ) + 1 ≠ 0 by positivity]

lemma sing_series_bound (s A : ℕ) (hA : 1 ≤ A) :
    ∏ p ∈ A.primeFactors, (1 + (s : ℝ) / (p : ℝ)) ≤
      𝒵        (2 * (s : ℝ)) * (𝒞        (A : ℝ) + 3) ^ s := by
  set y : ℝ := max 2 (𝒞        (A : ℝ))
  have hy2 : 2 ≤ y := le_max_left _ _
  have hyA : 𝒞        (A : ℝ) ≤ y := le_max_right _ _
  have hy_pos : 0 < y := by linarith
  set Psmall := A.primeFactors.filter (· ≤ ⌊y⌋₊)
  set Pbig := A.primeFactors.filter (fun p => ¬ p ≤ ⌊y⌋₊)
  have hsplit : ∏ p ∈ A.primeFactors, (1 + (s : ℝ) / (p : ℝ)) =
      (∏ p ∈ Psmall, (1 + (s : ℝ) / (p : ℝ))) * (∏ p ∈ Pbig, (1 + (s : ℝ) / (p : ℝ))) :=
    (Ĉ                                      A.primeFactors (· ≤ ⌊y⌋₊) _).symm
  rw [hsplit]
  have hsmall : ∏ p ∈ Psmall, (1 + (s : ℝ) / (p : ℝ)) ≤ (𝒞        (A : ℝ) + 3) ^ s := by
    have hsub : Psmall ⊆ 𝒢          1 ⌊y⌋₊ := by
      intro p hp
      have hp1 := 𝒜.mp                 hp
      exact 𝒩.mpr              ⟨(𝓌                             hp1.1).pos, hp1.2⟩
    have hterm : ∀ p ∈ Psmall, 1 + (s : ℝ) / (p : ℝ) ≤ (1 + 1 / (p : ℝ)) ^ s := by
      intro p _
      have hnn : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (p : ℝ) by linarith) s
      linarith [show (s : ℝ) * (1 / (p : ℝ)) = (s : ℝ) / (p : ℝ) by ring]
    calc ∏ p ∈ Psmall, (1 + (s : ℝ) / (p : ℝ))
        ≤ ∏ p ∈ Psmall, (1 + 1 / (p : ℝ)) ^ s :=
          𝓎                   (fun _ _ => by positivity) hterm
      _ = (∏ p ∈ Psmall, (1 + 1 / (p : ℝ))) ^ s := 𝕳               _ _ _
      _ ≤ (∏ n ∈ 𝒢          1 ⌊y⌋₊, (1 + 1 / (n : ℝ))) ^ s := by
          apply pow_le_pow_left₀ (𝔑                  fun _ _ => by positivity)
          rw [← 𝔛                 hsub]
          exact le_mul_of_one_le_left (𝔑                  fun _ _ => by positivity)
            (Ċ                  fun n _ => by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity])
      _ = ((⌊y⌋₊ + 1 : ℕ) : ℝ) ^ s := by rw [prod_one_add_inv_Icc]
      _ ≤ (𝒞        (A : ℝ) + 3) ^ s := by
          apply pow_le_pow_left₀ (by positivity)
          have hfl : (⌊y⌋₊ : ℝ) ≤ y := 𝓏            hy_pos.le
          have hlog_nn : 0 ≤ 𝒞        (A : ℝ) := 𝓍               (by exact_mod_cast hA)
          have hy_le : y ≤ 𝒞        (A : ℝ) + 2 := max_le (by linarith) (by linarith)
          push_cast; linarith
  have hbig : ∏ p ∈ Pbig, (1 + (s : ℝ) / (p : ℝ)) ≤ 𝒵        (2 * (s : ℝ)) := by
    have hprod_leA : ∏ p ∈ Pbig, p ≤ A := by
      have hdvd : ∏ p ∈ Pbig, p ∣ A :=
        (ĉ                              Pbig A.primeFactors id (𝔉                    _ _)).trans
          (Nat.prod_primeFactors_dvd A)
      exact 𝖂             (by omega) hdvd
    have hpow_le : y ^ Pbig.card ≤ (A : ℝ) := by
      calc y ^ Pbig.card
          = ∏ _ ∈ Pbig, y := (𝓂                 y).symm
        _ ≤ ∏ p ∈ Pbig, (p : ℝ) := by
            apply 𝓎                   (fun _ _ => hy_pos.le)
            intro p hp
            have hlt : ⌊y⌋₊ < p := 𝔱                (𝒜.mp                 hp).2
            exact (𝓓                    y).le.trans (by exact_mod_cast hlt)
        _ = ((∏ p ∈ Pbig, p : ℕ) : ℝ) := by rw [𝓻            ]
        _ ≤ (A : ℝ) := by exact_mod_cast hprod_leA
    have hlog_card : (Pbig.card : ℝ) * 𝒞        y ≤ 𝒞        (A : ℝ) := by
      have := 𝓛               (by positivity) hpow_le
      rwa [𝓱           ] at this
    have hlogy_ge : (1 / 2 : ℝ) ≤ 𝒞        y := by
      have h4 : (1 : ℝ) < 𝒞        4 := by
        have h1 : 𝒵        1 < 4 := lt_trans 𝔘                  (by norm_num)
        exact (𝓘                      (by norm_num)).mpr h1
      have hlog4 : 𝒞        4 = 2 * 𝒞        2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝓱           ]; ring
      have hlog2 : (1 / 2 : ℝ) ≤ 𝒞        2 := by linarith
      exact hlog2.trans (𝓛               (by norm_num) hy2)
    have hcard_div : (Pbig.card : ℝ) / y ≤ 2 := by
      rw [div_le_iff₀ hy_pos]
      have h1 : (Pbig.card : ℝ) * (1 / 2) ≤ (Pbig.card : ℝ) * 𝒞        y :=
        mul_le_mul_of_nonneg_left hlogy_ge (𝒶               _)
      linarith
    calc ∏ p ∈ Pbig, (1 + (s : ℝ) / (p : ℝ))
        ≤ ∏ p ∈ Pbig, 𝒵        ((s : ℝ) / (p : ℝ)) := by
          apply 𝓎                   (fun _ _ => by positivity)
          intro p _
          simpa [add_comm] using 𝔐                   ((s : ℝ) / (p : ℝ))
      _ ≤ ∏ _ ∈ Pbig, 𝒵        ((s : ℝ) / y) := by
          apply 𝓎                   (fun _ _ => (𝔁            _).le)
          intro p hp
          apply 𝔄.mpr              
          have hlt : ⌊y⌋₊ < p := 𝔱                (𝒜.mp                 hp).2
          have hyp : y ≤ (p : ℝ) := (𝓓                    y).le.trans (by exact_mod_cast hlt)
          exact div_le_div_of_nonneg_left (𝒶               s) hy_pos hyp
      _ = 𝒵        ((Pbig.card : ℝ) * ((s : ℝ) / y)) := by
          rw [𝓂                , ← 𝓮               ]
      _ ≤ 𝒵        (2 * (s : ℝ)) := by
          apply 𝔄.mpr              
          have : (Pbig.card : ℝ) * ((s : ℝ) / y) = ((Pbig.card : ℝ) / y) * (s : ℝ) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hcard_div (𝒶               s)
  rw [mul_comm (𝒵        (2 * (s : ℝ)))]
  exact mul_le_mul hsmall hbig (𝔑                  fun _ _ => by positivity) (by positivity)

/- Section 4: Elementary Selberg s-tuple upper-bound sieve -/

def tuplePrimes (s : ℕ) (D : Fin s → ℕ) (X : ℝ) : Finset ℕ :=
  (𝒢          1 ⌊X⌋₊).filter (fun n => ∀ a : Fin s, (n + D a).Prime)

def badRes {s : ℕ} (D : Fin s → ℕ) (q : ℕ) : Finset ℕ :=
  (𝓉           : Finset (Fin s)).image (fun a => (q - D a % q) % q)

lemma mem_badRes_iff {s : ℕ} (D : Fin s → ℕ) {q : ℕ} (hq : 0 < q) (n : ℕ) :
    n % q ∈ badRes D q ↔ ∃ a : Fin s, q ∣ n + D a := by
  simp only [badRes, 𝓖               , 𝒿              , true_and]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [𝕕                      , 𝖊          , ← ha]
    by_cases h0 : D a % q = 0
    · simp [h0]
    · have hlt : D a % q < q := 𝓢          _ hq
      have hpos : 0 < D a % q := 𝓑                  h0
      have hsub : (q - D a % q) % q = q - D a % q := 𝒸                (by omega)
      rw [hsub, show q - D a % q + D a % q = q by omega, 𝔬           ]
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [𝕕                      , 𝖊          ] at ha
    have hlt1 : n % q < q := 𝓢          _ hq
    have hlt2 : D a % q < q := 𝓢          _ hq
    by_cases h0 : D a % q = 0
    · rw [h0, 𝕙           , 𝔬           ]
      rw [h0, add_zero, Nat.mod_mod] at ha
      exact ha.symm
    · have hpos : 0 < D a % q := 𝓑                  h0
      have hsub : (q - D a % q) % q = q - D a % q := 𝒸                (by omega)
      rw [hsub]
      have hsum : n % q + D a % q = q := by
        have hlt_sum : n % q + D a % q < 2 * q := by omega
        by_cases hge : q ≤ n % q + D a % q
        · have : (n % q + D a % q) % q = n % q + D a % q - q := by
            rw [Nat.mod_eq_sub_mod hge, 𝒸                (by omega)]
          omega
        · rw [𝒸                (by omega)] at ha; omega
      omega

lemma card_filter_mod_sub_div_le (N Q r : ℕ) (hQ : 1 ≤ Q) (hr : r < Q) :
    |(((𝒢          1 N).filter (fun n => n % Q = r)).card : ℝ) - (N : ℝ) / (Q : ℝ)| ≤ 1 := by
  set S := (𝒢          1 N).filter (fun n => n % Q = r)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hlb : N / Q ≤ S.card := by
    let f : ℕ → ℕ := fun k => if r = 0 then (k + 1) * Q else k * Q + r
    have hmaps : 𝓙          f (𝒪            (N / Q) : Set ℕ) (S : Set ℕ) := by
      intro k hk
      have hk_lt : k < N / Q := 𝒲.mp                (𝒥.mp              hk)
      have hdiv_le : (N / Q) * Q ≤ N := 𝕮                   N Q
      rw [𝒥             ]; simp only [S, 𝒜                , 𝒩             ]
      by_cases hr0 : r = 0
      · subst hr0; simp only [f, ↓reduceIte]
        refine ⟨⟨by nlinarith, by nlinarith⟩, by simp⟩
      · simp only [f, hr0, ↓reduceIte]
        refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
        rw [Nat.mul_add_mod_self_right, 𝒸                hr]
    have hinj : 𝓨         f (𝒪            (N / Q) : Set ℕ) := by
      intro a _ b _ hab
      dsimp [f] at hab; split_ifs at hab
      · have : a + 1 = b + 1 := 𝔾                          (by omega) hab; omega
      · have : a * Q = b * Q := by omega
        exact 𝔾                          (by omega) this
    simpa using 𝒻                            f hmaps hinj
  have hub : S.card ≤ N / Q + 1 := by
    have hmaps : 𝓙          (fun n => n / Q) (S : Set ℕ) (𝒪            (N / Q + 1) : Set ℕ) := by
      intro n hn
      have hn_le : n ≤ N := (𝒩.mp              (𝒜.mp                 (𝒥.mp              hn)).1).2
      exact 𝒥.mpr              (𝒲.mpr                (𝔮                 (Nat.div_le_div_right hn_le)))
    have hinj : 𝓨         (fun n => n / Q) (S : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have hra : a % Q = r := (𝒜.mp                 (𝒥.mp              ha)).2
      have hrb : b % Q = r := (𝒜.mp                 (𝒥.mp              hb)).2
      have ha_eq := (𝔶               a Q).symm
      have hb_eq := (𝔶               b Q).symm
      rw [hab, hra, ← hrb] at ha_eq; omega
    simpa using 𝒻                            (fun n => n / Q) hmaps hinj
  have hdiv1 : ((N / Q : ℕ) : ℝ) ≤ (N : ℝ) / (Q : ℝ) := by
    rw [le_div_iff₀ hQ_pos]; exact_mod_cast 𝕮                   N Q
  have hdiv2 : (N : ℝ) / (Q : ℝ) ≤ ((N / Q : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hQ_pos]
    have : N < (N / Q + 1) * Q := by
      have := 𝔶               N Q
      have := 𝓢          N (show 0 < Q by omega)
      nlinarith
    have : (N : ℝ) < (((N / Q : ℕ) : ℝ) + 1) * (Q : ℝ) := by exact_mod_cast this
    linarith
  have hlb_r : ((N / Q : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hlb
  have hub_r : (S.card : ℝ) ≤ ((N / Q : ℕ) : ℝ) + 1 := by exact_mod_cast hub
  rw [abs_le]; constructor <;> linarith

lemma card_goodMod_eq {s : ℕ} (D : Fin s → ℕ) (t : Finset ℕ) (ht : ∀ q ∈ t, q.Prime) :
    ((𝒪            (∏ q ∈ t, q)).filter (fun r => ∀ q ∈ t, r % q ∈ badRes D q)).card =
      ∏ q ∈ t, (badRes D q).card := by
  induction t using 𝓦                   with
  | empty => simp
  | insert q t hqt ih =>
    have hq_pr : q.Prime := ht q (𝓽                      q t)
    have ht_pr : ∀ p ∈ t, p.Prime := fun p hp => ht p (𝓩                        hp)
    have hcop : Nat.Coprime q (∏ p ∈ t, p) := by
      refine 𝔲                      fun p hp => ?_
      have hp_pr := ht_pr p hp
      exact hq_pr.coprime_iff_not_dvd.mpr fun hdvd => hqt ((hp_pr.dvd_iff_eq hq_pr.ne_one).mp hdvd ▸ hp)
    rw [𝓈                  hqt, 𝓈                  hqt, ← ih ht_pr]
    set Q := ∏ p ∈ t, p
    have hQ_pos : 0 < Q := 𝓃               fun p hp => (ht_pr p hp).pos
    set LHS := (𝒪            (q * Q)).filter (fun r => ∀ p ∈ insert q t, r % p ∈ badRes D p)
    set RHS := badRes D q ×ˢ (𝒪            Q).filter (fun r => ∀ p ∈ t, r % p ∈ badRes D p)
    rw [← 𝕞                  ]
    refine Ġ               (fun r _ => (r % q, r % Q)) ?_ ?_ ?_
    · intro r hr
      have hr' := 𝒜.mp                 hr
      refine 𝒰.mpr                  ⟨hr'.2 q (𝓽                      q t),
        𝒜.mpr                 ⟨𝒲.mpr                (𝓢          r hQ_pos), fun p hp => ?_⟩⟩
      have hdvd : p ∣ Q := 𝓁                      _ hp
      rw [𝓚                  r hdvd]
      exact hr'.2 p (𝓩                        hp)
    · intro a ha b hb hab
      have ha_lt : a < q * Q := 𝒲.mp                (𝒜.mp                 ha).1
      have hb_lt : b < q * Q := 𝒲.mp                (𝒜.mp                 hb).1
      have h1 : a ≡ b [MOD q] := congrArg Prod.fst hab
      have h2 : a ≡ b [MOD Q] := congrArg Prod.snd hab
      have h12 : a ≡ b [MOD q * Q] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
      rwa [Nat.ModEq, 𝒸                ha_lt, 𝒸                hb_lt] at h12
    · intro x hx
      rw [𝒰                 ] at hx
      have hx1 : x.1 < q := by
        obtain ⟨a, _, ha⟩ := 𝓖.mp                hx.1
        rw [← ha]; exact 𝓢          _ hq_pr.pos
      have hx2 : x.2 < Q := 𝒲.mp                (𝒜.mp                 hx.2).1
      let crt := Nat.chineseRemainder hcop x.1 x.2
      let r := crt.val % (q * Q)
      have hr_q : r % q = x.1 := by
        have hmod : r % q = crt.val % q := 𝓚                  _ (dvd_mul_right q Q)
        rw [hmod, crt.property.1, 𝒸                hx1]
      have hr_Q : r % Q = x.2 := by
        have hmod : r % Q = crt.val % Q := 𝓚                  _ (dvd_mul_left Q q)
        rw [hmod, crt.property.2, 𝒸                hx2]
      refine ⟨r, 𝒜.mpr                 ⟨𝒲.mpr                (𝓢          _ (𝔍           hq_pr.pos hQ_pos)),
        fun p hp => ?_⟩, Prod.ext hr_q hr_Q⟩
      rcases 𝓵.mp                 hp with rfl | hp'
      · rw [hr_q]; exact hx.1
      · have hdvd : p ∣ Q := 𝓁                      _ hp'
        rw [← 𝓚                  r hdvd, hr_Q]
        exact (𝒜.mp                 hx.2).2 p hp'

lemma card_hitSet_approx {s : ℕ} (D : Fin s → ℕ) (N : ℕ) (t : Finset ℕ) (ht : ∀ q ∈ t, q.Prime) :
    |(((𝒢          1 N).filter (fun n => ∀ q ∈ t, n % q ∈ badRes D q)).card : ℝ) -
        (N : ℝ) * ((∏ q ∈ t, (badRes D q).card : ℕ) : ℝ) / ((∏ q ∈ t, q : ℕ) : ℝ)| ≤
      ((∏ q ∈ t, (badRes D q).card : ℕ) : ℝ) := by
  set Q := ∏ q ∈ t, q
  have hQ_pos : 1 ≤ Q := 𝓷                 (𝓃               fun q hq => (ht q hq).pos)
  set Gmod := (𝒪            Q).filter (fun r => ∀ q ∈ t, r % q ∈ badRes D q)
  have hGcard : Gmod.card = ∏ q ∈ t, (badRes D q).card := card_goodMod_eq D t ht
  set H := (𝒢          1 N).filter (fun n => ∀ q ∈ t, n % q ∈ badRes D q)
  have hpart : H.card = ∑ r ∈ Gmod, ((𝒢          1 N).filter (fun n => n % Q = r)).card := by
    have hfib := 𝔗                                 (f := fun n => n % Q) (s := H) (t := Gmod) (fun n hn => ?_)
    · rw [hfib]
      apply 𝒦                rfl; intro r hr
      congr 1; ext n
      simp only [H, 𝒜                ]
      constructor
      · rintro ⟨⟨hn1, _⟩, hn2⟩; exact ⟨hn1, hn2⟩
      · rintro ⟨hn1, hn2⟩
        refine ⟨⟨hn1, fun q hq => ?_⟩, hn2⟩
        have hdvd : q ∣ Q := 𝓁                      _ hq
        rw [← 𝓚                  n hdvd, hn2]
        exact (𝒜.mp                 hr).2 q hq
    · have hn' := 𝒜.mp                 hn
      refine 𝒜.mpr                 ⟨𝒲.mpr                (𝓢          n (by omega)), fun q hq => ?_⟩
      have hdvd : q ∣ Q := 𝓁                      _ hq
      rw [𝓚                  n hdvd]
      exact hn'.2 q hq
  have hH_r : (H.card : ℝ) - (N : ℝ) * (Gmod.card : ℝ) / (Q : ℝ) =
      ∑ r ∈ Gmod, ((((𝒢          1 N).filter (fun n => n % Q = r)).card : ℝ) - (N : ℝ) / (Q : ℝ)) := by
    rw [hpart, 𝕛           , 𝓼                     , 𝓠               , nsmul_eq_mul]
    ring
  rw [← hGcard, hH_r]
  calc |∑ r ∈ Gmod, ((((𝒢          1 N).filter (fun n => n % Q = r)).card : ℝ) - (N : ℝ) / (Q : ℝ))|
      ≤ ∑ r ∈ Gmod, |(((𝒢          1 N).filter (fun n => n % Q = r)).card : ℝ) - (N : ℝ) / (Q : ℝ)| :=
        𝓲                         _ _
    _ ≤ ∑ _ ∈ Gmod, (1 : ℝ) := by
        apply 𝒱                ; intro r hr
        exact card_filter_mod_sub_div_le N Q r hQ_pos (𝒲.mp                (𝒜.mp                 hr).1)
    _ = (Gmod.card : ℝ) := by simp

lemma prod_primeFactors_inj {A B : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime)
    (heq : ∏ p ∈ A, p = ∏ p ∈ B, p) : A = B := by
  ext p
  constructor
  · intro hp
    have hp_pr := hA p hp
    have hdvd : p ∣ ∏ q ∈ B, q := heq ▸ 𝓁                      _ hp
    obtain ⟨q, hq, hpq⟩ := (hp_pr.prime.dvd_finsetProd_iff id).mp hdvd
    have heq_pq : q = p := ((hB q hq).dvd_iff_eq hp_pr.ne_one).mp hpq
    rwa [← heq_pq]
  · intro hp
    have hp_pr := hB p hp
    have hdvd : p ∣ ∏ q ∈ A, q := heq.symm ▸ 𝓁                      _ hp
    obtain ⟨q, hq, hpq⟩ := (hp_pr.prime.dvd_finsetProd_iff id).mp hdvd
    have heq_pq : q = p := ((hA q hq).dvd_iff_eq hp_pr.ne_one).mp hpq
    rwa [← heq_pq]

lemma sum_powerset_neg_one_pow (S : Finset ℕ) :
    ∑ w ∈ S.powerset, (-1 : ℝ) ^ w.card = if S = ∅ then 1 else 0 := by
  have h1 : ∏ _ ∈ S, (1 + (-1 : ℝ)) = ∑ w ∈ S.powerset, ∏ _ ∈ w, (-1 : ℝ) := 𝓰                   _
  simp only [𝓂                ] at h1
  rw [← h1]
  by_cases hS : S = ∅
  · subst hS; simp
  · have hpos : 0 < S.card := 𝓿.mpr               (𝔰.mpr                            hS)
    simp [hS, zero_pow hpos.ne']

lemma selberg_weights_exists (Pset : Finset ℕ) (ν : ℕ → ℕ) (z : ℕ)
    (hz : 1 ≤ z) (hPset_pr : ∀ q ∈ Pset, q.Prime) (hν_pos : ∀ q ∈ Pset, 1 ≤ ν q)
    (hν_lt : ∀ q ∈ Pset, ν q < q) :
    let T : Finset (Finset ℕ) := Pset.powerset.filter (fun t => ∏ q ∈ t, q ≤ z)
    let f : Finset ℕ → ℝ := fun t => ∏ q ∈ t, ((q : ℝ) / (ν q : ℝ))
    let g : Finset ℕ → ℝ := fun t => ∏ q ∈ t, (((q : ℝ) - (ν q : ℝ)) / (ν q : ℝ))
    let G : ℝ := ∑ u ∈ T, (1 / g u)
    ∃ lam : Finset ℕ → ℝ,
      1 ≤ G ∧ lam ∅ = 1 ∧ (∀ t ∈ T, |lam t| ≤ 1) ∧
      ∑ t₁ ∈ T, ∑ t₂ ∈ T, lam t₁ * lam t₂ / f (t₁ ∪ t₂) = 1 / G := by
  intro T f g G
  have hf_pos : ∀ t ⊆ Pset, 0 < f t := fun t ht =>
    𝓃               fun q hq => div_pos (by exact_mod_cast (hPset_pr q (ht hq)).pos)
      (by exact_mod_cast (show 0 < ν q by have := hν_pos q (ht hq); omega))
  have hg_pos : ∀ t ⊆ Pset, 0 < g t := fun t ht =>
    𝓃               fun q hq => by
      have h1 : (ν q : ℝ) < (q : ℝ) := by exact_mod_cast hν_lt q (ht hq)
      have h2 : (0 : ℝ) < (ν q : ℝ) := by exact_mod_cast (show 0 < ν q by have := hν_pos q (ht hq); omega)
      exact div_pos (by linarith) h2
  have hf_eq_sum_g : ∀ t ⊆ Pset, f t = ∑ u ∈ t.powerset, g u := fun t ht => by
    have h1 : ∀ q ∈ t, (q : ℝ) / (ν q : ℝ) = 1 + ((q : ℝ) - (ν q : ℝ)) / (ν q : ℝ) := fun q hq => by
      have h2 : (ν q : ℝ) ≠ 0 := by exact_mod_cast (show ν q ≠ 0 by have := hν_pos q (ht hq); omega)
      field_simp [h2]; ring
    dsimp only [f, g]
    rw [𝔞                 rfl h1, 𝓰                  ]
  have hf_union : ∀ t₁ t₂ : Finset ℕ, t₁ ⊆ Pset → t₂ ⊆ Pset →
      1 / f (t₁ ∪ t₂) = f (t₁ ∩ t₂) / (f t₁ * f t₂) := fun t₁ t₂ ht₁ ht₂ => by
    have hmul : f (t₁ ∪ t₂) * f (t₁ ∩ t₂) = f t₁ * f t₂ := 𝕀                      
    have h1 := (hf_pos (t₁ ∪ t₂) (𝓣                   ht₁ ht₂)).ne'
    have h2 := (hf_pos t₁ ht₁).ne'
    have h3 := (hf_pos t₂ ht₂).ne'
    field_simp [h1, h2, h3]; linarith
  have hf_div_g : ∀ t ⊆ Pset, f t / g t = ∑ v ∈ t.powerset, (1 / g v) := fun t ht => by
    dsimp only [f, g]
    rw [← 𝓋                      ]
    have h1 : ∀ q ∈ t, ((q : ℝ) / (ν q : ℝ)) / (((q : ℝ) - (ν q : ℝ)) / (ν q : ℝ)) =
        1 + 1 / (((q : ℝ) - (ν q : ℝ)) / (ν q : ℝ)) := fun q hq => by
      have hν0 : (ν q : ℝ) ≠ 0 := by exact_mod_cast (show ν q ≠ 0 by have := hν_pos q (ht hq); omega)
      have hdiff0 : (q : ℝ) - (ν q : ℝ) ≠ 0 := by
        have : (ν q : ℝ) < (q : ℝ) := by exact_mod_cast hν_lt q (ht hq)
        linarith
      field_simp [hν0, hdiff0]; ring
    rw [𝔞                 rfl h1, 𝓰                  ]
    apply 𝒦                rfl; intro v _
    rw [𝓋                      , 𝕍                    ]
  have hT_sub : ∀ t ∈ T, t ⊆ Pset := fun t ht => 𝒴.mp                   (𝒜.mp                 ht).1
  have hT_down : ∀ u t : Finset ℕ, t ∈ T → u ⊆ t → u ∈ T := fun u t ht hut => by
    have ht_sub := hT_sub t ht
    refine 𝒜.mpr                 ⟨𝒴.mpr                   (hut.trans ht_sub), ?_⟩
    have hle : ∏ q ∈ u, q ≤ ∏ q ∈ t, q := by
      rw [← 𝔛                 hut]
      exact 𝔅                      _ (𝓃               fun q hq => (hPset_pr q (ht_sub (𝓥                   hq))).pos)
    exact hle.trans (𝒜.mp                 ht).2
  have hempty_T : (∅ : Finset ℕ) ∈ T := by
    simp only [T, 𝒜                , 𝒴                  , 𝕝                  , 𝔜                , true_and]
    exact hz
  have hG_ge1 : 1 ≤ G := by
    have hterm : 1 / g ∅ = 1 := by simp [g]
    calc (1 : ℝ) = 1 / g ∅ := hterm.symm
      _ ≤ ∑ u ∈ T, (1 / g u) :=
          Ć                    (fun u hu => (div_pos one_pos (hg_pos u (hT_sub u hu))).le) hempty_T
  have hG_pos : 0 < G := by linarith
  let lam : Finset ℕ → ℝ := fun t =>
    ((-1 : ℝ) ^ t.card) * (f t / G) * ∑ u ∈ T.filter (fun u => t ⊆ u), (1 / g u)
  refine ⟨lam, hG_ge1, ?_, ?_, ?_⟩
  · have hfilt : T.filter (fun u => (∅ : Finset ℕ) ⊆ u) = T := by ext u; simp
    simp only [lam, 𝔡                , pow_zero, one_mul, f, 𝔜                , hfilt]
    exact one_div_mul_cancel hG_pos.ne'
  · intro t ht
    have ht_sub := hT_sub t ht
    have hft_pos := hf_pos t ht_sub
    have hsum_nn : 0 ≤ ∑ u ∈ T.filter (fun u => t ⊆ u), (1 / g u) :=
      𝔙                 fun u hu => (div_pos one_pos (hg_pos u (hT_sub u (𝒜.mp                 hu).1))).le
    have habs : |lam t| = (f t / G) * ∑ u ∈ T.filter (fun u => t ⊆ u), (1 / g u) := by
      dsimp only [lam]
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (div_pos hft_pos hG_pos), abs_of_nonneg hsum_nn]
    rw [habs, div_mul_eq_mul_div, div_le_one hG_pos]
    set W := T.filter (fun w => Disjoint t w ∧ ∏ q ∈ t ∪ w, q ≤ z)
    have hsum_eq : ∑ u ∈ T.filter (fun u => t ⊆ u), (1 / g u) =
        (1 / g t) * ∑ w ∈ W, (1 / g w) := by
      rw [𝓇             ]
      refine 𝓪              (fun u _ => u \ t) ?_ ?_ ?_ ?_
      · intro u hu
        have hu1 := 𝒜.mp                 hu
        refine 𝒜.mpr                 ⟨hT_down (u \ t) u hu1.1 𝓥                  ,
          𝓭                    , ?_⟩
        rw [𝒹                            hu1.2]
        exact (𝒜.mp                 hu1.1).2
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (𝒜.mp                 hu₁).2
        have h2 := (𝒜.mp                 hu₂).2
        rw [← 𝒹                            h1, ← 𝒹                            h2, heq]
      · intro w hw
        have hw1 := 𝒜.mp                 hw
        refine ⟨t ∪ w, 𝒜.mpr                 ⟨𝒜.mpr                
          ⟨𝒴.mpr                   (𝓣                   ht_sub (hT_sub w hw1.1)), hw1.2.2⟩,
          𝔸                       ⟩, 𝔫                              hw1.2.1⟩
      · intro u hu
        have hu_sub := (𝒜.mp                 hu).2
        have hgu : g u = g t * g (u \ t) := by
          dsimp only [g]; rw [← 𝔚                 𝓭                    , 𝒹                            hu_sub]
        rw [hgu, one_div_mul_one_div]
    rw [hsum_eq, ← mul_assoc, mul_one_div, hf_div_g t ht_sub, 𝓐                 , ← 𝓔                  ]
    have hmaps : 𝓙          (fun x : Finset ℕ × Finset ℕ => x.1 ∪ x.2)
        (↑(t.powerset ×ˢ W) : Set (Finset ℕ × Finset ℕ)) (T : Set (Finset ℕ)) := by
      intro x hx
      rw [𝒥             , 𝒰                 , 𝒴                  ] at hx
      have hw := 𝒜.mp                 hx.2
      have htw_T : t ∪ x.2 ∈ T := 𝒜.mpr                
        ⟨𝒴.mpr                   (𝓣                   ht_sub (hT_sub x.2 hw.1)), hw.2.2⟩
      exact 𝒥.mpr              (hT_down (x.1 ∪ x.2) (t ∪ x.2) htw_T (𝖜                              hx.1))
    have hinj : 𝓨         (fun x : Finset ℕ × Finset ℕ => x.1 ∪ x.2)
        (↑(t.powerset ×ˢ W) : Set (Finset ℕ × Finset ℕ)) := by
      intro x hx y hy hxy
      dsimp only at hxy
      rw [𝒥             , 𝒰                 , 𝒴                  ] at hx hy
      have hdx : Disjoint t x.2 := (𝒜.mp                 hx.2).2.1
      have hdy : Disjoint t y.2 := (𝒜.mp                 hy.2).2.1
      have h1 : x.1 = y.1 := by
        have hix : (x.1 ∪ x.2) ∩ t = x.1 := by
          rw [𝔢                               , 𝔈.mpr                    hx.1,
            𝔒.mp                                  hdx.symm, 𝕢                 ]
        have hiy : (y.1 ∪ y.2) ∩ t = y.1 := by
          rw [𝔢                               , 𝔈.mpr                    hy.1,
            𝔒.mp                                  hdy.symm, 𝕢                 ]
        rw [← hix, ← hiy, hxy]
      have h2 : x.2 = y.2 := by
        have hsx : (x.1 ∪ x.2) \ t = x.2 := by
          rw [𝔴                         , 𝓫.mpr                                hx.1, 𝕦                 ,
            hdx.symm.sdiff_eq_left]
        have hsy : (y.1 ∪ y.2) \ t = y.2 := by
          rw [𝔴                         , 𝓫.mpr                                hy.1, 𝕦                 ,
            hdy.symm.sdiff_eq_left]
        rw [← hsx, ← hsy, hxy]
      exact Prod.ext h1 h2
    calc ∑ x ∈ t.powerset ×ˢ W, (1 / g x.1) * (1 / g x.2)
        = ∑ x ∈ t.powerset ×ˢ W, (1 / g (x.1 ∪ x.2)) := by
          apply 𝒦                rfl; intro x hx
          rw [𝒰                 , 𝒴                  ] at hx
          have hdisj : Disjoint x.1 x.2 :=
            ė                              hx.1 (𝒜.mp                 hx.2).2.1
          dsimp only [g]; rw [𝔚                 hdisj, one_div_mul_one_div]
      _ = ∑ u ∈ (t.powerset ×ˢ W).image (fun x => x.1 ∪ x.2), (1 / g u) :=
          (𝓸                (f := fun u => 1 / g u) (fun a ha b hb hab => hinj ha hb hab)).symm
      _ ≤ ∑ u ∈ T, (1 / g u) := by
          apply 𝒳                                    
          · intro u hu
            obtain ⟨x, hx, rfl⟩ := 𝓖.mp                hu
            exact 𝒥.mp              (hmaps (𝒥.mpr              hx))
          · intro u hu _; exact (div_pos one_pos (hg_pos u (hT_sub u hu))).le
  · have hy_eval : ∀ u ∈ T, ∑ t ∈ T.filter (fun t => u ⊆ t), lam t / f t =
        (-1 : ℝ) ^ u.card / (G * g u) := fun u hu => by
      have hstep1 : ∑ t ∈ T.filter (fun t => u ⊆ t), lam t / f t =
          (1 / G) * ∑ t ∈ T.filter (fun t => u ⊆ t),
            ∑ v ∈ T.filter (fun v => t ⊆ v), ((-1 : ℝ) ^ t.card * (1 / g v)) := by
        rw [𝓇             ]
        apply 𝒦                rfl; intro t ht
        have hft0 := (hf_pos t (hT_sub t (𝒜.mp                 ht).1)).ne'
        dsimp only [lam]
        rw [𝓇             , 𝓇             , 𝕶             ]
        apply 𝒦                rfl; intro v _
        field_simp [hft0, hG_pos.ne']
      rw [hstep1]
      have hswap : ∑ t ∈ T.filter (fun t => u ⊆ t),
            ∑ v ∈ T.filter (fun v => t ⊆ v), ((-1 : ℝ) ^ t.card * (1 / g v)) =
          ∑ v ∈ T.filter (fun v => u ⊆ v),
            (1 / g v) * ∑ t ∈ T.filter (fun t => u ⊆ t ∧ t ⊆ v), (-1 : ℝ) ^ t.card := by
        have hl : ∑ t ∈ T.filter (fun t => u ⊆ t),
              ∑ v ∈ T.filter (fun v => t ⊆ v), ((-1 : ℝ) ^ t.card * (1 / g v)) =
            ∑ t ∈ T, ∑ v ∈ T, if u ⊆ t ∧ t ⊆ v then (-1 : ℝ) ^ t.card * (1 / g v) else 0 := by
          rw [𝒾                ]
          apply 𝒦                rfl; intro t _
          split_ifs with hut
          · rw [𝒾                ]; apply 𝒦                rfl; intro v _; simp [hut]
          · simp [hut]
        have hr : ∑ v ∈ T.filter (fun v => u ⊆ v),
              (1 / g v) * ∑ t ∈ T.filter (fun t => u ⊆ t ∧ t ⊆ v), (-1 : ℝ) ^ t.card =
            ∑ v ∈ T, ∑ t ∈ T, if u ⊆ t ∧ t ⊆ v then (-1 : ℝ) ^ t.card * (1 / g v) else 0 := by
          rw [𝒾                ]
          apply 𝒦                rfl; intro v _
          split_ifs with huv
          · rw [𝓇             , 𝒾                ]
            apply 𝒦                rfl; intro t _; split_ifs <;> ring
          · symm; apply 𝕣                 ; intro t _
            split_ifs with h
            · exact False.elim (huv (h.1.trans h.2))
            · rfl
        rw [hl, hr, 𝓒              ]
      rw [hswap]
      have hinner : ∀ v ∈ T.filter (fun v => u ⊆ v),
          ∑ t ∈ T.filter (fun t => u ⊆ t ∧ t ⊆ v), (-1 : ℝ) ^ t.card =
            if v = u then (-1 : ℝ) ^ u.card else 0 := by
        intro v hv
        have hv1 := 𝒜.mp                 hv
        have hbij : ∑ t ∈ T.filter (fun t => u ⊆ t ∧ t ⊆ v), (-1 : ℝ) ^ t.card =
            ∑ w ∈ (v \ u).powerset, (-1 : ℝ) ^ (u.card + w.card) := by
          refine 𝓪              (fun t _ => t \ u) ?_ ?_ ?_ ?_
          · intro t ht; exact 𝒴.mpr                   (ć                         (𝒜.mp                 ht).2.2 le_rfl)
          · intro t₁ ht₁ t₂ ht₂ heq
            have h1 := (𝒜.mp                 ht₁).2.1
            have h2 := (𝒜.mp                 ht₂).2.1
            rw [← 𝒹                            h1, ← 𝒹                            h2, heq]
          · intro w hw
            have hw_sub : w ⊆ v \ u := 𝒴.mp                   hw
            have hdisj : Disjoint u w := Ė                               hw_sub 𝓭                    
            have huw_sub : u ∪ w ⊆ v := 𝓣                   hv1.2 (hw_sub.trans 𝓥                  )
            refine ⟨u ∪ w, 𝒜.mpr                 ⟨hT_down (u ∪ w) v hv1.1 huw_sub,
              𝔸                       , huw_sub⟩, 𝔫                              hdisj⟩
          · intro t ht
            have h1 := (𝒜.mp                 ht).2.1
            have hcard : t.card = u.card + (t \ u).card := by
              have := 𝔯                             (s := u) (t := t \ u) 𝓭                    
              rw [𝒹                            h1] at this; exact this
            rw [hcard]
        rw [hbij]
        simp_rw [pow_add]
        rw [← 𝓇             , sum_powerset_neg_one_pow]
        by_cases heq : v = u
        · subst heq; simp
        · have hne : v \ u ≠ ∅ := by
            intro h0
            exact heq (Finset.Subset.antisymm (𝓫.mp                                h0) hv1.2)
          simp [heq, hne]
      rw [𝒦                rfl (fun v hv => by rw [hinner v hv])]
      have hu_mem : u ∈ T.filter (fun v => u ⊆ v) := 𝒜.mpr                 ⟨hu, le_rfl⟩
      rw [𝕘                    u]
      · simp only [↓reduceIte]; ring
      · intro v _ hvu; simp [hvu]
      · intro hnu; exact False.elim (hnu hu_mem)
    have hstep1 : ∑ t₁ ∈ T, ∑ t₂ ∈ T, lam t₁ * lam t₂ / f (t₁ ∪ t₂) =
        ∑ t₁ ∈ T, ∑ t₂ ∈ T, ∑ u ∈ (t₁ ∩ t₂).powerset,
          g u * (lam t₁ / f t₁) * (lam t₂ / f t₂) := by
      apply 𝒦                rfl; intro t₁ ht₁
      apply 𝒦                rfl; intro t₂ ht₂
      have h1 := hf_union t₁ t₂ (hT_sub t₁ ht₁) (hT_sub t₂ ht₂)
      have h2 := hf_eq_sum_g (t₁ ∩ t₂) (Ĕ.trans                        (hT_sub t₁ ht₁))
      calc lam t₁ * lam t₂ / f (t₁ ∪ t₂)
          = lam t₁ * lam t₂ * (1 / f (t₁ ∪ t₂)) := by ring
        _ = lam t₁ * lam t₂ * (f (t₁ ∩ t₂) / (f t₁ * f t₂)) := by rw [h1]
        _ = (∑ u ∈ (t₁ ∩ t₂).powerset, g u) * (lam t₁ / f t₁) * (lam t₂ / f t₂) := by rw [h2]; ring
        _ = ∑ u ∈ (t₁ ∩ t₂).powerset, g u * (lam t₁ / f t₁) * (lam t₂ / f t₂) := by
            rw [𝓜             , 𝓜             ]
    rw [hstep1]
    have hstep2 : ∑ t₁ ∈ T, ∑ t₂ ∈ T, ∑ u ∈ (t₁ ∩ t₂).powerset,
          g u * (lam t₁ / f t₁) * (lam t₂ / f t₂) =
        ∑ u ∈ T, g u * (∑ t₁ ∈ T.filter (fun t => u ⊆ t), lam t₁ / f t₁) *
          (∑ t₂ ∈ T.filter (fun t => u ⊆ t), lam t₂ / f t₂) := by
      have hl : ∑ t₁ ∈ T, ∑ t₂ ∈ T, ∑ u ∈ (t₁ ∩ t₂).powerset,
            g u * (lam t₁ / f t₁) * (lam t₂ / f t₂) =
          ∑ t₁ ∈ T, ∑ t₂ ∈ T, ∑ u ∈ T,
            if u ⊆ t₁ ∧ u ⊆ t₂ then g u * (lam t₁ / f t₁) * (lam t₂ / f t₂) else 0 := by
        apply 𝒦                rfl; intro t₁ ht₁
        apply 𝒦                rfl; intro t₂ _
        rw [← 𝒾                ]
        congr 1; ext u
        simp only [𝒴                  , ą                      , 𝒜                ]
        exact ⟨fun h => ⟨hT_down u t₁ ht₁ h.1, h⟩, fun h => h.2⟩
      have hr : ∑ u ∈ T, g u * (∑ t₁ ∈ T.filter (fun t => u ⊆ t), lam t₁ / f t₁) *
            (∑ t₂ ∈ T.filter (fun t => u ⊆ t), lam t₂ / f t₂) =
          ∑ u ∈ T, ∑ t₁ ∈ T, ∑ t₂ ∈ T,
            if u ⊆ t₁ ∧ u ⊆ t₂ then g u * (lam t₁ / f t₁) * (lam t₂ / f t₂) else 0 := by
        apply 𝒦                rfl; intro u _
        rw [𝓇              (a := g u), 𝓜             , 𝒾                ]
        apply 𝒦                rfl; intro t₁ _
        split_ifs with hu1
        · rw [𝓇             , 𝒾                ]
          apply 𝒦                rfl; intro t₂ _; simp [hu1]
        · simp [hu1]
      rw [hl, hr]
      conv_lhs => rw [𝓒              ]; arg 2; ext t₂; rw [𝓒              ]
      rw [𝓒              ]
      apply 𝒦                rfl; intro u _; exact 𝓒              
    rw [hstep2]
    have hstep3 : ∑ u ∈ T, g u * (∑ t₁ ∈ T.filter (fun t => u ⊆ t), lam t₁ / f t₁) *
          (∑ t₂ ∈ T.filter (fun t => u ⊆ t), lam t₂ / f t₂) =
        (1 / G ^ 2) * ∑ u ∈ T, (1 / g u) := by
      rw [𝓇             ]
      apply 𝒦                rfl; intro u hu
      rw [hy_eval u hu]
      have hgu0 := (hg_pos u (hT_sub u hu)).ne'
      have hsq1 : ((-1 : ℝ) ^ u.card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      field_simp [hG_pos.ne', hgu0]
      nlinarith [hsq1]
    rw [hstep3]
    change (1 / G ^ 2) * G = 1 / G
    field_simp [hG_pos.ne']

lemma selberg_tuple_bound (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (D : Fin s → ℕ) (X : ℝ) (z : ℕ),
      1 ≤ L → StrictMono D → D ⟨0, by omega⟩ = 0 → (∀ a, D a ≤ L) → 2 ≤ z → (z : ℝ) ≤ X →
        ((tuplePrimes s D X).card : ℝ) ≤
          C * X * ((𝒞        (L : ℝ) + 1) / 𝒞        (z : ℝ)) ^ s + 2 * (z : ℝ) ^ 4 := by
  obtain ⟨cs, hcs_pos, hsqf⟩ := sqfree_div_sum_lb s hs
  set C1 : ℝ := (s : ℝ) ^ 2 + (s : ℝ) * 𝒞        ((s : ℝ) + 1) + 3
  have hC1_pos : 0 < C1 := by
    have : 0 ≤ 𝒞        ((s : ℝ) + 1) := 𝓍               (by linarith [show (0 : ℝ) ≤ (s : ℝ) from 𝒶               s])
    positivity
  refine ⟨𝒵        (2 * (s : ℝ)) * C1 ^ s / cs, by positivity,
    fun L D X z hL hDmono hD0 hDle hz hzX => ?_⟩
  set N := ⌊X⌋₊
  have hX_pos : 0 < X := by
    have : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    linarith
  have hN_leX : (N : ℝ) ≤ X := 𝓏            hX_pos.le
  set Pset : Finset ℕ := (𝔏          s z).filter 𝒯        
  have hPset_pr : ∀ q ∈ Pset, q.Prime := fun q hq => (𝒜.mp                 hq).2
  have hPset_gt : ∀ q ∈ Pset, s < q := fun q hq => (𝔇.mp              (𝒜.mp                 hq).1).1
  have hPset_le : ∀ q ∈ Pset, q ≤ z := fun q hq => (𝔇.mp              (𝒜.mp                 hq).1).2
  let ν : ℕ → ℕ := fun q => (badRes D q).card
  have hν_pos : ∀ q, 1 ≤ ν q := fun q => by
    have : (𝓉           : Finset (Fin s)).Nonempty := ⟨⟨0, by omega⟩, 𝒿               _⟩
    exact 𝓿.mpr               (this.image _)
  have hν_le_s : ∀ q, ν q ≤ s := fun q => by
    dsimp only [ν, badRes]
    simpa using ĝ                    (f := fun a : Fin s => (q - D a % q) % q) (s := 𝓉          )
  have hν_lt_q : ∀ q ∈ Pset, ν q < q := fun q hq => lt_of_le_of_lt (hν_le_s q) (hPset_gt q hq)
  set T : Finset (Finset ℕ) := Pset.powerset.filter (fun t => ∏ q ∈ t, q ≤ z)
  let f : Finset ℕ → ℝ := fun t => ∏ q ∈ t, ((q : ℝ) / (ν q : ℝ))
  let g : Finset ℕ → ℝ := fun t => ∏ q ∈ t, (((q : ℝ) - (ν q : ℝ)) / (ν q : ℝ))
  set G : ℝ := ∑ u ∈ T, (1 / g u)
  have hT_sub : ∀ t ∈ T, t ⊆ Pset := fun t ht => 𝒴.mp                   (𝒜.mp                 ht).1
  have hempty_T : (∅ : Finset ℕ) ∈ T := by
    simp only [T, 𝒜                , 𝒴                  , 𝕝                  , 𝔜                , true_and]
    omega
  have hg_pos : ∀ t ⊆ Pset, 0 < g t := fun t ht =>
    𝓃               fun q hq => by
      have h1 : (ν q : ℝ) < (q : ℝ) := by exact_mod_cast hν_lt_q q (ht hq)
      have h2 : (0 : ℝ) < (ν q : ℝ) := by exact_mod_cast (show 0 < ν q by have := hν_pos q; omega)
      exact div_pos (by linarith) h2
  obtain ⟨lam, hG_ge1, hlam_empty, hlam_abs, hdiag⟩ :=
    selberg_weights_exists Pset ν z (by omega) hPset_pr (fun q _ => hν_pos q) hν_lt_q
  have hG_pos : 0 < G := by linarith
  set Sbig := (tuplePrimes s D X).filter (fun n => z < n)
  have hSbig_le : (Sbig.card : ℝ) ≤ (N : ℝ) / G + (z : ℝ) ^ 4 := by
    have hsq_ge : (Sbig.card : ℝ) ≤
        ∑ n ∈ 𝒢          1 N, (∑ t ∈ T.filter (fun t => ∀ q ∈ t, n % q ∈ badRes D q), lam t) ^ 2 := by
      calc (Sbig.card : ℝ) = ∑ _ ∈ Sbig, (1 : ℝ) := by simp
        _ ≤ ∑ n ∈ Sbig, (∑ t ∈ T.filter (fun t => ∀ q ∈ t, n % q ∈ badRes D q), lam t) ^ 2 := by
            apply 𝒱                ; intro n hn
            have hn1 := 𝒜.mp                 hn
            have hn_pr : ∀ a : Fin s, (n + D a).Prime := (𝒜.mp                 hn1.1).2
            have hn_gt : z < n := hn1.2
            have honly : T.filter (fun t => ∀ q ∈ t, n % q ∈ badRes D q) = {∅} := by
              ext t; simp only [𝒜                , ď                   ]
              constructor
              · rintro ⟨htT, hall⟩
                by_contra hne
                obtain ⟨q, hqt⟩ := 𝔰.mpr                            hne
                have hqP := hT_sub t htT hqt
                have hq_pr := hPset_pr q hqP
                have hq_le := hPset_le q hqP
                obtain ⟨a, ha⟩ := (mem_badRes_iff D hq_pr.pos n).mp (hall q hqt)
                have hlt : q < n + D a := by omega
                exact hlt.ne ((hn_pr a).dvd_iff_eq hq_pr.ne_one |>.mp ha).symm
              · rintro rfl; exact ⟨hempty_T, fun _ h => False.elim (ċ                   _ h)⟩
            rw [honly, 𝕖                   , hlam_empty, one_pow]
        _ ≤ ∑ n ∈ 𝒢          1 N,
              (∑ t ∈ T.filter (fun t => ∀ q ∈ t, n % q ∈ badRes D q), lam t) ^ 2 := by
            apply 𝒳                                    
            · intro n hn; exact (𝒜.mp                 (𝒜.mp                 hn).1).1
            · intro _ _ _; exact sq_nonneg _
    have hexpand : ∑ n ∈ 𝒢          1 N,
          (∑ t ∈ T.filter (fun t => ∀ q ∈ t, n % q ∈ badRes D q), lam t) ^ 2 =
        ∑ t₁ ∈ T, ∑ t₂ ∈ T, lam t₁ * lam t₂ *
          (((𝒢          1 N).filter (fun n => ∀ q ∈ t₁ ∪ t₂, n % q ∈ badRes D q)).card : ℝ) := by
      have h1 : ∀ n ∈ 𝒢          1 N,
          (∑ t ∈ T.filter (fun t => ∀ q ∈ t, n % q ∈ badRes D q), lam t) ^ 2 =
          ∑ t₁ ∈ T, ∑ t₂ ∈ T,
            if ∀ q ∈ t₁ ∪ t₂, n % q ∈ badRes D q then lam t₁ * lam t₂ else 0 := by
        intro n _
        rw [sq, 𝓐                 , 𝒾                ]
        apply 𝒦                rfl; intro t₁ _
        split_ifs with h1
        · rw [𝒾                ]
          apply 𝒦                rfl; intro t₂ _
          by_cases h2 : ∀ q ∈ t₂, n % q ∈ badRes D q
          · have h12 : ∀ q ∈ t₁ ∪ t₂, n % q ∈ badRes D q := by
              intro q hq; rcases 𝕯.mp                hq with hq | hq
              · exact h1 q hq
              · exact h2 q hq
            rw [if_pos h2, if_pos h12]
          · have h12 : ¬ ∀ q ∈ t₁ ∪ t₂, n % q ∈ badRes D q :=
              fun hall => h2 fun q hq => hall q (Č                      t₁ hq)
            rw [if_neg h2, if_neg h12]
        · symm; apply 𝕣                 ; intro t₂ _
          have h12 : ¬ ∀ q ∈ t₁ ∪ t₂, n % q ∈ badRes D q :=
            fun hall => h1 fun q hq => hall q (č                     t₂ hq)
          rw [if_neg h12]
      rw [𝒦                rfl h1, 𝓒              ]
      apply 𝒦                rfl; intro t₁ _
      rw [𝓒              ]
      apply 𝒦                rfl; intro t₂ _
      rw [← 𝒾                , 𝓠               , nsmul_eq_mul, mul_comm]
    have hT_card : T.card ≤ z := by
      have hmaps : 𝓙          (fun t : Finset ℕ => ∏ q ∈ t, q) (T : Set (Finset ℕ))
          (𝒢          1 z : Set ℕ) := by
        intro t ht
        have ht' := 𝒜.mp                 (𝒥.mp              ht)
        have hpos : 1 ≤ ∏ q ∈ t, q := 𝓷                
          (𝓃               fun q hq => (hPset_pr q (hT_sub t (𝒥.mp              ht) hq)).pos)
        exact 𝒥.mpr              (𝒩.mpr              ⟨hpos, ht'.2⟩)
      have hinj : 𝓨         (fun t : Finset ℕ => ∏ q ∈ t, q) (T : Set (Finset ℕ)) :=
        fun a ha b hb hab => prod_primeFactors_inj
          (fun q hq => hPset_pr q (hT_sub a (𝒥.mp              ha) hq))
          (fun q hq => hPset_pr q (hT_sub b (𝒥.mp              hb) hq)) hab
      simpa using 𝒻                            _ hmaps hinj
    have hmain_err : ∑ t₁ ∈ T, ∑ t₂ ∈ T, lam t₁ * lam t₂ *
          (((𝒢          1 N).filter (fun n => ∀ q ∈ t₁ ∪ t₂, n % q ∈ badRes D q)).card : ℝ) ≤
        (N : ℝ) / G + (z : ℝ) ^ 4 := by
      have hterm : ∀ t₁ ∈ T, ∀ t₂ ∈ T,
          lam t₁ * lam t₂ *
            (((𝒢          1 N).filter (fun n => ∀ q ∈ t₁ ∪ t₂, n % q ∈ badRes D q)).card : ℝ) ≤
          (N : ℝ) * (lam t₁ * lam t₂ / f (t₁ ∪ t₂)) + (z : ℝ) ^ 2 := by
        intro t₁ ht₁ t₂ ht₂
        have ht12_sub : t₁ ∪ t₂ ⊆ Pset := 𝓣                   (hT_sub t₁ ht₁) (hT_sub t₂ ht₂)
        have happrox := card_hitSet_approx D N (t₁ ∪ t₂) (fun q hq => hPset_pr q (ht12_sub hq))
        have hf12 : (N : ℝ) * ((∏ q ∈ t₁ ∪ t₂, ν q : ℕ) : ℝ) / ((∏ q ∈ t₁ ∪ t₂, q : ℕ) : ℝ) =
            (N : ℝ) / f (t₁ ∪ t₂) := by
          dsimp only [f]
          rw [𝓋                      , 𝓻            , 𝓻            ]
          have h1 : ∏ q ∈ t₁ ∪ t₂, (q : ℝ) ≠ 0 :=
            𝕁.mpr                       fun q hq => by exact_mod_cast (hPset_pr q (ht12_sub hq)).ne_zero
          have h2 : ∏ q ∈ t₁ ∪ t₂, (ν q : ℝ) ≠ 0 :=
            𝕁.mpr                       fun q _ => by exact_mod_cast (show ν q ≠ 0 by have := hν_pos q; omega)
          field_simp [h1, h2]
        rw [hf12] at happrox
        set Hc : ℝ := (((𝒢          1 N).filter (fun n => ∀ q ∈ t₁ ∪ t₂, n % q ∈ badRes D q)).card : ℝ)
        have hdiff : |lam t₁ * lam t₂ * (Hc - (N : ℝ) / f (t₁ ∪ t₂))| ≤ (z : ℝ) ^ 2 := by
          rw [abs_mul, abs_mul]
          have hν_le : ((∏ q ∈ t₁ ∪ t₂, ν q : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
            have h1 : ∏ q ∈ t₁ ∪ t₂, ν q ≤ ∏ q ∈ t₁ ∪ t₂, q :=
              𝓯                    fun q hq => (hν_lt_q q (ht12_sub hq)).le
            have h2 : ∏ q ∈ t₁ ∪ t₂, q ≤ (∏ q ∈ t₁, q) * (∏ q ∈ t₂, q) := by
              have hmul : (∏ q ∈ t₁ ∪ t₂, q) * (∏ q ∈ t₁ ∩ t₂, q) = (∏ q ∈ t₁, q) * (∏ q ∈ t₂, q) :=
                𝕀                      
              have hpos : 0 < ∏ q ∈ t₁ ∩ t₂, q :=
                𝓃               fun q hq => (hPset_pr q (hT_sub t₁ ht₁ (đ.mp                hq).1)).pos
              calc ∏ q ∈ t₁ ∪ t₂, q ≤ (∏ q ∈ t₁ ∪ t₂, q) * (∏ q ∈ t₁ ∩ t₂, q) :=
                    𝕓                       _ hpos
                _ = (∏ q ∈ t₁, q) * (∏ q ∈ t₂, q) := hmul
            have h3 : (∏ q ∈ t₁, q) * (∏ q ∈ t₂, q) ≤ z * z :=
              𝔹              (𝒜.mp                 ht₁).2 (𝒜.mp                 ht₂).2
            have h4 : ∏ q ∈ t₁ ∪ t₂, ν q ≤ z ^ 2 := by rw [sq]; exact h1.trans (h2.trans h3)
            exact_mod_cast h4
          calc |lam t₁| * |lam t₂| * |Hc - (N : ℝ) / f (t₁ ∪ t₂)|
              ≤ (1 * 1) * ((∏ q ∈ t₁ ∪ t₂, ν q : ℕ) : ℝ) := by
                apply mul_le_mul (mul_le_mul (hlam_abs t₁ ht₁) (hlam_abs t₂ ht₂) (abs_nonneg _) zero_le_one)
                  happrox (abs_nonneg _) (by norm_num)
            _ ≤ (z : ℝ) ^ 2 := by linarith
        have hdiff2 := (abs_le.mp hdiff).2
        linarith [show lam t₁ * lam t₂ * (Hc - (N : ℝ) / f (t₁ ∪ t₂)) =
          lam t₁ * lam t₂ * Hc - (N : ℝ) * (lam t₁ * lam t₂ / f (t₁ ∪ t₂)) by ring]
      calc ∑ t₁ ∈ T, ∑ t₂ ∈ T, lam t₁ * lam t₂ *
              (((𝒢          1 N).filter (fun n => ∀ q ∈ t₁ ∪ t₂, n % q ∈ badRes D q)).card : ℝ)
          ≤ ∑ t₁ ∈ T, ∑ t₂ ∈ T, ((N : ℝ) * (lam t₁ * lam t₂ / f (t₁ ∪ t₂)) + (z : ℝ) ^ 2) :=
            𝒱                 fun t₁ ht₁ => 𝒱                 fun t₂ ht₂ => hterm t₁ ht₁ t₂ ht₂
        _ = (N : ℝ) * (∑ t₁ ∈ T, ∑ t₂ ∈ T, lam t₁ * lam t₂ / f (t₁ ∪ t₂)) +
              (T.card : ℝ) * (T.card : ℝ) * (z : ℝ) ^ 2 := by
            simp_rw [𝕊                     , ← 𝓇             , 𝓠               , nsmul_eq_mul]
            ring
        _ = (N : ℝ) / G + (T.card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by rw [hdiag]; ring
        _ ≤ (N : ℝ) / G + (z : ℝ) ^ 4 := by
            have hTc : (T.card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hT_card
            have hsq : (T.card : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 := pow_le_pow_left₀ (𝒶               _) hTc 2
            nlinarith
    exact hsq_ge.trans (hexpand ▸ hmain_err)
  have hsmall_le : (((tuplePrimes s D X).filter (fun n => ¬ z < n)).card : ℝ) ≤ (z : ℝ) := by
    have hsub : (tuplePrimes s D X).filter (fun n => ¬ z < n) ⊆ 𝒢          1 z := by
      intro n hn
      have hn1 := 𝒜.mp                 hn
      have hn_ge1 : 1 ≤ n := (𝒩.mp              (𝒜.mp                 hn1.1).1).1
      exact 𝒩.mpr              ⟨hn_ge1, 𝕻                hn1.2⟩
    have hcard : ((tuplePrimes s D X).filter (fun n => ¬ z < n)).card ≤ z := by
      simpa using 𝓧                   hsub
    exact_mod_cast hcard
  have hcard_split : ((tuplePrimes s D X).card : ℝ) ≤ (N : ℝ) / G + 2 * (z : ℝ) ^ 4 := by
    have hadd : (tuplePrimes s D X).card =
        Sbig.card + ((tuplePrimes s D X).filter (fun n => ¬ z < n)).card :=
      (Ğ                                      (s := tuplePrimes s D X) (p := fun n => z < n)).symm
    have hz_le_z4 : (z : ℝ) ≤ (z : ℝ) ^ 4 := by
      have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
      nlinarith [sq_nonneg ((z : ℝ) - 1)]
    have hadd_r : ((tuplePrimes s D X).card : ℝ) =
        (Sbig.card : ℝ) + (((tuplePrimes s D X).filter (fun n => ¬ z < n)).card : ℝ) := by
      exact_mod_cast hadd
    linarith
  set pairs := (𝓉           ×ˢ 𝓉           : Finset (Fin s × Fin s)).filter (fun x => x.1 < x.2)
  set Δ : ℕ := ∏ x ∈ pairs, (D x.2 - D x.1)
  have hΔ_pos : 1 ≤ Δ := 𝓷                 (𝓃               fun x hx =>
    Nat.sub_pos_of_lt (hDmono (𝒜.mp                 hx).2))
  set Psmall_s := (𝒢          1 s).filter 𝒯        
  set Ps_prod : ℕ := ∏ p ∈ Psmall_s, p
  have hPs_pos : 1 ≤ Ps_prod := 𝓷                
    (𝓃               fun p hp => (𝒜.mp                 hp).2.pos)
  set A : ℕ := Ps_prod * Δ
  have hA_pos : 1 ≤ A := 𝔍           hPs_pos hΔ_pos
  have hν_eq_s : ∀ q ∈ Pset, q ∉ A.primeFactors → ν q = s := by
    intro q hq hqA
    have hq_pr := hPset_pr q hq
    have hq_ndvd_Δ : ¬ q ∣ Δ := fun hdvd => hqA (𝕪.mpr                   
      ⟨hq_pr, dvd_mul_of_dvd_right hdvd Ps_prod, by omega⟩)
    dsimp only [ν, badRes]
    have hinj : Function.Injective (fun a : Fin s => (q - D a % q) % q) := by
      intro a b hab
      dsimp only at hab
      by_contra hne
      have hmod_eq : D a % q = D b % q := by
        have ha : D a % q < q := 𝓢          _ hq_pr.pos
        have hb : D b % q < q := 𝓢          _ hq_pr.pos
        by_cases ha0 : D a % q = 0 <;> by_cases hb0 : D b % q = 0
        · rw [ha0, hb0]
        · have hb0' : 0 < D b % q := 𝓑                  hb0
          have hsub_b : (q - D b % q) % q = q - D b % q := 𝒸                (by omega)
          rw [ha0, 𝕙           , 𝔬           , hsub_b] at hab; omega
        · have ha0' : 0 < D a % q := 𝓑                  ha0
          have hsub_a : (q - D a % q) % q = q - D a % q := 𝒸                (by omega)
          rw [hb0, 𝕙           , 𝔬           , hsub_a] at hab; omega
        · have ha0' : 0 < D a % q := 𝓑                  ha0
          have hb0' : 0 < D b % q := 𝓑                  hb0
          have hsub_a : (q - D a % q) % q = q - D a % q := 𝒸                (by omega)
          have hsub_b : (q - D b % q) % q = q - D b % q := 𝒸                (by omega)
          rw [hsub_a, hsub_b] at hab; omega
      have hdvd_diff : ∀ i j : Fin s, i < j → D i % q = D j % q → q ∣ Δ := fun i j hij hmeq => by
        have h1 : q ∣ D j - D i := by
          have hle : D i ≤ D j := (hDmono hij).le
          exact (Nat.modEq_iff_dvd' hle).mp hmeq
        have hmem : (i, j) ∈ pairs :=
          𝒜.mpr                 ⟨𝒰.mpr                  ⟨𝒿               _, 𝒿               _⟩, hij⟩
        exact h1.trans (𝓁                      (fun x : Fin s × Fin s => D x.2 - D x.1) hmem)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hq_ndvd_Δ (hdvd_diff a b hlt hmod_eq)
      · exact hq_ndvd_Δ (hdvd_diff b a hgt hmod_eq.symm)
    rw [Ĝ                              _ hinj, 𝔪               , 𝔦               ]
  have hG_sing : ∑ n ∈ (𝒢          1 z).filter Squarefree, ((s : ℝ) ^ n.primeFactors.card) / (n : ℝ) ≤
      G * ∏ p ∈ A.primeFactors, (1 + (s : ℝ) / (p : ℝ)) := by
    have hprod_exp : ∏ p ∈ A.primeFactors, (1 + (s : ℝ) / (p : ℝ)) =
        ∑ v ∈ A.primeFactors.powerset, ((s : ℝ) ^ v.card) / ((∏ p ∈ v, p : ℕ) : ℝ) := by
      rw [𝓰                  ]
      apply 𝒦                rfl; intro v _
      rw [𝓋                      , 𝓂                , 𝓻            ]
    rw [hprod_exp, 𝓐                 , ← 𝓔                  ]
    let split : ℕ → Finset ℕ × Finset ℕ := fun n =>
      (n.primeFactors \ A.primeFactors, n.primeFactors ∩ A.primeFactors)
    have hmaps : 𝓙          split (↑((𝒢          1 z).filter Squarefree) : Set ℕ)
        (↑(T ×ˢ A.primeFactors.powerset) : Set (Finset ℕ × Finset ℕ)) := by
      intro n hn
      have hn1 := 𝒜.mp                 (𝒥.mp              hn)
      have hn_b := 𝒩.mp              hn1.1
      have hprod_n : ∏ p ∈ n.primeFactors, p = n := 𝓅                                   hn1.2
      rw [𝒥             , 𝒰                 , 𝒴                  ]
      refine ⟨𝒜.mpr                 ⟨𝒴.mpr                   fun q hq => ?_, ?_⟩, 𝔷                        ⟩
      · have hq1 := 𝓹.mp                hq
        have hq_pr := 𝓌                             hq1.1
        have hq_le : q ≤ z := (𝖂             (by omega) (Nat.dvd_of_mem_primeFactors hq1.1)).trans hn_b.2
        have hq_gt : s < q := by
          by_contra hle; push Not at hle
          have hqPs : q ∈ Psmall_s := 𝒜.mpr                 ⟨𝒩.mpr              ⟨hq_pr.pos, hle⟩, hq_pr⟩
          have hdvdA : q ∣ A := dvd_mul_of_dvd_left (𝓁                      _ hqPs) Δ
          exact hq1.2 (𝕪.mpr                    ⟨hq_pr, hdvdA, by omega⟩)
        exact 𝒜.mpr                 ⟨𝔇.mpr              ⟨hq_gt, hq_le⟩, hq_pr⟩
      · have hsub : n.primeFactors \ A.primeFactors ⊆ n.primeFactors := 𝓥                  
        have hle : ∏ q ∈ n.primeFactors \ A.primeFactors, q ≤ ∏ q ∈ n.primeFactors, q := by
          rw [← 𝔛                 hsub]
          exact 𝔅                      _ (𝓃               fun q hq =>
            (𝓌                             (𝓥                   hq)).pos)
        rw [hprod_n] at hle; exact hle.trans hn_b.2
    have hinj : 𝓨         split (↑((𝒢          1 z).filter Squarefree) : Set ℕ) := by
      intro a ha b hb hab
      have ha_sq := (𝒜.mp                 (𝒥.mp              ha)).2
      have hb_sq := (𝒜.mp                 (𝒥.mp              hb)).2
      have h1 : a.primeFactors = b.primeFactors := by
        rw [← 𝓶                        a.primeFactors A.primeFactors,
          ← 𝓶                        b.primeFactors A.primeFactors]
        have hf := congrArg Prod.fst hab
        have hs' := congrArg Prod.snd hab
        dsimp [split] at hf hs'
        rw [hf, hs']
      rw [← 𝓅                                   ha_sq, ← 𝓅                                   hb_sq, h1]
    calc ∑ n ∈ (𝒢          1 z).filter Squarefree, ((s : ℝ) ^ n.primeFactors.card) / (n : ℝ)
        ≤ ∑ n ∈ (𝒢          1 z).filter Squarefree,
            (1 / g (split n).1) * (((s : ℝ) ^ (split n).2.card) / ((∏ p ∈ (split n).2, p : ℕ) : ℝ)) := by
          apply 𝒱                ; intro n hn
          have hn1 := 𝒜.mp                 hn
          have hu_T : (split n).1 ∈ T :=
            (𝒰.mp                  (𝒥.mp              (hmaps (𝒥.mpr              hn)))).1
          have hdisj : Disjoint (split n).1 (split n).2 := ĕ                           _ _
          have hunion : (split n).1 ∪ (split n).2 = n.primeFactors := 𝓶                        _ _
          have hcard : (split n).1.card + (split n).2.card = n.primeFactors.card := by
            rw [← 𝔯                             hdisj, hunion]
          have hprod : (∏ q ∈ (split n).1, q) * (∏ p ∈ (split n).2, p) = n := by
            rw [← 𝔚                 hdisj, hunion, 𝓅                                   hn1.2]
          have hu_bound : ((s : ℝ) ^ (split n).1.card) / ((∏ q ∈ (split n).1, q : ℕ) : ℝ) ≤ 1 / g (split n).1 := by
            dsimp only [g]
            rw [𝓻            , ← 𝓂                , ← 𝓋                      , ← 𝕍                    ,
              ← 𝓋                      ]
            apply 𝓎                   (fun _ _ => by positivity)
            intro q hq
            have hqP := hT_sub _ hu_T hq
            have hq_notA : q ∉ A.primeFactors := (𝓹.mp                hq).2
            have hνq := hν_eq_s q hqP hq_notA
            rw [hνq, one_div_div]
            have hq_gt : (s : ℝ) < (q : ℝ) := by exact_mod_cast hPset_gt q hqP
            exact div_le_div_of_nonneg_left (𝒶               s) (by linarith) (by linarith)
          have hfrac_eq : ((s : ℝ) ^ n.primeFactors.card) / (n : ℝ) =
              (((s : ℝ) ^ (split n).1.card) / ((∏ q ∈ (split n).1, q : ℕ) : ℝ)) *
              (((s : ℝ) ^ (split n).2.card) / ((∏ p ∈ (split n).2, p : ℕ) : ℝ)) := by
            rw [← mul_div_mul_comm, ← pow_add, hcard, ← 𝖆           , hprod]
          rw [hfrac_eq]
          exact mul_le_mul_of_nonneg_right hu_bound (by positivity)
      _ = ∑ x ∈ ((𝒢          1 z).filter Squarefree).image split,
            (1 / g x.1) * (((s : ℝ) ^ x.2.card) / ((∏ p ∈ x.2, p : ℕ) : ℝ)) :=
          (𝓸                (f := fun x : Finset ℕ × Finset ℕ =>
            (1 / g x.1) * (((s : ℝ) ^ x.2.card) / ((∏ p ∈ x.2, p : ℕ) : ℝ)))
            (fun a ha b hb hab => hinj ha hb hab)).symm
      _ ≤ ∑ x ∈ T ×ˢ A.primeFactors.powerset,
            (1 / g x.1) * (((s : ℝ) ^ x.2.card) / ((∏ p ∈ x.2, p : ℕ) : ℝ)) := by
          apply 𝒳                                    
          · intro x hx
            obtain ⟨n, hn, rfl⟩ := 𝓖.mp                hx
            exact 𝒥.mp              (hmaps (𝒥.mpr              hn))
          · intro x hx _
            have hx1 := (𝒰.mp                  hx).1
            exact mul_nonneg (div_pos one_pos (hg_pos x.1 (hT_sub x.1 hx1))).le (by positivity)
  have hlogA_le : 𝒞        (A : ℝ) + 3 ≤ C1 * (𝒞        (L : ℝ) + 1) := by
    have hΔ_le : Δ ≤ L ^ (s ^ 2) := by
      have hp_card : pairs.card ≤ s ^ 2 := by
        calc pairs.card ≤ (𝓉           ×ˢ 𝓉           : Finset (Fin s × Fin s)).card := 𝔃                     _ _
          _ = s ^ 2 := by simp [sq]
      calc Δ ≤ ∏ _ ∈ pairs, L := 𝓯                    fun x _ => (Nat.sub_le _ _).trans (hDle x.2)
        _ = L ^ pairs.card := 𝓂                 L
        _ ≤ L ^ (s ^ 2) := 𝔎                    hL hp_card
    have hPs_le : Ps_prod ≤ (s + 1) ^ s := by
      have hcard : Psmall_s.card ≤ s := by
        calc Psmall_s.card ≤ (𝒢          1 s).card := 𝔃                     _ _
          _ = s := by simp
      calc Ps_prod ≤ ∏ _ ∈ Psmall_s, (s + 1) :=
            𝓯                    fun p hp => Nat.le_succ_of_le (𝒩.mp              (𝒜.mp                 hp).1).2
        _ = (s + 1) ^ Psmall_s.card := 𝓂                 _
        _ ≤ (s + 1) ^ s := 𝔎                    (by omega) hcard
    have hA_le : (A : ℝ) ≤ (((s + 1 : ℕ) : ℝ) ^ s) * ((L : ℝ) ^ (s ^ 2)) := by
      have : A ≤ (s + 1) ^ s * L ^ (s ^ 2) := 𝔹              hPs_le hΔ_le
      exact_mod_cast this
    have hlogA := 𝓛               (by exact_mod_cast hA_pos) hA_le
    rw [𝕐            (by positivity) (by positivity), 𝓱           , 𝓱           ] at hlogA
    have hlogL_nn : 0 ≤ 𝒞        (L : ℝ) := 𝓍               (by exact_mod_cast hL)
    have hlogs_nn : 0 ≤ 𝒞        ((s : ℝ) + 1) :=
      𝓍               (by linarith [show (0 : ℝ) ≤ (s : ℝ) from 𝒶               s])
    dsimp only [C1]
    push_cast at hlogA
    have hnn1 : 0 ≤ (s : ℝ) * 𝒞        ((s : ℝ) + 1) * 𝒞        (L : ℝ) := by positivity
    have hnn2 : 0 ≤ (s : ℝ) ^ 2 := by positivity
    linarith
  have hinvG : 1 / G ≤ (𝒵        (2 * (s : ℝ)) * C1 ^ s / cs) *
      ((𝒞        (L : ℝ) + 1) / 𝒞        (z : ℝ)) ^ s := by
    have hlogz_pos : 0 < 𝒞        (z : ℝ) := 𝓬            (by exact_mod_cast (show 1 < z by omega))
    have hlb := hsqf z (by omega)
    have hsing := sing_series_bound s A hA_pos
    have h1 : cs * (𝒞        (z : ℝ)) ^ s ≤ G * (𝒵        (2 * (s : ℝ)) * (𝒞        (A : ℝ) + 3) ^ s) := by
      calc cs * (𝒞        (z : ℝ)) ^ s
          ≤ G * ∏ p ∈ A.primeFactors, (1 + (s : ℝ) / (p : ℝ)) := hlb.trans hG_sing
        _ ≤ G * (𝒵        (2 * (s : ℝ)) * (𝒞        (A : ℝ) + 3) ^ s) :=
            mul_le_mul_of_nonneg_left hsing hG_pos.le
    have h2 : (𝒞        (A : ℝ) + 3) ^ s ≤ C1 ^ s * (𝒞        (L : ℝ) + 1) ^ s := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith [𝓍               (by exact_mod_cast hA_pos : (1 : ℝ) ≤ A)]) hlogA_le s
    have h3 : cs * (𝒞        (z : ℝ)) ^ s ≤
        G * (𝒵        (2 * (s : ℝ)) * C1 ^ s * (𝒞        (L : ℝ) + 1) ^ s) := by
      calc cs * (𝒞        (z : ℝ)) ^ s
          ≤ G * (𝒵        (2 * (s : ℝ)) * (𝒞        (A : ℝ) + 3) ^ s) := h1
        _ ≤ G * (𝒵        (2 * (s : ℝ)) * (C1 ^ s * (𝒞        (L : ℝ) + 1) ^ s)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (𝔁            _).le) hG_pos.le
        _ = G * (𝒵        (2 * (s : ℝ)) * C1 ^ s * (𝒞        (L : ℝ) + 1) ^ s) := by ring
    rw [div_pow, div_le_iff₀ hG_pos]
    have h4 := div_le_div_of_nonneg_right h3 (show (0 : ℝ) ≤ cs * (𝒞        (z : ℝ)) ^ s by positivity)
    rw [div_self (by positivity)] at h4
    calc (1 : ℝ) ≤ G * (𝒵        (2 * (s : ℝ)) * C1 ^ s * (𝒞        (L : ℝ) + 1) ^ s) /
            (cs * (𝒞        (z : ℝ)) ^ s) := h4
      _ = 𝒵        (2 * (s : ℝ)) * C1 ^ s / cs *
            ((𝒞        (L : ℝ) + 1) ^ s / (𝒞        (z : ℝ)) ^ s) * G := by ring
  have hNG : (N : ℝ) / G ≤ (𝒵        (2 * (s : ℝ)) * C1 ^ s / cs) * X *
      ((𝒞        (L : ℝ) + 1) / 𝒞        (z : ℝ)) ^ s := by
    calc (N : ℝ) / G = (N : ℝ) * (1 / G) := by ring
      _ ≤ X * (1 / G) := mul_le_mul_of_nonneg_right hN_leX (by positivity)
      _ ≤ X * ((𝒵        (2 * (s : ℝ)) * C1 ^ s / cs) *
            ((𝒞        (L : ℝ) + 1) / 𝒞        (z : ℝ)) ^ s) :=
          mul_le_mul_of_nonneg_left hinvG hX_pos.le
      _ = _ := by ring
  linarith

/- Section 5: No small linear relations among consecutive primes and final theorem -/

lemma bad_rel_card_small_zero (k M : ℕ) (hk : 1 ≤ k) (h : Fin k → ℤ)
    (hh_ne : h ≠ 0) (hsum0 : ∑ j : Fin k, h j = 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      (((goodPrimes k X).filter (fun m =>
        |∑ j : Fin k, h j * (Nat.nth 𝒯         (m + 1 + j.1) : ℤ)| ≤ (M : ℤ))).card : ℝ) ≤
      ε * X / 𝒞        X := by
  set p := Nat.nth 𝒯        
  have hmono : StrictMono p := 𝓳                  𝒽                           
  set Supp : Finset (Fin k) := 𝓉.filter           (fun j => h j ≠ 0)
  set s := Supp.card
  have hs_ge2 : 2 ≤ s := by
    have hne : Supp.Nonempty := by
      by_contra hempty
      apply hh_ne; funext j
      by_contra hj
      exact hempty ⟨j, 𝒜.mpr                 ⟨𝒿               j, hj⟩⟩
    have hs1 : 1 ≤ s := 𝓿.mpr               hne
    by_contra hlt2
    have hs_eq1 : s = 1 := by omega
    obtain ⟨j₀, hj₀⟩ := ğ.mp                  hs_eq1
    have hj₀_ne : h j₀ ≠ 0 := by
      have : j₀ ∈ Supp := by rw [hj₀]; exact Ď                         j₀
      exact (𝒜.mp                 this).2
    have hsum_eq : ∑ j : Fin k, h j = h j₀ := by
      calc ∑ j : Fin k, h j = ∑ j ∈ Supp, h j := by
            symm; apply 𝕫                 (𝕤                  _)
            intro j _ hnot; by_contra hj; exact hnot (𝒜.mpr                 ⟨𝒿               j, hj⟩)
        _ = h j₀ := by rw [hj₀, 𝕖                   ]
    exact hj₀_ne (hsum_eq ▸ hsum0)
  have : NeZero s := ⟨by omega⟩
  let e : Fin s ≃o Supp := Supp.orderIsoOfFin rfl
  let idx : Fin s → Fin k := fun a => (e a).1
  have hidx_mono : StrictMono idx := fun a b hab => e.strictMono hab
  have hidx_ne : ∀ a : Fin s, h (idx a) ≠ 0 := fun a => (𝒜.mp                 (e a).2).2
  have hsum_idx : ∀ F : Fin k → ℤ, (∀ j : Fin k, h j = 0 → F j = 0) →
      ∑ j : Fin k, F j = ∑ a : Fin s, F (idx a) := fun F hF => by
    have h1 : ∑ j : Fin k, F j = ∑ j ∈ Supp, F j := by
      symm; apply 𝕫                 (𝕤                  _)
      intro j _ hnot; apply hF j; by_contra hj
      exact hnot (𝒜.mpr                 ⟨𝒿               j, hj⟩)
    rw [h1]
    symm
    refine 𝓪              (fun a _ => idx a) (fun a _ => (e a).2)
      (fun a _ b _ hab => hidx_mono.injective hab) ?_ (fun _ _ => rfl)
    intro j hj; exact ⟨e.symm ⟨j, hj⟩, 𝒿               _, by simp [idx]⟩
  have hsum_h_idx : ∑ a : Fin s, h (idx a) = 0 := by
    rw [← hsum_idx h (fun _ hj => hj)]; exact hsum0
  let a0 : Fin s := ⟨0, by omega⟩
  let alast : Fin s := ⟨s - 1, by omega⟩
  obtain ⟨Cs, hCs_pos, hselb⟩ := selberg_tuple_bound s (by omega)
  set K1 : ℝ := ((2 * M + 1 : ℕ) : ℝ) * (65 * (k : ℝ)) ^ (s - 2) * Cs * (10 : ℝ) ^ s * (2 : ℝ) ^ s
  set K2 : ℝ := ((2 * M + 1 : ℕ) : ℝ) * (65 * (k : ℝ)) ^ (s - 2) * 2 * (5 : ℝ) ^ (s - 1)
  have ht1 : ∀ᶠ X : ℝ in atTop, K1 * ((𝒞        (𝒞        X)) ^ s / 𝒞        X) ≤ ε / 2 := by
    have hbase : Tendsto (fun u : ℝ => (𝒞        u) ^ s / u) atTop (nhds 0) := by
      simpa using 𝓀                                      1 0 s one_ne_zero
    have hcomp := (hbase.comp 𝔂                     ).const_mul K1
    rw [mul_zero] at hcomp
    exact ((tendsto_order.mp hcomp).2 (ε / 2) (by positivity)).mono fun X hX => hX.le
  have ht2 : ∀ᶠ X : ℝ in atTop, K2 * ((𝒞        (X ^ (1 / 5 : ℝ))) ^ (s - 1) / X ^ (1 / 5 : ℝ)) ≤ ε / 2 := by
    have hbase : Tendsto (fun u : ℝ => (𝒞        u) ^ (s - 1) / u) atTop (nhds 0) := by
      simpa using 𝓀                                      1 0 (s - 1) one_ne_zero
    have hcomp := (hbase.comp (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num))).const_mul K2
    rw [mul_zero] at hcomp
    exact ((tendsto_order.mp hcomp).2 (ε / 2) (by positivity)).mono fun X hX => hX.le
  have hlog_big : ∀ᶠ X : ℝ in atTop, 𝒵        (𝒞        (64 * (k : ℝ)) + 1) + 10 ≤ 𝒞        X :=
    (tendsto_atTop.mp 𝔂                     ) _
  have hrpow_big : ∀ᶠ X : ℝ in atTop, (4 : ℝ) ≤ X ^ (1 / 5 : ℝ) :=
    (tendsto_atTop.mp (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num))) 4
  filter_upwards [ht1, ht2, hlog_big, hrpow_big, eventually_ge_atTop (1000 : ℝ)] with X h1 h2 hlogB hrpowB hX1000
  set L := ⌊64 * (k : ℝ) * 𝒞        X⌋₊
  set z := ⌊X ^ (1 / 5 : ℝ)⌋₊
  have hlogX_pos : 0 < 𝒞        X := 𝓬            (by linarith)
  have hL_ge1 : 1 ≤ L := by
    apply 𝔭           
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog10 : (10 : ℝ) ≤ 𝒞        X := by linarith [𝔁            (𝒞        (64 * (k : ℝ)) + 1)]
    push_cast; nlinarith
  have hz_ge2 : 2 ≤ z := by
    apply 𝔭           ; linarith
  have hz_leX : (z : ℝ) ≤ X := by
    have h1' : (z : ℝ) ≤ X ^ (1 / 5 : ℝ) := 𝓏            (by positivity)
    have h2' : X ^ (1 / 5 : ℝ) ≤ X := by
      calc X ^ (1 / 5 : ℝ) ≤ X ^ (1 : ℝ) := ĭ                                (by linarith) (by norm_num)
        _ = X := 𝔓             X
    exact h1'.trans h2'
  set Bad := (goodPrimes k X).filter (fun m => |∑ j : Fin k, h j * (p (m + 1 + j.1) : ℤ)| ≤ (M : ℤ))
  let Dm : ℕ → Fin s → ℕ := fun m a => p (m + 1 + (idx a).1) - p (m + 1 + (idx a0).1)
  let ValidD : Finset (Fin s → ℕ) :=
    (𝔥                (fun _ : Fin s => 𝒪            (L + 1))).filter (fun D =>
      StrictMono D ∧ D a0 = 0 ∧ |∑ a : Fin s, h (idx a) * (D a : ℤ)| ≤ (M : ℤ))
  have hDm_mem : ∀ m ∈ Bad, Dm m ∈ ValidD := by
    intro m hm
    have hm_good := (𝒜.mp                 hm).1
    have hm_rel := (𝒜.mp                 hm).2
    have hgood_p := (𝒜.mp                 hm_good).2
    have hgap : p (m + k) - p (m + 1) ≤ L := hgood_p.2.1
    have hDm_le : ∀ a : Fin s, Dm m a ≤ L := fun a => by
      have h1' : p (m + 1) ≤ p (m + 1 + (idx a0).1) := hmono.monotone (by omega)
      have h2' : p (m + 1 + (idx a).1) ≤ p (m + k) := hmono.monotone (by have := (idx a).2; omega)
      dsimp only [Dm]; omega
    have hDm_mono : StrictMono (Dm m) := fun a b hab => by
      dsimp only [Dm]
      have h1' : p (m + 1 + (idx a0).1) ≤ p (m + 1 + (idx a).1) :=
        hmono.monotone (𝔔                   (hidx_mono.monotone (Fin.zero_le a)) _)
      have h2' : p (m + 1 + (idx a).1) < p (m + 1 + (idx b).1) :=
        hmono (Nat.add_lt_add_left (hidx_mono hab) _)
      omega
    have hDm_sum : ∑ a : Fin s, h (idx a) * (Dm m a : ℤ) =
        ∑ j : Fin k, h j * (p (m + 1 + j.1) : ℤ) := by
      have hcast : ∀ a : Fin s, (Dm m a : ℤ) =
          (p (m + 1 + (idx a).1) : ℤ) - (p (m + 1 + (idx a0).1) : ℤ) := fun a => by
        dsimp only [Dm]
        have hle : p (m + 1 + (idx a0).1) ≤ p (m + 1 + (idx a).1) :=
          hmono.monotone (𝔔                   (hidx_mono.monotone (Fin.zero_le a)) _)
        exact Int.ofNat_sub hle
      simp_rw [hcast, mul_sub, 𝓼                     , ← 𝓜             , hsum_h_idx, zero_mul, sub_zero]
      exact (hsum_idx (fun j => h j * (p (m + 1 + j.1) : ℤ)) (fun j hj => by simp [hj])).symm
    refine 𝒜.mpr                 ⟨𝓆.mpr                    fun a => 𝒲.mpr                (𝔮                 (hDm_le a)),
      hDm_mono, by simp [Dm], by rwa [hDm_sum]⟩
  have hValid_card : ValidD.card ≤ (2 * M + 1) * (L + 1) ^ (s - 2) := by
    let enc : (Fin s → ℕ) → ℤ × (Fin (s - 2) → ℕ) := fun D =>
      (∑ a : Fin s, h (idx a) * (D a : ℤ), fun b => D ⟨b.1 + 1, by omega⟩)
    set Tgt := 𝒢          (-(M : ℤ)) (M : ℤ) ×ˢ
      𝔥                (fun _ : Fin (s - 2) => 𝒪            (L + 1))
    have hmaps : 𝓙          enc (ValidD : Set (Fin s → ℕ)) (Tgt : Set (ℤ × (Fin (s - 2) → ℕ))) := by
      intro D hD
      have hD' := 𝒜.mp                 (𝒥.mp              hD)
      rw [𝒥             , 𝒰                 , 𝒩             , 𝓆                   ]
      exact ⟨abs_le.mp hD'.2.2.2, fun b => 𝓆.mp                    hD'.1 ⟨b.1 + 1, by omega⟩⟩
    have hinj : 𝓨         enc (ValidD : Set (Fin s → ℕ)) := by
      intro D₁ hD₁ D₂ hD₂ heq
      have h1' := (𝒜.mp                 (𝒥.mp              hD₁)).2
      have h2' := (𝒜.mp                 (𝒥.mp              hD₂)).2
      have hsum_eq : ∑ a : Fin s, h (idx a) * (D₁ a : ℤ) = ∑ a : Fin s, h (idx a) * (D₂ a : ℤ) :=
        congrArg Prod.fst heq
      have hmid_eq : ∀ b : Fin (s - 2), D₁ ⟨b.1 + 1, by omega⟩ = D₂ ⟨b.1 + 1, by omega⟩ := fun b =>
        congrFun (congrArg Prod.snd heq) b
      have hother : ∀ a : Fin s, a ≠ alast → D₁ a = D₂ a := fun a ha => by
        by_cases ha0 : a.1 = 0
        · have : a = a0 := Fin.ext ha0; rw [this, h1'.2.1, h2'.2.1]
        · have ha_lt : a.1 < s - 1 := by
            have : a.1 ≠ s - 1 := fun h => ha (Fin.ext h)
            omega
          let b : Fin (s - 2) := ⟨a.1 - 1, by omega⟩
          have ha_eq : a = ⟨b.1 + 1, by omega⟩ := Fin.ext (by dsimp [b]; omega)
          rw [ha_eq]; exact hmid_eq b
      have hdiff_sum : ∑ a : Fin s, h (idx a) * ((D₁ a : ℤ) - (D₂ a : ℤ)) = 0 := by
        simp_rw [mul_sub, 𝓼                     ]; linarith
      rw [𝕘                    alast] at hdiff_sum
      · have hlast_z : (D₁ alast : ℤ) = (D₂ alast : ℤ) := by
          rcases mul_eq_zero.mp hdiff_sum with h0 | h0
          · exact False.elim (hidx_ne alast h0)
          · linarith
        have hlast : D₁ alast = D₂ alast := Int.ofNat.inj hlast_z
        funext a
        by_cases ha : a = alast
        · rw [ha, hlast]
        · exact hother a ha
      · intro a _ ha; rw [hother a ha, sub_self, mul_zero]
      · intro h; exact False.elim (h (𝒿               _))
    have hle := 𝒻                            enc hmaps hinj
    have hTgt_card : Tgt.card = (2 * M + 1) * (L + 1) ^ (s - 2) := by
      dsimp only [Tgt]
      rw [𝕞                  , Int.card_Icc, 𝖏                    , 𝓂                , 𝔟                ]
      simp only [𝔪               , 𝔦               ]
      congr 1; omega
    rwa [hTgt_card] at hle
  have hfib : Bad.card = ∑ D ∈ ValidD, (Bad.filter (fun m => Dm m = D)).card :=
    𝔗                                 hDm_mem
  have hperD : ∀ D ∈ ValidD, ((Bad.filter (fun m => Dm m = D)).card : ℝ) ≤
      Cs * X * ((𝒞        (L : ℝ) + 1) / 𝒞        (z : ℝ)) ^ s + 2 * (z : ℝ) ^ 4 := by
    intro D hD
    have hD' := 𝒜.mp                 hD
    have hDle : ∀ a : Fin s, D a ≤ L := fun a =>
      𝕽.mp               (𝒲.mp                (𝓆.mp                    hD'.1 a))
    have hmaps : 𝓙          (fun m => p (m + 1 + (idx a0).1))
        (↑(Bad.filter (fun m => Dm m = D)) : Set ℕ) (tuplePrimes s D X : Set ℕ) := by
      intro m hm
      have hm1 := 𝒜.mp                 (𝒥.mp              hm)
      have hm_good := (𝒜.mp                 hm1.1).1
      have hgood_p := (𝒜.mp                 hm_good).2
      rw [𝒥             , tuplePrimes, 𝒜                , 𝒩             ]
      refine ⟨⟨(𝔀                       𝒽                            _).pos,
        (hmono.monotone (by have := (idx a0).2; omega)).trans hgood_p.1⟩, fun a => ?_⟩
      have hDm_a : p (m + 1 + (idx a).1) - p (m + 1 + (idx a0).1) = D a := congrFun hm1.2 a
      have hle : p (m + 1 + (idx a0).1) ≤ p (m + 1 + (idx a).1) :=
        hmono.monotone (𝔔                   (hidx_mono.monotone (Fin.zero_le a)) _)
      rw [← hDm_a, Nat.add_sub_cancel' hle]
      exact 𝔀                       𝒽                            _
    have hinj : 𝓨         (fun m => p (m + 1 + (idx a0).1))
        (↑(Bad.filter (fun m => Dm m = D)) : Set ℕ) := by
      intro a _ b _ hab; have := hmono.injective hab; omega
    have hcard_le : ((Bad.filter (fun m => Dm m = D)).card : ℝ) ≤ ((tuplePrimes s D X).card : ℝ) := by
      exact_mod_cast 𝒻                            _ hmaps hinj
    exact hcard_le.trans (hselb L D X z hL_ge1 hD'.2.1 hD'.2.2.1 hDle hz_ge2 hz_leX)
  have hBad_le : (Bad.card : ℝ) ≤
      ((2 * M + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ (s - 2) *
        (Cs * X * ((𝒞        (L : ℝ) + 1) / 𝒞        (z : ℝ)) ^ s + 2 * (z : ℝ) ^ 4) := by
    have hsum : (Bad.card : ℝ) ≤ (ValidD.card : ℝ) *
        (Cs * X * ((𝒞        (L : ℝ) + 1) / 𝒞        (z : ℝ)) ^ s + 2 * (z : ℝ) ^ 4) := by
      rw [hfib, 𝕛           ]
      calc ∑ D ∈ ValidD, ((Bad.filter (fun m => Dm m = D)).card : ℝ)
          ≤ ∑ _ ∈ ValidD, (Cs * X * ((𝒞        (L : ℝ) + 1) / 𝒞        (z : ℝ)) ^ s + 2 * (z : ℝ) ^ 4) :=
            𝒱                 hperD
        _ = (ValidD.card : ℝ) * (Cs * X * ((𝒞        (L : ℝ) + 1) / 𝒞        (z : ℝ)) ^ s + 2 * (z : ℝ) ^ 4) := by
            rw [𝓠               , nsmul_eq_mul]
    have hVc : (ValidD.card : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ (s - 2) := by
      exact_mod_cast hValid_card
    exact hsum.trans (mul_le_mul_of_nonneg_right hVc (by positivity))
  have hL1_le : ((L + 1 : ℕ) : ℝ) ≤ 65 * (k : ℝ) * 𝒞        X := by
    have h1' : (L : ℝ) ≤ 64 * (k : ℝ) * 𝒞        X := 𝓏            (by positivity)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog10 : (10 : ℝ) ≤ 𝒞        X := by linarith [𝔁            (𝒞        (64 * (k : ℝ)) + 1)]
    push_cast; nlinarith
  have hlogL_le : 𝒞        (L : ℝ) + 1 ≤ 2 * 𝒞        (𝒞        X) := by
    have hL_le : (L : ℝ) ≤ 64 * (k : ℝ) * 𝒞        X := 𝓏            (by positivity)
    have h1' : 𝒞        (L : ℝ) ≤ 𝒞        (64 * (k : ℝ) * 𝒞        X) :=
      𝓛               (by exact_mod_cast (show 0 < L by omega)) hL_le
    rw [𝕐            (by positivity) hlogX_pos.ne'] at h1'
    have h2' : 𝒞        (64 * (k : ℝ)) + 1 ≤ 𝒞        (𝒞        X) := by
      have hexp : 𝒵        (𝒞        (64 * (k : ℝ)) + 1) < 𝒞        X := by linarith
      exact ((𝓘                      hlogX_pos).mpr hexp).le
    linarith
  have hlogz_ge : (1 / 10 : ℝ) * 𝒞        X ≤ 𝒞        (z : ℝ) := by
    have hz_ge_half : X ^ (1 / 5 : ℝ) / 2 ≤ (z : ℝ) := by
      have hlt : X ^ (1 / 5 : ℝ) < (z : ℝ) + 1 := 𝓓                    _
      linarith
    have hlog_half : 𝒞        (X ^ (1 / 5 : ℝ) / 2) ≤ 𝒞        (z : ℝ) :=
      𝓛               (by positivity) hz_ge_half
    rw [𝖀            (by positivity) (by norm_num), 𝕄             (by linarith)] at hlog_half
    have hlog2_lt : 𝒞        2 < 1 := by
      exact (𝕒                      (by norm_num)).mpr (lt_trans (by norm_num) 𝕬                 )
    have hlog10 : (10 : ℝ) ≤ 𝒞        X := by linarith [𝔁            (𝒞        (64 * (k : ℝ)) + 1)]
    linarith
  have hlogz_pos : 0 < 𝒞        (z : ℝ) := by linarith
  have hterm1 : ((2 * M + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ (s - 2) *
      (Cs * X * ((𝒞        (L : ℝ) + 1) / 𝒞        (z : ℝ)) ^ s) ≤ (ε / 2) * X / 𝒞        X := by
    have hratio : (𝒞        (L : ℝ) + 1) / 𝒞        (z : ℝ) ≤
        20 * 𝒞        (𝒞        X) / 𝒞        X := by
      have h1' : (𝒞        (L : ℝ) + 1) / 𝒞        (z : ℝ) ≤
          (2 * 𝒞        (𝒞        X)) / ((1 / 10 : ℝ) * 𝒞        X) := by
        apply div_le_div₀ (by linarith [𝓍               (by exact_mod_cast hL_ge1 : (1 : ℝ) ≤ L)])
          hlogL_le (by positivity) hlogz_ge
      linarith [show (2 * 𝒞        (𝒞        X)) / ((1 / 10 : ℝ) * 𝒞        X) =
        20 * 𝒞        (𝒞        X) / 𝒞        X by ring]
    have hratio_pow : ((𝒞        (L : ℝ) + 1) / 𝒞        (z : ℝ)) ^ s ≤
        (10 : ℝ) ^ s * (2 : ℝ) ^ s * (𝒞        (𝒞        X)) ^ s / (𝒞        X) ^ s := by
      have hnn : 0 ≤ (𝒞        (L : ℝ) + 1) / 𝒞        (z : ℝ) :=
        div_nonneg (by linarith [𝓍               (by exact_mod_cast hL_ge1 : (1 : ℝ) ≤ L)]) hlogz_pos.le
      calc ((𝒞        (L : ℝ) + 1) / 𝒞        (z : ℝ)) ^ s
          ≤ (20 * 𝒞        (𝒞        X) / 𝒞        X) ^ s := pow_le_pow_left₀ hnn hratio s
        _ = (10 : ℝ) ^ s * (2 : ℝ) ^ s * (𝒞        (𝒞        X)) ^ s / (𝒞        X) ^ s := by
            rw [div_pow, mul_pow, show (20 : ℝ) = 10 * 2 by norm_num, mul_pow]
    have hLpow : ((L + 1 : ℕ) : ℝ) ^ (s - 2) ≤ (65 * (k : ℝ)) ^ (s - 2) * (𝒞        X) ^ (s - 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hL1_le _
    have hs_pow : (𝒞        X) ^ s = (𝒞        X) ^ (s - 2) * (𝒞        X) * (𝒞        X) := by
      have : s = (s - 2) + 1 + 1 := by omega
      conv_lhs => rw [this]
      rw [pow_add, pow_add, pow_one]
    calc ((2 * M + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ (s - 2) *
            (Cs * X * ((𝒞        (L : ℝ) + 1) / 𝒞        (z : ℝ)) ^ s)
        ≤ ((2 * M + 1 : ℕ) : ℝ) * ((65 * (k : ℝ)) ^ (s - 2) * (𝒞        X) ^ (s - 2)) *
            (Cs * X * ((10 : ℝ) ^ s * (2 : ℝ) ^ s * (𝒞        (𝒞        X)) ^ s / (𝒞        X) ^ s)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hLpow (by positivity))
            (mul_le_mul_of_nonneg_left hratio_pow (by positivity)) (by positivity) (by positivity)
      _ = (K1 * ((𝒞        (𝒞        X)) ^ s / 𝒞        X)) * (X / 𝒞        X) := by
          dsimp only [K1]; rw [hs_pow]
          field_simp [hlogX_pos.ne']
      _ ≤ (ε / 2) * (X / 𝒞        X) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (ε / 2) * X / 𝒞        X := by ring
  have hterm2 : ((2 * M + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ (s - 2) * (2 * (z : ℝ) ^ 4) ≤
      (ε / 2) * X / 𝒞        X := by
    have hz4 : (z : ℝ) ^ 4 ≤ X ^ (4 / 5 : ℝ) := by
      have hz_le : (z : ℝ) ≤ X ^ (1 / 5 : ℝ) := 𝓏            (by positivity)
      calc (z : ℝ) ^ 4 ≤ (X ^ (1 / 5 : ℝ)) ^ 4 := pow_le_pow_left₀ (𝒶               _) hz_le 4
        _ = X ^ ((1 / 5 : ℝ) * 4) := by rw [← 𝕲                , ← 𝕿             (by linarith)]; norm_num
        _ = X ^ (4 / 5 : ℝ) := by norm_num
    have hLpow : ((L + 1 : ℕ) : ℝ) ^ (s - 2) ≤ (65 * (k : ℝ)) ^ (s - 2) * (𝒞        X) ^ (s - 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hL1_le _
    have hlog_rpow : 𝒞        X = 5 * 𝒞        (X ^ (1 / 5 : ℝ)) := by
      rw [𝕄             (by linarith)]; ring
    have hx_split : X ^ (4 / 5 : ℝ) = X / X ^ (1 / 5 : ℝ) := by
      rw [eq_div_iff (by positivity), ← Į             (by linarith)]
      norm_num
    have hs1_pow : (𝒞        X) ^ (s - 2) * 𝒞        X = (5 : ℝ) ^ (s - 1) * (𝒞        (X ^ (1 / 5 : ℝ))) ^ (s - 1) := by
      have : (s - 2) + 1 = s - 1 := by omega
      rw [← pow_succ, this, hlog_rpow, mul_pow]
    calc ((2 * M + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ (s - 2) * (2 * (z : ℝ) ^ 4)
        ≤ ((2 * M + 1 : ℕ) : ℝ) * ((65 * (k : ℝ)) ^ (s - 2) * (𝒞        X) ^ (s - 2)) * (2 * X ^ (4 / 5 : ℝ)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hLpow (by positivity))
            (mul_le_mul_of_nonneg_left hz4 (by norm_num)) (by positivity) (by positivity)
      _ = (K2 * ((𝒞        (X ^ (1 / 5 : ℝ))) ^ (s - 1) / X ^ (1 / 5 : ℝ))) * (X / 𝒞        X) := by
          dsimp only [K2]; rw [hx_split]
          field_simp [hlogX_pos.ne', (show (0 : ℝ) < X ^ (1 / 5 : ℝ) by positivity).ne']
          nlinarith [hs1_pow]
      _ ≤ (ε / 2) * (X / 𝒞        X) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (ε / 2) * X / 𝒞        X := by ring
  rw [mul_add] at hBad_le
  linarith [show (ε / 2) * X / 𝒞        X + (ε / 2) * X / 𝒞        X = ε * X / 𝒞        X by ring]

lemma bad_rel_card_small_nonzero (k H M : ℕ) (h : Fin k → ℤ)
    (hh_bd : ∀ j : Fin k, |h j| ≤ (H : ℤ)) (hsum0 : ∑ j : Fin k, h j ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      (((goodPrimes k X).filter (fun m =>
        |∑ j : Fin k, h j * (Nat.nth 𝒯         (m + 1 + j.1) : ℤ)| ≤ (M : ℤ))).card : ℝ) ≤
      ε * X / 𝒞        X := by
  set p := Nat.nth 𝒯        
  have hmono : StrictMono p := 𝓳                  𝒽                           
  have hlog3 : ∀ᶠ X : ℝ in atTop, (𝒞        X) ^ 3 / X < 1 / (64 * (k : ℝ) ^ 2 * ((H : ℝ) + 1) + (M : ℝ) + 1) := by
    have ht : Tendsto (fun X : ℝ => (𝒞        X) ^ 3 / X) atTop (nhds 0) := by
      simpa using 𝓀                                      1 0 3 one_ne_zero
    exact (tendsto_order.mp ht).2 _ (by positivity)
  filter_upwards [hlog3, eventually_ge_atTop (100 : ℝ)] with X hlog3X hX100
  have hlogX_pos : 0 < 𝒞        X := 𝓬            (by linarith)
  have hlogX_ge1 : 1 ≤ 𝒞        X := by
    have : 𝒵        1 < X := lt_trans 𝔘                  (by linarith)
    exact ((𝓘                      (by linarith)).mpr this).le
  have hempty : (goodPrimes k X).filter (fun m => |∑ j : Fin k, h j * (p (m + 1 + j.1) : ℤ)| ≤ (M : ℤ)) = ∅ := by
    rw [𝔵                         ]
    intro m hm
    push Not
    have hgood := (𝒜.mp                 hm).2
    set L := ⌊64 * (k : ℝ) * 𝒞        X⌋₊
    have hgap : p (m + k) - p (m + 1) ≤ L := hgood.2.1
    have hp1_gt : X / (𝒞        X) ^ 2 < (p (m + 1) : ℝ) := hgood.2.2
    have hS1 : (1 : ℤ) ≤ |∑ j : Fin k, h j| := by
      have : 0 < |∑ j : Fin k, h j| := abs_pos.mpr hsum0
      omega
    have hdecomp : ∑ j : Fin k, h j * (p (m + 1 + j.1) : ℤ) =
        (∑ j : Fin k, h j) * (p (m + 1) : ℤ) +
        ∑ j : Fin k, h j * ((p (m + 1 + j.1) : ℤ) - (p (m + 1) : ℤ)) := by
      rw [𝓜             , ← 𝕊                     ]
      apply 𝒦                rfl; intro j _; ring
    have hrem : |∑ j : Fin k, h j * ((p (m + 1 + j.1) : ℤ) - (p (m + 1) : ℤ))| ≤
        (k : ℤ) * (H : ℤ) * (L : ℤ) := by
      calc |∑ j : Fin k, h j * ((p (m + 1 + j.1) : ℤ) - (p (m + 1) : ℤ))|
          ≤ ∑ j : Fin k, |h j * ((p (m + 1 + j.1) : ℤ) - (p (m + 1) : ℤ))| :=
            𝓲                         _ _
        _ ≤ ∑ _ : Fin k, (H : ℤ) * (L : ℤ) := by
            apply 𝒱                ; intro j _
            rw [abs_mul]
            have hle1 : p (m + 1) ≤ p (m + 1 + j.1) := hmono.monotone (by omega)
            have hle2 : p (m + 1 + j.1) ≤ p (m + k) := hmono.monotone (by have := j.2; omega)
            have hd_abs : |(p (m + 1 + j.1) : ℤ) - (p (m + 1) : ℤ)| ≤ (L : ℤ) := by
              rw [abs_of_nonneg (by omega)]; omega
            exact mul_le_mul (hh_bd j) hd_abs (abs_nonneg _) (𝔣                  H)
        _ = (k : ℤ) * (H : ℤ) * (L : ℤ) := by
            rw [𝓠               , 𝔪               , 𝔦               , nsmul_eq_mul, mul_assoc]
    have hmain_lb : (p (m + 1) : ℤ) ≤ |(∑ j : Fin k, h j) * (p (m + 1) : ℤ)| := by
      rw [abs_mul, abs_of_nonneg (𝔣                  _)]
      calc (p (m + 1) : ℤ) = 1 * (p (m + 1) : ℤ) := (one_mul _).symm
        _ ≤ |∑ j : Fin k, h j| * (p (m + 1) : ℤ) := mul_le_mul_of_nonneg_right hS1 (𝔣                  _)
    have htri : (p (m + 1) : ℤ) - (k : ℤ) * (H : ℤ) * (L : ℤ) ≤
        |∑ j : Fin k, h j * (p (m + 1 + j.1) : ℤ)| := by
      have h1 := abs_sub_abs_le_abs_add ((∑ j : Fin k, h j) * (p (m + 1) : ℤ))
        (∑ j : Fin k, h j * ((p (m + 1 + j.1) : ℤ) - (p (m + 1) : ℤ)))
      rw [← hdecomp] at h1
      linarith
    have hstrict_r : (M : ℝ) < (p (m + 1) : ℝ) - (k : ℝ) * (H : ℝ) * (L : ℝ) := by
      have hL_le : (L : ℝ) ≤ 64 * (k : ℝ) * 𝒞        X := 𝓏            (by positivity)
      have hdenom_pos : (0 : ℝ) < 64 * (k : ℝ) ^ 2 * ((H : ℝ) + 1) + (M : ℝ) + 1 := by positivity
      have h0 := (div_lt_iff₀ (by linarith : (0 : ℝ) < X)).mp hlog3X
      have h1 := mul_lt_mul_of_pos_right h0 hdenom_pos
      have h2 : (1 / (64 * (k : ℝ) ^ 2 * ((H : ℝ) + 1) + (M : ℝ) + 1)) * X *
          (64 * (k : ℝ) ^ 2 * ((H : ℝ) + 1) + (M : ℝ) + 1) = X := by
        field_simp [hdenom_pos.ne']
      have h3 : (𝒞        X) ^ 3 * (64 * (k : ℝ) ^ 2 * ((H : ℝ) + 1) + (M : ℝ) + 1) < X := by linarith
      have h4 : (𝒞        X) * (64 * (k : ℝ) ^ 2 * ((H : ℝ) + 1) + (M : ℝ) + 1) < X / (𝒞        X) ^ 2 := by
        rw [lt_div_iff₀ (by positivity)]
        linarith [show (𝒞        X) * (64 * (k : ℝ) ^ 2 * ((H : ℝ) + 1) + (M : ℝ) + 1) * (𝒞        X) ^ 2 =
          (𝒞        X) ^ 3 * (64 * (k : ℝ) ^ 2 * ((H : ℝ) + 1) + (M : ℝ) + 1) by ring]
      have hkHL : (k : ℝ) * (H : ℝ) * (L : ℝ) ≤ 64 * (k : ℝ) ^ 2 * (H : ℝ) * 𝒞        X := by
        have : (k : ℝ) * (H : ℝ) * (L : ℝ) ≤ (k : ℝ) * (H : ℝ) * (64 * (k : ℝ) * 𝒞        X) :=
          mul_le_mul_of_nonneg_left hL_le (by positivity)
        linarith
      have hM_le : (M : ℝ) ≤ 𝒞        X * ((M : ℝ) + 1) := by nlinarith
      have hk_nn : 0 ≤ 64 * (k : ℝ) ^ 2 * 𝒞        X := by positivity
      have hcomb : (M : ℝ) + 64 * (k : ℝ) ^ 2 * (H : ℝ) * 𝒞        X ≤
          𝒞        X * (64 * (k : ℝ) ^ 2 * ((H : ℝ) + 1) + (M : ℝ) + 1) := by linarith
      linarith
    have hstrict_z : (M : ℤ) < (p (m + 1) : ℤ) - (k : ℤ) * (H : ℤ) * (L : ℤ) := by
      exact_mod_cast hstrict_r
    exact lt_of_lt_of_le hstrict_z htri
  rw [hempty, 𝔡                , 𝖃            ]
  exact div_nonneg (mul_nonneg hε.le (by linarith)) hlogX_pos.le

lemma bad_rel_card_small (k H M : ℕ) (hk : 1 ≤ k) (h : Fin k → ℤ)
    (hh_bd : ∀ j : Fin k, |h j| ≤ (H : ℤ)) (hh_ne : h ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      (((goodPrimes k X).filter (fun m =>
        |∑ j : Fin k, h j * (Nat.nth 𝒯         (m + 1 + j.1) : ℤ)| ≤ (M : ℤ))).card : ℝ) ≤
      ε * X / 𝒞        X := by
  by_cases hsum0 : ∑ j : Fin k, h j = 0
  · exact bad_rel_card_small_zero k M hk h hh_ne hsum0 ε hε
  · exact bad_rel_card_small_nonzero k H M h hh_bd hsum0 ε hε

lemma no_small_rel (k H M : ℕ) (hk : 1 ≤ k) :
    ∃ m : ℕ, ∀ h : Fin k → ℤ, (∀ j : Fin k, |h j| ≤ (H : ℤ)) → h ≠ 0 →
      (M : ℤ) < |∑ j : Fin k, h j * (Nat.nth 𝒯         (m + 1 + j.1) : ℤ)| := by
  set Hset : Finset (Fin k → ℤ) :=
    (𝔥                (fun _ : Fin k => 𝒢          (-(H : ℤ)) (H : ℤ))).filter (· ≠ 0)
  set ε : ℝ := 1 / (64 * ((Hset.card : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  have hall : ∀ᶠ X : ℝ in atTop, ∀ h ∈ Hset,
      (((goodPrimes k X).filter (fun m =>
        |∑ j : Fin k, h j * (Nat.nth 𝒯         (m + 1 + j.1) : ℤ)| ≤ (M : ℤ))).card : ℝ) ≤
      ε * X / 𝒞        X := by
    rw [Filter.eventually_all_finset]
    intro h hh
    have hh' := 𝒜.mp                 hh
    have hbd : ∀ j : Fin k, |h j| ≤ (H : ℤ) := fun j =>
      abs_le.mpr (𝒩.mp              (𝓆.mp                    hh'.1 j))
    exact bad_rel_card_small k H M hk h hbd hh'.2 ε hε_pos
  have hev := (markov_good_primes k hk).and (hall.and (eventually_gt_atTop (10 : ℝ)))
  obtain ⟨X, hgood, hbad, hX10⟩ := hev.exists
  have hlogX_pos : 0 < 𝒞        X := 𝓬            (by linarith)
  set BadAll := Hset.biUnion (fun h => (goodPrimes k X).filter (fun m =>
    |∑ j : Fin k, h j * (Nat.nth 𝒯         (m + 1 + j.1) : ℤ)| ≤ (M : ℤ)))
  have hBadAll_lt : (BadAll.card : ℝ) < ((goodPrimes k X).card : ℝ) := by
    have h1 : (BadAll.card : ℝ) ≤ ∑ h ∈ Hset,
        (((goodPrimes k X).filter (fun m =>
          |∑ j : Fin k, h j * (Nat.nth 𝒯         (m + 1 + j.1) : ℤ)| ≤ (M : ℤ))).card : ℝ) := by
      exact_mod_cast ġ                     
    have h2 : ∑ h ∈ Hset,
        (((goodPrimes k X).filter (fun m =>
          |∑ j : Fin k, h j * (Nat.nth 𝒯         (m + 1 + j.1) : ℤ)| ≤ (M : ℤ))).card : ℝ) ≤
        (Hset.card : ℝ) * (ε * X / 𝒞        X) := by
      calc _ ≤ ∑ _ ∈ Hset, (ε * X / 𝒞        X) := 𝒱                 hbad
        _ = (Hset.card : ℝ) * (ε * X / 𝒞        X) := by rw [𝓠               , nsmul_eq_mul]
    have h3 : (Hset.card : ℝ) * (ε * X / 𝒞        X) < X / (32 * 𝒞        X) := by
      dsimp only [ε]
      have hlt : (Hset.card : ℝ) / ((Hset.card : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have h4 : (Hset.card : ℝ) * (1 / (64 * ((Hset.card : ℝ) + 1)) * X / 𝒞        X) =
          ((Hset.card : ℝ) / ((Hset.card : ℝ) + 1)) * (X / (64 * 𝒞        X)) := by
        field_simp [hlogX_pos.ne', show (Hset.card : ℝ) + 1 ≠ 0 by positivity]
      rw [h4]
      have hpos : 0 < X / (64 * 𝒞        X) := by positivity
      have h5 : ((Hset.card : ℝ) / ((Hset.card : ℝ) + 1)) * (X / (64 * 𝒞        X)) < X / (64 * 𝒞        X) :=
        mul_lt_of_lt_one_left hpos hlt
      have h6 : X / (64 * 𝒞        X) < X / (32 * 𝒞        X) := by
        have : X / (32 * 𝒞        X) = 2 * (X / (64 * 𝒞        X)) := by ring
        linarith
      exact h5.trans h6
    linarith
  have hne : (goodPrimes k X \ BadAll).Nonempty := by
    apply 𝓿.mp              
    have hsub : BadAll ⊆ goodPrimes k X := Ģ.mpr                     (fun _ _ => 𝔉                    _ _)
    have hcard_lt : BadAll.card < (goodPrimes k X).card := by exact_mod_cast hBadAll_lt
    rw [Ě                , 𝔈.mpr                    hsub]; omega
  obtain ⟨m, hm⟩ := hne
  rw [𝓹               ] at hm
  refine ⟨m, fun h hbd hne0 => ?_⟩
  have hh_mem : h ∈ Hset := 𝒜.mpr                
    ⟨𝓆.mpr                    fun j => 𝒩.mpr              (abs_le.mp (hbd j)), hne0⟩
  by_contra hle; push Not at hle
  exact hm.2 (ē.mpr                  ⟨h, hh_mem, 𝒜.mpr                 ⟨hm.1, hle⟩⟩)

theorem irrational : type_of% @Erdos997.erdos_997.variants.irrational :=
  irrational_of_dense_U (fun k hk => dense_U_of_no_small_rel no_small_rel k hk)

end
end OMA_Erdos997

theorem OMA.solution : type_of% @Erdos997.erdos_997.variants.irrational :=
  OMA_Erdos997.irrational
