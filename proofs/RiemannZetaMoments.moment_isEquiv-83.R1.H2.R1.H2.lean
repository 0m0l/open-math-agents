import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_83_R1_H2_R1
import Mathlib
open ArithmeticFunction renaming sigma → 𝓻,sigma_apply → 𝔳
open Complex renaming Gamma → 𝒞,GammaSeq → 𝒦,digamma → 𝒰,exp → 𝒻,continuous_re → 𝓀,cpow_def_of_ne_zero → 𝓃,Gamma_ne_zero_of_re_pos → 𝓅,natCast_re → 𝓊,zero_re → 𝓏,add_re → 𝓐,ofReal_im → 𝓑,norm_real → 𝓒,GammaIntegral_convergent → 𝓔,star_def → 𝓗,re → 𝓥,mul_re → 𝓦,ofReal_log → 𝓧,ofReal_re → 𝓭,I_re → 𝓱,I_im → 𝓲,div_ofNat_re → 𝓵,digamma_def → 𝓸,differentiableAt_Gamma → 𝓿,GammaSeq_tendsto_Gamma → 𝔀,exp_add → 𝔃,one_re → 𝔇,norm_I → 𝔈,neg_re → 𝔉,reCLM → 𝔑,ofReal_natCast → 𝔔,continuous_im → 𝔗,normSq_apply → 𝔙,conj_ofReal → 𝔣,sub_re → 𝔭,mul_im → 𝔮,add_im → 𝔯,I_sq → 𝔸,log → 𝔾,re_sum → 𝕗,reCLM_apply → 𝕘,ofReal_mul → 𝕙,ofReal_exp → 𝕚,ofReal_cpow → 𝕛,norm_exp → 𝕜,norm_cpow_eq_rpow_re_of_pos → 𝕝,normSq → 𝕞,inv_re → 𝕟,inv_im → 𝕠,im_sum → 𝕡,exp_ne_zero → 𝕢,exp_nat_mul → 𝕣,exp_conj → 𝕤,div_ofNat_im → 𝕥,cpow_sub → 𝕦,continuous_ofReal → 𝕧,continuousAt_Gamma → 𝕨,add_conj → 𝕩,abs_re_le_norm → 𝕪,Gamma_eq_integral → 𝕬,Gamma_conj → 𝕭,GammaSeq_eq_approx_Gamma_integral → 𝕮,GammaIntegral → 𝕯
open Finset renaming Icc → 𝒜,sum_congr → 𝒪,mem_Icc → 𝒬,range → 𝒯,sum_le_sum → 𝒲,mem_filter → 𝒴,mul_sum → 𝒶,mem_coe → 𝒷,mem_sigma → 𝒽,sum_add_distrib → 𝒿,Ico → 𝓂,sum_neg_distrib → 𝓖,mem_range → 𝓙,sum_product → 𝓩,mem_product → 𝓪,sum_sigma' → 𝓮,sum_nonneg → 𝓯,sum_Icc_succ_top → 𝓰,sum_mul → 𝓶,mem_Ico → 𝓷,sum_le_sum_of_subset_of_nonneg → 𝓹,sum_product' → 𝓺,sum_const → 𝔂,sum_comm → 𝔄,card_le_card_of_injOn → 𝔅,min'_le → 𝔎,abs_sum_le_sum_abs → 𝔒,prod_ne_zero_iff → 𝔓,prod_range_succ → 𝔖,sum_range_sub → 𝔢,sum_Ico_sub → 𝔤,sum_subset → 𝔦,card_range → 𝔧,sum_boole → 𝔩,sum_nbij → 𝔬,sum_sub_distrib → 𝕰,sum_range_succ → 𝕱,sum_range_add_sum_Ico → 𝕲,sum_nonpos → 𝕳,sum_image → 𝕴,sum_filter_of_ne → 𝕵,sum_filter → 𝕶,sum_eq_zero → 𝕷,not_nonempty_iff_eq_empty → 𝕸,min'_mem → 𝕹,mem_image → 𝕺,eq_empty_iff_forall_notMem → 𝕻,card_le_card → 𝕼,card_filter_add_card_filter_not → 𝕽,Icc_subset_Icc → 𝕾
open Function renaming comp_def → 𝓬
open MeasureTheory renaming setIntegral_congr_fun → 𝓳,setIntegral_mono_on → 𝕎,norm_integral_le_integral_norm → 𝕏,integral_sub → 𝕐,integral_indicator → 𝕒,integral_add → 𝕓
open Nat renaming cast_nonneg → 𝒱,mul_div_cancel' → 𝒳,cast_pos → 𝒵,mem_divisors → 𝒸,le_of_dvd → 𝓇,sqrt → 𝓉,gcd_pos_of_pos_left → 𝓋,gcd_dvd_right → 𝓍,gcd_dvd_left → 𝓎,one_le_iff_ne_zero → 𝓘,pos_of_dvd_of_pos → 𝓚,cast_ne_zero → 𝓛,factorial → 𝓠,div_pos → 𝓣,cast_mul → 𝓫,div_le_div_right → 𝓼,mul_le_mul_left → 𝓾,dvd_sub → 𝔊,div_le_self → 𝔏,cast_div_le → 𝔐,mul_div_cancel_left → 𝔡,eq_zero_or_pos → 𝔫,sqrt_le_sqrt → 𝔵,lt_of_not_ge → 𝔶,le_induction → 𝔷,mul_div_le → 𝕂,floor_le → 𝕍,sqrt_le → 𝕕,lcm_dvd → 𝕖
open Real renaming log → 𝒢,sqrt → 𝒥,log_le_log → 𝒹,norm_eq_abs → 𝓈,log_nonneg → 𝓌,exp → 𝓜,sq_sqrt → 𝓨,log_div → 𝓴,sqrt_mul → 𝓽,sqrt_le_sqrt → 𝔁,log_mul → 𝔚,log_exp → 𝔛,exp_pos → 𝔜,tendsto_log_atTop → 𝔟,add_one_le_exp → 𝔥,mul_self_sqrt → 𝔨,rpow_nonneg → 𝔱,pi_gt_three → 𝔲,pi_lt_four → 𝔴,sqrt_pos → 𝕁,log_pow → 𝕃,log_one → 𝕄,le_sqrt → 𝕆,pi_pos → 𝕌,sqrt_eq_rpow → 𝖀,sqrt_div → 𝖁,rpow_le_rpow_of_exponent_le → 𝖂,rpow_le_rpow_of_exponent_ge → 𝖃,rpow_def_of_pos → 𝖄,one_sub_div_pow_le_exp_neg → 𝖅,log_two_gt_d9 → 𝖆,log_pos → 𝖇,log_le_sub_one_of_pos → 𝖈,exp_zero → 𝖉,exp_one_lt_d9 → 𝖊,exp_neg → 𝖋,exp_add → 𝖌,continuousAt_log → 𝖍
open Set renaming indicator_of_notMem → 𝒾,indicator_of_mem → 𝓁,uIcc → 𝓆,mem_Ioc → 𝓢,indicator → 𝔘,Ioc_subset_Ioi_self → 𝔞,right_mem_uIcc → 𝔪,left_mem_uIcc → 𝔰,uIcc_of_le → 𝕀,mem_Ioi → 𝕔


/-! Step H2 of reduction RiemannZetaMoments.moment_isEquiv-83.R1.H2.R1 (twisted terms).

Everything in the namespace `ZetaMomentsH2Proof` up to `cross_sum_bound` is copied unchanged
from the merged proof `proofs/RiemannZetaMoments.moment_isEquiv-83.R1.H2.lean` on main (the
proof of the parent step; credit to its author). That lemma bounds the twisted sum with the
integrals started at `max 10000 (2π max(m, n))`. The last theorem below splits each integral of
the step at that point: the initial pieces vanish unless `2π max(m, n) < 10000`, so for
`T ≥ 10000` they add up to a constant, and the rest is `cross_sum_bound`. -/

/-!
# Proof of `RiemannZetaMoments.moment_isEquiv-83.R1.H2`

We prove off-diagonal and oscillatory cross-term cancellation for the balanced
approximate functional equation model of `ζ(1/2 + it)²`:
`(∫₀ᵀ ‖M t‖² - 2 ∫₀ᵀ ∑_{1 ≤ n ≤ ⌊t/(2π)⌋₊} d(n)² / n) =o[atTop] (T * (log T)⁴)`.
-/

namespace ZetaMomentsH2Proof

open Complex Filter Real Asymptotics MeasureTheory ArithmeticFunction Finset Set
open scoped BigOperators Topology ComplexConjugate

/- ### Section 1: Elementary Harmonic, Square-Root, and Divisor Bounds -/

private abbrev divFn (n : ℕ) : ℝ := ((𝓻                        0 n : ℕ) : ℝ)

private lemma divFn_nonneg (n : ℕ) : 0 ≤ divFn n := 𝒱               _

private lemma divFn_eq_card_divisors (n : ℕ) : divFn n = (n.divisors.card : ℝ) := by
  simp [divFn, 𝔳                             ]

private lemma harmonic_Icc_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ 𝒜          1 M, (1 : ℝ) / (k : ℝ) ≤ 𝒢        (M : ℝ) + 1 := by
  induction M, hM using 𝔷                with
  | base => simp
  | succ m hm ih =>
    rw [𝓰                       (by omega)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := 𝒵.mpr            (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 𝒢        ((m + 1 : ℕ) : ℝ) - 𝒢        (m : ℝ) := by
      have hexp : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 𝓜        (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        have h1 := 𝔥                   (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ))
        have heq : -(1 : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have hlog := 𝒹               (div_pos hm_pos hm1_pos) hexp
      rw [𝓴            hm_pos.ne' hm1_pos.ne', 𝔛           , neg_div] at hlog
      linarith
    linarith

private lemma harmonic_Icc_le_max (M : ℕ) :
    ∑ k ∈ 𝒜          1 M, (1 : ℝ) / (k : ℝ) ≤ 𝒢        (max (M : ℝ) 1) + 1 := by
  rcases 𝔫                  M with rfl | hM
  · simp
  · have hmax : max (M : ℝ) 1 = (M : ℝ) := max_eq_left (by exact_mod_cast hM)
    rw [hmax]
    exact harmonic_Icc_le M hM

private lemma inv_sq_sum_le_two (N : ℕ) :
    ∑ k ∈ 𝒜          1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  rcases 𝔫                  N with rfl | hN
  · simp
  · suffices h : ∑ k ∈ 𝒜          1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (N : ℝ) by
      have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      linarith
    induction N, hN using 𝔷                with
    | base => norm_num
    | succ m hm ih =>
      rw [𝓰                       (by omega)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := 𝒵.mpr            (by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne', div_le_div_iff₀ (sq_pos_of_pos hm1_pos)
          (mul_pos hm_pos hm1_pos)]
        push_cast
        nlinarith
      linarith

private lemma inv_sqrt_sum_le (M : ℕ) :
    ∑ k ∈ 𝒜          1 M, (1 : ℝ) / 𝒥         (k : ℝ) ≤ 2 * 𝒥         (M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [𝓰                       (by omega)]
    have hm1_pos : (0 : ℝ) < 𝒥         ((m + 1 : ℕ) : ℝ) := 𝕁.mpr             (by positivity)
    have hsum_pos : (0 : ℝ) < 𝒥         ((m + 1 : ℕ) : ℝ) + 𝒥         (m : ℝ) := by positivity
    have hsq : (𝒥         ((m + 1 : ℕ) : ℝ) - 𝒥         (m : ℝ)) *
        (𝒥         ((m + 1 : ℕ) : ℝ) + 𝒥         (m : ℝ)) = 1 := by
      have h1 : 𝒥         ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) :=
        𝓨            (by positivity)
      have h2 : 𝒥         (m : ℝ) ^ 2 = (m : ℝ) := 𝓨            (by positivity)
      push_cast at h1 ⊢
      nlinarith
    have hle_sqrt : 𝒥         (m : ℝ) ≤ 𝒥         ((m + 1 : ℕ) : ℝ) :=
      𝔁                 (by exact_mod_cast Nat.le_succ m)
    have hstep : (1 : ℝ) / 𝒥         ((m + 1 : ℕ) : ℝ) ≤
        2 * 𝒥         ((m + 1 : ℕ) : ℝ) - 2 * 𝒥         (m : ℝ) := by
      rw [div_le_iff₀ hm1_pos]
      have h2 : (2 * 𝒥         ((m + 1 : ℕ) : ℝ) - 2 * 𝒥         (m : ℝ)) *
          (𝒥         ((m + 1 : ℕ) : ℝ) + 𝒥         (m : ℝ)) = 2 := by linarith
      have h3 : 𝒥         ((m + 1 : ℕ) : ℝ) + 𝒥         (m : ℝ) ≤
          2 * 𝒥         ((m + 1 : ℕ) : ℝ) := by linarith
      have hdiff_nn : 0 ≤ 𝒥         ((m + 1 : ℕ) : ℝ) - 𝒥         (m : ℝ) := sub_nonneg.mpr hle_sqrt
      nlinarith
    linarith

private lemma sum_divFn_eq_double_sum {N : ℕ} (f : ℕ → ℝ) :
    ∑ n ∈ 𝒜          1 N, divFn n * f n =
      ∑ a ∈ 𝒜          1 N, ∑ b ∈ 𝒜          1 (N / a), f (a * b) := by
  have h1 : ∀ n ∈ 𝒜          1 N,
      divFn n * f n = ∑ a ∈ n.divisors, f n := by
    intro n _
    rw [divFn_eq_card_divisors, 𝔂               , nsmul_eq_mul]
  rw [𝒪                rfl h1, 𝓮                , 𝓮                ]
  refine 𝔬               (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨n, a⟩ hp
    simp only [𝒽               , 𝒬             , 𝒸               ] at hp ⊢
    rcases hp with ⟨⟨hn1, hnN⟩, ⟨ha_dvd, hn0⟩⟩
    have ha1 : 1 ≤ a := 𝓚                     ha_dvd (by omega)
    have haN : a ≤ N := le_trans (𝓇             (by omega) ha_dvd) hnN
    have hb1 : 1 ≤ n / a := 𝓣           (𝓇             (by omega) ha_dvd) ha1
    have hbN : n / a ≤ N / a := 𝓼                    hnN
    exact ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
  · intro ⟨n₁, a₁⟩ hp₁ ⟨n₂, a₂⟩ hp₂ heq
    simp only [𝒷             , 𝒽               , 𝒬             , 𝒸               ] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨ha, hdiv⟩
    subst ha
    have hmul₁ : a₁ * (n₁ / a₁) = n₁ := 𝒳                   hp₁.2.1
    have hmul₂ : a₁ * (n₂ / a₁) = n₂ := 𝒳                   hp₂.2.1
    have hn : n₁ = n₂ := by rw [← hmul₁, ← hmul₂, hdiv]
    subst hn
    rfl
  · intro ⟨a, b⟩ hp
    simp only [𝒷             , 𝒽               , 𝒬             ] at hp
    rcases hp with ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
    have hab1 : 1 ≤ a * b := 𝓘.mpr                      (mul_ne_zero (by omega) (by omega))
    have habN : a * b ≤ N := by
      calc a * b ≤ a * (N / a) := 𝓾                   a hbN
        _ ≤ N := 𝕂              N a
    refine ⟨⟨a * b, a⟩, ?_, ?_⟩
    · simp only [𝒷             , 𝒽               , 𝒬             , 𝒸               ]
      exact ⟨⟨hab1, habN⟩, ⟨dvd_mul_right a b, by omega⟩⟩
    · simp [𝔡                       b (by omega : 0 < a)]
  · intro ⟨n, a⟩ hp
    simp only [𝒽               , 𝒸               ] at hp
    dsimp only
    rw [𝒳                   hp.2.1]

private lemma sum_divFn_div_sqrt_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ 𝒜          1 N, divFn n / 𝒥         (n : ℝ) ≤
      2 * 𝒥         (N : ℝ) * (𝒢        (N : ℝ) + 1) := by
  have hrw : ∑ n ∈ 𝒜          1 N, divFn n / 𝒥         (n : ℝ) =
      ∑ n ∈ 𝒜          1 N, divFn n * ((𝒥         (n : ℝ))⁻¹) := by
    refine 𝒪                rfl fun n _ => by ring
  rw [hrw, sum_divFn_eq_double_sum]
  calc ∑ a ∈ 𝒜          1 N, ∑ b ∈ 𝒜          1 (N / a), (𝒥         ((a * b : ℕ) : ℝ))⁻¹
      = ∑ a ∈ 𝒜          1 N, (1 / 𝒥         (a : ℝ)) *
          ∑ b ∈ 𝒜          1 (N / a), (1 : ℝ) / 𝒥         (b : ℝ) := by
        refine 𝒪                rfl fun a _ => ?_
        rw [𝒶             ]
        refine 𝒪                rfl fun b _ => ?_
        rw [𝓫           , 𝓽             (𝒱               a)]
        ring
    _ ≤ ∑ a ∈ 𝒜          1 N, (1 / 𝒥         (a : ℝ)) * (2 * 𝒥         ((N / a : ℕ) : ℝ)) := by
        refine 𝒲                 fun a _ => ?_
        exact mul_le_mul_of_nonneg_left (inv_sqrt_sum_le (N / a)) (by positivity)
    _ ≤ ∑ a ∈ 𝒜          1 N, (1 / 𝒥         (a : ℝ)) * (2 * 𝒥         ((N : ℝ) / (a : ℝ))) := by
        refine 𝒲                 fun a _ => ?_
        gcongr
        exact 𝔐              
    _ = 2 * 𝒥         (N : ℝ) * ∑ a ∈ 𝒜          1 N, (1 : ℝ) / (a : ℝ) := by
        rw [𝒶             ]
        refine 𝒪                rfl fun a ha => ?_
        have ha_pos : (0 : ℝ) < (a : ℝ) := 𝒵.mpr            (by exact (𝒬.mp              ha).1)
        rw [𝖁             (𝒱               N)]
        have hsq : 𝒥         (a : ℝ) ^ 2 = (a : ℝ) := 𝓨            ha_pos.le
        have hne : 𝒥         (a : ℝ) ≠ 0 := (𝕁.mpr             ha_pos).ne'
        field_simp [hne, ha_pos.ne']
        exact hsq.symm
    _ ≤ 2 * 𝒥         (N : ℝ) * (𝒢        (N : ℝ) + 1) := by
        exact mul_le_mul_of_nonneg_left (harmonic_Icc_le N hN) (by positivity)

private lemma sum_divFn_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ 𝒜          1 M, divFn n ≤ (M : ℝ) * (𝒢        (M : ℝ) + 1) := by
  have hrw : ∑ n ∈ 𝒜          1 M, divFn n = ∑ n ∈ 𝒜          1 M, divFn n * 1 := by simp
  rw [hrw, sum_divFn_eq_double_sum]
  calc ∑ a ∈ 𝒜          1 M, ∑ _b ∈ 𝒜          1 (M / a), (1 : ℝ)
      = ∑ a ∈ 𝒜          1 M, ((M / a : ℕ) : ℝ) := by
        refine 𝒪                rfl fun a _ => by simp
    _ ≤ ∑ a ∈ 𝒜          1 M, (M : ℝ) / (a : ℝ) :=
        𝒲                 fun a _ => 𝔐              
    _ = (M : ℝ) * ∑ a ∈ 𝒜          1 M, (1 : ℝ) / (a : ℝ) := by
        rw [𝒶             ]
        refine 𝒪                rfl fun a _ => by ring
    _ ≤ (M : ℝ) * (𝒢        (M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_Icc_le M hM) (𝒱               M)

private lemma divFn_le_two_mul_small_divisors {x R : ℕ} (hx : 1 ≤ x) (hR : 𝓉        x ≤ R) :
    divFn x ≤ 2 * ∑ a ∈ 𝒜          1 R, if a ∣ x then (1 : ℝ) else 0 := by
  rw [divFn_eq_card_divisors]
  set sLo := x.divisors.filter (fun a => a ≤ 𝓉        x)
  set sHi := x.divisors.filter (fun a => ¬ (a ≤ 𝓉        x))
  have hcard_add : x.divisors.card = sLo.card + sHi.card := by
    rw [← 𝕽                                      (p := fun a => a ≤ 𝓉        x)]
  have hhi_le : sHi.card ≤ sLo.card := by
    refine 𝔅                            (fun a => x / a) ?_ ?_
    · intro a ha
      simp only [𝒷             , sHi, sLo, 𝒴                , 𝒸               ] at ha ⊢
      rcases ha with ⟨⟨ha_dvd, hx0⟩, hgt⟩
      have hgt' : 𝓉        x < a := 𝔶                hgt
      have hdiv_dvd : x / a ∣ x := Nat.div_dvd_of_dvd ha_dvd
      refine ⟨⟨hdiv_dvd, hx0⟩, ?_⟩
      by_contra hle
      have hgt2 : 𝓉        x < x / a := 𝔶                hle
      have hprod : (𝓉        x + 1) * (𝓉        x + 1) ≤ a * (x / a) :=
        Nat.mul_le_mul hgt' hgt2
      rw [𝒳                   ha_dvd] at hprod
      have hlt := Nat.lt_succ_sqrt x
      rw [Nat.succ_eq_add_one] at hlt
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      simp only [𝒷             , sHi, 𝒴                , 𝒸               ] at ha₁ ha₂
      have h1 : a₁ * (x / a₁) = x := 𝒳                   ha₁.1.1
      have h2 : a₂ * (x / a₂) = x := 𝒳                   ha₂.1.1
      have hpos : 0 < x / a₁ := 𝓣           (𝓇             (by omega) ha₁.1.1)
        (𝓚                     ha₁.1.1 (by omega))
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < x / a₂) (h1.trans h2.symm)
  have hlo_sub : sLo ⊆ (𝒜          1 R).filter (fun a => a ∣ x) := by
    intro a ha
    simp only [sLo, 𝒴                , 𝒸               , 𝒬             ] at ha ⊢
    exact ⟨⟨𝓚                     ha.1.1 (by omega), ha.2.trans hR⟩, ha.1.1⟩
  have hcard_le : x.divisors.card ≤ 2 * ((𝒜          1 R).filter (fun a => a ∣ x)).card := by
    have hsub := 𝕼                   hlo_sub
    omega
  have hrw : (((𝒜          1 R).filter (fun a => a ∣ x)).card : ℝ) =
      ∑ a ∈ 𝒜          1 R, if a ∣ x then (1 : ℝ) else 0 := by
    simp [𝔩               ]
  rw [← hrw]
  exact_mod_cast hcard_le

private lemma divFn_le_two_sqrt {x : ℕ} (hx : 1 ≤ x) :
    divFn x ≤ 2 * 𝒥         (x : ℝ) := by
  have h1 := divFn_le_two_mul_small_divisors hx le_rfl
  have h2 : (∑ a ∈ 𝒜          1 (𝓉        x), if a ∣ x then (1 : ℝ) else 0) ≤
      (𝓉        x : ℝ) := by
    calc (∑ a ∈ 𝒜          1 (𝓉        x), if a ∣ x then (1 : ℝ) else 0)
        ≤ ∑ _a ∈ 𝒜          1 (𝓉        x), (1 : ℝ) := by
          refine 𝒲                 fun a _ => ?_
          split_ifs <;> norm_num
      _ = (𝓉        x : ℝ) := by simp
  have h3 : (𝓉        x : ℝ) ≤ 𝒥         (x : ℝ) := by
    rw [𝕆            (𝒱               _) (𝒱               _), sq]
    exact_mod_cast 𝕕           x
  linarith

private lemma card_shifted_congruence_le {N k a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (((𝒜          1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ) ≤
      if Nat.gcd a b ∣ k then (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) + 1 else 0 := by
  set S := (𝒜          1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)
  by_cases hg : Nat.gcd a b ∣ k
  · rw [if_pos hg]
    by_cases hS : S.Nonempty
    · set m₀ := S.min' hS
      have hm₀ : m₀ ∈ S := 𝕹               S hS
      simp only [S, 𝒴                , 𝒬             ] at hm₀
      set L := Nat.lcm a b
      have hL_pos : 0 < L := Nat.lcm_pos (by omega) (by omega)
      have hcard : S.card ≤ N / L + 1 := by
        have hcard_range : (𝒯            (N / L + 1)).card = N / L + 1 := 𝔧                 _
        rw [← hcard_range]
        refine 𝔅                            (fun m => (m - m₀) / L) ?_ ?_
        · intro m hm
          have hm' := hm
          simp only [𝒷             , S, 𝒴                , 𝒬             ] at hm'
          have hle : m₀ ≤ m := 𝔎              S m (𝒷.mp              hm)
          simp only [𝒷             , 𝓙               ]
          have hsub_le : m - m₀ ≤ N := by omega
          exact Nat.lt_succ_of_le (𝓼                    hsub_le)
        · intro m₁ hm₁ m₂ hm₂ heq
          have h1 := hm₁; have h2 := hm₂
          simp only [𝒷             , S, 𝒴                , 𝒬             ] at h1 h2
          have hle₁ : m₀ ≤ m₁ := 𝔎              S m₁ (𝒷.mp              hm₁)
          have hle₂ : m₀ ≤ m₂ := 𝔎              S m₂ (𝒷.mp              hm₂)
          have hdvd₁ : L ∣ m₁ - m₀ := by
            refine 𝕖           (𝔊           h1.2.1 hm₀.2.1) ?_
            have hsub : m₁ + k - (m₀ + k) = m₁ - m₀ := by omega
            rw [← hsub]
            exact 𝔊           h1.2.2 hm₀.2.2
          have hdvd₂ : L ∣ m₂ - m₀ := by
            refine 𝕖           (𝔊           h2.2.1 hm₀.2.1) ?_
            have hsub : m₂ + k - (m₀ + k) = m₂ - m₀ := by omega
            rw [← hsub]
            exact 𝔊           h2.2.2 hm₀.2.2
          have hmul₁ : L * ((m₁ - m₀) / L) = m₁ - m₀ := 𝒳                   hdvd₁
          have hmul₂ : L * ((m₂ - m₀) / L) = m₂ - m₀ := 𝒳                   hdvd₂
          dsimp only at heq
          have hdiff : m₁ - m₀ = m₂ - m₀ := by rw [← hmul₁, ← hmul₂, heq]
          omega
      have hgl : (Nat.gcd a b : ℝ) * (L : ℝ) = (a : ℝ) * (b : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm a b
      have ha_pos : (0 : ℝ) < (a : ℝ) := 𝒵.mpr            (by omega)
      have hb_pos : (0 : ℝ) < (b : ℝ) := 𝒵.mpr            (by omega)
      have hL_posR : (0 : ℝ) < (L : ℝ) := 𝒵.mpr            hL_pos
      have hdiv_le : ((N / L : ℕ) : ℝ) ≤ (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) := by
        calc ((N / L : ℕ) : ℝ) ≤ (N : ℝ) / (L : ℝ) := 𝔐              
          _ = (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) := by
              rw [← hgl]
              field_simp [hL_posR.ne', (𝒵.mpr            (𝓋                       b (by omega))).ne']
      have hcast : (S.card : ℝ) ≤ ((N / L : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
      linarith
    · rw [𝕸.mp                                hS]
      simp
      positivity
  · rw [if_neg hg]
    have hempty : S = ∅ := by
      rw [𝕻                                ]
      intro m hm
      simp only [S, 𝒴                , 𝒬             ] at hm
      have h1 : Nat.gcd a b ∣ m := dvd_trans (𝓎                a b) hm.2.1
      have h2 : Nat.gcd a b ∣ m + k := dvd_trans (𝓍                 a b) hm.2.2
      exact hg ((Nat.dvd_add_right h1).mp h2)
    rw [hempty]
    simp

private lemma sum_le_sum_of_injOn {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ} (e : α → β)
    (he_maps : ∀ a ∈ s, f a ≠ 0 → e a ∈ t)
    (he_inj : ∀ a₁ ∈ s, f a₁ ≠ 0 → ∀ a₂ ∈ s, f a₂ ≠ 0 → e a₁ = e a₂ → a₁ = a₂)
    (hg_nn : ∀ b ∈ t, 0 ≤ g b)
    (hfg : ∀ a ∈ s, f a ≠ 0 → f a ≤ g (e a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  set s' := s.filter (fun a => f a ≠ 0)
  have h1 : ∑ a ∈ s, f a = ∑ a ∈ s', f a :=
    (𝕵                       (fun _ _ h => h)).symm
  rw [h1]
  have h2 : ∑ a ∈ s', f a ≤ ∑ a ∈ s', g (e a) :=
    𝒲                 fun a ha => hfg a (𝒴.mp                 ha).1 (𝒴.mp                 ha).2
  have h3 : ∑ a ∈ s', g (e a) = ∑ b ∈ s'.image e, g b := by
    rw [𝕴               ]
    intro a₁ ha₁ a₂ ha₂ heq
    exact he_inj a₁ (𝒴.mp                 ha₁).1 (𝒴.mp                 ha₁).2
      a₂ (𝒴.mp                 ha₂).1 (𝒴.mp                 ha₂).2 heq
  have hsub : s'.image e ⊆ t := by
    intro b hb
    rcases 𝕺.mp                hb with ⟨a, ha, rfl⟩
    exact he_maps a (𝒴.mp                 ha).1 (𝒴.mp                 ha).2
  exact h2.trans (h3.le.trans (𝓹                                     hsub fun b hb _ => hg_nn b hb))

private lemma shifted_divFn_fixed_k_le {N k : ℕ} (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∑ m ∈ 𝒜          1 N, divFn m * divFn (m + k) ≤
      8 * (N : ℝ) + 4 * (N : ℝ) * (𝒢        (2 * (N : ℝ)) + 1) ^ 2 *
        ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) := by
  set R := 𝓉        (2 * N)
  have h1 : ∑ m ∈ 𝒜          1 N, divFn m * divFn (m + k) ≤
      ∑ m ∈ 𝒜          1 N,
        (2 * ∑ a ∈ 𝒜          1 R, if a ∣ m then (1 : ℝ) else 0) *
        (2 * ∑ b ∈ 𝒜          1 R, if b ∣ m + k then (1 : ℝ) else 0) := by
    refine 𝒲                 fun m hm => ?_
    have hm1 : 1 ≤ m := (𝒬.mp              hm).1
    have hmN : m ≤ N := (𝒬.mp              hm).2
    refine mul_le_mul ?_ ?_ (divFn_nonneg _) (by positivity)
    · exact divFn_le_two_mul_small_divisors hm1 (𝔵                (by omega))
    · exact divFn_le_two_mul_small_divisors (by omega) (𝔵                (by omega))
  have h2 : ∑ m ∈ 𝒜          1 N,
        (2 * ∑ a ∈ 𝒜          1 R, if a ∣ m then (1 : ℝ) else 0) *
        (2 * ∑ b ∈ 𝒜          1 R, if b ∣ m + k then (1 : ℝ) else 0) =
      4 * ∑ a ∈ 𝒜          1 R, ∑ b ∈ 𝒜          1 R,
        (((𝒜          1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ) := by
    have hre : ∀ m ∈ 𝒜          1 N,
        (2 * ∑ a ∈ 𝒜          1 R, if a ∣ m then (1 : ℝ) else 0) *
        (2 * ∑ b ∈ 𝒜          1 R, if b ∣ m + k then (1 : ℝ) else 0) =
        4 * ∑ a ∈ 𝒜          1 R, ∑ b ∈ 𝒜          1 R,
          if a ∣ m ∧ b ∣ m + k then (1 : ℝ) else 0 := by
      intro m _
      rw [show (2 * ∑ a ∈ 𝒜          1 R, if a ∣ m then (1 : ℝ) else 0) *
          (2 * ∑ b ∈ 𝒜          1 R, if b ∣ m + k then (1 : ℝ) else 0) =
          4 * ((∑ a ∈ 𝒜          1 R, if a ∣ m then (1 : ℝ) else 0) *
            (∑ b ∈ 𝒜          1 R, if b ∣ m + k then (1 : ℝ) else 0)) by ring]
      congr 1
      rw [𝓶             ]
      refine 𝒪                rfl fun a _ => ?_
      rw [𝒶             ]
      refine 𝒪                rfl fun b _ => ?_
      by_cases ha : a ∣ m <;> by_cases hb : b ∣ m + k <;> simp [ha, hb]
    rw [𝒪                rfl hre, ← 𝒶             , 𝔄              ]
    congr 1
    refine 𝒪                rfl fun a _ => ?_
    rw [𝔄              ]
    refine 𝒪                rfl fun b _ => ?_
    simp [𝔩               ]
  have h3 : ∑ a ∈ 𝒜          1 R, ∑ b ∈ 𝒜          1 R,
        (((𝒜          1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ) ≤
      2 * (N : ℝ) + (N : ℝ) * ∑ a ∈ 𝒜          1 R, ∑ b ∈ 𝒜          1 R,
        if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0 := by
    calc ∑ a ∈ 𝒜          1 R, ∑ b ∈ 𝒜          1 R,
            (((𝒜          1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ)
        ≤ ∑ a ∈ 𝒜          1 R, ∑ b ∈ 𝒜          1 R,
            (if Nat.gcd a b ∣ k then (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) + 1 else 0) := by
          refine 𝒲                 fun a ha => 𝒲                 fun b hb => ?_
          exact card_shifted_congruence_le (𝒬.mp              ha).1 (𝒬.mp              hb).1
      _ ≤ ∑ a ∈ 𝒜          1 R, ∑ b ∈ 𝒜          1 R,
            ((1 : ℝ) + (N : ℝ) * (if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0)) := by
          refine 𝒲                 fun a _ => 𝒲                 fun b _ => ?_
          split_ifs
          · ring_nf; exact le_rfl
          · norm_num
      _ = (R : ℝ) ^ 2 + (N : ℝ) * ∑ a ∈ 𝒜          1 R, ∑ b ∈ 𝒜          1 R,
            if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0 := by
          simp_rw [𝒿                     , ← 𝒶             , 𝔂               , Nat.card_Icc]
          simp [sq]
      _ ≤ 2 * (N : ℝ) + (N : ℝ) * ∑ a ∈ 𝒜          1 R, ∑ b ∈ 𝒜          1 R,
            if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0 := by
          gcongr
          have hRsq : R * R ≤ 2 * N := 𝕕           (2 * N)
          have hRsq' : (R : ℝ) ^ 2 ≤ 2 * (N : ℝ) := by
            rw [sq]; exact_mod_cast hRsq
          exact hRsq'
  have h4 : ∑ a ∈ 𝒜          1 R, ∑ b ∈ 𝒜          1 R,
        (if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0) ≤
      (𝒢        (2 * (N : ℝ)) + 1) ^ 2 * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) := by
    set P := ((𝒜          1 R) ×ˢ (𝒜          1 R)).filter (fun p => Nat.gcd p.1 p.2 ∣ k)
    set Q := k.divisors ×ˢ ((𝒜          1 R) ×ˢ (𝒜          1 R))
    have hLHS : ∑ a ∈ 𝒜          1 R, ∑ b ∈ 𝒜          1 R,
          (if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0) =
        ∑ p ∈ P, (Nat.gcd p.1 p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) := by
      rw [← 𝓺                  , 𝕶                ]
    have hRHS : ∑ q ∈ Q, ((1 : ℝ) / (q.1 : ℝ)) * ((1 : ℝ) / (q.2.1 : ℝ)) * ((1 : ℝ) / (q.2.2 : ℝ)) =
        (∑ a' ∈ 𝒜          1 R, (1 : ℝ) / (a' : ℝ)) ^ 2 *
          ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) := by
      rw [𝓩                 ]
      simp_rw [𝓩                 , mul_assoc, ← 𝒶             , ← 𝓶             ]
      ring
    have hinj : ∑ p ∈ P, (Nat.gcd p.1 p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ≤
        ∑ q ∈ Q, ((1 : ℝ) / (q.1 : ℝ)) * ((1 : ℝ) / (q.2.1 : ℝ)) * ((1 : ℝ) / (q.2.2 : ℝ)) := by
      refine sum_le_sum_of_injOn (fun p => (Nat.gcd p.1 p.2, (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2))) ?_ ?_ ?_ ?_
      · intro p hp _
        simp only [P, Q, 𝒴                , 𝓪                 , 𝒬             ,
          𝒸               ] at hp ⊢
        rcases hp with ⟨⟨⟨ha1, haR⟩, ⟨hb1, hbR⟩⟩, hgk⟩
        have hg_pos : 0 < Nat.gcd p.1 p.2 := 𝓋                       p.2 (by omega)
        have ha_div1 : 1 ≤ p.1 / Nat.gcd p.1 p.2 :=
          𝓣           (𝓇             (by omega) (𝓎                p.1 p.2)) hg_pos
        have hb_div1 : 1 ≤ p.2 / Nat.gcd p.1 p.2 :=
          𝓣           (𝓇             (by omega) (𝓍                 p.1 p.2)) hg_pos
        exact ⟨⟨hgk, by omega⟩, ⟨⟨ha_div1, 𝔏               p.1 _ |>.trans haR⟩,
          ⟨hb_div1, 𝔏               p.2 _ |>.trans hbR⟩⟩⟩
      · intro p₁ hp₁ _ p₂ hp₂ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hg, ha', hb'⟩
        have h1a : Nat.gcd p₁.1 p₁.2 * (p₁.1 / Nat.gcd p₁.1 p₁.2) = p₁.1 :=
          𝒳                   (𝓎                p₁.1 p₁.2)
        have h2a : Nat.gcd p₂.1 p₂.2 * (p₂.1 / Nat.gcd p₂.1 p₂.2) = p₂.1 :=
          𝒳                   (𝓎                p₂.1 p₂.2)
        have h1b : Nat.gcd p₁.1 p₁.2 * (p₁.2 / Nat.gcd p₁.1 p₁.2) = p₁.2 :=
          𝒳                   (𝓍                 p₁.1 p₁.2)
        have h2b : Nat.gcd p₂.1 p₂.2 * (p₂.2 / Nat.gcd p₂.1 p₂.2) = p₂.2 :=
          𝒳                   (𝓍                 p₂.1 p₂.2)
        ext
        · rw [← h1a, ← h2a, ha', hg]
        · rw [← h1b, ← h2b, hb', hg]
      · intro q _
        positivity
      · intro p hp _
        simp only [P, 𝒴                , 𝓪                 , 𝒬             ] at hp
        have hg_pos : (0 : ℝ) < (Nat.gcd p.1 p.2 : ℝ) :=
          𝒵.mpr            (𝓋                       p.2 (by omega))
        have ha_eq : (p.1 : ℝ) = (Nat.gcd p.1 p.2 : ℝ) * ((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℝ) := by
          exact_mod_cast (𝒳                   (𝓎                p.1 p.2)).symm
        have hb_eq : (p.2 : ℝ) = (Nat.gcd p.1 p.2 : ℝ) * ((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) := by
          exact_mod_cast (𝒳                   (𝓍                 p.1 p.2)).symm
        have ha'_ne : ((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℝ) ≠ 0 := by
          have : 0 < p.1 / Nat.gcd p.1 p.2 :=
            𝓣           (𝓇             (by omega) (𝓎                p.1 p.2))
              (𝓋                       p.2 (by omega))
          positivity
        have hb'_ne : ((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) ≠ 0 := by
          have : 0 < p.2 / Nat.gcd p.1 p.2 :=
            𝓣           (𝓇             (by omega) (𝓍                 p.1 p.2))
              (𝓋                       p.2 (by omega))
          positivity
        dsimp only
        rw [ha_eq, hb_eq]
        field_simp [hg_pos.ne', ha'_ne, hb'_ne]
        exact le_rfl
    rw [hLHS]
    refine hinj.trans ?_
    rw [hRHS]
    have hH_le : ∑ a' ∈ 𝒜          1 R, (1 : ℝ) / (a' : ℝ) ≤ 𝒢        (2 * (N : ℝ)) + 1 := by
      refine (harmonic_Icc_le_max R).trans ?_
      have hR_le : max (R : ℝ) 1 ≤ 2 * (N : ℝ) := by
        apply max_le
        · exact_mod_cast Nat.sqrt_le_self (2 * N)
        · have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
      have hmax_pos : (0 : ℝ) < max (R : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      linarith [𝒹               hmax_pos hR_le]
    have hH_nn : 0 ≤ ∑ a' ∈ 𝒜          1 R, (1 : ℝ) / (a' : ℝ) :=
      𝓯                 fun _ _ => by positivity
    have hg_nn : 0 ≤ ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) :=
      𝓯                 fun _ _ => by positivity
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH_nn hH_le 2) hg_nn
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := 𝒱               N
  nlinarith

private lemma sum_inv_divisors_weighted_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ 𝒜          1 N, ((1 : ℝ) / (k : ℝ)) * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) ≤
      2 * (𝒢        (N : ℝ) + 1) := by
  have h1 : ∑ k ∈ 𝒜          1 N, ((1 : ℝ) / (k : ℝ)) * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) =
      ∑ g ∈ 𝒜          1 N, ∑ r ∈ 𝒜          1 (N / g),
        ((1 : ℝ) / ((g * r : ℕ) : ℝ)) * ((1 : ℝ) / (g : ℝ)) := by
    simp_rw [𝒶             ]
    rw [𝓮                , 𝓮                ]
    refine 𝔬               (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨k, g⟩ hp
      simp only [𝒽               , 𝒬             , 𝒸               ] at hp ⊢
      rcases hp with ⟨⟨hk1, hkN⟩, ⟨hg_dvd, hk0⟩⟩
      have hg1 : 1 ≤ g := 𝓚                     hg_dvd (by omega)
      have hgN : g ≤ N := le_trans (𝓇             (by omega) hg_dvd) hkN
      exact ⟨⟨hg1, hgN⟩, ⟨𝓣           (𝓇             (by omega) hg_dvd) hg1, 𝓼                    hkN⟩⟩
    · intro ⟨k₁, g₁⟩ hp₁ ⟨k₂, g₂⟩ hp₂ heq
      simp only [𝒷             , 𝒽               , 𝒬             , 𝒸               ] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hg, hdiv⟩
      subst hg
      have hk : k₁ = k₂ := by
        rw [← 𝒳                   hp₁.2.1, ← 𝒳                   hp₂.2.1, hdiv]
      subst hk
      rfl
    · intro ⟨g, r⟩ hp
      simp only [𝒷             , 𝒽               , 𝒬             ] at hp
      rcases hp with ⟨⟨hg1, hgN⟩, ⟨hr1, hrN⟩⟩
      have hgr1 : 1 ≤ g * r := 𝓘.mpr                      (mul_ne_zero (by omega) (by omega))
      have hgrN : g * r ≤ N := (𝓾                   g hrN).trans (𝕂              N g)
      refine ⟨⟨g * r, g⟩, ?_, ?_⟩
      · simp only [𝒷             , 𝒽               , 𝒬             , 𝒸               ]
        exact ⟨⟨hgr1, hgrN⟩, ⟨dvd_mul_right g r, by omega⟩⟩
      · simp [𝔡                       r (by omega : 0 < g)]
    · intro ⟨k, g⟩ hp
      simp only [𝒽               , 𝒸               ] at hp
      dsimp only
      rw [𝒳                   hp.2.1]
  rw [h1]
  calc ∑ g ∈ 𝒜          1 N, ∑ r ∈ 𝒜          1 (N / g),
          ((1 : ℝ) / ((g * r : ℕ) : ℝ)) * ((1 : ℝ) / (g : ℝ))
      = ∑ g ∈ 𝒜          1 N, ((1 : ℝ) / (g : ℝ) ^ 2) *
          ∑ r ∈ 𝒜          1 (N / g), (1 : ℝ) / (r : ℝ) := by
        refine 𝒪                rfl fun g _ => ?_
        rw [𝒶             ]
        refine 𝒪                rfl fun r _ => ?_
        rw [𝓫           ]; ring
    _ ≤ ∑ g ∈ 𝒜          1 N, ((1 : ℝ) / (g : ℝ) ^ 2) * (𝒢        (N : ℝ) + 1) := by
        refine 𝒲                 fun g hg => ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (harmonic_Icc_le_max (N / g)).trans ?_
        have hle : max ((N / g : ℕ) : ℝ) 1 ≤ (N : ℝ) := by
          apply max_le
          · exact_mod_cast 𝔏               N g
          · exact_mod_cast hN
        have hpos : (0 : ℝ) < max ((N / g : ℕ) : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        linarith [𝒹               hpos hle]
    _ = (∑ g ∈ 𝒜          1 N, (1 : ℝ) / (g : ℝ) ^ 2) * (𝒢        (N : ℝ) + 1) := by
        rw [𝓶             ]
    _ ≤ 2 * (𝒢        (N : ℝ) + 1) := by
        have hlog_nn : 0 ≤ 𝒢        (N : ℝ) + 1 := by
          have := 𝓌               (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)
          linarith
        exact mul_le_mul_of_nonneg_right (inv_sq_sum_le_two N) hlog_nn

private lemma shifted_divFn_sum_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ 𝒜          1 N, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ 𝒜          1 N, divFn m * divFn (m + k) ≤
      16 * (N : ℝ) * (𝒢        (2 * (N : ℝ)) + 1) ^ 3 := by
  have hlog_ge1 : 1 ≤ 𝒢        (2 * (N : ℝ)) + 1 := by
    have : (1 : ℝ) ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    linarith [𝓌               this]
  have hlogN_le : 𝒢        (N : ℝ) + 1 ≤ 𝒢        (2 * (N : ℝ)) + 1 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := 𝒵.mpr            (by omega)
    linarith [𝒹               hN_pos (show (N : ℝ) ≤ 2 * (N : ℝ) by linarith)]
  calc ∑ k ∈ 𝒜          1 N, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ 𝒜          1 N, divFn m * divFn (m + k)
      ≤ ∑ k ∈ 𝒜          1 N, ((1 : ℝ) / (k : ℝ)) *
          (8 * (N : ℝ) + 4 * (N : ℝ) * (𝒢        (2 * (N : ℝ)) + 1) ^ 2 *
            ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ)) := by
        refine 𝒲                 fun k hk => ?_
        have hk' := 𝒬.mp              hk
        exact mul_le_mul_of_nonneg_left (shifted_divFn_fixed_k_le hN hk'.1 hk'.2) (by positivity)
    _ = 8 * (N : ℝ) * (∑ k ∈ 𝒜          1 N, (1 : ℝ) / (k : ℝ)) +
        4 * (N : ℝ) * (𝒢        (2 * (N : ℝ)) + 1) ^ 2 *
          (∑ k ∈ 𝒜          1 N, ((1 : ℝ) / (k : ℝ)) * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ)) := by
        simp_rw [mul_add, 𝒿                     ]
        congr 1
        · rw [𝒶             ]
          refine 𝒪                rfl fun k _ => by ring
        · rw [𝒶             ]
          refine 𝒪                rfl fun k _ => by ring
    _ ≤ 8 * (N : ℝ) * (𝒢        (N : ℝ) + 1) +
        4 * (N : ℝ) * (𝒢        (2 * (N : ℝ)) + 1) ^ 2 * (2 * (𝒢        (N : ℝ) + 1)) := by
        gcongr
        · exact harmonic_Icc_le N hN
        · exact sum_inv_divisors_weighted_le hN
    _ ≤ 16 * (N : ℝ) * (𝒢        (2 * (N : ℝ)) + 1) ^ 3 := by
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := 𝒱               N
        set L := 𝒢        (2 * (N : ℝ)) + 1
        have hL_ge1 : 1 ≤ L := hlog_ge1
        have hL_sq : 1 ≤ L ^ 2 := by nlinarith
        have hL_le3 : L ≤ L ^ 3 := by nlinarith
        have hA : 8 * (N : ℝ) * (𝒢        (N : ℝ) + 1) ≤ 8 * (N : ℝ) * L ^ 3 := by
          have h1 : 𝒢        (N : ℝ) + 1 ≤ L ^ 3 := hlogN_le.trans hL_le3
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have hB : 4 * (N : ℝ) * L ^ 2 * (2 * (𝒢        (N : ℝ) + 1)) ≤ 8 * (N : ℝ) * L ^ 3 := by
          have h1 : 8 * (N : ℝ) * L ^ 2 * (𝒢        (N : ℝ) + 1) ≤ 8 * (N : ℝ) * L ^ 2 * L :=
            mul_le_mul_of_nonneg_left hlogN_le (by positivity)
          linarith [show 4 * (N : ℝ) * L ^ 2 * (2 * (𝒢        (N : ℝ) + 1)) =
            8 * (N : ℝ) * L ^ 2 * (𝒢        (N : ℝ) + 1) by ring,
            show 8 * (N : ℝ) * L ^ 2 * L = 8 * (N : ℝ) * L ^ 3 by ring]
        linarith

/- ### Section 2: Model Definitions, Unimodularity, and Indicator Integrals -/

private noncomputable def chi2 (t : ℝ) : ℂ :=
  (Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ)) /
    Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) ^ 2

private noncomputable def dirTerm (n : ℕ) (t : ℝ) : ℂ :=
  ((𝓻                        0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))




private lemma cpow_ofReal_pos_conj {r : ℝ} (hr : 0 < r) (z : ℂ) :
    star ((r : ℂ) ^ z) = (r : ℂ) ^ (star z) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [𝓃                           hr0, 𝓃                           hr0,
    𝓗               , ← 𝕤               , map_mul, ← 𝓧                  hr.le,
    𝔣                  ]

private lemma Gammaℝ_conj (s : ℂ) :
    star (Complex.Gammaℝ s) = Complex.Gammaℝ (star s) := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, star_mul',
    cpow_ofReal_pos_conj 𝕌          , 𝓗               , ← 𝕭                 ]
  simp only [map_div₀, map_neg, map_ofNat]

private lemma Gammaℝ_half_add_I_ne_zero (t : ℝ) :
    Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ)) ≠ 0 := by
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  simp


private lemma Gammaℝ_half_sub_eq_star (t : ℝ) :
    Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ)) =
      star (Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) := by
  rw [Gammaℝ_conj]
  congr 1
  simp [sub_eq_add_neg]

private lemma norm_chi2 (t : ℝ) : ‖chi2 t‖ = 1 := by
  unfold chi2
  rw [norm_pow, norm_div, Gammaℝ_half_sub_eq_star, norm_star,
    div_self (norm_ne_zero_iff.mpr (Gammaℝ_half_add_I_ne_zero t)), one_pow]

private lemma star_chi2 (t : ℝ) :
    star (chi2 t) =
      (Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ)) /
        Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ))) ^ 2 := by
  unfold chi2
  rw [star_pow, star_div₀, Gammaℝ_half_sub_eq_star, star_star]

private lemma continuous_Gammaℝ_half_add_I :
    Continuous (fun t : ℝ => Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) := by
  have h1 : Continuous (fun t : ℝ => (1 / 2 : ℂ) + Complex.I * (t : ℂ)) := by fun_prop
  unfold Complex.Gammaℝ
  refine Continuous.mul ?_ ?_
  · refine Continuous.const_cpow ?_ (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    fun_prop
  · rw [continuous_iff_continuousAt]
    intro t
    have hre : (0 : ℝ) < (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) / 2).re := by
      simp
    have hne : ∀ m : ℕ, ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) / 2 ≠ -m := by
      intro m heq
      have := congrArg 𝓥          heq
      simp at this
      linarith
    exact ContinuousAt.comp (g := 𝒞            ) (𝕨                          _ hne)
      (by fun_prop : ContinuousAt (fun u : ℝ => ((1 / 2 : ℂ) + Complex.I * (u : ℂ)) / 2) t)

private lemma continuous_chi2 : Continuous chi2 := by
  have hadd := continuous_Gammaℝ_half_add_I
  have hsub : Continuous (fun t : ℝ => Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ))) := by
    have : (fun t : ℝ => Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ))) =
        fun t : ℝ => star (Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) :=
      funext Gammaℝ_half_sub_eq_star
    rw [this]
    exact continuous_star.comp hadd
  unfold chi2
  exact (hsub.div hadd Gammaℝ_half_add_I_ne_zero).pow 2


private lemma dirTerm_eq_exp {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    dirTerm n t = ((divFn n / 𝒥         (n : ℝ) : ℝ) : ℂ) *
      𝒻           (-Complex.I * ((𝒢        (n : ℝ) * t : ℝ) : ℂ)) := by
  unfold dirTerm
  have hn_pos : (0 : ℝ) < (n : ℝ) := 𝒵.mpr            (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := 𝓛.mpr                (by omega)
  have hlogn : 𝔾           (n : ℂ) = ((𝒢        (n : ℝ) : ℝ) : ℂ) := by
    rw [← 𝔔                     , 𝓧                  hn_pos.le]
  rw [𝓃                           hn_ne, hlogn]
  have hexp_arg : ((𝒢        (n : ℝ) : ℝ) : ℂ) * (-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) =
      (((-(1 / 2 : ℝ) * 𝒢        (n : ℝ) : ℝ) : ℂ) +
        (-Complex.I * ((𝒢        (n : ℝ) * t : ℝ) : ℂ))) := by
    push_cast; ring
  rw [hexp_arg, 𝔃              , ← 𝕚                 ]
  have hsqrt : 𝓜        (-(1 / 2 : ℝ) * 𝒢        (n : ℝ)) = (𝒥         (n : ℝ))⁻¹ := by
    rw [𝖀                , 𝖄                    hn_pos, ← 𝖋           ]
    congr 1; ring
  rw [hsqrt]
  push_cast
  ring

private lemma continuous_dirTerm {n : ℕ} (hn : 1 ≤ n) : Continuous (dirTerm n) := by
  have heq : dirTerm n = fun t : ℝ => ((divFn n / 𝒥         (n : ℝ) : ℝ) : ℂ) *
      𝒻           (-Complex.I * ((𝒢        (n : ℝ) * t : ℝ) : ℂ)) :=
    funext (dirTerm_eq_exp hn)
  rw [heq]
  fun_prop


private lemma dirTerm_mul_dirTerm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) :
    dirTerm m t * dirTerm n t =
      ((divFn m * divFn n / 𝒥         ((m * n : ℕ) : ℝ) : ℝ) : ℂ) *
        𝒻           (-Complex.I * ((𝒢        ((m * n : ℕ) : ℝ) * t : ℝ) : ℂ)) := by
  rw [dirTerm_eq_exp hm, dirTerm_eq_exp hn]
  have hm_pos : (0 : ℝ) < (m : ℝ) := 𝒵.mpr            (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := 𝒵.mpr            (by omega)
  have hexp : 𝒻           (-Complex.I * ((𝒢        (m : ℝ) * t : ℝ) : ℂ)) *
      𝒻           (-Complex.I * ((𝒢        (n : ℝ) * t : ℝ) : ℂ)) =
      𝒻           (-Complex.I * ((𝒢        ((m * n : ℕ) : ℝ) * t : ℝ) : ℂ)) := by
    rw [← 𝔃              , 𝓫           , 𝔚            hm_pos.ne' hn_pos.ne']
    congr 1; push_cast; ring
  rw [show ((divFn m / 𝒥         (m : ℝ) : ℝ) : ℂ) *
      𝒻           (-Complex.I * ((𝒢        (m : ℝ) * t : ℝ) : ℂ)) *
      (((divFn n / 𝒥         (n : ℝ) : ℝ) : ℂ) *
        𝒻           (-Complex.I * ((𝒢        (n : ℝ) * t : ℝ) : ℂ))) =
      (((divFn m / 𝒥         (m : ℝ)) * (divFn n / 𝒥         (n : ℝ)) : ℝ) : ℂ) *
        (𝒻           (-Complex.I * ((𝒢        (m : ℝ) * t : ℝ) : ℂ)) *
          𝒻           (-Complex.I * ((𝒢        (n : ℝ) * t : ℝ) : ℂ))) by push_cast; ring]
  rw [hexp, 𝓫           , 𝓽             (𝒱               m)]
  congr 1; push_cast; ring














/- ### Section 3: Analytic Bounds for `digamma(1/4 + i t/2)` via Euler Limit Formula -/

private def halfPlane : Set ℂ := {s : ℂ | 0 < s.re}

private lemma isOpen_halfPlane : IsOpen halfPlane :=
  𝓀.isOpen_preimage                     _ isOpen_Ioi

private lemma GammaSeq_eq_indicator_integral {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    𝒦                s n =
      ∫ x in Set.Ioi (0 : ℝ),
        𝔘             (Set.Ioc 0 (n : ℝ))
          (fun x : ℝ => (((1 - x / (n : ℝ)) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) x := by
  rw [𝕮                                         hs hn,
    𝕒                                measurableSet_Ioc,
    intervalIntegral.integral_of_le (𝒱               n),
    Measure.restrict_restrict_of_subset 𝔞                      ]

private lemma GammaSeq_integrand_integrableOn {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    IntegrableOn
      (𝔘             (Set.Ioc 0 (n : ℝ))
        (fun x : ℝ => (((1 - x / (n : ℝ)) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)))
      (Set.Ioi (0 : ℝ)) volume := by
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
    Measure.restrict_restrict_of_subset 𝔞                      , ← IntegrableOn,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le (𝒱               n)]
  apply IntervalIntegrable.continuousOn_mul
  · refine intervalIntegral.intervalIntegrable_cpow' ?_
    simp [hs]
  · fun_prop

private lemma Gamma_sub_GammaSeq_norm_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {s : ℂ} (hsa : a ≤ s.re) (hsb : s.re ≤ b) {n : ℕ} (hn : n ≠ 0) :
    ‖𝒞             s - 𝒦                s n‖ ≤
      (𝒞             (a : ℂ) - 𝒦                (a : ℂ) n).re +
      (𝒞             (b : ℂ) - 𝒦                (b : ℂ) n).re := by
  have hs : 0 < s.re := lt_of_lt_of_le ha hsa
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let gn : ℝ → ℝ := fun x =>
    𝓜        (-x) - 𝔘             (Set.Ioc 0 (n : ℝ)) (fun u => (1 - u / (n : ℝ)) ^ n) x
  have hgn_nn : ∀ x : ℝ, 0 < x → 0 ≤ gn x := by
    intro x hx
    dsimp [gn]
    by_cases hxn : x ≤ (n : ℝ)
    · rw [𝓁                    (𝓢.mpr           ⟨hx, hxn⟩)]
      linarith [𝖅                               hxn]
    · rw [𝒾                       (fun h => hxn h.2), sub_zero]
      exact (𝔜            _).le
  have hsub_eq : ∀ {z : ℂ} (hz : 0 < z.re),
      𝒞             z - 𝒦                z n =
        ∫ x in Set.Ioi (0 : ℝ), (gn x : ℂ) * (x : ℂ) ^ (z - 1) := by
    intro z hz
    rw [𝕬                         hz, 𝕯                    , GammaSeq_eq_indicator_integral hz hn,
      ← 𝕐                          (𝓔                                hz)
        (GammaSeq_integrand_integrableOn hz n)]
    refine 𝓳                                   measurableSet_Ioi fun x hx => ?_
    dsimp [gn]
    by_cases hxn : x ≤ (n : ℝ)
    · rw [𝓁                    (𝓢.mpr           ⟨hx, hxn⟩),
        𝓁                    (𝓢.mpr           ⟨hx, hxn⟩)]
      push_cast; ring
    · rw [𝒾                       (fun h => hxn h.2),
        𝒾                       (fun h => hxn h.2)]
      simp
  have hreal_int : ∀ {r : ℝ} (hr : 0 < r),
      IntegrableOn (fun x : ℝ => gn x * x ^ (r - 1)) (Set.Ioi (0 : ℝ)) volume ∧
      (𝒞             (r : ℂ) - 𝒦                (r : ℂ) n).re =
        ∫ x in Set.Ioi (0 : ℝ), gn x * x ^ (r - 1) := by
    intro r hr
    have hrC : 0 < (r : ℂ).re := by simpa using hr
    have hEq := hsub_eq hrC
    have hintC : IntegrableOn (fun x : ℝ => (gn x : ℂ) * (x : ℂ) ^ ((r : ℂ) - 1))
        (Set.Ioi (0 : ℝ)) volume := by
      refine ((𝓔                                hrC).sub
        (GammaSeq_integrand_integrableOn hrC n)).congr_fun ?_ measurableSet_Ioi
      intro x hx
      dsimp [gn]
      by_cases hxn : x ≤ (n : ℝ)
      · rw [𝓁                    (𝓢.mpr           ⟨hx, hxn⟩),
          𝓁                    (𝓢.mpr           ⟨hx, hxn⟩)]
        push_cast; ring
      · rw [𝒾                       (fun h => hxn h.2),
          𝒾                       (fun h => hxn h.2)]
        simp
    have hfun : Set.EqOn (fun x : ℝ => (gn x : ℂ) * (x : ℂ) ^ ((r : ℂ) - 1))
        (fun x : ℝ => ((gn x * x ^ (r - 1) : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) := by
      intro x hx
      dsimp only
      rw [show (r : ℂ) - 1 = ((r - 1 : ℝ) : ℂ) by push_cast; rfl,
        ← 𝕛                   (𝕔.mp           hx).le, 𝕙                 ]
    have hintC' : IntegrableOn (fun x : ℝ => ((gn x * x ^ (r - 1) : ℝ) : ℂ))
        (Set.Ioi (0 : ℝ)) volume :=
      hintC.congr_fun hfun measurableSet_Ioi
    have hintR : IntegrableOn (fun x : ℝ => gn x * x ^ (r - 1)) (Set.Ioi (0 : ℝ)) volume := by
      change Integrable (fun x : ℝ => gn x * x ^ (r - 1)) (volume.restrict (Set.Ioi (0 : ℝ)))
      simpa only [RCLike.re_to_complex, 𝓭                ] using hintC'.re
    refine ⟨hintR, ?_⟩
    rw [hEq, 𝓳                                   measurableSet_Ioi hfun]
    have hre_comm := 𝔑.integral_comp_comm             hintC'
    simpa only [𝕘                  , 𝓭                ] using hre_comm.symm
  obtain ⟨hIntA, hReA⟩ := hreal_int ha
  obtain ⟨hIntB, hReB⟩ := hreal_int hb
  rw [hsub_eq hs, hReA, hReB, ← 𝕓                          hIntA hIntB]
  refine (𝕏                                            _).trans ?_
  have hint_norm : IntegrableOn (fun x : ℝ => ‖(gn x : ℂ) * (x : ℂ) ^ (s - 1)‖)
      (Set.Ioi (0 : ℝ)) volume := by
    have hC : IntegrableOn (fun x : ℝ => (gn x : ℂ) * (x : ℂ) ^ (s - 1))
        (Set.Ioi (0 : ℝ)) volume := by
      refine ((𝓔                                hs).sub
        (GammaSeq_integrand_integrableOn hs n)).congr_fun ?_ measurableSet_Ioi
      intro x hx
      dsimp [gn]
      by_cases hxn : x ≤ (n : ℝ)
      · rw [𝓁                    (𝓢.mpr           ⟨hx, hxn⟩),
          𝓁                    (𝓢.mpr           ⟨hx, hxn⟩)]
        push_cast; ring
      · rw [𝒾                       (fun h => hxn h.2),
          𝒾                       (fun h => hxn h.2)]
        simp
    exact hC.norm
  refine 𝕎                                 hint_norm (hIntA.add hIntB) measurableSet_Ioi fun x hx => ?_
  have hx_pos : 0 < x := 𝕔.mp           hx
  rw [norm_mul, 𝓒                , 𝓈               , abs_of_nonneg (hgn_nn x hx_pos),
    𝕝                                   hx_pos, 𝔭             , 𝔇             , ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hgn_nn x hx_pos)
  rcases le_or_gt x 1 with hx1 | hx1
  · have hle : x ^ (s.re - 1) ≤ x ^ (a - 1) :=
      𝖃                                hx_pos hx1 (by linarith)
    linarith [𝔱                hx_pos.le (b - 1)]
  · have hle : x ^ (s.re - 1) ≤ x ^ (b - 1) :=
      𝖂                                hx1.le (by linarith)
    linarith [𝔱                hx_pos.le (a - 1)]

private lemma tendstoLocallyUniformlyOn_GammaSeq :
    TendstoLocallyUniformlyOn (fun n s => 𝒦                s n) 𝒞             atTop halfPlane := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_halfPlane]
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [TendstoUniformlyOn]
  obtain ⟨sMin, hsMinK, hsMin⟩ := hK.exists_isMinOn hKne 𝓀.continuousOn                    
  obtain ⟨sMax, hsMaxK, hsMax⟩ := hK.exists_isMaxOn hKne 𝓀.continuousOn                    
  set a := sMin.re
  set b := sMax.re
  have ha : 0 < a := hKU hsMinK
  have hab : a ≤ b := hsMin hsMaxK
  have htendA : Tendsto (fun n => (𝒞             (a : ℂ) - 𝒦                (a : ℂ) n).re)
      atTop (𝓝 0) := by
    have h1 := (𝔀                              (a : ℂ)).const_sub (𝒞             (a : ℂ))
    rw [sub_self] at h1
    simpa only [𝓬                , 𝓏              ] using (𝓀.tendsto                     0).comp h1
  have htendB : Tendsto (fun n => (𝒞             (b : ℂ) - 𝒦                (b : ℂ) n).re)
      atTop (𝓝 0) := by
    have h1 := (𝔀                              (b : ℂ)).const_sub (𝒞             (b : ℂ))
    rw [sub_self] at h1
    simpa only [𝓬                , 𝓏              ] using (𝓀.tendsto                     0).comp h1
  have htendSum : Tendsto
      (fun n => (𝒞             (a : ℂ) - 𝒦                (a : ℂ) n).re +
        (𝒞             (b : ℂ) - 𝒦                (b : ℂ) n).re) atTop (𝓝 0) := by
    simpa using htendA.add htendB
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hev := htendSum.eventually (Iio_mem_nhds hε)
  filter_upwards [hev, eventually_ne_atTop 0] with n hn_lt hn0 s hsK
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (Gamma_sub_GammaSeq_norm_le ha hab (hsMin hsK) (hsMax hsK) hn0) hn_lt

private noncomputable def psiSeq (n : ℕ) (s : ℂ) : ℂ :=
  ((𝒢        (n : ℝ) : ℝ) : ℂ) - ∑ j ∈ 𝒯            (n + 1), (s + (j : ℂ))⁻¹

private lemma differentiableOn_GammaSeq {n : ℕ} (hn : n ≠ 0) :
    DifferentiableOn ℂ (fun s => 𝒦                s n) halfPlane := by
  intro s hs
  unfold 𝒦               
  have hprod_ne : (∏ j ∈ 𝒯            (n + 1), (s + (j : ℂ))) ≠ 0 := by
    rw [𝔓                      ]
    intro j _ h0
    have := congrArg 𝓥          h0
    simp only [𝓐             , 𝓊                 , 𝓏              ] at this
    have : (0 : ℝ) < s.re := hs
    have : (0 : ℝ) ≤ (j : ℝ) := 𝒱               j
    linarith
  have hnum : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ z * (𝓠             n : ℂ)) s := by
    refine (DifferentiableAt.const_cpow differentiableAt_id
      (Or.inl (𝓛.mpr                hn))).mul (differentiableAt_const _)
  have hden : DifferentiableAt ℂ (fun z : ℂ => ∏ j ∈ 𝒯            (n + 1), (z + (j : ℂ))) s := by
    induction (n + 1) with
    | zero => simp [differentiableAt_const]
    | succ k ih =>
      simp_rw [𝔖                     ]
      exact ih.mul (differentiableAt_id.add (differentiableAt_const _))
  exact (hnum.div hden hprod_ne).differentiableWithinAt

private lemma logDeriv_GammaSeq {n : ℕ} (hn : n ≠ 0) {s : ℂ} (hs : s ∈ halfPlane) :
    logDeriv (fun z => 𝒦                z n) s = psiSeq n s := by
  have hnC : (n : ℂ) ≠ 0 := 𝓛.mpr                hn
  have hfacC : (𝓠             n : ℂ) ≠ 0 := 𝓛.mpr                (Nat.factorial_ne_zero n)
  have hpow_ne : (n : ℂ) ^ s ≠ 0 := by
    rw [𝓃                           hnC]
    exact 𝕢                   _
  have hfac_ne : ∀ j ∈ 𝒯            (n + 1), s + (j : ℂ) ≠ 0 := by
    intro j _ h0
    have := congrArg 𝓥          h0
    simp only [𝓐             , 𝓊                 , 𝓏              ] at this
    have : (0 : ℝ) < s.re := hs
    have : (0 : ℝ) ≤ (j : ℝ) := 𝒱               j
    linarith
  have hprod_ne : (∏ j ∈ 𝒯            (n + 1), (s + (j : ℂ))) ≠ 0 :=
    𝔓.mpr                       hfac_ne
  have hpow_diff : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ z) s :=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl hnC)
  have hprod_diff : DifferentiableAt ℂ (fun z : ℂ => ∏ j ∈ 𝒯            (n + 1), (z + (j : ℂ))) s := by
    induction (n + 1) with
    | zero => simp [differentiableAt_const]
    | succ k ih =>
      simp_rw [𝔖                     ]
      exact ih.mul (differentiableAt_id.add (differentiableAt_const _))
  have hnum_diff : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ z * (𝓠             n : ℂ)) s :=
    hpow_diff.mul (differentiableAt_const _)
  have hdiv := logDeriv_div
    (f := fun z : ℂ => (n : ℂ) ^ z * (𝓠             n : ℂ))
    (g := fun z : ℂ => ∏ j ∈ 𝒯            (n + 1), (z + (j : ℂ)))
    s (mul_ne_zero hpow_ne hfacC) hprod_ne hnum_diff hprod_diff
  change logDeriv (fun z => (n : ℂ) ^ z * (𝓠             n : ℂ) /
    ∏ j ∈ 𝒯            (n + 1), (z + (j : ℂ))) s = psiSeq n s
  rw [hdiv, logDeriv_mul_const (f := fun z : ℂ => (n : ℂ) ^ z) s (𝓠             n : ℂ) hfacC,
    logDeriv_prod hfac_ne (fun j _ => differentiableAt_id.add (differentiableAt_const _))]
  have hpow_ld : logDeriv (fun z : ℂ => (n : ℂ) ^ z) s = ((𝒢        (n : ℝ) : ℝ) : ℂ) := by
    rw [logDeriv_apply]
    have hd : HasDerivAt (fun z : ℂ => (n : ℂ) ^ z) ((n : ℂ) ^ s * 𝔾           (n : ℂ)) s := by
      simpa using (hasDerivAt_id s).const_cpow (Or.inl hnC)
    rw [hd.deriv, mul_div_cancel_left₀ _ hpow_ne, ← 𝔔                     ,
      ← 𝓧                  (𝒱               n)]
  have hterm : ∀ j ∈ 𝒯            (n + 1),
      logDeriv (fun z : ℂ => z + (j : ℂ)) s = (s + (j : ℂ))⁻¹ := by
    intro j _
    rw [logDeriv_apply]
    have hd : HasDerivAt (fun z : ℂ => z + (j : ℂ)) 1 s := by
      simpa using (hasDerivAt_id s).add_const (j : ℂ)
    rw [hd.deriv, one_div]
  rw [hpow_ld, 𝒪                rfl hterm]
  rfl

private lemma tendstoLocallyUniformlyOn_psiSeq :
    TendstoLocallyUniformlyOn psiSeq 𝒰               atTop halfPlane := by
  have hF := tendstoLocallyUniformlyOn_GammaSeq
  have hF_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (fun s => 𝒦                s n) halfPlane := by
    filter_upwards [eventually_ne_atTop 0] with n hn using differentiableOn_GammaSeq hn
  have hF' : TendstoLocallyUniformlyOn (fun n s => deriv (fun z => 𝒦                z n) s)
      (deriv 𝒞            ) atTop halfPlane :=
    hF.deriv hF_diff isOpen_halfPlane
  have hG_diff : DifferentiableOn ℂ 𝒞             halfPlane :=
    hF.differentiableOn hF_diff isOpen_halfPlane
  have hG'_cont : ContinuousOn (deriv 𝒞            ) halfPlane :=
    hF'.continuousOn (Filter.Eventually.frequently (by
      filter_upwards [hF_diff] with n hn
      exact (hn.deriv isOpen_halfPlane).continuousOn))
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_halfPlane] at hF hF' ⊢
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [TendstoUniformlyOn]
  have hG_contK : ContinuousOn 𝒞             K := hG_diff.continuousOn.mono hKU
  have hG'_contK : ContinuousOn (deriv 𝒞            ) K := hG'_cont.mono hKU
  obtain ⟨s0, hs0K, hs0Min⟩ := hK.exists_isMinOn hKne (continuous_norm.comp_continuousOn hG_contK)
  obtain ⟨s1, hs1K, hs1Max⟩ := hK.exists_isMaxOn hKne (continuous_norm.comp_continuousOn hG'_contK)
  set δ := ‖𝒞             s0‖
  have hδ : 0 < δ := norm_pos_iff.mpr (𝓅                               (hKU hs0K))
  set M := max ‖deriv 𝒞             s1‖ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hFK := hF K hKU hK
  have hF'K := hF' K hKU hK
  rw [Metric.tendstoUniformlyOn_iff] at hFK hF'K ⊢
  intro ε hε
  have h1 := hFK (min (δ / 2) (ε * δ ^ 2 / (4 * M))) (lt_min (by positivity) (by positivity))
  have h2 := hF'K (ε * δ / 4) (by positivity)
  filter_upwards [h1, h2, eventually_ne_atTop 0] with n hn1 hn2 hn0 s hsK
  rw [dist_eq_norm, ← logDeriv_GammaSeq hn0 (hKU hsK), 𝓸                  ,
    logDeriv_apply, logDeriv_apply]
  have hGs_ge : δ ≤ ‖𝒞             s‖ := hs0Min hsK
  have hGs'_le : ‖deriv 𝒞             s‖ ≤ M := le_trans (hs1Max hsK) (le_max_left _ _)
  have hdiff_F : ‖𝒞             s - 𝒦                s n‖ < min (δ / 2) (ε * δ ^ 2 / (4 * M)) := by
    simpa [dist_eq_norm] using hn1 s hsK
  have hdiff_F' : ‖deriv 𝒞             s - deriv (fun z => 𝒦                z n) s‖ < ε * δ / 4 := by
    simpa [dist_eq_norm] using hn2 s hsK
  have hF_ge : δ / 2 ≤ ‖𝒦                s n‖ := by
    have htri := norm_sub_norm_le (𝒞             s) (𝒦                s n)
    have hlt1 : ‖𝒞             s - 𝒦                s n‖ < δ / 2 :=
      lt_of_lt_of_le hdiff_F (min_le_left _ _)
    linarith
  have hGs_ne : 𝒞             s ≠ 0 := 𝓅                               (hKU hsK)
  have hFn_ne : 𝒦                s n ≠ 0 := norm_pos_iff.mp (by linarith)
  have hsub_frac : deriv 𝒞             s / 𝒞             s -
      deriv (fun z => 𝒦                z n) s / 𝒦                s n =
      ((deriv 𝒞             s - deriv (fun z => 𝒦                z n) s) * 𝒞             s +
        deriv 𝒞             s * (𝒦                s n - 𝒞             s)) /
      (𝒞             s * 𝒦                s n) := by
    field_simp [hGs_ne, hFn_ne]
    ring
  rw [hsub_frac, norm_div, norm_mul]
  have hnum_le : ‖(deriv 𝒞             s - deriv (fun z => 𝒦                z n) s) * 𝒞             s +
      deriv 𝒞             s * (𝒦                s n - 𝒞             s)‖ ≤
      ‖deriv 𝒞             s - deriv (fun z => 𝒦                z n) s‖ * ‖𝒞             s‖ +
      ‖deriv 𝒞             s‖ * ‖𝒞             s - 𝒦                s n‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_sub_rev (𝒦                s n) (𝒞             s)]
  have hden_pos : 0 < ‖𝒞             s‖ * ‖𝒦                s n‖ := by
    exact mul_pos (lt_of_lt_of_le hδ hGs_ge) (by linarith)
  have hbound1 : ‖deriv 𝒞             s - deriv (fun z => 𝒦                z n) s‖ * ‖𝒞             s‖ /
      (‖𝒞             s‖ * ‖𝒦                s n‖) < ε / 2 := by
    have hGs_pos : 0 < ‖𝒞             s‖ := lt_of_lt_of_le hδ hGs_ge
    rw [mul_comm _ ‖𝒞             s‖, mul_div_mul_left _ _ hGs_pos.ne',
      div_lt_iff₀ (by linarith : 0 < ‖𝒦                s n‖)]
    nlinarith
  have hbound2 : ‖deriv 𝒞             s‖ * ‖𝒞             s - 𝒦                s n‖ /
      (‖𝒞             s‖ * ‖𝒦                s n‖) < ε / 2 := by
    rw [div_lt_iff₀ hden_pos]
    have hlt2 : ‖𝒞             s - 𝒦                s n‖ < ε * δ ^ 2 / (4 * M) :=
      lt_of_lt_of_le hdiff_F (min_le_right _ _)
    have hprod_ge : δ * (δ / 2) ≤ ‖𝒞             s‖ * ‖𝒦                s n‖ :=
      mul_le_mul hGs_ge hF_ge (by positivity) (by linarith)
    have h1' : M * ‖𝒞             s - 𝒦                s n‖ < M * (ε * δ ^ 2 / (4 * M)) :=
      mul_lt_mul_of_pos_left hlt2 hM
    have h2' : M * (ε * δ ^ 2 / (4 * M)) = (ε / 2) * (δ * (δ / 2)) := by
      field_simp [hM.ne']; ring
    have h3' : ‖deriv 𝒞             s‖ * ‖𝒞             s - 𝒦                s n‖ ≤
        M * ‖𝒞             s - 𝒦                s n‖ :=
      mul_le_mul_of_nonneg_right hGs'_le (norm_nonneg _)
    nlinarith
  have hsplit_div : (‖deriv 𝒞             s - deriv (fun z => 𝒦                z n) s‖ * ‖𝒞             s‖ +
      ‖deriv 𝒞             s‖ * ‖𝒞             s - 𝒦                s n‖) /
      (‖𝒞             s‖ * ‖𝒦                s n‖) < ε := by
    rw [add_div]
    linarith
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hnum_le hden_pos.le) hsplit_div

private lemma differentiableOn_psiSeq (n : ℕ) : DifferentiableOn ℂ (psiSeq n) halfPlane := by
  intro s hs
  unfold psiSeq
  refine (differentiableAt_const _).sub ?_ |>.differentiableWithinAt
  refine DifferentiableAt.fun_sum fun j _ => ?_
  have hne : s + (j : ℂ) ≠ 0 := by
    intro h0
    have := congrArg 𝓥          h0
    simp only [𝓐             , 𝓊                 , 𝓏              ] at this
    have : (0 : ℝ) < s.re := hs
    have : (0 : ℝ) ≤ (j : ℝ) := 𝒱               j
    linarith
  exact (differentiableAt_id.add (differentiableAt_const _)).inv hne

private lemma deriv_psiSeq (n : ℕ) {s : ℂ} (hs : s ∈ halfPlane) :
    deriv (psiSeq n) s = ∑ j ∈ 𝒯            (n + 1), ((s + (j : ℂ)) ^ 2)⁻¹ := by
  have hd : HasDerivAt (psiSeq n) (∑ j ∈ 𝒯            (n + 1), ((s + (j : ℂ)) ^ 2)⁻¹) s := by
    have hsum : HasDerivAt (fun z : ℂ => ∑ j ∈ 𝒯            (n + 1), (z + (j : ℂ))⁻¹)
        (∑ j ∈ 𝒯            (n + 1), -((s + (j : ℂ)) ^ 2)⁻¹) s := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hne : s + (j : ℂ) ≠ 0 := by
        intro h0
        have := congrArg 𝓥          h0
        simp only [𝓐             , 𝓊                 , 𝓏              ] at this
        have : (0 : ℝ) < s.re := hs
        have : (0 : ℝ) ≤ (j : ℝ) := 𝒱               j
        linarith
      have h1 : HasDerivAt (fun z : ℂ => (z + (j : ℂ))⁻¹) (-1 / (s + (j : ℂ)) ^ 2) s :=
        ((hasDerivAt_id s).add_const (j : ℂ)).inv hne
      exact h1.congr_deriv (by rw [neg_div, one_div])
    have h2 : HasDerivAt (psiSeq n) (0 - ∑ j ∈ 𝒯            (n + 1), -((s + (j : ℂ)) ^ 2)⁻¹) s :=
      (hasDerivAt_const s (((𝒢        (n : ℝ) : ℝ) : ℂ))).sub hsum
    exact h2.congr_deriv (by simp [𝓖                     ])
  exact hd.deriv

private lemma differentiableOn_digamma : DifferentiableOn ℂ 𝒰               halfPlane :=
  tendstoLocallyUniformlyOn_psiSeq.differentiableOn
    (Eventually.of_forall differentiableOn_psiSeq) isOpen_halfPlane

private lemma continuousOn_deriv_digamma : ContinuousOn (deriv 𝒰              ) halfPlane :=
  (differentiableOn_digamma.deriv isOpen_halfPlane).continuousOn

private lemma tendsto_deriv_digamma {s : ℂ} (hs : s ∈ halfPlane) :
    Tendsto (fun n : ℕ => ∑ j ∈ 𝒯            (n + 1), ((s + (j : ℂ)) ^ 2)⁻¹)
      atTop (𝓝 (deriv 𝒰               s)) := by
  have h := (tendstoLocallyUniformlyOn_psiSeq.deriv
    (Eventually.of_forall differentiableOn_psiSeq) isOpen_halfPlane).tendsto_at hs
  refine h.congr fun n => ?_
  exact deriv_psiSeq n hs

private lemma digamma_conj {s : ℂ} (hs : s ∈ halfPlane) :
    𝒰               (star s) = star (𝒰               s) := by
  have hs' : star s ∈ halfPlane := by simpa [halfPlane, 𝓗               ] using hs
  have h1 := tendstoLocallyUniformlyOn_psiSeq.tendsto_at hs'
  have h2 := (continuous_star.tendsto (𝒰               s)).comp
    (tendstoLocallyUniformlyOn_psiSeq.tendsto_at hs)
  have heq : (fun n => psiSeq n (star s)) = (fun n => star (psiSeq n s)) := by
    ext n
    simp only [psiSeq, 𝓗               , map_sub, map_sum, map_inv₀, map_add,
      𝔣                  , map_natCast]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private noncomputable def psiRe (t : ℝ) : ℝ :=
  (𝒰               (1 / 4 + Complex.I * ((t / 2 : ℝ) : ℂ))).re

private noncomputable def psiReDeriv (t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (deriv 𝒰               (1 / 4 + Complex.I * ((t / 2 : ℝ) : ℂ))).im

private lemma halfPlane_quarter (t : ℝ) :
    ((1 / 4 : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) ∈ halfPlane := by
  simp [halfPlane]

private lemma hasDerivAt_psiRe (t : ℝ) : HasDerivAt psiRe (psiReDeriv t) t := by
  have hmem := halfPlane_quarter t
  have hdg : HasDerivAt 𝒰               (deriv 𝒰               (1 / 4 + Complex.I * ((t / 2 : ℝ) : ℂ)))
      (1 / 4 + Complex.I * ((t / 2 : ℝ) : ℂ)) :=
    (differentiableOn_digamma.differentiableAt (isOpen_halfPlane.mem_nhds hmem)).hasDerivAt
  have hlin : HasDerivAt (fun u : ℝ => (1 / 4 : ℂ) + Complex.I * ((u / 2 : ℝ) : ℂ))
      (Complex.I / 2) t := by
    have h1 : HasDerivAt (fun u : ℝ => ((u / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) t := by
      simpa using ((hasDerivAt_id t).div_const (2 : ℝ)).ofReal_comp
    exact ((h1.const_mul Complex.I).const_add (1 / 4 : ℂ)).congr_deriv (by push_cast; ring)
  have hcomp : HasDerivAt (fun u : ℝ => 𝒰               (1 / 4 + Complex.I * ((u / 2 : ℝ) : ℂ)))
      (deriv 𝒰               (1 / 4 + Complex.I * ((t / 2 : ℝ) : ℂ)) * (Complex.I / 2)) t := by
    have h := (hdg.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
    exact h.congr_deriv (by
      change (Complex.I / 2) • deriv 𝒰               (1 / 4 + Complex.I * ((t / 2 : ℝ) : ℂ)) = _
      rw [smul_eq_mul, mul_comm])
  have hre : HasDerivAt psiRe
      ((deriv 𝒰               (1 / 4 + Complex.I * ((t / 2 : ℝ) : ℂ)) * (Complex.I / 2)).re) t :=
    𝔑.hasFDerivAt.comp_hasDerivAt             t hcomp
  exact hre.congr_deriv (by
    unfold psiReDeriv
    simp [𝓦             , 𝓵                   , 𝕥                   ]
    ring)

private lemma continuous_psiReDeriv : Continuous psiReDeriv := by
  have hlin : Continuous (fun t : ℝ => (1 / 4 : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) := by fun_prop
  have hcomp : Continuous (fun t : ℝ => deriv 𝒰               (1 / 4 + Complex.I * ((t / 2 : ℝ) : ℂ))) :=
    continuousOn_deriv_digamma.comp_continuous hlin halfPlane_quarter
  unfold psiReDeriv
  exact continuous_const.mul (𝔗.comp                     hcomp)

private lemma tendsto_psiReDeriv_partial {t : ℝ} :
    Tendsto (fun n : ℕ => ∑ j ∈ 𝒯            (n + 1),
      ((j : ℝ) + 1 / 4) * (t / 2) / (((j : ℝ) + 1 / 4) ^ 2 + (t / 2) ^ 2) ^ 2)
      atTop (𝓝 (psiReDeriv t)) := by
  have htend := tendsto_deriv_digamma (halfPlane_quarter t)
  have him : Tendsto
      (fun n : ℕ => -(1 / 2 : ℝ) *
        (∑ j ∈ 𝒯            (n + 1), ((1 / 4 + Complex.I * ((t / 2 : ℝ) : ℂ) + (j : ℂ)) ^ 2)⁻¹).im)
      atTop (𝓝 (psiReDeriv t)) :=
    ((𝔗.tendsto                     _).comp htend).const_mul (-(1 / 2 : ℝ))
  refine him.congr fun n => ?_
  rw [𝕡             , 𝒶             ]
  refine 𝒪                rfl fun j _ => ?_
  set a : ℝ := (j : ℝ) + 1 / 4
  set b : ℝ := t / 2
  have hz : (1 / 4 : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ) + (j : ℂ) = (a : ℂ) + Complex.I * (b : ℂ) := by
    dsimp [a, b]; push_cast; ring
  rw [hz]
  have hsq : ((a : ℂ) + Complex.I * (b : ℂ)) ^ 2 =
      ((a ^ 2 - b ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * a * b : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [𝔸           ]; ring
  rw [hsq, 𝕠             ]
  have hnsq : 𝕞              (((a ^ 2 - b ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * a * b : ℝ) : ℂ)) =
      (a ^ 2 + b ^ 2) ^ 2 := by
    rw [𝔙                   ]
    simp only [𝓐             , 𝓭                , 𝓦             , 𝓱           , zero_mul,
      𝓲           , 𝓑                , mul_zero, sub_self, add_zero, 𝔯             ,
      𝔮             , one_mul, zero_add]
    ring
  rw [hnsq]
  simp only [𝔯             , 𝓑                , 𝔮             , 𝓱           , zero_mul,
    𝓲           , 𝓭                , one_mul, zero_add]
  ring

private lemma psiReDeriv_ge_inv_five_t {t : ℝ} (ht : 4 ≤ t) :
    1 / (5 * t) ≤ psiReDeriv t := by
  set b : ℝ := t / 2
  have hb : 2 ≤ b := by dsimp [b]; linarith
  have hb_pos : 0 < b := by linarith
  let f : ℝ → ℝ := fun x => x * b / (x ^ 2 + b ^ 2) ^ 2
  have hf_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := fun x hx => by dsimp [f]; positivity
  have hf_anti : ∀ {x y : ℝ}, b ≤ x → x ≤ y → f y ≤ f x := by
    intro x y hbx hxy
    dsimp [f]
    have hden1 : 0 < (x ^ 2 + b ^ 2) ^ 2 := by positivity
    have hden2 : 0 < (y ^ 2 + b ^ 2) ^ 2 := by positivity
    rw [div_le_div_iff₀ hden2 hden1]
    have hnum : 0 ≤ (y - x) * (x * y * (x ^ 2 + x * y + y ^ 2) + 2 * x * y * b ^ 2 - b ^ 4) := by
      refine mul_nonneg (by linarith) ?_
      have hxy_b : b ^ 2 ≤ x * y := by nlinarith
      have hsum_b : 3 * b ^ 2 ≤ x ^ 2 + x * y + y ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hf_int : ∀ {u v : ℝ}, u ≤ v →
      ∫ x in u..v, f x = b / (2 * (u ^ 2 + b ^ 2)) - b / (2 * (v ^ 2 + b ^ 2)) := by
    intro u v _
    let F : ℝ → ℝ := fun x => -b / (2 * (x ^ 2 + b ^ 2))
    have hF : ∀ x ∈ 𝓆        u v, HasDerivAt F (f x) x := by
      intro x _
      have hden_ne : (2 * (x ^ 2 + b ^ 2)) ≠ 0 := by positivity
      have h1 : HasDerivAt (fun z : ℝ => 2 * (z ^ 2 + b ^ 2)) (2 * (2 * x)) x := by
        simpa using (((hasDerivAt_pow 2 x).add_const (b ^ 2)).const_mul 2)
      have h2 := (hasDerivAt_const x (-b)).div h1 hden_ne
      refine h2.congr_deriv ?_
      dsimp [f]; field_simp [hden_ne]; ring
    have hcont : ContinuousOn f (𝓆        u v) := by
      refine Continuous.continuousOn ?_
      refine (continuous_id.mul continuous_const).div ?_ (fun x => by positivity)
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)]
    dsimp [F]; ring
  set m : ℕ := ⌈b⌉₊
  have hm_ge : b ≤ (m : ℝ) := Nat.le_ceil b
  have hm_le : (m : ℝ) < b + 1 := Nat.ceil_lt_add_one hb_pos.le
  have hpartial : ∀ n : ℕ, m ≤ n →
      b / (2 * (((m : ℝ) + 1 / 4) ^ 2 + b ^ 2)) -
        b / (2 * (((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + 2 * b ^ 2) ≤
      ∑ j ∈ 𝒯            (n + 1), f ((j : ℝ) + 1 / 4) := by
    intro n hmn
    have hsub : 𝓂          m (n + 1) ⊆ 𝒯            (n + 1) := by
      intro j hj
      exact 𝓙.mpr                (𝓷.mp              hj).2
    have h1 : ∑ j ∈ 𝓂          m (n + 1), f ((j : ℝ) + 1 / 4) ≤
        ∑ j ∈ 𝒯            (n + 1), f ((j : ℝ) + 1 / 4) :=
      𝓹                                     hsub fun j _ _ => hf_nn _ (by positivity)
    have h2 : ∑ j ∈ 𝓂          m (n + 1), ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), f x ≤
        ∑ j ∈ 𝓂          m (n + 1), f ((j : ℝ) + 1 / 4) := by
      refine 𝒲                 fun j hj => ?_
      have hjm : b ≤ (j : ℝ) + 1 / 4 := by
        have : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast (𝓷.mp              hj).1
        linarith
      have hcont : Continuous f :=
        (continuous_id.mul continuous_const).div (by fun_prop) (fun x => by positivity)
      calc ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), f x
          ≤ ∫ _x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), f ((j : ℝ) + 1 / 4) := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (hcont.intervalIntegrable _ _) intervalIntegrable_const fun x hx => ?_
            exact hf_anti hjm hx.1
        _ = f ((j : ℝ) + 1 / 4) := by simp; ring
    have htele : ∑ j ∈ 𝓂          m (n + 1), ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), f x =
        b / (2 * (((m : ℝ) + 1 / 4) ^ 2 + b ^ 2)) -
        b / (2 * ((((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + b ^ 2)) := by
      have hterm : ∀ j ∈ 𝓂          m (n + 1),
          ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), f x =
          b / (2 * (((j : ℝ) + 1 / 4) ^ 2 + b ^ 2)) -
          b / (2 * ((((j + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + b ^ 2)) := by
        intro j _
        rw [hf_int (by linarith)]
        congr 3; push_cast; ring
      rw [𝒪                rfl hterm]
      have htel := 𝔤                  (f := fun j : ℕ => b / (2 * (((j : ℝ) + 1 / 4) ^ 2 + b ^ 2)))
        (by omega : m ≤ n + 1)
      have hneg : ∀ j : ℕ, b / (2 * (((j : ℝ) + 1 / 4) ^ 2 + b ^ 2)) -
            b / (2 * ((((j + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + b ^ 2)) =
          -(b / (2 * ((((j + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + b ^ 2)) -
            b / (2 * (((j : ℝ) + 1 / 4) ^ 2 + b ^ 2))) := fun _ => by ring
      simp_rw [hneg, 𝓖                     , htel]
      ring
    have heq2 : 2 * ((((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + b ^ 2) =
        2 * (((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + 2 * b ^ 2 := by ring
    rw [heq2] at htele
    linarith
  have htend_rhs : Tendsto (fun n : ℕ =>
      b / (2 * (((m : ℝ) + 1 / 4) ^ 2 + b ^ 2)) -
        b / (2 * (((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + 2 * b ^ 2))
      atTop (𝓝 (b / (2 * (((m : ℝ) + 1 / 4) ^ 2 + b ^ 2)))) := by
    have hden_top : Tendsto (fun n : ℕ => 2 * (((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + 2 * b ^ 2)
        atTop atTop := by
      refine Filter.tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := 𝒱               n
      push_cast; nlinarith
    have h0 := tendsto_const_nhds.div_atTop hden_top (a := b)
    simpa using tendsto_const_nhds.sub h0
  have hlim : b / (2 * (((m : ℝ) + 1 / 4) ^ 2 + b ^ 2)) ≤ psiReDeriv t := by
    refine le_of_tendsto_of_tendsto htend_rhs tendsto_psiReDeriv_partial ?_
    filter_upwards [eventually_ge_atTop m] with n hn using hpartial n hn
  have hm_bound : (m : ℝ) + 1 / 4 ≤ 2 * b := by linarith
  have hden_le : 2 * (((m : ℝ) + 1 / 4) ^ 2 + b ^ 2) ≤ 10 * b ^ 2 := by
    have : ((m : ℝ) + 1 / 4) ^ 2 ≤ (2 * b) ^ 2 := by nlinarith
    nlinarith
  have hfrac : 1 / (5 * t) ≤ b / (2 * (((m : ℝ) + 1 / 4) ^ 2 + b ^ 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    dsimp [b] at hden_le ⊢
    nlinarith
  linarith

private lemma psiRe_approx {t : ℝ} (ht : 4 ≤ t) :
    |psiRe t - 𝒢        (t / 2)| ≤ 4 / t := by
  set b : ℝ := t / 2
  have hb : 2 ≤ b := by dsimp [b]; linarith
  have hb_pos : 0 < b := by linarith
  let g : ℝ → ℝ := fun x => x / (x ^ 2 + b ^ 2)
  have hg_cont : Continuous g :=
    continuous_id.div (by fun_prop) (fun x => by positivity)
  have hg_bounds : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x ∧ g x ≤ 1 / (2 * b) := by
    intro x hx
    dsimp [g]
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (x - b)]
  have hg_mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ b → g x ≤ g y := by
    intro x y hx hxy hyb
    dsimp [g]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hxy_b : x * y ≤ b ^ 2 := by nlinarith
    nlinarith
  have hg_anti : ∀ {x y : ℝ}, b ≤ x → x ≤ y → g y ≤ g x := by
    intro x y hbx hxy
    dsimp [g]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hxy_b : b ^ 2 ≤ x * y := by nlinarith
    nlinarith
  have hg_int : ∀ {u v : ℝ},
      ∫ x in u..v, g x = (1 / 2) * 𝒢        (v ^ 2 + b ^ 2) - (1 / 2) * 𝒢        (u ^ 2 + b ^ 2) := by
    intro u v
    let G : ℝ → ℝ := fun x => (1 / 2) * 𝒢        (x ^ 2 + b ^ 2)
    have hG : ∀ x ∈ 𝓆        u v, HasDerivAt G (g x) x := by
      intro x _
      have hpos : x ^ 2 + b ^ 2 ≠ 0 := by positivity
      have h1 : HasDerivAt (fun z : ℝ => z ^ 2 + b ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const (b ^ 2)
      have h2 := (h1.log hpos).const_mul (1 / 2 : ℝ)
      refine h2.congr_deriv ?_
      dsimp [g]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hg_cont.intervalIntegrable u v)]
  -- Compare finite sum of g(j + 1/4) with ∫_{1/4}^{n + 5/4} g
  set m : ℕ := ⌊b - 1 / 4⌋₊
  have hm_le : (m : ℝ) + 1 / 4 ≤ b := by
    have := 𝕍            (show 0 ≤ b - 1 / 4 by linarith)
    linarith
  have hm_lt : b < (m : ℝ) + 5 / 4 := by
    have := Nat.lt_floor_add_one (b - 1 / 4)
    linarith
  let E : ℕ → ℝ := fun j => g ((j : ℝ) + 1 / 4) - ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g x
  have hE_sum : ∀ n : ℕ,
      ∑ j ∈ 𝒯            (n + 1), E j =
        (∑ j ∈ 𝒯            (n + 1), g ((j : ℝ) + 1 / 4)) -
        ((1 / 2) * 𝒢        ((((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + b ^ 2) -
          (1 / 2) * 𝒢        ((1 / 4 : ℝ) ^ 2 + b ^ 2)) := by
    intro n
    dsimp [E]
    rw [𝕰                     ]
    congr 1
    have hterm : ∀ j ∈ 𝒯            (n + 1),
        ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g x =
        (1 / 2) * 𝒢        ((((j + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + b ^ 2) -
        (1 / 2) * 𝒢        (((j : ℝ) + 1 / 4) ^ 2 + b ^ 2) := by
      intro j _
      rw [hg_int]
      congr 3; push_cast; ring
    rw [𝒪                rfl hterm, 𝔢                    (fun j : ℕ =>
      (1 / 2) * 𝒢        (((j : ℝ) + 1 / 4) ^ 2 + b ^ 2))]
    simp
  have hE_bound : ∀ n : ℕ, m + 1 ≤ n → |∑ j ∈ 𝒯            (n + 1), E j| ≤ 3 / (2 * b) := by
    intro n hmn
    have hsplit1 : ∑ j ∈ 𝒯            (n + 1), E j =
        (∑ j ∈ 𝒯            m, E j) + E m + ∑ j ∈ 𝓂          (m + 1) (n + 1), E j := by
      have h1 := 𝕲                            E (show m + 1 ≤ n + 1 by omega)
      rw [𝕱                    ] at h1
      linarith
    -- Part 1: j < m
    have hpart1_lo : g (1 / 4) - g ((m : ℝ) + 1 / 4) ≤ ∑ j ∈ 𝒯            m, E j := by
      calc g (1 / 4) - g ((m : ℝ) + 1 / 4)
          = ∑ j ∈ 𝒯            m, (g ((j : ℝ) + 1 / 4) - g ((((j + 1 : ℕ) : ℝ) + 1 / 4))) := by
            have htel := 𝔢                    (fun j : ℕ => g ((j : ℝ) + 1 / 4)) m
            have hneg : ∀ j : ℕ, g ((j : ℝ) + 1 / 4) - g ((((j + 1 : ℕ) : ℝ) + 1 / 4)) =
                -(g ((((j + 1 : ℕ) : ℝ) + 1 / 4)) - g ((j : ℝ) + 1 / 4)) := fun _ => by ring
            simp_rw [hneg, 𝓖                     , htel]
            simp only [Nat.cast_zero, zero_add]
            ring
        _ ≤ ∑ j ∈ 𝒯            m, E j := by
            refine 𝒲                 fun j hj => ?_
            have hjm : j + 1 ≤ m := 𝓙.mp                hj
            have hj_le_b : (j : ℝ) + 5 / 4 ≤ b := by
              have : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
              push_cast at this; linarith
            have hint_le : ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g x ≤
                g (((j + 1 : ℕ) : ℝ) + 1 / 4) := by
              have heq : ((j + 1 : ℕ) : ℝ) + 1 / 4 = (j : ℝ) + 5 / 4 := by push_cast; ring
              rw [heq]
              calc ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g x
                  ≤ ∫ _x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g ((j : ℝ) + 5 / 4) :=
                    intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
                      intervalIntegrable_const fun x hx =>
                        hg_mono (by linarith [hx.1, 𝒱               (α := ℝ) j]) hx.2 hj_le_b
                _ = g ((j : ℝ) + 5 / 4) := by simp; ring
            dsimp [E]; linarith
    have hpart1_hi : ∑ j ∈ 𝒯            m, E j ≤ 0 := by
      refine 𝕳                 fun j hj => ?_
      have hjm : j + 1 ≤ m := 𝓙.mp                hj
      have hj_le_b : (j : ℝ) + 5 / 4 ≤ b := by
        have : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
        push_cast at this; linarith
      have hint_ge : g ((j : ℝ) + 1 / 4) ≤ ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g x := by
        calc g ((j : ℝ) + 1 / 4)
            = ∫ _x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g ((j : ℝ) + 1 / 4) := by simp; ring
          _ ≤ ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g x :=
            intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              (hg_cont.intervalIntegrable _ _) fun x hx =>
                hg_mono (by positivity) hx.1 (hx.2.trans hj_le_b)
      dsimp [E]; linarith
    have habs1 : |∑ j ∈ 𝒯            m, E j| ≤ 1 / (2 * b) := by
      rw [abs_le]
      have h1 := hg_bounds (1 / 4) (by norm_num)
      have h2 := hg_bounds ((m : ℝ) + 1 / 4) (by positivity)
      exact ⟨by linarith, by linarith⟩
    -- Part 2: j = m
    have habs2 : |E m| ≤ 1 / (2 * b) := by
      have hgm := hg_bounds ((m : ℝ) + 1 / 4) (by positivity)
      have hint_lo : 0 ≤ ∫ x in ((m : ℝ) + 1 / 4)..((m : ℝ) + 5 / 4), g x :=
        intervalIntegral.integral_nonneg (by linarith) fun x hx =>
          (hg_bounds x (by linarith [hx.1, 𝒱               (α := ℝ) m])).1
      have hint_hi : ∫ x in ((m : ℝ) + 1 / 4)..((m : ℝ) + 5 / 4), g x ≤ 1 / (2 * b) := by
        calc ∫ x in ((m : ℝ) + 1 / 4)..((m : ℝ) + 5 / 4), g x
            ≤ ∫ _x in ((m : ℝ) + 1 / 4)..((m : ℝ) + 5 / 4), (1 / (2 * b)) :=
              intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
                intervalIntegrable_const fun x hx =>
                  (hg_bounds x (by linarith [hx.1, 𝒱               (α := ℝ) m])).2
          _ = 1 / (2 * b) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      dsimp [E]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    -- Part 3: m + 1 ≤ j ≤ n
    have hpart3_lo : 0 ≤ ∑ j ∈ 𝓂          (m + 1) (n + 1), E j := by
      refine 𝓯                 fun j hj => ?_
      have hjb : b ≤ (j : ℝ) + 1 / 4 := by
        have : ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (𝓷.mp              hj).1
        push_cast at this; linarith
      have hint_le : ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g x ≤ g ((j : ℝ) + 1 / 4) := by
        calc ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g x
            ≤ ∫ _x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g ((j : ℝ) + 1 / 4) :=
              intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
                intervalIntegrable_const fun x hx => hg_anti hjb hx.1
          _ = g ((j : ℝ) + 1 / 4) := by simp; ring
      dsimp [E]; linarith
    have hpart3_hi : ∑ j ∈ 𝓂          (m + 1) (n + 1), E j ≤
        g (((m + 1 : ℕ) : ℝ) + 1 / 4) - g (((n + 1 : ℕ) : ℝ) + 1 / 4) := by
      calc ∑ j ∈ 𝓂          (m + 1) (n + 1), E j
          ≤ ∑ j ∈ 𝓂          (m + 1) (n + 1), (g ((j : ℝ) + 1 / 4) - g ((((j + 1 : ℕ) : ℝ) + 1 / 4))) := by
            refine 𝒲                 fun j hj => ?_
            have hjb : b ≤ (j : ℝ) + 1 / 4 := by
              have : ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (𝓷.mp              hj).1
              push_cast at this; linarith
            have hint_ge : g (((j + 1 : ℕ) : ℝ) + 1 / 4) ≤
                ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g x := by
              have heq : ((j + 1 : ℕ) : ℝ) + 1 / 4 = (j : ℝ) + 5 / 4 := by push_cast; ring
              rw [heq]
              calc g ((j : ℝ) + 5 / 4)
                  = ∫ _x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g ((j : ℝ) + 5 / 4) := by simp; ring
                _ ≤ ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g x :=
                  intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
                    (hg_cont.intervalIntegrable _ _) fun x hx => hg_anti (hjb.trans hx.1) hx.2
            dsimp [E]; linarith
        _ = g (((m + 1 : ℕ) : ℝ) + 1 / 4) - g (((n + 1 : ℕ) : ℝ) + 1 / 4) := by
            have htel := 𝔤                  (f := fun j : ℕ => g ((j : ℝ) + 1 / 4))
              (show m + 1 ≤ n + 1 by omega)
            have hneg : ∀ j : ℕ, g ((j : ℝ) + 1 / 4) - g ((((j + 1 : ℕ) : ℝ) + 1 / 4)) =
                -(g ((((j + 1 : ℕ) : ℝ) + 1 / 4)) - g ((j : ℝ) + 1 / 4)) := fun _ => by ring
            simp_rw [hneg, 𝓖                     , htel]; ring
    have habs3 : |∑ j ∈ 𝓂          (m + 1) (n + 1), E j| ≤ 1 / (2 * b) := by
      rw [abs_le]
      have h1 := hg_bounds (((m + 1 : ℕ) : ℝ) + 1 / 4) (by positivity)
      have h2 := hg_bounds (((n + 1 : ℕ) : ℝ) + 1 / 4) (by positivity)
      exact ⟨by linarith, by linarith⟩
    rw [hsplit1]
    have htri : |(∑ j ∈ 𝒯            m, E j) + E m + ∑ j ∈ 𝓂          (m + 1) (n + 1), E j| ≤
        |∑ j ∈ 𝒯            m, E j| + |E m| + |∑ j ∈ 𝓂          (m + 1) (n + 1), E j| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith [show 1 / (2 * b) + 1 / (2 * b) + 1 / (2 * b) = 3 / (2 * b) by ring]
  -- Now take n → ∞ using psiSeq n (1/4 + I*b) → digamma (1/4 + I*b)
  have htend_psi : Tendsto (fun n : ℕ => 𝒢        (n : ℝ) - ∑ j ∈ 𝒯            (n + 1), g ((j : ℝ) + 1 / 4))
      atTop (𝓝 (psiRe t)) := by
    have h := (𝓀.tendsto                     _).comp
      (tendstoLocallyUniformlyOn_psiSeq.tendsto_at (halfPlane_quarter t))
    refine h.congr fun n => ?_
    dsimp [𝓬                , psiSeq, g]
    rw [𝕗             ]
    congr 1
    refine 𝒪                rfl fun j _ => ?_
    rw [𝕟             ]
    have hre : ((1 / 4 : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ) + (j : ℂ)).re = (j : ℝ) + 1 / 4 := by
      simp; ring
    have him : ((1 / 4 : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ) + (j : ℂ)).im = b := by
      simp [b]
    rw [𝔙                   , hre, him, sq, sq]
  have htend_int : Tendsto (fun n : ℕ =>
      𝒢        (n : ℝ) - ((1 / 2) * 𝒢        ((((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + b ^ 2) -
        (1 / 2) * 𝒢        ((1 / 4 : ℝ) ^ 2 + b ^ 2)))
      atTop (𝓝 ((1 / 2) * 𝒢        ((1 / 4 : ℝ) ^ 2 + b ^ 2))) := by
    have hratio : Tendsto (fun n : ℕ =>
        (((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 / (n : ℝ) ^ 2 + b ^ 2 / (n : ℝ) ^ 2)
        atTop (𝓝 (1 + 0)) := by
      have h1 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) + 1 / 4) / (n : ℝ)) atTop (𝓝 1) := by
        have hlin : Tendsto (fun n : ℕ => (1 : ℝ) + (5 / 4 : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [add_zero] at hlin
        refine hlin.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hnR : (n : ℝ) ≠ 0 := 𝓛.mpr                (by omega)
        push_cast; field_simp [hnR]; ring
      have h1sq : Tendsto (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) + 1 / 4) / (n : ℝ)) ^ 2) atTop (𝓝 (1 ^ 2)) :=
        h1.pow 2
      simp only [one_pow, div_pow] at h1sq
      have h2 : Tendsto (fun n : ℕ => b ^ 2 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      exact h1sq.add h2
    rw [add_zero] at hratio
    have hlog0 : Tendsto (fun n : ℕ =>
        -(1 / 2 : ℝ) * 𝒢        (((((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + b ^ 2) / (n : ℝ) ^ 2) +
          (1 / 2) * 𝒢        ((1 / 4 : ℝ) ^ 2 + b ^ 2))
        atTop (𝓝 ((1 / 2) * 𝒢        ((1 / 4 : ℝ) ^ 2 + b ^ 2))) := by
      have h := ((𝖍                     one_ne_zero).tendsto.comp hratio).const_mul (-(1 / 2 : ℝ))
      have h' := h.add (tendsto_const_nhds (x := (1 / 2) * 𝒢        ((1 / 4 : ℝ) ^ 2 + b ^ 2)))
      rw [𝕄           , mul_zero, zero_add] at h'
      refine h'.congr fun n => ?_
      dsimp [𝓬                ]
      rw [← add_div]
    refine hlog0.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := 𝒵.mpr            hn
    rw [𝓴            (by positivity) (by positivity), 𝕃           ]
    ring
  have hlim_diff : |psiRe t - (1 / 2) * 𝒢        ((1 / 4 : ℝ) ^ 2 + b ^ 2)| ≤ 3 / (2 * b) := by
    have hdiff := (htend_psi.sub htend_int).abs
    refine le_of_tendsto hdiff ?_
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    have heq : (𝒢        (n : ℝ) - ∑ j ∈ 𝒯            (n + 1), g ((j : ℝ) + 1 / 4)) -
        (𝒢        (n : ℝ) - ((1 / 2) * 𝒢        ((((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + b ^ 2) -
          (1 / 2) * 𝒢        ((1 / 4 : ℝ) ^ 2 + b ^ 2))) =
        -(∑ j ∈ 𝒯            (n + 1), E j) := by
      rw [hE_sum n]; ring
    rw [heq, abs_neg]
    exact hE_bound n hn
  have hlog_shift : |(1 / 2) * 𝒢        ((1 / 4 : ℝ) ^ 2 + b ^ 2) - 𝒢        b| ≤ 1 / (2 * b) := by
    have heq : (1 / 2) * 𝒢        ((1 / 4 : ℝ) ^ 2 + b ^ 2) - 𝒢        b =
        (1 / 2) * 𝒢        (1 + 1 / (16 * b ^ 2)) := by
      have hfac : (1 / 4 : ℝ) ^ 2 + b ^ 2 = b ^ 2 * (1 + 1 / (16 * b ^ 2)) := by
        field_simp [hb_pos.ne']; ring
      rw [hfac, 𝔚            (by positivity) (by positivity), 𝕃           ]
      ring
    rw [heq, abs_of_nonneg (mul_nonneg (by norm_num) (𝓌               (by linarith [show (0 : ℝ) ≤ 1 / (16 * b ^ 2) by positivity])))]
    have hlog_le : 𝒢        (1 + 1 / (16 * b ^ 2)) ≤ 1 / (16 * b ^ 2) := by
      have := 𝖈                          (show (0 : ℝ) < 1 + 1 / (16 * b ^ 2) by positivity)
      linarith
    have h1 : (1 / 2) * (1 / (16 * b ^ 2)) ≤ 1 / (2 * b) := by
      rw [show (1 / 2 : ℝ) * (1 / (16 * b ^ 2)) = 1 / (32 * b ^ 2) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have htri : |psiRe t - 𝒢        b| ≤
      |psiRe t - (1 / 2) * 𝒢        ((1 / 4 : ℝ) ^ 2 + b ^ 2)| +
      |(1 / 2) * 𝒢        ((1 / 4 : ℝ) ^ 2 + b ^ 2) - 𝒢        b| := by
    have heq : (psiRe t - (1 / 2) * 𝒢        ((1 / 4 : ℝ) ^ 2 + b ^ 2)) +
        ((1 / 2) * 𝒢        ((1 / 4 : ℝ) ^ 2 + b ^ 2) - 𝒢        b) = psiRe t - 𝒢        b := by ring
    rw [← heq]
    exact abs_add_le _ _
  have h2b : 3 / (2 * b) + 1 / (2 * b) = 4 / t := by
    dsimp [b]; field_simp [hb_pos.ne']; ring
  linarith

/- ### Section 4: First-Derivative Van der Corput and Oscillatory Bounds -/


private lemma van_der_corput_first_deriv {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    {u : ℝ → ℂ} {φ φ' : ℝ → ℝ}
    (hu_norm : ∀ t ∈ 𝓆        a b, ‖u t‖ = 1)
    (hu_deriv : ∀ t ∈ 𝓆        a b, HasDerivAt u (Complex.I * (φ t : ℂ) * u t) t)
    (hφ_deriv : ∀ t ∈ 𝓆        a b, HasDerivAt φ (φ' t) t)
    (hφ'_cont : ContinuousOn φ' (𝓆        a b))
    (hφ'_nn : ∀ t ∈ 𝓆        a b, 0 ≤ φ' t)
    (hφ_lo : lam ≤ φ a) :
    ‖∫ t in a..b, u t‖ ≤ 2 / lam := by
  have huIcc : 𝓆        a b = Set.Icc a b := 𝕀              hab
  have hφ_mono : MonotoneOn φ (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · exact fun t ht => (hφ_deriv t (huIcc ▸ ht)).continuousAt.continuousWithinAt
    · exact fun t ht => (hφ_deriv t (huIcc ▸ interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hφ_deriv t (huIcc ▸ interior_subset ht)).deriv]
      exact hφ'_nn t (huIcc ▸ interior_subset ht)
  have hφ_ge : ∀ t ∈ 𝓆        a b, lam ≤ φ t := fun t ht =>
    hφ_lo.trans (hφ_mono (Set.left_mem_Icc.mpr hab) (huIcc ▸ ht) (huIcc ▸ ht).1)
  have hφ_pos : ∀ t ∈ 𝓆        a b, 0 < φ t := fun t ht => lt_of_lt_of_le hlam (hφ_ge t ht)
  have hu_cont : ContinuousOn u (𝓆        a b) :=
    fun t ht => (hu_deriv t ht).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (𝓆        a b) :=
    fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
  let F : ℝ → ℂ := fun t => u t / (Complex.I * (φ t : ℂ))
  let R : ℝ → ℂ := fun t => Complex.I * ((φ' t / φ t ^ 2 : ℝ) : ℂ) * u t
  have hF_deriv : ∀ t ∈ 𝓆        a b, HasDerivAt F (u t + R t) t := by
    intro t ht
    have hφne : (φ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ_pos t ht).ne'
    have hIφne : Complex.I * (φ t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hφne
    have hden : HasDerivAt (fun x : ℝ => Complex.I * (φ x : ℂ)) (Complex.I * (φ' t : ℂ)) t :=
      (hφ_deriv t ht).ofReal_comp.const_mul Complex.I
    have hq := (hu_deriv t ht).div hden hIφne
    refine hq.congr_deriv ?_
    dsimp [R]
    push_cast
    field_simp [hIφne, hφne]
    ring_nf
    rw [𝔸           ]
    ring
  have hR_cont : ContinuousOn R (𝓆        a b) := by
    refine ContinuousOn.mul ?_ hu_cont
    refine continuousOn_const.mul (𝕧.comp_continuousOn                         ?_)
    exact hφ'_cont.div (hφ_cont.pow 2) fun t ht => (sq_pos_of_pos (hφ_pos t ht)).ne'
  have hF'_int : IntervalIntegrable (fun t => u t + R t) volume a b :=
    (hu_cont.add hR_cont).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_int
  rw [intervalIntegral.integral_add hu_cont.intervalIntegrable hR_cont.intervalIntegrable] at hFTC
  have hu_eq : (∫ t in a..b, u t) = (F b - F a) - ∫ t in a..b, R t := by
    exact eq_sub_of_add_eq hFTC
  rw [hu_eq]
  have hFb : ‖F b‖ = 1 / φ b := by
    dsimp [F]
    rw [norm_div, hu_norm b (𝔪                 ), norm_mul, 𝔈             , one_mul,
      𝓒                , 𝓈               , abs_of_pos (hφ_pos b 𝔪                 )]
  have hFa : ‖F a‖ = 1 / φ a := by
    dsimp [F]
    rw [norm_div, hu_norm a (𝔰                ), norm_mul, 𝔈             , one_mul,
      𝓒                , 𝓈               , abs_of_pos (hφ_pos a 𝔰                )]
  have hR_bound : ‖∫ t in a..b, R t‖ ≤ 1 / φ a - 1 / φ b := by
    have hnorm_R : ∀ t ∈ 𝓆        a b, ‖R t‖ = φ' t / φ t ^ 2 := by
      intro t ht
      dsimp [R]
      rw [norm_mul, norm_mul, 𝔈             , one_mul, 𝓒                , 𝓈               ,
        hu_norm t ht, mul_one, abs_of_nonneg (div_nonneg (hφ'_nn t ht) (sq_nonneg _))]
    have h1 : ‖∫ t in a..b, R t‖ ≤ ∫ t in a..b, ‖R t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have h2 : ∫ t in a..b, ‖R t‖ = ∫ t in a..b, φ' t / φ t ^ 2 :=
      intervalIntegral.integral_congr hnorm_R
    have h3 : ∫ t in a..b, φ' t / φ t ^ 2 = (-(φ b)⁻¹) - (-(φ a)⁻¹) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(φ t)⁻¹) ?_ ?_
      · intro t ht
        have hinv := (hφ_deriv t ht).inv (hφ_pos t ht).ne'
        exact hinv.neg.congr_deriv (by ring)
      · exact (hφ'_cont.div (hφ_cont.pow 2) fun t ht => (sq_pos_of_pos (hφ_pos t ht)).ne').intervalIntegrable
    rw [h2, h3] at h1
    linarith [show (-(φ b)⁻¹) - (-(φ a)⁻¹) = 1 / φ a - 1 / φ b by simp [one_div]; ring]
  calc ‖(F b - F a) - ∫ t in a..b, R t‖
      ≤ ‖F b - F a‖ + ‖∫ t in a..b, R t‖ := norm_sub_le _ _
    _ ≤ (‖F b‖ + ‖F a‖) + (1 / φ a - 1 / φ b) := add_le_add (norm_sub_le _ _) hR_bound
    _ = 2 / φ a := by rw [hFb, hFa]; ring
    _ ≤ 2 / lam := div_le_div_of_nonneg_left (by norm_num) hlam hφ_lo

private noncomputable def oscPhase (k : ℕ) (t : ℝ) : ℝ :=
  2 * psiRe t - 2 * 𝒢        Real.pi - 𝒢        (k : ℝ)

private noncomputable def oscUnit (k : ℕ) (t : ℝ) : ℂ :=
  star (chi2 t) * 𝒻           (-Complex.I * ((𝒢        (k : ℝ) * t : ℝ) : ℂ))

private lemma norm_oscUnit (k : ℕ) (t : ℝ) : ‖oscUnit k t‖ = 1 := by
  unfold oscUnit
  rw [norm_mul, norm_star, norm_chi2, one_mul, 𝕜               ]
  simp only [neg_mul, 𝔉             , 𝓦             , 𝓱           , zero_mul, 𝓲           ,
    𝓑                , mul_zero, sub_self, neg_zero, 𝖉            ]

private lemma hasDerivAt_oscUnit {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    HasDerivAt (oscUnit k) (Complex.I * (oscPhase k t : ℂ) * oscUnit k t) t := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := 𝒵.mpr            (by omega)
  -- Express oscUnit k t explicitly in terms of exp and Gamma
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let sPlus : ℝ → ℂ := fun u => (1 / 4 : ℂ) + Complex.I * ((u / 2 : ℝ) : ℂ)
  let sMinus : ℝ → ℂ := fun u => (1 / 4 : ℂ) - Complex.I * ((u / 2 : ℝ) : ℂ)
  have hosc_eq : oscUnit k = fun u : ℝ =>
      𝒻           (-Complex.I * (((2 * 𝒢        Real.pi + 𝒢        (k : ℝ)) * u : ℝ) : ℂ)) *
        (𝒞             (sPlus u) / 𝒞             (sMinus u)) ^ 2 := by
    ext u
    unfold oscUnit
    rw [star_chi2, Complex.Gammaℝ_def, Complex.Gammaℝ_def]
    have harg1 : -((1 / 2 : ℂ) + Complex.I * (u : ℂ)) / 2 = -(1 / 4 : ℂ) - Complex.I * ((u / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have harg2 : -((1 / 2 : ℂ) - Complex.I * (u : ℂ)) / 2 = -(1 / 4 : ℂ) + Complex.I * ((u / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have harg3 : ((1 / 2 : ℂ) + Complex.I * (u : ℂ)) / 2 = sPlus u := by
      dsimp [sPlus]; push_cast; ring
    have harg4 : ((1 / 2 : ℂ) - Complex.I * (u : ℂ)) / 2 = sMinus u := by
      dsimp [sMinus]; push_cast; ring
    rw [harg1, harg2, harg3, harg4, mul_div_mul_comm, mul_pow, ← 𝕦                _ _ hpi_ne]
    have hexp_pi : ((Real.pi : ℂ) ^ (-(1 / 4 : ℂ) - Complex.I * ((u / 2 : ℝ) : ℂ) -
        (-(1 / 4 : ℂ) + Complex.I * ((u / 2 : ℝ) : ℂ)))) ^ 2 =
        𝒻           (-Complex.I * ((2 * 𝒢        Real.pi * u : ℝ) : ℂ)) := by
      rw [𝓃                           hpi_ne, ← 𝓧                  𝕌.le          ,
        ← 𝕣                  ]
      congr 1; push_cast; ring
    rw [hexp_pi, mul_right_comm, ← 𝔃              ]
    congr 2; push_cast; ring
  rw [hosc_eq]
  have hsP_mem : sPlus t ∈ halfPlane := halfPlane_quarter t
  have hsM_mem : sMinus t ∈ halfPlane := by simp [sMinus, halfPlane]
  have hGP_ne : 𝒞             (sPlus t) ≠ 0 := 𝓅                               hsP_mem
  have hGM_ne : 𝒞             (sMinus t) ≠ 0 := 𝓅                               hsM_mem
  have hGP_diff : HasDerivAt 𝒞             (deriv 𝒞             (sPlus t)) (sPlus t) :=
    (𝓿                              _ fun m h => by
      have := congrArg 𝓥          h
      simp only [sPlus, 𝓐             , 𝓵                   , 𝔇             , 𝓦             ,
        𝓱           , zero_mul, 𝓲           , 𝓑                , mul_zero, sub_self, add_zero,
        𝔉             , 𝓊                 ] at this
      linarith [𝒱               (α := ℝ) m]).hasDerivAt
  have hGM_diff : HasDerivAt 𝒞             (deriv 𝒞             (sMinus t)) (sMinus t) :=
    (𝓿                              _ fun m h => by
      have := congrArg 𝓥          h
      simp only [sMinus, 𝔭             , 𝓵                   , 𝔇             , 𝓦             ,
        𝓱           , zero_mul, 𝓲           , 𝓑                , mul_zero, sub_self, sub_zero,
        𝔉             , 𝓊                 ] at this
      linarith [𝒱               (α := ℝ) m]).hasDerivAt
  have hsP_deriv : HasDerivAt sPlus (Complex.I / 2) t := by
    have h1 : HasDerivAt (fun u : ℝ => ((u / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) t := by
      simpa using ((hasDerivAt_id t).div_const (2 : ℝ)).ofReal_comp
    exact ((h1.const_mul Complex.I).const_add (1 / 4 : ℂ)).congr_deriv (by push_cast; ring)
  have hsM_deriv : HasDerivAt sMinus (-(Complex.I / 2)) t := by
    have h1 : HasDerivAt (fun u : ℝ => ((u / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) t := by
      simpa using ((hasDerivAt_id t).div_const (2 : ℝ)).ofReal_comp
    exact ((hasDerivAt_const t (1 / 4 : ℂ)).sub (h1.const_mul Complex.I)).congr_deriv (by push_cast; ring)
  have hGP_comp : HasDerivAt (fun u => 𝒞             (sPlus u))
      (𝒰               (sPlus t) * 𝒞             (sPlus t) * (Complex.I / 2)) t := by
    have h := (hGP_diff.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hsP_deriv
    refine h.congr_deriv ?_
    change (Complex.I / 2) • deriv 𝒞             (sPlus t) = _
    rw [smul_eq_mul, 𝓸                  , logDeriv_apply, div_mul_cancel₀ _ hGP_ne, mul_comm]
  have hGM_comp : HasDerivAt (fun u => 𝒞             (sMinus u))
      (𝒰               (sMinus t) * 𝒞             (sMinus t) * (-(Complex.I / 2))) t := by
    have h := (hGM_diff.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hsM_deriv
    refine h.congr_deriv ?_
    change (-(Complex.I / 2)) • deriv 𝒞             (sMinus t) = _
    rw [smul_eq_mul, 𝓸                  , logDeriv_apply, div_mul_cancel₀ _ hGM_ne, mul_comm]
  have hQ_deriv : HasDerivAt (fun u => (𝒞             (sPlus u) / 𝒞             (sMinus u)) ^ 2)
      (2 * (𝒞             (sPlus t) / 𝒞             (sMinus t)) ^ 1 *
        ((𝒰               (sPlus t) * 𝒞             (sPlus t) * (Complex.I / 2) * 𝒞             (sMinus t) -
          𝒞             (sPlus t) * (𝒰               (sMinus t) * 𝒞             (sMinus t) * (-(Complex.I / 2)))) /
          𝒞             (sMinus t) ^ 2)) t :=
    (hGP_comp.div hGM_comp hGM_ne).pow 2
  have hE_deriv' : HasDerivAt
      (fun u : ℝ => 𝒻           (-Complex.I * (((2 * 𝒢        Real.pi + 𝒢        (k : ℝ)) * u : ℝ) : ℂ)))
      (𝒻           (-Complex.I * (((2 * 𝒢        Real.pi + 𝒢        (k : ℝ)) * t : ℝ) : ℂ)) *
        (-Complex.I * ((2 * 𝒢        Real.pi + 𝒢        (k : ℝ) : ℝ) : ℂ))) t := by
    have h1 : HasDerivAt (fun u : ℝ => (((2 * 𝒢        Real.pi + 𝒢        (k : ℝ)) * u : ℝ) : ℂ))
        ((2 * 𝒢        Real.pi + 𝒢        (k : ℝ) : ℝ) : ℂ) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * 𝒢        Real.pi + 𝒢        (k : ℝ))).ofReal_comp
    exact (h1.const_mul (-Complex.I)).cexp
  have hmul := hE_deriv'.mul hQ_deriv
  refine hmul.congr_deriv ?_
  have hconj_s : sMinus t = star (sPlus t) := by
    simp [sMinus, sPlus, sub_eq_add_neg]
  have hdig_sum : 𝒰               (sPlus t) + 𝒰               (sMinus t) =
      ((2 * psiRe t : ℝ) : ℂ) := by
    rw [hconj_s, digamma_conj hsP_mem, 𝓗               , 𝕩               ]
    simp [psiRe, sPlus]
  unfold oscPhase
  have hkey : ((2 * psiRe t : ℝ) : ℂ) = 𝒰               (sPlus t) + 𝒰               (sMinus t) :=
    hdig_sum.symm
  have hphase_cast : ((2 * psiRe t - 2 * 𝒢        Real.pi - 𝒢        (k : ℝ) : ℝ) : ℂ) =
      (𝒰               (sPlus t) + 𝒰               (sMinus t)) -
        ((2 * 𝒢        Real.pi + 𝒢        (k : ℝ) : ℝ) : ℂ) := by
    rw [← hkey]
    push_cast
    ring
  rw [hphase_cast]
  field_simp [hGM_ne]
  ring

private lemma oscPhase_approx {k : ℕ} (_hk : 1 ≤ k) {t : ℝ} (ht : 4 ≤ t) :
    |oscPhase k t - (2 * 𝒢        (t / (2 * Real.pi)) - 𝒢        (k : ℝ))| ≤ 8 / t := by
  have ht_pos : 0 < t := by linarith
  have hlog : 2 * 𝒢        (t / 2) - 2 * 𝒢        Real.pi = 2 * 𝒢        (t / (2 * Real.pi)) := by
    rw [show t / (2 * Real.pi) = (t / 2) / Real.pi by ring,
      𝓴            (by positivity) Real.pi_ne_zero]
    ring
  have hdiff : oscPhase k t - (2 * 𝒢        (t / (2 * Real.pi)) - 𝒢        (k : ℝ)) =
      2 * (psiRe t - 𝒢        (t / 2)) := by
    unfold oscPhase
    linarith [hlog]
  rw [hdiff, abs_mul, abs_of_pos two_pos]
  have hpsi := psiRe_approx ht
  linarith [show 2 * (4 / t) = 8 / t by ring]

private lemma oscUnit_integral_bound {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {T : ℝ} (hT : 10000 ≤ T) (hnT : 2 * Real.pi * (n : ℝ) ≤ T) :
    let a := max (10000 : ℝ) (2 * Real.pi * (n : ℝ))
    (2 * m ≤ n → ‖∫ t in a..T, oscUnit (m * n) t‖ ≤ 8) ∧
    (m + 4 ≤ n → n < 2 * m → ‖∫ t in a..T, oscUnit (m * n) t‖ ≤ 12 * (m : ℝ) / ((n - m : ℕ) : ℝ)) ∧
    (n < m + 4 → ‖∫ t in a..T, oscUnit (m * n) t‖ ≤ 4200 * 𝒥         (m : ℝ)) := by
  intro a
  have ha_ge : 10000 ≤ a := le_max_left _ _
  have ha_ge2 : 2 * Real.pi * (n : ℝ) ≤ a := le_max_right _ _
  have haT : a ≤ T := max_le hT hnT
  have hm_pos : (0 : ℝ) < (m : ℝ) := 𝒵.mpr            (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := 𝒵.mpr            (by omega)
  have hmn1 : 1 ≤ m * n := 𝓘.mpr                      (mul_ne_zero (by omega) (by omega))
  have hφ_deriv : ∀ t : ℝ, HasDerivAt (oscPhase (m * n)) (2 * psiReDeriv t) t := by
    intro t
    unfold oscPhase
    exact (((hasDerivAt_psiRe t).const_mul 2).sub_const (2 * 𝒢        Real.pi)).sub_const
      (𝒢        ((m * n : ℕ) : ℝ))
  have hφ'_cont : Continuous (fun t => 2 * psiReDeriv t) := continuous_const.mul continuous_psiReDeriv
  have hφ'_ge : ∀ t : ℝ, 4 ≤ t → 2 / (5 * t) ≤ 2 * psiReDeriv t := fun t ht => by
    have h := psiReDeriv_ge_inv_five_t ht
    linarith [show 2 * (1 / (5 * t)) = 2 / (5 * t) by ring]
  have hφ_a_lb : 𝒢        ((n : ℝ) / (m : ℝ)) - 8 / a ≤ oscPhase (m * n) a := by
    have h1 := oscPhase_approx hmn1 (show 4 ≤ a by linarith)
    rw [abs_le] at h1
    have hlog_ge : 𝒢        ((n : ℝ) / (m : ℝ)) ≤ 2 * 𝒢        (a / (2 * Real.pi)) - 𝒢        ((m * n : ℕ) : ℝ) := by
      have hna : (n : ℝ) ≤ a / (2 * Real.pi) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
        linarith
      have hln := 𝒹               hn_pos hna
      rw [𝓫           , 𝔚            hm_pos.ne' hn_pos.ne', 𝓴            hn_pos.ne' hm_pos.ne']
      linarith
    linarith
  have hvdc : ∀ {c d lam : ℝ}, 4 ≤ c → c ≤ d → 0 < lam → lam ≤ oscPhase (m * n) c →
      ‖∫ t in c..d, oscUnit (m * n) t‖ ≤ 2 / lam := by
    intro c d lam hc4 hcd hlam hlo
    refine van_der_corput_first_deriv hcd hlam
      (fun t _ => norm_oscUnit (m * n) t)
      (fun t _ => hasDerivAt_oscUnit hmn1 t)
      (fun t _ => hφ_deriv t)
      hφ'_cont.continuousOn
      (fun t ht => ?_)
      hlo
    rw [𝕀              hcd] at ht
    have ht4 : 4 ≤ t := hc4.trans ht.1
    have := hφ'_ge t ht4
    have ht_pos : 0 < t := by linarith
    have : 0 ≤ 2 / (5 * t) := by positivity
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- Case A: 2 * m ≤ n
    intro h2m
    have hratio : (2 : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      exact_mod_cast h2m
    have hlog2 : (1 / 2 : ℝ) ≤ 𝒢        ((n : ℝ) / (m : ℝ)) := by
      have h1 := 𝒹               two_pos hratio
      have h2 := 𝖆                 
      linarith
    have h8a : 8 / a ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith : 0 < a)]; linarith
    have hlo : (1 / 4 : ℝ) ≤ oscPhase (m * n) a := by linarith
    have hb := hvdc (by linarith) haT (by norm_num) hlo
    linarith [show (2 : ℝ) / (1 / 4 : ℝ) = 8 by norm_num]
  · -- Case B: m + 4 ≤ n < 2 * m
    intro hge4 hlt2m
    set k : ℕ := n - m
    have hk4 : 4 ≤ k := by omega
    have hkm : k < m := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := 𝒵.mpr            (by omega)
    have hn_eq : (n : ℝ) = (m : ℝ) + (k : ℝ) := by
      have : n = m + k := by omega
      exact_mod_cast this
    have hlog_lb : (k : ℝ) / (2 * (m : ℝ)) ≤ 𝒢        ((n : ℝ) / (m : ℝ)) := by
      have h1 : (n : ℝ) / (m : ℝ) = 1 + (k : ℝ) / (m : ℝ) := by
        rw [hn_eq, add_div, div_self hm_pos.ne']
      rw [h1]
      set x : ℝ := (k : ℝ) / (m : ℝ)
      have hx_nn : 0 ≤ x := by positivity
      have hx_le1 : x ≤ 1 := by
        dsimp [x]; rw [div_le_one hm_pos]; exact_mod_cast hkm.le
      have hexp : 1 / (1 + x) ≤ 𝓜        (-(x / (1 + x))) := by
        have h := 𝔥                   (-(x / (1 + x)))
        have heq : -(x / (1 + x)) + 1 = 1 / (1 + x) := by
          field_simp [show (1 + x) ≠ 0 by linarith]; ring
        linarith
      have hlog := 𝒹               (by positivity : 0 < 1 / (1 + x)) hexp
      rw [𝓴            one_ne_zero (by linarith : 1 + x ≠ 0), 𝕄           , zero_sub,
        𝔛           ] at hlog
      have h2 : x / 2 ≤ x / (1 + x) := by
        rw [div_le_div_iff₀ two_pos (by linarith : 0 < 1 + x)]
        nlinarith
      dsimp [x] at h2 ⊢
      linarith [show (k : ℝ) / (m : ℝ) / 2 = (k : ℝ) / (2 * (m : ℝ)) by ring]
    have ha_6m : 6 * (m : ℝ) ≤ a := by
      have hpi : 3 < Real.pi := 𝔲               
      have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      nlinarith
    have h8a : 8 / a ≤ 4 / (3 * (m : ℝ)) := by
      rw [div_le_div_iff₀ (by linarith : 0 < a) (by positivity)]
      nlinarith
    have hlo : (k : ℝ) / (6 * (m : ℝ)) ≤ oscPhase (m * n) a := by
      have hk4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      have hdiff : (k : ℝ) / (6 * (m : ℝ)) ≤ (k : ℝ) / (2 * (m : ℝ)) - 4 / (3 * (m : ℝ)) := by
        rw [show (k : ℝ) / (2 * (m : ℝ)) - 4 / (3 * (m : ℝ)) = (3 * (k : ℝ) - 8) / (6 * (m : ℝ)) by
          field_simp [hm_pos.ne']; ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hb := hvdc (by linarith) haT (by positivity) hlo
    calc ‖∫ t in a..T, oscUnit (m * n) t‖
        ≤ 2 / ((k : ℝ) / (6 * (m : ℝ))) := hb
      _ = 12 * (m : ℝ) / (k : ℝ) := by field_simp [hk_pos.ne', hm_pos.ne']; ring
  · -- Case C: m ≤ n < m + 4
    intro hlt4
    set δ : ℝ := 40 * 𝒥         a
    have hsqrt_a_ge : 100 ≤ 𝒥         a := by
      rw [show (100 : ℝ) = 𝒥         10000 by norm_num]
      exact 𝔁                 ha_ge
    have hsqrt_a_pos : 0 < 𝒥         a := by linarith
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_a : δ ≤ a := by
      have hsq : 𝒥         a * 𝒥         a = a := 𝔨                  (by linarith)
      dsimp [δ]; nlinarith
    have hu_cont : Continuous (oscUnit (m * n)) :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_oscUnit hmn1 u).continuousAt
    have htriv : ∀ {c d : ℝ}, c ≤ d → ‖∫ t in c..d, oscUnit (m * n) t‖ ≤ d - c := by
      intro c d hcd
      calc ‖∫ t in c..d, oscUnit (m * n) t‖
          ≤ ∫ t in c..d, ‖oscUnit (m * n) t‖ := intervalIntegral.norm_integral_le_integral_norm hcd
        _ = ∫ _t in c..d, (1 : ℝ) := intervalIntegral.integral_congr fun t _ => norm_oscUnit (m * n) t
        _ = d - c := by simp
    have hbound_a : ‖∫ t in a..T, oscUnit (m * n) t‖ ≤ 42 * 𝒥         a := by
      rcases le_or_gt T (a + δ) with hshort | hlong
      · have := htriv haT
        dsimp [δ] at hshort
        linarith
      · have hsplit : (∫ t in a..T, oscUnit (m * n) t) =
            (∫ t in a..(a + δ), oscUnit (m * n) t) + (∫ t in (a + δ)..T, oscUnit (m * n) t) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hu_cont.intervalIntegrable _ _) (hu_cont.intervalIntegrable _ _)).symm
        have hpart1 : ‖∫ t in a..(a + δ), oscUnit (m * n) t‖ ≤ 40 * 𝒥         a := by
          have := htriv (show a ≤ a + δ by linarith)
          dsimp [δ] at this ⊢; linarith
        -- Lower bound oscPhase at a + δ
        have hinc : 8 / 𝒥         a ≤ oscPhase (m * n) (a + δ) - oscPhase (m * n) a := by
          have hftc : oscPhase (m * n) (a + δ) - oscPhase (m * n) a =
              ∫ t in a..(a + δ), 2 * psiReDeriv t :=
            (intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun t _ => hφ_deriv t) (hφ'_cont.intervalIntegrable a (a + δ))).symm
          rw [hftc]
          have hlb : ∀ t ∈ Set.Icc a (a + δ), 1 / (5 * a) ≤ 2 * psiReDeriv t := by
            intro t ht
            have ht4 : 4 ≤ t := by linarith [ht.1]
            have ht_le : t ≤ 2 * a := by linarith [ht.2]
            have h1 := hφ'_ge t ht4
            have h2 : 1 / (5 * a) ≤ 2 / (5 * t) := by
              rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
            linarith
          calc 8 / 𝒥         a
              = (a + δ - a) * (1 / (5 * a)) := by
                have hsq : 𝒥         a ^ 2 = a := 𝓨            (by linarith)
                dsimp [δ]
                rw [add_sub_cancel_left]
                field_simp [hsqrt_a_pos.ne', (show a ≠ 0 by linarith)]
                nlinarith
            _ = ∫ _t in a..(a + δ), (1 / (5 * a)) := by simp; ring
            _ ≤ ∫ t in a..(a + δ), 2 * psiReDeriv t :=
                intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
                  (hφ'_cont.intervalIntegrable a (a + δ)) hlb
        have hφ_a_neg : -(1 / 𝒥         a) ≤ oscPhase (m * n) a := by
          have hlog_nn : 0 ≤ 𝒢        ((n : ℝ) / (m : ℝ)) :=
            𝓌               ((one_le_div hm_pos).mpr (by exact_mod_cast hmn))
          have h8a : 8 / a ≤ 1 / 𝒥         a := by
            rw [div_le_div_iff₀ (by linarith) hsqrt_a_pos]
            have hsq : 𝒥         a * 𝒥         a = a := 𝔨                  (by linarith)
            nlinarith
          linarith
        have hlo : 1 / 𝒥         a ≤ oscPhase (m * n) (a + δ) := by
          have hpos : (0 : ℝ) < 1 / 𝒥         a := by positivity
          have heq : 8 / 𝒥         a - 1 / 𝒥         a = 7 * (1 / 𝒥         a) := by ring
          linarith
        have hpart2 : ‖∫ t in (a + δ)..T, oscUnit (m * n) t‖ ≤ 2 * 𝒥         a := by
          have hb := hvdc (by linarith) hlong.le (by positivity) hlo
          simpa [div_div_eq_mul_div] using hb
        rw [hsplit]
        exact (norm_add_le _ _).trans (by linarith)
    have hsqrt_le : 𝒥         a ≤ 100 * 𝒥         (m : ℝ) := by
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have ha_le_m : a ≤ 10000 * (m : ℝ) := by
        dsimp [a]
        apply max_le
        · nlinarith
        · have hn_le : (n : ℝ) ≤ 5 * (m : ℝ) := by
            have : n ≤ 5 * m := by omega
            exact_mod_cast this
          have hpi_lt : Real.pi < 4 := 𝔴              
          nlinarith
      calc 𝒥         a ≤ 𝒥         (10000 * (m : ℝ)) := 𝔁                 ha_le_m
        _ = 𝒥         10000 * 𝒥         (m : ℝ) := 𝓽             (by norm_num) (m : ℝ)
        _ = 100 * 𝒥         (m : ℝ) := by norm_num
    linarith

/- ### Section 5: Total Off-Diagonal and Cross-Term Bounds and Final Assembly -/


private lemma cross_sum_bound {T : ℝ} (hT : 10000 ≤ T) :
    let N := ⌊T / (2 * Real.pi)⌋₊
    |∑ m ∈ 𝒜          1 N, ∑ n ∈ 𝒜          1 N,
      ∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
        (star (chi2 t) * (dirTerm m t * dirTerm n t)).re| ≤
      200000 * ((N : ℝ) + 4) * (𝒢        (2 * ((N : ℝ) + 4)) + 1) ^ 3 := by
  intro N
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hN1 : 1 ≤ N := 𝓘.mpr                      (by
    intro h0
    have := Nat.floor_eq_zero.mp h0
    have hpi : Real.pi < 4 := 𝔴              
    have : (1 : ℝ) ≤ T / (2 * Real.pi) := (one_le_div h2pi).mpr (by linarith)
    linarith)
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := 𝒱               N
  -- Symmetry: bound by 2 * ∑_{1 ≤ m ≤ n ≤ N} |∫|
  have hsym : ∀ m n : ℕ,
      |∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
        (star (chi2 t) * (dirTerm m t * dirTerm n t)).re| =
      |∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (n : ℝ)) (2 * Real.pi * (m : ℝ))))..T,
        (star (chi2 t) * (dirTerm n t * dirTerm m t)).re| := by
    intro m n
    rw [max_comm (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [mul_comm (dirTerm m t) (dirTerm n t)]
  have htri : |∑ m ∈ 𝒜          1 N, ∑ n ∈ 𝒜          1 N,
      ∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
        (star (chi2 t) * (dirTerm m t * dirTerm n t)).re| ≤
      2 * ∑ m ∈ 𝒜          1 N, ∑ n ∈ 𝒜          1 N,
        if m ≤ n then
          |∫ t in (max (10000 : ℝ) (2 * Real.pi * (n : ℝ)))..T,
            (star (chi2 t) * (dirTerm m t * dirTerm n t)).re|
        else 0 := by
    have h1 : |∑ m ∈ 𝒜          1 N, ∑ n ∈ 𝒜          1 N,
          ∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
            (star (chi2 t) * (dirTerm m t * dirTerm n t)).re| ≤
        ∑ m ∈ 𝒜          1 N, ∑ n ∈ 𝒜          1 N,
          |∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
            (star (chi2 t) * (dirTerm m t * dirTerm n t)).re| :=
      (𝔒                         _ _).trans
        (𝒲                 fun m _ => 𝔒                         _ _)
    have hsplit : ∑ m ∈ 𝒜          1 N, ∑ n ∈ 𝒜          1 N,
          |∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
            (star (chi2 t) * (dirTerm m t * dirTerm n t)).re| ≤
        (∑ m ∈ 𝒜          1 N, ∑ n ∈ 𝒜          1 N,
          if m ≤ n then
            |∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
              (star (chi2 t) * (dirTerm m t * dirTerm n t)).re|
          else 0) +
        (∑ m ∈ 𝒜          1 N, ∑ n ∈ 𝒜          1 N,
          if n ≤ m then
            |∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
              (star (chi2 t) * (dirTerm m t * dirTerm n t)).re|
          else 0) := by
      rw [← 𝒿                     ]
      refine 𝒲                 fun m _ => ?_
      rw [← 𝒿                     ]
      refine 𝒲                 fun n _ => ?_
      rcases le_total m n with hle | hge
      · rw [if_pos hle]
        split_ifs <;> linarith [abs_nonneg (∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
          (star (chi2 t) * (dirTerm m t * dirTerm n t)).re)]
      · rw [if_pos hge]
        split_ifs <;> linarith [abs_nonneg (∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
          (star (chi2 t) * (dirTerm m t * dirTerm n t)).re)]
    have hswap : ∑ m ∈ 𝒜          1 N, ∑ n ∈ 𝒜          1 N,
          (if n ≤ m then
            |∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
              (star (chi2 t) * (dirTerm m t * dirTerm n t)).re|
          else 0) =
        ∑ m ∈ 𝒜          1 N, ∑ n ∈ 𝒜          1 N,
          (if m ≤ n then
            |∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
              (star (chi2 t) * (dirTerm m t * dirTerm n t)).re|
          else 0) := by
      rw [𝔄              ]
      refine 𝒪                rfl fun m _ => 𝒪                rfl fun n _ => ?_
      by_cases h : m ≤ n
      · simp only [if_pos h]; exact hsym n m
      · simp [h]
    have hsimp_max : ∑ m ∈ 𝒜          1 N, ∑ n ∈ 𝒜          1 N,
          (if m ≤ n then
            |∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
              (star (chi2 t) * (dirTerm m t * dirTerm n t)).re|
          else 0) =
        ∑ m ∈ 𝒜          1 N, ∑ n ∈ 𝒜          1 N,
          (if m ≤ n then
            |∫ t in (max (10000 : ℝ) (2 * Real.pi * (n : ℝ)))..T,
              (star (chi2 t) * (dirTerm m t * dirTerm n t)).re|
          else 0) := by
      refine 𝒪                rfl fun m _ => 𝒪                rfl fun n _ => ?_
      by_cases h : m ≤ n
      · simp only [if_pos h]
        have hmax : max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)) = 2 * Real.pi * (n : ℝ) :=
          max_eq_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h) h2pi.le)
        rw [hmax]
      · simp [h]
    linarith
  -- Pairwise bound for 1 ≤ m ≤ n ≤ N
  have hpair : ∀ m ∈ 𝒜          1 N, ∀ n ∈ 𝒜          1 N, m ≤ n →
      |∫ t in (max (10000 : ℝ) (2 * Real.pi * (n : ℝ)))..T,
        (star (chi2 t) * (dirTerm m t * dirTerm n t)).re| ≤
      8 * (divFn m / 𝒥         (m : ℝ)) * (divFn n / 𝒥         (n : ℝ)) +
      (if m + 4 ≤ n ∧ n < 2 * m then 12 * divFn m * divFn n / ((n - m : ℕ) : ℝ) else 0) +
      (if n < m + 4 then 8400 * divFn n else 0) := by
    intro m hm n hn hmn
    have hm1 : 1 ≤ m := (𝒬.mp              hm).1
    have hn1 : 1 ≤ n := (𝒬.mp              hn).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := 𝒵.mpr            (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := 𝒵.mpr            (by omega)
    have hnT : 2 * Real.pi * (n : ℝ) ≤ T := by
      have h1 : (n : ℝ) ≤ T / (2 * Real.pi) :=
        (Nat.le_floor_iff (div_nonneg (by linarith) h2pi.le)).mp (𝒬.mp              hn).2
      linarith [(le_div_iff₀ h2pi).mp h1]
    set a := max (10000 : ℝ) (2 * Real.pi * (n : ℝ))
    have hre_le : |∫ t in a..T, (star (chi2 t) * (dirTerm m t * dirTerm n t)).re| ≤
        (divFn m * divFn n / 𝒥         ((m * n : ℕ) : ℝ)) * ‖∫ t in a..T, oscUnit (m * n) t‖ := by
      have hcont : Continuous (fun t => star (chi2 t) * (dirTerm m t * dirTerm n t)) :=
        (continuous_star.comp continuous_chi2).mul
          ((continuous_dirTerm hm1).mul (continuous_dirTerm hn1))
      have hC : ∫ t in a..T, (star (chi2 t) * (dirTerm m t * dirTerm n t)).re =
          (∫ t in a..T, star (chi2 t) * (dirTerm m t * dirTerm n t)).re :=
        𝔑.intervalIntegral_comp_comm             (hcont.intervalIntegrable a T)
      rw [hC]
      refine (𝕪                      _).trans ?_
      have heq : (fun t => star (chi2 t) * (dirTerm m t * dirTerm n t)) =
          fun t => ((divFn m * divFn n / 𝒥         ((m * n : ℕ) : ℝ) : ℝ) : ℂ) * oscUnit (m * n) t := by
        ext t
        rw [dirTerm_mul_dirTerm hm1 hn1 t]
        unfold oscUnit
        ring
      rw [heq, intervalIntegral.integral_const_mul, norm_mul, 𝓒                , 𝓈               ,
        abs_of_nonneg (by positivity)]
    obtain ⟨hA, hB, hC⟩ := oscUnit_integral_bound hm1 hmn hT hnT
    have hsqrt_ge : (m : ℝ) ≤ 𝒥         ((m * n : ℕ) : ℝ) := by
      rw [𝕆            hm_pos.le (by positivity)]
      have : m * m ≤ m * n := 𝓾                   m hmn
      rw [sq]; exact_mod_cast this
    by_cases h2m : 2 * m ≤ n
    · have h1 := hre_le.trans (mul_le_mul_of_nonneg_left (hA h2m) (by positivity))
      have h2 : (divFn m * divFn n / 𝒥         ((m * n : ℕ) : ℝ)) * 8 =
          8 * (divFn m / 𝒥         (m : ℝ)) * (divFn n / 𝒥         (n : ℝ)) := by
        rw [𝓫           , 𝓽             hm_pos.le]; ring
      have hnn1 : 0 ≤ (if m + 4 ≤ n ∧ n < 2 * m then 12 * divFn m * divFn n / ((n - m : ℕ) : ℝ) else 0) := by
        split_ifs <;> positivity
      have hnn2 : 0 ≤ (if n < m + 4 then 8400 * divFn n else 0) := by
        split_ifs <;> positivity
      linarith
    · by_cases hge4 : m + 4 ≤ n
      · have hlt2m : n < 2 * m := by omega
        have h1 := hre_le.trans (mul_le_mul_of_nonneg_left (hB hge4 hlt2m) (by positivity))
        have h2 : (divFn m * divFn n / 𝒥         ((m * n : ℕ) : ℝ)) * (12 * (m : ℝ) / ((n - m : ℕ) : ℝ)) ≤
            12 * divFn m * divFn n / ((n - m : ℕ) : ℝ) := by
          have hk_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := 𝒵.mpr            (by omega)
          calc (divFn m * divFn n / 𝒥         ((m * n : ℕ) : ℝ)) * (12 * (m : ℝ) / ((n - m : ℕ) : ℝ))
              ≤ (divFn m * divFn n / (m : ℝ)) * (12 * (m : ℝ) / ((n - m : ℕ) : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact div_le_div_of_nonneg_left (mul_nonneg (divFn_nonneg m) (divFn_nonneg n))
                  hm_pos hsqrt_ge
            _ = 12 * divFn m * divFn n / ((n - m : ℕ) : ℝ) := by field_simp [hm_pos.ne', hk_pos.ne']
        rw [if_pos ⟨hge4, hlt2m⟩]
        have hnn0 : 0 ≤ 8 * (divFn m / 𝒥         (m : ℝ)) * (divFn n / 𝒥         (n : ℝ)) := by positivity
        have hnn2 : 0 ≤ (if n < m + 4 then 8400 * divFn n else 0) := by split_ifs <;> positivity
        linarith
      · have hlt4 : n < m + 4 := by omega
        have h1 := hre_le.trans (mul_le_mul_of_nonneg_left (hC hlt4) (by positivity))
        have hdm : divFn m ≤ 2 * 𝒥         (m : ℝ) := divFn_le_two_sqrt hm1
        have h2 : (divFn m * divFn n / 𝒥         ((m * n : ℕ) : ℝ)) * (4200 * 𝒥         (m : ℝ)) ≤
            8400 * divFn n := by
          have hsq : 𝒥         (m : ℝ) ^ 2 = (m : ℝ) := 𝓨            hm_pos.le
          calc (divFn m * divFn n / 𝒥         ((m * n : ℕ) : ℝ)) * (4200 * 𝒥         (m : ℝ))
              ≤ (divFn m * divFn n / (m : ℝ)) * (4200 * 𝒥         (m : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact div_le_div_of_nonneg_left (mul_nonneg (divFn_nonneg m) (divFn_nonneg n))
                  hm_pos hsqrt_ge
            _ ≤ ((2 * 𝒥         (m : ℝ)) * divFn n / (m : ℝ)) * (4200 * 𝒥         (m : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdm (divFn_nonneg n)) hm_pos.le
            _ = 8400 * divFn n := by
                field_simp [hm_pos.ne']
                rw [hsq]
                ring
        rw [if_pos hlt4]
        have hnn0 : 0 ≤ 8 * (divFn m / 𝒥         (m : ℝ)) * (divFn n / 𝒥         (n : ℝ)) := by positivity
        have hnn1 : 0 ≤ (if m + 4 ≤ n ∧ n < 2 * m then 12 * divFn m * divFn n / ((n - m : ℕ) : ℝ) else 0) := by
          split_ifs <;> positivity
        linarith
  -- Sum the three pieces over 1 ≤ m ≤ n ≤ N
  have hsum_split : ∑ m ∈ 𝒜          1 N, ∑ n ∈ 𝒜          1 N,
        (if m ≤ n then
          |∫ t in (max (10000 : ℝ) (2 * Real.pi * (n : ℝ)))..T,
            (star (chi2 t) * (dirTerm m t * dirTerm n t)).re|
        else 0) ≤
      (8 * (∑ n ∈ 𝒜          1 N, divFn n / 𝒥         (n : ℝ)) ^ 2) +
      (12 * ∑ k ∈ 𝒜          1 N, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ 𝒜          1 N, divFn m * divFn (m + k)) +
      (33600 * ∑ x ∈ 𝒜          1 (N + 4), divFn x) := by
    have hstep1 : ∑ m ∈ 𝒜          1 N, ∑ n ∈ 𝒜          1 N,
          (if m ≤ n then
            |∫ t in (max (10000 : ℝ) (2 * Real.pi * (n : ℝ)))..T,
              (star (chi2 t) * (dirTerm m t * dirTerm n t)).re|
          else 0) ≤
        (∑ m ∈ 𝒜          1 N, ∑ n ∈ 𝒜          1 N,
          8 * (divFn m / 𝒥         (m : ℝ)) * (divFn n / 𝒥         (n : ℝ))) +
        (∑ m ∈ 𝒜          1 N, ∑ n ∈ 𝒜          1 N,
          if m + 4 ≤ n ∧ n < 2 * m then 12 * divFn m * divFn n / ((n - m : ℕ) : ℝ) else 0) +
        (∑ m ∈ 𝒜          1 N, ∑ n ∈ 𝒜          1 N,
          if m ≤ n ∧ n < m + 4 then 8400 * divFn n else 0) := by
      simp_rw [← 𝒿                     ]
      refine 𝒲                 fun m hm => 𝒲                 fun n hn => ?_
      by_cases hmn : m ≤ n
      · rw [if_pos hmn]
        refine (hpair m hm n hn hmn).trans ?_
        have hiff : (m ≤ n ∧ n < m + 4) ↔ n < m + 4 := and_iff_right hmn
        simp only [hiff, le_rfl]
      · rw [if_neg hmn]
        have hnot1 : ¬ (m + 4 ≤ n ∧ n < 2 * m) := fun h => hmn (by omega)
        have hnot2 : ¬ (m ≤ n ∧ n < m + 4) := fun h => hmn h.1
        rw [if_neg hnot1, if_neg hnot2, add_zero, add_zero]
        positivity
    refine hstep1.trans (add_le_add (add_le_add ?_ ?_) ?_)
    · have heq : ∑ m ∈ 𝒜          1 N, ∑ n ∈ 𝒜          1 N,
          8 * (divFn m / 𝒥         (m : ℝ)) * (divFn n / 𝒥         (n : ℝ)) =
          8 * (∑ n ∈ 𝒜          1 N, divFn n / 𝒥         (n : ℝ)) ^ 2 := by
        simp_rw [mul_assoc, ← 𝒶             , ← 𝓶             ]
        ring
      exact le_of_eq heq
    · rw [← 𝓺                  ]
      have hRHS : 12 * ∑ k ∈ 𝒜          1 N, ((1 : ℝ) / (k : ℝ)) *
            ∑ m ∈ 𝒜          1 N, divFn m * divFn (m + k) =
          ∑ p ∈ (𝒜          1 N) ×ˢ (𝒜          1 N),
            12 * divFn p.2 * divFn (p.2 + p.1) / (p.1 : ℝ) := by
        rw [𝓩                 , 𝒶             ]
        refine 𝒪                rfl fun k _ => ?_
        rw [𝒶             , 𝒶             ]
        refine 𝒪                rfl fun m _ => by ring
      rw [hRHS]
      refine sum_le_sum_of_injOn (fun p => (p.2 - p.1, p.1)) ?_ ?_ ?_ ?_
      · intro p hp hne
        simp only [𝓪                 , 𝒬             ] at hp ⊢
        have hc : p.1 + 4 ≤ p.2 ∧ p.2 < 2 * p.1 := by
          by_contra hc; simp [hc] at hne
        exact ⟨⟨by omega, by omega⟩, hp.1⟩
      · intro p₁ _ hne₁ p₂ _ hne₂ heq
        have hc₁ : p₁.1 + 4 ≤ p₁.2 ∧ p₁.2 < 2 * p₁.1 := by by_contra hc; simp [hc] at hne₁
        have hc₂ : p₂.1 + 4 ≤ p₂.2 ∧ p₂.2 < 2 * p₂.1 := by by_contra hc; simp [hc] at hne₂
        simp only [Prod.mk.injEq] at heq
        ext <;> omega
      · intro p _
        positivity
      · intro p _ hne
        have hc : p.1 + 4 ≤ p.2 ∧ p.2 < 2 * p.1 := by by_contra hc; simp [hc] at hne
        rw [if_pos hc]
        dsimp only
        rw [Nat.add_sub_of_le (by omega : p.1 ≤ p.2)]
    · -- Near-diagonal sum: m ≤ n < m + 4 → map (m, n) to (n - m, n) ∈ range 4 × Icc 1 (N + 4)
      rw [← 𝓺                  ]
      have hRHS : 33600 * ∑ x ∈ 𝒜          1 (N + 4), divFn x =
          ∑ q ∈ (𝒯            4) ×ˢ (𝒜          1 (N + 4)), 8400 * divFn q.2 := by
        rw [𝓩                 ]
        dsimp only
        rw [𝔂               , 𝔧                , nsmul_eq_mul, ← 𝒶             ]
        ring
      rw [hRHS]
      refine sum_le_sum_of_injOn (fun p => (p.2 - p.1, p.2)) ?_ ?_ ?_ ?_
      · intro p hp hne
        simp only [𝓪                 , 𝒬             , 𝓙               ] at hp ⊢
        have hc : p.1 ≤ p.2 ∧ p.2 < p.1 + 4 := by by_contra hc; simp [hc] at hne
        exact ⟨by omega, ⟨by omega, by omega⟩⟩
      · intro p₁ _ hne₁ p₂ _ hne₂ heq
        have hc₁ : p₁.1 ≤ p₁.2 ∧ p₁.2 < p₁.1 + 4 := by by_contra hc; simp [hc] at hne₁
        have hc₂ : p₂.1 ≤ p₂.2 ∧ p₂.2 < p₂.1 + 4 := by by_contra hc; simp [hc] at hne₂
        simp only [Prod.mk.injEq] at heq
        ext <;> omega
      · intro q _
        have := divFn_nonneg q.2; positivity
      · intro p _ hne
        have hc : p.1 ≤ p.2 ∧ p.2 < p.1 + 4 := by by_contra hc; simp [hc] at hne
        rw [if_pos hc]
  -- Combine all three elementary bounds
  set L := 𝒢        (2 * ((N : ℝ) + 4)) + 1
  have hL_ge1 : 1 ≤ L := by
    dsimp [L]
    linarith [𝓌               (show (1 : ℝ) ≤ 2 * ((N : ℝ) + 4) by linarith)]
  have hlogN_le : 𝒢        (N : ℝ) + 1 ≤ L := by
    dsimp [L]
    have hN_pos : (0 : ℝ) < (N : ℝ) := 𝒵.mpr            (by omega)
    linarith [𝒹               hN_pos (show (N : ℝ) ≤ 2 * ((N : ℝ) + 4) by linarith)]
  have hlog2N_le : 𝒢        (2 * (N : ℝ)) + 1 ≤ L := by
    dsimp [L]
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    linarith [𝒹               h2N_pos (show 2 * (N : ℝ) ≤ 2 * ((N : ℝ) + 4) by linarith)]
  have hlogN4_le : 𝒢        ((N : ℝ) + 4) + 1 ≤ L := by
    dsimp [L]
    have hpos : (0 : ℝ) < (N : ℝ) + 4 := by positivity
    linarith [𝒹               hpos (show (N : ℝ) + 4 ≤ 2 * ((N : ℝ) + 4) by linarith)]
  have hb1 : (∑ n ∈ 𝒜          1 N, divFn n / 𝒥         (n : ℝ)) ^ 2 ≤ 4 * (N : ℝ) * L ^ 2 := by
    have h1 := (sum_divFn_div_sqrt_le hN1).trans (mul_le_mul_of_nonneg_left hlogN_le (by positivity))
    have hnn : 0 ≤ ∑ n ∈ 𝒜          1 N, divFn n / 𝒥         (n : ℝ) :=
      𝓯                 fun _ _ => by positivity
    calc (∑ n ∈ 𝒜          1 N, divFn n / 𝒥         (n : ℝ)) ^ 2
        ≤ (2 * 𝒥         (N : ℝ) * L) ^ 2 := pow_le_pow_left₀ hnn h1 2
      _ = 4 * 𝒥         (N : ℝ) ^ 2 * L ^ 2 := by ring
      _ = 4 * (N : ℝ) * L ^ 2 := by rw [𝓨            hN_nn]
  have hb2 : ∑ k ∈ 𝒜          1 N, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ 𝒜          1 N, divFn m * divFn (m + k) ≤
      16 * (N : ℝ) * L ^ 3 := by
    have hnn : 0 ≤ 𝒢        (2 * (N : ℝ)) + 1 := by
      have : (1 : ℝ) ≤ 2 * (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        linarith
      linarith [𝓌               this]
    refine (shifted_divFn_sum_le hN1).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hlog2N_le 3) (by positivity)
  have hb3 : ∑ x ∈ 𝒜          1 (N + 4), divFn x ≤ ((N : ℝ) + 4) * L := by
    have h := sum_divFn_le (show 1 ≤ N + 4 by omega)
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_left hlogN4_le (by positivity))
  have hL_sq : L ≤ L ^ 3 := by nlinarith
  have hL2_le : L ^ 2 ≤ L ^ 3 := by nlinarith
  have hN_le : (N : ℝ) ≤ (N : ℝ) + 4 := by linarith
  nlinarith


theorem twisted_littleO : OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1_H2_R1.H2 := by
  unfold OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1_H2_R1.H2
  intro A q
  let f : ℕ → ℕ → ℝ → ℝ := fun m n t => (star (chi2 t) * (dirTerm m t * dirTerm n t)).re
  let a : ℕ → ℕ → ℝ := fun m n => max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))
  let S : ℝ → Finset ℕ := fun T => 𝒜          1 ⌊T / (2 * Real.pi)⌋₊
  let H : ℝ → ℝ := fun T => ∑ m ∈ S T, ∑ n ∈ S T, ∫ t in (a m n)..T, f m n t
  let G : ℝ → ℝ := fun T => ∑ m ∈ S T, ∑ n ∈ S T, ∫ t in (max (10000 : ℝ) (a m n))..T, f m n t
  let d : ℕ → ℕ → ℝ := fun m n => ∫ t in (a m n)..(max (10000 : ℝ) (a m n)), f m n t
  let S₀ : Finset ℕ := 𝒜          1 ⌊(10000 : ℝ) / (2 * Real.pi)⌋₊
  let D₀ : ℝ := ∑ m ∈ S₀, ∑ n ∈ S₀, d m n
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcont : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Continuous (f m n) := by
    intro m n hm hn
    exact 𝓀.comp                     ((continuous_star.comp continuous_chi2).mul
      ((continuous_dirTerm hm).mul (continuous_dirTerm hn)))
  have hlarge : ∀ k : ℕ, k ∉ S₀ → 1 ≤ k → (10000 : ℝ) < 2 * Real.pi * (k : ℝ) := by
    intro k hk hk1
    have hk' : ⌊(10000 : ℝ) / (2 * Real.pi)⌋₊ < k := by
      by_contra hc
      push_neg at hc
      exact hk (𝒬.mpr              ⟨hk1, hc⟩)
    have h := Nat.lt_of_floor_lt hk'
    rw [div_lt_iff₀ h2pi] at h
    linarith
  have hvan : ∀ m n : ℕ, (m ∉ S₀ ∨ n ∉ S₀) → 1 ≤ m → 1 ≤ n → d m n = 0 := by
    intro m n hmn hm hn
    have hbig : (10000 : ℝ) ≤ a m n := by
      rcases hmn with h | h
      · exact le_trans (hlarge m h hm).le (le_max_left _ _)
      · exact le_trans (hlarge n h hn).le (le_max_right _ _)
    simp only [d, max_eq_right hbig, intervalIntegral.integral_same]
  have hsplit : ∀ T : ℝ, 10000 ≤ T → H T = D₀ + G T := by
    intro T hT
    have hsub : S₀ ⊆ S T :=
      𝕾                     le_rfl (Nat.floor_le_floor (div_le_div_of_nonneg_right hT h2pi.le))
    have hterm : ∀ m ∈ S T, ∀ n ∈ S T, ∫ t in (a m n)..T, f m n t =
        d m n + ∫ t in (max (10000 : ℝ) (a m n))..T, f m n t := by
      intro m hm n hn
      have hm1 : 1 ≤ m := (𝒬.mp              hm).1
      have hn1 : 1 ≤ n := (𝒬.mp              hn).1
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((hcont m n hm1 hn1).intervalIntegrable _ _)
        ((hcont m n hm1 hn1).intervalIntegrable _ _)).symm
    have hH : H T = ∑ m ∈ S T, ∑ n ∈ S T, d m n + G T := by
      change ∑ m ∈ S T, ∑ n ∈ S T, ∫ t in (a m n)..T, f m n t =
        ∑ m ∈ S T, ∑ n ∈ S T, d m n +
          ∑ m ∈ S T, ∑ n ∈ S T, ∫ t in (max (10000 : ℝ) (a m n))..T, f m n t
      rw [← 𝒿                     ]
      apply 𝒪                rfl
      intro m hm
      rw [← 𝒿                     ]
      apply 𝒪                rfl
      intro n hn
      exact hterm m hm n hn
    have e1 : ∑ m ∈ S₀, ∑ n ∈ S₀, d m n = ∑ m ∈ S₀, ∑ n ∈ S T, d m n := by
      apply 𝒪                rfl
      intro m hm
      apply 𝔦                 hsub
      intro n hn hn0
      exact hvan m n (Or.inr hn0) (𝒬.mp              hm).1 (𝒬.mp              hn).1
    have e2 : ∑ m ∈ S₀, ∑ n ∈ S T, d m n = ∑ m ∈ S T, ∑ n ∈ S T, d m n := by
      apply 𝔦                 hsub
      intro m hm hm0
      apply 𝕷                 
      intro n hn
      exact hvan m n (Or.inl hm0) (𝒬.mp              hm).1 (𝒬.mp              hn).1
    rw [hH, ← e2, ← e1]
  have hGb : ∀ T : ℝ, 10000 ≤ T → |G T| ≤ 1600000 * T * 𝒢        T ^ 3 := by
    intro T hT
    have h2pi_ge : 6 ≤ 2 * Real.pi := by linarith [𝔲               ]
    set N := ⌊T / (2 * Real.pi)⌋₊ with hNdef
    have hN_le_T : (N : ℝ) ≤ T / 6 := by
      have h1 : (N : ℝ) ≤ T / (2 * Real.pi) := 𝕍            (by positivity)
      have h2 : T / (2 * Real.pi) ≤ T / 6 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) h2pi_ge
      linarith
    have hN4_le : (N : ℝ) + 4 ≤ T := by linarith
    have hlogT_ge : 2 ≤ 𝒢        T := by
      have hexp2 : 𝓜        2 ≤ 10000 := by
        have h1 : 𝓜        1 < 3 := 𝖊.trans                  (by norm_num)
        have h2 : 𝓜        2 = 𝓜        1 * 𝓜        1 := by
          rw [← 𝖌           ]; norm_num
        nlinarith [𝔜            1]
      have hle : 𝓜        2 ≤ T := hexp2.trans hT
      have h := 𝒹               (𝔜            2) hle
      rwa [𝔛           ] at h
    have hlog_bound : 𝒢        (2 * ((N : ℝ) + 4)) + 1 ≤ 2 * 𝒢        T := by
      have h1 : 2 * ((N : ℝ) + 4) ≤ T := by linarith
      have h2 : 𝒢        (2 * ((N : ℝ) + 4)) ≤ 𝒢        T :=
        𝒹               (by positivity) h1
      linarith
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := 𝒱               N
    have hlogN4_nn : 0 ≤ 𝒢        (2 * ((N : ℝ) + 4)) + 1 := by
      linarith [𝓌               (show (1 : ℝ) ≤ 2 * ((N : ℝ) + 4) by linarith)]
    have hcube2 : (𝒢        (2 * ((N : ℝ) + 4)) + 1) ^ 3 ≤ 8 * 𝒢        T ^ 3 := by
      have := pow_le_pow_left₀ hlogN4_nn hlog_bound 3
      linarith [show (2 * 𝒢        T) ^ 3 = 8 * 𝒢        T ^ 3 by ring]
    have hb_cross : 200000 * ((N : ℝ) + 4) * (𝒢        (2 * ((N : ℝ) + 4)) + 1) ^ 3 ≤
        1600000 * T * 𝒢        T ^ 3 := by
      have h1 : 200000 * ((N : ℝ) + 4) * (𝒢        (2 * ((N : ℝ) + 4)) + 1) ^ 3 ≤
          200000 * T * (8 * 𝒢        T ^ 3) :=
        mul_le_mul (by linarith) hcube2 (by positivity) (by positivity)
      linarith
    have hcross : |G T| ≤ 200000 * ((N : ℝ) + 4) * (𝒢        (2 * ((N : ℝ) + 4)) + 1) ^ 3 :=
      cross_sum_bound hT
    exact hcross.trans hb_cross
  have hbound : ∀ᶠ T : ℝ in atTop, ‖H T‖ ≤ |D₀| + 1600000 * T * 𝒢        T ^ 3 := by
    filter_upwards [eventually_ge_atTop (10000 : ℝ)] with T hT
    rw [𝓈               , hsplit T hT]
    exact (abs_add_le _ _).trans (by linarith [hGb T hT])
  have hHo : H =o[atTop] fun T : ℝ => T * 𝒢        T ^ 4 := by
    set C₀ : ℝ := |D₀|
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have h1 : Tendsto (fun T : ℝ => C₀ / (T * 𝒢        T ^ 4)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      have hlog4 : Tendsto (fun T : ℝ => 𝒢        T ^ 4) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp 𝔟                     
      exact Filter.Tendsto.atTop_mul_atTop₀ tendsto_id hlog4
    have h2 : Tendsto (fun T : ℝ => (1600000 : ℝ) / 𝒢        T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop 𝔟                     
    have hev1 : ∀ᶠ T : ℝ in atTop, C₀ / (T * 𝒢        T ^ 4) < c / 2 :=
      h1.eventually (Iio_mem_nhds (by positivity))
    have hev2 : ∀ᶠ T : ℝ in atTop, (1600000 : ℝ) / 𝒢        T < c / 2 :=
      h2.eventually (Iio_mem_nhds (by positivity))
    filter_upwards [hbound, hev1, hev2, eventually_gt_atTop (2 : ℝ)] with T hT hT1 hT2 hTgt2
    have hTpos : 0 < T := by linarith
    have hlog_pos : 0 < 𝒢        T := 𝖇            (by linarith)
    have hden_pos : 0 < T * 𝒢        T ^ 4 := by positivity
    rw [𝓈                (T * 𝒢        T ^ 4), abs_of_pos hden_pos]
    have hC1 : C₀ < (c / 2) * (T * 𝒢        T ^ 4) := (div_lt_iff₀ hden_pos).mp hT1
    have hC2 : 1600000 * T * 𝒢        T ^ 3 < (c / 2) * (T * 𝒢        T ^ 4) := by
      have hlt := (div_lt_iff₀ hlog_pos).mp hT2
      have hmul := mul_lt_mul_of_pos_right hlt (show 0 < T * 𝒢        T ^ 3 by positivity)
      linarith [show (c / 2) * 𝒢        T * (T * 𝒢        T ^ 3) = (c / 2) * (T * 𝒢        T ^ 4) by ring,
        show (1600000 : ℝ) * (T * 𝒢        T ^ 3) = 1600000 * T * 𝒢        T ^ 3 by ring]
    linarith
  refine hHo.congr_left ?_
  intro T
  simp only [H, S, a, f]
  apply 𝒪                rfl
  intro i _
  apply 𝒪                rfl
  intro j _
  have hmax : max (2 * Real.pi * (i : ℝ)) (2 * Real.pi * (j : ℝ)) = (max (i : ℝ) j) * (2 * Real.pi) := by
    rw [max_mul_of_nonneg (i : ℝ) (j : ℝ) (show (0 : ℝ) ≤ 2 * Real.pi by positivity),
      mul_comm (i : ℝ), mul_comm (j : ℝ)]
  rw [hmax]
  apply intervalIntegral.integral_congr
  intro t _
  show (star (chi2 t) * (dirTerm i t * dirTerm j t)).re = ((starRingEnd ℂ) (q t) * A i t * A j t).re
  rw [mul_assoc]
  rfl

end ZetaMomentsH2Proof

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1_H2_R1.H2 :=
  ZetaMomentsH2Proof.twisted_littleO
