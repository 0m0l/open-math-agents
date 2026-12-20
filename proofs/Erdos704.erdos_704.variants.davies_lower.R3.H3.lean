import OMAReductions.R_Erdos704_erdos_704_variants_davies_lower_R3
import Mathlib
open Complex renaming norm_real → 𝔲,ofReal_tsum → 𝕶,ofReal_ofNat → 𝕷,ofReal_mul → 𝕸
open ENNReal renaming ofReal → 𝒢,ofReal_lt_top → 𝒱,measurable_ofReal → 𝒸,ofReal_mul → 𝓌,toReal_ofReal → 𝓍,continuous_ofReal → 𝔟,toReal_add → 𝔯,toReal_pos → 𝕮,toReal_mono → 𝕯,toReal_eq_zero_iff → 𝕰,toReal → 𝕱,ofReal_one → 𝕲,ofReal_le_ofReal → 𝕳,mul_lt_top → 𝕴,add_left_inj → 𝕵
open Filter.Eventually renaming of_forall → 𝒴
open Finset renaming mem_filter → 𝒳,mem_univ → 𝒾,univ → 𝓙,sum_le_sum → 𝓨,abs_sum_le_sum_abs → 𝓶,prod_congr → 𝓹,prod_mul_distrib → 𝓽,prod_eq_zero → 𝔮,prod_nonneg → 𝔱,sum_const → 𝔹,mem_image → 𝔾,card_univ → 𝕀,abs_prod → 𝕆,mem_coe → 𝕎,sum_union → 𝕹,sum_sub_distrib → 𝕺,sum_mul → 𝕻,sum_image → 𝕼,sum_add_distrib → 𝕽,prod_image → 𝕾,notMem_empty → 𝕿,mul_sum → 𝖀,min'_mem → 𝖁,min'_le → 𝖂,mem_union → 𝖃,mem_range → 𝖄,induction_on → 𝖅,eq_empty_iff_forall_notMem → 𝖆,disjoint_left → 𝖇,card_image_of_injective → 𝖈
open Fintype renaming card_fin → 𝔐,equivFin → 𝕪,card_le_of_injective → 𝕫,card_coe → 𝕬,card → 𝕭
open Function renaming Injective → 𝓉,comp_apply → 𝔈,comp_def → 𝔍,Periodic → 𝔭
open Int renaming floor_le → 𝕠,le_ceil → 𝕣
open MeasureTheory renaming integral_Icc_eq_integral_Ioc → 𝒹,ae_restrict_iff' → 𝓒
open Nat renaming factorial_succ → 𝒷,cast_nonneg → 𝓀,cast_one → 𝓋,floor → 𝓠,cast_add → 𝓢,floor_le → 𝓳,cast_mul → 𝓴,cast_zero → 𝔤,cast_sub → 𝔫,lt_floor_add_one → 𝔶,add_sub_cancel → 𝕄,factorial_one → 𝕍,mul_one → 𝕡,le_succ → 𝕢
open Polynomial renaming eval_mul → 𝓫,eval_X → 𝓱,eval_comp → 𝓾,eval_one → 𝔂,eval_add → 𝔃,eval_prod → 𝔢,X → 𝔷,C → 𝔸,eval_sub → 𝕦,eval_natCast → 𝕧,eval_C → 𝕨,ascPochhammer_smeval_eq_eval → 𝕩
open Real renaming log → 𝒜,exp → 𝒞,sin → 𝒥,cos → 𝒦,arccos → 𝒩,sqrt → 𝒪,Gamma → 𝒬,continuous_sqrt → 𝒯,pi_pos → 𝒲,norm_eq_abs → 𝒵,continuous_rpow_const → 𝒽,exp_pos → 𝓂,rpow_natCast → 𝓃,cos_le_one → 𝓅,neg_one_le_cos → 𝓆,log_mul → 𝓇,dist_eq → 𝓈,continuous_arccos → 𝓊,hasDerivAt_rpow_const → 𝓎,volume_singleton → 𝓏,Gamma_pos_of_pos → 𝓐,sin_eq_zero_iff → 𝓔,rpow_pos_of_pos → 𝓖,sqrt_pos → 𝓣,cos_arccos → 𝓥,Gamma_add_one → 𝓦,sin_nonneg_of_nonneg_of_le_pi → 𝓧,sin_pi_sub → 𝓭,log_nonpos → 𝓯,log_le_log → 𝓰,log_div → 𝓲,arccos_nonneg → 𝓵,rpow_neg → 𝓺,rpow_add → 𝓻,sq_sqrt → 𝔁,exp_le_exp → 𝔄,arccos_cos → 𝔅,arccos_le_arccos → 𝔇,measurable_log → 𝔊,rpow_one → 𝔎,sin_neg → 𝔑,exp_add → 𝔒,sqrt_eq_rpow → 𝔓,arccos_le_pi → 𝔔,summable_pow_div_factorial → 𝔘,rpow_nonneg → 𝔙,cos_sub_cos → 𝔚,one_sub_sq_div_two_le_cos → 𝔛,sin_pos_of_pos_of_lt_pi → 𝔞,mul_rpow → 𝔣,sin_pi_div_two_sub → 𝔦,cos_pos_of_mem_Ioo → 𝔧,log_one → 𝔨,exp_neg → 𝔩,Gamma_one_half_eq → 𝔪,strictAntiOn_cos → 𝔬,rpow_def_of_pos → 𝔰,add_one_le_exp → 𝔵,sqrt_le_sqrt → 𝕂,rpow_le_rpow → 𝕃,sin_two_mul → 𝕌,volume_Icc → 𝕏,two_pi_pos → 𝕐,sin_add_pi → 𝕒,sqrt_mul → 𝕓,sqrt_div → 𝕔,sin_zero → 𝕕,rpow_mul → 𝕖,one_rpow → 𝕗,log_prod → 𝕘,inv_rpow → 𝕙,sqrt_sq → 𝕛,log_pow → 𝕝,exp_mul → 𝕞,exp_log → 𝕟,cosh → 𝕤,tan → 𝕥,zero_rpow → 𝖏,volume_Ioo → 𝖐,tendsto_exp_atBot → 𝖑,sqrt_zero → 𝖒,sqrt_one → 𝖓,sqrt_nonneg → 𝖔,sqrt_eq_iff_eq_sq → 𝖕,sin_pi_div_two → 𝖖,sin_pi → 𝖗,sin_le_one → 𝖘,rpow_sub → 𝖙,rpow_neg_one → 𝖚,rpow_le_rpow_of_exponent_le → 𝖛,rpow_le_one → 𝖜,rpow_div_two_eq_sqrt → 𝖝,rpow_add_one → 𝖞,pi_lt_four → 𝖟,pi_gt_three → Ā,one_sub_inv_le_log_of_pos → ā,one_le_exp → Ă,one_add_tan_sq_mul_cos_sq_eq_one → ă,mul_le_sin → Ą,log_rpow → ą,log_nonneg → Ć,log_lt_log → ć,log_le_sub_one_of_pos → Ĉ,log_exp → ĉ,lipschitzWith_cos → Ċ,hasSum_cosh → ċ,hasSum_cos → Č,hasDerivAt_tan → č,hasDerivAt_arccos → Ď,exp_zero → ď,exp_nat_mul → Đ,exp_le_one_iff → đ,cos_zero → Ē,cos_pi → ē,cos_eq_cos_iff → Ĕ,continuous_sin → ĕ,continuous_cos → Ė,arccos_one → ė,arccos_neg_one → Ę,Gamma_nonneg_of_nonneg → ę,Gamma_nat_eq_factorial → Ě
open Ring renaming choose → 𝔜,multichoose_eq → 𝖋,factorial_nsmul_multichoose_eq_ascPochhammer → 𝖌,choose_natCast → 𝖍,add_choose_eq → 𝖎
open Set renaming mem_ofPred_eq → 𝒰,indicator_of_notMem → 𝒶,indicator_of_mem → 𝒻,countable_range → 𝒿,mem_singleton_iff → 𝓁,inter_subset_left → 𝓑,mem_Ioc → 𝓗,mem_empty_iff_false → 𝓘,univ → 𝓚,mem_Icc → 𝓛,mem_iUnion → 𝓜,uIoc_of_le → 𝓩,uIcc_of_le → 𝓪,range → 𝓬,uIoc → 𝓷,Icc_subset_Icc → 𝓸,disjoint_left → 𝓼,mem_preimage → 𝓿,Ioc_subset_Icc_self → 𝔀,compl_inter_self → 𝔉,mem_sdiff → 𝔏,mem_inter_iff → 𝔖,inter_eq_left → 𝔗,disjoint_singleton_right → 𝔡,Icc_union_Ioc_eq_Icc → 𝔥,uIcc → 𝔳,mem_Ioo → 𝔴,univ_prod_univ → 𝕁,preimage_univ → 𝕊,mem_union → 𝕚


-- Davies polynomial certificate for R3.H3, adapted from the merged R1.H1 proof.
-- This composes tkaiman's R1.H1.R1 reduction with its two analytic proofs.
-- Bessel certificate: masmt555, PR #113334, commit e90b06d3d584.
-- Arcsine potential and polynomial completion: the merged proof of R1.H1.R1.H2.

section

/-!
# Reduction of `Erdos704.erdos_704.variants.davies_lower.R1.H1` (Davies's Base-2 Polynomial Certificate)

Following Section 9 (lines 2694–2905) of J. Davies, *Measurable obstructions to the chromatic
number of Euclidean space* (2026), we reduce `OMA.R_Erdos704_erdos_704_variants_davies_lower_R3.H3`
(existence of a polynomial `P` with `P(0) = 1` and `P(s²) Ω_d(s/(2π)) ≥ -B` where
`B ≤ 2^{-d + o(d)}`) to its two classical analytic pillars:

1. (`H1`) **Bessel representation and zero-distribution asymptotic** (Davies eq. (9.1) &
   Lemma `lem:base-two-bessel`): for sufficiently large `d` (`ν = d/2 - 1`), the spherical average
   `Ω_d(s/(2π))` has `L` positive zeros `j_1, ..., j_L ∈ (ν, 2ν]` cancelling its sign changes on
   `[0, 2ν]`, satisfies `|Ω_d(s/(2π))| ≤ Γ(ν + 1) (2/s)^ν` for `s > 0`, and has limiting zero
   distribution `(1/ν) ∑ f(ν² / j_ℓ²) → ∫_{1/4}^1 f(t) √(1-t)/(2π t^{3/2}) dt`.
2. (`H2`) **Logarithmic potential of the averaged arcsine measure** (Davies eqs.
   `eq:base-two-arcsine`–`eq:base-two-constant-potential`): there exists a finite Borel measure `μ`
   supported on `[0, 1]` of total mass `1/2`, agreeing with `√(1-t)/(2π t^{3/2}) dt` on `[1/4, 1]`,
   having continuous strictly increasing CDF on `[0, 1/4]` with slope `≥ 1/(2π)`, and satisfying
   `∫ max(log |y - t|, -M) dμ ≤ 1 - 3 log 2 + ε` for every `y ∈ [0, 1/4]` and large `M`.

Inside `main`, we prove all remaining steps of Davies's Section 9 completely from scratch:
- Elementary self-contained Stirling upper bound `Γ(ν + 1) (2/ν)^ν ≤ 2 e² (ν + 1)² (2/e)^ν` for
  every integer or half-integer `ν = d/2 - 1 ≥ 2`.
- Quantile placement of the `k = ⌊ν/2⌋ - L` free roots `t_1, ..., t_k ∈ (0, 1/4)` via the
  intermediate value theorem, with explicit mesh bound `t_{i+1} - t_i ≤ 2π F(1/4)/(k+1)`.
- Weak convergence `(1/ν) ∑ f(t_i) → ∫_{[0, 1/4]} f dμ` and uniform logarithmic upper bound on
  `max_{y ∈ [0, 1/4]} |R(y)|` via compactness / finite `ε`-net and truncated logarithms
  (Davies Lemma `lem:base-two-root-placement`).
- Construction of `P(z) = ∏ (1 - z/j_ℓ²) ∏ (1 - t_i z/ν²)` with `P(0) = 1`, sign cancellation on
  `[0, 2ν]`, the `y = ν²/s²` factorization on `[2ν, ∞)`, and the final bound `c^d ≤ 1 + 1/B`.
-/

-- Reduction Erdos704.erdos_704.variants.davies_lower.R1.H1.R1 of Erdos704.erdos_704.variants.davies_lower.R1.H1
-- Credit: @tkaiman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

open Filter Finset MeasureTheory Polynomial
open scoped Topology Classical BigOperators

namespace OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H1_R1

/- ### Helper 1: Elementary Stirling upper bound for `Γ(ν + 1)` at integer and half-integer `ν` -/

private lemma factorial_le_exp_mul (m : ℕ) (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ 𝒞        1 * (m : ℝ) * ((m : ℝ) / 𝒞        1) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [𝕍                , 𝓋           , pow_one, mul_one]
    have he : 𝒞        1 ≠ 0 := (𝓂            1).ne'
    have : 𝒞        1 * (1 / 𝒞        1) = 1 := by field_simp [he]
    linarith
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have he_pos : (0 : ℝ) < 𝒞        1 := 𝓂            1
    have hlog : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * 𝒜        (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      have h1 := ā                              (div_pos hk1_pos hk_pos)
      have hinv : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]; ring
      rw [hinv] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 hk1_pos.le
      rwa [mul_one_div_cancel hk1_pos.ne'] at hmul
    have hexp_le : 𝒞        1 ≤ (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1) := by
      calc 𝒞        1 ≤ 𝒞        (((k + 1 : ℕ) : ℝ) * 𝒜        (((k + 1 : ℕ) : ℝ) / (k : ℝ))) :=
            𝔄.mpr               hlog
        _ = ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ ((k + 1 : ℕ) : ℝ)) := by
            rw [𝔰                    (div_pos hk1_pos hk_pos), mul_comm]
        _ = (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1) := 𝓃                 _ _
    have hstep : (k : ℝ) * ((k : ℝ) / 𝒞        1) ^ k ≤
        (((k + 1 : ℕ) : ℝ) / 𝒞        1) ^ (k + 1) := by
      have h1 : 𝒞        1 * (k : ℝ) ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by
        rw [div_pow, le_div_iff₀ (pow_pos hk_pos _)] at hexp_le
        exact hexp_le
      rw [div_pow, div_pow, le_div_iff₀ (pow_pos he_pos _)]
      have h2 : (k : ℝ) * ((k : ℝ) ^ k / 𝒞        1 ^ k) * 𝒞        1 ^ (k + 1) =
          𝒞        1 * (k : ℝ) ^ (k + 1) := by
        rw [pow_succ (𝒞        1), pow_succ (k : ℝ)]
        field_simp [(pow_pos he_pos k).ne']
      linarith
    calc ((k + 1).factorial : ℝ)
        = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
            rw [𝒷                 , 𝓴           ]
      _ ≤ ((k + 1 : ℕ) : ℝ) * (𝒞        1 * (k : ℝ) * ((k : ℝ) / 𝒞        1) ^ k) :=
            mul_le_mul_of_nonneg_left ih hk1_pos.le
      _ = 𝒞        1 * ((k + 1 : ℕ) : ℝ) * ((k : ℝ) * ((k : ℝ) / 𝒞        1) ^ k) := by ring
      _ ≤ 𝒞        1 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / 𝒞        1) ^ (k + 1) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)

private lemma gamma_nat_add_half_le (m : ℕ) :
    𝒬          ((m : ℝ) + 1 / 2) ≤ 2 * (m.factorial : ℝ) := by
  induction m with
  | zero =>
    simp only [𝔤            , zero_add, Nat.factorial_zero, 𝓋           , mul_one,
      𝔪                     ]
    have hpi : Real.pi ≤ 4 := 𝖟.le              
    calc 𝒪         Real.pi ≤ 𝒪         4 := 𝕂                 hpi
      _ = 2 := by norm_num
  | succ k ih =>
    have hpos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
    have hrec : 𝒬          (((k + 1 : ℕ) : ℝ) + 1 / 2) =
        ((k : ℝ) + 1 / 2) * 𝒬          ((k : ℝ) + 1 / 2) := by
      have : ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 := by push_cast; ring
      rw [this, 𝓦                  hpos.ne']
    rw [hrec, 𝒷                 , 𝓴           ]
    have hle : (k : ℝ) + 1 / 2 ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hGnn : 0 ≤ 𝒬          ((k : ℝ) + 1 / 2) := ę                           hpos.le
    calc ((k : ℝ) + 1 / 2) * 𝒬          ((k : ℝ) + 1 / 2)
        ≤ ((k + 1 : ℕ) : ℝ) * 𝒬          ((k : ℝ) + 1 / 2) := mul_le_mul_of_nonneg_right hle hGnn
      _ ≤ ((k + 1 : ℕ) : ℝ) * (2 * (k.factorial : ℝ)) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = 2 * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) := by ring

private lemma gamma_prefactor_le (d : ℕ) (hd : 6 ≤ d) :
    let ν : ℝ := (d : ℝ) / 2 - 1
    𝒬          (ν + 1) * (2 / ν) ^ ν ≤
      2 * 𝒞        2 * (ν + 1) ^ 2 * 𝒞        ((𝒜        2 - 1) * ν) := by
  intro ν
  have hν_ge2 : (2 : ℝ) ≤ ν := by
    have : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp [ν]; linarith
  have hν_pos : 0 < ν := by linarith
  have he_pos : 0 < 𝒞        1 := 𝓂            1
  have hbase_eq : (ν / 𝒞        1) ^ ν * (2 / ν) ^ ν = 𝒞        ((𝒜        2 - 1) * ν) := by
    rw [← 𝔣             (by positivity) (by positivity)]
    have hmul : ν / 𝒞        1 * (2 / ν) = 2 / 𝒞        1 := by field_simp [hν_pos.ne', he_pos.ne']
    rw [hmul, 𝔰                    (by positivity), 𝓲            (by norm_num) he_pos.ne',
      ĉ           ]
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm3 : 3 ≤ m := by omega
    have hν_nat : ν = ((m - 1 : ℕ) : ℝ) := by
      dsimp [ν]
      have : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by rw [𝔫            (by omega)]; simp
      push_cast; linarith
    have hG_eq : 𝒬          (ν + 1) = ((m - 1).factorial : ℝ) := by
      rw [hν_nat, Ě                          ]
    have hfac := factorial_le_exp_mul (m - 1) (by omega)
    rw [← hν_nat, ← hG_eq] at hfac
    have hpow_eq : (ν / 𝒞        1) ^ (m - 1) = (ν / 𝒞        1) ^ ν := by
      rw [hν_nat, 𝓃                ]
    rw [hpow_eq] at hfac
    have hstep1 : 𝒬          (ν + 1) * (2 / ν) ^ ν ≤
        𝒞        1 * ν * 𝒞        ((𝒜        2 - 1) * ν) := by
      calc 𝒬          (ν + 1) * (2 / ν) ^ ν
          ≤ (𝒞        1 * ν * (ν / 𝒞        1) ^ ν) * (2 / ν) ^ ν :=
            mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = 𝒞        1 * ν * ((ν / 𝒞        1) ^ ν * (2 / ν) ^ ν) := by ring
        _ = 𝒞        1 * ν * 𝒞        ((𝒜        2 - 1) * ν) := by rw [hbase_eq]
    have hcoeff : 𝒞        1 * ν ≤ 2 * 𝒞        2 * (ν + 1) ^ 2 := by
      have he12 : 𝒞        1 ≤ 𝒞        2 := 𝔄.mpr               (by norm_num)
      have h1 : ν ≤ (ν + 1) ^ 2 := by nlinarith
      nlinarith [𝓂            1, 𝓂            2]
    exact hstep1.trans (mul_le_mul_of_nonneg_right hcoeff (𝓂            _).le)
  · have hm3 : 3 ≤ m := by omega
    have hν_eq : ν + 1 = (m : ℝ) + 1 / 2 := by dsimp [ν]; push_cast; ring
    have hm_eq : (m : ℝ) = ν + 1 / 2 := by linarith
    have hG_le : 𝒬          (ν + 1) ≤ 2 * (m.factorial : ℝ) := by
      rw [hν_eq]; exact gamma_nat_add_half_le m
    have hfac := factorial_le_exp_mul m (by omega)
    have hpow_m : ((m : ℝ) / 𝒞        1) ^ m ≤
        𝒞        1 * (ν + 1) * (ν / 𝒞        1) ^ ν := by
      have h1 : ((m : ℝ) / 𝒞        1) ^ m = ((m : ℝ) / 𝒞        1) ^ (m : ℝ) :=
        (𝓃                 _ _).symm
      rw [h1, hm_eq, 𝓻             (by positivity),
        show (ν + 1 / 2) / 𝒞        1 = (ν / 𝒞        1) * (1 + 1 / (2 * ν)) by
          field_simp [hν_pos.ne', he_pos.ne'],
        𝔣             (by positivity) (by positivity)]
      have hterm1 : (1 + 1 / (2 * ν)) ^ ν ≤ 𝒞        1 := by
        have hle := 𝔵                   (1 / (2 * ν))
        have h1' : 1 + 1 / (2 * ν) ≤ 𝒞        (1 / (2 * ν)) := by linarith
        calc (1 + 1 / (2 * ν)) ^ ν
            ≤ (𝒞        (1 / (2 * ν))) ^ ν := 𝕃                 (by positivity) h1' hν_pos.le
          _ = 𝒞        (1 / (2 * ν) * ν) := (𝕞            _ _).symm
          _ = 𝒞        (1 / 2) := by congr 1; field_simp [hν_pos.ne']
          _ ≤ 𝒞        1 := 𝔄.mpr               (by norm_num)
      have hterm2 : ((ν / 𝒞        1) * (1 + 1 / (2 * ν))) ^ ((1 : ℝ) / 2) ≤ ν + 1 := by
        have hrew : (ν / 𝒞        1) * (1 + 1 / (2 * ν)) = (ν + 1 / 2) / 𝒞        1 := by
          field_simp [hν_pos.ne', he_pos.ne']
        rw [hrew]
        have hle1 : (ν + 1 / 2) / 𝒞        1 ≤ ν + 1 := by
          have he1 : (1 : ℝ) ≤ 𝒞        1 := Ă               (by norm_num)
          calc (ν + 1 / 2) / 𝒞        1 ≤ (ν + 1 / 2) / 1 :=
                div_le_div_of_nonneg_left (by positivity) zero_lt_one he1
            _ ≤ ν + 1 := by linarith
        have hle2 : (ν + 1) ^ ((1 : ℝ) / 2) ≤ ν + 1 := by
          calc (ν + 1) ^ ((1 : ℝ) / 2) ≤ (ν + 1) ^ (1 : ℝ) :=
                𝖛                                (by linarith) (by norm_num)
            _ = ν + 1 := 𝔎             _
        exact (𝕃                 (by positivity) hle1 (by norm_num)).trans hle2
      calc (ν / 𝒞        1) ^ ν * (1 + 1 / (2 * ν)) ^ ν *
              ((ν / 𝒞        1) * (1 + 1 / (2 * ν))) ^ ((1 : ℝ) / 2)
          ≤ (ν / 𝒞        1) ^ ν * 𝒞        1 * (ν + 1) := by gcongr
        _ = 𝒞        1 * (ν + 1) * (ν / 𝒞        1) ^ ν := by ring
    have he2 : 𝒞        1 * 𝒞        1 = 𝒞        2 := by
      rw [← 𝔒           ]; norm_num
    have hG_final : 𝒬          (ν + 1) ≤ 2 * 𝒞        2 * (ν + 1) ^ 2 * (ν / 𝒞        1) ^ ν := by
      have hmr : (m : ℝ) ≤ ν + 1 := by linarith
      calc 𝒬          (ν + 1)
          ≤ 2 * (m.factorial : ℝ) := hG_le
        _ ≤ 2 * (𝒞        1 * (m : ℝ) * ((m : ℝ) / 𝒞        1) ^ m) := by gcongr
        _ ≤ 2 * (𝒞        1 * (ν + 1) * (𝒞        1 * (ν + 1) * (ν / 𝒞        1) ^ ν)) := by gcongr
        _ = 2 * (𝒞        1 * 𝒞        1) * (ν + 1) ^ 2 * (ν / 𝒞        1) ^ ν := by ring
        _ = 2 * 𝒞        2 * (ν + 1) ^ 2 * (ν / 𝒞        1) ^ ν := by rw [he2]
    calc 𝒬          (ν + 1) * (2 / ν) ^ ν
        ≤ (2 * 𝒞        2 * (ν + 1) ^ 2 * (ν / 𝒞        1) ^ ν) * (2 / ν) ^ ν :=
          mul_le_mul_of_nonneg_right hG_final (by positivity)
      _ = 2 * 𝒞        2 * (ν + 1) ^ 2 * ((ν / 𝒞        1) ^ ν * (2 / ν) ^ ν) := by ring
      _ = 2 * 𝒞        2 * (ν + 1) ^ 2 * 𝒞        ((𝒜        2 - 1) * ν) := by rw [hbase_eq]

/- ### Helper 2: Quantile root placement on `(0, 1/4)` and Riemann–Stieltjes bound -/

private lemma quantile_root_placement (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hF_cont : ContinuousOn (fun t : ℝ => (μ (Set.Icc 0 t)).toReal) (Set.Icc 0 (1 / 4)))
    (hF_zero : (μ (Set.Icc 0 0)).toReal = 0)
    (hF_pos : 0 < (μ (Set.Icc 0 (1 / 4))).toReal)
    (hF_slope : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 / 4 →
      (b - a) / (2 * Real.pi) ≤ (μ (Set.Icc 0 b)).toReal - (μ (Set.Icc 0 a)).toReal)
    (k : ℕ) :
    ∃ t : Fin k → ℝ,
      (∀ i : Fin k, 0 < t i ∧ t i < 1 / 4) ∧
      ∀ (g : ℝ → ℝ) (B_g η_g : ℝ), ContinuousOn g (Set.Icc 0 (1 / 4)) → 0 ≤ B_g → 0 ≤ η_g →
        (∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), |g x| ≤ B_g) →
        (∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) (1 / 4) → y ∈ Set.Icc (0 : ℝ) (1 / 4) →
          |x - y| ≤ 2 * Real.pi * (μ (Set.Icc 0 (1 / 4))).toReal / ((k + 1 : ℕ) : ℝ) →
          |g x - g y| ≤ η_g) →
        |(μ (Set.Icc 0 (1 / 4))).toReal / ((k + 1 : ℕ) : ℝ) * (∑ i : Fin k, g (t i)) -
          ∫ x in Set.Icc (0 : ℝ) (1 / 4), g x ∂μ| ≤
          η_g * (μ (Set.Icc 0 (1 / 4))).toReal +
          B_g * ((μ (Set.Icc 0 (1 / 4))).toReal / ((k + 1 : ℕ) : ℝ)) := by
  let F : ℝ → ℝ := fun x => (μ (Set.Icc 0 x)).toReal
  let M₀ : ℝ := F (1 / 4)
  have hM₀_pos : 0 < M₀ := hF_pos
  have hF_mono : MonotoneOn F (Set.Icc 0 (1 / 4)) := by
    intro a ha b hb hab
    have := hF_slope a b ha.1 hab hb.2
    have hnn : 0 ≤ (b - a) / (2 * Real.pi) := div_nonneg (by linarith) (by positivity)
    linarith
  have hex_tau : ∀ r : ℕ, r ≤ k + 1 →
      ∃ x ∈ Set.Icc (0 : ℝ) (1 / 4), F x = (r : ℝ) / ((k + 1 : ℕ) : ℝ) * M₀ := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0; exact ⟨0, ⟨le_rfl, by norm_num⟩, by simp [F, hF_zero]⟩
    by_cases hrk : r = k + 1
    · subst hrk
      refine ⟨1 / 4, ⟨by norm_num, le_rfl⟩, ?_⟩
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]; rfl
    have hmem : (r : ℝ) / ((k + 1 : ℕ) : ℝ) * M₀ ∈ Set.Icc (F 0) (F (1 / 4)) := by
      have hF0 : F 0 = 0 := hF_zero
      rw [hF0]
      refine ⟨by positivity, ?_⟩
      have hle1 : (r : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hr
      calc (r : ℝ) / ((k + 1 : ℕ) : ℝ) * M₀ ≤ 1 * M₀ := mul_le_mul_of_nonneg_right hle1 hM₀_pos.le
        _ = F (1 / 4) := one_mul _
    exact intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 4) hF_cont hmem
  choose τ_raw hτ_mem hτ_val using hex_tau
  let τ : Fin (k + 2) → ℝ := fun r =>
    if r.1 = 0 then 0 else if r.1 = k + 1 then 1 / 4 else τ_raw r.1 (by omega)
  have hτ_Icc : ∀ r : Fin (k + 2), τ r ∈ Set.Icc (0 : ℝ) (1 / 4) := by
    intro r; dsimp [τ]; split_ifs
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨by norm_num, le_rfl⟩
    · exact hτ_mem r.1 (by omega)
  have hτ_F : ∀ r : Fin (k + 2), F (τ r) = (r.1 : ℝ) / ((k + 1 : ℕ) : ℝ) * M₀ := by
    intro r; dsimp [τ]; split_ifs with h0 hk1
    · rw [h0]; simp [F, hF_zero]
    · rw [hk1]; have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]; rfl
    · exact hτ_val r.1 (by omega)
  have hτ_strict : ∀ r₁ r₂ : Fin (k + 2), r₁ < r₂ → τ r₁ < τ r₂ := by
    intro r₁ r₂ hlt
    by_contra hge; push Not at hge
    have hF_le := hF_mono (hτ_Icc r₂) (hτ_Icc r₁) hge
    rw [hτ_F r₁, hτ_F r₂] at hF_le
    have hltR : (r₁.1 : ℝ) < (r₂.1 : ℝ) := by exact_mod_cast hlt
    have hdiv : (r₁.1 : ℝ) / ((k + 1 : ℕ) : ℝ) < (r₂.1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
      div_lt_div_of_pos_right hltR (by positivity)
    nlinarith
  have hτ_step : ∀ j : Fin (k + 1),
      τ j.succ - τ j.castSucc ≤ 2 * Real.pi * M₀ / ((k + 1 : ℕ) : ℝ) := by
    intro j
    have hlt : τ j.castSucc < τ j.succ := hτ_strict _ _ Fin.castSucc_lt_succ
    have h1 := hF_slope (τ j.castSucc) (τ j.succ) (hτ_Icc _).1 hlt.le (hτ_Icc _).2
    change (τ j.succ - τ j.castSucc) / (2 * Real.pi) ≤ F (τ j.succ) - F (τ j.castSucc) at h1
    rw [hτ_F j.succ, hτ_F j.castSucc] at h1
    have hdiff : ((j.succ.1 : ℝ) / ((k + 1 : ℕ) : ℝ) * M₀) -
        ((j.castSucc.1 : ℝ) / ((k + 1 : ℕ) : ℝ) * M₀) = M₀ / ((k + 1 : ℕ) : ℝ) := by
      simp only [Fin.val_succ, Fin.val_castSucc, 𝓢           , 𝓋           ]
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [hdiff, div_le_iff₀ (by positivity)] at h1
    linarith [show M₀ / ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = 2 * Real.pi * M₀ / ((k + 1 : ℕ) : ℝ) by ring]
  have hmeas_Ioc : ∀ j : Fin (k + 1),
      (μ (Set.Ioc (τ j.castSucc) (τ j.succ))).toReal = M₀ / ((k + 1 : ℕ) : ℝ) := by
    intro j
    have hlt : τ j.castSucc < τ j.succ := hτ_strict _ _ Fin.castSucc_lt_succ
    have hdisj : Disjoint (Set.Icc (0 : ℝ) (τ j.castSucc)) (Set.Ioc (τ j.castSucc) (τ j.succ)) :=
      𝓼.mpr                 fun x h1 h2 => not_lt_of_ge h1.2 h2.1
    have hunion : Set.Icc (0 : ℝ) (τ j.castSucc) ∪ Set.Ioc (τ j.castSucc) (τ j.succ) =
        Set.Icc (0 : ℝ) (τ j.succ) :=
      𝔥                        (hτ_Icc _).1 hlt.le
    have hadd : μ (Set.Icc (0 : ℝ) (τ j.succ)) =
        μ (Set.Icc (0 : ℝ) (τ j.castSucc)) + μ (Set.Ioc (τ j.castSucc) (τ j.succ)) := by
      rw [← hunion, measure_union hdisj measurableSet_Ioc]
    have htoReal := congrArg 𝕱              hadd
    rw [𝔯                  (measure_ne_top μ _) (measure_ne_top μ _)] at htoReal
    have hF1 : (μ (Set.Icc (0 : ℝ) (τ j.castSucc))).toReal = F (τ j.castSucc) := rfl
    have hF2 : (μ (Set.Icc (0 : ℝ) (τ j.succ))).toReal = F (τ j.succ) := rfl
    rw [hF1, hF2, hτ_F j.castSucc, hτ_F j.succ] at htoReal
    simp only [Fin.val_succ, Fin.val_castSucc, 𝓢           , 𝓋           ] at htoReal
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hdiff : ((j.1 : ℝ) + 1) / ((k : ℝ) + 1) * M₀ - (j.1 : ℝ) / ((k : ℝ) + 1) * M₀ =
        M₀ / ((k : ℝ) + 1) := by field_simp [hne]; ring
    push_cast
    linarith
  let t : Fin k → ℝ := fun i => τ ⟨i.1 + 1, by omega⟩
  refine ⟨t, fun i => ?_, ?_⟩
  · have h0 : τ ⟨0, by omega⟩ = 0 := by simp [τ]
    have h1 : τ ⟨k + 1, by omega⟩ = 1 / 4 := by simp [τ]
    refine ⟨?_, ?_⟩
    · rw [← h0]; exact hτ_strict ⟨0, by omega⟩ ⟨i.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    · rw [← h1]; exact hτ_strict ⟨i.1 + 1, by omega⟩ ⟨k + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  · intro g B_g η_g hg_cont hBg hηg hg_bd hg_osc
    have hμ0 : μ ({(0 : ℝ)}) = 0 := by
      have : Set.Icc (0 : ℝ) 0 = {0} := Set.Icc_self 0
      rw [← this]
      exact (𝕰                          _).mp hF_zero |>.resolve_right (measure_ne_top μ _)
    have hIcc_eq_Ioc : ∫ x in Set.Icc (0 : ℝ) (1 / 4), g x ∂μ =
        ∫ x in Set.Ioc (0 : ℝ) (1 / 4), g x ∂μ := by
      have hae : (Set.Icc (0 : ℝ) (1 / 4) : Set ℝ) =ᵐ[μ] Set.Ioc (0 : ℝ) (1 / 4) := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun x hx => ?_) hμ0, measure_mono_null (fun x hx => ?_) measure_empty⟩
        · simp only [𝔏            , 𝓛          , 𝓗          , 𝓁                    ] at hx ⊢
          by_contra hne; exact hx.2 ⟨lt_of_le_of_ne hx.1.1 (Ne.symm hne), hx.1.2⟩
        · simp only [𝔏            , 𝓛          , 𝓗          , 𝓘                      ] at hx ⊢
          exact hx.2 ⟨hx.1.1.le, hx.1.2⟩
      exact setIntegral_congr_set hae
    have hpart_union : (⋃ j ∈ (𝓙           : Finset (Fin (k + 1))),
        Set.Ioc (τ j.castSucc) (τ j.succ)) = Set.Ioc (0 : ℝ) (1 / 4) := by
      have h0 : τ ⟨0, by omega⟩ = 0 := by simp [τ]
      have h1 : τ ⟨k + 1, by omega⟩ = 1 / 4 := by simp [τ]
      ext x; simp only [𝓜             , 𝒾              , exists_true_left, 𝓗          ]
      constructor
      · rintro ⟨j, hj1, hj2⟩
        exact ⟨lt_of_le_of_lt (hτ_Icc _).1 hj1, hj2.trans (hτ_Icc _).2⟩
      · rintro ⟨hx0, hx1⟩
        let S : Finset (Fin (k + 1)) := 𝓙.filter           fun j => x ≤ τ j.succ
        have hS_ne : S.Nonempty := ⟨⟨k, by omega⟩, 𝒳.mpr                 ⟨𝒾               _, by
          change x ≤ τ ⟨k + 1, by omega⟩; rw [h1]; exact hx1⟩⟩
        let j₀ := S.min' hS_ne
        have hj₀_mem := 𝒳.mp                 (𝖁               S hS_ne)
        refine ⟨j₀, ?_, hj₀_mem.2⟩
        by_cases hj0 : j₀.1 = 0
        · have : j₀.castSucc = ⟨0, by omega⟩ := Fin.ext hj0
          rw [this, h0]; exact hx0
        · let jprev : Fin (k + 1) := ⟨j₀.1 - 1, by omega⟩
          have hlt : jprev < j₀ := Fin.lt_def.mpr (by dsimp [jprev]; omega)
          have hnot : jprev ∉ S := fun hm => not_le_of_gt hlt (𝖂              S jprev hm)
          have hgt : τ jprev.succ < x := by
            by_contra hle; push Not at hle
            exact hnot (𝒳.mpr                 ⟨𝒾               _, hle⟩)
          have heq : jprev.succ = j₀.castSucc := Fin.ext (by simp [jprev]; omega)
          rwa [heq] at hgt
    have hdisj_all : ((𝓙           : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint
        (fun j : Fin (k + 1) => Set.Ioc (τ j.castSucc) (τ j.succ)) := by
      intro j₁ _ j₂ _ hne
      wlog hlt : j₁ < j₂ generalizing j₁ j₂
      · exact (this (𝕎.mpr              (𝒾               _)) (𝕎.mpr              (𝒾               _)) hne.symm
          (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
      refine 𝓼.mpr                 fun x h1 h2 => ?_
      have hle : τ j₁.succ ≤ τ j₂.castSucc := by
        rcases eq_or_lt_of_le (show j₁.succ ≤ j₂.castSucc by simp [Fin.le_def]; omega) with heq | hlt'
        · rw [heq]
        · exact (hτ_strict _ _ hlt').le
      linarith [h1.2, h2.1]
    have hg_int_Icc : IntegrableOn g (Set.Icc (0 : ℝ) (1 / 4)) μ :=
      hg_cont.integrableOn_compact isCompact_Icc
    have hg_int : ∀ j ∈ (𝓙           : Finset (Fin (k + 1))),
        IntegrableOn g (Set.Ioc (τ j.castSucc) (τ j.succ)) μ := fun j _ =>
      hg_int_Icc.mono_set fun x hx => ⟨(hτ_Icc _).1.trans hx.1.le, hx.2.trans (hτ_Icc _).2⟩
    have hsum_int : ∫ x in Set.Icc (0 : ℝ) (1 / 4), g x ∂μ =
        ∑ j : Fin (k + 1), ∫ x in Set.Ioc (τ j.castSucc) (τ j.succ), g x ∂μ := by
      rw [hIcc_eq_Ioc, ← hpart_union]
      exact integral_biUnion_finset 𝓙           (fun _ _ => measurableSet_Ioc) hdisj_all hg_int
    rw [hsum_int, Fin.sum_univ_castSucc, 𝖀             ]
    have hdiff_eq : (∑ i : Fin k, M₀ / ((k + 1 : ℕ) : ℝ) * g (t i)) -
        ((∑ i : Fin k, ∫ x in Set.Ioc (τ i.castSucc.castSucc) (τ i.castSucc.succ), g x ∂μ) +
          ∫ x in Set.Ioc (τ (Fin.last k).castSucc) (τ (Fin.last k).succ), g x ∂μ) =
        (∑ i : Fin k, (M₀ / ((k + 1 : ℕ) : ℝ) * g (t i) -
          ∫ x in Set.Ioc (τ i.castSucc.castSucc) (τ i.castSucc.succ), g x ∂μ)) -
        ∫ x in Set.Ioc (τ (Fin.last k).castSucc) (τ (Fin.last k).succ), g x ∂μ := by
      rw [𝕺                     ]; ring
    rw [hdiff_eq]
    have hterm_bd : ∀ i : Fin k,
        |M₀ / ((k + 1 : ℕ) : ℝ) * g (t i) -
          ∫ x in Set.Ioc (τ i.castSucc.castSucc) (τ i.castSucc.succ), g x ∂μ| ≤
        η_g * (M₀ / ((k + 1 : ℕ) : ℝ)) := by
      intro i
      let s := Set.Ioc (τ i.castSucc.castSucc) (τ i.castSucc.succ)
      have hti : τ i.castSucc.succ = t i := rfl
      have hconst : M₀ / ((k + 1 : ℕ) : ℝ) * g (t i) = ∫ _x in s, g (t i) ∂μ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, hmeas_Ioc i.castSucc]
      have hconst_int : IntegrableOn (fun _x : ℝ => g (t i)) s μ := integrableOn_const (measure_ne_top μ s)
      rw [hconst, ← integral_sub hconst_int (hg_int i.castSucc (𝒾               _))]
      calc |∫ x in s, (g (t i) - g x) ∂μ|
          ≤ ∫ x in s, |g (t i) - g x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _x in s, η_g ∂μ := by
            refine setIntegral_mono_on (hconst_int.sub
                (hg_int i.castSucc (𝒾               _))).abs
              (integrableOn_const (measure_ne_top μ s)) measurableSet_Ioc fun x hx => ?_
            have hx_Icc : x ∈ Set.Icc (0 : ℝ) (1 / 4) :=
              ⟨(hτ_Icc _).1.trans hx.1.le, hx.2.trans (hτ_Icc _).2⟩
            have ht_Icc : t i ∈ Set.Icc (0 : ℝ) (1 / 4) := hτ_Icc _
            have hdist : |t i - x| ≤ 2 * Real.pi * M₀ / ((k + 1 : ℕ) : ℝ) := by
              rw [← hti, abs_of_nonneg (by linarith [hx.2])]
              linarith [hx.1, hτ_step i.castSucc]
            exact hg_osc (t i) x ht_Icc hx_Icc hdist
        _ = η_g * (M₀ / ((k + 1 : ℕ) : ℝ)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, hmeas_Ioc i.castSucc, mul_comm]
    have hlast_bd : |∫ x in Set.Ioc (τ (Fin.last k).castSucc) (τ (Fin.last k).succ), g x ∂μ| ≤
        B_g * (M₀ / ((k + 1 : ℕ) : ℝ)) := by
      let s := Set.Ioc (τ (Fin.last k).castSucc) (τ (Fin.last k).succ)
      calc |∫ x in s, g x ∂μ|
          ≤ ∫ x in s, |g x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _x in s, B_g ∂μ := by
            refine setIntegral_mono_on (hg_int (Fin.last k) (𝒾               _)).abs
              (integrableOn_const (measure_ne_top μ s)) measurableSet_Ioc fun x hx =>
              hg_bd x ⟨(hτ_Icc _).1.trans hx.1.le, hx.2.trans (hτ_Icc _).2⟩
        _ = B_g * (M₀ / ((k + 1 : ℕ) : ℝ)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, hmeas_Ioc (Fin.last k), mul_comm]
    have hsum_bd : |∑ i : Fin k, (M₀ / ((k + 1 : ℕ) : ℝ) * g (t i) -
          ∫ x in Set.Ioc (τ i.castSucc.castSucc) (τ i.castSucc.succ), g x ∂μ)| ≤
        η_g * M₀ := by
      calc |∑ i : Fin k, _|
          ≤ ∑ i : Fin k, |M₀ / ((k + 1 : ℕ) : ℝ) * g (t i) -
              ∫ x in Set.Ioc (τ i.castSucc.castSucc) (τ i.castSucc.succ), g x ∂μ| :=
            𝓶                         _ _
        _ ≤ ∑ _i : Fin k, (η_g * (M₀ / ((k + 1 : ℕ) : ℝ))) := 𝓨                 fun i _ => hterm_bd i
        _ = (k : ℝ) / ((k + 1 : ℕ) : ℝ) * (η_g * M₀) := by
            simp only [𝔹               , 𝕀               , 𝔐               , nsmul_eq_mul]; ring
        _ ≤ 1 * (η_g * M₀) := by
            gcongr; rw [div_le_one (by positivity)]; exact_mod_cast 𝕢           k
        _ = η_g * M₀ := one_mul _
    calc |(∑ i : Fin k, _) - ∫ x in Set.Ioc (τ (Fin.last k).castSucc) (τ (Fin.last k).succ), g x ∂μ|
        ≤ |∑ i : Fin k, _| + |∫ x in Set.Ioc (τ (Fin.last k).castSucc) (τ (Fin.last k).succ), g x ∂μ| :=
          abs_sub _ _
      _ ≤ η_g * M₀ + B_g * (M₀ / ((k + 1 : ℕ) : ℝ)) := add_le_add hsum_bd hlast_bd

/- ### Helper 3: Exponential domination and polynomial certificate assembly -/

private lemma exp_domination_eventually {c ε : ℝ} (hc_pos : 0 < c)
    (hgap : 0 < 𝒜        2 - 𝒜        c - 2 * ε) :
    ∀ᶠ d : ℕ in atTop,
      let ν : ℝ := (d : ℝ) / 2 - 1
      2 * 𝒞        2 * (ν + 1) ^ 2 * 𝒞        ((-2 * 𝒜        2 + 4 * ε) * ν) ≤ (c ^ d)⁻¹ := by
  let a : ℝ := 𝒜        2 - 𝒜        c - 2 * ε
  have ha_pos : 0 < a := hgap
  have hpoly_zero : Tendsto (fun d : ℕ =>
      2 * 𝒞        2 * ((d : ℝ) / 2) ^ 2 * 𝒞        (2 * 𝒜        2 - 4 * ε) *
        𝒞        (-(a * (d : ℝ)))) atTop (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ => x ^ 2 * 𝒞        (-(a * x))) atTop (𝓝 0) := by
      have hdom : Tendsto (fun x : ℝ => (27 / a ^ 3) / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun x _ => by positivity⟩) ?_ hdom
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hexp_lb : (a * x / 3) ^ 3 ≤ 𝒞        (a * x) := by
        have h1 : a * x / 3 ≤ 𝒞        (a * x / 3) := by linarith [𝔵                   (a * x / 3)]
        calc (a * x / 3) ^ 3 ≤ (𝒞        (a * x / 3)) ^ 3 :=
              pow_le_pow_left₀ (by positivity) h1 3
          _ = 𝒞        ((3 : ℕ) * (a * x / 3)) := (Đ                _ 3).symm
          _ = 𝒞        (a * x) := by congr 1; push_cast; ring
      rw [𝔩           , ← div_eq_mul_inv]
      rw [div_le_div_iff₀ (𝓂            _) hx_pos]
      have hmul : (27 / a ^ 3) * (a * x / 3) ^ 3 = x ^ 3 := by field_simp [ha_pos.ne']; ring
      have hle : x ^ 3 ≤ (27 / a ^ 3) * 𝒞        (a * x) := by
        rw [← hmul]
        exact mul_le_mul_of_nonneg_left hexp_lb (by positivity)
      nlinarith
    have hcomp := hbase.comp tendsto_natCast_atTop_atTop
    have hmul := hcomp.const_mul (2 * 𝒞        2 * (1 / 4) * 𝒞        (2 * 𝒜        2 - 4 * ε))
    rw [mul_zero] at hmul
    refine hmul.congr fun d => ?_
    simp only [𝔈                  ]
    ring_nf
  filter_upwards [hpoly_zero.eventually (Iio_mem_nhds zero_lt_one)] with d hd
  have hc_pow : (c ^ d)⁻¹ = 𝒞        (-(𝒜        c * (d : ℝ))) := by
    rw [𝔩           , 𝕞           , 𝕟            hc_pos, 𝓃                ]
  rw [hc_pow]
  have hprod_eq : 2 * 𝒞        2 * ((d : ℝ) / 2 - 1 + 1) ^ 2 *
      𝒞        ((-2 * 𝒜        2 + 4 * ε) * ((d : ℝ) / 2 - 1)) * 𝒞        (𝒜        c * (d : ℝ)) =
      2 * 𝒞        2 * ((d : ℝ) / 2) ^ 2 * 𝒞        (2 * 𝒜        2 - 4 * ε) *
        𝒞        (-(a * (d : ℝ))) := by
    have h1 : (d : ℝ) / 2 - 1 + 1 = (d : ℝ) / 2 := by ring
    rw [h1]
    have h2 : 𝒞        ((-2 * 𝒜        2 + 4 * ε) * ((d : ℝ) / 2 - 1)) * 𝒞        (𝒜        c * (d : ℝ)) =
        𝒞        (2 * 𝒜        2 - 4 * ε) * 𝒞        (-(a * (d : ℝ))) := by
      rw [← 𝔒           , ← 𝔒           ]; congr 1; dsimp [a]; ring
    calc 2 * 𝒞        2 * ((d : ℝ) / 2) ^ 2 *
            𝒞        ((-2 * 𝒜        2 + 4 * ε) * ((d : ℝ) / 2 - 1)) * 𝒞        (𝒜        c * (d : ℝ))
        = 2 * 𝒞        2 * ((d : ℝ) / 2) ^ 2 *
            (𝒞        ((-2 * 𝒜        2 + 4 * ε) * ((d : ℝ) / 2 - 1)) * 𝒞        (𝒜        c * (d : ℝ))) := by ring
      _ = _ := by rw [h2]; ring
  rw [𝔩           , ← one_div, le_div_iff₀ (𝓂            _)]
  linarith [hprod_eq, hd]

private lemma polynomial_certificate_step {d Ld kd : ℕ} {c ε : ℝ}
    (hd6 : 6 ≤ d) (hc_pos : 0 < c)
    (hm_eq : Ld + kd = 𝓠         (((d : ℝ) / 2 - 1) / 2))
    (hexp : 2 * 𝒞        2 * (((d : ℝ) / 2 - 1) + 1) ^ 2 *
      𝒞        ((-2 * 𝒜        2 + 4 * ε) * ((d : ℝ) / 2 - 1)) ≤ (c ^ d)⁻¹)
    (jd : Fin Ld → ℝ) (td : Fin kd → ℝ)
    (hj_range : ∀ ℓ : Fin Ld, (d : ℝ) / 2 - 1 < jd ℓ ∧ jd ℓ ≤ 2 * ((d : ℝ) / 2 - 1))
    (ht_mem : ∀ i : Fin kd, 0 < td i ∧ td i < 1 / 4)
    (hj_sign : ∀ s ∈ Set.Icc (0 : ℝ) (2 * ((d : ℝ) / 2 - 1)),
      0 ≤ (∏ ℓ : Fin Ld, (1 - s ^ 2 / (jd ℓ) ^ 2)) *
        ((∫ u in (-1 : ℝ)..1, 𝒦        (2 * Real.pi * (s / (2 * Real.pi)) * u) *
            (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
          (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))))
    (hΩ_bd : ∀ s : ℝ, 0 < s →
      |(∫ u in (-1 : ℝ)..1, 𝒦        (2 * Real.pi * (s / (2 * Real.pi)) * u) *
          (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
        (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))| ≤
        𝒬          (((d : ℝ) / 2 - 1) + 1) * (2 / s) ^ ((d : ℝ) / 2 - 1))
    (hR_bd : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 4),
      |(∏ ℓ : Fin Ld, (y - ((d : ℝ) / 2 - 1) ^ 2 / (jd ℓ) ^ 2)) * (∏ i : Fin kd, (y - td i))| ≤
      𝒞        ((1 - 3 * 𝒜        2 + 4 * ε) * ((d : ℝ) / 2 - 1))) :
    ∃ (P : Polynomial ℝ) (B : ℝ),
      P.eval 0 = 1 ∧ 0 < B ∧ c ^ d ≤ 1 + 1 / B ∧
      ∀ s : ℝ, 0 ≤ s →
        -B ≤ P.eval (s ^ 2) *
          ((∫ u in (-1 : ℝ)..1, 𝒦        (2 * Real.pi * (s / (2 * Real.pi)) * u) *
              (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
            (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))) := by
  let ν : ℝ := (d : ℝ) / 2 - 1
  have hν_ge2 : (2 : ℝ) ≤ ν := by
    have h6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd6
    dsimp [ν]; linarith
  have hν_pos : 0 < ν := by linarith
  let m : ℕ := 𝓠         (ν / 2)
  have hm_le : (m : ℝ) ≤ ν / 2 := 𝓳            (by linarith)
  let P : Polynomial ℝ :=
    (∏ ℓ : Fin Ld, (1 - 𝔸            (((jd ℓ) ^ 2)⁻¹) * 𝔷           )) *
    (∏ i : Fin kd, (1 - 𝔸            (td i / ν ^ 2) * 𝔷           ))
  let B : ℝ := 2 * 𝒞        2 * (ν + 1) ^ 2 * 𝒞        ((-2 * 𝒜        2 + 4 * ε) * ν)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  refine ⟨P, B, ?_, hB_pos, ?_, ?_⟩
  · simp [P, 𝔢                   ]
  · have hexp' : B * c ^ d ≤ 1 := by
      have h1 : B ≤ 1 / c ^ d := by simpa [one_div, B, ν] using hexp
      exact (le_div_iff₀ (pow_pos hc_pos d)).mp h1
    have hinv : c ^ d ≤ 1 / B := (le_div_iff₀ hB_pos).mpr (by linarith)
    linarith
  · intro s hs
    have hPeval : P.eval (s ^ 2) =
        (∏ ℓ : Fin Ld, (1 - s ^ 2 / (jd ℓ) ^ 2)) *
        (∏ i : Fin kd, (1 - td i * s ^ 2 / ν ^ 2)) := by
      simp only [P, 𝓫                  , 𝔢                   , 𝕦                  ,
        𝔂                  , 𝕨                , 𝓱                ]
      congr 1
      · refine 𝓹                 rfl fun ℓ _ => by ring
      · refine 𝓹                 rfl fun i _ => by ring
    rw [hPeval]
    by_cases hs2 : s ≤ 2 * ν
    · have hfree_nn : 0 ≤ ∏ i : Fin kd, (1 - td i * s ^ 2 / ν ^ 2) := by
        refine 𝔱                  fun i _ => ?_
        have hti_le : td i ≤ 1 / 4 := (ht_mem i).2.le
        have hs_sq : s ^ 2 ≤ 4 * ν ^ 2 := by nlinarith
        have hmul : td i * s ^ 2 ≤ ν ^ 2 := by nlinarith [(ht_mem i).1]
        have hdiv : td i * s ^ 2 / ν ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hmul
        linarith
      have hsign := hj_sign s ⟨hs, hs2⟩
      have hprod_nn : 0 ≤ (∏ ℓ : Fin Ld, (1 - s ^ 2 / (jd ℓ) ^ 2)) *
          (∏ i : Fin kd, (1 - td i * s ^ 2 / ν ^ 2)) *
          ((∫ u in (-1 : ℝ)..1, 𝒦        (2 * Real.pi * (s / (2 * Real.pi)) * u) *
              (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
            (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))) := by
        have hrew : (∏ ℓ : Fin Ld, (1 - s ^ 2 / (jd ℓ) ^ 2)) *
            (∏ i : Fin kd, (1 - td i * s ^ 2 / ν ^ 2)) *
            ((∫ u in (-1 : ℝ)..1, 𝒦        (2 * Real.pi * (s / (2 * Real.pi)) * u) *
                (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
              (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))) =
            (∏ i : Fin kd, (1 - td i * s ^ 2 / ν ^ 2)) *
            ((∏ ℓ : Fin Ld, (1 - s ^ 2 / (jd ℓ) ^ 2)) *
              ((∫ u in (-1 : ℝ)..1, 𝒦        (2 * Real.pi * (s / (2 * Real.pi)) * u) *
                  (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
                (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)))) := by ring
        rw [hrew]
        exact mul_nonneg hfree_nn hsign
      linarith
    · push Not at hs2
      have hs_pos : 0 < s := by linarith
      let y : ℝ := ν ^ 2 / s ^ 2
      have hy_pos : 0 < y := by dsimp [y]; positivity
      have hy_le : y ≤ 1 / 4 := by
        dsimp [y]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have hP_y : (∏ ℓ : Fin Ld, (1 - s ^ 2 / (jd ℓ) ^ 2)) *
          (∏ i : Fin kd, (1 - td i * s ^ 2 / ν ^ 2)) =
          y⁻¹ ^ m * ((∏ ℓ : Fin Ld, (y - ν ^ 2 / (jd ℓ) ^ 2)) *
            (∏ i : Fin kd, (y - td i))) := by
        have h1 : ∏ ℓ : Fin Ld, (1 - s ^ 2 / (jd ℓ) ^ 2) =
            y⁻¹ ^ Ld * ∏ ℓ : Fin Ld, (y - ν ^ 2 / (jd ℓ) ^ 2) := by
          calc ∏ ℓ : Fin Ld, (1 - s ^ 2 / (jd ℓ) ^ 2)
              = ∏ ℓ : Fin Ld, (y⁻¹ * (y - ν ^ 2 / (jd ℓ) ^ 2)) := by
                refine 𝓹                 rfl fun ℓ _ => ?_
                dsimp [y]
                have hjne : jd ℓ ≠ 0 := by dsimp [ν] at hν_pos; linarith [(hj_range ℓ).1]
                field_simp [hν_pos.ne', hs_pos.ne', hjne]
            _ = (∏ _ℓ : Fin Ld, y⁻¹) * ∏ ℓ : Fin Ld, (y - ν ^ 2 / (jd ℓ) ^ 2) := 𝓽                      
            _ = y⁻¹ ^ Ld * ∏ ℓ : Fin Ld, (y - ν ^ 2 / (jd ℓ) ^ 2) := by simp
        have h2 : ∏ i : Fin kd, (1 - td i * s ^ 2 / ν ^ 2) =
            y⁻¹ ^ kd * ∏ i : Fin kd, (y - td i) := by
          calc ∏ i : Fin kd, (1 - td i * s ^ 2 / ν ^ 2)
              = ∏ i : Fin kd, (y⁻¹ * (y - td i)) := by
                refine 𝓹                 rfl fun i _ => ?_
                dsimp [y]; field_simp [hν_pos.ne', hs_pos.ne']
            _ = (∏ _i : Fin kd, y⁻¹) * ∏ i : Fin kd, (y - td i) := 𝓽                      
            _ = y⁻¹ ^ kd * ∏ i : Fin kd, (y - td i) := by simp
        change Ld + kd = m at hm_eq
        rw [h1, h2, ← hm_eq, pow_add]; ring
      have h2s_eq : (2 / s) ^ ν = (2 / ν) ^ ν * y ^ (ν / 2) := by
        have hy_rpow : y ^ (ν / 2) = (ν / s) ^ ν := by
          dsimp [y]
          rw [← div_pow, ← 𝓃                 (ν / s) 2, ← 𝕖             (by positivity)]
          congr 1; push_cast; ring
        rw [hy_rpow, ← 𝔣             (by positivity) (by positivity)]
        congr 1; field_simp [hν_pos.ne', hs_pos.ne']
      have hy_pow_le : y⁻¹ ^ m * y ^ (ν / 2) ≤ 1 := by
        rw [← 𝓃                 y⁻¹ m, 𝕙             hy_pos.le, ← 𝓺             hy_pos.le,
          ← 𝓻             hy_pos]
        have hexp_nn : 0 ≤ -(m : ℝ) + ν / 2 := by linarith
        exact 𝖜                hy_pos.le (by linarith) hexp_nn
      have hpre := gamma_prefactor_le d hd6
      have hR := hR_bd y ⟨hy_pos.le, hy_le⟩
      have habs_le : |(∏ ℓ : Fin Ld, (1 - s ^ 2 / (jd ℓ) ^ 2)) *
          (∏ i : Fin kd, (1 - td i * s ^ 2 / ν ^ 2)) *
          ((∫ u in (-1 : ℝ)..1, 𝒦        (2 * Real.pi * (s / (2 * Real.pi)) * u) *
              (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
            (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)))| ≤ B := by
        rw [abs_mul, hP_y, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hy_pos) m)]
        calc y⁻¹ ^ m * |(∏ ℓ : Fin Ld, (y - ν ^ 2 / (jd ℓ) ^ 2)) * (∏ i : Fin kd, (y - td i))| *
              |(∫ u in (-1 : ℝ)..1, 𝒦        (2 * Real.pi * (s / (2 * Real.pi)) * u) *
                  (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
                (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))|
            ≤ y⁻¹ ^ m * |(∏ ℓ : Fin Ld, (y - ν ^ 2 / (jd ℓ) ^ 2)) * (∏ i : Fin kd, (y - td i))| *
                (𝒬          (ν + 1) * (2 / s) ^ ν) :=
              mul_le_mul_of_nonneg_left (hΩ_bd s hs_pos) (by positivity)
          _ = (𝒬          (ν + 1) * (2 / ν) ^ ν) * (y⁻¹ ^ m * y ^ (ν / 2)) *
                |(∏ ℓ : Fin Ld, (y - ν ^ 2 / (jd ℓ) ^ 2)) * (∏ i : Fin kd, (y - td i))| := by
              rw [h2s_eq]; ring
          _ ≤ (2 * 𝒞        2 * (ν + 1) ^ 2 * 𝒞        ((𝒜        2 - 1) * ν)) * 1 *
                𝒞        ((1 - 3 * 𝒜        2 + 4 * ε) * ν) := by
              gcongr
          _ = B := by
              dsimp [B]
              rw [mul_one, mul_assoc, ← 𝔒           ]
              congr 2; ring
      linarith [neg_abs_le ((∏ ℓ : Fin Ld, (1 - s ^ 2 / (jd ℓ) ^ 2)) *
        (∏ i : Fin kd, (1 - td i * s ^ 2 / ν ^ 2)) *
        ((∫ u in (-1 : ℝ)..1, 𝒦        (2 * Real.pi * (s / (2 * Real.pi)) * u) *
            (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
          (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))))]

/- ### Hypotheses -/

/-- **Hypothesis 1 (Bessel representation and zero distribution for the spherical average `Ω_d`)**:
for all sufficiently large `d` (`ν = d/2 - 1`), the spherical average `Ω_d(s/(2π))` has `L(d)`
positive zeros `j_ℓ ∈ (ν, 2ν]` cancelling its sign changes on `[0, 2ν]`, satisfies the Bessel
amplitude bound `|Ω_d(s/(2π))| ≤ Γ(ν + 1) (2/s)^ν` for `s > 0`, and satisfies Davies's limiting
zero distribution `(1/ν) ∑ f(ν² / j_ℓ²) → ∫_{1/4}^1 f(t) √(1-t)/(2π t^{3/2}) dt` for every
continuous `f : ℝ → ℝ` (Davies 2026, eq. (9.1) and Lemma `lem:base-two-bessel`). -/
def H1 : Prop :=
  ∃ (d₀ : ℕ) (L : ℕ → ℕ) (j : ∀ d : ℕ, Fin (L d) → ℝ),
    (∀ d : ℕ, d₀ ≤ d →
      let ν : ℝ := (d : ℝ) / 2 - 1
      let Ω : ℝ → ℝ := fun t =>
        (∫ u in (-1 : ℝ)..1, 𝒦        (2 * Real.pi * t * u) * (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
        (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))
      (∀ ℓ : Fin (L d), ν < j d ℓ ∧ j d ℓ ≤ 2 * ν) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) (2 * ν),
        0 ≤ (∏ ℓ : Fin (L d), (1 - s ^ 2 / (j d ℓ) ^ 2)) * Ω (s / (2 * Real.pi))) ∧
      (∀ s : ℝ, 0 < s → |Ω (s / (2 * Real.pi))| ≤ 𝒬          (ν + 1) * (2 / s) ^ ν)) ∧
    ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun d : ℕ => (((d : ℝ) / 2 - 1)⁻¹) * ∑ ℓ : Fin (L d),
          f (((d : ℝ) / 2 - 1) ^ 2 / (j d ℓ) ^ 2))
        atTop (𝓝 (∫ t in (1 / 4 : ℝ)..1, f t * (𝒪         (1 - t) / (2 * Real.pi * t ^ ((3 : ℝ) / 2)))))

/-- **Hypothesis 2 (Averaged arcsine measure and logarithmic potential)**:
there exists a finite Borel measure `μ` supported on `[0, 1]` of total mass `1/2` that agrees with
`(√(1-t) / (2π t^{3/2})) dt` on `[1/4, 1]`, has continuous CDF on `[0, 1/4]` with `μ({0}) = 0`,
`μ([0, 1/4]) > 0`, and slope `≥ 1/(2π)`, and has truncated logarithmic potential
`∫ max(log |y - t|, -M) dμ ≤ 1 - 3 log 2 + ε` for every `y ∈ [0, 1/4]` and sufficiently large `M`
(Davies 2026, eqs. `eq:base-two-arcsine`–`eq:base-two-constant-potential`). -/
def H2 : Prop :=
  ∃ (μ : Measure ℝ), IsFiniteMeasure μ ∧
    μ (Set.Icc (0 : ℝ) 1) = 𝒢              (1 / 2) ∧
    μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
    (∀ f : ℝ → ℝ, Continuous f →
      ∫ t in Set.Icc (1 / 4 : ℝ) 1, f t ∂μ =
        ∫ t in (1 / 4 : ℝ)..1, f t * (𝒪         (1 - t) / (2 * Real.pi * t ^ ((3 : ℝ) / 2)))) ∧
    ContinuousOn (fun t : ℝ => (μ (Set.Icc 0 t)).toReal) (Set.Icc 0 (1 / 4)) ∧
    (μ (Set.Icc (0 : ℝ) 0)).toReal = 0 ∧
    0 < (μ (Set.Icc (0 : ℝ) (1 / 4))).toReal ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 / 4 →
      (b - a) / (2 * Real.pi) ≤ (μ (Set.Icc 0 b)).toReal - (μ (Set.Icc 0 a)).toReal) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) (1 / 4), ∀ ε : ℝ, 0 < ε →
      ∃ M : ℝ, 0 < M ∧
        ∫ t in Set.Icc (0 : ℝ) 1, 𝒜        (max |y - t| (𝒞        (-M))) ∂μ ≤ 1 - 3 * 𝒜        2 + ε)

/- ### Main Reduction Theorem -/

theorem main : H1 → H2 → OMA.R_Erdos704_erdos_704_variants_davies_lower_R3.H3 := by
  intro hBessel hArcsine
  dsimp only [OMA.R_Erdos704_erdos_704_variants_davies_lower_R3.H3]
  intro c hc
  obtain ⟨d₀, L, j, hBes_d, hBes_lim⟩ := hBessel
  obtain ⟨μ, hμ_fin, hμ_mass, _, hμ_right, hF_cont, hF_zero, hF_pos, hF_slope, hμ_pot⟩ :=
    hArcsine
  have : IsFiniteMeasure μ := hμ_fin
  have hc_pos : 0 < c := hc.1
  have hc_lt2 : c < 2 := hc.2
  have hlogc_lt : 𝒜        c < 𝒜        2 := ć               hc_pos hc_lt2
  set ε : ℝ := (𝒜        2 - 𝒜        c) / 12
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hμ_quarter : μ ({(1 / 4 : ℝ)}) = 0 := by
    by_contra hne
    have hpos : 0 < (μ ({(1 / 4 : ℝ)})).toReal :=
      𝕮                  hne (measure_ne_top μ _)
    have hcont_left := hF_cont (1 / 4) ⟨by norm_num, le_rfl⟩
    rw [Metric.continuousWithinAt_iff] at hcont_left
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_left (μ ({(1 / 4 : ℝ)})).toReal hpos
    let a : ℝ := max 0 (1 / 4 - δ / 2)
    have ha_lt : a < 1 / 4 := max_lt (by norm_num) (by linarith)
    have ha_Icc : a ∈ Set.Icc (0 : ℝ) (1 / 4) := ⟨le_max_left _ _, ha_lt.le⟩
    have hdist : dist a (1 / 4) < δ := by
      rw [𝓈           , abs_of_neg (by linarith)]
      have : 1 / 4 - δ / 2 ≤ a := le_max_right _ _
      linarith
    have hclose := hδ ha_Icc hdist
    rw [𝓈           ] at hclose
    have hdisj : Disjoint (Set.Icc (0 : ℝ) a) {(1 / 4 : ℝ)} :=
      𝔡.mpr                            fun h => not_lt_of_ge h.2 ha_lt
    have hsub : Set.Icc (0 : ℝ) a ∪ {(1 / 4 : ℝ)} ⊆ Set.Icc (0 : ℝ) (1 / 4) :=
      Set.union_subset (Set.Icc_subset_Icc_right ha_lt.le) (Set.singleton_subset_iff.mpr ⟨by norm_num, le_rfl⟩)
    have hle : μ (Set.Icc (0 : ℝ) a) + μ {(1 / 4 : ℝ)} ≤ μ (Set.Icc (0 : ℝ) (1 / 4)) := by
      rw [← measure_union hdisj (measurableSet_singleton _)]
      exact measure_mono hsub
    have hleR := 𝕯                   (measure_ne_top μ _) hle
    rw [𝔯                  (measure_ne_top μ _) (measure_ne_top μ _)] at hleR
    rw [abs_of_nonpos (by linarith)] at hclose
    linarith
  have hint_split : ∀ g : ℝ → ℝ, Continuous g →
      ∫ t in Set.Icc (0 : ℝ) 1, g t ∂μ =
        (∫ t in Set.Icc (0 : ℝ) (1 / 4), g t ∂μ) + (∫ t in Set.Icc (1 / 4 : ℝ) 1, g t ∂μ) := by
    intro g hg
    have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (1 / 4) ∪ Set.Ioc (1 / 4 : ℝ) 1 :=
      (𝔥                        (by norm_num) (by norm_num)).symm
    have hdisj : Disjoint (Set.Icc (0 : ℝ) (1 / 4)) (Set.Ioc (1 / 4 : ℝ) 1) :=
      𝓼.mpr                 fun x h1 h2 => not_lt_of_ge h1.2 h2.1
    have hae_eq : (Set.Ioc (1 / 4 : ℝ) 1 : Set ℝ) =ᵐ[μ] Set.Icc (1 / 4 : ℝ) 1 := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun x hx => ?_) measure_empty, measure_mono_null (fun x hx => ?_) hμ_quarter⟩
      · simp only [𝔏            , 𝓗          , 𝓛          , 𝓘                      ] at hx ⊢
        exact hx.2 ⟨hx.1.1.le, hx.1.2⟩
      · simp only [𝔏            , 𝓛          , 𝓗          , 𝓁                    ] at hx ⊢
        by_contra hne; exact hx.2 ⟨lt_of_le_of_ne hx.1.1 (Ne.symm hne), hx.1.2⟩
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      (hg.continuousOn.integrableOn_compact isCompact_Icc)
      ((hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set 𝔀                      ),
      setIntegral_congr_set hae_eq]
  let M₀ : ℝ := (μ (Set.Icc (0 : ℝ) (1 / 4))).toReal
  let L_lim : ℝ := ∫ t in (1 / 4 : ℝ)..1, (1 : ℝ) * (𝒪         (1 - t) / (2 * Real.pi * t ^ ((3 : ℝ) / 2)))
  have hmass_sum : M₀ + L_lim = 1 / 2 := by
    have h1 := hint_split (fun _ => (1 : ℝ)) continuous_const
    rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      Measure.real_def, Measure.real_def, hμ_mass, 𝓍                     (by norm_num),
      hμ_right (fun _ => (1 : ℝ)) continuous_const] at h1
    linarith
  have hcover_pt : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 4),
      ∃ (M δ : ℝ), 0 < M ∧ 0 < δ ∧
        (∫ t in Set.Icc (0 : ℝ) 1, 𝒜        (max |y - t| (𝒞        (-M))) ∂μ ≤ 1 - 3 * 𝒜        2 + ε) ∧
        ∀ y' ∈ Set.Icc (0 : ℝ) (1 / 4), |y' - y| < δ → ∀ t ∈ Set.Icc (0 : ℝ) 1,
          𝒜        (max |y' - t| (𝒞        (-M))) ≤ 𝒜        (max |y - t| (𝒞        (-M))) + ε := by
    intro y hy
    obtain ⟨M, hM_pos, hM_pot⟩ := hμ_pot y hy ε hε_pos
    let Φ : ℝ × ℝ → ℝ := fun p => 𝒜        (max |p.1 - p.2| (𝒞        (-M)))
    have hΦ_cont : Continuous Φ :=
      Continuous.log (((continuous_fst.sub continuous_snd).abs).max continuous_const) fun p =>
        ne_of_gt (lt_of_lt_of_le (𝓂            (-M)) (le_max_right _ _))
    have huc := ((isCompact_Icc (a := (0 : ℝ)) (b := 1 / 4)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous hΦ_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε_pos
    refine ⟨M, δ, hM_pos, hδ_pos, hM_pot, fun y' hy' hdist t ht => ?_⟩
    have hpair_dist : dist (y', t) (y, t) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, 𝓈           ]
      exact hdist
    have hclose := hδ (y', t) ⟨hy', ht⟩ (y, t) ⟨hy, ht⟩ hpair_dist
    rw [𝓈           ] at hclose
    dsimp [Φ] at hclose
    linarith [le_abs_self (𝒜        (max |y' - t| (𝒞        (-M))) - 𝒜        (max |y - t| (𝒞        (-M))))]
  choose M_fn δ_fn hM_pos_fn hδ_pos_fn hM_pot_fn hδ_osc_fn using hcover_pt
  have hcov_open : Set.Icc (0 : ℝ) (1 / 4) ⊆
      ⋃ (y : Set.Icc (0 : ℝ) (1 / 4)), Metric.ball y.1 (δ_fn y.1 y.2) := by
    intro y hy
    exact 𝓜.mpr              ⟨⟨y, hy⟩, Metric.mem_ball_self (hδ_pos_fn y hy)⟩
  obtain ⟨S_net, hS_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun y : Set.Icc (0 : ℝ) (1 / 4) => Metric.ball y.1 (δ_fn y.1 y.2))
    (fun _ => Metric.isOpen_ball) hcov_open
  let g_net : Set.Icc (0 : ℝ) (1 / 4) → ℝ → ℝ := fun p t =>
    𝒜        (max |p.1 - t| (𝒞        (-(M_fn p.1 p.2))))
  have hg_net_cont : ∀ p : Set.Icc (0 : ℝ) (1 / 4), Continuous (g_net p) := fun p =>
    Continuous.log (((continuous_const.sub continuous_id).abs).max continuous_const) fun t =>
      ne_of_gt (lt_of_lt_of_le (𝓂            _) (le_max_right _ _))
  have hν_top : Tendsto (fun d : ℕ => (d : ℝ) / 2 - 1) atTop atTop := by
    have h1 : Tendsto (fun d : ℕ => (d : ℝ) / 2) atTop atTop :=
      Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
    exact h1.atTop_add tendsto_const_nhds
  have hL_lim : Tendsto (fun d : ℕ => (L d : ℝ) / ((d : ℝ) / 2 - 1)) atTop (𝓝 L_lim) := by
    have h1 := hBes_lim (fun _ => (1 : ℝ)) continuous_const
    refine h1.congr fun d => ?_
    simp [div_eq_inv_mul]
  have hfloor_lim : Tendsto (fun d : ℕ => ((𝓠         (((d : ℝ) / 2 - 1) / 2) : ℕ) : ℝ) / ((d : ℝ) / 2 - 1))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have hinv0 : Tendsto (fun d : ℕ => ((d : ℝ) / 2 - 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hν_top
    have hlo : Tendsto (fun d : ℕ => (1 / 2 : ℝ) - ((d : ℝ) / 2 - 1)⁻¹) atTop (𝓝 (1 / 2 : ℝ)) := by
      simpa using tendsto_const_nhds.sub hinv0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 6] with d hd
      have hν_pos : (0 : ℝ) < (d : ℝ) / 2 - 1 := by
        have h6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hlt := 𝔶                    (((d : ℝ) / 2 - 1) / 2)
      rw [le_div_iff₀ hν_pos]
      have hrew : (1 / 2 - ((d : ℝ) / 2 - 1)⁻¹) * ((d : ℝ) / 2 - 1) = ((d : ℝ) / 2 - 1) / 2 - 1 := by
        rw [sub_mul, inv_mul_cancel₀ hν_pos.ne']; ring
      linarith
    · filter_upwards [eventually_ge_atTop 6] with d hd
      have hν_pos : (0 : ℝ) < (d : ℝ) / 2 - 1 := by
        have h6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hle := 𝓳            (by linarith : (0 : ℝ) ≤ ((d : ℝ) / 2 - 1) / 2)
      rw [div_le_iff₀ hν_pos]; linarith
  let k_fn : ℕ → ℕ := fun d => 𝓠         (((d : ℝ) / 2 - 1) / 2) - L d
  have hk_pos_ev : ∀ᶠ d : ℕ in atTop, L d < 𝓠         (((d : ℝ) / 2 - 1) / 2) := by
    have hdiff : Tendsto (fun d : ℕ => ((𝓠         (((d : ℝ) / 2 - 1) / 2) : ℕ) : ℝ) / ((d : ℝ) / 2 - 1) -
        (L d : ℝ) / ((d : ℝ) / 2 - 1)) atTop (𝓝 M₀) := by
      have : (1 / 2 : ℝ) - L_lim = M₀ := by linarith [hmass_sum]
      rw [← this]; exact hfloor_lim.sub hL_lim
    filter_upwards [hdiff.eventually (Ioi_mem_nhds hF_pos), eventually_ge_atTop 6] with d hd_pos hd6
    have hν_pos : (0 : ℝ) < (d : ℝ) / 2 - 1 := by
      have h6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd6
      linarith
    have hltR : (L d : ℝ) < ((𝓠         (((d : ℝ) / 2 - 1) / 2) : ℕ) : ℝ) := by
      rw [← sub_pos] at hd_pos ⊢
      have := mul_pos hd_pos hν_pos
      have hrew : (((𝓠         (((d : ℝ) / 2 - 1) / 2) : ℕ) : ℝ) / ((d : ℝ) / 2 - 1) -
          (L d : ℝ) / ((d : ℝ) / 2 - 1)) * ((d : ℝ) / 2 - 1) =
          ((𝓠         (((d : ℝ) / 2 - 1) / 2) : ℕ) : ℝ) - (L d : ℝ) := by
        rw [sub_mul, div_mul_cancel₀ _ hν_pos.ne', div_mul_cancel₀ _ hν_pos.ne']
      linarith
    exact_mod_cast hltR
  have hk_ratio : Tendsto (fun d : ℕ => ((k_fn d + 1 : ℕ) : ℝ) / ((d : ℝ) / 2 - 1)) atTop (𝓝 M₀) := by
    have h1 : Tendsto (fun d : ℕ => ((𝓠         (((d : ℝ) / 2 - 1) / 2) : ℕ) : ℝ) / ((d : ℝ) / 2 - 1) -
        (L d : ℝ) / ((d : ℝ) / 2 - 1) + ((d : ℝ) / 2 - 1)⁻¹) atTop (𝓝 (M₀ + 0)) := by
      have hsub : (1 / 2 : ℝ) - L_lim = M₀ := by linarith [hmass_sum]
      exact (hsub ▸ hfloor_lim.sub hL_lim).add (tendsto_inv_atTop_zero.comp hν_top)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hk_pos_ev, eventually_ge_atTop 6] with d hlt hd6
    have hν_pos : (0 : ℝ) < (d : ℝ) / 2 - 1 := by
      have h6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd6
      linarith
    dsimp [k_fn]
    rw [𝓢           , 𝓋           , 𝔫            hlt.le]
    field_simp [hν_pos.ne']
  have hnet_ev : ∀ p ∈ S_net, ∀ᶠ d : ℕ in atTop,
      let ν : ℝ := (d : ℝ) / 2 - 1
      (ν⁻¹ * ∑ ℓ : Fin (L d), g_net p (ν ^ 2 / (j d ℓ) ^ 2) ≤
        (∫ t in Set.Icc (1 / 4 : ℝ) 1, g_net p t ∂μ) + ε) ∧
      ∀ (t : Fin (k_fn d) → ℝ),
        (∀ i : Fin (k_fn d), 0 < t i ∧ t i < 1 / 4) →
        (∀ (g : ℝ → ℝ) (B_g η_g : ℝ), ContinuousOn g (Set.Icc 0 (1 / 4)) → 0 ≤ B_g → 0 ≤ η_g →
          (∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), |g x| ≤ B_g) →
          (∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) (1 / 4) → y ∈ Set.Icc (0 : ℝ) (1 / 4) →
            |x - y| ≤ 2 * Real.pi * M₀ / ((k_fn d + 1 : ℕ) : ℝ) → |g x - g y| ≤ η_g) →
          |M₀ / ((k_fn d + 1 : ℕ) : ℝ) * (∑ i : Fin (k_fn d), g (t i)) -
            ∫ x in Set.Icc (0 : ℝ) (1 / 4), g x ∂μ| ≤
            η_g * M₀ + B_g * (M₀ / ((k_fn d + 1 : ℕ) : ℝ))) →
        ν⁻¹ * ∑ i : Fin (k_fn d), g_net p (t i) ≤
          (∫ x in Set.Icc (0 : ℝ) (1 / 4), g_net p x ∂μ) + ε := by
    intro p _
    have hB_lim := hBes_lim (g_net p) (hg_net_cont p)
    rw [← hμ_right (g_net p) (hg_net_cont p)] at hB_lim
    have h1 := hB_lim.eventually (Iio_mem_nhds (by linarith : ∫ t in Set.Icc (1 / 4 : ℝ) 1, g_net p t ∂μ <
      (∫ t in Set.Icc (1 / 4 : ℝ) 1, g_net p t ∂μ) + ε))
    obtain ⟨B_p, hBp⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_net_cont p).continuousOn
    let B_g : ℝ := max B_p 1
    have hBg_pos : 0 < B_g := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hgp_bd : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), |g_net p x| ≤ B_g := fun x hx =>
      (hBp x hx).trans (le_max_left _ _)
    have huc := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 4)).uniformContinuousOn_of_continuous
      (hg_net_cont p).continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    have hM₀_pos : 0 < M₀ := hF_pos
    have hη_pos' : 0 < ε / (4 * M₀) := by positivity
    obtain ⟨δ_g, hδg_pos, hδg⟩ := huc (ε / (4 * M₀)) hη_pos'
    have hk_top : Tendsto (fun d : ℕ => ((k_fn d + 1 : ℕ) : ℝ)) atTop atTop := by
      have hmul : Tendsto (fun d : ℕ => (((k_fn d + 1 : ℕ) : ℝ) / ((d : ℝ) / 2 - 1)) * ((d : ℝ) / 2 - 1))
          atTop atTop := Tendsto.pos_mul_atTop hM₀_pos hk_ratio hν_top
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 6] with d hd6
      have hν_pos : (0 : ℝ) < (d : ℝ) / 2 - 1 := by
        have h6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd6
        linarith
      exact div_mul_cancel₀ _ hν_pos.ne'
    have hmesh_ev : ∀ᶠ d : ℕ in atTop,
        2 * Real.pi * M₀ / ((k_fn d + 1 : ℕ) : ℝ) < δ_g ∧
        B_g * (M₀ / ((k_fn d + 1 : ℕ) : ℝ)) ≤ ε / 4 := by
      have h1' : Tendsto (fun d : ℕ => 2 * Real.pi * M₀ / ((k_fn d + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hk_top
      have h2' : Tendsto (fun d : ℕ => B_g * (M₀ / ((k_fn d + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop hk_top).const_mul B_g
      exact (h1'.eventually (Iio_mem_nhds hδg_pos)).and
        (h2'.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4))) |>.mono fun d hd =>
          ⟨hd.1, hd.2.le⟩
    have hscale_ev : ∀ᶠ d : ℕ in atTop,
        |((k_fn d + 1 : ℕ) : ℝ) / ((d : ℝ) / 2 - 1) - M₀| * B_g ≤ ε / 4 := by
      have hsub : Tendsto (fun d : ℕ => |((k_fn d + 1 : ℕ) : ℝ) / ((d : ℝ) / 2 - 1) - M₀| * B_g)
          atTop (𝓝 0) := by
        have : Tendsto (fun d : ℕ => |((k_fn d + 1 : ℕ) : ℝ) / ((d : ℝ) / 2 - 1) - M₀|) atTop (𝓝 0) := by
          simpa [sub_self] using (hk_ratio.sub (tendsto_const_nhds (x := M₀))).abs
        simpa using this.mul_const B_g
      exact (hsub.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).mono fun _ h => h.le
    filter_upwards [h1, hmesh_ev, hscale_ev, eventually_ge_atTop 6] with d h1d ⟨hmesh, hBerr⟩ hscale hd6
    refine ⟨h1d.le, fun t ht_mem ht_rs => ?_⟩
    have hν_pos : (0 : ℝ) < (d : ℝ) / 2 - 1 := by
      have h6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd6
      linarith
    have hrs := ht_rs (g_net p) B_g (ε / (4 * M₀)) (hg_net_cont p).continuousOn hBg_pos.le hη_pos'.le
      hgp_bd fun x y hx hy hxy => by
        have hlt : dist x y < δ_g := by rw [𝓈           ]; exact lt_of_le_of_lt hxy hmesh
        have hcl := hδg x hx y hy hlt
        rw [𝓈           ] at hcl; exact hcl.le
    have hη_simp : ε / (4 * M₀) * M₀ = ε / 4 := by field_simp [hM₀_pos.ne']
    have hrs' : M₀ / ((k_fn d + 1 : ℕ) : ℝ) * (∑ i : Fin (k_fn d), g_net p (t i)) ≤
        (∫ x in Set.Icc (0 : ℝ) (1 / 4), g_net p x ∂μ) + ε / 2 := by
      have := le_abs_self (M₀ / ((k_fn d + 1 : ℕ) : ℝ) * (∑ i : Fin (k_fn d), g_net p (t i)) -
        ∫ x in Set.Icc (0 : ℝ) (1 / 4), g_net p x ∂μ)
      linarith
    have hsum_abs : |∑ i : Fin (k_fn d), g_net p (t i)| ≤ ((k_fn d + 1 : ℕ) : ℝ) * B_g := by
      calc |∑ i : Fin (k_fn d), g_net p (t i)|
          ≤ ∑ i : Fin (k_fn d), |g_net p (t i)| := 𝓶                         _ _
        _ ≤ ∑ _i : Fin (k_fn d), B_g := 𝓨                 fun i _ =>
            hgp_bd (t i) ⟨(ht_mem i).1.le, (ht_mem i).2.le⟩
        _ = (k_fn d : ℝ) * B_g := by simp
        _ ≤ ((k_fn d + 1 : ℕ) : ℝ) * B_g := by gcongr; exact_mod_cast 𝕢           _
    have hdiff_scale :
        ((d : ℝ) / 2 - 1)⁻¹ * (∑ i : Fin (k_fn d), g_net p (t i)) -
          M₀ / ((k_fn d + 1 : ℕ) : ℝ) * (∑ i : Fin (k_fn d), g_net p (t i)) ≤ ε / 4 := by
      have hk1_pos : (0 : ℝ) < ((k_fn d + 1 : ℕ) : ℝ) := by positivity
      have hfactor : ((d : ℝ) / 2 - 1)⁻¹ * (∑ i : Fin (k_fn d), g_net p (t i)) -
          M₀ / ((k_fn d + 1 : ℕ) : ℝ) * (∑ i : Fin (k_fn d), g_net p (t i)) =
          (((k_fn d + 1 : ℕ) : ℝ) / ((d : ℝ) / 2 - 1) - M₀) *
            ((∑ i : Fin (k_fn d), g_net p (t i)) / ((k_fn d + 1 : ℕ) : ℝ)) := by
        field_simp [hν_pos.ne', hk1_pos.ne']
      rw [hfactor]
      calc (((k_fn d + 1 : ℕ) : ℝ) / ((d : ℝ) / 2 - 1) - M₀) *
              ((∑ i : Fin (k_fn d), g_net p (t i)) / ((k_fn d + 1 : ℕ) : ℝ))
          ≤ |(((k_fn d + 1 : ℕ) : ℝ) / ((d : ℝ) / 2 - 1) - M₀) *
              ((∑ i : Fin (k_fn d), g_net p (t i)) / ((k_fn d + 1 : ℕ) : ℝ))| := le_abs_self _
        _ = |((k_fn d + 1 : ℕ) : ℝ) / ((d : ℝ) / 2 - 1) - M₀| *
              (|∑ i : Fin (k_fn d), g_net p (t i)| / ((k_fn d + 1 : ℕ) : ℝ)) := by
            rw [abs_mul, abs_div, abs_of_pos hk1_pos]
        _ ≤ |((k_fn d + 1 : ℕ) : ℝ) / ((d : ℝ) / 2 - 1) - M₀| * B_g := by
            gcongr; rw [div_le_iff₀ hk1_pos]; linarith
        _ ≤ ε / 4 := hscale
    linarith
  have hall_net_ev : ∀ᶠ d : ℕ in atTop, ∀ p ∈ S_net,
      let ν : ℝ := (d : ℝ) / 2 - 1
      (ν⁻¹ * ∑ ℓ : Fin (L d), g_net p (ν ^ 2 / (j d ℓ) ^ 2) ≤
        (∫ t in Set.Icc (1 / 4 : ℝ) 1, g_net p t ∂μ) + ε) ∧
      ∀ (t : Fin (k_fn d) → ℝ),
        (∀ i : Fin (k_fn d), 0 < t i ∧ t i < 1 / 4) →
        (∀ (g : ℝ → ℝ) (B_g η_g : ℝ), ContinuousOn g (Set.Icc 0 (1 / 4)) → 0 ≤ B_g → 0 ≤ η_g →
          (∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), |g x| ≤ B_g) →
          (∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) (1 / 4) → y ∈ Set.Icc (0 : ℝ) (1 / 4) →
            |x - y| ≤ 2 * Real.pi * M₀ / ((k_fn d + 1 : ℕ) : ℝ) → |g x - g y| ≤ η_g) →
          |M₀ / ((k_fn d + 1 : ℕ) : ℝ) * (∑ i : Fin (k_fn d), g (t i)) -
            ∫ x in Set.Icc (0 : ℝ) (1 / 4), g x ∂μ| ≤
            η_g * M₀ + B_g * (M₀ / ((k_fn d + 1 : ℕ) : ℝ))) →
        ν⁻¹ * ∑ i : Fin (k_fn d), g_net p (t i) ≤
          (∫ x in Set.Icc (0 : ℝ) (1 / 4), g_net p x ∂μ) + ε :=
    Filter.eventually_all_finset S_net |>.mpr hnet_ev
  have hexp_ev := exp_domination_eventually (c := c) (ε := ε) hc_pos (by dsimp [ε]; linarith)
  filter_upwards [eventually_ge_atTop (max d₀ 6), hk_pos_ev, hall_net_ev, hexp_ev] with
    d hd hLk hnet hexp
  have hd₀ : d₀ ≤ d := le_trans (le_max_left _ _) hd
  have hd6 : 6 ≤ d := le_trans (le_max_right _ _) hd
  let ν : ℝ := (d : ℝ) / 2 - 1
  have hν_ge2 : (2 : ℝ) ≤ ν := by
    have h6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd6
    dsimp [ν]; linarith
  have hν_pos : 0 < ν := by linarith
  obtain ⟨hj_range, hj_sign, hΩ_bd⟩ := hBes_d d hd₀
  obtain ⟨t, ht_mem, ht_rs⟩ := quantile_root_placement μ hF_cont hF_zero hF_pos hF_slope (k_fn d)
  let m : ℕ := 𝓠         (ν / 2)
  have hm_eq : L d + k_fn d = m := Nat.add_sub_of_le hLk.le
  have hm_le : (m : ℝ) ≤ ν / 2 := 𝓳            (by linarith)
  have hR_bd : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 4),
      |(∏ ℓ : Fin (L d), (y - ν ^ 2 / (j d ℓ) ^ 2)) * (∏ i : Fin (k_fn d), (y - t i))| ≤
      𝒞        ((1 - 3 * 𝒜        2 + 4 * ε) * ν) := by
    intro y hy
    by_cases h0 : (∏ ℓ : Fin (L d), (y - ν ^ 2 / (j d ℓ) ^ 2)) * (∏ i : Fin (k_fn d), (y - t i)) = 0
    · rw [h0, abs_zero]; exact (𝓂            _).le
    have h1_ne : ∏ ℓ : Fin (L d), (y - ν ^ 2 / (j d ℓ) ^ 2) ≠ 0 := (mul_ne_zero_iff.mp h0).1
    have h2_ne : ∏ i : Fin (k_fn d), (y - t i) ≠ 0 := (mul_ne_zero_iff.mp h0).2
    have hℓ_ne : ∀ ℓ : Fin (L d), |y - ν ^ 2 / (j d ℓ) ^ 2| ≠ 0 := fun ℓ h =>
      h1_ne (𝔮                   (𝒾               ℓ) (abs_eq_zero.mp h))
    have hi_ne : ∀ i : Fin (k_fn d), |y - t i| ≠ 0 := fun i h =>
      h2_ne (𝔮                   (𝒾               i) (abs_eq_zero.mp h))
    have hcov_y := hS_cov hy
    simp only [𝓜             , exists_prop] at hcov_y
    obtain ⟨p, hp_mem, hy_ball⟩ := hcov_y
    have hy_dist : |y - p.1| < δ_fn p.1 p.2 := by simpa [Metric.mem_ball, 𝓈           ] using hy_ball
    obtain ⟨hB_p, hQ_p⟩ := hnet p hp_mem
    have hQ_t := hQ_p t ht_mem ht_rs
    have hlog_eq : 𝒜        |(∏ ℓ : Fin (L d), (y - ν ^ 2 / (j d ℓ) ^ 2)) * (∏ i : Fin (k_fn d), (y - t i))| =
        (∑ ℓ : Fin (L d), 𝒜        |y - ν ^ 2 / (j d ℓ) ^ 2|) +
        (∑ i : Fin (k_fn d), 𝒜        |y - t i|) := by
      rw [abs_mul, 𝓇            (abs_ne_zero.mpr h1_ne) (abs_ne_zero.mpr h2_ne),
        𝕆              , 𝕆              ,
        𝕘             (fun ℓ _ => hℓ_ne ℓ), 𝕘             (fun i _ => hi_ne i)]
    have hlog_le : ν⁻¹ * 𝒜        |(∏ ℓ : Fin (L d), (y - ν ^ 2 / (j d ℓ) ^ 2)) *
        (∏ i : Fin (k_fn d), (y - t i))| ≤ 1 - 3 * 𝒜        2 + 4 * ε := by
      rw [hlog_eq, mul_add]
      have hterm1 : ∀ ℓ : Fin (L d), 𝒜        |y - ν ^ 2 / (j d ℓ) ^ 2| ≤
          g_net p (ν ^ 2 / (j d ℓ) ^ 2) + ε := by
        intro ℓ
        have hj1 := (hj_range ℓ).1
        have hj_pos : 0 < j d ℓ := by dsimp [ν] at hν_pos; linarith
        have hIcc : ν ^ 2 / (j d ℓ) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨by positivity, ?_⟩
          rw [div_le_one (by positivity)]
          exact pow_le_pow_left₀ hν_pos.le (by dsimp [ν]; linarith) 2
        have hpos_abs : 0 < |y - ν ^ 2 / (j d ℓ) ^ 2| :=
          lt_of_le_of_ne (abs_nonneg _) (Ne.symm (hℓ_ne ℓ))
        exact (𝓰               hpos_abs (le_max_left _ _)).trans
          (hδ_osc_fn p.1 p.2 y hy hy_dist _ hIcc)
      have hterm2 : ∀ i : Fin (k_fn d), 𝒜        |y - t i| ≤ g_net p (t i) + ε := by
        intro i
        have hIcc : t i ∈ Set.Icc (0 : ℝ) 1 := ⟨(ht_mem i).1.le, by linarith [(ht_mem i).2]⟩
        have hpos_abs : 0 < |y - t i| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm (hi_ne i))
        exact (𝓰               hpos_abs (le_max_left _ _)).trans
          (hδ_osc_fn p.1 p.2 y hy hy_dist _ hIcc)
      have hsum_le : (∑ ℓ : Fin (L d), 𝒜        |y - ν ^ 2 / (j d ℓ) ^ 2|) +
            (∑ i : Fin (k_fn d), 𝒜        |y - t i|) ≤
          (∑ ℓ : Fin (L d), g_net p (ν ^ 2 / (j d ℓ) ^ 2)) +
          (∑ i : Fin (k_fn d), g_net p (t i)) + (m : ℝ) * ε := by
        have hs1 := 𝓨                 (s := 𝓙          ) fun ℓ _ => hterm1 ℓ
        have hs2 := 𝓨                 (s := 𝓙          ) fun i _ => hterm2 i
        simp only [𝕽                     , 𝔹               , 𝕀               , 𝔐               ,
          nsmul_eq_mul] at hs1 hs2
        have hcast : (L d : ℝ) + (k_fn d : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
        linarith [show (L d : ℝ) * ε + (k_fn d : ℝ) * ε = (m : ℝ) * ε by rw [← add_mul, hcast]]
      have hm_div : ν⁻¹ * ((m : ℝ) * ε) ≤ ε := by
        have h1 : ν⁻¹ * (m : ℝ) ≤ 1 / 2 := by
          rw [inv_mul_le_iff₀ hν_pos]; linarith
        nlinarith
      have hcomb_int : (∫ t in Set.Icc (1 / 4 : ℝ) 1, g_net p t ∂μ) +
          (∫ t in Set.Icc (0 : ℝ) (1 / 4), g_net p t ∂μ) ≤ 1 - 3 * 𝒜        2 + ε := by
        linarith [hint_split (g_net p) (hg_net_cont p), hM_pot_fn p.1 p.2]
      calc ν⁻¹ * (∑ ℓ : Fin (L d), 𝒜        |y - ν ^ 2 / (j d ℓ) ^ 2|) +
              ν⁻¹ * (∑ i : Fin (k_fn d), 𝒜        |y - t i|)
          = ν⁻¹ * ((∑ ℓ : Fin (L d), 𝒜        |y - ν ^ 2 / (j d ℓ) ^ 2|) +
              (∑ i : Fin (k_fn d), 𝒜        |y - t i|)) := (mul_add _ _ _).symm
        _ ≤ ν⁻¹ * ((∑ ℓ : Fin (L d), g_net p (ν ^ 2 / (j d ℓ) ^ 2)) +
              (∑ i : Fin (k_fn d), g_net p (t i)) + (m : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hν_pos.le)
        _ = (ν⁻¹ * ∑ ℓ : Fin (L d), g_net p (ν ^ 2 / (j d ℓ) ^ 2)) +
            (ν⁻¹ * ∑ i : Fin (k_fn d), g_net p (t i)) + ν⁻¹ * ((m : ℝ) * ε) := by ring
        _ ≤ ((∫ t in Set.Icc (1 / 4 : ℝ) 1, g_net p t ∂μ) + ε) +
            ((∫ t in Set.Icc (0 : ℝ) (1 / 4), g_net p t ∂μ) + ε) + ε := by linarith
        _ ≤ 1 - 3 * 𝒜        2 + 4 * ε := by linarith
    have hlog_mul : 𝒜        |(∏ ℓ : Fin (L d), (y - ν ^ 2 / (j d ℓ) ^ 2)) *
        (∏ i : Fin (k_fn d), (y - t i))| ≤ (1 - 3 * 𝒜        2 + 4 * ε) * ν := by
      have := mul_le_mul_of_nonneg_right hlog_le hν_pos.le
      rwa [inv_mul_eq_div, div_mul_cancel₀ _ hν_pos.ne'] at this
    rw [← 𝕟            (abs_pos.mpr h0)]
    exact 𝔄.mpr               hlog_mul
  exact polynomial_certificate_step hd6 hc_pos hm_eq hexp (j d) t hj_range ht_mem hj_sign hΩ_bd hR_bd

end OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H1_R1

end

section

/-!
# Bessel certificate for Davies's unit-distance coloring bound

This proves the analytic certificate used in Section 8 (Lemma 8.2 and the proof of Theorem 1.4) of J. Davies,
arXiv:2610.12301. The normalized spherical integral is identified with its
Bessel series, its simple zeros control the sign of the finite product, and
Wronskian comparison and a Picone identity establish the limiting zero density.
For the uniform amplitude estimate we prove the integer-order Fourier formula
and Neumann's square product formula by absolutely convergent series,
Chu–Vandermonde convolution, and cosine moments.
-/
-- Credit: @masmt555


namespace DaviesBesselCertificate

open MeasureTheory Set Filter Finset
namespace DaviesSpherical

/- Poisson's integral for the normalized Bessel series and positivity for sufficiently
large order at any fixed real argument. Both conclusions use the even moments
of the same weight. -/
set_option maxHeartbeats 1500000 in
theorem spherical_integral_data :
    let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
    (∀ a x : ℝ, 0 ≤ a →
      (∫ u in (-1:ℝ)..1, 𝒦        (x*u)*(1-u^2)^a)/(∫ u in (-1:ℝ)..1, (1-u^2)^a) = B (a+1/2) x) ∧
    (∀ a x : ℝ, 0 ≤ a → x^2 < 2*(2*a+3) → 0 < B (a+1/2) x) ∧
    (∀ a x : ℝ, 0 ≤ a → x^2 < 2*a+3 → 1/2 < B (a+1/2) x ∧ B (a+1/2) x ≤ 1) := by


  let moment (a : ℝ) (n : ℕ) : ℝ :=
    ∫ u in (-1:ℝ)..1, u^(2*n) * (1-u^2)^a

  have moment_recurrence (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
      (2*n+2*a+3) * moment a (n+1) = (2*n+1) * moment a n := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w :=
      (𝒽                          ha).comp (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    let f (u : ℝ) := u^(2*n+1)*(1-u^2)^(a+1)
    let df (u : ℝ) := (2*(n:ℝ)+1)*(u^(2*n)*w u) -
      (2*(n:ℝ)+2*a+3)*(u^(2*(n+1))*w u)
    have fc : Continuous f := by
      exact (continuous_id.pow _).mul ((𝒽                          (by linarith : 0 ≤ a+1)).comp
        (by fun_prop : Continuous (fun u : ℝ => 1-u^2)))
    have deriv (u : ℝ) (hu : u ∈ Ioo (-1:ℝ) 1) : HasDerivAt f (df u) u := by
      have hu' : 0 < 1-u^2 := by nlinarith [hu.1,hu.2,mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
      have hbase := (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_pow 2 u)
      have hpow := (𝓎                          (Or.inl hu'.ne') (p:=a+1)).comp u hbase
      convert (hasDerivAt_pow (2*n+1) u).mul hpow using 1
      all_goals try rfl
      simp only [df,w,𝔈                  ,Pi.sub_apply]
      rw [show a+1-1=a by ring, 𝖞                 hu'.ne']
      simp only [𝕄                 ,𝓢           ,𝓴           ,𝓋           ,Nat.cast_ofNat,
        pow_add,pow_one,Nat.reduceSub, zero_sub,Nat.mul_add,𝕡          ]
      ring
    have dc : Continuous df := by dsimp [df]; fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1:ℝ) ≤ 1)
      fc.continuousOn deriv (dc.intervalIntegrable _ _)
    have zero : f 1 - f (-1) = 0 := by
      have hp : a+1 ≠ 0 := by linarith
      simp [f,𝖏              hp]
    rw [zero] at h
    dsimp only [df] at h
    rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at h
    · exact (sub_eq_zero.mp h).symm
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _



  have moment_closed (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
      ((4:ℝ)^n * n.factorial * (ascPochhammer ℝ n).eval (a+3/2)) * moment a n =
        ((2*n).factorial:ℝ) * moment a 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hidx : 2*(n+1) = (2*n+1)+1 := by omega
      rw [pow_succ,𝒷                 ,ascPochhammer_succ_eval,hidx,𝒷                  (2*n+1),
        𝒷                  (2*n)]
      push_cast
      calc
        _ = (2*(n:ℝ)+2)*(4^n*(n.factorial:ℝ)*(ascPochhammer ℝ n).eval (a+3/2))*
          ((2*n+2*a+3)*moment a (n+1)) := by ring
        _ = (2*(n:ℝ)+2)*(2*n+1)*((4^n*(n.factorial:ℝ)*(ascPochhammer ℝ n).eval (a+3/2))*moment a n) := by
          rw [moment_recurrence a ha]; ring
        _ = _ := by rw [ih]; ring

  have mass_positive (a : ℝ) (ha : 0 ≤ a) : 0 < moment a 0 := by
    simp only [moment,mul_zero,pow_zero,one_mul]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact ((𝒽                          ha).comp
        (by fun_prop : Continuous (fun u : ℝ => 1-u^2))).intervalIntegrable _ _
    · intro u hu
      apply 𝓖                   
      nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
    · norm_num



  have cosine_moments (a x : ℝ) (ha : 0 ≤ a) :
      HasSum (fun n : ℕ => ((-1:ℝ)^n*x^(2*n)/(2*n).factorial)*moment a n)
        (∫ u in (-1:ℝ)..1, 𝒦        (x*u)*(1-u^2)^a) := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w := (𝒽                          ha).comp
      (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    let F (n : ℕ) (u : ℝ) := ((-1:ℝ)^n*(x*u)^(2*n)/(2*n).factorial)*w u
    let b (n : ℕ) (u : ℝ) := (|x|^(2*n)/(2*n).factorial)*w u
    have hb (u : ℝ) : HasSum (fun n => b n u) (𝕤         |x| * w u) :=
      (ċ                |x|).mul_right _
    have hsum : HasSum (fun n => ∫ u in (-1:ℝ)..1, F n u)
        (∫ u in (-1:ℝ)..1, 𝒦        (x*u)*w u) := by
      apply intervalIntegral.hasSum_integral_of_dominated_convergence b
      · intro n
        exact (by dsimp [F]; fun_prop : Continuous (F n)).aestronglyMeasurable
      · intro n
        filter_upwards [] with u hu
        rw [𝓩              (by norm_num : (-1:ℝ) ≤ 1)] at hu
        have hu' : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le,hu.2⟩
        have hbase : 0 ≤ 1-u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+1 by linarith [hu.1])]
        have hw : 0 ≤ w u := 𝔙                hbase _
        simp only [F,b,𝒵               ,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,one_mul,
          abs_of_nonneg hw,abs_of_nonneg (𝓀               (α:=ℝ) (2*n).factorial)]
        gcongr
        exact mul_le_of_le_one_right (abs_nonneg _) hu'
      · exact 𝒴                           (fun u _ => (hb u).summable)
      · convert (wc.intervalIntegrable (μ:=volume) (-1:ℝ) 1).const_mul (𝕤         |x|) using 1
        exact funext (fun u => (hb u).tsum_eq)
      · exact 𝒴                           (fun u _ => (Č               (x*u)).mul_right (w u))
    convert hsum using 1
    funext n
    dsimp only [F,moment]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    dsimp [w]
    rw [mul_pow]
    ring

  have normalized_cosine (a x : ℝ) (ha : 0 ≤ a) :
      (∫ u in (-1:ℝ)..1, 𝒦        (x*u)*(1-u^2)^a)/(∫ u in (-1:ℝ)..1, (1-u^2)^a) =
        ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (a+3/2)) := by
    have hu := (cosine_moments a x ha).div_const (moment a 0)
    have hmass := (mass_positive a ha).ne'
    have denom : (∫ u in (-1:ℝ)..1, (1-u^2)^a) = moment a 0 := by simp [moment]
    rw [denom, ← hu.tsum_eq]
    apply tsum_congr
    intro n
    have hp := (ascPochhammer_pos n (a+3/2) (by linarith : 0 < a+3/2)).ne'
    have hf : (n.factorial:ℝ) ≠ 0 := by positivity
    have h2f : ((2*n).factorial:ℝ) ≠ 0 := by positivity
    have hc := moment_closed a ha n
    let p := (ascPochhammer ℝ n).eval (a+3/2)
    change 4^n * (n.factorial:ℝ) * p * moment a n = _ at hc
    change p ≠ 0 at hp
    have hpower : (-(x^2)/4)^n = ((-1:ℝ)^n*x^(2*n))/4^n := by
      rw [div_pow,show -(x^2) = (-1:ℝ)*x^2 by ring,mul_pow,pow_mul]
    rw [hpower]
    change ((-1:ℝ)^n*x^(2*n)/(2*n).factorial*moment a n)/moment a 0 =
      ((-1:ℝ)^n*x^(2*n)/4^n)/((n.factorial:ℝ)*p)
    generalize ((-1:ℝ)^n*x^(2*n)) = y
    field_simp [hmass,hp,hf,h2f]
    linear_combination y * hc




  have integral_positive_at_large_order (a x : ℝ) (ha : 0 ≤ a) (hx : x^2 < 2*(2*a+3)) :
      0 < ∫ u in (-1:ℝ)..1, 𝒦        (x*u)*(1-u^2)^a := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w := (𝒽                          ha).comp
      (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    have r := moment_recurrence a ha 0
    norm_num at r
    have hmass := mass_positive a ha
    have hM1 : 0 < moment a 1 := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2*a+3) h]
    have hi : 0 < moment a 0 - x^2/2*moment a 1 := by nlinarith [mul_pos (sub_pos.mpr hx) hM1]
    apply hi.trans_le
    change (∫ u in (-1:ℝ)..1, u^(2*0)*w u) -
        x^2/2*(∫ u in (-1:ℝ)..1, u^(2*1)*w u) ≤ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by change Continuous (fun u => 𝒦        (x*u)*w u); fun_prop) _ _)
      intro u hu
      have hbase : 0 ≤ 1-u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+1 by linarith [hu.1])]
      have hw : 0 ≤ w u := 𝔙                hbase _
      have bound := mul_le_mul_of_nonneg_right (𝔛                              (x:=x*u)) hw
      change _ ≤ 𝒦        (x*u)*w u
      nlinarith only [bound]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _



  have spherical_cone_start (a x : ℝ) (ha : 0 ≤ a) (hx : x^2 < 2*a+3) :
      let F := (∫ u in (-1:ℝ)..1, 𝒦        (x*u)*(1-u^2)^a)/(∫ u in (-1:ℝ)..1,(1-u^2)^a)
      1/2 < F ∧ F ≤ 1 := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w := (𝒽                          ha).comp
      (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    have cc : Continuous (fun u : ℝ => 𝒦        (x*u)*w u) := by fun_prop
    have Wpos (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) : 0 ≤ w u := by
      apply 𝔙               
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+1 by linarith [hu.1])]
    let m := ∫ u in (-1:ℝ)..1,w u
    have hmass : 0 < m := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on (wc.intervalIntegrable _ _)
      · intro u hu
        apply 𝓖                   
        nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
      · norm_num
    let m2 := ∫ u in (-1:ℝ)..1,u^2*w u
    have hm : (2*a+3)*m2 = m := by
      simpa only [moment,w,𝔤            ,zero_add,mul_zero,pow_zero,one_mul,Nat.reduceAdd,
        𝕡          ] using moment_recurrence a ha 0
    have h2pos : 0 < m2 := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2*a+3) h]
    change 1/2 < (∫ u in (-1:ℝ)..1, 𝒦        (x*u)*w u)/m ∧ _ ≤ 1
    constructor
    · apply (lt_div_iff₀ hmass).mpr
      calc
        (1/2:ℝ)*m < m - x^2/2*m2 := by nlinarith [mul_pos (sub_pos.mpr hx) h2pos]
        _ ≤ _ := by
          dsimp only [m,m2]
          rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub]
          · apply intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _) (cc.intervalIntegrable _ _)
            intro u hu
            nlinarith only [mul_le_mul_of_nonneg_right (𝔛                              (x:=x*u)) (Wpos u hu)]
          all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
    · change (∫ u in (-1:ℝ)..1, 𝒦        (x*u)*w u)/m ≤ 1
      apply (div_le_one hmass).mpr
      apply intervalIntegral.integral_mono_on (by norm_num) (cc.intervalIntegrable _ _) (wc.intervalIntegrable _ _)
      intro u hu
      exact mul_le_of_le_one_left (Wpos u hu) (𝓅               _)
  let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  have eq (a x : ℝ) (ha : 0 ≤ a) :
      (∫ u in (-1:ℝ)..1, 𝒦        (x*u)*(1-u^2)^a)/(∫ u in (-1:ℝ)..1, (1-u^2)^a) = B (a+1/2) x := by
    simpa only [B,show a+1/2+1=a+3/2 by ring] using normalized_cosine a x ha
  refine ⟨eq,?_,?_⟩
  rotate_left
  · intro a x ha hx
    change 1/2 < B (a+1/2) x ∧ B (a+1/2) x ≤ 1
    rw [← eq a x ha]
    exact spherical_cone_start a x ha hx
  intro a x ha hx
  change 0 < B (a+1/2) x
  rw [← eq a x ha]
  apply div_pos (integral_positive_at_large_order a x ha hx)
  simpa only [moment,mul_zero,pow_zero,one_mul] using mass_positive a ha

end DaviesSpherical

open MeasureTheory Set Filter Finset
open scoped Topology BigOperators
namespace DaviesSpherical

/- The derivative and contiguous identities below reuse the proof of the
trureturing contributors, D5/S3/Analytic/BesselRedheffer/Series.lean and the
Pochhammer shift of KummerRatio/Series.lean, commit
2f6852af52bff80c0ef75470fe248a9cc2b8e2b6.
Their Apache License, Version 2.0, is available at
https://www.apache.org/licenses/LICENSE-2.0 .
The merged project proof proofs/arxiv-2410.17681.lean includes this material.
Here the auxiliary definitions and facts are local to a single auxiliary theorem. -/
set_option maxHeartbeats 2800000 in
theorem normalized_series_calculus :
    let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
    (∀ ν, B ν 0 = 1) ∧
    (∀ ν, -1 < ν → ∀ x, HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x) ∧
    (∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x) := by
  let nbessel := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  have pochhammer_shift (c : ℝ) (n : ℕ) :
      c * (ascPochhammer ℝ n).eval (c + 1) =
        (c + n) * (ascPochhammer ℝ n).eval c := by
    calc
      _ = (ascPochhammer ℝ (n + 1)).eval c := by
        simp [ascPochhammer_succ_left, 𝓾                   ]
      _ = _ := by rw [ascPochhammer_succ_eval]; ring
  let coeff (b : ℝ) (n : ℕ) : ℝ :=
    1 / ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval b)

  have coeff_zero_m4 (b : ℝ) : coeff b 0 = 1 := by simp [coeff]

  have coeff_succ {b : ℝ} (hb : 0 < b) (n : ℕ) :
      coeff b (n + 1) = (1 / (b + n) / (n + 1)) * coeff b n := by
    have hp := (ascPochhammer_pos n b hb).ne'
    have hbn : b + (n : ℝ) ≠ 0 := by positivity
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    simp only [coeff, ascPochhammer_succ_eval, 𝒷                 , 𝓴           ,
      𝓢           , 𝓋           ]
    field_simp

  have summable_norm_series {b : ℝ} (hb : 0 < b) (t : ℝ) :
      Summable (fun n => ‖coeff b n * t ^ n‖) := by
    have hi : Tendsto (fun n : ℕ => 1 / (b + (n : ℝ))) atTop (𝓝 0) := by
      simpa only [one_div, 𝔍                ] using tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atTop b tendsto_natCast_atTop_atTop)
    have hq : Tendsto (fun n : ℕ => (1 / (b + n) / (n + 1)) * t) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, one_div, one_mul, zero_mul] using
        (hi.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const t
    apply summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
    have hqn : Tendsto (fun n : ℕ => ‖(1 / (b + n) / (n + 1)) * t‖) atTop (𝓝 0) := by
      simpa using hq.norm
    filter_upwards [hqn.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
    simp only [norm_norm]
    rw [coeff_succ hb, pow_succ]
    have he : ((1 / (b + (n : ℝ)) / (n + 1)) * coeff b n) * (t ^ n * t) =
        ((1 / (b + n) / (n + 1)) * t) * (coeff b n * t ^ n) := by ring
    rw [he, norm_mul]
    exact mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)

  have nbessel_zero (ν : ℝ) : nbessel ν 0 = 1 := by
    dsimp only [nbessel]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]

  let entire (b t : ℝ) : ℝ := ∑' n : ℕ, coeff b n * t ^ n

  have coeff_deriv_m4 {b : ℝ} (hb : 0 < b) (n : ℕ) :
      ((n : ℝ) + 1) * coeff b (n + 1) = 1 / b * coeff (b + 1) n := by
    have hp := (ascPochhammer_pos n (b + 1) (by linarith)).ne'
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hb0 := hb.ne'
    simp only [coeff, ascPochhammer_succ_left, 𝓫                  ,
      𝓾                   , 𝓱                , 𝔃                  , 𝔂                  ,
      𝒷                 , 𝓴           , 𝓢           , 𝓋           ]
    field_simp

  have entire_tail {b : ℝ} (hb : 0 < b) (t : ℝ) :
      entire b t = 1 + ∑' n : ℕ, coeff b (n + 1) * t ^ (n + 1) := by
    simpa [entire, coeff_zero_m4] using (summable_norm_series hb t).of_norm.tsum_eq_zero_add

  have hasDerivAt_entire {b : ℝ} (hb : 0 < b) (t : ℝ) :
      HasDerivAt (entire b) (1 / b * entire (b + 1) t) t := by
    let R : ℝ := |t| + 1
    have hR : 0 < R := by dsimp [R]; positivity
    let g : ℕ → ℝ → ℝ := fun n y => coeff b (n + 1) * y ^ (n + 1)
    let g' : ℕ → ℝ → ℝ := fun n y => 1 / b * coeff (b + 1) n * y ^ n
    let u : ℕ → ℝ := fun n => ‖1 / b‖ * ‖coeff (b + 1) n * R ^ n‖
    have hu : Summable u := (summable_norm_series (by linarith : 0 < b + 1) R).mul_left _
    have hd : ∀ n y, y ∈ Set.Ioo (-R) R → HasDerivAt (g n) (g' n y) y := by
      intro n y hy
      have ht : HasDerivAt (fun z : ℝ => coeff b (n + 1) * z ^ (n + 1))
          (coeff b (n + 1) * (((n + 1 : ℕ) : ℝ) * y ^ n)) y := by
        simpa only [Pi.pow_apply, id_eq, 𝕄                 , mul_one] using
          ((hasDerivAt_id y).pow (n + 1)).const_mul (coeff b (n + 1))
      convert ht using 1
      dsimp [g']
      simp only [𝓢           , 𝓋           ]
      rw [← mul_assoc, mul_comm (coeff b (n + 1)), coeff_deriv_m4 hb]
    have hbnd : ∀ n y, y ∈ Set.Ioo (-R) R → ‖g' n y‖ ≤ u n := by
      intro n y hy
      have hyR : ‖y‖ ≤ R := by
        rw [𝒵               ]
        exact abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩
      dsimp [g', u]
      simp only [abs_mul, abs_pow, abs_of_pos hR]
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      exact pow_le_pow_left₀ (abs_nonneg _) hyR n
    have h0 : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hR⟩
    have ht : t ∈ Set.Ioo (-R) R := by
      dsimp [R]
      constructor <;> linarith [le_abs_self t, neg_abs_le t]
    have hg0 : Summable (fun n => g n 0) := by simp [g]
    have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
      hd hbnd h0 hg0 ht
    have he : (fun y => 1 + ∑' n, g n y) = entire b := by
      ext y
      exact (entire_tail hb y).symm
    have h := hd.const_add 1
    rw [he] at h
    convert h using 1 <;> (try rfl)
    dsimp [g', entire]
    simp_rw [mul_assoc]
    rw [tsum_mul_left]

  have nbessel_eq_entire (ν x : ℝ) :
      nbessel ν x = entire (ν + 1) (-(x ^ 2) / 4) := by
    apply tsum_congr
    intro n
    simp only [coeff, div_eq_mul_inv, mul_comm, one_mul]

  have hasDerivAt_nbessel {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
      HasDerivAt (nbessel ν) (-x / (2 * (ν + 1)) * nbessel (ν + 1) x) x := by
    have hg : HasDerivAt (fun y : ℝ => -(y ^ 2) / 4) (-x / 2) x := by
      convert (((hasDerivAt_id x).pow 2).neg.div_const 4) using 1 <;> first | rfl | (simp; ring)
    have hh := (hasDerivAt_entire (by linarith : 0 < ν + 1) (-(x ^ 2) / 4)).comp x hg
    simp only [𝔍                ] at hh
    simp_rw [← nbessel_eq_entire] at hh
    convert hh using 1 <;> (try rfl)
    rw [nbessel_eq_entire (ν + 1)]
    have hν0 : ν + 1 ≠ 0 := by linarith
    field_simp

  have coeff_lower_shift_m4 {b : ℝ} (hb : 0 < b) (n : ℕ) :
      coeff b (n + 1) = coeff (b + 1) (n + 1) +
        1 / (b * (b + 1)) * coeff (b + 2) n := by
    have hb0 := hb.ne'
    have hb1 : b + 1 ≠ 0 := by positivity
    have hp := (ascPochhammer_pos n b hb).ne'
    have hp1 := (ascPochhammer_pos n (b + 1) (by linarith)).ne'
    have hp2 := (ascPochhammer_pos n (b + 2) (by linarith)).ne'
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hbn : b + (n : ℝ) ≠ 0 := by positivity
    have hbn1 : b + 1 + (n : ℝ) ≠ 0 := by positivity
    have hrel := pochhammer_shift (b + 1) n
    have hrepl : (ascPochhammer ℝ n).eval (b + 2) =
        ((b + 1 + n) * (ascPochhammer ℝ n).eval (b + 1)) / (b + 1) := by
      apply (eq_div_iff hb1).mpr
      simpa only [show b + 1 + 1 = b + 2 by ring, mul_comm] using hrel
    simp only [coeff, ascPochhammer_succ_left, 𝓫                  ,
      𝓾                   , 𝓱                , 𝔃                  , 𝔂                  ,
      𝒷                 , 𝓴           , 𝓢           , 𝓋           ]
    rw [show b + 1 + 1 = b + 2 by ring, hrepl]
    field_simp
    ring

  have entire_contiguous {b : ℝ} (hb : 0 < b) (t : ℝ) :
      entire b t = entire (b + 1) t + t / (b * (b + 1)) * entire (b + 2) t := by
    rw [entire_tail hb, entire_tail (by linarith : 0 < b + 1)]
    have he : (fun n : ℕ => coeff b (n + 1) * t ^ (n + 1)) =
        (fun n => coeff (b + 1) (n + 1) * t ^ (n + 1) +
          t / (b * (b + 1)) * (coeff (b + 2) n * t ^ n)) := by
      ext n
      rw [coeff_lower_shift_m4 hb, pow_succ]
      ring
    have hs1 := (summable_nat_add_iff 1).mpr (summable_norm_series (by linarith : 0 < b + 1) t).of_norm
    have hs2 := (summable_norm_series (by linarith : 0 < b + 2) t).of_norm.mul_left
      (t / (b * (b + 1)))
    rw [he, hs1.tsum_add hs2, tsum_mul_left]
    dsimp only [entire]
    ring

  have nbessel_contiguous {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
      nbessel ν x = nbessel (ν + 1) x -
        x ^ 2 / (4 * (ν + 1) * (ν + 2)) * nbessel (ν + 2) x := by
    simp_rw [nbessel_eq_entire]
    have he := entire_contiguous (by linarith : 0 < ν + 1) (-(x ^ 2) / 4)
    rw [show ν + 1 + 1 = ν + 2 by ring, show ν + 1 + 2 = ν + 2 + 1 by ring] at he
    convert he using 1
    field_simp
    ring

  exact ⟨nbessel_zero, fun _ h => hasDerivAt_nbessel h, fun _ h => nbessel_contiguous h⟩

end DaviesSpherical

namespace DaviesSpherical

/-- A multiple positive zero would propagate to all larger integer translates of the
order. Positivity at fixed argument for large order precludes that possibility. -/
theorem zeros_simple_of_order_shift (B : ℝ → ℝ → ℝ)
    (hd : ∀ ν, -1 < ν → ∀ x, HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x)
    (hr : ∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
    (hpos : ∀ a x : ℝ, 0 ≤ a → x^2 < 2*(2*a+3) → 0 < B (a+1/2) x)
    (ν x : ℝ) (hν : 1/2 ≤ ν) (hx : 0 < x) (hroot : B ν x = 0) :
    ∃ v ≠ 0, HasDerivAt (B ν) v x := by
  refine ⟨_,?_,hd ν (by linarith) x⟩
  intro hz
  have h1 : B (ν+1) x = 0 := (mul_eq_zero.mp hz).resolve_left
    (div_ne_zero (neg_ne_zero.mpr hx.ne') (by nlinarith))
  have vanishes (n : ℕ) : B (ν+n) x = 0 ∧ B (ν+n+1) x = 0 := by
    induction n with
    | zero => simpa using And.intro hroot h1
    | succ n ih =>
      have h := hr (ν+n) (by linarith [𝓀               (α:=ℝ) n]) x
      rw [ih.1,ih.2,zero_sub,zero_eq_neg] at h
      have hn : 0 < ν+(n:ℝ) := by linarith [𝓀               (α:=ℝ) n]
      have h2 := (mul_eq_zero.mp h).resolve_left
        (div_ne_zero (pow_ne_zero 2 hx.ne') (by positivity))
      push_cast
      constructor
      · simpa only [add_assoc] using ih.2
      · convert h2 using 2
        ring
  obtain ⟨n,hn⟩ := exists_nat_gt (x^2)
  have hp := hpos (ν+n-1/2) x (by linarith [𝓀               (α:=ℝ) n])
    (by nlinarith [𝓀               (α:=ℝ) n])
  rw [sub_add_cancel] at hp
  exact hp.ne' (vanishes n).1

end DaviesSpherical

namespace DaviesSpherical

/-- A backwards recurrence for the normalized Bessel series rules out positive
zeros up to the order. The large-order starting estimates come from its integral. -/
theorem positive_before_order (B : ℝ → ℝ → ℝ)
    (hr : ∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
    (hstart : ∀ a x : ℝ, 0 ≤ a → x^2 < 2*a+3 → 1/2 < B (a+1/2) x ∧ B (a+1/2) x ≤ 1)
    (ν x : ℝ) (hν : 1/2 ≤ ν) (hbound : x^2 ≤ (ν+1)*(ν+2)) :
    0 < B ν x := by
  let good (n : ℕ) := 0 < B (ν+n) x ∧ B (ν+n+1) x ≤ 2*B (ν+n) x
  have down (n : ℕ) (hg : good (n+1)) : good n := by
    let t := ν+n
    have hn : 0 ≤ (n:ℝ) := 𝓀               _
    have ht : 0 < t := by dsimp [t]; linarith
    have hfactor : (ν+1)*(ν+2) ≤ (t+1)*(t+2) :=
      mul_le_mul (by dsimp [t]; linarith) (by dsimp [t]; linarith)
        (by linarith) (by linarith)
    have hq : 0 ≤ x^2/(4*(t+1)*(t+2)) := by positivity
    have hq' : x^2/(4*(t+1)*(t+2)) ≤ 1/4 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hbound.trans hfactor,show 1/4*(4*(t+1)*(t+2))=(t+1)*(t+2) by ring]
    have hg' : 0 < B (t+1) x ∧ B (t+2) x ≤ 2*B (t+1) x := by
      dsimp [good] at hg
      have eq1 : ν+((n+1:ℕ):ℝ) = t+1 := by dsimp [t]; push_cast; ring
      rw [eq1,show t+1+1=t+2 by ring] at hg
      exact hg
    have lo := mul_le_mul_of_nonneg_left hg'.2 hq
    have hi := mul_le_mul_of_nonneg_right hq' (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hg'.1.le)
    change 0 < B t x ∧ B (t+1) x ≤ 2*B t x
    rw [hr t (by linarith) x]
    constructor <;> linarith only [hg'.1,lo,hi]
  obtain ⟨N,hN⟩ := exists_nat_gt (x^2)
  have hn : 0 ≤ (N:ℝ) := 𝓀               _
  have h0 := hstart (ν+N-1/2) x (by linarith) (by linarith)
  have h1 := hstart (ν+N+1-1/2) x (by linarith) (by linarith)
  rw [sub_add_cancel] at h0 h1
  have hgN : good N := ⟨by linarith [h0.1],by linarith [h0.1,h1.2]⟩
  have propagate (k : ℕ) : good k → good 0 := by
    induction k with
    | zero => exact id
    | succ k ih => exact fun h => ih (down k h)
  simpa only [𝔤            ,add_zero] using (propagate N hgN).1

end DaviesSpherical

open Set Filter Finset
open scoped Topology
namespace DaviesSpherical

theorem enumerate_roots {f : ℝ → ℝ} {ν : ℝ} (hν : 0 ≤ ν)
    (hc : Continuous f) (hpos : ∀ x ∈ Icc 0 ν, 0 < f x)
    (hsimple : ∀ x ∈ Ioc ν (2*ν), f x = 0 → ∃ v ≠ 0, HasDerivAt f v x) :
    ∃ (n : ℕ) (j : Fin n → ℝ), 𝓉                  j ∧
      (∀ i, j i ∈ Ioc ν (2*ν)) ∧
      (∀ x ∈ Icc 0 (2*ν), f x = 0 ↔ ∃ i, j i = x) ∧
      ∀ g : ℝ → ℝ, (∑ i, g (j i)) = ∑ᶠ z : {x : ℝ // x ∈ Ioc ν (2*ν) ∧ f x = 0}, g z := by
  classical
  let Z := {x : ℝ | x ∈ Ioc ν (2*ν) ∧ f x = 0}
  have eq : Z = Icc 0 (2*ν) ∩ f ⁻¹' {0} := by
    ext x
    change (_ ∧ f x = 0) ↔ _ ∧ f x = 0
    constructor
    · rintro ⟨⟨hx,hu⟩,hz⟩
      exact ⟨⟨hν.trans hx.le,hu⟩,hz⟩
    · rintro ⟨⟨hx,hu⟩,hz⟩
      refine ⟨⟨?_,hu⟩,hz⟩
      by_contra! h
      exact (hpos x ⟨hx,h⟩).ne' hz
  have compact : IsCompact Z := eq ▸ isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  have discrete : IsDiscrete Z := by
    rw [isDiscrete_iff_nhdsNE]
    intro x hx
    obtain ⟨v,hv,hd⟩ := hsimple x hx.1 hx.2
    rw [← disjoint_iff]
    apply Filter.disjoint_principal_right.mpr
    filter_upwards [hd.eventually_ne (c:=0) hv] with y hy
    exact fun hh => hy hh.2
  let _ : Fintype Z := (compact.finite discrete).fintype
  let e := (𝕪                Z).symm
  let j (i : Fin (𝕭            Z)) : ℝ := (e i).val
  refine ⟨_,j,Subtype.val_injective.comp e.injective,fun i => (e i).property.1,?_,?_⟩
  · intro x hx
    constructor
    · intro h
      have hZ : x ∈ Z := eq ▸ ⟨hx,h⟩
      exact ⟨e.symm ⟨x,hZ⟩,congrArg Subtype.val (e.apply_symm_apply ⟨x,hZ⟩)⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property.2
  · intro g
    change (∑ i, (fun z : Z => g z) (e i)) = ∑ᶠ z : Z, g z
    rw [finsum_eq_sum_of_fintype]
    exact e.sum_comp (fun z : Z => g z)
end DaviesSpherical

open Set Filter Finset
namespace DaviesSpherical

/-- Removing simple roots on a real interval leaves a function of constant sign. -/
theorem sign_after_roots (U : ℝ) (S : Finset ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 U)) (h0 : 0 < f 0)
    (hS : ∀ r ∈ S, r ∈ Ioc 0 U)
    (hZ : ∀ x ∈ Icc 0 U, f x = 0 ↔ x ∈ S)
    (hsimple : ∀ r ∈ S, ∃ c ≠ 0, HasDerivAt f c r) :
    ∀ x ∈ Icc 0 U, 0 ≤ (∏ r ∈ S, (r-x)) * f x := by
  classical
  induction S using 𝖅                   generalizing f with
  | empty =>
    intro x hx
    suffices hh : 0 ≤ f x by simpa using hh
    by_contra! hn
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hx.1
      (hf.mono (Icc_subset_Icc_right hx.2)) (show 0 ∈ Icc (f x) (f 0) from ⟨hn.le,h0.le⟩)
    exact 𝕿                   y ((hZ y ⟨hy.1,hy.2.trans hx.2⟩).mp he)
  | @insert r S hr ih =>
    have hrI := hS r (mem_insert_self _ _)
    have hrzero := (hZ r ⟨hrI.1.le,hrI.2⟩).mpr (mem_insert_self _ _)
    obtain ⟨cr,hcr,hdr⟩ := hsimple r (mem_insert_self _ _)
    let g (x : ℝ) : ℝ := -(dslope f r x)
    have decomp (x : ℝ) : f x = (r-x)*g x := by
      have e := sub_smul_dslope f r x
      simp only [smul_eq_mul,hrzero,sub_zero] at e
      dsimp only [g]
      linarith only [e,show (r-x) * -(dslope f r x) = (x-r)*dslope f r x by ring]
    have hg0 : 0 < g 0 := by
      rw [decomp 0,sub_zero] at h0
      exact pos_of_mul_pos_right h0 hrI.1.le
    have hgc : ContinuousOn g (Icc 0 U) := by
      intro y hy
      apply ContinuousWithinAt.neg
      by_cases h : y = r
      · subst y
        exact (continuousAt_dslope_same.mpr hdr.differentiableAt).continuousWithinAt
      · exact (continuousWithinAt_dslope_of_ne h).mpr (hf y hy)
    have hgz (y : ℝ) (hy : y ∈ Icc 0 U) : g y = 0 ↔ y ∈ S := by
      by_cases h : y = r
      · subst y
        simp only [g,dslope_same,hdr.deriv,neg_eq_zero,hcr,hr]
      · have hfy : f y = 0 ↔ y ∈ S := by simpa [h] using hZ y hy
        rw [decomp y,mul_eq_zero] at hfy
        simpa [sub_ne_zero.mpr (Ne.symm h)] using hfy
    have hgder (y : ℝ) (hy : y ∈ S) : ∃ c ≠ 0, HasDerivAt g c y := by
      have hyne : y ≠ r := by rintro rfl; exact hr hy
      have hyI := hS y (mem_insert_of_mem hy)
      have gy := (hgz y ⟨hyI.1.le,hyI.2⟩).mpr hy
      obtain ⟨c,hc,dy⟩ := hsimple y (mem_insert_of_mem hy)
      have dg : DifferentiableAt ℝ g y :=
        ((differentiableAt_dslope_of_ne hyne).mpr dy.differentiableAt).neg
      refine ⟨_,?_,dg.hasDerivAt⟩
      intro h
      have eq := ((hasDerivAt_const y r).sub (hasDerivAt_id y)).mul dg.hasDerivAt
      have df := eq.congr_of_eventuallyEq (Eventually.of_forall decomp)
      exact hc (by simpa [gy,h] using dy.unique df)
    have inner := ih g hgc hg0 (fun y hy => hS y (mem_insert_of_mem hy)) hgz hgder
    intro x hx
    rw [prod_insert hr,decomp x]
    have hh := mul_nonneg (sq_nonneg (r-x)) (inner x hx)
    nlinarith only [hh]

end DaviesSpherical


open Set Filter Finset
open scoped Topology

/-- Uniform amplitude estimate for the normalized Bessel power series at the
orders d/2-1. In terms of the ordinary Bessel function this is |Jν(x)| ≤ 1. -/
def H1 : Prop :=
  let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → ∀ x : ℝ, 0 < x →
    let ν := (d:ℝ)/2-1
    |B ν x| ≤ 𝒬          (ν+1)*(2/x)^ν

/-- Large-order counting of the distinct positive zeros up to twice the order.
The limiting measure is the scaled zero distribution in Davies's argument. -/
def H2 : Prop :=
  let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  ∀ f : ℝ → ℝ, Continuous f →
    Tendsto (fun d : ℕ =>
      let ν := (d:ℝ)/2-1
      ν⁻¹ * ∑ᶠ z : {x : ℝ // x ∈ Ioc ν (2*ν) ∧ B ν x = 0}, f (ν^2/(z:ℝ)^2))
      atTop (𝓝 (∫ t in (1/4:ℝ)..1, f t*(𝒪         (1-t)/(2*Real.pi*t^((3:ℝ)/2)))))


theorem main : H1 → H2 → OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H1_R1.H1 := by
  classical
  intro amp count
  let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  obtain ⟨d₁,hamp⟩ := amp
  obtain ⟨hB,hpos,hstart⟩ := DaviesSpherical.spherical_integral_data
  obtain ⟨hzero,hder,hrec⟩ := DaviesSpherical.normalized_series_calculus
  have enumer (d : ℕ) : ∃ (l : ℕ) (j : Fin l → ℝ), 5 ≤ d →
      let ν := (d:ℝ)/2-1
      𝓉                  j ∧ (∀ i, j i ∈ Ioc ν (2*ν)) ∧
      (∀ x ∈ Icc 0 (2*ν), B ν x = 0 ↔ ∃ i, j i=x) ∧
      ∀ g : ℝ → ℝ, (∑ i, g (j i)) = ∑ᶠ z : {x : ℝ // x ∈ Ioc ν (2*ν) ∧ B ν x=0}, g z := by
    by_cases hd : 5 ≤ d
    · let ν : ℝ := (d:ℝ)/2-1
      have dR : 5 ≤ (d:ℝ) := by exact_mod_cast hd
      have hv : 1/2 ≤ ν := by dsimp [ν]; linarith
      have hc : Continuous (B ν) := continuous_iff_continuousAt.mpr
        (fun x => (hder ν (by linarith) x).continuousAt)
      have positive (x : ℝ) (hx : x ∈ Icc 0 ν) : 0 < B ν x := by
        apply DaviesSpherical.positive_before_order B hrec hstart ν x hv
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hx.1 (by linarith : 0 ≤ ν))]
      have simple (x : ℝ) (hx : x ∈ Ioc ν (2*ν)) (hz : B ν x=0) :
          ∃ v ≠ 0, HasDerivAt (B ν) v x :=
        DaviesSpherical.zeros_simple_of_order_shift B hder hrec hpos ν x hv (by linarith [hx.1]) hz
      obtain ⟨l,j,h⟩ := DaviesSpherical.enumerate_roots (by linarith : 0 ≤ ν) hc positive simple
      exact ⟨l,j,fun _ => h⟩
    · exact ⟨0,Fin.elim0,fun h => (hd h).elim⟩
  choose L j hj using enumer
  refine ⟨max 5 d₁,L,j,?_,?_⟩
  swap
  · intro f hf
    apply (count f hf).congr'
    filter_upwards [eventually_ge_atTop 5] with d hd
    let ν : ℝ := (d:ℝ)/2-1
    exact congrArg (fun y : ℝ => ν⁻¹*y)
      (((hj d hd).2.2.2 (fun x : ℝ => f (ν^2/x^2))).symm)
  intro d hd
  have hd5 : 5 ≤ d := by omega
  have hd1 : d₁ ≤ d := by omega
  let ν : ℝ := (d:ℝ)/2-1
  let a : ℝ := ((d:ℝ)-3)/2
  have dR : 5 ≤ (d:ℝ) := by exact_mod_cast hd5
  have hν : 1/2 ≤ ν := by dsimp [ν]; linarith
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have horder : a+1/2 = ν := by dsimp [a,ν]; ring
  have hrepr (x : ℝ) :
      (∫ u in (-1:ℝ)..1, 𝒦        (2*Real.pi*(x/(2*Real.pi))*u)*(1-u^2)^a) /
      (∫ u in (-1:ℝ)..1, (1-u^2)^a) = B ν x := by
    rw [show 2*Real.pi*(x/(2*Real.pi))=x by field_simp]
    simpa only [horder] using hB a x ha
  obtain ⟨hinj,hrange,hroots,_⟩ := hj d hd5
  change (∀ i, ν < j d i ∧ j d i ≤ 2*ν) ∧ _ ∧ _
  refine ⟨hrange,?_,?_⟩
  · intro x hx
    change 0 ≤ (∏ i : Fin (L d), (1-x^2/(j d i)^2)) *
      ((∫ u in (-1:ℝ)..1, 𝒦        (2*Real.pi*(x/(2*Real.pi))*u)*(1-u^2)^a) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^a))
    rw [hrepr]
    let S := 𝓙.image           (j d)
    have hmem (r : ℝ) : r ∈ S ↔ ∃ i, j d i = r := by simp [S]
    have hSI (r : ℝ) (hr : r ∈ S) : r ∈ Ioc 0 (2*ν) := by
      obtain ⟨i,rfl⟩ := (hmem r).mp hr
      exact ⟨lt_trans (by linarith : 0 < ν) (hrange i).1,(hrange i).2⟩
    have hz (r : ℝ) (hr : r ∈ Icc 0 (2*ν)) : B ν r = 0 ↔ r ∈ S :=
      (hroots r hr).trans (hmem r).symm
    have hsimp (r : ℝ) (hr : r ∈ S) : ∃ c ≠ 0, HasDerivAt (B ν) c r := by
      have hy := hSI r hr
      exact DaviesSpherical.zeros_simple_of_order_shift B hder hrec hpos ν r hν hy.1
        ((hz r ⟨hy.1.le,hy.2⟩).mpr hr)
    have hc : Continuous (B ν) := continuous_iff_continuousAt.mpr
      (fun r => (hder ν (by linarith) r).continuousAt)
    have hinit : 0 < B ν 0 := by rw [show B ν 0 = 1 from hzero ν]; norm_num
    have nonneg := DaviesSpherical.sign_after_roots (2*ν) S (B ν) hc.continuousOn hinit hSI hz hsimp x hx
    dsimp only [S] at nonneg
    rw [𝕾                 hinj.injOn] at nonneg
    have fact (i : Fin (L d)) : 1-x^2/(j d i)^2=(j d i-x)*((j d i+x)/(j d i)^2) := by
      have hp : 0 < j d i := lt_trans (by linarith : 0 < ν) (hrange i).1
      field_simp
      ring
    have hp : 0 ≤ ∏ i : Fin (L d), (j d i+x)/(j d i)^2 := by
      apply 𝔱                 
      intro i _
      exact div_nonneg (add_nonneg (le_trans (by linarith : 0 ≤ ν) (hrange i).1.le) hx.1) (sq_nonneg _)
    simp_rw [fact]
    rw [𝓽                      ]
    linarith only [mul_nonneg nonneg hp,show (∏ i : Fin (L d), (j d i-x))*(∏ i : Fin (L d), (j d i+x)/(j d i)^2)*B ν x =
      ((∏ i : Fin (L d), (j d i-x))*B ν x)*(∏ i : Fin (L d), (j d i+x)/(j d i)^2) by ring]
  · intro x hx
    change |(∫ u in (-1:ℝ)..1, 𝒦        (2*Real.pi*(x/(2*Real.pi))*u)*(1-u^2)^a) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^a)| ≤ _
    rw [hrepr]
    exact hamp d hd1 x hx


open Set Finset
namespace DaviesSturm

/-- Packing points separated by one mesh width bounds their count. -/
theorem mesh_upper (S : Finset ℝ) (a b h : ℝ) (hh : 0 < h)
    (hS : ∀ x ∈ S, x ∈ Ioc a b) (hgap : ∀ x ∈ S, ∀ y ∈ S, x < y → h ≤ y-x) :
    S.card ≤ ⌊(b-a)/h⌋₊+1 := by
  classical
  let idx (x : ℝ) := ⌊(x-a)/h⌋₊
  have hmem (x : ℝ) (hx : x ∈ S) : idx x ∈ range (⌊(b-a)/h⌋₊+1) := by
    apply 𝖄.mpr               
    exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
      (sub_le_sub_right (hS x hx).2 _) hh.le))
  have inc (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) (hl : x < y) : idx x < idx y := by
    have hx0 : 0 ≤ (x-a)/h := div_nonneg (sub_nonneg.mpr (hS x hx).1.le) hh.le
    have hx1 := 𝓳            hx0
    have hg := hgap x hx y hy hl
    have h12 : (x-a)/h + 1 ≤ (y-a)/h := by
      apply (le_div_iff₀ hh).mpr
      rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul]
      linarith
    apply Nat.succ_le_iff.mp
    apply (Nat.le_floor_iff (div_nonneg (sub_nonneg.mpr (hS y hy).1.le) hh.le)).mpr
    push_cast
    dsimp [idx]
    linarith only [hx1,h12]
  have inj : (S:Set ℝ).InjOn idx := by
    intro x hx y hy he
    rcases lt_trichotomy x y with h|h|h
    · exact ((inc x y hx hy h).ne he).elim
    · exact h
    · exact ((inc y x hy hx h).ne he.symm).elim
  simpa only [card_range] using card_le_card_of_injOn idx hmem inj

/-- A point in each full left-open mesh cell yields a lower count. -/
theorem mesh_lower (S : Finset ℝ) (a b h : ℝ) (hab : a ≤ b) (hh : 0 < h)
    (hit : ∀ t : ℝ, a ≤ t → t+h ≤ b → ∃ z ∈ S, z ∈ Ioc t (t+h)) :
    ⌊(b-a)/h⌋₊ ≤ S.card := by
  classical
  let m := ⌊(b-a)/h⌋₊
  have ml : (m:ℝ)*h ≤ b-a :=
    (le_div_iff₀ hh).mp (𝓳            (div_nonneg (sub_nonneg.mpr hab) hh.le))
  have point (i : Fin m) : ∃ z ∈ S, z ∈ Ioc (a+i.val*h) (a+i.val*h+h) := by
    apply hit
    · nlinarith [mul_nonneg (𝓀               (α:=ℝ) i.val) hh.le]
    · have hn : (i.val:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast i.isLt
      nlinarith [mul_le_mul_of_nonneg_right hn hh.le]
  choose z hS hz using point
  have strict (i j : Fin m) (hij : i < j) : z i < z j := by
    have hn : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast hij
    nlinarith [(hz i).2,(hz j).1,mul_le_mul_of_nonneg_right hn hh.le]
  have inj : 𝓉                  z := StrictMono.injective (fun i j hij => strict i j hij)
  let f (i : Fin m) : S := ⟨z i,hS i⟩
  have hinj : 𝓉                  f := fun i j he => inj (congrArg Subtype.val he)
  simpa only [𝔐               ,𝕬               ] using 𝕫                            f hinj

end DaviesSturm
open Set Filter Real
namespace DaviesSturm

/-- Comparison with a positive sine half-wave forces a zero in each
left-open, right-closed window. A zero at its left endpoint is harmless. -/
private theorem hit_when_positive (y z q : ℝ → ℝ) (a b k : ℝ) (hk : 0 < k) (hab : a < b)
    (hspan : k*(b-a)=Real.pi) (hy : ∀ t ∈ Icc a b, HasDerivAt y (z t) t)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (-q t*y t) t) (hq : ∀ t ∈ Ioo a b, k^2 ≤ q t)
    (hend : 0 < y b) : ∃ t ∈ Ioc a b, y t=0 := by
  by_contra hn
  have yc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have zc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousAt.continuousWithinAt
  have ypos (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ y x := by
    by_contra! hneg
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hx.2
      (yc.mono (Icc_subset_Icc_left hx.1)) (show 0 ∈ Icc (y x) (y b) from ⟨hneg.le,hend.le⟩)
    have hxt : x < t := lt_of_le_of_ne ht.1 (fun h => hneg.ne (h ▸ he))
    exact hn ⟨t,⟨lt_of_le_of_lt hx.1 hxt,ht.2⟩,he⟩
  let s (t : ℝ) := 𝒥        (k*(t-a))
  let c (t : ℝ) := 𝒦        (k*(t-a))
  let W (t : ℝ) := z t*s t - y t*(k*c t)
  have Wc : ContinuousOn W (Icc a b) := by dsimp [W,s,c]; fun_prop
  have dW (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt W ((k^2-q t)*y t*s t) t := by
    have dt : HasDerivAt (fun u : ℝ => k*(u-a)) k t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul k
    convert ((hz t ht).mul dt.sin).sub ((hy t ht).mul (dt.cos.const_mul k)) using 1
    all_goals first | rfl | (dsimp [s]; ring)
  have mon : AntitoneOn W (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) Wc
      (fun t ht => (dW t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    have harg0 : 0 ≤ k*(t-a) := mul_nonneg hk.le (sub_nonneg.mpr ht.1.le)
    have hargπ : k*(t-a) ≤ Real.pi := hspan ▸ mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le _) hk.le
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hq t ht)) (ypos t ⟨ht.1.le,ht.2.le⟩)) (𝓧                                  harg0 hargπ)
  have hh := mon (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  dsimp [W,s,c] at hh
  rw [sub_self,mul_zero,𝕕            ,Ē            ,hspan,𝖗          ,ē          ] at hh
  nlinarith [mul_pos hend hk,mul_nonneg (ypos a ⟨le_rfl,hab.le⟩) hk.le]

theorem zero_in_window (y z q : ℝ → ℝ) (a b k : ℝ) (hk : 0 < k) (hab : a < b)
    (hspan : k*(b-a)=Real.pi) (hy : ∀ t ∈ Icc a b, HasDerivAt y (z t) t)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (-q t*y t) t) (hq : ∀ t ∈ Ioo a b, k^2 ≤ q t) :
    ∃ t ∈ Ioc a b, y t=0 := by
  rcases lt_trichotomy 0 (y b) with hp|he|hn
  · exact hit_when_positive y z q a b k hk hab hspan hy hz hq hp
  · exact ⟨b,⟨hab,le_rfl⟩,he.symm⟩
  · obtain ⟨t,ht,he⟩ := hit_when_positive (fun t => -y t) (fun t => -z t) q a b k hk hab hspan
      (fun t ht => (hy t ht).neg)
      (fun t ht => by convert (hz t ht).neg using 1 <;> first | rfl | ring)
      hq (neg_pos.mpr hn)
    exact ⟨t,ht,neg_eq_zero.mp he⟩

end DaviesSturm
open Set Filter Real
namespace DaviesSturm

/-- Picone's identity gives separation of any two zeros, including when there
are other intermediate zeros. It suffices that the left zero be simple. -/
theorem gap_between_zeros (y z q : ℝ → ℝ) (a b k : ℝ) (hk : 0 < k) (hab : a < b)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (z t) t)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (-q t*y t) t)
    (hq : ∀ t ∈ Ioo a b, q t ≤ k^2) (ha : y a=0) (hb : y b=0) (hn : z a ≠ 0) :
    Real.pi ≤ k*(b-a) := by
  by_contra! small
  let θ (t : ℝ) := k*(t-(a+b)/2)
  let h (t : ℝ) := k*𝕥        (θ t)
  let E (t : ℝ) := y t*z t+h t*(y t)^2
  let D (t : ℝ) := (z t+h t*y t)^2+(k^2-q t)*(y t)^2
  have dE (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt E (D t) t := by
    have mid : θ t ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
      dsimp [θ]
      constructor <;> nlinarith [mul_nonneg hk.le (sub_nonneg.mpr ht.1),mul_nonneg hk.le (sub_nonneg.mpr ht.2)]
    have hc := (𝔧                       mid).ne'
    have dθ : HasDerivAt θ k t := by simpa [θ] using ((hasDerivAt_id t).sub_const ((a+b)/2)).const_mul k
    have dh : HasDerivAt h (k^2+(h t)^2) t := by
      convert (((č                   hc).comp t dθ).const_mul k) using 1
      all_goals first | rfl | skip
      have hh : 1/(𝒦        (θ t))^2 = 1+(𝕥        (θ t))^2 :=
        (div_eq_iff (pow_ne_zero 2 hc)).mpr (ă                                     hc).symm
      rw [hh]
      dsimp [h]
      ring
    convert ((hy t ht).mul (hz t ht)).add (dh.mul ((hy t ht).pow 2)) using 1
    all_goals first | rfl | (dsimp [D]; norm_num; ring)
  have mon : MonotoneOn E (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht => (dE t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dE t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr (hq t ht)) (sq_nonneg _))
  have al : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have bl : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have Ea : E a=0 := by simp [E,ha]
  have Eb : E b=0 := by simp [E,hb]
  have constant (t : ℝ) (ht : t ∈ Icc a b) : E t=0 := by
    have lo := mon al ht ht.1
    have hi := mon ht bl ht.2
    rw [Ea] at lo
    rw [Eb] at hi
    exact le_antisymm hi lo
  have dz : HasDerivWithinAt E 0 (Icc a b) a :=
    (hasDerivWithinAt_const a (Icc a b) (0:ℝ)).congr_of_mem constant al
  have uq := uniqueDiffOn_Icc hab _ al
  have zero := ((dE a al).hasDerivWithinAt.derivWithin uq).symm.trans (dz.derivWithin uq)
  simp [D,ha,hn] at zero

end DaviesSturm

open Set Finset
namespace DaviesSturm

theorem ode_count_bounds (S : Finset ℝ) (y z q : ℝ → ℝ) (a b k K : ℝ)
    (hk : 0 < k) (hK : 0 < K) (hab : a ≤ b)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (z t) t)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (-q t*y t) t)
    (hq : ∀ t ∈ Ioo a b, k^2 ≤ q t ∧ q t ≤ K^2)
    (hS : ∀ t, t ∈ S ↔ t ∈ Ioc a b ∧ y t=0)
    (hs : ∀ t ∈ S, z t ≠ 0) :
    ⌊(b-a)/(Real.pi/k)⌋₊ ≤ S.card ∧ S.card ≤ ⌊(b-a)/(Real.pi/K)⌋₊+1 := by
  have hl : 0 < Real.pi/k := div_pos 𝒲           hk
  have hU : 0 < Real.pi/K := div_pos 𝒲           hK
  constructor
  · apply mesh_lower S a b (Real.pi/k) hab hl
    intro t ht hb
    let c := t+Real.pi/k
    have htc : t < c := by dsimp [c]; linarith
    have hbc : c ≤ b := hb
    have sub : Icc t c ⊆ Icc a b := Icc_subset_Icc ht hb
    have qsub (u : ℝ) (hu : u ∈ Ioo t c) : k^2 ≤ q u :=
      (hq u ⟨lt_of_le_of_lt ht hu.1,lt_of_lt_of_le hu.2 hbc⟩).1
    obtain ⟨x,hx,he⟩ := zero_in_window y z q t c k hk htc
      (by dsimp [c]; field_simp; ring) (fun u hu => hy u (sub hu)) (fun u hu => hz u (sub hu)) qsub
    exact ⟨x,(hS x).mpr ⟨⟨lt_of_le_of_lt ht hx.1,hx.2.trans hbc⟩,he⟩,hx⟩
  · apply mesh_upper S a b (Real.pi/K) hU (fun x hx => ((hS x).mp hx).1)
    intro x hx v hv hxv
    obtain ⟨hxa,hxz⟩ := (hS x).mp hx
    obtain ⟨hvb,hvz⟩ := (hS v).mp hv
    have sub : Icc x v ⊆ Icc a b := Icc_subset_Icc hxa.1.le hvb.2
    apply (div_le_iff₀ hK).mpr
    rw [mul_comm]
    exact gap_between_zeros y z q x v K hK hxv (fun u hu => hy u (sub hu)) (fun u hu => hz u (sub hu))
      (fun u hu => (hq u ⟨hxa.1.trans hu.1,lt_of_lt_of_le hu.2 hvb.2⟩).2) hxz hvz (hs x hx)

end DaviesSturm

open Set Finset Real
namespace DaviesSturm

/-- Explicit local density bounds at order v. The error in either normalized
count is at most 2/v, uniformly in the chosen subinterval of [1,2]. -/
theorem local_density (ν a b : ℝ) (hν : 1 ≤ ν) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
    (S : Finset ℝ) (y z : ℝ → ℝ)
    (hy : ∀ t ∈ Icc (ν*a) (ν*b), HasDerivAt y (z t) t)
    (hz : ∀ t ∈ Icc (ν*a) (ν*b), HasDerivAt z (-(1-(ν^2-1/4)/t^2)*y t) t)
    (hS : ∀ t, t ∈ S ↔ t ∈ Ioc (ν*a) (ν*b) ∧ y t=0)
    (hs : ∀ t ∈ S, z t ≠ 0) :
    (b-a)*(𝒪         (1-1/a^2)/Real.pi)-1/ν ≤ (S.card:ℝ)/ν ∧
    (S.card:ℝ)/ν ≤ (b-a)*(𝒪         (1-1/b^2)/Real.pi)+2/ν := by
  let c := ν^2-1/4
  let q (t : ℝ) := 1-c/t^2
  have vpos : 0 < ν := by linarith
  have apos : 0 < a := by linarith
  have bpos : 0 < b := apos.trans_le hab
  have cp : 0 ≤ c := by dsimp [c]; nlinarith [mul_nonneg (by linarith : 0 ≤ ν-1) (by linarith : 0 ≤ ν+1)]
  have qpos (t : ℝ) (ht : ν ≤ t) : 0 < q t := by
    have htpos := vpos.trans_le ht
    have hsq : ν^2 ≤ t^2 := by gcongr
    dsimp [q]
    apply sub_pos.mpr
    apply (div_lt_one (sq_pos_of_pos htpos)).mpr
    dsimp [c]
    linarith
  have qm {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : q s ≤ q t := by
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_left cp (sq_pos_of_pos hs) (by gcongr)
  have va : ν ≤ ν*a := by nlinarith [mul_nonneg vpos.le (by linarith : 0 ≤ a-1)]
  have ab : ν*a ≤ ν*b := mul_le_mul_of_nonneg_left hab vpos.le
  let k := 𝒪         (q (ν*a))
  let K := 𝒪         (q (ν*b))
  have kp : 0 < k := 𝓣.mpr             (qpos _ va)
  have Kp : 0 < K := 𝓣.mpr             (qpos _ (va.trans ab))
  have kk : k^2=q (ν*a) := 𝔁            (qpos _ va).le
  have KK : K^2=q (ν*b) := 𝔁            (qpos _ (va.trans ab)).le
  have bounds := ode_count_bounds S y z q (ν*a) (ν*b) k K kp Kp ab hy hz
    (fun t ht => ⟨kk ▸ qm (vpos.trans_le va) ht.1.le,KK ▸ qm (lt_trans (vpos.trans_le va) ht.1) ht.2.le⟩) hS hs
  have qid (r : ℝ) (hr : 0 < r) : q (ν*r) = 1-1/r^2+1/(4*ν^2*r^2) := by
    dsimp [q,c]; field_simp; ring
  have nonneg (r : ℝ) (hr : 1 ≤ r) : 0 ≤ 1-1/r^2 := by
    apply sub_nonneg.mpr
    apply (div_le_one (sq_pos_of_pos (by linarith : 0 < r))).mpr
    nlinarith [mul_nonneg (by linarith : 0 ≤ r-1) (by linarith : 0 ≤ r+1)]
  have hb1 : 1 ≤ b := ha.trans hab
  have L : 𝒪         (1-1/a^2) ≤ k := by
    apply 𝕂                
    rw [qid a apos]; exact le_add_of_nonneg_right (by positivity)
  have R : K ≤ 𝒪         (1-1/b^2)+1/(2*ν) := by
    have e := 𝔁            (nonneg b hb1)
    have hh : 1/(4*ν^2*b^2) ≤ 1/(4*ν^2) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [mul_nonneg (by positivity : 0 ≤ 4*ν^2) (show 0 ≤ b^2-1 by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hb1])]
    rw [qid b bpos] at KK
    have t : (1/(2*ν))^2 = 1/(4*ν^2) := by ring
    apply (sq_le_sq₀ Kp.le (by positivity)).mp
    rw [add_sq,KK,e,t]
    linarith only [hh,mul_nonneg (𝖔                (1-1/b^2)) (by positivity : 0 ≤ 1/(2*ν)),
      show 2*𝒪         (1-1/b^2)*(1/(2*ν))=2*(𝒪         (1-1/b^2)*(1/(2*ν))) by ring]
  have fL := 𝔶                    ((ν*b-ν*a)/(Real.pi/k))
  have fU := 𝓳            (div_nonneg (sub_nonneg.mpr ab) (div_pos 𝒲           Kp).le)
  have bL : ((⌊(ν*b-ν*a)/(Real.pi/k)⌋₊:ℕ):ℝ) ≤ S.card := by exact_mod_cast bounds.1
  have bU : (S.card:ℝ) ≤ (⌊(ν*b-ν*a)/(Real.pi/K)⌋₊:ℕ)+1 := by exact_mod_cast bounds.2
  have alg (t : ℝ) : (ν*b-ν*a)/(Real.pi/t) = ν*(b-a)*t/Real.pi := by rw [div_div_eq_mul_div]; ring
  rw [alg] at fL fU bL bU
  constructor
  · apply (le_div_iff₀ vpos).mpr
    have comp := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left L (mul_nonneg vpos.le (sub_nonneg.mpr hab))) 𝒲.le          
    calc
      _ = ν*(b-a)*𝒪         (1-1/a^2)/Real.pi-1  := by field_simp
      _ ≤ _ := by linarith
  · apply (div_le_iff₀ vpos).mpr
    have comp := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left R (mul_nonneg vpos.le (sub_nonneg.mpr hab))) 𝒲.le          
    have tiny : (b-a)/(2*Real.pi) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Ā               ])
    calc
      _ ≤ ν*(b-a)*(𝒪         (1-1/b^2)+1/(2*ν))/Real.pi+1 := by linarith
      _ = ν*(b-a)*𝒪         (1-1/b^2)/Real.pi+(b-a)/(2*Real.pi)+1  := by field_simp
      _ ≤ ((b-a)*(𝒪         (1-1/b^2)/Real.pi)+2/ν)*ν := by
        rw [add_mul,div_mul_cancel₀ _ vpos.ne']
        linarith only [tiny,show (b-a)*(𝒪         (1-1/b^2)/Real.pi)*ν=ν*(b-a)*𝒪         (1-1/b^2)/Real.pi by ring]

end DaviesSturm

namespace DaviesSturm

theorem bessel_wave (B : ℝ → ℝ → ℝ)
    (hd : ∀ ν, -1 < ν → ∀ x, HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x)
    (hr : ∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
    (ν : ℝ) (hν : 1/2 ≤ ν) :
    let y (x : ℝ) := x^(ν+1/2)*B ν x
    ∃ z : ℝ → ℝ, (∀ x : ℝ, 0 < x → HasDerivAt y (z x) x) ∧
      (∀ x : ℝ, 0 < x → HasDerivAt z (-(1-(ν^2-1/4)/x^2)*y x) x) := by
  let m := ν+1/2
  let u := B ν
  let v (x : ℝ) := -x/(2*(ν+1))*B (ν+1) x
  have hu (x : ℝ) : HasDerivAt u (v x) x := hd ν (by linarith) x
  have hv (x : ℝ) (hx : 0 < x) : HasDerivAt v (-(2*ν+1)/x * v x - u x) x := by
    have ht := (((hasDerivAt_id x).neg.div_const (2*(ν+1))).mul (hd (ν+1) (by linarith) x))
    have hν1 : ν+1 ≠ 0 := by linarith
    have hν2 : ν+2 ≠ 0 := by linarith
    convert ht using 1
    all_goals first | rfl | skip
    dsimp only [v,u,Pi.neg_apply,id_eq]
    rw [hr ν (by linarith) x,show ν+1+1=ν+2 by ring]
    field_simp [hx.ne',hν1,hν2]
    ring
  let w (x : ℝ) := x^m
  have hw (x : ℝ) (hx : 0 < x) : HasDerivAt w (w x*(m/x)) x := by
    convert 𝓎                          (p:=m) (Or.inl hx.ne') using 1
    dsimp [w]
    rw [𝖙             hx,𝔎            ]
    ring
  let z (x : ℝ) := w x*(m/x*u x+v x)
  refine ⟨z,?_,?_⟩
  · intro x hx
    convert (hw x hx).mul (hu x) using 1
    all_goals first | rfl | (dsimp only [z]; ring)
  · intro x hx
    have dm : HasDerivAt (fun t : ℝ => m/t) (-m/x^2) x := by
      convert (hasDerivAt_const x m).div (hasDerivAt_id x) hx.ne' using 1
      all_goals first | rfl | simp
    convert (hw x hx).mul (((dm.mul (hu x)).add (hv x hx))) using 1
    all_goals first | rfl | skip
    change -(1-(ν^2-1/4)/x^2)*(w x*u x) =
      w x*(m/x)*(m/x*u x+v x)+w x*((-m/x^2*u x+m/x*v x)+(-(2*ν+1)/x*v x-u x))
    dsimp only [m]
    field_simp [hx.ne']
    ring

end DaviesSturm

open Set Finset Real
namespace DaviesSturm

theorem bessel_local_density (B : ℝ → ℝ → ℝ)
    (hd : ∀ ν, -1 < ν → ∀ x, HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x)
    (hr : ∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
    (ν a b : ℝ) (hν : 1 ≤ ν) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
    (S : Finset ℝ) (hS : ∀ t, t ∈ S ↔ t ∈ Ioc (ν*a) (ν*b) ∧ B ν t=0)
    (hs : ∀ t ∈ S, ∃ c ≠ 0, HasDerivAt (B ν) c t) :
    (b-a)*(𝒪         (1-1/a^2)/Real.pi)-1/ν ≤ (S.card:ℝ)/ν ∧
    (S.card:ℝ)/ν ≤ (b-a)*(𝒪         (1-1/b^2)/Real.pi)+2/ν := by
  let m := ν+1/2
  let y (x : ℝ) := x^m*B ν x
  obtain ⟨z,hy,hz⟩ := bessel_wave B hd hr ν (by linarith)
  have hA : 0 < ν*a := mul_pos (by linarith) (by linarith)
  have vanish (t : ℝ) (ht : 0 < t) : y t=0 ↔ B ν t=0 := by
    simp [y,(𝓖                    ht m).ne']
  apply local_density ν a b hν ha hab hb S y z (fun t ht => hy t (hA.trans_le ht.1))
    (fun t ht => hz t (hA.trans_le ht.1))
  · intro t
    rw [hS]
    exact and_congr_right (fun h => (vanish t (hA.trans h.1)).symm)
  · intro t hmem
    obtain ⟨c,hn,hc⟩ := hs t hmem
    obtain ⟨ht,he⟩ := (hS t).mp hmem
    have hp := hA.trans ht.1
    have d := (𝓎                          (p:=m) (Or.inl hp.ne')).mul hc
    have eq := (hy t hp).unique d
    rw [eq]
    simpa [he] using mul_ne_zero (𝓖                    hp m).ne' hn

end DaviesSturm

open Set Finset MeasureTheory
namespace DaviesSturm

/-- On a short interval, a uniform bound on the mass error gives a bound for
the integral of an arbitrary test function. -/
theorem cell_bound (W : Finset ℝ) (a b v M e : ℝ) (g r : ℝ → ℝ)
    (hab : a ≤ b) (hv : 0 < v) (hM : 1 ≤ M) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hg : ContinuousOn g (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hgM : |g a| ≤ M) (hrM : ∀ x ∈ Icc a b, |r x| ≤ M)
    (hgvar : ∀ x ∈ Icc a b, |g x-g a| ≤ e)
    (hrvar : ∀ x ∈ Icc a b, |r x-r a| ≤ e)
    (hW : ∀ x ∈ W, x ∈ Icc a b)
    (low : (b-a)*r a-1/v ≤ W.card/v)
    (up : (W.card:ℝ)/v ≤ (b-a)*r b+2/v) :
    |(∑ x ∈ W,g x)/v - ∫ x in a..b, g x*r x| ≤ 4*M*e*(b-a)+4*M/v := by
  let l := b-a
  let mass : ℝ := W.card/v
  have hl : 0 ≤ l := sub_nonneg.mpr hab
  have hM0 : 0 ≤ M := by linarith
  have hb := Set.right_mem_Icc.mpr hab
  have upper : mass ≤ l*M+2/v := up.trans (by
    gcongr; exact (le_abs_self _).trans (hrM b hb))
  have md : |mass-l*r a| ≤ l*e+2/v := by
    apply abs_le.mpr
    have heps := mul_nonneg hl he
    have hro := (abs_le.mp (hrvar b hb)).2
    have hm := mul_le_mul_of_nonneg_left hro hl
    change l*r a-1/v ≤ mass at low
    change mass ≤ l*r b+2/v at up
    have hd : 1/v ≤ 2/v := div_le_div_of_nonneg_right (by norm_num) hv.le
    constructor <;> nlinarith only [low,up,hm,heps,hd]
  have sample : |(∑ x ∈ W,g x)/v - g a*mass| ≤ e*mass := by
    have hi := (𝓶                         (s:=W) (f:=fun x => g x-g a)).trans
      (𝓨                 (s:=W) (fun x hx => hgvar x (hW x hx)))
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at hi
    dsimp [mass]
    rw [show (∑ x ∈ W,g x)/v - g a*(W.card/v) = ((∑ x ∈ W,g x) - W.card*g a)/v by ring,
      abs_div,abs_of_pos hv]
    exact (div_le_div_of_nonneg_right hi hv.le).trans_eq (by ring)
  have middle := (abs_mul (g a) (mass-l*r a)).le.trans (mul_le_mul hgM md (abs_nonneg _) hM0)
  have hpoint (x : ℝ) (hx : x ∈ Icc a b) : |g x*r x-g a*r a| ≤ 2*M*e := by
    have a1 := mul_le_mul (hgvar x hx) (hrM x hx) (abs_nonneg _) he
    have a2 := mul_le_mul hgM (hrvar x hx) (abs_nonneg _) hM0
    calc
      _ = |(g x-g a)*r x+g a*(r x-r a)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul,abs_mul]; linarith
  have integ : |(∫ x in a..b,g x*r x)-l*(g a*r a)| ≤ l*(2*M*e) := by
    have hi : IntervalIntegrable (fun x => g x*r x) volume a b := (hg.mul hr).intervalIntegrable_of_Icc hab
    rw [show l*(g a*r a) = ∫ _x in a..b, g a*r a by simp [l]; ring,← intervalIntegral.integral_sub hi intervalIntegrable_const]
    have hneg : ∀ x ∈ Icc a b, -(2*M*e) ≤ g x*r x - g a*r a := fun x hx => (abs_le.mp (hpoint x hx)).1
    have hpos : ∀ x ∈ Icc a b, g x*r x - g a*r a ≤ 2*M*e := fun x hx => (abs_le.mp (hpoint x hx)).2
    have hj := hi.sub (intervalIntegrable_const (c:=g a*r a))
    have h1 := intervalIntegral.integral_mono_on hab intervalIntegrable_const hj hneg
    have h2 := intervalIntegral.integral_mono_on hab hj intervalIntegrable_const hpos
    simp only [intervalIntegral.integral_const,smul_eq_mul,mul_neg] at h1 h2
    exact abs_le.mpr ⟨h1,h2⟩
  have hE := mul_le_mul_of_nonneg_left upper he
  have h2M : 2*e/v ≤ 2*M/v := by gcongr; linarith
  have tri : |(∑ x ∈ W,g x)/v - ∫ x in a..b, g x*r x| ≤
      |(∑ x ∈ W,g x)/v-g a*mass| + |g a*(mass-l*r a)| + |(∫ x in a..b,g x*r x)-l*(g a*r a)| := by
    have h := abs_sub_le ((∑ x ∈ W,g x)/v) (g a*mass) (∫ x in a..b,g x*r x)
    have h' := abs_sub_le (g a*mass) (l*(g a*r a)) (∫ x in a..b,g x*r x)
    rw [abs_sub_comm (l*(g a*r a))] at h'
    rw [show g a*mass-l*(g a*r a)=g a*(mass-l*r a) by ring] at h'
    linarith only [h,h']
  change _ ≤ 4*M*e*l+4*M/v
  calc
    _ ≤ _ := tri
    _ ≤ e*mass + M*(l*e+2/v) + l*(2*M*e) := by linarith only [sample,middle,integ]
    _ ≤ e*(l*M+2/v) + M*(l*e+2/v) + l*(2*M*e) := by linarith only [hE]
    _ = 4*M*e*l + 2*e/v + 2*M/v := by ring
    _ ≤ _ := by linarith only [h2M,show 4*M/v = 2*M/v+2*M/v by ring]

end DaviesSturm

open Set Finset MeasureTheory
namespace DaviesSturm

theorem mesh_bound (S : Finset ℝ) (v M e : ℝ) (g r : ℝ → ℝ)
    (hv : 0 < v) (hM : 1 ≤ M) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hg : ContinuousOn g (Set.Icc 1 2)) (hr : ContinuousOn r (Set.Icc 1 2))
    (hgM : ∀ x ∈ Set.Icc 1 2, |g x| ≤ M) (hrM : ∀ x ∈ Set.Icc 1 2, |r x| ≤ M)
    (N : ℕ) (hN : 0 < N)
    (hvar : ∀ x ∈ Set.Icc 1 2, ∀ y ∈ Set.Icc 1 2, |x-y| ≤ 1/(N:ℝ) →
      |g x-g y| ≤ e ∧ |r x-r y| ≤ e)
    (hS : ∀ x ∈ S, x ∈ Set.Ioc 1 2)
    (counts : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 2 →
      let W := S.filter (fun x => a < x ∧ x ≤ b)
      (b-a)*r a-1/v ≤ (W.card:ℝ)/v ∧ (W.card:ℝ)/v ≤ (b-a)*r b+2/v) :
    |(∑ x ∈ S,g x)/v - ∫ x in (1:ℝ)..2, g x*r x| ≤ 4*M*e + 4*M*N/v := by
  classical
  let u (i : ℕ) : ℝ := 1 + i/(N:ℝ)
  let P (i : ℕ) := S.filter (fun x => x ≤ u i)
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have u0 : u 0 = 1 := by simp [u]
  have uN : u N = 2 := by simp [u,hNR.ne']; norm_num
  have um (i j : ℕ) (hij : i ≤ j) : u i ≤ u j := by
    dsimp [u]; gcongr
  have ud (i : ℕ) : u (i+1)-u i = 1/(N:ℝ) := by simp [u]; ring
  have u1 (i : ℕ) : 1 ≤ u i := u0 ▸ um 0 i (Nat.zero_le _)
  have u2 (i : ℕ) (hi : i ≤ N) : u i ≤ 2 := uN ▸ um i N hi
  have accum (i : ℕ) (hi : i ≤ N) :
      |(∑ x ∈ P i,g x)/v - ∫ x in (1:ℝ)..u i,g x*r x| ≤
        4*M*e*(u i-1) + 4*M*i/v := by
    induction i with
    | zero =>
      have emp : P 0 = ∅ := by
        apply 𝖆.mpr                                
        intro x hx
        obtain ⟨h,hh⟩ := 𝒳.mp                 hx
        exact (hS x h).1.not_ge (u0 ▸ hh)
      simp [emp,u0]
    | succ i ih =>
      have ai := u1 i
      have ab := um i (i+1) (by omega)
      have bt := u2 (i+1) hi
      have ai' : u i ∈ Set.Icc (1:ℝ) 2 := ⟨ai,ab.trans bt⟩
      have sub : Set.Icc (u i) (u (i+1)) ⊆ Set.Icc (1:ℝ) 2 :=
        fun _ hx => ⟨ai.trans hx.1,hx.2.trans bt⟩
      let W := S.filter (fun x => u i < x ∧ x ≤ u (i+1))
      have prop (x : ℝ) (hx : x ∈ Set.Icc (u i) (u (i+1))) :
          |g x-g (u i)| ≤ e ∧ |r x-r (u i)| ≤ e := by
        apply hvar x (sub hx) (u i) ai'
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1), ← ud i]
        linarith [hx.2]
      have c := counts (u i) (u (i+1)) ai ab bt
      have hcell := cell_bound W (u i) (u (i+1)) v M e g r ab hv hM he he1
        (hg.mono sub) (hr.mono sub) (hgM _ ai') (fun x hx => hrM x (sub hx))
        (fun x hx => (prop x hx).1) (fun x hx => (prop x hx).2)
        (fun x hx => ⟨(𝒳.mp                 hx).2.1.le,(𝒳.mp                 hx).2.2⟩)
        c.1 c.2
      have split : P (i+1) = P i ∪ W := by
        ext x
        simp only [P,W,𝒳                ,𝖃               ]
        constructor
        · rintro ⟨hs,hx⟩
          rcases le_or_gt x (u i) with h|h
          · exact Or.inl ⟨hs,h⟩
          · exact Or.inr ⟨hs,h,hx⟩
        · rintro (⟨hs,h⟩|⟨hs,_,h⟩)
          exact ⟨hs,h.trans ab⟩
          exact ⟨hs,h⟩
      have dis : Disjoint (P i) W := 𝖇.mpr                    (fun _ h₁ h₂ =>
        (𝒳.mp                 h₂).2.1.not_ge (𝒳.mp                 h₁).2)
      have i₁ := (hg.mul hr).mono (𝓸                  (le_refl _) ai'.2)
      have j := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
        (i₁.intervalIntegrable_of_Icc ai) (((hg.mul hr).mono sub).intervalIntegrable_of_Icc ab)
      simp only [Pi.mul_apply] at j
      have prv := ih (by omega)
      rw [split,𝕹                dis,← j,add_div,add_sub_add_comm]
      refine (abs_add_le _ _).trans ?_
      push_cast
      nlinarith only [hcell,prv,show 4*M*((i:ℝ)+1)/v=4*M*i/v+4*M/v by ring]
  have endset : P N = S := by
    ext x
    simp only [P,𝒳                ,uN,and_iff_left_iff_imp]
    exact fun h => (hS x h).2
  have h := accum N (le_refl _)
  rw [endset,uN] at h
  norm_num at h
  exact h

end DaviesSturm

open Filter Set Finset MeasureTheory
open scoped Topology
namespace DaviesSturm

theorem weak_of_counts (g r : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Icc 1 2)) (hr : ContinuousOn r (Set.Icc 1 2))
    (F : ℕ → ℝ)
    (data : ∀ d : ℕ, 5 ≤ d →
      let v := (d:ℝ)/2-1
      ∃ S : Finset ℝ, F d = (∑ x ∈ S,g x)/v ∧
        (∀ x ∈ S,x ∈ Set.Ioc 1 2) ∧
        ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 2 →
          let W := S.filter (fun x => a < x ∧ x ≤ b)
          (b-a)*r a-1/v ≤ (W.card:ℝ)/v ∧ (W.card:ℝ)/v ≤ (b-a)*r b+2/v) :
    Tendsto F atTop (𝓝 (∫ x in (1:ℝ)..2,g x*r x)) := by
  obtain ⟨G,hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hr
  let M := max 1 (max G R)
  have hM : 1 ≤ M := le_max_left _ _
  have hMp : 0 < M := by linarith
  have hgM (x : ℝ) (hx : x ∈ Set.Icc (1:ℝ) 2) : |g x| ≤ M :=
    (hG x hx).trans ((le_max_left G R).trans (le_max_right _ _))
  have hrM (x : ℝ) (hx : x ∈ Set.Icc (1:ℝ) 2) : |r x| ≤ M :=
    (hR x hx).trans ((le_max_right G R).trans (le_max_right _ _))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let e := min 1 (ε/(16*M))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have e1 : e ≤ 1 := min_le_left _ _
  have eε := (le_div_iff₀ (show 0 < 16*M by positivity)).mp (min_le_right 1 (ε/(16*M)))
  obtain ⟨δg,hδg,ug⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) e he
  obtain ⟨δr,hδr,ur⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hr) e he
  let δ := min δg δr
  have hδ : 0 < δ := lt_min hδg hδr
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  have hNp : (0:ℝ) < N := (one_div_pos.mpr hδ).trans hN
  have step : 1/(N:ℝ) < δ := (div_lt_iff₀ hNp).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hN)
  have vary (x : ℝ) (hx : x ∈ Set.Icc 1 2) (y : ℝ) (hy : y ∈ Set.Icc 1 2)
      (hd : |x-y| ≤ 1/(N:ℝ)) : |g x-g y| ≤ e ∧ |r x-r y| ≤ e := by
    have dxy : dist x y < δ := (show dist x y ≤ 1/(N:ℝ) from hd).trans_lt step
    exact ⟨(ug x hx y hy (dxy.trans_le (min_le_left _ _))).le,
      (ur x hx y hy (dxy.trans_le (min_le_right _ _))).le⟩
  obtain ⟨D,hD⟩ := exists_nat_gt (2*(8*M*N/ε+1))
  refine ⟨max D 5,?_⟩
  intro d hd
  have hd5 : 5 ≤ d := by omega
  have hdD : (D:ℝ) ≤ d := by exact_mod_cast (show D ≤ d by omega)
  let v := (d:ℝ)/2-1
  have hv : 8*M*N/ε < v := by dsimp [v]; linarith only [hD,hdD]
  have hv0 : 0 < v := lt_of_le_of_lt (by positivity) hv
  have small : 4*M*N/v < ε/2 := (div_lt_iff₀ hv0).mpr (by
    have h := (div_lt_iff₀ hε).mp hv
    linarith only [h,show v*ε=2*(ε/2*v) by ring])
  obtain ⟨S,eq,hS,count⟩ := data d hd5
  rw [𝓈           ,eq]
  have bound := mesh_bound S v M e g r hv0 hM he.le e1 hg hr hgM hrM N
    (by exact_mod_cast hNp) vary hS count
  have c : e*(16*M) ≤ ε := eε
  nlinarith only [bound,c,small,hε]

end DaviesSturm


open Set Filter Finset MeasureTheory
open scoped Topology
namespace DaviesSturm

theorem zero_distribution (B : ℝ → ℝ → ℝ)
    (hd : ∀ ν, -1 < ν → ∀ x, HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x)
    (hr : ∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
    (positive : ∀ ν : ℝ, 1 ≤ ν → ∀ x ∈ Set.Icc 0 ν, 0 < B ν x)
    (simple : ∀ ν : ℝ, 1 ≤ ν → ∀ x ∈ Set.Ioc ν (2*ν), B ν x = 0 →
      ∃ c ≠ 0, HasDerivAt (B ν) c x)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun d : ℕ =>
      let ν := (d:ℝ)/2-1
      ν⁻¹ * ∑ᶠ z : {x : ℝ // x ∈ Set.Ioc ν (2*ν) ∧ B ν x=0}, f (ν^2/(z:ℝ)^2))
      atTop (𝓝 (∫ x in (1:ℝ)..2, f (1/x^2)*(𝒪         (1-1/x^2)/Real.pi))) := by
  classical
  let g (x : ℝ) := f (1/x^2)
  let r (x : ℝ) := 𝒪         (1-1/x^2)/Real.pi
  have cn : ContinuousOn (fun x : ℝ => 1/x^2) (Set.Icc (1:ℝ) 2) :=
    continuousOn_const.div (continuousOn_id.pow _) (fun x hx => pow_ne_zero _ (by linarith [hx.1]))
  have cg : ContinuousOn g (Set.Icc (1:ℝ) 2) := hf.comp_continuousOn cn
  have cr : ContinuousOn r (Set.Icc (1:ℝ) 2) :=
    (𝒯.comp_continuousOn                    (continuousOn_const.sub cn)).div_const _
  apply weak_of_counts g r cg cr
  intro d hd5
  let ν : ℝ := (d:ℝ)/2-1
  have dR : 5 ≤ (d:ℝ) := by exact_mod_cast hd5
  have hν : 1 ≤ ν := by dsimp [ν]; linarith
  have vp : 0 < ν := by linarith
  have hc : Continuous (B ν) := continuous_iff_continuousAt.mpr
    (fun x => (hd ν (by linarith) x).continuousAt)
  obtain ⟨n,j,hinj,hj,zeros,fsum⟩ :=
    DaviesSpherical.enumerate_roots vp.le hc (positive ν hν) (simple ν hν)
  let k (i : Fin n) := j i / ν
  have kinj : 𝓉                  k := fun i l he => hinj ((div_left_inj' vp.ne').mp he)
  let S := 𝓙.image           k
  have memS (x : ℝ) : x ∈ S ↔ ∃ i, k i = x := by simp [S]
  have kinterval (i : Fin n) : k i ∈ Set.Ioc (1:ℝ) 2 := by
    obtain ⟨lo,up⟩ := hj i
    exact ⟨(lt_div_iff₀ vp).mpr (by simpa using lo),(div_le_iff₀ vp).mpr up⟩
  refine ⟨S,?_,?_,?_⟩
  · change ν⁻¹ * (∑ᶠ z : {x : ℝ // x ∈ Set.Ioc ν (2*ν) ∧ B ν x=0}, f (ν^2/(z:ℝ)^2)) =
      (∑ x ∈ S,g x)/ν
    rw [← fsum (fun x : ℝ => f (ν^2/x^2))]
    dsimp only [S]
    rw [𝕼                kinj.injOn]
    have term (i : Fin n) : f (ν^2/(j i)^2) = g (k i) := by
      dsimp [g,k]
      congr 1
      rw [div_pow, one_div_div]
    simp_rw [term]
    ring
  · intro x hx
    obtain ⟨i,rfl⟩ := (memS x).mp hx
    exact kinterval i
  · intro a b ha hab hb
    let W := S.filter (fun x => a < x ∧ x ≤ b)
    let T := W.image (fun x => ν*x)
    have ti : 𝓉                  (fun x : ℝ => ν*x) := mul_right_injective₀ vp.ne'
    have htcard : T.card=W.card := 𝖈                              _ ti
    have phys (t : ℝ) : t ∈ T ↔ t ∈ Set.Ioc (ν*a) (ν*b) ∧ B ν t=0 := by
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := 𝔾.mp                h
        obtain ⟨hs,lo,up⟩ := 𝒳.mp                 hx
        obtain ⟨i,rfl⟩ := (memS x).mp hs
        have eq : ν*k i = j i := by dsimp [k]; field_simp
        have xi := hj i
        have zz := (zeros (j i) ⟨vp.le.trans xi.1.le,xi.2⟩).mpr ⟨i,rfl⟩
        exact ⟨⟨mul_lt_mul_of_pos_left lo vp,mul_le_mul_of_nonneg_left up vp.le⟩,eq.symm ▸ zz⟩
      · rintro ⟨h,hz⟩
        have ax := mul_le_mul_of_nonneg_left ha vp.le
        have bx := mul_le_mul_of_nonneg_left hb vp.le
        have hI : t ∈ Set.Icc 0 (2*ν) := ⟨by linarith [h.1],by linarith [h.2]⟩
        obtain ⟨i,hi⟩ := (zeros t hI).mp hz
        have eq : ν*k i = t := by dsimp [k]; rw [hi]; field_simp
        refine 𝔾.mpr                ⟨k i,𝒳.mpr                 ⟨(memS _).mpr ⟨i,rfl⟩,?_,?_⟩,eq⟩
        · exact (mul_lt_mul_iff_right₀ vp).mp (eq.symm ▸ h.1)
        · exact (mul_le_mul_iff_right₀ vp).mp (eq.symm ▸ h.2)
    have hsimp (x : ℝ) (hx : x ∈ T) : ∃ c ≠ 0, HasDerivAt (B ν) c x := by
      obtain ⟨⟨lo,up⟩,hz⟩ := (phys x).mp hx
      apply simple ν hν x _ hz
      have aa := mul_le_mul_of_nonneg_left ha vp.le
      have bb := mul_le_mul_of_nonneg_left hb vp.le
      exact ⟨by linarith,by linarith⟩
    have hh := bessel_local_density B hd hr ν a b hν ha hab hb T phys hsimp
    rw [htcard] at hh
    exact hh

end DaviesSturm


open MeasureTheory Set

namespace DaviesSpherical

theorem reciprocal_square_change (f : ℝ → ℝ) (_hf : Continuous f) :
    (∫ t in (1 : ℝ)..2, f (1 / t^2) * (𝒪         (1 - 1 / t^2) / Real.pi)) =
      ∫ u in (1 / 4 : ℝ)..1,
        f u * (𝒪         (1 - u) / (2 * Real.pi * u ^ (3 / 2 : ℝ))) := by
  let φ : ℝ → ℝ := fun t => 1 / t^2
  let dφ : ℝ → ℝ := fun t => -(2 / t^3)
  let g : ℝ → ℝ := fun u => f u * (𝒪         (1 - u) / (2 * Real.pi * u ^ (3 / 2 : ℝ)))
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have pos_closed {t : ℝ} (ht : t ∈ uIcc (1 : ℝ) 2) : 0 < t := by
    rw [uIcc_of_le h12] at ht
    exact lt_of_lt_of_le zero_lt_one ht.1
  have pos_open {t : ℝ} (ht : t ∈ Ioo (min (1 : ℝ) 2) (max 1 2)) : 0 < t := by
    rw [min_eq_left h12, max_eq_right h12] at ht
    exact lt_trans zero_lt_one ht.1
  have hc : ContinuousOn φ (uIcc (1 : ℝ) 2) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero _ (pos_closed ht).ne')
  have hd : ∀ t ∈ Ioo (min (1 : ℝ) 2) (max 1 2), HasDerivAt φ (dφ t) t := by
    intro t ht
    have ht0 := (pos_open ht).ne'
    have hh := (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_pow 2 t) (pow_ne_zero _ ht0)
    apply hh.congr_deriv
    change (0 * t^2 - 1 * ((2 : ℝ) * t^(2-1))) / (t^2)^2 = -(2 / t^3)
    norm_num
    field_simp [ht0]
  have hn : ∀ t ∈ Ioo (min (1 : ℝ) 2) (max 1 2), dφ t ≤ 0 := by
    intro t ht
    have h := pos_open ht
    exact neg_nonpos.mpr (div_nonneg (by norm_num) (pow_nonneg h.le _))
  have sub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g := g) hc hd hn
  have h1 : φ 1 = 1 := by norm_num [φ]
  have h2 : φ 2 = 1 / 4 := by norm_num [φ]
  calc
    _ = -(∫ t in (1 : ℝ)..2, (g ∘ φ) t * dφ t) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t ht
      have ht0 := pos_closed ht
      have hs : 𝒪         (1 / t^2) = 1 / t := by
        rw [𝕔             (by norm_num), 𝖓            , 𝕛            ht0.le]
      have hr : (1 / t^2) ^ (3 / 2 : ℝ) = 1 / t^3 := by
        rw [𝖝                         3 (by positivity), hs]
        norm_num [one_div, inv_pow]
      dsimp [g, φ, dφ, 𝔍                ]
      rw [hr]
      field_simp [ht0.ne', Real.pi_ne_zero]
    _ = _ := by
      rw [sub, h1, h2, ← intervalIntegral.integral_symm]
end DaviesSpherical



theorem zero_counting_hypothesis : H2 := by
  let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n /
    ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  obtain ⟨_,hpos,hstart⟩ := DaviesSpherical.spherical_integral_data
  obtain ⟨_,hder,hrec⟩ := DaviesSpherical.normalized_series_calculus
  intro f hf
  rw [← DaviesSpherical.reciprocal_square_change f hf]
  apply DaviesSturm.zero_distribution B hder hrec _ _ f hf
  · intro ν hv x hx
    apply DaviesSpherical.positive_before_order B hrec hstart ν x (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hx.1 (by linarith : 0 ≤ ν))]
  · intro ν hv x hx hz
    exact DaviesSpherical.zeros_simple_of_order_shift B hder hrec hpos ν x
      (by linarith) (by linarith [hx.1]) hz
end DaviesBesselCertificate

open Finset Polynomial
namespace OMA.DaviesProduct

noncomputable def coef (a : ℝ) (k : ℕ) : ℝ := 1/((k.factorial:ℝ)*𝒬          (a+k+1))

theorem gamma_shift (t : ℝ) (ht : 0 < t) (k : ℕ) :
    (ascPochhammer ℝ k).eval t * 𝒬          t = 𝒬          (t+k) := by
  induction k with
  | zero => simp
  | succ k h =>
    rw [ascPochhammer_succ_right]
    simp only [𝓫                  ,𝔃                  , 𝓱                ,𝕧                      ,
      Nat.cast_succ]
    rw [← add_assoc t,𝓦                  (by positivity : t+(k:ℝ) ≠ 0),← h]
    ring

theorem gamma_choose (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    𝔜           (t+k) k * ((k.factorial:ℝ)*𝒬          (t+1)) = 𝒬          (t+k+1) := by
  have h := 𝖌                                                 (t+1) k
  rw [𝕩                                      ,nsmul_eq_mul,𝖋                  ,
    show t+1+k-1=t+k by ring] at h
  rw [← mul_assoc,mul_comm (𝔜           _ _) _,h,gamma_shift _ (by linarith)]
  congr 1
  ring

theorem convolution (m k : ℕ) :
    (∑ p ∈ antidiagonal k, coef ((m:ℝ)/2) p.1 * coef ((m:ℝ)/2) p.2) =
    ((m+2*k).factorial:ℝ) /
      ((k.factorial:ℝ)*(m+k).factorial*(𝒬          ((m:ℝ)/2+k+1))^2) := by
  let a := (m:ℝ)/2
  have ha : 0 ≤ a := by positivity
  have gp (i : ℕ) : 0 < 𝒬          (a+i+1) := 𝓐                     (by positivity)
  let G := 𝒬          (a+k+1)
  have hG : G ≠ 0 := (gp k).ne'
  have hpair (p : ℕ × ℕ) (hp : p ∈ antidiagonal k) :
      coef a p.1 * coef a p.2 =
        𝔜           (a+k) p.1 * 𝔜           (a+k) p.2 / G^2 := by
    obtain ⟨i,j⟩ := p
    have ij : i+j=k := by simpa using hp
    have eq1 : a+j+i=a+k := by rw [← ij]; push_cast; ring
    have eq2 : a+i+j=a+k := by rw [← ij]; push_cast; ring
    have h1 := gamma_choose (a+j) (by positivity) i
    have h2 := gamma_choose (a+i) (by positivity) j
    rw [eq1] at h1
    rw [eq2] at h2
    change _ = G at h1 h2
    dsimp only [coef,Prod.fst,Prod.snd]
    have F (n : ℕ) : (n.factorial:ℝ) ≠ 0 := by positivity
    field_simp [hG,(gp i).ne',(gp j).ne',F]
    have both := congrArg₂ (fun x y : ℝ => x*y) h1 h2
    nlinarith only [both]
  change (∑ p ∈ antidiagonal k, coef a p.1 * coef a p.2) = _ / (_ * G^2)
  rw [sum_congr rfl hpair,← sum_div,← 𝖎                  k (Commute.all _ _)]
  have eq : a+k+(a+k) = ((m+2*k:ℕ):ℝ) := by dsimp [a]; push_cast; ring
  rw [eq,𝖍                  ]
  have hfac := Nat.add_choose_mul_factorial_mul_factorial (m+k) k
  rw [show m+k+k=m+2*k by omega] at hfac
  have fact : ((m+2*k).choose k:ℝ)*((m+k).factorial:ℝ)*(k.factorial:ℝ) =
      ((m+2*k).factorial:ℝ) := by exact_mod_cast hfac
  field_simp [hG]
  nlinarith only [fact]

end OMA.DaviesProduct

open Finset Polynomial
namespace OMA.DaviesProduct

theorem coef_summable (a z : ℝ) (ha : 0 ≤ a) :
    Summable (fun k : ℕ => ‖coef a k * z^k‖) := by
  have gl : 0 < 𝒬          (a+1) := 𝓐                     (by positivity)
  have gp (n : ℕ) : 0 < 𝒬          (a+n+1) := 𝓐                     (by positivity)
  have ge (n : ℕ) : 𝒬          (a+1) ≤ 𝒬          (a+n+1) := by
    induction n with
    | zero => simp
    | succ n h =>
      push_cast
      rw [show a+((n:ℝ)+1)+1=(a+n+1)+1 by ring,
        𝓦                  (by positivity : a+(n:ℝ)+1 ≠ 0)]
      exact h.trans (le_mul_of_one_le_left (gp n).le (by linarith [𝓀               (α:=ℝ) n]))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((𝔘                               |z|).div_const (𝒬          (a+1)))
  intro n
  simp only [𝒵               ,abs_mul,coef,abs_div,abs_one,abs_pow,
    abs_of_pos (show 0 < (n.factorial:ℝ)*𝒬          (a+n+1) by positivity)]
  rw [show 1/((n.factorial:ℝ)*𝒬          (a+n+1))*|z|^n =
    (|z|^n/n.factorial)/𝒬          (a+n+1) by ring]
  exact div_le_div_of_nonneg_left (by positivity) gl (ge n)

noncomputable def scaled (a c : ℝ) : ℝ := c^a * ∑' k : ℕ, coef a k * (-(c^2))^k

theorem scaled_series (a x : ℝ) (ha : 0 ≤ a) :
    scaled a (x/2) = (x/2)^a/𝒬          (a+1) *
      ∑' k : ℕ, (-(x^2)/4)^k / ((k.factorial:ℝ)*(ascPochhammer ℝ k).eval (a+1)) := by
  unfold scaled
  rw [div_mul_eq_mul_div, mul_div_assoc, ← tsum_div_const]
  congr 1
  apply tsum_congr
  intro k
  have h := gamma_shift (a+1) (by positivity) k
  rw [show a+1+k=a+k+1 by ring] at h
  simp only [coef,← h]
  rw [show -(x^2)/4= -((x/2)^2) by ring]
  ring

theorem square_series (m : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (scaled ((m:ℝ)/2) c)^2 = ∑' k : ℕ,
      ((-1:ℝ)^k * c^(m+2*k)) * ((m+2*k).factorial:ℝ) /
        ((k.factorial:ℝ)*(m+k).factorial*(𝒬          ((m:ℝ)/2+k+1))^2) := by
  let a := (m:ℝ)/2
  have ha : 0 ≤ a := by positivity
  have pw : (c^a)^2 = c^m := by
    rw [← 𝓃                 (c^a) 2,← 𝕖             hc,show a*(2:ℕ)= (m:ℝ) by dsimp [a]; ring,
      𝓃                ]
  unfold scaled
  change (c^a * ∑' k : ℕ,coef a k * (-(c^2))^k)^2=_
  rw [mul_pow,pw,pow_two,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (coef_summable a _ ha) (coef_summable a _ ha),← tsum_mul_left]
  apply tsum_congr
  intro k
  have fact (p : ℕ × ℕ) (hp : p ∈ antidiagonal k) :
      coef a p.1 * (-(c^2))^p.1 * (coef a p.2 * (-(c^2))^p.2) =
      (coef a p.1 * coef a p.2) * (-(c^2))^k := by
    have h : p.1+p.2=k := by simpa using hp
    rw [← h,pow_add]
    ring
  rw [sum_congr rfl fact,← 𝕻             ,convolution,
    show -(c^2)=(-1)*c^2 by ring,mul_pow,← pow_mul,pow_add]
  ring

end OMA.DaviesProduct

namespace OMA.DaviesAmplitude
open Complex MeasureTheory
open scoped Real

private noncomputable def phase (k : ℤ) (t : ℝ) : ℂ :=
  exp (I * k * t)

private noncomputable def expCoeff (z : ℝ) (n : ℕ) : ℂ :=
  (z:ℂ)^n / (n.factorial:ℂ)

private theorem phase_mul (k l : ℤ) (t : ℝ) :
    phase k t * phase l t = phase (k+l) t := by
  simp only [phase, ← exp_add, Int.cast_add]
  congr 1
  ring

private theorem phase_pow (k : ℤ) (t : ℝ) (j : ℕ) :
    phase k t ^j = phase (j*k) t := by
  simp only [phase, ← exp_nat_mul, Int.cast_mul, Int.cast_natCast]
  congr 1
  ring

private theorem norm_phase (k : ℤ) (t : ℝ) : ‖phase k t‖ = 1 := by
  rw [phase, show I*k*t = (((k:ℝ)*t:ℝ):ℂ)*I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

private theorem phase_hasSum (c : ℝ) (k : ℤ) (t : ℝ) :
    HasSum (fun j : ℕ => expCoeff c j * phase (j*k) t) (exp ((c:ℂ)*phase k t)) := by
  rw [Complex.exp_eq_exp_ℂ]
  apply (NormedSpace.expSeries_div_hasSum_exp ((c:ℂ)*phase k t)).congr_fun
  intro j
  rw [← phase_pow, mul_pow]
  simp [expCoeff,div_eq_mul_inv]
  ring

/- Fourier orthogonality, adapted from Bastiaan J Braams, lean-DLMF,
   BesselIntegral.lean, commit 1585f72, Apache-2.0. -/
private theorem integral_phase (k : ℤ) :
    ∫ t in (0:ℝ)..2 * Real.pi, phase k t = if k=0 then (2*Real.pi:ℂ) else 0 := by
  unfold phase
  split_ifs with hk
  · simp [hk]
  · have hc : I*(k:ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [integral_exp_mul_complex hc]
    have h1 : exp (I*k*(2*Real.pi)) = 1 := by
      rw [← exp_int_mul_two_pi_mul_I k]
      ring_nf
    simp [h1]

set_option maxHeartbeats 900000 in
private theorem fourier_point (c : ℝ) (n : ℕ) (t : ℝ) :
    HasSum (fun ik : ℕ × ℕ => (expCoeff c ik.1 * expCoeff (-c) ik.2) *
      phase ((ik.1:ℤ) - ik.2 - n) t)
      ((exp ((c:ℂ)*phase 1 t) * exp ((-c:ℝ)*phase (-1) t)) * phase (-(n:ℤ)) t) := by
  let a : ℕ → ℂ := fun j => expCoeff c j * phase ((j:ℤ)*1) t
  let b : ℕ → ℂ := fun k => expCoeff (-c) k * phase ((k:ℤ)*(-1)) t
  have ha : HasSum a (exp ((c:ℂ)*phase 1 t)) := phase_hasSum c 1 t
  have hb : HasSum b (exp ((-c:ℝ)*phase (-1) t)) := phase_hasSum (-c) (-1) t
  have hab : Summable (fun ik : ℕ × ℕ => a ik.1 * b ik.2) :=
    summable_mul_of_summable_norm (f:=a) (g:=b) (summable_norm_iff.mpr ha.summable)
      (summable_norm_iff.mpr hb.summable)
  have h := (ha.mul hb hab).mul_right (phase (-(n:ℤ)) t)
  apply h.congr_fun
  rintro ⟨j,k⟩
  simp only [a,b,Int.mul_neg_one,mul_one]
  symm
  calc
    _ = (expCoeff c j * expCoeff (-c) k) *
       ((phase j t*phase (-(k:ℤ)) t)*phase (-(n:ℤ)) t) := by ring
    _ = _ := by rw [phase_mul,phase_mul]; simp only [sub_eq_add_neg]

private theorem norm_point (c : ℝ) (n : ℕ) (t : ℝ) :
    ‖(exp ((c:ℂ)*phase 1 t) * exp ((-c:ℝ)*phase (-1) t)) * phase (-(n:ℤ)) t‖ = 1 := by
  rw [norm_mul, norm_phase, mul_one, ← exp_add, norm_exp]
  suffices h : (((c:ℂ)*phase 1 t) + (-c:ℝ)*phase (-1) t).re = 0 by rw [h,ď            ]
  simp [phase, add_re, mul_re, exp_re]

/-- The integral is the absolute convergent diagonal of the two exponential series. -/
private theorem integrated_diagonal (c : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ => (expCoeff c (k+n) * expCoeff (-c) k) * (2*Real.pi:ℂ))
      (∫ t in (0:ℝ)..2*Real.pi,
        (exp ((c:ℂ)*phase 1 t) * exp ((-c:ℝ)*phase (-1) t)) * phase (-(n:ℤ)) t) := by
  let W : ℕ × ℕ → ℂ := fun ik => expCoeff c ik.1 * expCoeff (-c) ik.2
  let T : ℕ × ℕ → ℝ → ℂ := fun ik t => W ik * phase ((ik.1:ℤ)-ik.2-n) t
  let f : ℝ → ℂ := fun t =>
    (exp ((c:ℂ)*phase 1 t) * exp ((-c:ℝ)*phase (-1) t)) * phase (-(n:ℤ)) t
  have hc (x : ℝ) : Summable (fun k => ‖expCoeff x k‖) :=
    summable_norm_iff.mpr (NormedSpace.expSeries_div_summable (x:ℂ))
  have hw : Summable (fun ik => ‖W ik‖) := (hc c).mul_norm (hc (-c))
  have hI : HasSum (fun ik => ∫ t in (0:ℝ)..2*Real.pi, T ik t)
      (∫ t in (0:ℝ)..2*Real.pi, f t) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun ik _ => ‖W ik‖)
    · intro ik
      exact (show Continuous (T ik) by dsimp [T,phase]; fun_prop).aestronglyMeasurable
    · intro ik
      filter_upwards with t ht
      simp [T,norm_phase]
    · exact 𝒴                           fun _ _ => hw
    · exact intervalIntegrable_const
    · exact 𝒴                           fun t _ => fourier_point c n t
  have term (ik : ℕ × ℕ) :
      (∫ t in (0:ℝ)..2*Real.pi, T ik t) = if ik.1 = ik.2+n then W ik*(2*Real.pi:ℂ) else 0 := by
    dsimp only [T]
    rw [intervalIntegral.integral_const_mul,integral_phase]
    have hz : (ik.1:ℤ)-ik.2-n=0 ↔ ik.1=ik.2+n := by omega
    by_cases mask : ik.1=ik.2+n <;> simp [hz,mask]
  let e : ℕ → ℕ × ℕ := fun k => (k+n,k)
  have inj : 𝓉                  e := fun _ _ h => congrArg Prod.snd h
  have ho (ik : ℕ × ℕ) (he : ik ∉ 𝓬         e) : (∫ t in (0:ℝ)..2*Real.pi, T ik t) = 0 := by
    rw [term, if_neg]
    intro hh
    exact he ⟨ik.2,Prod.ext hh.symm rfl⟩
  have he := (inj.hasSum_iff ho).mpr hI
  apply he.congr_fun
  intro k
  simp only [𝔈                  , term, e, if_true, W]

/-- Integer-order classical Bessel functions are bounded by one on the real axis. -/
theorem integer_classical_bound (c : ℝ) (n : ℕ) :
    |∑' k : ℕ, (-1:ℝ)^k * c^(n+2*k) /
      ((k.factorial:ℝ)*(k+n).factorial)| ≤ 1 := by
  let s : ℝ := ∑' k : ℕ, (-1:ℝ)^k*c^(n+2*k)/((k.factorial:ℝ)*(k+n).factorial)
  let f : ℝ → ℂ := fun t =>
    (exp ((c:ℂ)*phase 1 t) * exp ((-c:ℝ)*phase (-1) t)) * phase (-(n:ℤ)) t
  have hs : (s:ℂ)*(2*Real.pi) = ∫ t in (0:ℝ)..2*Real.pi, f t := by
    rw [← (integrated_diagonal c n).tsum_eq, tsum_mul_right]
    congr 1
    dsimp [s]
    rw [𝕶                  ]
    apply tsum_congr
    intro k
    push_cast
    simp only [expCoeff, ofReal_neg]
    rw [show (-(c:ℂ))=(-1)*c by ring, mul_pow, pow_add, pow_add,
      show 2*k=k+k by omega, pow_add]
    ring
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=2*Real.pi) (C:=1) (f:=f) (fun t _ => le_of_eq (norm_point c n t))
  rw [← hs, norm_mul, ← 𝕷                    (n:=2), ← 𝕸                 ,
    𝔲                , 𝒵               , 𝔲                , 𝒵               , sub_zero,
    abs_of_pos 𝕐              , one_mul] at bound
  change |s| ≤ 1
  exact (mul_le_mul_iff_left₀ 𝕐              ).mp (by simpa [mul_comm] using bound)

end OMA.DaviesAmplitude

open MeasureTheory
open scoped Real
namespace OMA.DaviesAmplitude

theorem cos_moment (s : ℕ) :
    (2 / Real.pi) * (∫ t in (0 : ℝ)..Real.pi/2, 𝒦        t ^ s) =
      (s.factorial : ℝ) / (2^s * (𝒬          ((s : ℝ)/2 + 1))^2) := by
  induction s using Nat.twoStepInduction with
  | zero =>
    simp [Real.pi_ne_zero]
  | one =>
    have hg := 𝓦                  (by norm_num : (1/2 : ℝ) ≠ 0)
    rw [𝔪                     ] at hg
    simp only [pow_one, integral_cos, 𝖖                  , 𝕕            , sub_zero,
      mul_one, 𝕍                , 𝓋           , hg, mul_pow, 𝔁            𝒲.le          ]
    field_simp
  | more n ih _ =>
    have hstep :
        (∫ t in (0 : ℝ)..Real.pi/2, 𝒦        t ^ (n+2)) =
          ((n:ℝ)+1)/((n:ℝ)+2) * ∫ t in (0 : ℝ)..Real.pi/2, 𝒦        t ^ n := by
      rw [integral_cos_pow n]
      simp
    have hg : 𝒬          (((n+2:ℕ):ℝ) / 2 + 1) =
        ((n:ℝ) / 2 + 1) * 𝒬          ((n:ℝ) / 2 + 1) := by
      rw [show ((n+2:ℕ):ℝ) / 2 = (n:ℝ)/2+1 by push_cast; ring,
        𝓦                  (by positivity)]
    rw [hstep, mul_left_comm, ih, hg, 𝒷                  (n+1), 𝒷                  n, pow_add]
    push_cast
    have hn : (n:ℝ)+2 ≠ 0 := by positivity
    have hn' : (n:ℝ)/2+1 ≠ 0 := by positivity
    have gne := (𝓐                     (by positivity : 0 < (n:ℝ) / 2 + 1)).ne'
    field_simp [hn, hn', gne]
    ring
end OMA.DaviesAmplitude


open MeasureTheory
namespace OMA.DaviesAmplitude

/-- Termwise integration of the integer-order factorial series on the cosine arc. -/
theorem integral_cos_series (m : ℕ) (x : ℝ) :
    (∑' k : ℕ, ((-1 : ℝ)^k * x^(m+2*k) / ((k.factorial : ℝ) * (m+k).factorial)) *
      ((2 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi/2, 𝒦        t ^ (m+2*k))) =
    (2 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi/2,
      ∑' k : ℕ, (-1 : ℝ)^k * (x*𝒦        t)^(m+2*k) /
        ((k.factorial : ℝ) * (m+k).factorial) := by
  let a : ℕ → ℝ := fun k => (-1 : ℝ)^k * x^(m+2*k) /
    ((k.factorial : ℝ) * (m+k).factorial)
  let b : ℕ → ℝ := fun k => |x|^m * ((|x|^2)^k / (k.factorial : ℝ))
  let F : ℕ → ℝ → ℝ := fun k t => a k * 𝒦        t ^ (m+2*k)
  have sb : Summable b := (𝔘                               (|x|^2)).mul_left (|x|^m)
  have dom (k : ℕ) (t : ℝ) : ‖F k t‖ ≤ b k := by
    have cos_le : |𝒦        t| ^ (m+2*k) ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_le.mpr
      ⟨𝓆                   t, 𝓅               t⟩)
    have fac : (1:ℝ) ≤ (m+k).factorial := by exact_mod_cast Nat.factorial_pos (m+k)
    calc
      ‖F k t‖ = |a k| * |𝒦        t|^(m+2*k) := by simp [F, 𝒵               ]
      _ ≤ |a k| * 1 := mul_le_mul_of_nonneg_left cos_le (abs_nonneg _)
      _ = (|x|^(m+2*k) / k.factorial) / (m+k).factorial := by
        simp [a, abs_div, abs_mul, abs_pow, div_div]
      _ ≤ |x|^(m+2*k) / k.factorial := div_le_self (by positivity) fac
      _ = b k := by rw [pow_add, pow_mul]; dsimp [b]; ring
  have hi : HasSum (fun k : ℕ => ∫ t in (0 : ℝ)..Real.pi/2, F k t)
      (∫ t in (0 : ℝ)..Real.pi/2, ∑' k : ℕ, F k t) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => b k)
    · intro k
      exact (show Continuous (F k) by dsimp [F]; fun_prop).aestronglyMeasurable
    · exact fun k => 𝒴                           fun t _ => dom k t
    · exact 𝒴                           fun _ _ => sb
    · exact intervalIntegrable_const
    · exact 𝒴                           fun t _ => (sb.of_norm_bounded fun k => dom k t).hasSum
  calc
    _ = (2/Real.pi) * ∑' k : ℕ, ∫ t in (0:ℝ)..Real.pi/2, F k t := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      dsimp only [F]
      rw [intervalIntegral.integral_const_mul]
      dsimp only [a]
      ring
    _ = _ := by
      rw [hi.tsum_eq]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      apply tsum_congr
      intro k
      dsimp only [F, a]
      rw [mul_pow]
      ring
end OMA.DaviesAmplitude


open Finset Polynomial MeasureTheory
namespace OMA.DaviesProduct

theorem product_representation (m : ℕ) (x : ℝ) (hx : 0 < x) :
    (scaled ((m:ℝ)/2) (x/2))^2 =
      (2 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi/2,
        ∑' k : ℕ, (-1 : ℝ)^k * (x*𝒦        t)^(m+2*k) /
          ((k.factorial : ℝ) * (m+k).factorial) := by
  rw [square_series m _ (by positivity),← OMA.DaviesAmplitude.integral_cos_series]
  apply tsum_congr
  intro k
  rw [OMA.DaviesAmplitude.cos_moment]
  have h : ((m+2*k:ℕ):ℝ)/2+1 = (m:ℝ)/2+k+1 := by push_cast; ring
  rw [h,div_pow]
  ring

theorem amplitude_bound (m : ℕ) (x : ℝ) (hx : 0 < x) :
    |∑' k : ℕ, (-(x^2)/4)^k/((k.factorial:ℝ)*(ascPochhammer ℝ k).eval ((m:ℝ)/2+1))|
      ≤ 𝒬          ((m:ℝ)/2+1)*(2/x)^((m:ℝ)/2) := by
  let a := (m:ℝ)/2
  let F (t : ℝ) := ∑' k : ℕ, (-1:ℝ)^k*(x*𝒦        t)^(m+2*k) /
    ((k.factorial:ℝ)*(m+k).factorial)
  have hf (t : ℝ) : |F t| ≤ 1 := by
    simpa only [F,Nat.add_comm m] using OMA.DaviesAmplitude.integer_classical_bound (x*𝒦        t) m
  have hint : |∫ t in (0:ℝ)..Real.pi/2,F t| ≤ 1*|Real.pi/2-0| := by
    simpa only [𝒵               ] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=Real.pi/2) (C:=1) (f:=F) (fun t _ => by simpa only [𝒵               ] using hf t)
  have hb : (scaled a (x/2))^2 ≤ 1 := by
    rw [product_representation m x hx]
    change 2/Real.pi * (∫ t in (0:ℝ)..Real.pi/2, F t) ≤ 1
    rw [sub_zero,abs_of_pos (by positivity : 0<Real.pi/2),one_mul] at hint
    calc
      _ ≤ 2/Real.pi * (Real.pi/2) := by
        apply mul_le_mul_of_nonneg_left ((le_abs_self _).trans hint) (by positivity)
      _ = 1 := by field_simp
  have absb := (sq_le_one_iff_abs_le_one _).mp hb
  rw [scaled_series _ _ (by dsimp [a]; positivity),abs_mul,abs_of_pos
    (div_pos (𝓖                    (by linarith : 0 < x/2) a) (𝓐                     (by dsimp [a]; positivity)))] at absb
  have hG : 0 < 𝒬          (a+1) := 𝓐                     (by dsimp [a]; positivity)
  have hpow : 0 < (x/2)^a := 𝓖                    (by linarith) _
  have inv : (2/x)^a = ((x/2)^a)⁻¹ := by
    rw [show 2/x = (x/2)⁻¹ by ring, 𝕙             (by linarith : 0 ≤ x/2)]
  change _ ≤ 𝒬          (a+1)*(2/x)^a
  rw [inv,← div_eq_mul_inv]
  apply (le_div_iff₀ hpow).mpr
  rw [div_mul_eq_mul_div] at absb
  have h := (div_le_iff₀ hG).mp absb
  linarith only [h]

end OMA.DaviesProduct

theorem OMA.Davies704Polynomial.bessel : OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H1_R1.H1 := by
  apply DaviesBesselCertificate.main _ DaviesBesselCertificate.zero_counting_hypothesis
  refine ⟨5,?_⟩
  intro d hd x hx
  have h : ((d-2:ℕ):ℝ)/2=(d:ℝ)/2-1 := by
    rw [𝔫            (by omega : 2 ≤ d)]
    push_cast
    ring
  simpa only [h] using OMA.DaviesProduct.amplitude_bound (d-2) x hx

end

section

/-!
Proof of `Erdos704.erdos_704.variants.davies_lower.R1.H1.R1.H2` (Davies's averaged arcsine
measure and logarithmic potential).

We construct `μ` as the pushforward `(μA.prod μΘ).map Φ` where:
- `μA` is `(1 / (4 a^{3/2})) da` on `[1/4, 1]` (total mass `1/2`),
- `μΘ` is `(1 / π) dθ` on `[0, π]` (probability measure),
- `Φ (a, θ) = (a / 2) * (1 - cos θ)`.

Each required property follows cleanly:
1. Total mass `1/2` and support in `[0, 1]` from `∫_{1/4}^1 (1 / (4 a^{3/2})) da = 1/2`.
2. CDF on `[0, 1/4]` equals `∫_{1/4}^1 (arccos(1 - 2t/a) / π) * w(a) da`, which is continuous,
   vanishes at `0`, and has slope `≥ 1/π ≥ 1/(2π)` by 1-Lipschitzness of `cos`.
3. On `[1/4, 1]`, Tonelli on `K(t, a) = 1 / (4π a^{3/2} √(t (a - t)))` over `x ≤ t < a ≤ 1`
   gives `μ([x, 1]) = ∫_x^1 √(1 - t)/(2π t^{3/2}) dt`, hence equality of measures on `[1/4, 1]`.
4. For `y ∈ [0, 1/4]`, Euler's integral `∫_0^{π/2} log(sin u) du = -(π/2) log 2` yields
   `∫_0^π log |y - Φ(a, θ)| dθ = π log(a/4)`, and FTC gives `∫_{1/4}^1 log(a/4) w(a) da = 1 - 3 log 2`,
   from which dominated convergence bounds the truncated logarithmic potential.
-/

namespace Erdos704DaviesR1H1R1H2

open Filter MeasureTheory Real Set Topology
open scoped BigOperators Classical ENNReal

private noncomputable def w (a : ℝ) : ℝ :=
  1 / (4 * a ^ ((3 : ℝ) / 2))

private noncomputable def ρRight (t : ℝ) : ℝ :=
  𝒪         (1 - t) / (2 * Real.pi * t ^ ((3 : ℝ) / 2))

private noncomputable def μA : Measure ℝ :=
  (volume.restrict (Set.Icc (1 / 4 : ℝ) 1)).withDensity (fun a => 𝒢              (w a))

private noncomputable def μΘ : Measure ℝ :=
  (volume.restrict (Set.Icc (0 : ℝ) Real.pi)).withDensity (fun _ => 𝒢              (1 / Real.pi))

private noncomputable def Φ (p : ℝ × ℝ) : ℝ :=
  (p.1 / 2) * (1 - 𝒦        p.2)

private noncomputable def μ : Measure ℝ :=
  (μA.prod μΘ).map Φ

/- ### Section 1: Basic calculus identities for `w` and `Φ` -/

private lemma w_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ w a := by
  dsimp [w]; positivity

private lemma measurable_w : Measurable w := by
  unfold w
  exact measurable_const.div (measurable_const.mul (measurable_id.pow_const _))

private lemma continuousOn_w : ContinuousOn w (Set.Icc (1 / 4 : ℝ) 1) := by
  unfold w
  refine continuousOn_const.div (continuousOn_const.mul ?_) fun a ha => ?_
  · exact ContinuousOn.rpow_const continuousOn_id fun a ha => Or.inl (by linarith [ha.1])
  · have ha' : 0 < a := by linarith [ha.1]
    positivity

private lemma quarter_rpow_neg_half : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
  rw [𝓺             (by norm_num), ← 𝔓                ]
  have hsq : 𝒪         (1 / 4 : ℝ) = 1 / 2 := by
    rw [𝖕                      (by norm_num) (by norm_num)]
    norm_num
  rw [hsq]
  norm_num

private lemma integral_w : ∫ a in (1 / 4 : ℝ)..1, w a = 1 / 2 := by
  let F : ℝ → ℝ := fun a => -(1 / 2) * a ^ (-(1 / 2 : ℝ))
  have hderiv : ∀ a ∈ 𝔳        (1 / 4 : ℝ) 1, HasDerivAt F (w a) a := by
    intro a ha
    rw [𝓪              (by norm_num : (1 / 4 : ℝ) ≤ 1)] at ha
    have ha_pos : 0 < a := by linarith [ha.1]
    have h1 : HasDerivAt (fun x : ℝ => x ^ (-(1 / 2 : ℝ)))
        ((-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ) - 1)) a :=
      𝓎                          (Or.inl ha_pos.ne')
    have h2 : HasDerivAt F (-(1 / 2) * ((-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ) - 1))) a :=
      h1.const_mul (-(1 / 2))
    convert h2 using 1
    dsimp [w]
    rw [show (-(1 / 2 : ℝ) - 1 : ℝ) = -((3 : ℝ) / 2) by norm_num, 𝓺             ha_pos.le]
    ring
  have hint : IntervalIntegrable w volume (1 / 4 : ℝ) 1 :=
    continuousOn_w.intervalIntegrable_of_Icc (by norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  rw [𝕗            , quarter_rpow_neg_half]
  norm_num

private lemma integral_log_div_four_mul_w :
    ∫ a in (1 / 4 : ℝ)..1, 𝒜        (a / 4) * w a = 1 - 3 * 𝒜        2 := by
  let F : ℝ → ℝ := fun a => -(1 / 2) * a ^ (-(1 / 2 : ℝ)) * (𝒜        (a / 4) + 2)
  have hderiv : ∀ a ∈ 𝔳        (1 / 4 : ℝ) 1,
      HasDerivAt F (𝒜        (a / 4) * w a) a := by
    intro a ha
    rw [𝓪              (by norm_num : (1 / 4 : ℝ) ≤ 1)] at ha
    have ha_pos : 0 < a := by linarith [ha.1]
    have h1 : HasDerivAt (fun x : ℝ => -(1 / 2) * x ^ (-(1 / 2 : ℝ))) (w a) a := by
      have hr : HasDerivAt (fun x : ℝ => -(1 / 2) * x ^ (-(1 / 2 : ℝ)))
          (-(1 / 2) * ((-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ) - 1))) a :=
        (𝓎                          (p := -(1 / 2 : ℝ)) (Or.inl ha_pos.ne')).const_mul (-(1 / 2))
      have heq : -(1 / 2) * ((-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ) - 1)) = w a := by
        dsimp [w]
        rw [show (-(1 / 2 : ℝ) - 1 : ℝ) = -((3 : ℝ) / 2) by norm_num, 𝓺             ha_pos.le]
        ring
      rwa [heq] at hr
    have h2 : HasDerivAt (fun x : ℝ => 𝒜        (x / 4) + 2) (a⁻¹) a := by
      have hdiv : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) a := by
        simpa using (hasDerivAt_id a).div_const 4
      have hlog : HasDerivAt (fun x : ℝ => 𝒜        (x / 4) + 2) ((1 / 4) / (a / 4)) a :=
        (hdiv.log (by positivity)).add_const (2 : ℝ)
      have heq : (1 / 4 : ℝ) / (a / 4) = a⁻¹ := by field_simp [ha_pos.ne']
      rwa [heq] at hlog
    have hprod := h1.mul h2
    have hpow : a ^ (-(1 / 2 : ℝ)) * a⁻¹ = (a ^ ((3 : ℝ) / 2))⁻¹ := by
      rw [← 𝖚                 a, ← 𝓻             ha_pos, ← 𝓺             ha_pos.le]
      congr 1; norm_num
    have heq : w a * (𝒜        (a / 4) + 2) + -(1 / 2) * a ^ (-(1 / 2 : ℝ)) * a⁻¹ =
        𝒜        (a / 4) * w a := by
      dsimp [w]
      rw [mul_assoc (-(1 / 2 : ℝ)), hpow]
      ring
    rwa [heq] at hprod
  have hcont : ContinuousOn (fun a => 𝒜        (a / 4) * w a) (Set.Icc (1 / 4 : ℝ) 1) := by
    refine ContinuousOn.mul ?_ continuousOn_w
    exact ContinuousOn.log (continuousOn_id.div_const 4) fun a ha => by linarith [ha.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc (by norm_num))]
  dsimp [F]
  rw [𝕗            , quarter_rpow_neg_half]
  have hlog1 : 𝒜        ((1 : ℝ) / 4) = -(2 * 𝒜        2) := by
    rw [𝓲            (by norm_num) (by norm_num), 𝔨           , zero_sub,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, 𝕝           ]
    push_cast; ring
  have hlog2 : 𝒜        ((1 / 4 : ℝ) / 4) = -(4 * 𝒜        2) := by
    rw [show ((1 / 4 : ℝ) / 4) = 1 / (2 : ℝ) ^ (4 : ℕ) by norm_num,
      𝓲            (by norm_num) (by positivity), 𝔨           , zero_sub, 𝕝           ]
    push_cast; ring
  rw [hlog1, hlog2]
  ring

private lemma continuous_Φ : Continuous Φ := by
  unfold Φ
  exact (continuous_fst.div_const 2).mul (continuous_const.sub (Ė.comp                   continuous_snd))

/- ### Section 2: Measure properties of `μA`, `μΘ`, and `μ` -/

private lemma μA_univ : μA 𝓚        = 𝒢              (1 / 2) := by
  rw [μA, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc (1 / 4 : ℝ) 1)] w := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
    exact w_nonneg (by linarith [ha.1])
  have hint : IntegrableOn w (Set.Icc (1 / 4 : ℝ) 1) volume :=
    continuousOn_w.integrableOn_compact isCompact_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    𝒹                                         , ← intervalIntegral.integral_of_le (by norm_num),
    integral_w]

private lemma μΘ_univ : μΘ 𝓚        = 1 := by
  rw [μΘ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    setLIntegral_const, 𝕏              , sub_zero, ← 𝓌                  (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [show (1 / Real.pi) * Real.pi = 1 by field_simp [hpi], 𝕲                 ]

private instance instIsFiniteMeasure_μA : IsFiniteMeasure μA :=
  ⟨by rw [μA_univ]; exact 𝒱                    ⟩

private instance instIsProbabilityMeasure_μΘ : IsProbabilityMeasure μΘ :=
  ⟨μΘ_univ⟩

private instance instIsFiniteMeasure_μ : IsFiniteMeasure μ := by
  refine ⟨?_⟩
  rw [μ, Measure.map_apply continuous_Φ.measurable MeasurableSet.univ, 𝕊                ,
    ← 𝕁                 , Measure.prod_prod, μA_univ, μΘ_univ, mul_one]
  exact 𝒱                    

private lemma μA_compl_Icc : μA (Set.Icc (1 / 4 : ℝ) 1)ᶜ = 0 := by
  rw [μA, withDensity_apply _ measurableSet_Icc.compl,
    Measure.restrict_restrict measurableSet_Icc.compl, 𝔉                   ,
    Measure.restrict_empty, lintegral_zero_measure]

private lemma μΘ_compl_Icc : μΘ (Set.Icc (0 : ℝ) Real.pi)ᶜ = 0 := by
  rw [μΘ, withDensity_apply _ measurableSet_Icc.compl,
    Measure.restrict_restrict measurableSet_Icc.compl, 𝔉                   ,
    Measure.restrict_empty, lintegral_zero_measure]

private lemma μ_compl_Icc : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [μ, Measure.map_apply continuous_Φ.measurable measurableSet_Icc.compl]
  have hsub : Φ ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ ⊆
      ((Set.Icc (1 / 4 : ℝ) 1)ᶜ ×ˢ 𝓚       ) ∪ (𝓚        ×ˢ (Set.Icc (0 : ℝ) Real.pi)ᶜ) := by
    rintro ⟨a, θ⟩ hmem
    by_contra hnot
    simp only [𝕚            , Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, and_true, true_and,
      not_or, not_not] at hnot
    rcases hnot with ⟨ha, _hθ⟩
    have hcos1 : -1 ≤ 𝒦        θ := 𝓆                   θ
    have hcos2 : 𝒦        θ ≤ 1 := 𝓅               θ
    have hΦ0 : 0 ≤ Φ (a, θ) := by dsimp [Φ]; nlinarith [ha.1]
    have hΦ1 : Φ (a, θ) ≤ 1 := by dsimp [Φ]; nlinarith [ha.1, ha.2]
    exact hmem ⟨hΦ0, hΦ1⟩
  have h1 : (μA.prod μΘ) ((Set.Icc (1 / 4 : ℝ) 1)ᶜ ×ˢ 𝓚       ) = 0 := by
    rw [Measure.prod_prod, μA_compl_Icc, zero_mul]
  have h2 : (μA.prod μΘ) (𝓚        ×ˢ (Set.Icc (0 : ℝ) Real.pi)ᶜ) = 0 := by
    rw [Measure.prod_prod, μΘ_compl_Icc, mul_zero]
  exact measure_mono_null hsub (measure_union_null h1 h2)

private lemma μ_Icc_zero_one : μ (Set.Icc (0 : ℝ) 1) = 𝒢              (1 / 2) := by
  have huniv : μ 𝓚        = 𝒢              (1 / 2) := by
    rw [μ, Measure.map_apply continuous_Φ.measurable MeasurableSet.univ, 𝕊                ,
      ← 𝕁                 , Measure.prod_prod, μA_univ, μΘ_univ, mul_one]
  have hadd := measure_add_measure_compl (μ := μ) (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
  rw [μ_compl_Icc, add_zero, huniv] at hadd
  exact hadd

private lemma integral_μA_eq (g : ℝ → ℝ) :
    ∫ a, g a ∂μA = ∫ a in (1 / 4 : ℝ)..1, g a * w a := by
  rw [μA, integral_withDensity_eq_integral_toReal_smul
    (measurable_w.ennreal_ofReal) (ae_of_all _ fun _ => 𝒱                    ),
    𝒹                                         , ← intervalIntegral.integral_of_le (by norm_num)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with a ha
  rw [𝓩              (by norm_num : (1 / 4 : ℝ) ≤ 1)] at ha
  rw [𝓍                     (w_nonneg (by linarith [ha.1])), smul_eq_mul, mul_comm]

private lemma integral_μΘ_eq (h : ℝ → ℝ) :
    ∫ θ, h θ ∂μΘ = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, h θ := by
  rw [μΘ, integral_withDensity_eq_integral_toReal_smul
    measurable_const (ae_of_all _ fun _ => 𝒱                    ),
    𝒹                                         , ← intervalIntegral.integral_of_le 𝒲.le          ,
    𝓍                     (by positivity)]
  simp only [smul_eq_mul, intervalIntegral.integral_const_mul]

private lemma μΘ_Icc_eq {u v : ℝ} (h0 : 0 ≤ u) (hpi : v ≤ Real.pi) :
    μΘ (Set.Icc u v) = 𝒢              ((v - u) / Real.pi) := by
  rw [μΘ, withDensity_apply _ measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,
    𝔗.mpr                 (𝓸                  h0 hpi),
    setLIntegral_const, 𝕏              , ← 𝓌                  (by positivity)]
  congr 1
  ring

/- ### Section 3: CDF of `μ` on `[0, 1/4]` -/

private lemma cos_ge_iff_le_arccos {u θ : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    u ≤ 𝒦        θ ↔ θ ≤ 𝒩           u := by
  constructor
  · intro h
    have h1 := 𝔇                     h
    rwa [𝔅               hθ.1 hθ.2] at h1
  · intro h
    have h1 := 𝔬.antitoneOn                    
      hθ ⟨𝓵                  u, 𝔔                 u⟩ h
    rwa [𝓥               hu.1 hu.2] at h1

private lemma cos_le_iff_arccos_le {u θ : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    𝒦        θ ≤ u ↔ 𝒩           u ≤ θ := by
  constructor
  · intro h
    have h1 := 𝔇                     h
    rwa [𝔅               hθ.1 hθ.2] at h1
  · intro h
    have h1 := 𝔬.antitoneOn                    
      ⟨𝓵                  u, 𝔔                 u⟩ hθ h
    rwa [𝓥               hu.1 hu.2] at h1

private lemma μ_Icc_zero_t {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    (μ (Set.Icc (0 : ℝ) t)).toReal =
      ∫ a in (1 / 4 : ℝ)..1, (𝒩           (1 - 2 * t / a) / Real.pi) * w a := by
  have hmap : μ (Set.Icc (0 : ℝ) t) =
      ∫⁻ a, μΘ (Prod.mk a ⁻¹' (Φ ⁻¹' Set.Icc (0 : ℝ) t)) ∂μA := by
    rw [μ, Measure.map_apply continuous_Φ.measurable measurableSet_Icc,
      Measure.prod_apply (measurableSet_Icc.preimage continuous_Φ.measurable)]
  have hslice : ∀ᵐ a ∂μA,
      μΘ (Prod.mk a ⁻¹' (Φ ⁻¹' Set.Icc (0 : ℝ) t)) =
        𝒢              (𝒩           (1 - 2 * t / a) / Real.pi) := by
    have hae : ∀ᵐ a ∂μA, a ∈ Set.Icc (1 / 4 : ℝ) 1 := by
      rw [ae_iff]; exact μA_compl_Icc
    filter_upwards [hae] with a ha
    have ha_pos : 0 < a := by linarith [ha.1]
    have hu : 1 - 2 * t / a ∈ Set.Icc (-1 : ℝ) 1 := by
      have hdiv_nonneg : 0 ≤ 2 * t / a := div_nonneg (by linarith [ht.1]) ha_pos.le
      have hdiv_le : 2 * t / a ≤ 2 := by
        rw [div_le_iff₀ ha_pos]; linarith [ht.2, ha.1]
      exact ⟨by linarith, by linarith⟩
    have hae_set : (Prod.mk a ⁻¹' (Φ ⁻¹' Set.Icc (0 : ℝ) t)) =ᵐ[μΘ]
        Set.Icc (0 : ℝ) (𝒩           (1 - 2 * t / a)) := by
      have hθae : ∀ᵐ θ ∂μΘ, θ ∈ Set.Icc (0 : ℝ) Real.pi := by
        rw [ae_iff]; exact μΘ_compl_Icc
      filter_upwards [hθae] with θ hθ
      apply propext
      change (0 ≤ (a / 2) * (1 - 𝒦        θ) ∧ (a / 2) * (1 - 𝒦        θ) ≤ t) ↔
        (0 ≤ θ ∧ θ ≤ 𝒩           (1 - 2 * t / a))
      have h0 : 0 ≤ (a / 2) * (1 - 𝒦        θ) := by
        nlinarith [𝓅               θ, ha_pos]
      have hle : (a / 2) * (1 - 𝒦        θ) ≤ t ↔ 1 - 2 * t / a ≤ 𝒦        θ := by
        have : (a / 2) * (1 - 𝒦        θ) ≤ t ↔ 1 - 𝒦        θ ≤ 2 * t / a := by
          rw [le_div_iff₀ ha_pos]; constructor <;> intro h <;> linarith
        rw [this]; constructor <;> intro h <;> linarith
      rw [hle, cos_ge_iff_le_arccos hu hθ]
      exact ⟨fun h => ⟨hθ.1, h.2⟩, fun h => ⟨h0, h.2⟩⟩
    rw [measure_congr hae_set, μΘ_Icc_eq le_rfl (𝔔                 _),
      sub_zero]
  have hcont : ContinuousOn (fun a => (𝒩           (1 - 2 * t / a) / Real.pi) * w a)
      (Set.Icc (1 / 4 : ℝ) 1) := by
    refine ContinuousOn.mul ?_ continuousOn_w
    refine ContinuousOn.div_const ?_ Real.pi
    exact 𝓊.comp_continuousOn                     
      (continuousOn_const.sub (continuousOn_const.div continuousOn_id fun a ha => by linarith [ha.1]))
  have hint : Integrable (fun a => 𝒩           (1 - 2 * t / a) / Real.pi) μA := by
    rw [μA, integrable_withDensity_iff_integrable_smul₀' (measurable_w.ennreal_ofReal.aemeasurable)
      (ae_of_all _ fun _ => 𝒱                    )]
    have heq : (fun a => (𝒢              (w a)).toReal • (𝒩           (1 - 2 * t / a) / Real.pi)) =ᵐ[volume.restrict (Set.Icc (1 / 4 : ℝ) 1)]
        (fun a => (𝒩           (1 - 2 * t / a) / Real.pi) * w a) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
      rw [𝓍                     (w_nonneg (by linarith [ha.1])), smul_eq_mul, mul_comm]
    exact (hcont.integrableOn_compact isCompact_Icc).congr heq.symm
  have hnonneg : 0 ≤ᵐ[μA] fun a => 𝒩           (1 - 2 * t / a) / Real.pi :=
    ae_of_all _ fun a => div_nonneg (𝓵                  _) 𝒲.le          
  rw [hmap, lintegral_congr_ae hslice,
    ← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    𝓍                     (integral_nonneg_of_ae hnonneg), integral_μA_eq]

private lemma μ_Icc_zero_zero : (μ (Set.Icc (0 : ℝ) 0)).toReal = 0 := by
  rw [μ_Icc_zero_t ⟨le_rfl, by norm_num⟩]
  simp [ė              ]

private lemma μ_cdf_slope {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ 1 / 4) :
    (t₂ - t₁) / (2 * Real.pi) ≤ (μ (Set.Icc (0 : ℝ) t₂)).toReal - (μ (Set.Icc (0 : ℝ) t₁)).toReal := by
  rw [μ_Icc_zero_t ⟨le_trans h0 h12, h2⟩, μ_Icc_zero_t ⟨h0, le_trans h12 h2⟩]
  have hcont (t : ℝ) : ContinuousOn (fun a => (𝒩           (1 - 2 * t / a) / Real.pi) * w a)
      (Set.Icc (1 / 4 : ℝ) 1) := by
    refine ContinuousOn.mul ?_ continuousOn_w
    refine ContinuousOn.div_const ?_ Real.pi
    exact 𝓊.comp_continuousOn                     
      (continuousOn_const.sub (continuousOn_const.div continuousOn_id fun a ha => by linarith [ha.1]))
  rw [← intervalIntegral.integral_sub
    ((hcont t₂).intervalIntegrable_of_Icc (by norm_num))
    ((hcont t₁).intervalIntegrable_of_Icc (by norm_num))]
  have hpt : ∀ a ∈ Set.Icc (1 / 4 : ℝ) 1,
      ((2 * (t₂ - t₁)) / Real.pi) * w a ≤
        (𝒩           (1 - 2 * t₂ / a) / Real.pi) * w a -
          (𝒩           (1 - 2 * t₁ / a) / Real.pi) * w a := by
    intro a ha
    have ha_pos : 0 < a := by linarith [ha.1]
    set u₁ := 1 - 2 * t₁ / a
    set u₂ := 1 - 2 * t₂ / a
    have hu₁ : u₁ ∈ Set.Icc (-1 : ℝ) 1 := by
      have : 0 ≤ 2 * t₁ / a := div_nonneg (by linarith) ha_pos.le
      have : 2 * t₁ / a ≤ 2 := by rw [div_le_iff₀ ha_pos]; linarith [ha.1]
      exact ⟨by dsimp [u₁]; linarith, by dsimp [u₁]; linarith⟩
    have hu₂ : u₂ ∈ Set.Icc (-1 : ℝ) 1 := by
      have : 0 ≤ 2 * t₂ / a := div_nonneg (by linarith) ha_pos.le
      have : 2 * t₂ / a ≤ 2 := by rw [div_le_iff₀ ha_pos]; linarith [ha.1]
      exact ⟨by dsimp [u₂]; linarith, by dsimp [u₂]; linarith⟩
    have hu_le : u₂ ≤ u₁ := by
      dsimp [u₁, u₂]
      have : 2 * t₁ / a ≤ 2 * t₂ / a := div_le_div_of_nonneg_right (by linarith) ha_pos.le
      linarith
    have harc_le : 𝒩           u₁ ≤ 𝒩           u₂ := 𝔇                     hu_le
    have hlip : u₁ - u₂ ≤ 𝒩           u₂ - 𝒩           u₁ := by
      have hcos : |𝒦        (𝒩           u₁) - 𝒦        (𝒩           u₂)| ≤
          |𝒩           u₁ - 𝒩           u₂| := by
        simpa [𝓈           ] using Ċ.dist_le_mul                      (𝒩           u₁) (𝒩           u₂)
      rw [𝓥               hu₁.1 hu₁.2, 𝓥               hu₂.1 hu₂.2,
        abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at hcos
      linarith
    have hdiff : 2 * (t₂ - t₁) ≤ u₁ - u₂ := by
      have heq : u₁ - u₂ = (2 * (t₂ - t₁)) / a := by dsimp [u₁, u₂]; ring
      rw [heq, le_div_iff₀ ha_pos]
      nlinarith [ha.2]
    have hstep : 2 * (t₂ - t₁) / Real.pi ≤
        𝒩           u₂ / Real.pi - 𝒩           u₁ / Real.pi := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (le_trans hdiff hlip) 𝒲.le          
    have hw_nn : 0 ≤ w a := w_nonneg ha_pos.le
    have := mul_le_mul_of_nonneg_right hstep hw_nn
    linarith
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 4 : ℝ) ≤ 1)
    ((continuousOn_const.mul continuousOn_w).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
    (((hcont t₂).sub (hcont t₁)).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
    hpt
  simp only [Pi.mul_apply, Pi.sub_apply] at hmono
  rw [intervalIntegral.integral_const_mul, integral_w] at hmono
  have hbound : (t₂ - t₁) / (2 * Real.pi) ≤ (2 * (t₂ - t₁) / Real.pi) * (1 / 2) := by
    have hnn : 0 ≤ t₂ - t₁ := by linarith
    have hpi : 0 < Real.pi := 𝒲          
    rw [show (2 * (t₂ - t₁) / Real.pi) * (1 / 2) = (t₂ - t₁) / Real.pi by ring]
    rw [div_le_div_iff₀ (by positivity) hpi]
    nlinarith
  exact le_trans hbound hmono

private lemma μ_Icc_zero_quarter_pos : 0 < (μ (Set.Icc (0 : ℝ) (1 / 4))).toReal := by
  have h := μ_cdf_slope (t₁ := 0) (t₂ := 1 / 4) le_rfl (by norm_num) le_rfl
  rw [μ_Icc_zero_zero, sub_zero, sub_zero] at h
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) / (2 * Real.pi) := by positivity
  linarith

private lemma μ_cdf_continuousOn :
    ContinuousOn (fun t : ℝ => (μ (Set.Icc (0 : ℝ) t)).toReal) (Set.Icc (0 : ℝ) (1 / 4)) := by
  have hcont_int : ContinuousOn
      (fun t : ℝ => ∫ a in (1 / 4 : ℝ)..1, (𝒩           (1 - 2 * t / a) / Real.pi) * w a)
      (Set.Icc (0 : ℝ) (1 / 4)) := by
    intro t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hcont2 : ContinuousOn
        (fun p : ℝ × ℝ => (𝒩           (1 - 2 * p.1 / p.2) / Real.pi) * w p.2)
        (Set.Icc (0 : ℝ) (1 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) 1) := by
      refine ContinuousOn.mul ?_ (continuousOn_w.comp continuousOn_snd fun _ hp => hp.2)
      refine ContinuousOn.div_const ?_ Real.pi
      exact 𝓊.comp_continuousOn                     
        (continuousOn_const.sub ((continuousOn_const.mul continuousOn_fst).div continuousOn_snd
          fun p hp => by linarith [hp.2.1]))
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont2
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (by linarith)
    refine ⟨δ, hδ_pos, fun t ht hdist => ?_⟩
    have hcont_t (s : ℝ) : ContinuousOn (fun a => (𝒩           (1 - 2 * s / a) / Real.pi) * w a)
        (Set.Icc (1 / 4 : ℝ) 1) := by
      refine ContinuousOn.mul ?_ continuousOn_w
      refine ContinuousOn.div_const ?_ Real.pi
      exact 𝓊.comp_continuousOn                     
        (continuousOn_const.sub (continuousOn_const.div continuousOn_id fun a ha => by linarith [ha.1]))
    rw [𝓈           , ← intervalIntegral.integral_sub
      ((hcont_t t).intervalIntegrable_of_Icc (by norm_num))
      ((hcont_t t₀).intervalIntegrable_of_Icc (by norm_num))]
    calc |∫ a in (1 / 4 : ℝ)..1, ((𝒩           (1 - 2 * t / a) / Real.pi) * w a -
            (𝒩           (1 - 2 * t₀ / a) / Real.pi) * w a)|
        ≤ ∫ a in (1 / 4 : ℝ)..1, |(𝒩           (1 - 2 * t / a) / Real.pi) * w a -
            (𝒩           (1 - 2 * t₀ / a) / Real.pi) * w a| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _a in (1 / 4 : ℝ)..1, (ε / 2) := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            (((hcont_t t).sub (hcont_t t₀)).abs.intervalIntegrable_of_Icc (by norm_num))
            (continuousOn_const.intervalIntegrable_of_Icc (by norm_num)) fun a ha => ?_
          have hpair : dist (t, a) (t₀, a) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact hdist
          have hlt := hδ (t, a) ⟨ht, ha⟩ (t₀, a) ⟨ht₀, ha⟩ hpair
          rw [𝓈           ] at hlt
          exact hlt.le
      _ = (3 / 4) * (ε / 2) := by rw [intervalIntegral.integral_const]; norm_num
      _ < ε := by linarith
  exact hcont_int.congr fun t ht => μ_Icc_zero_t ht

/- ### Section 4: Density of `μ` on `[1/4, 1]` via Tonelli -/

private lemma tendsto_setLIntegral_iUnion {s : ℕ → Set ℝ} (hmono : Monotone s)
    (hs : ∀ n, MeasurableSet (s n)) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Tendsto (fun n => ∫⁻ x in s n, f x ∂volume) atTop (𝓝 (∫⁻ x in ⋃ n, s n, f x ∂volume)) := by
  have h1 : (∫⁻ x in ⋃ n, s n, f x ∂volume) = ⨆ n, ∫⁻ x in s n, f x ∂volume := by
    rw [← lintegral_indicator (MeasurableSet.iUnion hs)]
    have heq : (⋃ n, s n).indicator f = fun x => ⨆ n, (s n).indicator f x := by
      ext x
      by_cases hx : x ∈ ⋃ n, s n
      · rw [𝒻                    hx]
        obtain ⟨k, hk⟩ := 𝓜.mp              hx
        apply le_antisymm
        · exact le_iSup_of_le k (by rw [𝒻                    hk])
        · exact iSup_le fun n => Set.indicator_le_self (s n) f x
      · rw [𝒶                       hx]
        symm
        exact iSup_eq_bot.mpr fun n => by
          rw [𝒶                       (fun hn => hx (𝓜.mpr              ⟨n, hn⟩))]
          rfl
    rw [heq, lintegral_iSup (fun n => hf.indicator (hs n))
      (fun m n hmn x => Set.indicator_le_indicator_of_subset (hmono hmn) (fun _ => zero_le) x)]
    congr 1; ext n
    exact lintegral_indicator (hs n) f
  rw [h1]
  exact tendsto_atTop_iSup fun m n hmn => lintegral_mono_set (hmono hmn)

private lemma lintegral_inv_sqrt_prod {x a : ℝ} (hx : 0 < x) (hxa : x < a) :
    ∫⁻ t in Set.Ioo x a, 𝒢              (1 / 𝒪         (t * (a - t))) =
      𝒢              (Real.pi - 𝒩           (1 - 2 * x / a)) := by
  have ha_pos : 0 < a := lt_trans hx hxa
  let b : ℕ → ℝ := fun n => a - (a - x) / ((n : ℝ) + 2)
  have hb_mono : Monotone b := by
    intro m n hmn
    dsimp [b]
    have hle : (a - x) / ((n : ℝ) + 2) ≤ (a - x) / ((m : ℝ) + 2) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast (by omega : m + 2 ≤ n + 2))
    linarith
  have hb_gt : ∀ n, x < b n := by
    intro n; dsimp [b]
    have hlt : (a - x) / ((n : ℝ) + 2) < a - x := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hb_lt : ∀ n, b n < a := by
    intro n; dsimp [b]; have : 0 < (a - x) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
    linarith
  have hb_tendsto : Tendsto b atTop (𝓝 a) := by
    have h0 : Tendsto (fun n : ℕ => (a - x) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [b] using tendsto_const_nhds.sub h0
  have hunion : (⋃ n : ℕ, Set.Ioc x (b n)) = Set.Ioo x a := by
    ext t; simp only [𝓜             , 𝓗          , 𝔴          ]
    constructor
    · rintro ⟨n, h1, h2⟩; exact ⟨h1, lt_of_le_of_lt h2 (hb_lt n)⟩
    · rintro ⟨h1, h2⟩
      have hev := hb_tendsto.eventually (Ioi_mem_nhds h2)
      obtain ⟨n, hn⟩ := hev.exists
      exact ⟨n, h1, hn.le⟩
  have hstep : ∀ n : ℕ,
      ∫⁻ t in Set.Ioc x (b n), 𝒢              (1 / 𝒪         (t * (a - t))) =
        𝒢              (𝒩           (1 - 2 * b n / a) - 𝒩           (1 - 2 * x / a)) := by
    intro n
    have hderiv : ∀ t ∈ 𝔳        x (b n),
        HasDerivAt (fun s => 𝒩           (1 - 2 * s / a)) (1 / 𝒪         (t * (a - t))) t := by
      intro t ht
      rw [𝓪              (hb_gt n).le] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hx ht.1
      have hta_pos : 0 < a - t := by linarith [ht.2, hb_lt n]
      have harg_ne1 : 1 - 2 * t / a ≠ 1 := by
        intro h; have : 2 * t / a = 0 := by linarith
        have : 2 * t = 0 := (div_eq_zero_iff.mp this).resolve_right ha_pos.ne'
        linarith
      have harg_nem1 : 1 - 2 * t / a ≠ -1 := by
        intro h; have : 2 * t / a = 2 := by linarith
        have : 2 * t = 2 * a := (div_eq_iff ha_pos.ne').mp this
        linarith
      have hlin : HasDerivAt (fun s => 1 - 2 * s / a) (-(2 / a)) t := by
        have h1 : HasDerivAt (fun s => 2 * s / a) (2 * 1 / a) t :=
          ((hasDerivAt_id t).const_mul 2).div_const a
        have h2 := h1.const_sub 1
        have heq : -(2 * 1 / a) = -(2 / a) := by ring
        rwa [heq] at h2
      have harc : HasDerivAt (𝒩           ∘ fun s => 1 - 2 * s / a)
          (-(1 / 𝒪         (1 - (1 - 2 * t / a) ^ 2)) * -(2 / a)) t :=
        (Ď                      harg_nem1 harg_ne1).comp t hlin
      have hval : -(1 / 𝒪         (1 - (1 - 2 * t / a) ^ 2)) * -(2 / a) =
          1 / 𝒪         (t * (a - t)) := by
        have hsq : 1 - (1 - 2 * t / a) ^ 2 = (2 / a) ^ 2 * (t * (a - t)) := by
          field_simp [ha_pos.ne']; ring
        rw [hsq, 𝕓             (by positivity), 𝕛            (by positivity)]
        have hrt_ne : 𝒪         (t * (a - t)) ≠ 0 := (𝓣.mpr             (mul_pos ht_pos hta_pos)).ne'
        field_simp [ha_pos.ne', hrt_ne]
      rw [hval] at harc
      exact harc
    have hcont : ContinuousOn (fun t => 1 / 𝒪         (t * (a - t))) (Set.Icc x (b n)) := by
      refine continuousOn_const.div ?_ fun t ht => ?_
      · exact 𝒯.comp_continuousOn                   
          (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      · have ht_pos : 0 < t := lt_of_lt_of_le hx ht.1
        have hta_pos : 0 < a - t := by linarith [ht.2, hb_lt n]
        exact (𝓣.mpr             (mul_pos ht_pos hta_pos)).ne'
    have hint : IntegrableOn (fun t => 1 / 𝒪         (t * (a - t))) (Set.Ioc x (b n)) volume :=
      (hcont.integrableOn_compact isCompact_Icc).mono_set 𝔀                      
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc x (b n))] (fun t => 1 / 𝒪         (t * (a - t))) :=
      ae_of_all _ fun _ => by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
      ← intervalIntegral.integral_of_le (hb_gt n).le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable_of_Icc (hb_gt n).le)]
  have hlim_lhs : Tendsto
      (fun n : ℕ => ∫⁻ t in Set.Ioc x (b n), 𝒢              (1 / 𝒪         (t * (a - t))))
      atTop (𝓝 (∫⁻ t in Set.Ioo x a, 𝒢              (1 / 𝒪         (t * (a - t))))) := by
    have hmono_set : Monotone (fun n : ℕ => Set.Ioc x (b n)) :=
      fun m n hmn => Set.Ioc_subset_Ioc_right (hb_mono hmn)
    rw [← hunion]
    have hmeas_f : Measurable (fun t => 𝒢              (1 / 𝒪         (t * (a - t)))) :=
      𝒸.comp                        
        (measurable_const.div (𝒯.measurable.comp                   
          (measurable_id.mul (measurable_const.sub measurable_id))))
    exact tendsto_setLIntegral_iUnion hmono_set (fun _ => measurableSet_Ioc) hmeas_f
  have hlim_rhs : Tendsto
      (fun n : ℕ => 𝒢              (𝒩           (1 - 2 * b n / a) - 𝒩           (1 - 2 * x / a)))
      atTop (𝓝 (𝒢              (Real.pi - 𝒩           (1 - 2 * x / a)))) := by
    refine 𝔟.continuousAt.tendsto.comp                         ?_
    have h1 : Tendsto (fun n : ℕ => 1 - 2 * b n / a) atTop (𝓝 (-1 : ℝ)) := by
      have h := (hb_tendsto.const_mul 2).div_const a
      have h' := tendsto_const_nhds (x := (1 : ℝ)).sub h
      convert h' using 1
      field_simp [ha_pos.ne']; ring
    have h2 := (𝓊.continuousAt.tendsto.comp                      h1).sub_const
      (𝒩           (1 - 2 * x / a))
    rwa [Ę                  ] at h2
  simp_rw [hstep] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma lintegral_inv_a_rpow_sqrt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∫⁻ a in Set.Ioc t 1, 𝒢              (1 / (a ^ ((3 : ℝ) / 2) * 𝒪         (a - t))) =
      𝒢              (2 * 𝒪         (1 - t) / t) := by
  let c : ℕ → ℝ := fun n => t + (1 - t) / ((n : ℝ) + 2)
  have hc_anti : Antitone c := by
    intro m n hmn
    dsimp [c]
    have hle : (1 - t) / ((n : ℝ) + 2) ≤ (1 - t) / ((m : ℝ) + 2) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity)
        (by exact_mod_cast (by omega : m + 2 ≤ n + 2))
    linarith
  have hc_gt : ∀ n, t < c n := by
    intro n; dsimp [c]; have : 0 < (1 - t) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
    linarith
  have hc_lt : ∀ n, c n < 1 := by
    intro n; dsimp [c]
    have hlt : (1 - t) / ((n : ℝ) + 2) < 1 - t := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hc_tendsto : Tendsto c atTop (𝓝 t) := by
    have h0 : Tendsto (fun n : ℕ => (1 - t) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [c] using tendsto_const_nhds.add h0
  have hunion : (⋃ n : ℕ, Set.Ioc (c n) 1) = Set.Ioc t 1 := by
    ext a; simp only [𝓜             , 𝓗          ]
    constructor
    · rintro ⟨n, h1, h2⟩; exact ⟨lt_trans (hc_gt n) h1, h2⟩
    · rintro ⟨h1, h2⟩
      have hev := hc_tendsto.eventually (Iio_mem_nhds h1)
      obtain ⟨n, hn⟩ := hev.exists
      exact ⟨n, hn, h2⟩
  have hstep : ∀ n : ℕ,
      ∫⁻ a in Set.Ioc (c n) 1, 𝒢              (1 / (a ^ ((3 : ℝ) / 2) * 𝒪         (a - t))) =
        𝒢              (2 * 𝒪         (1 - t) / t - 2 * 𝒪         (1 - t / c n) / t) := by
    intro n
    have hderiv : ∀ a ∈ 𝔳        (c n) 1,
        HasDerivAt (fun s => 2 * 𝒪         (1 - t / s) / t)
          (1 / (a ^ ((3 : ℝ) / 2) * 𝒪         (a - t))) a := by
      intro a ha
      rw [𝓪              (hc_lt n).le] at ha
      have ha_pos : 0 < a := lt_of_lt_of_le (lt_trans ht0 (hc_gt n)) ha.1
      have hat_pos : 0 < a - t := by linarith [hc_gt n, ha.1]
      have hsub_pos : 0 < 1 - t / a := by
        rw [sub_pos, div_lt_one ha_pos]; linarith
      have hdiv : HasDerivAt (fun s => 1 - t / s) (t / a ^ 2) a := by
        have hinv : HasDerivAt (fun s => s⁻¹) (-(a ^ 2)⁻¹) a := hasDerivAt_inv ha_pos.ne'
        have hsub : HasDerivAt (fun s => 1 - t * s⁻¹) (-(t * -(a ^ 2)⁻¹)) a :=
          (hinv.const_mul t).const_sub 1
        have hfun : (fun s => 1 - t * s⁻¹) = (fun s => 1 - t / s) := by
          ext s; rw [div_eq_mul_inv]
        have hval : -(t * -(a ^ 2)⁻¹) = t / a ^ 2 := by ring
        rwa [hfun, hval] at hsub
      have hsqrt := hdiv.sqrt hsub_pos.ne'
      have hfull := (hsqrt.const_mul 2).div_const t
      have hval : 2 * (t / a ^ 2 / (2 * 𝒪         (1 - t / a))) / t =
          1 / (a ^ ((3 : ℝ) / 2) * 𝒪         (a - t)) := by
        have hsq : 1 - t / a = (a - t) / a := by field_simp [ha_pos.ne']
        rw [hsq, 𝕔             hat_pos.le]
        have hpow : a ^ ((3 : ℝ) / 2) = a * 𝒪         a := by
          rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, 𝓻             ha_pos, 𝔎            ,
            𝔓                ]
        rw [hpow]
        have hra : 𝒪         a ≠ 0 := (𝓣.mpr             ha_pos).ne'
        have hrat : 𝒪         (a - t) ≠ 0 := (𝓣.mpr             hat_pos).ne'
        have hsa : 𝒪         a ^ 2 = a := 𝔁            ha_pos.le
        field_simp [ht0.ne', ha_pos.ne', hra, hrat]
        nlinarith [hsa]
      rwa [hval] at hfull
    have hcont : ContinuousOn (fun a => 1 / (a ^ ((3 : ℝ) / 2) * 𝒪         (a - t)))
        (Set.Icc (c n) 1) := by
      refine continuousOn_const.div (ContinuousOn.mul ?_ ?_) fun a ha => ?_
      · exact ContinuousOn.rpow_const continuousOn_id fun a ha =>
          Or.inl (lt_of_lt_of_le (lt_trans ht0 (hc_gt n)) ha.1).ne'
      · exact 𝒯.comp_continuousOn                    (continuousOn_id.sub continuousOn_const)
      · have ha_pos : 0 < a := lt_of_lt_of_le (lt_trans ht0 (hc_gt n)) ha.1
        have hat_pos : 0 < a - t := by linarith [hc_gt n, ha.1]
        positivity
    have hint : IntegrableOn (fun a => 1 / (a ^ ((3 : ℝ) / 2) * 𝒪         (a - t)))
        (Set.Ioc (c n) 1) volume :=
      (hcont.integrableOn_compact isCompact_Icc).mono_set 𝔀                      
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (c n) 1)]
        (fun a => 1 / (a ^ ((3 : ℝ) / 2) * 𝒪         (a - t))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      have ha_pos : 0 < a := lt_trans (lt_trans ht0 (hc_gt n)) ha.1
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
      ← intervalIntegral.integral_of_le (hc_lt n).le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable_of_Icc (hc_lt n).le)]
    simp
  have hlim_lhs : Tendsto
      (fun n : ℕ => ∫⁻ a in Set.Ioc (c n) 1,
        𝒢              (1 / (a ^ ((3 : ℝ) / 2) * 𝒪         (a - t))))
      atTop (𝓝 (∫⁻ a in Set.Ioc t 1,
        𝒢              (1 / (a ^ ((3 : ℝ) / 2) * 𝒪         (a - t))))) := by
    have hmono_set : Monotone (fun n : ℕ => Set.Ioc (c n) 1) :=
      fun m n hmn => Set.Ioc_subset_Ioc_left (hc_anti hmn)
    rw [← hunion]
    have hmeas_f : Measurable (fun a => 𝒢              (1 / (a ^ ((3 : ℝ) / 2) * 𝒪         (a - t)))) :=
      𝒸.comp                        
        (measurable_const.div ((measurable_id.pow_const _).mul
          (𝒯.measurable.comp                    (measurable_id.sub measurable_const))))
    exact tendsto_setLIntegral_iUnion hmono_set (fun _ => measurableSet_Ioc) hmeas_f
  have hlim_rhs : Tendsto
      (fun n : ℕ => 𝒢              (2 * 𝒪         (1 - t) / t - 2 * 𝒪         (1 - t / c n) / t))
      atTop (𝓝 (𝒢              (2 * 𝒪         (1 - t) / t))) := by
    refine 𝔟.continuousAt.tendsto.comp                         ?_
    have h1 : Tendsto (fun n : ℕ => 1 - t / c n) atTop (𝓝 (0 : ℝ)) := by
      have hdiv : Tendsto (fun n : ℕ => t / c n) atTop (𝓝 (t / t)) :=
        tendsto_const_nhds.div hc_tendsto ht0.ne'
      rw [div_self ht0.ne'] at hdiv
      simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hdiv
    have h2 : Tendsto (fun n : ℕ => 2 * 𝒪         (1 - t / c n) / t) atTop (𝓝 0) := by
      have hsq := 𝒯.continuousAt.tendsto.comp                    h1
      rw [𝖒             ] at hsq
      simpa using (hsq.const_mul 2).div_const t
    simpa using tendsto_const_nhds.sub h2
  simp_rw [hstep] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private noncomputable def νRight : Measure ℝ :=
  (volume.restrict (Set.Icc (1 / 4 : ℝ) 1)).withDensity (fun t => 𝒢              (ρRight t))

private lemma measurable_ρRight : Measurable ρRight := by
  unfold ρRight
  exact (𝒯.measurable.comp                    (measurable_const.sub measurable_id)).div
    (measurable_const.mul (measurable_id.pow_const _))

private lemma continuousOn_ρRight : ContinuousOn ρRight (Set.Icc (1 / 4 : ℝ) 1) := by
  unfold ρRight
  refine ContinuousOn.div ?_ (continuousOn_const.mul ?_) fun t ht => ?_
  · exact 𝒯.comp_continuousOn                    (continuousOn_const.sub continuousOn_id)
  · exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1])
  · have ht_pos : 0 < t := by linarith [ht.1]
    positivity

private lemma μ_Icc_x_one {x : ℝ} (hx : x ∈ Set.Icc (1 / 4 : ℝ) 1) :
    μ (Set.Icc x 1) = νRight (Set.Icc x 1) := by
  have hx_pos : 0 < x := by linarith [hx.1]
  have hLHS : μ (Set.Icc x 1) =
      ∫⁻ a in Set.Ioo x 1,
        𝒢              (((Real.pi - 𝒩           (1 - 2 * x / a)) / Real.pi) * w a) := by
    rw [μ, Measure.map_apply continuous_Φ.measurable measurableSet_Icc,
      Measure.prod_apply (measurableSet_Icc.preimage continuous_Φ.measurable)]
    have hslice : ∀ᵐ a ∂μA,
        μΘ (Prod.mk a ⁻¹' (Φ ⁻¹' Set.Icc x 1)) =
          (Set.Ioo x 1).indicator
            (fun a => 𝒢              ((Real.pi - 𝒩           (1 - 2 * x / a)) / Real.pi)) a := by
      have hae1 : ∀ᵐ a ∂μA, a ∈ Set.Icc (1 / 4 : ℝ) 1 := by rw [ae_iff]; exact μA_compl_Icc
      have hsing_x : μA {x} = 0 := by
        rw [μA, withDensity_apply _ (measurableSet_singleton x),
          Measure.restrict_restrict (measurableSet_singleton x)]
        exact setLIntegral_measure_zero _ _ (measure_mono_null 𝓑                     𝓏                    )
      have hsing_1 : μA {1} = 0 := by
        rw [μA, withDensity_apply _ (measurableSet_singleton 1),
          Measure.restrict_restrict (measurableSet_singleton 1)]
        exact setLIntegral_measure_zero _ _ (measure_mono_null 𝓑                     𝓏                    )
      have hae_ne : ∀ᵐ a ∂μA, a ≠ x ∧ a ≠ 1 := by
        rw [ae_iff]
        have hsub : {a : ℝ | ¬ (a ≠ x ∧ a ≠ 1)} ⊆ {x} ∪ {1} := by
          intro a ha; simp only [𝒰                , not_and_or, not_not] at ha; exact ha
        exact measure_mono_null hsub (measure_union_null hsing_x hsing_1)
      filter_upwards [hae1, hae_ne] with a ha ⟨hax, ha1⟩
      by_cases hxa : x < a
      · have ha_oo : a ∈ Set.Ioo x 1 := ⟨hxa, lt_of_le_of_ne ha.2 ha1⟩
        rw [𝒻                    ha_oo]
        have ha_pos : 0 < a := lt_trans hx_pos hxa
        have hu : 1 - 2 * x / a ∈ Set.Icc (-1 : ℝ) 1 := by
          have h1 : 0 ≤ 2 * x / a := by positivity
          have h2 : 2 * x / a ≤ 2 := by rw [div_le_iff₀ ha_pos]; linarith
          exact ⟨by linarith, by linarith⟩
        have hae_set : (Prod.mk a ⁻¹' (Φ ⁻¹' Set.Icc x 1)) =ᵐ[μΘ]
            Set.Icc (𝒩           (1 - 2 * x / a)) Real.pi := by
          have hθae : ∀ᵐ θ ∂μΘ, θ ∈ Set.Icc (0 : ℝ) Real.pi := by rw [ae_iff]; exact μΘ_compl_Icc
          filter_upwards [hθae] with θ hθ
          apply propext
          change (x ≤ (a / 2) * (1 - 𝒦        θ) ∧ (a / 2) * (1 - 𝒦        θ) ≤ 1) ↔
            (𝒩           (1 - 2 * x / a) ≤ θ ∧ θ ≤ Real.pi)
          have hle1 : (a / 2) * (1 - 𝒦        θ) ≤ 1 := by
            nlinarith [𝓆                   θ, 𝓅               θ, ha.1, ha.2]
          have hge : x ≤ (a / 2) * (1 - 𝒦        θ) ↔ 𝒦        θ ≤ 1 - 2 * x / a := by
            have : x ≤ (a / 2) * (1 - 𝒦        θ) ↔ 2 * x / a ≤ 1 - 𝒦        θ := by
              rw [div_le_iff₀ ha_pos]; constructor <;> intro h <;> linarith
            rw [this]; constructor <;> intro h <;> linarith
          rw [hge, cos_le_iff_arccos_le hu hθ]
          exact ⟨fun h => ⟨h.1, hθ.2⟩, fun h => ⟨h.1, hle1⟩⟩
        rw [measure_congr hae_set, μΘ_Icc_eq (𝓵                  _) le_rfl]
      · have hnot : a ∉ Set.Ioo x 1 := fun h => hxa h.1
        rw [𝒶                       hnot]
        have hlt : a < x := lt_of_le_of_ne (not_lt.mp hxa) hax
        have hempty : (Prod.mk a ⁻¹' (Φ ⁻¹' Set.Icc x 1)) = ∅ := by
          ext θ; simp only [𝓿               , 𝓛          , 𝓘                      , iff_false]
          rintro ⟨h1, _⟩
          have hle : Φ (a, θ) ≤ a := by
            dsimp [Φ]; nlinarith [𝓆                   θ, 𝓅               θ, ha.1]
          linarith
        rw [hempty, measure_empty]
    have hmeas_ind : Measurable ((Set.Ioo x 1).indicator
        (fun a => 𝒢              ((Real.pi - 𝒩           (1 - 2 * x / a)) / Real.pi))) :=
      (𝒸.comp                        
        ((measurable_const.sub (𝓊.measurable.comp                     
          (measurable_const.sub (measurable_const.div measurable_id)))).div_const _)).indicator
        measurableSet_Ioo
    rw [lintegral_congr_ae hslice, μA,
      lintegral_withDensity_eq_lintegral_mul _ measurable_w.ennreal_ofReal hmeas_ind]
    have hmul_ind :
        ((fun a => 𝒢              (w a)) *
          (Set.Ioo x 1).indicator (fun a => 𝒢              ((Real.pi - 𝒩           (1 - 2 * x / a)) / Real.pi))) =
        (Set.Ioo x 1).indicator (fun a =>
          𝒢              (((Real.pi - 𝒩           (1 - 2 * x / a)) / Real.pi) * w a)) := by
      ext a
      by_cases ha : a ∈ Set.Ioo x 1
      · simp only [Pi.mul_apply, 𝒻                    ha]
        rw [← 𝓌                  (w_nonneg (lt_trans hx_pos ha.1).le), mul_comm]
      · simp only [Pi.mul_apply, 𝒶                       ha, mul_zero]
    rw [hmul_ind, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      𝔗.mpr                 (Set.Ioo_subset_Icc_self.trans (𝓸                  hx.1 le_rfl))]
  have hRHS : νRight (Set.Icc x 1) =
      ∫⁻ t in Set.Ioo x 1, 𝒢              (ρRight t) := by
    rw [νRight, withDensity_apply _ measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc,
      𝔗.mpr                 (𝓸                  hx.1 le_rfl)]
    exact setLIntegral_congr Ioo_ae_eq_Icc.symm
  rw [hLHS, hRHS]
  let K : ℝ × ℝ → ℝ≥0∞ := fun p =>
    if x < p.1 ∧ p.1 < p.2 ∧ p.2 < 1 then
      𝒢              (1 / (4 * Real.pi * p.2 ^ ((3 : ℝ) / 2) * 𝒪         (p.1 * (p.2 - p.1))))
    else 0
  have hK_meas : Measurable K := by
    let S : Set (ℝ × ℝ) :=
      {p | x < p.1} ∩ ({p | p.1 < p.2} ∩ {p | p.2 < 1})
    have hS : MeasurableSet S :=
      (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_const))
    have hf : Measurable fun p : ℝ × ℝ =>
        𝒢              (1 / (4 * Real.pi * p.2 ^ ((3 : ℝ) / 2) * 𝒪         (p.1 * (p.2 - p.1)))) := by
      refine 𝒸.comp                         ?_
      refine measurable_const.div (Measurable.mul ?_ ?_)
      · exact measurable_const.mul (measurable_snd.pow_const _)
      · exact 𝒯.measurable.comp                   
          (measurable_fst.mul (measurable_snd.sub measurable_fst))
    have heq : K = S.indicator (fun p : ℝ × ℝ =>
        𝒢              (1 / (4 * Real.pi * p.2 ^ ((3 : ℝ) / 2) * 𝒪         (p.1 * (p.2 - p.1))))) := by
      ext ⟨t, a⟩; simp [K, S, Set.indicator]
    rw [heq]
    exact hf.indicator hS
  have htonelli : (∫⁻ a, ∫⁻ t, K (t, a) ∂volume ∂volume) = ∫⁻ t, ∫⁻ a, K (t, a) ∂volume ∂volume := by
    rw [← lintegral_prod_symm K hK_meas.aemeasurable, lintegral_prod K hK_meas.aemeasurable]
  have horder1 : (∫⁻ a, ∫⁻ t, K (t, a) ∂volume ∂volume) =
      ∫⁻ a in Set.Ioo x 1,
        𝒢              (((Real.pi - 𝒩           (1 - 2 * x / a)) / Real.pi) * w a) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun a => ?_
    by_cases ha : a ∈ Set.Ioo x 1
    · rw [𝒻                    ha]
      have ha_pos : 0 < a := lt_trans hx_pos ha.1
      have hinner : (fun t => K (t, a)) =
          (Set.Ioo x a).indicator (fun t =>
            𝒢              (w a / Real.pi) * 𝒢              (1 / 𝒪         (t * (a - t)))) := by
        ext t
        by_cases ht : t ∈ Set.Ioo x a
        · rw [𝒻                    ht]
          simp only [K, ht.1, ht.2, ha.2, and_self, ↓reduceIte]
          rw [← 𝓌                  (by dsimp [w]; positivity)]
          congr 1; dsimp [w]; ring
        · rw [𝒶                       ht]
          simp only [K, 𝔴          , not_and_or] at ht ⊢
          split_ifs with h
          · rcases ht with h1 | h2
            · exact absurd h.1 h1
            · exact absurd h.2.1 h2
          · rfl
      have hmeas_t : Measurable (fun t => 𝒢              (1 / 𝒪         (t * (a - t)))) :=
        𝒸.comp                        
          (measurable_const.div (𝒯.measurable.comp                   
            (measurable_id.mul (measurable_const.sub measurable_id))))
      rw [hinner, lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ hmeas_t,
        lintegral_inv_sqrt_prod hx_pos ha.1, ← 𝓌                  (by dsimp [w]; positivity)]
      congr 1; ring
    · rw [𝒶                       ha]
      have hzero : ∀ t, K (t, a) = 0 := by
        intro t; simp only [K, ite_eq_right_iff]
        rintro ⟨h1, h2, h3⟩
        exact absurd ⟨lt_trans h1 h2, h3⟩ ha
      simp [hzero]
  have horder2 : (∫⁻ t, ∫⁻ a, K (t, a) ∂volume ∂volume) =
      ∫⁻ t in Set.Ioo x 1, 𝒢              (ρRight t) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Set.Ioo x 1
    · rw [𝒻                    ht]
      have ht_pos : 0 < t := lt_trans hx_pos ht.1
      have hinner : (fun a => K (t, a)) =
          (Set.Ioo t 1).indicator (fun a =>
            𝒢              (1 / (4 * Real.pi * 𝒪         t)) *
              𝒢              (1 / (a ^ ((3 : ℝ) / 2) * 𝒪         (a - t)))) := by
        ext a
        by_cases ha : a ∈ Set.Ioo t 1
        · rw [𝒻                    ha]
          simp only [K, ht.1, ha.1, ha.2, and_self, ↓reduceIte]
          rw [← 𝓌                  (by positivity)]
          congr 1
          rw [𝕓             ht_pos.le]
          ring
        · rw [𝒶                       ha]
          simp only [K, 𝔴          , not_and_or] at ha ⊢
          split_ifs with h
          · rcases ha with h1 | h2
            · exact absurd h.2.1 h1
            · exact absurd h.2.2 h2
          · rfl
      have hIoo_eq_Ioc :
          ∫⁻ a in Set.Ioo t 1, 𝒢              (1 / (a ^ ((3 : ℝ) / 2) * 𝒪         (a - t))) =
          ∫⁻ a in Set.Ioc t 1, 𝒢              (1 / (a ^ ((3 : ℝ) / 2) * 𝒪         (a - t))) :=
        setLIntegral_congr Ioo_ae_eq_Ioc
      have hmeas_a : Measurable (fun a => 𝒢              (1 / (a ^ ((3 : ℝ) / 2) * 𝒪         (a - t)))) :=
        𝒸.comp                        
          (measurable_const.div ((measurable_id.pow_const _).mul
            (𝒯.measurable.comp                    (measurable_id.sub measurable_const))))
      rw [hinner, lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ hmeas_a,
        hIoo_eq_Ioc, lintegral_inv_a_rpow_sqrt ht_pos ht.2, ← 𝓌                  (by positivity)]
      congr 1
      dsimp [ρRight]
      have hpow : t ^ ((3 : ℝ) / 2) = t * 𝒪         t := by
        rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, 𝓻             ht_pos, 𝔎            ,
          𝔓                ]
      rw [hpow]
      have hrt : 𝒪         t ≠ 0 := (𝓣.mpr             ht_pos).ne'
      field_simp [Real.pi_ne_zero, ht_pos.ne', hrt]
      ring
    · rw [𝒶                       ht]
      have hzero : ∀ a, K (t, a) = 0 := by
        intro a; simp only [K, ite_eq_right_iff]
        rintro ⟨h1, h2, h3⟩
        exact absurd ⟨h1, lt_trans h2 h3⟩ ht
      simp [hzero]
  rw [← horder1, htonelli, horder2]

private lemma μ_singleton_right {x : ℝ} (hx : x ∈ Set.Icc (1 / 4 : ℝ) 1) :
    μ {x} = 0 := by
  have hx_pos : 0 < x := by linarith [hx.1]
  rw [μ, Measure.map_apply continuous_Φ.measurable (measurableSet_singleton x),
    Measure.prod_apply ((measurableSet_singleton x).preimage continuous_Φ.measurable)]
  have hzero : ∀ᵐ a ∂μA, μΘ (Prod.mk a ⁻¹' (Φ ⁻¹' {x})) = 0 := by
    have hae : ∀ᵐ a ∂μA, a ∈ Set.Icc (1 / 4 : ℝ) 1 := by rw [ae_iff]; exact μA_compl_Icc
    filter_upwards [hae] with a ha
    have ha_pos : 0 < a := by linarith [ha.1]
    by_cases hxa : x ≤ a
    · have hu : 1 - 2 * x / a ∈ Set.Icc (-1 : ℝ) 1 := by
        have h1 : 0 ≤ 2 * x / a := by positivity
        have h2 : 2 * x / a ≤ 2 := by rw [div_le_iff₀ ha_pos]; linarith
        exact ⟨by linarith, by linarith⟩
      have hsub : (Prod.mk a ⁻¹' (Φ ⁻¹' {x})) ∩ Set.Icc (0 : ℝ) Real.pi ⊆
          {𝒩           (1 - 2 * x / a)} := by
        rintro θ ⟨hΦ, hθ⟩
        simp only [𝓿               , 𝓁                    , Φ] at hΦ ⊢
        have hcos : 𝒦        θ = 1 - 2 * x / a := by
          have : a * (1 - 𝒦        θ) = 2 * x := by linarith
          field_simp [ha_pos.ne']; linarith
        rw [← hcos, 𝔅               hθ.1 hθ.2]
      have hsing : μΘ {𝒩           (1 - 2 * x / a)} = 0 := by
        rw [μΘ, withDensity_apply _ (measurableSet_singleton _),
          Measure.restrict_restrict (measurableSet_singleton _)]
        exact setLIntegral_measure_zero _ _ (measure_mono_null 𝓑                     𝓏                    )
      have hae_le : μΘ (Prod.mk a ⁻¹' (Φ ⁻¹' {x})) ≤ μΘ {𝒩           (1 - 2 * x / a)} := by
        calc μΘ (Prod.mk a ⁻¹' (Φ ⁻¹' {x}))
            ≤ μΘ (((Prod.mk a ⁻¹' (Φ ⁻¹' {x})) ∩ Set.Icc (0 : ℝ) Real.pi) ∪
                (Set.Icc (0 : ℝ) Real.pi)ᶜ) :=
              measure_mono (fun θ hθ => by
                by_cases h : θ ∈ Set.Icc (0 : ℝ) Real.pi
                · exact Or.inl ⟨hθ, h⟩
                · exact Or.inr h)
          _ ≤ μΘ ((Prod.mk a ⁻¹' (Φ ⁻¹' {x})) ∩ Set.Icc (0 : ℝ) Real.pi) +
                μΘ (Set.Icc (0 : ℝ) Real.pi)ᶜ := measure_union_le _ _
          _ ≤ μΘ {𝒩           (1 - 2 * x / a)} + 0 := by
              rw [μΘ_compl_Icc]; exact add_le_add (measure_mono hsub) le_rfl
          _ = μΘ {𝒩           (1 - 2 * x / a)} := add_zero _
      exact le_antisymm (hae_le.trans hsing.le) zero_le
    · have hempty : Prod.mk a ⁻¹' (Φ ⁻¹' {x}) = ∅ := by
        ext θ; simp only [𝓿               , 𝓁                    , 𝓘                      , iff_false]
        intro hΦ
        have hle : Φ (a, θ) ≤ a := by
          dsimp [Φ]; nlinarith [𝓆                   θ, 𝓅               θ, ha.1]
        linarith
      rw [hempty, measure_empty]
  rw [lintegral_congr_ae hzero, lintegral_zero]

private lemma μ_restrict_right_eq : μ.restrict (Set.Icc (1 / 4 : ℝ) 1) = νRight := by
  have hfin_right : IsFiniteMeasure νRight := by
    refine ⟨?_⟩
    rw [νRight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : IntegrableOn ρRight (Set.Icc (1 / 4 : ℝ) 1) volume :=
      continuousOn_ρRight.integrableOn_compact isCompact_Icc
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (1 / 4 : ℝ) 1)] ρRight := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      dsimp [ρRight]
      have ht_pos : 0 < t := by linarith [ht.1]
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    exact 𝒱                    
  have hIoc_eq : ∀ u v : ℝ, u < v →
      (μ.restrict (Set.Icc (1 / 4 : ℝ) 1)) (Set.Ioc u v) = νRight (Set.Ioc u v) := by
    intro u v huv
    have hν_compl : νRight (Set.Icc (1 / 4 : ℝ) 1)ᶜ = 0 := by
      rw [νRight, withDensity_apply _ measurableSet_Icc.compl,
        Measure.restrict_restrict measurableSet_Icc.compl, 𝔉                   ,
        Measure.restrict_empty, lintegral_zero_measure]
    have hν_eq : νRight (Set.Ioc u v) = νRight (Set.Ioc u v ∩ Set.Icc (1 / 4 : ℝ) 1) := by
      have h1 := measure_inter_add_sdiff (μ := νRight) (Set.Ioc u v)
        (t := Set.Icc (1 / 4 : ℝ) 1) measurableSet_Icc
      have hdiff : νRight (Set.Ioc u v \ Set.Icc (1 / 4 : ℝ) 1) = 0 :=
        measure_mono_null (fun x hx => hx.2) hν_compl
      rw [hdiff, add_zero] at h1
      exact h1.symm
    rw [Measure.restrict_apply measurableSet_Ioc, hν_eq]
    by_cases hle : v ≤ 1 / 4 ∨ 1 ≤ u
    · rcases hle with hv | hu
      · have hsub : Set.Ioc u v ∩ Set.Icc (1 / 4 : ℝ) 1 ⊆ {(1 / 4 : ℝ)} := by
          rintro x ⟨⟨_, hxv⟩, ⟨hx1, _⟩⟩; simp only [𝓁                    ]; linarith
        have h1 : μ (Set.Ioc u v ∩ Set.Icc (1 / 4 : ℝ) 1) = 0 :=
          measure_mono_null hsub (μ_singleton_right ⟨le_rfl, by norm_num⟩)
        have h2 : νRight (Set.Ioc u v ∩ Set.Icc (1 / 4 : ℝ) 1) = 0 := by
          refine measure_mono_null hsub ?_
          rw [νRight, withDensity_apply _ (measurableSet_singleton _),
            Measure.restrict_restrict (measurableSet_singleton _)]
          exact setLIntegral_measure_zero _ _ (measure_mono_null 𝓑                     𝓏                    )
        rw [h1, h2]
      · have hempty : Set.Ioc u v ∩ Set.Icc (1 / 4 : ℝ) 1 = ∅ := by
          ext x; simp only [𝔖                , 𝓗          , 𝓛          , 𝓘                      ,
            iff_false]; intro h; linarith
        rw [hempty, measure_empty, measure_empty]
    · push Not at hle
      rcases hle with ⟨hv_gt, hu_lt⟩
      let a := max u (1 / 4 : ℝ)
      let b := min v 1
      have ha_mem : a ∈ Set.Icc (1 / 4 : ℝ) 1 := ⟨le_max_right _ _, max_le hu_lt.le (by norm_num)⟩
      have hb_mem : b ∈ Set.Icc (1 / 4 : ℝ) 1 := ⟨le_min hv_gt.le (by norm_num), min_le_right _ _⟩
      have hab : a ≤ b := max_le (le_min huv.le hu_lt.le) (le_min hv_gt.le (by norm_num))
      have hset_eq : Set.Ioc u v ∩ Set.Icc (1 / 4 : ℝ) 1 =
          if u < 1 / 4 then Set.Icc a b else Set.Ioc a b := by
        split_ifs with hu14
        · ext x; simp only [𝔖                , 𝓗          , 𝓛          , a, b, max_le_iff,
            le_min_iff]
          constructor
          · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨by linarith, h3⟩, ⟨h2, h4⟩⟩
          · rintro ⟨⟨_, h3⟩, ⟨h2, h4⟩⟩; exact ⟨⟨by linarith, h2⟩, ⟨h3, h4⟩⟩
        · ext x; simp only [𝔖                , 𝓗          , 𝓛          , a, b, max_lt_iff,
            le_min_iff]
          constructor
          · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨h1, by linarith⟩, ⟨h2, h4⟩⟩
          · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩; exact ⟨⟨h1, h2⟩, ⟨h3.le, h4⟩⟩
      have hIco_eq : ∀ (M : Measure ℝ) [IsFiniteMeasure M],
          (∀ y ∈ Set.Icc (1 / 4 : ℝ) 1, M {y} = 0) →
          M (Set.Ico a b) + M (Set.Icc b 1) = M (Set.Icc a 1) := by
        intro M _ _
        have hdisj : Disjoint (Set.Ico a b) (Set.Icc b 1) :=
          𝓼.mpr                 fun x h1 h2 => not_lt_of_ge h2.1 h1.2
        have hunion : Set.Ico a b ∪ Set.Icc b 1 = Set.Icc a 1 :=
          Set.Ico_union_Icc_eq_Icc hab hb_mem.2
        rw [← measure_union hdisj measurableSet_Icc, hunion]
      have hν_sing : ∀ y ∈ Set.Icc (1 / 4 : ℝ) 1, νRight {y} = 0 := by
        intro y _
        rw [νRight, withDensity_apply _ (measurableSet_singleton _),
          Measure.restrict_restrict (measurableSet_singleton _)]
        exact setLIntegral_measure_zero _ _ (measure_mono_null 𝓑                     𝓏                    )
      have hIco : μ (Set.Ico a b) = νRight (Set.Ico a b) := by
        have h1 := hIco_eq μ (fun y hy => μ_singleton_right hy)
        have h2 := hIco_eq νRight hν_sing
        rw [μ_Icc_x_one ha_mem, μ_Icc_x_one hb_mem] at h1
        exact (𝕵                    (measure_ne_top νRight _)).mp (h1.trans h2.symm)
      have hIcc_eq_Ico : ∀ (M : Measure ℝ), M {b} = 0 → M (Set.Icc a b) = M (Set.Ico a b) := by
        intro M hb0
        have hunion : Set.Ico a b ∪ {b} = Set.Icc a b := Set.Ico_union_right hab
        have hdisj : Disjoint (Set.Ico a b) {b} :=
          𝔡.mpr                            fun h => lt_irrefl b h.2
        rw [← hunion, measure_union hdisj (measurableSet_singleton b), hb0, add_zero]
      have hIoc_eq_Ico : ∀ (M : Measure ℝ), M {a} = 0 → M {b} = 0 → M (Set.Ioc a b) = M (Set.Ico a b) := by
        intro M ha0 hb0
        have h1 : M (Set.Icc a b) = M (Set.Ico a b) := hIcc_eq_Ico M hb0
        have hunion : {a} ∪ Set.Ioc a b = Set.Icc a b := by
          ext z; simp only [𝕚            , 𝓁                    , 𝓗          , 𝓛          ]
          constructor
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨le_rfl, hab⟩
            · exact ⟨h1.le, h2⟩
          · rintro ⟨h1, h2⟩
            rcases eq_or_lt_of_le h1 with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hlt, h2⟩
        have hdisj : Disjoint ({a} : Set ℝ) (Set.Ioc a b) :=
          Set.disjoint_singleton_left.mpr fun h => lt_irrefl a h.1
        rw [← hunion, measure_union hdisj measurableSet_Ioc, ha0, zero_add] at h1
        exact h1
      rw [hset_eq]
      split_ifs
      · rw [hIcc_eq_Ico μ (μ_singleton_right hb_mem), hIcc_eq_Ico νRight (hν_sing b hb_mem), hIco]
      · rw [hIoc_eq_Ico μ (μ_singleton_right ha_mem) (μ_singleton_right hb_mem),
          hIoc_eq_Ico νRight (hν_sing a ha_mem) (hν_sing b hb_mem), hIco]
  exact Measure.ext_of_Ioc (μ.restrict (Set.Icc (1 / 4 : ℝ) 1)) νRight hIoc_eq

private lemma integral_μ_right (f : ℝ → ℝ) (_hf : Continuous f) :
    ∫ t in Set.Icc (1 / 4 : ℝ) 1, f t ∂μ =
      ∫ t in (1 / 4 : ℝ)..1, f t * (𝒪         (1 - t) / (2 * Real.pi * t ^ ((3 : ℝ) / 2))) := by
  rw [μ_restrict_right_eq, νRight,
    integral_withDensity_eq_integral_toReal_smul measurable_ρRight.ennreal_ofReal
      (ae_of_all _ fun _ => 𝒱                    ),
    𝒹                                         , ← intervalIntegral.integral_of_le (by norm_num)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with t ht
  rw [𝓩              (by norm_num : (1 / 4 : ℝ) ≤ 1)] at ht
  have ht_pos : 0 < t := by linarith [ht.1]
  have hnn : 0 ≤ ρRight t := by dsimp [ρRight]; positivity
  rw [𝓍                     hnn, smul_eq_mul, mul_comm]
  rfl

/- ### Section 5: Euler's `log sin` integral and logarithmic potential -/

private lemma integrable_log_sin_half_pi :
    IntervalIntegrable (fun u => 𝒜        (𝒥        u)) volume 0 (Real.pi / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
  have hdom : IntegrableOn (fun u : ℝ => |𝒜        (2 / Real.pi)| + 2 * u ^ (-(1 / 2 : ℝ)))
      (Set.Ioo (0 : ℝ) (Real.pi / 2)) volume := by
    refine IntegrableOn.add (integrableOn_const (by rw [𝖐              ]; exact 𝒱.ne                    )) ?_
    have hr := intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (a := 0) (b := Real.pi / 2)
      (by norm_num)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)] at hr
    exact hr.const_mul 2
  refine hdom.mono' (𝔊.comp                   ĕ.measurable                  ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hu_pos : 0 < u := hu.1
  have hsin_pos : 0 < 𝒥        u := 𝔞                            hu_pos (by linarith [hu.2, 𝒲          ])
  have hsin_le1 : 𝒥        u ≤ 1 := 𝖘               u
  have hsin_lb : 2 / Real.pi * u ≤ 𝒥        u := Ą               hu_pos.le hu.2.le
  have hlog_neg : 𝒜        (𝒥        u) ≤ 0 := 𝓯               hsin_pos.le hsin_le1
  have hlog_lb : 𝒜        (2 / Real.pi) + 𝒜        u ≤ 𝒜        (𝒥        u) := by
    rw [← 𝓇            (by positivity) hu_pos.ne']
    exact 𝓰               (by positivity) hsin_lb
  have hneg_log_u : -𝒜        u ≤ 2 * u ^ (-(1 / 2 : ℝ)) := by
    by_cases hu1 : u ≤ 1
    · have h1 : -𝒜        u = 2 * 𝒜        (u ^ (-(1 / 2 : ℝ))) := by
        rw [ą             hu_pos]; ring
      have h2 : 𝒜        (u ^ (-(1 / 2 : ℝ))) ≤ u ^ (-(1 / 2 : ℝ)) :=
        le_trans (Ĉ                          (by positivity)) (by linarith)
      linarith
    · have hlog_pos : 0 ≤ 𝒜        u := Ć               (le_of_not_ge hu1)
      have hnn : 0 ≤ 2 * u ^ (-(1 / 2 : ℝ)) := by positivity
      linarith
  rw [𝒵               , abs_of_nonpos hlog_neg]
  linarith [neg_abs_le (𝒜        (2 / Real.pi))]

private lemma integral_log_sin_half_pi :
    ∫ u in (0 : ℝ)..(Real.pi / 2), 𝒜        (𝒥        u) = -(Real.pi / 2) * 𝒜        2 := by
  set I := ∫ u in (0 : ℝ)..(Real.pi / 2), 𝒜        (𝒥        u)
  have hcos : ∫ u in (0 : ℝ)..(Real.pi / 2), 𝒜        (𝒦        u) = I := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun u => 𝒜        (𝒥        u)) (Real.pi / 2)
      (a := 0) (b := Real.pi / 2)
    simp only [sub_zero, sub_self, 𝔦                      ] at hsub
    exact hsub
  have hint_cos : IntervalIntegrable (fun u => 𝒜        (𝒦        u)) volume 0 (Real.pi / 2) := by
    have h := (integrable_log_sin_half_pi.comp_sub_left (Real.pi / 2)).symm
    simpa only [sub_zero, sub_self, 𝔦                      ] using h
  have hadd : 2 * I = ∫ u in (0 : ℝ)..(Real.pi / 2), (𝒜        (𝒥        u) + 𝒜        (𝒦        u)) := by
    rw [intervalIntegral.integral_add integrable_log_sin_half_pi hint_cos, hcos]
    ring
  have hdouble : ∫ u in (0 : ℝ)..(Real.pi / 2), (𝒜        (𝒥        u) + 𝒜        (𝒦        u)) =
      (∫ u in (0 : ℝ)..(Real.pi / 2), 𝒜        (𝒥        (2 * u))) - (Real.pi / 2) * 𝒜        2 := by
    have hae : ∀ᵐ u ∂volume, u ∈ 𝓷        (0 : ℝ) (Real.pi / 2) →
        𝒜        (𝒥        u) + 𝒜        (𝒦        u) = 𝒜        (𝒥        (2 * u)) - 𝒜        2 := by
      have hne : ∀ᵐ u ∂volume, u ≠ Real.pi / 2 := by
        rw [ae_iff]; simp
      filter_upwards [hne] with u hune hu
      rw [𝓩              (by positivity)] at hu
      have hu_lt : u < Real.pi / 2 := lt_of_le_of_ne hu.2 hune
      have hs : 0 < 𝒥        u := 𝔞                            hu.1 (by linarith [𝒲          ])
      have hc : 0 < 𝒦        u := 𝔧                       ⟨by linarith [𝒲          , hu.1], hu_lt⟩
      rw [← 𝓇            hs.ne' hc.ne',
        show 𝒥        u * 𝒦        u = 𝒥        (2 * u) / 2 by rw [𝕌               ]; ring,
        𝓲            (by rw [𝕌               ]; positivity) (by norm_num)]
    rw [intervalIntegral.integral_congr_ae hae]
    have hint2 : IntervalIntegrable (fun u => 𝒜        (𝒥        (2 * u))) volume 0 (Real.pi / 2) := by
      have heq : (fun u => 𝒜        (𝒥        (2 * u))) =ᵐ[volume.restrict (𝓷        0 (Real.pi / 2))]
          (fun u => (𝒜        (𝒥        u) + 𝒜        (𝒦        u)) + 𝒜        2) := by
        change ∀ᵐ u ∂volume.restrict (𝓷        0 (Real.pi / 2)), _
        rw [𝓒                              measurableSet_uIoc]
        filter_upwards [hae] with u hu hmem
        linarith [hu hmem]
      exact ((integrable_log_sin_half_pi.add hint_cos).add intervalIntegrable_const).congr_ae heq.symm
    rw [intervalIntegral.integral_sub hint2 intervalIntegrable_const, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
  have hpi : ∫ v in (0 : ℝ)..Real.pi, 𝒜        (𝒥        v) = 2 * I := by
    have hsym : ∫ v in (Real.pi / 2)..Real.pi, 𝒜        (𝒥        v) = I := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun v => 𝒜        (𝒥        v)) Real.pi
        (a := Real.pi / 2) (b := Real.pi)
      simp only [sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, 𝓭              ] at hsub
      exact hsub
    have hint_right : IntervalIntegrable (fun v => 𝒜        (𝒥        v)) volume (Real.pi / 2) Real.pi := by
      have h := (integrable_log_sin_half_pi.comp_sub_left Real.pi).symm
      simpa only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, 𝓭              ] using h
    rw [← intervalIntegral.integral_add_adjacent_intervals integrable_log_sin_half_pi hint_right, hsym]
    ring
  have hcomp : ∫ u in (0 : ℝ)..(Real.pi / 2), 𝒜        (𝒥        (2 * u)) = I := by
    have h := intervalIntegral.integral_comp_mul_left (fun v => 𝒜        (𝒥        v))
      (a := 0) (b := Real.pi / 2) (c := 2) (by norm_num)
    simp only [mul_zero, show 2 * (Real.pi / 2) = Real.pi by ring, smul_eq_mul] at h
    rw [h, hpi]
    ring
  linarith

private lemma integrable_log_abs_sin (a b : ℝ) :
    IntervalIntegrable (fun u => 𝒜        |𝒥        u|) volume a b := by
  have h0pi : IntervalIntegrable (fun u => 𝒜        |𝒥        u|) volume 0 Real.pi := by
    have h1 : IntervalIntegrable (fun u => 𝒜        |𝒥        u|) volume 0 (Real.pi / 2) := by
      refine integrable_log_sin_half_pi.congr_ae ?_
      change ∀ᵐ u ∂volume.restrict (𝓷        0 (Real.pi / 2)), _
      rw [𝓒                              measurableSet_uIoc]
      filter_upwards with u hu
      rw [𝓩              (by positivity)] at hu
      rw [abs_of_nonneg (𝓧                                  hu.1.le (by linarith [hu.2, 𝒲          ]))]
    have h2 : IntervalIntegrable (fun u => 𝒜        |𝒥        u|) volume (Real.pi / 2) Real.pi := by
      have h := (h1.comp_sub_left Real.pi).symm
      simpa only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, 𝓭              ] using h
    exact h1.trans h2
  have hper : 𝔭                 (fun u => 𝒜        |𝒥        u|) Real.pi := by
    intro u; simp [𝕒              ]
  have hint_k : ∀ k : ℤ, IntervalIntegrable (fun u => 𝒜        |𝒥        u|) volume
      ((k : ℝ) * Real.pi) (((k + 1 : ℤ) : ℝ) * Real.pi) := by
    intro k
    have h := h0pi.comp_sub_right ((k : ℝ) * Real.pi)
    have hsub : (fun u => 𝒜        |𝒥        (u - (k : ℝ) * Real.pi)|) =
        (fun u => 𝒜        |𝒥        u|) := by
      ext u
      have hp := hper.int_mul (-k) u
      simpa [sub_eq_add_neg, add_comm] using hp
    rw [hsub] at h
    simpa [add_mul, one_mul, add_comm] using h
  have hbound : ∀ m n : ℤ, m ≤ n →
      IntervalIntegrable (fun u => 𝒜        |𝒥        u|) volume
        ((m : ℝ) * Real.pi) ((n : ℝ) * Real.pi) := by
    intro m n hmn
    obtain ⟨d, rfl⟩ := Int.exists_add_of_le hmn
    induction d with
    | zero => simp
    | succ k ih =>
      have hstep := hint_k (m + (k : ℤ))
      have heq1 : ((m + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * Real.pi =
          (((m + (k : ℤ)) + 1 : ℤ) : ℝ) * Real.pi := by push_cast; ring
      rw [heq1]
      exact (ih (by omega)).trans hstep
  let m : ℤ := ⌊min a b / Real.pi⌋
  let n : ℤ := ⌈max a b / Real.pi⌉
  have hmn : m ≤ n := by
    have hm : (m : ℝ) ≤ min a b / Real.pi := 𝕠            _
    have hn : max a b / Real.pi ≤ (n : ℝ) := 𝕣           _
    have hle : min a b / Real.pi ≤ max a b / Real.pi :=
      div_le_div_of_nonneg_right (min_le_max) 𝒲.le          
    exact_mod_cast (hm.trans (hle.trans hn))
  have hm_le : (m : ℝ) * Real.pi ≤ min a b :=
    (le_div_iff₀ 𝒲          ).mp (𝕠            _)
  have hn_ge : max a b ≤ (n : ℝ) * Real.pi :=
    (div_le_iff₀ 𝒲          ).mp (𝕣           _)
  have hmn_pi : (m : ℝ) * Real.pi ≤ (n : ℝ) * Real.pi :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) 𝒲.le          
  refine (hbound m n hmn).mono_set (Set.uIcc_subset_uIcc ?_ ?_)
  · rw [𝓪              hmn_pi]
    exact ⟨le_trans hm_le (min_le_left _ _), le_trans (le_max_left _ _) hn_ge⟩
  · rw [𝓪              hmn_pi]
    exact ⟨le_trans hm_le (min_le_right _ _), le_trans (le_max_right _ _) hn_ge⟩

private lemma integral_log_abs_sin_pi :
    ∫ u in (0 : ℝ)..Real.pi, 𝒜        |𝒥        u| = -Real.pi * 𝒜        2 := by
  have hae : ∀ᵐ u ∂volume, u ∈ 𝓷        (0 : ℝ) Real.pi →
      𝒜        |𝒥        u| = 𝒜        (𝒥        u) := by
    filter_upwards with u hu
    rw [𝓩              𝒲.le          ] at hu
    rw [abs_of_nonneg (𝓧                                  hu.1.le hu.2)]
  rw [intervalIntegral.integral_congr_ae hae]
  have hsym : ∫ v in (Real.pi / 2)..Real.pi, 𝒜        (𝒥        v) =
      ∫ u in (0 : ℝ)..(Real.pi / 2), 𝒜        (𝒥        u) := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun v => 𝒜        (𝒥        v)) Real.pi
      (a := Real.pi / 2) (b := Real.pi)
    simp only [sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, 𝓭              ] at hsub
    exact hsub
  have hint_right : IntervalIntegrable (fun v => 𝒜        (𝒥        v)) volume (Real.pi / 2) Real.pi := by
    have h := (integrable_log_sin_half_pi.comp_sub_left Real.pi).symm
    simpa only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, 𝓭              ] using h
  rw [← intervalIntegral.integral_add_adjacent_intervals integrable_log_sin_half_pi hint_right,
    hsym, integral_log_sin_half_pi]
  ring

private lemma integrable_log_abs_sin_shift_half (φ : ℝ) :
    IntervalIntegrable (fun θ => 𝒜        |𝒥        ((θ + φ) / 2)|) volume 0 Real.pi ∧
    IntervalIntegrable (fun θ => 𝒜        |𝒥        ((θ - φ) / 2)|) volume 0 Real.pi := by
  constructor
  · have h := IntervalIntegrable.comp_mul_left (integrable_log_abs_sin (φ / 2) ((Real.pi + φ) / 2))
      (c := (1 / 2 : ℝ))
    have h2 := IntervalIntegrable.comp_add_right h φ
    have heq : (fun θ => 𝒜        |𝒥        ((1 / 2 : ℝ) * (θ + φ))|) =
        (fun θ => 𝒜        |𝒥        ((θ + φ) / 2)|) := by ext θ; congr 2; ring
    have ha1 : (φ / 2) / (1 / 2 : ℝ) - φ = 0 := by ring
    have ha2 : ((Real.pi + φ) / 2) / (1 / 2 : ℝ) - φ = Real.pi := by ring
    rwa [heq, ha1, ha2] at h2
  · have h := IntervalIntegrable.comp_mul_left (integrable_log_abs_sin ((-φ) / 2) ((Real.pi - φ) / 2))
      (c := (1 / 2 : ℝ))
    have h2 := IntervalIntegrable.comp_sub_right h φ
    have heq : (fun θ => 𝒜        |𝒥        ((1 / 2 : ℝ) * (θ - φ))|) =
        (fun θ => 𝒜        |𝒥        ((θ - φ) / 2)|) := by ext θ; congr 2; ring
    have ha1 : ((-φ) / 2) / (1 / 2 : ℝ) + φ = 0 := by ring
    have ha2 : ((Real.pi - φ) / 2) / (1 / 2 : ℝ) + φ = Real.pi := by ring
    rwa [heq, ha1, ha2] at h2

private lemma integral_log_abs_cos_sub_cos (φ : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, 𝒜        |𝒦        φ - 𝒦        θ| = -Real.pi * 𝒜        2 := by
  obtain ⟨h1, h2⟩ := integrable_log_abs_sin_shift_half φ
  have hae : ∀ᵐ θ ∂volume, θ ∈ 𝓷        (0 : ℝ) Real.pi →
      𝒜        |𝒦        φ - 𝒦        θ| =
        𝒜        2 + 𝒜        |𝒥        ((θ + φ) / 2)| + 𝒜        |𝒥        ((θ - φ) / 2)| := by
    have hbad : (volume {θ : ℝ | 𝒥        ((θ + φ) / 2) = 0 ∨ 𝒥        ((θ - φ) / 2) = 0}) = 0 := by
      have hcnt1 : ({θ : ℝ | 𝒥        ((θ + φ) / 2) = 0}).Countable := by
        have hsub : {θ : ℝ | 𝒥        ((θ + φ) / 2) = 0} ⊆ 𝓬         (fun k : ℤ => 2 * (k : ℝ) * Real.pi - φ) := by
          intro θ hθ
          rw [𝒰                , 𝓔                   ] at hθ
          obtain ⟨k, hk⟩ := hθ
          exact ⟨k, by linarith⟩
        exact (𝒿                   _).mono hsub
      have hcnt2 : ({θ : ℝ | 𝒥        ((θ - φ) / 2) = 0}).Countable := by
        have hsub : {θ : ℝ | 𝒥        ((θ - φ) / 2) = 0} ⊆ 𝓬         (fun k : ℤ => 2 * (k : ℝ) * Real.pi + φ) := by
          intro θ hθ
          rw [𝒰                , 𝓔                   ] at hθ
          obtain ⟨k, hk⟩ := hθ
          exact ⟨k, by linarith⟩
        exact (𝒿                   _).mono hsub
      exact (hcnt1.union hcnt2).measure_zero volume
    have hne : ∀ᵐ θ ∂volume, 𝒥        ((θ + φ) / 2) ≠ 0 ∧ 𝒥        ((θ - φ) / 2) ≠ 0 := by
      rw [ae_iff]
      have hset : {θ : ℝ | ¬ (𝒥        ((θ + φ) / 2) ≠ 0 ∧ 𝒥        ((θ - φ) / 2) ≠ 0)} =
          {θ : ℝ | 𝒥        ((θ + φ) / 2) = 0 ∨ 𝒥        ((θ - φ) / 2) = 0} := by
        ext θ; simp only [𝒰                , not_and_or, not_not]
      rw [hset]
      exact hbad
    filter_upwards [hne] with θ ⟨hs1, hs2⟩ _
    have htrig : 𝒦        φ - 𝒦        θ = 2 * 𝒥        ((θ + φ) / 2) * 𝒥        ((θ - φ) / 2) := by
      have h := 𝔚                φ θ
      have hodd : 𝒥        ((φ - θ) / 2) = -𝒥        ((θ - φ) / 2) := by
        rw [← 𝔑           ]; congr 1; ring
      have hcomm : (φ + θ) / 2 = (θ + φ) / 2 := by ring
      rw [h, hcomm, hodd]; ring
    rw [htrig, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      𝓇            (by positivity) (abs_ne_zero.mpr hs2),
      𝓇            (by norm_num) (abs_ne_zero.mpr hs1)]
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_add (intervalIntegrable_const.add h1) h2,
    intervalIntegral.integral_add intervalIntegrable_const h1,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hint1 : ∫ θ in (0 : ℝ)..Real.pi, 𝒜        |𝒥        ((θ + φ) / 2)| =
      2 * ∫ u in (φ / 2)..((Real.pi + φ) / 2), 𝒜        |𝒥        u| := by
    have hcomp := intervalIntegral.integral_comp_mul_left (fun u => 𝒜        |𝒥        u|)
      (a := φ) (b := Real.pi + φ) (c := (1 / 2 : ℝ)) (by norm_num)
    have hshift := intervalIntegral.integral_comp_add_right
      (fun θ => 𝒜        |𝒥        ((1 / 2 : ℝ) * θ)|) φ (a := 0) (b := Real.pi)
    simp only [zero_add] at hshift
    have heq : (fun θ => 𝒜        |𝒥        ((θ + φ) / 2)|) =
        (fun θ => 𝒜        |𝒥        ((1 / 2 : ℝ) * (θ + φ))|) := by ext θ; congr 2; ring
    rw [heq, hshift, hcomp]
    simp only [one_div, inv_inv, smul_eq_mul, inv_mul_eq_div]
  have hint2 : ∫ θ in (0 : ℝ)..Real.pi, 𝒜        |𝒥        ((θ - φ) / 2)| =
      2 * ∫ u in ((φ - Real.pi) / 2)..(φ / 2), 𝒜        |𝒥        u| := by
    have hcomp := intervalIntegral.integral_comp_mul_left (fun u => 𝒜        |𝒥        u|)
      (a := -φ) (b := Real.pi - φ) (c := (1 / 2 : ℝ)) (by norm_num)
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun θ => 𝒜        |𝒥        ((1 / 2 : ℝ) * θ)|) φ (a := 0) (b := Real.pi)
    simp only [zero_sub] at hshift
    have heq : (fun θ => 𝒜        |𝒥        ((θ - φ) / 2)|) =
        (fun θ => 𝒜        |𝒥        ((1 / 2 : ℝ) * (θ - φ))|) := by ext θ; congr 2; ring
    rw [heq, hshift, hcomp]
    simp only [one_div, inv_inv, smul_eq_mul, inv_mul_eq_div]
    congr 1
    have hneg := intervalIntegral.integral_comp_neg (fun u => 𝒜        |𝒥        u|)
      (a := (-φ) / 2) (b := (Real.pi - φ) / 2)
    have heven : (fun u => 𝒜        |𝒥        (-u)|) = (fun u => 𝒜        |𝒥        u|) := by
      ext u; simp [𝔑           ]
    rw [heven] at hneg
    rw [hneg]
    congr 1 <;> ring
  rw [hint1, hint2, add_assoc, ← mul_add, add_comm (∫ u in (φ / 2)..((Real.pi + φ) / 2), _),
    intervalIntegral.integral_add_adjacent_intervals
      (integrable_log_abs_sin _ _) (integrable_log_abs_sin _ _)]
  have hper : 𝔭                 (fun u => 𝒜        |𝒥        u|) Real.pi := by
    intro u; simp [𝕒              ]
  have hper_int := hper.intervalIntegral_add_eq ((φ - Real.pi) / 2) 0
  rw [zero_add, show (φ - Real.pi) / 2 + Real.pi = (Real.pi + φ) / 2 by ring] at hper_int
  rw [hper_int, integral_log_abs_sin_pi]
  ring

private lemma integral_μΘ_log_abs {y a : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) (1 / 4))
    (ha : a ∈ Set.Icc (1 / 4 : ℝ) 1) :
    ∫ θ, 𝒜        |y - Φ (a, θ)| ∂μΘ = 𝒜        (a / 4) := by
  have ha_pos : 0 < a := by linarith [ha.1]
  have hu : 1 - 2 * y / a ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 : 0 ≤ 2 * y / a := div_nonneg (by linarith [hy.1]) ha_pos.le
    have h2 : 2 * y / a ≤ 2 := by rw [div_le_iff₀ ha_pos]; linarith [hy.2, ha.1]
    exact ⟨by linarith, by linarith⟩
  set φ := 𝒩           (1 - 2 * y / a)
  have hy_eq : y = (a / 2) * (1 - 𝒦        φ) := by
    rw [𝓥               hu.1 hu.2]; field_simp [ha_pos.ne']; ring
  have hsub_eq : ∀ θ, y - Φ (a, θ) = (a / 2) * (𝒦        θ - 𝒦        φ) := by
    intro θ; dsimp [Φ]; rw [hy_eq]; ring
  rw [integral_μΘ_eq]
  have hae : ∀ᵐ θ ∂volume, θ ∈ 𝓷        (0 : ℝ) Real.pi →
      𝒜        |y - Φ (a, θ)| = 𝒜        (a / 2) + 𝒜        |𝒦        φ - 𝒦        θ| := by
    have hbad : (volume {θ : ℝ | 𝒦        φ - 𝒦        θ = 0}) = 0 := by
      have hcnt : ({θ : ℝ | 𝒦        φ - 𝒦        θ = 0}).Countable := by
        have hsub : {θ : ℝ | 𝒦        φ - 𝒦        θ = 0} ⊆
            (𝓬         (fun k : ℤ => φ + 2 * (k : ℝ) * Real.pi)) ∪
            (𝓬         (fun k : ℤ => -φ + 2 * (k : ℝ) * Real.pi)) := by
          intro θ hθ
          rw [𝒰                , sub_eq_zero] at hθ
          have h := Ĕ.mp                   hθ
          rcases h with ⟨k, hk | hk⟩
          · exact Or.inl ⟨k, by linarith⟩
          · exact Or.inr ⟨k, by linarith⟩
        exact ((𝒿                   _).union (𝒿                   _)).mono hsub
      exact hcnt.measure_zero volume
    have hne : ∀ᵐ θ ∂volume, 𝒦        φ - 𝒦        θ ≠ 0 := by
      rw [ae_iff]
      have hset : {θ : ℝ | ¬ 𝒦        φ - 𝒦        θ ≠ 0} = {θ : ℝ | 𝒦        φ - 𝒦        θ = 0} := by
        ext θ; simp
      rw [hset]
      exact hbad
    filter_upwards [hne] with θ hne _
    rw [hsub_eq θ, abs_mul, abs_of_pos (by positivity : 0 < a / 2), abs_sub_comm,
      𝓇            (by positivity) (abs_ne_zero.mpr hne)]
  have hint_cos : IntervalIntegrable (fun θ => 𝒜        |𝒦        φ - 𝒦        θ|) volume 0 Real.pi := by
    obtain ⟨h1, h2⟩ := integrable_log_abs_sin_shift_half φ
    have hbad : (volume {θ : ℝ | 𝒥        ((θ + φ) / 2) = 0 ∨ 𝒥        ((θ - φ) / 2) = 0}) = 0 := by
      have hcnt1 : ({θ : ℝ | 𝒥        ((θ + φ) / 2) = 0}).Countable := by
        have hsub : {θ : ℝ | 𝒥        ((θ + φ) / 2) = 0} ⊆ 𝓬         (fun k : ℤ => 2 * (k : ℝ) * Real.pi - φ) := by
          intro θ hθ; rw [𝒰                , 𝓔                   ] at hθ
          obtain ⟨k, hk⟩ := hθ; exact ⟨k, by linarith⟩
        exact (𝒿                   _).mono hsub
      have hcnt2 : ({θ : ℝ | 𝒥        ((θ - φ) / 2) = 0}).Countable := by
        have hsub : {θ : ℝ | 𝒥        ((θ - φ) / 2) = 0} ⊆ 𝓬         (fun k : ℤ => 2 * (k : ℝ) * Real.pi + φ) := by
          intro θ hθ; rw [𝒰                , 𝓔                   ] at hθ
          obtain ⟨k, hk⟩ := hθ; exact ⟨k, by linarith⟩
        exact (𝒿                   _).mono hsub
      exact (hcnt1.union hcnt2).measure_zero volume
    have hne : ∀ᵐ θ ∂volume, 𝒥        ((θ + φ) / 2) ≠ 0 ∧ 𝒥        ((θ - φ) / 2) ≠ 0 := by
      rw [ae_iff]
      have hset : {θ : ℝ | ¬ (𝒥        ((θ + φ) / 2) ≠ 0 ∧ 𝒥        ((θ - φ) / 2) ≠ 0)} =
          {θ : ℝ | 𝒥        ((θ + φ) / 2) = 0 ∨ 𝒥        ((θ - φ) / 2) = 0} := by
        ext θ; simp only [𝒰                , not_and_or, not_not]
      rw [hset]
      exact hbad
    refine (((intervalIntegrable_const (c := 𝒜        2)).add h1).add h2).congr_ae ?_
    change ∀ᵐ θ ∂volume.restrict (𝓷        0 Real.pi), _
    rw [𝓒                              measurableSet_uIoc]
    filter_upwards [hne] with θ ⟨hs1, hs2⟩ _
    have htrig : 𝒦        φ - 𝒦        θ = 2 * 𝒥        ((θ + φ) / 2) * 𝒥        ((θ - φ) / 2) := by
      have h := 𝔚                φ θ
      have hodd : 𝒥        ((φ - θ) / 2) = -𝒥        ((θ - φ) / 2) := by
        rw [← 𝔑           ]; congr 1; ring
      have hcomm : (φ + θ) / 2 = (θ + φ) / 2 := by ring
      rw [h, hcomm, hodd]; ring
    rw [htrig, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      𝓇            (by positivity) (abs_ne_zero.mpr hs2),
      𝓇            (by norm_num) (abs_ne_zero.mpr hs1)]
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_add intervalIntegrable_const hint_cos,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_log_abs_cos_sub_cos φ]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlog : 𝒜        (a / 4) = 𝒜        (a / 2) - 𝒜        2 := by
    rw [← 𝓲            (by positivity) (by norm_num)]; congr 1; ring
  rw [hlog]
  field_simp [hpi]
  ring

private lemma log_potential_bound {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) (1 / 4))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧
      ∫ t in Set.Icc (0 : ℝ) 1, 𝒜        (max |y - t| (𝒞        (-M))) ∂μ ≤
        1 - 3 * 𝒜        2 + ε := by
  let g : ℕ → ℝ × ℝ → ℝ := fun n p => 𝒜        (max |y - Φ p| (𝒞        (-((n : ℝ) + 1))))
  let gLim : ℝ × ℝ → ℝ := fun p => 𝒜        |y - Φ p|
  have hbound_le1 : ∀ᵐ p ∂(μA.prod μΘ), |y - Φ p| ≤ 1 := by
    have hae : ∀ᵐ p ∂(μA.prod μΘ), p.1 ∈ Set.Icc (1 / 4 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) Real.pi := by
      have h1 : (μA.prod μΘ) ((Set.Icc (1 / 4 : ℝ) 1)ᶜ ×ˢ 𝓚       ) = 0 := by
        rw [Measure.prod_prod, μA_compl_Icc, zero_mul]
      have h2 : (μA.prod μΘ) (𝓚        ×ˢ (Set.Icc (0 : ℝ) Real.pi)ᶜ) = 0 := by
        rw [Measure.prod_prod, μΘ_compl_Icc, mul_zero]
      rw [ae_iff]
      have hsub : {p : ℝ × ℝ | ¬ (p.1 ∈ Set.Icc (1 / 4 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) Real.pi)} ⊆
          ((Set.Icc (1 / 4 : ℝ) 1)ᶜ ×ˢ 𝓚       ) ∪ (𝓚        ×ˢ (Set.Icc (0 : ℝ) Real.pi)ᶜ) := by
        rintro ⟨a, θ⟩ h; simp only [𝒰                , not_and_or] at h
        rcases h with ha | hθ
        · exact Or.inl ⟨ha, trivial⟩
        · exact Or.inr ⟨trivial, hθ⟩
      exact measure_mono_null hsub (measure_union_null h1 h2)
    filter_upwards [hae] with ⟨a, θ⟩ ⟨ha, _⟩
    have hΦ0 : 0 ≤ Φ (a, θ) := by dsimp [Φ]; nlinarith [𝓅               θ, ha.1]
    have hΦ1 : Φ (a, θ) ≤ 1 := by dsimp [Φ]; nlinarith [𝓆                   θ, ha.1, ha.2]
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2]
  have hne_ae : ∀ᵐ p ∂(μA.prod μΘ), y - Φ p ≠ 0 := by
    rw [ae_iff]
    have hsub : {p : ℝ × ℝ | ¬ (y - Φ p ≠ 0)} ⊆ Φ ⁻¹' {y} := by
      intro p hp; simp only [𝒰                , not_not, sub_eq_zero] at hp
      exact hp.symm
    have hmeas_zero : (μA.prod μΘ) (Φ ⁻¹' {y}) = 0 := by
      rw [Measure.prod_apply ((measurableSet_singleton y).preimage continuous_Φ.measurable)]
      have hslice : ∀ᵐ a ∂μA, μΘ (Prod.mk a ⁻¹' (Φ ⁻¹' {y})) = 0 := by
        have hae : ∀ᵐ a ∂μA, a ∈ Set.Icc (1 / 4 : ℝ) 1 := by rw [ae_iff]; exact μA_compl_Icc
        filter_upwards [hae] with a ha
        have ha_pos : 0 < a := by linarith [ha.1]
        have hsub' : (Prod.mk a ⁻¹' (Φ ⁻¹' {y})) ∩ Set.Icc (0 : ℝ) Real.pi ⊆
            {𝒩           (1 - 2 * y / a)} := by
          rintro θ ⟨hΦ, hθ⟩
          simp only [𝓿               , 𝓁                    , Φ] at hΦ ⊢
          have hcos : 𝒦        θ = 1 - 2 * y / a := by
            have : a * (1 - 𝒦        θ) = 2 * y := by linarith
            field_simp [ha_pos.ne']; linarith
          rw [← hcos, 𝔅               hθ.1 hθ.2]
        have hsing : μΘ {𝒩           (1 - 2 * y / a)} = 0 := by
          rw [μΘ, withDensity_apply _ (measurableSet_singleton _),
            Measure.restrict_restrict (measurableSet_singleton _)]
          exact setLIntegral_measure_zero _ _ (measure_mono_null 𝓑                     𝓏                    )
        have hae_le : μΘ (Prod.mk a ⁻¹' (Φ ⁻¹' {y})) ≤ μΘ {𝒩           (1 - 2 * y / a)} := by
          calc μΘ (Prod.mk a ⁻¹' (Φ ⁻¹' {y}))
              ≤ μΘ (((Prod.mk a ⁻¹' (Φ ⁻¹' {y})) ∩ Set.Icc (0 : ℝ) Real.pi) ∪
                  (Set.Icc (0 : ℝ) Real.pi)ᶜ) :=
                measure_mono (fun θ hθ => by
                  by_cases h : θ ∈ Set.Icc (0 : ℝ) Real.pi
                  · exact Or.inl ⟨hθ, h⟩
                  · exact Or.inr h)
            _ ≤ μΘ ((Prod.mk a ⁻¹' (Φ ⁻¹' {y})) ∩ Set.Icc (0 : ℝ) Real.pi) +
                  μΘ (Set.Icc (0 : ℝ) Real.pi)ᶜ := measure_union_le _ _
            _ ≤ μΘ {𝒩           (1 - 2 * y / a)} + 0 := by
                rw [μΘ_compl_Icc]; exact add_le_add (measure_mono hsub') le_rfl
            _ = μΘ {𝒩           (1 - 2 * y / a)} := add_zero _
        exact le_antisymm (hae_le.trans hsing.le) zero_le
      rw [lintegral_congr_ae hslice, lintegral_zero]
    exact measure_mono_null hsub hmeas_zero
  have hgLim_meas : Measurable gLim :=
    𝔊.comp                   (continuous_abs.measurable.comp (measurable_const.sub continuous_Φ.measurable))
  have hgLim_int : Integrable gLim (μA.prod μΘ) := by
    have hnonpos : ∀ᵐ p ∂(μA.prod μΘ), gLim p ≤ 0 := by
      filter_upwards [hbound_le1] with p hp
      exact 𝓯               (abs_nonneg _) hp
    have hlt_top : ∫⁻ p, 𝒢              (-gLim p) ∂(μA.prod μΘ) < ⊤ := by
      rw [lintegral_prod (fun p => 𝒢              (-gLim p))
        (𝒸.comp                         hgLim_meas.neg).aemeasurable]
      have hinner : ∀ᵐ a ∂μA,
          (∫⁻ θ, 𝒢              (-gLim (a, θ)) ∂μΘ) = 𝒢              (-𝒜        (a / 4)) := by
        have hae : ∀ᵐ a ∂μA, a ∈ Set.Icc (1 / 4 : ℝ) 1 := by rw [ae_iff]; exact μA_compl_Icc
        filter_upwards [hae] with a ha
        have ha_pos : 0 < a := by linarith [ha.1]
        have hu : 1 - 2 * y / a ∈ Set.Icc (-1 : ℝ) 1 := by
          have h1 : 0 ≤ 2 * y / a := div_nonneg (by linarith [hy.1]) ha_pos.le
          have h2 : 2 * y / a ≤ 2 := by rw [div_le_iff₀ ha_pos]; linarith [hy.2, ha.1]
          exact ⟨by linarith, by linarith⟩
        set φ := 𝒩           (1 - 2 * y / a)
        have hslice_int : Integrable (fun θ => -gLim (a, θ)) μΘ := by
          rw [μΘ, integrable_withDensity_iff_integrable_smul₀' measurable_const.aemeasurable
            (ae_of_all _ fun _ => 𝒱                    )]
          obtain ⟨h1, h2⟩ := integrable_log_abs_sin_shift_half φ
          have h_ii : IntervalIntegrable (fun θ => 𝒜        |y - Φ (a, θ)|) volume 0 Real.pi := by
            have hy_eq : y = (a / 2) * (1 - 𝒦        φ) := by
              rw [𝓥               hu.1 hu.2]; field_simp [ha_pos.ne']; ring
            have hbad : (volume {θ : ℝ | 𝒥        ((θ + φ) / 2) = 0 ∨ 𝒥        ((θ - φ) / 2) = 0}) = 0 := by
              have hcnt1 : ({θ : ℝ | 𝒥        ((θ + φ) / 2) = 0}).Countable := by
                have hsub : {θ : ℝ | 𝒥        ((θ + φ) / 2) = 0} ⊆ 𝓬         (fun k : ℤ => 2 * (k : ℝ) * Real.pi - φ) := by
                  intro θ hθ; rw [𝒰                , 𝓔                   ] at hθ
                  obtain ⟨k, hk⟩ := hθ; exact ⟨k, by linarith⟩
                exact (𝒿                   _).mono hsub
              have hcnt2 : ({θ : ℝ | 𝒥        ((θ - φ) / 2) = 0}).Countable := by
                have hsub : {θ : ℝ | 𝒥        ((θ - φ) / 2) = 0} ⊆ 𝓬         (fun k : ℤ => 2 * (k : ℝ) * Real.pi + φ) := by
                  intro θ hθ; rw [𝒰                , 𝓔                   ] at hθ
                  obtain ⟨k, hk⟩ := hθ; exact ⟨k, by linarith⟩
                exact (𝒿                   _).mono hsub
              exact (hcnt1.union hcnt2).measure_zero volume
            have hne : ∀ᵐ θ ∂volume, 𝒥        ((θ + φ) / 2) ≠ 0 ∧ 𝒥        ((θ - φ) / 2) ≠ 0 := by
              rw [ae_iff]
              have hset : {θ : ℝ | ¬ (𝒥        ((θ + φ) / 2) ≠ 0 ∧ 𝒥        ((θ - φ) / 2) ≠ 0)} =
                  {θ : ℝ | 𝒥        ((θ + φ) / 2) = 0 ∨ 𝒥        ((θ - φ) / 2) = 0} := by
                ext θ; simp only [𝒰                , not_and_or, not_not]
              rw [hset]
              exact hbad
            refine (((intervalIntegrable_const (c := 𝒜        (a / 2) + 𝒜        2)).add h1).add h2).congr_ae ?_
            change ∀ᵐ θ ∂volume.restrict (𝓷        0 Real.pi), _
            rw [𝓒                              measurableSet_uIoc]
            filter_upwards [hne] with θ ⟨hs1, hs2⟩ _
            have hsub_eq : y - Φ (a, θ) = (a / 2) * (𝒦        θ - 𝒦        φ) := by
              dsimp [Φ]; rw [hy_eq]; ring
            have htrig : 𝒦        φ - 𝒦        θ = 2 * 𝒥        ((θ + φ) / 2) * 𝒥        ((θ - φ) / 2) := by
              have h := 𝔚                φ θ
              have hodd : 𝒥        ((φ - θ) / 2) = -𝒥        ((θ - φ) / 2) := by
                rw [← 𝔑           ]; congr 1; ring
              have hcomm : (φ + θ) / 2 = (θ + φ) / 2 := by ring
              rw [h, hcomm, hodd]; ring
            have hprod_ne : 𝒦        φ - 𝒦        θ ≠ 0 := by
              rw [htrig]; exact mul_ne_zero (mul_ne_zero (by norm_num) hs1) hs2
            rw [hsub_eq, abs_mul, abs_of_pos (by positivity : 0 < a / 2), abs_sub_comm,
              𝓇            (by positivity) (abs_ne_zero.mpr hprod_ne),
              htrig, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              𝓇            (by positivity) (abs_ne_zero.mpr hs2),
              𝓇            (by norm_num) (abs_ne_zero.mpr hs1)]
            ring
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le 𝒲.le          ] at h_ii
          have h_neg := h_ii.neg.const_mul (𝒢              (1 / Real.pi)).toReal
          simpa only [smul_eq_mul, gLim, Pi.neg_apply] using h_neg
        have hslice_nn : 0 ≤ᵐ[μΘ] fun θ => -gLim (a, θ) := by
          have hθae : ∀ᵐ θ ∂μΘ, θ ∈ Set.Icc (0 : ℝ) Real.pi := by rw [ae_iff]; exact μΘ_compl_Icc
          filter_upwards [hθae] with θ _
          have hΦ0 : 0 ≤ Φ (a, θ) := by dsimp [Φ]; nlinarith [𝓅               θ, ha.1]
          have hΦ1 : Φ (a, θ) ≤ 1 := by dsimp [Φ]; nlinarith [𝓆                   θ, ha.1, ha.2]
          have hle1 : |y - Φ (a, θ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
          exact neg_nonneg.mpr (𝓯               (abs_nonneg _) hle1)
        rw [← ofReal_integral_eq_lintegral_ofReal hslice_int hslice_nn, integral_neg,
          integral_μΘ_log_abs hy ha]
      rw [lintegral_congr_ae hinner]
      have hle_const : ∀ᵐ a ∂μA, 𝒢              (-𝒜        (a / 4)) ≤ 𝒢              (𝒜        16) := by
        have hae : ∀ᵐ a ∂μA, a ∈ Set.Icc (1 / 4 : ℝ) 1 := by rw [ae_iff]; exact μA_compl_Icc
        filter_upwards [hae] with a ha
        apply 𝕳                       
        have h1 : (1 / 16 : ℝ) ≤ a / 4 := by linarith [ha.1]
        have hlog := 𝓰               (by norm_num : (0 : ℝ) < 1 / 16) h1
        rw [𝓲            (by norm_num) (by norm_num), 𝔨           , zero_sub] at hlog
        linarith
      calc ∫⁻ a, 𝒢              (-𝒜        (a / 4)) ∂μA
          ≤ ∫⁻ _a, 𝒢              (𝒜        16) ∂μA := lintegral_mono_ae hle_const
        _ = 𝒢              (𝒜        16) * μA 𝓚        := lintegral_const _
        _ < ⊤ := 𝕴                  𝒱                     (measure_lt_top μA _)
    refine ⟨hgLim_meas.aestronglyMeasurable, ?_⟩
    show ∫⁻ p, ‖gLim p‖ₑ ∂(μA.prod μΘ) < ⊤
    have hae_eq : ∀ᵐ p ∂(μA.prod μΘ), ‖gLim p‖ₑ = 𝒢              (-gLim p) := by
      filter_upwards [hnonpos] with p hp
      rw [← ofReal_norm, 𝒵               , abs_of_nonpos hp]
    rw [lintegral_congr_ae hae_eq]
    exact hlt_top
  have hint_lim : ∫ p, gLim p ∂(μA.prod μΘ) = 1 - 3 * 𝒜        2 := by
    rw [integral_prod gLim hgLim_int]
    have hae : ∀ᵐ a ∂μA, (∫ θ, gLim (a, θ) ∂μΘ) = 𝒜        (a / 4) := by
      have ha1 : ∀ᵐ a ∂μA, a ∈ Set.Icc (1 / 4 : ℝ) 1 := by rw [ae_iff]; exact μA_compl_Icc
      filter_upwards [ha1] with a ha
      exact integral_μΘ_log_abs hy ha
    rw [integral_congr_ae hae, integral_μA_eq, integral_log_div_four_mul_w]
  have htendsto : Tendsto (fun n : ℕ => ∫ p, g n p ∂(μA.prod μΘ)) atTop (𝓝 (1 - 3 * 𝒜        2)) := by
    rw [← hint_lim]
    refine tendsto_integral_of_dominated_convergence (bound := fun p => ‖gLim p‖) ?_ ?_ ?_ ?_
    · intro n
      refine (𝔊.comp                   ?_).aestronglyMeasurable
      exact (continuous_abs.measurable.comp (measurable_const.sub continuous_Φ.measurable)).max
        measurable_const
    · exact hgLim_int.norm
    · intro n
      filter_upwards [hbound_le1, hne_ae] with p hp1 hpne
      have habs_pos : 0 < |y - Φ p| := abs_pos.mpr hpne
      have hexp_le1 : 𝒞        (-((n : ℝ) + 1)) ≤ 1 :=
        đ.mpr                   (by linarith [𝓀               (α := ℝ) n])
      have hmax_le1 : max |y - Φ p| (𝒞        (-((n : ℝ) + 1))) ≤ 1 := max_le hp1 hexp_le1
      have hmax_ge : |y - Φ p| ≤ max |y - Φ p| (𝒞        (-((n : ℝ) + 1))) := le_max_left _ _
      have hg_nonpos : g n p ≤ 0 := 𝓯               (lt_of_lt_of_le habs_pos hmax_ge).le hmax_le1
      have hg_ge : gLim p ≤ g n p := 𝓰               habs_pos hmax_ge
      have hlim_nonpos : gLim p ≤ 0 := 𝓯               habs_pos.le hp1
      rw [𝒵               , 𝒵               , abs_of_nonpos hg_nonpos, abs_of_nonpos hlim_nonpos]
      linarith
    · filter_upwards [hne_ae] with p hpne
      have habs_pos : 0 < |y - Φ p| := abs_pos.mpr hpne
      have hexp0 : Tendsto (fun n : ℕ => 𝒞        (-((n : ℝ) + 1))) atTop (𝓝 0) := by
        have hneg : Tendsto (fun n : ℕ => -((n : ℝ) + 1)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact 𝖑.comp                      hneg
      have hev : ∀ᶠ n : ℕ in atTop, 𝒞        (-((n : ℝ) + 1)) ≤ |y - Φ p| :=
        hexp0.eventually (Iic_mem_nhds habs_pos)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      dsimp [g, gLim]
      rw [max_eq_left hn]
  have hev := htendsto.eventually (Iio_mem_nhds (show 1 - 3 * 𝒜        2 < 1 - 3 * 𝒜        2 + ε by linarith))
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨(n : ℝ) + 1, by positivity, ?_⟩
  have hmap_int : ∫ t in Set.Icc (0 : ℝ) 1, 𝒜        (max |y - t| (𝒞        (-((n : ℝ) + 1)))) ∂μ =
      ∫ p, g n p ∂(μA.prod μΘ) := by
    have hae_Icc : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[μ] 𝓚        := by
      rw [ae_eq_set]
      exact ⟨measure_mono_null (fun _ h => h.2 trivial) measure_empty,
        measure_mono_null (fun _ h => h.2) μ_compl_Icc⟩
    rw [setIntegral_congr_set hae_Icc, Measure.restrict_univ, μ]
    have hcont_f : Continuous (fun t : ℝ => 𝒜        (max |y - t| (𝒞        (-((n : ℝ) + 1))))) := by
      refine Continuous.log ?_ fun t => (lt_of_lt_of_le (𝓂            _) (le_max_right _ _)).ne'
      exact (continuous_abs.comp (continuous_const.sub continuous_id)).max continuous_const
    exact integral_map continuous_Φ.measurable.aemeasurable hcont_f.aestronglyMeasurable
  rw [hmap_int]
  exact hn.le

end Erdos704DaviesR1H1R1H2

open Filter MeasureTheory Real Set Topology Erdos704DaviesR1H1R1H2
open scoped BigOperators Classical ENNReal

theorem OMA.Davies704Polynomial.arcsine : OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H1_R1.H2 :=
  ⟨μ, inferInstance, μ_Icc_zero_one, μ_compl_Icc, integral_μ_right, μ_cdf_continuousOn,
    μ_Icc_zero_zero, μ_Icc_zero_quarter_pos, fun _ _ h0 h12 h2 => μ_cdf_slope h0 h12 h2,
    fun _ hy _ hε => log_potential_bound hy hε⟩

end

theorem OMA.solution : OMA.R_Erdos704_erdos_704_variants_davies_lower_R3.H3 := by
  exact OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H1_R1.main
    OMA.Davies704Polynomial.bessel OMA.Davies704Polynomial.arcsine
