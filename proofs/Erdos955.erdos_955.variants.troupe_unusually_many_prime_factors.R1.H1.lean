import OMAReductions.R_Erdos955_erdos_955_variants_troupe_unusually_many_prime_factors_R1
open ArithmeticFunction renaming moebius → 𝒯,cardDistinctFactors → 𝒹,sigma_one_apply → 𝓆,isMultiplicative_sigma → 𝓗,moebius_apply_of_squarefree → 𝔙,zeta_apply → 𝕹,sigma_apply_prime_pow → 𝕺,one_apply → 𝕼,natCoe_apply → 𝕽,mul_apply → 𝕾,moebius_mul_coe_zeta → 𝕿,isMultiplicative_moebius → 𝖀,cardDistinctFactors_apply → 𝖁
open Finset renaming mem_filter → 𝒞,Icc → 𝒥,mem_Icc → 𝒦,sum_congr → 𝒪,sum_le_sum_of_subset_of_nonneg → 𝒰,sum_le_sum → 𝒲,Ioc → 𝒴,mul_sum → 𝒵,card_le_card → 𝒸,Ico → 𝓂,mem_Ioc → 𝓃,card_union_le → 𝓅,mem_powersetCard → 𝓇,sum_filter → 𝓌,range → 𝓑,card_biUnion_le → 𝓒,card_image_of_injective → 𝓓,sum_mul → 𝓖,mem_biUnion → 𝓘,mem_union → 𝓚,mem_singleton → 𝓜,sum_nonneg → 𝓠,mem_product → 𝓩,mem_image → 𝓵,image_subset_iff → 𝓶,prod_dvd_prod_of_subset → 𝓷,sum_comm → 𝓹,mem_Ico → 𝓿,prod_pos → 𝔃,sum_product → 𝔅,sum_Ioc_succ_top → 𝔇,prod_div_distrib → 𝔈,prod_congr → 𝔐,sum_add_distrib → 𝔑,mem_insert_self → 𝔒,sum_image → 𝔖,mem_sigma → 𝔗,mem_range → 𝔘,filter_subset → 𝔛,notMem_empty → 𝔟,mem_powerset → 𝔡,sum_bij → 𝔤,mem_insert_of_mem → 𝔧,sum_empty → 𝔫,sum_const → 𝔬,prod_const_one → 𝔲,mul_prod_erase → 𝔳,single_le_sum → 𝔵,mem_insert → 𝕀,disjoint_singleton_left → 𝕄,mem_coe → 𝕌,filter_eq_empty_iff → 𝕍,disjoint_empty_left → 𝕎,sum_Ico_succ_top → 𝕒,prod_ne_zero_iff → 𝕓,sum_range_succ → 𝕖,sum_singleton → 𝕙,disjoint_left → 𝕚,prod_le_prod → 𝕜,insert_erase → 𝕝,induction_on → 𝕞,Ioc_eq_empty → 𝕟,sum_eq_zero → 𝕡,prod_insert → 𝕢,prod_empty → 𝕦,card_range → 𝕧,card_empty → 𝕨,sum_union → 𝕪,sum_sigma → 𝕫,sum_boole → 𝕬,mem_sdiff → 𝕭,mem_erase → 𝕮,sum_sub_distrib → 𝖗,sum_pos → 𝖘,sum_ite_eq' → 𝖙,sum_insert → 𝖚,sum_eq_single → 𝖛,sum_biUnion → 𝖜,sum_Icc_succ_top → 𝖝,subset_empty → 𝖞,sdiff_subset → 𝖟,range_zero → Ā,range_mono → ā,prod_one_add → Ă,prod_nonneg → ă,prod_filter_mul_prod_filter_not → Ą,prod_Icc_succ_top → ą,not_nonempty_iff_eq_empty → Ć,notMem_erase → ć,mem_inter → Ĉ,le_sup → ĉ,inter_subset_right → Ċ,inter_subset_left → ċ,insert_subset → Č,finite_toSet → č,filter_true_of_mem → Ď,exists_mem_eq_sup → ď,erase_subset → Đ,erase_insert → đ,coe_union → Ē,card_union_of_disjoint → ē,card_powersetCard → Ĕ,card_insert_of_notMem → ĕ,card_image_of_injOn → Ė,card_erase_of_mem → ė,Icc_subset_Icc_right → Ę,Icc_self → ę,Icc_eq_empty → Ě
open Nat renaming totient → 𝒩,prime_of_mem_primeFactors → 𝒬,primesLE → 𝒱,prime_of_mem_primesLE → 𝒳,le_of_dvd → 𝒶,Coprime → 𝒽,mul_div_cancel' → 𝒾,mem_divisors → 𝓀,mem_primesLE → 𝓁,eq_of_mul_eq_mul_right → 𝓈,mul_le_mul_right → 𝓉,mem_primeFactors → 𝓊,pos_of_dvd_of_pos → 𝓍,dvd_of_mem_primeFactors → 𝓎,div_mul_cancel → 𝓏,add_sub_cancel → 𝓐,coprime_mul_iff_right → 𝓔,cast_one → 𝓙,primeCounting → 𝓣,prime_dvd_prime_iff_eq → 𝓥,div_mul_le_self → 𝓦,ordProj_dvd → 𝓧,cast_nonneg → 𝓨,cast_sub → 𝓫,div_pos → 𝓬,squarefree_mul_iff → 𝓰,div_le_div_right → 𝓳,exists_prime_and_dvd → 𝓴,dvd_iff_mod_eq_zero → 𝓸,floor_le → 𝓻,totient_pos → 𝓽,cast_div_le → 𝓾,mul_dvd_mul_left → 𝔁,le_induction → 𝔂,prod_primeFactors_of_squarefree → 𝔉,pos_of_ne_zero → 𝔍,div_dvd_of_dvd → 𝔎,prod_factorization_pow_eq_self → 𝔏,le_floor → 𝔓,le_of_mem_primesLE → 𝔔,primeFactors_prod → 𝔚,sub_one_lt_floor → 𝔜,lt_floor_add_one → 𝔞,choose → 𝔥,mod_mod_of_dvd → 𝔦,support_factorization → 𝔨,prod_primeFactors_dvd → 𝔩,mul_div_right → 𝔪,mod_eq_of_lt → 𝔮,card_Icc → 𝔴,mul_pos → 𝔶,le_succ → 𝔷,one_le_pow → 𝔸,pow_le_pow_left → 𝔹,cast_zero → 𝔾,squarefree_iff_prime_squarefree → 𝕁,lt_div_mul_add → 𝕂,totient_mul_prod_primeFactors → 𝕃,gcd_dvd_right → 𝕆,gcd_dvd_left → 𝕊,div_le_self → 𝕏,coprime_iff_gcd_eq_one → 𝕐,eq_of_mul_eq_mul_left → 𝕔,mul_dvd_mul_iff_left → 𝕕,factorization_prod → 𝕛,le_div_iff_mul_le → 𝕠,zero_le → 𝕣,cast_le → 𝕤,not_dvd_ordCompl → 𝕥,mul_le_mul_left → 𝕩,sub_add_cancel → 𝕱,primeCounting' → 𝕲,factorial_succ → 𝕳,lt_succ_of_le → 𝕵,floor_natCast → 𝕶,factorial_pos → 𝕷,dvd_add_right → 𝕸,totient_mul → 𝖂,le_self_pow → 𝖃,gcd_eq_left → 𝖄,div_add_mod → 𝖅,mul_le_mul → 𝖍,mul_div_le → 𝖎,cast_ofNat → 𝖏,succ_pos → 𝖓,lcm_pos → 𝖔,sub_le → 𝖕,ModEq → 𝖖
open Nat.Prime renaming dvd_iff_one_le_factorization → 𝔯
open Real renaming log → 𝒜,sqrt → 𝒢,exp → 𝒷,log_le_log → 𝒻,log_pos → 𝒿,sqrt_pos → 𝓋,mul_self_sqrt → 𝓛,sqrt_le_sqrt → 𝓢,log_exp → 𝓪,log_nonneg → 𝓭,log_pow → 𝓮,exp_log → 𝓯,sqrt_nonneg → 𝓱,exp_pos → 𝓲,exp_one_lt_d9 → 𝓺,log_lt_log → 𝓼,log_le_sub_one_of_pos → 𝔀,log_sqrt → 𝔄,exp_one_gt_d9 → 𝔊,exp_le_exp → 𝔢,log_div → 𝔣,exp_nat_mul → 𝔭,sqrt_sq → 𝔰,tendsto_log_atTop → 𝔱,sq_sqrt → 𝕘,rpow_natCast → 𝕰,sqrt_one → 𝖉,rpow_mul → 𝖊,log_rpow → 𝖋,log_prod → 𝖌,log_neg → 𝖐,exp_neg → 𝖑,sum_le_exp_of_nonneg → ġ,rpow_pos_of_pos → Ģ,rpow_le_rpow → ģ,log_zero → Ĥ,log_mul → ĥ,dist_eq → Ħ,add_one_le_exp → ħ
open Set renaming InjOn → 𝕗,ncard_le_ncard → 𝕯,mem_ofPred_eq → 𝕴,univ_inter → 𝖆,inter_univ → 𝖇,finite_Iio → 𝖈


/-!
# Upper Tail for Prime Factors of the Sum-of-Proper-Divisors Function

Self-contained elementary proof that for every `ε > 0`, the set of natural numbers `n` satisfying
`(1 + ε) * log (log n) < ω(s(n))` has asymptotic density zero.
-/

open Filter Topology Finset
open scoped ArithmeticFunction ArithmeticFunction.sigma Classical

namespace Erdos955TroupeH1

/- ## Section 1: Elementary Real, Harmonic, and Prime Sum Bounds -/

private lemma log_two_gt_half : (1 / 2 : ℝ) < 𝒜        2 := by
  have h1 : (2 : ℝ) > 𝒷        (1 / 2) := by
    have hsq : 𝒷        (1 / 2) ^ 2 = 𝒷        1 := by
      rw [← 𝔭               ]; norm_num
    have he : 𝒷        1 < 4 := by
      have := 𝓺                 
      linarith
    nlinarith [𝓲            (1 / 2)]
  calc (1 / 2 : ℝ) = 𝒜        (𝒷        (1 / 2)) := (𝓪            _).symm
    _ < 𝒜        2 := 𝓼               (𝓲            _) h1

private lemma log_four_lt_two : 𝒜        4 < 2 := by
  have h1 : (4 : ℝ) < 𝒷        2 := by
    have he : (2.7182818283 : ℝ) < 𝒷        1 := 𝔊                 
    have hsq : 𝒷        2 = 𝒷        1 ^ 2 := by
      rw [← 𝔭               ]; norm_num
    nlinarith
  calc 𝒜        4 < 𝒜        (𝒷        2) := 𝓼               (by norm_num) h1
    _ = 2 := 𝓪            2

private lemma log_log_two_gt_neg_one : (-1 : ℝ) < 𝒜        (𝒜        2) := by
  have h1 : 𝒷        (-1) < 𝒜        2 := by
    have h2 : 𝒷        (-1) < 1 / 2 := by
      rw [𝖑           ]
      have he : (2 : ℝ) < 𝒷        1 := lt_trans (by norm_num) 𝔊                 
      rw [inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) he
    linarith [log_two_gt_half]
  calc (-1 : ℝ) = 𝒜        (𝒷        (-1)) := (𝓪            _).symm
    _ < 𝒜        (𝒜        2) := 𝓼               (𝓲            _) h1

private lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : 𝒜        x ≤ x := by
  linarith [𝔀                          hx]

private lemma sum_Icc_inv_eq_harmonic (N : ℕ) :
    ∑ m ∈ 𝒥          1 N, (1 : ℝ) / (m : ℝ) = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  refine 𝒪                rfl fun m _ => ?_
  rw [one_div]

private lemma sum_Icc_inv_le_one_add_log (N : ℕ) :
    ∑ m ∈ 𝒥          1 N, (1 : ℝ) / (m : ℝ) ≤ 1 + 𝒜        N := by
  rw [sum_Icc_inv_eq_harmonic]
  exact harmonic_le_one_add_log N

private lemma sum_Ioc_inv_sq_le (A B : ℕ) (hA : 1 ≤ A) :
    ∑ m ∈ 𝒴          A B, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / (A : ℝ) := by
  by_cases hAB : B ≤ A
  · simp [𝕟                   (not_lt.mpr hAB)]
  push Not at hAB
  have hterm : ∀ m ∈ 𝒴          A B,
      (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
    intro m hm
    rw [𝓃             ] at hm
    have hm2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      have : 1 ≤ m - 1 := by omega
      positivity
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [𝓫            (by omega), 𝓙           ]
    rw [hcast, div_sub_div _ _ (by linarith) hm_pos.ne']
    rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
    nlinarith
  calc ∑ m ∈ 𝒴          A B, (1 : ℝ) / ((m : ℝ) ^ 2)
      ≤ ∑ m ∈ 𝒴          A B, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) :=
        𝒲                 hterm
    _ = 1 / (A : ℝ) - 1 / (B : ℝ) := by
        have hstep : ∀ k : ℕ, A ≤ k →
            ∑ m ∈ 𝒴          A k, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
              1 / (A : ℝ) - 1 / (k : ℝ) := by
          intro k hk
          induction k, hk using 𝔂                with
          | base => simp
          | succ n hn ih =>
            rw [𝔇                       hn, ih]
            simp only [𝓐                 ]
            ring
        exact hstep B hAB.le
    _ ≤ 1 / (A : ℝ) := by
        have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
        linarith

private lemma sum_Ioc_inv_rpow_three_halves_le (A B : ℕ) (hA : 1 ≤ A) :
    ∑ m ∈ 𝒴          A B, (1 : ℝ) / ((m : ℝ) * 𝒢         m) ≤ 2 / 𝒢         A := by
  by_cases hAB : B ≤ A
  · simp [𝕟                   (not_lt.mpr hAB)]
    positivity
  push Not at hAB
  have hterm : ∀ m ∈ 𝒴          A B,
      (1 : ℝ) / ((m : ℝ) * 𝒢         m) ≤
        2 / 𝒢         ((m - 1 : ℕ) : ℝ) - 2 / 𝒢         (m : ℝ) := by
    intro m hm
    rw [𝓃             ] at hm
    have hm2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      have : 1 ≤ m - 1 := by omega
      positivity
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [𝓫            (by omega), 𝓙           ]
    have hsm : 0 < 𝒢         (m : ℝ) := 𝓋.mpr             hm_pos
    have hsm1 : 0 < 𝒢         ((m - 1 : ℕ) : ℝ) := 𝓋.mpr             hm1_pos
    have hdiff : (𝒢         (m : ℝ) - 𝒢         ((m - 1 : ℕ) : ℝ)) *
        (𝒢         (m : ℝ) + 𝒢         ((m - 1 : ℕ) : ℝ)) = 1 := by
      nlinarith [𝕘            hm_pos.le, 𝕘            hm1_pos.le, hcast]
    have hle : 𝒢         ((m - 1 : ℕ) : ℝ) ≤ 𝒢         (m : ℝ) :=
      𝓢                 (by linarith)
    rw [div_sub_div _ _ hsm1.ne' hsm.ne']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 2 * 𝒢         (m : ℝ) - 𝒢         ((m - 1 : ℕ) : ℝ) * 2 =
        2 * (𝒢         (m : ℝ) - 𝒢         ((m - 1 : ℕ) : ℝ)) := by ring
    rw [h1]
    have h2 : 𝒢         ((m - 1 : ℕ) : ℝ) * 𝒢         (m : ℝ) ≤ (m : ℝ) := by
      calc 𝒢         ((m - 1 : ℕ) : ℝ) * 𝒢         (m : ℝ)
          ≤ 𝒢         (m : ℝ) * 𝒢         (m : ℝ) := by nlinarith
        _ = (m : ℝ) := 𝓛                  hm_pos.le
    have h3 : 1 ≤ 2 * (𝒢         (m : ℝ) - 𝒢         ((m - 1 : ℕ) : ℝ)) * 𝒢         (m : ℝ) := by
      nlinarith
    nlinarith
  calc ∑ m ∈ 𝒴          A B, (1 : ℝ) / ((m : ℝ) * 𝒢         m)
      ≤ ∑ m ∈ 𝒴          A B,
          (2 / 𝒢         ((m - 1 : ℕ) : ℝ) - 2 / 𝒢         (m : ℝ)) :=
        𝒲                 hterm
    _ = 2 / 𝒢         A - 2 / 𝒢         B := by
        have hstep : ∀ k : ℕ, A ≤ k →
            ∑ m ∈ 𝒴          A k,
                (2 / 𝒢         ((m - 1 : ℕ) : ℝ) - 2 / 𝒢         (m : ℝ)) =
              2 / 𝒢         A - 2 / 𝒢         k := by
          intro k hk
          induction k, hk using 𝔂                with
          | base => simp
          | succ n hn ih =>
            rw [𝔇                       hn, ih]
            simp only [𝓐                 ]
            ring
        exact hstep B hAB.le
    _ ≤ 2 / 𝒢         A := by
        have : (0 : ℝ) ≤ 2 / 𝒢         B := by positivity
        linarith

private lemma sum_Ioc_log_div_sq_le (A B : ℕ) (hA : 1 ≤ A) :
    ∑ m ∈ 𝒴          A B, 𝒜        m / ((m : ℝ) ^ 2) ≤ 4 / 𝒢         A := by
  have hle : ∀ m ∈ 𝒴          A B,
      𝒜        m / ((m : ℝ) ^ 2) ≤ 2 * ((1 : ℝ) / ((m : ℝ) * 𝒢         m)) := by
    intro m hm
    rw [𝓃             ] at hm
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := by positivity
    have hsm : 0 < 𝒢         (m : ℝ) := 𝓋.mpr             hm_pos
    have hlog : 𝒜        (m : ℝ) ≤ 2 * 𝒢         (m : ℝ) := by
      have h1 : 𝒜        (𝒢         (m : ℝ)) ≤ 𝒢         (m : ℝ) := log_le_self_of_pos hsm
      rw [𝔄             hm_pos.le] at h1
      linarith
    have hsq : 𝒢         (m : ℝ) * 𝒢         (m : ℝ) = (m : ℝ) := 𝓛                  hm_pos.le
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : 𝒜        (m : ℝ) * ((m : ℝ) * 𝒢         (m : ℝ)) ≤
        (2 * 𝒢         (m : ℝ)) * ((m : ℝ) * 𝒢         (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hlog (by positivity)
    have hrhs : (2 * 𝒢         (m : ℝ)) * ((m : ℝ) * 𝒢         (m : ℝ)) = 2 * (m : ℝ) ^ 2 := by
      nlinarith [hsq]
    linarith
  calc ∑ m ∈ 𝒴          A B, 𝒜        m / ((m : ℝ) ^ 2)
      ≤ ∑ m ∈ 𝒴          A B, 2 * ((1 : ℝ) / ((m : ℝ) * 𝒢         m)) :=
        𝒲                 hle
    _ = 2 * ∑ m ∈ 𝒴          A B, (1 : ℝ) / ((m : ℝ) * 𝒢         m) := by
        rw [← 𝒵             ]
    _ ≤ 2 * (2 / 𝒢         A) := by
        gcongr
        exact sum_Ioc_inv_rpow_three_halves_le A B hA
    _ = 4 / 𝒢         A := by ring

private lemma sum_Icc_inv_mul_log_le (N : ℕ) (hN : 3 ≤ N) :
    ∑ m ∈ 𝒥          3 N, (1 : ℝ) / ((m : ℝ) * 𝒜        m) ≤
      𝒜        (𝒜        N) + 1 := by
  have hterm : ∀ m ∈ 𝒥          3 N,
      (1 : ℝ) / ((m : ℝ) * 𝒜        m) ≤
        𝒜        (𝒜        (m : ℝ)) - 𝒜        (𝒜        ((m - 1 : ℕ) : ℝ)) := by
    intro m hm
    rw [𝒦             ] at hm
    have hm3 : 3 ≤ m := hm.1
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm1_ge2 : (2 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
      have : 2 ≤ m - 1 := by omega
      exact_mod_cast this
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [𝓫            (by omega), 𝓙           ]
    have ha_pos : 0 < 𝒜        ((m - 1 : ℕ) : ℝ) := 𝒿            (by linarith)
    have hb_pos : 0 < 𝒜        (m : ℝ) := 𝒿            (by
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
      linarith)
    have h1 : (1 : ℝ) / (m : ℝ) ≤ 𝒜        (m : ℝ) - 𝒜        ((m - 1 : ℕ) : ℝ) := by
      have hdiv : ((m - 1 : ℕ) : ℝ) / (m : ℝ) = 1 - 1 / (m : ℝ) := by
        rw [hcast]; field_simp
      have hle := 𝔀                          (show 0 < ((m - 1 : ℕ) : ℝ) / (m : ℝ) by positivity)
      rw [𝔣            (by positivity) hm_pos.ne', hdiv] at hle
      linarith
    have h2 : (𝒜        (m : ℝ) - 𝒜        ((m - 1 : ℕ) : ℝ)) / 𝒜        (m : ℝ) ≤
        𝒜        (𝒜        (m : ℝ)) - 𝒜        (𝒜        ((m - 1 : ℕ) : ℝ)) := by
      have hle := 𝔀                         
        (show 0 < 𝒜        ((m - 1 : ℕ) : ℝ) / 𝒜        (m : ℝ) by positivity)
      rw [𝔣            ha_pos.ne' hb_pos.ne'] at hle
      have : 1 - 𝒜        ((m - 1 : ℕ) : ℝ) / 𝒜        (m : ℝ) =
          (𝒜        (m : ℝ) - 𝒜        ((m - 1 : ℕ) : ℝ)) / 𝒜        (m : ℝ) := by
        field_simp
      linarith
    have h3 : (1 : ℝ) / ((m : ℝ) * 𝒜        m) ≤
        (𝒜        (m : ℝ) - 𝒜        ((m - 1 : ℕ) : ℝ)) / 𝒜        (m : ℝ) := by
      rw [show (1 : ℝ) / ((m : ℝ) * 𝒜        m) = (1 / (m : ℝ)) / 𝒜        m by ring]
      exact div_le_div_of_nonneg_right h1 hb_pos.le
    exact h3.trans h2
  calc ∑ m ∈ 𝒥          3 N, (1 : ℝ) / ((m : ℝ) * 𝒜        m)
      ≤ ∑ m ∈ 𝒥          3 N,
          (𝒜        (𝒜        (m : ℝ)) - 𝒜        (𝒜        ((m - 1 : ℕ) : ℝ))) :=
        𝒲                 hterm
    _ = 𝒜        (𝒜        (N : ℝ)) - 𝒜        (𝒜        (2 : ℝ)) := by
        have hstep : ∀ k : ℕ, 2 ≤ k →
            ∑ m ∈ 𝒴          2 k,
                (𝒜        (𝒜        (m : ℝ)) - 𝒜        (𝒜        ((m - 1 : ℕ) : ℝ))) =
              𝒜        (𝒜        (k : ℝ)) - 𝒜        (𝒜        (2 : ℝ)) := by
          intro k hk
          induction k, hk using 𝔂                with
          | base => simp
          | succ n hn ih =>
            rw [𝔇                       hn, ih]
            simp only [𝓐                 ]
            ring
        have hIcc : 𝒥          3 N = 𝒴          2 N := rfl
        rw [hIcc]
        exact hstep N (by omega)
    _ ≤ 𝒜        (𝒜        N) + 1 := by
        linarith [log_log_two_gt_neg_one]

/-- Summation by parts on `Icc a b` for `1 ≤ a ≤ b`. -/
private lemma sum_by_parts_Icc (S f : ℕ → ℝ) (a b : ℕ) (_ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ 𝒥          a b, (S m - S (m - 1)) * f m =
      S b * f b - S (a - 1) * f a +
        ∑ m ∈ 𝓂          a b, S m * (f m - f (m + 1)) := by
  induction b, hab using 𝔂                with
  | base =>
    simp [ę              ]
    ring
  | succ n hn ih =>
    rw [𝖝                       (by omega), 𝕒                       hn, ih]
    simp only [𝓐                 ]
    ring

/-- Mertens first theorem (upper bound) with leading constant 1. -/
private lemma sum_log_div_prime_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ 𝒱            N, 𝒜        p / (p : ℝ) ≤ 𝒜        N + 𝒜        4 := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hfact_le : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by
    exact_mod_cast Nat.factorial_le_pow N
  have hlog_fact_le : 𝒜        (N.factorial : ℝ) ≤ (N : ℝ) * 𝒜        N := by
    calc 𝒜        (N.factorial : ℝ) ≤ 𝒜        ((N : ℝ) ^ N) :=
          𝒻               (by exact_mod_cast 𝕷                 N) hfact_le
      _ = (N : ℝ) * 𝒜        N := 𝓮            (N : ℝ) N
  have hdiv_le : ∀ p ∈ 𝒱            N, N / p ≤ N.factorial.factorization p := by
    intro p hp
    have hpp : p.Prime := 𝒳                         hp
    have hle : p ≤ N := 𝔔                      hp
    rw [Nat.factorization_factorial hpp (Nat.lt_add_one (Nat.log p N))]
    have h1mem : 1 ∈ 𝓂          1 (Nat.log p N + 1) := by
      rw [𝓿             ]
      refine ⟨le_rfl, Nat.lt_add_one_iff.mpr ?_⟩
      exact Nat.le_log_of_pow_le hpp.one_lt (by simpa using hle)
    calc N / p = N / p ^ 1 := by simp
      _ ≤ ∑ i ∈ 𝓂          1 (Nat.log p N + 1), N / p ^ i :=
          𝔵                    (f := fun i => N / p ^ i) (fun _ _ => 𝕣           _) h1mem
  have hprod_dvd : (∏ p ∈ 𝒱            N, p ^ (N / p)) ∣ N.factorial := by
    rw [← Nat.factorization_le_iff_dvd (by
      exact 𝕓.mpr                       fun p hp =>
        pow_ne_zero _ (𝒳                         hp).ne_zero) (Nat.factorial_ne_zero N)]
    intro q
    rw [𝕛                      (fun p hp =>
      pow_ne_zero _ (𝒳                         hp).ne_zero)]
    simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hq : q ∈ 𝒱            N
    · rw [𝖛                    q]
      · rw [(𝒳                         hq).factorization_self, mul_one]
        exact hdiv_le q hq
      · intro p hp hpq
        rw [(𝒳                         hp).factorization,
          Finsupp.single_eq_of_ne (Ne.symm hpq), mul_zero]
      · intro h; exact absurd hq h
    · rw [𝕡                 ]
      · exact 𝕣           _
      · intro p hp
        have hpq : p ≠ q := fun h => hq (h ▸ hp)
        rw [(𝒳                         hp).factorization,
          Finsupp.single_eq_of_ne (Ne.symm hpq), mul_zero]
  have hprod_le : (∏ p ∈ 𝒱            N, (p : ℝ) ^ (N / p)) ≤ (N.factorial : ℝ) := by
    have hnat : ∏ p ∈ 𝒱            N, p ^ (N / p) ≤ N.factorial :=
      𝒶             (𝕷                 N) hprod_dvd
    exact_mod_cast hnat
  have hsum_le : ∑ p ∈ 𝒱            N, ((N / p : ℕ) : ℝ) * 𝒜        p ≤ (N : ℝ) * 𝒜        N := by
    have hlog_prod : ∑ p ∈ 𝒱            N, ((N / p : ℕ) : ℝ) * 𝒜        p =
        𝒜        (∏ p ∈ 𝒱            N, (p : ℝ) ^ (N / p)) := by
      rw [𝖌             (fun p hp =>
        pow_ne_zero _ (by exact_mod_cast (𝒳                         hp).ne_zero))]
      refine 𝒪                rfl fun p _ => ?_
      rw [𝓮           ]
    rw [hlog_prod]
    exact (𝒻               (𝔃               fun p hp =>
      pow_pos (by exact_mod_cast (𝒳                         hp).pos) _) hprod_le).trans
      hlog_fact_le
  have hfloor : ∀ p ∈ 𝒱            N,
      ((N : ℝ) / (p : ℝ) - 1) * 𝒜        p ≤ ((N / p : ℕ) : ℝ) * 𝒜        p := by
    intro p hp
    have hpp : p.Prime := 𝒳                         hp
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlog_nn : 0 ≤ 𝒜        (p : ℝ) := 𝓭               (by exact_mod_cast hpp.one_le)
    have hnat : N < (N / p + 1) * p := by
      have := 𝕂                  hpp.pos (a := N)
      linarith
    have hreal : (N : ℝ) / (p : ℝ) - 1 ≤ ((N / p : ℕ) : ℝ) := by
      have hnatR : (N : ℝ) < (((N / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hnat
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    exact mul_le_mul_of_nonneg_right hreal hlog_nn
  have hstep : (N : ℝ) * (∑ p ∈ 𝒱            N, 𝒜        p / (p : ℝ)) -
      ∑ p ∈ 𝒱            N, 𝒜        p ≤ (N : ℝ) * 𝒜        N := by
    calc (N : ℝ) * (∑ p ∈ 𝒱            N, 𝒜        p / (p : ℝ)) -
            ∑ p ∈ 𝒱            N, 𝒜        p
        = ∑ p ∈ 𝒱            N, ((N : ℝ) / (p : ℝ) - 1) * 𝒜        p := by
          rw [𝒵             , ← 𝖗                     ]
          refine 𝒪                rfl fun p _ => by ring
      _ ≤ ∑ p ∈ 𝒱            N, ((N / p : ℕ) : ℝ) * 𝒜        p :=
          𝒲                 hfloor
      _ ≤ (N : ℝ) * 𝒜        N := hsum_le
  have htheta : ∑ p ∈ 𝒱            N, 𝒜        p ≤ 𝒜        4 * (N : ℝ) := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (𝓨               N)
  have hcomb : (N : ℝ) * (∑ p ∈ 𝒱            N, 𝒜        p / (p : ℝ)) ≤
      (N : ℝ) * (𝒜        N + 𝒜        4) := by
    linarith
  exact le_of_mul_le_mul_left hcomb hN_pos

/-- Mertens second theorem (upper bound) with leading constant 1. -/
private lemma sum_inv_prime_le (N : ℕ) (hN : 3 ≤ N) :
    ∑ p ∈ 𝒱            N, (1 : ℝ) / (p : ℝ) ≤ 𝒜        (𝒜        N) + 10 := by
  let S : ℕ → ℝ := fun m => ∑ p ∈ 𝒱            m, 𝒜        p / (p : ℝ)
  let f : ℕ → ℝ := fun m => (𝒜        (m : ℝ))⁻¹
  have hS_diff : ∀ m : ℕ, 2 ≤ m →
      S m - S (m - 1) = if m.Prime then 𝒜        m / (m : ℝ) else 0 := by
    intro m hm
    have hprev : 𝒱            m =
        (if m.Prime then {m} else ∅) ∪ 𝒱            (m - 1) := by
      ext p
      simp only [𝓁               , 𝓚               ]
      split_ifs with hmp
      · simp only [𝓜                   ]
        constructor
        · rintro ⟨hple, hp⟩
          by_cases hpm : p = m
          · exact Or.inl hpm
          · exact Or.inr ⟨by omega, hp⟩
        · rintro (rfl | ⟨hple, hp⟩)
          · exact ⟨le_rfl, hmp⟩
          · exact ⟨by omega, hp⟩
      · simp only [𝔟                  , false_or]
        constructor
        · rintro ⟨hple, hp⟩
          have hpm : p ≠ m := fun h => hmp (h ▸ hp)
          exact ⟨by omega, hp⟩
        · rintro ⟨hple, hp⟩
          exact ⟨by omega, hp⟩
    have hdisj : Disjoint (if m.Prime then ({m} : Finset ℕ) else ∅) (𝒱            (m - 1)) := by
      split_ifs
      · rw [𝕄                             , 𝓁               ]
        intro h; omega
      · exact 𝕎                          _
    change (∑ p ∈ 𝒱            m, 𝒜        p / (p : ℝ)) -
      (∑ p ∈ 𝒱            (m - 1), 𝒜        p / (p : ℝ)) = _
    rw [hprev, 𝕪                hdisj, add_sub_cancel_right]
    split_ifs <;> simp
  have hrewrite : ∑ p ∈ 𝒱            N, (1 : ℝ) / (p : ℝ) =
      ∑ m ∈ 𝒥          2 N, (S m - S (m - 1)) * f m := by
    have h1 : ∑ m ∈ 𝒥          2 N, (S m - S (m - 1)) * f m =
        ∑ m ∈ (𝒥          2 N).filter Nat.Prime, (1 : ℝ) / (m : ℝ) := by
      rw [𝓌                ]
      refine 𝒪                rfl fun m hm => ?_
      rw [𝒦             ] at hm
      rw [hS_diff m hm.1]
      split_ifs with hmp
      · have hlog_ne : 𝒜        (m : ℝ) ≠ 0 :=
          (𝒿            (by exact_mod_cast hmp.one_lt)).ne'
        simp only [f]
        field_simp [hlog_ne]
      · simp
    rw [h1]
    congr 1
    ext p
    simp only [𝓁               , 𝒞                , 𝒦             ]
    constructor
    · rintro ⟨hple, hp⟩; exact ⟨⟨hp.two_le, hple⟩, hp⟩
    · rintro ⟨⟨_, hple⟩, hp⟩; exact ⟨hple, hp⟩
  rw [hrewrite, sum_by_parts_Icc S f 2 N (by omega) (by omega)]
  have hS1 : S 1 = 0 := by
    simp only [S, Nat.primesLE_eq_filter_Icc_zero]
    apply 𝕡                 
    intro x hx
    rw [𝒞                , 𝒦             ] at hx
    have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl
    · exact absurd hx.2 Nat.not_prime_zero
    · exact absurd hx.2 Nat.not_prime_one
  simp only [Nat.reduceSub, hS1, zero_mul, sub_zero]
  have hSN : S N * f N ≤ 3 := by
    have hlogN : 0 < 𝒜        (N : ℝ) := 𝒿            (by exact_mod_cast (by omega : 1 < N))
    have hlog2N : 𝒜        2 ≤ 𝒜        (N : ℝ) :=
      𝒻               (by norm_num) (by exact_mod_cast (by omega : 2 ≤ N))
    have hS_bd : S N ≤ 𝒜        N + 𝒜        4 := sum_log_div_prime_le N (by omega)
    have hdiv : 𝒜        4 / 𝒜        N ≤ 2 := by
      rw [div_le_iff₀ hlogN]
      have h4 : 𝒜        4 = 2 * 𝒜        2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝓮           ]; norm_num
      linarith
    simp only [f]
    calc S N * (𝒜        N)⁻¹ ≤ (𝒜        N + 𝒜        4) * (𝒜        N)⁻¹ := by
          gcongr
      _ = 1 + 𝒜        4 / 𝒜        N := by field_simp [hlogN.ne']
      _ ≤ 1 + 2 := by linarith
      _ = 3 := by norm_num
  have hsum_bd : ∑ m ∈ 𝓂          2 N, S m * (f m - f (m + 1)) ≤
      𝒜        (𝒜        N) + 7 := by
    have hterm : ∀ m ∈ 𝓂          2 N,
        S m * (f m - f (m + 1)) ≤
          𝒜        4 * (f m - f (m + 1)) +
            𝒜        m * (f m - f (m + 1)) := by
      intro m hm
      rw [𝓿             ] at hm
      have hfm : f (m + 1) ≤ f m := by
        simp only [f]
        have hm_pos : (0 : ℝ) < m := by have : 2 ≤ m := hm.1; positivity
        exact inv_anti₀ (𝒿            (by exact_mod_cast (by omega : 1 < m)))
          (𝒻               hm_pos (by exact_mod_cast 𝔷           m))
      have hS_bd : S m ≤ 𝒜        m + 𝒜        4 := sum_log_div_prime_le m (by omega)
      nlinarith
    have hconst : ∑ m ∈ 𝓂          2 N, 𝒜        4 * (f m - f (m + 1)) ≤ 2 := by
      rw [← 𝒵             ]
      have htel : ∑ m ∈ 𝓂          2 N, (f m - f (m + 1)) = f 2 - f N := by
        have hstep : ∀ k : ℕ, 2 ≤ k →
            ∑ m ∈ 𝓂          2 k, (f m - f (m + 1)) = f 2 - f k := by
          intro k hk
          induction k, hk using 𝔂                with
          | base => simp
          | succ n hn ih =>
            rw [𝕒                       hn, ih]; ring
        exact hstep N (by omega)
      rw [htel]
      have hfN : 0 ≤ f N := by
        simp only [f]
        exact inv_nonneg.mpr (𝓭               (by exact_mod_cast (by omega : 1 ≤ N)))
      have h4 : 𝒜        4 = 2 * 𝒜        2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝓮           ]; norm_num
      have h2 : 𝒜        4 * f 2 = 2 := by
        simp only [f, 𝖏             , h4]
        have hlog2_ne : 𝒜        2 ≠ 0 := (𝒿            (by norm_num)).ne'
        field_simp [hlog2_ne]
      have hlog4_nn : 0 ≤ 𝒜        4 := 𝓭               (by norm_num)
      nlinarith
    have hmain : ∑ m ∈ 𝓂          2 N, 𝒜        m * (f m - f (m + 1)) ≤
        𝒜        (𝒜        N) + 2 := by
      have hsplit : 𝓂          2 N = insert 2 (𝒥          3 (N - 1)) := by
        ext m
        simp only [𝓿             , 𝕀                , 𝒦             ]
        omega
      rw [hsplit, 𝖚                 (by simp)]
      have hm2 : 𝒜        (2 : ℕ) * (f 2 - f (2 + 1)) ≤ 1 := by
        simp only [f, 𝖏             ]
        have hlog2 : 0 < 𝒜        2 := 𝒿            (by norm_num)
        have hlog3 : 0 < 𝒜        (2 + 1 : ℕ) := 𝒿            (by norm_num)
        have : 𝒜        2 * ((𝒜        2)⁻¹ - (𝒜        (2 + 1 : ℕ))⁻¹) =
            1 - 𝒜        2 / 𝒜        (2 + 1 : ℕ) := by field_simp [hlog2.ne']
        rw [this]
        have : 0 ≤ 𝒜        2 / 𝒜        (2 + 1 : ℕ) := by positivity
        linarith
      have hrest : ∑ m ∈ 𝒥          3 (N - 1), 𝒜        m * (f m - f (m + 1)) ≤
          𝒜        (𝒜        N) + 1 := by
        have hsub : 𝒥          3 (N - 1) ⊆ 𝒥          3 N :=
          Ę                           (𝖕          N 1)
        have hle_m : ∀ m ∈ 𝒥          3 (N - 1),
            𝒜        m * (f m - f (m + 1)) ≤ (1 : ℝ) / ((m : ℝ) * 𝒜        m) := by
          intro m hm
          rw [𝒦             ] at hm
          have hm_pos : (0 : ℝ) < m := by have : 3 ≤ m := hm.1; positivity
          have hlm : 0 < 𝒜        (m : ℝ) :=
            𝒿            (by exact_mod_cast (by omega : 1 < m))
          have hlm1 : 0 < 𝒜        ((m + 1 : ℕ) : ℝ) :=
            𝒿            (by exact_mod_cast (by omega : 1 < m + 1))
          have hlm_le : 𝒜        (m : ℝ) ≤ 𝒜        ((m + 1 : ℕ) : ℝ) :=
            𝒻               hm_pos (by exact_mod_cast 𝔷           m)
          have hdiff : 𝒜        ((m + 1 : ℕ) : ℝ) - 𝒜        (m : ℝ) ≤ 1 / (m : ℝ) := by
            have h1 := 𝔀                         
              (show 0 < ((m + 1 : ℕ) : ℝ) / (m : ℝ) by positivity)
            rw [𝔣            (by positivity) hm_pos.ne'] at h1
            have h2 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
              push_cast; field_simp; ring
            linarith
          have hrew : 𝒜        (m : ℝ) * (f m - f (m + 1)) =
              (𝒜        ((m + 1 : ℕ) : ℝ) - 𝒜        (m : ℝ)) / 𝒜        ((m + 1 : ℕ) : ℝ) := by
            simp only [f]
            field_simp [hlm.ne', hlm1.ne']
          rw [hrew]
          calc (𝒜        ((m + 1 : ℕ) : ℝ) - 𝒜        (m : ℝ)) / 𝒜        ((m + 1 : ℕ) : ℝ)
              ≤ (1 / (m : ℝ)) / 𝒜        ((m + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hdiff hlm1.le
            _ ≤ (1 / (m : ℝ)) / 𝒜        (m : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hlm hlm_le
            _ = 1 / ((m : ℝ) * 𝒜        m) := by ring
        calc ∑ m ∈ 𝒥          3 (N - 1), 𝒜        m * (f m - f (m + 1))
            ≤ ∑ m ∈ 𝒥          3 (N - 1), (1 : ℝ) / ((m : ℝ) * 𝒜        m) :=
              𝒲                 hle_m
          _ ≤ ∑ m ∈ 𝒥          3 N, (1 : ℝ) / ((m : ℝ) * 𝒜        m) := by
              refine 𝒰                                     hsub fun m hm _ => ?_
              rw [𝒦             ] at hm
              have : 0 < 𝒜        (m : ℝ) :=
                𝒿            (by exact_mod_cast (by omega : 1 < m))
              positivity
          _ ≤ 𝒜        (𝒜        N) + 1 := sum_Icc_inv_mul_log_le N hN
      linarith
    calc ∑ m ∈ 𝓂          2 N, S m * (f m - f (m + 1))
        ≤ ∑ m ∈ 𝓂          2 N,
            (𝒜        4 * (f m - f (m + 1)) + 𝒜        m * (f m - f (m + 1))) :=
          𝒲                 hterm
      _ = (∑ m ∈ 𝓂          2 N, 𝒜        4 * (f m - f (m + 1))) +
          (∑ m ∈ 𝓂          2 N, 𝒜        m * (f m - f (m + 1))) :=
          𝔑                     
      _ ≤ 2 + (𝒜        (𝒜        N) + 2) := by linarith
      _ ≤ 𝒜        (𝒜        N) + 7 := by linarith
  linarith

private lemma sum_inv_prime_sub_one_le (N : ℕ) (hN : 3 ≤ N) :
    ∑ p ∈ 𝒱            N, (1 : ℝ) / ((p : ℝ) - 1) ≤ 𝒜        (𝒜        N) + 11 := by
  have hdiff : ∑ p ∈ 𝒱            N, ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤ 1 := by
    have hsub : 𝒱            N ⊆ 𝒴          1 N := by
      intro p hp
      rw [𝓃             ]
      exact ⟨(𝒳                         hp).one_lt, 𝔔                      hp⟩
    have hle : ∀ p ∈ 𝒱            N,
        (1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ) ≤ 1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ) := by
      intro p hp
      have hp2 := (𝒳                         hp).two_le
      rw [𝓫            (by omega), 𝓙           ]
    have hnonneg : ∀ m ∈ 𝒴          1 N,
        (0 : ℝ) ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
      intro m hm
      rw [𝓃             ] at hm
      have hm2 : 2 ≤ m := hm.1
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [𝓫            (by omega), 𝓙           ]
      rw [hcast, sub_nonneg]
      exact one_div_le_one_div_of_le (by
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
        linarith) (by linarith)
    calc ∑ p ∈ 𝒱            N, ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ))
        ≤ ∑ p ∈ 𝒱            N, (1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)) :=
          𝒲                 hle
      _ ≤ ∑ m ∈ 𝒴          1 N, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) :=
          𝒰                                     hsub fun m hm _ => hnonneg m hm
      _ = 1 / (1 : ℝ) - 1 / (N : ℝ) := by
          have hstep : ∀ k : ℕ, 1 ≤ k →
              ∑ m ∈ 𝒴          1 k, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
                1 / (1 : ℝ) - 1 / (k : ℝ) := by
            intro k hk
            induction k, hk using 𝔂                with
            | base => simp
            | succ n hn ih =>
              rw [𝔇                       hn, ih]
              simp only [𝓐                 ]
              ring
          exact hstep N (by omega)
      _ ≤ 1 := by
          have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
          linarith
  have hsum : ∑ p ∈ 𝒱            N, (1 : ℝ) / ((p : ℝ) - 1) =
      (∑ p ∈ 𝒱            N, (1 : ℝ) / (p : ℝ)) +
      (∑ p ∈ 𝒱            N, ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ))) := by
    rw [← 𝔑                     ]
    refine 𝒪                rfl fun p _ => by ring
  rw [hsum]
  linarith [sum_inv_prime_le N hN]

private lemma primeCounting_le_six_mul_div_log (x : ℝ) (hx : 4 ≤ x) :
    (𝓣                 ⌊x⌋₊ : ℝ) ≤ 6 * x / 𝒜        x := by
  have hx1 : 1 < x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < 𝒜        x := 𝒿            hx1
  have hpi := Chebyshev.pi_le_log4_mul_div hx1
  have hlog_sqrt : 𝒜        (𝒢         x) = 𝒜        x / 2 := 𝔄             hx_pos.le
  have hsqrt_le : 𝒢         x ≤ 2 * x / 𝒜        x := by
    rw [le_div_iff₀ hlogx]
    have h1 : 𝒜        (𝒢         x) ≤ 𝒢         x :=
      log_le_self_of_pos (𝓋.mpr             hx_pos)
    rw [hlog_sqrt] at h1
    have hsq : 𝒢         x * 𝒢         x = x := 𝓛                  hx_pos.le
    nlinarith [𝓱                x]
  rw [hlog_sqrt, div_div_eq_mul_div] at hpi
  have hlog4 : 𝒜        4 * x * 2 / 𝒜        x ≤ 4 * x / 𝒜        x := by
    apply div_le_div_of_nonneg_right _ hlogx.le
    nlinarith [log_four_lt_two]
  have hsum : 4 * x / 𝒜        x + 2 * x / 𝒜        x = 6 * x / 𝒜        x := by ring
  linarith

private lemma primeCounting_nat_le (n : ℕ) (hn : 4 ≤ n) :
    (𝓣                 n : ℝ) ≤ 6 * (n : ℝ) / 𝒜        n := by
  have h := primeCounting_le_six_mul_div_log (n : ℝ) (by exact_mod_cast hn)
  rwa [𝕶                ] at h

private lemma sum_inv_prime_sq_tail (A B : ℕ) (hA : 4 ≤ A) :
    ∑ p ∈ (𝒱            B).filter (fun p => A < p), (1 : ℝ) / ((p : ℝ) ^ 2) ≤
      24 / ((A : ℝ) * 𝒜        A) := by
  by_cases hAB : B ≤ A
  · have hemp : (𝒱            B).filter (fun p => A < p) = ∅ := by
      rw [𝕍                         ]
      intro p hp
      have := 𝔔                      hp
      omega
    rw [hemp, 𝔫               ]
    have hlogA : 0 < 𝒜        (A : ℝ) := 𝒿            (by exact_mod_cast (by omega : 1 < A))
    positivity
  push Not at hAB
  let P : ℕ → ℝ := fun m => (𝓣                 m : ℝ)
  let f : ℕ → ℝ := fun m => (1 : ℝ) / ((m : ℝ) ^ 2)
  have hP_diff : ∀ m : ℕ, 1 ≤ m →
      P m - P (m - 1) = if m.Prime then 1 else 0 := by
    intro m hm
    have hstep : 𝓣                 m = 𝓣                 (m - 1) + if m.Prime then 1 else 0 := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq]
      rw [𝓣                , 𝕲                 , Nat.count_succ]
      simp only [𝓣                , 𝕲                 , 𝕱                  hm]
    simp only [P, hstep]
    split_ifs <;> push_cast <;> ring
  have hrewrite : ∑ p ∈ (𝒱            B).filter (fun p => A < p), (1 : ℝ) / ((p : ℝ) ^ 2) =
      ∑ m ∈ 𝒥          (A + 1) B, (P m - P (m - 1)) * f m := by
    have h1 : ∑ m ∈ 𝒥          (A + 1) B, (P m - P (m - 1)) * f m =
        ∑ m ∈ (𝒥          (A + 1) B).filter Nat.Prime, f m := by
      rw [𝓌                ]
      refine 𝒪                rfl fun m hm => ?_
      rw [𝒦             ] at hm
      rw [hP_diff m (by omega)]
      split_ifs <;> simp
    rw [h1]
    congr 1
    ext p
    simp only [𝒞                , 𝓁               , 𝒦             ]
    constructor
    · rintro ⟨⟨hpB, hp⟩, hAp⟩; exact ⟨⟨by omega, hpB⟩, hp⟩
    · rintro ⟨⟨hAp, hpB⟩, hp⟩; exact ⟨⟨hpB, hp⟩, by omega⟩
  rw [hrewrite, sum_by_parts_Icc P f (A + 1) B (by omega) hAB]
  have hlogA : 0 < 𝒜        (A : ℝ) := 𝒿            (by exact_mod_cast (by omega : 1 < A))
  have hlogB : 0 < 𝒜        (B : ℝ) := 𝒿            (by exact_mod_cast (by omega : 1 < B))
  have hPB : P B * f B ≤ 6 / ((A : ℝ) * 𝒜        A) := by
    have h1 : P B ≤ 6 * (B : ℝ) / 𝒜        B := primeCounting_nat_le B (by omega)
    have h2 : (A : ℝ) * 𝒜        A ≤ (B : ℝ) * 𝒜        B := by
      have hAB_R : (A : ℝ) ≤ B := by exact_mod_cast hAB.le
      have hlogAB : 𝒜        (A : ℝ) ≤ 𝒜        B := 𝒻               (by positivity) hAB_R
      nlinarith
    have hB_pos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
    simp only [f]
    calc P B * (1 / (B : ℝ) ^ 2)
        ≤ (6 * (B : ℝ) / 𝒜        B) * (1 / (B : ℝ) ^ 2) := by gcongr
      _ = 6 / ((B : ℝ) * 𝒜        B) := by
          field_simp [hB_pos.ne', hlogB.ne']
      _ ≤ 6 / ((A : ℝ) * 𝒜        A) := by
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
  have hneg : 0 ≤ P (A + 1 - 1) * f (A + 1) := by
    simp only [P, f]
    positivity
  have hsum : ∑ m ∈ 𝓂          (A + 1) B, P m * (f m - f (m + 1)) ≤
      18 / ((A : ℝ) * 𝒜        A) := by
    have hterm : ∀ m ∈ 𝓂          (A + 1) B,
        P m * (f m - f (m + 1)) ≤ (18 / 𝒜        A) * ((1 : ℝ) / ((m : ℝ) ^ 2)) := by
      intro m hm
      rw [𝓿             ] at hm
      have hm4 : 4 ≤ m := by omega
      have hm_pos : (0 : ℝ) < m := by positivity
      have hlogm : 𝒜        (A : ℝ) ≤ 𝒜        (m : ℝ) :=
        𝒻               (by positivity) (by exact_mod_cast (by omega : A ≤ m))
      have hPm : P m ≤ 6 * (m : ℝ) / 𝒜        A := by
        calc P m ≤ 6 * (m : ℝ) / 𝒜        m := primeCounting_nat_le m hm4
          _ ≤ 6 * (m : ℝ) / 𝒜        A :=
              div_le_div_of_nonneg_left (by positivity) hlogA hlogm
      have hfdiff : f m - f (m + 1) ≤ 3 / ((m : ℝ) ^ 3) := by
        simp only [f]
        have hrew : 1 / (m : ℝ) ^ 2 - 1 / ((m + 1 : ℕ) : ℝ) ^ 2 =
            (2 * (m : ℝ) + 1) / ((m : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
          push_cast; field_simp; ring
        rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      have hdiff_nn : 0 ≤ f m - f (m + 1) := by
        simp only [f, sub_nonneg]
        apply one_div_le_one_div_of_le (by positivity)
        have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast 𝔷           m
        nlinarith
      calc P m * (f m - f (m + 1))
          ≤ (6 * (m : ℝ) / 𝒜        A) * (3 / ((m : ℝ) ^ 3)) := by
            exact mul_le_mul hPm hfdiff hdiff_nn (by positivity)
        _ = (18 / 𝒜        A) * (1 / ((m : ℝ) ^ 2)) := by
            field_simp [hm_pos.ne', hlogA.ne']
            ring
    calc ∑ m ∈ 𝓂          (A + 1) B, P m * (f m - f (m + 1))
        ≤ ∑ m ∈ 𝓂          (A + 1) B, (18 / 𝒜        A) * ((1 : ℝ) / ((m : ℝ) ^ 2)) :=
          𝒲                 hterm
      _ = (18 / 𝒜        A) * ∑ m ∈ 𝓂          (A + 1) B, (1 : ℝ) / ((m : ℝ) ^ 2) := by
          rw [← 𝒵             ]
      _ ≤ (18 / 𝒜        A) * ∑ m ∈ 𝒴          A B, (1 : ℝ) / ((m : ℝ) ^ 2) := by
          gcongr
          intro m hm
          rw [𝓿             ] at hm
          rw [𝓃             ]; omega
      _ ≤ (18 / 𝒜        A) * (1 / (A : ℝ)) := by
          gcongr
          exact sum_Ioc_inv_sq_le A B (by omega)
      _ = 18 / ((A : ℝ) * 𝒜        A) := by ring
  have h24 : 6 / ((A : ℝ) * 𝒜        A) + 18 / ((A : ℝ) * 𝒜        A) =
      24 / ((A : ℝ) * 𝒜        A) := by ring
  linarith

/- ## Section 2: Selberg Upper Bound Sieve and Brun-Titchmarsh Inequality -/

private lemma squarefree_totient_eq_prod (m : ℕ) (hm : Squarefree m) :
    𝒩           m = ∏ p ∈ m.primeFactors, (p - 1) := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have hrad : ∏ p ∈ m.primeFactors, p = m := 𝔉                                   hm
  have hmul := 𝕃                                 m
  rw [hrad] at hmul
  exact 𝓈                          (𝔍                  hm0) (by linarith)

private lemma real_div_totient_eq_prod (d : ℕ) (hd : 1 ≤ d) :
    (d : ℝ) / (𝒩           d : ℝ) =
      ∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have hphi_pos : (0 : ℝ) < 𝒩           d := by
    exact_mod_cast 𝓽.mpr               (by omega)
  have hmul := 𝕃                                 d
  have hmulR : (𝒩           d : ℝ) * ∏ p ∈ d.primeFactors, (p : ℝ) =
      (d : ℝ) * ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    have h1 : ((𝒩           d * ∏ p ∈ d.primeFactors, p : ℕ) : ℝ) =
        ((d * ∏ p ∈ d.primeFactors, (p - 1) : ℕ) : ℝ) := by exact_mod_cast hmul
    push_cast at h1
    convert h1 using 2
    refine 𝔐                 rfl fun p hp => ?_
    rw [𝓫            (𝒬                             hp).one_le, 𝓙           ]
  have hden_ne : (∏ p ∈ d.primeFactors, ((p : ℝ) - 1)) ≠ 0 := by
    refine 𝕓.mpr                       fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒬                             hp).two_le
    linarith
  rw [𝔈                      , div_eq_div_iff hphi_pos.ne' hden_ne]
  linarith

private lemma squarefree_div_totient_eq_sum_divisors (r : ℕ) (hr : Squarefree r) :
    (r : ℝ) / (𝒩           r : ℝ) = ∑ u ∈ r.divisors, (1 : ℝ) / (𝒩           u : ℝ) := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hrad : ∏ p ∈ r.primeFactors, p = r := 𝔉                                   hr
  rw [real_div_totient_eq_prod r (𝔍                  hr0)]
  have hprod : ∏ p ∈ r.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
      ∏ p ∈ r.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
    refine 𝔐                 rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒬                             hp).two_le
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
    ring
  rw [hprod, Ă                  ]
  refine 𝔤              (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
  · intro s hs
    rw [𝔡                  ] at hs
    rw [𝓀               ]
    refine ⟨?_, hr0⟩
    rw [← hrad]
    exact 𝓷                              s r.primeFactors id hs
  · intro s1 hs1 s2 hs2 heq
    rw [𝔡                  ] at hs1 hs2
    have hpf : ∀ s ⊆ r.primeFactors, (∏ p ∈ s, p).primeFactors = s := fun s hs =>
      𝔚                     (fun p hp => 𝒬                             (hs hp))
    rw [← hpf s1 hs1, ← hpf s2 hs2, heq]
  · intro u hu
    rw [𝓀               ] at hu
    have hu_sq : Squarefree u := hr.squarefree_of_dvd hu.1
    refine ⟨u.primeFactors, ?_, 𝔉                                   hu_sq⟩
    rw [𝔡                  ]
    exact Nat.primeFactors_mono hu.1 hr0
  · intro s hs
    rw [𝔡                  ] at hs
    have h1 : ∀ p ∈ s, p.Prime := fun p hp => 𝒬                             (hs hp)
    have hsq : Squarefree (∏ p ∈ s, p) := by
      refine hr.squarefree_of_dvd ?_
      rw [← hrad]
      exact 𝓷                              s r.primeFactors id hs
    have hpf : (∏ p ∈ s, p).primeFactors = s := 𝔚                     h1
    rw [squarefree_totient_eq_prod _ hsq, hpf]
    push_cast
    rw [𝔈                      , 𝔲                    ]
    congr 1
    refine 𝔐                 rfl fun p hp => ?_
    rw [𝓫            (h1 p hp).one_le, 𝓙           ]

private lemma geom_sum_inv_prime_le (p z : ℕ) (hp : p.Prime) :
    ∑ j ∈ 𝓑            (z + 1), ((1 : ℝ) / (p : ℝ)) ^ j ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have h1 : (1 - (1 : ℝ) / (p : ℝ)) * ∑ j ∈ 𝓑            (z + 1), ((1 : ℝ) / (p : ℝ)) ^ j =
      1 - ((1 : ℝ) / (p : ℝ)) ^ (z + 1) := by
    rw [mul_comm, geom_sum_mul_neg]
  have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
    rw [sub_pos, div_lt_one hp_pos]; linarith
  have hpow_nn : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (z + 1) := by positivity
  have hrew : (p : ℝ) / ((p : ℝ) - 1) = 1 / (1 - (1 : ℝ) / (p : ℝ)) := by
    field_simp [hp_pos.ne', show (p : ℝ) - 1 ≠ 0 by linarith]
  rw [hrew, le_div_iff₀ hpos]
  linarith

private lemma geom_sum_Icc_inv_prime_le (p z : ℕ) (hp : p.Prime) :
    ∑ j ∈ 𝒥          1 z, ((1 : ℝ) / (p : ℝ)) ^ j ≤ 1 / ((p : ℝ) - 1) := by
  by_cases hz : z = 0
  · subst hz; simp only [Ě                   (by decide : ¬ 1 ≤ 0), 𝔫               ]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    exact one_div_nonneg.mpr (by linarith)
  have hrew : ∑ j ∈ 𝒥          1 z, ((1 : ℝ) / (p : ℝ)) ^ j =
      ((1 : ℝ) / (p : ℝ)) * ∑ j ∈ 𝓑            z, ((1 : ℝ) / (p : ℝ)) ^ j := by
    rw [𝒵             ]
    refine 𝔤              (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [𝒦             ] at hj; rw [𝔘               ]; omega
    · intro j1 hj1 j2 hj2 heq
      rw [𝒦             ] at hj1 hj2; omega
    · intro k hk; rw [𝔘               ] at hk
      exact ⟨k + 1, 𝒦.mpr              ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [𝒦             ] at hj
      have hj_eq : j = (j - 1) + 1 := by omega
      conv_lhs => rw [hj_eq, pow_succ']
  rw [hrew]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hsub : ∑ j ∈ 𝓑            z, ((1 : ℝ) / (p : ℝ)) ^ j ≤
      ∑ j ∈ 𝓑            (z + 1), ((1 : ℝ) / (p : ℝ)) ^ j := by
    refine 𝒰                                     (ā                 (𝔷           z))
      (fun _ _ _ => by positivity)
  calc ((1 : ℝ) / (p : ℝ)) * ∑ j ∈ 𝓑            z, ((1 : ℝ) / (p : ℝ)) ^ j
      ≤ ((1 : ℝ) / (p : ℝ)) * ((p : ℝ) / ((p : ℝ) - 1)) := by
        gcongr
        exact hsub.trans (geom_sum_inv_prime_le p z hp)
    _ = 1 / ((p : ℝ) - 1) := by field_simp [show (p : ℝ) ≠ 0 by linarith]

private lemma prime_pow_factorization_lt (n p z : ℕ) (hn : 1 ≤ n) (hnz : n ≤ z) (hp : p.Prime) :
    n.factorization p ≤ z := by
  have hpow : p ^ (n.factorization p) ≤ n :=
    𝒶             (by omega) (𝓧               n p)
  have hlt : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
  have h2p : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
    𝔹                   hp.two_le _
  omega

private lemma sum_inv_smooth_le_prod (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) (z : ℕ) :
    ∑ b ∈ (𝒥          1 z).filter (fun b => b.primeFactors ⊆ F), (1 : ℝ) / (b : ℝ) ≤
      ∏ p ∈ F, (p : ℝ) / ((p : ℝ) - 1) := by
  induction F using 𝕞                   with
  | empty =>
    rw [𝕦                ]
    have hsub : (𝒥          1 z).filter (fun b => b.primeFactors ⊆ ∅) ⊆ {1} := by
      intro b hb
      rw [𝒞                , 𝒦             ] at hb
      rw [𝓜                   ]
      have hemp : b.primeFactors = ∅ := 𝖞.mp                   hb.2
      by_contra hne
      have hb2 : 2 ≤ b := by omega
      obtain ⟨p, hp, hpdvd⟩ := 𝓴                        (by omega : b ≠ 1)
      have hmem : p ∈ b.primeFactors := 𝓊.mpr                    ⟨hp, hpdvd, by omega⟩
      rw [hemp] at hmem
      exact 𝔟                   p hmem
    calc ∑ b ∈ (𝒥          1 z).filter (fun b => b.primeFactors ⊆ ∅), (1 : ℝ) / (b : ℝ)
        ≤ ∑ b ∈ ({1} : Finset ℕ), (1 : ℝ) / (b : ℝ) :=
          𝒰                                     hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | @insert p s hps ih =>
    have hp : p.Prime := hF p (𝔒                      p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hF q (𝔧                        hq)
    rw [𝕢                  hps]
    let S1 := (𝒥          1 z).filter (fun b => b.primeFactors ⊆ insert p s)
    let S0 := (𝒥          1 z).filter (fun b => b.primeFactors ⊆ s)
    have hinj : ∑ b ∈ S1, (1 : ℝ) / (b : ℝ) ≤
        ∑ x ∈ 𝓑            (z + 1) ×ˢ S0,
          ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) := by
      let phi : ℕ → ℕ × ℕ := fun b => (b.factorization p, b / p ^ (b.factorization p))
      have hmaps : ∀ b ∈ S1, phi b ∈ 𝓑            (z + 1) ×ˢ S0 := by
        intro b hb
        simp only [S1, 𝒞                , 𝒦             ] at hb
        rw [𝓩                 , 𝔘               ]
        refine ⟨𝕵                 (prime_pow_factorization_lt b p z hb.1.1 hb.1.2 hp), ?_⟩
        simp only [S0, 𝒞                , 𝒦             ]
        have hdvd : p ^ (b.factorization p) ∣ b := 𝓧               b p
        have hpos : 0 < b / p ^ (b.factorization p) :=
          𝓬           (𝒶             (by omega) hdvd) (pow_pos hp.pos _)
        have hle : b / p ^ (b.factorization p) ≤ z := (𝕏               b _).trans hb.1.2
        refine ⟨⟨hpos, hle⟩, ?_⟩
        intro q hq
        have hqp : q.Prime := 𝒬                             hq
        have hqdvd_quot : q ∣ b / p ^ (b.factorization p) := 𝓎                           hq
        have hqdvd_b : q ∣ b := hqdvd_quot.trans (𝔎                  hdvd)
        have hqmem : q ∈ insert p s := hb.2 (𝓊.mpr                    ⟨hqp, hqdvd_b, by omega⟩)
        rcases 𝕀.mp                 hqmem with rfl | hqs
        · exfalso
          exact 𝕥                    hp (by omega) hqdvd_quot
        · exact hqs
      have hinj_phi : 𝕗         phi S1 := by
        intro b1 hb1 b2 hb2 heq
        simp only [phi, Prod.mk.injEq] at heq
        have h1 := 𝒾                   (𝓧               b1 p)
        have h2 := 𝒾                   (𝓧               b2 p)
        rw [← h1, ← h2, heq.2, heq.1]
      have hval : ∀ b ∈ S1,
          (1 : ℝ) / (b : ℝ) = ((1 : ℝ) / (p : ℝ)) ^ (phi b).1 * ((1 : ℝ) / ((phi b).2 : ℝ)) := by
        intro b hb
        simp only [phi]
        have hmul := 𝒾                   (𝓧               b p)
        have hmulR : (b : ℝ) = (p : ℝ) ^ (b.factorization p) * ((b / p ^ (b.factorization p) : ℕ) : ℝ) := by
          exact_mod_cast hmul.symm
        rw [hmulR, one_div_pow, one_div_mul_one_div]
      calc ∑ b ∈ S1, (1 : ℝ) / (b : ℝ)
          = ∑ b ∈ S1, ((1 : ℝ) / (p : ℝ)) ^ (phi b).1 * ((1 : ℝ) / ((phi b).2 : ℝ)) :=
            𝒪                rfl hval
        _ = ∑ x ∈ S1.image phi, ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) :=
            (𝔖                (f := fun x : ℕ × ℕ => ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)))
              (fun a ha b hb h => hinj_phi ha hb h)).symm
        _ ≤ ∑ x ∈ 𝓑            (z + 1) ×ˢ S0,
              ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) :=
            𝒰                                    
              (𝓶.mpr                       hmaps) (fun _ _ _ => by positivity)
    calc ∑ b ∈ S1, (1 : ℝ) / (b : ℝ)
        ≤ ∑ x ∈ 𝓑            (z + 1) ×ˢ S0,
            ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) := hinj
      _ = (∑ j ∈ 𝓑            (z + 1), ((1 : ℝ) / (p : ℝ)) ^ j) *
            (∑ b ∈ S0, (1 : ℝ) / (b : ℝ)) := by
          simp only [𝔅                 ]
          rw [𝓖             ]
          refine 𝒪                rfl fun j _ => (𝒵              ..).symm
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) * ∏ q ∈ s, (q : ℝ) / ((q : ℝ) - 1) := by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
          apply mul_le_mul (geom_sum_inv_prime_le p z hp) (ih hs)
            (𝓠                 fun _ _ => by positivity)
            (div_nonneg (by linarith) (by linarith))

private lemma sum_inv_same_primeFactors_le_prod (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) (z : ℕ) :
    ∑ a ∈ (𝒥          1 z).filter (fun a => a.primeFactors = F), (1 : ℝ) / (a : ℝ) ≤
      ∏ p ∈ F, (1 : ℝ) / ((p : ℝ) - 1) := by
  induction F using 𝕞                   with
  | empty =>
    rw [𝕦                ]
    have hsub : (𝒥          1 z).filter (fun a => a.primeFactors = ∅) ⊆ {1} := by
      intro a ha
      rw [𝒞                , 𝒦             ] at ha
      rw [𝓜                   ]
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := 𝓴                        (by omega : a ≠ 1)
      have hmem : p ∈ a.primeFactors := 𝓊.mpr                    ⟨hp, hpdvd, by omega⟩
      rw [ha.2] at hmem
      exact 𝔟                   p hmem
    calc ∑ a ∈ (𝒥          1 z).filter (fun a => a.primeFactors = ∅), (1 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ ({1} : Finset ℕ), (1 : ℝ) / (a : ℝ) :=
          𝒰                                     hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | @insert p s hps ih =>
    have hp : p.Prime := hF p (𝔒                      p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hF q (𝔧                        hq)
    rw [𝕢                  hps]
    let S1 := (𝒥          1 z).filter (fun a => a.primeFactors = insert p s)
    let S0 := (𝒥          1 z).filter (fun a => a.primeFactors = s)
    let phi : ℕ → ℕ × ℕ := fun a => (a.factorization p, a / p ^ (a.factorization p))
    have hmaps : ∀ a ∈ S1, phi a ∈ 𝒥          1 z ×ˢ S0 := by
      intro a ha
      simp only [S1, 𝒞                , 𝒦             ] at ha
      rw [𝓩                 , 𝒦             ]
      have hpmem : p ∈ a.primeFactors := by rw [ha.2]; exact 𝔒                      p s
      have hpdvd : p ∣ a := 𝓎                           hpmem
      have hfac_pos : 1 ≤ a.factorization p := by
        have hne : a.factorization p ≠ 0 :=
          (𝔯                                      hp (by omega)).mp hpdvd |> Nat.pos_iff_ne_zero.mp
        omega
      refine ⟨⟨hfac_pos, prime_pow_factorization_lt a p z ha.1.1 ha.1.2 hp⟩, ?_⟩
      simp only [S0, 𝒞                , 𝒦             ]
      have hdvd : p ^ (a.factorization p) ∣ a := 𝓧               a p
      have hpos : 0 < a / p ^ (a.factorization p) :=
        𝓬           (𝒶             (by omega) hdvd) (pow_pos hp.pos _)
      have hle : a / p ^ (a.factorization p) ≤ z := (𝕏               a _).trans ha.1.2
      refine ⟨⟨hpos, hle⟩, ?_⟩
      ext q
      constructor
      · intro hq
        have hqp : q.Prime := 𝒬                             hq
        have hqdvd_quot : q ∣ a / p ^ (a.factorization p) := 𝓎                           hq
        have hqdvd_a : q ∣ a := hqdvd_quot.trans (𝔎                  hdvd)
        have hqmem : q ∈ insert p s := by
          rw [← ha.2]; exact 𝓊.mpr                    ⟨hqp, hqdvd_a, by omega⟩
        rcases 𝕀.mp                 hqmem with rfl | hqs
        · exfalso
          exact 𝕥                    hp (by omega) hqdvd_quot
        · exact hqs
      · intro hqs
        have hqp : q.Prime := hs q hqs
        have hqne : q ≠ p := fun h => hps (h ▸ hqs)
        have hqmem : q ∈ a.primeFactors := by rw [ha.2]; exact 𝔧                        hqs
        have hqdvd_a : q ∣ a := 𝓎                           hqmem
        have hcop : 𝒽           q (p ^ (a.factorization p)) :=
          (hqp.coprime_iff_not_dvd.mpr fun h => hqne ((𝓥                          hqp hp).mp h)).pow_right _
        have hmul : p ^ (a.factorization p) * (a / p ^ (a.factorization p)) = a :=
          𝒾                   hdvd
        have hqdvd_quot : q ∣ a / p ^ (a.factorization p) := by
          rw [← hmul] at hqdvd_a
          exact hcop.dvd_of_dvd_mul_left hqdvd_a
        exact 𝓊.mpr                    ⟨hqp, hqdvd_quot, hpos.ne'⟩
    have hinj_phi : 𝕗         phi S1 := by
      intro a1 ha1 a2 ha2 heq
      simp only [phi, Prod.mk.injEq] at heq
      have h1 := 𝒾                   (𝓧               a1 p)
      have h2 := 𝒾                   (𝓧               a2 p)
      rw [← h1, ← h2, heq.2, heq.1]
    have hval : ∀ a ∈ S1,
        (1 : ℝ) / (a : ℝ) = ((1 : ℝ) / (p : ℝ)) ^ (phi a).1 * ((1 : ℝ) / ((phi a).2 : ℝ)) := by
      intro a ha
      simp only [phi]
      have hmul := 𝒾                   (𝓧               a p)
      have hmulR : (a : ℝ) = (p : ℝ) ^ (a.factorization p) * ((a / p ^ (a.factorization p) : ℕ) : ℝ) := by
        exact_mod_cast hmul.symm
      rw [hmulR, one_div_pow, one_div_mul_one_div]
    calc ∑ a ∈ S1, (1 : ℝ) / (a : ℝ)
        = ∑ a ∈ S1, ((1 : ℝ) / (p : ℝ)) ^ (phi a).1 * ((1 : ℝ) / ((phi a).2 : ℝ)) :=
          𝒪                rfl hval
      _ = ∑ x ∈ S1.image phi, ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) :=
          (𝔖                (f := fun x : ℕ × ℕ => ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)))
            (fun a ha b hb h => hinj_phi ha hb h)).symm
      _ ≤ ∑ x ∈ 𝒥          1 z ×ˢ S0,
            ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) :=
          𝒰                                    
            (𝓶.mpr                       hmaps) (fun _ _ _ => by positivity)
      _ = (∑ j ∈ 𝒥          1 z, ((1 : ℝ) / (p : ℝ)) ^ j) *
            (∑ a ∈ S0, (1 : ℝ) / (a : ℝ)) := by
          simp only [𝔅                 ]
          rw [𝓖             ]
          refine 𝒪                rfl fun j _ => (𝒵              ..).symm
      _ ≤ (1 / ((p : ℝ) - 1)) * ∏ q ∈ s, (1 : ℝ) / ((q : ℝ) - 1) := by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
          apply mul_le_mul (geom_sum_Icc_inv_prime_le p z hp) (ih hs)
            (𝓠                 fun _ _ => by positivity)
            (div_nonneg zero_le_one (by linarith))

private lemma selberg_G_lower_bound (z d : ℕ) (_hz : 1 ≤ z) (hd : 1 ≤ d) :
    𝒜        ((z + 1 : ℕ) : ℝ) ≤
      ((d : ℝ) / (𝒩           d : ℝ)) *
        ∑ m ∈ (𝒥          1 z).filter (fun m => Squarefree m ∧ 𝒽           m d),
          (1 : ℝ) / (𝒩           m : ℝ) := by
  let S := (𝒥          1 z).filter (fun m => Squarefree m ∧ 𝒽           m d)
  let B := (𝒥          1 z).filter (fun b => b.primeFactors ⊆ d.primeFactors)
  let A : ℕ → Finset ℕ := fun m => (𝒥          1 z).filter (fun a => a.primeFactors = m.primeFactors)
  have hB : ∑ b ∈ B, (1 : ℝ) / (b : ℝ) ≤ (d : ℝ) / (𝒩           d : ℝ) := by
    rw [real_div_totient_eq_prod d hd]
    exact sum_inv_smooth_le_prod d.primeFactors (fun p hp => 𝒬                             hp) z
  have hA : ∀ m ∈ S, ∑ a ∈ A m, (1 : ℝ) / (a : ℝ) ≤ (1 : ℝ) / (𝒩           m : ℝ) := by
    intro m hm
    simp only [S, 𝒞                ] at hm
    rw [squarefree_totient_eq_prod m hm.2.1]
    have hprod_eq : (1 : ℝ) / ((∏ p ∈ m.primeFactors, (p - 1) : ℕ) : ℝ) =
        ∏ p ∈ m.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) := by
      push_cast
      rw [𝔈                      , 𝔲                    ]
      congr 1
      refine 𝔐                 rfl fun p hp => ?_
      rw [𝓫            (𝒬                             hp).one_le, 𝓙           ]
    rw [hprod_eq]
    exact sum_inv_same_primeFactors_le_prod m.primeFactors
      (fun p hp => 𝒬                             hp) z
  let bPart : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors.filter (· ∣ d), p ^ (n.factorization p)
  let aPart : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ d), p ^ (n.factorization p)
  let radA : ℕ → ℕ := fun n => ∏ p ∈ (aPart n).primeFactors, p
  let psi : ℕ → ℕ × ℕ × ℕ := fun n => (bPart n, radA n, aPart n)
  have hmul_ba : ∀ n ∈ 𝒥          1 z, bPart n * aPart n = n := by
    intro n hn
    rw [𝒦             ] at hn
    dsimp only [bPart, aPart]
    rw [Ą                                     ]
    have h := 𝔏                                  (by omega : n ≠ 0)
    rw [Finsupp.prod] at h
    simpa [𝔨                        ] using h
  have hmaps : ∀ n ∈ 𝒥          1 z,
      psi n ∈ B ×ˢ (S.biUnion fun m => ({m} : Finset ℕ) ×ˢ A m) := by
    intro n hn
    rw [𝒦             ] at hn
    have hba := hmul_ba n (𝒦.mpr              hn)
    have hb_pos : 1 ≤ bPart n := by
      have : 0 < bPart n := 𝔃               fun p hp =>
        pow_pos (𝒬                             (𝒞.mp                 hp).1).pos _
      omega
    have ha_pos : 1 ≤ aPart n := by
      have : 0 < aPart n := 𝔃               fun p hp =>
        pow_pos (𝒬                             (𝒞.mp                 hp).1).pos _
      omega
    have hb_le : bPart n ≤ z := by nlinarith
    have ha_le : aPart n ≤ z := by nlinarith
    have hb_mem : bPart n ∈ B := by
      simp only [B, 𝒞                , 𝒦             ]
      refine ⟨⟨hb_pos, hb_le⟩, fun q hq => ?_⟩
      have hqp : q.Prime := 𝒬                             hq
      have hqdvd : q ∣ bPart n := 𝓎                           hq
      rw [hqp.prime.dvd_finsetProd_iff] at hqdvd
      obtain ⟨p, hp, hqpow⟩ := hqdvd
      rw [𝒞                ] at hp
      have hpp : p.Prime := 𝒬                             hp.1
      have hqp_eq : q = p := (𝓥                          hqp hpp).mp (hqp.dvd_of_dvd_pow hqpow)
      subst hqp_eq
      exact 𝓊.mpr                    ⟨hpp, hp.2, by omega⟩
    have ha_cop : 𝒽           (aPart n) d := by
      rw [𝕐                         ]
      by_contra hne
      obtain ⟨q, hqp, hqdvd⟩ := 𝓴                        hne
      have hqa : q ∣ aPart n := hqdvd.trans (𝕊                _ _)
      have hqd : q ∣ d := hqdvd.trans (𝕆                 _ _)
      rw [hqp.prime.dvd_finsetProd_iff] at hqa
      obtain ⟨p, hp, hqpow⟩ := hqa
      rw [𝒞                ] at hp
      have hpp : p.Prime := 𝒬                             hp.1
      have hqp_eq : q = p := (𝓥                          hqp hpp).mp (hqp.dvd_of_dvd_pow hqpow)
      subst hqp_eq
      exact hp.2 hqd
    have hrad_dvd : radA n ∣ aPart n := 𝔩                         (aPart n)
    have hrad_pos : 1 ≤ radA n := by
      have : 0 < radA n := 𝔃               fun p hp => (𝒬                             hp).pos
      omega
    have hrad_le : radA n ≤ z := (𝒶             ha_pos hrad_dvd).trans ha_le
    have hrad_pf : (radA n).primeFactors = (aPart n).primeFactors :=
      𝔚                     (fun p hp => 𝒬                             hp)
    have hrad_sq : Squarefree (radA n) := by
      dsimp only [radA]
      rw [𝕁                                  ]
      intro q hq hq2
      have hqmem : q ∈ (aPart n).primeFactors := by
        rw [← hrad_pf]
        exact 𝓊.mpr                    ⟨hq, (dvd_mul_left q q).trans hq2, by omega⟩
      have hprod_eq : ∏ p ∈ (aPart n).primeFactors, p =
          q * ∏ p ∈ (aPart n).primeFactors.erase q, p :=
        (𝔳                     _ _ hqmem).symm
      rw [hprod_eq] at hq2
      have hq_rest : q ∣ ∏ p ∈ (aPart n).primeFactors.erase q, p :=
        (𝕕                        hq.pos).mp hq2
      rw [hq.prime.dvd_finsetProd_iff] at hq_rest
      obtain ⟨p, hp, hqp⟩ := hq_rest
      rw [𝕮               ] at hp
      have hpp : p.Prime := 𝒬                             hp.2
      exact hp.1 ((𝓥                          hq hpp).mp hqp).symm
    have hrad_cop : 𝒽           (radA n) d := ha_cop.coprime_dvd_left hrad_dvd
    have hrad_mem : radA n ∈ S := by
      simp only [S, 𝒞                , 𝒦             ]
      exact ⟨⟨hrad_pos, hrad_le⟩, hrad_sq, hrad_cop⟩
    have ha_mem : aPart n ∈ A (radA n) := by
      simp only [A, 𝒞                , 𝒦             ]
      exact ⟨⟨ha_pos, ha_le⟩, hrad_pf.symm⟩
    rw [𝓩                 ]
    refine ⟨hb_mem, 𝓘.mpr                  ⟨radA n, hrad_mem, ?_⟩⟩
    rw [𝓩                 , 𝓜                   ]
    exact ⟨rfl, ha_mem⟩
  have hinj : 𝕗         psi (𝒥          1 z) := by
    intro n1 hn1 n2 hn2 heq
    simp only [psi, Prod.mk.injEq] at heq
    rw [← hmul_ba n1 hn1, ← hmul_ba n2 hn2, heq.1, heq.2.2]
  have hsum_le : ∑ n ∈ 𝒥          1 z, (1 : ℝ) / (n : ℝ) ≤
      (∑ b ∈ B, (1 : ℝ) / (b : ℝ)) * (∑ m ∈ S, ∑ a ∈ A m, (1 : ℝ) / (a : ℝ)) := by
    have hval : ∀ n ∈ 𝒥          1 z,
        (1 : ℝ) / (n : ℝ) = ((1 : ℝ) / ((psi n).1 : ℝ)) * ((1 : ℝ) / ((psi n).2.2 : ℝ)) := by
      intro n hn
      simp only [psi]
      have hba : (n : ℝ) = (bPart n : ℝ) * (aPart n : ℝ) := by
        exact_mod_cast (hmul_ba n hn).symm
      rw [hba, one_div_mul_one_div]
    calc ∑ n ∈ 𝒥          1 z, (1 : ℝ) / (n : ℝ)
        = ∑ n ∈ 𝒥          1 z,
            ((1 : ℝ) / ((psi n).1 : ℝ)) * ((1 : ℝ) / ((psi n).2.2 : ℝ)) :=
          𝒪                rfl hval
      _ = ∑ x ∈ (𝒥          1 z).image psi,
            ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2.2 : ℝ)) :=
          (𝔖               
            (f := fun x : ℕ × ℕ × ℕ => ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2.2 : ℝ)))
            (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ x ∈ B ×ˢ (S.biUnion fun m => ({m} : Finset ℕ) ×ˢ A m),
            ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2.2 : ℝ)) :=
          𝒰                                    
            (𝓶.mpr                       hmaps) (fun _ _ _ => by positivity)
      _ = (∑ b ∈ B, (1 : ℝ) / (b : ℝ)) *
            (∑ y ∈ S.biUnion (fun m => ({m} : Finset ℕ) ×ˢ A m), (1 : ℝ) / (y.2 : ℝ)) := by
          simp only [𝔅                 ]
          rw [𝓖             ]
          refine 𝒪                rfl fun b _ => (𝒵              ..).symm
      _ = (∑ b ∈ B, (1 : ℝ) / (b : ℝ)) * (∑ m ∈ S, ∑ a ∈ A m, (1 : ℝ) / (a : ℝ)) := by
          congr 1
          rw [𝖜                 ]
          · refine 𝒪                rfl fun m _ => ?_
            simp only [𝔅                 , 𝕙                   ]
          · intro m1 _ m2 _ hne
            change Disjoint (({m1} : Finset ℕ) ×ˢ A m1) (({m2} : Finset ℕ) ×ˢ A m2)
            rw [𝕚                   ]
            intro y hy1 hy2
            rw [𝓩                 , 𝓜                   ] at hy1 hy2
            exact hne (hy1.1.symm.trans hy2.1)
  have hlog_le : 𝒜        ((z + 1 : ℕ) : ℝ) ≤ ∑ n ∈ 𝒥          1 z, (1 : ℝ) / (n : ℝ) := by
    rw [sum_Icc_inv_eq_harmonic]
    exact log_add_one_le_harmonic z
  calc 𝒜        ((z + 1 : ℕ) : ℝ)
      ≤ ∑ n ∈ 𝒥          1 z, (1 : ℝ) / (n : ℝ) := hlog_le
    _ ≤ (∑ b ∈ B, (1 : ℝ) / (b : ℝ)) * (∑ m ∈ S, ∑ a ∈ A m, (1 : ℝ) / (a : ℝ)) := hsum_le
    _ ≤ ((d : ℝ) / (𝒩           d : ℝ)) * (∑ m ∈ S, (1 : ℝ) / (𝒩           m : ℝ)) := by
        apply mul_le_mul hB (𝒲                 hA)
          (𝓠                 fun _ _ => 𝓠                 fun _ _ => by positivity)
          (by positivity)

private lemma count_mod_eq_Icc_approx (X : ℝ) (M c : ℕ) (hX : 0 ≤ X) (hM : 1 ≤ M) (hc : c < M) :
    |((((𝒥          1 ⌊X⌋₊).filter (fun n => n % M = c)).card : ℝ) - X / (M : ℝ))| ≤ 1 := by
  let N := ⌊X⌋₊
  have hNX : (N : ℝ) ≤ X := 𝓻            hX
  have hXN : X < (N : ℝ) + 1 := 𝔞                    X
  have hM_pos : (0 : ℝ) < M := by positivity
  by_cases hc0 : c = 0
  · subst hc0
    have hcard : ((𝒥          1 N).filter (fun n => n % M = 0)).card = N / M := by
      have hbij : ((𝒥          1 N).filter (fun n => n % M = 0)) =
          (𝒥          1 (N / M)).image (fun k => k * M) := by
        ext n
        simp only [𝒞                , 𝒦             , 𝓵               ]
        constructor
        · rintro ⟨⟨hn1, hnN⟩, hmod⟩
          have hdvd : M ∣ n := Nat.dvd_of_mod_eq_zero hmod
          refine ⟨n / M, ⟨?_, 𝓳                    hnN⟩, 𝓏                  hdvd⟩
          exact 𝓬           (𝒶             (by omega) hdvd) (by omega)
        · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
          refine ⟨⟨by nlinarith, (𝓉                    M hkN).trans (𝓦                   N M)⟩,
            Nat.mul_mod_left k M⟩
      rw [hbij, 𝓓                              _ (fun a b h => 𝓈                          (by omega) h)]
      simp
    rw [hcard, abs_le]
    have h1 : (N / M : ℕ) * M ≤ N := 𝓦                   N M
    have h2 : N < (N / M + 1) * M := by
      have := 𝕂                  (a := N) (by omega : 0 < M)
      linarith
    have h1R : ((N / M : ℕ) : ℝ) * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
    have h2R : (N : ℝ) < (((N / M : ℕ) : ℝ) + 1) * (M : ℝ) := by exact_mod_cast h2
    constructor
    · have hnat2 : N + 1 ≤ (N / M + 1) * M := h2
      have hnat2R : (N : ℝ) + 1 ≤ (((N / M : ℕ) : ℝ) + 1) * (M : ℝ) := by exact_mod_cast hnat2
      have hdiv : X / (M : ℝ) ≤ ((N / M : ℕ) : ℝ) + 1 := (div_le_iff₀ hM_pos).mpr (by linarith)
      linarith
    · rw [sub_le_iff_le_add]
      have : ((N / M : ℕ) : ℝ) ≤ X / (M : ℝ) := by rw [le_div_iff₀ hM_pos]; linarith
      linarith
  · have hc1 : 1 ≤ c := by omega
    let q := (N + M - c) / M
    have hcard : ((𝒥          1 N).filter (fun n => n % M = c)).card = q := by
      have hbij : ((𝒥          1 N).filter (fun n => n % M = c)) =
          (𝓑            q).image (fun k => c + k * M) := by
        ext n
        simp only [𝒞                , 𝒦             , 𝓵               , 𝔘               ]
        constructor
        · rintro ⟨⟨hn1, hnN⟩, hmod⟩
          have hdiv : M * (n / M) + c = n := by rw [← hmod]; exact 𝖅               n M
          refine ⟨n / M, ?_, by linarith⟩
          have hmul_le : (n / M + 1) * M ≤ N + M - c := by
            have : (n / M + 1) * M = M * (n / M) + M := by ring
            omega
          have hle_q : n / M + 1 ≤ q := (𝕠                     (by omega)).mpr hmul_le
          omega
        · rintro ⟨k, hk, rfl⟩
          have hklt : k * M + c ≤ N := by
            have h1 : (k + 1) * M ≤ q * M := 𝓉                    M hk
            have h2 : q * M ≤ N + M - c := 𝓦                   (N + M - c) M
            have h3 : (k + 1) * M = k * M + M := by ring
            omega
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [Nat.add_mul_mod_self_right, 𝔮                hc]
      rw [hbij, 𝓓                              _ (fun a b h => by
        have h1 : a * M = b * M := by omega
        exact 𝓈                          (by omega) h1), 𝕧                ]
    rw [hcard, abs_le]
    have hq1 : q * M ≤ N + M - c := 𝓦                   (N + M - c) M
    have hq2 : N + M - c < (q + 1) * M := by
      have := 𝕂                  (a := N + M - c) (by omega : 0 < M)
      dsimp only [q]
      rw [add_mul, one_mul]
      omega
    have hq1_le : q * M + 1 ≤ N + M := by omega
    have hq2_ge : N + 1 ≤ (q + 1) * M := by omega
    have hq1R : (q : ℝ) * (M : ℝ) + 1 ≤ (N : ℝ) + (M : ℝ) := by exact_mod_cast hq1_le
    have hq2R : (N : ℝ) + 1 ≤ ((q : ℝ) + 1) * (M : ℝ) := by exact_mod_cast hq2_ge
    constructor
    · have hdiv : X / (M : ℝ) ≤ (q : ℝ) + 1 := (div_le_iff₀ hM_pos).mpr (by linarith)
      linarith
    · rw [sub_le_iff_le_add]
      have : (q : ℝ) * (M : ℝ) ≤ X + (M : ℝ) := by linarith
      rw [show (1 : ℝ) + X / (M : ℝ) = (X + (M : ℝ)) / (M : ℝ) by field_simp [hM_pos.ne']; ring]
      exact (le_div_iff₀ hM_pos).mpr this

private lemma count_ap_dvd_approx (X : ℝ) (d a L : ℕ)
    (hX : 0 ≤ X) (hd : 1 ≤ d) (hL : 1 ≤ L) (hcop : 𝒽           L d) :
    |((((𝒥          1 ⌊X⌋₊).filter (fun n => n % d = a % d ∧ L ∣ n)).card : ℝ) -
        X / ((d * L : ℕ) : ℝ))| ≤ 1 := by
  let cr := Nat.chineseRemainder hcop 0 a
  let c := cr.val % (d * L)
  have hM : 1 ≤ d * L := 𝔶           (by omega) (by omega)
  have hc : c < d * L := Nat.mod_lt _ hM
  have hc_mod_d : c % d = a % d := by
    have h1 : c % d = cr.val % d := 𝔦                  cr.val (dvd_mul_right d L)
    rw [h1]
    exact cr.property.2
  have hc_dvd_L : L ∣ c := by
    have h1 : c % L = cr.val % L := 𝔦                  cr.val (dvd_mul_left L d)
    rw [𝓸                      , h1]
    have h2 : cr.val ≡ 0 [MOD L] := cr.property.1
    simpa [𝖖        ] using h2
  have hfilt : (𝒥          1 ⌊X⌋₊).filter (fun n => n % d = a % d ∧ L ∣ n) =
      (𝒥          1 ⌊X⌋₊).filter (fun n => n % (d * L) = c) := by
    ext n
    simp only [𝒞                ]
    constructor
    · rintro ⟨hn, hnd, hnL⟩
      refine ⟨hn, ?_⟩
      have hmod_d : n ≡ c [MOD d] := by
        show n % d = c % d; rw [hnd, hc_mod_d]
      have hmod_L : n ≡ c [MOD L] := by
        show n % L = c % L
        rw [𝓸.mp                       hnL, 𝓸.mp                       hc_dvd_L]
      have hmod_dL : n ≡ c [MOD d * L] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop.symm).mp ⟨hmod_d, hmod_L⟩
      show n % (d * L) = c
      rw [𝖖        ] at hmod_dL
      rwa [𝔮                hc] at hmod_dL
    · rintro ⟨hn, hnc⟩
      refine ⟨hn, ?_, ?_⟩
      · calc n % d = (n % (d * L)) % d := (𝔦                  n (dvd_mul_right d L)).symm
          _ = c % d := by rw [hnc]
          _ = a % d := hc_mod_d
      · rw [𝓸                      ]
        calc n % L = (n % (d * L)) % L := (𝔦                  n (dvd_mul_left L d)).symm
          _ = c % L := by rw [hnc]
          _ = 0 := 𝓸.mp                       hc_dvd_L
  rw [hfilt]
  exact count_mod_eq_Icc_approx X (d * L) c hX hM hc

private lemma sum_moebius_divisors_eq_ite (k : ℕ) (hk : 1 ≤ k) :
    ∑ t ∈ k.divisors, (𝒯                          t : ℝ) = if k = 1 then 1 else 0 := by
  have hZ : ∑ t ∈ k.divisors, (𝒯                          t : ℤ) = if k = 1 then 1 else 0 := by
    have h := congr_fun (congr_arg DFunLike.coe 𝕿                                      ) k
    simp only [𝕾                           , 𝕽                              ,
      𝕹                            , 𝕼                           , Nat.cast_ite,
      𝔾            , 𝓙           ] at h
    rw [Nat.sum_divisorsAntidiagonal (fun x y =>
      𝒯                          x * (if y = 0 then (0 : ℤ) else 1))] at h
    have heq : ∑ t ∈ k.divisors, 𝒯                          t *
        (if k / t = 0 then (0 : ℤ) else 1) =
        ∑ t ∈ k.divisors, 𝒯                          t := by
      refine 𝒪                rfl fun t ht => ?_
      rw [𝓀               ] at ht
      have hkt : k / t ≠ 0 := (𝓬           (𝒶             (by omega) ht.1)
        (𝓍                     ht.1 (by omega))).ne'
      simp [hkt]
    rw [heq] at h
    exact h
  have hR : ((∑ t ∈ k.divisors, (𝒯                          t : ℤ) : ℤ) : ℝ) =
      ((if k = 1 then (1 : ℤ) else 0) : ℝ) := by exact_mod_cast hZ
  push_cast at hR
  exact hR

private noncomputable def selbergS (z d : ℕ) : Finset ℕ :=
  (𝒥          1 z).filter (fun m => Squarefree m ∧ 𝒽           m d)

private noncomputable def selbergG (z d : ℕ) : ℝ :=
  ∑ m ∈ selbergS z d, (1 : ℝ) / (𝒩           m : ℝ)

private noncomputable def selbergY (z d m : ℕ) : ℝ :=
  if m ∈ selbergS z d then
    (𝒯                          m : ℝ) / ((𝒩           m : ℝ) * selbergG z d)
  else 0

private noncomputable def selbergLam (z d r : ℕ) : ℝ :=
  if r ∈ selbergS z d then
    (r : ℝ) * ∑ m ∈ (selbergS z d).filter (r ∣ ·),
      (𝒯                          (m / r) : ℝ) * selbergY z d m
  else 0

private lemma one_mem_selbergS {z d : ℕ} (hz : 1 ≤ z) : 1 ∈ selbergS z d := by
  simp only [selbergS, 𝒞                , 𝒦             ]
  exact ⟨⟨le_rfl, hz⟩, squarefree_one, Nat.coprime_one_left d⟩

private lemma selbergS_dvd_closed {z d m k : ℕ} (hk : k ∈ selbergS z d) (hmk : m ∣ k) :
    m ∈ selbergS z d := by
  simp only [selbergS, 𝒞                , 𝒦             ] at hk ⊢
  have hm_pos : 1 ≤ m := 𝓍                     hmk (by omega)
  have hm_le : m ≤ z := (𝒶             (by omega) hmk).trans hk.1.2
  exact ⟨⟨hm_pos, hm_le⟩, hk.2.1.squarefree_of_dvd hmk, hk.2.2.coprime_dvd_left hmk⟩

private lemma selbergG_ge_one {z d : ℕ} (hz : 1 ≤ z) : 1 ≤ selbergG z d := by
  dsimp only [selbergG]
  calc (1 : ℝ) = (1 : ℝ) / (𝒩           1 : ℝ) := by simp
    _ ≤ ∑ m ∈ selbergS z d, (1 : ℝ) / (𝒩           m : ℝ) :=
        𝔵                    (f := fun m => (1 : ℝ) / (𝒩           m : ℝ))
          (fun _ _ => by positivity) (one_mem_selbergS hz)

private lemma moebius_sq_of_mem_selbergS {z d m : ℕ} (hm : m ∈ selbergS z d) :
    ((𝒯                          m : ℝ)) ^ 2 = 1 := by
  simp only [selbergS, 𝒞                ] at hm
  rw [𝔙                                              hm.2.1]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  simp

private lemma selbergLam_one {z d : ℕ} (hz : 1 ≤ z) : selbergLam z d 1 = 1 := by
  have h1S : 1 ∈ selbergS z d := one_mem_selbergS hz
  have hG_pos : 0 < selbergG z d := lt_of_lt_of_le zero_lt_one (selbergG_ge_one hz)
  simp only [selbergLam, h1S, ↓reduceIte, 𝓙           , one_mul, Nat.div_one]
  have hfilt1 : (selbergS z d).filter (1 ∣ ·) = selbergS z d :=
    Ď                         fun _ _ => one_dvd _
  rw [hfilt1]
  calc ∑ m ∈ selbergS z d, (𝒯                          m : ℝ) * selbergY z d m
      = ∑ m ∈ selbergS z d, (1 : ℝ) / ((𝒩           m : ℝ) * selbergG z d) := by
        refine 𝒪                rfl fun m hm => ?_
        simp only [selbergY, hm, ↓reduceIte]
        have hsq := moebius_sq_of_mem_selbergS hm
        have hphi_ne : (𝒩           m : ℝ) ≠ 0 := by
          simp only [selbergS, 𝒞                , 𝒦             ] at hm
          exact_mod_cast (𝓽.mpr               (by omega)).ne'
        field_simp [hphi_ne, hG_pos.ne']
        linarith
    _ = (1 / selbergG z d) * selbergG z d := by
        dsimp only [selbergG]
        rw [𝒵             ]
        refine 𝒪                rfl fun m _ => by ring
    _ = 1 := by field_simp [hG_pos.ne']

private lemma selbergLam_inv {z d m : ℕ} (hm : m ∈ selbergS z d) :
    ∑ r ∈ (selbergS z d).filter (m ∣ ·), selbergLam z d r / (r : ℝ) = selbergY z d m := by
  let S := selbergS z d
  have hstep1 : ∑ r ∈ S.filter (m ∣ ·), selbergLam z d r / (r : ℝ) =
      ∑ r ∈ S.filter (m ∣ ·), ∑ k ∈ S.filter (r ∣ ·),
        (𝒯                          (k / r) : ℝ) * selbergY z d k := by
    refine 𝒪                rfl fun r hr => ?_
    rw [𝒞                ] at hr
    have hr_pos : (0 : ℝ) < r := by
      simp only [S, selbergS, 𝒞                , 𝒦             ] at hr
      exact_mod_cast (by omega : 0 < r)
    have hrS : r ∈ selbergS z d := hr.1
    simp only [selbergLam, hrS, ↓reduceIte]
    field_simp [hr_pos.ne']
    rfl
  rw [hstep1]
  have hswap : ∑ r ∈ S.filter (m ∣ ·), ∑ k ∈ S.filter (r ∣ ·),
        (𝒯                          (k / r) : ℝ) * selbergY z d k =
      ∑ k ∈ S.filter (m ∣ ·), (∑ r ∈ k.divisors.filter (m ∣ ·),
        (𝒯                          (k / r) : ℝ)) * selbergY z d k := by
    trans ∑ r ∈ S.filter (m ∣ ·), ∑ k ∈ S.filter (m ∣ ·),
        if r ∣ k then (𝒯                          (k / r) : ℝ) * selbergY z d k else 0
    · refine 𝒪                rfl fun r hr => ?_
      rw [← 𝓌                ]
      congr 1
      ext k
      simp only [𝒞                ]
      rw [𝒞                ] at hr
      constructor
      · rintro ⟨hk, hrk⟩; exact ⟨⟨hk, hr.2.trans hrk⟩, hrk⟩
      · rintro ⟨⟨hk, _⟩, hrk⟩; exact ⟨hk, hrk⟩
    · rw [𝓹              ]
      refine 𝒪                rfl fun k hk => ?_
      rw [← 𝓌                , 𝓖             ]
      congr 1
      ext r
      simp only [𝒞                , 𝓀               ]
      rw [𝒞                ] at hk
      have hk0 : k ≠ 0 := by
        simp only [S, selbergS, 𝒞                , 𝒦             ] at hk; omega
      constructor
      · rintro ⟨⟨_, hmr⟩, hrk⟩; exact ⟨⟨hrk, hk0⟩, hmr⟩
      · rintro ⟨⟨hrk, _⟩, hmr⟩; exact ⟨⟨selbergS_dvd_closed hk.1 hrk, hmr⟩, hrk⟩
  rw [hswap]
  have hinner : ∀ k ∈ S.filter (m ∣ ·),
      (∑ r ∈ k.divisors.filter (m ∣ ·), (𝒯                          (k / r) : ℝ)) * selbergY z d k =
        if k = m then selbergY z d m else 0 := by
    intro k hk
    rw [𝒞                ] at hk
    have hk_pos : 1 ≤ k := by
      simp only [S, selbergS, 𝒞                , 𝒦             ] at hk; omega
    have hm_pos : 1 ≤ m := by
      simp only [selbergS, 𝒞                , 𝒦             ] at hm; omega
    have hkm_pos : 1 ≤ k / m := 𝓬           (𝒶             hk_pos hk.2) hm_pos
    have hbij : ∑ r ∈ k.divisors.filter (m ∣ ·), (𝒯                          (k / r) : ℝ) =
        ∑ t ∈ (k / m).divisors, (𝒯                          t : ℝ) := by
      refine 𝔤              (fun r _ => k / r) ?_ ?_ ?_ ?_
      · intro r hr
        rw [𝒞                , 𝓀               ] at hr
        rw [𝓀               ]
        refine ⟨?_, by omega⟩
        obtain ⟨q, rfl⟩ := hr.2
        obtain ⟨t, ht⟩ := hr.1.1
        have h1 : k / (m * q) = t := by
          rw [ht]
          exact 𝔪                 t (𝓍                     hr.1.1 hk_pos)
        have h2 : k / m = q * t := by
          rw [ht, mul_assoc]
          exact 𝔪                 (q * t) hm_pos
        rw [h1, h2]; exact dvd_mul_left t q
      · intro r1 hr1 r2 hr2 heq
        rw [𝒞                , 𝓀               ] at hr1 hr2
        have h1 := 𝓏                  hr1.1.1
        have h2 := 𝓏                  hr2.1.1
        rw [heq] at h1
        have hpos : 0 < k / r2 := 𝓬           (𝒶             hk_pos hr2.1.1)
          (𝓍                     hr2.1.1 hk_pos)
        exact 𝕔                         hpos (h1.trans h2.symm)
      · intro t ht
        rw [𝓀               ] at ht
        have ht_pos : 0 < t := 𝓍                     ht.1 hkm_pos
        have ht_dvd_k : t ∣ k := ht.1.trans (𝔎                  hk.2)
        refine ⟨k / t, ?_, Nat.div_div_self ht_dvd_k (by omega)⟩
        rw [𝒞                , 𝓀               ]
        refine ⟨⟨𝔎                  ht_dvd_k, by omega⟩, ?_⟩
        obtain ⟨u, hu⟩ := ht.1
        have hk_eq : k = m * (t * u) := by
          have := 𝒾                   hk.2
          rw [hu] at this; exact this.symm
        have : k / t = m * u := by
          rw [hk_eq, mul_left_comm]
          exact 𝔪                 (m * u) ht_pos
        rw [this]; exact dvd_mul_right m u
      · intro _ _; rfl
    rw [hbij, sum_moebius_divisors_eq_ite (k / m) hkm_pos]
    have hiff : k / m = 1 ↔ k = m := by
      constructor
      · intro h
        have := 𝒾                   hk.2
        rw [h, mul_one] at this; exact this.symm
      · rintro rfl; exact Nat.div_self hm_pos
    simp only [hiff]
    split_ifs with heq
    · subst heq; simp
    · simp
  rw [𝒪                rfl hinner, 𝖙                 ]
  have hmm : m ∈ S.filter (m ∣ ·) := 𝒞.mpr                 ⟨hm, dvd_refl m⟩
  simp [hmm]

private lemma selberg_quad_form {z d : ℕ} (hz : 1 ≤ z) :
    ∑ r1 ∈ selbergS z d, ∑ r2 ∈ selbergS z d,
      selbergLam z d r1 * selbergLam z d r2 / (Nat.lcm r1 r2 : ℝ) = 1 / selbergG z d := by
  let S := selbergS z d
  have hG_pos : 0 < selbergG z d := lt_of_lt_of_le zero_lt_one (selbergG_ge_one hz)
  have hterm : ∀ r1 ∈ S, ∀ r2 ∈ S,
      selbergLam z d r1 * selbergLam z d r2 / (Nat.lcm r1 r2 : ℝ) =
        ∑ m ∈ S, if m ∣ r1 ∧ m ∣ r2 then
          (𝒩           m : ℝ) * (selbergLam z d r1 / (r1 : ℝ)) *
            (selbergLam z d r2 / (r2 : ℝ)) else 0 := by
    intro r1 hr1 r2 hr2
    have hr1_pos : (0 : ℝ) < r1 := by
      simp only [S, selbergS, 𝒞                , 𝒦             ] at hr1
      exact_mod_cast (by omega : 0 < r1)
    have hr2_pos : (0 : ℝ) < r2 := by
      simp only [S, selbergS, 𝒞                , 𝒦             ] at hr2
      exact_mod_cast (by omega : 0 < r2)
    have hlcm : (Nat.gcd r1 r2 : ℝ) * (Nat.lcm r1 r2 : ℝ) = (r1 : ℝ) * (r2 : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm r1 r2
    have hlcm_pos : (0 : ℝ) < Nat.lcm r1 r2 := by
      have h1 : 0 < r1 := by simp only [S, selbergS, 𝒞                , 𝒦             ] at hr1; omega
      have h2 : 0 < r2 := by simp only [S, selbergS, 𝒞                , 𝒦             ] at hr2; omega
      exact_mod_cast 𝖔           h1 h2
    have htot : (Nat.gcd r1 r2 : ℝ) = ∑ m ∈ (Nat.gcd r1 r2).divisors, (𝒩           m : ℝ) := by
      exact_mod_cast (Nat.sum_totient (Nat.gcd r1 r2)).symm
    rw [← 𝓌                ]
    have hfilt : S.filter (fun m => m ∣ r1 ∧ m ∣ r2) = (Nat.gcd r1 r2).divisors := by
      ext m
      simp only [𝒞                , 𝓀               ]
      have hgcd_ne : Nat.gcd r1 r2 ≠ 0 := by
        have h1 : 0 < r1 := by simp only [S, selbergS, 𝒞                , 𝒦             ] at hr1; omega
        exact (Nat.gcd_pos_of_pos_left r2 h1).ne'
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨Nat.dvd_gcd h1 h2, hgcd_ne⟩
      · rintro ⟨hdvd, _⟩
        have h1 : m ∣ r1 := hdvd.trans (𝕊                r1 r2)
        have h2 : m ∣ r2 := hdvd.trans (𝕆                 r1 r2)
        exact ⟨selbergS_dvd_closed hr1 h1, h1, h2⟩
    rw [hfilt, ← 𝓖             , ← 𝓖             , ← htot]
    field_simp [hr1_pos.ne', hr2_pos.ne', hlcm_pos.ne']
    calc selbergLam z d r1 * selbergLam z d r2 * (r1 : ℝ) * (r2 : ℝ)
        = selbergLam z d r1 * selbergLam z d r2 * ((r1 : ℝ) * (r2 : ℝ)) := by ring
      _ = selbergLam z d r1 * selbergLam z d r2 * ((Nat.gcd r1 r2 : ℝ) * (Nat.lcm r1 r2 : ℝ)) := by
          rw [hlcm]
      _ = selbergLam z d r1 * selbergLam z d r2 * (Nat.lcm r1 r2 : ℝ) * (Nat.gcd r1 r2 : ℝ) := by
          ring
  have htriple : ∑ r1 ∈ S, ∑ r2 ∈ S, ∑ m ∈ S,
        (if m ∣ r1 ∧ m ∣ r2 then
          (𝒩           m : ℝ) * (selbergLam z d r1 / (r1 : ℝ)) *
            (selbergLam z d r2 / (r2 : ℝ)) else 0) =
      ∑ m ∈ S, (𝒩           m : ℝ) *
        (∑ r1 ∈ S.filter (m ∣ ·), selbergLam z d r1 / (r1 : ℝ)) *
        (∑ r2 ∈ S.filter (m ∣ ·), selbergLam z d r2 / (r2 : ℝ)) := by
    have hswap1 : ∑ r1 ∈ S, ∑ r2 ∈ S, ∑ m ∈ S,
          (if m ∣ r1 ∧ m ∣ r2 then
            (𝒩           m : ℝ) * (selbergLam z d r1 / (r1 : ℝ)) *
              (selbergLam z d r2 / (r2 : ℝ)) else 0) =
        ∑ m ∈ S, ∑ r1 ∈ S, ∑ r2 ∈ S,
          (if m ∣ r1 ∧ m ∣ r2 then
            (𝒩           m : ℝ) * (selbergLam z d r1 / (r1 : ℝ)) *
              (selbergLam z d r2 / (r2 : ℝ)) else 0) := by
      trans ∑ r1 ∈ S, ∑ m ∈ S, ∑ r2 ∈ S,
          (if m ∣ r1 ∧ m ∣ r2 then
            (𝒩           m : ℝ) * (selbergLam z d r1 / (r1 : ℝ)) *
              (selbergLam z d r2 / (r2 : ℝ)) else 0)
      · refine 𝒪                rfl fun r1 _ => 𝓹              
      · exact 𝓹              
    rw [hswap1]
    refine 𝒪                rfl fun m _ => ?_
    have hfactor : ∀ r1 ∈ S,
        (∑ r2 ∈ S, if m ∣ r1 ∧ m ∣ r2 then
          (𝒩           m : ℝ) * (selbergLam z d r1 / (r1 : ℝ)) *
            (selbergLam z d r2 / (r2 : ℝ)) else 0) =
        if m ∣ r1 then
          ((𝒩           m : ℝ) * (selbergLam z d r1 / (r1 : ℝ))) *
            (∑ r2 ∈ S.filter (m ∣ ·), selbergLam z d r2 / (r2 : ℝ))
        else 0 := by
      intro r1 _
      split_ifs with h1
      · rw [𝒵             , 𝓌                ]
        refine 𝒪                rfl fun r2 _ => by simp [h1]
      · simp [h1]
    rw [𝒪                rfl hfactor, ← 𝓌                , ← 𝓖             , ← 𝒵             ]
  calc ∑ r1 ∈ S, ∑ r2 ∈ S, selbergLam z d r1 * selbergLam z d r2 / (Nat.lcm r1 r2 : ℝ)
      = ∑ r1 ∈ S, ∑ r2 ∈ S, ∑ m ∈ S,
          (if m ∣ r1 ∧ m ∣ r2 then
            (𝒩           m : ℝ) * (selbergLam z d r1 / (r1 : ℝ)) *
              (selbergLam z d r2 / (r2 : ℝ)) else 0) :=
        𝒪                rfl fun r1 hr1 => 𝒪                rfl fun r2 hr2 => hterm r1 hr1 r2 hr2
    _ = ∑ m ∈ S, (𝒩           m : ℝ) *
          (∑ r1 ∈ S.filter (m ∣ ·), selbergLam z d r1 / (r1 : ℝ)) *
          (∑ r2 ∈ S.filter (m ∣ ·), selbergLam z d r2 / (r2 : ℝ)) := htriple
    _ = ∑ m ∈ S, (𝒩           m : ℝ) * selbergY z d m * selbergY z d m :=
        𝒪                rfl fun m hm => by rw [selbergLam_inv hm]
    _ = 1 / selbergG z d := by
        have h1 : ∀ m ∈ S, (𝒩           m : ℝ) * selbergY z d m * selbergY z d m =
            (1 / (selbergG z d ^ 2)) * ((1 : ℝ) / (𝒩           m : ℝ)) := by
          intro m hm
          have hmS : m ∈ selbergS z d := hm
          simp only [selbergY, hmS, ↓reduceIte]
          have hsq := moebius_sq_of_mem_selbergS hm
          have hphi_ne : (𝒩           m : ℝ) ≠ 0 := by
            simp only [S, selbergS, 𝒞                , 𝒦             ] at hm
            exact_mod_cast (𝓽.mpr               (by omega)).ne'
          field_simp [hphi_ne, hG_pos.ne']
          linarith
        rw [𝒪                rfl h1, ← 𝒵             ]
        change (1 / selbergG z d ^ 2) * selbergG z d = 1 / selbergG z d
        field_simp [hG_pos.ne']

private lemma selbergLam_abs_le_one {z d r : ℕ} (hz : 1 ≤ z) (hr : r ∈ selbergS z d) :
    |selbergLam z d r| ≤ 1 := by
  let S := selbergS z d
  have hG_pos : 0 < selbergG z d := lt_of_lt_of_le zero_lt_one (selbergG_ge_one hz)
  have hr_info := hr
  simp only [selbergS, 𝒞                , 𝒦             ] at hr_info
  have hr_pos : 1 ≤ r := hr_info.1.1
  have hr_sq : Squarefree r := hr_info.2.1
  have hr_cop : 𝒽           r d := hr_info.2.2
  let Kr := (𝒥          1 (z / r)).filter (fun k => Squarefree k ∧ 𝒽           k (r * d))
  have hlam_eq : selbergLam z d r = ((𝒯                          r : ℝ) / selbergG z d) *
      ((r : ℝ) / (𝒩           r : ℝ)) * ∑ k ∈ Kr, (1 : ℝ) / (𝒩           k : ℝ) := by
    simp only [selbergLam, hr, ↓reduceIte]
    have hbij : ∑ m ∈ S.filter (r ∣ ·), (𝒯                          (m / r) : ℝ) * selbergY z d m =
        ((𝒯                          r : ℝ) / ((𝒩           r : ℝ) * selbergG z d)) *
          ∑ k ∈ Kr, (1 : ℝ) / (𝒩           k : ℝ) := by
      rw [𝒵             ]
      refine 𝔤              (fun m _ => m / r) ?_ ?_ ?_ ?_
      · intro m hm
        rw [𝒞                ] at hm
        have hm_info := hm.1
        simp only [S, selbergS, 𝒞                , 𝒦             ] at hm_info
        simp only [Kr, 𝒞                , 𝒦             ]
        have hmul : r * (m / r) = m := 𝒾                   hm.2
        have hk_pos : 1 ≤ m / r := 𝓬           (𝒶             (by omega) hm.2) hr_pos
        have hk_le : m / r ≤ z / r := 𝓳                    hm_info.1.2
        have hsq_rk : Squarefree (r * (m / r)) := hmul.symm ▸ hm_info.2.1
        have hcop_rk : 𝒽           r (m / r) := (𝓰.mp                      hsq_rk).1
        have hsq_k : Squarefree (m / r) := (𝓰.mp                      hsq_rk).2.2
        have hcop_kd : 𝒽           (m / r) d := hm_info.2.2.coprime_dvd_left (𝔎                  hm.2)
        exact ⟨⟨hk_pos, hk_le⟩, hsq_k, hcop_rk.symm.mul_right hcop_kd⟩
      · intro m1 hm1 m2 hm2 heq
        rw [𝒞                ] at hm1 hm2
        rw [← 𝒾                   hm1.2, ← 𝒾                   hm2.2, heq]
      · intro k hk
        simp only [Kr, 𝒞                , 𝒦             ] at hk
        have hcop_rk : 𝒽           r k := (𝓔.mp                         hk.2.2).1.symm
        have hcop_kd : 𝒽           k d := (𝓔.mp                         hk.2.2).2
        refine ⟨r * k, ?_, 𝔪                 k hr_pos⟩
        rw [𝒞                ]
        refine ⟨?_, dvd_mul_right r k⟩
        simp only [S, selbergS, 𝒞                , 𝒦             ]
        refine ⟨⟨𝔶           hr_pos hk.1.1, ?_⟩,
          𝓰.mpr                      ⟨hcop_rk, hr_sq, hk.2.1⟩, hr_cop.mul_left hcop_kd⟩
        calc r * k ≤ r * (z / r) := 𝕩                   r hk.1.2
          _ ≤ z := 𝖎              z r
      · intro m hm
        rw [𝒞                ] at hm
        have hmS : m ∈ S := hm.1
        have hmul : r * (m / r) = m := 𝒾                   hm.2
        have hm_sq : Squarefree m := (𝒞.mp                 hmS).2.1
        have hcop_rk : 𝒽           r (m / r) :=
          (𝓰.mp                      (hmul.symm ▸ hm_sq)).1
        have hk_sq : Squarefree (m / r) :=
          (𝓰.mp                      (hmul.symm ▸ hm_sq)).2.2
        have hmu_mul : (𝒯                          m : ℝ) =
            (𝒯                          r : ℝ) * (𝒯                          (m / r) : ℝ) := by
          conv_lhs => rw [← hmul]
          exact_mod_cast 𝖀.map_mul_of_coprime                                           hcop_rk
        have hmu_k_sq : ((𝒯                          (m / r) : ℝ)) ^ 2 = 1 := by
          rw [𝔙                                              hk_sq]
          push_cast
          rw [← pow_mul, mul_comm, pow_mul]
          simp
        have hphi_mul : (𝒩           m : ℝ) = (𝒩           r : ℝ) * (𝒩           (m / r) : ℝ) := by
          conv_lhs => rw [← hmul]
          exact_mod_cast 𝖂               hcop_rk
        have hmS' : m ∈ selbergS z d := hm.1
        simp only [selbergY, hmS', ↓reduceIte, hmu_mul, hphi_mul]
        have hphi_r_ne : (𝒩           r : ℝ) ≠ 0 := by
          exact_mod_cast (𝓽.mpr               hr_pos).ne'
        have hphi_k_ne : (𝒩           (m / r) : ℝ) ≠ 0 := by
          have hk_pos : 1 ≤ m / r := by
            simp only [S, selbergS, 𝒞                , 𝒦             ] at hmS
            exact 𝓬           (𝒶             (by omega) hm.2) hr_pos
          exact_mod_cast (𝓽.mpr               hk_pos).ne'
        field_simp [hphi_r_ne, hphi_k_ne, hG_pos.ne']
        nlinarith [hmu_k_sq]
    rw [hbij]
    ring
  have hprod_le_G : ((r : ℝ) / (𝒩           r : ℝ)) *
      ∑ k ∈ Kr, (1 : ℝ) / (𝒩           k : ℝ) ≤ selbergG z d := by
    rw [squarefree_div_totient_eq_sum_divisors r hr_sq]
    have hmul_sum : (∑ u ∈ r.divisors, (1 : ℝ) / (𝒩           u : ℝ)) *
        (∑ k ∈ Kr, (1 : ℝ) / (𝒩           k : ℝ)) =
        ∑ x ∈ r.divisors ×ˢ Kr, (1 : ℝ) / (𝒩           (x.1 * x.2) : ℝ) := by
      simp only [𝔅                 ]
      rw [𝓖             ]
      refine 𝒪                rfl fun u hu => ?_
      rw [𝒵             ]
      refine 𝒪                rfl fun k hk => ?_
      rw [𝓀               ] at hu
      simp only [Kr, 𝒞                ] at hk
      have hcop_kr : 𝒽           k r := (𝓔.mp                         hk.2.2).1
      have hcop_uk : 𝒽           u k := hcop_kr.symm.coprime_dvd_left hu.1
      rw [𝖂               hcop_uk]
      push_cast
      ring
    rw [hmul_sum]
    have hmaps : ∀ x ∈ r.divisors ×ˢ Kr, x.1 * x.2 ∈ S := by
      intro x hx
      rw [𝓩                 , 𝓀               ] at hx
      simp only [Kr, 𝒞                , 𝒦             ] at hx
      simp only [S, selbergS, 𝒞                , 𝒦             ]
      have hu_pos : 1 ≤ x.1 := 𝓍                     hx.1.1 hr_pos
      have hu_le : x.1 ≤ r := 𝒶             hr_pos hx.1.1
      have hcop_kr : 𝒽           x.2 r := (𝓔.mp                         hx.2.2.2).1
      have hcop_kd : 𝒽           x.2 d := (𝓔.mp                         hx.2.2.2).2
      have hcop_uk : 𝒽           x.1 x.2 := hcop_kr.symm.coprime_dvd_left hx.1.1
      have hle_z : x.1 * x.2 ≤ z := by
        calc x.1 * x.2 ≤ r * (z / r) := 𝖍              hu_le hx.2.1.2
          _ ≤ z := 𝖎              z r
      exact ⟨⟨𝔶           hu_pos hx.2.1.1, hle_z⟩,
        𝓰.mpr                      ⟨hcop_uk, hr_sq.squarefree_of_dvd hx.1.1, hx.2.2.1⟩,
        (hr_cop.coprime_dvd_left hx.1.1).mul_left hcop_kd⟩
    have hinj : ∀ x1 ∈ r.divisors ×ˢ Kr, ∀ x2 ∈ r.divisors ×ˢ Kr,
        x1.1 * x1.2 = x2.1 * x2.2 → x1 = x2 := by
      intro x1 hx1 x2 hx2 heq
      rw [𝓩                 , 𝓀               ] at hx1 hx2
      simp only [Kr, 𝒞                ] at hx1 hx2
      have hg1 : Nat.gcd (x1.1 * x1.2) r = x1.1 := by
        have hcop : 𝒽           x1.2 r := (𝓔.mp                         hx1.2.2.2).1
        rw [hcop.gcd_mul_right_cancel, 𝖄               hx1.1.1]
      have hg2 : Nat.gcd (x2.1 * x2.2) r = x2.1 := by
        have hcop : 𝒽           x2.2 r := (𝓔.mp                         hx2.2.2.2).1
        rw [hcop.gcd_mul_right_cancel, 𝖄               hx2.1.1]
      have h1 : x1.1 = x2.1 := by rw [← hg1, ← hg2, heq]
      have hx1_pos : 0 < x1.1 := 𝓍                     hx1.1.1 hr_pos
      have h2 : x1.2 = x2.2 := 𝕔                         hx1_pos (h1 ▸ heq)
      exact Prod.ext h1 h2
    calc ∑ x ∈ r.divisors ×ˢ Kr, (1 : ℝ) / (𝒩           (x.1 * x.2) : ℝ)
        = ∑ m ∈ (r.divisors ×ˢ Kr).image (fun x => x.1 * x.2),
            (1 : ℝ) / (𝒩           m : ℝ) :=
          (𝔖                (f := fun m => (1 : ℝ) / (𝒩           m : ℝ))
            (fun a ha b hb h => hinj a ha b hb h)).symm
      _ ≤ selbergG z d := 𝒰                                    
          (𝓶.mpr                       hmaps) (fun _ _ _ => by positivity)
  rw [hlam_eq, abs_mul, abs_mul, abs_div]
  have hmu_abs : |(𝒯                          r : ℝ)| = 1 := by
    have hsq := moebius_sq_of_mem_selbergS hr
    nlinarith [sq_abs (𝒯                          r : ℝ), abs_nonneg (𝒯                          r : ℝ)]
  have hnn1 : 0 ≤ (r : ℝ) / (𝒩           r : ℝ) := by positivity
  have hnn2 : 0 ≤ ∑ k ∈ Kr, (1 : ℝ) / (𝒩           k : ℝ) :=
    𝓠                 fun _ _ => by positivity
  rw [hmu_abs, abs_of_pos hG_pos, abs_of_nonneg hnn1, abs_of_nonneg hnn2]
  calc 1 / selbergG z d * ((r : ℝ) / (𝒩           r : ℝ)) * ∑ k ∈ Kr, (1 : ℝ) / (𝒩           k : ℝ)
      = (1 / selbergG z d) *
          (((r : ℝ) / (𝒩           r : ℝ)) * ∑ k ∈ Kr, (1 : ℝ) / (𝒩           k : ℝ)) := by ring
    _ ≤ (1 / selbergG z d) * selbergG z d := by gcongr
    _ = 1 := by field_simp [hG_pos.ne']

/-- Explicit Brun-Titchmarsh inequality via Selberg upper bound sieve. -/
private theorem brun_titchmarsh (X : ℝ) (d a : ℕ) (hd : 1 ≤ d) (hXd : 8 * (d : ℝ) ≤ X) :
    (((𝒥          1 ⌊X⌋₊).filter (fun p => p.Prime ∧ p % d = a % d)).card : ℝ) ≤
      9 * X / ((𝒩           d : ℝ) * 𝒜        (X / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hX_pos : 0 < X := by linarith
  have hXd_ge8 : 8 ≤ X / (d : ℝ) := (le_div_iff₀ hd_pos).mpr hXd
  have hphi_pos : (0 : ℝ) < 𝒩           d := by exact_mod_cast 𝓽.mpr               (by omega)
  have hphi_le : (𝒩           d : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  have hlogXd : 0 < 𝒜        (X / (d : ℝ)) := 𝒿            (by linarith)
  let zr : ℝ := (X / (d : ℝ)) ^ ((1 : ℝ) / 3)
  have hzr_ge2 : 2 ≤ zr := by
    have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← 𝕰                , ← 𝖊             (by norm_num)]
      norm_num
    rw [← h8]
    exact ģ                 (by norm_num) hXd_ge8 (by norm_num)
  let z : ℕ := ⌊zr⌋₊
  have hz2 : 2 ≤ z := (Nat.le_floor_iff (by linarith)).mpr hzr_ge2
  have hz1 : 1 ≤ z := by omega
  have hz_le : (z : ℝ) ≤ zr := 𝓻            (by linarith)
  have hzr_lt : zr < ((z + 1 : ℕ) : ℝ) := by
    push_cast; exact 𝔞                    zr
  have hlogz : (1 / 3 : ℝ) * 𝒜        (X / (d : ℝ)) ≤ 𝒜        ((z + 1 : ℕ) : ℝ) := by
    have h1 : 𝒜        zr = (1 / 3 : ℝ) * 𝒜        (X / (d : ℝ)) := by
      dsimp only [zr]
      rw [𝖋             (by linarith)]
    rw [← h1]
    exact 𝒻               (by linarith) hzr_lt.le
  let S := selbergS z d
  let G := selbergG z d
  let lam := selbergLam z d
  have h1S : 1 ∈ S := one_mem_selbergS hz1
  have hG_lb : ((𝒩           d : ℝ) / (d : ℝ)) * ((1 / 3 : ℝ) * 𝒜        (X / (d : ℝ))) ≤ G := by
    have h1 := selberg_G_lower_bound z d hz1 hd
    have h2 : (1 / 3 : ℝ) * 𝒜        (X / (d : ℝ)) ≤ ((d : ℝ) / (𝒩           d : ℝ)) * G :=
      hlogz.trans h1
    calc ((𝒩           d : ℝ) / (d : ℝ)) * ((1 / 3 : ℝ) * 𝒜        (X / (d : ℝ)))
        ≤ ((𝒩           d : ℝ) / (d : ℝ)) * (((d : ℝ) / (𝒩           d : ℝ)) * G) := by gcongr
      _ = G := by field_simp [hd_pos.ne', hphi_pos.ne']
  let Aset := (𝒥          1 ⌊X⌋₊).filter (fun n => n % d = a % d)
  let P_all := (𝒥          1 ⌊X⌋₊).filter (fun p => p.Prime ∧ p % d = a % d)
  let P_lo := P_all.filter (fun p => p ≤ z)
  let P_hi := P_all.filter (fun p => z < p)
  have hP_split : P_all.card ≤ P_lo.card + P_hi.card := by
    have hunion : P_all ⊆ P_lo ∪ P_hi := by
      intro p hp
      rw [𝓚               ]
      by_cases hle : p ≤ z
      · exact Or.inl (𝒞.mpr                 ⟨hp, hle⟩)
      · exact Or.inr (𝒞.mpr                 ⟨hp, not_le.mp hle⟩)
    exact (𝒸                   hunion).trans (𝓅                    _ _)
  have hPlo_le : (P_lo.card : ℝ) ≤ (z : ℝ) := by
    have hsub : P_lo ⊆ 𝒥          1 z := by
      intro p hp
      simp only [P_lo, P_all, 𝒞                , 𝒦             ] at hp ⊢
      exact ⟨hp.1.1.1, hp.2⟩
    have hle : P_lo.card ≤ z := (𝒸                   hsub).trans (by simp)
    exact_mod_cast hle
  have hPhi_le : (P_hi.card : ℝ) ≤ ∑ n ∈ Aset, (∑ r ∈ S.filter (· ∣ n), lam r) ^ 2 := by
    have hsub : P_hi ⊆ Aset := by
      intro p hp
      simp only [P_hi, P_all, Aset, 𝒞                ] at hp ⊢
      exact ⟨hp.1.1, hp.1.2.2⟩
    have hone : ∀ p ∈ P_hi, (1 : ℝ) ≤ (∑ r ∈ S.filter (· ∣ p), lam r) ^ 2 := by
      intro p hp
      simp only [P_hi, P_all, 𝒞                ] at hp
      have hfilt : S.filter (· ∣ p) = {1} := by
        ext r
        simp only [𝒞                , 𝓜                   ]
        constructor
        · rintro ⟨hrS, hrp⟩
          rcases (Nat.dvd_prime hp.1.2.1).mp hrp with rfl | rfl
          · rfl
          · exfalso
            simp only [S, selbergS, 𝒞                , 𝒦             ] at hrS
            omega
        · rintro rfl
          exact ⟨h1S, one_dvd p⟩
      rw [hfilt, 𝕙                   ]
      dsimp only [lam]
      rw [selbergLam_one hz1]
      norm_num
    calc (P_hi.card : ℝ) = ∑ _p ∈ P_hi, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ P_hi, (∑ r ∈ S.filter (· ∣ p), lam r) ^ 2 := 𝒲                 hone
      _ ≤ ∑ n ∈ Aset, (∑ r ∈ S.filter (· ∣ n), lam r) ^ 2 :=
          𝒰                                     hsub (fun _ _ _ => sq_nonneg _)
  have hexpand : ∑ n ∈ Aset, (∑ r ∈ S.filter (· ∣ n), lam r) ^ 2 =
      ∑ r1 ∈ S, ∑ r2 ∈ S, lam r1 * lam r2 *
        (((Aset.filter (fun n => Nat.lcm r1 r2 ∣ n)).card : ℝ)) := by
    have hsq_sum : ∀ n ∈ Aset, (∑ r ∈ S.filter (· ∣ n), lam r) ^ 2 =
        ∑ r1 ∈ S, ∑ r2 ∈ S, if Nat.lcm r1 r2 ∣ n then lam r1 * lam r2 else 0 := by
      intro n _
      rw [sq, 𝓖             ]
      trans ∑ r1 ∈ S, ∑ r2 ∈ S, if r1 ∣ n ∧ r2 ∣ n then lam r1 * lam r2 else 0
      · rw [𝓌                ]
        refine 𝒪                rfl fun r1 _ => ?_
        split_ifs with h1
        · rw [𝒵             , 𝓌                ]
          refine 𝒪                rfl fun r2 _ => by simp [h1]
        · simp [h1]
      · refine 𝒪                rfl fun r1 _ => 𝒪                rfl fun r2 _ => ?_
        simp [Nat.lcm_dvd_iff]
    rw [𝒪                rfl hsq_sum, 𝓹              ]
    refine 𝒪                rfl fun r1 _ => ?_
    rw [𝓹              ]
    refine 𝒪                rfl fun r2 _ => ?_
    rw [← 𝓌                , 𝔬               , nsmul_eq_mul, mul_comm]
  have hsieve_bd : ∑ n ∈ Aset, (∑ r ∈ S.filter (· ∣ n), lam r) ^ 2 ≤
      (X / (d : ℝ)) * (1 / G) + (z : ℝ) ^ 2 := by
    rw [hexpand]
    have hdiff : ∀ r1 ∈ S, ∀ r2 ∈ S,
        lam r1 * lam r2 * (((Aset.filter (fun n => Nat.lcm r1 r2 ∣ n)).card : ℝ)) ≤
          (X / (d : ℝ)) * (lam r1 * lam r2 / (Nat.lcm r1 r2 : ℝ)) + |lam r1| * |lam r2| := by
      intro r1 hr1 r2 hr2
      have hL_pos : 1 ≤ Nat.lcm r1 r2 := by
        simp only [S, selbergS, 𝒞                , 𝒦             ] at hr1 hr2
        exact 𝖔           (by omega) (by omega)
      have hcop_L : 𝒽           (Nat.lcm r1 r2) d := by
        simp only [S, selbergS, 𝒞                ] at hr1 hr2
        exact (hr1.2.2.mul_left hr2.2.2).coprime_dvd_left (Nat.lcm_dvd_mul r1 r2)
      have hfilt_eq : Aset.filter (fun n => Nat.lcm r1 r2 ∣ n) =
          (𝒥          1 ⌊X⌋₊).filter (fun n => n % d = a % d ∧ Nat.lcm r1 r2 ∣ n) := by
        ext n; simp only [Aset, 𝒞                ]; tauto
      have happ := count_ap_dvd_approx X d a (Nat.lcm r1 r2) hX_pos.le hd hL_pos hcop_L
      rw [← hfilt_eq] at happ
      have hcast : X / ((d * Nat.lcm r1 r2 : ℕ) : ℝ) = (X / (d : ℝ)) / (Nat.lcm r1 r2 : ℝ) := by
        push_cast; ring
      rw [hcast] at happ
      set c := ((Aset.filter (fun n => Nat.lcm r1 r2 ∣ n)).card : ℝ)
      set m := (X / (d : ℝ)) / (Nat.lcm r1 r2 : ℝ)
      have h1 : lam r1 * lam r2 * (c - m) ≤ |lam r1 * lam r2| * |c - m| := by
        calc lam r1 * lam r2 * (c - m) ≤ |lam r1 * lam r2 * (c - m)| := le_abs_self _
          _ = |lam r1 * lam r2| * |c - m| := abs_mul _ _
      have h2 : |lam r1 * lam r2| * |c - m| ≤ |lam r1| * |lam r2| := by
        rw [abs_mul]
        calc |lam r1| * |lam r2| * |c - m| ≤ |lam r1| * |lam r2| * 1 := by gcongr
          _ = |lam r1| * |lam r2| := mul_one _
      have hrew : (X / (d : ℝ)) * (lam r1 * lam r2 / (Nat.lcm r1 r2 : ℝ)) = lam r1 * lam r2 * m := by
        dsimp only [m]; ring
      linarith
    have hsum_abs : ∑ r1 ∈ S, ∑ r2 ∈ S, |lam r1| * |lam r2| ≤ (z : ℝ) ^ 2 := by
      have h1 : ∑ r1 ∈ S, ∑ r2 ∈ S, |lam r1| * |lam r2| = (∑ r ∈ S, |lam r|) ^ 2 := by
        rw [sq, 𝓖             ]
        refine 𝒪                rfl fun r1 _ => (𝒵              ..).symm
      rw [h1]
      have h2 : ∑ r ∈ S, |lam r| ≤ (z : ℝ) := by
        calc ∑ r ∈ S, |lam r| ≤ ∑ _r ∈ S, (1 : ℝ) :=
              𝒲                 fun r hr => selbergLam_abs_le_one hz1 hr
          _ = (S.card : ℝ) := by simp
          _ ≤ (z : ℝ) := by
            have : S.card ≤ z := (𝒸                   (𝔛                    _ _)).trans (by simp)
            exact_mod_cast this
      nlinarith [𝓠                 (s := S) (f := fun r => |lam r|) (fun _ _ => abs_nonneg _)]
    calc ∑ r1 ∈ S, ∑ r2 ∈ S, lam r1 * lam r2 *
            (((Aset.filter (fun n => Nat.lcm r1 r2 ∣ n)).card : ℝ))
        ≤ ∑ r1 ∈ S, ∑ r2 ∈ S,
            ((X / (d : ℝ)) * (lam r1 * lam r2 / (Nat.lcm r1 r2 : ℝ)) + |lam r1| * |lam r2|) :=
          𝒲                 fun r1 hr1 => 𝒲                 fun r2 hr2 => hdiff r1 hr1 r2 hr2
      _ = (X / (d : ℝ)) * (∑ r1 ∈ S, ∑ r2 ∈ S, lam r1 * lam r2 / (Nat.lcm r1 r2 : ℝ)) +
            ∑ r1 ∈ S, ∑ r2 ∈ S, |lam r1| * |lam r2| := by
          simp_rw [𝔑                     , ← 𝒵             ]
      _ ≤ (X / (d : ℝ)) * (1 / G) + (z : ℝ) ^ 2 := by
          rw [selberg_quad_form hz1]; linarith
  have hmain_bd : (X / (d : ℝ)) * (1 / G) ≤ 3 * X / ((𝒩           d : ℝ) * 𝒜        (X / (d : ℝ))) := by
    have h1 : 1 / G ≤ 1 / (((𝒩           d : ℝ) / (d : ℝ)) * ((1 / 3 : ℝ) * 𝒜        (X / (d : ℝ)))) :=
      one_div_le_one_div_of_le (by positivity) hG_lb
    calc (X / (d : ℝ)) * (1 / G)
        ≤ (X / (d : ℝ)) * (1 / (((𝒩           d : ℝ) / (d : ℝ)) * ((1 / 3 : ℝ) * 𝒜        (X / (d : ℝ))))) := by
          gcongr
      _ = 3 * X / ((𝒩           d : ℝ) * 𝒜        (X / (d : ℝ))) := by
          field_simp [hd_pos.ne', hphi_pos.ne', hlogXd.ne']
  have herr_bd : (z : ℝ) + (z : ℝ) ^ 2 ≤ 6 * X / ((𝒩           d : ℝ) * 𝒜        (X / (d : ℝ))) := by
    have hzr3 : zr ^ 3 = X / (d : ℝ) := by
      dsimp only [zr]
      rw [← 𝕰                , ← 𝖊             (by linarith)]
      norm_num
    have hlog_zr : 𝒜        (X / (d : ℝ)) ≤ 3 * zr := by
      have h1 : 𝒜        zr ≤ zr := log_le_self_of_pos (by linarith)
      have h2 : 𝒜        (X / (d : ℝ)) = 3 * 𝒜        zr := by
        rw [← hzr3, 𝓮           ]; norm_num
      linarith
    have hz_sq : (z : ℝ) + (z : ℝ) ^ 2 ≤ 2 * zr ^ 2 := by nlinarith
    have h2zr2 : 2 * zr ^ 2 ≤ 6 * (X / (d : ℝ)) / 𝒜        (X / (d : ℝ)) := by
      rw [le_div_iff₀ hlogXd]
      nlinarith [sq_nonneg zr]
    have hphi_div : 6 * (X / (d : ℝ)) / 𝒜        (X / (d : ℝ)) ≤
        6 * X / ((𝒩           d : ℝ) * 𝒜        (X / (d : ℝ))) := by
      rw [show 6 * (X / (d : ℝ)) / 𝒜        (X / (d : ℝ)) =
          6 * X / ((d : ℝ) * 𝒜        (X / (d : ℝ))) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    linarith
  have hP_all : (P_all.card : ℝ) ≤ (P_lo.card : ℝ) + (P_hi.card : ℝ) := by exact_mod_cast hP_split
  have h9 : 3 * X / ((𝒩           d : ℝ) * 𝒜        (X / (d : ℝ))) +
      6 * X / ((𝒩           d : ℝ) * 𝒜        (X / (d : ℝ))) =
      9 * X / ((𝒩           d : ℝ) * 𝒜        (X / (d : ℝ))) := by ring
  linarith

/- ## Section 3: Exceptional Set Bounds -/

private def maxPrimeFactor (n : ℕ) : ℕ := n.primeFactors.sup id

private lemma maxPrimeFactor_mem {n : ℕ} (hn : 2 ≤ n) :
    maxPrimeFactor n ∈ n.primeFactors := by
  have hne : n.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpdvd⟩ := 𝓴                        (by omega : n ≠ 1)
    exact ⟨p, 𝓊.mpr                    ⟨hp, hpdvd, by omega⟩⟩
  obtain ⟨m, hm, hsup⟩ := ď                        n.primeFactors hne id
  dsimp only [maxPrimeFactor]
  rw [hsup]
  exact hm

private lemma maxPrimeFactor_prime {n : ℕ} (hn : 2 ≤ n) : (maxPrimeFactor n).Prime :=
  𝒬                             (maxPrimeFactor_mem hn)

private lemma maxPrimeFactor_dvd {n : ℕ} (hn : 2 ≤ n) : maxPrimeFactor n ∣ n :=
  𝓎                           (maxPrimeFactor_mem hn)

private lemma le_maxPrimeFactor {n p : ℕ} (hp : p ∈ n.primeFactors) : p ≤ maxPrimeFactor n :=
  ĉ             (f := id) hp

private lemma maxPrimeFactor_le_self (n : ℕ) : maxPrimeFactor n ≤ n := by
  by_cases hn : 2 ≤ n
  · exact 𝒶             (by omega) (maxPrimeFactor_dvd hn)
  · have h : n = 0 ∨ n = 1 := by omega
    rcases h with rfl | rfl <;> simp [maxPrimeFactor]

private noncomputable def E_A (N : ℕ) (y : ℝ) : Finset ℕ :=
  (𝒥          1 N).filter (fun n => (maxPrimeFactor n : ℝ) ≤ y)

private noncomputable def E_B (N : ℕ) (y : ℝ) : Finset ℕ :=
  (𝒥          1 N).filter (fun n => y < (maxPrimeFactor n : ℝ) ∧ (maxPrimeFactor n) ^ 2 ∣ n)

private noncomputable def E_F (N y0 : ℕ) : Finset ℕ :=
  (𝒥          1 N).filter (fun n => ∃ q : ℕ, q.Prime ∧ y0 < q ∧ q ∣ n ∧ q ∣ σ 1 n)

private noncomputable def Good (N : ℕ) (y_smooth : ℝ) (y0 : ℕ) : Finset ℕ :=
  (𝒥          1 N).filter (fun n =>
    y_smooth < (maxPrimeFactor n : ℝ) ∧
    ¬ (maxPrimeFactor n) ^ 2 ∣ n ∧
    ¬ ∃ q : ℕ, q.Prime ∧ y0 < q ∧ q ∣ n ∧ q ∣ σ 1 n)

private lemma Icc_subset_good_union_exc (N : ℕ) (y_smooth : ℝ) (y0 : ℕ) :
    𝒥          1 N ⊆ Good N y_smooth y0 ∪ (E_A N y_smooth ∪ (E_B N y_smooth ∪ E_F N y0)) := by
  intro n hn
  simp only [𝓚               , Good, E_A, E_B, E_F, 𝒞                ]
  by_cases h1 : (maxPrimeFactor n : ℝ) ≤ y_smooth
  · exact Or.inr (Or.inl ⟨hn, h1⟩)
  · have h1' : y_smooth < (maxPrimeFactor n : ℝ) := not_le.mp h1
    by_cases h2 : (maxPrimeFactor n) ^ 2 ∣ n
    · exact Or.inr (Or.inr (Or.inl ⟨hn, h1', h2⟩))
    · by_cases h3 : ∃ q : ℕ, q.Prime ∧ y0 < q ∧ q ∣ n ∧ q ∣ σ 1 n
      · exact Or.inr (Or.inr (Or.inr ⟨hn, h3⟩))
      · exact Or.inl ⟨hn, h1', h2, h3⟩

private lemma card_E_A_le (N : ℕ) (y : ℝ) (hN : 4 ≤ N) (hy : 2 ≤ y) :
    ((E_A N y).card : ℝ) ≤
      𝒢         N + 4 * (N : ℝ) * (𝒜        y + 𝒜        4) / 𝒜        N := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hlogN : 0 < 𝒜        (N : ℝ) := 𝒿            (by exact_mod_cast (by omega : 1 < N))
  let E_lo : Finset ℕ := (E_A N y).filter (fun n : ℕ => (n : ℝ) ≤ 𝒢         N)
  let E_hi : Finset ℕ := (E_A N y).filter (fun n : ℕ => 𝒢         N < (n : ℝ))
  have hsplit : (E_A N y).card ≤ E_lo.card + E_hi.card := by
    have hu : E_A N y ⊆ E_lo ∪ E_hi := by
      intro n hn
      rw [𝓚               ]
      by_cases h : (n : ℝ) ≤ 𝒢         N
      · exact Or.inl (𝒞.mpr                 ⟨hn, h⟩)
      · exact Or.inr (𝒞.mpr                 ⟨hn, not_le.mp h⟩)
    exact (𝒸                   hu).trans (𝓅                    _ _)
  have hlo : (E_lo.card : ℝ) ≤ 𝒢         N := by
    have hsub : E_lo ⊆ 𝒥          1 ⌊𝒢         N⌋₊ := by
      intro n hn
      simp only [E_lo, E_A, 𝒞                , 𝒦             ] at hn ⊢
      exact ⟨hn.1.1.1, 𝔓            hn.2⟩
    have hcard : E_lo.card ≤ ⌊𝒢         N⌋₊ := (𝒸                   hsub).trans (by simp)
    exact (𝕤.mpr           hcard).trans (𝓻            (𝓱                _))
  have hhi : ((E_hi.card : ℝ)) * ((1 / 2 : ℝ) * 𝒜        N) ≤
      2 * (N : ℝ) * (𝒜        y + 𝒜        4) := by
    have hlog_ge : ∀ n ∈ E_hi,
        (1 / 2 : ℝ) * 𝒜        N ≤
          ∑ p ∈ 𝒱            ⌊y⌋₊, ((n.factorization p : ℕ) : ℝ) * 𝒜        p := by
      intro n hn
      simp only [E_hi, E_A, 𝒞                , 𝒦             ] at hn
      have hn0 : n ≠ 0 := by omega
      have h1 : (1 / 2 : ℝ) * 𝒜        N ≤ 𝒜        (n : ℝ) := by
        have hsq : 𝒜        (𝒢         N) = (1 / 2 : ℝ) * 𝒜        N := by
          rw [𝔄             hN_pos.le]; ring
        rw [← hsq]
        exact 𝒻               (𝓋.mpr             hN_pos) hn.2.le
      have h2 : 𝒜        (n : ℝ) =
          ∑ p ∈ n.primeFactors, ((n.factorization p : ℕ) : ℝ) * 𝒜        p := by
        have hfac := 𝔏                                  hn0
        rw [Finsupp.prod, 𝔨                        ] at hfac
        have hcast : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
          exact_mod_cast hfac.symm
        rw [hcast, 𝖌             (fun p hp =>
          pow_ne_zero _ (by exact_mod_cast (𝒬                             hp).ne_zero))]
        refine 𝒪                rfl fun p _ => 𝓮            (p : ℝ) _
      have hsub : n.primeFactors ⊆ 𝒱            ⌊y⌋₊ := by
        intro p hp
        rw [𝓁               ]
        refine ⟨𝔓            ?_, 𝒬                             hp⟩
        exact (𝕤.mpr           (le_maxPrimeFactor hp)).trans hn.1.2
      rw [h2] at h1
      exact h1.trans (𝒰                                     hsub fun p hp _ => by
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (𝒳                         hp).one_le
        have := 𝓭               hp1
        positivity)
    have hsum_fac : ∀ p ∈ 𝒱            ⌊y⌋₊,
        ∑ n ∈ 𝒥          1 N, ((n.factorization p : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (p : ℝ) := by
      intro p hp
      have hpp : p.Prime := 𝒳                         hp
      have hprod_fac : ∑ n ∈ 𝒥          1 N, n.factorization p = N.factorial.factorization p := by
        have hfact : N.factorial = ∏ n ∈ 𝒥          1 N, n := by
          clear hN hN_pos hlogN E_lo E_hi hsplit hlo hlog_ge hp hpp
          induction N with
          | zero => simp
          | succ m ih =>
            rw [𝕳                 , ih, ą                        (𝖓            m), mul_comm]
        rw [hfact, 𝕛                      (fun n hn => by
          rw [𝒦             ] at hn; omega)]
        simp [Finsupp.finsetSum_apply]
      have hle_nat : N.factorial.factorization p ≤ N / (p - 1) :=
        Nat.factorization_factorial_le_div_pred hpp N
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      calc ∑ n ∈ 𝒥          1 N, ((n.factorization p : ℕ) : ℝ)
          = ((N.factorial.factorization p : ℕ) : ℝ) := by exact_mod_cast hprod_fac
        _ ≤ ((N / (p - 1) : ℕ) : ℝ) := by exact_mod_cast hle_nat
        _ ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := 𝓾              
        _ = (N : ℝ) / ((p : ℝ) - 1) := by rw [𝓫            hpp.one_le, 𝓙           ]
        _ ≤ 2 * (N : ℝ) / (p : ℝ) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            nlinarith
    have hhi_sub : E_hi ⊆ 𝒥          1 N := by
      intro n hn
      simp only [E_hi, E_A, 𝒞                ] at hn
      exact hn.1.1
    calc ((E_hi.card : ℝ)) * ((1 / 2 : ℝ) * 𝒜        N)
        = ∑ _n ∈ E_hi, (1 / 2 : ℝ) * 𝒜        N := by simp
      _ ≤ ∑ n ∈ E_hi, ∑ p ∈ 𝒱            ⌊y⌋₊, ((n.factorization p : ℕ) : ℝ) * 𝒜        p :=
          𝒲                 hlog_ge
      _ ≤ ∑ n ∈ 𝒥          1 N, ∑ p ∈ 𝒱            ⌊y⌋₊,
            ((n.factorization p : ℕ) : ℝ) * 𝒜        p :=
          𝒰                                     hhi_sub fun _ _ _ =>
            𝓠                 fun p hp => by
              have : (1 : ℝ) ≤ p := by exact_mod_cast (𝒳                         hp).one_le
              have := 𝓭               this
              positivity
      _ = ∑ p ∈ 𝒱            ⌊y⌋₊,
            (∑ n ∈ 𝒥          1 N, ((n.factorization p : ℕ) : ℝ)) * 𝒜        p := by
          rw [𝓹              ]
          refine 𝒪                rfl fun p _ => (𝓖              ..).symm
      _ ≤ ∑ p ∈ 𝒱            ⌊y⌋₊, (2 * (N : ℝ) / (p : ℝ)) * 𝒜        p := by
          refine 𝒲                 fun p hp => mul_le_mul_of_nonneg_right (hsum_fac p hp) ?_
          exact 𝓭               (by exact_mod_cast (𝒳                         hp).one_le)
      _ = 2 * (N : ℝ) * ∑ p ∈ 𝒱            ⌊y⌋₊, 𝒜        p / (p : ℝ) := by
          rw [𝒵             ]
          refine 𝒪                rfl fun p _ => by ring
      _ ≤ 2 * (N : ℝ) * (𝒜        (⌊y⌋₊ : ℝ) + 𝒜        4) := by
          gcongr
          exact sum_log_div_prime_le ⌊y⌋₊ (𝔓            (by norm_num; linarith))
      _ ≤ 2 * (N : ℝ) * (𝒜        y + 𝒜        4) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hfl1 : (0 : ℝ) < (⌊y⌋₊ : ℝ) := by
            have h1 : 1 ≤ ⌊y⌋₊ := 𝔓            (by norm_num; linarith)
            exact_mod_cast h1
          linarith [𝒻               hfl1 (𝓻            (by linarith))]
  have hhi' : (E_hi.card : ℝ) ≤ 4 * (N : ℝ) * (𝒜        y + 𝒜        4) / 𝒜        N := by
    rw [le_div_iff₀ hlogN]
    linarith
  have hsplitR : ((E_A N y).card : ℝ) ≤ (E_lo.card : ℝ) + (E_hi.card : ℝ) := by
    exact_mod_cast hsplit
  linarith

private lemma card_E_B_le (N : ℕ) (y : ℝ) (hy : 2 ≤ y) :
    ((E_B N y).card : ℝ) ≤ (N : ℝ) / (⌊y⌋₊ : ℝ) := by
  have hy_fl : 2 ≤ ⌊y⌋₊ := 𝔓            hy
  have hsub : E_B N y ⊆ (𝒴          ⌊y⌋₊ N).biUnion
      (fun p => (𝒥          1 N).filter (fun n => p ^ 2 ∣ n)) := by
    intro n hn
    simp only [E_B, 𝒞                , 𝒦             ] at hn
    rw [𝓘                 ]
    refine ⟨maxPrimeFactor n, ?_, 𝒞.mpr                 ⟨𝒦.mpr              hn.1, hn.2.2⟩⟩
    rw [𝓃             ]
    have hgt : ⌊y⌋₊ < maxPrimeFactor n := by
      have h1 : (⌊y⌋₊ : ℝ) ≤ y := 𝓻            (by linarith)
      exact_mod_cast h1.trans_lt hn.2.1
    exact ⟨hgt, (maxPrimeFactor_le_self n).trans hn.1.2⟩
  have hcard_dvd : ∀ p : ℕ, 1 ≤ p →
      (((𝒥          1 N).filter (fun n => p ^ 2 ∣ n)).card : ℝ) ≤ (N : ℝ) / ((p : ℝ) ^ 2) := by
    intro p hp
    have hp2 : 1 ≤ p ^ 2 := by nlinarith
    have hbij : (𝒥          1 N).filter (fun n => p ^ 2 ∣ n) =
        (𝒥          1 (N / p ^ 2)).image (fun k => k * p ^ 2) := by
      ext n
      simp only [𝒞                , 𝒦             , 𝓵               ]
      constructor
      · rintro ⟨⟨hn1, hnN⟩, hdvd⟩
        refine ⟨n / p ^ 2, ⟨𝓬           (𝒶             (by omega) hdvd) hp2,
          𝓳                    hnN⟩, 𝓏                  hdvd⟩
      · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
        exact ⟨⟨by nlinarith, (𝓉                    _ hkN).trans (𝓦                   N _)⟩,
          dvd_mul_left _ k⟩
    rw [hbij, 𝓓                              _ (fun a b h => 𝓈                          hp2 h)]
    simp only [𝔴           , 𝓐                 ]
    calc ((N / p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / ((p ^ 2 : ℕ) : ℝ) := 𝓾              
      _ = (N : ℝ) / ((p : ℝ) ^ 2) := by push_cast; rfl
  calc ((E_B N y).card : ℝ)
      ≤ (((𝒴          ⌊y⌋₊ N).biUnion
          (fun p => (𝒥          1 N).filter (fun n => p ^ 2 ∣ n))).card : ℝ) := by
        exact_mod_cast 𝒸                   hsub
    _ ≤ ∑ p ∈ 𝒴          ⌊y⌋₊ N,
          (((𝒥          1 N).filter (fun n => p ^ 2 ∣ n)).card : ℝ) := by
        exact_mod_cast 𝓒                     
    _ ≤ ∑ p ∈ 𝒴          ⌊y⌋₊ N, (N : ℝ) / ((p : ℝ) ^ 2) :=
        𝒲                 fun p hp => hcard_dvd p (by rw [𝓃             ] at hp; omega)
    _ = (N : ℝ) * ∑ p ∈ 𝒴          ⌊y⌋₊ N, (1 : ℝ) / ((p : ℝ) ^ 2) := by
        rw [𝒵             ]; refine 𝒪                rfl fun p _ => by ring
    _ ≤ (N : ℝ) * (1 / (⌊y⌋₊ : ℝ)) := by
        gcongr
        exact sum_Ioc_inv_sq_le ⌊y⌋₊ N (by omega)
    _ = (N : ℝ) / (⌊y⌋₊ : ℝ) := by ring

private lemma sum_inv_prime_congr_neg_one_le (N q : ℕ) (hN : 4 ≤ N) (hq : q.Prime) (hq4 : 4 ≤ q) :
    ∑ p ∈ (𝒱            N).filter (fun p => p % q = q - 1), (1 : ℝ) / (p : ℝ) ≤
      (116 + 2 * 𝒜        q + 36 * 𝒜        (𝒜        N)) / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < q := by positivity
  let A := 8 * q ^ 2
  let P_all := (𝒱            N).filter (fun p => p % q = q - 1)
  let P_lo := P_all.filter (fun p => p ≤ A)
  let P_hi := P_all.filter (fun p => A < p)
  have hsplit : ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) =
      (∑ p ∈ P_lo, (1 : ℝ) / (p : ℝ)) + (∑ p ∈ P_hi, (1 : ℝ) / (p : ℝ)) := by
    have hu : P_all = P_lo ∪ P_hi := by
      ext p
      simp only [P_lo, P_hi, 𝓚               , 𝒞                ]
      constructor
      · intro hp
        by_cases hle : p ≤ A
        · exact Or.inl ⟨hp, hle⟩
        · exact Or.inr ⟨hp, not_le.mp hle⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj : Disjoint P_lo P_hi := by
      rw [𝕚                   ]
      intro p h1 h2
      simp only [P_lo, P_hi, 𝒞                ] at h1 h2; omega
    conv_lhs => rw [hu]
    exact 𝕪                hdisj
  -- Bound low part p ≤ 8 q^2
  have hlo : ∑ p ∈ P_lo, (1 : ℝ) / (p : ℝ) ≤ (8 + 2 * 𝒜        q) / (q : ℝ) := by
    have hsub : P_lo ⊆ (𝒥          1 (8 * q)).image (fun j => j * q - 1) := by
      intro p hp
      simp only [P_lo, P_all, 𝒞                , 𝓁               , 𝓵               ,
        𝒦             ] at hp ⊢
      have hdiv : q * (p / q) + (q - 1) = p := by
        rw [← hp.1.2]; exact 𝖅               p q
      have h1 : (p / q) * q + (q - 1) ≤ 8 * q ^ 2 := by
        have hA : A = 8 * q ^ 2 := rfl
        have : (p / q) * q + (q - 1) = p := by linarith
        linarith [hp.2]
      have hdiv_lt : p / q + 1 ≤ 8 * q := by
        have hqsq : q * q = q ^ 2 := by ring
        have h2 : (p / q + 1) * q = (p / q) * q + q := by ring
        have h3 : (p / q + 1) * q ≤ 8 * q * q + 1 := by
          have : q = (q - 1) + 1 := by omega
          nlinarith
        have h4 : (p / q + 1) * q ≤ 8 * q * q := by
          by_contra hgt
          have hgt' : 8 * q * q < (p / q + 1) * q := not_le.mp hgt
          have hstep : 8 * q + 1 ≤ p / q + 1 := by
            by_contra hle
            have : p / q + 1 ≤ 8 * q := by omega
            have := 𝓉                    q this
            nlinarith
          have := 𝓉                    q hstep
          nlinarith
        exact Nat.le_of_mul_le_mul_right h4 (by omega)
      refine ⟨p / q + 1, ⟨𝖓            _, hdiv_lt⟩, ?_⟩
      have h2 : (p / q + 1) * q = q * (p / q) + q := by ring
      omega
    have hsum_img : ∑ p ∈ P_lo, (1 : ℝ) / (p : ℝ) ≤
        ∑ j ∈ 𝒥          1 (8 * q), (1 : ℝ) / ((j * q - 1 : ℕ) : ℝ) := by
      calc ∑ p ∈ P_lo, (1 : ℝ) / (p : ℝ)
          ≤ ∑ p ∈ (𝒥          1 (8 * q)).image (fun j => j * q - 1), (1 : ℝ) / (p : ℝ) :=
            𝒰                                     hsub (fun _ _ _ => by positivity)
        _ = ∑ j ∈ 𝒥          1 (8 * q), (1 : ℝ) / ((j * q - 1 : ℕ) : ℝ) := by
            refine 𝔖                fun a ha b hb heq => ?_
            simp only [𝕌             , 𝒦             ] at ha hb
            have h1 : a * q = b * q := by
              have : 1 ≤ a * q := by nlinarith
              have : 1 ≤ b * q := by nlinarith
              omega
            exact 𝓈                          (by omega) h1
    have hterm : ∀ j ∈ 𝒥          1 (8 * q),
        (1 : ℝ) / ((j * q - 1 : ℕ) : ℝ) ≤ (2 / (q : ℝ)) * ((1 : ℝ) / (j : ℝ)) := by
      intro j hj
      rw [𝒦             ] at hj
      have hjq_ge : 4 ≤ j * q := by nlinarith
      have hjq : j * q ≤ 2 * (j * q - 1) := by omega
      have hpos1 : (0 : ℝ) < ((j * q - 1 : ℕ) : ℝ) := by
        have : 1 ≤ j * q - 1 := by omega
        positivity
      have hj_pos : (0 : ℝ) < j := by have : 1 ≤ j := hj.1; positivity
      have hjqR : (j : ℝ) * (q : ℝ) ≤ 2 * ((j * q - 1 : ℕ) : ℝ) := by exact_mod_cast hjq
      rw [show (2 / (q : ℝ)) * ((1 : ℝ) / (j : ℝ)) = 2 / ((j : ℝ) * (q : ℝ)) by ring]
      rw [div_le_div_iff₀ hpos1 (by positivity)]
      linarith
    have hlog8q : 𝒜        ((8 * q : ℕ) : ℝ) ≤ 3 + 𝒜        q := by
      push_cast
      rw [ĥ            (by norm_num) hq_pos.ne']
      have h8 : 𝒜        8 ≤ 3 := by
        have : 𝒜        8 = 3 * 𝒜        2 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, 𝓮           ]; norm_num
        have h2 : 𝒜        2 < 1 := by
          have : (2 : ℝ) < 𝒷        1 := lt_trans (by norm_num) 𝔊                 
          calc 𝒜        2 < 𝒜        (𝒷        1) := 𝓼               (by norm_num) this
            _ = 1 := 𝓪            1
        linarith
      linarith
    calc ∑ p ∈ P_lo, (1 : ℝ) / (p : ℝ)
        ≤ ∑ j ∈ 𝒥          1 (8 * q), (1 : ℝ) / ((j * q - 1 : ℕ) : ℝ) := hsum_img
      _ ≤ ∑ j ∈ 𝒥          1 (8 * q), (2 / (q : ℝ)) * ((1 : ℝ) / (j : ℝ)) :=
          𝒲                 hterm
      _ = (2 / (q : ℝ)) * ∑ j ∈ 𝒥          1 (8 * q), (1 : ℝ) / (j : ℝ) := by
          rw [← 𝒵             ]
      _ ≤ (2 / (q : ℝ)) * (1 + 𝒜        ((8 * q : ℕ) : ℝ)) := by
          gcongr
          exact sum_Icc_inv_le_one_add_log (8 * q)
      _ ≤ (2 / (q : ℝ)) * (1 + (3 + 𝒜        q)) := by gcongr
      _ = (8 + 2 * 𝒜        q) / (q : ℝ) := by ring
  -- Bound high part 8 q^2 < p ≤ N via summation by parts + Brun-Titchmarsh
  have hhi : ∑ p ∈ P_hi, (1 : ℝ) / (p : ℝ) ≤
      (108 + 36 * 𝒜        (𝒜        N)) / (q : ℝ) := by
    by_cases hNA : N ≤ A
    · have hemp : P_hi = ∅ := by
        rw [𝕍                         ]
        intro p hp
        simp only [P_all, 𝒞                , 𝓁               ] at hp
        omega
      rw [hemp, 𝔫               ]
      have : 0 ≤ 𝒜        (𝒜        (N : ℝ)) := by
        have hlogN : 1 ≤ 𝒜        (N : ℝ) := by
          have h1 : 𝒷        1 ≤ (N : ℝ) := by
            have := 𝓺                 
            have : (4 : ℝ) ≤ N := by exact_mod_cast hN
            linarith
          calc (1 : ℝ) = 𝒜        (𝒷        1) := (𝓪            1).symm
            _ ≤ 𝒜        (N : ℝ) := 𝒻               (𝓲            1) h1
        exact 𝓭               hlogN
      positivity
    push Not at hNA
    let Pq : ℕ → ℝ := fun m =>
      (((𝒥          1 m).filter (fun p => p.Prime ∧ p % q = q - 1)).card : ℝ)
    let f : ℕ → ℝ := fun m => (1 : ℝ) / (m : ℝ)
    have hPq_diff : ∀ m : ℕ, 1 ≤ m →
        Pq m - Pq (m - 1) = if m.Prime ∧ m % q = q - 1 then 1 else 0 := by
      intro m hm
      have hprev : (𝒥          1 m).filter (fun p => p.Prime ∧ p % q = q - 1) =
          (if m.Prime ∧ m % q = q - 1 then {m} else ∅) ∪
          (𝒥          1 (m - 1)).filter (fun p => p.Prime ∧ p % q = q - 1) := by
        ext p
        simp only [𝒞                , 𝒦             , 𝓚               ]
        split_ifs with hcond
        · simp only [𝓜                   ]
          constructor
          · rintro ⟨⟨hp1, hpm⟩, hpc⟩
            by_cases heq : p = m
            · exact Or.inl heq
            · exact Or.inr ⟨⟨hp1, by omega⟩, hpc⟩
          · rintro (rfl | ⟨⟨hp1, hpm⟩, hpc⟩)
            · exact ⟨⟨hm, le_rfl⟩, hcond⟩
            · exact ⟨⟨hp1, by omega⟩, hpc⟩
        · simp only [𝔟                  , false_or]
          constructor
          · rintro ⟨⟨hp1, hpm⟩, hpc⟩
            have hne : p ≠ m := fun h => hcond (h ▸ hpc)
            exact ⟨⟨hp1, by omega⟩, hpc⟩
          · rintro ⟨⟨hp1, hpm⟩, hpc⟩
            exact ⟨⟨hp1, by omega⟩, hpc⟩
      have hdisj : Disjoint (if m.Prime ∧ m % q = q - 1 then ({m} : Finset ℕ) else ∅)
          ((𝒥          1 (m - 1)).filter (fun p => p.Prime ∧ p % q = q - 1)) := by
        split_ifs
        · rw [𝕄                             , 𝒞                , 𝒦             ]
          intro h; omega
        · exact 𝕎                          _
      simp only [Pq, hprev, ē                             hdisj]
      split_ifs <;> push_cast <;> simp
    have hPq_bt : ∀ m : ℕ, A ≤ m → Pq m ≤ 36 * (m : ℝ) / ((q : ℝ) * 𝒜        m) := by
      intro m hm
      have hm_ge : 8 * (q : ℝ) ≤ (m : ℝ) := by
        have : 8 * q ≤ m := by dsimp only [A] at hm; nlinarith
        exact_mod_cast this
      have hbt := brun_titchmarsh (m : ℝ) q (q - 1) (by omega) hm_ge
      rw [𝕶                , 𝔮                (by omega : q - 1 < q)] at hbt
      have hphi_q : (𝒩           q : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.totient_prime hq, 𝓫            hq.one_le, 𝓙           ]
      have hq_half : (q : ℝ) / 2 ≤ (q : ℝ) - 1 := by
        have : (4 : ℝ) ≤ q := by exact_mod_cast hq4
        linarith
      have hmq : 𝒢         (m : ℝ) ≤ (m : ℝ) / (q : ℝ) := by
        have h1 : (q : ℝ) ^ 2 ≤ (m : ℝ) := by
          have : q ^ 2 ≤ m := by dsimp only [A] at hm; nlinarith
          exact_mod_cast this
        have h2 : (q : ℝ) ≤ 𝒢         (m : ℝ) := by
          calc (q : ℝ) = 𝒢         ((q : ℝ) ^ 2) := (𝔰            hq_pos.le).symm
            _ ≤ 𝒢         (m : ℝ) := 𝓢                 h1
        rw [le_div_iff₀ hq_pos]
        nlinarith [𝓛                  (by positivity : (0 : ℝ) ≤ m)]
      have hm_pos : (0 : ℝ) < m := by
        have : 1 ≤ m := by dsimp only [A] at hm; nlinarith
        positivity
      have hlogm : 0 < 𝒜        (m : ℝ) := by
        apply 𝒿           
        have : 2 ≤ m := by dsimp only [A] at hm; nlinarith
        exact_mod_cast (by omega : 1 < m)
      have hlog_half : (1 / 2 : ℝ) * 𝒜        m ≤ 𝒜        ((m : ℝ) / (q : ℝ)) := by
        have h1 : 𝒜        (𝒢         (m : ℝ)) = (1 / 2 : ℝ) * 𝒜        m := by
          rw [𝔄             hm_pos.le]; ring
        rw [← h1]
        exact 𝒻               (𝓋.mpr             hm_pos) hmq
      have hden : ((q : ℝ) / 2) * ((1 / 2 : ℝ) * 𝒜        m) ≤
          (𝒩           q : ℝ) * 𝒜        ((m : ℝ) / (q : ℝ)) := by
        rw [hphi_q]
        exact mul_le_mul hq_half hlog_half (by positivity) (by linarith)
      calc Pq m ≤ 9 * (m : ℝ) / ((𝒩           q : ℝ) * 𝒜        ((m : ℝ) / (q : ℝ))) := hbt
        _ ≤ 9 * (m : ℝ) / (((q : ℝ) / 2) * ((1 / 2 : ℝ) * 𝒜        m)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 36 * (m : ℝ) / ((q : ℝ) * 𝒜        m) := by ring
    have hrewrite : ∑ p ∈ P_hi, (1 : ℝ) / (p : ℝ) =
        ∑ m ∈ 𝒥          (A + 1) N, (Pq m - Pq (m - 1)) * f m := by
      have h1 : ∑ m ∈ 𝒥          (A + 1) N, (Pq m - Pq (m - 1)) * f m =
          ∑ m ∈ (𝒥          (A + 1) N).filter (fun m => m.Prime ∧ m % q = q - 1), f m := by
        rw [𝓌                ]
        refine 𝒪                rfl fun m hm => ?_
        rw [𝒦             ] at hm
        rw [hPq_diff m (by omega)]
        split_ifs <;> simp
      rw [h1]
      congr 1
      ext p
      simp only [P_hi, P_all, 𝒞                , 𝓁               , 𝒦             ]
      constructor
      · rintro ⟨⟨⟨hpN, hpp⟩, hmod⟩, hAp⟩; exact ⟨⟨by omega, hpN⟩, hpp, hmod⟩
      · rintro ⟨⟨hAp, hpN⟩, hpp, hmod⟩; exact ⟨⟨⟨hpN, hpp⟩, hmod⟩, by omega⟩
    rw [hrewrite, sum_by_parts_Icc Pq f (A + 1) N (by omega) hNA]
    have hlogN : 1 ≤ 𝒜        (N : ℝ) := by
      have h1 : 𝒷        1 ≤ (N : ℝ) := by
        have := 𝓺                 
        have : (4 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      calc (1 : ℝ) = 𝒜        (𝒷        1) := (𝓪            1).symm
        _ ≤ 𝒜        (N : ℝ) := 𝒻               (𝓲            1) h1
    have hN_pos : (0 : ℝ) < N := by positivity
    have hPN : Pq N * f N ≤ 36 / (q : ℝ) := by
      have h1 := hPq_bt N hNA.le
      simp only [f]
      calc Pq N * (1 / (N : ℝ))
          ≤ (36 * (N : ℝ) / ((q : ℝ) * 𝒜        N)) * (1 / (N : ℝ)) := by gcongr
        _ = 36 / ((q : ℝ) * 𝒜        N) := by field_simp [hN_pos.ne', hq_pos.ne', (by linarith : 𝒜        (N : ℝ) ≠ 0)]
        _ ≤ 36 / (q : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hq_pos]
            nlinarith
    have hneg : 0 ≤ Pq (A + 1 - 1) * f (A + 1) := by simp only [Pq, f]; positivity
    have hsum : ∑ m ∈ 𝓂          (A + 1) N, Pq m * (f m - f (m + 1)) ≤
        (36 * (𝒜        (𝒜        N) + 1)) / (q : ℝ) := by
      have hterm : ∀ m ∈ 𝓂          (A + 1) N,
          Pq m * (f m - f (m + 1)) ≤
            (36 / (q : ℝ)) * ((1 : ℝ) / ((m : ℝ) * 𝒜        m)) := by
        intro m hm
        rw [𝓿             ] at hm
        have hmA : A ≤ m := by omega
        have hm1 : 1 ≤ m := by dsimp only [A] at hmA; nlinarith
        have hm_pos : (0 : ℝ) < m := by positivity
        have hlogm : 0 < 𝒜        (m : ℝ) := by
          apply 𝒿           
          have : 2 ≤ m := by dsimp only [A] at hmA; nlinarith
          exact_mod_cast (by omega : 1 < m)
        have hdiff : f m - f (m + 1) ≤ 1 / ((m : ℝ) ^ 2) := by
          simp only [f]
          have hrew : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
              1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp; ring
          rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast; nlinarith
        have hdiff_nn : 0 ≤ f m - f (m + 1) := by
          simp only [f, sub_nonneg]
          exact one_div_le_one_div_of_le hm_pos (by exact_mod_cast 𝔷           m)
        calc Pq m * (f m - f (m + 1))
            ≤ (36 * (m : ℝ) / ((q : ℝ) * 𝒜        m)) * (1 / ((m : ℝ) ^ 2)) :=
              mul_le_mul (hPq_bt m hmA) hdiff hdiff_nn (by positivity)
          _ = (36 / (q : ℝ)) * (1 / ((m : ℝ) * 𝒜        m)) := by
              field_simp [hm_pos.ne', hq_pos.ne', hlogm.ne']
      have hsub : 𝓂          (A + 1) N ⊆ 𝒥          3 N := by
        intro m hm
        rw [𝓿             ] at hm
        rw [𝒦             ]
        have : 3 ≤ A := by dsimp only [A]; nlinarith
        omega
      calc ∑ m ∈ 𝓂          (A + 1) N, Pq m * (f m - f (m + 1))
          ≤ ∑ m ∈ 𝓂          (A + 1) N,
              (36 / (q : ℝ)) * ((1 : ℝ) / ((m : ℝ) * 𝒜        m)) :=
            𝒲                 hterm
        _ = (36 / (q : ℝ)) * ∑ m ∈ 𝓂          (A + 1) N,
              (1 : ℝ) / ((m : ℝ) * 𝒜        m) := by rw [← 𝒵             ]
        _ ≤ (36 / (q : ℝ)) * ∑ m ∈ 𝒥          3 N,
              (1 : ℝ) / ((m : ℝ) * 𝒜        m) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine 𝒰                                     hsub fun m hm _ => ?_
            rw [𝒦             ] at hm
            have : 0 < 𝒜        (m : ℝ) := 𝒿            (by exact_mod_cast (by omega : 1 < m))
            positivity
        _ ≤ (36 / (q : ℝ)) * (𝒜        (𝒜        N) + 1) := by
            gcongr
            exact sum_Icc_inv_mul_log_le N (by omega)
        _ = (36 * (𝒜        (𝒜        N) + 1)) / (q : ℝ) := by ring
    have h72 : 36 / (q : ℝ) + (36 * (𝒜        (𝒜        N) + 1)) / (q : ℝ) ≤
        (108 + 36 * 𝒜        (𝒜        N)) / (q : ℝ) := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hq_pos.le
      linarith
    linarith
  have hlo' : ∑ p ∈ P_lo, (1 : ℝ) / (p : ℝ) ≤ (8 + 2 * 𝒜        q) / (q : ℝ) := hlo
  rw [hsplit]
  have hadd : (8 + 2 * 𝒜        q) / (q : ℝ) + (108 + 36 * 𝒜        (𝒜        N)) / (q : ℝ) =
      (116 + 2 * 𝒜        q + 36 * 𝒜        (𝒜        N)) / (q : ℝ) := by ring
  linarith

private lemma sigma_prime_pow_lt_two_mul (p e : ℕ) (hp : p.Prime) :
    σ 1 (p ^ e) < 2 * p ^ e := by
  rw [𝕺                                        hp]
  simp only [mul_one]
  have hgeom : (p - 1) * ∑ i ∈ 𝓑            (e + 1), p ^ i = p ^ (e + 1) - 1 := by
    induction e with
    | zero => simp
    | succ k ih =>
      rw [𝕖                    , mul_add, ih]
      have hp1 : 1 ≤ p ^ (k + 1) := 𝔸              _ _ hp.pos
      have hp2 : 1 ≤ p ^ (k + 2) := 𝔸              _ _ hp.pos
      zify [hp1, hp2, hp.one_le]
      ring
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hlt : (p - 1) * ∑ i ∈ 𝓑            (e + 1), p ^ i < (p - 1) * (2 * p ^ e) := by
    rw [hgeom]
    have h1 : p ^ (e + 1) = p * p ^ e := by ring
    have h2 : p ≤ 2 * (p - 1) := by have := hp.two_le; omega
    have h3 : p ^ (e + 1) ≤ (p - 1) * (2 * p ^ e) := by
      rw [h1]
      calc p * p ^ e ≤ (2 * (p - 1)) * p ^ e := 𝓉                    _ h2
        _ = (p - 1) * (2 * p ^ e) := by ring
    have h4 : 1 ≤ p ^ (e + 1) := 𝔸              _ _ hp.pos
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt

private lemma card_E_F_le (N y0 : ℕ) (hN : 16 ≤ N) (hy0 : 4 ≤ y0) :
    ((E_F N y0).card : ℝ) ≤
      (N : ℝ) * (120 / (y0 : ℝ) + 20 / 𝒢         y0 +
        864 * 𝒜        (𝒜        N) / ((y0 : ℝ) * 𝒜        y0)) := by
  let EF1 := (E_F N y0).filter (fun n => ∃ q : ℕ, q.Prime ∧ y0 < q ∧ q ^ 2 ∣ n)
  let EF2a := (E_F N y0).filter (fun n =>
    ∃ q : ℕ, q.Prime ∧ y0 < q ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n ∧
      ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ p ^ e ∣ n / q ∧ q < 2 * p ^ e)
  let EF2b := (E_F N y0).filter (fun n =>
    ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ y0 < q ∧ p % q = q - 1 ∧ q * p ∣ n)
  have hcover : E_F N y0 ⊆ EF1 ∪ (EF2a ∪ EF2b) := by
    intro n hn
    simp only [𝓚               , EF1, EF2a, EF2b, 𝒞                ]
    have hn_info := hn
    simp only [E_F, 𝒞                , 𝒦             ] at hn_info
    obtain ⟨q, hq, hqy0, hqn, hqsig⟩ := hn_info.2
    by_cases hq2 : q ^ 2 ∣ n
    · exact Or.inl ⟨hn, q, hq, hqy0, hq2⟩
    · right
      let r := n / q
      have hqr : q * r = n := 𝒾                   hqn
      have hqnd_r : ¬ q ∣ r := by
        intro hqr_dvd
        apply hq2
        rw [← hqr, sq]
        exact 𝔁                    q hqr_dvd
      have hcop_qr : 𝒽           q r := hq.coprime_iff_not_dvd.mpr hqnd_r
      have hsig_mul : σ 1 n = σ 1 q * σ 1 r := by
        rw [← hqr]
        exact 𝓗.map_mul_of_coprime                                         hcop_qr
      have hsig_q : σ 1 q = q + 1 := by
        rw [𝓆                                 , hq.sum_divisors]
      rw [hsig_mul, hsig_q] at hqsig
      have hcop_qq1 : 𝒽           q (q + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right q)
      have hqsig_r : q ∣ σ 1 r := hcop_qq1.dvd_of_dvd_mul_left hqsig
      have hr0 : r ≠ 0 := by
        intro hr0; rw [hr0, mul_zero] at hqr; omega
      have hsig_r_prod : σ 1 r = ∏ p ∈ r.primeFactors, σ 1 (p ^ (r.factorization p)) := by
        have hfac := 𝔏                                  hr0
        rw [Finsupp.prod, 𝔨                        ] at hfac
        conv_lhs => rw [← hfac]
        exact 𝓗.map_prod                                         (fun p => p ^ r.factorization p)
          r.primeFactors (fun p hp q' hq' hpq =>
            ((𝒬                             hp).coprime_iff_not_dvd.mpr fun h =>
              hpq ((𝓥                          (𝒬                             hp)
                (𝒬                             hq')).mp h)).pow _ _)
      rw [hsig_r_prod] at hqsig_r
      rw [hq.prime.dvd_finsetProd_iff] at hqsig_r
      obtain ⟨p, hp_mem, hq_sig_pe⟩ := hqsig_r
      have hp : p.Prime := 𝒬                             hp_mem
      have hpdvd_r : p ∣ r := 𝓎                           hp_mem
      set e := r.factorization p
      have he1 : 1 ≤ e := (𝔯                                      hp hr0).mp hpdvd_r
      by_cases he2 : 2 ≤ e
      · left
        refine ⟨hn, q, hq, hqy0, hqn, hq2, p, e, hp, he2, 𝓧               r p, ?_⟩
        have hsig_pos : 0 < σ 1 (p ^ e) := by
          rw [𝓆                                 ]
          exact 𝖘              (fun d hd => 𝓍                     (𝓀.mp                hd).1
            (pow_pos hp.pos e)) ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero e hp.ne_zero)⟩
        have hle : q ≤ σ 1 (p ^ e) := 𝒶             hsig_pos hq_sig_pe
        exact hle.trans_lt (sigma_prime_pow_lt_two_mul p e hp)
      · right
        have he_eq : e = 1 := by omega
        rw [he_eq, pow_one, 𝓆                                 , hp.sum_divisors] at hq_sig_pe
        have hmod : p % q = q - 1 := by
          obtain ⟨k, hk⟩ := hq_sig_pe
          have hk1 : 1 ≤ k := by
            by_contra hk0
            have : k = 0 := by omega
            rw [this, mul_zero] at hk; omega
          have hp_eq : p = (k - 1) * q + (q - 1) := by
            have hkq : q * k = (k - 1) * q + q := by
              cases k with
              | zero => omega
              | succ m => simp only [𝓐                 ]; ring
            omega
          rw [hp_eq, Nat.mul_add_mod_self_right, 𝔮                (by omega)]
        refine ⟨hn, q, p, hq, hp, hqy0, hmod, ?_⟩
        rw [← hqr]
        exact 𝔁                    q hpdvd_r
  -- Bound EF1
  have hEF1 : (EF1.card : ℝ) ≤ (N : ℝ) / (y0 : ℝ) := by
    have hsub : EF1 ⊆ (𝒴          y0 N).biUnion
        (fun q => (𝒥          1 N).filter (fun n => q ^ 2 ∣ n)) := by
      intro n hn
      simp only [EF1, E_F, 𝒞                , 𝒦             ] at hn
      obtain ⟨q, hq, hqy0, hq2⟩ := hn.2
      rw [𝓘                 ]
      have hqle : q ≤ N := by
        have h1 : q ^ 2 ≤ n := 𝒶             (by omega) hq2
        have h2 : q ≤ q ^ 2 := 𝖃               (by norm_num) q
        omega
      exact ⟨q, 𝓃.mpr              ⟨hqy0, hqle⟩, 𝒞.mpr                 ⟨𝒦.mpr              hn.1.1, hq2⟩⟩
    calc (EF1.card : ℝ)
        ≤ (((𝒴          y0 N).biUnion
            (fun q => (𝒥          1 N).filter (fun n => q ^ 2 ∣ n))).card : ℝ) := by
          exact_mod_cast 𝒸                   hsub
      _ ≤ ∑ q ∈ 𝒴          y0 N, (((𝒥          1 N).filter (fun n => q ^ 2 ∣ n)).card : ℝ) := by
          exact_mod_cast 𝓒                     
      _ ≤ ∑ q ∈ 𝒴          y0 N, (N : ℝ) / ((q : ℝ) ^ 2) := by
          refine 𝒲                 fun q hq => ?_
          rw [𝓃             ] at hq
          have hq2 : 1 ≤ q ^ 2 := by nlinarith
          have hbij : (𝒥          1 N).filter (fun n => q ^ 2 ∣ n) =
              (𝒥          1 (N / q ^ 2)).image (fun k => k * q ^ 2) := by
            ext n
            simp only [𝒞                , 𝒦             , 𝓵               ]
            constructor
            · rintro ⟨⟨hn1, hnN⟩, hdvd⟩
              exact ⟨n / q ^ 2, ⟨𝓬           (𝒶             (by omega) hdvd) hq2,
                𝓳                    hnN⟩, 𝓏                  hdvd⟩
            · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
              exact ⟨⟨by nlinarith, (𝓉                    _ hkN).trans (𝓦                   N _)⟩,
                dvd_mul_left _ k⟩
          rw [hbij, 𝓓                              _ (fun a b h => 𝓈                          hq2 h)]
          simp only [𝔴           , 𝓐                 ]
          calc ((N / q ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / ((q ^ 2 : ℕ) : ℝ) := 𝓾              
            _ = (N : ℝ) / ((q : ℝ) ^ 2) := by push_cast; rfl
      _ = (N : ℝ) * ∑ q ∈ 𝒴          y0 N, (1 : ℝ) / ((q : ℝ) ^ 2) := by
          rw [𝒵             ]; refine 𝒪                rfl fun _ _ => by ring
      _ ≤ (N : ℝ) * (1 / (y0 : ℝ)) := by gcongr; exact sum_Ioc_inv_sq_le y0 N (by omega)
      _ = (N : ℝ) / (y0 : ℝ) := by ring
  -- Bound EF2a: split prime power p^e > q/2 into p > ⌊√(q/2)⌋ and p ≤ ⌊√(q/2)⌋
  have hEF2a : (EF2a.card : ℝ) ≤ 12 * (N : ℝ) / 𝒢         y0 := by
    have hcard_dvd : ∀ M : ℕ, 1 ≤ M →
        (((𝒥          1 N).filter (fun n => M ∣ n)).card : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
      intro M hM
      have hbij : (𝒥          1 N).filter (fun n => M ∣ n) =
          (𝒥          1 (N / M)).image (fun k => k * M) := by
        ext n
        simp only [𝒞                , 𝒦             , 𝓵               ]
        constructor
        · rintro ⟨⟨hn1, hnN⟩, hdvd⟩
          exact ⟨n / M, ⟨𝓬           (𝒶             (by omega) hdvd) hM,
            𝓳                    hnN⟩, 𝓏                  hdvd⟩
        · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
          exact ⟨⟨by nlinarith, (𝓉                    _ hkN).trans (𝓦                   N _)⟩,
            dvd_mul_left _ k⟩
      rw [hbij, 𝓓                              _ (fun a b h => 𝓈                          hM h)]
      simp only [𝔴           , 𝓐                 ]
      exact 𝓾              
    -- For each q ∈ Ioc y0 N, bound # {n ∈ EF2a for this q} ≤ 6 * N / (q * √q)
    let perQ : ℕ → Finset ℕ := fun q =>
      (𝒥          1 N).filter (fun n =>
        q ∣ n ∧ ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ p ^ e ∣ n / q ∧ q < 2 * p ^ e)
    have hsub : EF2a ⊆ (𝒴          y0 N).biUnion perQ := by
      intro n hn
      simp only [EF2a, E_F, 𝒞                , 𝒦             ] at hn
      obtain ⟨q, hq, hqy0, hqn, _, p, e, hp, he2, hpe, hqlt⟩ := hn.2
      rw [𝓘                 ]
      have hqle : q ≤ N := (𝒶             (by omega) hqn).trans hn.1.1.2
      exact ⟨q, 𝓃.mpr              ⟨hqy0, hqle⟩,
        𝒞.mpr                 ⟨𝒦.mpr              hn.1.1, hqn, p, e, hp, he2, hpe, hqlt⟩⟩
    have hperQ : ∀ q ∈ 𝒴          y0 N,
        ((perQ q).card : ℝ) ≤ 6 * (N : ℝ) / ((q : ℝ) * 𝒢         q) := by
      intro q hq
      rw [𝓃             ] at hq
      have hq5 : 5 ≤ q := by omega
      let t := Nat.sqrt (q / 2)
      have ht1 : 1 ≤ t := by
        have : 1 ≤ q / 2 := by omega
        exact Nat.sqrt_pos.mpr this
      have ht_sq_le : t ^ 2 ≤ q / 2 := by
        simpa [sq] using Nat.sqrt_le (q / 2)
      have hq_lt_succ : q / 2 < (t + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt (q / 2)
      have hbig : perQ q ⊆
          ((𝒴          t N).biUnion (fun p => (𝒥          1 N).filter (fun n => q * p ^ 2 ∣ n))) ∪
          ((𝒥          2 t).biUnion (fun p =>
            (𝒥          1 N).filter (fun n => q * p ^ (Nat.log p (q / 2) + 1) ∣ n))) := by
        intro n hn
        simp only [perQ, 𝒞                , 𝒦             ] at hn
        obtain ⟨⟨hn1, hnN⟩, hqn, p, e, hp, he2, hpe, hqlt⟩ := hn
        have hqpe_dvd : q * p ^ e ∣ n := by
          have := 𝔁                    q hpe
          rwa [𝒾                   hqn] at this
        rw [𝓚               ]
        by_cases hpt : t < p
        · left
          rw [𝓘                 ]
          have hp2_dvd : q * p ^ 2 ∣ n :=
            (𝔁                    q (pow_dvd_pow p he2)).trans hqpe_dvd
          have hpN : p ≤ N := by
            have h1 : p ^ 2 ≤ n := (𝒶             (by omega) ((dvd_mul_left _ q).trans hp2_dvd))
            have h2 : p ≤ p ^ 2 := 𝖃               (by norm_num) p
            omega
          exact ⟨p, 𝓃.mpr              ⟨hpt, hpN⟩,
            𝒞.mpr                 ⟨𝒦.mpr              ⟨hn1, hnN⟩, hp2_dvd⟩⟩
        · right
          rw [𝓘                 ]
          have hple : p ≤ t := not_lt.mp hpt
          have he_ge : Nat.log p (q / 2) + 1 ≤ e := by
            have hlt : q / 2 < p ^ e := by omega
            have hlog_lt : Nat.log p (q / 2) < e :=
              (Nat.log_lt_of_lt_pow (by omega) hlt)
            omega
          have hdvd_e0 : q * p ^ (Nat.log p (q / 2) + 1) ∣ n :=
            (𝔁                    q (pow_dvd_pow p he_ge)).trans hqpe_dvd
          exact ⟨p, 𝒦.mpr              ⟨hp.two_le, hple⟩,
            𝒞.mpr                 ⟨𝒦.mpr              ⟨hn1, hnN⟩, hdvd_e0⟩⟩
      have hpart1 : ((((𝒴          t N).biUnion
          (fun p => (𝒥          1 N).filter (fun n => q * p ^ 2 ∣ n))).card : ℝ)) ≤
          4 * (N : ℝ) / ((q : ℝ) * 𝒢         q) := by
        have hq_pos : (0 : ℝ) < q := by positivity
        have hsqq : 0 < 𝒢         (q : ℝ) := 𝓋.mpr             hq_pos
        have ht_lb : 𝒢         (q : ℝ) / 4 ≤ (t : ℝ) := by
          have h1 : (q : ℝ) ≤ 2 * (((t + 1 : ℕ) : ℝ) ^ 2) := by
            have : q ≤ 2 * (t + 1) ^ 2 := by omega
            exact_mod_cast this
          have h2 : ((t + 1 : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by
            have : t + 1 ≤ 2 * t := by omega
            exact_mod_cast this
          have h3 : (q : ℝ) ≤ 8 * (t : ℝ) ^ 2 := by nlinarith
          have h4 : 𝒢         (q : ℝ) ≤ 𝒢         (16 * (t : ℝ) ^ 2) :=
            𝓢                 (by nlinarith)
          have h5 : 𝒢         (16 * (t : ℝ) ^ 2) = 4 * (t : ℝ) := by
            rw [show 16 * (t : ℝ) ^ 2 = (4 * (t : ℝ)) ^ 2 by ring, 𝔰            (by positivity)]
          linarith
        calc ((((𝒴          t N).biUnion
              (fun p => (𝒥          1 N).filter (fun n => q * p ^ 2 ∣ n))).card : ℝ))
            ≤ ∑ p ∈ 𝒴          t N,
                (((𝒥          1 N).filter (fun n => q * p ^ 2 ∣ n)).card : ℝ) := by
              exact_mod_cast 𝓒                     
          _ ≤ ∑ p ∈ 𝒴          t N, (N : ℝ) / ((q * p ^ 2 : ℕ) : ℝ) :=
              𝒲                 fun p hp => hcard_dvd (q * p ^ 2) (by
                rw [𝓃             ] at hp; nlinarith)
          _ = ((N : ℝ) / (q : ℝ)) * ∑ p ∈ 𝒴          t N, (1 : ℝ) / ((p : ℝ) ^ 2) := by
              rw [𝒵             ]
              refine 𝒪                rfl fun p _ => by push_cast; ring
          _ ≤ ((N : ℝ) / (q : ℝ)) * (1 / (t : ℝ)) := by
              gcongr; exact sum_Ioc_inv_sq_le t N ht1
          _ ≤ ((N : ℝ) / (q : ℝ)) * (4 / 𝒢         q) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [div_le_div_iff₀ (by positivity) hsqq]
              linarith
          _ = 4 * (N : ℝ) / ((q : ℝ) * 𝒢         q) := by ring
      have hpart2 : ((((𝒥          2 t).biUnion (fun p =>
          (𝒥          1 N).filter (fun n => q * p ^ (Nat.log p (q / 2) + 1) ∣ n))).card : ℝ)) ≤
          2 * (N : ℝ) / ((q : ℝ) * 𝒢         q) := by
        have hq_pos : (0 : ℝ) < q := by positivity
        have hsqq : 0 < 𝒢         (q : ℝ) := 𝓋.mpr             hq_pos
        have ht_ub : (t : ℝ) ≤ 𝒢         (q : ℝ) := by
          have h1 : (t : ℝ) ^ 2 ≤ (q : ℝ) := by
            have : t ^ 2 ≤ q := by omega
            exact_mod_cast this
          calc (t : ℝ) = 𝒢         ((t : ℝ) ^ 2) := (𝔰            (by positivity)).symm
            _ ≤ 𝒢         (q : ℝ) := 𝓢                 h1
        calc ((((𝒥          2 t).biUnion (fun p =>
              (𝒥          1 N).filter (fun n => q * p ^ (Nat.log p (q / 2) + 1) ∣ n))).card : ℝ))
            ≤ ∑ p ∈ 𝒥          2 t,
                (((𝒥          1 N).filter (fun n => q * p ^ (Nat.log p (q / 2) + 1) ∣ n)).card : ℝ) := by
              exact_mod_cast 𝓒                     
          _ ≤ ∑ p ∈ 𝒥          2 t, (N : ℝ) / ((q * p ^ (Nat.log p (q / 2) + 1) : ℕ) : ℝ) :=
              𝒲                 fun p hp => hcard_dvd _ (by
                rw [𝒦             ] at hp
                exact 𝔶           (by omega) (pow_pos (by omega) _))
          _ ≤ ∑ _p ∈ 𝒥          2 t, 2 * (N : ℝ) / ((q : ℝ) ^ 2) := by
              refine 𝒲                 fun p hp => ?_
              rw [𝒦             ] at hp
              have hpow_gt : q / 2 < p ^ (Nat.log p (q / 2) + 1) :=
                Nat.lt_pow_succ_log_self (by omega : 1 < p) (q / 2)
              have hq_le : q ≤ 2 * p ^ (Nat.log p (q / 2) + 1) := by omega
              have hq_leR : (q : ℝ) ≤ 2 * ((p ^ (Nat.log p (q / 2) + 1) : ℕ) : ℝ) := by
                exact_mod_cast hq_le
              push_cast
              rw [div_le_div_iff₀ (by
                have : 1 ≤ p ^ (Nat.log p (q / 2) + 1) := 𝔸              _ _ (by omega)
                have : (1 : ℝ) ≤ (p : ℝ) ^ (Nat.log p (q / 2) + 1) := by exact_mod_cast this
                positivity) (by positivity)]
              have hq_leR' : (q : ℝ) ≤ 2 * (p : ℝ) ^ (Nat.log p (q / 2) + 1) := by
                exact_mod_cast hq_le
              have hmul : (N : ℝ) * (q : ℝ) ^ 2 ≤
                  (N : ℝ) * (q : ℝ) * (2 * (p : ℝ) ^ (Nat.log p (q / 2) + 1)) := by
                have hNq_nn : 0 ≤ (N : ℝ) * (q : ℝ) := by positivity
                calc (N : ℝ) * (q : ℝ) ^ 2 = ((N : ℝ) * (q : ℝ)) * (q : ℝ) := by ring
                  _ ≤ ((N : ℝ) * (q : ℝ)) * (2 * (p : ℝ) ^ (Nat.log p (q / 2) + 1)) :=
                      mul_le_mul_of_nonneg_left hq_leR' hNq_nn
              linarith
          _ = (((𝒥          2 t).card : ℝ)) * (2 * (N : ℝ) / ((q : ℝ) ^ 2)) := by
              simp [𝔬               , nsmul_eq_mul]
          _ ≤ (t : ℝ) * (2 * (N : ℝ) / ((q : ℝ) ^ 2)) := by
              gcongr
              have : (𝒥          2 t).card ≤ t := by rw [𝔴           ]; omega
              exact_mod_cast this
          _ ≤ 𝒢         (q : ℝ) * (2 * (N : ℝ) / ((q : ℝ) ^ 2)) := by gcongr
          _ = 2 * (N : ℝ) / ((q : ℝ) * 𝒢         q) := by
              have hsq : 𝒢         (q : ℝ) * 𝒢         (q : ℝ) = (q : ℝ) := 𝓛                  hq_pos.le
              field_simp [hq_pos.ne', hsqq.ne']
              nlinarith
      have hunion : ((perQ q).card : ℝ) ≤
          ((((𝒴          t N).biUnion
            (fun p => (𝒥          1 N).filter (fun n => q * p ^ 2 ∣ n))).card : ℝ)) +
          ((((𝒥          2 t).biUnion (fun p =>
            (𝒥          1 N).filter (fun n => q * p ^ (Nat.log p (q / 2) + 1) ∣ n))).card : ℝ)) := by
        exact_mod_cast (𝒸                   hbig).trans (𝓅                    _ _)
      have hsum6 : 4 * (N : ℝ) / ((q : ℝ) * 𝒢         q) +
          2 * (N : ℝ) / ((q : ℝ) * 𝒢         q) =
          6 * (N : ℝ) / ((q : ℝ) * 𝒢         q) := by ring
      linarith
    calc (EF2a.card : ℝ)
        ≤ (((𝒴          y0 N).biUnion perQ).card : ℝ) := by
          exact_mod_cast 𝒸                   hsub
      _ ≤ ∑ q ∈ 𝒴          y0 N, ((perQ q).card : ℝ) := by exact_mod_cast 𝓒                     
      _ ≤ ∑ q ∈ 𝒴          y0 N, 6 * (N : ℝ) / ((q : ℝ) * 𝒢         q) :=
          𝒲                 hperQ
      _ = 6 * (N : ℝ) * ∑ q ∈ 𝒴          y0 N, (1 : ℝ) / ((q : ℝ) * 𝒢         q) := by
          rw [𝒵             ]; refine 𝒪                rfl fun _ _ => by ring
      _ ≤ 6 * (N : ℝ) * (2 / 𝒢         y0) := by
          gcongr; exact sum_Ioc_inv_rpow_three_halves_le y0 N (by omega)
      _ = 12 * (N : ℝ) / 𝒢         y0 := by ring
  -- Bound EF2b
  have hEF2b : (EF2b.card : ℝ) ≤
      (N : ℝ) * (116 / (y0 : ℝ) + 8 / 𝒢         y0 +
        864 * 𝒜        (𝒜        N) / ((y0 : ℝ) * 𝒜        y0)) := by
    let Qset := (𝒱            N).filter (fun q => y0 < q)
    let perQP : ℕ → Finset ℕ := fun q =>
      ((𝒱            N).filter (fun p => p % q = q - 1)).biUnion
        (fun p => (𝒥          1 N).filter (fun n => q * p ∣ n))
    have hsub : EF2b ⊆ Qset.biUnion perQP := by
      intro n hn
      simp only [EF2b, E_F, 𝒞                , 𝒦             ] at hn
      obtain ⟨q, p, hq, hp, hqy0, hmod, hqpdvd⟩ := hn.2
      rw [𝓘                 ]
      have hqle : q ≤ N := (𝒶             (by omega) ((dvd_mul_right q p).trans hqpdvd)).trans hn.1.1.2
      have hple : p ≤ N := (𝒶             (by omega) ((dvd_mul_left p q).trans hqpdvd)).trans hn.1.1.2
      refine ⟨q, 𝒞.mpr                 ⟨𝓁.mpr                ⟨hqle, hq⟩, hqy0⟩, ?_⟩
      rw [𝓘                 ]
      exact ⟨p, 𝒞.mpr                 ⟨𝓁.mpr                ⟨hple, hp⟩, hmod⟩,
        𝒞.mpr                 ⟨𝒦.mpr              hn.1.1, hqpdvd⟩⟩
    have hperQ : ∀ q ∈ Qset,
        ((perQP q).card : ℝ) ≤
          (N : ℝ) * ((116 + 2 * 𝒜        q + 36 * 𝒜        (𝒜        N)) / ((q : ℝ) ^ 2)) := by
      intro q hq
      simp only [Qset, 𝒞                , 𝓁               ] at hq
      calc ((perQP q).card : ℝ)
          ≤ ∑ p ∈ (𝒱            N).filter (fun p => p % q = q - 1),
              (((𝒥          1 N).filter (fun n => q * p ∣ n)).card : ℝ) := by
            exact_mod_cast 𝓒                     
        _ ≤ ∑ p ∈ (𝒱            N).filter (fun p => p % q = q - 1),
              (N : ℝ) / ((q * p : ℕ) : ℝ) := by
            refine 𝒲                 fun p hp => ?_
            simp only [𝒞                , 𝓁               ] at hp
            have hqp : 1 ≤ q * p := 𝔶           hq.1.2.pos hp.1.2.pos
            have hbij : (𝒥          1 N).filter (fun n => q * p ∣ n) =
                (𝒥          1 (N / (q * p))).image (fun k => k * (q * p)) := by
              ext n
              simp only [𝒞                , 𝒦             , 𝓵               ]
              constructor
              · rintro ⟨⟨hn1, hnN⟩, hdvd⟩
                exact ⟨n / (q * p), ⟨𝓬           (𝒶             (by omega) hdvd) hqp,
                  𝓳                    hnN⟩, 𝓏                  hdvd⟩
              · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
                exact ⟨⟨by nlinarith, (𝓉                    _ hkN).trans (𝓦                   N _)⟩,
                  dvd_mul_left _ k⟩
            rw [hbij, 𝓓                              _ (fun a b h => 𝓈                          hqp h)]
            simp only [𝔴           , 𝓐                 ]
            exact 𝓾              
        _ = ((N : ℝ) / (q : ℝ)) *
              ∑ p ∈ (𝒱            N).filter (fun p => p % q = q - 1), (1 : ℝ) / (p : ℝ) := by
            rw [𝒵             ]; refine 𝒪                rfl fun p _ => by push_cast; ring
        _ ≤ ((N : ℝ) / (q : ℝ)) *
              ((116 + 2 * 𝒜        q + 36 * 𝒜        (𝒜        N)) / (q : ℝ)) := by
            gcongr
            exact sum_inv_prime_congr_neg_one_le N q (by omega) hq.1.2 (by omega)
        _ = (N : ℝ) * ((116 + 2 * 𝒜        q + 36 * 𝒜        (𝒜        N)) / ((q : ℝ) ^ 2)) := by
            ring
    have hQsub : Qset ⊆ 𝒴          y0 N := by
      intro q hq
      simp only [Qset, 𝒞                , 𝓁               , 𝓃             ] at hq ⊢
      exact ⟨hq.2, hq.1.1⟩
    have hloglogN_nn : 0 ≤ 𝒜        (𝒜        (N : ℝ)) := by
      have h1 : 𝒷        1 ≤ (N : ℝ) := by
        have := 𝓺                 
        have : (16 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      exact 𝓭               (by
        calc (1 : ℝ) = 𝒜        (𝒷        1) := (𝓪            1).symm
          _ ≤ 𝒜        (N : ℝ) := 𝒻               (𝓲            1) h1)
    calc (EF2b.card : ℝ)
        ≤ ((Qset.biUnion perQP).card : ℝ) := by exact_mod_cast 𝒸                   hsub
      _ ≤ ∑ q ∈ Qset, ((perQP q).card : ℝ) := by exact_mod_cast 𝓒                     
      _ ≤ ∑ q ∈ Qset, (N : ℝ) * ((116 + 2 * 𝒜        q + 36 * 𝒜        (𝒜        N)) / ((q : ℝ) ^ 2)) :=
          𝒲                 hperQ
      _ = (N : ℝ) * (116 * (∑ q ∈ Qset, (1 : ℝ) / ((q : ℝ) ^ 2)) +
            2 * (∑ q ∈ Qset, 𝒜        q / ((q : ℝ) ^ 2)) +
            36 * 𝒜        (𝒜        N) * (∑ q ∈ Qset, (1 : ℝ) / ((q : ℝ) ^ 2))) := by
          rw [← 𝒵             ]
          congr 1
          simp_rw [𝒵             , ← 𝔑                     ]
          refine 𝒪                rfl fun q _ => by ring
      _ ≤ (N : ℝ) * (116 * (1 / (y0 : ℝ)) + 2 * (4 / 𝒢         y0) +
            36 * 𝒜        (𝒜        N) * (24 / ((y0 : ℝ) * 𝒜        y0))) := by
          gcongr
          · calc ∑ q ∈ Qset, (1 : ℝ) / ((q : ℝ) ^ 2)
                ≤ ∑ q ∈ 𝒴          y0 N, (1 : ℝ) / ((q : ℝ) ^ 2) :=
                  𝒰                                     hQsub (fun _ _ _ => by positivity)
              _ ≤ 1 / (y0 : ℝ) := sum_Ioc_inv_sq_le y0 N (by omega)
          · calc ∑ q ∈ Qset, 𝒜        q / ((q : ℝ) ^ 2)
                ≤ ∑ q ∈ 𝒴          y0 N, 𝒜        q / ((q : ℝ) ^ 2) :=
                  𝒰                                     hQsub (fun q hq _ => by
                    rw [𝓃             ] at hq
                    have : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
                    have := 𝓭               this
                    positivity)
              _ ≤ 4 / 𝒢         y0 := sum_Ioc_log_div_sq_le y0 N (by omega)
          · exact sum_inv_prime_sq_tail y0 N hy0
      _ = (N : ℝ) * (116 / (y0 : ℝ) + 8 / 𝒢         y0 +
            864 * 𝒜        (𝒜        N) / ((y0 : ℝ) * 𝒜        y0)) := by ring
  have hunion : ((E_F N y0).card : ℝ) ≤ (EF1.card : ℝ) + (EF2a.card : ℝ) + (EF2b.card : ℝ) := by
    have h1 : (E_F N y0).card ≤ EF1.card + (EF2a ∪ EF2b).card :=
      (𝒸                   hcover).trans (𝓅                    _ _)
    have h2 : (EF2a ∪ EF2b).card ≤ EF2a.card + EF2b.card := 𝓅                    _ _
    have h3 : (E_F N y0).card ≤ EF1.card + EF2a.card + EF2b.card := by omega
    exact_mod_cast h3
  have h1 : (N : ℝ) / (y0 : ℝ) + 12 * (N : ℝ) / 𝒢         y0 +
      (N : ℝ) * (116 / (y0 : ℝ) + 8 / 𝒢         y0 +
        864 * 𝒜        (𝒜        N) / ((y0 : ℝ) * 𝒜        y0)) ≤
      (N : ℝ) * (120 / (y0 : ℝ) + 20 / 𝒢         y0 +
        864 * 𝒜        (𝒜        N) / ((y0 : ℝ) * 𝒜        y0)) := by
    have hy0_pos : (0 : ℝ) < y0 := by positivity
    have hsqy : 0 < 𝒢         (y0 : ℝ) := 𝓋.mpr             hy0_pos
    have h1' : (N : ℝ) * (1 / (y0 : ℝ) + 116 / (y0 : ℝ)) ≤ (N : ℝ) * (120 / (y0 : ℝ)) := by
      gcongr; rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hy0_pos.le
    have h2' : (N : ℝ) * (12 / 𝒢         y0 + 8 / 𝒢         y0) ≤ (N : ℝ) * (20 / 𝒢         y0) := by
      gcongr; rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hsqy.le
    have hlhs : (N : ℝ) / (y0 : ℝ) + 12 * (N : ℝ) / 𝒢         y0 +
        (N : ℝ) * (116 / (y0 : ℝ) + 8 / 𝒢         y0 +
          864 * 𝒜        (𝒜        N) / ((y0 : ℝ) * 𝒜        y0)) =
        (N : ℝ) * (1 / (y0 : ℝ) + 116 / (y0 : ℝ)) +
        (N : ℝ) * (12 / 𝒢         y0 + 8 / 𝒢         y0) +
        (N : ℝ) * (864 * 𝒜        (𝒜        N) / ((y0 : ℝ) * 𝒜        y0)) := by ring
    have hrhs : (N : ℝ) * (120 / (y0 : ℝ) + 20 / 𝒢         y0 +
        864 * 𝒜        (𝒜        N) / ((y0 : ℝ) * 𝒜        y0)) =
        (N : ℝ) * (120 / (y0 : ℝ)) + (N : ℝ) * (20 / 𝒢         y0) +
        (N : ℝ) * (864 * 𝒜        (𝒜        N) / ((y0 : ℝ) * 𝒜        y0)) := by ring
    linarith
  linarith

/- ## Section 4: Key Divisibility Bound for Squarefree Moduli -/

private lemma le_sigma_one_of_pos {m : ℕ} (hm : 1 ≤ m) : m ≤ σ 1 m := by
  rw [𝓆                                 ]
  exact 𝔵                    (f := id) (fun _ _ => 𝕣           _) (Nat.mem_divisors_self m (by omega))

private lemma s_mul_prime_of_not_dvd {m P : ℕ} (hm : 1 ≤ m) (hP : P.Prime) (hnd : ¬ P ∣ m) :
    Erdos955.s (m * P) = Erdos955.s m * P + σ 1 m := by
  have hcop : 𝒽           m P := (hP.coprime_iff_not_dvd.mpr hnd).symm
  have hsigP : σ 1 P = P + 1 := by
    rw [𝓆                                 , hP.sum_divisors]
  have hsig : σ 1 (m * P) = σ 1 m * (P + 1) := by
    rw [𝓗.map_mul_of_coprime                                         hcop, hsigP]
  have hle : m ≤ σ 1 m := le_sigma_one_of_pos hm
  unfold Erdos955.s
  rw [hsig]
  zify [hle, show m * P ≤ σ 1 m * (P + 1) by nlinarith]
  ring

private lemma card_good_dvd_s_le (N y0 d : ℕ) (y_smooth : ℝ)
    (hN : 16 ≤ N) (hy : 64 ≤ y_smooth)
    (hd1 : 1 ≤ d) (hd_prime : ∀ q ∈ d.primeFactors, y0 < q)
    (hd_le : (d : ℝ) ≤ 𝒢         y_smooth) :
    (((Good N y_smooth y0).filter (fun n => d ∣ Erdos955.s n)).card : ℝ) ≤
      18 * (N : ℝ) * (1 + 𝒜        N) / ((𝒩           d : ℝ) * 𝒜        y_smooth) := by
  have : NeZero d := ⟨by omega⟩
  have hy_pos : 0 < y_smooth := by linarith
  have hlogy : 0 < 𝒜        y_smooth := 𝒿            (by linarith)
  have hd_pos : (0 : ℝ) < d := by positivity
  have hphi_pos : (0 : ℝ) < 𝒩           d := by exact_mod_cast 𝓽.mpr               hd1
  have hd_lt_y : (d : ℝ) < y_smooth := by
    have hsq : 𝒢         y_smooth < y_smooth := by
      have : 𝒢         y_smooth ^ 2 = y_smooth := 𝕘            hy_pos.le
      nlinarith [𝓱                y_smooth]
    linarith
  -- For each m, the unique residue class a_m mod d (when Coprime (s m) d)
  let perM : ℕ → Finset ℕ := fun m =>
    (𝒥          1 (N / m)).filter (fun P =>
      P.Prime ∧ y_smooth < (P : ℝ) ∧ d ∣ Erdos955.s m * P + σ 1 m ∧ 𝒽           (Erdos955.s m) d)
  let Gset := (Good N y_smooth y0).filter (fun n => d ∣ Erdos955.s n)
  let splitFn : ℕ → ℕ × ℕ := fun n => (n / maxPrimeFactor n, maxPrimeFactor n)
  have hmaps : ∀ n ∈ Gset, splitFn n ∈ (𝒥          1 N).biUnion (fun m => ({m} : Finset ℕ) ×ˢ perM m) := by
    intro n hn
    simp only [Gset, Good, 𝒞                , 𝒦             ] at hn
    obtain ⟨⟨⟨hn1, hnN⟩, hyP, hP2, hF⟩, hds⟩ := hn
    set P := maxPrimeFactor n
    have hP_ge2 : 2 ≤ P := by
      have : (64 : ℝ) < (P : ℝ) := by linarith
      exact_mod_cast (by linarith : (2 : ℝ) ≤ P)
    have hn2 : 2 ≤ n := by
      have := maxPrimeFactor_le_self n; omega
    have hP_prime : P.Prime := maxPrimeFactor_prime hn2
    have hP_dvd : P ∣ n := maxPrimeFactor_dvd hn2
    set m := n / P
    have hmP : m * P = n := 𝓏                  hP_dvd
    have hm1 : 1 ≤ m := 𝓬           (𝒶             (by omega) hP_dvd) hP_prime.pos
    have hmN : m ≤ N := (𝕏               n P).trans hnN
    have hPnd_m : ¬ P ∣ m := by
      intro hPm
      apply hP2
      rw [← hmP, sq]
      exact Nat.mul_dvd_mul_right hPm P
    have hs_eq : Erdos955.s n = Erdos955.s m * P + σ 1 m := by
      rw [← hmP]
      exact s_mul_prime_of_not_dvd hm1 hP_prime hPnd_m
    have hcop_sm : 𝒽           (Erdos955.s m) d := by
      rw [𝕐                         ]
      by_contra hne
      obtain ⟨q, hq, hqdvd⟩ := 𝓴                        hne
      have hq_sm : q ∣ Erdos955.s m := hqdvd.trans (𝕊                _ _)
      have hq_d : q ∣ d := hqdvd.trans (𝕆                 _ _)
      have hq_gt : y0 < q := hd_prime q (𝓊.mpr                    ⟨hq, hq_d, by omega⟩)
      have hq_sn : q ∣ Erdos955.s m * P + σ 1 m := by rw [← hs_eq]; exact hq_d.trans hds
      have hq_sigm : q ∣ σ 1 m := (𝕸                 (hq_sm.mul_right P)).mp hq_sn
      have hsig_eq : Erdos955.s m + m = σ 1 m := 𝕱                  (le_sigma_one_of_pos hm1)
      have hq_m : q ∣ m := (𝕸                 hq_sm).mp (hsig_eq.symm ▸ hq_sigm)
      have hq_n : q ∣ n := by rw [← hmP]; exact hq_m.mul_right P
      have hq_sign : q ∣ σ 1 n := by
        have hcop_mP : 𝒽           m P := (hP_prime.coprime_iff_not_dvd.mpr hPnd_m).symm
        rw [← hmP, 𝓗.map_mul_of_coprime                                         hcop_mP]
        exact hq_sigm.mul_right _
      exact hF ⟨q, hq, hq_gt, hq_n, hq_sign⟩
    have hP_le : P ≤ N / m := (𝕠                     (by omega)).mpr (by rw [mul_comm, hmP]; exact hnN)
    rw [𝓘                 ]
    refine ⟨m, 𝒦.mpr              ⟨hm1, hmN⟩, ?_⟩
    rw [𝓩                 , 𝓜                   ]
    refine ⟨rfl, ?_⟩
    simp only [perM, 𝒞                , 𝒦             ]
    exact ⟨⟨hP_prime.one_le, hP_le⟩, hP_prime, hyP, hs_eq ▸ hds, hcop_sm⟩
  have hinj : 𝕗         splitFn Gset := by
    intro n1 hn1 n2 hn2 heq
    simp only [splitFn, Prod.mk.injEq] at heq
    simp only [𝕌             , Gset, Good, 𝒞                ] at hn1 hn2
    have h1 : 2 ≤ n1 := by
      have : (64 : ℝ) < (maxPrimeFactor n1 : ℝ) := by linarith [hn1.1.2.1]
      have : 2 ≤ maxPrimeFactor n1 := by exact_mod_cast (by linarith : (2 : ℝ) ≤ maxPrimeFactor n1)
      have := maxPrimeFactor_le_self n1; omega
    have h2 : 2 ≤ n2 := by
      have : (64 : ℝ) < (maxPrimeFactor n2 : ℝ) := by linarith [hn2.1.2.1]
      have : 2 ≤ maxPrimeFactor n2 := by exact_mod_cast (by linarith : (2 : ℝ) ≤ maxPrimeFactor n2)
      have := maxPrimeFactor_le_self n2; omega
    have hd1' := 𝓏                  (maxPrimeFactor_dvd h1)
    have hd2' := 𝓏                  (maxPrimeFactor_dvd h2)
    rw [← hd1', ← hd2', heq.1, heq.2]
  have hperM : ∀ m ∈ 𝒥          1 N,
      ((perM m).card : ℝ) ≤ (18 * (N : ℝ) / ((𝒩           d : ℝ) * 𝒜        y_smooth)) * ((1 : ℝ) / (m : ℝ)) := by
    intro m hm
    rw [𝒦             ] at hm
    have hm1 : 1 ≤ m := hm.1
    have hm_pos : (0 : ℝ) < m := by positivity
    by_cases hne : (perM m).Nonempty
    · obtain ⟨P0, hP0⟩ := hne
      simp only [perM, 𝒞                , 𝒦             ] at hP0
      have hcop_sm : 𝒽           (Erdos955.s m) d := hP0.2.2.2.2
      have hNm_gt : y_smooth < (N : ℝ) / (m : ℝ) := by
        have h1 : (P0 : ℝ) ≤ ((N / m : ℕ) : ℝ) := by exact_mod_cast hP0.1.2
        have h2 : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := 𝓾              
        linarith [hP0.2.2.1]
      let u : (ZMod d)ˣ := ZMod.unitOfCoprime (Erdos955.s m) hcop_sm
      let a_m : ℕ := ((-(σ 1 m : ZMod d)) * (u⁻¹ : ZMod d)).val
      have hsub : perM m ⊆ (𝒥          1 ⌊(N : ℝ) / (m : ℝ)⌋₊).filter (fun P => P.Prime ∧ P % d = a_m % d) := by
        intro P hP
        simp only [perM, 𝒞                , 𝒦             ] at hP ⊢
        refine ⟨⟨hP.1.1, ?_⟩, hP.2.1, ?_⟩
        · exact 𝔓            ((𝕤.mpr           hP.1.2).trans 𝓾              )
        · have hz0 : ((Erdos955.s m * P + σ 1 m : ℕ) : ZMod d) = 0 :=
            (ZMod.natCast_eq_zero_iff _ d).mpr hP.2.2.2.1
          push_cast at hz0
          have hu_eq : (u : ZMod d) = (Erdos955.s m : ZMod d) := ZMod.coe_unitOfCoprime _ _
          have hP_eq : (P : ZMod d) = (-(σ 1 m : ZMod d)) * (u⁻¹ : ZMod d) := by
            have h1 : (u : ZMod d) * (P : ZMod d) = -(σ 1 m : ZMod d) := by
              rw [hu_eq]; exact eq_neg_of_add_eq_zero_left hz0
            calc (P : ZMod d) = ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * ((u : ZMod d) * (P : ZMod d)) := by
                  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
              _ = ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * (-(σ 1 m : ZMod d)) := by rw [h1]
              _ = (-(σ 1 m : ZMod d)) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) := mul_comm _ _
          have ha_eq : (a_m : ZMod d) = (-(σ 1 m : ZMod d)) * (u⁻¹ : ZMod d) := ZMod.natCast_zmod_val _
          exact (ZMod.natCast_eq_natCast_iff' P a_m d).mp (hP_eq.trans ha_eq.symm)
      have hXd : 8 * (d : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
        have hsqrt8 : 8 ≤ 𝒢         y_smooth := by
          calc (8 : ℝ) = 𝒢         64 := by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, 𝔰            (by norm_num)]
            _ ≤ 𝒢         y_smooth := 𝓢                 hy
        have h1 : 8 * (d : ℝ) ≤ y_smooth := by
          calc 8 * (d : ℝ) ≤ 𝒢         y_smooth * 𝒢         y_smooth :=
                mul_le_mul hsqrt8 hd_le hd_pos.le (𝓱                _)
            _ = y_smooth := 𝓛                  hy_pos.le
        linarith
      have hbt := brun_titchmarsh ((N : ℝ) / (m : ℝ)) d a_m hd1 hXd
      have hlog_ge : (1 / 2 : ℝ) * 𝒜        y_smooth ≤ 𝒜        (((N : ℝ) / (m : ℝ)) / (d : ℝ)) := by
        have h1 : 𝒢         y_smooth ≤ ((N : ℝ) / (m : ℝ)) / (d : ℝ) := by
          rw [le_div_iff₀ hd_pos]
          have h2 : 𝒢         y_smooth * (d : ℝ) ≤ 𝒢         y_smooth * 𝒢         y_smooth :=
            mul_le_mul_of_nonneg_left hd_le (𝓱                _)
          rw [𝓛                  hy_pos.le] at h2
          linarith
        have h2 : 𝒜        (𝒢         y_smooth) = (1 / 2 : ℝ) * 𝒜        y_smooth := by
          rw [𝔄             hy_pos.le]; ring
        rw [← h2]
        exact 𝒻               (𝓋.mpr             hy_pos) h1
      calc ((perM m).card : ℝ)
          ≤ (((𝒥          1 ⌊(N : ℝ) / (m : ℝ)⌋₊).filter
              (fun P => P.Prime ∧ P % d = a_m % d)).card : ℝ) := by
            exact_mod_cast 𝒸                   hsub
        _ ≤ 9 * ((N : ℝ) / (m : ℝ)) / ((𝒩           d : ℝ) * 𝒜        (((N : ℝ) / (m : ℝ)) / (d : ℝ))) := hbt
        _ ≤ 9 * ((N : ℝ) / (m : ℝ)) / ((𝒩           d : ℝ) * ((1 / 2 : ℝ) * 𝒜        y_smooth)) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hlog_ge hphi_pos.le
        _ = (18 * (N : ℝ) / ((𝒩           d : ℝ) * 𝒜        y_smooth)) * ((1 : ℝ) / (m : ℝ)) := by
            ring
    · rw [Ć.mp                                hne, 𝕨                , 𝔾            ]
      positivity
  calc (Gset.card : ℝ)
      = ((Gset.image splitFn).card : ℝ) := by
        rw [Ė                          hinj]
    _ ≤ ((((𝒥          1 N).biUnion (fun m => ({m} : Finset ℕ) ×ˢ perM m)).card : ℝ)) := by
        exact_mod_cast 𝒸                   (𝓶.mpr                       hmaps)
    _ ≤ ∑ m ∈ 𝒥          1 N, (((({m} : Finset ℕ) ×ˢ perM m).card : ℝ)) := by
        exact_mod_cast 𝓒                     
    _ = ∑ m ∈ 𝒥          1 N, ((perM m).card : ℝ) := by
        refine 𝒪                rfl fun m _ => by simp
    _ ≤ ∑ m ∈ 𝒥          1 N,
          (18 * (N : ℝ) / ((𝒩           d : ℝ) * 𝒜        y_smooth)) * ((1 : ℝ) / (m : ℝ)) :=
        𝒲                 hperM
    _ = (18 * (N : ℝ) / ((𝒩           d : ℝ) * 𝒜        y_smooth)) *
          ∑ m ∈ 𝒥          1 N, (1 : ℝ) / (m : ℝ) := by rw [← 𝒵             ]
    _ ≤ (18 * (N : ℝ) / ((𝒩           d : ℝ) * 𝒜        y_smooth)) * (1 + 𝒜        N) := by
        gcongr; exact sum_Icc_inv_le_one_add_log N
    _ = 18 * (N : ℝ) * (1 + 𝒜        N) / ((𝒩           d : ℝ) * 𝒜        y_smooth) := by ring

/- ## Section 5: k-th Moment Bound and Density Zero Proof -/

private lemma factorial_mul_sum_powersetCard_prod_le {α : Type*} [DecidableEq α]
    (F : Finset α) (f : α → ℝ) (hf : ∀ x ∈ F, 0 ≤ f x) (k : ℕ) :
    (k.factorial : ℝ) * ∑ T ∈ F.powersetCard k, ∏ x ∈ T, f x ≤ (∑ x ∈ F, f x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * ∑ T ∈ F.powersetCard (k + 1), ∏ x ∈ T, f x ≤
        (∑ x ∈ F, f x) * ∑ S ∈ F.powersetCard k, ∏ y ∈ S, f y := by
      have h1 : ((k + 1 : ℕ) : ℝ) * ∑ T ∈ F.powersetCard (k + 1), ∏ x ∈ T, f x =
          ∑ T ∈ F.powersetCard (k + 1), ∑ x ∈ T, f x * ∏ y ∈ T.erase x, f y := by
        rw [𝒵             ]
        refine 𝒪                rfl fun T hT => ?_
        rw [𝓇                      ] at hT
        have hinner : ∀ x ∈ T, f x * ∏ y ∈ T.erase x, f y = ∏ y ∈ T, f y :=
          fun x hx => 𝔳                     T f hx
        rw [𝒪                rfl hinner, 𝔬               , hT.2, nsmul_eq_mul]
      rw [h1]
      have hbij : ∑ T ∈ F.powersetCard (k + 1), ∑ x ∈ T, f x * ∏ y ∈ T.erase x, f y =
          ∑ S ∈ F.powersetCard k, ∑ x ∈ F \ S, f x * ∏ y ∈ S, f y := by
        rw [← 𝕫                (F.powersetCard (k + 1)) (fun T => T) (fun p => f p.2 * ∏ y ∈ p.1.erase p.2, f y),
          ← 𝕫                (F.powersetCard k) (fun S => F \ S) (fun p => f p.2 * ∏ y ∈ p.1, f y)]
        refine 𝔤              (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨T, x⟩ hp
          rw [𝔗               , 𝓇                      ] at hp
          rw [𝔗               , 𝓇                      , 𝕭               ]
          refine ⟨⟨(Đ                   x T).trans hp.1.1, by
            rw [ė                        hp.2, hp.1.2]; omega⟩,
            hp.1.1 hp.2, ć                   x T⟩
        · intro ⟨T1, x1⟩ hp1 ⟨T2, x2⟩ hp2 heq
          rw [𝔗               ] at hp1 hp2
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨herase, rfl⟩
          dsimp only at hp1 hp2
          have hT : T1 = T2 := by
            rw [← 𝕝                   hp1.2, ← 𝕝                   hp2.2, herase]
          subst hT; rfl
        · intro ⟨S, x⟩ hp
          rw [𝔗               , 𝓇                      , 𝕭               ] at hp
          refine ⟨⟨insert x S, x⟩, ?_, ?_⟩
          · rw [𝔗               , 𝓇                      ]
            refine ⟨⟨Č                    hp.2.1 hp.1.1, ?_⟩, 𝔒                      x S⟩
            rw [ĕ                            hp.2.2, hp.1.2]
          · simp [đ                   hp.2.2]
        · intro ⟨T, x⟩ _; rfl
      rw [hbij]
      calc ∑ S ∈ F.powersetCard k, ∑ x ∈ F \ S, f x * ∏ y ∈ S, f y
          ≤ ∑ S ∈ F.powersetCard k, ∑ x ∈ F, f x * ∏ y ∈ S, f y := by
            refine 𝒲                 fun S hS => ?_
            rw [𝓇                      ] at hS
            refine 𝒰                                     𝖟                   fun x hx _ => ?_
            exact mul_nonneg (hf x hx) (ă                  fun y hy => hf y (hS.1 hy))
        _ = (∑ x ∈ F, f x) * ∑ S ∈ F.powersetCard k, ∏ y ∈ S, f y := by
            rw [𝒵             ]
            refine 𝒪                rfl fun S _ => (𝓖              ..).symm
    have hfac : ((k + 1).factorial : ℝ) = (k.factorial : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      rw [𝕳                 ]; push_cast; ring
    rw [hfac, mul_assoc, pow_succ']
    calc (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ T ∈ F.powersetCard (k + 1), ∏ x ∈ T, f x)
        ≤ (k.factorial : ℝ) * ((∑ x ∈ F, f x) * ∑ S ∈ F.powersetCard k, ∏ y ∈ S, f y) := by
          gcongr
      _ = (∑ x ∈ F, f x) * ((k.factorial : ℝ) * ∑ S ∈ F.powersetCard k, ∏ y ∈ S, f y) := by ring
      _ ≤ (∑ x ∈ F, f x) * (∑ x ∈ F, f x) ^ k := by
          apply mul_le_mul_of_nonneg_left ih (𝓠                 hf)

private lemma cardDistinctFactors_eq_card_primeFactors (n : ℕ) :
    𝒹                                      n = n.primeFactors.card := by
  rw [𝖁                                           , Nat.primeFactors, List.card_toFinset]

private lemma s_le_sq (n : ℕ) : Erdos955.s n ≤ n ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp [Erdos955.s]
  have h1 : Erdos955.s n ≤ σ 1 n := 𝖕          _ _
  have h2 : σ 1 n ≤ n ^ 2 := by
    rw [𝓆                                 ]
    calc ∑ d ∈ n.divisors, d
        ≤ ∑ _d ∈ n.divisors, n :=
          𝒲                 fun d hd => 𝒶             (𝔍                  hn) (𝓀.mp                hd).1
      _ = n.divisors.card * n := by simp
      _ ≤ n * n := by
          apply 𝓉                   
          have hsub : n.divisors ⊆ 𝒥          1 n := by
            intro d hd
            rw [𝓀               ] at hd
            rw [𝒦             ]
            exact ⟨𝓍                     hd.1 (𝔍                  hn),
              𝒶             (𝔍                  hn) hd.1⟩
          exact (𝒸                   hsub).trans (by simp)
      _ = n ^ 2 := by ring
  exact h1.trans h2

private lemma descFactorial_ge_sub_pow (M k : ℕ) (hk : k ≤ M) :
    (M - k) ^ k ≤ M.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    have h1 : (M - (k + 1)) ^ k ≤ (M - k) ^ k := 𝔹                   (by omega) k
    have h2 : M - (k + 1) ≤ M - k := by omega
    calc (M - (k + 1)) * (M - (k + 1)) ^ k
        ≤ (M - k) * (M - k) ^ k := 𝖍              h2 h1
      _ ≤ (M - k) * M.descFactorial k := 𝕩                   _ (ih (by omega))

private lemma exp_ge_cube_div_six {t : ℝ} (ht : 0 ≤ t) : t ^ 3 / 6 ≤ 𝒷        t := by
  have h := ġ                         ht 4
  simp only [𝕖                    , Ā                , 𝔫               , zero_add,
    Nat.factorial, pow_zero, pow_one, 𝓙           , div_one] at h
  have h1 : 0 ≤ t ^ 2 / (2 : ℝ) := by positivity
  linarith

private lemma card_A_good_div_le (N y0 z k M : ℕ) (δ y_smooth : ℝ)
    (hN16 : 16 ≤ N) (hδ : 0 < δ) (hy64 : 64 ≤ y_smooth)
    (hL1_gt1 : 1 < 𝒜        (N : ℝ))
    (hL2_pos : 0 < 𝒜        (𝒜        (N : ℝ)))
    (hL3_ge100 : 100 ≤ 𝒜        (𝒜        (𝒜        (N : ℝ))))
    (hL3_ge_d : 1000 / δ ≤ 𝒜        (𝒜        (𝒜        (N : ℝ))))
    (hy_smooth_log : 𝒜        y_smooth = 𝒜        (N : ℝ) / 𝒜        (𝒜        (𝒜        (N : ℝ))))
    (hz_le_N : z ≤ N)
    (hzk_le : (z : ℝ) ^ k ≤ 𝒢         y_smooth)
    (hk_le : (k : ℝ) ≤ δ * 𝒜        (𝒜        (N : ℝ)) / (64 * 𝒜        (𝒜        (𝒜        (N : ℝ)))))
    (hk_ge : δ * 𝒜        (𝒜        (N : ℝ)) / (128 * 𝒜        (𝒜        (𝒜        (N : ℝ)))) ≤ (k : ℝ))
    (hM_gt : (1 + δ / 2) * 𝒜        (𝒜        (N : ℝ)) < (M : ℝ)) :
    ((((Good N y_smooth y0).filter
        (fun n => M ≤ ((Erdos955.s n).primeFactors ∩
          ((𝒱            z).filter (fun p => y0 < p))).card)).card : ℝ) / (N : ℝ)) ≤
      30000 / ((-𝒜        ((1 + δ / 8) / (1 + 3 * δ / 8))) * δ *
        𝒜        (𝒜        (𝒜        (N : ℝ)))) := by
  set L1 : ℝ := 𝒜        (N : ℝ)
  set L2 : ℝ := 𝒜        L1
  set L3 : ℝ := 𝒜        L2
  set r : ℝ := (1 + δ / 8) / (1 + 3 * δ / 8)
  set alpha : ℝ := -𝒜        r
  set P_set : Finset ℕ := (𝒱            z).filter (fun p => y0 < p)
  set A_good : Finset ℕ := (Good N y_smooth y0).filter
    (fun n => M ≤ ((Erdos955.s n).primeFactors ∩ P_set).card)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by
    dsimp only [r]; rw [div_lt_one (by positivity)]; linarith
  have halpha_pos : 0 < alpha := by
    dsimp only [alpha]; linarith [𝖐            hr_pos hr_lt1]
  have hL2_eq_exp : L2 = 𝒷        L3 := (𝓯            hL2_pos).symm
  have hL2_ge_cube : L3 ^ 3 / 6 ≤ L2 := hL2_eq_exp ▸ exp_ge_cube_div_six (by linarith)
  have hL3_sq : 10000 ≤ L3 ^ 2 := by nlinarith
  have hL2_ge_1000 : 1000 * L3 ≤ L2 := by
    have : 1000 * L3 ≤ L3 ^ 3 / 6 := by nlinarith
    linarith
  have hL3d : 1000 ≤ L3 * δ := (div_le_iff₀ hδ).mp hL3_ge_d
  have hdouble : (𝔥          M k : ℝ) * (A_good.card : ℝ) ≤
      ∑ T ∈ P_set.powersetCard k,
        (((Good N y_smooth y0).filter (fun n => (∏ p ∈ T, p) ∣ Erdos955.s n)).card : ℝ) := by
    have hleft : (𝔥          M k : ℝ) * (A_good.card : ℝ) ≤
        ∑ n ∈ A_good,
          ((((P_set.powersetCard k).filter (fun T => (∏ p ∈ T, p) ∣ Erdos955.s n)).card : ℝ)) := by
      rw [mul_comm, ← nsmul_eq_mul, ← 𝔬               ]
      refine 𝒲                 fun n hn => ?_
      simp only [A_good, 𝒞                ] at hn
      have hsub : ((Erdos955.s n).primeFactors ∩ P_set).powersetCard k ⊆
          (P_set.powersetCard k).filter (fun T => (∏ p ∈ T, p) ∣ Erdos955.s n) := by
        intro T hT
        rw [𝓇                      ] at hT
        rw [𝒞                , 𝓇                      ]
        have hT_P : T ⊆ P_set := hT.1.trans Ċ                        
        have hT_pf : T ⊆ (Erdos955.s n).primeFactors := hT.1.trans ċ                       
        exact ⟨⟨hT_P, hT.2⟩,
          (𝓷                              T _ id hT_pf).trans (𝔩                         _)⟩
      calc (𝔥          M k : ℝ)
          ≤ (𝔥          ((Erdos955.s n).primeFactors ∩ P_set).card k : ℝ) := by
            exact_mod_cast Nat.choose_le_choose k hn.2
        _ = ((((Erdos955.s n).primeFactors ∩ P_set).powersetCard k).card : ℝ) := by
            rw [Ĕ                       ]
        _ ≤ ((((P_set.powersetCard k).filter (fun T => (∏ p ∈ T, p) ∣ Erdos955.s n)).card : ℝ)) := by
            exact_mod_cast 𝒸                   hsub
    have hswap : ∑ n ∈ A_good,
          ((((P_set.powersetCard k).filter (fun T => (∏ p ∈ T, p) ∣ Erdos955.s n)).card : ℝ)) ≤
        ∑ T ∈ P_set.powersetCard k,
          (((Good N y_smooth y0).filter (fun n => (∏ p ∈ T, p) ∣ Erdos955.s n)).card : ℝ) := by
      calc ∑ n ∈ A_good,
            ((((P_set.powersetCard k).filter (fun T => (∏ p ∈ T, p) ∣ Erdos955.s n)).card : ℝ))
          ≤ ∑ n ∈ Good N y_smooth y0,
              ((((P_set.powersetCard k).filter (fun T => (∏ p ∈ T, p) ∣ Erdos955.s n)).card : ℝ)) :=
            𝒰                                     (𝔛                    _ _) (fun _ _ _ => 𝓨               _)
        _ = ∑ n ∈ Good N y_smooth y0, ∑ T ∈ P_set.powersetCard k,
              if (∏ p ∈ T, p) ∣ Erdos955.s n then (1 : ℝ) else 0 := by
            refine 𝒪                rfl fun n _ => by simp [𝕬               ]
        _ = ∑ T ∈ P_set.powersetCard k, ∑ n ∈ Good N y_smooth y0,
              if (∏ p ∈ T, p) ∣ Erdos955.s n then (1 : ℝ) else 0 := 𝓹              
        _ = ∑ T ∈ P_set.powersetCard k,
              (((Good N y_smooth y0).filter (fun n => (∏ p ∈ T, p) ∣ Erdos955.s n)).card : ℝ) := by
            refine 𝒪                rfl fun T _ => by simp [𝕬               ]
    exact hleft.trans hswap
  have hT_bd : ∀ T ∈ P_set.powersetCard k,
      (((Good N y_smooth y0).filter (fun n => (∏ p ∈ T, p) ∣ Erdos955.s n)).card : ℝ) ≤
        36 * (N : ℝ) * L3 * ∏ p ∈ T, ((1 : ℝ) / ((p : ℝ) - 1)) := by
    intro T hT
    rw [𝓇                      ] at hT
    set d := ∏ p ∈ T, p
    have hT_prime : ∀ p ∈ T, p.Prime := fun p hp =>
      𝒳                         (𝒞.mp                 (hT.1 hp)).1
    have hd1 : 1 ≤ d := 𝔃               fun p hp => (hT_prime p hp).pos
    have hd_pf : d.primeFactors = T := 𝔚                     hT_prime
    have hd_gt : ∀ q ∈ d.primeFactors, y0 < q := by
      intro q hq; rw [hd_pf] at hq
      exact (𝒞.mp                 (hT.1 hq)).2
    have hd_le : (d : ℝ) ≤ 𝒢         y_smooth := by
      have h1 : (d : ℝ) ≤ (z : ℝ) ^ k := by
        dsimp only [d]
        push_cast
        calc ∏ p ∈ T, (p : ℝ) ≤ ∏ _p ∈ T, (z : ℝ) := by
              refine 𝕜                   (fun _ _ => 𝓨               _) fun p hp => ?_
              exact_mod_cast 𝔔                      (𝒞.mp                 (hT.1 hp)).1
          _ = (z : ℝ) ^ T.card := by simp
          _ = (z : ℝ) ^ k := by rw [hT.2]
      exact h1.trans hzk_le
    have hd_sq : Squarefree d := by
      dsimp only [d]
      rw [𝕁                                  ]
      intro q hq hq2
      have hqmem : q ∈ T := by
        rw [← hd_pf]
        exact 𝓊.mpr                    ⟨hq, (dvd_mul_left q q).trans hq2, by omega⟩
      have hprod_eq : ∏ p ∈ T, p = q * ∏ p ∈ T.erase q, p :=
        (𝔳                     T id hqmem).symm
      rw [hprod_eq] at hq2
      have hq_rest : q ∣ ∏ p ∈ T.erase q, p := (𝕕                        hq.pos).mp hq2
      rw [hq.prime.dvd_finsetProd_iff] at hq_rest
      obtain ⟨p, hp, hqp⟩ := hq_rest
      rw [𝕮               ] at hp
      exact hp.1 ((𝓥                          hq (hT_prime p hp.2)).mp hqp).symm
    have hphi_d : (𝒩           d : ℝ) = ∏ p ∈ T, ((p : ℝ) - 1) := by
      rw [squarefree_totient_eq_prod d hd_sq, hd_pf]
      push_cast
      refine 𝔐                 rfl fun p hp => ?_
      rw [𝓫            (hT_prime p hp).one_le, 𝓙           ]
    have hdiv_bd := card_good_dvd_s_le N y0 d y_smooth hN16 hy64 hd1 hd_gt hd_le
    rw [hy_smooth_log, hphi_d] at hdiv_bd
    have h1L1 : 1 + L1 ≤ 2 * L1 := by linarith
    have hprod_pos : 0 < ∏ p ∈ T, ((p : ℝ) - 1) := 𝔃               fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hT_prime p hp).two_le
      linarith
    calc (((Good N y_smooth y0).filter (fun n => d ∣ Erdos955.s n)).card : ℝ)
        ≤ 18 * (N : ℝ) * (1 + L1) / ((∏ p ∈ T, ((p : ℝ) - 1)) * (L1 / L3)) := hdiv_bd
      _ ≤ 18 * (N : ℝ) * (2 * L1) / ((∏ p ∈ T, ((p : ℝ) - 1)) * (L1 / L3)) := by gcongr
      _ = 36 * (N : ℝ) * L3 / ∏ p ∈ T, ((p : ℝ) - 1) := by
          field_simp [hprod_pos.ne', (by linarith : L1 ≠ 0), (by linarith : L3 ≠ 0)]
          ring
      _ = 36 * (N : ℝ) * L3 * ∏ p ∈ T, ((1 : ℝ) / ((p : ℝ) - 1)) := by
          rw [𝔈                      , 𝔲                    ]; ring
  have hsum_P : ∑ p ∈ P_set, (1 : ℝ) / ((p : ℝ) - 1) ≤ L2 + 11 := by
    have hsub : P_set ⊆ 𝒱            N :=
      (𝔛                    _ _).trans (Nat.primesLE_mono hz_le_N)
    calc ∑ p ∈ P_set, (1 : ℝ) / ((p : ℝ) - 1)
        ≤ ∑ p ∈ 𝒱            N, (1 : ℝ) / ((p : ℝ) - 1) :=
          𝒰                                     hsub fun p hp _ => by
            have : (2 : ℝ) ≤ p := by exact_mod_cast (𝒳                         hp).two_le
            exact div_nonneg zero_le_one (by linarith)
      _ ≤ L2 + 11 := sum_inv_prime_sub_one_le N (by omega)
  have hk_small : (k : ℝ) ≤ (δ / 8) * L2 := by
    calc (k : ℝ) ≤ δ * L2 / (64 * L3) := hk_le
      _ ≤ (δ / 8) * L2 := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : (δ / 8) * L2 * (64 * L3) = (8 * L3) * (δ * L2) := by ring
          have h2 : 0 < δ * L2 := by positivity
          nlinarith only [h1, h2, hL3_ge100]
  have hMk_le : k ≤ M := by
    have h1 : (k : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast h1
  have hM_sub_k_ge : (1 + 3 * δ / 8) * L2 ≤ ((M - k : ℕ) : ℝ) := by
    rw [𝓫            hMk_le]
    linarith
  have hL2_11_le : L2 + 11 ≤ (1 + δ / 8) * L2 := by
    have : 1000 * 1000 ≤ δ * L2 := by nlinarith
    nlinarith
  have hM_sub_k_pos : 0 < ((M - k : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hM_sub_k_ge
  have hmain_k : (((M - k : ℕ) : ℝ) ^ k) * (A_good.card : ℝ) ≤
      36 * (N : ℝ) * L3 * (L2 + 11) ^ k := by
    have h1 : (((M - k : ℕ) : ℝ) ^ k) ≤ (k.factorial : ℝ) * (𝔥          M k : ℝ) := by
      have := descFactorial_ge_sub_pow M k hMk_le
      rw [Nat.descFactorial_eq_factorial_mul_choose] at this
      exact_mod_cast this
    calc (((M - k : ℕ) : ℝ) ^ k) * (A_good.card : ℝ)
        ≤ ((k.factorial : ℝ) * (𝔥          M k : ℝ)) * (A_good.card : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (𝓨               _)
      _ = (k.factorial : ℝ) * ((𝔥          M k : ℝ) * (A_good.card : ℝ)) := by ring
      _ ≤ (k.factorial : ℝ) * ∑ T ∈ P_set.powersetCard k,
            36 * (N : ℝ) * L3 * ∏ p ∈ T, ((1 : ℝ) / ((p : ℝ) - 1)) := by
          gcongr
          exact hdouble.trans (𝒲                 hT_bd)
      _ = 36 * (N : ℝ) * L3 * ((k.factorial : ℝ) * ∑ T ∈ P_set.powersetCard k,
            ∏ p ∈ T, ((1 : ℝ) / ((p : ℝ) - 1))) := by
          rw [← 𝒵             ]; ring
      _ ≤ 36 * (N : ℝ) * L3 * (∑ p ∈ P_set, (1 : ℝ) / ((p : ℝ) - 1)) ^ k := by
          gcongr
          exact factorial_mul_sum_powersetCard_prod_le P_set (fun p => (1 : ℝ) / ((p : ℝ) - 1))
            (fun p hp => by
              have : (2 : ℝ) ≤ p := by
                exact_mod_cast (𝒳                         (𝒞.mp                 hp).1).two_le
              exact div_nonneg zero_le_one (by linarith)) k
      _ ≤ 36 * (N : ℝ) * L3 * (L2 + 11) ^ k := by
          gcongr
          exact 𝓠                 fun p hp => by
            have : (2 : ℝ) ≤ p := by
              exact_mod_cast (𝒳                         (𝒞.mp                 hp).1).two_le
            exact div_nonneg zero_le_one (by linarith)
  have hratio : (L2 + 11) / ((M - k : ℕ) : ℝ) ≤ r := by
    dsimp only [r]
    calc (L2 + 11) / ((M - k : ℕ) : ℝ)
        ≤ ((1 + δ / 8) * L2) / ((1 + 3 * δ / 8) * L2) :=
          div_le_div₀ (by positivity) hL2_11_le (by positivity) hM_sub_k_ge
      _ = (1 + δ / 8) / (1 + 3 * δ / 8) := by field_simp [hL2_pos.ne']
  have hA_div : (A_good.card : ℝ) / (N : ℝ) ≤ 36 * L3 * r ^ k := by
    have h1 : (A_good.card : ℝ) / (N : ℝ) ≤
        36 * L3 * ((L2 + 11) / ((M - k : ℕ) : ℝ)) ^ k := by
      rw [div_pow, div_le_iff₀ hN_pos]
      have h2 := (le_div_iff₀ (pow_pos hM_sub_k_pos k)).mpr
        (by linarith : (A_good.card : ℝ) * ((M - k : ℕ) : ℝ) ^ k ≤ 36 * (N : ℝ) * L3 * (L2 + 11) ^ k)
      calc (A_good.card : ℝ) ≤ 36 * (N : ℝ) * L3 * (L2 + 11) ^ k / ((M - k : ℕ) : ℝ) ^ k := h2
        _ = 36 * L3 * ((L2 + 11) ^ k / ((M - k : ℕ) : ℝ) ^ k) * (N : ℝ) := by ring
    exact h1.trans (by gcongr)
  have hk_lb : (δ / 768) * L3 ^ 2 ≤ (k : ℝ) := by
    have h1 : δ * (L3 ^ 3 / 6) / (128 * L3) ≤ δ * L2 / (128 * L3) := by gcongr
    have h2 : δ * (L3 ^ 3 / 6) / (128 * L3) = (δ / 768) * L3 ^ 2 := by
      field_simp [(by linarith : L3 ≠ 0)]; ring
    linarith
  have hk_pos_R : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_lb
  have hrk_le : r ^ k ≤ 1 / (alpha * (k : ℝ)) := by
    have hrk_eq : r ^ k = 𝒷        (-(alpha * (k : ℝ))) := by
      dsimp only [alpha]
      conv_lhs => rw [← 𝓯            hr_pos]
      rw [← 𝔭               ]
      congr 1; ring
    rw [hrk_eq, 𝖑           , inv_eq_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith [ħ                   (alpha * (k : ℝ))]
  calc (A_good.card : ℝ) / (N : ℝ)
      ≤ 36 * L3 * r ^ k := hA_div
    _ ≤ 36 * L3 * (1 / (alpha * (k : ℝ))) := by gcongr
    _ ≤ 36 * L3 * (1 / (alpha * ((δ / 768) * L3 ^ 2))) := by gcongr
    _ = 27648 / (alpha * δ * L3) := by
        field_simp [halpha_pos.ne', hδ.ne', (by linarith : L3 ≠ 0)]
        norm_num
    _ ≤ 30000 / (alpha * δ * L3) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)

private lemma upper_tail_fixed_eps_le_one (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    {n : ℕ | (1 + ε) * 𝒜        (𝒜        (n : ℝ)) <
      (𝒹                                      (Erdos955.s n) : ℝ)}.HasDensity 0 := by
  set S_bad : Set ℕ := {n : ℕ | (1 + ε) * 𝒜        (𝒜        (n : ℝ)) <
    (𝒹                                      (Erdos955.s n) : ℝ)}
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro η hη
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  have hL1 : Tendsto (fun N : ℕ => 𝒜        (N : ℝ)) atTop atTop :=
    𝔱.comp                      tendsto_natCast_atTop_atTop
  have hL2 : Tendsto (fun N : ℕ => 𝒜        (𝒜        (N : ℝ))) atTop atTop :=
    𝔱.comp                      hL1
  have hL3 : Tendsto (fun N : ℕ => 𝒜        (𝒜        (𝒜        (N : ℝ)))) atTop atTop :=
    𝔱.comp                      hL2
  set r : ℝ := (1 + δ / 8) / (1 + 3 * δ / 8)
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by
    dsimp only [r]; rw [div_lt_one (by positivity)]; linarith
  set alpha : ℝ := -𝒜        r
  have halpha_pos : 0 < alpha := by
    dsimp only [alpha]; linarith [𝖐            hr_pos hr_lt1]
  have hEv1 : ∀ᶠ N : ℕ in atTop, 16 ≤ N := eventually_ge_atTop 16
  have hEv2 : ∀ᶠ N : ℕ in atTop, (1 + ε) * 𝒜        2 ≤ (ε / 2) * 𝒜        (𝒜        (N : ℝ)) :=
    (hL2.eventually_ge_atTop ((1 + ε) * 𝒜        2 / (ε / 2))).mono fun N hN => by
      have := mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ ε / 2)
      field_simp [show ε / 2 ≠ 0 by positivity] at this ⊢
      linarith
  have hEv3 : ∀ᶠ N : ℕ in atTop, max 100 (1000 / δ) ≤ 𝒜        (𝒜        (𝒜        (N : ℝ))) :=
    hL3.eventually_ge_atTop (max 100 (1000 / δ))
  have hEv4 : ∀ᶠ N : ℕ in atTop,
      (6 / (𝒜        (𝒜        (𝒜        (N : ℝ))) - 1)) ≤ δ / 8 := by
    filter_upwards [hL3.eventually_ge_atTop (48 / δ + 2)] with N hN
    have hden : 0 < 𝒜        (𝒜        (𝒜        (N : ℝ))) - 1 := by
      have : 0 < 48 / δ := by positivity
      linarith
    rw [div_le_iff₀ hden]
    have hmul : (δ / 8) * (48 / δ) = 6 := by field_simp [hδ.ne']; ring
    nlinarith
  have hEv5 : ∀ᶠ N : ℕ in atTop,
      10000 / 𝒜        (𝒜        (𝒜        (N : ℝ))) +
      10000 / 𝒢         (𝒜        (𝒜        (N : ℝ)) / 2) +
      30000 / (alpha * δ * 𝒜        (𝒜        (𝒜        (N : ℝ)))) +
      10 / 𝒢         (N : ℝ) < η := by
    have hsqrt_top : Tendsto 𝒢         atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨(max b 0) ^ 2, fun x hx => by
        calc b ≤ max b 0 := le_max_left _ _
          _ = 𝒢         ((max b 0) ^ 2) := (𝔰            (le_max_right _ _)).symm
          _ ≤ 𝒢         x := 𝓢                 hx⟩
    have ht1 : Tendsto (fun N : ℕ => 10000 / 𝒜        (𝒜        (𝒜        (N : ℝ)))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hL3
    have ht2 : Tendsto (fun N : ℕ => 10000 / 𝒢         (𝒜        (𝒜        (N : ℝ)) / 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hsqrt_top.comp (hL2.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
    have ht3 : Tendsto (fun N : ℕ => 30000 / (alpha * δ * 𝒜        (𝒜        (𝒜        (N : ℝ))))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by positivity) hL3)
    have ht4 : Tendsto (fun N : ℕ => 10 / 𝒢         (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hsqrt_top.comp tendsto_natCast_atTop_atTop)
    have hsum := ((ht1.add ht2).add ht3).add ht4
    simp only [add_zero] at hsum
    exact hsum.eventually (gt_mem_nhds hη)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hEv1.and (hEv2.and (hEv3.and (hEv4.and hEv5))))
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨hN16, hN2, hN3, hN4, hN5⟩ := hN0 N hN
  rw [Ħ           , sub_zero, abs_of_nonneg (by
    simp only [Set.partialDensity]
    exact div_nonneg (𝓨               _) (𝓨               _))]
  simp only [Set.partialDensity, 𝖇             , 𝖆             , Nat.ncard_Iio]
  set L1 : ℝ := 𝒜        (N : ℝ)
  set L2 : ℝ := 𝒜        L1
  set L3 : ℝ := 𝒜        L2
  have hN_pos : (0 : ℝ) < N := by positivity
  have hL1_gt1 : 1 < L1 := by
    have h1 : 𝒷        1 < (N : ℝ) := by
      have := 𝓺                 
      have : (16 : ℝ) ≤ N := by exact_mod_cast hN16
      linarith
    calc (1 : ℝ) = 𝒜        (𝒷        1) := (𝓪            1).symm
      _ < L1 := 𝓼               (𝓲            1) h1
  have hL2_pos : 0 < L2 := 𝒿            hL1_gt1
  have hL3_ge100 : 100 ≤ L3 := (le_max_left _ _).trans hN3
  have hL3_ge_d : 1000 / δ ≤ L3 := (le_max_right _ _).trans hN3
  have hL3d : 1000 ≤ L3 * δ := (div_le_iff₀ hδ).mp hL3_ge_d
  have hL2_ge_cube : L3 ^ 3 / 6 ≤ L2 := (𝓯            hL2_pos) ▸ exp_ge_cube_div_six (by linarith)
  have hL3_sq : 10000 ≤ L3 ^ 2 := by nlinarith
  have hL2_ge_1000 : 1000 * L3 ≤ L2 := by
    have : 1000 * L3 ≤ L3 ^ 3 / 6 := by nlinarith
    linarith
  have hL1_pos : 0 < L1 := by linarith only [hL1_gt1]
  have hL1_eq_exp : L1 = 𝒷        L2 := (𝓯            hL1_pos).symm
  have hL1_ge_cube : L2 ^ 3 / 6 ≤ L1 := hL1_eq_exp ▸ exp_ge_cube_div_six hL2_pos.le
  have hL2_sq : 10000 ≤ L2 ^ 2 := by nlinarith only [hL2_ge_1000, hL3_ge100]
  have hL1_ge_1000 : 1000 * L2 ≤ L1 := by
    have : 1000 * L2 ≤ L2 ^ 3 / 6 := by nlinarith only [hL2_sq, hL2_pos]
    linarith only [this, hL1_ge_cube]
  set y_smooth : ℝ := (N : ℝ) ^ (1 / L3)
  set y0 : ℕ := ⌊L2⌋₊
  set z : ℕ := ⌊𝒷        (16 * L1 / (δ * L2))⌋₊
  set k : ℕ := ⌊δ * L2 / (64 * L3)⌋₊
  set M : ℕ := ⌊(1 + δ / 2) * L2⌋₊ + 1
  have hy_smooth_log : 𝒜        y_smooth = L1 / L3 := by
    dsimp only [y_smooth]; rw [𝖋             hN_pos]; ring
  have hlog2_lt1 : 𝒜        2 < 1 := by
    calc 𝒜        2 < 𝒜        (𝒷        1) :=
          𝓼               (by norm_num) (lt_trans (by norm_num) 𝔊                 )
      _ = 1 := 𝓪            1
  have hy_smooth_ge64 : 64 ≤ y_smooth := by
    have hlog64 : 𝒜        64 ≤ L1 / L3 := by
      have h1 : 𝒜        64 ≤ 6 := by
        rw [show (64 : ℝ) = 2 ^ 6 by norm_num, 𝓮           ]
        norm_num
        linarith only [hlog2_lt1]
      have h2 : 6 * L3 ≤ L1 := by linarith only [hL2_ge_1000, hL1_ge_1000, hL3_ge100]
      exact h1.trans ((le_div_iff₀ (by linarith only [hL3_ge100])).mpr h2)
    have hpos : 0 < y_smooth := Ģ                    hN_pos _
    calc (64 : ℝ) = 𝒷        (𝒜        64) := (𝓯            (by norm_num)).symm
      _ ≤ 𝒷        (𝒜        y_smooth) := 𝔢.mpr               (hy_smooth_log.symm ▸ hlog64)
      _ = y_smooth := 𝓯            hpos
  have hy0_ge : L2 / 2 ≤ (y0 : ℝ) := by linarith only [𝔜                    L2, hL2_ge_1000, hL3_ge100]
  have hy0_le : (y0 : ℝ) ≤ L2 := 𝓻            hL2_pos.le
  have hy0_ge4 : 4 ≤ y0 := 𝔓            (by norm_num; linarith only [hL2_ge_1000, hL3_ge100])
  have hlog_y0_ge : L3 - 1 ≤ 𝒜        (y0 : ℝ) := by
    have h1 : 𝒜        (L2 / 2) = L3 - 𝒜        2 := by rw [𝔣            hL2_pos.ne' (by norm_num)]
    have h2 : 𝒜        (L2 / 2) ≤ 𝒜        (y0 : ℝ) := 𝒻               (by positivity) hy0_ge
    linarith only [h1, h2, hlog2_lt1]
  have hz_le_N : z ≤ N := by
    have h1 : 16 * L1 / (δ * L2) ≤ L1 := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : 16 ≤ δ * L2 := by nlinarith only [hL3d, hL2_ge_1000, hδ]
      nlinarith only [h2, hL1_pos]
    have h2 : 𝒷        (16 * L1 / (δ * L2)) ≤ (N : ℝ) := by
      calc 𝒷        (16 * L1 / (δ * L2)) ≤ 𝒷        L1 := 𝔢.mpr               h1
        _ = (N : ℝ) := 𝓯            hN_pos
    exact Nat.floor_le_of_le h2
  have harg_ge2 : 2 ≤ 16 * L1 / (δ * L2) := by
    rw [le_div_iff₀ (by positivity)]
    have hδ1 : δ ≤ 1 / 2 := by dsimp only [δ]; linarith only [hε1]
    nlinarith only [hδ1, hL1_ge_1000, hL2_pos]
  have hlogz_ge : 8 * L1 / (δ * L2) ≤ 𝒜        (z : ℝ) := by
    have hexp_ge4 : 4 ≤ 𝒷        (16 * L1 / (δ * L2)) := by
      have h1 : (4 : ℝ) ≤ 𝒷        2 := by
        have he := 𝔊                 
        have hsq : 𝒷        2 = 𝒷        1 ^ 2 := by rw [← 𝔭               ]; norm_num
        nlinarith only [he, hsq]
      exact h1.trans (𝔢.mpr               harg_ge2)
    have hz_ge_half : 𝒷        (16 * L1 / (δ * L2)) / 2 ≤ (z : ℝ) := by
      linarith only [𝔜                    (𝒷        (16 * L1 / (δ * L2))), hexp_ge4]
    have h1 : 16 * L1 / (δ * L2) - 𝒜        2 ≤ 𝒜        (z : ℝ) := by
      have h2 : 𝒜        (𝒷        (16 * L1 / (δ * L2)) / 2) = 16 * L1 / (δ * L2) - 𝒜        2 := by
        rw [𝔣            (𝓲            _).ne' (by norm_num), 𝓪           ]
      rw [← h2]
      exact 𝒻               (by positivity) hz_ge_half
    have hhalf : 8 * L1 / (δ * L2) = (16 * L1 / (δ * L2)) / 2 := by ring
    linarith only [h1, hhalf, harg_ge2, hlog2_lt1]
  have hk_le : (k : ℝ) ≤ δ * L2 / (64 * L3) := 𝓻            (by positivity)
  have hk_ge : δ * L2 / (128 * L3) ≤ (k : ℝ) := by
    have h1 : δ * L2 / (64 * L3) - 1 < (k : ℝ) := 𝔜                    _
    have h2 : 2 ≤ δ * L2 / (64 * L3) := by
      rw [le_div_iff₀ (by positivity)]
      have h3 : 1000 * L3 ≤ δ * L3 ^ 2 := by nlinarith only [hL3d, hL3_ge100]
      have h4 : 1000 * L3 ^ 2 ≤ δ * L3 ^ 3 := by nlinarith only [h3, hL3_ge100]
      nlinarith only [h4, hL2_ge_cube, hL3_ge100, hδ]
    have hhalf : δ * L2 / (128 * L3) = (δ * L2 / (64 * L3)) / 2 := by ring
    linarith only [h1, h2, hhalf]
  have hz_pos : 0 < (z : ℝ) := by
    have hlogz_pos : 0 < 𝒜        (z : ℝ) := lt_of_lt_of_le (by positivity) hlogz_ge
    by_contra hle; push Not at hle
    have hz0 : z = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
    rw [hz0, 𝔾            , Ĥ            ] at hlogz_pos
    linarith
  have hzk_le : ((z : ℝ) ^ k) ≤ 𝒢         y_smooth := by
    have hlog_zk : 𝒜        ((z : ℝ) ^ k) ≤ 𝒜        (𝒢         y_smooth) := by
      rw [𝓮           , 𝔄             (by linarith), hy_smooth_log]
      have hlogz_ub : 𝒜        (z : ℝ) ≤ 16 * L1 / (δ * L2) := by
        calc 𝒜        (z : ℝ) ≤ 𝒜        (𝒷        (16 * L1 / (δ * L2))) :=
              𝒻               hz_pos (𝓻            (𝓲            _).le)
          _ = 16 * L1 / (δ * L2) := 𝓪            _
      calc (k : ℝ) * 𝒜        (z : ℝ)
          ≤ (δ * L2 / (64 * L3)) * (16 * L1 / (δ * L2)) :=
            mul_le_mul hk_le hlogz_ub (by positivity) (by positivity)
        _ = L1 / (4 * L3) := by field_simp [hδ.ne', hL2_pos.ne', (by linarith only [hL3_ge100] : L3 ≠ 0)]; ring
        _ ≤ (L1 / L3) / 2 := by
            have h4 : L1 / (4 * L3) = (L1 / L3) / 4 := by ring
            have hpos : 0 < L1 / L3 := by positivity
            linarith only [h4, hpos]
    have hpos_zk : 0 < (z : ℝ) ^ k := pow_pos hz_pos k
    calc (z : ℝ) ^ k = 𝒷        (𝒜        ((z : ℝ) ^ k)) := (𝓯            hpos_zk).symm
      _ ≤ 𝒷        (𝒜        (𝒢         y_smooth)) := 𝔢.mpr               hlog_zk
      _ = 𝒢         y_smooth := 𝓯            (𝓋.mpr             (by linarith))
  have hM_gt : (1 + δ / 2) * L2 < (M : ℝ) := by
    dsimp only [M]; push_cast; exact 𝔞                    _
  let P_set := (𝒱            z).filter (fun p => y0 < p)
  let A_good := (Good N y_smooth y0).filter (fun n => M ≤ ((Erdos955.s n).primeFactors ∩ P_set).card)
  let Small := 𝓑            (⌊𝒢         N⌋₊ + 1)
  have hcover : (S_bad ∩ Set.Iio N) ⊆
      ((Small ∪ (E_A N y_smooth ∪ (E_B N y_smooth ∪ (E_F N y0 ∪ A_good))) : Finset ℕ) : Set ℕ) := by
    intro n hn
    rcases hn with ⟨hbad, hnN⟩
    rw [Set.mem_Iio] at hnN
    simp only [Ē               , Set.mem_union, 𝕌             ]
    by_cases hsm : n ≤ ⌊𝒢         N⌋₊
    · exact Or.inl (𝔘.mpr                (𝕵                 hsm))
    · right
      have hn_gt_sq : 𝒢         (N : ℝ) < (n : ℝ) := by
        have h1 : ⌊𝒢         N⌋₊ + 1 ≤ n := by omega
        have h2 : 𝒢         (N : ℝ) < ((⌊𝒢         N⌋₊ + 1 : ℕ) : ℝ) := by
          push_cast; exact 𝔞                    _
        exact h2.trans_le (by exact_mod_cast h1)
      have hn1 : 1 ≤ n := by
        have : (1 : ℝ) ≤ 𝒢         (N : ℝ) := by
          calc (1 : ℝ) = 𝒢         1 := 𝖉.symm            
            _ ≤ 𝒢         (N : ℝ) := 𝓢                 (by exact_mod_cast (by omega : 1 ≤ N))
        have : (1 : ℝ) < (n : ℝ) := by linarith
        exact_mod_cast this.le
      have hn_Icc : n ∈ 𝒥          1 N := 𝒦.mpr              ⟨hn1, hnN.le⟩
      have hmem := Icc_subset_good_union_exc N y_smooth y0 hn_Icc
      simp only [𝓚               ] at hmem
      rcases hmem with hgood | hEA | hEB | hEF
      · right; right; right
        simp only [A_good, 𝒞                ]
        refine ⟨hgood, ?_⟩
        have hloglog_n : L2 - 𝒜        2 ≤ 𝒜        (𝒜        (n : ℝ)) := by
          have hlog_n : L1 / 2 ≤ 𝒜        (n : ℝ) := by
            have h1 : 𝒜        (𝒢         (N : ℝ)) = L1 / 2 := 𝔄             hN_pos.le
            rw [← h1]
            exact 𝒻               (𝓋.mpr             hN_pos) hn_gt_sq.le
          have h1 : 𝒜        (L1 / 2) = L2 - 𝒜        2 := by
            rw [𝔣            (by linarith) (by norm_num)]
          rw [← h1]
          exact 𝒻               (by linarith) hlog_n
        have homega_gt : (1 + δ) * L2 < ((Erdos955.s n).primeFactors.card : ℝ) := by
          rw [← cardDistinctFactors_eq_card_primeFactors]
          rw [𝕴                ] at hbad
          have h1 : (1 + ε) * (L2 - 𝒜        2) ≤ (1 + ε) * 𝒜        (𝒜        (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hloglog_n (by positivity)
          have h2 : (1 + δ) * L2 ≤ (1 + ε) * (L2 - 𝒜        2) := by
            dsimp only [δ]; linarith [hN2]
          linarith
        have hsn_pos : 1 ≤ Erdos955.s n := by
          by_contra h0
          have hsn0 : Erdos955.s n = 0 := by omega
          rw [hsn0, Nat.primeFactors_zero, 𝕨                , 𝔾            ] at homega_gt
          have : 0 < (1 + δ) * L2 := by positivity
          linarith
        let PF := (Erdos955.s n).primeFactors
        let PF_lo := PF.filter (fun p => p ≤ y0)
        let PF_hi := PF.filter (fun p => z < p)
        have hpf_sub : PF ⊆ PF_lo ∪ ((PF ∩ P_set) ∪ PF_hi) := by
          intro p hp
          simp only [PF_lo, PF_hi, P_set, 𝓚               , 𝒞                , Ĉ               ,
            𝓁               ]
          by_cases h1 : p ≤ y0
          · exact Or.inl ⟨hp, h1⟩
          · by_cases h2 : p ≤ z
            · exact Or.inr (Or.inl ⟨hp, ⟨h2, 𝒬                             hp⟩, not_le.mp h1⟩)
            · exact Or.inr (Or.inr ⟨hp, not_le.mp h2⟩)
        have hpf_card : (PF.card : ℝ) ≤ (PF_lo.card : ℝ) + ((PF ∩ P_set).card : ℝ) + (PF_hi.card : ℝ) := by
          have h1 := (𝒸                   hpf_sub).trans (𝓅                    _ _)
          have h2 := 𝓅                    (PF ∩ P_set) PF_hi
          have h3 : PF.card ≤ PF_lo.card + (PF ∩ P_set).card + PF_hi.card := by omega
          exact_mod_cast h3
        have hlo_bd : (PF_lo.card : ℝ) ≤ (δ / 8) * L2 := by
          have hsub : PF_lo ⊆ 𝒱            y0 := by
            intro p hp
            simp only [PF_lo, PF, 𝒞                ] at hp
            exact 𝓁.mpr                ⟨hp.2, 𝒬                             hp.1⟩
          have h1 : (PF_lo.card : ℝ) ≤ (𝓣                 y0 : ℝ) := by
            rw [← Nat.primesLE_card_eq_primeCounting]
            exact_mod_cast 𝒸                   hsub
          have h2 : (𝓣                 y0 : ℝ) ≤ 6 * (y0 : ℝ) / 𝒜        (y0 : ℝ) :=
            primeCounting_nat_le y0 hy0_ge4
          have h3 : 6 * (y0 : ℝ) / 𝒜        (y0 : ℝ) ≤ 6 * L2 / (L3 - 1) := by
            calc 6 * (y0 : ℝ) / 𝒜        (y0 : ℝ)
                ≤ 6 * L2 / 𝒜        (y0 : ℝ) := by gcongr
              _ ≤ 6 * L2 / (L3 - 1) :=
                  div_le_div_of_nonneg_left (by positivity) (by linarith) hlog_y0_ge
          calc (PF_lo.card : ℝ) ≤ 6 * L2 / (L3 - 1) := h1.trans (h2.trans h3)
            _ = (6 / (L3 - 1)) * L2 := by ring
            _ ≤ (δ / 8) * L2 := mul_le_mul_of_nonneg_right hN4 hL2_pos.le
        have hhi_bd : (PF_hi.card : ℝ) ≤ (δ / 4) * L2 := by
          have hprod_dvd : (∏ p ∈ PF_hi, p) ∣ Erdos955.s n :=
            (𝓷                              PF_hi PF id (𝔛                    _ _)).trans
              (𝔩                         (Erdos955.s n))
          have hprod_le : (∏ p ∈ PF_hi, (p : ℝ)) ≤ (N : ℝ) ^ 2 := by
            have h1 : ∏ p ∈ PF_hi, p ≤ Erdos955.s n := 𝒶             hsn_pos hprod_dvd
            have h2 : Erdos955.s n ≤ n ^ 2 := s_le_sq n
            have h3 : n ^ 2 ≤ N ^ 2 := 𝔹                   hnN.le 2
            have hnat : ∏ p ∈ PF_hi, p ≤ N ^ 2 := h1.trans (h2.trans h3)
            have hR : ((∏ p ∈ PF_hi, p : ℕ) : ℝ) ≤ ((N ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
            push_cast at hR
            exact hR
          have hz_pow_le : (z : ℝ) ^ PF_hi.card ≤ ∏ p ∈ PF_hi, (p : ℝ) := by
            calc (z : ℝ) ^ PF_hi.card = ∏ _p ∈ PF_hi, (z : ℝ) := by simp
              _ ≤ ∏ p ∈ PF_hi, (p : ℝ) := by
                refine 𝕜                   (fun _ _ => 𝓨               z) fun p hp => ?_
                simp only [PF_hi, 𝒞                ] at hp
                exact_mod_cast hp.2.le
          have hlog_ineq : (PF_hi.card : ℝ) * 𝒜        (z : ℝ) ≤ 2 * L1 := by
            have h1 := 𝒻               (pow_pos hz_pos _) (hz_pow_le.trans hprod_le)
            rw [𝓮           , 𝓮           ] at h1
            push_cast at h1
            exact h1
          have hlogz_pos : 0 < 𝒜        (z : ℝ) := lt_of_lt_of_le (by positivity) hlogz_ge
          calc (PF_hi.card : ℝ) ≤ 2 * L1 / 𝒜        (z : ℝ) := (le_div_iff₀ hlogz_pos).mpr hlog_ineq
            _ ≤ 2 * L1 / (8 * L1 / (δ * L2)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hlogz_ge
            _ = (δ / 4) * L2 := by field_simp [hδ.ne', hL2_pos.ne', (by linarith : L1 ≠ 0)]; ring
        have hM_lt : (1 + δ / 2) * L2 < ((PF ∩ P_set).card : ℝ) := by
          linarith only [homega_gt, hpf_card, hlo_bd, hhi_bd, hL2_pos]
        have hfl : ⌊(1 + δ / 2) * L2⌋₊ < (PF ∩ P_set).card :=
          (Nat.floor_lt (by positivity)).mpr hM_lt
        dsimp only [M, PF] at hfl ⊢
        omega
      · exact Or.inl hEA
      · exact Or.inr (Or.inl hEB)
      · exact Or.inr (Or.inr (Or.inl hEF))
  have hA_good_bd : (A_good.card : ℝ) / (N : ℝ) ≤ 30000 / (alpha * δ * L3) :=
    card_A_good_div_le N y0 z k M δ y_smooth hN16 hδ hy_smooth_ge64 hL1_gt1 hL2_pos
      hL3_ge100 hL3_ge_d hy_smooth_log hz_le_N hzk_le hk_le hk_ge hM_gt
  have hncard_le : ((S_bad ∩ Set.Iio N).ncard : ℝ) ≤
      (Small.card : ℝ) + ((E_A N y_smooth).card : ℝ) + ((E_B N y_smooth).card : ℝ) +
        ((E_F N y0).card : ℝ) + (A_good.card : ℝ) := by
    have h1 : (S_bad ∩ Set.Iio N).ncard ≤
        (Small ∪ (E_A N y_smooth ∪ (E_B N y_smooth ∪ (E_F N y0 ∪ A_good)))).card := by
      rw [← Set.ncard_coe_finset]
      exact 𝕯                  hcover (č                   _)
    have h2 := 𝓅                    Small (E_A N y_smooth ∪ (E_B N y_smooth ∪ (E_F N y0 ∪ A_good)))
    have h3 := 𝓅                    (E_A N y_smooth) (E_B N y_smooth ∪ (E_F N y0 ∪ A_good))
    have h4 := 𝓅                    (E_B N y_smooth) (E_F N y0 ∪ A_good)
    have h5 := 𝓅                    (E_F N y0) A_good
    have htot : (S_bad ∩ Set.Iio N).ncard ≤ Small.card + (E_A N y_smooth).card +
        (E_B N y_smooth).card + (E_F N y0).card + A_good.card := by omega
    exact_mod_cast htot
  have hSmall_div : (Small.card : ℝ) / (N : ℝ) ≤ 2 / 𝒢         (N : ℝ) := by
    have h1 : (Small.card : ℝ) ≤ 𝒢         (N : ℝ) + 1 := by
      simp only [Small, 𝕧                ]
      push_cast
      linarith [𝓻            (𝓱                (N : ℝ))]
    have hsq : 1 ≤ 𝒢         (N : ℝ) := by
      calc (1 : ℝ) = 𝒢         1 := 𝖉.symm            
        _ ≤ 𝒢         (N : ℝ) := 𝓢                 (by exact_mod_cast (by omega : 1 ≤ N))
    have hsq2 : 𝒢         (N : ℝ) * 𝒢         (N : ℝ) = (N : ℝ) := 𝓛                  hN_pos.le
    calc (Small.card : ℝ) / (N : ℝ) ≤ (2 * 𝒢         (N : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hN_pos.le
      _ = 2 / 𝒢         (N : ℝ) := by
          field_simp [hN_pos.ne', (𝓋.mpr             hN_pos).ne']
          linarith
  have hEA_div : ((E_A N y_smooth).card : ℝ) / (N : ℝ) ≤
      1 / 𝒢         (N : ℝ) + 8 / L3 := by
    have h1 := card_E_A_le N y_smooth (by omega) (by linarith)
    rw [hy_smooth_log] at h1
    have h2 : 4 * (N : ℝ) * (L1 / L3 + 𝒜        4) / L1 ≤ (N : ℝ) * (8 / L3) := by
      have hlog4 : 𝒜        4 ≤ L1 / L3 := by
        have hlt := log_four_lt_two
        have : 2 * L3 ≤ L1 := by linarith only [hL2_ge_1000, hL1_ge_1000, hL3_ge100]
        exact hlt.le.trans ((le_div_iff₀ (by linarith only [hL3_ge100])).mpr this)
      have h3 : 4 * (N : ℝ) * (L1 / L3 + 𝒜        4) ≤ 4 * (N : ℝ) * (2 * (L1 / L3)) := by
        gcongr; linarith only [hlog4]
      calc 4 * (N : ℝ) * (L1 / L3 + 𝒜        4) / L1
          ≤ 4 * (N : ℝ) * (2 * (L1 / L3)) / L1 := by gcongr
        _ = (N : ℝ) * (8 / L3) := by field_simp [(by linarith only [hL1_gt1] : L1 ≠ 0), (by linarith only [hL3_ge100] : L3 ≠ 0)]; ring
    have hsq2 : 𝒢         (N : ℝ) / (N : ℝ) = 1 / 𝒢         (N : ℝ) := by
      have hsq : 𝒢         (N : ℝ) * 𝒢         (N : ℝ) = (N : ℝ) := 𝓛                  hN_pos.le
      field_simp [hN_pos.ne', (𝓋.mpr             hN_pos).ne']
      linarith only [hsq]
    calc ((E_A N y_smooth).card : ℝ) / (N : ℝ)
        ≤ (𝒢         (N : ℝ) + (N : ℝ) * (8 / L3)) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [h1, h2]) hN_pos.le
      _ = 𝒢         (N : ℝ) / (N : ℝ) + 8 / L3 := by field_simp [hN_pos.ne']
      _ = 1 / 𝒢         (N : ℝ) + 8 / L3 := by rw [hsq2]
  have hEB_div : ((E_B N y_smooth).card : ℝ) / (N : ℝ) ≤ 1 / L3 := by
    have h1 := card_E_B_le N y_smooth (by linarith only [hy_smooth_ge64])
    have hfl_ge : y_smooth / 2 ≤ (⌊y_smooth⌋₊ : ℝ) := by
      linarith only [𝔜                    y_smooth, hy_smooth_ge64]
    have hy_ge_2L3 : 2 * L3 ≤ y_smooth := by
      have hlog_le : 𝒜        (2 * L3) ≤ L1 / L3 := by
        have h1' : 𝒜        (2 * L3) ≤ 2 * L3 := log_le_self_of_pos (by linarith only [hL3_ge100])
        have h2' : 2 * L3 * L3 ≤ L1 := by
          have : 2 * L3 * L3 ≤ L3 ^ 3 / 6 := by nlinarith only [hL3_ge100, hL3_sq]
          linarith only [this, hL2_ge_cube, hL1_ge_1000, hL2_pos]
        exact h1'.trans ((le_div_iff₀ (by linarith only [hL3_ge100])).mpr h2')
      have hypos : 0 < y_smooth := by linarith
      calc 2 * L3 = 𝒷        (𝒜        (2 * L3)) := (𝓯            (by linarith)).symm
        _ ≤ 𝒷        (𝒜        y_smooth) := 𝔢.mpr               (hy_smooth_log.symm ▸ hlog_le)
        _ = y_smooth := 𝓯            hypos
    have hfl_ge_L3 : L3 ≤ (⌊y_smooth⌋₊ : ℝ) := by linarith only [hfl_ge, hy_ge_2L3]
    calc ((E_B N y_smooth).card : ℝ) / (N : ℝ)
        ≤ ((N : ℝ) / (⌊y_smooth⌋₊ : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right h1 hN_pos.le
      _ = 1 / (⌊y_smooth⌋₊ : ℝ) := by field_simp [hN_pos.ne']
      _ ≤ 1 / L3 := one_div_le_one_div_of_le (by linarith only [hL3_ge100]) hfl_ge_L3
  have hEF_div : ((E_F N y0).card : ℝ) / (N : ℝ) ≤
      240 / L3 + 20 / 𝒢         (L2 / 2) + 4000 / L3 := by
    have h1 := card_E_F_le N y0 hN16 hy0_ge4
    have hdiv : ((E_F N y0).card : ℝ) / (N : ℝ) ≤
        120 / (y0 : ℝ) + 20 / 𝒢         y0 + 864 * L2 / ((y0 : ℝ) * 𝒜        (y0 : ℝ)) := by
      rw [div_le_iff₀ hN_pos]
      calc ((E_F N y0).card : ℝ)
          ≤ (N : ℝ) * (120 / (y0 : ℝ) + 20 / 𝒢         y0 +
              864 * L2 / ((y0 : ℝ) * 𝒜        (y0 : ℝ))) := h1
        _ = (120 / (y0 : ℝ) + 20 / 𝒢         y0 +
              864 * L2 / ((y0 : ℝ) * 𝒜        (y0 : ℝ))) * (N : ℝ) := mul_comm _ _
    have hp1 : 120 / (y0 : ℝ) ≤ 240 / L3 := by
      have hhalf : L3 / 2 ≤ (y0 : ℝ) := by linarith only [hy0_ge, hL2_ge_1000, hL3_ge100]
      calc 120 / (y0 : ℝ) ≤ 120 / (L3 / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith only [hL3_ge100]) hhalf
        _ = 240 / L3 := by ring
    have hp2 : 20 / 𝒢         (y0 : ℝ) ≤ 20 / 𝒢         (L2 / 2) :=
      div_le_div_of_nonneg_left (by norm_num) (𝓋.mpr             (by positivity))
        (𝓢                 hy0_ge)
    have hp3 : 864 * L2 / ((y0 : ℝ) * 𝒜        (y0 : ℝ)) ≤ 4000 / L3 := by
      have hden : (L2 / 2) * (L3 / 2) ≤ (y0 : ℝ) * 𝒜        (y0 : ℝ) :=
        mul_le_mul hy0_ge (by linarith only [hlog_y0_ge, hL3_ge100])
          (by linarith only [hL3_ge100]) (by positivity)
      calc 864 * L2 / ((y0 : ℝ) * 𝒜        (y0 : ℝ))
          ≤ 864 * L2 / ((L2 / 2) * (L3 / 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 3456 / L3 := by field_simp [hL2_pos.ne', (by linarith only [hL3_ge100] : L3 ≠ 0)]; ring
        _ ≤ 4000 / L3 := div_le_div_of_nonneg_right (by norm_num) (by linarith only [hL3_ge100])
    linarith only [hdiv, hp1, hp2, hp3]
  have hcomb1 : (2 : ℝ) / 𝒢         (N : ℝ) + 1 / 𝒢         (N : ℝ) ≤ 10 / 𝒢         (N : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (𝓱                _)
  have hcomb2 : (8 : ℝ) / L3 + 1 / L3 + 240 / L3 + 4000 / L3 ≤ 10000 / L3 := by
    have : (8 : ℝ) / L3 + 1 / L3 + 240 / L3 + 4000 / L3 = 4249 / L3 := by ring
    rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (by linarith only [hL3_ge100])
  have hcomb3 : (20 : ℝ) / 𝒢         (L2 / 2) ≤ 10000 / 𝒢         (L2 / 2) :=
    div_le_div_of_nonneg_right (by norm_num) (𝓱                _)
  calc ((S_bad ∩ Set.Iio N).ncard : ℝ) / (N : ℝ)
      ≤ ((Small.card : ℝ) + ((E_A N y_smooth).card : ℝ) + ((E_B N y_smooth).card : ℝ) +
          ((E_F N y0).card : ℝ) + (A_good.card : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right hncard_le hN_pos.le
    _ = (Small.card : ℝ) / (N : ℝ) + ((E_A N y_smooth).card : ℝ) / (N : ℝ) +
          ((E_B N y_smooth).card : ℝ) / (N : ℝ) + ((E_F N y0).card : ℝ) / (N : ℝ) +
          (A_good.card : ℝ) / (N : ℝ) := by ring
    _ ≤ 10000 / L3 + 10000 / 𝒢         (L2 / 2) + 30000 / (alpha * δ * L3) +
          10 / 𝒢         (N : ℝ) := by
        linarith only [hSmall_div, hEA_div, hEB_div, hEF_div, hA_good_bd, hcomb1, hcomb2, hcomb3]
    _ < η := hN5

end Erdos955TroupeH1

theorem OMA.solution :
    OMA.R_Erdos955_erdos_955_variants_troupe_unusually_many_prime_factors_R1.H1 := by
  intro ε hε
  by_cases hε1 : ε ≤ 1
  · exact Erdos955TroupeH1.upper_tail_fixed_eps_le_one ε hε hε1
  · have h1 := Erdos955TroupeH1.upper_tail_fixed_eps_le_one 1 zero_lt_one le_rfl
    have hsub : {n : ℕ | (1 + ε) * 𝒜        (𝒜        (n : ℝ)) <
          (𝒹                                      (Erdos955.s n) : ℝ)} ⊆
        {n : ℕ | (1 + 1) * 𝒜        (𝒜        (n : ℝ)) <
          (𝒹                                      (Erdos955.s n) : ℝ)} ∪ Set.Iio 3 := by
      intro n hn
      by_cases hlt : n < 3
      · exact Or.inr hlt
      · left
        have hn3 : 3 ≤ n := not_lt.mp hlt
        have hlog1 : 1 < 𝒜        (n : ℝ) := by
          have : 𝒷        1 < (n : ℝ) := by
            have := 𝓺                 
            have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
            linarith
          calc (1 : ℝ) = 𝒜        (𝒷        1) := (𝓪            1).symm
            _ < 𝒜        (n : ℝ) := 𝓼               (𝓲            1) this
        have hll : 0 < 𝒜        (𝒜        (n : ℝ)) := 𝒿            hlog1
        rw [𝕴                ] at hn ⊢
        nlinarith
    rw [Set.HasDensity] at h1 ⊢
    have hfin : Tendsto (fun b : ℕ => (3 : ℝ) / (b : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 3
    have hsum := h1.add hfin
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun b => div_nonneg (𝓨               _) (𝓨               _)) (fun b => ?_)
    simp only [Set.partialDensity, 𝖇             , 𝖆             , Nat.ncard_Iio]
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (𝓨               _)
    have hfinS : (({n : ℕ | (1 + 1) * 𝒜        (𝒜        (n : ℝ)) <
        (𝒹                                      (Erdos955.s n) : ℝ)} ∩ Set.Iio b) ∪
        Set.Iio 3).Finite := ((𝖈              b).inter_of_right _).union (𝖈              3)
    have hle1 := 𝕯                 
      (s := {n : ℕ | (1 + ε) * 𝒜        (𝒜        (n : ℝ)) <
        (𝒹                                      (Erdos955.s n) : ℝ)} ∩ Set.Iio b)
      (fun x hx => by rcases hsub hx.1 with h | h; exact Or.inl ⟨h, hx.2⟩; exact Or.inr h) hfinS
    have hle2 := Set.ncard_union_le
      ({n : ℕ | (1 + 1) * 𝒜        (𝒜        (n : ℝ)) <
        (𝒹                                      (Erdos955.s n) : ℝ)} ∩ Set.Iio b) (Set.Iio 3)
    have hle3 : (Set.Iio 3).ncard = 3 := Nat.ncard_Iio 3
    have hle4 := hle1.trans hle2
    rw [hle3] at hle4
    exact_mod_cast hle4
