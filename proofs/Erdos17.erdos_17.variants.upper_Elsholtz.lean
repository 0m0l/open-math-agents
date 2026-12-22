import FormalConjectures.ErdosProblems.«17»
open ArithmeticFunction renaming moebius → 𝒢,one_apply → 𝕟,moebius_sq_eq_one_of_squarefree → 𝕠,moebius_mul_coe_zeta → 𝕡,moebius_apply_one → 𝕢,isMultiplicative_moebius → 𝕣,ext_iff → 𝕤,coe_mul_zeta_apply → 𝕥,abs_moebius_le_one → 𝕦,LSeriesSummable_vonMangoldt → 𝕧
open Complex renaming cpow_def_of_ne_zero → 𝓉,norm_exp → 𝓴,ofReal_log → 𝔵,re → 𝖒,norm_ofNat → 𝖓,norm_natCast_cpow_of_pos → 𝖔,norm_mul → 𝖕,norm_div → 𝖖,ext_iff → 𝖗,exp_sub → 𝖘,exp_add → 𝖙,cpow_add → 𝖚
open Finset renaming mem_filter → 𝒞,sum_congr → 𝒥,mem_Icc → 𝒩,Ico → 𝒪,Icc → 𝒬,range → 𝒯,prod_congr → 𝒳,filter_subset → 𝒴,mul_sum → 𝒸,sum_le_sum_of_subset_of_nonneg → 𝒹,sum_le_sum → 𝒻,mem_Ico → 𝒽,mem_univ → 𝓁,mem_union → 𝓃,mem_product → 𝓇,sum_nonneg → 𝓊,mem_image → 𝓍,mem_powerset → 𝓏,Ico_disjoint_Ico_consecutive → 𝓐,prod_pos → 𝓑,sum_sub_distrib → 𝓘,sum_const → 𝓣,card_union_of_disjoint → 𝓦,card_le_card → 𝓩,prod_nonneg → 𝓮,sum_insert → 𝓲,prod_const → 𝓳,sum_image → 𝓷,mem_sigma → 𝓸,mem_range → 𝓹,prod_inv_distrib → 𝓺,prod_div_distrib → 𝓻,sum_comm → 𝓿,univ → 𝔃,range_add_one → 𝔅,disjoint_left → 𝔇,filter_union → 𝔊,sum_nonneg' → 𝔏,card_fin → 𝔙,card_insert_of_notMem → 𝔛,sum_range_by_parts → 𝔣,sum_prod_piFinset → 𝔤,prod_mul_distrib → 𝔦,singleton_union → 𝔧,sum_range_succ → 𝔩,sum_singleton → 𝔬,sum_eq_single → 𝔭,single_le_sum → 𝔮,prod_le_prod' → 𝔯,prod_one_add → 𝔳,prod_le_prod → 𝔴,sum_product → 𝔸,sum_mul_sum → 𝔹,prod_subset → 𝔾,prod_eq_one → 𝕀,prod_attach → 𝕁,sum_sigma' → 𝕄,sum_filter → 𝕆,range_zero → 𝕊,prod_union → 𝕌,mem_insert → 𝕍,sum_empty → 𝕓,range_one → 𝕔,prod_sum → 𝕗,sum_mul → 𝕚,sum_bij → 𝕛,mem_coe → 𝕝,mem_pi → 𝕪,sum_union → 𝖝,sum_range_sub' → 𝖞,sum_range_sub → 𝖟,sum_range_add → Ā,sum_neg_distrib → ā,sum_ite → Ă,sum_fiberwise_of_maps_to → ă,sum_erase_add → Ą,sum_const_zero → ą,sum_bij' → Ć,sum_add_distrib → ć,sum_Ico_eq_sum_range → Ĉ,range_eq_Ico → ĉ,prod_insert → Ċ,prod_eq_zero_iff → ċ,prod_empty → Č,prod_dvd_prod_of_subset → č,prod_comm → Ď,mem_singleton → ď,mem_inter → Đ,mem_insert_self → đ,mem_insert_of_mem → Ē,mem_biUnion → ē,induction → Ĕ,image → ĕ,filter_insert → Ė,eq_univ_of_card → ė,dvd_prod_of_mem → Ę,card_univ → ę,card_union_le → Ě,card_union_add_card_inter → ě,card_singleton → Ĝ,card_range → ĝ,card_product → Ğ,card_le_one → ğ,card_image_of_injective → Ġ,card_image_of_injOn → ġ,card_eq_zero → Ģ,card_bij → ģ,card_biUnion → Ĥ,abs_sum_le_sum_abs → ĥ
open Fintype renaming mem_piFinset → 𝓋,piFinset → 𝓌,card_le_of_injective → 𝖍
open Function renaming support → 𝒱,uncurry → 𝔓,comp_apply → 𝔨,support_subset_iff → 𝖄,support_mul → 𝖅,support_comp_eq → 𝖆,onFun → 𝖇,mem_support → 𝖈,iterate_succ → 𝖉,iterate_one → 𝖊,Injective → 𝖋,HasFiniteSupport → 𝖌
open MeasureTheory renaming integral_integral_swap → 𝕵,integral_indicator → 𝕶,integral_eq_zero_of_ae → 𝕷,integral_deriv_smul_comp_Ioi → 𝕸,integral_Ici_eq_integral_Ioi → 𝕹
open Nat renaming mem_primeFactors → 𝒦,cast_nonneg → 𝒰,Coprime → 𝒲,prod_primeFactors_of_squarefree → 𝒵,prime_of_mem_primeFactors → 𝒶,Prime → 𝒷,le_of_dvd → 𝒾,mem_divisors → 𝓀,mul_div_cancel' → 𝓅,dvd_of_mem_divisors → 𝓆,squarefree_mul_iff → 𝓈,squarefree_iff_prime_squarefree → 𝓔,div_dvd_of_dvd → 𝓖,prod_factorization_pow_eq_self → 𝓗,cast_one → 𝓠,primeFactors_mul → 𝓧,lt_floor_add_one → 𝓨,pos_iff_ne_zero → 𝓭,dvd_of_mem_primeFactors → 𝓯,gcd_dvd_right → 𝓶,gcd_dvd_left → 𝓾,lcm_ne_zero → 𝔄,primeFactors_mono → 𝔈,factorization_def → 𝔉,cast_ofNat → 𝔍,cast_prod → 𝔑,pos_of_ne_zero → 𝔔,primeFactors_prod_primeFactors → 𝔖,cast_sub → 𝔗,le_induction → 𝔞,mul_pos → 𝔟,lcm_dvd_mul → 𝔡,primesLE_eq_filter_range → 𝔢,mul_div_le → 𝔥,pos_of_mem_divisors → 𝔫,floor_le → 𝔰,cast_mul → 𝔱,cast_add → 𝔲,primeFactors_prod → 𝔶,pos_of_dvd_of_pos → 𝔷,div_pos → 𝕂,div_le_div_right → 𝕃,mul_le_mul_left → 𝕐,ceil_lt_add_one → 𝕒,eq_zero_or_pos → 𝕖,sub_pos_of_lt → 𝕙,floor → 𝕨,lt_succ_iff → 𝕫,le_self_pow → 𝕬,dvd_gcd_iff → 𝕭,div_add_mod → 𝕮,succ_pos → 𝕴,zero_le → 𝕽,dvd_gcd → 𝕾,ceil_le → 𝕿,mod_lt → 𝖁
open Real renaming log → 𝒜,norm_of_nonneg → 𝒿,rpow_natCast → 𝓂,rpow_def_of_pos → 𝓎,exp_log → 𝓙,rpow_le_rpow → 𝓚,tendsto_log_atTop → 𝓛,rpow_le_rpow_of_exponent_le → 𝓜,norm_eq_abs → 𝓥,log_nonneg → 𝓪,log_le_log → 𝓫,log_pow → 𝓬,exp → 𝓰,log_le_sub_one_of_pos → 𝓱,rpow_one → 𝓵,log_natCast_nonneg → 𝓽,log_pos → 𝔀,log_mul → 𝔁,log_div → 𝔂,hasDerivAt_log → 𝔎,rpow_mul → 𝔐,log_two_gt_d9 → 𝔒,rpow_nonneg → 𝔘,one_sub_inv_le_log_of_pos → 𝔚,tendsto_exp_atTop → 𝔪,log_two_lt_d9 → 𝕎,fourier_deriv → 𝕏,exp_monotone → 𝕕,exp_nat_mul → 𝕘,exp_le_exp → 𝕩,log_exp → 𝕯,exp_pos → 𝕰,exp_neg → 𝕱,dist_eq → 𝕲,zero_lt_one → ĩ,zero_at_infty_fourier → Ī,tsum_le_of_sum_range_le → ī,tendsto_exp_atBot → Ĭ,summable_nat_pow_inv → ĭ,rpow_pos_of_pos → Į,one_le_exp_iff → į,norm_natCast → İ,log_zero → ı,log_rpow → Ĳ,log_nat_eq_sum_factorization → ĳ,log_lt_log → Ĵ,log_inv → ĵ,hasDerivAt_exp → Ķ,fourier_real_eq_integral_exp_smul → ķ,fourier_real_eq → ĸ,fourier_eq' → Ĺ,fourier_eq → ĺ,fourierChar_apply → Ļ,exp_sum → ļ,exp_sub → Ľ,exp_bound_div_one_sub_of_interval → ľ,exp_add → Ŀ,arctan → ŀ
open Set renaming EqOn → 𝓓,indicator → 𝓼,InjOn → 𝔜,mem_Iic → 𝕺,mem_Ici → 𝕻,mem_Icc → 𝕼
open ZMod renaming natCast_eq_zero_iff → 𝓒,card → 𝖀,chineseRemainder → Ĩ


/-!
Elsholtz's cluster-prime upper bound from Section 3 of *On cluster primes*
(Acta Arithmetica 109, 2003, DOI 10.4064/aa109-3-6).

The uniform Selberg sieve is from Pavel Akhtyamov's formalization of the
Blecksmith–Erdős–Selfridge bound (open-math-agents PR 5810). The explicit
Mertens product bound is from Sebastian Bachmaier (PR 1431). The weak prime
number theorem port is from the formalization in PR 1687, with its upstream
attribution retained below.
-/

section Selberg

open Filter Asymptotics Real BigOperators
open scoped Classical

namespace Erdos17BES

/- Block 2A: Selberg sieve weights, GoodMod, and divisor identities -/

def GoodMod (P₀ d : ℕ) : Prop :=
  Squarefree d ∧ ∀ p ∈ d.primeFactors, P₀ < p

noncomputable def S_R (P₀ R : ℕ) : Finset ℕ :=
  (𝒬          1 R).filter (GoodMod P₀)

def ω (k1 d : ℕ) : ℕ := k1 ^ d.primeFactors.card

noncomputable def h_val (k1 d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, ((p : ℝ) - k1) / (k1 : ℝ)

noncomputable def G_val (k1 P₀ R : ℕ) : ℝ :=
  ∑ k ∈ S_R P₀ R, (h_val k1 k)⁻¹

lemma goodMod_pos {P₀ d : ℕ} (hd : GoodMod P₀ d) : 0 < d :=
  𝔔                  hd.1.ne_zero

lemma goodMod_one (P₀ : ℕ) : GoodMod P₀ 1 :=
  ⟨squarefree_one, by simp⟩

lemma goodMod_dvd {P₀ d k : ℕ} (hd : GoodMod P₀ d) (hk : k ∣ d) : GoodMod P₀ k :=
  ⟨hd.1.squarefree_of_dvd hk, fun p hp => hd.2 p (𝔈                     hk hd.1.ne_zero hp)⟩

lemma goodMod_mul {P₀ a b : ℕ} (ha : GoodMod P₀ a) (hb : GoodMod P₀ b) (hab : 𝒲           a b) :
    GoodMod P₀ (a * b) := by
  refine ⟨𝓈.mpr                      ⟨hab, ha.1, hb.1⟩, fun p hp => ?_⟩
  rw [𝓧                    ha.1.ne_zero hb.1.ne_zero, 𝓃               ] at hp
  rcases hp with hp | hp
  · exact ha.2 p hp
  · exact hb.2 p hp

lemma goodMod_lcm {P₀ a b : ℕ} (ha : GoodMod P₀ a) (hb : GoodMod P₀ b) :
    GoodMod P₀ (Nat.lcm a b) := by
  have hlcm0 : Nat.lcm a b ≠ 0 := 𝔄               ha.1.ne_zero hb.1.ne_zero
  have hsq : Squarefree (Nat.lcm a b) := by
    rw [𝓔                                  ]
    intro p hp ⟨k, hk⟩
    have hdvd : p * p ∣ Nat.lcm a b := ⟨k, hk⟩
    have hlcm_dvd : Nat.lcm a b = a * (b / Nat.gcd a b) := by
      rw [Nat.lcm, Nat.mul_div_assoc _ (𝓶                 a b)]
    have hcop : 𝒲           a (b / Nat.gcd a b) := by
      rw [Nat.gcd_comm]
      exact (Nat.coprime_div_gcd_of_squarefree hb.1 ha.1.ne_zero).symm
    have hp_dvd : p * p ∣ a * (b / Nat.gcd a b) := hlcm_dvd ▸ hdvd
    have hsq_b : Squarefree (b / Nat.gcd a b) := hb.1.squarefree_of_dvd (𝓖                  (𝓶                 a b))
    have hsq_lcm : Squarefree (a * (b / Nat.gcd a b)) :=
      𝓈.mpr                      ⟨hcop, ha.1, hsq_b⟩
    exact 𝓔.mp                                   hsq_lcm p hp hp_dvd
  refine ⟨hsq, fun p hp => ?_⟩
  have hdvd : p ∣ a * b := (𝒦.mp                    hp).2.1.trans (𝔡               a b)
  rcases (𝒦.mp                    hp).1.dvd_mul.mp hdvd with hpa | hpb
  · exact ha.2 p (𝒦.mpr                    ⟨(𝒦.mp                    hp).1, hpa, ha.1.ne_zero⟩)
  · exact hb.2 p (𝒦.mpr                    ⟨(𝒦.mp                    hp).1, hpb, hb.1.ne_zero⟩)

lemma ω_one (k1 : ℕ) : ω k1 1 = 1 := by simp [ω]

lemma h_val_one (k1 : ℕ) : h_val k1 1 = 1 := by simp [h_val]

lemma h_val_mul_coprime {k1 a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : 𝒲           a b) :
    h_val k1 (a * b) = h_val k1 a * h_val k1 b := by
  simp only [h_val, 𝓧                    ha hb]
  exact 𝕌                 (𝒲.disjoint_primeFactors           hab)

lemma h_val_pos {k1 P₀ d : ℕ} (hk1 : 1 ≤ k1) (hP0 : k1 ≤ P₀) (hd : GoodMod P₀ d) :
    0 < h_val k1 d := by
  refine 𝓑               fun p hp => ?_
  have hp_gt : k1 < p := lt_of_le_of_lt hP0 (hd.2 p hp)
  have h1 : (k1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
  have hk0 : (0 : ℝ) < (k1 : ℝ) := by exact_mod_cast hk1
  exact div_pos (sub_pos.mpr h1) hk0

lemma G_val_ge_one {k1 P₀ R : ℕ} (hk1 : 1 ≤ k1) (hP0 : k1 ≤ P₀) (hR : 1 ≤ R) :
    1 ≤ G_val k1 P₀ R := by
  have hmem : 1 ∈ S_R P₀ R := by
    simp only [S_R, 𝒞                , 𝒩             ]
    exact ⟨⟨le_rfl, hR⟩, goodMod_one P₀⟩
  have h1 : (1 : ℝ) = (h_val k1 1)⁻¹ := by simp [h_val_one]
  rw [h1]
  refine 𝔮                    (f := fun k => (h_val k1 k)⁻¹) (fun k hk => ?_) hmem
  simp only [S_R, 𝒞                ] at hk
  exact inv_nonneg.mpr (le_of_lt (h_val_pos hk1 hP0 hk.2))

lemma ω_pow_four_le {k1 P₀ d : ℕ} (hP0 : k1 ^ 4 ≤ P₀) (hd : GoodMod P₀ d) :
    (ω k1 d) ^ 4 ≤ d := by
  rw [ω, ← pow_mul, mul_comm, pow_mul]
  calc
    (k1 ^ 4) ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, k1 ^ 4 := by simp
    _ ≤ ∏ p ∈ d.primeFactors, p := by
      refine 𝔯                    fun p hp => ?_
      have := hd.2 p hp
      omega
    _ = d := 𝒵                                   hd.1

lemma ω_real_le_rpow {k1 P₀ d : ℕ} (hP0 : k1 ^ 4 ≤ P₀) (hd : GoodMod P₀ d) :
    (ω k1 d : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 4) := by
  have hle : ((ω k1 d : ℝ) ^ 4) ≤ (d : ℝ) := by exact_mod_cast ω_pow_four_le hP0 hd
  calc
    (ω k1 d : ℝ) = ((ω k1 d : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
      rw [← 𝓂                , ← 𝔐             (𝒰               _)]
      norm_num
    _ ≤ (d : ℝ) ^ ((1 : ℝ) / 4) :=
      𝓚                 (pow_nonneg (𝒰               _) 4) hle (by norm_num)

lemma ω_lcm_le_mul {k1 P₀ a b : ℕ} (hk1 : 1 ≤ k1) (ha : GoodMod P₀ a) (hb : GoodMod P₀ b) :
    ω k1 (Nat.lcm a b) ≤ ω k1 a * ω k1 b := by
  simp only [ω, ← pow_add]
  refine Nat.pow_le_pow_right hk1 ?_
  have hsub : (Nat.lcm a b).primeFactors ⊆ a.primeFactors ∪ b.primeFactors := by
    intro p hp
    have hdvd : p ∣ a * b := (𝒦.mp                    hp).2.1.trans (𝔡               a b)
    rw [← 𝓧                    ha.1.ne_zero hb.1.ne_zero]
    exact 𝒦.mpr                    ⟨(𝒦.mp                    hp).1, hdvd, mul_ne_zero ha.1.ne_zero hb.1.ne_zero⟩
  exact (𝓩                   hsub).trans (Ě                    _ _)

lemma sum_divisors_eq_sum_powerset {d : ℕ} (hd : Squarefree d) (g : ℕ → ℝ) :
    ∑ k ∈ d.divisors, g k = ∑ t ∈ d.primeFactors.powerset, g (∏ p ∈ t, p) := by
  symm
  refine Ć               (fun t _ => ∏ p ∈ t, p) (fun k _ => k.primeFactors)
    (fun t ht => ?_) (fun k hk => ?_) (fun t ht => ?_) (fun k hk => ?_) (fun _ _ => rfl)
  · rw [𝓏                  ] at ht
    rw [𝓀               ]
    refine ⟨?_, hd.ne_zero⟩
    calc
      ∏ p ∈ t, p ∣ ∏ p ∈ d.primeFactors, p := č                              _ _ _ ht
      _ = d := 𝒵                                   hd
  · rw [𝓏                  ]
    exact 𝔈                     (𝓆                       hk) hd.ne_zero
  · rw [𝓏                  ] at ht
    exact 𝔶                     fun p hp => 𝒶                             (ht hp)
  · exact 𝒵                                   (hd.squarefree_of_dvd (𝓆                       hk))

lemma h_val_prod_primes {k1 : ℕ} {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    h_val k1 (∏ p ∈ t, p) = ∏ p ∈ t, ((p : ℝ) - k1) / (k1 : ℝ) := by
  rw [h_val, 𝔶                     ht]

lemma sum_h_divisors {k1 P₀ d : ℕ} (hk1 : 1 ≤ k1) (hd : GoodMod P₀ d) :
    ∑ k ∈ d.divisors, h_val k1 k = (d : ℝ) / (ω k1 d : ℝ) := by
  rw [sum_divisors_eq_sum_powerset hd.1]
  have h1 : ∀ t ∈ d.primeFactors.powerset,
      h_val k1 (∏ p ∈ t, p) = ∏ p ∈ t, ((p : ℝ) - k1) / (k1 : ℝ) := by
    intro t ht
    rw [𝓏                  ] at ht
    exact h_val_prod_primes fun p hp => 𝒶                             (ht hp)
  rw [𝒥                rfl h1, ← 𝔳                  ]
  have hk0 : (k1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : k1 ≠ 0)
  have h2 : ∏ p ∈ d.primeFactors, (1 + ((p : ℝ) - k1) / (k1 : ℝ)) =
      ∏ p ∈ d.primeFactors, ((p : ℝ) / (k1 : ℝ)) := by
    refine 𝒳                 rfl fun p _ => ?_
    field_simp
    ring
  rw [h2, 𝓻                      , 𝓳                , ω]
  push_cast
  rw [← 𝔑            , 𝒵                                   hd.1]

lemma sum_inv_h_divisors {k1 P₀ d : ℕ} (hk1 : 1 ≤ k1) (hP0 : k1 ≤ P₀) (hd : GoodMod P₀ d) :
    ∑ r ∈ d.divisors, (h_val k1 r)⁻¹ = (d : ℝ) / ((ω k1 d : ℝ) * h_val k1 d) := by
  rw [sum_divisors_eq_sum_powerset hd.1]
  have h1 : ∀ t ∈ d.primeFactors.powerset,
      (h_val k1 (∏ p ∈ t, p))⁻¹ = ∏ p ∈ t, (((p : ℝ) - k1) / (k1 : ℝ))⁻¹ := by
    intro t ht
    rw [𝓏                  ] at ht
    rw [h_val_prod_primes fun p hp => 𝒶                             (ht hp), 𝓺                      ]
  rw [𝒥                rfl h1, ← 𝔳                  ]
  have h2 : ∏ p ∈ d.primeFactors, (1 + (((p : ℝ) - k1) / (k1 : ℝ))⁻¹) =
      ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - k1)) := by
    refine 𝒳                 rfl fun p hp => ?_
    have hp_gt : (k1 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_le_of_lt hP0 (hd.2 p hp)
    have hk0 : (k1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : k1 ≠ 0)
    have hpk0 : (p : ℝ) - k1 ≠ 0 := sub_ne_zero.mpr hp_gt.ne'
    field_simp
    ring
  rw [h2, 𝓻                      ]
  have hden : ∏ p ∈ d.primeFactors, ((p : ℝ) - k1) = (ω k1 d : ℝ) * h_val k1 d := by
    rw [h_val, 𝓻                      , 𝓳                , ω]
    have hk0 : ((k1 : ℝ) ^ d.primeFactors.card) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (by omega : k1 ≠ 0))
    push_cast
    field_simp
  rw [← 𝔑            , 𝒵                                   hd.1, hden]

/- Block 2B: CRT residue counting for GoodMod d -/

def polyProd {K : ℕ} (c : Fin (K + 1) → ℕ) (n : ℕ) : ℕ :=
  ∏ j : Fin (K + 1), (n - c j)

noncomputable def polyRoots {K : ℕ} (c : Fin (K + 1) → ℕ) (d : ℕ) [NeZero d] : Finset (ZMod d) :=
  𝔃.filter           (fun r => (∏ j : Fin (K + 1), (r - (c j : ZMod d))) = 0)

lemma card_polyRoots_prime {K P₀ p : ℕ} {c : Fin (K + 1) → ℕ}
    (hc : StrictMono c) (hc_le : ∀ j, c j ≤ P₀) (hp : p.Prime) (hp_gt : P₀ < p) [NeZero p] :
    (polyRoots c p).card = K + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hsub : polyRoots c p = ĕ            (fun j : Fin (K + 1) => (c j : ZMod p)) 𝔃           := by
    ext r
    simp only [polyRoots, 𝒞                , 𝓁              , true_and, 𝓍               ]
    rw [ċ                      ]
    constructor
    · rintro ⟨j, _, hj⟩
      exact ⟨j, (sub_eq_zero.mp hj).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, 𝓁               j, sub_self _⟩
  rw [hsub, Ġ                              _ ?_, 𝔙              ]
  have hlt_absurd : ∀ {u v : Fin (K + 1)}, u < v → (c u : ZMod p) = (c v : ZMod p) → False := by
    intro u v hlt huv
    have hclt : c u < c v := hc hlt
    have hcle : c v < p := lt_of_le_of_lt (hc_le v) hp_gt
    have hdvd : p ∣ c v - c u := by
      rw [← 𝓒                       , 𝔗            (le_of_lt hclt), huv, sub_self]
    have := 𝒾             (𝕙                 hclt) hdvd
    omega
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (hlt_absurd hlt hij)
  · rfl
  · exact False.elim (hlt_absurd hgt hij.symm)

lemma card_polyRoots {K P₀ d : ℕ} {c : Fin (K + 1) → ℕ}
    (hc : StrictMono c) (hc_le : ∀ j, c j ≤ P₀) (hd : GoodMod P₀ d) [NeZero d] :
    (polyRoots c d).card = ω (K + 1) d := by
  induction hd_card : d.primeFactors.card generalizing d with
  | zero =>
    have hd1 : d = 1 := by
      rw [← 𝒵                                   hd.1, Ģ.mp                   hd_card, Č                ]
    subst hd1
    simp only [ω_one, polyRoots]
    have huniv : 𝔃.filter           (fun r : ZMod 1 => (∏ j : Fin (K + 1), (r - (c j : ZMod 1))) = 0) =
        𝔃           := by
      ext r
      simp [Subsingleton.elim _ (0 : ZMod 1)]
    rw [huniv, ę               , 𝖀        ]
  | succ m ih =>
    have hd_ne1 : d ≠ 1 := by
      intro h1
      subst h1
      simp at hd_card
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime hd_ne1
    have hpd : p ∣ d := Nat.minFac_dvd d
    set d' := d / p with hd'
    have hmul : p * d' = d := 𝓅                   hpd
    have hd'_good : GoodMod P₀ d' := goodMod_dvd hd (𝓖                  hpd)
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero d' := ⟨hd'_good.1.ne_zero⟩
    have : NeZero (p * d') := ⟨mul_ne_zero hp.ne_zero hd'_good.1.ne_zero⟩
    have hcop : 𝒲           p d' := by
      rw [hp.coprime_iff_not_dvd]
      intro hpd'
      have hpp : p * p ∣ d := by
        rw [← hmul]
        exact mul_dvd_mul_left p hpd'
      exact 𝓔.mp                                   hd.1 p hp hpp
    have hp_mem : p ∈ d.primeFactors := 𝒦.mpr                    ⟨hp, hpd, hd.1.ne_zero⟩
    have hp_gt : P₀ < p := hd.2 p hp_mem
    have hpf : d.primeFactors = insert p d'.primeFactors := by
      rw [← hmul, 𝓧                    hp.ne_zero hd'_good.1.ne_zero, 𝒷.primeFactors         hp]
      simp
    have hp_not_mem : p ∉ d'.primeFactors := by
      intro hp'
      have hpd' : p ∣ d' := 𝓯                           hp'
      exact hp.coprime_iff_not_dvd.mp hcop hpd'
    have hcard_d' : d'.primeFactors.card = m := by
      rw [hpf, 𝔛                            hp_not_mem] at hd_card
      omega
    have ih_d' := ih hd'_good hcard_d'
    have hroots_p := card_polyRoots_prime hc hc_le hp hp_gt
    let e := Ĩ                     hcop
    have hbij : (polyRoots c (p * d')).card = (polyRoots c p ×ˢ polyRoots c d').card := by
      refine ģ               (fun r _ => e r) (fun r hr => ?_) (fun r₁ _ r₂ _ h => e.injective h)
        (fun ab hab => ?_)
      · simp only [polyRoots, 𝒞                , 𝓇                 ] at hr ⊢
        have he0 : e (∏ j : Fin (K + 1), (r - (c j : ZMod (p * d')))) = 0 := by rw [hr.2, map_zero]
        have he_prod : e (∏ j : Fin (K + 1), (r - (c j : ZMod (p * d')))) =
            (∏ j : Fin (K + 1), ((e r).1 - (c j : ZMod p)),
             ∏ j : Fin (K + 1), ((e r).2 - (c j : ZMod d'))) := by
          rw [map_prod]
          have hc_eq : ∀ j : Fin (K + 1), e (c j : ZMod (p * d')) = ((c j : ZMod p), (c j : ZMod d')) := by
            intro j
            ext <;> simp [map_natCast]
          have h1 : (∏ j : Fin (K + 1), e (r - (c j : ZMod (p * d')))).1 =
              ∏ j : Fin (K + 1), ((e r).1 - (c j : ZMod p)) := by
            rw [Prod.fst_prod]
            refine 𝒳                 rfl fun j _ => ?_
            rw [map_sub, hc_eq j, Prod.fst_sub]
          have h2 : (∏ j : Fin (K + 1), e (r - (c j : ZMod (p * d')))).2 =
              ∏ j : Fin (K + 1), ((e r).2 - (c j : ZMod d')) := by
            rw [Prod.snd_prod]
            refine 𝒳                 rfl fun j _ => ?_
            rw [map_sub, hc_eq j, Prod.snd_sub]
          exact Prod.ext h1 h2
        rw [he_prod, Prod.mk_eq_zero] at he0
        exact ⟨⟨𝓁               _, he0.1⟩, ⟨𝓁               _, he0.2⟩⟩
      · simp only [𝓇                 , polyRoots, 𝒞                ] at hab ⊢
        refine ⟨e.symm ab, ⟨𝓁               _, ?_⟩, e.apply_symm_apply ab⟩
        apply e.injective
        rw [map_zero]
        have hc_eq : ∀ j : Fin (K + 1), e (c j : ZMod (p * d')) = ((c j : ZMod p), (c j : ZMod d')) := by
          intro j
          ext <;> simp [map_natCast]
        have h1 : (e (∏ j : Fin (K + 1), (e.symm ab - (c j : ZMod (p * d'))))).1 = 0 := by
          rw [map_prod, Prod.fst_prod]
          trans ∏ j : Fin (K + 1), (ab.1 - (c j : ZMod p))
          · refine 𝒳                 rfl fun j _ => ?_
            rw [map_sub, e.apply_symm_apply ab, hc_eq j, Prod.fst_sub]
          · exact hab.1.2
        have h2 : (e (∏ j : Fin (K + 1), (e.symm ab - (c j : ZMod (p * d'))))).2 = 0 := by
          rw [map_prod, Prod.snd_prod]
          trans ∏ j : Fin (K + 1), (ab.2 - (c j : ZMod d'))
          · refine 𝒳                 rfl fun j _ => ?_
            rw [map_sub, e.apply_symm_apply ab, hc_eq j, Prod.snd_sub]
          · exact hab.2.2
        exact Prod.ext h1 h2
    have hω : ω (K + 1) d = (K + 1) * ω (K + 1) d' := by
      simp only [ω, hpf, 𝔛                            hp_not_mem, pow_succ']
    have hpd_card : (polyRoots c d).card = (polyRoots c (p * d')).card := by
      have helper : ∀ {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂], d₁ = d₂ →
          (polyRoots c d₁).card = (polyRoots c d₂).card := by
        intro d₁ d₂ _ _ heq
        subst heq
        rfl
      exact helper hmul.symm
    rw [hω, hpd_card, hbij, Ğ                  , hroots_p, ih_d']

lemma zmod_cast_injOn_Ico {a d L : ℕ} (hL : L ≤ d) :
    𝔜         (fun n : ℕ => (n : ZMod d)) ↑(𝒪          a (a + L)) := by
  have hlt_absurd : ∀ {u v : ℕ}, u ∈ 𝒪          a (a + L) → v ∈ 𝒪          a (a + L) →
      (u : ZMod d) = (v : ZMod d) → u < v → False := by
    intro u v hu hv huv hlt
    simp only [𝒽             ] at hu hv
    have hdvd : d ∣ v - u := by
      rw [← 𝓒                       , 𝔗            (le_of_lt hlt), huv, sub_self]
    have := 𝒾             (𝕙                 hlt) hdvd
    omega
  intro x hx y hy hxy
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact False.elim (hlt_absurd hx hy hxy hlt)
  · rfl
  · exact False.elim (hlt_absurd hy hx hxy.symm hgt)

lemma card_Ico_mod_block {a d : ℕ} (hd : 0 < d) (r : ZMod d) :
    ((𝒪          a (a + d)).filter (fun n : ℕ => (n : ZMod d) = r)).card = 1 := by
  have : NeZero d := ⟨hd.ne'⟩
  have himg : (𝒪          a (a + d)).image (fun n : ℕ => (n : ZMod d)) = 𝔃           := by
    apply ė                     
    rw [ġ                          (zmod_cast_injOn_Ico le_rfl), Nat.card_Ico, add_tsub_cancel_left]
    exact (𝖀         d).symm
  have hr_mem : r ∈ (𝒪          a (a + d)).image (fun n : ℕ => (n : ZMod d)) := by
    rw [himg]; exact 𝓁               r
  rw [𝓍               ] at hr_mem
  rcases hr_mem with ⟨n₀, hn₀, rfl⟩
  have hfilt : (𝒪          a (a + d)).filter (fun n : ℕ => (n : ZMod d) = (n₀ : ZMod d)) = {n₀} := by
    ext n
    simp only [𝒞                , ď                   ]
    constructor
    · rintro ⟨hn, heq⟩
      exact zmod_cast_injOn_Ico le_rfl hn hn₀ heq
    · rintro rfl
      exact ⟨hn₀, rfl⟩
  rw [hfilt, Ĝ                    ]

lemma card_Ico_mod_le_one {a d L : ℕ} (hL : L ≤ d) (r : ZMod d) :
    ((𝒪          a (a + L)).filter (fun n : ℕ => (n : ZMod d) = r)).card ≤ 1 := by
  rw [ğ                 ]
  intro x hx y hy
  simp only [𝒞                ] at hx hy
  exact zmod_cast_injOn_Ico hL hx.1 hy.1 (hx.2.trans hy.2.symm)

lemma card_Ico_mod_bounds {A d L : ℕ} (hd : 0 < d) (r : ZMod d) :
    L / d ≤ ((𝒪          A (A + L)).filter (fun n : ℕ => (n : ZMod d) = r)).card ∧
      ((𝒪          A (A + L)).filter (fun n : ℕ => (n : ZMod d) = r)).card ≤ L / d + 1 := by
  have hblocks : ∀ q a : ℕ,
      ((𝒪          a (a + q * d)).filter (fun n : ℕ => (n : ZMod d) = r)).card = q := by
    intro q
    induction q with
    | zero => intro a; simp
    | succ q ih =>
      intro a
      have hsplit : 𝒪          a (a + (q + 1) * d) =
          𝒪          a (a + q * d) ∪ 𝒪          (a + q * d) (a + q * d + d) := by
        ext n
        simp only [𝒽             , 𝓃               ]
        have : (q + 1) * d = q * d + d := by ring
        omega
      have hdisj : Disjoint (𝒪          a (a + q * d)) (𝒪          (a + q * d) (a + q * d + d)) :=
        𝓐                                   a (a + q * d) (a + q * d + d)
      rw [hsplit, 𝔊                  ,
        𝓦                             (hdisj.mono (𝒴                    _ _) (𝒴                    _ _)),
        ih a, card_Ico_mod_block hd r]
  set q := L / d
  set rem := L % d
  have hrem_lt : rem < d := 𝖁          L hd
  have hL_eq : L = q * d + rem := (𝕮               L d).symm.trans (by ring)
  have hsplit : 𝒪          A (A + L) =
      𝒪          A (A + q * d) ∪ 𝒪          (A + q * d) (A + q * d + rem) := by
    ext n
    simp only [𝒽             , 𝓃               ]
    omega
  have hdisj : Disjoint (𝒪          A (A + q * d)) (𝒪          (A + q * d) (A + q * d + rem)) :=
    𝓐                                   A (A + q * d) (A + q * d + rem)
  rw [hsplit, 𝔊                  ,
    𝓦                             (hdisj.mono (𝒴                    _ _) (𝒴                    _ _)),
    hblocks q A]
  have htail := card_Ico_mod_le_one (le_of_lt hrem_lt) r (a := A + q * d)
  omega

lemma count_polyProd_dvd {K P₀ A d L : ℕ} {c : Fin (K + 1) → ℕ}
    (hc : StrictMono c) (hc_le : ∀ j, c j ≤ P₀) (hA : P₀ ≤ A) (hd : GoodMod P₀ d) :
    |(((𝒪          A (A + L)).filter (fun n => d ∣ polyProd c n)).card : ℝ) -
      ((ω (K + 1) d : ℝ) / (d : ℝ)) * (L : ℝ)| ≤ (ω (K + 1) d : ℝ) := by
  have hd_pos := goodMod_pos hd
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hfilt : (𝒪          A (A + L)).filter (fun n : ℕ => d ∣ polyProd c n) =
      (polyRoots c d).biUnion (fun r => (𝒪          A (A + L)).filter (fun n : ℕ => (n : ZMod d) = r)) := by
    ext n
    simp only [𝒞                , 𝒽             , ē                 , polyRoots, 𝓁              ,
      true_and]
    constructor
    · rintro ⟨hn, hdvd⟩
      refine ⟨(n : ZMod d), ?_, hn, rfl⟩
      rw [← 𝓒                       ] at hdvd
      have hcast : ((polyProd c n : ℕ) : ZMod d) =
          ∏ j : Fin (K + 1), ((n : ZMod d) - (c j : ZMod d)) := by
        simp only [polyProd, 𝔑            ]
        refine 𝒳                 rfl fun j _ => ?_
        rw [𝔗            ((hc_le j).trans (hA.trans hn.1))]
      exact hcast ▸ hdvd
    · rintro ⟨r, hr, hn, rfl⟩
      refine ⟨hn, ?_⟩
      rw [← 𝓒                       ]
      have hcast : ((polyProd c n : ℕ) : ZMod d) =
          ∏ j : Fin (K + 1), ((n : ZMod d) - (c j : ZMod d)) := by
        simp only [polyProd, 𝔑            ]
        refine 𝒳                 rfl fun j _ => ?_
        rw [𝔗            ((hc_le j).trans (hA.trans hn.1))]
      exact hcast.trans hr
  have hdisj : Set.PairwiseDisjoint (polyRoots c d : Set (ZMod d))
      (fun r => (𝒪          A (A + L)).filter (fun n : ℕ => (n : ZMod d) = r)) := by
    intro r₁ _ r₂ _ hne
    dsimp only [𝖇             ]
    rw [𝔇                   ]
    intro n hn₁ hn₂
    simp only [𝒞                ] at hn₁ hn₂
    exact hne (hn₁.2.symm.trans hn₂.2)
  rw [hfilt, Ĥ                   hdisj, Nat.cast_sum]
  have hsum_target : ((ω (K + 1) d : ℝ) / (d : ℝ)) * (L : ℝ) =
      ∑ _r ∈ polyRoots c d, (L : ℝ) / (d : ℝ) := by
    rw [𝓣               , card_polyRoots hc hc_le hd, nsmul_eq_mul]
    ring
  rw [hsum_target, ← 𝓘                     ]
  refine (ĥ                         _ _).trans ?_
  calc
    ∑ r ∈ polyRoots c d, |(((𝒪          A (A + L)).filter (fun n : ℕ => (n : ZMod d) = r)).card : ℝ) -
        (L : ℝ) / (d : ℝ)|
      ≤ ∑ _r ∈ polyRoots c d, (1 : ℝ) := by
        refine 𝒻                 fun r _ => ?_
        obtain ⟨hlb, hub⟩ := card_Ico_mod_bounds hd_pos r (A := A) (L := L)
        have h1 : (L : ℝ) / (d : ℝ) - 1 ≤ (L / d : ℕ) := by
          have hq : (L : ℝ) < ((L / d : ℕ) + 1) * (d : ℝ) := by
            have := 𝕮               L d
            have := 𝖁          L hd_pos
            exact_mod_cast (by nlinarith : L < (L / d + 1) * d)
          have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
          linarith [(div_lt_iff₀ hd_r).mpr hq]
        have h2 : ((L / d : ℕ) : ℝ) ≤ (L : ℝ) / (d : ℝ) := by
          have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
          rw [le_div_iff₀ hd_r]
          exact_mod_cast Nat.div_mul_le_self L d
        have hlb_r : ((L / d : ℕ) : ℝ) ≤
            (((𝒪          A (A + L)).filter (fun n : ℕ => (n : ZMod d) = r)).card : ℝ) := by
          exact_mod_cast hlb
        have hub_r : (((𝒪          A (A + L)).filter (fun n : ℕ => (n : ZMod d) = r)).card : ℝ) ≤
            (L / d : ℕ) + 1 := by
          exact_mod_cast hub
        rw [abs_le]
        constructor <;> linarith
    _ = (ω (K + 1) d : ℝ) := by
        rw [𝓣               , card_polyRoots hc hc_le hd, nsmul_eq_mul, mul_one]

/- Block 2C: Selberg sieve weights, diagonalization, and upper bound -/

noncomputable def lam (k1 P₀ R d : ℕ) : ℝ :=
  (𝒢                          d : ℝ) / G_val k1 P₀ R *
    ((d : ℝ) / ((ω k1 d : ℝ) * h_val k1 d)) *
    ∑ m ∈ (𝒬          1 (R / d)).filter (fun m => GoodMod P₀ m ∧ 𝒲           m d), (h_val k1 m)⁻¹

lemma lam_one {k1 P₀ R : ℕ} (hk1 : 1 ≤ k1) (hP0 : k1 ≤ P₀) (hR : 1 ≤ R) :
    lam k1 P₀ R 1 = 1 := by
  have hG : 0 < G_val k1 P₀ R := lt_of_lt_of_le zero_lt_one (G_val_ge_one hk1 hP0 hR)
  have hfilt : (𝒬          1 (R / 1)).filter (fun m => GoodMod P₀ m ∧ 𝒲           m 1) = S_R P₀ R := by
    ext m
    simp [S_R]
  rw [lam, hfilt, 𝕢                                   , ω_one, h_val_one]
  simp only [Int.cast_one, 𝓠           , mul_one, div_one]
  change (1 : ℝ) / G_val k1 P₀ R * G_val k1 P₀ R = 1
  field_simp

lemma gcd_mul_eq_left_of_dvd_of_coprime {r m d : ℕ} (hrd : r ∣ d) (hm : 𝒲           m d) :
    Nat.gcd (r * m) d = r := by
  apply Nat.dvd_antisymm
  · have hcop_md : 𝒲           (Nat.gcd (r * m) d) m :=
      (Nat.coprime_comm.mp hm).coprime_dvd_left (𝓶                 _ _)
    have hdvd_rm : Nat.gcd (r * m) d ∣ r * m := 𝓾                _ _
    exact hcop_md.dvd_of_dvd_mul_right hdvd_rm
  · exact 𝕾           (dvd_mul_right r m) hrd

lemma abs_lam_le_one {k1 P₀ R d : ℕ} (hk1 : 1 ≤ k1) (hP0 : k1 ≤ P₀) (hR : 1 ≤ R)
    (hd : d ∈ S_R P₀ R) : |lam k1 P₀ R d| ≤ 1 := by
  have hG : 0 < G_val k1 P₀ R := lt_of_lt_of_le zero_lt_one (G_val_ge_one hk1 hP0 hR)
  simp only [S_R, 𝒞                , 𝒩             ] at hd
  rcases hd with ⟨⟨hd1, hdR⟩, hd_good⟩
  set M_d := (𝒬          1 (R / d)).filter (fun m => GoodMod P₀ m ∧ 𝒲           m d)
  have hsum_inv := sum_inv_h_divisors hk1 hP0 hd_good
  have hprod_sum : ((d : ℝ) / ((ω k1 d : ℝ) * h_val k1 d)) * ∑ m ∈ M_d, (h_val k1 m)⁻¹ =
      ∑ rm ∈ d.divisors ×ˢ M_d, (h_val k1 (rm.1 * rm.2))⁻¹ := by
    rw [← hsum_inv, 𝔹                 , 𝔸                 ]
    refine 𝒥                rfl fun r hr => 𝒥                rfl fun m hm => ?_
    have hrd : r ∣ d := 𝓆                       hr
    have hr0 : r ≠ 0 := (𝔫                       hr).ne'
    simp only [M_d, 𝒞                , 𝒩             ] at hm
    have hm0 : m ≠ 0 := by omega
    have hcop : 𝒲           r m := (hm.2.2.coprime_dvd_right hrd).symm
    rw [h_val_mul_coprime hr0 hm0 hcop, mul_inv]
  have hle_G : ∑ rm ∈ d.divisors ×ˢ M_d, (h_val k1 (rm.1 * rm.2))⁻¹ ≤ G_val k1 P₀ R := by
    rw [G_val]
    have hinj : 𝔜         (fun rm : ℕ × ℕ => rm.1 * rm.2) ↑(d.divisors ×ˢ M_d) := by
      intro rm₁ hrm₁ rm₂ hrm₂ heq
      simp only [𝕝             , 𝓇                 , 𝓀               , M_d, 𝒞                ,
        𝒩             ] at hrm₁ hrm₂
      have hr1 : rm₁.1 = Nat.gcd (rm₁.1 * rm₁.2) d :=
        (gcd_mul_eq_left_of_dvd_of_coprime hrm₁.1.1 hrm₁.2.2.2).symm
      have hr2 : rm₂.1 = Nat.gcd (rm₂.1 * rm₂.2) d :=
        (gcd_mul_eq_left_of_dvd_of_coprime hrm₂.1.1 hrm₂.2.2.2).symm
      have hfst : rm₁.1 = rm₂.1 := by
        dsimp only at heq
        rw [hr1, hr2, heq]
      have hr1_pos : 0 < rm₁.1 := 𝔷                     hrm₁.1.1 (goodMod_pos hd_good)
      have heq' : rm₁.1 * rm₁.2 = rm₂.1 * rm₂.2 := heq
      have hsnd : rm₁.2 = rm₂.2 := mul_left_cancel₀ hr1_pos.ne' (hfst ▸ heq')
      exact Prod.ext hfst hsnd
    have himg : (d.divisors ×ˢ M_d).image (fun rm : ℕ × ℕ => rm.1 * rm.2) ⊆ S_R P₀ R := by
      intro x hx
      rw [𝓍               ] at hx
      rcases hx with ⟨rm, hrm, rfl⟩
      simp only [𝓇                 , 𝓀               , M_d, 𝒞                , 𝒩             ] at hrm
      rcases hrm with ⟨⟨hrd, _⟩, ⟨⟨hm1, hmR⟩, hm_good, hm_cop⟩⟩
      have hr0 : 0 < rm.1 := 𝔷                     hrd (goodMod_pos hd_good)
      have hrle : rm.1 ≤ d := 𝒾             (by omega) hrd
      have hrm_le : rm.1 * rm.2 ≤ R := (Nat.mul_le_mul hrle hmR).trans (𝔥              R d)
      have hrm_good : GoodMod P₀ (rm.1 * rm.2) :=
        goodMod_mul (goodMod_dvd hd_good hrd) hm_good (hm_cop.coprime_dvd_right hrd).symm
      simp only [S_R, 𝒞                , 𝒩             ]
      exact ⟨⟨𝔟           hr0 hm1, hrm_le⟩, hrm_good⟩
    calc
      ∑ rm ∈ d.divisors ×ˢ M_d, (h_val k1 (rm.1 * rm.2))⁻¹
        = ∑ x ∈ (d.divisors ×ˢ M_d).image (fun rm : ℕ × ℕ => rm.1 * rm.2), (h_val k1 x)⁻¹ :=
            (𝓷                (f := fun x => (h_val k1 x)⁻¹) (g := fun rm : ℕ × ℕ => rm.1 * rm.2)
              hinj).symm
      _ ≤ ∑ x ∈ S_R P₀ R, (h_val k1 x)⁻¹ :=
            𝒹                                     himg fun n hn _ => by
              simp only [S_R, 𝒞                ] at hn
              exact inv_nonneg.mpr (le_of_lt (h_val_pos hk1 hP0 hn.2))
  have hprod_nonneg : 0 ≤ ((d : ℝ) / ((ω k1 d : ℝ) * h_val k1 d)) * ∑ m ∈ M_d, (h_val k1 m)⁻¹ := by
    rw [hprod_sum]
    refine 𝓊                 fun rm hrm => ?_
    simp only [𝓇                 , M_d, 𝒞                ] at hrm
    have hr_good := goodMod_dvd hd_good (𝓆                       hrm.1)
    have hcop := (hrm.2.2.2.coprime_dvd_right (𝓆                       hrm.1)).symm
    exact inv_nonneg.mpr (le_of_lt (h_val_pos hk1 hP0 (goodMod_mul hr_good hrm.2.2.1 hcop)))
  rw [lam, mul_assoc ((𝒢                          d : ℝ) / G_val k1 P₀ R),
    abs_mul, abs_div, abs_of_pos hG, abs_of_nonneg hprod_nonneg]
  have hmu : |(𝒢                          d : ℝ)| ≤ 1 := by
    have : |𝒢                          d| ≤ 1 := 𝕦                                    
    exact_mod_cast this
  calc
    |(𝒢                          d : ℝ)| / G_val k1 P₀ R *
        (((d : ℝ) / ((ω k1 d : ℝ) * h_val k1 d)) * ∑ m ∈ M_d, (h_val k1 m)⁻¹)
      ≤ 1 / G_val k1 P₀ R * G_val k1 P₀ R := by
        refine mul_le_mul (div_le_div_of_nonneg_right hmu hG.le) (hprod_sum ▸ hle_G) hprod_nonneg
          (div_nonneg zero_le_one hG.le)
    _ = 1 := by field_simp

lemma sum_moebius_divisors_eq_ite {n : ℕ} (_hn : 0 < n) :
    ∑ r ∈ n.divisors, (𝒢                          r : ℝ) = if n = 1 then 1 else 0 := by
  have hZ : ∑ r ∈ n.divisors, 𝒢                          r = if n = 1 then 1 else 0 := by
    have hmul := 𝕤.mp                          𝕡                                       n
    rw [𝕥                                    , 𝕟                           ] at hmul
    exact hmul
  have hcast : (∑ r ∈ n.divisors, (𝒢                          r : ℝ)) =
      ((∑ r ∈ n.divisors, 𝒢                          r : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hZ]
  split_ifs <;> simp

lemma selberg_linear_form {k1 P₀ R k : ℕ} (hk1 : 1 ≤ k1) (hP0 : k1 ≤ P₀) (hR : 1 ≤ R)
    (hk : k ∈ S_R P₀ R) :
    ∑ d ∈ (S_R P₀ R).filter (fun d => k ∣ d), ((ω k1 d : ℝ) / (d : ℝ)) * lam k1 P₀ R d =
      (𝒢                          k : ℝ) / (h_val k1 k * G_val k1 P₀ R) := by
  have hG : 0 < G_val k1 P₀ R := lt_of_lt_of_le zero_lt_one (G_val_ge_one hk1 hP0 hR)
  simp only [S_R, 𝒞                , 𝒩             ] at hk
  rcases hk with ⟨⟨hk1_pos, hkR⟩, hk_good⟩
  have hhk : 0 < h_val k1 k := h_val_pos hk1 hP0 hk_good
  set M_k := (𝒬          1 (R / k)).filter (fun r => GoodMod P₀ r ∧ 𝒲           r k)
  have hbij_d : ∑ d ∈ (S_R P₀ R).filter (fun d => k ∣ d), ((ω k1 d : ℝ) / (d : ℝ)) * lam k1 P₀ R d =
      ∑ r ∈ M_k, ((ω k1 (k * r) : ℝ) / (k * r : ℝ)) * lam k1 P₀ R (k * r) := by
    refine 𝕛              (fun d _ => d / k) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [𝒞                , S_R, 𝒩             ] at hd
      rcases hd with ⟨⟨⟨hd1, hdR⟩, hd_good⟩, hkd⟩
      have hr0 : 0 < d / k := 𝕂           (𝒾             hd1 hkd) hk1_pos
      have hr_le : d / k ≤ R / k := 𝕃                    hdR
      have hr_good : GoodMod P₀ (d / k) := goodMod_dvd hd_good (𝓖                  hkd)
      have hcop : 𝒲           (d / k) k := by
        have hkm : k * (d / k) = d := 𝓅                   hkd
        have := 𝓈.mp                      (hkm ▸ hd_good.1)
        exact this.1.symm
      simp only [M_k, 𝒞                , 𝒩             ]
      exact ⟨⟨hr0, hr_le⟩, hr_good, hcop⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [𝒞                ] at hd₁ hd₂
      rw [← 𝓅                   hd₁.2, ← 𝓅                   hd₂.2, heq]
    · intro r hr
      simp only [M_k, 𝒞                , 𝒩             ] at hr
      rcases hr with ⟨⟨hr1, hr_le⟩, hr_good, hr_cop⟩
      refine ⟨k * r, ?_, Nat.mul_div_cancel_left r hk1_pos⟩
      simp only [𝒞                , S_R, 𝒩             ]
      refine ⟨⟨⟨𝔟           hk1_pos hr1, ?_⟩, goodMod_mul hk_good hr_good hr_cop.symm⟩, dvd_mul_right k r⟩
      calc
        k * r ≤ k * (R / k) := 𝕐                   k hr_le
        _ ≤ R := 𝔥              R k
    · intro d hd
      simp only [𝒞                ] at hd
      have hdk : k * (d / k) = d := 𝓅                   hd.2
      conv_lhs => rw [← hdk]
      rw [𝔱           ]
  rw [hbij_d]
  have hterm : ∀ r ∈ M_k, ((ω k1 (k * r) : ℝ) / (k * r : ℝ)) * lam k1 P₀ R (k * r) =
      ((𝒢                          k : ℝ) / (h_val k1 k * G_val k1 P₀ R)) *
        ((𝒢                          r : ℝ) * (h_val k1 r)⁻¹ *
          ∑ m ∈ (𝒬          1 ((R / k) / r)).filter (fun m => GoodMod P₀ m ∧ 𝒲           m (k * r)),
            (h_val k1 m)⁻¹) := by
    intro r hr
    simp only [M_k, 𝒞                , 𝒩             ] at hr
    rcases hr with ⟨⟨hr1, _⟩, hr_good, hr_cop⟩
    have hkr_good := goodMod_mul hk_good hr_good hr_cop.symm
    have hω_pos : (0 : ℝ) < (ω k1 (k * r) : ℝ) := by
      simp only [ω]; positivity
    have hkr_pos : (0 : ℝ) < ((k * r : ℕ) : ℝ) := by exact_mod_cast 𝔟           hk1_pos hr1
    have hh_pos : 0 < h_val k1 (k * r) := h_val_pos hk1 hP0 hkr_good
    have hmu : 𝒢                          (k * r) =
        𝒢                          k * 𝒢                          r :=
      𝕣.map_mul_of_coprime                                           hr_cop.symm
    have hh_mul : h_val k1 (k * r) = h_val k1 k * h_val k1 r :=
      h_val_mul_coprime hk_good.1.ne_zero hr_good.1.ne_zero hr_cop.symm
    rw [lam]
    conv_rhs => rw [Nat.div_div_eq_div_mul]
    push_cast [hmu, hh_mul]
    have hk_ne : ((k * r : ℕ) : ℝ) ≠ 0 := hkr_pos.ne'
    have hω_ne : (ω k1 (k * r) : ℝ) ≠ 0 := hω_pos.ne'
    have hhk_ne : h_val k1 k ≠ 0 := hhk.ne'
    have hhr_ne : h_val k1 r ≠ 0 := (h_val_pos hk1 hP0 hr_good).ne'
    have hG_ne : G_val k1 P₀ R ≠ 0 := hG.ne'
    field_simp
  rw [𝒥                rfl hterm, ← 𝒸             ]
  have hdouble : ∑ r ∈ M_k, ((𝒢                          r : ℝ) * (h_val k1 r)⁻¹ *
        ∑ m ∈ (𝒬          1 ((R / k) / r)).filter (fun m => GoodMod P₀ m ∧ 𝒲           m (k * r)),
          (h_val k1 m)⁻¹) =
      ∑ n ∈ M_k, (h_val k1 n)⁻¹ * ∑ r ∈ n.divisors, (𝒢                          r : ℝ) := by
    have hL : ∑ r ∈ M_k, ((𝒢                          r : ℝ) * (h_val k1 r)⁻¹ *
          ∑ m ∈ (𝒬          1 ((R / k) / r)).filter (fun m => GoodMod P₀ m ∧ 𝒲           m (k * r)),
            (h_val k1 m)⁻¹) =
        ∑ r ∈ M_k, ∑ m ∈ (𝒬          1 ((R / k) / r)).filter (fun m => GoodMod P₀ m ∧ 𝒲           m (k * r)),
          (𝒢                          r : ℝ) * (h_val k1 (r * m))⁻¹ := by
      refine 𝒥                rfl fun r hr => ?_
      rw [𝒸             ]
      refine 𝒥                rfl fun m hm => ?_
      simp only [M_k, 𝒞                , 𝒩             ] at hr hm
      have hcop_rm : 𝒲           r m := hm.2.2.coprime_dvd_right (dvd_mul_left r k) |>.symm
      rw [h_val_mul_coprime hr.2.1.1.ne_zero hm.2.1.1.ne_zero hcop_rm, mul_inv]
      ring
    have hR_sum : ∑ n ∈ M_k, (h_val k1 n)⁻¹ * ∑ r ∈ n.divisors, (𝒢                          r : ℝ) =
        ∑ n ∈ M_k, ∑ r ∈ n.divisors, (𝒢                          r : ℝ) * (h_val k1 n)⁻¹ := by
      refine 𝒥                rfl fun n _ => ?_
      rw [𝒸             ]
      refine 𝒥                rfl fun r _ => mul_comm _ _
    rw [hL, hR_sum, 𝕄                , 𝕄                ]
    refine 𝕛              (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [𝓸               , M_k, 𝒞                , 𝒩             ] at hp ⊢
      rcases hp with ⟨⟨⟨hr1, _⟩, hr_good, hr_cop⟩, ⟨⟨hm1, hm_le⟩, hm_good, hm_cop⟩⟩
      have hcop_rm : 𝒲           p.1 p.2 := hm_cop.coprime_dvd_right (dvd_mul_left p.1 k) |>.symm
      have hle : p.1 * p.2 ≤ R / k := (𝕐                   p.1 hm_le).trans (𝔥              (R / k) p.1)
      have hn_good := goodMod_mul hr_good hm_good hcop_rm
      have hcop_nk : 𝒲           (p.1 * p.2) k := hr_cop.mul_left (hm_cop.coprime_dvd_right (dvd_mul_right k p.1))
      refine ⟨⟨⟨𝔟           hr1 hm1, hle⟩, hn_good, hcop_nk⟩, ?_⟩
      exact 𝓀.mpr                ⟨dvd_mul_right p.1 p.2, hn_good.1.ne_zero⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨r₁, m₁⟩
      rcases p₂ with ⟨r₂, m₂⟩
      simp only [𝓸               , M_k, 𝒞                , 𝒩             ] at hp₁ hp₂
      have hfst : r₁ * m₁ = r₂ * m₂ := congr_arg Sigma.fst heq
      have hsnd : r₁ = r₂ := by simpa using congr_arg Sigma.snd heq
      have hr1 : r₁ ≠ 0 := by omega
      have hm : m₁ = m₂ := mul_left_cancel₀ hr1 (hsnd ▸ hfst)
      subst hsnd hm
      rfl
    · intro q hq
      rcases q with ⟨n, r⟩
      simp only [𝓸               , M_k, 𝒞                , 𝒩             , 𝓀               ] at hq
      rcases hq with ⟨⟨⟨hn1, hn_le⟩, hn_good, hn_cop⟩, ⟨hrn, _⟩⟩
      have hr_pos : 0 < r := 𝔫                       (𝓀.mpr                ⟨hrn, hn_good.1.ne_zero⟩)
      have hr_le : r ≤ R / k := (𝒾             hn1 hrn).trans hn_le
      have hm_eq : r * (n / r) = n := 𝓅                   hrn
      have hm_pos : 0 < n / r := 𝕂           (𝒾             hn1 hrn) hr_pos
      have hm_le : n / r ≤ (R / k) / r := 𝕃                    hn_le
      have hr_good : GoodMod P₀ r := goodMod_dvd hn_good hrn
      have hm_good : GoodMod P₀ (n / r) := goodMod_dvd hn_good (𝓖                  hrn)
      have hcop_rk : 𝒲           r k := hn_cop.coprime_dvd_left hrn
      have hcop_mk : 𝒲           (n / r) k := hn_cop.coprime_dvd_left (𝓖                  hrn)
      have hcop_rm : 𝒲           r (n / r) := (𝓈.mp                      (hm_eq.symm ▸ hn_good.1)).1
      refine ⟨⟨r, n / r⟩, ?_, ?_⟩
      · simp only [𝓸               , M_k, 𝒞                , 𝒩             ]
        exact ⟨⟨⟨hr_pos, hr_le⟩, hr_good, hcop_rk⟩, ⟨⟨hm_pos, hm_le⟩, hm_good, hcop_mk.mul_right hcop_rm.symm⟩⟩
      · simp only [Sigma.mk.inj_iff]
        exact ⟨hm_eq, HEq.rfl⟩
    · intro p _; rfl
  have hsum1 : ∑ n ∈ M_k, (h_val k1 n)⁻¹ * ∑ r ∈ n.divisors, (𝒢                          r : ℝ) = 1 := by
    have h1_mem : 1 ∈ M_k := by
      simp only [M_k, 𝒞                , 𝒩             ]
      exact ⟨⟨le_rfl, 𝕂           hkR hk1_pos⟩, goodMod_one P₀, Nat.coprime_one_left k⟩
    rw [𝔭                    1]
    · simp [h_val_one]
    · intro n hn hn1
      simp only [M_k, 𝒞                , 𝒩             ] at hn
      rw [sum_moebius_divisors_eq_ite hn.1.1, if_neg hn1, mul_zero]
    · intro h; exact absurd h1_mem h
  rw [hdouble, hsum1, mul_one]

lemma ω_lcm_mul_gcd {k1 P₀ a b : ℕ} (ha : GoodMod P₀ a) (hb : GoodMod P₀ b) :
    ω k1 (Nat.lcm a b) * ω k1 (Nat.gcd a b) = ω k1 a * ω k1 b := by
  simp only [ω, ← pow_add]
  congr 1
  have hlcm_pf : (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
    ext p
    simp only [𝒦                   , 𝓃               ]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      have h1 : p ∣ a * b := hdvd.trans (𝔡               a b)
      rcases hp.dvd_mul.mp h1 with hpa | hpb
      · exact Or.inl ⟨hp, hpa, ha.1.ne_zero⟩
      · exact Or.inr ⟨hp, hpb, hb.1.ne_zero⟩
    · rintro (⟨hp, hpa, _⟩ | ⟨hp, hpb, _⟩)
      · exact ⟨hp, hpa.trans (Nat.dvd_lcm_left a b), 𝔄               ha.1.ne_zero hb.1.ne_zero⟩
      · exact ⟨hp, hpb.trans (Nat.dvd_lcm_right a b), 𝔄               ha.1.ne_zero hb.1.ne_zero⟩
  have hgcd_pf : (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
    ext p
    simp only [𝒦                   , Đ               ]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨⟨hp, hdvd.trans (𝓾                a b), ha.1.ne_zero⟩,
             ⟨hp, hdvd.trans (𝓶                 a b), hb.1.ne_zero⟩⟩
    · rintro ⟨⟨hp, hpa, _⟩, ⟨_, hpb, _⟩⟩
      exact ⟨hp, 𝕾           hpa hpb, (Nat.gcd_ne_zero_left ha.1.ne_zero)⟩
  rw [hlcm_pf, hgcd_pf, ě                               ]

lemma selberg_main_identity {k1 P₀ R : ℕ} (hk1 : 1 ≤ k1) (hP0 : k1 ≤ P₀) (hR : 1 ≤ R) :
    ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
      lam k1 P₀ R d₁ * lam k1 P₀ R d₂ * ((ω k1 (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) =
      (G_val k1 P₀ R)⁻¹ := by
  have hG : 0 < G_val k1 P₀ R := lt_of_lt_of_le zero_lt_one (G_val_ge_one hk1 hP0 hR)
  have hterm : ∀ d₁ ∈ S_R P₀ R, ∀ d₂ ∈ S_R P₀ R,
      lam k1 P₀ R d₁ * lam k1 P₀ R d₂ * ((ω k1 (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) =
      ∑ k ∈ S_R P₀ R, if k ∣ d₁ ∧ k ∣ d₂ then
        h_val k1 k * (((ω k1 d₁ : ℝ) / (d₁ : ℝ)) * lam k1 P₀ R d₁) *
          (((ω k1 d₂ : ℝ) / (d₂ : ℝ)) * lam k1 P₀ R d₂) else 0 := by
    intro d₁ hd₁ d₂ hd₂
    simp only [S_R, 𝒞                , 𝒩             ] at hd₁ hd₂
    rcases hd₁ with ⟨⟨hd1_pos, hd1_le⟩, hd1_good⟩
    rcases hd₂ with ⟨⟨hd2_pos, _⟩, hd2_good⟩
    set g := Nat.gcd d₁ d₂
    have hg_good : GoodMod P₀ g := goodMod_dvd hd1_good (𝓾                d₁ d₂)
    have hmul_lcm : (Nat.lcm d₁ d₂ : ℝ) * (g : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
      exact_mod_cast Nat.lcm_mul_gcd d₁ d₂
    have hω_lcm : (ω k1 (Nat.lcm d₁ d₂) : ℝ) * (ω k1 g : ℝ) = (ω k1 d₁ : ℝ) * (ω k1 d₂ : ℝ) := by
      exact_mod_cast ω_lcm_mul_gcd hd1_good hd2_good
    have hlcm_ne : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 := by
      exact_mod_cast 𝔄               hd1_good.1.ne_zero hd2_good.1.ne_zero
    have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (goodMod_pos hg_good).ne'
    have hωg_ne : (ω k1 g : ℝ) ≠ 0 := by simp only [ω]; positivity
    have hd1_ne : (d₁ : ℝ) ≠ 0 := by exact_mod_cast hd1_good.1.ne_zero
    have hd2_ne : (d₂ : ℝ) ≠ 0 := by exact_mod_cast hd2_good.1.ne_zero
    have hratio : (ω k1 (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ) =
        ((ω k1 d₁ : ℝ) / (d₁ : ℝ)) * ((ω k1 d₂ : ℝ) / (d₂ : ℝ)) * ∑ k ∈ g.divisors, h_val k1 k := by
      rw [sum_h_divisors hk1 hg_good]
      have hlcm_eq : (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) / (g : ℝ) := by
        field_simp [hg_ne]
        linarith
      have hω_eq : (ω k1 (Nat.lcm d₁ d₂) : ℝ) = (ω k1 d₁ : ℝ) * (ω k1 d₂ : ℝ) / (ω k1 g : ℝ) := by
        field_simp [hωg_ne]
        linarith
      rw [hlcm_eq, hω_eq]
      field_simp
    rw [hratio]
    have hsub : g.divisors ⊆ S_R P₀ R := by
      intro k hk
      simp only [𝓀               ] at hk
      have hkd1 : k ∣ d₁ := hk.1.trans (𝓾                d₁ d₂)
      have hk_good := goodMod_dvd hd1_good hkd1
      have hk_pos := goodMod_pos hk_good
      have hk_le : k ≤ R := (𝒾             hd1_pos hkd1).trans hd1_le
      simp only [S_R, 𝒞                , 𝒩             ]
      exact ⟨⟨hk_pos, hk_le⟩, hk_good⟩
    have hdiv_sum : ∑ k ∈ g.divisors, h_val k1 k =
        ∑ k ∈ S_R P₀ R, if k ∣ d₁ ∧ k ∣ d₂ then h_val k1 k else 0 := by
      rw [← 𝕆                ]
      refine 𝒥                ?_ (fun _ _ => rfl)
      ext k
      simp only [𝒞                , 𝓀               ]
      constructor
      · intro ⟨hkd, _⟩
        exact ⟨hsub (𝓀.mpr                ⟨hkd, hg_good.1.ne_zero⟩), 𝕭.mp               hkd⟩
      · intro ⟨_, hk12⟩
        exact ⟨𝕭.mpr               hk12, hg_good.1.ne_zero⟩
    rw [hdiv_sum, 𝒸             , 𝒸             ]
    refine 𝒥                rfl fun k _ => ?_
    split_ifs <;> ring
  calc
    ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
        lam k1 P₀ R d₁ * lam k1 P₀ R d₂ * ((ω k1 (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))
      = ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R, ∑ k ∈ S_R P₀ R,
          if k ∣ d₁ ∧ k ∣ d₂ then
            h_val k1 k * (((ω k1 d₁ : ℝ) / (d₁ : ℝ)) * lam k1 P₀ R d₁) *
              (((ω k1 d₂ : ℝ) / (d₂ : ℝ)) * lam k1 P₀ R d₂) else 0 :=
        𝒥                rfl fun d₁ hd1 => 𝒥                rfl fun d₂ hd2 => hterm d₁ hd1 d₂ hd2
    _ = ∑ k ∈ S_R P₀ R, h_val k1 k *
          (∑ d ∈ (S_R P₀ R).filter (fun d => k ∣ d), ((ω k1 d : ℝ) / (d : ℝ)) * lam k1 P₀ R d) ^ 2 := by
        have hswap1 : ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R, ∑ k ∈ S_R P₀ R,
              (if k ∣ d₁ ∧ k ∣ d₂ then
                h_val k1 k * (((ω k1 d₁ : ℝ) / (d₁ : ℝ)) * lam k1 P₀ R d₁) *
                  (((ω k1 d₂ : ℝ) / (d₂ : ℝ)) * lam k1 P₀ R d₂) else 0) =
            ∑ k ∈ S_R P₀ R, ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
              if k ∣ d₁ ∧ k ∣ d₂ then
                h_val k1 k * (((ω k1 d₁ : ℝ) / (d₁ : ℝ)) * lam k1 P₀ R d₁) *
                  (((ω k1 d₂ : ℝ) / (d₂ : ℝ)) * lam k1 P₀ R d₂) else 0 := by
          trans ∑ d₁ ∈ S_R P₀ R, ∑ k ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
              if k ∣ d₁ ∧ k ∣ d₂ then
                h_val k1 k * (((ω k1 d₁ : ℝ) / (d₁ : ℝ)) * lam k1 P₀ R d₁) *
                  (((ω k1 d₂ : ℝ) / (d₂ : ℝ)) * lam k1 P₀ R d₂) else 0
          · refine 𝒥                rfl fun d₁ _ => 𝓿              
          · exact 𝓿              
        rw [hswap1]
        refine 𝒥                rfl fun k _ => ?_
        rw [sq, 𝕆                , 𝕚             , 𝒸             ]
        refine 𝒥                rfl fun d₁ _ => ?_
        rw [𝒸             , 𝒸             ]
        refine 𝒥                rfl fun d₂ _ => ?_
        by_cases h1 : k ∣ d₁ <;> by_cases h2 : k ∣ d₂ <;> (simp [h1, h2]; try ring)
    _ = ∑ k ∈ S_R P₀ R, h_val k1 k * ((𝒢                          k : ℝ) / (h_val k1 k * G_val k1 P₀ R)) ^ 2 := by
        refine 𝒥                rfl fun k hk => ?_
        rw [selberg_linear_form hk1 hP0 hR hk]
    _ = ∑ k ∈ S_R P₀ R, (G_val k1 P₀ R)⁻¹ ^ 2 * (h_val k1 k)⁻¹ := by
        refine 𝒥                rfl fun k hk => ?_
        simp only [S_R, 𝒞                ] at hk
        have hhk : h_val k1 k ≠ 0 := (h_val_pos hk1 hP0 hk.2).ne'
        have hmu2 : (𝒢                          k : ℝ) ^ 2 = 1 := by
          have := 𝕠                                                  hk.2.1
          exact_mod_cast this
        rw [div_pow, mul_pow, hmu2]
        field_simp
    _ = (G_val k1 P₀ R)⁻¹ := by
        rw [← 𝒸             , ← G_val, sq]
        field_simp [hG.ne']

lemma selberg_prime_tuple_upper {K P₀ R x : ℕ} {c : Fin (K + 1) → ℕ}
    (hc : StrictMono c) (hc_le : ∀ j, c j ≤ P₀) (hP0 : (K + 1) ^ 4 ≤ P₀) (hR : 1 ≤ R) :
    (((𝒬          0 x).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime)).card : ℝ) ≤
      (P₀ + R + 1 : ℝ) + (x : ℝ) / G_val (K + 1) P₀ R +
        ((R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
  have hk1 : 1 ≤ K + 1 := 𝕴            K
  have hP0_ge : K + 1 ≤ P₀ := le_trans (𝕬               (by decide) _) hP0
  have hG_pos : 0 < G_val (K + 1) P₀ R := lt_of_lt_of_le zero_lt_one (G_val_ge_one hk1 hP0_ge hR)
  rcases le_or_gt x (P₀ + R) with hx_le | hx_gt
  · have hsub : (𝒬          0 x).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime) ⊆ 𝒬          0 x :=
      𝒴                    _ _
    have hcard : ((𝒬          0 x).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime)).card ≤ P₀ + R + 1 := by
      calc
        ((𝒬          0 x).filter _).card ≤ (𝒬          0 x).card := 𝓩                   hsub
        _ = x + 1 := by simp
        _ ≤ P₀ + R + 1 := by omega
    have h1 : (((𝒬          0 x).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime)).card : ℝ) ≤
        (P₀ + R + 1 : ℝ) := by exact_mod_cast hcard
    have h2 : 0 ≤ (x : ℝ) / G_val (K + 1) P₀ R := div_nonneg (𝒰               x) hG_pos.le
    have h3 : 0 ≤ ((R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := sq_nonneg _
    linarith
  · set A := P₀ + R + 1
    set L := x + 1 - A
    have hsplit : 𝒬          0 x = 𝒬          0 (P₀ + R) ∪ 𝒪          A (A + L) := by
      ext n
      simp only [𝒩             , 𝓃               , 𝒽             ]
      omega
    have hdisj : Disjoint (𝒬          0 (P₀ + R)) (𝒪          A (A + L)) := by
      rw [𝔇                   ]
      intro n hn1 hn2
      simp only [𝒩             , 𝒽             ] at hn1 hn2
      omega
    have hcard_split :
        (((𝒬          0 x).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime)).card : ℝ) ≤
        (P₀ + R + 1 : ℝ) +
          (((𝒪          A (A + L)).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime)).card : ℝ) := by
      rw [hsplit, 𝔊                  ,
        𝓦                             (hdisj.mono (𝒴                    _ _) (𝒴                    _ _))]
      have hfst : ((𝒬          0 (P₀ + R)).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime)).card ≤
          P₀ + R + 1 := by
        calc
          _ ≤ (𝒬          0 (P₀ + R)).card := 𝓩                   (𝒴                    _ _)
          _ = P₀ + R + 1 := by simp
      push_cast
      linarith [show (((𝒬          0 (P₀ + R)).filter _).card : ℝ) ≤ (P₀ + R + 1 : ℝ) from by exact_mod_cast hfst]
    have hquad : (((𝒪          A (A + L)).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime)).card : ℝ) ≤
        ∑ n ∈ 𝒪          A (A + L),
          (∑ d ∈ S_R P₀ R, if d ∣ polyProd c n then lam (K + 1) P₀ R d else 0) ^ 2 := by
      calc
        (((𝒪          A (A + L)).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime)).card : ℝ)
          = ∑ n ∈ (𝒪          A (A + L)).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime), (1 : ℝ) := by
              simp
        _ ≤ ∑ n ∈ (𝒪          A (A + L)).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime),
              (∑ d ∈ S_R P₀ R, if d ∣ polyProd c n then lam (K + 1) P₀ R d else 0) ^ 2 := by
            refine 𝒻                 fun n hn => ?_
            simp only [𝒞                , 𝒽             ] at hn
            have honly1 : ∀ d ∈ S_R P₀ R, d ∣ polyProd c n → d = 1 := by
              intro d hd hdvd
              simp only [S_R, 𝒞                , 𝒩             ] at hd
              by_contra hd1
              obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
              have hp_dvd_prod : p ∣ ∏ j : Fin (K + 1), (n - c j) := hpd.trans hdvd
              obtain ⟨j, _, hp_dvd_j⟩ := (hp.prime.dvd_finsetProd_iff _).mp hp_dvd_prod
              have hj_prime : (n - c j).Prime := hn.2 j
              have hp_eq : p = n - c j := ((hj_prime.dvd_iff_eq hp.ne_one).mp hp_dvd_j).symm
              have hp_le_d : p ≤ d := 𝒾             hd.1.1 hpd
              have hnj : R + 1 ≤ n - c j := by
                have := hc_le j
                omega
              omega
            have hsum1 : ∑ d ∈ S_R P₀ R, (if d ∣ polyProd c n then lam (K + 1) P₀ R d else 0) = 1 := by
              have h1_mem : 1 ∈ S_R P₀ R := by
                simp only [S_R, 𝒞                , 𝒩             ]
                exact ⟨⟨le_rfl, hR⟩, goodMod_one P₀⟩
              rw [𝔭                    1]
              · simp [lam_one hk1 hP0_ge hR]
              · intro d hd hd1
                split_ifs with hdvd
                · exact absurd (honly1 d hd hdvd) hd1
                · rfl
              · intro h; exact absurd h1_mem h
            rw [hsum1, one_pow]
        _ ≤ ∑ n ∈ 𝒪          A (A + L),
              (∑ d ∈ S_R P₀ R, if d ∣ polyProd c n then lam (K + 1) P₀ R d else 0) ^ 2 := by
            refine 𝒹                                     (𝒴                    _ _) fun _ _ _ => sq_nonneg _
    have hexpand : ∑ n ∈ 𝒪          A (A + L),
          (∑ d ∈ S_R P₀ R, if d ∣ polyProd c n then lam (K + 1) P₀ R d else 0) ^ 2 =
        ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
          lam (K + 1) P₀ R d₁ * lam (K + 1) P₀ R d₂ *
            (((𝒪          A (A + L)).filter (fun n => Nat.lcm d₁ d₂ ∣ polyProd c n)).card : ℝ) := by
      have hsq : ∀ n ∈ 𝒪          A (A + L),
          (∑ d ∈ S_R P₀ R, if d ∣ polyProd c n then lam (K + 1) P₀ R d else 0) ^ 2 =
          ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
            if Nat.lcm d₁ d₂ ∣ polyProd c n then lam (K + 1) P₀ R d₁ * lam (K + 1) P₀ R d₂ else 0 := by
        intro n _
        rw [sq, 𝕚             ]
        refine 𝒥                rfl fun d₁ _ => ?_
        rw [𝒸             ]
        refine 𝒥                rfl fun d₂ _ => ?_
        have hlcm : Nat.lcm d₁ d₂ ∣ polyProd c n ↔ d₁ ∣ polyProd c n ∧ d₂ ∣ polyProd c n :=
          Nat.lcm_dvd_iff
        by_cases h1 : d₁ ∣ polyProd c n <;> by_cases h2 : d₂ ∣ polyProd c n <;> simp [hlcm, h1, h2]
      rw [𝒥                rfl hsq, 𝓿              ]
      refine 𝒥                rfl fun d₁ _ => ?_
      rw [𝓿              ]
      refine 𝒥                rfl fun d₂ _ => ?_
      rw [Ă             , ą                    , add_zero, 𝓣               , nsmul_eq_mul, mul_comm]
    have hcount_bound : ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
          lam (K + 1) P₀ R d₁ * lam (K + 1) P₀ R d₂ *
            (((𝒪          A (A + L)).filter (fun n => Nat.lcm d₁ d₂ ∣ polyProd c n)).card : ℝ) ≤
        (L : ℝ) / G_val (K + 1) P₀ R + ((R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
      set M_main := ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
        lam (K + 1) P₀ R d₁ * lam (K + 1) P₀ R d₂ *
          (((ω (K + 1) (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) * (L : ℝ))
      have hmain : M_main = (L : ℝ) / G_val (K + 1) P₀ R := by
        have hpull : M_main = (L : ℝ) * ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
            lam (K + 1) P₀ R d₁ * lam (K + 1) P₀ R d₂ *
              ((ω (K + 1) (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) := by
          rw [𝒸             ]
          refine 𝒥                rfl fun d₁ _ => ?_
          rw [𝒸             ]
          refine 𝒥                rfl fun d₂ _ => by ring
        rw [hpull, selberg_main_identity hk1 hP0_ge hR, div_eq_mul_inv]
      have herr : ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
            lam (K + 1) P₀ R d₁ * lam (K + 1) P₀ R d₂ *
              ((((𝒪          A (A + L)).filter (fun n => Nat.lcm d₁ d₂ ∣ polyProd c n)).card : ℝ) -
                ((ω (K + 1) (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) * (L : ℝ)) ≤
          ((R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
        calc
          _ ≤ ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
                |lam (K + 1) P₀ R d₁| * |lam (K + 1) P₀ R d₂| *
                  |(((𝒪          A (A + L)).filter (fun n => Nat.lcm d₁ d₂ ∣ polyProd c n)).card : ℝ) -
                    ((ω (K + 1) (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) * (L : ℝ)| := by
              refine 𝒻                 fun d₁ _ => 𝒻                 fun d₂ _ => ?_
              refine (le_abs_self _).trans ?_
              rw [abs_mul, abs_mul]
          _ ≤ ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
                1 * 1 * ((R : ℝ) ^ ((1 : ℝ) / 4) * (R : ℝ) ^ ((1 : ℝ) / 4)) := by
              refine 𝒻                 fun d₁ hd₁ => 𝒻                 fun d₂ hd₂ => ?_
              simp only [S_R, 𝒞                , 𝒩             ] at hd₁ hd₂
              have hl1 := abs_lam_le_one hk1 hP0_ge hR (𝒞.mpr                 ⟨𝒩.mpr              hd₁.1, hd₁.2⟩)
              have hl2 := abs_lam_le_one hk1 hP0_ge hR (𝒞.mpr                 ⟨𝒩.mpr              hd₂.1, hd₂.2⟩)
              have hlcm := goodMod_lcm hd₁.2 hd₂.2
              have hcnt := count_polyProd_dvd hc hc_le (by omega : P₀ ≤ A) hlcm (L := L)
              have hω1 : (ω (K + 1) d₁ : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 4) := by
                refine (ω_real_le_rpow hP0 hd₁.2).trans ?_
                exact 𝓚                 (𝒰               _) (by exact_mod_cast hd₁.1.2) (by norm_num)
              have hω2 : (ω (K + 1) d₂ : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 4) := by
                refine (ω_real_le_rpow hP0 hd₂.2).trans ?_
                exact 𝓚                 (𝒰               _) (by exact_mod_cast hd₂.1.2) (by norm_num)
              have hω_lcm : (ω (K + 1) (Nat.lcm d₁ d₂) : ℝ) ≤
                  (R : ℝ) ^ ((1 : ℝ) / 4) * (R : ℝ) ^ ((1 : ℝ) / 4) := by
                calc
                  (ω (K + 1) (Nat.lcm d₁ d₂) : ℝ) ≤ (ω (K + 1) d₁ : ℝ) * (ω (K + 1) d₂ : ℝ) := by
                    exact_mod_cast ω_lcm_le_mul hk1 hd₁.2 hd₂.2
                  _ ≤ (R : ℝ) ^ ((1 : ℝ) / 4) * (R : ℝ) ^ ((1 : ℝ) / 4) :=
                    mul_le_mul hω1 hω2 (𝒰               _) (𝔘                (𝒰               _) _)
              have hprod_le : |lam (K + 1) P₀ R d₁| * |lam (K + 1) P₀ R d₂| ≤ 1 * 1 :=
                mul_le_mul hl1 hl2 (abs_nonneg _) zero_le_one
              exact mul_le_mul hprod_le (hcnt.trans hω_lcm) (abs_nonneg _) (by positivity)
          _ ≤ ((R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
              have hcard_SR : ((S_R P₀ R).card : ℝ) ≤ (R : ℝ) := by
                have hsub_SR : S_R P₀ R ⊆ 𝒬          1 R := 𝒴                    _ _
                have hle := 𝓩                   hsub_SR
                simp only [Nat.card_Icc, add_tsub_cancel_right] at hle
                exact_mod_cast hle
              simp only [one_mul, 𝓣               , nsmul_eq_mul]
              have hr_nonneg : 0 ≤ (R : ℝ) ^ ((1 : ℝ) / 4) := 𝔘                (𝒰               R) _
              calc
                ((S_R P₀ R).card : ℝ) * (((S_R P₀ R).card : ℝ) * ((R : ℝ) ^ ((1 : ℝ) / 4) * (R : ℝ) ^ ((1 : ℝ) / 4)))
                  ≤ (R : ℝ) * ((R : ℝ) * ((R : ℝ) ^ ((1 : ℝ) / 4) * (R : ℝ) ^ ((1 : ℝ) / 4))) :=
                    mul_le_mul hcard_SR
                      (mul_le_mul hcard_SR le_rfl (mul_nonneg hr_nonneg hr_nonneg) (𝒰               R))
                      (mul_nonneg (𝒰               _) (mul_nonneg hr_nonneg hr_nonneg)) (𝒰               R)
                _ = ((R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
      have hsum_split : ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
            lam (K + 1) P₀ R d₁ * lam (K + 1) P₀ R d₂ *
              (((𝒪          A (A + L)).filter (fun n => Nat.lcm d₁ d₂ ∣ polyProd c n)).card : ℝ) =
          M_main + ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
            lam (K + 1) P₀ R d₁ * lam (K + 1) P₀ R d₂ *
              ((((𝒪          A (A + L)).filter (fun n => Nat.lcm d₁ d₂ ∣ polyProd c n)).card : ℝ) -
                ((ω (K + 1) (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) * (L : ℝ)) := by
        simp only [M_main, ← ć                     ]
        refine 𝒥                rfl fun d₁ _ => 𝒥                rfl fun d₂ _ => by ring
      rw [hsum_split, hmain]
      exact add_le_add le_rfl herr
    have hLx : (L : ℝ) / G_val (K + 1) P₀ R ≤ (x : ℝ) / G_val (K + 1) P₀ R := by
      refine div_le_div_of_nonneg_right ?_ hG_pos.le
      exact_mod_cast (by omega : L ≤ x)
    linarith

/- Block 3A: Harmonic lower bound, smooth Euler product, coprime factorization, Bernoulli -/

lemma harmonic_ge_log (U : ℕ) :
    𝒜        ((U : ℝ) + 1) ≤ ∑ m ∈ 𝒬          1 U, (1 : ℝ) / m := by
  induction U with
  | zero => simp
  | succ U ih =>
    have hsplit : 𝒬          1 (U + 1) = insert (U + 1) (𝒬          1 U) := by
      ext m
      simp only [𝒩             , 𝕍                ]
      omega
    have hnot : U + 1 ∉ 𝒬          1 U := by simp
    rw [hsplit, 𝓲                 hnot]
    have h1 : (0 : ℝ) < (U : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < ((U + 1 : ℕ) : ℝ) + 1 := by positivity
    have hdiv : ((U + 1 : ℕ) : ℝ) + 1 = ((U : ℝ) + 1) * ((((U + 1 : ℕ) : ℝ) + 1) / ((U : ℝ) + 1)) := by
      field_simp
    have hlog_step : 𝒜        ((((U + 1 : ℕ) : ℝ) + 1) / ((U : ℝ) + 1)) ≤
        1 / ((U + 1 : ℕ) : ℝ) := by
      have hpos_div : 0 < (((U + 1 : ℕ) : ℝ) + 1) / ((U : ℝ) + 1) := div_pos h2 h1
      have hle := 𝓱                          hpos_div
      have heq : ((((U + 1 : ℕ) : ℝ) + 1) / ((U : ℝ) + 1)) - 1 = 1 / ((U + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      exact heq ▸ hle
    rw [hdiv, 𝔁            h1.ne' (div_pos h2 h1).ne']
    linarith

lemma geom_sum_inv_prime_le (U p : ℕ) (hp : 2 ≤ p) :
    ∑ e ∈ 𝒯            (U + 1), ((1 : ℝ) / (p : ℝ)) ^ e ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hr_lt1 : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one (by positivity)).mpr hp_gt1
  have hr_ne1 : (1 : ℝ) / (p : ℝ) ≠ 1 := hr_lt1.ne
  rw [geom_sum_eq hr_ne1]
  have hnum : ((1 : ℝ) / (p : ℝ)) ^ (U + 1) - 1 ≤ 0 := by
    have hpow_le : ((1 : ℝ) / (p : ℝ)) ^ (U + 1) ≤ 1 := pow_le_one₀ (by positivity) hr_lt1.le
    linarith
  have hden : (1 : ℝ) / (p : ℝ) - 1 < 0 := sub_neg.mpr hr_lt1
  have heq : (((1 : ℝ) / (p : ℝ)) ^ (U + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
      (1 - ((1 : ℝ) / (p : ℝ)) ^ (U + 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [heq]
  have h1_sub_pos : 0 < 1 - (1 : ℝ) / (p : ℝ) := sub_pos.mpr hr_lt1
  have hle_num : 1 - ((1 : ℝ) / (p : ℝ)) ^ (U + 1) ≤ 1 := by
    have : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (U + 1) := by positivity
    linarith
  calc
    (1 - ((1 : ℝ) / (p : ℝ)) ^ (U + 1)) / (1 - (1 : ℝ) / (p : ℝ))
      ≤ 1 / (1 - (1 : ℝ) / (p : ℝ)) := div_le_div_of_nonneg_right hle_num h1_sub_pos.le
    _ = (p : ℝ) / ((p : ℝ) - 1) := by
        have hp0 : (p : ℝ) ≠ 0 := by positivity
        have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp_gt1.ne'
        field_simp

lemma padicValNat_lt_succ_self {p s U : ℕ} (hp : 2 ≤ p) (hs1 : 1 ≤ s) (hsU : s ≤ U) :
    padicValNat p s < U + 1 := by
  have hp_gt1 : 1 < p := by omega
  have hpow_dvd : p ^ padicValNat p s ∣ s := pow_padicValNat_dvd
  have hpow_le : p ^ padicValNat p s ≤ s := 𝒾             hs1 hpow_dvd
  have hlt : padicValNat p s < p ^ padicValNat p s := Nat.lt_pow_self hp_gt1
  omega

lemma smooth_prod_padicValNat {s P₀ : ℕ} (hs : 1 ≤ s) (hs_sm : ∀ p ∈ s.primeFactors, p ≤ P₀) :
    ∏ p ∈ (𝒬          1 P₀).filter 𝒷        , p ^ padicValNat p s = s := by
  have hsub : s.primeFactors ⊆ (𝒬          1 P₀).filter 𝒷         := by
    intro p hp
    simp only [𝒞                , 𝒩             ]
    have hp_prime := 𝒶                             hp
    exact ⟨⟨hp_prime.pos, hs_sm p hp⟩, hp_prime⟩
  have hs0 : s ≠ 0 := by omega
  have h1 : ∏ p ∈ (𝒬          1 P₀).filter 𝒷        , p ^ padicValNat p s =
      ∏ p ∈ s.primeFactors, p ^ padicValNat p s := by
    rw [← 𝔾                  hsub]
    intro p hp hp_not
    simp only [𝒞                ] at hp
    have hnot_dvd : ¬ p ∣ s := by
      intro hdvd
      exact hp_not (𝒦.mpr                    ⟨hp.2, hdvd, hs0⟩)
    rw [padicValNat.eq_zero_of_not_dvd hnot_dvd, pow_zero]
  rw [h1]
  have h2 : ∏ p ∈ s.primeFactors, p ^ padicValNat p s =
      ∏ p ∈ s.primeFactors, p ^ s.factorization p := by
    refine 𝒳                 rfl fun p hp => ?_
    have hp_prime := 𝒶                             hp
    rw [𝔉                     s hp_prime]
  rw [h2]
  exact 𝓗                                  hs0

lemma smooth_inv_sum_le_aux (U : ℕ) (Pr Smooth : Finset ℕ)
    (hPr : ∀ p ∈ Pr, p.Prime)
    (hSmooth : ∀ s ∈ Smooth, 1 ≤ s ∧ s ≤ U ∧
      ∏ p ∈ Pr, p ^ padicValNat p s = s) :
    ∑ s ∈ Smooth, (1 : ℝ) / s ≤ ∏ p ∈ Pr, (p : ℝ) / ((p : ℝ) - 1) := by
  set Box := Pr.pi (fun _ => 𝒯            (U + 1))
  let φ : ℕ → ∀ p ∈ Pr, ℕ := fun s p _ => padicValNat p s
  have hinj : 𝔜         φ ↑Smooth := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h1 := (hSmooth s₁ hs₁).2.2
    have h2 := (hSmooth s₂ hs₂).2.2
    rw [← h1, ← h2]
    refine 𝒳                 rfl fun p hp => ?_
    have hp_eq : φ s₁ p hp = φ s₂ p hp := congr_fun (congr_fun heq p) hp
    dsimp [φ] at hp_eq
    rw [hp_eq]
  have himg : Smooth.image φ ⊆ Box := by
    intro e he
    rw [𝓍               ] at he
    rcases he with ⟨s, hs, rfl⟩
    simp only [Box, 𝕪            , 𝓹               ]
    intro p hp
    have hsm := hSmooth s hs
    exact padicValNat_lt_succ_self (hPr p hp).two_le hsm.1 hsm.2.1
  have hsum_eq : ∑ s ∈ Smooth, (1 : ℝ) / (s : ℝ) =
      ∑ e ∈ Smooth.image φ, ∏ x ∈ Pr.attach, ((1 : ℝ) / (x.1 : ℝ)) ^ e x.1 x.2 := by
    rw [𝓷                (fun s₁ h₁ s₂ h₂ heq => hinj h₁ h₂ heq)]
    refine 𝒥                rfl fun s hs => ?_
    have hprod := (hSmooth s hs).2.2
    have hattach : ∏ x ∈ Pr.attach, ((1 : ℝ) / (x.1 : ℝ)) ^ φ s x.1 x.2 =
        ∏ p ∈ Pr, ((1 : ℝ) / (p : ℝ)) ^ padicValNat p s :=
      𝕁                  Pr (fun p => ((1 : ℝ) / (p : ℝ)) ^ padicValNat p s)
    rw [hattach]
    conv_lhs => rw [← hprod]
    push_cast
    simp only [one_div, 𝓺                      , inv_pow]
  calc
    ∑ s ∈ Smooth, (1 : ℝ) / (s : ℝ)
      = ∑ e ∈ Smooth.image φ, ∏ x ∈ Pr.attach, ((1 : ℝ) / (x.1 : ℝ)) ^ e x.1 x.2 := hsum_eq
    _ ≤ ∑ e ∈ Box, ∏ x ∈ Pr.attach, ((1 : ℝ) / (x.1 : ℝ)) ^ e x.1 x.2 :=
        𝒹                                     himg fun _ _ _ =>
          𝓮                  fun _ _ => by positivity
    _ = ∏ p ∈ Pr, ∑ k ∈ 𝒯            (U + 1), ((1 : ℝ) / (p : ℝ)) ^ k :=
        (𝕗               Pr (fun _ => 𝒯            (U + 1)) (fun p k => ((1 : ℝ) / (p : ℝ)) ^ k)).symm
    _ ≤ ∏ p ∈ Pr, (p : ℝ) / ((p : ℝ) - 1) := by
        refine 𝔴                   (fun _ _ => 𝓊                 fun _ _ => by positivity) fun p hp => ?_
        exact geom_sum_inv_prime_le U p (hPr p hp).two_le

lemma smooth_inv_sum_le (U P₀ : ℕ) :
    ∑ s ∈ (𝒬          1 U).filter (fun s => ∀ p ∈ s.primeFactors, p ≤ P₀), (1 : ℝ) / s ≤
      ∏ p ∈ (𝒬          1 P₀).filter 𝒷        , (p : ℝ) / ((p : ℝ) - 1) := by
  refine smooth_inv_sum_le_aux U _ _ (fun p hp => (𝒞.mp                 hp).2) (fun s hs => ?_)
  simp only [𝒞                , 𝒩             ] at hs
  exact ⟨hs.1.1, hs.1.2, smooth_prod_padicValNat hs.1.1 hs.2⟩

lemma coprime_harmonic_ge (P₀ U : ℕ) :
    𝒜        ((U : ℝ) + 1) ≤
      (∏ p ∈ (𝒬          1 P₀).filter 𝒷        , (p : ℝ) / ((p : ℝ) - 1)) *
        ∑ n ∈ (𝒬          1 U).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p), (1 : ℝ) / n := by
  set Smooth := (𝒬          1 U).filter (fun s => ∀ p ∈ s.primeFactors, p ≤ P₀)
  set Cop := (𝒬          1 U).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p)
  let sPart : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors.filter (fun p => p ≤ P₀), p ^ m.factorization p
  let nPart : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors.filter (fun p => P₀ < p), p ^ m.factorization p
  have hm_eq : ∀ {m : ℕ}, 1 ≤ m → sPart m * nPart m = m := by
    intro m hm
    have hm0 : m ≠ 0 := by omega
    have hsplit : m.primeFactors =
        m.primeFactors.filter (fun p => p ≤ P₀) ∪ m.primeFactors.filter (fun p => P₀ < p) := by
      ext p
      simp only [𝓃               , 𝒞                ]
      by_cases hp : p ≤ P₀ <;> simp [hp]
      exact fun _ _ _ => Nat.lt_of_not_ge hp
    have hdisj : Disjoint (m.primeFactors.filter (fun p => p ≤ P₀))
        (m.primeFactors.filter (fun p => P₀ < p)) := by
      rw [𝔇                   ]
      intro p hp1 hp2
      simp only [𝒞                ] at hp1 hp2
      omega
    have hprod : sPart m * nPart m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      dsimp [sPart, nPart]
      rw [← 𝕌                 hdisj, ← hsplit]
    rw [hprod]
    exact 𝓗                                  hm0
  have hinj : 𝔜         (fun m => (sPart m, nPart m)) ↑(𝒬          1 U) := by
    intro m₁ hm₁ m₂ hm₂ heq
    simp only [𝕝             , 𝒩             ] at hm₁ hm₂
    have h1 := hm_eq hm₁.1
    have h2 := hm_eq hm₂.1
    have hs : sPart m₁ = sPart m₂ := congr_arg Prod.fst heq
    have hn : nPart m₁ = nPart m₂ := congr_arg Prod.snd heq
    rw [← h1, ← h2, hs, hn]
  have himg : (𝒬          1 U).image (fun m => (sPart m, nPart m)) ⊆ Smooth ×ˢ Cop := by
    intro sn hsn
    rw [𝓍               ] at hsn
    rcases hsn with ⟨m, hm, rfl⟩
    simp only [𝒩             ] at hm
    have hmul := hm_eq hm.1
    have hs_pos : 0 < sPart m := 𝓑               fun p hp =>
      pow_pos (𝒶                             (𝒞.mp                 hp).1).pos _
    have hn_pos : 0 < nPart m := 𝓑               fun p hp =>
      pow_pos (𝒶                             (𝒞.mp                 hp).1).pos _
    have hs_le : sPart m ≤ U := le_trans (𝒾             hm.1 ⟨nPart m, hmul.symm⟩) hm.2
    have hn_le : nPart m ≤ U := le_trans (𝒾             hm.1 ⟨sPart m, hmul.symm.trans (mul_comm _ _)⟩) hm.2
    have hs_pf : ∀ p ∈ (sPart m).primeFactors, p ≤ P₀ := by
      intro p hp
      have hp_dvd : p ∣ sPart m := 𝓯                           hp
      have hp_prime : p.Prime := (𝒦.mp                    hp).1
      obtain ⟨q, hq, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd
      have hqp : q.Prime := (𝒦.mp                    (𝒞.mp                 hq).1).1
      have hpeq : p = q := by
        have := hp_prime.dvd_of_dvd_pow hpq
        exact ((hqp.dvd_iff_eq hp_prime.ne_one).mp this).symm
      exact hpeq ▸ (𝒞.mp                 hq).2
    have hn_pf : ∀ p ∈ (nPart m).primeFactors, P₀ < p := by
      intro p hp
      have hp_dvd : p ∣ nPart m := 𝓯                           hp
      have hp_prime : p.Prime := (𝒦.mp                    hp).1
      obtain ⟨q, hq, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd
      have hqp : q.Prime := (𝒦.mp                    (𝒞.mp                 hq).1).1
      have hpeq : p = q := by
        have := hp_prime.dvd_of_dvd_pow hpq
        exact ((hqp.dvd_iff_eq hp_prime.ne_one).mp this).symm
      exact hpeq ▸ (𝒞.mp                 hq).2
    simp only [𝓇                 , Smooth, Cop, 𝒞                , 𝒩             ]
    exact ⟨⟨⟨hs_pos, hs_le⟩, hs_pf⟩, ⟨⟨hn_pos, hn_le⟩, hn_pf⟩⟩
  have hsum_le : ∑ m ∈ 𝒬          1 U, (1 : ℝ) / m ≤
      (∑ s ∈ Smooth, (1 : ℝ) / s) * (∑ n ∈ Cop, (1 : ℝ) / n) := by
    calc
      ∑ m ∈ 𝒬          1 U, (1 : ℝ) / m
        = ∑ m ∈ 𝒬          1 U, (1 : ℝ) / ((sPart m : ℝ) * (nPart m : ℝ)) := by
            refine 𝒥                rfl fun m hm => ?_
            have hmul := hm_eq (𝒩.mp              hm).1
            rw [← 𝔱           , hmul]
      _ = ∑ sn ∈ (𝒬          1 U).image (fun m => (sPart m, nPart m)),
            (1 : ℝ) / ((sn.1 : ℝ) * (sn.2 : ℝ)) :=
            (𝓷                (f := fun sn : ℕ × ℕ => (1 : ℝ) / ((sn.1 : ℝ) * (sn.2 : ℝ)))
              (g := fun m => (sPart m, nPart m)) hinj).symm
      _ ≤ ∑ sn ∈ Smooth ×ˢ Cop, (1 : ℝ) / ((sn.1 : ℝ) * (sn.2 : ℝ)) :=
            𝒹                                     himg fun _ _ _ => by positivity
      _ = (∑ s ∈ Smooth, (1 : ℝ) / s) * (∑ n ∈ Cop, (1 : ℝ) / n) := by
            rw [𝔸                 , 𝔹                 ]
            refine 𝒥                rfl fun s _ => 𝒥                rfl fun n _ => by
              rw [one_div_mul_one_div]
  have hC : 0 ≤ ∑ n ∈ Cop, (1 : ℝ) / n := 𝓊                 fun _ _ => by positivity
  calc
    𝒜        ((U : ℝ) + 1) ≤ ∑ m ∈ 𝒬          1 U, (1 : ℝ) / m := harmonic_ge_log U
    _ ≤ (∑ s ∈ Smooth, (1 : ℝ) / s) * (∑ n ∈ Cop, (1 : ℝ) / n) := hsum_le
    _ ≤ (∏ p ∈ (𝒬          1 P₀).filter 𝒷        , (p : ℝ) / ((p : ℝ) - 1)) *
          ∑ n ∈ Cop, (1 : ℝ) / n :=
        mul_le_mul_of_nonneg_right (smooth_inv_sum_le U P₀) hC

lemma bernoulli_prime_pow_le {k1 p : ℕ} (hk1 : 1 ≤ k1) (hp : k1 < p) :
    ((p : ℝ) / ((p : ℝ) - 1)) ^ k1 - 1 ≤ (k1 : ℝ) / ((p : ℝ) - k1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_le_of_lt hk1 hp
  have hpk : (k1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_sub1 : 0 < (p : ℝ) - 1 := sub_pos.mpr hp1
  have hp_subk : 0 < (p : ℝ) - k1 := sub_pos.mpr hpk
  have hbern_all : ∀ n : ℕ, 1 - (n : ℝ) * ((1 : ℝ) / (p : ℝ)) ≤ (1 - (1 : ℝ) / (p : ℝ)) ^ n := by
    have hge0 : 0 ≤ 1 - (1 : ℝ) / (p : ℝ) := by
      have : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hp0).mpr hp1.le
      linarith
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hnonneg_prod : 0 ≤ (n : ℝ) * ((1 : ℝ) / (p : ℝ)) ^ 2 := by positivity
      calc
        1 - ((n + 1 : ℕ) : ℝ) * ((1 : ℝ) / (p : ℝ))
          ≤ (1 - (n : ℝ) * ((1 : ℝ) / (p : ℝ))) * (1 - (1 : ℝ) / (p : ℝ)) := by
              push_cast
              linarith
        _ ≤ (1 - (1 : ℝ) / (p : ℝ)) ^ n * (1 - (1 : ℝ) / (p : ℝ)) :=
              mul_le_mul_of_nonneg_right ih hge0
        _ = (1 - (1 : ℝ) / (p : ℝ)) ^ (n + 1) := (pow_succ _ _).symm
  have hbern : 1 - (k1 : ℝ) / (p : ℝ) ≤ (1 - (1 : ℝ) / (p : ℝ)) ^ k1 := by
    simpa [div_eq_mul_inv] using hbern_all k1
  have hpos_lhs : 0 < 1 - (k1 : ℝ) / (p : ℝ) := by
    have : (k1 : ℝ) / (p : ℝ) < 1 := (div_lt_one hp0).mpr hpk
    linarith
  have hinv : ((1 - (1 : ℝ) / (p : ℝ)) ^ k1)⁻¹ ≤ (1 - (k1 : ℝ) / (p : ℝ))⁻¹ :=
    (inv_le_inv₀ (pow_pos (by
      have : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one hp0).mpr hp1
      linarith) k1) hpos_lhs).mpr hbern
  have hlhs_eq : ((p : ℝ) / ((p : ℝ) - 1)) ^ k1 = ((1 - (1 : ℝ) / (p : ℝ)) ^ k1)⁻¹ := by
    rw [← inv_pow]
    congr 1
    field_simp
  have hrhs_eq : (1 - (k1 : ℝ) / (p : ℝ))⁻¹ - 1 = (k1 : ℝ) / ((p : ℝ) - k1) := by
    field_simp
    ring
  linarith

/- Block 3B: Lower bound on G_val R and final Blecksmith-Erdos-Selfridge theorem -/

lemma squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Ĕ                with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hs p (đ                      p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Ē                        hq)
    have hcop : 𝒲           p (∏ q ∈ s, q) := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨q, hqs, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
      have hq : q.Prime := hs' q hqs
      have hpeq : p = q := ((hq.dvd_iff_eq hp.ne_one).mp hpq).symm
      exact hps (hpeq ▸ hqs)
    rw [Ċ                  hps]
    exact 𝓈.mpr                      ⟨hcop, hp.squarefree, ih hs'⟩

lemma prod_padicValNat_of_subset {s : ℕ} (hs : 1 ≤ s) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hsub : s.primeFactors ⊆ S) :
    ∏ p ∈ S, p ^ padicValNat p s = s := by
  have hs0 : s ≠ 0 := by omega
  have h1 : ∏ p ∈ S, p ^ padicValNat p s = ∏ p ∈ s.primeFactors, p ^ padicValNat p s := by
    rw [← 𝔾                  hsub]
    intro p hp hp_not
    have hnot_dvd : ¬ p ∣ s := fun hdvd => hp_not (𝒦.mpr                    ⟨hS p hp, hdvd, hs0⟩)
    rw [padicValNat.eq_zero_of_not_dvd hnot_dvd, pow_zero]
  rw [h1]
  have h2 : ∏ p ∈ s.primeFactors, p ^ padicValNat p s =
      ∏ p ∈ s.primeFactors, p ^ s.factorization p := by
    refine 𝒳                 rfl fun p hp => ?_
    rw [𝔉                     s (𝒦.mp                    hp).1]
  rw [h2]
  exact 𝓗                                  hs0

lemma fiber_sum_le_inv_h (k1 U : ℕ) (hk1 : 1 ≤ k1) (Pk : Finset ℕ) (Tk : Finset (Fin k1 → ℕ))
    (hPk : ∀ p ∈ Pk, p.Prime ∧ k1 < p)
    (hTk : ∀ t ∈ Tk, (∀ i, 1 ≤ t i ∧ t i ≤ U ∧ (t i).primeFactors ⊆ Pk) ∧ ∀ p ∈ Pk, ∃ i, p ∣ t i) :
    ∑ t ∈ Tk, ∏ i : Fin k1, (1 : ℝ) / (t i : ℝ) ≤
      ∏ p ∈ Pk, (k1 : ℝ) / ((p : ℝ) - k1) := by
  set Fset : Finset (Fin k1 → ℕ) :=
    (𝓌                (fun _ : Fin k1 => 𝒯            (U + 1))).filter (fun f => f ≠ 0)
  set Box := Pk.pi (fun _ => Fset)
  let φ : (Fin k1 → ℕ) → ∀ p ∈ Pk, Fin k1 → ℕ := fun t p _ i => padicValNat p (t i)
  have hPk_p : ∀ p ∈ Pk, p.Prime := fun p hp => (hPk p hp).1
  have hinj : 𝔜         φ ↑Tk := by
    intro t₁ ht₁ t₂ ht₂ heq
    ext i
    have ht1_i := (hTk t₁ ht₁).1 i
    have ht2_i := (hTk t₂ ht₂).1 i
    have h1 := prod_padicValNat_of_subset ht1_i.1 hPk_p ht1_i.2.2
    have h2 := prod_padicValNat_of_subset ht2_i.1 hPk_p ht2_i.2.2
    rw [← h1, ← h2]
    refine 𝒳                 rfl fun p hp => ?_
    have hpeq : φ t₁ p hp i = φ t₂ p hp i :=
      congr_fun (congr_fun (congr_fun heq p) hp) i
    dsimp [φ] at hpeq
    rw [hpeq]
  have himg : Tk.image φ ⊆ Box := by
    intro e he
    rw [𝓍               ] at he
    rcases he with ⟨t, ht, rfl⟩
    simp only [Box, 𝕪            , Fset, 𝒞                , 𝓋                   , 𝓹               ]
    intro p hp
    refine ⟨fun i => padicValNat_lt_succ_self (hPk p hp).1.two_le ((hTk t ht).1 i).1 ((hTk t ht).1 i).2.1, ?_⟩
    obtain ⟨i, hi⟩ := (hTk t ht).2 p hp
    have hti0 : t i ≠ 0 := by have := ((hTk t ht).1 i).1; omega
    have hpos : 0 < padicValNat p (t i) := by
      rw [← 𝔉                     (t i) (hPk p hp).1]
      exact (hPk p hp).1.factorization_pos_of_dvd hti0 hi
    intro h0
    have := congr_fun h0 i
    dsimp [φ] at this
    omega
  have hsum_eq : ∑ t ∈ Tk, ∏ i : Fin k1, (1 : ℝ) / (t i : ℝ) =
      ∑ e ∈ Tk.image φ, ∏ x ∈ Pk.attach, ∏ i : Fin k1, ((1 : ℝ) / (x.1 : ℝ)) ^ e x.1 x.2 i := by
    rw [𝓷                (fun t₁ h₁ t₂ h₂ heq => hinj h₁ h₂ heq)]
    refine 𝒥                rfl fun t ht => ?_
    have hattach : ∏ x ∈ Pk.attach, ∏ i : Fin k1, ((1 : ℝ) / (x.1 : ℝ)) ^ φ t x.1 x.2 i =
        ∏ p ∈ Pk, ∏ i : Fin k1, ((1 : ℝ) / (p : ℝ)) ^ padicValNat p (t i) :=
      𝕁                  Pk (fun p => ∏ i : Fin k1, ((1 : ℝ) / (p : ℝ)) ^ padicValNat p (t i))
    rw [hattach, Ď               ]
    refine 𝒳                 rfl fun i _ => ?_
    have hti := (hTk t ht).1 i
    have hprod := prod_padicValNat_of_subset hti.1 hPk_p hti.2.2
    conv_lhs => rw [← hprod]
    push_cast
    simp only [one_div, 𝓺                      , inv_pow]
  have hfactor : ∀ p ∈ Pk,
      ∑ f ∈ Fset, ∏ i : Fin k1, ((1 : ℝ) / (p : ℝ)) ^ f i ≤ (k1 : ℝ) / ((p : ℝ) - k1) := by
    intro p hp
    have h0_mem : (0 : Fin k1 → ℕ) ∈ 𝓌                (fun _ : Fin k1 => 𝒯            (U + 1)) := by
      simp [𝓋                   ]
    have hadd1 : (∑ f ∈ Fset, ∏ i : Fin k1, ((1 : ℝ) / (p : ℝ)) ^ f i) + 1 =
        ∑ f ∈ 𝓌                (fun _ : Fin k1 => 𝒯            (U + 1)),
          ∏ i : Fin k1, ((1 : ℝ) / (p : ℝ)) ^ f i := by
      have hsplit : 𝓌                (fun _ : Fin k1 => 𝒯            (U + 1)) = insert 0 Fset := by
        ext f
        simp only [𝕍                , Fset, 𝒞                , 𝓋                   , 𝓹               ]
        by_cases hf : f = 0 <;> simp [hf]
      have h0_not : (0 : Fin k1 → ℕ) ∉ Fset := by simp [Fset]
      rw [hsplit, 𝓲                 h0_not]
      simp [add_comm]
    have hprod_sum : ∑ f ∈ 𝓌                (fun _ : Fin k1 => 𝒯            (U + 1)),
          ∏ i : Fin k1, ((1 : ℝ) / (p : ℝ)) ^ f i =
        (∑ e ∈ 𝒯            (U + 1), ((1 : ℝ) / (p : ℝ)) ^ e) ^ k1 := by
      rw [𝔤                        (𝒯            (U + 1)) (fun _ e => ((1 : ℝ) / (p : ℝ)) ^ e),
        𝓳                , 𝔙              ]
    have hpow_le : (∑ e ∈ 𝒯            (U + 1), ((1 : ℝ) / (p : ℝ)) ^ e) ^ k1 ≤
        ((p : ℝ) / ((p : ℝ) - 1)) ^ k1 := by
      refine pow_le_pow_left₀ (𝓊                 fun _ _ => by positivity) ?_ k1
      exact geom_sum_inv_prime_le U p (hPk p hp).1.two_le
    have hbern := bernoulli_prime_pow_le hk1 (hPk p hp).2
    linarith
  calc
    ∑ t ∈ Tk, ∏ i : Fin k1, (1 : ℝ) / (t i : ℝ)
      = ∑ e ∈ Tk.image φ, ∏ x ∈ Pk.attach, ∏ i : Fin k1, ((1 : ℝ) / (x.1 : ℝ)) ^ e x.1 x.2 i := hsum_eq
    _ ≤ ∑ e ∈ Box, ∏ x ∈ Pk.attach, ∏ i : Fin k1, ((1 : ℝ) / (x.1 : ℝ)) ^ e x.1 x.2 i :=
        𝒹                                     himg fun _ _ _ =>
          𝓮                  fun _ _ => 𝓮                  fun _ _ => by positivity
    _ = ∏ p ∈ Pk, ∑ f ∈ Fset, ∏ i : Fin k1, ((1 : ℝ) / (p : ℝ)) ^ f i :=
        (𝕗               Pk (fun _ => Fset) (fun p f => ∏ i : Fin k1, ((1 : ℝ) / (p : ℝ)) ^ f i)).symm
    _ ≤ ∏ p ∈ Pk, (k1 : ℝ) / ((p : ℝ) - k1) := by
        refine 𝔴                   (fun _ _ => 𝓊                 fun _ _ =>
          𝓮                  fun _ _ => by positivity) hfactor

lemma pow_coprime_sum_le_G {k1 P₀ R : ℕ} (hk1 : 1 ≤ k1) (hP0 : k1 ≤ P₀) (hR : 1 ≤ R) :
    (∑ n ∈ (𝒬          1 (𝕨         ((R : ℝ) ^ ((1 : ℝ) / k1)))).filter
        (fun n => ∀ p ∈ n.primeFactors, P₀ < p), (1 : ℝ) / n) ^ k1 ≤ G_val k1 P₀ R := by
  set U := 𝕨         ((R : ℝ) ^ ((1 : ℝ) / k1))
  set Cop := (𝒬          1 U).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p)
  set T : Finset (Fin k1 → ℕ) := 𝓌                (fun _ : Fin k1 => Cop)
  let rad : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors, p
  let radT : (Fin k1 → ℕ) → ℕ := fun t => rad (∏ i : Fin k1, t i)
  have hpow_sum : (∑ n ∈ Cop, (1 : ℝ) / n) ^ k1 = ∑ t ∈ T, ∏ i : Fin k1, (1 : ℝ) / (t i : ℝ) := by
    have hconst : (∑ n ∈ Cop, (1 : ℝ) / n) ^ k1 = ∏ _i : Fin k1, ∑ n ∈ Cop, (1 : ℝ) / n := by
      rw [𝓳                , 𝔙              ]
    rw [hconst, 𝔤                        Cop (fun _ n => (1 : ℝ) / n)]
  have hmaps : ∀ t ∈ T, radT t ∈ S_R P₀ R := by
    intro t ht
    simp only [T, 𝓋                   , Cop, 𝒞                , 𝒩             ] at ht
    have hU_pow : U ^ k1 ≤ R := by
      have hk1_ne : (k1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : k1 ≠ 0)
      have hU_le : (U : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / k1) := 𝔰            (by positivity)
      have hpow : ((U ^ k1 : ℕ) : ℝ) ≤ (R : ℝ) := by
        calc
          ((U ^ k1 : ℕ) : ℝ) = (U : ℝ) ^ k1 := by push_cast; rfl
          _ ≤ ((R : ℝ) ^ ((1 : ℝ) / k1)) ^ k1 := pow_le_pow_left₀ (𝒰               _) hU_le k1
          _ = (R : ℝ) := by
              rw [← 𝓂                , ← 𝔐             (𝒰               _), one_div_mul_cancel hk1_ne,
                𝓵            ]
      exact_mod_cast hpow
    have hprod_pos : 0 < ∏ i : Fin k1, t i := 𝓑               fun i _ => (ht i).1.1
    have hprod_le : ∏ i : Fin k1, t i ≤ U ^ k1 := by
      calc
        ∏ i : Fin k1, t i ≤ ∏ _i : Fin k1, U := 𝔯                    fun i _ => (ht i).1.2
        _ = U ^ k1 := by simp
    have hrad_dvd : radT t ∣ ∏ i : Fin k1, t i := Nat.prod_primeFactors_dvd _
    have hrad_sq : Squarefree (radT t) :=
      squarefree_prod_primes fun p hp => (𝒦.mp                    hp).1
    have hrad_pos : 0 < radT t := 𝔔                  hrad_sq.ne_zero
    have hrad_le : radT t ≤ R := (𝒾             hprod_pos hrad_dvd).trans (hprod_le.trans hU_pow)
    have hrad_pf : ∀ p ∈ (radT t).primeFactors, P₀ < p := by
      intro p hp
      dsimp only [radT, rad] at hp
      rw [𝔖                                 ] at hp
      have hp_prime := (𝒦.mp                    hp).1
      have hp_dvd := (𝒦.mp                    hp).2.1
      obtain ⟨i, _, hi⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd
      have hti0 : t i ≠ 0 := by have := (ht i).1.1; omega
      exact (ht i).2 p (𝒦.mpr                    ⟨hp_prime, hi, hti0⟩)
    simp only [S_R, 𝒞                , 𝒩             , GoodMod]
    exact ⟨⟨hrad_pos, hrad_le⟩, hrad_sq, hrad_pf⟩
  rw [hpow_sum, ← ă                               hmaps, G_val]
  refine 𝒻                 fun k hk => ?_
  simp only [S_R, 𝒞                , 𝒩             ] at hk
  have hk_good := hk.2
  have hPk : ∀ p ∈ k.primeFactors, p.Prime ∧ k1 < p := by
    intro p hp
    exact ⟨(𝒦.mp                    hp).1, lt_of_le_of_lt hP0 (hk_good.2 p hp)⟩
  have hTk : ∀ t ∈ T.filter (fun t => radT t = k),
      (∀ i, 1 ≤ t i ∧ t i ≤ U ∧ (t i).primeFactors ⊆ k.primeFactors) ∧
        ∀ p ∈ k.primeFactors, ∃ i, p ∣ t i := by
    intro t ht
    rw [𝒞                ] at ht
    rcases ht with ⟨htT, hrad_eq⟩
    simp only [T, 𝓋                   , Cop, 𝒞                , 𝒩             ] at htT
    have hprod_pf : (∏ i : Fin k1, t i).primeFactors = k.primeFactors := by
      dsimp only [radT, rad] at hrad_eq
      rw [← hrad_eq, 𝔖                                 ]
    refine ⟨fun i => ?_, fun p hp => ?_⟩
    · refine ⟨(htT i).1.1, (htT i).1.2, ?_⟩
      rw [← hprod_pf]
      exact 𝔈                     (Ę                      _ (𝓁               i))
        (𝓑               fun j _ => (htT j).1.1).ne'
    · rw [← hprod_pf] at hp
      have hp_prime := (𝒦.mp                    hp).1
      have hp_dvd := (𝒦.mp                    hp).2.1
      obtain ⟨i, _, hi⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd
      exact ⟨i, hi⟩
  calc
    ∑ t ∈ T.filter (fun t => radT t = k), ∏ i : Fin k1, (1 : ℝ) / (t i : ℝ)
      ≤ ∏ p ∈ k.primeFactors, (k1 : ℝ) / ((p : ℝ) - k1) :=
          fiber_sum_le_inv_h k1 U hk1 k.primeFactors (T.filter (fun t => radT t = k)) hPk hTk
    _ = (h_val k1 k)⁻¹ := by
        have hh_pos : (∏ p ∈ k.primeFactors, ((p : ℝ) - k1) / (k1 : ℝ)) ≠ 0 := by
          rw [← h_val]
          exact (h_val_pos hk1 hP0 hk_good).ne'
        rw [h_val, ← one_div, eq_div_iff hh_pos, ← 𝔦                      ]
        refine 𝕀                  fun p hp => ?_
        have hp_gt := (hPk p hp).2
        have hpk : (p : ℝ) - k1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp_gt.ne')
        have hk0 : (k1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : k1 ≠ 0)
        field_simp

noncomputable def C_smooth (P₀ : ℕ) : ℝ :=
  ∏ p ∈ (𝒬          1 P₀).filter 𝒷        , (p : ℝ) / ((p : ℝ) - 1)

lemma C_smooth_pos (P₀ : ℕ) : 0 < C_smooth P₀ := by
  refine 𝓑               fun p hp => ?_
  have hp2 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (𝒞.mp                 hp).2.one_lt
  exact div_pos (by positivity) (sub_pos.mpr hp2)

lemma G_val_lower {k1 P₀ R : ℕ} (hk1 : 1 ≤ k1) (hP0 : k1 ≤ P₀) (hR : 1 ≤ R) :
    (𝒜        (R : ℝ) / ((k1 : ℝ) * C_smooth P₀)) ^ k1 ≤ G_val k1 P₀ R := by
  set U := 𝕨         ((R : ℝ) ^ ((1 : ℝ) / k1))
  have hlogR_nonneg : 0 ≤ 𝒜        (R : ℝ) := 𝓪               (by exact_mod_cast hR)
  have hC_pos : 0 < C_smooth P₀ := C_smooth_pos P₀
  have hk1_pos : (0 : ℝ) < (k1 : ℝ) := by exact_mod_cast hk1
  have hrpow_pos : 0 < (R : ℝ) ^ ((1 : ℝ) / k1) := Į                    (by exact_mod_cast hR) _
  have hrpow_lt : (R : ℝ) ^ ((1 : ℝ) / k1) < (U : ℝ) + 1 := 𝓨                    _
  have hlog_le : 𝒜        (R : ℝ) / (k1 : ℝ) ≤ 𝒜        ((U : ℝ) + 1) := by
    calc
      𝒜        (R : ℝ) / (k1 : ℝ) = (1 / (k1 : ℝ)) * 𝒜        (R : ℝ) := by ring
      _ = 𝒜        ((R : ℝ) ^ ((1 : ℝ) / k1)) := (Ĳ             (by exact_mod_cast hR) _).symm
      _ ≤ 𝒜        ((U : ℝ) + 1) := 𝓫               hrpow_pos hrpow_lt.le
  have hcop_har := coprime_harmonic_ge P₀ U
  change 𝒜        ((U : ℝ) + 1) ≤ C_smooth P₀ * ∑ n ∈ (𝒬          1 U).filter
      (fun n => ∀ p ∈ n.primeFactors, P₀ < p), (1 : ℝ) / n at hcop_har
  have hdiv_le : 𝒜        (R : ℝ) / ((k1 : ℝ) * C_smooth P₀) ≤
      ∑ n ∈ (𝒬          1 U).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p), (1 : ℝ) / n := by
    rw [← div_div, div_le_iff₀ hC_pos]
    calc
      𝒜        (R : ℝ) / (k1 : ℝ) ≤ 𝒜        ((U : ℝ) + 1) := hlog_le
      _ ≤ _ := hcop_har
      _ = (∑ n ∈ (𝒬          1 U).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p), (1 : ℝ) / n) *
            C_smooth P₀ := mul_comm _ _
  have hpow_le : (𝒜        (R : ℝ) / ((k1 : ℝ) * C_smooth P₀)) ^ k1 ≤
      (∑ n ∈ (𝒬          1 U).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p), (1 : ℝ) / n) ^ k1 :=
    pow_le_pow_left₀ (div_nonneg hlogR_nonneg (mul_pos hk1_pos hC_pos).le) hdiv_le k1
  exact hpow_le.trans (pow_coprime_sum_le_G hk1 hP0 hR)

end Erdos17BES

end Selberg

namespace OMA_M3
open Real Finset

noncomputable def Sm (n : ℕ) : ℝ := ∑ p ∈ (range (n + 1)).filter 𝒷        , 𝒜        p / p
noncomputable def Lm (n : ℕ) : ℝ := ∑ p ∈ (range (n + 1)).filter 𝒷        , -𝒜        (1 - 1 / (p:ℝ))
noncomputable def Qm (n : ℕ) : ℝ := ∏ p ∈ (range (n + 1)).filter 𝒷        , (1 - 1 / (p:ℝ))
noncomputable def cM : ℝ := 2 * 𝒜        2 - 1 + 1 / 12
noncomputable def Hm (n : ℕ) : ℝ :=
  Lm n - 𝒜        (𝒜        n) + (𝒜        n + cM - Sm n) / 𝒜        n + 1 / n

lemma filter_succ (n : ℕ) : (range (n + 2)).filter 𝒷         =
    if (n+1).Prime then insert (n+1) ((range (n+1)).filter 𝒷        )
    else (range (n+1)).filter 𝒷         := by
  rw [𝔅                   , Ė                   ]

lemma not_mem_filter (n : ℕ) : n + 1 ∉ (range (n+1)).filter 𝒷         := by simp

lemma Sm_succ (n : ℕ) : Sm (n+1) = Sm n +
    (if (n+1).Prime then 𝒜        ((n:ℝ)+1) / ((n:ℝ)+1) else 0) := by
  unfold Sm
  rw [filter_succ]
  split_ifs
  · rw [sum_insert (not_mem_filter n)]; push_cast; ring
  · simp

lemma Lm_succ (n : ℕ) : Lm (n+1) = Lm n +
    (if (n+1).Prime then -𝒜        (1 - 1 / ((n:ℝ)+1)) else 0) := by
  unfold Lm
  rw [filter_succ]
  split_ifs
  · rw [sum_insert (not_mem_filter n)]; push_cast; ring
  · simp

lemma Qm_succ (n : ℕ) : Qm (n+1) = Qm n *
    (if (n+1).Prime then (1 - 1 / ((n:ℝ)+1)) else 1) := by
  unfold Qm
  rw [filter_succ]
  split_ifs
  · rw [prod_insert (not_mem_filter n)]; push_cast; ring
  · simp

lemma Qm_nonneg (n : ℕ) : 0 ≤ Qm n := by
  unfold Qm
  apply prod_nonneg
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
  have : 1 / (p:ℝ) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith

lemma Qm_anti (n : ℕ) : ∀ m, n ≤ m → Qm m ≤ Qm n := by
  intro m hm
  induction m, hm using 𝔞                with
  | base => exact le_refl _
  | succ m hm ih =>
    rw [Qm_succ]
    refine le_trans ?_ ih
    split_ifs
    · have h0 := Qm_nonneg m
      have h1 : (0:ℝ) ≤ 1 / ((m:ℝ)+1) := by positivity
      nlinarith
    · simp

lemma Qm_eq_exp (n : ℕ) : Qm n = 𝓰        (- Lm n) := by
  unfold Qm Lm
  rw [← sum_neg_distrib, ļ           ]
  apply prod_congr rfl
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
  have : 0 < 1 - 1 / (p:ℝ) := by
    have : 1 / (p:ℝ) < 1 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  rw [neg_neg, 𝓙            this]

lemma log_fact_le (t : ℕ) (ht : 1 ≤ t) :
    𝒜        (t.factorial) ≤ ((t:ℝ)+1) * 𝒜        t - t + 1 := by
  induction t, ht using 𝔞                with
  | base => simp
  | succ t ht ih =>
    have htp : (0:ℝ) < t := by exact_mod_cast ht
    rw [Nat.factorial_succ, 𝔱           , 𝔁            (by positivity) (by positivity)]
    have h1 := 𝔚                              (x := ((t:ℝ)+1)/t) (by positivity)
    rw [𝔂            (by positivity) (by positivity), inv_div] at h1
    have h2 : 1 - (t:ℝ) / (t+1) = 1 / (t+1) := by field_simp; ring
    rw [h2] at h1
    have h3 : 1 ≤ ((t:ℝ)+1) * (𝒜        (t+1) - 𝒜        t) := by
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    push_cast
    nlinarith

lemma sum_div_log_le (t : ℕ) :
    ∑ p ∈ (range (t+1)).filter 𝒷        , ((t / p : ℕ) : ℝ) * 𝒜        p
      ≤ 𝒜        (t.factorial) := by
  rw [ĳ                                , Finsupp.sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := (range (t+1)).filter 𝒷        ) ?_ ?_)
  · apply sum_le_sum
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hpt : p ≤ t := 𝕫.mp               (mem_range.mp (mem_filter.mp hp).1)
    apply mul_le_mul_of_nonneg_right _ (𝓽                       p)
    rw [Nat.factorization_factorial hpp (Nat.lt_succ_of_le (Nat.log_le_self p t))]
    have h1 : 1 ∈ Ico 1 (t+1) := by
      simp only [mem_Ico]; have := hpp.two_le; omega
    have := 𝔮                    (f := fun i => t / p ^ i) (fun _ _ => 𝕽           _) h1
    simp only [pow_one] at this
    exact_mod_cast this
  · intro p hp
    have hpp := (mem_filter.mp hp).2
    have hpt : p ≤ t := 𝕫.mp               (mem_range.mp (mem_filter.mp hp).1)
    rw [Nat.support_factorization, 𝒦                   ]
    exact ⟨hpp, Nat.dvd_factorial hpp.pos hpt, Nat.factorial_ne_zero t⟩
  · intro p _ _
    exact mul_nonneg (𝒰               _) (𝓽                       p)

lemma theta_le (t : ℕ) :
    ∑ p ∈ (range (t+1)).filter 𝒷        , 𝒜        p ≤ 2 * 𝒜        2 * t := by
  have h := Chebyshev.theta_le_log4_mul_x (𝒰               t)
  rw [Chebyshev.theta_eq_sum_primesLE_log, 𝔢                           ] at h
  have : 𝒜        4 = 2 * 𝒜        2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, 𝓬           ]; norm_num
  rw [this] at h
  linarith

lemma log_aux (t : ℝ) (ht : 64 ≤ t) : 𝒜        t + 1 ≤ t / 12 := by
  have h64 : 𝒜        64 = 6 * 𝒜        2 := by
    rw [show (64:ℝ) = 2^6 by norm_num, 𝓬           ]; norm_num
  have h1 := 𝓱                          (x := t / 64) (by positivity)
  rw [𝔂            (by positivity) (by norm_num), h64] at h1
  have := 𝕎                 
  linarith

lemma mertens1 (t : ℕ) (ht : 64 ≤ t) : Sm t ≤ 𝒜        t + cM := by
  have htr : (64:ℝ) ≤ t := by exact_mod_cast ht
  have h1 : (t:ℝ) * Sm t ≤ ∑ p ∈ (range (t+1)).filter 𝒷        ,
      (((t / p : ℕ) : ℝ) * 𝒜        p + 𝒜        p) := by
    unfold Sm
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hp2 : (0:ℝ) < p := by exact_mod_cast hpp.pos
    have hlt := Nat.lt_mul_div_succ t hpp.pos
    have hle : (t:ℝ) ≤ p * (((t / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt.le
    have : (t:ℝ) / p ≤ ((t / p : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hp2]; linarith
    have hl := 𝓽                       p
    calc (t:ℝ) * (𝒜        p / p) = ((t:ℝ) / p) * 𝒜        p := by ring
      _ ≤ (((t / p : ℕ) : ℝ) + 1) * 𝒜        p := mul_le_mul_of_nonneg_right this hl
      _ = _ := by ring
  rw [sum_add_distrib] at h1
  have h2 := sum_div_log_le t
  have h3 := theta_le t
  have h4 := log_fact_le t (by omega)
  have h5 := log_aux t htr
  have htp : (0:ℝ) < t := by linarith
  have key : (t:ℝ) * Sm t ≤ t * (𝒜        t + cM) := by
    unfold cM; nlinarith
  exact le_of_mul_le_mul_left key htp

lemma key_ineq (a b u : ℝ) (ha : 0 < a) (hab : a < b) (hu : -a ≤ u) :
    u / b - 𝒜        b ≤ u / a - 𝒜        a := by
  have hb : 0 < b := by linarith
  have h1 := 𝔚                              (x := b / a) (by positivity)
  rw [𝔂            hb.ne' ha.ne', inv_div] at h1
  have e1 : u / b - u / a = -(u * (b - a)) / (a * b) := by field_simp; ring
  have e2 : 1 - a / b = (b - a) / b := by field_simp
  have h2 : -(u * (b - a)) / (a * b) ≤ (b - a) / b := by
    rw [div_le_div_iff₀ (by positivity) hb]
    have : 0 < b - a := by linarith
    have : -u * (b - a) ≤ a * (b - a) := mul_le_mul_of_nonneg_right (by linarith) this.le
    nlinarith
  linarith

lemma H_step (m : ℕ) (hm : 64 ≤ m) : Hm (m+1) ≤ Hm m := by
  have hS := mertens1 m hm
  have hmr : (64:ℝ) ≤ m := by exact_mod_cast hm
  have ha : 0 < 𝒜        m := 𝔀            (by linarith)
  have hab : 𝒜        m < 𝒜        ((m:ℝ)+1) := Ĵ               (by linarith) (by linarith)
  have hb : 0 < 𝒜        ((m:ℝ)+1) := by linarith
  have K := key_ineq _ _ (cM - Sm m) ha hab (by linarith)
  have hD : -𝒜        (1 - 1 / ((m:ℝ)+1)) ≤ 1 / m := by
    have e : 1 - 1 / ((m:ℝ)+1) = ((m:ℝ)+1)⁻¹ * m := by field_simp; ring
    have := 𝓱                          (x := ((m:ℝ)+1) / m) (by positivity)
    rw [e, 𝔁            (by positivity) (by positivity), ĵ           ]
    rw [𝔂            (by positivity) (by positivity)] at this
    have e2 : ((m:ℝ)+1) / m - 1 = 1 / m := by field_simp; ring
    linarith
  have hinv : 1 / ((m:ℝ)+1) ≤ 1 / m := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hinv0 : 0 ≤ 1 / ((m:ℝ)+1) := by positivity
  have ea : (𝒜        m + cM - Sm m) / 𝒜        m = 1 + (cM - Sm m) / 𝒜        m := by
    field_simp; ring
  unfold Hm
  rw [Lm_succ, Sm_succ]
  push_cast
  rw [ea]
  split_ifs
  · have eb : (𝒜        ((m:ℝ)+1) + cM - (Sm m + 𝒜        ((m:ℝ)+1) / ((m:ℝ)+1)))
        / 𝒜        ((m:ℝ)+1) = 1 + (cM - Sm m) / 𝒜        ((m:ℝ)+1) - 1 / ((m:ℝ)+1) := by
      field_simp; ring
    rw [eb]; linarith
  · have eb : (𝒜        ((m:ℝ)+1) + cM - (Sm m + 0))
        / 𝒜        ((m:ℝ)+1) = 1 + (cM - Sm m) / 𝒜        ((m:ℝ)+1) := by
      field_simp; ring
    rw [eb]; linarith

lemma H_le (n : ℕ) (hn : 64 ≤ n) : Hm n ≤ Hm 64 := by
  induction n, hn using 𝔞                with
  | base => exact le_refl _
  | succ n hn ih => exact le_trans (H_step n hn) ih

lemma log_ge (p q m : ℕ) (hq : 0 < q) (h : 2 ^ m ≤ p ^ q) :
    (m:ℝ) / q * 𝒜        2 ≤ 𝒜        p := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hp : 0 < p := by
    rcases 𝕖                  p with h0 | h0
    · subst h0; rw [zero_pow hq.ne'] at h; have := Nat.one_le_two_pow (n := m); omega
    · exact h0
  have : (m:ℝ) * 𝒜        2 ≤ q * 𝒜        p := by
    rw [← 𝓬           , ← 𝓬           ]
    apply 𝓫               (by positivity)
    exact_mod_cast h
  rw [div_mul_eq_mul_div, div_le_iff₀ hq']
  linarith

lemma filt64 : (𝒯            65).filter 𝒷         =
    {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} := by decide

lemma Q64 : Qm 64 = 770527199232000/5855632691117327 := by
  unfold Qm
  rw [filt64]
  norm_num [prod_insert]

lemma S64 : (419/100 : ℝ) * 𝒜        2 ≤ Sm 64 := by
  unfold Sm
  rw [filt64]
  norm_num [sum_insert]
  have h3 := log_ge 3 2 3 (by norm_num) (by norm_num)
  have h5 := log_ge 5 4 9 (by norm_num) (by norm_num)
  have h7 := log_ge 7 4 11 (by norm_num) (by norm_num)
  have h11 := log_ge 11 3 10 (by norm_num) (by norm_num)
  have h13 := log_ge 13 3 11 (by norm_num) (by norm_num)
  have h17 := log_ge 17 1 4 (by norm_num) (by norm_num)
  have h19 := log_ge 19 1 4 (by norm_num) (by norm_num)
  have h23 := log_ge 23 2 9 (by norm_num) (by norm_num)
  have h29 := log_ge 29 4 19 (by norm_num) (by norm_num)
  have h31 := log_ge 31 4 19 (by norm_num) (by norm_num)
  have h37 := log_ge 37 1 5 (by norm_num) (by norm_num)
  have h41 := log_ge 41 3 16 (by norm_num) (by norm_num)
  have h43 := log_ge 43 3 16 (by norm_num) (by norm_num)
  have h47 := log_ge 47 2 11 (by norm_num) (by norm_num)
  have h53 := log_ge 53 3 17 (by norm_num) (by norm_num)
  have h59 := log_ge 59 4 23 (by norm_num) (by norm_num)
  have h61 := log_ge 61 4 23 (by norm_num) (by norm_num)
  norm_num at h3 h5 h7 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 h47 h53 h59 h61
  have := 𝔒                 
  linarith

lemma H64 : Hm 64 ≤ 𝒜        3 := by
  have hL : Lm 64 = -𝒜        (Qm 64) := by
    rw [Qm_eq_exp, 𝕯           ]; ring
  have hl2 := 𝔒                 
  have hl2' := 𝕎                 
  have hℓ : 𝒜        64 = 6 * 𝒜        2 := by
    rw [show (64:ℝ) = 2^6 by norm_num, 𝓬           ]; norm_num
  have hℓpos : 0 < 𝒜        64 := by rw [hℓ]; linarith
  have hS := S64
  have hX : (𝒜        64 + cM - Sm 64) / 𝒜        64 ≤ 0.44 - 1/64 := by
    rw [div_le_iff₀ hℓpos]; unfold cM; rw [hℓ]; linarith
  have hE : 𝓰        0.44 ≤ 3 * 𝒜        64 * (770527199232000/5855632691117327) := by
    have e : 𝓰        (0.44:ℝ) = 𝓰        0.055 ^ 8 := by rw [← 𝕘               ]; norm_num
    have h1 : 𝓰        0.055 ≤ 1 / (1 - 0.055) :=
      ľ                                      (by norm_num) (by norm_num)
    have h2 : 𝓰        0.055 ^ 8 ≤ (1 / (1 - 0.055)) ^ 8 :=
      pow_le_pow_left₀ (𝕰            _).le h1 8
    rw [e, hℓ]
    norm_num at h2 ⊢
    linarith
  have hlog : (0.44:ℝ) ≤ 𝒜        3 + 𝒜        (𝒜        64)
      + 𝒜        (770527199232000/5855632691117327) := by
    have := 𝓫               (𝕰            _) hE
    rw [𝕯           , 𝔁            (by positivity) (by norm_num),
      𝔁            (by norm_num) hℓpos.ne'] at this
    exact this
  unfold Hm
  rw [hL, Q64]
  simp only [𝔍             ]
  linarith

lemma big (n : ℕ) (hn : 64 ≤ n) : 1 / (3 * 𝒜        n) ≤ Qm n := by
  have hH := le_trans (H_le n hn) H64
  have hS := mertens1 n hn
  have hnr : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hlogpos : 0 < 𝒜        n := 𝔀            (by linarith)
  have hnn : 0 ≤ (𝒜        n + cM - Sm n) / 𝒜        n := div_nonneg (by linarith) hlogpos.le
  have h1n : 0 ≤ 1 / (n:ℝ) := by positivity
  have hL : Lm n ≤ 𝒜        3 + 𝒜        (𝒜        n) := by unfold Hm at hH; linarith
  rw [Qm_eq_exp]
  have e : 1 / (3 * 𝒜        n) = 𝓰        (-(𝒜        3 + 𝒜        (𝒜        n))) := by
    rw [𝕱           , Ŀ           , 𝓙            (by norm_num), 𝓙            hlogpos]
    rw [one_div]
  rw [e]
  exact 𝕩.mpr               (by linarith)

lemma small (a b : ℕ) (qb r : ℝ) (hQ : Qm b = qb) (hr : r ≤ 𝒜        a) (hrpos : 0 < r)
    (h : 1 ≤ 3 * r * qb) (n : ℕ) (han : a ≤ n) (hnb : n ≤ b) :
    1 / (3 * 𝒜        n) ≤ Qm n := by
  have ha : (a:ℝ) ≤ n := by exact_mod_cast han
  have hapos : 0 < (a:ℝ) := by
    rcases 𝕖                  a with h0 | h0
    · subst h0; simp at hr; linarith
    · exact_mod_cast h0
  have hlog : 𝒜        a ≤ 𝒜        n := 𝓫               hapos ha
  calc 1 / (3 * 𝒜        n) ≤ 1 / (3 * r) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ qb := by rw [div_le_iff₀ (by positivity)]; linarith
    _ = Qm b := hQ.symm
    _ ≤ Qm n := Qm_anti n b hnb

lemma Q4 : Qm 4 = 1/3 := by
  unfold Qm
  rw [show (𝒯            (4+1)).filter 𝒷         = {2,3} by decide]
  norm_num [prod_insert]

lemma Q10 : Qm 10 = 8/35 := by
  unfold Qm
  rw [show (𝒯            (10+1)).filter 𝒷         = {2,3,5,7} by decide]
  norm_num [prod_insert]

lemma Q42 : Qm 42 = 19110297600/131710070791 := by
  unfold Qm
  rw [show (𝒯            (42+1)).filter 𝒷         = {2,3,5,7,11,13,17,19,23,29,31,37,41} by decide]
  norm_num [prod_insert]

lemma main (n : ℕ) (hn : 3 ≤ n) : 1 / (3 * 𝒜        n) ≤ Qm n := by
  have hl2 := 𝔒                 
  rcases le_or_gt n 4 with h4 | h4
  · have := log_ge 3 2 3 (by norm_num) (by norm_num)
    norm_num at this
    exact small 3 4 (1/3) 1.03 Q4 (by push_cast; linarith) (by norm_num) (by norm_num) n hn h4
  rcases le_or_gt n 10 with h10 | h10
  · have := log_ge 5 4 9 (by norm_num) (by norm_num)
    norm_num at this
    exact small 5 10 (8/35) 1.5 Q10 (by push_cast; linarith) (by norm_num) (by norm_num) n
      (by omega) h10
  rcases le_or_gt n 42 with h42 | h42
  · have := log_ge 11 3 10 (by norm_num) (by norm_num)
    norm_num at this
    exact small 11 42 _ 2.3 Q42 (by push_cast; linarith) (by norm_num) (by norm_num) n
      (by omega) h42
  rcases le_or_gt n 64 with h64 | h64
  · have := log_ge 43 3 16 (by norm_num) (by norm_num)
    norm_num at this
    exact small 43 64 _ 3 Q64 (by push_cast; linarith) (by norm_num) (by norm_num) n
      (by omega) h64
  exact big n h64.le

end OMA_M3

section PrimeNumberTheorem

/-
The weak prime number theorem via the Wiener-Ikehara theorem is ported from the PrimeNumberTheoremAnd project,
  https://github.com/AlexKontorovich/PrimeNumberTheoremAnd , commit 55270df807,
by Alex Kontorovich, Terence Tao and the project's contributors, used under the Apache License 2.0.
Files used, in this order (each in its own section below):
  PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean
  PrimeNumberTheoremAnd/Mathlib/Analysis/Asymptotics/Asymptotics.lean
  PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean
  PrimeNumberTheoremAnd/Sobolev.lean
  PrimeNumberTheoremAnd/Fourier.lean
  PrimeNumberTheoremAnd/SmoothExistence.lean
  PrimeNumberTheoremAnd/Wiener.lean (up to and including theorem WeakPNT)
  PrimeNumberTheoremAnd/Consequences.lean (only add_isLittleO'', WeakPNT' and WeakPNT'')
Modifications: imports merged into the single import above; blueprint annotations and all
attributes (blueprint, ext, continuity, fun_prop, gcongr, norm_cast) and option settings removed,
with the call sites that relied on them adjusted (an explicit CS.ext lemma, explicit continuity
facts handed to fun_prop, an explicit monotonicity step in place of gcongr); the proofs of
second_fourier and limiting_cor_aux were rewritten so that they compile without the
backward.isDefEq.respectTransparency option; four unproved and unused lemmas of Wiener.lean
(prelim_decay_2, prelim_decay_3, decay_alt and the definition AbsolutelyContinuous) were deleted.
-/

-- Ported from PrimeNumberTheoremAnd: Mathlib/Algebra/Notation/Support.lean, Mathlib/Analysis/Asymptotics/Asymptotics.lean, Mathlib/Analysis/SpecialFunctions/Log/Basic.lean
section PNTX_Base

namespace Function

variable {α : Type*} [Zero α]

end Function


open Filter Topology

namespace Asymptotics

variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}

variable [Norm E] [Norm F] [Norm G]

variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
  [NormedAddCommGroup E''] [NormedAddCommGroup F''] [NormedAddCommGroup G''] [SeminormedRing R]
  [SeminormedRing R']


-- to replace existing `isLittleO_const_id_atTop`
-- to replace existing `isLittleO_const_id_atBot`
theorem _root_.Filter.Eventually.natCast {f : ℝ → Prop} (hf : ∀ᶠ x in atTop, f x) :
    ∀ᶠ n : ℕ in atTop, f n :=
  tendsto_natCast_atTop_atTop.eventually hf

theorem IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

end Asymptotics


open Filter Real

/-- log^b x / x^a goes to zero at infinity if a is positive. -/
theorem Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end PNTX_Base

-- Ported from PrimeNumberTheoremAnd: Sobolev.lean
section PNTX_Sobolev

open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

theorem CS.ext {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : CS n E}
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ 𝓼             (Set.Ioo (-2) (2)) 1

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

section lemmas

noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)

lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const

omit [NormedSpace ℝ E] in
lemma tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)

end lemmas

namespace CS

variable {f : CS n E} {R x v : ℝ}

instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun

instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩

def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2

instance : Neg (CS n E) where neg := neg

@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl

def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩

instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul

@[simp] lemma smul_apply : (R • f) x = R • f x := rfl

lemma continuous (f : CS n E) : Continuous f := f.h1.continuous

noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv

lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  refine CS.ext (funext fun x => ?_) ; exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  refine CS.ext (funext fun v => ?_) ; by_cases hR : R = 0
  · simp [hR, scale, deriv]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv

lemma deriv_scale' {f : CS (n + 1) E} :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]

lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • _root_.deriv f (R⁻¹ • x)) x := by
  convert hasDerivAt (f.scale R) x ; rw [deriv_scale'] ; rfl

lemma tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]

lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩

end CS

namespace trunc

instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS

lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)

lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x

lemma zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))

@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds

end trunc

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous

lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]

noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt

def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

instance : Sub (W1 n E) where sub := sub

lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih => simpa [iteratedDeriv_succ'] using! ih (f := SchwartzMap.derivCLM ℝ ℂ f)

noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f : W21}

noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))

noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz

def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

instance : Coe (CS 2 ℂ) W21 where coe := ofCS2

instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩

instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f

lemma hf (f : W21) : Integrable f := f.integrable zero_le_two

lemma hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two

lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl

end W21

theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by

  -- Definitions
  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv

  -- Properties of h
  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    convert! CS.hasDerivAt_scale (g : CS 2 ℝ) R v |>.const_sub 1 using 1
    simp [h', CS.deriv_scale', show g.deriv.toFun = deriv g.toFun from rfl]
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v

  -- Proof
  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

  · let F R v := ‖h R v * f v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1] ; convert! (l5.add l7).deriv using 1 ; ring
      simp_rw [this, F]

    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [𝖕               ,
        𝖓                 , norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g' =ᶠ[𝓝 0] 0 := by convert! ← g.zero.deriv ; exact deriv_const' _
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by convert! ← evg'.deriv ; exact deriv_const' _
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · simpa [h] using! ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4

end PNTX_Sobolev

-- Ported from PrimeNumberTheoremAnd: Fourier.lean
section PNTX_Fourier

open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

section lemmas

@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp (by simp [Circle.norm_coe])

@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

noncomputable def e (u : ℝ) : ℝ →ᵇ ℂ where
  toFun v := 𝐞 (-v * u)
  map_bounded' :=
    ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by simp [Circle.norm_coe, one_add_one_eq_two])⟩

@[simp] lemma e_apply (u : ℝ) (v : ℝ) : e u v = 𝐞 (-v * u) := rfl

@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]

@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x

@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x

@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u

end lemmas

theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f := f.differentiable
  have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf, l1, add_mul, 𝕏                  f.hf' l5 f.hf'', 𝕏                  f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

@[simp] lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv

end PNTX_Fourier

-- Ported from PrimeNumberTheoremAnd: SmoothExistence.lean
section PNTX_Smooth

open MeasureTheory Set Real
open scoped ContDiff

lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    𝓼             (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ 𝓼             (Set.Ioo a d) 1 ∧
    (𝒱                Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, 𝕺          , 𝕼          , Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, 𝕻          ]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, 𝕺          , 𝕻          , 𝕼          ] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [𝖄                          , ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [𝖈                   , ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]



end PNTX_Smooth

-- Ported from PrimeNumberTheoremAnd: Wiener.lean (up to and including theorem WeakPNT)
section PNTX_Wiener

-- note: the opening of ArithmeticFunction introduces a notation σ that seems
-- impossible to hide, and hence parameters that are traditionally called σ will
-- have to be called σ' instead in this file.

open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate

variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]



noncomputable
def nterm (f : ℕ → ℂ) (σ' : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else ‖f n‖ / n ^ σ'

lemma nterm_eq_norm_term {f : ℕ → ℂ} : nterm f σ' n = ‖term f σ' n‖ := by
  by_cases h : n = 0 <;> simp [nterm, term, h]

theorem norm_term_eq_nterm_re (s : ℂ) :
    ‖term f s n‖ = nterm f (s.re) n := by
  simp only [nterm, term, apply_ite (‖·‖), norm_zero, norm_div]
  apply ite_congr rfl (fun _ ↦ rfl)
  intro h
  congr
  refine norm_natCast_cpow_of_pos (by omega) s

lemma hf_coe1 (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hσ : 1 < σ') :
    ∑' i, (‖term f σ' i‖₊ : ENNReal) ≠ ⊤ := by
  simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, ← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]

instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
instance instBorelSpace : BorelSpace Circle :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)


lemma first_fourier_aux1 (hψ : AEMeasurable ψ) {x : ℝ} (n : ℕ) : AEMeasurable fun (u : ℝ) ↦
    (‖fourierChar (-(u * ((1 : ℝ) / ((2 : ℝ) * π) * (n / x).log))) • ψ u‖ₑ : ENNReal) := by
  fun_prop

lemma first_fourier_aux2a :
    (2 : ℂ) * π * -(y * (1 / (2 * π) * 𝒜        ((n) / x))) = -(y * ((n) / x).log) := by
  calc
    _ = -(y * (((2 : ℂ) * π) / (2 * π) * 𝒜        ((n) / x))) := by ring
    _ = _ := by rw [div_self (by norm_num), one_mul]

lemma first_fourier_aux2 (hx : 0 < x) (n : ℕ) :
    term f σ' n * 𝐞 (-(y * (1 / (2 * π) * 𝒜        (n / x)))) • ψ y =
    term f (σ' + y * I) n • (ψ y * x ^ (y * I)) := by
  by_cases hn : n = 0
  · simp [term, hn]
  simp only [term, hn, ↓reduceIte]
  calc
    _ = (f n * (cexp ((2 * π * -(y * (1 / (2 * π) * 𝒜        (n / x)))) * I) /
        ↑((n : ℝ) ^ σ'))) • ψ y := by
      rw [Circle.smul_def, fourierChar_apply, ofReal_cpow (by norm_num)]
      simp only [one_div, mul_inv_rev, mul_neg, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_inv,
        neg_mul, smul_eq_mul, ofReal_natCast]
      ring
    _ = (f n * (x ^ (y * I) / n ^ (σ' + y * I))) • ψ y := by
      congr 2
      have l1 : 0 < (n : ℝ) := by simpa using 𝓭.mpr                   hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [𝓎                    l1, 𝓉                           l2, 𝓉                           l3]
      push_cast
      simp_rw [← 𝖘              ]
      congr 1
      rw [first_fourier_aux2a, 𝔂            l1.ne.symm hx.ne.symm]
      push_cast
      rw [𝔵                  hx.le]
      ring
    _ = _ := by simp ; group

lemma first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
    ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
    ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by

  calc
    _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * 𝒜        (n / x)))) • ψ v := by
      simp only [ĺ              ]
      simp only [one_div, mul_inv_rev, RCLike.inner_apply', conj_trivial]
    _ = ∑' n, ∫ (v : ℝ), term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * 𝒜        (n / x)))) • ψ v := by
      simp [integral_const_mul]
    _ = ∫ (v : ℝ), ∑' n, term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * 𝒜        (n / x)))) • ψ v := by
      refine (integral_tsum ?_ ?_).symm
      · refine fun _ ↦ AEMeasurable.aestronglyMeasurable ?_
        have := hsupp.aemeasurable
        fun_prop
      · simp only [enorm_mul]
        simp_rw [lintegral_const_mul'' _ (first_fourier_aux1 hsupp.aemeasurable _)]
        calc
          _ = (∑' (i : ℕ), ‖term f σ' i‖ₑ) * ∫⁻ (a : ℝ), ‖ψ a‖ₑ ∂volume := by
            simp [ENNReal.tsum_mul_right, enorm_eq_nnnorm]
          _ ≠ ⊤ := ENNReal.mul_ne_top (hf_coe1 hf hσ)
            (ne_top_of_lt hsupp.2)
    _ = _ := by
      congr 1; ext y
      simp_rw [mul_assoc (LSeries _ _), ← smul_eq_mul (a := (LSeries _ _)), LSeries]
      rw [← Summable.tsum_smul_const]
      · simp_rw [first_fourier_aux2 hx]
      · apply Summable.of_norm
        convert hf σ' hσ with n
        rw [norm_term_eq_nterm_re]
        simp



lemma second_fourier_integrable_aux1a (hσ : 1 < σ') :
    IntegrableOn (fun (x : ℝ) ↦ cexp (-((x : ℂ) * ((σ' : ℂ) - 1)))) (Ici (-𝒜        x)) := by
  norm_cast
  suffices IntegrableOn (fun (x : ℝ) ↦ (rexp (-(x * (σ' - 1))))) (Ici (-x.log)) _ from this.ofReal
  simp_rw [fun (a x : ℝ) ↦ (by ring : -(x * a) = -a * x)]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_integrable_aux1 (hcont : Measurable ψ) (hsupp : Integrable ψ) (hσ : 1 < σ') :
    let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici (-𝒜        x))).prod volume
    Integrable (𝔓                fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable
    -- `Multiplicative.ofAdd x` is definitionally `x`; unfold it by `change` since `fun_prop`
    -- does not see through it.
    change Measurable (𝔓                fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
      (𝐞 (-(a * (u / (2 * π)))) : ℂ) • ψ a)
    simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, smul_eq_mul]
    fun_prop
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, 𝔓               ]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2

lemma second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-𝒜        x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [𝓴               ]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(𝒜        x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(𝒜        x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [𝓉                           (ofReal_ne_zero.mpr (ne_of_gt hx)), 𝔵                  hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [𝖚                _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring

lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), 𝓰        (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by

  conv in ↑(rexp _) * _ => { rw [ĸ                   , ← smul_eq_mul, ← integral_smul] }
  rw [𝕵                                   ]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t
  simp only [Circle.smul_def, Ļ                     , smul_eq_mul]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  simp_rw [← mul_assoc]
  rw [integral_mul_const]
  congr 1
  push_cast
  simp_rw [← 𝖙              ]
  have (u : ℝ) :
      -↑u * (↑σ' - 1) + 2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [𝖗              , c, sub_ne_zero.mpr hσ.ne]
  let f' (u : ℝ) := cexp (c * u)
  let f := fun (u : ℝ) ↦ (f' u) / c
  have hderiv : ∀ u ∈ Ici (-𝒜        x), HasDerivAt f (f' u) u := by
    intro u _
    rw [show f' u = cexp (c * u) * (c * 1) / c by simp only [f']; field_simp]
    exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    suffices Tendsto (fun (x : ℝ) ↦ ‖cexp (c * ↑x)‖ / ‖c‖) atTop (𝓝 (0 / ‖c‖)) by
      simpa [f, f'] using this
    apply Filter.Tendsto.div_const
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [𝓴               , mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx



lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)

lemma decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [𝓥               , abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [𝖉                     _ 1, 𝖊                   , 𝔨                  ] at key
  rw [F_sub f.hf (f.hf''.const_mul (1 / (4 * ↑π ^ 2)))] at key
  rw [← div_eq_mul_inv, le_div_iff₀ l1, mul_comm, l2, ← norm_mul, key, sub_eq_add_neg]
  apply norm_add_le _ _ |>.trans
  change _ ≤ W21.norm _
  rw [norm_neg, F_mul, norm_mul, W21.norm]
  gcongr <;> apply VectorFourier.norm_fourierIntegral_le_integral_norm

lemma decay_bounds_cor (ψ : W21) :
    ∃ C : ℝ, ∀ u, ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
  simpa only [div_eq_mul_inv] using ⟨_, decay_bounds_key ψ⟩

lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

lemma W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) :
    Integrable fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c) := by
  have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
    simpa using! (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume := by
    apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
  obtain ⟨C, h⟩ := decay_bounds_cor ψ
  apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C / (1 + (u / c) ^ 2)) (l1 C) l2 ?_
  apply Eventually.of_forall (fun x => h _)





lemma continuous_LSeries_aux (hf : Summable (nterm f σ')) :
    Continuous fun x : ℝ => LSeries f (σ' + x * I) := by

  have l1 i : Continuous fun x : ℝ ↦ term f (σ' + x * I) i := by
    by_cases h : i = 0
    · simpa [h] using continuous_const
    · simpa [h] using! continuous_const.div (continuous_const.cpow (by fun_prop) (by simp [h]))
        (fun x => by simp [h])
  have l2 n (x : ℝ) : ‖term f (σ' + x * I) n‖ = nterm f σ' n := by
    by_cases h : n = 0
    · simp [h, nterm]
    · simp [h, nterm, cpow_add _ _ (Nat.cast_ne_zero.mpr h),
        𝖔                                (𝔔                  h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))

-- Here compact support is used but perhaps it is not necessary
lemma limiting_fourier_aux (hG' : 𝓓        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) (σ' : ℝ)
    (hσ' : 1 < σ') :
    ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
    A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ)
      (u / (2 * π)) = ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I) := by
  have hint : Integrable ψ := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
  have l3 : 0 < x := zero_lt_one.trans_le hx
  have l1 (σ') (hσ' : 1 < σ') := first_fourier hf hint l3 hσ'
  have l2 (σ') (hσ' : 1 < σ') := second_fourier ψ.h1.continuous.measurable hint l3 hσ'
  have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [l3])
  have l6 : Continuous fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    apply ((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8
  have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
  have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := by
    intro h ; have := congr_arg 𝖒          h ; simp at this ; linarith
  have l7 : Continuous fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    simp only [one_div, ← mul_assoc]
    refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
    fun_prop
  have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    apply l7.integrable_of_hasCompactSupport
    exact ψ.h2.mul_left.mul_right.mul_left.mul_left

  simp_rw [l1 σ' hσ', l2 σ' hσ', ← integral_const_mul, ← integral_sub l4 l5]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
  simp_rw [hG' e1, sub_mul, ← mul_assoc]
  simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
    mul_eq_zero, I_ne_zero, or_false]
  left ; left
  field_simp [e2]
  norm_cast
  simp [mul_assoc, ← rpow_add l3]

section nabla

variable {α E : Type*} [OfNat α 1] [Add α] [Sub α] {u : α → ℂ}

def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ 𝒯            n, u i

def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n

/- `nnabla` is the backward difference `u n - u (n+1)`; kept alongside `nabla`
   for summation-by-parts identities that prefer that orientation. -/
def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)

def shift (u : α → E) (n : α) : E := u (n + 1)

@[simp] lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]

lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, 𝔩                    ]

@[simp] lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, 𝔅                   ]

lemma neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])

lemma cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => 𝓊                 (fun i _ => hu i)

omit [Sub α] in
lemma neg_nabla [Ring E] {u : α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla, nnabla]

omit [Sub α] in
@[simp] lemma nabla_mul [Ring E] {u : α → E} {c : E} : nabla (fun n => c * u n) = c • nabla u := by
  ext n ; simp [nabla, mul_sub]

omit [Sub α] in
@[simp] lemma nnabla_mul [Ring E] {u : α → E} {c : E} :
    nnabla (fun n => c * u n) = c • nnabla u := by
  ext n ; simp [nnabla, mul_sub]

end nabla

lemma Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, sum_range_add, sum_range_one, add_comm 1] ; rfl

lemma Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, 𝔅                   , add_comm]

lemma summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ 𝒯            (n + 1), A (x + 1) * b x = ∑ x ∈ 𝒯            n,
      A (x + 1) * b x + A (n + 1) * b n :=
    Finset.sum_shift_back
  have l2 : ∑ x ∈ 𝒯            (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ 𝒯            n,
      A (x + 1) * b (x + 1) :=
    Finset.sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, 𝓘                     , l1, l2, shift,
    mul_sub]
  abel

lemma summation_by_parts' {E : Type*} [Ring E] {a b : ℕ → E} {n : ℕ} :
    cumsum (a * b) (n + 1) = cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * nabla b) n := by
  simpa using! summation_by_parts (a := a) (b := b) (A := cumsum a) (by simp)

lemma summation_by_parts'' {E : Type*} [Ring E] {a b : ℕ → E} :
    shift (cumsum (a * b)) = shift (cumsum a) * b - cumsum (shift (cumsum a) * nabla b) := by
  ext n ; apply summation_by_parts'

lemma summable_iff_bounded {u : ℕ → ℝ} (hu : 0 ≤ u) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  have l1 : (cumsum u =O[atTop] 1) ↔ _ := isBigO_one_nat_atTop_iff
  have l2 n : ‖cumsum u n‖ = cumsum u n := by simpa using cumsum_nonneg hu n
  simp only [BoundedAtFilter, l1, l2]
  constructor <;> intro ⟨C, h1⟩
  · exact ⟨C, fun n => sum_le_hasSum _ (fun i _ => hu i) h1⟩
  · exact summable_of_sum_range_le hu h1

lemma Filter.EventuallyEq.summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.summable, huv.symm.summable, h]

lemma BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }

lemma BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
    BoundedAtFilter atTop (fun n => u (n + N)) ↔ BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, norm_eq_abs, Pi.one_apply,
    eventually_atTop]
  constructor <;> intro ⟨C, n₀, h⟩ <;> use C
  · refine ⟨n₀ + N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (m := N) (n := n) (by grind)
    exact h _ <| Nat.add_le_add_iff_right.mp hn
  · exact ⟨n₀, fun n hn => h _ (by grind)⟩

lemma summable_iff_bounded' {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  obtain ⟨N, hu⟩ := eventually_atTop.mp hu
  have e2 : cumsum (fun i ↦ u (i + N)) = fun n => cumsum u (n + N) - cumsum u N := by
    ext n ; simp_rw [cumsum, add_comm _ N, Ā                   ] ; ring
  rw [← summable_nat_add_iff N, summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n), e2]
  simp_rw [sub_eq_add_neg, BoundedAtFilter.add_const, BoundedAtFilter.comp_add]

lemma bounded_of_shift {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N + 1, fun n hn => ?_⟩
  simp only [shift] at hC
  have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  simpa [r2] using hC (n - 1) r1

lemma dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift] using! 𝔏                  ha) (sub_nonneg.mpr hb)
  rw [summable_iff_bounded (mul_nonneg ha hb)]
  rw [summable_iff_bounded' l1] at h
  apply bounded_of_shift
  simpa only [summation_by_parts'', sub_eq_add_neg, neg_cumsum, ← mul_neg, neg_nabla]
    using hAb.add h

lemma exists_antitone_of_eventually {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, u (n + 1) ≤ u n) :
    ∃ v : ℕ → ℝ, range v ⊆ range u ∧ Antitone v ∧ v =ᶠ[atTop] u := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let v (n : ℕ) := u (if n < N then N else n)
  refine ⟨v, ?_, ?_, ?_⟩
  · exact fun x ⟨n, hn⟩ => ⟨if n < N then N else n, hn⟩
  · refine antitone_nat_of_succ_le (fun n => ?_)
    by_cases h : n < N
    · by_cases h' : n + 1 < N <;> simp [v, h, h']
      have : n + 1 = N := by linarith
      simp [this]
    · have : ¬(n + 1 < N) := by linarith
      simp only [this, ↓reduceIte, h, ge_iff_le, v] ; apply hN ; linarith
  · have : ∀ᶠ n in atTop, ¬(n < N) := by simpa using ⟨N, fun b hb => by linarith⟩
    filter_upwards [this] with n hn ; simp [v, hn]

lemma summable_inv_mul_log_sq : Summable (fun n : ℕ => (n * (𝒜        n) ^ 2)⁻¹) := by
  let u (n : ℕ) := (n * (𝒜        n) ^ 2)⁻¹
  have l7 : ∀ᶠ n : ℕ in atTop, 1 ≤ 𝒜        n :=
    tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have l8 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have l9 : ∀ᶠ n in atTop, u (n + 1) ≤ u n := by
    filter_upwards [l7, l8] with n l2 l8; dsimp [u]; gcongr <;> simp
  obtain ⟨v, l1, l2, l3⟩ := exists_antitone_of_eventually l9
  rw [summable_congr_ae l3.symm]
  have l4 (n : ℕ) : 0 ≤ v n := by obtain ⟨k, hk⟩ := l1 ⟨n, rfl⟩ ; rw [← hk] ; positivity
  apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a ↦ l2 a)).mp
  suffices this : ∀ᶠ k : ℕ in atTop, 2 ^ k * v (2 ^ k) = ((k : ℝ) ^ 2)⁻¹ * ((𝒜        2) ^ 2)⁻¹ by
    exact (summable_congr_ae this).mpr <| (ĭ.mpr                         one_lt_two).mul_right _
  have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5, l8] with k l5 l8
  simp only [l5, mul_inv_rev, Nat.cast_pow, 𝔍             , log_pow, u]
  field_simp

lemma tendsto_mul_add_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)

lemma isLittleO_const_of_tendsto_atTop {α : Type*} [Preorder α] (a : ℝ) {f : α → ℝ}
    (hf : Tendsto f atTop atTop) : (fun _ => a) =o[atTop] f := by
  simp [tendsto_norm_atTop_atTop.comp hf]

lemma isLittleO_mul_add_sq (a b : ℝ) : (fun x => a * x + b) =o[atTop] (fun x => x ^ 2) := by
  apply IsLittleO.add
  · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
  · apply isLittleO_const_of_tendsto_atTop _ <| tendsto_pow_atTop (by linarith)

lemma log_mul_add_isBigO_log {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x => 𝒜        (a * x + b)) =O[atTop] 𝒜        := by
  apply IsBigO.of_bound (2 : ℕ)
  have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := tendsto_atTop.mp tendsto_log_atTop 0
  have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
    tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
  have l1 : ∀ᶠ x : ℝ in atTop, a * x + b ≤ x ^ 2 := by
    filter_upwards [(isLittleO_mul_add_sq a b).eventuallyLE, l5] with x r2 l5
    simpa [abs_eq_self.mpr (zero_le_one.trans l5)] using r2
  filter_upwards [l1, l2, l3, l5] with x l1 l2 l3 l5
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, 𝓬           ] using
    𝓫               (by linarith) l1

lemma isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    𝒜        =O[atTop] (fun x => 𝒜        (a * x + b)) := by
  convert! (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  ext x
  simp only [𝔨                  ]
  congr
  field_simp
  simp

lemma log_isbigo_log_div {d : ℝ} (hb : 0 < d) :
    (fun n ↦ 𝒜        n) =O[atTop] (fun n ↦ 𝒜        (n / d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp

lemma Asymptotics.IsBigO.add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
    f =O[atTop] (f + g) := by
  rw [isLittleO_iff] at h ; specialize h (c := 2⁻¹) (by norm_num)
  rw [isBigO_iff'']
  refine ⟨2⁻¹, by norm_num, ?_⟩
  filter_upwards [h] with x h
  simp only [norm_eq_abs, Pi.add_apply] at h ⊢
  calc _ = |f x| - 2⁻¹ * |f x| := by ring
       _ ≤ |f x| - |g x| := by linarith
       _ ≤ |(|f x| - |g x|)| := le_abs_self _
       _ ≤ _ := by rw [← sub_neg_eq_add, ← abs_neg (g x)] ; exact abs_abs_sub_abs_le (f x) (-g x)

lemma Asymptotics.IsBigO.sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h

lemma log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ 𝒜        x ^ 2) =O[atTop] (fun x ↦ a + 𝒜        (x / b) ^ 2) := by
  apply (log_isbigo_log_div hb).sq.trans ; simp_rw [add_comm a]
  refine IsBigO.add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

theorem log_add_div_isBigO_log (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x ↦ 𝒜        ((x + a) / b)) =O[atTop] fun x ↦ 𝒜        x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a / b) using 3 ; ring

lemma log_add_one_sub_log_le {x : ℝ} (hx : 0 < x) : nabla 𝒜        x ≤ x⁻¹ := by
  have l1 : ContinuousOn 𝒜        (Icc x (x + 1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
  have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt 𝒜        t⁻¹ t :=
    𝔎                   (by linarith [ht.1])
  obtain ⟨t, ⟨ht1, _⟩, htx⟩ := exists_hasDerivAt_eq_slope 𝒜        (·⁻¹) (by linarith) l1 l2
  simp only [add_sub_cancel_left, div_one] at htx
  rw [nabla, ← htx, inv_le_inv₀ (by linarith) hx]
  exact ht1.le

lemma nabla_log_main : nabla 𝒜        =O[atTop] fun x ↦ 1 / x := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with x l1
  have l2 : log x ≤ log (x + 1) := log_le_log l1 (by linarith)
  simpa [nabla, abs_eq_self.mpr l1.le, abs_eq_self.mpr (sub_nonneg.mpr l2)] using
    log_add_one_sub_log_le l1

lemma nabla_log {b : ℝ} (hb : 0 < b) :
    nabla (fun x => 𝒜        (x / b)) =O[atTop] (fun x => 1 / x) := by
  refine EventuallyEq.trans_isBigO ?_ nabla_log_main
  filter_upwards [eventually_gt_atTop 0] with x l2
  rw [nabla, log_div (by linarith) (by linarith), log_div l2.ne.symm (by linarith), nabla] ; ring

lemma nnabla_mul_log_sq (a : ℝ) {b : ℝ} (hb : 0 < b) :
    nabla (fun x => x * (a + 𝒜        (x / b) ^ 2)) =O[atTop] (fun x => 𝒜        x ^ 2) := by

  have l1 : nabla (fun n => n * (a + 𝒜        (n / b) ^ 2)) = fun n =>
      a + 𝒜        ((n + 1) / b) ^ 2 +
        (n * (𝒜        ((n + 1) / b) ^ 2 - 𝒜        (n / b) ^ 2)) := by
    ext n ; simp [nabla] ; ring
  have l2 := (isLittleO_const_of_tendsto_atTop a
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
  have l3 := (log_add_div_isBigO_log 1 hb).sq
  have l4 : (fun x => 𝒜        ((x + 1) / b) + 𝒜        (x / b)) =O[atTop] 𝒜        := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (𝒜        x * (1 / x))) =ᶠ[atTop] 𝒜        := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (𝒜        n * (1 / n))) =O[atTop] (fun n ↦ (𝒜        n) ^ 2) :=
    e2.trans_isBigO
      (by simpa using! (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto 𝓛                     )

  simp_rw [l1, _root_.sq_sub_sq]
  exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))

lemma nnabla_bound_aux1 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => x * (a + 𝒜        (x / b) ^ 2)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
    (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

lemma nnabla_bound_aux2 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, 0 < x * (a + 𝒜        (x / b) ^ 2) :=
  (nnabla_bound_aux1 a hb).eventually (eventually_gt_atTop 0)

lemma Real.log_eventually_gt_atTop (a : ℝ) :
    ∀ᶠ x in atTop, a < 𝒜        x :=
  𝓛.eventually                      (eventually_gt_atTop a)

/-- Should this be a gcongr lemma? -/
theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [𝓥               ]
  apply abs_le_abs hxy
  linarith

lemma nnabla_bound_aux {x : ℝ} (hx : 0 < x) :
    nnabla (fun n ↦ 1 / (n * ((2 * π) ^ 2 + 𝒜        (n / x) ^ 2))) =O[atTop]
    (fun n ↦ 1 / (𝒜        n ^ 2 * n ^ 2)) := by

  let d n : ℝ := n * ((2 * π) ^ 2 + 𝒜        (n / x) ^ 2)
  change (fun x_1 ↦ nnabla (fun n ↦ 1 / d n) x_1) =O[atTop] _

  have l2 : ∀ᶠ n in atTop, 0 < d n := (nnabla_bound_aux2 ((2 * π) ^ 2) hx)
  have l3 : ∀ᶠ n in atTop, 0 < d (n + 1) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually l2
  have l1 : ∀ᶠ n : ℝ in atTop,
      nnabla (fun n ↦ 1 / d n) n = (d (n + 1) - d n) * (d n)⁻¹ * (d (n + 1))⁻¹ := by
    filter_upwards [l2, l3] with n l2 l3
    rw [nnabla, one_div, one_div, inv_sub_inv l2.ne.symm l3.ne.symm, div_eq_mul_inv, mul_inv,
      mul_assoc]

  have l4 : (fun n => (d n)⁻¹) =O[atTop] (fun n => (n * (𝒜        n) ^ 2)⁻¹) := by
    apply IsBigO.inv_rev
    · refine (isBigO_refl _ _).mul <| (log_sq_isbigo_mul hx)
    · filter_upwards [Real.log_eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx'
      rw [← not_imp_not]
      intro _
      positivity
  have l5 : (fun n => (d (n + 1))⁻¹) =O[atTop] (fun n => (n * (𝒜        n) ^ 2)⁻¹) := by
    refine IsBigO.trans ?_ l4
    rw [isBigO_iff]; use 1
    have e3 : ∀ᶠ n in atTop, d n ≤ d (n + 1) := by
      filter_upwards [eventually_ge_atTop x] with n hn
      have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
      have : 0 ≤ n := hx.le.trans hn
      simp only [d]
      gcongr <;> simp [𝓪              , *]
    filter_upwards [l2, l3, e3] with n e1 e2 e3
    simp_rw [one_mul]
    exact norm_lt_norm_of_nonneg _ _ (inv_nonneg.mpr e2.le) (inv_anti₀ e1 e3)

  have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (𝒜        n) ^ 2) := by
    simpa [d, nabla] using! (nnabla_mul_log_sq ((2 * π) ^ 2) hx)

  apply EventuallyEq.trans_isBigO l1

  apply ((l6.mul l4).mul l5).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop 2, Real.log_eventually_gt_atTop 0] with n hn hn'
  field_simp

lemma nnabla_bound (C : ℝ) {x : ℝ} (hx : 0 < x) :
    nnabla (fun n => C / (1 + (𝒜        (n / x) / (2 * π)) ^ 2) / n) =O[atTop]
    (fun n => (n ^ 2 * (𝒜        n) ^ 2)⁻¹) := by
  field_simp
  simp only [div_eq_mul_inv, mul_inv, nnabla_mul, one_mul]
  apply IsBigO.const_mul_left
  simpa [div_eq_mul_inv, mul_pow, mul_comm] using nnabla_bound_aux hx

def chebyWith (C : ℝ) (f : ℕ → ℂ) : Prop := ∀ n, cumsum (‖f ·‖) n ≤ C * n

def cheby (f : ℕ → ℂ) : Prop := ∃ C, chebyWith C f

lemma cheby.bigO (h : cheby f) : cumsum (‖f ·‖) =O[atTop] ((↑) : ℕ → ℝ) := by
  have l1 : 0 ≤ cumsum (‖f ·‖) := cumsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨C, hC⟩ := h
  apply isBigO_of_le' (c := C) atTop
  intro n
  rw [𝓥               , abs_eq_self.mpr (l1 n)]
  simpa using hC n

lemma limiting_fourier_lim1_aux (hcheby : cheby f) (hx : 0 < x) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun n ↦ ‖f n‖ / ↑n * (C / (1 + (1 / (2 * π) * 𝒜        (↑n / x)) ^ 2)) := by

  let a (n : ℕ) := (C / (1 + (𝒜        (↑n / x) / (2 * π)) ^ 2) / ↑n)
  replace hcheby := hcheby.bigO

  have l1 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n : ℕ => (↑(n + 1) : ℝ)) :=
    hcheby.comp_tendsto <| tendsto_add_atTop_nat 1
  have l2 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n => (n : ℝ)) :=
    l1.trans
      (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1, by simpa using ⟨1, by tauto⟩⟩)
  have l5 : BoundedAtFilter atTop (fun n : ℕ => C / (1 + (𝒜        (↑n / x) / (2 * π)) ^ 2)) := by
    simp only [BoundedAtFilter]
    field_simp
    apply isBigO_of_le' (c := C) ; intro n
    have : 0 ≤ 2 ^ 2 * π ^ 2 + 𝒜        (n / x) ^ 2 := by positivity
    simp only [norm_div, norm_mul, norm_eq_abs, abs_eq_self.mpr hC, norm_pow,
      abs_eq_self.mpr pi_nonneg, abs_eq_self.mpr this, Pi.one_apply, one_mem,
      CStarRing.norm_of_mem_unitary, mul_one, ge_iff_le, Nat.abs_ofNat]
    apply div_le_of_le_mul₀ this hC
    rw [mul_add, ← mul_assoc]
    apply le_add_of_le_of_nonneg le_rfl
    positivity
  have l3 : a =O[atTop] (fun n => 1 / (n : ℝ)) := by
    simpa [a] using! IsBigO.mul l5 (isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) _)
  have l4 : nnabla a =O[atTop] (fun n : ℕ => (n ^ 2 * (𝒜        n) ^ 2)⁻¹) := by
    convert (nnabla_bound C hx).natCast ; simp [nnabla, a]

  simp_rw [div_mul_eq_mul_div, mul_div_assoc, one_mul]
  apply dirichlet_test'
  · intro n ; exact norm_nonneg _
  · intro n ; positivity
  · apply (l2.mul l3).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 1)
    intro x (hx : 1 ≤ x)
    have : x ≠ 0 := Nat.one_le_iff_ne_zero.mp hx
    simp [this]
  · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1 : 0 < (n : ℝ) := by linarith
    have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
    have e3 := Nat.le_succ n
    gcongr
    refine div_nonneg (𝓪               e2) (by norm_num [pi_nonneg])
  · apply summable_of_isBigO_nat summable_inv_mul_log_sq
    apply (l2.mul l4).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 2)
    intro x (hx : 2 ≤ x)
    have : (x : ℝ) ≠ 0 := by simp ; linarith
    have : 𝒜        x ≠ 0 := by
      have ll : 2 ≤ (x : ℝ) := by simp [hx]
      simp
      grind
    field_simp

theorem limiting_fourier_lim1 (hcheby : cheby f) (ψ : W21) (hx : 0 < x) :
    Tendsto (fun σ' : ℝ ↦
        ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * 𝒜        (n / x))) (𝓝[>] 1)
      (𝓝 (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * 𝒜        (n / x)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  have : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine tendsto_tsum_of_dominated_convergence
    (limiting_fourier_lim1_aux hcheby hx C this) (fun n => ?_) ?_
  · apply Tendsto.mul_const
    by_cases h : n = 0 <;> simp only [term, h, ↓reduceIte, CharP.cast_eq_zero, div_zero,
      tendsto_const_nhds_iff]
    refine tendsto_const_nhds.div ?_ (by simp [h])
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
  · rw [eventually_nhdsWithin_iff]
    apply Eventually.of_forall
    intro σ' (hσ' : 1 < σ') n
    rw [norm_mul, ← nterm_eq_norm_term]
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (𝒰               _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by simpa using! 𝓭.mpr                   h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [𝓭                  ]) ?_
    simpa using 𝓜                                this hσ'.le

theorem limiting_fourier_lim2_aux (x : ℝ) (C : ℝ) :
    Integrable (fun t ↦ max |x| 1 * (C / (1 + (t / (2 * π)) ^ 2)))
      (Measure.restrict volume (Ici (-𝒜        x))) := by
  simp_rw [div_eq_mul_inv C]
  exact (((integrable_inv_one_add_sq.comp_div
    (by simp [pi_ne_zero])).const_mul _).const_mul _).restrict

theorem limiting_fourier_lim2 (A : ℝ) (ψ : W21) (hx : 1 ≤ x) :
    Tendsto (fun σ' ↦ A * ↑(x ^ (1 - σ')) *
        ∫ u in Ici (-𝒜        x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))
      (𝓝[>] 1) (𝓝 (A * ∫ u in Ici (-𝒜        x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  apply Tendsto.mul
  · suffices h : Tendsto (fun σ' : ℝ ↦ ofReal (x ^ (1 - σ'))) (𝓝[>] 1) (𝓝 1) by
      simpa using h.const_mul ↑A
    suffices h : Tendsto (fun σ' : ℝ ↦ x ^ (1 - σ')) (𝓝[>] 1) (𝓝 1) from
      (continuous_ofReal.tendsto 1).comp h
    have : Tendsto (fun σ' : ℝ ↦ σ') (𝓝 1) (𝓝 1) := fun _ a ↦ a
    have : Tendsto (fun σ' : ℝ ↦ 1 - σ') (𝓝[>] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
    simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (limiting_fourier_lim2_aux x C) ?_
    · apply Eventually.of_forall ; intro σ'
      apply Continuous.aestronglyMeasurable
      have := continuous_FourierIntegral ψ
      continuity
    · apply eventually_of_mem (U := Ioo 1 2)
      · apply Ioo_mem_nhdsGT_of_mem ; simp
      · intro σ' ⟨h1, h2⟩
        rw [ae_restrict_iff' measurableSet_Ici]
        apply Eventually.of_forall
        intro t (ht : - 𝒜        x ≤ t)
        rw [norm_mul]
        have hdom_nonneg : 0 ≤ max |x| 1 := by
          exact (abs_nonneg x).trans (le_max_left _ _)
        refine mul_le_mul ?_ (hC _) (norm_nonneg _) hdom_nonneg
        simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, norm_exp,
          neg_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, sub_self, mul_zero,
          sub_zero]
        have : -𝒜        x * (σ' - 1) ≤ t * (σ' - 1) := mul_le_mul_of_nonneg_right ht (by linarith)
        have : -(t * (σ' - 1)) ≤ 𝒜        x * (σ' - 1) := by simpa using neg_le_neg this
        have := 𝕕                 this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ 𝒜        x := 𝓪               hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (𝕕                 this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          𝓰        (𝒜        x * 1) = |x| := by
            simpa [mul_one, hxabs] using (𝓙            (zero_lt_one.trans_le hx))
          _ ≤ max |x| 1 := le_max_left _ _
    · apply Eventually.of_forall
      intro x
      suffices h : Tendsto (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) (𝓝[>] 1) (𝓝 1) by
        simpa using h.mul_const _
      apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
      suffices h : Continuous (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) by simpa using h.tendsto 1
      continuity

theorem limiting_fourier_lim3 (hG : ContinuousOn G {s | 1 ≤ s.re}) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I))) := by

  by_cases hh : tsupport ψ = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh

  let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
  have l1 : IsCompact S := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · exact isClosed_Icc.reProdIm (isClosed_tsupport ψ)
    · exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
  have l2 : S ⊆ {s : ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
  have l3 : ContinuousOn (‖G ·‖) S := (hG.mono l2).norm
  have l4 : S.Nonempty := ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩
  obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn l4 l3
  let MG := ‖G z‖
  let bound (a : ℝ) : ℝ := MG * ‖ψ a‖

  apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp)) ; intro u hu
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous
    · apply Continuous.const_cpow (by fun_prop) ; simp ; linarith
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
    intro u hu
    apply Eventually.of_forall ; intro v
    by_cases h : v ∈ tsupport ψ
    · have r1 : u + v * I ∈ S := by simp [S, mem_reProdIm, hu.1, hu.2, h]
      have r2 := isMaxOn_iff.mp hmax _ r1
      have r4 : (x : ℂ) ≠ 0 := by simp ; linarith
      have r5 : arg x = 0 := by simp [arg_eq_zero_iff] ; linarith
      have r3 : ‖(x : ℂ) ^ (v * I)‖ = 1 := by simp [norm_cpow_of_ne_zero r4, r5]
      simp_rw [norm_mul, r3, mul_one]
      exact mul_le_mul_of_nonneg_right r2 (norm_nonneg _)
    · have : v ∉ 𝒱                ψ := fun a ↦ h (subset_tsupport ψ a)
      simp at this ; simp [this, bound]

  · suffices h : Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
    have := ψ.h1.continuous ; fun_prop
  · apply Eventually.of_forall ; intro t
    apply Tendsto.mul_const
    apply Tendsto.mul_const
    refine (hG (1 + t * I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x (hx : 1 < x) => by simp [hx.le])

lemma limiting_fourier (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓓        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
      ∫ (t : ℝ), (G (1 + t * I)) * (ψ t) * x ^ (t * I) := by

  have l1 := limiting_fourier_lim1 hcheby ψ (by linarith)
  have l2 := limiting_fourier_lim2 A ψ hx
  have l3 := limiting_fourier_lim3 hG ψ hx
  apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
  simpa [eventuallyEq_nhdsWithin_iff] using! Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)




lemma limiting_cor_aux {f : ℝ → ℂ} : Tendsto (fun x : ℝ ↦ ∫ t, f t * x ^ (t * I)) atTop (𝓝 0) := by

  have l1 : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x ^ (t * I) = exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx' t
    rw [𝓉                           (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf

  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))

  simp_rw [tendsto_congr' l2]
  convert_to Tendsto (fun x => 𝓕 f (-𝒜        x / (2 * π))) atTop (𝓝 0)
  · ext x
    rw [ķ                                     ]
    congr 1; ext t
    rw [smul_eq_mul, mul_comm (f t)]
    congr 2
    push_cast
    field_simp
  refine (Ī                          f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)

lemma limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓓        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm





lemma smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      𝓼             (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ 𝓼             (Set.Ioo a d) 1 := by

  obtain ⟨ψ, l1, l2, l3, l4, -⟩ := smooth_urysohn_support_Ioo h1 h3
  refine ⟨ψ, l1, l2, l3, l4⟩



noncomputable def exists_trunc : trunc := by
  choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
  exact ⟨⟨ψ, h1.of_le (by norm_cast), h2⟩, h3, h4⟩

noncomputable def pp (a x : ℝ) : ℝ := a ^ 2 * (x + 1) ^ 2 + (1 - a) * (1 + a)

lemma pp_pos {a : ℝ} (ha : a ∈ Ioo (-1) 1) (x : ℝ) : 0 < pp a x := by
  simp only [pp]
  have : 0 < 1 - a := by linarith [ha.2]
  have : 0 < 1 + a := by linarith [ha.1]
  positivity

noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹

noncomputable def hh' (a t : ℝ) : ℝ := - pp a (log t) * hh a t ^ 2

lemma hh_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hh a t := by dsimp only [hh] ; positivity

lemma hh_deriv (a : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (hh a) (hh' a t) t := by
  have e1 : t * (1 + (a * log t) ^ 2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := 𝔎                   ht
  have l4 : HasDerivAt (fun t : ℝ => a * log t) (a * t⁻¹) t := l5.const_mul _
  have l3 : HasDerivAt (fun t : ℝ => (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t := by
    convert! l4.pow 2 using 1 ; ring
  have l2 : HasDerivAt (fun t : ℝ => 1 + (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t :=
    l3.const_add _
  have l1 : HasDerivAt (fun t : ℝ => t * (1 + (a * log t) ^ 2))
      (1 + 2 * a ^ 2 * log t + a ^ 2 * log t ^ 2) t := by
    convert! (hasDerivAt_id' t).mul l2 using 1; field_simp; ring
  convert! l1.inv e1 using 1; simp only [hh', pp, hh]; field_simp; ring

lemma hh_continuous (a : ℝ) : ContinuousOn (hh a) (Ioi 0) :=
  fun t (ht : 0 < t) => (hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt

lemma hh'_nonpos {a x : ℝ} (ha : a ∈ Ioo (-1) 1) : hh' a x ≤ 0 := by
  have := pp_pos ha (log x)
  simp only [hh', neg_mul, Left.neg_nonpos_iff, ge_iff_le]
  positivity

lemma hh_antitone {a : ℝ} (ha : a ∈ Ioo (-1) 1) : AntitoneOn (hh a) (Ioi 0) := by
  have l1 x (hx : x ∈ interior (Ioi 0)) :
      HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x := by
    have : x ≠ 0 := by contrapose! hx ; simp [hx]
    exact (hh_deriv a this).hasDerivWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hh_continuous _) l1
    (fun x _ => hh'_nonpos ha)

noncomputable def gg (x i : ℝ) : ℝ := 1 / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹

lemma gg_of_hh {x : ℝ} (hx : x ≠ 0) (i : ℝ) : gg x i = x⁻¹ * hh (1 / (2 * π)) (i / x) := by
  simp only [gg, hh]
  field_simp

lemma gg_le_one (i : ℕ) : gg x i ≤ 1 := by
  by_cases hi : i = 0 <;> simp only [gg, hi, CharP.cast_eq_zero, div_zero, one_div, mul_inv_rev,
    zero_div, ı            , mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, inv_one, mul_one, zero_le_one]
  have l1 : 1 ≤ (i : ℝ) := by simp ; omega
  have l2 : 1 ≤ 1 + (π⁻¹ * 2⁻¹ * 𝒜        (↑i / x)) ^ 2 := by
    simp only [le_add_iff_nonneg_right] ; positivity
  rw [← mul_inv] ; apply inv_le_one_of_one_le₀ ; simpa using mul_le_mul l1 l2 zero_le_one (by simp)

lemma one_div_two_pi_mem_Ioo : 1 / (2 * π) ∈ Ioo (-1) 1 := by
  constructor
  · trans 0
    · linarith
    · positivity
  · rw [div_lt_iff₀ (by positivity)]
    convert_to! 1 * 1 < 2 * π
    · simp
    · simp
    apply mul_lt_mul one_lt_two ?_ zero_lt_one zero_le_two
    trans 2
    · exact one_le_two
    · exact two_le_pi

lemma cancel_aux {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ 𝒯            n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ 𝒯            (n - 1 - 1), C * g (x + 1))) := by

  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ 𝒯            (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa using! hf' (n + 1)) (𝔏                  hf) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := 𝔏                  hf

  convert_to ∑ i ∈ 𝒯            n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [𝔣                        , sub_eq_add_neg, ← ā                     ]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply 𝒻                 (fun n _ => l1 n) |>.trans
    convert_to! ∑ i ∈ 𝒯            (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) ≤ _
    · congr ; ext i ; simp ; ring
    rw [𝔣                        ]
    simp_rw [𝖞                    , l2, smul_sub, smul_eq_mul, 𝓘                     ,
      𝓣               , ĝ                ]
    apply le_of_eq ; ring_nf

lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ 𝒯            n, a (i + 1) = (∑ i ∈ 𝒯            (n + 1), a i) - a 0 := by
  have := 𝖟                    a n
  rw [𝓘                     , sub_eq_iff_eq_add] at this
  rw [𝔩                    , this] ; ring

lemma cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ 𝒯            n, f i * g i ≤
        C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← 𝒸             , sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, 𝕔               ,
    𝔬                   , hf0, 𝓠           , mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 => convert! cancel_aux' hf hg hf' hg' (n + 2) using 1 ; simp [cumsum_succ] ; ring

theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ 𝒯            n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by

  cases n with simp only [𝔲           , 𝓠           , CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, 𝕊                , 𝔲           , 𝓠           , 𝕓               ,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : 𝒯            (n + 1) = {0} ∪ 𝒪          1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, 𝔧                     , 𝒽             , nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    𝓲                , CharP.cast_eq_zero, zero_add, ge_iff_le]

  have l4 : IntervalIntegrable f volume x₀ (x₀ + 1) := by
    apply IntegrableOn.intervalIntegrable
    simp only [le_add_iff_nonneg_right, zero_le_one, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc le_rfl
    simp
  have l5 x (hx : x ∈ Ioc x₀ (x₀ + 1)) : (fun x ↦ f (x₀ + 1)) x ≤ f x := by
    rcases hx with ⟨hx1, hx2⟩
    refine hf ⟨hx1, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
  have l6 : ∫ x in x₀..x₀ + 1, f (x₀ + 1) = f (x₀ + 1) := by simp

  have l1 : f (x₀ + 1) ≤ ∫ x in x₀..x₀ + 1, f x := by
    rw [← l6] ; apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
    apply eventually_of_mem _ l5
    have : (Ioc x₀ (x₀ + 1))ᶜ ∩ Icc x₀ (x₀ + 1) = {x₀} := by simp [← sdiff_eq_compl_inter]
    rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioc.compl, this]
    simp

  have l2 : AntitoneOn (fun x ↦ f (x₀ + x)) (Icc 1 ↑(n + 1)) := by
    intro u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ; push_cast at hv2
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith

  have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n + 1) (fun x => f (x₀ + x)) (by simp)
    (by simpa using l2)

  simp only [𝔲           , 𝓠           , intervalIntegral.integral_comp_add_left] at l3
  convert! _root_.add_le_add l1 l3

  have := @intervalIntegral.integral_comp_mul_add ℝ _ _ 1 (n + 1) 1 f one_ne_zero x₀
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, 𝒰              , uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp

lemma hh_integrable_aux (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
    (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by

  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]

  let g (x : ℝ) := (a * c / b) * ŀ           (b * log (x / c))
  let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
  let g' (x : ℝ) := a * (x / c * (1 + (b * 𝒜        (x / c)) ^ 2))⁻¹

  have l3 (x) (hx : 0 < x) : HasDerivAt 𝒜        x⁻¹ x := by apply 𝔎                   (by linarith)
  have l4 (x) : HasDerivAt (fun t => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have l2 (x) (hx : 0 < x) : HasDerivAt (fun t => log (t / c)) x⁻¹ x := by
    have := @HasDerivAt.comp _ _ _ _ _ _ (fun t => t / c) _ _ _  (l3 (x / c) (by positivity)) (l4 x)
    convert! this using 1 ; field_simp
  have l5 (x) (hx : 0 < x) := (l2 x hx).const_mul b
  have l1 (x) (hx : 0 < x) := (l5 x hx).arctan
  have l6 (x) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    convert! (l1 x hx).const_mul (a * c / b) using 1
    simp only [g']
    field_simp
  have key (x) (hx : 0 < x) : HasDerivAt g₀ (g' x) x := by
    apply (l6 x hx).congr_of_eventuallyEq
    apply eventually_of_mem <| Ioi_mem_nhds hx
    intro y (hy : 0 < y)
    simp [g₀, hy.ne.symm]

  have k1 : Tendsto g₀ atTop (𝓝 ((a * c / b) * (π / 2))) := by
    have : g =ᶠ[atTop] g₀ := by
      apply eventually_of_mem (Ioi_mem_atTop 0)
      intro y (hy : 0 < y)
      simp [g₀, hy.ne.symm]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atTop hb
    apply tendsto_log_atTop.comp
    apply Tendsto.atTop_div_const hc
    apply tendsto_id

  have k2 : Tendsto g₀ (𝓝[>] 0) (𝓝 (g₀ 0)) := by
    have : g =ᶠ[𝓝[>] 0] g₀ := by
      apply eventually_of_mem self_mem_nhdsWithin
      intro x (hx : 0 < x) ; simp [g₀, hx.ne.symm]
    simp only [g₀]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atBot hb
    apply tendsto_log_nhdsGT_zero.comp
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    refine ⟨c * ε, by positivity, fun x hx1 hx2 => ⟨?_, ?_⟩⟩
    · simp only [mem_Ioi] at hx1 ⊢ ; positivity
    · simp only [dist_zero_right, norm_eq_abs, norm_div, abs_eq_self.mpr hc.le] at hx2 ⊢
      rwa [div_lt_iff₀ hc, mul_comm]

  have k3 : ContinuousWithinAt g₀ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    rw [Metric.tendsto_nhdsWithin_nhds] at k2
    peel k2 with ε hε δ hδ x h
    intro (hx : 0 ≤ x)
    have := le_iff_lt_or_eq.mp hx
    cases this with
    | inl hx => exact h hx
    | inr hx => simp [g₀, hx.symm, hε]

  have k4 : ∀ x ∈ Ioi 0, 0 ≤ g' x := by
    intro x (hx : 0 < x) ; simp only [mul_inv_rev, inv_div, g'] ; positivity

  constructor
  · convert_to IntegrableOn g' _
    exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
  · have := integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
    simp only [mul_inv_rev, inv_div, mul_neg, ↓reduceIte, sub_neg_eq_add, g', g₀] at this ⊢
    convert this using 1 ; field_simp ; ring

lemma hh_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0) :=
  hh_integrable_aux ha hb hc |>.1

lemma hh_integral (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π :=
  hh_integrable_aux ha hb hc |>.2

lemma hh_integral' : ∫ t in Ioi 0, hh (1 / (2 * π)) t = 2 * π ^ 2 := by
  have := hh_integral (a := 1) (b := 1 / (2 * π)) (c := 1)
    (by positivity) (by positivity) (by positivity)
  convert this using 1 <;> simp ; ring

lemma bound_sum_log {C : ℝ} (hf0 : f 0 = 0) (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let ggg (i : ℕ) : ℝ := if i = 0 then 1 else gg x i

  have l0 : x ≠ 0 := by linarith
  have l1 i : 0 ≤ ggg i := by by_cases hi : i = 0 <;> simp only [gg, one_div, mul_inv_rev, hi,
    ↓reduceIte, zero_le_one, ggg] ; positivity
  have l2 : Antitone ggg := by
    intro i j hij ; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, hi,
      le_refl, ggg]
    · exact gg_le_one _
    · omega
    · simp only [gg_of_hh l0]
      gcongr
      apply hh_antitone one_div_two_pi_mem_Ioo
      · simp only [mem_Ioi] ; positivity
      · simp only [mem_Ioi] ; positivity
      · gcongr
  have l3 : 0 ≤ C := by simpa [cumsum, hf0] using hf 1

  have l4 : 0 ≤ ∫ (t : ℝ) in Ioi 0, hh (π⁻¹ * 2⁻¹) t :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => hh_nonneg _ (LT.lt.le hx))

  have l5 {n : ℕ} : AntitoneOn (fun t ↦ x⁻¹ * hh (1 / (2 * π)) (t / x)) (Ioc 0 n) := by
    intro u ⟨hu1, _⟩ v ⟨hv1, _⟩ huv
    simp only
    apply mul_le_mul le_rfl ?_ (hh_nonneg _ (by positivity)) (by positivity)
    apply hh_antitone one_div_two_pi_mem_Ioo (by simp only [mem_Ioi] ; positivity)
      (by simp only [mem_Ioi] ; positivity)
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv

  have l6 {n : ℕ} : IntegrableOn (fun t ↦ x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (Icc 0 n) volume := by
    apply IntegrableOn.mono_set
      (hh_integrable (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self

  apply ī                            (fun n => by positivity) ; intro n
  convert_to! ∑ i ∈ 𝒯            n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  apply cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n |>.trans
  gcongr ; simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, 𝕊                , 𝕓               ] ; positivity
  replace hn : 0 < n := by omega
  have : 𝒯            n = {0} ∪ 𝒪          1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, 𝔧                     , 𝒽             , nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, 𝓲                , ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  convert_to! ∑ x_1 ∈ 𝒪          1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) ≤ _
  · apply 𝒥                rfl (fun i hi => ?_)
    simp at hi
    have : i ≠ 0 := by omega
    simp [this]
  simp_rw [Ĉ                          , add_comm 1]
  have := @sum_le_integral 0 (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (n - 1)
    (by simpa using l5) (by simpa using l6)
  simp only [zero_add] at this
  apply this.trans
  rw [@intervalIntegral.integral_comp_div ℝ _ _ 0 ↑(n - 1) x (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t)) l0]
  simp only [zero_div, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ l0, one_mul]
  have : (0 : ℝ) ≤ ↑(n - 1) / x := by positivity
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [this, ↓reduceIte, uIoc_of_le, smul_eq_mul, one_mul, ge_iff_le]
  apply integral_mono_measure
  · apply Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  · apply eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
    intro x (hx : 0 < x)
    apply hh_nonneg _ hx.le
  · have := (@hh_integrable 1 (1 / (2 * π)) 1 (by positivity) (by positivity) (by positivity))
    simpa using! this.mono_set Ioi_subset_Ici_self

lemma bound_sum_log0 {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let f0 i := if i = 0 then 0 else f i
  have l1 : chebyWith C f0 := by
    intro n ; refine 𝒻                 (fun i _ => ?_) |>.trans (hf n)
    by_cases hi : i = 0 <;> simp [hi, f0]
  have l2 i : ‖f i‖ / i = ‖f0 i‖ / i := by by_cases hi : i = 0 <;> simp [hi, f0]
  simp_rw [l2] ; apply bound_sum_log rfl l1 hx

lemma bound_sum_log' {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤ C * (1 + 2 * π ^ 2) := by
  simpa only [hh_integral'] using bound_sum_log0 hf hx

variable (f x) in
lemma summable_fourier_aux (ψ : W21) (i : ℕ) :
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * 𝒜        (i / x))‖ ≤
      W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
  convert! mul_le_mul_of_nonneg_left (decay_bounds_key ψ (1 / (2 * π) * log (i / x)))
    (norm_nonneg (f i / i)) using 1
  · simp
  · change _ = _ * (W21.norm ψ * _)
    simp only [W21.norm, mul_inv_rev, one_div, 𝖖               , RCLike.norm_natCast]
    ring

lemma summable_fourier (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * 𝒜        (↑i / x))‖ := by
  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(𝒜        (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
    (by simpa using l5.const_smul (W21.norm ψ))

lemma bound_I1 (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
    W21.norm ψ • ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ := by

  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(𝒜        (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  have l1 : Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * 𝒜        (↑i / x))‖ := by
    exact summable_fourier x hx ψ hcheby
  apply (norm_tsum_le_tsum_norm l1).trans
  simpa only [← Summable.tsum_const_smul _ l5] using!
    Summable.tsum_mono l1 (by simpa using l5.const_smul (W21.norm ψ)) l6

lemma bound_I1' {C : ℝ} (x : ℝ) (hx : 1 ≤ x) (ψ : W21) (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
      W21.norm ψ * C * (1 + 2 * π ^ 2) := by

  apply bound_I1 x (by linarith) ψ ⟨_, hcheby⟩ |>.trans
  rw [smul_eq_mul, mul_assoc]
  apply mul_le_mul le_rfl (bound_sum_log' hcheby hx) ?_ W21.norm_nonneg
  apply tsum_nonneg (fun i => by positivity)

lemma bound_I2 (x : ℝ) (ψ : W21) :
    ‖∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤ W21.norm ψ * (2 * π ^ 2) := by

  have key a : ‖𝓕 (ψ : ℝ → ℂ) (a / (2 * π))‖ ≤ W21.norm ψ * (1 + (a / (2 * π)) ^ 2)⁻¹ :=
    decay_bounds_key ψ _
  have twopi : 0 ≤ 2 * π := by simp [pi_nonneg]
  have l3 : Integrable (fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div (by norm_num [pi_ne_zero])
  have l2 : IntegrableOn (fun i ↦ W21.norm ψ * (1 + (i / (2 * π)) ^ 2)⁻¹) (Ici (-𝒜        x)) := by
    exact (l3.const_mul _).integrableOn
  have l1 : IntegrableOn (fun i ↦ ‖𝓕 (ψ : ℝ → ℂ) (i / (2 * π))‖) (Ici (-𝒜        x)) := by
    refine ((l3.const_mul (W21.norm ψ)).mono' ?_ ?_).integrableOn
    · apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
    · simp only [norm_norm, key] ; simp
  have l5 : 0 ≤ᵐ[volume] fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹ := by
    apply Eventually.of_forall ; intro x ; positivity
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
  rw [integral_const_mul] ; gcongr
  · apply W21.norm_nonneg
  refine (setIntegral_le_integral l3 l5).trans ?_
  rw [Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) (2 * π)]
  simp [abs_eq_self.mpr twopi] ; ring_nf ; rfl

lemma bound_main {C : ℝ} (A : ℂ) (x : ℝ) (hx : 1 ≤ x) (ψ : W21)
    (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤
      W21.norm ψ * (C * (1 + 2 * π ^ 2) + ‖A‖ * (2 * π ^ 2)) := by

  have l1 := bound_I1' x hx ψ hcheby
  have l2 := mul_le_mul (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
  apply norm_sub_le _ _ |>.trans ; rw [norm_mul]
  convert _root_.add_le_add l1 l2 using 1 ; ring


lemma limiting_cor_W21 (ψ : W21) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓓        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  -- Shorter notation for clarity
  let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * 𝒜        (↑n / x))
  let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-𝒜        x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
  let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ) atTop (𝓝 0)

  -- Build the truncation
  obtain g := exists_trunc
  let Ψ R := g.scale R * ψ
  have key R : Tendsto (fun x ↦ S x (Ψ R)) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'

  -- Choose the truncation radius
  obtain ⟨C, hcheby⟩ := hcheby
  have hC : 0 ≤ C := by
    have : ‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
    have : 0 ≤ ‖f 0‖ := by positivity
    linarith
  have key2 : Tendsto (fun R ↦ W21.norm (ψ - Ψ R)) atTop (𝓝 0) := W21_approximation ψ g
  simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
  let M := C * (1 + 2 * π ^ 2) + ‖(A : ℂ)‖ * (2 * π ^ 2)
  obtain ⟨R, hRψ⟩ := (key2 ((ε / 2) / (1 + M)) (by positivity)).exists
  simp only [dist_zero_right, 𝓥               , abs_eq_self.mpr W21.norm_nonneg] at hRψ key

  -- Apply the compact support case
  filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key

  -- Control the tail term
  have key3 : ‖S x (ψ - Ψ R)‖ < ε / 2 := by
    have : ‖S x _‖ ≤ _ * M := @bound_main f C A x hx (ψ - Ψ R) hcheby
    apply this.trans_lt
    apply (mul_le_mul (d := 1 + M) le_rfl (by simp) (by positivity) W21.norm_nonneg).trans_lt
    have : 0 < 1 + M := by positivity
    convert! (mul_lt_mul_iff_left₀ this).mpr hRψ using 1 ; field_simp

  -- Conclude the proof
  have S1_sub_1 x : 𝓕 (⇑ψ - ⇑(Ψ R)) x = 𝓕 (ψ : ℝ → ℂ) x - 𝓕 ⇑(Ψ R) x := by
    have l1 : AEStronglyMeasurable (fun x_1 : ℝ ↦ cexp (-(2 * ↑π * (↑x_1 * ↑x) * I))) volume := by
      refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
      apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
    simp only [Ĺ               , neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [𝓴               ]
    · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [𝓴               ]

  have S1_sub : S1 x (ψ - Ψ R) = S1 x ψ - S1 x (Ψ R) := by
    simp only [one_div, mul_inv_rev, S1_sub_1, mul_sub, S1] ; apply Summable.tsum_sub
    · have := summable_fourier x (by positivity) ψ ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this
    · have := summable_fourier x (by positivity) (Ψ R) ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using! this

  have S2_sub : S2 x (ψ - Ψ R) = S2 x ψ - S2 x (Ψ R) := by
    simp only [S1_sub_1, S2] ; rw [integral_sub]
    · ring
    · exact ψ.integrable_fourier (by positivity) |>.restrict
    · exact (Ψ R : W21).integrable_fourier (by positivity) |>.restrict

  have S_sub : S x (ψ - Ψ R) = S x ψ - S x (Ψ R) := by simp [S, S1_sub, S2_sub] ; ring
  simpa [S_sub, Ψ] using norm_add_le _ _ |>.trans_lt (_root_.add_lt_add key3 key)

lemma limiting_cor_schwartz (ψ : 𝓢(ℝ, ℂ)) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓓        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) :=
  limiting_cor_W21 ψ hf hcheby hG hG'





-- just the surjectivity is stated here, as this is all that is needed for the current
-- application, but perhaps one should state and prove bijectivity instead

lemma fourier_surjection_on_schwartz (f : 𝓢(ℝ, ℂ)) : ∃ g : 𝓢(ℝ, ℂ), 𝓕 g = f := by
  refine ⟨𝓕⁻ f, ?_⟩
  exact FourierTransform.fourier_fourierInv_eq f




noncomputable def toSchwartz (f : ℝ → ℂ) (h1 : ContDiff ℝ ∞ f)
    (h2 : HasCompactSupport f) : 𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := h1
  decay' k n := by
    have l1 : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
      have : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h1.iteratedFDeriv_right (mod_cast le_top)
      exact Continuous.mul (by continuity) this.continuous.norm
    have l2 : HasCompactSupport (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (h2.iteratedFDeriv _).norm.mul_left
    simpa using l1.bounded_above_of_compact_support l2

@[simp] lemma toSchwartz_apply (f : ℝ → ℂ) {h1 h2 x} : SchwartzMap.mk f h1 h2 x = f x := rfl

lemma comp_exp_support0 {Ψ : ℝ → ℂ} (hplus : closure (𝒱                Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))

lemma comp_exp_support1 {Ψ : ℝ → ℂ} (hplus : closure (𝒱                Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
  Ĭ                      <| comp_exp_support0 hplus

lemma comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact 𝔪                      hsupp.2

theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒱                Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩

lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒱                Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-𝒜        x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by

  have l1 : ContinuousOn rexp (Ici (-𝒜        x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := 𝔪                     
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Ķ                   t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-𝒜        x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-𝒜        x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-𝒜        x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := 𝕸                                          l1 l2 l3 l4 l5 l6
  simpa [𝕱           , 𝓙            hx] using this

theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (𝒱                Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε

  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi

  simp_rw [← 𝕶                                measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply 𝕷                                   
  apply Eventually.of_forall
  intro t
  simp only [Pi.zero_apply]

  have hε' : 0 < ε⁻¹ := by positivity
  have hx : 0 < x := by linarith
  have hx' : 0 < x⁻¹ := by positivity
  have hεx : x⁻¹ < ε := (inv_lt_comm₀ hε hx).mp hxε

  have l3 : Ioi 0 = Ioc 0 x⁻¹ ∪ Ioi x⁻¹ := by
    ext t ; simp only [mem_Ioi, mem_union, mem_Ioc] ; constructor <;> intro h
    · simp [h, le_or_gt]
    · cases h with
      | inl h => exact h.1
      | inr h => exact hx'.trans h
  have l4 : Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹) := by simp
  have l5 := Set.indicator_union_of_disjoint l4 Ψ
  rw [l3, l5]
  simp only
  rw [add_comm, sub_add_cancel_left]
  by_cases ht : t ∈ Ioc 0 x⁻¹
  · simp only [ht, indicator_of_mem, neg_eq_zero]
    apply hh ; simp only [mem_Ioc, dist_zero_right, norm_eq_abs] at ht ⊢
    apply hεx.trans_le'
    rw [abs_le] ; constructor <;> linarith
  simp [ht]



lemma wiener_ikehara_smooth (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓓        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒱                Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x - A * ∫ y in Set.Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  let h (x : ℝ) : ℂ := rexp (2 * π * x) * Ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ (fun x : ℝ => (rexp (2 * π * x))) := (contDiff_const.mul contDiff_id).exp
    exact (contDiff_ofReal.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    have : 2 * π ≠ 0 := by simp [pi_ne_zero]
    simpa using! (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
  obtain ⟨g, hg⟩ := fourier_surjection_on_schwartz (toSchwartz h h1 h2)

  have l1 {y} (hy : 0 < y) : y * Ψ y = 𝓕 g (1 / (2 * π) * 𝒜        y) := by
    simp only [one_div, mul_inv_rev, hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat,
      toSchwartz_apply, ofReal_inv, h]
    field_simp
    norm_cast
    rw [𝓙            hy]

  have key := limiting_cor_schwartz g hf hcheby hG hG'

  have l2 : ∀ᶠ x in atTop, ∑' (n : ℕ), f n / ↑n * 𝓕 g (1 / (2 * π) * 𝒜        (↑n / x)) =
      ∑' (n : ℕ), f n * Ψ (↑n / x) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr ; ext n
    by_cases hn : n = 0
    · simp [hn, (comp_exp_support0 hplus).self_of_nhds]
    rw [← l1 (by positivity)]
    have : (n : ℂ) ≠ 0 := by simpa using hn
    have : (x : ℂ) ≠ 0 := by simpa using hx.ne.symm
    simp only [ofReal_div, ofReal_natCast]
    field_simp

  have l3 : ∀ᶠ x in atTop, ↑A * ∫ (u : ℝ) in Ici (-𝒜        x), 𝓕 g (u / (2 * π)) =
      ↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr 1
    simp only [hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat, toSchwartz_apply,
      ofReal_div, h]
    norm_cast ; field_simp; norm_cast
    rw [𝕹                                         ]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4



lemma wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓓        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒱                Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

lemma wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓓        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒱                Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by

  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (𝒱                Ψ') ⊆ Ioi 0 := by rwa [𝖆                       ] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
  simp at key ; norm_cast at key

lemma interval_approx_inf (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (𝒱                ψ) ⊆ Set.Ioi 0 ∧
        ψ ≤ indicator (Ico a b) 1 ∧ b - a - ε ≤ ∫ y in Ioi 0, ψ y := by

  have l1 : Iio ((b - a) / 3) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds <| by
    rw [← sub_pos] at hab
    positivity
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < (b - a) / 3)
  have l2 : a < a + ε / 2 := by simp [hε]
  have l3 : b - ε / 2 < b := by simp [hε]
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · simp [h5, hab.ne, Icc_subset_Ioi_iff hab.le, ha]
  · exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
  · have l4 : 0 ≤ b - a - ε := by linarith
    have l5 : Icc (a + ε / 2) (b - ε / 2) ⊆ Ioi 0 := by
      intro t ht
      simp only [mem_Icc, mem_Ioi] at ht ⊢
      exact ha.trans <| l2.trans_le <| ht.1
    have l6 : Icc (a + ε / 2) (b - ε / 2) ∩ Ioi 0 = Icc (a + ε / 2) (b - ε / 2) :=
      inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Icc (a + ε / 2) (b - ε / 2)) 1 y = b - a - ε := by
      simp only [measurableSet_Icc, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Icc]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7] ; apply setIntegral_mono ?_ l8 h3
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma interval_approx_sup (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (𝒱                ψ) ⊆ Set.Ioi 0 ∧
        indicator (Ico a b) 1 ≤ ψ ∧ ∫ y in Ioi 0, ψ y ≤ b - a + ε := by

  have l1 : Iio (a / 2) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < a / 2)
  have l2 : a - ε / 2 < a := by linarith
  have l3 : b < b + ε / 2 := by linarith
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · have l4 : a - ε / 2 < b + ε / 2 := by linarith
    have l5 : ε / 2 < a := by linarith
    simp [h5, l4.ne, Icc_subset_Ioi_iff l4.le, l5]
  · apply le_trans ?_ h3
    apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
  · have l4 : 0 ≤ b - a + ε := by linarith
    have l5 : Ioo (a - ε / 2) (b + ε / 2) ⊆ Ioi 0 := by intro t ht ; simp at ht ⊢ ; linarith
    have l6 : Ioo (a - ε / 2) (b + ε / 2) ∩ Ioi 0 = Ioo (a - ε / 2) (b + ε / 2) := inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Ioo (a - ε / 2) (b + ε / 2)) 1 y = b - a + ε := by
      simp only [measurableSet_Ioo, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Ioo]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume := (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7]
    refine setIntegral_mono l8 ?_ h4
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma WI_summable {f : ℕ → ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable (fun n => f n * g (n / x)) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  unfold 𝖌                        
  simp only [𝖅                   ] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

lemma WI_sum_le {f : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} (hf : 0 ≤ f) (hg : g₁ ≤ g₂) (hx : 0 < x)
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) :
    (∑' n, f n * g₁ (n / x)) / x ≤ (∑' n, f n * g₂ (n / x)) / x := by
  apply div_le_div_of_nonneg_right ?_ hx.le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hg _) (hf _))
    (WI_summable hg₁ hx) (WI_summable hg₂ hx)

lemma WI_sum_Iab_le {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) (hxb : 2 / b < x) :
    (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  have hb' : 0 < 2 / b := by positivity
  have hx : 0 < x := by linarith
  have hxb' : 2 < x * b := (div_lt_iff₀ hb).mp hxb
  have l1 (i : ℕ) (hi : i ∉ 𝒯            ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i : ℕ) (_ : i ∈ 𝒯            ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i * 1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
  apply 𝒻                 l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, 𝕔               , norm_real,
    𝔬                   , 𝓠           , mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (𝕒                   (by positivity)).le.trans
  linarith

lemma WI_sum_Iab_le' {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  filter_upwards [eventually_gt_atTop (2 / b)] with x hx using WI_sum_Iab_le hpos hcheby hb hx

lemma le_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[>] b, a ≤ c) : a ≤ b := by
  apply le_of_forall_gt ; intro d hd
  have key : ∀ᶠ c in 𝓝[>] b, c < d := by
    apply eventually_of_mem (U := Iio d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Iio d, isOpen_Iio, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma ge_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[<] b, c ≤ a) : b ≤ a := by
  apply le_of_forall_lt ; intro d hd
  have key : ∀ᶠ c in 𝓝[<] b, c > d := by
    apply eventually_of_mem (U := Ioi d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Ioi d, isOpen_Ioi, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma WI_tendsto_aux (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => c / A - (b - a)) (𝓝[>] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [lt_div_iff₀' hA]
  · simp only [𝕲           , dist_zero_right, 𝓥               ] at hx2 ⊢
    have : |x / A - (b - a)| = |x - A * (b - a)| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA]

lemma WI_tendsto_aux' (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => (b - a) - c / A) (𝓝[<] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [div_lt_iff₀' hA]
  · simp only [𝕲           , dist_zero_right, norm_eq_abs] at hx2 ⊢
    have : |(b - a) - x / A| = |A * (b - a) - x| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA, ← neg_sub, abs_neg]

theorem residue_nonneg {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n ↦ ↑(f n)) σ')) (hcheby : cheby fun n ↦ ↑(f n))
    (hG : ContinuousOn G {s | 1 ≤ s.re}) (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ ↑(f n)) s - ↑A / (s - 1)) {s | 1 < s.re}) : 0 ≤ A := by
  let S (g : ℝ → ℝ) (x : ℝ) := (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg (tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))) hx
  obtain ⟨ε, ψ, h1, h2, h3, h4, -⟩ := (interval_approx_sup zero_lt_one one_lt_two).exists
  have key := @wiener_ikehara_smooth_real A G f ψ hf hcheby hG hG' h1 h2 h3
  have l2 : 0 ≤ ψ := by apply le_trans _ h4 ; apply indicator_nonneg ; simp
  have l1 : ∀ᶠ x in atTop, 0 ≤ S ψ x := hSnonneg l2
  have l3 : 0 ≤ A * ∫ (y : ℝ) in Ioi 0, ψ y := ge_of_tendsto key l1
  have l4 : 0 < ∫ (y : ℝ) in Ioi 0, ψ y := by
    have r1 : 0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ := Eventually.of_forall l2
    have r2 : IntegrableOn (fun y ↦ ψ y) (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    have r3 : Ico 1 2 ⊆ 𝒱                ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4 : Ico 1 2 ⊆ 𝒱                ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5 : 1 ≤ volume ((𝒱                fun y ↦ ψ y) ∩ Ioi 0) := by convert! volume.mono r4 ; norm_num
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using! zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this



lemma WienerIkeharaInterval {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓓        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * (indicator (Ico a b) 1 (n / x))) / x) atTop (nhds (A * (b - a))) := by

  -- Take care of the trivial case `a = b`
  by_cases hab : a = b
  · simp [hab]
  replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab

  -- Notation to make the proof more readable
  let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA : 0 ≤ A := residue_nonneg hpos hf hcheby hG hG'

  -- A few facts about the indicator function of `Icc a b`
  let Iab : ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
  have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
  have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
    obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
  have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
  have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le

  -- Bound from above by a smooth function
  have sup_le : limsup (S Iab) atTop ≤ A * (b - a) := by
    have l_sup : ∀ᶠ ε in 𝓝[>] 0, limsup (S Iab) atTop ≤ A * (b - a + ε) := by
      filter_upwards [interval_approx_sup ha hb] with ε ⟨ψ, h1, h2, h3, h4, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l6 : S Iab ≤ᶠ[atTop] S ψ := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h4 hx hIab h2
      have l5 : IsBoundedUnder (· ≤ ·) atTop (S ψ) := l1.isBoundedUnder_le
      have l3 : limsup (S Iab) atTop ≤ limsup (S ψ) atTop := limsup_le_limsup l6 Iab1 l5
      apply l3.trans ; rw [l1.limsup_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_sup
    apply le_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux a b key l_sup] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Bound from below by a smooth function
  have le_inf : A * (b - a) ≤ liminf (S Iab) atTop := by
    have l_inf : ∀ᶠ ε in 𝓝[>] 0, A * (b - a - ε) ≤ liminf (S Iab) atTop := by
      filter_upwards [interval_approx_inf ha hb] with ε ⟨ψ, h1, h2, h3, h5, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l2 : S ψ ≤ᶠ[atTop] S Iab := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
      have l4 : IsBoundedUnder (· ≥ ·) atTop (S ψ) := l1.isBoundedUnder_ge
      have l3 : liminf (S ψ) atTop ≤ liminf (S Iab) atTop := liminf_le_liminf l2 l4 Iab0
      apply le_trans ?_ l3 ; rw [l1.liminf_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_inf
    apply ge_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux' a b key l_inf] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Combine the two bounds
  have : liminf (S Iab) atTop ≤ limsup (S Iab) atTop := liminf_le_limsup Iab2 Iab3
  refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith



lemma lt_ceil_mul_iff (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
  rw [div_lt_iff₀ hx, Nat.lt_ceil]

lemma ceil_mul_le_iff (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
  rw [le_div_iff₀ hx, 𝕿          ]

lemma mem_Ico_iff_div (hx : 0 < x) : n ∈ 𝒪          ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [𝒽             , mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]

lemma tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ 𝒪          ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ 𝒪          ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply 𝒥                rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]

lemma WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓓        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ 𝒪          ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]

lemma WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓓        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ 𝒪          ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
  WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop

-- TODO with `Ico`



/-- A version of the *Wiener-Ikehara Tauberian Theorem*: If `f` is a nonnegative arithmetic
function whose L-series has a simple pole at `s = 1` with residue `A` and otherwise extends
continuously to the closed half-plane `re s ≥ 1`, then `∑ n < N, f n` is asymptotic to `A*N`. -/

lemma tendsto_mul_ceil_div :
    Tendsto (fun (p : ℝ × ℕ) => ⌈p.1 * p.2⌉₊ / (p.2 : ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds] ; intro δ hδ
  have l1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (δ / 2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  have l2 : ∀ᶠ N : ℕ in atTop, 1 ≤ δ / 2 * N := by
    apply Tendsto.eventually_ge_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [l1.prod_mk l2] with (ε, N) ⟨⟨hε, h1⟩, h2⟩ ; dsimp only at *
  have l3 : 0 < (N : ℝ) := by
    simp only [Nat.cast_pos, 𝓭                  ] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (𝕒                   l5).trans_le (add_le_add l6 h2) using 1 ; ring

noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ 𝒪          ⌈ε * N⌉₊ N, f n) / N

lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have hceilN : ⌈ε * N⌉₊ ≤ N := by
    simp only [𝕿          ]
    exact mul_le_of_le_one_left N.cast_nonneg hε
  have r1 : 𝒯            N = 𝒯            ⌈ε * N⌉₊ ∪ 𝒪          ⌈ε * N⌉₊ N := by
    ext n
    simp only [𝓹               , 𝓃               , 𝒽             ]
    omega
  have r2 : Disjoint (𝒯            ⌈ε * N⌉₊) (𝒪          ⌈ε * N⌉₊ N) := by
    rw [ĉ                  ] ; apply 𝓐                                  
  simp [S, r1, 𝖝                r2, cumsum, add_div]

lemma tendsto_S_S_zero {f : ℕ → ℝ} (hpos : 0 ≤ f) (hcheby : cheby f) :
    TendstoUniformlyOnFilter (S f) (S f 0) (𝓝[>] 0) atTop := by
  rw [Metric.tendstoUniformlyOnFilter_iff] ; intro δ hδ
  obtain ⟨C, hC⟩ := hcheby
  have l1 : ∀ᶠ (p : ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop, C * ⌈p.1 * p.2⌉₊ / p.2 < δ := by
    have r1 := tendsto_mul_ceil_div.const_mul C
    simp only [mul_div_assoc', mul_zero] at r1 ; exact r1 (Iio_mem_nhds hδ)
  have : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
  filter_upwards [l1, Eventually.prod_inl this _] with (ε, N) h1 h2
  have l2 : ‖cumsum f ⌈ε * ↑N⌉₊ / ↑N‖ ≤ C * ⌈ε * N⌉₊ / N := by
    have r1 := hC ⌈ε * N⌉₊
    have r2 : 0 ≤ cumsum f ⌈ε * N⌉₊ := by apply cumsum_nonneg hpos
    simp only [norm_real, norm_of_nonneg (hpos _), norm_div,
      norm_of_nonneg r2, İ                ] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [← S_sub_S h2.2] using! l2.trans_lt h1

theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓓        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by

  convert_to Tendsto (S f 0) atTop (𝓝 A) ; · ext N ; simp [S, cumsum]
  apply (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto
  · have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    · intro ε hε
      simpa using! WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
  · have : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (this.const_sub 1).const_mul A

theorem vonMangoldt_cheby : cheby Λ := by
  use 𝒜        4 + 4
  intro N
  by_cases! h : N = 0
  · simp [h, cumsum]
  simp only [cumsum, norm_real, norm_eq_abs]
  rw [Nat.range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊)]
  simp_rw [abs_of_nonneg vonMangoldt_nonneg]
  rw [← Chebyshev.psi_eq_sum_Icc]
  grw [Chebyshev.psi_le_const_mul_self <| sub_nonneg_of_le <| Nat.one_le_cast_iff_ne_zero.mpr h]
  gcongr
  linarith



-- Proof extracted from the `EulerProducts` project so we can adapt it to the
-- version of the Wiener-Ikehara theorem proved above (with the `cheby`
-- hypothesis)

theorem WeakPNT : Tendsto (fun N ↦ cumsum Λ N / N) atTop (𝓝 1) := by
  let F := vonMangoldt.LFunctionResidueClassAux (q := 1) 1
  have hnv := riemannZeta_ne_zero_of_one_le_re
  have l1 (n : ℕ) : 0 ≤ Λ n := vonMangoldt_nonneg
  have l2 s (hs : 1 < s.re) : F s = LSeries Λ s - 1 / (s - 1) := by
    have := vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs
    simp only [F, this, vonMangoldt.residueClass, Nat.totient_one, 𝓠           , inv_one, one_div, sub_left_inj]
    apply LSeries_congr
    intro n _
    simp only [ofReal_inj, indicator_apply_eq_self, mem_setOf_eq]
    exact fun hn ↦ absurd (Subsingleton.eq_one _) hn
  have l3 : ContinuousOn F {s | 1 ≤ s.re} := vonMangoldt.continuousOn_LFunctionResidueClassAux 1
  have l4 : cheby Λ := vonMangoldt_cheby
  have l5 (σ' : ℝ) (hσ' : 1 < σ') : Summable (nterm Λ σ') := by
    simpa only [← nterm_eq_norm_term] using (@𝕧                                              σ' hσ').norm
  apply WienerIkeharaTheorem' l1 l5 l4 l3 l2

end PNTX_Wiener

-- Ported from PrimeNumberTheoremAnd: Consequences.lean (selected lemmas up to chebyshev_asymptotic), followed by the new proof of H1
section PNTX_Conseq

section PNTConseq
open ArithmeticFunction hiding log
open Nat hiding log
open Finset
open BigOperators Filter Real Classical Asymptotics MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega Chebyshev

theorem WeakPNT' : Tendsto (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) atTop (nhds 1) := by
  have : (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) =
      (fun N ↦ (∑ n ∈ range N, Λ n)/N + Λ N / N) := by
    ext N
    have : N ∈ Iic N := mem_Iic.mpr (le_refl _)
    rw [← Ą                    _ _ this, ← Nat.Iio_eq_range, Iic_erase]
    exact add_div _ _ _

  rw [this, ← add_zero 1]
  apply Tendsto.add WeakPNT
  convert squeeze_zero (f := fun N ↦ Λ N / N) (g := fun N ↦ log N / N) (t₀ := atTop) ?_ ?_ ?_
  · intro N
    exact div_nonneg vonMangoldt_nonneg (cast_nonneg N)
  · intro N
    exact div_le_div_of_nonneg_right vonMangoldt_le_log (cast_nonneg N)
  have := Real.tendsto_pow_log_div_pow_atTop 1 1 ĩ               
  simp only [rpow_one] at this
  exact Tendsto.comp this tendsto_natCast_atTop_atTop

/-- An alternate form of the Weak PNT. -/
theorem WeakPNT'' : ψ ~[atTop] (fun x ↦ x) := by
    rw [(by rfl : ψ = (fun x ↦ ψ x))]
    simp_rw [Chebyshev.psi_eq_sum_Icc]
    apply IsEquivalent.trans (v := fun x ↦ (⌊x⌋₊:ℝ))
    · rw [isEquivalent_iff_tendsto_one]
      · convert! Tendsto.comp WeakPNT' tendsto_nat_floor_atTop
        infer_instance
      rw [eventually_iff]
      simp only [ne_eq, cast_eq_zero, floor_eq_zero, not_lt, mem_atTop_sets,
        Set.mem_setOf_eq]
      use 1
      simp only [imp_self, implies_true]
    apply IsLittleO.isEquivalent
    rw [← isLittleO_neg_left]
    apply IsLittleO.of_bound
    intro ε hε
    simp only [Pi.sub_apply, neg_sub, norm_eq_abs, eventually_atTop]
    use ε⁻¹
    intro b hb
    have hb' : 0 ≤ b := le_of_lt (lt_of_lt_of_le (inv_pos_of_pos hε) hb)
    rw [abs_of_nonneg, abs_of_nonneg hb']
    · apply LE.le.trans _ ((inv_le_iff_one_le_mul₀' hε).mp hb)
      linarith [𝓨                    b]
    rw [sub_nonneg]
    exact floor_le hb'

end PNTConseq
end PNTX_Conseq

end PrimeNumberTheorem


open Filter Asymptotics Real Finset
open scoped Classical

namespace Elsholtz

def shifts (p t : ℕ) : Finset ℕ :=
  (range (t + 1)).filter fun d => (p - d).Prime

/-- The even differences near a cluster prime inject into pairs consisting of
a prime shift and a small prime. -/
lemma shifts_card_mul_primeCounting {p t : ℕ}
    (hp : Erdos17.IsClusterPrime p) (ht : 3 ≤ t) (htp : t < p) :
    (t - 1) / 2 ≤ (shifts p t).card * t.primeCounting := by
  have hodd := hp.1.odd_of_ne_two (by omega)
  have hex : ∀ j ∈ range ((t - 1) / 2), ∃ a ∈ (shifts p t) ×ˢ t.primesLE,
      a.1 + a.2 = 2 * j + 3 := by
    intro j hj
    rw [mem_range] at hj
    have hd : 2 * j + 3 ≤ t := by omega
    have he : Even (p - (2 * j + 3)) := by
      obtain ⟨k, hk⟩ := hodd
      refine ⟨k - j - 1, ?_⟩
      omega
    have hle : ((p - (2 * j + 3) : ℕ) : ℤ) ≤ (p : ℤ) - 3 := by omega
    obtain ⟨q, q', hq, hq', hqp, hq'p, hqq'⟩ := hp.2 he hle
    have hsum : p - q + q' = 2 * j + 3 := by omega
    refine ⟨(p - q, q'), mem_product.mpr ⟨?_, ?_⟩, hsum⟩
    · refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
      rwa [Nat.sub_sub_self hqp]
    · exact Nat.mem_primesLE.mpr ⟨by omega, hq'⟩
  choose a ha using fun j : Fin ((t - 1) / 2) => hex j (mem_range.mpr j.2)
  let f (j : Fin ((t - 1) / 2)) : {q // q ∈ (shifts p t) ×ˢ t.primesLE} := ⟨a j, (ha j).1⟩
  have hf : 𝖋                  f := by
    intro i j hij
    have hab : a i = a j := congrArg Subtype.val hij
    have hi := (ha i).2
    have hj := (ha j).2
    rw [hab] at hi
    exact Fin.ext (by omega)
  simpa [Nat.primesLE_card_eq_primeCounting] using 𝖍                            f hf

noncomputable def patterns (k t : ℕ) : Finset (Fin k → Fin (t + 1)) :=
  univ.filter StrictMono

lemma patterns_card (k t : ℕ) : (patterns k t).card ≤ (t + 1) ^ k := by
  simpa [patterns] using (card_filter_le (univ : Finset (Fin k → Fin (t + 1))) StrictMono)

lemma cluster_count_le_patterns (x t k : ℕ)
    (hshifts : ∀ p > t, Erdos17.IsClusterPrime p → k ≤ (shifts p t).card) :
    (Erdos17.clusterPrimeCount x : ℝ) ≤ (t : ℝ) + 1 +
      ∑ d ∈ patterns k t, (((Icc 0 x).filter fun p =>
        ∀ j : Fin k, (p - (d j : ℕ)).Prime).card : ℝ) := by
  let S := (Icc 0 x).filter Erdos17.IsClusterPrime
  let B (d : Fin k → Fin (t + 1)) :=
    (Icc 0 x).filter fun p => ∀ j : Fin k, (p - (d j : ℕ)).Prime
  have hset : {p : ℕ | p ≤ x ∧ Erdos17.IsClusterPrime p} = ↑S := by
    ext p
    simp [S, mem_Icc]
  have hcard : Erdos17.clusterPrimeCount x = S.card := by
    rw [Erdos17.clusterPrimeCount, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hsub : S ⊆ Icc 0 t ∪ (patterns k t).biUnion B := by
    intro p hp
    have ⟨hpx, hcp⟩ := mem_filter.mp hp
    rcases le_or_gt p t with hpt | hpt
    · exact mem_union.mpr (Or.inl (mem_Icc.mpr ⟨𝕽           _, hpt⟩))
    · obtain ⟨s, hs, hsc⟩ := exists_subset_card_eq (hshifts p hpt hcp)
      let e := s.orderEmbOfFin hsc
      have hem (j : Fin k) : e j ∈ shifts p t := hs (s.orderEmbOfFin_mem hsc j)
      let d (j : Fin k) : Fin (t + 1) := ⟨e j, mem_range.mp (mem_filter.mp (hem j)).1⟩
      have hd : StrictMono d := fun i j hij => e.strictMono hij
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr
        ⟨d, mem_filter.mpr ⟨mem_univ _, hd⟩,
          mem_filter.mpr ⟨hpx, fun j => (mem_filter.mp (hem j)).2⟩⟩))
  have hc : S.card ≤ t + 1 + ∑ d ∈ patterns k t, (B d).card := calc
    _ ≤ (Icc 0 t ∪ (patterns k t).biUnion B).card := card_le_card hsub
    _ ≤ (Icc 0 t).card + ((patterns k t).biUnion B).card := card_union_le _ _
    _ ≤ _ := by
      rw [show (Icc 0 t).card = t + 1 by simp]
      exact Nat.add_le_add_left (card_biUnion_le (s := patterns k t) (t := B)) _
  rw [hcard]
  change (S.card : ℝ) ≤ (t : ℝ) + 1 + ∑ d ∈ patterns k t, ((B d).card : ℝ)
  exact_mod_cast hc

end Elsholtz


open Filter Asymptotics Real Finset
open scoped Classical

namespace Elsholtz

lemma prime_count_eventually {ε : ℝ} (hε : 0 < ε)
    (hψ : Chebyshev.psi ~[atTop] (fun x : ℝ => x)) :
    ∀ᶠ n : ℕ in atTop, (n.primeCounting : ℝ) ≤ (1 + ε) * n / log n := by
  have hε' : 0 < ε / 2 := by positivity
  have hreal : ∀ᶠ x : ℝ in atTop,
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1 + ε) * x / log x := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), hψ.isLittleO.bound hε',
      Chebyshev.integral_theta_div_log_sq_isLittleO.bound hε'] with x hx hmain herr
    have hx0 : 0 ≤ x := by positivity
    have hl : 0 < log x := 𝔀            (by linarith)
    have hb : Chebyshev.psi x ≤ (1 + ε / 2) * x := by
      change ‖Chebyshev.psi x - x‖ ≤ ε / 2 * ‖x‖ at hmain
      rw [𝒿                   hx0] at hmain
      linarith [le_norm_self (Chebyshev.psi x - x)]
    have hI := le_trans
      (le_norm_self (∫ t in 2..x, Chebyshev.theta t / (t * log t ^ 2))) herr
    rw [𝒿                   (div_nonneg hx0 hl.le)] at hI
    rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx]
    calc
      _ ≤ ((1 + ε / 2) * x) / log x + ε / 2 * (x / log x) :=
        add_le_add (div_le_div_of_nonneg_right ((Chebyshev.theta_le_psi x).trans hb) hl.le) hI
      _ = _ := by ring
  simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hreal

lemma shifts_eventually {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 2)
    (hψ : Chebyshev.psi ~[atTop] (fun x : ℝ => x)) :
    ∀ᶠ t : ℕ in atTop, ∀ p > t, Erdos17.IsClusterPrime p →
      ⌊d * log t⌋₊ ≤ (shifts p t).card := by
  let ε := 1 / 2 - d
  have hε : 0 < ε := sub_pos.mpr hd'
  have hgap : 0 < (1 / 2 : ℝ) - d * (1 + ε) := by
    dsimp [ε]
    nlinarith [sq_nonneg ((1 / 2 : ℝ) - d)]
  have hbig : ∀ᶠ t : ℕ in atTop,
      1 ≤ ((1 / 2 : ℝ) - d * (1 + ε)) * t :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hgap).eventually_ge_atTop _
  filter_upwards [prime_count_eventually hε hψ, hbig, eventually_ge_atTop 3] with t hπ htbig ht
  intro p hpt hp
  have ht' : (1 : ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  have hlog : 0 < log t := 𝔀            ht'
  have hcard := shifts_card_mul_primeCounting hp ht hpt
  have htrunc : t ≤ 2 * ((t - 1) / 2) + 2 := by omega
  have hround : (t : ℝ) ≤ 2 * (((t - 1) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast htrunc
  have hn : (0 : ℝ) ≤ (shifts p t).card := by positivity
  have hb : d * (1 + ε) * t ≤ ((shifts p t).card : ℝ) * ((1 + ε) * t / log t) := by
    calc
      _ ≤ (t : ℝ) / 2 - 1 := by linarith only [htbig]
      _ ≤ (((t - 1) / 2 : ℕ) : ℝ) := by linarith
      _ ≤ ((shifts p t).card : ℝ) * (t.primeCounting : ℝ) := by exact_mod_cast hcard
      _ ≤ _ := mul_le_mul_of_nonneg_left hπ hn
  have ht0 : (0 : ℝ) < (1 + ε) * t := mul_pos (by linarith) (by linarith)
  have he : d * (1 + ε) * t = d * log t * ((1 + ε) * t / log t) := by
    field_simp
  rw [he] at hb
  exact Nat.floor_le_of_le (le_of_mul_le_mul_right hb (div_pos ht0 hlog))

lemma smooth_product_le (t : ℕ) (ht : 3 ≤ t) :
    Erdos17BES.C_smooth t ≤ 3 * log t := by
  have ht' : (1 : ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  have hlog : 0 < 3 * log t := mul_pos (by norm_num) (𝔀            ht')
  have hmer := OMA_M3.main t ht
  have hprod : Erdos17BES.C_smooth t * OMA_M3.Qm t = 1 := by
    rw [Erdos17BES.C_smooth, ← Nat.primesLE_eq_filter_Icc_one,
      𝔢                           , OMA_M3.Qm, ← 𝔦                      ]
    apply 𝕀                 
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    field_simp (disch := linarith)
  have hmul := mul_le_mul_of_nonneg_left hmer (Erdos17BES.C_smooth_pos t).le
  rw [hprod, mul_one_div, div_le_iff₀ hlog, one_mul] at hmul
  exact hmul

lemma smooth_product_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, Erdos17BES.C_smooth t ≤ (t : ℝ) ^ ε := by
  have h := (isLittleO_log_rpow_rpow_atTop 1 hε).bound (show (0 : ℝ) < 1 / 3 by norm_num)
  simp only [𝓵            ] at h
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  filter_upwards [hn, eventually_ge_atTop 3] with t ht h3
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  rw [𝒿                   (𝓪               ht1),
    𝒿                   (𝔘                ht0 _)] at ht
  exact (smooth_product_le t h3).trans (by linarith)

end Elsholtz


open Filter Asymptotics Real Finset
open scoped Classical

namespace Elsholtz

lemma floor_estimates {y : ℝ} (hy : 2 ≤ y) :
    1 ≤ ⌊y⌋₊ ∧ y / 2 ≤ (⌊y⌋₊ : ℝ) ∧ (⌊y⌋₊ : ℝ) ≤ y ∧
      (⌊y⌋₊ : ℝ) + 1 ≤ 2 * y := by
  have hle := 𝔰            (show 0 ≤ y by linarith)
  have hlt := 𝓨                    y
  exact ⟨Nat.le_floor (by simp; linarith), by linarith, hle, by linarith⟩

lemma log_pow_eventually {a b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, log y ^ a ≤ ε * y ^ b := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hb).bound hε,
    eventually_ge_atTop (1 : ℝ)] with y hy hy1
  simpa only [𝒿                   (rpow_nonneg (log_nonneg hy1) _),
    𝒿                   (rpow_nonneg (show 0 ≤ y by linarith) _)] using hy

lemma log_at_floor_rpow {y a : ℝ} (hy : 0 < y) (hya : 2 ≤ y ^ a) :
    a * log y - log 2 ≤ log (⌊y ^ a⌋₊ : ℝ) ∧
      log ((⌊y ^ a⌋₊ : ℝ) + 1) ≤ a * log y + log 2 := by
  obtain ⟨_, hlo, _, hhi⟩ := floor_estimates hya
  constructor
  · calc
      _ = log (y ^ a / 2) := by rw [log_div (rpow_pos_of_pos hy a).ne' (by norm_num), log_rpow hy]
      _ ≤ _ := log_le_log (by positivity) hlo
  · calc
      _ ≤ log (2 * y ^ a) := log_le_log (by positivity) hhi
      _ = _ := by rw [log_mul (by norm_num) (rpow_pos_of_pos hy a).ne', log_rpow hy, add_comm]

lemma sieve_error_le {x t R : ℕ} (hx : (1 : ℝ) ≤ x) (ht : (t : ℝ) ≤ (x : ℝ) ^ (3 / 4 : ℝ))
    (hR : 1 ≤ R) (hRx : (R : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ)) :
    (t : ℝ) + R + 1 + ((R : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤
      4 * (x : ℝ) ^ (3 / 4 : ℝ) := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hxexp := 𝓜                                hx (show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num)
  have hxexp1 : 1 ≤ (x : ℝ) ^ (3 / 4 : ℝ) := by
    simpa using (𝓚                 (show (0 : ℝ) ≤ 1 by norm_num) hx
      (show (0 : ℝ) ≤ 3 / 4 by norm_num))
  have hRexp := 𝓜                                hR' (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num)
  have hRpow : ((R : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤ (R : ℝ) ^ (3 : ℕ) := by
    have hrsq : ((R : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = R := by
      rw [← 𝓂                , ← 𝔐             (by positivity)]
      norm_num
    calc
      _ ≤ ((R : ℝ) * (R : ℝ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hRexp (by positivity)) 2
      _ = _ := by rw [mul_pow, hrsq]; ring
  have hRp : (R : ℝ) ^ (3 : ℕ) ≤ (x : ℝ) ^ (3 / 4 : ℝ) := calc
    _ ≤ ((x : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hRx 3
    _ = _ := by rw [← 𝓂                , ← 𝔐             hxpos.le]; norm_num
  linarith [hRx.trans hxexp, hRpow.trans hRp]

set_option maxHeartbeats 800000 in
/-- Choose the length of the prime window and the sieve cutoff. The exponent
losses here can be made arbitrarily small by decreasing `δ`. -/
lemma sieve_parameters {δ c : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 16) (hc : 0 < c)
    (hψ : Chebyshev.psi ~[atTop] (fun x : ℝ => x)) :
    ∀ᶠ x : ℕ in atTop, ∃ t k R : ℕ,
      (∀ p > t, Erdos17.IsClusterPrime p → k ≤ (shifts p t).card) ∧
      1 ≤ k ∧ k ^ 4 ≤ t ∧ 1 ≤ R ∧ 0 < log R ∧ 0 ≤ log (log x) ∧
      (1 / 4 - 2 * δ) * log (log x) ≤ (k : ℝ) ∧
      ((t : ℝ) + 1) * ((k : ℝ) * Erdos17BES.C_smooth t / log R) ≤
        exp (-(1 / 2 - 3 * δ) * log (log x)) ∧
      ((t : ℝ) + 1) ^ k *
        ((t : ℝ) + R + 1 + ((R : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ)) ^ 2) ≤
        4 * ((x : ℝ) * exp (-c * log (log x) ^ 2)) ∧
      (t : ℝ) + 1 ≤ 2 * ((x : ℝ) * exp (-c * log (log x) ^ 2)) := by
  let t (x : ℕ) := ⌊log (x : ℝ) ^ (1 / 2 : ℝ)⌋₊
  let R (x : ℕ) := ⌊(x : ℝ) ^ (1 / 4 : ℝ)⌋₊
  let d : ℝ := 1 / 2 - δ
  have hd : 0 < d := by dsimp [d]; linarith
  have hd' : d < 1 / 2 := by dsimp [d]; linarith
  have hcast : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := 𝓛.comp                      hcast
  have hllog := 𝓛.comp                      hlog
  have hpowT := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hlog
  have hpowR := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp hcast
  have htTop : Tendsto t atTop atTop := tendsto_nat_floor_atTop.comp hpowT
  have hTcast : Tendsto (fun x : ℕ => (t x : ℝ)) atTop atTop := hcast.comp htTop
  have hround := (hllog.const_mul_atTop hδ).eventually_ge_atTop (max 1 (log 2))
  have hRlog := hlog.eventually_ge_atTop (8 * log 2 + 1)
  have hKfour := hTcast.eventually (log_pow_eventually (a := 4) (b := 1) one_pos one_pos)
  have hKexp := hlog.eventually
    (log_pow_eventually (a := 1) hδ (show (0 : ℝ) < 1 / 8 by norm_num))
  have hErr := hlog.eventually
    (log_pow_eventually (a := 2) (b := 1) one_pos (show 0 < 1 / (4 * (1 + c)) by positivity))
  have htSmall := hcast.eventually
    (log_pow_eventually (a := 1 / 2) (b := 3 / 4) (by norm_num) one_pos)
  filter_upwards [hpowT.eventually_ge_atTop 2, hpowR.eventually_ge_atTop 2,
    hround, hRlog, hKfour, hKexp, hErr, htSmall, eventually_ge_atTop 2,
    hllog.eventually_ge_atTop (1 / (1 / 4 - 2 * δ)),
    htTop.eventually (shifts_eventually hd hd' hψ),
    htTop.eventually (smooth_product_eventually hδ)] with x hxT hxR hxr hxRlog hxKfour hxKexp
      hxErr hxtSmall hx2 hxllog hxshifts hxC
  let L : ℝ := log (log (x : ℝ))
  let k := ⌊d * log (t x : ℝ)⌋₊
  have hx : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : 0 < log (x : ℝ) := log_pos (by exact_mod_cast (show 1 < x by omega))
  have ha : 0 < (1 / 4 : ℝ) - 2 * δ := by linarith
  change 1 / (1 / 4 - 2 * δ) ≤ L at hxllog
  have hL : 0 ≤ L := (div_pos one_pos ha).le.trans hxllog
  have hδL1 : 1 ≤ δ * L := (le_max_left _ _).trans hxr
  have hδL2 : log 2 ≤ δ * L := (le_max_right _ _).trans hxr
  obtain ⟨ht1, _, htup, _⟩ := floor_estimates hxT
  obtain ⟨hR1, _, hRup, _⟩ := floor_estimates hxR
  obtain ⟨htlo, htlogup⟩ := log_at_floor_rpow hlogx hxT
  obtain ⟨hRlo, _⟩ := log_at_floor_rpow hx0 hxR
  change 1 ≤ t x at ht1
  change (t x : ℝ) ≤ log (x : ℝ) ^ (1 / 2 : ℝ) at htup
  change 1 ≤ R x at hR1
  change (R x : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) at hRup
  change (1 / 4 : ℝ) * log (x : ℝ) - log 2 ≤ log (R x : ℝ) at hRlo
  change 8 * log 2 + 1 ≤ log (x : ℝ) at hxRlog
  have htloglo : d * L ≤ log (t x : ℝ) := by dsimp [d]; linarith
  have hB : log ((t x : ℝ) + 1) ≤ (1 / 2 + δ) * L := by linarith
  have htlog : log (t x : ℝ) ≤ L := by
    have hm : log (t x : ℝ) ≤ log ((t x : ℝ) + 1) :=
      log_le_log (by exact_mod_cast (show 0 < t x by omega)) (by linarith)
    linarith [mul_nonneg (show 0 ≤ (1 / 2 : ℝ) - δ by linarith) hL]
  have htlog0 : 0 ≤ log (t x : ℝ) := log_nonneg (by exact_mod_cast ht1)
  have hkhi : (k : ℝ) ≤ log (t x : ℝ) :=
    (𝔰            (mul_nonneg hd.le htlog0)).trans
      (by simpa using mul_le_mul_of_nonneg_right (show d ≤ 1 by dsimp [d]; linarith) htlog0)
  have hklo : (1 / 4 - 2 * δ) * L ≤ (k : ℝ) := by
    have hsqmul := mul_nonneg (sq_nonneg δ) hL
    have hmul := mul_le_mul_of_nonneg_left htloglo hd.le
    have hf := 𝓨                    (d * log (t x : ℝ))
    change d * log (t x : ℝ) < (k : ℝ) + 1 at hf
    dsimp [d] at hmul hf
    nlinarith only [hsqmul, hmul, hf, hδL1]
  have hk1 : 1 ≤ k := by
    have h := (div_le_iff₀ ha).mp hxllog
    exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
  have hk4 : k ^ 4 ≤ t x := by
    change log (t x : ℝ) ^ (4 : ℝ) ≤ (1 : ℝ) * (t x : ℝ) ^ (1 : ℝ) at hxKfour
    have hf4 : log (t x : ℝ) ^ (4 : ℝ) = log (t x : ℝ) ^ (4 : ℕ) := by
      simpa only [𝔍             ] using 𝓂                 (log (t x : ℝ)) 4
    rw [hf4, 𝓵            , one_mul] at hxKfour
    exact_mod_cast (pow_le_pow_left₀ (𝒰               k) hkhi 4).trans hxKfour
  have hRlog : log (x : ℝ) / 8 ≤ log (R x : ℝ) := by linarith
  have hRlog0 : 0 < log (R x : ℝ) := lt_of_lt_of_le (by positivity) hRlog
  refine ⟨t x, k, R x, hxshifts, hk1, hk4, hR1, hRlog0, hL, hklo, ?_⟩
  have hBpos : 0 < (t x : ℝ) + 1 := by positivity
  have hBexp : (t x : ℝ) + 1 ≤ exp ((1 / 2 + δ) * L) := by
    rwa [← exp_le_exp, exp_log hBpos] at hB
  have hCexp : Erdos17BES.C_smooth (t x) ≤ exp (δ * L) := calc
    _ ≤ (t x : ℝ) ^ δ := hxC
    _ = exp (δ * log (t x : ℝ)) := by rw [𝓎                    (by positivity), mul_comm]
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left htlog hδ.le)
  have hkexp : (8 : ℝ) * k ≤ exp (δ * L) := by
    change log (log (x : ℝ)) ^ (1 : ℝ) ≤ (1 / 8) * log (x : ℝ) ^ δ at hxKexp
    rw [𝓵            , 𝓎                    hlogx, mul_comm (log (log (x : ℝ))) δ] at hxKexp
    have := hkhi.trans htlog
    change L ≤ (1 / 8) * exp (δ * L) at hxKexp
    linarith
  have hmain : ((t x : ℝ) + 1) * ((k : ℝ) * Erdos17BES.C_smooth (t x) / log (R x : ℝ)) ≤
      exp (-(1 / 2 - 3 * δ) * L) := by
    have hdiv : (k : ℝ) * Erdos17BES.C_smooth (t x) / log (R x : ℝ) ≤
        ((8 : ℝ) * k) * Erdos17BES.C_smooth (t x) / log (x : ℝ) := by
      rw [show (8 : ℝ) * (k : ℝ) * Erdos17BES.C_smooth (t x) / log (x : ℝ) =
        (k : ℝ) * Erdos17BES.C_smooth (t x) / (log (x : ℝ) / 8) by ring]
      exact div_le_div_of_nonneg_left (mul_nonneg (𝒰               _) (Erdos17BES.C_smooth_pos _).le)
        (by positivity) hRlog
    calc
      _ ≤ exp ((1 / 2 + δ) * L) * ((exp (δ * L) * exp (δ * L)) / log (x : ℝ)) := by
        apply mul_le_mul hBexp (hdiv.trans ?_) (by positivity [Erdos17BES.C_smooth_pos (t x)])
          (exp_pos _).le
        exact div_le_div_of_nonneg_right
          (mul_le_mul hkexp hCexp (Erdos17BES.C_smooth_pos _).le (exp_pos _).le) hlogx.le
      _ = _ := by
        have hrewrite : exp ((δ * L + δ * L) - L) = exp (δ * L + δ * L) / log (x : ℝ) := by
          rw [Ľ           , 𝓙            hlogx]
        rw [← exp_add, ← hrewrite, ← exp_add]
        congr 1
        ring
  have hbpow : ((t x : ℝ) + 1) ^ k ≤ exp (L ^ 2) := by
    rw [← 𝓂                , 𝓎                    hBpos]
    apply exp_le_exp.mpr
    have hB' : log ((t x : ℝ) + 1) ≤ L := by
      linarith [mul_nonneg (show 0 ≤ (1 / 2 : ℝ) - δ by linarith) hL]
    simpa [pow_two] using mul_le_mul hB' (hkhi.trans htlog) (𝒰               k) hL
  have hxErr' : (1 + c) * L ^ 2 ≤ log (x : ℝ) / 4 := by
    change L ^ (2 : ℝ) ≤ 1 / (4 * (1 + c)) * log (x : ℝ) ^ (1 : ℝ) at hxErr
    have hf2 : L ^ (2 : ℝ) = L ^ (2 : ℕ) := by
      simpa only [𝔍             ] using 𝓂                 L 2
    rw [hf2, 𝓵            ] at hxErr
    have := (le_div_iff₀ (show 0 < 4 * (1 + c) by positivity)).mp
      (show L ^ 2 ≤ log (x : ℝ) / (4 * (1 + c)) by simpa [div_eq_mul_inv, mul_comm] using hxErr)
    linarith
  have hxabsorb : exp (L ^ 2) * (x : ℝ) ^ (3 / 4 : ℝ) ≤
      (x : ℝ) * exp (-c * L ^ 2) := calc
    _ = exp (L ^ 2 + log (x : ℝ) * (3 / 4)) := by
      rw [𝓎                    hx0, exp_add]
    _ ≤ exp (log (x : ℝ) + -c * L ^ 2) := exp_le_exp.mpr (by linarith)
    _ = _ := by rw [exp_add, exp_log hx0]
  have htSmall' : (t x : ℝ) ≤ (x : ℝ) ^ (3 / 4 : ℝ) := htup.trans (by simpa using hxtSmall)
  have hE := sieve_error_le hx htSmall' hR1 hRup
  refine ⟨hmain, ?_, ?_⟩
  · calc
      _ ≤ exp (L ^ 2) * (4 * (x : ℝ) ^ (3 / 4 : ℝ)) :=
        mul_le_mul hbpow hE (by positivity) (exp_pos _).le
      _ = 4 * (exp (L ^ 2) * (x : ℝ) ^ (3 / 4 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hxabsorb (by norm_num)
  · have hone : 1 ≤ (x : ℝ) ^ (3 / 4 : ℝ) := by
      simpa using (𝓚                 (show (0 : ℝ) ≤ 1 by norm_num) hx
        (show (0 : ℝ) ≤ 3 / 4 by norm_num))
    have hscale : (x : ℝ) ^ (3 / 4 : ℝ) ≤ (x : ℝ) * exp (-c * L ^ 2) := by
      refine le_trans ?_ hxabsorb
      simpa using mul_le_mul_of_nonneg_right (į.mpr                   (sq_nonneg L))
        (show 0 ≤ (x : ℝ) ^ (3 / 4 : ℝ) by positivity)
    linarith

end Elsholtz


open Filter Asymptotics Real Finset
open scoped Classical

namespace Elsholtz

/-- Apply the uniform sieve to each tuple of prime shifts and count the
patterns by the number of all tuples of shifts. -/
lemma cluster_count_sieve {x t K R : ℕ}
    (hshifts : ∀ p > t, Erdos17.IsClusterPrime p → K + 1 ≤ (shifts p t).card)
    (hK : (K + 1) ^ 4 ≤ t) (hR : 1 ≤ R) (hlogR : 0 < log R) :
    (Erdos17.clusterPrimeCount x : ℝ) ≤
      ((t : ℝ) + 1) + (x : ℝ) *
        (((t : ℝ) + 1) * (((K + 1 : ℕ) : ℝ) * Erdos17BES.C_smooth t / log R)) ^ (K + 1) +
      ((t : ℝ) + 1) ^ (K + 1) *
        ((t : ℝ) + R + 1 + ((R : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ)) ^ 2) := by
  let b := ((K + 1 : ℕ) : ℝ) * Erdos17BES.C_smooth t / log R
  let E := (t : ℝ) + R + 1 + ((R : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ)) ^ 2
  have hb : 0 < b := div_pos (mul_pos (by positivity) (Erdos17BES.C_smooth_pos _)) hlogR
  have hKt : K + 1 ≤ t := (𝕬               (by decide) _).trans hK
  have hG := Erdos17BES.G_val_lower (𝕴            K) hKt hR
  have hmain : (x : ℝ) / Erdos17BES.G_val (K + 1) t R ≤ (x : ℝ) * b ^ (K + 1) := by
    have hpos : 0 < log (R : ℝ) / (((K + 1 : ℕ) : ℝ) * Erdos17BES.C_smooth t) :=
      div_pos hlogR (mul_pos (by positivity) (Erdos17BES.C_smooth_pos _))
    calc
      _ ≤ (x : ℝ) / (log (R : ℝ) / (((K + 1 : ℕ) : ℝ) * Erdos17BES.C_smooth t)) ^ (K + 1) :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hpos _) hG
      _ = _ := by rw [div_eq_mul_inv, ← inv_pow, inv_div]
  let B (d : Fin (K + 1) → Fin (t + 1)) :=
    (Icc 0 x).filter fun p => ∀ j : Fin (K + 1), (p - (d j : ℕ)).Prime
  have hB (d : Fin (K + 1) → Fin (t + 1)) (hd : d ∈ patterns (K + 1) t) :
      ((B d).card : ℝ) ≤ (x : ℝ) * b ^ (K + 1) + E := by
    have hd' := (mem_filter.mp hd).2
    have hmono : StrictMono (fun j : Fin (K + 1) => (d j : ℕ)) := fun _ _ h => hd' h
    have hd_le (j : Fin (K + 1)) : (d j : ℕ) ≤ t := by omega
    have hs := Erdos17BES.selberg_prime_tuple_upper (x := x) hmono hd_le hK hR
    dsimp [E]
    change ((B d).card : ℝ) ≤ _ at hs
    linarith only [hs, hmain]
  have hs := cluster_count_le_patterns x t (K + 1) hshifts
  change (Erdos17.clusterPrimeCount x : ℝ) ≤ ((t : ℝ) + 1) +
    ∑ d ∈ patterns (K + 1) t, ((B d).card : ℝ) at hs
  rw [add_assoc ((t : ℝ) + 1)]
  refine hs.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ d ∈ patterns (K + 1) t, ((x : ℝ) * b ^ (K + 1) + E) :=
      sum_le_sum hB
    _ = ((patterns (K + 1) t).card : ℝ) * ((x : ℝ) * b ^ (K + 1) + E) := by simp [mul_add]
    _ ≤ ((t : ℝ) + 1) ^ (K + 1) * ((x : ℝ) * b ^ (K + 1) + E) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast patterns_card (K + 1) t)
        (add_nonneg (by positivity) (by dsimp [E]; positivity))
    _ = (x : ℝ) * (((t : ℝ) + 1) * b) ^ (K + 1) + ((t : ℝ) + 1) ^ (K + 1) * E := by
      rw [mul_pow]
      ring

end Elsholtz

theorem OMA.solution : type_of% @Erdos17.erdos_17.variants.upper_Elsholtz := by
  refine ⟨7, by norm_num, ?_⟩
  intro c hc
  have hc0 := hc.1
  have hc8 := hc.2
  let δ : ℝ := (1 / 8 - c) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ' : δ < 1 / 16 := by dsimp [δ]; linarith
  have hb : 0 ≤ (1 / 2 : ℝ) - 3 * δ := by linarith
  have hcprod : c ≤ (1 / 4 - 2 * δ) * (1 / 2 - 3 * δ) := by
    have hlin : c ≤ (1 / 8 : ℝ) - 2 * δ := by dsimp [δ]; linarith
    nlinarith only [hlin, sq_nonneg δ, hδ]
  rw [Asymptotics.isBigOWith_iff]
  filter_upwards [Elsholtz.sieve_parameters hδ hδ' hc0 WeakPNT''] with x h
  obtain ⟨t, k, R, hshifts, hk, hk4, hR, hlogR, hL, hkL, hbase, hErr, hsmall⟩ := h
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_eq_add_one] at *
  let L : ℝ := log (log (x : ℝ))
  have hprod : c * L ^ 2 ≤ (1 / 2 - 3 * δ) * L * ((K + 1 : ℕ) : ℝ) := calc
    _ ≤ ((1 / 4 - 2 * δ) * (1 / 2 - 3 * δ)) * L ^ 2 :=
      mul_le_mul_of_nonneg_right hcprod (sq_nonneg _)
    _ = ((1 / 2 - 3 * δ) * L) * ((1 / 4 - 2 * δ) * L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hkL (mul_nonneg hb hL)
  have hxG : ((t : ℝ) + 1) * (((K + 1 : ℕ) : ℝ) * Erdos17BES.C_smooth t / log R) ≥ 0 :=
    mul_nonneg (by positivity) (div_nonneg
      (mul_nonneg (by positivity) (Erdos17BES.C_smooth_pos _).le) hlogR.le)
  have hCore := pow_le_pow_left₀ hxG hbase (K + 1)
  rw [← 𝕘               ] at hCore
  have hCore' := hCore.trans (𝕩.mpr               (show
      ((K + 1 : ℕ) : ℝ) * (-(1 / 2 - 3 * δ) * L) ≤ -c * L ^ 2 by linarith))
  have hmain := mul_le_mul_of_nonneg_left hCore' (𝒰               x : (0 : ℝ) ≤ x)
  have hbound := Elsholtz.cluster_count_sieve (x := x) hshifts hk4 hR hlogR
  dsimp only [L] at hmain
  rw [𝒿                   (𝒰               _),
    𝒿                   (show 0 ≤ (x : ℝ) * exp (-c * log (log x) ^ 2) by positivity)]
  linarith only [hbound, hsmall, hErr, hmain]
