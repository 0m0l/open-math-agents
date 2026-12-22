import OMAStatements.S_mo_134081
open Finset renaming mem_filter → 𝒜,Icc → 𝒞,mem_Icc → 𝒥,sum_congr → 𝒩,sum_le_sum_of_subset_of_nonneg → 𝒬,mul_sum → 𝒰,card_le_card → 𝒲,sum_le_sum → 𝒵,mem_sdiff → 𝒹,sum_filter → 𝒻,mem_image → 𝒾,prod_congr → 𝓁,sum_const → 𝓅,mem_product → 𝓇,sum_comm → 𝓋,prod_pos → 𝓌,univ → 𝓍,range → 𝓎,sum_mul → 𝓐,sum_nonneg → 𝓔,card_image_of_injOn → 𝓖,mem_range → 𝓗,mem_univ → 𝓢,card_sdiff_add_card_eq_card → 𝓦,prod_div_distrib → 𝓧,mem_insert → 𝓨,sum_image → 𝓩,mem_singleton → 𝓪,filter_subset → 𝓫,disjoint_left → 𝓬,mem_Ioc → 𝓴,mem_inter → 𝓸,prod_inv_distrib → 𝓹,card_filter_add_card_filter_not → 𝓼,sum_product → 𝓿,prod_insert → 𝔀,prod_attach → 𝔁,sum_insert → 𝔂,card_range → 𝔃,sum_fiberwise_of_maps_to → 𝔇,Ioc → 𝔎,mem_coe → 𝔏,inter_subset_right → 𝔔,mem_insert_of_mem → 𝔖,mem_insert_self → 𝔗,card_singleton → 𝔘,sum_singleton → 𝔜,prod_le_prod' → 𝔞,prod_le_prod → 𝔣,induction_on → 𝔤,sum_eq_zero → 𝔥,prod_nonneg → 𝔦,mem_biUnion → 𝔧,prod_union → 𝔪,mem_union → 𝔬,prod_sum → 𝔯,sum_bij → 𝔲,mem_pi → 𝔵,sum_union → 𝕄,sum_eq_single → 𝕆,sum_empty → 𝕊,sum_add_distrib → 𝕌,strongInductionOn → 𝕍,ssubset_iff_subset_ne → 𝕎,single_le_sum → 𝕏,sdiff_union_inter → 𝕐,sdiff_subset → 𝕒,sdiff_disjoint → 𝕓,prod_union_inter → 𝕔,prod_subset → 𝕕,prod_mul_distrib → 𝕖,prod_eq_zero → 𝕗,prod_empty → 𝕘,prod_dvd_prod_of_dvd → 𝕙,prod_const → 𝕚,not_nonempty_iff_eq_empty → 𝕛,mul_prod_erase → 𝕜,mem_union_right → 𝕝,mem_union_left → 𝕞,mem_of_mem_erase → 𝕟,mem_mul → 𝕠,mem_erase → 𝕡,inter_subset_left → 𝕢,filter_true → 𝕣,dvd_prod_of_mem → 𝕤,card_union_of_disjoint → 𝕥,card_union_le → 𝕦,card_sdiff_of_subset → 𝕧,card_product → 𝕨,card_pos → 𝕩,card_pair → 𝕪,card_le_card_of_injOn → 𝕫,card_insert_of_notMem → 𝕬,card_filter_le → 𝕭,card_bij → 𝕮,card_biUnion_le → 𝕯,card_biUnion → 𝕰,Icc_self → 𝕱
open Nat renaming prime_of_mem_primeFactors → 𝒦,cast_pos → 𝒪,sqrt → 𝒯,prime_dvd_prime_iff_eq → 𝒱,pow_le_pow_left → 𝒳,mul_div_cancel' → 𝒴,mul_le_mul_left → 𝒶,dvd_of_mem_primeFactors → 𝒷,cast_nonneg → 𝒸,support_factorization → 𝒽,primesLE_card_eq_primeCounting → 𝒿,dvd_of_mem_divisors → 𝓀,le_of_dvd → 𝓂,cast_prod → 𝓆,prod_primeFactors_of_squarefree → 𝓈,pos_of_ne_zero → 𝓊,exists_prime_and_dvd → 𝓏,primesLE_eq_filter_Ioc_zero → 𝓑,lt_succ_sqrt → 𝓒,pos_of_mem_divisors → 𝓓,sqrt_le → 𝓘,le_sqrt → 𝓙,coprime_iff_gcd_eq_one → 𝓚,mem_divisors → 𝓠,div_mul_le_self → 𝓣,Prime → 𝓭,gcd_dvd_left → 𝓮,mul_le_mul_right → 𝓯,mem_primeFactors → 𝓰,div_le_div_right → 𝓱,factorization_le_iff_dvd → 𝓳,mul_le_mul → 𝓵,eq_of_mul_eq_mul_left → 𝓶,gcd_dvd_right → 𝓷,mul_dvd_mul_iff_left → 𝓺,cast_ne_zero → 𝓻,pos_of_dvd_of_pos → 𝓽,squarefree_iff_prime_squarefree → 𝔄,sub_add_cancel → 𝔅,cast_add → 𝔈,mul_pos → 𝔉,dvd_gcd → 𝔊,div_pos → 𝔍,totient_pos → 𝔐,mul_dvd_mul → 𝔑,lcm_ne_zero → 𝔒,div_add_mod → 𝔓,mul_div_cancel_left → 𝔛,cast_pow → 𝔟,cast_mul → 𝔡,card_Icc → 𝔢,primeFactors_mul → 𝔨,gcd_ne_zero_left → 𝔩,lt_two_pow_self → 𝔫,squarefree_mul → 𝔮,lt_succ_of_le → 𝔰,card_divisors → 𝔱,le_induction → 𝔳,centralBinom → 𝔴,ordProj_dvd → 𝔷,gcd_mul_lcm → 𝔸,gcd_eq_left → 𝔹,mul_div_le → 𝔾,mul_add → 𝕁,le_ceil → 𝕂
open Nat.Coprime renaming gcd_mul_right_cancel → 𝓾
open Real renaming log → 𝒢,log_le_log → 𝓃,log_le_sub_one_of_pos → 𝓉,log_pow → 𝓛,log_pos → 𝓜,log_nonneg → 𝓲,tendsto_log_atTop → 𝔚,log_div → 𝕀,rpow_pos_of_pos → 𝕷,rpow_natCast → 𝕸,rpow_mul → 𝕹,rpow_le_rpow → 𝕺,norm_eq_abs → 𝕻,lt_log_iff_exp_lt → 𝕼,log_two_lt_d9 → 𝕽,log_two_gt_d9 → 𝕾,log_rpow → 𝕿,log_prod → 𝖀,log_mul → 𝖁,log_le_log_iff → 𝖂,isLittleO_pow_log_id_atTop → 𝖃,exp_one_lt_d9 → 𝖄
open Set renaming InjOn → 𝔙
open ZMod renaming natCast_eq_zero_iff → 𝓥,natCast_self → 𝔭,val_lt → 𝕲,val_eq_zero → 𝕳,natCast_zmod_val → 𝕴,natCast_eq_natCast_iff' → 𝕵,chineseRemainder → 𝕶


/- References:
Sylvain Julien, Would the following conjectures imply Cramér’s conjecture?, 2013, https://mathoverflow.net/questions/134081
Dimitris Koukoulopoulos, The Distribution of Prime Numbers, 2019, Corollary 21.3 on the Selberg sieve, https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf#page=229
Open Math Agents, proofs/erdos-1054.lean, Chebyshev and shifted-prime sieve bounds, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/erdos-1054.lean
-/

namespace OMA.CentralPrimeSieve

open Filter Finset BigOperators
open scoped Topology Classical


private lemma harmonic_lower_bound (Y : ℕ) (hY : 1 ≤ Y) :
    𝒢        (Y : ℝ) ≤ ∑ k ∈ 𝒞          1 Y, (1 : ℝ) / (k : ℝ) := by
  have hstrong : 𝒢        ((Y + 1 : ℕ) : ℝ) ≤ ∑ k ∈ 𝒞          1 Y, (1 : ℝ) / (k : ℝ) := by
    induction Y, hY using 𝔳                with
    | base =>
      simp only [𝕱              , 𝔜                   , Nat.cast_one, div_one]
      have h := 𝓉                          (show (0 : ℝ) < (2 : ℝ) by norm_num)
      norm_num at h ⊢; linarith
    | succ m hm ih =>
      have hIcc : 𝒞          1 (m + 1) = insert (m + 1) (𝒞          1 m) := by
        ext x; simp only [𝒥             , 𝓨                ]; omega
      have hnot : m + 1 ∉ 𝒞          1 m := by simp
      rw [hIcc, 𝔂                 hnot]
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := 𝒪.mpr            (by omega)
      have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := 𝒪.mpr            (by omega)
      have hstep : 𝒢        ((m + 2 : ℕ) : ℝ) - 𝒢        ((m + 1 : ℕ) : ℝ) ≤
          1 / ((m + 1 : ℕ) : ℝ) := by
        rw [← 𝕀            hm2.ne' hm1.ne']
        have h := 𝓉                          (div_pos hm2 hm1)
        have heq : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
          field_simp; push_cast; ring
        linarith
      linarith
  have hle : 𝒢        (Y : ℝ) ≤ 𝒢        ((Y + 1 : ℕ) : ℝ) := by
    apply 𝓃               (𝒪.mpr            (by omega))
    exact_mod_cast Nat.le_succ Y
  linarith

private lemma harmonic_upper_bound (z : ℕ) (hz : 1 ≤ z) :
    ∑ k ∈ 𝒞          1 z, (1 : ℝ) / (k : ℝ) ≤ 𝒢        (z : ℝ) + 1 := by
  induction z, hz using 𝔳                with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc : 𝒞          1 (m + 1) = insert (m + 1) (𝒞          1 m) := by
      ext x; simp only [𝒥             , 𝓨                ]; omega
    have hnot : m + 1 ∉ 𝒞          1 m := by simp
    rw [hIcc, 𝔂                 hnot]
    have hm_pos : (0 : ℝ) < (m : ℝ) := 𝒪.mpr            (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := 𝒪.mpr            (by omega)
    have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ 𝒢        ((m + 1 : ℕ) : ℝ) - 𝒢        (m : ℝ) := by
      have h := 𝓉                          (div_pos hm_pos hm1_pos)
      rw [𝕀            hm_pos.ne' hm1_pos.ne'] at h
      have heq : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        field_simp; push_cast; ring
      linarith
    linarith

private lemma card_multiples_Icc_le (M L : ℕ) (hL : 1 ≤ L) :
    (((𝒞          1 M).filter (fun m => L ∣ m)).card : ℝ) ≤ (M : ℝ) / (L : ℝ) := by
  have hle : ((𝒞          1 M).filter (fun m => L ∣ m)).card ≤ M / L := by
    have hinj : 𝔙         (fun m => m / L)
        (((𝒞          1 M).filter (fun m => L ∣ m) : Finset ℕ) : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      simp only [𝔏             , 𝒜                ] at ha hb
      calc a = L * (a / L) := (𝒴                   ha.2).symm
        _ = L * (b / L) := by rw [hab]
        _ = b := 𝒴                   hb.2
    have hsub : ((𝒞          1 M).filter (fun m => L ∣ m)).image (fun m => m / L) ⊆
        𝒞          1 (M / L) := by
      intro k hk
      rcases 𝒾.mp                hk with ⟨m, hm, rfl⟩
      simp only [𝒜                , 𝒥             ] at hm
      rw [𝒥             ]
      exact ⟨𝔍           (𝓂             (by omega) hm.2) (by omega), 𝓱                    hm.1.2⟩
    calc ((𝒞          1 M).filter (fun m => L ∣ m)).card
      _ = (((𝒞          1 M).filter (fun m => L ∣ m)).image (fun m => m / L)).card :=
          (𝓖                          hinj).symm
      _ ≤ (𝒞          1 (M / L)).card := 𝒲                   hsub
      _ = M / L := by simp
  have hcast : (((𝒞          1 M).filter (fun m => L ∣ m)).card : ℝ) ≤ ((M / L : ℕ) : ℝ) := by
    exact_mod_cast hle
  have hdiv : ((M / L : ℕ) : ℝ) ≤ (M : ℝ) / (L : ℝ) := by
    rw [le_div_iff₀ (𝒪.mpr            (by omega))]
    exact_mod_cast 𝓣                   M L
  linarith

private lemma eq_prod_primeFactors_pow {n : ℕ} (hn : n ≠ 0) :
    n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
  have h := Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← h]
  change ∏ p ∈ n.factorization.support, p ^ (n.factorization p) = _
  rw [𝒽                        ]

private lemma rad_dvd_self {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, p) ∣ n := by
  conv_rhs => rw [eq_prod_primeFactors_pow hn]
  apply 𝕙                          
  intro q hq
  have h1 : 1 ≤ n.factorization q :=
    𝓊                  (Finsupp.mem_support_iff.mp (𝒽                         n ▸ hq))
  exact dvd_pow_self q (by omega)

private lemma rad_squarefree (n : ℕ) : Squarefree (∏ p ∈ n.primeFactors, p) := by
  rw [𝔄                                  ]
  intro p hp hpp
  rcases (hp.prime.dvd_finsetProd_iff _).mp (dvd_trans (dvd_mul_left p p) hpp) with ⟨q, hq, hpq⟩
  have hpeq : p = q := (𝒱                          hp (𝒦                             hq)).mp hpq
  subst hpeq
  have hsplit : (∏ x ∈ n.primeFactors, x) = p * ∏ x ∈ n.primeFactors.erase p, x :=
    (𝕜                     n.primeFactors id hq).symm
  rw [hsplit] at hpp
  have hprest : p ∣ ∏ x ∈ n.primeFactors.erase p, x := (𝓺                        hp.pos).mp hpp
  rcases (hp.prime.dvd_finsetProd_iff _).mp hprest with ⟨q2, hq2, hpq2⟩
  have := (𝒱                          hp
    (𝒦                             (𝕟                       hq2))).mp hpq2
  exact (𝕡.mp                hq2).1 this.symm

private lemma rad_primeFactors_eq (n : ℕ) :
    (∏ q ∈ n.primeFactors, q).primeFactors = n.primeFactors := by
  ext p
  have hne : (∏ q ∈ n.primeFactors, q) ≠ 0 :=
    (𝓌               fun q hq => (𝒦                             hq).pos).ne'
  rw [𝓰                   ]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    rcases (hp.prime.dvd_finsetProd_iff _).mp hdvd with ⟨q, hq, hpq⟩
    exact ((𝒱                          hp (𝒦                             hq)).mp hpq) ▸ hq
  · intro hp
    exact ⟨𝒦                             hp, 𝕤                      _ hp, hne⟩

private def primesUpTo (n : ℕ) : Finset ℕ := (𝓎            (n + 1)).filter 𝓭        

private lemma theta_le (n : ℕ) :
    ∑ p ∈ primesUpTo n, 𝒢        (p : ℝ) ≤ (n : ℝ) * 𝒢        4 := by
  have hprim : primorial n = ∏ p ∈ primesUpTo n, p := rfl
  have hle : (∏ p ∈ primesUpTo n, p : ℕ) ≤ 4 ^ n := hprim ▸ primorial_le_four_pow n
  have hprod_pos : (0 : ℝ) < (∏ p ∈ primesUpTo n, (p : ℝ)) :=
    𝓌               fun p hp => 𝒪.mpr            (𝒜.mp                 hp).2.pos
  have hle_real : (∏ p ∈ primesUpTo n, (p : ℝ)) ≤ (4 : ℝ) ^ n := by
    rw [← 𝓆            ]; exact_mod_cast hle
  calc ∑ p ∈ primesUpTo n, 𝒢        (p : ℝ)
    _ = 𝒢        (∏ p ∈ primesUpTo n, (p : ℝ)) := by
        rw [𝖀             (fun p hp => (𝒪.mpr            (𝒜.mp                 hp).2.pos).ne')]
    _ ≤ 𝒢        ((4 : ℝ) ^ n) := 𝓃               hprod_pos hle_real
    _ = (n : ℝ) * 𝒢        4 := by rw [𝓛           ]

private lemma log_four_bounds : 1.386 < 𝒢        4 ∧ 𝒢        4 < 1.387 := by
  have h4 : 𝒢        4 = 2 * 𝒢        2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, 𝓛           ]; norm_num
  rw [h4]
  constructor <;> linarith [𝕾                 , 𝕽                 ]

private lemma log_le_four_fourth_root (n : ℕ) (hn : 1 ≤ n) :
    𝒢        (n : ℝ) ≤ 4 * ((𝒯        (𝒯        n) + 1 : ℕ) : ℝ) := by
  set s := 𝒯        (𝒯        n)
  have h1 : n < (𝒯        n + 1) ^ 2 := by
    have := 𝓒                n; nlinarith
  have h2 : 𝒯        n < (s + 1) ^ 2 := by
    have := 𝓒                (𝒯        n); nlinarith
  have h3 : n < (s + 1) ^ 4 := by
    have : 𝒯        n + 1 ≤ (s + 1) ^ 2 := h2
    calc n < (𝒯        n + 1) ^ 2 := h1
      _ ≤ ((s + 1) ^ 2) ^ 2 := 𝒳                   this 2
      _ = (s + 1) ^ 4 := by ring
  have h3R : (n : ℝ) < ((s + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast h3
  have hs_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := 𝒪.mpr            (Nat.succ_pos s)
  calc 𝒢        (n : ℝ) ≤ 𝒢        (((s + 1 : ℕ) : ℝ) ^ 4) :=
        𝓃               (𝒪.mpr            hn) h3R.le
    _ = 4 * 𝒢        ((s + 1 : ℕ) : ℝ) := by rw [𝓛           ]; norm_num
    _ ≤ 4 * (((s + 1 : ℕ) : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (𝓉                          hs_pos) (by norm_num)
    _ ≤ 4 * ((s + 1 : ℕ) : ℝ) := by linarith

private lemma pi_upper (n : ℕ) (hn : 2 ^ 20 ≤ n) :
    ((primesUpTo n).card : ℝ) ≤ 3 * (n : ℝ) / 𝒢        (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := 𝒪.mpr            (by omega)
  have hlog_pos : 0 < 𝒢        (n : ℝ) := 𝓜            (by exact_mod_cast (by omega : 1 < n))
  set r := 𝒯        n
  have hsplit : (primesUpTo n).card =
      ((primesUpTo n).filter (fun p => p ≤ r)).card +
      ((primesUpTo n).filter (fun p => ¬ (p ≤ r))).card := by
    rw [𝓼                                     ]
  have hlow : (((primesUpTo n).filter (fun p => p ≤ r)).card : ℝ) ≤ (r : ℝ) := by
    have hsub : (primesUpTo n).filter (fun p => p ≤ r) ⊆ 𝒞          1 r := by
      intro p hp
      simp only [primesUpTo, 𝒜                , 𝒥             ] at hp ⊢
      exact ⟨hp.1.2.pos, hp.2⟩
    exact_mod_cast le_trans (𝒲                   hsub) (by simp)
  have hhigh : (((primesUpTo n).filter (fun p => ¬ (p ≤ r))).card : ℝ) * (𝒢        (n : ℝ) / 2) ≤
      (n : ℝ) * 𝒢        4 := by
    calc (((primesUpTo n).filter (fun p => ¬ (p ≤ r))).card : ℝ) * (𝒢        (n : ℝ) / 2)
      _ = ∑ _p ∈ (primesUpTo n).filter (fun p => ¬ (p ≤ r)), (𝒢        (n : ℝ) / 2) := by
          rw [𝓅               , nsmul_eq_mul]
      _ ≤ ∑ p ∈ (primesUpTo n).filter (fun p => ¬ (p ≤ r)), 𝒢        (p : ℝ) := by
          apply 𝒵                ; intro p hp
          simp only [𝒜                ] at hp
          have hrp : r + 1 ≤ p := by omega
          have hn_lt_p2 : n < p ^ 2 := by
            have := 𝓒                n
            calc n < (r + 1) * (r + 1) := this
              _ ≤ p * p := 𝓵              hrp hrp
              _ = p ^ 2 := (sq p).symm
          have hlog2 : 𝒢        (n : ℝ) ≤ 2 * 𝒢        (p : ℝ) := by
            calc 𝒢        (n : ℝ) ≤ 𝒢        ((p : ℝ) ^ 2) :=
                  𝓃               hn_pos (by exact_mod_cast hn_lt_p2.le)
              _ = 2 * 𝒢        (p : ℝ) := by rw [𝓛           ]; norm_num
          linarith
      _ ≤ ∑ p ∈ primesUpTo n, 𝒢        (p : ℝ) := by
          apply 𝒬                                     (𝓫                    _ _)
          intro p hp _
          exact 𝓲               (by exact_mod_cast (𝒜.mp                 hp).2.one_lt.le)
      _ ≤ (n : ℝ) * 𝒢        4 := theta_le n
  have hhigh' : (((primesUpTo n).filter (fun p => ¬ (p ≤ r))).card : ℝ) ≤
      2 * 𝒢        4 * (n : ℝ) / 𝒢        (n : ℝ) := by
    rw [le_div_iff₀ hlog_pos]; linarith
  have hr_log : (r : ℝ) * 𝒢        (n : ℝ) ≤ 0.2 * (n : ℝ) := by
    set s := 𝒯        r
    have hs_ge : 32 ≤ s := by
      have hr_ge : 1024 ≤ r := by rw [𝓙          ]; omega
      rw [𝓙          ]; omega
    have hs2_le_r : s ^ 2 ≤ r := by have := 𝓘           r; nlinarith
    have hr2_le_n : r ^ 2 ≤ n := by have := 𝓘           n; nlinarith
    have hlog_bd : 𝒢        (n : ℝ) ≤ 4 * ((s + 1 : ℕ) : ℝ) := log_le_four_fourth_root n (by omega)
    have hr_s : (r : ℝ) * (4 * ((s + 1 : ℕ) : ℝ)) ≤ 0.2 * (n : ℝ) := by
      have hnat : 20 * (r * (s + 1)) ≤ n := by
        have h1 : 20 * (s + 1) ≤ r := by
          have : 20 * (s + 1) ≤ s ^ 2 := by nlinarith
          exact le_trans this hs2_le_r
        calc 20 * (r * (s + 1)) = r * (20 * (s + 1)) := by ring
          _ ≤ r * r := 𝒶                   r h1
          _ = r ^ 2 := (sq r).symm
          _ ≤ n := hr2_le_n
      have hreal : (20 : ℝ) * ((r : ℝ) * ((s + 1 : ℕ) : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hnat
      linarith
    have h1 := mul_le_mul_of_nonneg_left hlog_bd (𝒸               r)
    linarith
  have hr_le : (r : ℝ) ≤ 0.2 * (n : ℝ) / 𝒢        (n : ℝ) := by
    rw [le_div_iff₀ hlog_pos]; exact hr_log
  have hcast : ((primesUpTo n).card : ℝ) =
      (((primesUpTo n).filter (fun p => p ≤ r)).card : ℝ) +
      (((primesUpTo n).filter (fun p => ¬ (p ≤ r))).card : ℝ) := by
    exact_mod_cast hsplit
  have hcoeff : 0.2 + 2 * 𝒢        4 ≤ 3 := by linarith [log_four_bounds.2]
  calc ((primesUpTo n).card : ℝ)
    _ ≤ (r : ℝ) + 2 * 𝒢        4 * (n : ℝ) / 𝒢        (n : ℝ) := by linarith
    _ ≤ 0.2 * (n : ℝ) / 𝒢        (n : ℝ) + 2 * 𝒢        4 * (n : ℝ) / 𝒢        (n : ℝ) := by linarith
    _ = (0.2 + 2 * 𝒢        4) * (n : ℝ) / 𝒢        (n : ℝ) := by ring
    _ ≤ 3 * (n : ℝ) / 𝒢        (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ hlog_pos.le
        exact mul_le_mul_of_nonneg_right hcoeff hn_pos.le

private lemma pi_lower (n : ℕ) (hn : 2 ^ 20 ≤ n) :
    0.6 * (n : ℝ) / 𝒢        (n : ℝ) ≤ ((primesUpTo n).card : ℝ) := by
  set m := n / 2
  have hm4 : 4 ≤ m := by omega
  have h2m_le : 2 * m ≤ n := by omega
  have hcb_pos : 0 < m.centralBinom := Nat.centralBinom_pos m
  have h4m : 4 ^ m < m * m.centralBinom := Nat.four_pow_lt_mul_centralBinom m hm4
  have hcb_le : m.centralBinom ≤ n ^ (primesUpTo n).card := by
    have hsub : m.centralBinom.primeFactors ⊆ primesUpTo n := by
      intro p hp
      rw [𝓰                   ] at hp
      simp only [primesUpTo, 𝒜                , 𝓗               ]
      refine ⟨?_, hp.1⟩
      have hdvd_fac : p ∣ (2 * m).factorial := by
        have hch := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        have hcb_dvd : m.centralBinom ∣ (2 * m).factorial := ⟨m.factorial * (2 * m - m).factorial, by
          unfold 𝔴               ; linarith⟩
        exact dvd_trans hp.2.1 hcb_dvd
      have hple : p ≤ 2 * m := (hp.1.dvd_factorial).mp hdvd_fac
      omega
    calc m.centralBinom
      _ = ∏ p ∈ m.centralBinom.primeFactors, p ^ (m.centralBinom.factorization p) :=
          eq_prod_primeFactors_pow hcb_pos.ne'
      _ ≤ ∏ _p ∈ m.centralBinom.primeFactors, n := by
          apply 𝔞                   
          intro p _
          unfold 𝔴               
          exact le_trans (Nat.pow_factorization_choose_le (by omega)) h2m_le
      _ = n ^ m.centralBinom.primeFactors.card := by rw [𝕚                ]
      _ ≤ n ^ (primesUpTo n).card := Nat.pow_le_pow_right (by omega) (𝒲                   hsub)
  have hkey_nat : 4 ^ m ≤ m * n ^ (primesUpTo n).card :=
    le_trans h4m.le (𝒶                   m hcb_le)
  have hkey_real : (4 : ℝ) ^ m ≤ (m : ℝ) * (n : ℝ) ^ (primesUpTo n).card := by
    exact_mod_cast hkey_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := 𝒪.mpr            (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := 𝒪.mpr            (by omega)
  have hlog_pos : 0 < 𝒢        (n : ℝ) := 𝓜            (by exact_mod_cast (by omega : 1 < n))
  have hlog_ineq : (m : ℝ) * 𝒢        4 ≤ 𝒢        (m : ℝ) + ((primesUpTo n).card : ℝ) * 𝒢        (n : ℝ) := by
    have h := 𝓃               (by positivity : (0 : ℝ) < (4 : ℝ) ^ m) hkey_real
    rw [𝓛           , 𝖁            hm_pos.ne' (pow_pos hn_pos _).ne', 𝓛           ] at h
    exact h
  have hlog_m : 𝒢        (m : ℝ) ≤ 0.01 * (n : ℝ) := by
    have h1 := log_le_four_fourth_root m (by omega)
    set s := 𝒯        (𝒯        m)
    have hs4 : s ^ 4 ≤ m := by
      have ha : s ^ 2 ≤ 𝒯        m := by have := 𝓘           (𝒯        m); nlinarith
      have hb : (𝒯        m) ^ 2 ≤ m := by have := 𝓘           m; nlinarith
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ ≤ (𝒯        m) ^ 2 := 𝒳                   ha 2
        _ ≤ m := hb
    have hs_ge : 20 ≤ s := by
      have : 400 ≤ 𝒯        m := by rw [𝓙          ]; omega
      rw [𝓙          ]; omega
    have hnat : 400 * (s + 1) ≤ n := by
      have hsq : 400 ≤ s ^ 2 := by nlinarith
      have hmul1 : s + 1 ≤ s ^ 2 := by nlinarith
      have : 400 * (s + 1) ≤ s ^ 4 := by
        calc 400 * (s + 1) ≤ s ^ 2 * s ^ 2 := 𝓵              hsq hmul1
          _ = s ^ 4 := by ring
      omega
    have hreal : (400 : ℝ) * ((s + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hm_ge : 0.49 * (n : ℝ) ≤ (m : ℝ) := by
    have : 49 * n ≤ 100 * m := by omega
    have hreal : (49 : ℝ) * (n : ℝ) ≤ 100 * (m : ℝ) := by exact_mod_cast this
    linarith
  rw [div_le_iff₀ hlog_pos]
  nlinarith [log_four_bounds.1]

private lemma primeFactors_lcm_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [𝔬               , 𝓰                   , 𝔒               ha hb, ha, hb,
    ne_eq, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hdvd⟩
    have hmul : p ∣ a * b := by
      rw [← 𝔸               a b]; exact dvd_mul_of_dvd_right hdvd _
    rcases hp.dvd_mul.mp hmul with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_left a b)⟩
    · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_right a b)⟩

private lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [𝔄                                  ]
  intro p hp hpp
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb0 : b ≠ 0 := hb.ne_zero
  have hlcm_ne : Nat.lcm a b ≠ 0 := 𝔒               ha0 hb0
  have hfac : 2 ≤ (Nat.lcm a b).factorization p := by
    have := (𝓳                            (pow_ne_zero 2 hp.ne_zero) hlcm_ne).mpr (by simpa [sq] using hpp)
    simpa [hp.factorization_pow] using this p
  have hfac_lcm : (Nat.lcm a b).factorization p = max (a.factorization p) (b.factorization p) := by
    have h1 := Nat.factorization_lcm ha0 hb0
    exact congrFun (congrArg DFunLike.coe h1) p
  rw [hfac_lcm] at hfac
  rcases le_max_iff.mp hfac with ha2 | hb2
  · have : p * p ∣ a := by
      rw [← sq, ← 𝓳                            (pow_ne_zero 2 hp.ne_zero) ha0]
      intro q
      by_cases hqp : q = p
      · subst hqp; simpa [hp.factorization_pow] using ha2
      · simp [hp.factorization_pow, hqp]
    exact hp.not_isUnit (ha p this)
  · have : p * p ∣ b := by
      rw [← sq, ← 𝓳                            (pow_ne_zero 2 hp.ne_zero) hb0]
      intro q
      by_cases hqp : q = p
      · subst hqp; simpa [hp.factorization_pow] using hb2
      · simp [hp.factorization_pow, hqp]
    exact hp.not_isUnit (hb p this)

private lemma sum_divisors_of_prime_prod (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (F : ℕ → ℝ) (hF1 : F 1 = 1)
    (hFmul : ∀ a b, a ≠ 0 → b ≠ 0 → a.Coprime b → F (a * b) = F a * F b) :
    ∑ k ∈ (∏ q ∈ S, q).divisors, F k = ∏ q ∈ S, (1 + F q) := by
  induction S using 𝔤                   with
  | empty => simp [hF1]
  | insert p s hps ih =>
    have hp : p.Prime := hS p (𝔗                      p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (𝔖                        hq)
    set m := ∏ q ∈ s, q
    have hcop : p.Coprime m := by
      refine (hp.coprime_iff_not_dvd).mpr fun hdvd => ?_
      rcases (hp.prime.dvd_finsetProd_iff _).mp hdvd with ⟨q, hqs, hpq⟩
      exact hps ((𝒱                          hp (hs q hqs)).mp hpq ▸ hqs)
    have hdiv_eq : (p * m).divisors = m.divisors ∪ m.divisors.image (fun k => p * k) := by
      ext d
      rw [Nat.divisors_mul, 𝕠             , 𝔬               , 𝒾               ]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rw [𝓠               ] at ha
        rcases (Nat.dvd_prime hp).mp ha.1 with rfl | rfl
        · left; simpa using hb
        · right; exact ⟨b, hb, rfl⟩
      · rintro (hd | ⟨k, hk, rfl⟩)
        · exact ⟨1, Nat.one_mem_divisors.mpr hp.ne_zero, d, hd, one_mul d⟩
        · exact ⟨p, 𝓠.mpr                ⟨dvd_rfl, hp.ne_zero⟩, k, hk, rfl⟩
    have hdisj : Disjoint m.divisors (m.divisors.image (fun k => p * k)) := by
      rw [𝓬                   ]
      intro d hdm hdim
      rcases 𝒾.mp                hdim with ⟨k, _, rfl⟩
      have hpm : p ∣ m := dvd_trans (dvd_mul_right p k) (𝓀                       hdm)
      exact hp.not_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hpm))
    rw [𝔀                  hps, 𝔀                  hps, hdiv_eq, 𝕄                hdisj]
    have himg : ∑ k ∈ m.divisors.image (fun k => p * k), F k = F p * ∑ k ∈ m.divisors, F k := by
      rw [𝓩                (fun a _ b _ h => 𝓶                         hp.pos h)]
      rw [𝒰             ]
      apply 𝒩                rfl; intro k hk
      have hk0 : k ≠ 0 := (𝓓                       hk).ne'
      have hcopk : p.Coprime k := hcop.coprime_dvd_right (𝓀                       hk)
      exact hFmul p k hp.ne_zero hk0 hcopk
    rw [himg, ih hs]; ring

private lemma sum_divisors_of_squarefree {d : ℕ} (hd : Squarefree d)
    (F : ℕ → ℝ) (hF1 : F 1 = 1)
    (hFmul : ∀ a b, a ≠ 0 → b ≠ 0 → a.Coprime b → F (a * b) = F a * F b) :
    ∑ k ∈ d.divisors, F k = ∏ q ∈ d.primeFactors, (1 + F q) := by
  have hprod := 𝓈                                   hd
  conv_lhs => rw [← hprod]
  exact sum_divisors_of_prime_prod d.primeFactors
    (fun q hq => 𝒦                             hq) F hF1 hFmul

private def muSq (d : ℕ) : ℝ := (-1 : ℝ) ^ d.primeFactors.card

private lemma muSq_one : muSq 1 = 1 := by simp [muSq]

private lemma muSq_sq (d : ℕ) : (muSq d) ^ 2 = 1 := by
  unfold muSq
  rw [← pow_mul, mul_comm _ 2, pow_mul]
  norm_num

private lemma muSq_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    muSq (a * b) = muSq a * muSq b := by
  simp only [muSq, 𝔨                    ha hb]
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    rw [𝓬                   ]
    intro p hpa hpb
    have hp := 𝒦                             hpa
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ 𝔊           (𝒷                           hpa) (𝒷                           hpb))
  rw [𝕥                             hdisj, pow_add]

private lemma sum_divisors_muSq {m : ℕ} (hm : Squarefree m) :
    ∑ k ∈ m.divisors, muSq k = if m = 1 then 1 else 0 := by
  rw [sum_divisors_of_squarefree hm muSq muSq_one (fun _ _ ha hb hc => muSq_mul ha hb hc)]
  by_cases hm1 : m = 1
  · subst hm1; simp
  · rw [if_neg hm1]
    have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by
      have := hm.ne_zero; omega)
    rcases hne with ⟨q, hq⟩
    apply 𝕗                   hq
    have hqp := 𝒦                             hq
    simp [muSq, hqp.primeFactors]

private lemma div_totient_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) / (n.totient : ℝ) = ∏ q ∈ n.primeFactors, (q : ℝ) / ((q : ℝ) - 1) := by
  have h1 : (n : ℝ) = ∏ q ∈ n.primeFactors, (q : ℝ) ^ (n.factorization q) := by
    simp_rw [← 𝔟           ]; rw [← 𝓆            ]; exact_mod_cast eq_prod_primeFactors_pow hn
  have h2 : (n.totient : ℝ) =
      ∏ q ∈ n.primeFactors, ((q : ℝ) ^ (n.factorization q - 1) * ((q : ℝ) - 1)) := by
    have hnat : n.totient = ∏ q ∈ n.primeFactors, (q ^ (n.factorization q - 1) * (q - 1)) := by
      rw [Nat.totient_eq_prod_factorization hn]
      change ∏ q ∈ n.factorization.support, q ^ (n.factorization q - 1) * (q - 1) = _
      rw [𝒽                        ]
    rw [hnat, 𝓆            ]
    apply 𝓁                 rfl; intro q hq
    have hq1 : 1 ≤ q := (𝒦                             hq).pos
    push_cast [Nat.cast_sub hq1]; rfl
  rw [h1, h2, ← 𝓧                      ]
  apply 𝓁                 rfl; intro q hq
  have hqp := 𝒦                             hq
  have hk : 1 ≤ n.factorization q :=
    𝓊                  (Finsupp.mem_support_iff.mp (𝒽                         n ▸ hq))
  have hq_pos : (0 : ℝ) < (q : ℝ) := 𝒪.mpr            hqp.pos
  have hpow : (q : ℝ) ^ (n.factorization q) = (q : ℝ) ^ (n.factorization q - 1) * (q : ℝ) := by
    rw [← pow_succ, 𝔅                  hk]
  rw [hpow, mul_div_mul_left _ _ (pow_pos hq_pos _).ne']

private def rho (h d : ℕ) : ℕ :=
  ∏ q ∈ d.primeFactors, if q ∣ h then 1 else 2

private noncomputable def gFn (h d : ℕ) : ℝ := (rho h d : ℝ) / (d : ℝ)

private noncomputable def hFn (h d : ℕ) : ℝ :=
  ∏ q ∈ d.primeFactors, ((q : ℝ) - (if q ∣ h then 1 else 2)) / (if q ∣ h then 1 else 2)

private def SqFree (z : ℕ) : Finset ℕ := (𝒞          1 z).filter Squarefree

private lemma rho_one (h : ℕ) : rho h 1 = 1 := by simp [rho]

private lemma rho_pos (h d : ℕ) : 0 < rho h d := by
  unfold rho
  apply 𝓌              ; intro q _; split_ifs <;> norm_num

private lemma rho_lcm_mul_gcd {h a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    rho h (Nat.lcm a b) * rho h (Nat.gcd a b) = rho h a * rho h b := by
  unfold rho
  rw [primeFactors_lcm_eq ha hb, Nat.primeFactors_gcd ha hb]
  exact 𝕔                      

private lemma rho_le_card_divisors {h d : ℕ} (hd : Squarefree d) :
    rho h d ≤ d.divisors.card := by
  rw [𝔱                 hd.ne_zero]
  unfold rho
  apply 𝔞                   
  intro q hq
  have h1 : 1 ≤ d.factorization q :=
    𝓊                  (Finsupp.mem_support_iff.mp (𝒽                         d ▸ hq))
  split_ifs <;> omega

private lemma rho_lcm_le_mul {h a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    rho h (Nat.lcm a b) ≤ rho h a * rho h b := by
  have h1 := rho_lcm_mul_gcd (h := h) ha hb
  have h2 := rho_pos h (Nat.gcd a b)
  nlinarith

private lemma hFn_one (h : ℕ) : hFn h 1 = 1 := by simp [hFn]

private lemma hFn_prime {h q : ℕ} (hq : q.Prime) :
    hFn h q = ((q : ℝ) - (if q ∣ h then 1 else 2)) / (if q ∣ h then 1 else 2) := by
  simp [hFn, hq.primeFactors]

private lemma hFn_pos {h : ℕ} (hEven : Even h) (d : ℕ) : 0 < hFn h d := by
  unfold hFn
  apply 𝓌              ; intro q hq
  have hqp := 𝒦                             hq
  have h2h : 2 ∣ h := even_iff_two_dvd.mp hEven
  split_ifs with hqh
  · have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
    linarith
  · have hq3 : 3 ≤ q := by
      have hne2 : q ≠ 2 := fun h2 => hqh (h2 ▸ h2h)
      have := hqp.two_le; omega
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith

private lemma hFn_mul_coprime {h a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    hFn h (a * b) = hFn h a * hFn h b := by
  unfold hFn
  rw [𝔨                    ha hb, 𝔪                ]
  rw [𝓬                   ]
  intro p hpa hpb
  have hp := 𝒦                             hpa
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ 𝔊           (𝒷                           hpa)
    (𝒷                           hpb))

private lemma gFn_one (h : ℕ) : gFn h 1 = 1 := by simp [gFn, rho_one]

private lemma gFn_pos {h d : ℕ} (hd : d ≠ 0) : 0 < gFn h d := by
  unfold gFn
  exact div_pos (𝒪.mpr            (rho_pos h d)) (𝒪.mpr            (𝓊                  hd))

private lemma gFn_lcm_eq {h a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    gFn h (Nat.lcm a b) = gFn h a * gFn h b / gFn h (Nat.gcd a b) := by
  unfold gFn
  have hrho : (rho h (Nat.lcm a b) : ℝ) * (rho h (Nat.gcd a b) : ℝ) =
      (rho h a : ℝ) * (rho h b : ℝ) := by exact_mod_cast rho_lcm_mul_gcd ha hb
  have hmul : (Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ) = (a : ℝ) * (b : ℝ) := by
    exact_mod_cast 𝔸               a b
  have haR : (a : ℝ) ≠ 0 := 𝓻.mpr                ha
  have hbR : (b : ℝ) ≠ 0 := 𝓻.mpr                hb
  have hgR : (Nat.gcd a b : ℝ) ≠ 0 := 𝓻.mpr                (𝔩                    ha)
  have hlR : (Nat.lcm a b : ℝ) ≠ 0 := 𝓻.mpr                (𝔒               ha hb)
  have hrg : (rho h (Nat.gcd a b) : ℝ) ≠ 0 := (𝒪.mpr            (rho_pos h _)).ne'
  field_simp
  linear_combination (a : ℝ) * (b : ℝ) * hrho - (rho h a : ℝ) * (rho h b : ℝ) * hmul

private lemma inv_gFn_eq_sum_hFn {h d : ℕ} (hd : Squarefree d) :
    1 / gFn h d = ∑ r ∈ d.divisors, hFn h r := by
  rw [sum_divisors_of_squarefree hd (hFn h) (hFn_one h)
    (fun _ _ ha hb hc => hFn_mul_coprime ha hb hc)]
  conv_lhs => unfold gFn rho
  rw [one_div, inv_div]
  have hd_prod : (d : ℝ) = ∏ q ∈ d.primeFactors, (q : ℝ) := by
    rw [← 𝓆            ]; exact_mod_cast (𝓈                                   hd).symm
  rw [hd_prod, 𝓆            , ← 𝓧                      ]
  apply 𝓁                 rfl; intro q hq
  have hqp := 𝒦                             hq
  rw [hFn_prime hqp]
  split_ifs
  · simp
  · simp; ring

private lemma inv_gFn_hFn_eq_sum_inv_hFn {h : ℕ} (hEven : Even h) {d : ℕ} (hd : Squarefree d) :
    1 / (gFn h d * hFn h d) = ∑ k ∈ d.divisors, 1 / hFn h k := by
  have hmul : ∀ a b, a ≠ 0 → b ≠ 0 → a.Coprime b →
      1 / hFn h (a * b) = (1 / hFn h a) * (1 / hFn h b) := by
    intro a b ha hb hc; rw [hFn_mul_coprime ha hb hc]; ring
  rw [sum_divisors_of_squarefree hd (fun k => 1 / hFn h k) (by simp [hFn_one]) hmul]
  conv_lhs => unfold gFn rho hFn
  have hd_prod : (d : ℝ) = ∏ q ∈ d.primeFactors, (q : ℝ) := by
    rw [← 𝓆            ]; exact_mod_cast (𝓈                                   hd).symm
  rw [hd_prod, 𝓆            , ← 𝓧                      , ← 𝕖                      ,
      one_div, ← 𝓹                      ]
  apply 𝓁                 rfl; intro q hq
  have hqp := 𝒦                             hq
  rw [hFn_prime hqp]
  have h2h : 2 ∣ h := even_iff_two_dvd.mp hEven
  split_ifs with hqh
  · have hq1 : (q : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
      linarith
    have hq0 : (q : ℝ) ≠ 0 := (𝒪.mpr            hqp.pos).ne'
    field_simp; ring
  · have hq3 : 3 ≤ q := by
      have hne2 : q ≠ 2 := fun h2 => hqh (h2 ▸ h2h)
      have := hqp.two_le; omega
    have hq2 : (q : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      linarith
    have hq0 : (q : ℝ) ≠ 0 := (𝒪.mpr            hqp.pos).ne'
    field_simp; ring

private lemma zmod_card_quad_solutions_prod (h : ℕ) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∀ (D : ℕ) [NeZero D], ∏ q ∈ S, q = D →
      (𝓍.filter           (fun a : ZMod D => a * (a + (h : ZMod D)) = 0)).card =
        ∏ q ∈ S, if q ∣ h then 1 else 2 := by
  induction S using 𝔤                   with
  | empty =>
    intro D _ hD
    rw [𝕘                ] at hD ⊢
    subst hD
    have huniv : 𝓍.filter           (fun a : ZMod 1 => a * (a + (h : ZMod 1)) = 0) = {0} := by
      ext a
      simp only [𝒜                , 𝓢              , true_and, 𝓪                   ]
      exact ⟨fun _ => Subsingleton.elim a 0, fun _ => Subsingleton.elim _ _⟩
    rw [huniv, 𝔘                    ]
  | insert p s hps ih =>
    intro D _ hD
    have hp : p.Prime := hS p (𝔗                      p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (𝔖                        hq)
    set m := ∏ q ∈ s, q
    have hm_pos : 0 < m := 𝓌               fun q hq => (hs q hq).pos
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero m := ⟨hm_pos.ne'⟩
    have hcop : p.Coprime m := by
      refine (hp.coprime_iff_not_dvd).mpr fun hdvd => ?_
      rcases (hp.prime.dvd_finsetProd_iff _).mp hdvd with ⟨q, hqs, hpq⟩
      exact hps ((𝒱                          hp (hs q hqs)).mp hpq ▸ hqs)
    rw [𝔀                  hps] at hD ⊢
    subst hD
    let e := 𝕶                     hcop
    have hmul_card : (𝓍.filter           (fun a : ZMod (p * m) => a * (a + (h : ZMod (p * m))) = 0)).card =
        (𝓍.filter           (fun a : ZMod p => a * (a + (h : ZMod p)) = 0)).card *
        (𝓍.filter           (fun b : ZMod m => b * (b + (h : ZMod m)) = 0)).card := by
      rw [← 𝕨                  ]
      apply 𝕮               (fun a _ => e a)
      · intro a ha
        simp only [𝒜                , 𝓢              , true_and, 𝓇                 ] at ha ⊢
        have hmap : e (a * (a + (h : ZMod (p * m)))) = 0 := by rw [ha, map_zero]
        rw [map_mul, map_add, map_natCast] at hmap
        exact ⟨congrArg Prod.fst hmap, congrArg Prod.snd hmap⟩
      · intro a1 _ a2 _ h1; exact e.injective h1
      · intro x hx
        simp only [𝓇                 , 𝒜                , 𝓢              , true_and] at hx
        refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
        simp only [𝒜                , 𝓢              , true_and]
        apply e.injective
        rw [map_mul, map_add, map_natCast, map_zero, e.apply_symm_apply]
        exact Prod.ext hx.1 hx.2
    rw [hmul_card, ih hs m rfl]
    congr 1
    have : Fact p.Prime := ⟨hp⟩
    by_cases hph : p ∣ h
    · rw [if_pos hph]
      have hh0 : (h : ZMod p) = 0 := (𝓥                        h p).mpr hph
      have hset : 𝓍.filter           (fun a : ZMod p => a * (a + (h : ZMod p)) = 0) = {0} := by
        ext a; simp [hh0]
      rw [hset, 𝔘                    ]
    · rw [if_neg hph]
      have hhne : (h : ZMod p) ≠ 0 := mt (𝓥                        h p).mp hph
      have hne : (0 : ZMod p) ≠ -(h : ZMod p) := fun h0 => hhne (neg_eq_zero.mp h0.symm)
      have hset : 𝓍.filter           (fun a : ZMod p => a * (a + (h : ZMod p)) = 0) =
          {0, -(h : ZMod p)} := by
        ext a
        simp only [𝒜                , 𝓢              , true_and, 𝓨                ,
          𝓪                   , mul_eq_zero, add_eq_zero_iff_eq_neg]
      rw [hset, 𝕪                hne]

private lemma zmod_card_quad_solutions {h D : ℕ} (hD : Squarefree D) [NeZero D] :
    (𝓍.filter           (fun a : ZMod D => a * (a + (h : ZMod D)) = 0)).card = rho h D :=
  zmod_card_quad_solutions_prod h D.primeFactors
    (fun _q hq => 𝒦                             hq) D (𝓈                                   hD)

private lemma crt_decomp_solutions (h D x : ℕ) [NeZero D] :
    ((𝒞          1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card =
      ∑ r ∈ 𝓍.filter           (fun a : ZMod D => a * (a + (h : ZMod D)) = 0),
        ((𝒞          1 x).filter (fun n : ℕ => (n : ZMod D) = r)).card := by
  set R : Finset (ZMod D) := 𝓍.filter           (fun a : ZMod D => a * (a + (h : ZMod D)) = 0)
  have hdisj : (R : Set (ZMod D)).PairwiseDisjoint
      (fun r => (𝒞          1 x).filter (fun n : ℕ => (n : ZMod D) = r)) := by
    intro r1 _ r2 _ hne
    rw [Function.onFun, 𝓬                   ]
    intro n h1 h2
    simp only [𝒜                ] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [← 𝕰                   hdisj]
  congr 1
  ext n
  simp only [𝒜                , 𝔧                 , R, 𝓢              , true_and]
  constructor
  · rintro ⟨hn, hdvd⟩
    refine ⟨(n : ZMod D), ?_, hn, rfl⟩
    have h0 : ((n * (n + h) : ℕ) : ZMod D) = 0 := (𝓥                        _ _).mpr hdvd
    simpa [𝔡           , 𝔈           ] using h0
  · rintro ⟨r, hr, hn, rfl⟩
    refine ⟨hn, (𝓥                        _ _).mp ?_⟩
    simpa [𝔡           , 𝔈           ] using hr

private lemma crt_count_solutions_bounds (h D x : ℕ) (hD : Squarefree D) :
    (x : ℝ) * gFn h D - (rho h D : ℝ) ≤
      (((𝒞          1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card : ℝ) ∧
    (((𝒞          1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card : ℝ) ≤
      (x : ℝ) * gFn h D + (rho h D : ℝ) := by
  have hD_pos : 0 < D := 𝓊                  hD.ne_zero
  have : NeZero D := ⟨hD.ne_zero⟩
  set R : Finset (ZMod D) := 𝓍.filter           (fun a : ZMod D => a * (a + (h : ZMod D)) = 0)
  have hR_card : R.card = rho h D := zmod_card_quad_solutions hD
  have hdecomp := crt_decomp_solutions h D x
  constructor
  · -- Lower bound
    have hfib_low : ∀ r : ZMod D,
        x / D ≤ ((𝒞          1 x).filter (fun n : ℕ => (n : ZMod D) = r)).card := by
      intro r
      let b0 : ℕ := if r.val = 0 then D else r.val
      have hb0_pos : 1 ≤ b0 := by
        dsimp only [b0]; split_ifs with h0; exact hD_pos; omega
      have hb0_le : b0 ≤ D := by
        dsimp only [b0]; split_ifs with h0; exact le_rfl; exact le_of_lt (𝕲           r)
      have hb0_cast : (b0 : ZMod D) = r := by
        dsimp only [b0]; split_ifs with h0
        · rw [𝔭                ]; exact ((𝕳                r).mp h0).symm
        · exact 𝕴                     r
      let g : ℕ → ℕ := fun q => q * D + b0
      have hinj : 𝔙         g (𝓎            (x / D) : Set ℕ) := by
        intro q1 _ q2 _ heq; dsimp only [g] at heq
        exact Nat.eq_of_mul_eq_mul_right hD_pos (by omega)
      have hsub : (𝓎            (x / D)).image g ⊆ (𝒞          1 x).filter (fun n : ℕ => (n : ZMod D) = r) := by
        intro n hn
        rcases 𝒾.mp                hn with ⟨q, hq, rfl⟩
        rw [𝓗               ] at hq
        simp only [𝒜                , 𝒥             , g]
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · have : (q + 1) * D ≤ (x / D) * D := 𝓯                    D hq
          have := 𝓣                   x D
          nlinarith
        · rw [𝔈           , 𝔡           , 𝔭                , mul_zero, zero_add, hb0_cast]
      calc x / D = (𝓎            (x / D)).card := (𝔃                 _).symm
        _ = ((𝓎            (x / D)).image g).card := (𝓖                          hinj).symm
        _ ≤ ((𝒞          1 x).filter (fun n : ℕ => (n : ZMod D) = r)).card := 𝒲                   hsub
    have hnat_ge : rho h D * (x / D) ≤ ((𝒞          1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card := by
      rw [hdecomp]
      calc rho h D * (x / D) = R.card * (x / D) := by rw [hR_card]
        _ = ∑ _r ∈ R, (x / D) := by rw [𝓅               , smul_eq_mul]
        _ ≤ ∑ r ∈ R, ((𝒞          1 x).filter (fun n : ℕ => (n : ZMod D) = r)).card :=
            𝒵                 fun r _ => hfib_low r
    have hcast : (rho h D : ℝ) * ((x / D : ℕ) : ℝ) ≤
        (((𝒞          1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card : ℝ) := by exact_mod_cast hnat_ge
    have hfl : (x : ℝ) / (D : ℝ) - 1 ≤ ((x / D : ℕ) : ℝ) := by
      have h1 : x < (x / D + 1) * D := by
        have := 𝔓               x D; have := Nat.mod_lt x hD_pos; nlinarith
      have h1R : (x : ℝ) < (((x / D : ℕ) : ℝ) + 1) * (D : ℝ) := by exact_mod_cast h1
      rw [sub_le_iff_le_add, div_le_iff₀ (𝒪.mpr            hD_pos)]; linarith
    have hmul := mul_le_mul_of_nonneg_left hfl (𝒸               (rho h D))
    have hrew : (rho h D : ℝ) * ((x : ℝ) / (D : ℝ) - 1) = (x : ℝ) * gFn h D - (rho h D : ℝ) := by
      unfold gFn; ring
    linarith
  · -- Upper bound
    have hfib_upp : ∀ r : ZMod D,
        ((𝒞          1 x).filter (fun n : ℕ => (n : ZMod D) = r)).card ≤ x / D + 1 := by
      intro r
      set F : Finset ℕ := (𝒞          1 x).filter (fun n : ℕ => (n : ZMod D) = r)
      have hinj : 𝔙         (fun n => (n - 1) / D) (F : Set ℕ) := by
        intro a ha b hb hq
        dsimp only at hq
        simp only [𝔏             , F, 𝒜                , 𝒥             ] at ha hb
        have h1 : (a - 1) % D = (b - 1) % D := by
          have ha1 : a = (a - 1) + 1 := (𝔅                  ha.1.1).symm
          have hb1 : b = (b - 1) + 1 := (𝔅                  hb.1.1).symm
          have hca : ((a - 1 : ℕ) : ZMod D) = ((b - 1 : ℕ) : ZMod D) := by
            have : ((a - 1 : ℕ) : ZMod D) + 1 = ((b - 1 : ℕ) : ZMod D) + 1 := by
              have := ha.2.trans hb.2.symm
              rw [ha1, hb1] at this; simpa [𝔈           ] using this
            exact add_right_cancel this
          exact (𝕵                            (a - 1) (b - 1) D).mp hca
        have e1 := 𝔓               (a - 1) D
        have e2 := 𝔓               (b - 1) D
        have hmul : D * ((a - 1) / D) = D * ((b - 1) / D) := congrArg (D * ·) hq
        have ha1 : 1 ≤ a := ha.1.1
        have hb1 : 1 ≤ b := hb.1.1
        omega
      have hsub : F.image (fun n => (n - 1) / D) ⊆ 𝓎            (x / D + 1) := by
        intro k hk
        rcases 𝒾.mp                hk with ⟨n, hn, rfl⟩
        simp only [F, 𝒜                , 𝒥             ] at hn
        rw [𝓗               ]
        exact 𝔰                 (𝓱                    (by omega))
      calc F.card = (F.image (fun n => (n - 1) / D)).card := (𝓖                          hinj).symm
        _ ≤ (𝓎            (x / D + 1)).card := 𝒲                   hsub
        _ = x / D + 1 := 𝔃                 _
    have hnat_le : ((𝒞          1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card ≤
        rho h D * (x / D + 1) := by
      rw [hdecomp]
      calc ∑ r ∈ R, ((𝒞          1 x).filter (fun n : ℕ => (n : ZMod D) = r)).card
        _ ≤ ∑ _r ∈ R, (x / D + 1) := 𝒵                 fun r _ => hfib_upp r
        _ = R.card * (x / D + 1) := by rw [𝓅               , smul_eq_mul]
        _ = rho h D * (x / D + 1) := by rw [hR_card]
    have hcast : (((𝒞          1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card : ℝ) ≤
        (rho h D : ℝ) * (((x / D : ℕ) : ℝ) + 1) := by exact_mod_cast hnat_le
    have hdiv : ((x / D : ℕ) : ℝ) ≤ (x : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ (𝒪.mpr            hD_pos)]
      exact_mod_cast 𝓣                   x D
    calc (((𝒞          1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card : ℝ)
      _ ≤ (rho h D : ℝ) * (((x / D : ℕ) : ℝ) + 1) := hcast
      _ ≤ (rho h D : ℝ) * ((x : ℝ) / (D : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (𝒸               _)
      _ = (x : ℝ) * gFn h D + (rho h D : ℝ) := by unfold gFn; ring

private lemma geom_sum_inv_le (q : ℝ) (hq : 1 < q) (Y : ℕ) :
    ∑ e ∈ 𝓎            (Y + 1), (1 / q) ^ e ≤ q / (q - 1) := by
  have hq0 : 0 < q := by linarith
  have h1q : (1 / q) ≠ 1 := by
    intro h; rw [div_eq_one_iff_eq hq0.ne'] at h; linarith
  rw [geom_sum_eq h1q]
  have hpos : 0 < 1 - 1 / q := by rw [sub_pos, div_lt_one hq0]; exact hq
  have hneg : 1 / q - 1 ≠ 0 := by linarith
  have hpow : 0 ≤ (1 / q) ^ (Y + 1) := by positivity
  have hrew : ((1 / q) ^ (Y + 1) - 1) / (1 / q - 1) = (1 - (1 / q) ^ (Y + 1)) / (1 - 1 / q) := by
    rw [div_eq_div_iff hneg hpos.ne']; ring
  rw [hrew]
  calc (1 - (1 / q) ^ (Y + 1)) / (1 - 1 / q)
    _ ≤ 1 / (1 - 1 / q) := div_le_div_of_nonneg_right (by linarith) hpos.le
    _ = q / (q - 1) := by
        rw [div_eq_div_iff hpos.ne' (by linarith : q - 1 ≠ 0)]; field_simp

private lemma arith_geom_sum_le (q : ℝ) (hq : 2 < q) (z : ℕ) :
    ∑ e ∈ 𝒞          1 z, ((e : ℝ) + 1) / q ^ e ≤ (2 * q - 1) / (q - 1) ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hexact : ∀ m : ℕ, ∑ e ∈ 𝒞          1 m, ((e : ℝ) + 1) / q ^ e =
      (2 * q - 1) / (q - 1) ^ 2 -
        (((m : ℝ) + 2) * q - ((m : ℝ) + 1)) / (q ^ m * (q - 1) ^ 2) := by
    intro m
    induction m with
    | zero =>
      simp only [show 𝒞          1 0 = ∅ by decide, 𝕊               , Nat.cast_zero, pow_zero,
        one_mul]
      ring
    | succ k ih =>
      have hIcc : 𝒞          1 (k + 1) = insert (k + 1) (𝒞          1 k) := by
        ext x; simp only [𝒥             , 𝓨                ]; omega
      have hnot : k + 1 ∉ 𝒞          1 k := by simp
      rw [hIcc, 𝔂                 hnot, ih]
      have hqk : q ^ k ≠ 0 := (pow_pos hq0 k).ne'
      have hqk1 : q ^ (k + 1) = q ^ k * q := pow_succ q k
      have hq12 : (q - 1) ^ 2 ≠ 0 := (sq_pos_of_pos hq1).ne'
      rw [hqk1]; push_cast
      field_simp
      ring
  rw [hexact z]
  have hrem_nn : 0 ≤ (((z : ℝ) + 2) * q - ((z : ℝ) + 1)) / (q ^ z * (q - 1) ^ 2) := by
    apply div_nonneg
    · nlinarith [𝒸               (α := ℝ) z]
    · positivity
  linarith

private lemma selberg_G_step1 (h Y : ℕ) (hh : 0 < h) (hY : 2 ≤ Y) :
    𝒢        (Y : ℝ) ≤
      (∑ k ∈ (𝒞          1 Y).filter (fun k => k.Coprime h), (1 : ℝ) / (k : ℝ)) *
        ((h : ℝ) / (h.totient : ℝ)) := by
  set Ch := (𝒞          1 Y).filter (fun k => k.Coprime h)
  set Sh := ∑ k ∈ Ch, (1 : ℝ) / (k : ℝ)
  set Uh := (𝒞          1 Y).filter (fun u => u.primeFactors ⊆ h.primeFactors)
  have hharm : 𝒢        (Y : ℝ) ≤ ∑ m ∈ 𝒞          1 Y, (1 : ℝ) / (m : ℝ) :=
    harmonic_lower_bound Y (by omega)
  have hfac_prod : ∑ m ∈ 𝒞          1 Y, (1 : ℝ) / (m : ℝ) ≤
      Sh * ∑ u ∈ Uh, (1 : ℝ) / (u : ℝ) := by
    let splitU : ℕ → ℕ := fun m =>
      ∏ q ∈ m.primeFactors ∩ h.primeFactors, q ^ (m.factorization q)
    let splitK : ℕ → ℕ := fun m =>
      ∏ q ∈ m.primeFactors \ h.primeFactors, q ^ (m.factorization q)
    have hsplit_eq : ∀ m ∈ 𝒞          1 Y, splitK m * splitU m = m := by
      intro m hm
      have hm0 : m ≠ 0 := by rw [𝒥             ] at hm; omega
      have hdisj : Disjoint (m.primeFactors \ h.primeFactors) (m.primeFactors ∩ h.primeFactors) :=
        𝕓.mono_right                     𝔔                        
      have hunion : (m.primeFactors \ h.primeFactors) ∪ (m.primeFactors ∩ h.primeFactors) =
          m.primeFactors := 𝕐                        _ _
      simp only [splitK, splitU, ← 𝔪                 hdisj, hunion]
      exact (eq_prod_primeFactors_pow hm0).symm
    have hmem : ∀ m ∈ 𝒞          1 Y, (splitK m, splitU m) ∈ Ch ×ˢ Uh := by
      intro m hm
      have hmY : m ≤ Y := (𝒥.mp              hm).2
      have hku := hsplit_eq m hm
      have hk_pos : 1 ≤ splitK m := 𝓌               fun q hq =>
        pow_pos (𝒦                             (𝒹.mp                hq).1).pos _
      have hu_pos : 1 ≤ splitU m := 𝓌               fun q hq =>
        pow_pos (𝒦                             (𝓸.mp                hq).1).pos _
      have hk_le : splitK m ≤ Y := by
        have : splitK m ≤ splitK m * splitU m := Nat.le_mul_of_pos_right _ hu_pos
        omega
      have hu_le : splitU m ≤ Y := by
        have : splitU m ≤ splitK m * splitU m := Nat.le_mul_of_pos_left _ hk_pos
        omega
      have hk_cop : (splitK m).Coprime h := by
        rw [𝓚                         ]
        by_contra hne
        obtain ⟨p, hp, hpdvd⟩ := 𝓏                        hne
        have hpk : p ∣ splitK m := dvd_trans hpdvd (𝓮                _ _)
        have hph : p ∣ h := dvd_trans hpdvd (𝓷                 _ _)
        rcases (hp.prime.dvd_finsetProd_iff _).mp hpk with ⟨q, hq, hpq⟩
        have hqp := 𝒦                             (𝒹.mp                hq).1
        have hp_eq_q : p = q :=
          (𝒱                          hp hqp).mp (hp.dvd_of_dvd_pow hpq)
        exact (𝒹.mp                hq).2 (hp_eq_q ▸ 𝓰.mpr                    ⟨hp, hph, hh.ne'⟩)
      have hu_pf : (splitU m).primeFactors ⊆ h.primeFactors := by
        intro p hp
        have hpp := 𝒦                             hp
        have hpdvd := 𝒷                           hp
        rcases (hpp.prime.dvd_finsetProd_iff _).mp hpdvd with ⟨q, hq, hpq⟩
        have hqp := 𝒦                             (𝓸.mp                hq).1
        have hp_eq_q : p = q :=
          (𝒱                          hpp hqp).mp (hpp.dvd_of_dvd_pow hpq)
        exact hp_eq_q ▸ (𝓸.mp                hq).2
      simp only [𝓇                 , Ch, Uh, 𝒜                , 𝒥             ]
      exact ⟨⟨⟨hk_pos, hk_le⟩, hk_cop⟩, ⟨⟨hu_pos, hu_le⟩, hu_pf⟩⟩
    have hinj : ∀ m1 ∈ 𝒞          1 Y, ∀ m2 ∈ 𝒞          1 Y,
        (splitK m1, splitU m1) = (splitK m2, splitU m2) → m1 = m2 := by
      intro m1 hm1 m2 hm2 heq
      rw [Prod.mk.injEq] at heq
      rw [← hsplit_eq m1 hm1, ← hsplit_eq m2 hm2, heq.1, heq.2]
    let Fp : ℕ × ℕ → ℝ := fun p => (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))
    have hprod_sum : Sh * ∑ u ∈ Uh, (1 : ℝ) / (u : ℝ) = ∑ p ∈ Ch ×ˢ Uh, Fp p := by
      rw [𝓿                 ]
      simp only [Sh, Fp]
      rw [𝓐             ]
      apply 𝒩                rfl; intro k _
      rw [𝒰             ]
      apply 𝒩                rfl; intro u _; ring
    rw [hprod_sum]
    calc ∑ m ∈ 𝒞          1 Y, (1 : ℝ) / (m : ℝ)
      _ = ∑ m ∈ 𝒞          1 Y, Fp (splitK m, splitU m) := by
          apply 𝒩                rfl; intro m hm
          dsimp only [Fp]
          conv_lhs => rw [← hsplit_eq m hm]
          push_cast; rfl
      _ = ∑ p ∈ (𝒞          1 Y).image (fun m => (splitK m, splitU m)), Fp p :=
          (𝓩                (f := Fp) hinj).symm
      _ ≤ ∑ p ∈ Ch ×ˢ Uh, Fp p := by
          apply 𝒬                                    
          · intro p hp
            rcases 𝒾.mp                hp with ⟨m, hm, rfl⟩
            exact hmem m hm
          · intro _ _ _; dsimp only [Fp]; positivity
  have hUh_le : ∑ u ∈ Uh, (1 : ℝ) / (u : ℝ) ≤ (h : ℝ) / (h.totient : ℝ) := by
    rw [div_totient_eq_prod hh.ne']
    let P := h.primeFactors
    let E := P.pi (fun _ => 𝓎            (Y + 1))
    let enc : ℕ → ∀ q ∈ P, ℕ := fun u q _ => u.factorization q
    have hu_eq : ∀ u ∈ Uh, u = ∏ q ∈ P, q ^ (u.factorization q) := by
      intro u hu
      simp only [Uh, 𝒜                , 𝒥             ] at hu
      conv_lhs => rw [eq_prod_primeFactors_pow (by omega : u ≠ 0)]
      apply 𝕕                  hu.2
      intro q _ hqu
      have : u.factorization q = 0 :=
        Finsupp.notMem_support_iff.mp (𝒽                         u ▸ hqu)
      simp [this]
    have henc_mem : ∀ u ∈ Uh, enc u ∈ E := by
      intro u hu
      simp only [Uh, 𝒜                , 𝒥             ] at hu
      rw [𝔵            ]; intro q hq; rw [𝓗               ]
      have hqp := 𝒦                             hq
      have hpow_le : q ^ (u.factorization q) ≤ u :=
        𝓂             (by omega) (𝔷               u q)
      have hlt : u.factorization q < 2 ^ (u.factorization q) :=
        𝔫                   (n := u.factorization q)
      have h2q : 2 ^ (u.factorization q) ≤ q ^ (u.factorization q) :=
        𝒳                   hqp.two_le _
      have huY : u ≤ Y := hu.1.2
      dsimp only [enc]
      omega
    have henc_val : ∀ u ∈ Uh,
        (1 : ℝ) / (u : ℝ) = ∏ q ∈ P.attach, (1 / (q.1 : ℝ)) ^ (enc u q.1 q.2) := by
      intro u hu
      have hprodR : (u : ℝ) = ∏ q ∈ P.attach, (q.1 : ℝ) ^ (enc u q.1 q.2) := by
        dsimp only [enc]
        rw [𝔁                  P (fun q => (q : ℝ) ^ (u.factorization q))]
        simp_rw [← 𝔟           ]; rw [← 𝓆            ]
        exact_mod_cast hu_eq u hu
      rw [hprodR, one_div, ← 𝓹                      ]
      apply 𝓁                 rfl; intro q _
      rw [one_div, inv_pow]
    have henc_inj : ∀ u1 ∈ Uh, ∀ u2 ∈ Uh, enc u1 = enc u2 → u1 = u2 := by
      intro u1 hu1 u2 hu2 heq
      rw [hu_eq u1 hu1, hu_eq u2 hu2]
      apply 𝓁                 rfl; intro q hq
      have := congrFun (congrFun heq q) hq
      simp only [enc] at this
      rw [this]
    let Fe : (∀ q ∈ P, ℕ) → ℝ := fun f => ∏ q ∈ P.attach, (1 / (q.1 : ℝ)) ^ (f q.1 q.2)
    calc ∑ u ∈ Uh, (1 : ℝ) / (u : ℝ)
      _ = ∑ u ∈ Uh, Fe (enc u) := 𝒩                rfl henc_val
      _ = ∑ f ∈ Uh.image enc, Fe f := (𝓩                (f := Fe) henc_inj).symm
      _ ≤ ∑ f ∈ E, Fe f := by
          apply 𝒬                                    
          · intro f hf
            rcases 𝒾.mp                hf with ⟨u, hu, rfl⟩
            exact henc_mem u hu
          · intro _ _ _; dsimp only [Fe]; exact 𝔦                  (fun _ _ => by positivity)
      _ = ∏ q ∈ P, ∑ e ∈ 𝓎            (Y + 1), (1 / (q : ℝ)) ^ e := by
          rw [𝔯              ]
      _ ≤ ∏ q ∈ P, (q : ℝ) / ((q : ℝ) - 1) := by
          apply 𝔣                  
          · intro _ _; exact 𝓔                 (fun _ _ => by positivity)
          · intro q hq
            have hq1 : (1 : ℝ) < (q : ℝ) := by
              exact_mod_cast (𝒦                             hq).one_lt
            exact geom_sum_inv_le (q : ℝ) hq1 Y
  have hSh_nn : 0 ≤ Sh := 𝓔                 (fun _ _ => by positivity)
  exact le_trans hharm (le_trans hfac_prod (mul_le_mul_of_nonneg_left hUh_le hSh_nn))

private lemma selberg_G_step2 (h z : ℕ) (hEven : Even h) :
    (∑ k ∈ (𝒞          1 (𝒯        z)).filter (fun k => k.Coprime h), (1 : ℝ) / (k : ℝ)) ^ 2 ≤
      ∑ r ∈ SqFree z, 1 / hFn h r := by
  set Y := 𝒯        z
  have hY2_le : Y * Y ≤ z := 𝓘           z
  set Ch := (𝒞          1 Y).filter (fun k => k.Coprime h)
  set Sh := ∑ k ∈ Ch, (1 : ℝ) / (k : ℝ)
  set Cz := (𝒞          1 z).filter (fun n => n.Coprime h)
  have hSh2_le : Sh ^ 2 ≤ ∑ n ∈ Cz, (n.divisors.card : ℝ) / (n : ℝ) := by
    have hprod_eq : Sh ^ 2 = ∑ p ∈ Ch ×ˢ Ch, (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) := by
      rw [sq, 𝓿                 ]
      simp only [Sh]
      rw [𝓐             ]
      apply 𝒩                rfl; intro a _
      rw [𝒰             ]
      apply 𝒩                rfl; intro b _; push_cast; ring
    rw [hprod_eq]
    have hmaps : ∀ p ∈ Ch ×ˢ Ch, p.1 * p.2 ∈ Cz := by
      intro p hp
      simp only [𝓇                 , Ch, Cz, 𝒜                , 𝒥             ] at hp ⊢
      exact ⟨⟨𝔉           hp.1.1.1 hp.2.1.1, le_trans (𝓵              hp.1.1.2 hp.2.1.2) hY2_le⟩,
        hp.1.2.mul_left hp.2.2⟩
    rw [← 𝔇                               hmaps]
    apply 𝒵                ; intro n hn
    have hcongr : ∑ p ∈ (Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n),
        (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) =
        (((Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n)).card : ℝ) / (n : ℝ) := by
      rw [𝒩                rfl (fun p hp => by rw [(𝒜.mp                 hp).2])]
      rw [𝓅               , nsmul_eq_mul, mul_one_div]
    rw [hcongr]
    apply div_le_div_of_nonneg_right _ (𝒸               n)
    have hcard : ((Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n)).card ≤ n.divisors.card := by
      have hinj : 𝔙         Prod.fst
          (((Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro p1 hp1 p2 hp2 hfst
        simp only [𝔏             , 𝒜                , 𝓇                 , Ch, 𝒥             ] at hp1 hp2
        ext
        · exact hfst
        · have hmul : p1.1 * p1.2 = p1.1 * p2.2 := by rw [hp1.2, hfst, hp2.2]
          exact 𝓶                         hp1.1.1.1.1 hmul
      have hsub : ((Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n)).image Prod.fst ⊆ n.divisors := by
        intro d hd
        rcases 𝒾.mp                hd with ⟨p, hp, rfl⟩
        simp only [𝒜                ] at hp
        simp only [Cz, 𝒜                , 𝒥             ] at hn
        exact 𝓠.mpr                ⟨⟨p.2, hp.2.symm⟩, by omega⟩
      calc ((Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n)).card
        _ = (((Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n)).image Prod.fst).card :=
            (𝓖                          hinj).symm
        _ ≤ n.divisors.card := 𝒲                   hsub
    exact_mod_cast hcard
  let rad : ℕ → ℕ := fun n => ∏ q ∈ n.primeFactors, q
  set SqCop := (SqFree z).filter (fun r => r.Coprime h)
  have hrad_maps : ∀ n ∈ Cz, rad n ∈ SqCop := by
    intro n hn
    simp only [Cz, SqCop, SqFree, 𝒜                , 𝒥             ] at hn ⊢
    have hrad_pos : 1 ≤ rad n := 𝓌               fun q hq => (𝒦                             hq).pos
    have hrad_dvd : rad n ∣ n := rad_dvd_self (by omega)
    have hrad_le : rad n ≤ z := le_trans (𝓂             (by omega) hrad_dvd) hn.1.2
    exact ⟨⟨⟨hrad_pos, hrad_le⟩, rad_squarefree n⟩, hn.2.coprime_dvd_left hrad_dvd⟩
  have hfiber_le : ∀ r ∈ SqCop,
      ∑ n ∈ Cz.filter (fun n => rad n = r), (n.divisors.card : ℝ) / (n : ℝ) ≤ 1 / hFn h r := by
    intro r hr
    simp only [SqCop, SqFree, 𝒜                , 𝒥             ] at hr
    let P := r.primeFactors
    let E := P.pi (fun _ => 𝒞          1 z)
    let enc : ℕ → ∀ q ∈ P, ℕ := fun n q _ => n.factorization q
    set F := Cz.filter (fun n => rad n = r)
    have hpf_eq : ∀ n ∈ F, n.primeFactors = P := by
      intro n hn
      simp only [F, Cz, 𝒜                , 𝒥             ] at hn
      have hrad_eq : (∏ q ∈ n.primeFactors, q) = r := hn.2
      rw [← rad_primeFactors_eq n, hrad_eq]
    have henc_mem : ∀ n ∈ F, enc n ∈ E := by
      intro n hn
      have hnF := hn
      simp only [F, Cz, 𝒜                , 𝒥             ] at hnF
      rw [𝔵            ]; intro q hq; rw [𝒥             ]
      have hqn : q ∈ n.primeFactors := (hpf_eq n hn).symm ▸ hq
      have hqp := 𝒦                             hqn
      have h1 : 1 ≤ n.factorization q :=
        𝓊                  (Finsupp.mem_support_iff.mp (𝒽                         n ▸ hqn))
      have hpow : q ^ (n.factorization q) ≤ n :=
        𝓂             (by omega) (𝔷               n q)
      have hlt : n.factorization q < 2 ^ (n.factorization q) :=
        𝔫                   (n := n.factorization q)
      have h2q : 2 ^ (n.factorization q) ≤ q ^ (n.factorization q) :=
        𝒳                   hqp.two_le _
      have hnz : n ≤ z := hnF.1.1.2
      dsimp only [enc]
      exact ⟨h1, by omega⟩
    have henc_inj : ∀ n1 ∈ F, ∀ n2 ∈ F, enc n1 = enc n2 → n1 = n2 := by
      intro n1 hn1 n2 hn2 heq
      have h10 : n1 ≠ 0 := by simp only [F, Cz, 𝒜                , 𝒥             ] at hn1; omega
      have h20 : n2 ≠ 0 := by simp only [F, Cz, 𝒜                , 𝒥             ] at hn2; omega
      rw [eq_prod_primeFactors_pow h10, eq_prod_primeFactors_pow h20, hpf_eq n1 hn1, hpf_eq n2 hn2]
      apply 𝓁                 rfl; intro q hq
      have := congrFun (congrFun heq q) hq
      simp only [enc] at this
      rw [this]
    let Fe : (∀ q ∈ P, ℕ) → ℝ := fun f =>
      ∏ q ∈ P.attach, (((f q.1 q.2 : ℝ) + 1) / (q.1 : ℝ) ^ (f q.1 q.2))
    have henc_val : ∀ n ∈ F, (n.divisors.card : ℝ) / (n : ℝ) = Fe (enc n) := by
      intro n hn
      have hn0 : n ≠ 0 := by simp only [F, Cz, 𝒜                , 𝒥             ] at hn; omega
      have hpf := hpf_eq n hn
      dsimp only [Fe, enc]
      have hnum : (n.divisors.card : ℝ) = ∏ q ∈ P.attach, ((n.factorization q.1 : ℝ) + 1) := by
        rw [𝔁                  P (fun q => ((n.factorization q : ℝ) + 1)), 𝔱                 hn0, hpf, 𝓆            ]
        apply 𝓁                 rfl; intro q _; push_cast; rfl
      have hden : (n : ℝ) = ∏ q ∈ P.attach, (q.1 : ℝ) ^ (n.factorization q.1) := by
        rw [𝔁                  P (fun q => (q : ℝ) ^ (n.factorization q))]
        simp_rw [← 𝔟           ]; rw [← 𝓆            ]
        have hnat := eq_prod_primeFactors_pow hn0
        rw [hpf] at hnat
        exact_mod_cast hnat
      rw [hnum, hden, ← 𝓧                      ]
    calc ∑ n ∈ F, (n.divisors.card : ℝ) / (n : ℝ)
      _ = ∑ n ∈ F, Fe (enc n) := 𝒩                rfl henc_val
      _ = ∑ f ∈ F.image enc, Fe f := (𝓩                (f := Fe) henc_inj).symm
      _ ≤ ∑ f ∈ E, Fe f := by
          apply 𝒬                                    
          · intro f hf
            rcases 𝒾.mp                hf with ⟨n, hn, rfl⟩
            exact henc_mem n hn
          · intro _ _ _; dsimp only [Fe]; exact 𝔦                  (fun _ _ => by positivity)
      _ = ∏ q ∈ P, ∑ e ∈ 𝒞          1 z, ((e : ℝ) + 1) / (q : ℝ) ^ e := by
          rw [𝔯              ]
      _ ≤ ∏ q ∈ P, 2 / ((q : ℝ) - 2) := by
          apply 𝔣                  
          · intro _ _; exact 𝓔                 (fun _ _ => by positivity)
          · intro q hq
            have hqp := 𝒦                             hq
            have hq_not_dvd : ¬ q ∣ h := fun hqh =>
              hqp.not_dvd_one (hr.2.gcd_eq_one ▸ 𝔊           (𝒷                           hq) hqh)
            have hq3 : 3 ≤ q := by
              have h2h := even_iff_two_dvd.mp hEven
              have hne2 : q ≠ 2 := fun h2 => hq_not_dvd (h2 ▸ h2h)
              have := hqp.two_le; omega
            have hqR : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 2 < q)
            have h1 := arith_geom_sum_le (q : ℝ) hqR z
            have h2 : (2 * (q : ℝ) - 1) / ((q : ℝ) - 1) ^ 2 ≤ 2 / ((q : ℝ) - 2) := by
              rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)]
              nlinarith
            linarith
      _ = 1 / hFn h r := by
          unfold hFn
          rw [one_div, ← 𝓹                      ]
          apply 𝓁                 rfl; intro q hq
          have hqp := 𝒦                             hq
          have hq_not_dvd : ¬ q ∣ h := fun hqh =>
            hqp.not_dvd_one (hr.2.gcd_eq_one ▸ 𝔊           (𝒷                           hq) hqh)
          rw [if_neg hq_not_dvd, inv_div]
  calc Sh ^ 2 ≤ ∑ n ∈ Cz, (n.divisors.card : ℝ) / (n : ℝ) := hSh2_le
    _ = ∑ r ∈ SqCop, ∑ n ∈ Cz.filter (fun n => rad n = r), (n.divisors.card : ℝ) / (n : ℝ) :=
        (𝔇                               hrad_maps _).symm
    _ ≤ ∑ r ∈ SqCop, 1 / hFn h r := 𝒵                 hfiber_le
    _ ≤ ∑ r ∈ SqFree z, 1 / hFn h r :=
        𝒬                                     (𝓫                    _ _)
          (fun r _ _ => (div_pos one_pos (hFn_pos hEven r)).le)

private lemma selberg_G_lower_bound (h z : ℕ) (hh : 0 < h) (hEven : Even h) (hz : 4 ≤ z) :
    ((h.totient : ℝ) / (h : ℝ)) ^ 2 * (𝒢        ((𝒯        z : ℕ) : ℝ)) ^ 2 ≤
      ∑ r ∈ SqFree z, 1 / hFn h r := by
  set Y := 𝒯        z
  have hY2 : 2 ≤ Y := by rw [𝓙          ]; omega
  set Sh := ∑ k ∈ (𝒞          1 Y).filter (fun k => k.Coprime h), (1 : ℝ) / (k : ℝ)
  have hStep1 := selberg_G_step1 h Y hh hY2
  have hStep2 := selberg_G_step2 h z hEven
  have hht_pos : 0 < (h.totient : ℝ) := 𝒪.mpr            (𝔐.mpr               hh)
  have hh_pos : 0 < (h : ℝ) := 𝒪.mpr            hh
  have hlogY_nn : 0 ≤ 𝒢        (Y : ℝ) := 𝓲               (by exact_mod_cast (by omega : 1 ≤ Y))
  have hSh_ge : ((h.totient : ℝ) / (h : ℝ)) * 𝒢        (Y : ℝ) ≤ Sh := by
    have hmul := mul_le_mul_of_nonneg_left hStep1 (div_nonneg hht_pos.le hh_pos.le)
    have hcancel : ((h.totient : ℝ) / (h : ℝ)) * (Sh * ((h : ℝ) / (h.totient : ℝ))) = Sh := by
      field_simp
    linarith [hcancel]
  have hsq : (((h.totient : ℝ) / (h : ℝ)) * 𝒢        (Y : ℝ)) ^ 2 ≤ Sh ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (div_nonneg hht_pos.le hh_pos.le) hlogY_nn) hSh_ge 2
  calc ((h.totient : ℝ) / (h : ℝ)) ^ 2 * (𝒢        (Y : ℝ)) ^ 2
    _ = (((h.totient : ℝ) / (h : ℝ)) * 𝒢        (Y : ℝ)) ^ 2 := by ring
    _ ≤ Sh ^ 2 := hsq
    _ ≤ ∑ r ∈ SqFree z, 1 / hFn h r := hStep2

private noncomputable def selbergG (h z : ℕ) : ℝ := ∑ r ∈ SqFree z, 1 / hFn h r

private noncomputable def selbergLam (h z d : ℕ) : ℝ :=
  if d ∈ SqFree z then
    (muSq d / (gFn h d * selbergG h z)) * ∑ r ∈ (SqFree z).filter (fun r => d ∣ r), 1 / hFn h r
  else 0

private lemma selbergG_pos {h z : ℕ} (hEven : Even h) (hz : 1 ≤ z) : 0 < selbergG h z := by
  have h1_mem : 1 ∈ SqFree z := by
    simp only [SqFree, 𝒜                , 𝒥             ]
    exact ⟨⟨le_rfl, hz⟩, squarefree_one⟩
  have h1 : 0 < 1 / hFn h 1 := div_pos one_pos (hFn_pos hEven 1)
  have hle : 1 / hFn h 1 ≤ selbergG h z :=
    𝕏                    (fun r _ => (div_pos one_pos (hFn_pos hEven r)).le) h1_mem
  linarith

private lemma selbergLam_one {h z : ℕ} (hEven : Even h) (hz : 1 ≤ z) : selbergLam h z 1 = 1 := by
  have h1_mem : 1 ∈ SqFree z := by
    simp only [SqFree, 𝒜                , 𝒥             ]
    exact ⟨⟨le_rfl, hz⟩, squarefree_one⟩
  have hG_pos := selbergG_pos hEven hz
  simp only [selbergLam, if_pos h1_mem, muSq_one, gFn_one, one_mul, one_dvd, 𝕣                 ]
  change 1 / selbergG h z * selbergG h z = 1
  exact one_div_mul_cancel hG_pos.ne'

private lemma selbergLam_abs_le_one {h z : ℕ} (hEven : Even h) (hz : 1 ≤ z)
    {d : ℕ} (hd : d ∈ SqFree z) : |selbergLam h z d| ≤ 1 := by
  have hd' := hd
  simp only [SqFree, 𝒜                , 𝒥             ] at hd'
  have hG_pos := selbergG_pos hEven hz
  simp only [selbergLam, if_pos hd]
  have hmu_abs : |muSq d| = 1 := by simp [muSq]
  have hg_pos : 0 < gFn h d := gFn_pos (by omega)
  have hsum_nn : 0 ≤ ∑ r ∈ (SqFree z).filter (fun r => d ∣ r), 1 / hFn h r :=
    𝓔                 fun r _ => (div_pos one_pos (hFn_pos hEven r)).le
  rw [abs_mul, abs_div, hmu_abs, abs_of_pos (mul_pos hg_pos hG_pos), abs_of_nonneg hsum_nn]
  have hfactor : ∑ r ∈ (SqFree z).filter (fun r => d ∣ r), 1 / hFn h r =
      (1 / hFn h d) * ∑ m ∈ (SqFree (z / d)).filter (fun m => m.Coprime d), 1 / hFn h m := by
    rw [𝒰             ]
    apply 𝔲              (fun r _ => r / d)
    · intro r hr
      simp only [𝒜                , SqFree, 𝒥             ] at hr ⊢
      have hdm : d * (r / d) = r := 𝒴                   hr.2
      have hm1 : 1 ≤ r / d := 𝔍           (𝓂             (by omega) hr.2) (by omega)
      have hmle : r / d ≤ z / d := 𝓱                    hr.1.1.2
      have hmsq : Squarefree (r / d) := hr.1.2.squarefree_of_dvd ⟨d, by linarith [hdm]⟩
      have hmcop : (r / d).Coprime d := by
        rw [𝓚                         ]
        by_contra hne
        obtain ⟨p, hp, hpdvd⟩ := 𝓏                        hne
        exact hp.not_isUnit (hr.1.2 p (hdm ▸ 𝔑              
          (dvd_trans hpdvd (𝓷                 _ _)) (dvd_trans hpdvd (𝓮                _ _))))
      exact ⟨⟨⟨hm1, hmle⟩, hmsq⟩, hmcop⟩
    · intro r1 hr1 r2 hr2 hq
      simp only [𝒜                ] at hr1 hr2
      rw [← 𝒴                   hr1.2, ← 𝒴                   hr2.2, hq]
    · intro m hm
      simp only [𝒜                , SqFree, 𝒥             ] at hm
      refine ⟨d * m, ?_, 𝔛                       m (by omega)⟩
      simp only [𝒜                , SqFree, 𝒥             ]
      have hdm_le : d * m ≤ z :=
        le_trans (𝒶                   d hm.1.1.2) (𝔾              z d)
      have hdm_sq : Squarefree (d * m) :=
        (𝔮                  hm.2.symm).mpr ⟨hd'.2, hm.1.2⟩
      exact ⟨⟨⟨𝔉           (by omega) hm.1.1.1, hdm_le⟩, hdm_sq⟩, dvd_mul_right d m⟩
    · intro r hr
      simp only [𝒜                , SqFree, 𝒥             ] at hr
      have hdm : d * (r / d) = r := 𝒴                   hr.2
      have hm0 : r / d ≠ 0 := (𝔍           (𝓂             (by omega) hr.2) (by omega)).ne'
      have hmcop : d.Coprime (r / d) := by
        rw [𝓚                         ]
        by_contra hne
        obtain ⟨p, hp, hpdvd⟩ := 𝓏                        hne
        exact hp.not_isUnit (hr.1.2 p (hdm ▸ 𝔑              
          (dvd_trans hpdvd (𝓮                _ _)) (dvd_trans hpdvd (𝓷                 _ _))))
      conv_lhs => rw [← hdm, hFn_mul_coprime (by omega) hm0 hmcop]
      ring
  rw [hfactor, show 1 / (gFn h d * selbergG h z) * ((1 / hFn h d) *
      ∑ m ∈ (SqFree (z / d)).filter (fun m => m.Coprime d), 1 / hFn h m) =
      ((1 / (gFn h d * hFn h d)) *
      ∑ m ∈ (SqFree (z / d)).filter (fun m => m.Coprime d), 1 / hFn h m) / selbergG h z by ring]
  rw [div_le_one hG_pos, inv_gFn_hFn_eq_sum_inv_hFn hEven hd'.2]
  set S2 := (SqFree (z / d)).filter (fun m => m.Coprime d)
  rw [𝓐             ]
  have hprod_sum : ∑ k ∈ d.divisors, (1 / hFn h k) * ∑ m ∈ S2, 1 / hFn h m =
      ∑ p ∈ d.divisors ×ˢ S2, 1 / hFn h (p.1 * p.2) := by
    rw [𝓿                 ]
    apply 𝒩                rfl; intro k hk
    rw [𝒰             ]
    apply 𝒩                rfl; intro m hm
    simp only [S2, 𝒜                , SqFree, 𝒥             ] at hm
    have hk0 : k ≠ 0 := (𝓓                       hk).ne'
    have hm0 : m ≠ 0 := by omega
    have hcop : k.Coprime m := hm.2.symm.coprime_dvd_left (𝓀                       hk)
    rw [hFn_mul_coprime hk0 hm0 hcop]; ring
  rw [hprod_sum]
  have hinj : ∀ p1 ∈ d.divisors ×ˢ S2, ∀ p2 ∈ d.divisors ×ˢ S2, p1.1 * p1.2 = p2.1 * p2.2 → p1 = p2 := by
    intro p1 hp1 p2 hp2 heq
    simp only [𝓇                 , S2, 𝒜                , SqFree, 𝒥             ] at hp1 hp2
    have h1d : p1.1 ∣ d := 𝓀                       hp1.1
    have h2d : p2.1 ∣ d := 𝓀                       hp2.1
    have hk1 : p1.1 = Nat.gcd (p1.1 * p1.2) d := by
      rw [𝓾                                p1.1 hp1.2.2, 𝔹               h1d]
    have hk2 : p2.1 = Nat.gcd (p2.1 * p2.2) d := by
      rw [𝓾                                p2.1 hp2.2.2, 𝔹               h2d]
    have hfst : p1.1 = p2.1 := by rw [hk1, hk2, heq]
    ext
    · exact hfst
    · rw [hfst] at heq
      exact 𝓶                         (𝓓                       hp2.1) heq
  have hsub : (d.divisors ×ˢ S2).image (fun p => p.1 * p.2) ⊆ SqFree z := by
    intro r hr
    rcases 𝒾.mp                hr with ⟨p, hp, rfl⟩
    simp only [𝓇                 , S2, 𝒜                , SqFree, 𝒥             ] at hp ⊢
    have h1d := 𝓀                       hp.1
    have hk_le : p.1 ≤ d := 𝓂             (by omega) h1d
    have hkm_le : p.1 * p.2 ≤ z :=
      le_trans (𝓵              hk_le hp.2.1.1.2) (𝔾              z d)
    have hk_sq : Squarefree p.1 := hd'.2.squarefree_of_dvd h1d
    have hcop : p.1.Coprime p.2 := hp.2.2.symm.coprime_dvd_left h1d
    exact ⟨⟨𝔉           (𝓓                       hp.1) hp.2.1.1.1, hkm_le⟩,
      (𝔮                  hcop).mpr ⟨hk_sq, hp.2.1.2⟩⟩
  calc ∑ p ∈ d.divisors ×ˢ S2, 1 / hFn h (p.1 * p.2)
    _ = ∑ r ∈ (d.divisors ×ˢ S2).image (fun p => p.1 * p.2), 1 / hFn h r :=
        (𝓩                (f := fun r => 1 / hFn h r) hinj).symm
    _ ≤ selbergG h z := 𝒬                                     hsub
        (fun r _ _ => (div_pos one_pos (hFn_pos hEven r)).le)

private lemma selberg_main_quad {h z : ℕ} (hEven : Even h) (hz : 1 ≤ z) :
    ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
      selbergLam h z d1 * selbergLam h z d2 * gFn h (Nat.lcm d1 d2) = 1 / selbergG h z := by
  have hG_pos := selbergG_pos hEven hz
  have h1 : ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
      selbergLam h z d1 * selbergLam h z d2 * gFn h (Nat.lcm d1 d2) =
      ∑ r ∈ SqFree z, hFn h r *
        (∑ d ∈ (SqFree z).filter (fun d => r ∣ d), selbergLam h z d * gFn h d) ^ 2 := by
    have hexp : ∀ d1 ∈ SqFree z, ∀ d2 ∈ SqFree z,
        selbergLam h z d1 * selbergLam h z d2 * gFn h (Nat.lcm d1 d2) =
        ∑ r ∈ SqFree z, if r ∣ d1 ∧ r ∣ d2 then
          hFn h r * (selbergLam h z d1 * gFn h d1) * (selbergLam h z d2 * gFn h d2) else 0 := by
      intro d1 hd1 d2 hd2
      simp only [SqFree, 𝒜                , 𝒥             ] at hd1 hd2
      rw [gFn_lcm_eq (by omega) (by omega)]
      have hgcd_sq : Squarefree (Nat.gcd d1 d2) := hd1.2.squarefree_of_dvd (𝓮                _ _)
      have hinv := inv_gFn_eq_sum_hFn (h := h) hgcd_sq
      have hfilt : (SqFree z).filter (fun r => r ∣ d1 ∧ r ∣ d2) = (Nat.gcd d1 d2).divisors := by
        ext r
        simp only [𝒜                , SqFree, 𝒥             , 𝓠               ,
          Nat.dvd_gcd_iff, ne_eq, 𝔩                    (by omega : d1 ≠ 0), not_false_eq_true, and_true]
        constructor
        · exact fun h => h.2
        · rintro ⟨hr1, hr2⟩
          refine ⟨⟨⟨𝓽                     hr1 (by omega),
            le_trans (𝓂             (by omega) hr1) hd1.1.2⟩,
            hd1.2.squarefree_of_dvd hr1⟩, hr1, hr2⟩
      rw [← 𝒻                , hfilt, ← 𝓐             , ← 𝓐             , ← hinv]
      ring
    calc ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
          selbergLam h z d1 * selbergLam h z d2 * gFn h (Nat.lcm d1 d2)
      _ = ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, ∑ r ∈ SqFree z,
            if r ∣ d1 ∧ r ∣ d2 then
              hFn h r * (selbergLam h z d1 * gFn h d1) * (selbergLam h z d2 * gFn h d2) else 0 :=
          𝒩                rfl fun d1 hd1 => 𝒩                rfl fun d2 hd2 => hexp d1 hd1 d2 hd2
      _ = ∑ r ∈ SqFree z, ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
            if r ∣ d1 ∧ r ∣ d2 then
              hFn h r * (selbergLam h z d1 * gFn h d1) * (selbergLam h z d2 * gFn h d2) else 0 := by
          rw [𝓋              ]
          trans ∑ d2 ∈ SqFree z, ∑ r ∈ SqFree z, ∑ d1 ∈ SqFree z,
              if r ∣ d1 ∧ r ∣ d2 then
                hFn h r * (selbergLam h z d1 * gFn h d1) * (selbergLam h z d2 * gFn h d2) else 0
          · apply 𝒩                rfl; intro d2 _; exact 𝓋              
          · rw [𝓋              ]
            apply 𝒩                rfl; intro r _; exact 𝓋              
      _ = ∑ r ∈ SqFree z, hFn h r *
            (∑ d ∈ (SqFree z).filter (fun d => r ∣ d), selbergLam h z d * gFn h d) ^ 2 := by
          apply 𝒩                rfl; intro r _
          simp only [sq, 𝒻                ]
          rw [𝓐             , 𝒰             ]
          apply 𝒩                rfl; intro d1 _
          rw [𝒰             , 𝒰             ]
          apply 𝒩                rfl; intro d2 _
          by_cases h1 : r ∣ d1 <;> by_cases h2 : r ∣ d2 <;> simp [h1, h2]; ring
  rw [h1]
  have hinner : ∀ r ∈ SqFree z,
      ∑ d ∈ (SqFree z).filter (fun d => r ∣ d), selbergLam h z d * gFn h d =
        muSq r / (selbergG h z * hFn h r) := by
    intro r hr
    have hr' := hr
    simp only [SqFree, 𝒜                , 𝒥             ] at hr'
    have hterm : ∀ d ∈ (SqFree z).filter (fun d => r ∣ d),
        selbergLam h z d * gFn h d =
          (1 / selbergG h z) * (muSq d * ∑ u ∈ (SqFree z).filter (fun u => d ∣ u), 1 / hFn h u) := by
      intro d hd
      have hd_mem := (𝒜.mp                 hd).1
      have hd0 : d ≠ 0 := by
        simp only [SqFree, 𝒜                , 𝒥             ] at hd_mem; omega
      simp only [selbergLam, if_pos hd_mem]
      have hgne := (gFn_pos (h := h) hd0).ne'
      field_simp
    rw [𝒩                rfl hterm, ← 𝒰             ]
    have hswap : ∑ d ∈ (SqFree z).filter (fun d => r ∣ d),
        muSq d * ∑ u ∈ (SqFree z).filter (fun u => d ∣ u), 1 / hFn h u =
        ∑ u ∈ (SqFree z).filter (fun u => r ∣ u),
          (1 / hFn h u) * ∑ d ∈ (SqFree z).filter (fun d => r ∣ d ∧ d ∣ u), muSq d := by
      have hL : ∑ d ∈ (SqFree z).filter (fun d => r ∣ d),
          muSq d * ∑ u ∈ (SqFree z).filter (fun u => d ∣ u), 1 / hFn h u =
          ∑ d ∈ SqFree z, ∑ u ∈ SqFree z, if r ∣ d ∧ d ∣ u then muSq d * (1 / hFn h u) else 0 := by
        rw [𝒻                ]
        apply 𝒩                rfl; intro d _
        by_cases hrd : r ∣ d
        · rw [if_pos hrd, 𝒰             , 𝒻                ]
          apply 𝒩                rfl; intro u _
          by_cases hdu : d ∣ u <;> simp [hrd, hdu]
        · rw [if_neg hrd, 𝔥                 ]
          intro u _; simp [hrd]
      have hR : ∑ u ∈ (SqFree z).filter (fun u => r ∣ u),
          (1 / hFn h u) * ∑ d ∈ (SqFree z).filter (fun d => r ∣ d ∧ d ∣ u), muSq d =
          ∑ u ∈ SqFree z, ∑ d ∈ SqFree z, if r ∣ d ∧ d ∣ u then muSq d * (1 / hFn h u) else 0 := by
        rw [𝒻                ]
        apply 𝒩                rfl; intro u _
        by_cases hru : r ∣ u
        · rw [if_pos hru, 𝒰             , 𝒻                ]
          apply 𝒩                rfl; intro d _
          by_cases h1 : r ∣ d ∧ d ∣ u
          · simp [h1, mul_comm]
          · simp [h1]
        · rw [if_neg hru, 𝔥                 ]
          intro d _
          have hnot : ¬ (r ∣ d ∧ d ∣ u) := fun ⟨a, b⟩ => hru (dvd_trans a b)
          simp [hnot]
      rw [hL, hR, 𝓋              ]
    rw [hswap]
    have hmob : ∀ u ∈ (SqFree z).filter (fun u => r ∣ u),
        ∑ d ∈ (SqFree z).filter (fun d => r ∣ d ∧ d ∣ u), muSq d =
        if u = r then muSq r else 0 := by
      intro u hu
      simp only [𝒜                , SqFree, 𝒥             ] at hu
      set m := u / r
      have hrm : r * m = u := 𝒴                   hu.2
      have hm0 : m ≠ 0 := (𝔍           (𝓂             (by omega) hu.2) (by omega)).ne'
      have hmsq : Squarefree m := hu.1.2.squarefree_of_dvd ⟨r, by linarith [hrm]⟩
      have hrcop : r.Coprime m := by
        rw [𝓚                         ]
        by_contra hne
        obtain ⟨p, hp, hpdvd⟩ := 𝓏                        hne
        exact hp.not_isUnit (hu.1.2 p (hrm ▸ 𝔑              
          (dvd_trans hpdvd (𝓮                _ _)) (dvd_trans hpdvd (𝓷                 _ _))))
      have hsum_eq : ∑ d ∈ (SqFree z).filter (fun d => r ∣ d ∧ d ∣ u), muSq d =
          muSq r * ∑ k ∈ m.divisors, muSq k := by
        rw [𝒰             ]
        apply 𝔲              (fun d _ => d / r)
        · intro d hd
          simp only [𝒜                ] at hd
          refine 𝓠.mpr                ⟨?_, hm0⟩
          have hd_eq : r * (d / r) = d := 𝒴                   hd.2.1
          have : r * (d / r) ∣ r * m := by rw [hd_eq, hrm]; exact hd.2.2
          exact (𝓺                        (show 0 < r by omega)).mp this
        · intro d1 hd1 d2 hd2 hq
          simp only [𝒜                ] at hd1 hd2
          rw [← 𝒴                   hd1.2.1, ← 𝒴                   hd2.2.1, hq]
        · intro k hk
          have hkm := 𝓀                       hk
          have hk_pos := 𝓓                       hk
          refine ⟨r * k, ?_, 𝔛                       k (by omega)⟩
          simp only [𝒜                , SqFree, 𝒥             ]
          have hrk_dvd : r * k ∣ u := hrm ▸ Nat.mul_dvd_mul_left r hkm
          exact ⟨⟨⟨𝔉           (by omega) hk_pos,
            le_trans (𝓂             (by omega) hrk_dvd) hu.1.1.2⟩,
            hu.1.2.squarefree_of_dvd hrk_dvd⟩, dvd_mul_right r k, hrk_dvd⟩
        · intro d hd
          simp only [𝒜                ] at hd
          have hd_eq : r * (d / r) = d := 𝒴                   hd.2.1
          have hk_dvd : d / r ∣ m :=
            (𝓺                        (show 0 < r by omega)).mp (by rw [hd_eq, hrm]; exact hd.2.2)
          have hk0 : d / r ≠ 0 := (𝓽                     hk_dvd (𝓊                  hm0)).ne'
          have hcop_k : r.Coprime (d / r) := hrcop.coprime_dvd_right hk_dvd
          conv_lhs => rw [← hd_eq, muSq_mul (by omega) hk0 hcop_k]
      rw [hsum_eq, sum_divisors_muSq hmsq]
      by_cases hur : u = r
      · have hm1 : m = 1 := by subst hur; exact Nat.div_self (by omega)
        simp [hur, hm1]
      · have hm1 : m ≠ 1 := fun h1 => hur (by rw [← hrm, h1, mul_one])
        simp [hur, hm1]
    rw [𝒩                rfl (fun u hu => by rw [hmob u hu])]
    have hsingle : ∑ u ∈ (SqFree z).filter (fun u => r ∣ u),
        (1 / hFn h u) * (if u = r then muSq r else 0) = (1 / hFn h r) * muSq r := by
      rw [𝕆                    r]
      · simp
      · intro u _ hne; simp [hne]
      · intro hnot; exfalso; exact hnot (𝒜.mpr                 ⟨hr, dvd_rfl⟩)
    rw [hsingle]; ring
  calc ∑ r ∈ SqFree z, hFn h r *
        (∑ d ∈ (SqFree z).filter (fun d => r ∣ d), selbergLam h z d * gFn h d) ^ 2
    _ = ∑ r ∈ SqFree z, hFn h r * (muSq r / (selbergG h z * hFn h r)) ^ 2 :=
        𝒩                rfl fun r hr => by rw [hinner r hr]
    _ = (1 / (selbergG h z) ^ 2) * ∑ r ∈ SqFree z, 1 / hFn h r := by
        rw [𝒰             ]
        apply 𝒩                rfl; intro r _
        have hpos := (hFn_pos hEven r).ne'
        have hGne := hG_pos.ne'
        have hmu2 := muSq_sq r
        rw [div_pow, hmu2]; field_simp
    _ = 1 / selbergG h z := by
        change (1 / (selbergG h z) ^ 2) * selbergG h z = 1 / selbergG h z
        field_simp

private lemma selberg_err_bound (h z : ℕ) (hz : 1 ≤ z) :
    ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h (Nat.lcm d1 d2) : ℝ) ≤
      (z : ℝ) ^ 2 * (𝒢        (z : ℝ) + 1) ^ 2 := by
  have h1 : ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h (Nat.lcm d1 d2) : ℝ) ≤
      (∑ d ∈ 𝒞          1 z, (d.divisors.card : ℝ)) ^ 2 := by
    calc ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h (Nat.lcm d1 d2) : ℝ)
      _ ≤ ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h d1 : ℝ) * (rho h d2 : ℝ) := by
          apply 𝒵                ; intro d1 hd1
          apply 𝒵                ; intro d2 hd2
          have hd10 : d1 ≠ 0 := (𝒜.mp                 hd1).2.ne_zero
          have hd20 : d2 ≠ 0 := (𝒜.mp                 hd2).2.ne_zero
          exact_mod_cast rho_lcm_le_mul (h := h) hd10 hd20
      _ = (∑ d ∈ SqFree z, (rho h d : ℝ)) ^ 2 := by
          rw [sq, 𝓐             ]; apply 𝒩                rfl; intro d1 _; rw [𝒰             ]
      _ ≤ (∑ d ∈ 𝒞          1 z, (d.divisors.card : ℝ)) ^ 2 := by
          apply pow_le_pow_left₀ (𝓔                 (fun _ _ => 𝒸               _))
          calc ∑ d ∈ SqFree z, (rho h d : ℝ)
            _ ≤ ∑ d ∈ SqFree z, (d.divisors.card : ℝ) :=
                𝒵                 fun d hd => by exact_mod_cast rho_le_card_divisors (𝒜.mp                 hd).2
            _ ≤ ∑ d ∈ 𝒞          1 z, (d.divisors.card : ℝ) :=
                𝒬                                     (𝓫                    _ _)
                  (fun _ _ _ => 𝒸               _)
  have hdiv_sum : ∑ d ∈ 𝒞          1 z, (d.divisors.card : ℝ) ≤
      (z : ℝ) * (𝒢        (z : ℝ) + 1) := by
    have hcount : ∑ d ∈ 𝒞          1 z, (d.divisors.card : ℝ) =
        ∑ a ∈ 𝒞          1 z, (((𝒞          1 z).filter (fun d => a ∣ d)).card : ℝ) := by
      have h1 : ∀ d ∈ 𝒞          1 z, (d.divisors.card : ℝ) =
          ∑ a ∈ 𝒞          1 z, if a ∣ d then (1 : ℝ) else 0 := by
        intro d hd
        rw [𝒥             ] at hd
        rw [← 𝒻                , 𝓅               , nsmul_eq_mul, mul_one]
        congr 1; congr 1; ext a
        have hd0 : d ≠ 0 := by omega
        simp only [𝒜                , 𝒥             , 𝓠               , hd0, ne_eq,
          not_false_eq_true, and_true]
        exact ⟨fun h => ⟨⟨𝓽                     h (by omega), le_trans (𝓂             (by omega) h) hd.2⟩, h⟩,
          fun h => h.2⟩
      rw [𝒩                rfl h1, 𝓋              ]
      apply 𝒩                rfl; intro a _
      rw [← 𝒻                , 𝓅               , nsmul_eq_mul, mul_one]
    rw [hcount]
    calc ∑ a ∈ 𝒞          1 z, (((𝒞          1 z).filter (fun d => a ∣ d)).card : ℝ)
      _ ≤ ∑ a ∈ 𝒞          1 z, (z : ℝ) / (a : ℝ) := by
          apply 𝒵                ; intro a ha
          exact card_multiples_Icc_le z a (𝒥.mp              ha).1
      _ = (z : ℝ) * ∑ a ∈ 𝒞          1 z, (1 : ℝ) / (a : ℝ) := by
          rw [𝒰             ]; apply 𝒩                rfl; intro a _; ring
      _ ≤ (z : ℝ) * (𝒢        (z : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_upper_bound z hz) (𝒸               z)
  calc ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h (Nat.lcm d1 d2) : ℝ)
    _ ≤ (∑ d ∈ 𝒞          1 z, (d.divisors.card : ℝ)) ^ 2 := h1
    _ ≤ ((z : ℝ) * (𝒢        (z : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ (𝓔                 (fun _ _ => 𝒸               _)) hdiv_sum 2
    _ = (z : ℝ) ^ 2 * (𝒢        (z : ℝ) + 1) ^ 2 := by ring

private lemma selberg_roots_log (x : ℕ) (hx : 1000000 ^ 4 ≤ x) :
    let z := 𝒯        (𝒯        x)
    let Y := 𝒯        z
    let W := 𝒯        Y
    1000000 ≤ z ∧ 1000 ≤ Y ∧ 31 ≤ W ∧ z ^ 4 ≤ x ∧ Y ^ 2 ≤ z ∧ W ^ 2 ≤ Y ∧ 2 ≤ x ∧
      𝒢        (x : ℝ) / 10 ≤ 𝒢        (Y : ℝ) ∧ 𝒢        (x : ℝ) ≤ 24 * (W : ℝ) := by
  intro z Y W
  have hz_ge : 1000000 ≤ z := by
    have h1 : 1000000 ^ 2 ≤ 𝒯        x := by
      rw [𝓙          ]
      calc 1000000 ^ 2 * 1000000 ^ 2 = 1000000 ^ 4 := by ring
        _ ≤ x := hx
    rw [𝓙          ]
    calc 1000000 * 1000000 = 1000000 ^ 2 := by ring
      _ ≤ 𝒯        x := h1
  have hY_ge : 1000 ≤ Y := by
    rw [𝓙          ]; exact le_trans (by norm_num) hz_ge
  have hW_ge : 31 ≤ W := by
    rw [𝓙          ]; exact le_trans (by norm_num) hY_ge
  have hz4_le : z ^ 4 ≤ x := by
    have ha : z ^ 2 ≤ 𝒯        x := by have := 𝓘           (𝒯        x); nlinarith
    have hb : (𝒯        x) ^ 2 ≤ x := by have := 𝓘           x; nlinarith
    calc z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ ≤ (𝒯        x) ^ 2 := 𝒳                   ha 2
      _ ≤ x := hb
  have hx_ge_2 : 2 ≤ x := by
    have : 2 ≤ z ^ 4 := by
      calc 2 ≤ 1000000 := by norm_num
        _ ≤ z := hz_ge
        _ ≤ z ^ 4 := le_self_pow₀ (by omega) (by norm_num)
    omega
  clear hx
  have hY2_le : Y ^ 2 ≤ z := by have := 𝓘           z; nlinarith
  have hW2_le : W ^ 2 ≤ Y := by have := 𝓘           Y; nlinarith
  have hx_lt_Y10 : x < Y ^ 10 := by
    have h1 : x < (𝒯        x + 1) ^ 2 := by have := 𝓒                x; nlinarith
    have h2 : 𝒯        x + 1 ≤ (z + 1) ^ 2 := by have := 𝓒                (𝒯        x); nlinarith
    have h3 : z + 1 ≤ (Y + 1) ^ 2 := by have := 𝓒                z; nlinarith
    have hx_lt_z4 : x < (z + 1) ^ 4 :=
      lt_of_lt_of_le h1 (by calc (𝒯        x + 1) ^ 2 ≤ ((z + 1) ^ 2) ^ 2 := 𝒳                   h2 2
        _ = (z + 1) ^ 4 := by ring)
    have hY1_le : Y + 1 ≤ 2 * Y := by omega
    calc x < (z + 1) ^ 4 := hx_lt_z4
      _ ≤ ((Y + 1) ^ 2) ^ 4 := 𝒳                   h3 4
      _ = (Y + 1) ^ 8 := by ring
      _ ≤ (2 * Y) ^ 8 := 𝒳                   hY1_le 8
      _ = 256 * Y ^ 8 := by ring
      _ ≤ Y ^ 2 * Y ^ 8 := 𝓯                    _ (by nlinarith)
      _ = Y ^ 10 := by ring
  have hY_lt_W2 : Y < 2 * W ^ 2 := by
    have h1 : Y < (W + 1) ^ 2 := by have := 𝓒                Y; nlinarith
    nlinarith
  have hx_lt_W24 : x < W ^ 24 := by
    have hW4 : 1024 ≤ W ^ 4 := by
      have : 32 ≤ W ^ 2 := by nlinarith
      calc 1024 = 32 * 32 := by norm_num
        _ ≤ W ^ 2 * W ^ 2 := 𝓵              this this
        _ = W ^ 4 := by ring
    calc x < Y ^ 10 := hx_lt_Y10
      _ ≤ (2 * W ^ 2) ^ 10 := 𝒳                   hY_lt_W2.le 10
      _ = 1024 * W ^ 20 := by ring
      _ ≤ W ^ 4 * W ^ 20 := 𝓯                    _ hW4
      _ = W ^ 24 := by ring
  have hlogY_ge : 𝒢        (x : ℝ) / 10 ≤ 𝒢        (Y : ℝ) := by
    have h := 𝓃               (𝒪.mpr            (by omega))
      (by exact_mod_cast hx_lt_Y10.le : (x : ℝ) ≤ (Y : ℝ) ^ 10)
    rw [𝓛           ] at h; norm_num at h; linarith
  have hlogx_le_W : 𝒢        (x : ℝ) ≤ 24 * (W : ℝ) := by
    have h := 𝓃               (𝒪.mpr            (by omega))
      (by exact_mod_cast hx_lt_W24.le : (x : ℝ) ≤ (W : ℝ) ^ 24)
    rw [𝓛           ] at h
    have hWlog := 𝓉                          (𝒪.mpr            (by omega : 0 < W))
    norm_num at h; linarith
  exact ⟨hz_ge, hY_ge, hW_ge, hz4_le, hY2_le, hW2_le, hx_ge_2, hlogY_ge, hlogx_le_W⟩

private lemma selberg_roots_err (x z Y W : ℕ)
    (hz_ge : 1000000 ≤ z) (hY_ge : 1000 ≤ Y) (hW_ge : 31 ≤ W)
    (hz4_le : z ^ 4 ≤ x) (hY2_le : Y ^ 2 ≤ z) (hW2_le : W ^ 2 ≤ Y)
    (hx_ge_2 : 2 ≤ x) (hlogx_le_W : 𝒢        (x : ℝ) ≤ 24 * (W : ℝ)) :
    (z : ℝ) ≤ (x : ℝ) / (𝒢        (x : ℝ)) ^ 2 ∧
      (z : ℝ) ^ 2 * (𝒢        (z : ℝ) + 1) ^ 2 ≤ (x : ℝ) / (𝒢        (x : ℝ)) ^ 2 := by
  have hlogx_pos : 0 < 𝒢        (x : ℝ) := 𝓜            (by exact_mod_cast (by omega : 1 < x))
  constructor
  · rw [le_div_iff₀ (sq_pos_of_pos hlogx_pos)]
    have hlog2 : (𝒢        (x : ℝ)) ^ 2 ≤ (24 * (W : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogx_pos.le hlogx_le_W 2
    have hnat : z * (576 * W ^ 2) ≤ x := by
      have h1 : 576 * W ^ 2 ≤ z := by
        have : 576 * W ^ 2 ≤ 576 * Y := 𝒶                   576 hW2_le
        have : 576 * Y ≤ Y ^ 2 := by nlinarith
        omega
      have hz2_le_z4 : z ^ 2 ≤ z ^ 4 := by
        have : 1 ≤ z ^ 2 := by nlinarith
        calc z ^ 2 = z ^ 2 * 1 := (mul_one _).symm
          _ ≤ z ^ 2 * z ^ 2 := 𝒶                   _ this
          _ = z ^ 4 := by ring
      calc z * (576 * W ^ 2) ≤ z * z := 𝒶                   z h1
        _ = z ^ 2 := (sq z).symm
        _ ≤ z ^ 4 := hz2_le_z4
        _ ≤ x := hz4_le
    have hreal : (z : ℝ) * (576 * (W : ℝ) ^ 2) ≤ (x : ℝ) := by exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_left hlog2 (𝒸               z)
    nlinarith
  · rw [le_div_iff₀ (sq_pos_of_pos hlogx_pos)]
    have hzx : z ≤ x := by
      have : z ≤ z ^ 4 := le_self_pow₀ (by omega) (by norm_num)
      omega
    have hlogz_le : 𝒢        (z : ℝ) ≤ 𝒢        (x : ℝ) :=
      𝓃               (𝒪.mpr            (by omega)) (by exact_mod_cast hzx)
    have hlog_add : 𝒢        (x : ℝ) + 1 ≤ 25 * (W : ℝ) := by
      have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 1 ≤ W)
      linarith
    have hlog4 : (𝒢        (z : ℝ) + 1) ^ 2 * (𝒢        (x : ℝ)) ^ 2 ≤ (25 * (W : ℝ)) ^ 4 := by
      have hlogz_nn : 0 ≤ 𝒢        (z : ℝ) :=
        𝓲               (show (1 : ℝ) ≤ (z : ℝ) by exact_mod_cast (by omega : 1 ≤ z))
      have h1 : (𝒢        (z : ℝ) + 1) ^ 2 ≤ (25 * (W : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h2 : (𝒢        (x : ℝ)) ^ 2 ≤ (25 * (W : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlogx_pos.le (by linarith) 2
      have := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      linarith [show (25 * (W : ℝ)) ^ 2 * (25 * (W : ℝ)) ^ 2 = (25 * (W : ℝ)) ^ 4 by ring]
    have hnat : z ^ 2 * (390625 * W ^ 4) ≤ x := by
      have hW4 : W ^ 4 ≤ Y ^ 2 := by
        calc W ^ 4 = (W ^ 2) ^ 2 := by ring
          _ ≤ Y ^ 2 := 𝒳                   hW2_le 2
      have h390 : 390625 * Y ^ 2 ≤ z ^ 2 := by
        have hY4 : Y ^ 4 ≤ z ^ 2 := by
          calc Y ^ 4 = (Y ^ 2) ^ 2 := by ring
            _ ≤ z ^ 2 := 𝒳                   hY2_le 2
        have hY2_big : 390625 ≤ Y ^ 2 := by nlinarith
        calc 390625 * Y ^ 2 ≤ Y ^ 2 * Y ^ 2 := 𝓯                    _ hY2_big
          _ = Y ^ 4 := by ring
          _ ≤ z ^ 2 := hY4
      calc z ^ 2 * (390625 * W ^ 4) ≤ z ^ 2 * (390625 * Y ^ 2) :=
            𝒶                   _ (𝒶                   _ hW4)
        _ ≤ z ^ 2 * z ^ 2 := 𝒶                   _ h390
        _ = z ^ 4 := by ring
        _ ≤ x := hz4_le
    have hreal : (z : ℝ) ^ 2 * (390625 * (W : ℝ) ^ 4) ≤ (x : ℝ) := by exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_left hlog4 (sq_nonneg (z : ℝ))
    have hpow25 : (25 * (W : ℝ)) ^ 4 = 390625 * (W : ℝ) ^ 4 := by ring
    linarith [hpow25]

private lemma selberg_sieve_upper (x h z : ℕ) (hz : 1 ≤ z) (hEven : Even h) :
    (((𝒞          1 x).filter (fun p => p.Prime ∧ (p + h).Prime)).card : ℝ) ≤
      (z : ℝ) + (x : ℝ) / selbergG h z + (z : ℝ) ^ 2 * (𝒢        (z : ℝ) + 1) ^ 2 := by
  set P := (𝒞          1 x).filter (fun p => p.Prime ∧ (p + h).Prime)
  set P1 := P.filter (fun p => p ≤ z)
  set P2 := P.filter (fun p => ¬ (p ≤ z))
  have hP_split : (P.card : ℝ) = (P1.card : ℝ) + (P2.card : ℝ) := by
    exact_mod_cast (𝓼                                      (s := P) (p := fun p => p ≤ z)).symm
  have hP1_le : (P1.card : ℝ) ≤ (z : ℝ) := by
    have hsub : P1 ⊆ 𝒞          1 z := fun p hp => by
      simp only [P1, P, 𝒜                , 𝒥             ] at hp ⊢
      exact ⟨hp.1.1.1, hp.2⟩
    exact_mod_cast le_trans (𝒲                   hsub) (by simp)
  have hP2_le : (P2.card : ℝ) ≤
      ∑ n ∈ 𝒞          1 x, (∑ d ∈ (SqFree z).filter (fun d => d ∣ n * (n + h)), selbergLam h z d) ^ 2 := by
    have hsub : P2 ⊆ 𝒞          1 x := fun p hp => (𝒜.mp                 (𝒜.mp                 hp).1).1
    calc (P2.card : ℝ) = ∑ _p ∈ P2, (1 : ℝ) := by simp
      _ = ∑ p ∈ P2, (∑ d ∈ (SqFree z).filter (fun d => d ∣ p * (p + h)), selbergLam h z d) ^ 2 := by
          apply 𝒩                rfl; intro p hp
          simp only [P2, P, 𝒜                , 𝒥             ] at hp
          have honly1 : (SqFree z).filter (fun d => d ∣ p * (p + h)) = {1} := by
            ext d
            simp only [𝒜                , SqFree, 𝒥             , 𝓪                   ]
            constructor
            · rintro ⟨⟨⟨hd1, hdz⟩, _⟩, hdvd⟩
              by_contra hne1
              obtain ⟨q, hqp, hqd⟩ := 𝓏                        hne1
              have hq_le : q ≤ z := le_trans (𝓂             (by omega) hqd) hdz
              rcases hqp.dvd_mul.mp (dvd_trans hqd hdvd) with hq1 | hq2
              · have : q = p := (𝒱                          hqp hp.1.2.1).mp hq1; omega
              · have : q = p + h := (𝒱                          hqp hp.1.2.2).mp hq2; omega
            · rintro rfl
              exact ⟨⟨⟨le_rfl, hz⟩, squarefree_one⟩, one_dvd _⟩
          rw [honly1, 𝔜                   , selbergLam_one hEven hz]; norm_num
      _ ≤ ∑ n ∈ 𝒞          1 x,
            (∑ d ∈ (SqFree z).filter (fun d => d ∣ n * (n + h)), selbergLam h z d) ^ 2 :=
          𝒬                                     hsub (fun _ _ _ => sq_nonneg _)
  have hexpand : ∑ n ∈ 𝒞          1 x,
      (∑ d ∈ (SqFree z).filter (fun d => d ∣ n * (n + h)), selbergLam h z d) ^ 2 =
      ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
        selbergLam h z d1 * selbergLam h z d2 *
          (((𝒞          1 x).filter (fun n => Nat.lcm d1 d2 ∣ n * (n + h))).card : ℝ) := by
    have h1 : ∀ n ∈ 𝒞          1 x,
        (∑ d ∈ (SqFree z).filter (fun d => d ∣ n * (n + h)), selbergLam h z d) ^ 2 =
        ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
          if Nat.lcm d1 d2 ∣ n * (n + h) then selbergLam h z d1 * selbergLam h z d2 else 0 := by
      intro n _
      simp only [sq, 𝒻                ]
      rw [𝓐             ]
      apply 𝒩                rfl; intro d1 _
      rw [𝒰             ]
      apply 𝒩                rfl; intro d2 _
      by_cases h1 : d1 ∣ n * (n + h) <;> by_cases h2 : d2 ∣ n * (n + h) <;>
        simp [Nat.lcm_dvd_iff, h1, h2]
    rw [𝒩                rfl h1, 𝓋              ]
    apply 𝒩                rfl; intro d1 _
    rw [𝓋              ]
    apply 𝒩                rfl; intro d2 _
    rw [← 𝒻                , 𝓅               , nsmul_eq_mul, mul_comm]
  have hsieve_le : ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
      selbergLam h z d1 * selbergLam h z d2 *
        (((𝒞          1 x).filter (fun n => Nat.lcm d1 d2 ∣ n * (n + h))).card : ℝ) ≤
      (x : ℝ) / selbergG h z +
        ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h (Nat.lcm d1 d2) : ℝ) := by
    have hstep : ∀ d1 ∈ SqFree z, ∀ d2 ∈ SqFree z,
        selbergLam h z d1 * selbergLam h z d2 *
          (((𝒞          1 x).filter (fun n => Nat.lcm d1 d2 ∣ n * (n + h))).card : ℝ) ≤
        selbergLam h z d1 * selbergLam h z d2 * ((x : ℝ) * gFn h (Nat.lcm d1 d2)) +
          (rho h (Nat.lcm d1 d2) : ℝ) := by
      intro d1 hd1 d2 hd2
      have hlcm_sq := squarefree_lcm (𝒜.mp                 hd1).2 (𝒜.mp                 hd2).2
      have hbds := crt_count_solutions_bounds h (Nat.lcm d1 d2) x hlcm_sq
      set C := (((𝒞          1 x).filter (fun n => Nat.lcm d1 d2 ∣ n * (n + h))).card : ℝ)
      set M := (x : ℝ) * gFn h (Nat.lcm d1 d2)
      set E := (rho h (Nat.lcm d1 d2) : ℝ)
      have hdiff : |C - M| ≤ E := abs_le.mpr ⟨by linarith [hbds.1], by linarith [hbds.2]⟩
      have hlam_prod : |selbergLam h z d1 * selbergLam h z d2| ≤ 1 := by
        rw [abs_mul]
        calc |selbergLam h z d1| * |selbergLam h z d2| ≤ 1 * 1 :=
              mul_le_mul (selbergLam_abs_le_one hEven hz hd1)
                (selbergLam_abs_le_one hEven hz hd2) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hbound : selbergLam h z d1 * selbergLam h z d2 * (C - M) ≤ E := by
        calc selbergLam h z d1 * selbergLam h z d2 * (C - M)
          _ ≤ |selbergLam h z d1 * selbergLam h z d2 * (C - M)| := le_abs_self _
          _ = |selbergLam h z d1 * selbergLam h z d2| * |C - M| := abs_mul _ _
          _ ≤ 1 * E := mul_le_mul hlam_prod hdiff (abs_nonneg _) zero_le_one
          _ = E := one_mul E
      linarith
    calc ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
          selbergLam h z d1 * selbergLam h z d2 *
            (((𝒞          1 x).filter (fun n => Nat.lcm d1 d2 ∣ n * (n + h))).card : ℝ)
      _ ≤ ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
            (selbergLam h z d1 * selbergLam h z d2 * ((x : ℝ) * gFn h (Nat.lcm d1 d2)) +
              (rho h (Nat.lcm d1 d2) : ℝ)) :=
          𝒵                 fun d1 hd1 => 𝒵                 fun d2 hd2 => hstep d1 hd1 d2 hd2
      _ = (x : ℝ) * (∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
            selbergLam h z d1 * selbergLam h z d2 * gFn h (Nat.lcm d1 d2)) +
          ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h (Nat.lcm d1 d2) : ℝ) := by
          simp_rw [𝕌                     ]
          congr 1
          rw [𝒰             ]; apply 𝒩                rfl; intro d1 _
          rw [𝒰             ]; apply 𝒩                rfl; intro d2 _; ring
      _ = (x : ℝ) / selbergG h z +
          ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h (Nat.lcm d1 d2) : ℝ) := by
          rw [selberg_main_quad hEven hz]; ring
  have herr_le := selberg_err_bound h z hz
  linarith

private lemma selberg_shifted_primes (x h : ℕ) (hx : 1000000 ^ 4 ≤ x) (hh : 0 < h) (hEven : Even h) :
    (((𝒞          1 x).filter (fun p => p.Prime ∧ (p + h).Prime)).card : ℝ) ≤
      200 * (x : ℝ) / (𝒢        (x : ℝ)) ^ 2 * ((h : ℝ) / (h.totient : ℝ)) ^ 2 := by
  set z := 𝒯        (𝒯        x)
  set Y := 𝒯        z
  set W := 𝒯        Y
  obtain ⟨hz_ge, hY_ge, hW_ge, hz4_le, hY2_le, hW2_le, hx_ge_2, hlogY_ge, hlogx_le_W⟩ :=
    selberg_roots_log x hx
  clear hx
  obtain ⟨hz_le_main, herr_le_main⟩ :=
    selberg_roots_err x z Y W hz_ge hY_ge hW_ge hz4_le hY2_le hW2_le hx_ge_2 hlogx_le_W
  have hsieve := selberg_sieve_upper x h z (by omega) hEven
  have hlogx_pos : 0 < 𝒢        (x : ℝ) := 𝓜            (by exact_mod_cast (by omega : 1 < x))
  have hht_pos : 0 < (h.totient : ℝ) := 𝒪.mpr            (𝔐.mpr               hh)
  have hh_pos : 0 < (h : ℝ) := 𝒪.mpr            hh
  have hratio_ge1 : (1 : ℝ) ≤ (h : ℝ) / (h.totient : ℝ) := by
    rw [one_le_div hht_pos]; exact_mod_cast Nat.totient_le h
  have hG_lb : ((h.totient : ℝ) / (h : ℝ)) ^ 2 * (𝒢        (Y : ℝ)) ^ 2 ≤ selbergG h z :=
    selberg_G_lower_bound h z hh hEven (by omega)
  have hmain_le : (x : ℝ) / selbergG h z ≤
      100 * (x : ℝ) / (𝒢        (x : ℝ)) ^ 2 * ((h : ℝ) / (h.totient : ℝ)) ^ 2 := by
    have h1 : ((h.totient : ℝ) / (h : ℝ)) ^ 2 * (𝒢        (x : ℝ) / 10) ^ 2 ≤ selbergG h z := by
      have hsq : (𝒢        (x : ℝ) / 10) ^ 2 ≤ (𝒢        (Y : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlogY_ge 2
      have := mul_le_mul_of_nonneg_left hsq (sq_nonneg ((h.totient : ℝ) / (h : ℝ)))
      linarith
    have hden_pos : 0 < ((h.totient : ℝ) / (h : ℝ)) ^ 2 * (𝒢        (x : ℝ) / 10) ^ 2 := by positivity
    calc (x : ℝ) / selbergG h z
      _ ≤ (x : ℝ) / (((h.totient : ℝ) / (h : ℝ)) ^ 2 * (𝒢        (x : ℝ) / 10) ^ 2) :=
          div_le_div_of_nonneg_left (𝒸               x) hden_pos h1
      _ = 100 * (x : ℝ) / (𝒢        (x : ℝ)) ^ 2 * ((h : ℝ) / (h.totient : ℝ)) ^ 2 := by
          field_simp; ring
  have hsq_ratio_ge1 : (1 : ℝ) ≤ ((h : ℝ) / (h.totient : ℝ)) ^ 2 := by nlinarith
  have hxlog_nn : 0 ≤ (x : ℝ) / (𝒢        (x : ℝ)) ^ 2 := by positivity
  have h2_le : 2 * ((x : ℝ) / (𝒢        (x : ℝ)) ^ 2) ≤
      100 * (x : ℝ) / (𝒢        (x : ℝ)) ^ 2 * ((h : ℝ) / (h.totient : ℝ)) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq_ratio_ge1 hxlog_nn
    linarith [show 100 * (x : ℝ) / (𝒢        (x : ℝ)) ^ 2 * ((h : ℝ) / (h.totient : ℝ)) ^ 2 =
      100 * ((x : ℝ) / (𝒢        (x : ℝ)) ^ 2 * ((h : ℝ) / (h.totient : ℝ)) ^ 2) by ring]
  have h200 : 100 * (x : ℝ) / (𝒢        (x : ℝ)) ^ 2 * ((h : ℝ) / (h.totient : ℝ)) ^ 2 +
      100 * (x : ℝ) / (𝒢        (x : ℝ)) ^ 2 * ((h : ℝ) / (h.totient : ℝ)) ^ 2 =
      200 * (x : ℝ) / (𝒢        (x : ℝ)) ^ 2 * ((h : ℝ) / (h.totient : ℝ)) ^ 2 := by ring
  linarith [hsieve, hmain_le, hz_le_main, herr_le_main, h2_le, h200]

end OMA.CentralPrimeSieve

namespace OMA.CentralPrimeDensity

open Filter Finset OMA.S_mo_134081
open scoped Topology

private lemma smallRadius (G : Goldbach) {n : ℕ} (hn : 2 ≤ n) :
    r₀ n ≤ n - 2 ∧ (n - r₀ n).Prime ∧ (n + r₀ n).Prime :=
  Nat.sInf_mem (G n hn)

private lemma prime_sigma {n : ℕ} (hp : n.Prime) : σ n = 0 := by
  have hr : r₀ n = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le (by simpa using
    (show 0 ≤ n - 2 ∧ (n - 0).Prime ∧ (n + 0).Prime from ⟨Nat.zero_le _, by simpa, by simpa⟩)))
  simp [σ, ρ, hr]

private lemma icc_prime_eq (x : ℕ) : (𝒞          1 x).filter 𝓭         = x.primesLE := by
  rw [𝓑                              ]
  ext p
  simp only [𝒜                , 𝒥             , 𝓴             ]
  constructor <;> rintro ⟨⟨hl, hu⟩, hp⟩ <;> exact ⟨⟨by omega, hu⟩, hp⟩

private lemma prime_card_Ioc (a b : ℕ) (hab : a ≤ b) :
    ((𝔎          a b).filter 𝓭        ).card = b.primeCounting - a.primeCounting := by
  have hsub : a.primesLE ⊆ b.primesLE := by
    simp only [𝓑                              ]
    intro p hp
    simp only [𝒜                , 𝓴             ] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hab⟩, hp.2⟩
  have heq : (𝔎          a b).filter 𝓭         = b.primesLE \ a.primesLE := by
    rw [𝓑                               b, 𝓑                               a]
    ext p
    simp only [𝒜                , 𝓴             , 𝒹               ]
    constructor
    · intro h
      exact ⟨⟨⟨by omega, h.1.2⟩, h.2⟩, fun hn => by omega⟩
    · rintro ⟨⟨⟨hp, hp'⟩, hpr⟩, h⟩
      exact ⟨⟨by by_contra! hpa; exact h ⟨⟨hp, hpa⟩, hpr⟩, hp'⟩, hpr⟩
  rw [heq, 𝕧                           hsub, 𝒿                                 ,
    𝒿                                 ]

private lemma prime_card_Icc (a b : ℕ) (hab : a ≤ b) (ha : a.Prime) :
    ((𝒞          a b).filter 𝓭        ).card = b.primeCounting - a.primeCounting + 1 := by
  have heq : (𝒞          a b).filter 𝓭         = insert a ((𝔎          a b).filter 𝓭        ) := by
    ext p
    simp only [𝒜                , 𝒥             , 𝓨                , 𝓴             ]
    constructor
    · intro h
      by_cases hpa : p = a
      · exact Or.inl hpa
      · exact Or.inr ⟨⟨by omega, h.1.2⟩, h.2⟩
    · rintro (rfl | h)
      · exact ⟨⟨le_rfl, hab⟩, ha⟩
      · exact ⟨⟨h.1.1.le, h.1.2⟩, h.2⟩
  rw [heq, 𝕬                            (by simp), prime_card_Ioc a b hab]

private lemma radius_data (G : Goldbach) {n : ℕ} (hn : 2 ≤ n) (hp : ¬n.Prime) :
    0 < r₀ n ∧ r₀ n ≤ n ∧ 0 < k₀ n ∧ k₀ n ≤ 2 * r₀ n := by
  obtain ⟨hr, ha, hb⟩ := smallRadius G hn
  have hrpos : 0 < r₀ n := by
    by_contra! h
    have he : r₀ n = 0 := by omega
    exact hp (by simpa [he] using ha)
  have hlt : n - r₀ n < n + r₀ n := by omega
  rw [k₀, ← prime_card_Ioc _ _ hlt.le]
  refine ⟨hrpos, by omega, ?_, ?_⟩
  · apply 𝕩.mpr              
    exact ⟨n + r₀ n, 𝒜.mpr                 ⟨𝓴.mpr              ⟨hlt, le_rfl⟩, hb⟩⟩
  · have hh := 𝕭                     (s := 𝔎          (n - r₀ n) (n + r₀ n)) (p := 𝓭        )
    rw [Nat.card_Ioc] at hh
    omega

private lemma one_lt_log {n : ℕ} (hn : 3 ≤ n) : 1 < 𝒢        (n : ℝ) := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact (𝕼                      (by positivity)).mpr (𝖄.trans_le                  (by linarith))

private lemma sigma_nonneg (G : Goldbach) {n : ℕ} (hn : 3 ≤ n) : 0 ≤ σ n := by
  by_cases hp : n.Prime
  · simp [prime_sigma hp]
  obtain ⟨_, _, hk, hkr⟩ := radius_data G (by omega) hp
  have hkR : (0 : ℝ) < k₀ n := by exact_mod_cast hk
  have hkrR : (k₀ n : ℝ) ≤ 2 * (r₀ n : ℝ) := by exact_mod_cast hkr
  have hρ : 1 ≤ ρ n := (one_le_div hkR).mpr hkrR
  exact div_nonneg (𝓲               hρ) (𝓲               (one_lt_log hn).le)

private lemma sigma_liminf_zero (G : Goldbach) :
    liminf (fun n => (σ n : EReal)) atTop = 0 := by
  apply le_antisymm
  · refine liminf_le_of_frequently_le (frequently_atTop.mpr fun N => ?_) ?_
    · obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
      exact ⟨p, hpN, by simp [prime_sigma hp]⟩
    · exact ⟨⊥, Filter.Eventually.of_forall fun _ => bot_le⟩
  · refine le_liminf_of_le ?_ ?_
    · exact ⟨⊤, fun b hb => le_top⟩
    · filter_upwards [eventually_ge_atTop 3] with n hn
      exact_mod_cast sigma_nonneg G hn

private def shortPrimes (x H : ℕ) : Finset ℕ :=
  (𝒞          1 H).biUnion fun d => (𝒞          1 x).filter fun p => p.Prime ∧ (p + d).Prime

private lemma mem_shortPrimes {x H p : ℕ} :
    p ∈ shortPrimes x H ↔
      1 ≤ p ∧ p ≤ x ∧ p.Prime ∧ ∃ d : ℕ, 1 ≤ d ∧ d ≤ H ∧ (p + d).Prime := by
  simp only [shortPrimes, 𝔧                 , 𝒥             , 𝒜                ]
  grind

private lemma local_short_primes {x H a b : ℕ} (ha : a.Prime) (hab : a ≤ b) (hbx : b ≤ x)
    (hH : 0 < H) (hdense : 2 * (b - a) ≤ H * (b.primeCounting - a.primeCounting)) :
    b - a ≤ H * ((shortPrimes x H).filter fun p => p ∈ 𝒞          a b).card := by
  classical
  let P := (𝒞          a b).filter 𝓭        
  let M := (shortPrimes x H).filter fun p => p ∈ 𝒞          a b
  have hsub : M ⊆ P := by
    intro p hp
    obtain ⟨hm, hi⟩ := 𝒜.mp                 hp
    exact 𝒜.mpr                 ⟨hi, (mem_shortPrimes.mp hm).2.2.1⟩
  have hsplit := 𝓦                                  hsub
  have hmiss : (P \ M).card ≤ (b - a) / H + 1 := by
    rw [← 𝔃                 ((b - a) / H + 1)]
    apply 𝕫                            (fun p => (p - a) / H)
    · intro p hp
      have hp' := (𝒥.mp              (𝒜.mp                 (𝒹.mp                hp).1).1).2
      exact 𝓗.mpr                (𝔰                 (𝓱                    (by omega)))
    · suffices aux : ∀ p ∈ P \ M, ∀ q ∈ P \ M, p < q → (p - a) / H ≠ (q - a) / H by
        intro p hp q hq heq
        rcases lt_trichotomy p q with hpq | rfl | hqp
        · exact (aux p hp q hq hpq heq).elim
        · rfl
        · exact (aux q hq p hp hqp heq.symm).elim
      intro p hp q hq hpq heq
      obtain ⟨hpP, hpM⟩ := 𝒹.mp                hp
      obtain ⟨hpab, hpprime⟩ := 𝒜.mp                 hpP
      obtain ⟨hpa, hpb⟩ := 𝒥.mp              hpab
      obtain ⟨hqab, hqprime⟩ := 𝒜.mp                 (𝒹.mp                hq).1
      have hd1 := 𝓣                   (p - a) H
      have hd2 := Nat.lt_div_mul_add (a := q - a) hH
      rw [← heq] at hd2
      have hqa := (𝒥.mp              hqab).1
      have hgap : q - p ≤ H := by omega
      apply hpM
      refine 𝒜.mpr                 ⟨mem_shortPrimes.mpr
        ⟨hpprime.pos, hpb.trans hbx, hpprime, q - p, by omega, hgap, ?_⟩, hpab⟩
      rwa [show p + (q-p) = q by omega]
  have hP : P.card = b.primeCounting - a.primeCounting + 1 := prime_card_Icc a b hab ha
  have hc : b.primeCounting - a.primeCounting ≤ (b - a) / H + M.card := by omega
  have hh := 𝒶                   H hc
  have hdiv := 𝓣                   (b - a) H
  rw [𝕁          , Nat.mul_comm H ((b - a) / H)] at hh
  change b - a ≤ H * M.card
  omega

private lemma card_centers_le (C M : Finset ℕ) (r : ℕ → ℕ) (H : ℕ)
    (h : ∀ n ∈ C, 0 < r n ∧
      r n ≤ H * (M.filter (fun p => p ∈ 𝒞          (n - r n) (n + r n))).card) :
    C.card ≤ 7 * (H * M.card) := by
  classical
  revert M
  refine 𝕍                        C ?_
  intro C ih M h
  by_cases hc : C.Nonempty
  · obtain ⟨c, hc, hmax⟩ := C.exists_max_image r hc
    let large := 𝒞          (c - 3 * r c) (c + 3 * r c)
    let localM := M.filter fun p => p ∈ 𝒞          (c - r c) (c + r c)
    have hcL : c ∈ large := 𝒥.mpr              ⟨by omega, by omega⟩
    have hss : C \ large ⊂ C :=
      𝕎.mpr                            ⟨𝕒                  , fun he => (𝒹.mp               
        (show c ∈ C \ large by rwa [he])).2 hcL⟩
    have hrec := ih (C \ large) hss (M \ localM) ?_
    · have hlocal := (h c hc).2
      change r c ≤ H * localM.card at hlocal
      have hlarge : large.card ≤ 7 * r c := by
        have hpos := (h c hc).1
        change (𝒞          (c - 3 * r c) (c + 3 * r c)).card ≤ 7 * r c
        rw [𝔢           ]
        omega
      have hsplit := 𝓦                                 
        (show C ∩ large ⊆ C from 𝕢                       )
      have heq : C \ (C ∩ large) = C \ large := by
        ext p
        simp only [𝒹               , 𝓸               ]
        tauto
      rw [heq] at hsplit
      have hpart := 𝒲                   (show C ∩ large ⊆ large from 𝔔                        )
      have hm := 𝓦                                 
        (show localM ⊆ M from 𝓫                    _ _)
      have hm' := congrArg (H * ·) hm
      rw [𝕁          ] at hm'
      omega
    · intro n hn
      obtain ⟨hnC, hnL⟩ := 𝒹.mp                hn
      refine ⟨(h n hnC).1, ?_⟩
      have heq : (M \ localM).filter (fun p => p ∈ 𝒞          (n - r n) (n + r n)) =
          M.filter (fun p => p ∈ 𝒞          (n - r n) (n + r n)) := by
        have hrc := hmax n hnC
        change ¬ n ∈ 𝒞          (c - 3 * r c) (c + 3 * r c) at hnL
        simp only [𝒥             ] at hnL
        ext p
        simp only [𝒜                , 𝒹               ]
        constructor
        · tauto
        · rintro ⟨hpM, hp⟩
          refine ⟨⟨hpM, ?_⟩, hp⟩
          intro hpl
          have hpc := 𝒥.mp              (𝒜.mp                 hpl).2
          have hpn := 𝒥.mp              hp
          omega
      rw [heq]
      exact (h n hnC).2
  · have he : C = ∅ := 𝕛.mp                                hc
    simp [he]

end OMA.CentralPrimeDensity

namespace OMA.CentralPrimeDensity

open Filter Finset OMA.S_mo_134081 OMA.CentralPrimeSieve
open scoped Topology Classical

private lemma count_short_primes {x H : ℕ} (hx : 1000000 ^ 4 ≤ x)
    (hlog : 𝒢        (x : ℝ) ^ 2 ≤ x) :
    ((shortPrimes x H).card : ℝ) ≤ 200 * (x : ℝ) / 𝒢        (x : ℝ) ^ 2 * (H : ℝ) ^ 3 := by
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hlogpos := 𝓜            hx1
  have hpair : ∀ d ∈ 𝒞          1 H,
      (((𝒞          1 x).filter (fun p => p.Prime ∧ (p + d).Prime)).card : ℝ) ≤
      200 * (x : ℝ) / 𝒢        (x : ℝ) ^ 2 * (H : ℝ) ^ 2 := by
    intro d hd
    have hdpos : 0 < d := (𝒥.mp              hd).1
    have hH : (1 : ℝ) ≤ H := by exact_mod_cast ((𝒥.mp              hd).1.trans (𝒥.mp              hd).2)
    by_cases hdEven : Even d
    · refine (selberg_shifted_primes x d hx hdpos hdEven).trans ?_
      have hd1 : (1 : ℝ) ≤ d.totient := by
        exact_mod_cast (𝔐.mpr               hdpos)
      have hratio : (d : ℝ) / (d.totient : ℝ) ≤ H := by
        apply (div_le_iff₀ (by linarith)).mpr
        calc
          (d : ℝ) ≤ H := by exact_mod_cast (𝒥.mp              hd).2
          _ ≤ (H : ℝ) * (d.totient : ℝ) := by
            simpa using (mul_le_mul_of_nonneg_left hd1 (by positivity : (0 : ℝ) ≤ H))
      gcongr
    · have he : ∀ p, p.Prime → (p + d).Prime → p = 2 := by
        intro p hp hp'
        by_contra hne
        have hodd := hp.odd_of_ne_two hne
        have hodd' : Odd (p + d) := hp'.odd_of_ne_two (by have := hp.two_le; omega)
        apply hdEven
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hodd'
        exact ⟨b-a, by omega⟩
      have hc : ((𝒞          1 x).filter (fun p => p.Prime ∧ (p + d).Prime)).card ≤ 1 := by
        simpa using (𝒲                   (t := {2}) (by
          intro p hp
          exact 𝓪.mpr                    (he p (𝒜.mp                 hp).2.1 (𝒜.mp                 hp).2.2)))
      have hxlog : (1 : ℝ) ≤ 200 * (x : ℝ) / 𝒢        (x : ℝ) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hlogpos)]
        linarith
      have hsq : (1 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
      exact (show (((𝒞          1 x).filter (fun p => p.Prime ∧ (p + d).Prime)).card : ℝ) ≤ 1 by
        exact_mod_cast hc).trans (by
          simpa using (mul_le_mul hxlog hsq (by norm_num) (by positivity)))
  calc
    ((shortPrimes x H).card : ℝ) ≤
        ∑ d ∈ 𝒞          1 H, (((𝒞          1 x).filter (fun p => p.Prime ∧ (p+d).Prime)).card : ℝ) := by
      exact_mod_cast (𝕯                      (s := 𝒞          1 H)
        (t := fun d => (𝒞          1 x).filter (fun p => p.Prime ∧ (p+d).Prime)))
    _ ≤ ∑ _d ∈ 𝒞          1 H, 200 * (x : ℝ) / 𝒢        (x : ℝ) ^ 2 * (H : ℝ) ^ 2 :=
      𝒵                 hpair
    _ = 200 * (x : ℝ) / 𝒢        (x : ℝ) ^ 2 * (H : ℝ) ^ 3 := by
      have hc : (𝒞          1 H).card = H := by rw [𝔢           ]; omega
      rw [𝓅               , hc, nsmul_eq_mul]
      ring

private noncomputable def smallComposite (x : ℕ) : Finset ℕ :=
  (𝒞          3 x).filter (fun n => ¬ n.Prime ∧ σ n ≤ 1 / 8)

private lemma upper_radius_average (G : Goldbach) {n x : ℕ} (hn : n ∈ smallComposite x) :
    ρ n ≤ 𝒢        (x : ℝ) ^ (1 / 8 : ℝ) := by
  obtain ⟨hnI, hnP, hnσ⟩ := 𝒜.mp                 hn
  obtain ⟨hn3, hnx⟩ := 𝒥.mp              hnI
  obtain ⟨hr, _, hk, _⟩ := radius_data G (by omega) hnP
  have hρ : 0 < ρ n := by
    unfold ρ
    exact div_pos (mul_pos (by norm_num) (by exact_mod_cast hr)) (by exact_mod_cast hk)
  have hlogn := one_lt_log hn3
  have hloglog : 0 < 𝒢        (𝒢        (n : ℝ)) := 𝓜            hlogn
  have hnlog : 𝒢        (ρ n) ≤ (1 / 8 : ℝ) * 𝒢        (𝒢        (n : ℝ)) :=
    (div_le_iff₀ hloglog).mp hnσ
  rw [← 𝕿             (by linarith : 0 < 𝒢        (n : ℝ))] at hnlog
  have hnR : (n : ℝ) ≤ x := by exact_mod_cast hnx
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact ((𝖂                   hρ (𝕷                    (by linarith) _)).mp hnlog).trans
    (𝕺                 (by linarith) (𝓃               hnpos hnR) (by norm_num))

private lemma small_composite_bound (G : Goldbach) :
    ∀ c : ℝ, 0 < c → ∀ᶠ x : ℕ in atTop,
      ((smallComposite x).card : ℝ) * 𝒢        (x : ℝ) ≤ c * (x : ℝ) := by
  intro c hc
  let U : ℕ → ℝ := fun x => 𝒢        (x : ℝ) ^ (1 / 8 : ℝ)
  have hlogTop : Tendsto (fun x : ℕ => 𝒢        (x : ℝ)) atTop atTop :=
    𝔚.comp                      tendsto_natCast_atTop_atTop
  have hU : Tendsto U atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hlogTop
  have hlogSquare : ∀ᶠ y : ℝ in atTop, 𝒢        y ^ 2 ≤ y := by
    filter_upwards [((𝖃                               (n := 2)).def
        (c := 1) (by norm_num)), eventually_ge_atTop (0 : ℝ)] with y hy hy0
    change ‖𝒢        y ^ 2‖ ≤ (1 : ℝ) * ‖y‖ at hy
    simpa only [𝕻               , abs_of_nonneg (sq_nonneg (𝒢        y)),
      abs_of_nonneg hy0, one_mul] using hy
  obtain ⟨Y, hY⟩ := eventually_atTop.mp hlogSquare
  filter_upwards [eventually_ge_atTop (1000000 ^ 4 : ℕ), eventually_ge_atTop ⌈Y⌉₊,
    (tendsto_atTop.mp hU) 1, (tendsto_atTop.mp hU) (716800 / c)] with x hx hxY hu1 huC
  let H := 2 * ⌈U x⌉₊
  have hHlow : 2 * U x ≤ (H : ℝ) := by
    dsimp [H]
    push_cast
    exact mul_le_mul_of_nonneg_left (𝕂           _) (by norm_num)
  have hHhigh : (H : ℝ) ≤ 4 * U x := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ U x by linarith)
    dsimp [H]
    push_cast
    linarith
  have hHpos : 0 < H := by
    have : (0 : ℝ) < H := by linarith
    exact_mod_cast this
  have hlocal : ∀ n ∈ smallComposite x, 0 < r₀ n ∧
      r₀ n ≤ H * ((shortPrimes (2*x) H).filter
        (fun p => p ∈ 𝒞          (n - r₀ n) (n + r₀ n))).card := by
    intro n hn
    obtain ⟨hnI, hnP, _⟩ := 𝒜.mp                 hn
    obtain ⟨hn3, hnx⟩ := 𝒥.mp              hnI
    obtain ⟨hr, hrl, hk, _⟩ := radius_data G (by omega) hnP
    obtain ⟨_, ha, _⟩ := smallRadius G (by omega : 2 ≤ n)
    have hρ := upper_radius_average G hn
    have hkR : (0 : ℝ) < k₀ n := by exact_mod_cast hk
    have hρ' : (2 * (r₀ n : ℝ)) / (k₀ n : ℝ) ≤ (H : ℝ) / 2 := by
      change ρ n ≤ _
      exact hρ.trans (by dsimp [U] at hHlow; linarith)
    have h2rR := (div_le_iff₀ hkR).mp hρ'
    have h2r : 2 * (2 * r₀ n) ≤ H * k₀ n := by
      exact_mod_cast (show 2 * (2 * (r₀ n : ℝ)) ≤ (H : ℝ) * (k₀ n : ℝ) by linarith)
    have hdense : 2 * ((n + r₀ n) - (n - r₀ n)) ≤ H * ((n + r₀ n).primeCounting -
        (n - r₀ n).primeCounting) := by
      rw [show n + r₀ n - (n - r₀ n) = 2 * r₀ n by omega, ← k₀]
      exact h2r
    have hm := local_short_primes ha (show n - r₀ n ≤ n + r₀ n by omega)
      (show n + r₀ n ≤ 2*x by omega) hHpos hdense
    exact ⟨hr, (show r₀ n ≤ (n + r₀ n) - (n - r₀ n) by omega).trans hm⟩
  have hgeom := card_centers_le (smallComposite x) (shortPrimes (2*x) H) r₀ H hlocal
  have hgeomR : ((smallComposite x).card : ℝ) ≤
      7 * ((H : ℝ) * ((shortPrimes (2*x) H).card : ℝ)) := by exact_mod_cast hgeom
  have hxR : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hlogx := one_lt_log (show 3 ≤ x by omega)
  have hlog2x : 𝒢        (x : ℝ) ≤ 𝒢        ((2*x : ℕ) : ℝ) :=
    𝓃               hxR (by exact_mod_cast (show x ≤ 2*x by omega))
  have hlogs : 𝒢        ((2*x : ℕ) : ℝ) ^ 2 ≤ ((2*x : ℕ) : ℝ) :=
    hY _ ((𝕂           Y).trans (by exact_mod_cast (show ⌈Y⌉₊ ≤ 2*x by omega)))
  have hs := count_short_primes (show 1000000 ^ 4 ≤ 2*x by omega) hlogs (H := H)
  have hs' : ((shortPrimes (2*x) H).card : ℝ) ≤
      400 * (x : ℝ) / (𝒢        (x : ℝ)) ^ 2 * (H : ℝ) ^ 3 := by
    refine hs.trans ?_
    push_cast
    rw [show (200 : ℝ) * (2 * x) = 400 * x by ring]
    gcongr
    linarith
  have hcombine : ((smallComposite x).card : ℝ) ≤
      2800 * (x : ℝ) / 𝒢        (x : ℝ) ^ 2 * (H : ℝ) ^ 4 := by
    refine hgeomR.trans ?_
    calc
      7 * ((H : ℝ) * ((shortPrimes (2*x) H).card : ℝ)) ≤
          7 * ((H : ℝ) * (400 * (x : ℝ) / 𝒢        (x : ℝ) ^ 2 * (H : ℝ) ^ 3)) := by gcongr
      _ = _ := by ring
  have hU8 : (U x) ^ 8 = 𝒢        (x : ℝ) := by
    dsimp [U]
    rw [← 𝕸                , ← 𝕹             (by linarith : 0 ≤ 𝒢        (x : ℝ))]
    norm_num
  have hH4 : (H : ℝ) ^ 4 ≤ 256 * (U x) ^ 4 := by
    calc
      (H : ℝ) ^ 4 ≤ (4 * U x) ^ 4 := by gcongr
      _ = _ := by ring
  have hlogpos : 0 < 𝒢        (x : ℝ) := by linarith
  have hu4 : U x ≤ (U x) ^ 4 := by
    have H1 : 1 ≤ (U x) ^ 3 := one_le_pow₀ hu1
    calc
      U x = U x * 1 := by ring
      _ ≤ U x * (U x) ^ 3 := by gcongr
      _ = _ := by ring
  have hcoeff : 2800 * (H : ℝ) ^ 4 ≤ c * 𝒢        (x : ℝ) := by
    have huC' : 716800 ≤ c * (U x) ^ 4 :=
      by simpa [mul_comm] using (div_le_iff₀ hc).mp (huC.trans hu4)
    calc
      2800 * (H : ℝ) ^ 4 ≤ 2800 * (256 * (U x) ^ 4) := by gcongr
      _ = 716800 * (U x) ^ 4 := by ring
      _ ≤ (c * (U x) ^ 4) * (U x) ^ 4 := by gcongr
      _ = c * 𝒢        (x : ℝ) := by rw [← hU8]; ring
  have hmain : ((smallComposite x).card : ℝ) ≤ c * (x : ℝ) / 𝒢        (x : ℝ) := by
    refine hcombine.trans ?_
    calc
      2800 * (x : ℝ) / 𝒢        (x : ℝ) ^ 2 * (H : ℝ) ^ 4 =
          (2800 * (H : ℝ) ^ 4) * (x : ℝ) / 𝒢        (x : ℝ) ^ 2 := by ring
      _ ≤ (c * 𝒢        (x : ℝ)) * (x : ℝ) / 𝒢        (x : ℝ) ^ 2 := by gcongr
      _ = _ := by field_simp
  exact (le_div_iff₀ hlogpos).mp hmain

end OMA.CentralPrimeDensity

namespace OMA.CentralPrimeDensity

open Filter Finset OMA.S_mo_134081 OMA.CentralPrimeSieve
open scoped Topology Classical

private lemma prime_bounds (x : ℕ) (hx : 2 ^ 20 ≤ x) :
    0.6 * (x : ℝ) ≤ (x.primeCounting : ℝ) * 𝒢        (x : ℝ) ∧
      (x.primeCounting : ℝ) * 𝒢        (x : ℝ) ≤ 3 * (x : ℝ) := by
  have he : primesUpTo x = x.primesLE := by
    rw [← icc_prime_eq]
    ext p
    simp only [primesUpTo, 𝒜                , 𝒥             , 𝓗               ]
    constructor
    · rintro ⟨hp, hprime⟩
      exact ⟨⟨hprime.pos, by omega⟩, hprime⟩
    · rintro ⟨⟨_, hp⟩, hprime⟩
      exact ⟨by omega, hprime⟩
  have hlog : 0 < 𝒢        (x : ℝ) :=
    𝓜            (by exact_mod_cast (show 1 < x by omega))
  have hlo := pi_lower x hx
  have hhi := pi_upper x hx
  rw [he, 𝒿                                 ] at hlo hhi
  exact ⟨(div_le_iff₀ hlog).mp hlo, (le_div_iff₀ hlog).mp hhi⟩

private lemma sigma_limsup_lower (G : Goldbach) {b : ℝ}
    (hb : limsup (fun n => (σ n : EReal)) atTop = b) : 1 / 8 ≤ b := by
  by_contra! hb'
  have hbE : (b : EReal) < ((1 / 8 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr hb'
  have hev := eventually_lt_of_limsup_lt (hb.trans_lt hbE)
    (show IsBoundedUnder (· ≤ ·) atTop (fun n => (σ n : EReal)) from
      ⟨⊤, Eventually.of_forall fun _ => le_top⟩)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let m := max N 3
  have hlarge : ∀ᶠ x : ℕ in atTop, 9 ≤ 𝒢        (x : ℝ) :=
    (𝔚.comp                      tendsto_natCast_atTop_atTop).eventually_ge_atTop 9
  obtain ⟨x, hx, hxm, hlog, hsmall⟩ := ((eventually_ge_atTop (2 ^ 20 : ℕ)).and
    ((eventually_ge_atTop (2 * m)).and (hlarge.and (small_composite_bound G 1 zero_lt_one)))).exists
  have hsub : 𝒞          m x ⊆ x.primesLE ∪ smallComposite x := by
    intro n hn
    obtain ⟨hnm, hnx⟩ := 𝒥.mp              hn
    have hn3 : 3 ≤ n := (le_max_right _ _).trans hnm
    by_cases hp : n.Prime
    · exact 𝕞                     _ (Nat.mem_primesLE.mpr ⟨hnx, hp⟩)
    · apply 𝕝                     
      exact 𝒜.mpr                 ⟨𝒥.mpr              ⟨hn3, hnx⟩, hp,
        (EReal.coe_lt_coe_iff.mp (hN n ((le_max_left _ _).trans hnm))).le⟩
  have hcard := (𝒲                   hsub).trans (𝕦                    _ _)
  rw [𝒿                                 , 𝔢           ] at hcard
  have hxle : x ≤ 2 * (x.primeCounting + (smallComposite x).card) := by omega
  have hxR : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hxleR : (x : ℝ) ≤ 2 * ((x.primeCounting : ℝ) + ((smallComposite x).card : ℝ)) := by
    exact_mod_cast hxle
  have h9 := mul_le_mul_of_nonneg_left hlog hxR.le
  have hxlog := mul_le_mul_of_nonneg_right hxleR (show 0 ≤ 𝒢        (x : ℝ) by linarith)
  linarith [(prime_bounds x hx).2]

private noncomputable def band (ε : ℝ) (x : ℕ) (s : ℝ) : Finset ℕ :=
  haveI := Classical.decPred (fun n : ℕ => σ n ∈ Set.Ioo (s - ε) (s + ε))
  (𝒞          1 x).filter fun n => σ n ∈ Set.Ioo (s - ε) (s + ε)

private lemma mem_band {ε : ℝ} {x : ℕ} {s : ℝ} {n : ℕ} :
    n ∈ band ε x s ↔ n ∈ 𝒞          1 x ∧ σ n ∈ Set.Ioo (s - ε) (s + ε) := by
  letI := Classical.decPred (fun n : ℕ => σ n ∈ Set.Ioo (s - ε) (s + ε))
  exact 𝒜                

private lemma delta_eq (ε : ℝ) (x : ℕ) (s : ℝ) :
    δ ε x s = ((band ε x s).card : ℝ) / (x : ℝ) := rfl

private lemma prime_band {ε : ℝ} (hε : 0 < ε) (x : ℕ) :
    x.primeCounting ≤ (band ε x 0).card := by
  rw [← 𝒿                                 , ← icc_prime_eq]
  apply 𝒲                  
  intro n hn
  obtain ⟨hI, hp⟩ := 𝒜.mp                 hn
  apply mem_band.mpr
  refine ⟨hI, ?_⟩
  rw [prime_sigma hp]
  constructor <;> linarith

private lemma band_subset_small {ε : ℝ} (hε : ε < 1 / 64) (x : ℕ) :
    band ε x (1 / 32) ⊆ smallComposite x := by
  intro n hn
  obtain ⟨hI, hσ⟩ := mem_band.mp hn
  obtain ⟨hlo, hhi⟩ := 𝒥.mp              hI
  have hs : 0 < σ n := lt_trans (by linarith) hσ.1
  have hn3 : 3 ≤ n := by
    by_contra! h
    have hn12 : n = 1 ∨ n = 2 := by omega
    have hz : σ n = 0 := by
      rcases hn12 with rfl | rfl
      · simp [σ]
      · exact prime_sigma Nat.prime_two
    linarith
  exact 𝒜.mpr                 ⟨𝒥.mpr              ⟨hn3, hhi⟩,
    fun hp => (ne_of_gt hs) (prime_sigma hp), by linarith [hσ.2]⟩

private lemma density_incompatible (G : Goldbach) {b : ℝ}
    (hb : limsup (fun n => (σ n : EReal)) atTop = b)
    (hS : SymmetricDensityConjecture 0 b) (hI : IncreasingDensityConjecture 0 b) :
    False := by
  have hbl := sigma_limsup_lower G hb
  let s : ℝ := 1 / 32
  have hs : s ∈ Set.Ioo (0 : ℝ) b := ⟨by dsimp [s]; norm_num, by dsimp [s]; linarith⟩
  obtain ⟨LS, hSL, hS1⟩ := hS s hs
  obtain ⟨LI, l, hIL, hIl, hl⟩ := hI 0 s le_rfl hs.1.le (by dsimp [s]; linarith)
  have hLS : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), (1 / 2 : ℝ) ≤ LS ε :=
    hS1.eventually_const_le (by norm_num)
  have hLI : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), LI ε < 2 :=
    hIl.eventually_lt_const (by linarith)
  have hsmall : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioo (0 : ℝ) (1 / 64) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨ε, hε, hSε, hLSε, hIε, hLIε⟩ :=
    (hsmall.and (hSL.and (hLS.and (hIL.and hLI)))).exists
  have hSx := hSε.eventually_const_le (show (1 / 4 : ℝ) < LS ε by linarith)
  have hIx := hIε.eventually_lt_const hLIε
  obtain ⟨x, hx, hsmallx, hSx, hIx⟩ := ((eventually_ge_atTop (2 ^ 20 : ℕ)).and
    ((small_composite_bound G (1 / 10) (by norm_num)).and (hSx.and hIx))).exists
  have hpos : 0 < δ ε x s := by
    have hnn : 0 ≤ δ ε x s := by rw [delta_eq]; positivity
    have hne : δ ε x s ≠ 0 := by
      intro he
      rw [he, zero_div] at hSx
      norm_num at hSx
    exact lt_of_le_of_ne hnn hne.symm
  have hlog : 0 < 𝒢        (x : ℝ) :=
    𝓜            (by exact_mod_cast (show 1 < x by omega))
  have hsC : ((band ε x s).card : ℝ) ≤ ((smallComposite x).card : ℝ) :=
    by exact_mod_cast 𝒲                   (band_subset_small hε.2 x)
  have hpC : (x.primeCounting : ℝ) ≤ ((band ε x 0).card : ℝ) :=
    by exact_mod_cast prime_band hε.1 x
  have hslog := mul_le_mul_of_nonneg_right hsC hlog.le
  have hplog := mul_le_mul_of_nonneg_right hpC hlog.le
  have hxR : 0 ≤ (x : ℝ) := 𝒸               _
  have hscaled : (2 * ((band ε x s).card : ℝ)) * 𝒢        (x : ℝ) ≤
      ((band ε x 0).card : ℝ) * 𝒢        (x : ℝ) := by
    linarith [(prime_bounds x hx).1]
  have hcounts := le_of_mul_le_mul_right hscaled hlog
  have hδ : 2 * δ ε x s ≤ δ ε x 0 := by
    simp only [delta_eq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcounts hxR
  have hquot : (2 : ℝ) ≤ δ ε x 0 / δ ε x s :=
    (le_div_iff₀ hpos).mpr hδ
  exact (not_lt_of_ge hquot) hIx

end OMA.CentralPrimeDensity

open OMA.S_mo_134081 OMA.CentralPrimeDensity Filter in
theorem OMA.solution : type_of% @OMA.S_mo_134081.main := by
  intro G _ h
  obtain ⟨a, b, ha, hb, hS, hI⟩ := h
  have haE : (a : EReal) = 0 := ha.symm.trans (sigma_liminf_zero G)
  have ha0 : a = 0 := by exact_mod_cast haE
  subst a
  exact (density_incompatible G hb hS hI).elim
