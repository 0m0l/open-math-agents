import OMAStatements.S_erdos_468
import Mathlib
open Finset renaming mem_filter → 𝒜,Icc → 𝒞,mem_Icc → 𝒦,sum_congr → 𝒩,range → 𝒪,sum_le_sum_of_subset_of_nonneg → 𝒯,sum_le_sum → 𝒰,mul_sum → 𝒱,sum_filter → 𝒲,mem_product → 𝒷,card_le_card → 𝓀,sum_const → 𝓂,mem_range → 𝓆,sum_comm → 𝓉,mem_image → 𝓌,sum_nonneg → 𝓍,sum_fiberwise_of_maps_to → 𝓎,prod_pos → 𝓏,prod_congr → 𝓐,sum_mul → 𝓓,sum_image → 𝓘,sum_product → 𝓙,univ → 𝓛,mem_insert → 𝓜,disjoint_left → 𝓠,sum_add_distrib → 𝓪,sum_insert → 𝓬,mem_singleton → 𝓭,filter_subset → 𝓮,card_image_of_injOn → 𝓯,prod_le_prod → 𝓵,mem_univ → 𝓷,mem_sort → 𝓸,prod_div_distrib → 𝓹,card_range → 𝓻,Ioc → 𝓼,sum_singleton → 𝓽,prod_le_prod' → 𝓾,prod_insert → 𝔅,prod_const → 𝔎,mem_insert_of_mem → 𝔏,mem_union → 𝔑,mem_sdiff → 𝔒,prod_inv_distrib → 𝔓,sum_sub_distrib → 𝔖,mem_insert_self → 𝔗,dvd_prod_of_mem → 𝔘,card_singleton → 𝔛,mem_Ioc → 𝔤,card_filter_add_card_filter_not → 𝔥,induction_on → 𝔨,card_product → 𝔩,sum_eq_zero → 𝔭,prod_nonneg → 𝔮,prod_attach → 𝔯,sum_union → 𝔳,mem_inter → 𝔴,card_union_of_disjoint → 𝔶,card_bij → 𝔷,sum_bij → 𝔹,mem_coe → 𝔾,filter_mem_eq_inter → 𝕀,inter_eq_right → 𝕏,single_le_sum → 𝕙,sort_nodup → 𝕞,prod_union → 𝕟,sum_empty → 𝕣,prod_sum → 𝕩,Icc_self → 𝕪,mem_mul → 𝕮,mem_pi → 𝕲,Ico → 𝕾,sum_filter_add_sum_filter_not → 𝖆,sum_eq_single → 𝖇,sum_div → 𝖈,sort_empty → 𝖉,sdiff_union_inter → 𝖊,sdiff_disjoint → 𝖋,prod_union_inter → 𝖌,prod_subset → 𝖍,prod_pow → 𝖎,prod_mul_distrib → 𝖏,prod_lt_prod_of_nonempty → 𝖐,prod_le_prod_of_subset_of_one_le' → 𝖑,prod_filter_mul_prod_filter_not → 𝖒,prod_eq_zero → 𝖓,prod_empty → 𝖔,prod_dvd_prod_of_subset → 𝖕,prod_dvd_prod_of_dvd → 𝖖,pairwise_sort → 𝖗,notMem_empty → 𝖘,mul_prod_erase → 𝖙,mem_of_mem_erase → 𝖚,mem_erase → 𝖛,mem_biUnion → 𝖜,mem_Ico → 𝖝,inter_subset_right → 𝖞,filter_true → 𝖟,card_sdiff_of_subset → Ā,card_pair → ā,card_biUnion → Ă,Icc_eq_empty → ă
open List renaming pairwise_iff_getElem → 𝓢,mem_iff_getElem → 𝔀,take_of_length_le → 𝔚,mem_cons → 𝕌,mem_map → 𝕔,pairwise_lt_range → 𝕗,length_pos_of_mem → 𝕘,range → 𝕠,sum_singleton → 𝕢,pairwise_map → 𝕧,getElem_take → 𝕨,length_take → 𝕬,getElem_mem → 𝕭,sum_append → 𝕱,mem_range → 𝕹,take_nil → ĕ,take_length → Ė,take_append → ė,sum_toFinset → Ę,sum_nil → ę,range_succ_eq_map → Ě,range_succ → ě,pairwise_cons → Ĝ,pairwise_append → ĝ,mem_toFinset → Ğ,mem_of_mem_take → ğ,mem_append → Ġ,map_singleton → ġ,map_map → Ģ,map_cons → ģ,map_append → Ĥ
open Nat renaming prime_of_mem_primeFactors → 𝒥,cast_pos → 𝒬,pos_of_mem_divisors → 𝒳,mul_div_cancel' → 𝒴,dvd_of_mem_divisors → 𝒵,pow_le_pow_right → 𝒶,mem_divisors → 𝒹,cast_nonneg → 𝒻,sqrt → 𝒾,dvd_of_mem_primeFactors → 𝒿,prime_dvd_prime_iff_eq → 𝓁,le_of_dvd → 𝓃,pow_le_pow_left → 𝓅,pos_of_ne_zero → 𝓇,mul_le_mul_left → 𝓈,support_factorization → 𝓑,prod_primeFactors_of_squarefree → 𝓒,cast_prod → 𝓗,gcd_dvd_left → 𝓚,gcd_dvd_right → 𝓥,mem_primeFactors → 𝓦,exists_prime_and_dvd → 𝓧,div_mul_le_self → 𝓨,lt_succ_sqrt → 𝓩,sqrt_le → 𝓰,le_sqrt → 𝓱,div_pos → 𝓲,one_mem_divisors → 𝓳,coprime_iff_gcd_eq_one → 𝓴,eq_of_mul_eq_mul_left → 𝓶,one_le_two_pow → 𝓺,cast_ne_zero → 𝓿,mul_le_mul_right → 𝔁,div_le_div_right → 𝔂,factorization_le_iff_dvd → 𝔄,cast_sub → 𝔇,cast_pow → 𝔈,mul_le_mul → 𝔊,div_mul_cancel → 𝔍,sub_pos_of_lt → 𝔐,mul_dvd_mul_iff_left → 𝔔,le_induction → 𝔙,cast_mul → 𝔜,le_mul_of_pos_left → 𝔞,two_pow_pos → 𝔟,lcm_ne_zero → 𝔡,div_le_self → 𝔢,div_add_mod → 𝔣,pos_of_dvd_of_pos → 𝔦,mul_pos → 𝔪,dvd_gcd → 𝔫,primeFactors_mul → 𝔬,pow_log_le_self → 𝔰,squarefree_iff_prime_squarefree → 𝔱,sub_add_cancel → 𝔲,cast_add → 𝔵,totient_pos → 𝕁,mul_dvd_mul → 𝕂,gcd_mul_lcm → 𝕃,eq_of_mul_eq_mul_right → 𝕆,prime_two → 𝕍,lt_pow_succ_log_self → 𝕎,mul_div_cancel_left → 𝕕,gcd_pos_of_pos_left → 𝕖,cast_one → 𝕚,pow_lt_pow_right → 𝕜,gcd_ne_zero_left → 𝕝,lt_two_pow_self → 𝕡,squarefree_mul → 𝕥,eq_zero_or_pos → 𝕦,card_divisors → 𝕫,divisors_mul → 𝕯,centralBinom → 𝕰,totient_mul → 𝕳,pow_dvd_pow → 𝕴,ordProj_dvd → 𝕵,lcm_dvd_iff → 𝕶,gcd_le_left → 𝕷,gcd_eq_left → 𝕸,mul_div_le → 𝕻,dvd_prime → 𝕽,le_succ → 𝕿,sub_le → 𝖀,mod_lt → 𝖁
open Nat.Coprime renaming gcd_mul_right_cancel → 𝔧,pow_left → 𝕄,symm → 𝖂
open Real renaming log → 𝒢,sqrt → 𝒸,log_le_log → 𝒽,exp → 𝓊,log_pow → 𝓋,log_le_sub_one_of_pos → 𝓔,log_pos → 𝓣,log_two_gt_d9 → 𝓫,log_nonneg → 𝔃,log_two_lt_d9 → 𝔉,exp_le_exp → 𝔸,sqrt_pos → 𝕊,log_mul → 𝕒,log_div → 𝕓,add_one_le_exp → 𝕛,log_prod → 𝕺,exp_add → 𝕼,sqrt_sq → ċ,sqrt_one → Č,sqrt_lt_sqrt → č,sqrt_eq_rpow → Ď,rpow_def_of_pos → ď,one_le_sqrt → Đ,mul_self_sqrt → đ,le_sqrt → Ē,exp_sum → ē,exp_nat_mul → Ĕ
open Set renaming InjOn → 𝕐
open ZMod renaming natCast_eq_zero_iff → 𝓖,natCast_self → 𝕤,val_lt → ą,val_eq_zero → Ć,natCast_zmod_val → ć,natCast_eq_natCast_iff' → Ĉ,isUnit_iff_coprime → ĉ,chineseRemainder → Ċ


-- Credit: @jsnider3

namespace OMAerdos468

open Filter Finset BigOperators
open scoped Topology Classical

def IsSumOfSmallestDivisors (n m : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ n = ((m.divisors.sort (· ≤ ·)).take k).sum

noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | IsSumOfSmallestDivisors n m}

lemma sum_inv_sq_le_two_sub (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ 𝒞          1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (M : ℝ) := by
  induction M, hM using 𝔙                with
  | base =>
    simp; norm_num
  | succ m hm ih =>
    have hIcc : 𝒞          1 (m + 1) = insert (m + 1) (𝒞          1 m) := by
      ext x; simp only [𝒦             , 𝓜                ]; omega
    have hnot : m + 1 ∉ 𝒞          1 m := by simp
    rw [hIcc, 𝓬                 hnot]
    have hm_pos : (0 : ℝ) < (m : ℝ) := 𝒬.mpr            (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := 𝒬.mpr            (by omega)
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
      rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne']
      rw [div_le_div_iff₀ (sq_pos_of_pos hm1_pos) (mul_pos hm_pos hm1_pos)]
      push_cast
      nlinarith
    linarith

lemma sum_inv_sq_le_two (M : ℕ) :
    ∑ k ∈ 𝒞          1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  rcases 𝕦                  M with rfl | hM
  · simp
  · have h := sum_inv_sq_le_two_sub M hM
    have hpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith

lemma sum_inv_sq_from_le (u M : ℕ) (hu : 1 ≤ u) :
    ∑ v ∈ 𝒞          u M, (1 : ℝ) / (v : ℝ) ^ 2 ≤ 2 / (u : ℝ) := by
  by_cases hle : u ≤ M
  · have hsub : ∀ n, u ≤ n →
        ∑ v ∈ 𝒞          u n, (1 : ℝ) / (v : ℝ) ^ 2 ≤ 2 / (u : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using 𝔙                with
      | base =>
        simp only [𝕪              , 𝓽                   ]
        have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
        have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
        rw [show 2 / (u : ℝ) - 1 / (u : ℝ) = 1 / (u : ℝ) by ring]
        exact div_le_div_of_nonneg_left zero_le_one hu_pos (by nlinarith)
      | succ m hm ih =>
        have hIcc : 𝒞          u (m + 1) = insert (m + 1) (𝒞          u m) := by
          ext x; simp only [𝒦             , 𝓜                ]; omega
        have hnot : m + 1 ∉ 𝒞          u m := by simp
        rw [hIcc, 𝓬                 hnot]
        have hm_pos : (0 : ℝ) < (m : ℝ) := 𝒬.mpr            (by omega)
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := 𝒬.mpr            (by omega)
        have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne']
          rw [div_le_div_iff₀ (sq_pos_of_pos hm1_pos) (mul_pos hm_pos hm1_pos)]
          push_cast; nlinarith
        linarith
    have h := hsub M hle
    have hpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith
  · have hempty : 𝒞          u M = ∅ := ă                   hle
    rw [hempty, 𝕣               ]
    positivity

lemma double_sum_max_lcm_le (M : ℕ) :
    ∑ a ∈ 𝒞          1 M, ∑ b ∈ 𝒞          1 M,
      (1 : ℝ) / ((max a b : ℕ) * (Nat.lcm a b : ℝ)) ≤ 16 := by
  have hsym : ∑ a ∈ 𝒞          1 M, ∑ b ∈ 𝒞          1 M,
      (1 : ℝ) / ((max a b : ℕ) * (Nat.lcm a b : ℝ)) ≤
      2 * ∑ a ∈ 𝒞          1 M, ∑ b ∈ 𝒞          a M,
        (1 : ℝ) / ((b : ℝ) * (Nat.lcm a b : ℝ)) := by
    have h1 : ∑ a ∈ 𝒞          1 M, ∑ b ∈ 𝒞          1 M,
        (1 : ℝ) / ((max a b : ℕ) * (Nat.lcm a b : ℝ)) ≤
        ∑ a ∈ 𝒞          1 M, ∑ b ∈ 𝒞          1 M,
          ((if a ≤ b then (1 : ℝ) / ((b : ℝ) * (Nat.lcm a b : ℝ)) else 0) +
           (if b ≤ a then (1 : ℝ) / ((a : ℝ) * (Nat.lcm a b : ℝ)) else 0)) := by
      apply 𝒰                ; intro a _
      apply 𝒰                ; intro b _
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab, if_pos hab]
        have hnn : (0 : ℝ) ≤ if b ≤ a then 1 / ((a : ℝ) * (Nat.lcm a b : ℝ)) else 0 := by
          split_ifs <;> positivity
        linarith
      · rw [max_eq_left hba, if_pos hba]
        have hnn : (0 : ℝ) ≤ if a ≤ b then 1 / ((b : ℝ) * (Nat.lcm a b : ℝ)) else 0 := by
          split_ifs <;> positivity
        linarith
    calc ∑ a ∈ 𝒞          1 M, ∑ b ∈ 𝒞          1 M,
          (1 : ℝ) / ((max a b : ℕ) * (Nat.lcm a b : ℝ))
      _ ≤ ∑ a ∈ 𝒞          1 M, ∑ b ∈ 𝒞          1 M,
            ((if a ≤ b then (1 : ℝ) / ((b : ℝ) * (Nat.lcm a b : ℝ)) else 0) +
             (if b ≤ a then (1 : ℝ) / ((a : ℝ) * (Nat.lcm a b : ℝ)) else 0)) := h1
      _ = (∑ a ∈ 𝒞          1 M, ∑ b ∈ 𝒞          1 M,
            if a ≤ b then (1 : ℝ) / ((b : ℝ) * (Nat.lcm a b : ℝ)) else 0) +
          (∑ a ∈ 𝒞          1 M, ∑ b ∈ 𝒞          1 M,
            if b ≤ a then (1 : ℝ) / ((a : ℝ) * (Nat.lcm a b : ℝ)) else 0) := by
          simp_rw [𝓪                     ]
      _ = 2 * ∑ a ∈ 𝒞          1 M, ∑ b ∈ 𝒞          a M,
            (1 : ℝ) / ((b : ℝ) * (Nat.lcm a b : ℝ)) := by
          have hA : ∑ a ∈ 𝒞          1 M, ∑ b ∈ 𝒞          1 M,
              (if a ≤ b then (1 : ℝ) / ((b : ℝ) * (Nat.lcm a b : ℝ)) else 0) =
              ∑ a ∈ 𝒞          1 M, ∑ b ∈ 𝒞          a M,
                (1 : ℝ) / ((b : ℝ) * (Nat.lcm a b : ℝ)) := by
            apply 𝒩                rfl; intro a ha
            rw [𝒦             ] at ha
            rw [← 𝒲                ]
            congr 1; ext b; simp only [𝒜                , 𝒦             ]; omega
          have hB : ∑ a ∈ 𝒞          1 M, ∑ b ∈ 𝒞          1 M,
              (if b ≤ a then (1 : ℝ) / ((a : ℝ) * (Nat.lcm a b : ℝ)) else 0) =
              ∑ b ∈ 𝒞          1 M, ∑ a ∈ 𝒞          b M,
                (1 : ℝ) / ((a : ℝ) * (Nat.lcm b a : ℝ)) := by
            rw [𝓉              ]
            apply 𝒩                rfl; intro b hb
            rw [𝒦             ] at hb
            rw [← 𝒲                ]
            apply 𝒩               
            · ext a; simp only [𝒜                , 𝒦             ]; omega
            · intro a _; rw [Nat.lcm_comm]
          rw [hA, hB]; ring
  let S := (𝒞          1 M ×ˢ 𝒞          1 M).filter (fun p => p.1 ≤ p.2)
  let T := ((𝒞          1 M ×ˢ 𝒞          1 M) ×ˢ 𝒞          1 M).filter
      (fun q => q.1.2 ≤ q.2)
  have hS_eq : ∑ a ∈ 𝒞          1 M, ∑ b ∈ 𝒞          a M,
      (1 : ℝ) / ((b : ℝ) * (Nat.lcm a b : ℝ)) =
      ∑ p ∈ S, (1 : ℝ) / ((p.2 : ℝ) * (Nat.lcm p.1 p.2 : ℝ)) := by
    rw [𝒲                , 𝓙                 ]
    apply 𝒩                rfl; intro a ha
    rw [𝒦             ] at ha
    rw [← 𝒲                ]
    congr 1; ext b; simp only [𝒜                , 𝒦             ]; omega
  let φ : ℕ × ℕ → (ℕ × ℕ) × ℕ := fun p =>
    ((Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2), p.2 / Nat.gcd p.1 p.2)
  have hφ_mem : ∀ p ∈ S, φ p ∈ T := by
    intro p hp
    simp only [S, 𝒜                , 𝒷                 , 𝒦             ] at hp
    rcases hp with ⟨⟨⟨ha1, haM⟩, ⟨hb1, hbM⟩⟩, hab⟩
    have hg_pos : 0 < Nat.gcd p.1 p.2 := 𝕖                       p.2 (by omega)
    have hg_le : Nat.gcd p.1 p.2 ≤ M := le_trans (𝕷               p.2 (by omega)) haM
    have hu1 : 1 ≤ p.1 / Nat.gcd p.1 p.2 := 𝓲           (𝕷               p.2 (by omega)) hg_pos
    have huM : p.1 / Nat.gcd p.1 p.2 ≤ M := le_trans (𝔢               _ _) haM
    have hv1 : 1 ≤ p.2 / Nat.gcd p.1 p.2 := 𝓲           (Nat.gcd_le_right p.1 (by omega)) hg_pos
    have hvM : p.2 / Nat.gcd p.1 p.2 ≤ M := le_trans (𝔢               _ _) hbM
    have huv : p.1 / Nat.gcd p.1 p.2 ≤ p.2 / Nat.gcd p.1 p.2 := 𝔂                    hab
    simp only [T, φ, 𝒜                , 𝒷                 , 𝒦             ]
    exact ⟨⟨⟨⟨by omega, hg_le⟩, ⟨hu1, huM⟩⟩, ⟨hv1, hvM⟩⟩, huv⟩
  have hφ_inj : ∀ p1 ∈ S, ∀ p2 ∈ S, φ p1 = φ p2 → p1 = p2 := by
    intro p1 _ p2 _ heq
    simp only [φ, Prod.mk.injEq] at heq
    rcases heq with ⟨⟨hg, hu⟩, hv⟩
    have h1a : p1.1 = Nat.gcd p1.1 p1.2 * (p1.1 / Nat.gcd p1.1 p1.2) :=
      (𝒴                   (𝓚                p1.1 p1.2)).symm
    have h2a : p2.1 = Nat.gcd p2.1 p2.2 * (p2.1 / Nat.gcd p2.1 p2.2) :=
      (𝒴                   (𝓚                p2.1 p2.2)).symm
    have h1b : p1.2 = Nat.gcd p1.1 p1.2 * (p1.2 / Nat.gcd p1.1 p1.2) :=
      (𝒴                   (𝓥                 p1.1 p1.2)).symm
    have h2b : p2.2 = Nat.gcd p2.1 p2.2 * (p2.2 / Nat.gcd p2.1 p2.2) :=
      (𝒴                   (𝓥                 p2.1 p2.2)).symm
    ext
    · rw [h1a, h2a, hu, hg]
    · rw [h1b, h2b, hv, hg]
  have hφ_val : ∀ p ∈ S,
      (1 : ℝ) / ((p.2 : ℝ) * (Nat.lcm p.1 p.2 : ℝ)) =
      (1 : ℝ) / (((φ p).1.1 : ℝ) ^ 2 * ((φ p).1.2 : ℝ) * ((φ p).2 : ℝ) ^ 2) := by
    intro p hp
    simp only [S, 𝒜                , 𝒷                 , 𝒦             ] at hp
    set g := Nat.gcd p.1 p.2
    set u := p.1 / g
    set v := p.2 / g
    have hg_pos : 0 < g := 𝕖                       p.2 (by omega)
    have ha : p.1 = g * u := (𝒴                   (𝓚                p.1 p.2)).symm
    have hb : p.2 = g * v := (𝒴                   (𝓥                 p.1 p.2)).symm
    have hlcm : Nat.lcm p.1 p.2 = g * u * v := by
      have hmul := 𝕃               p.1 p.2
      have h1 : g * Nat.lcm p.1 p.2 = g * (g * u * v) := by
        calc g * Nat.lcm p.1 p.2 = p.1 * p.2 := hmul
          _ = (g * u) * (g * v) := by rw [← ha, ← hb]
          _ = g * (g * u * v) := by ring
      exact 𝓶                         hg_pos h1
    change (1 : ℝ) / ((p.2 : ℝ) * (Nat.lcm p.1 p.2 : ℝ)) =
      (1 : ℝ) / ((g : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) ^ 2)
    rw [hlcm, hb]; push_cast; ring
  have hT_le : ∑ p ∈ S, (1 : ℝ) / ((p.2 : ℝ) * (Nat.lcm p.1 p.2 : ℝ)) ≤
      ∑ q ∈ T, (1 : ℝ) / ((q.1.1 : ℝ) ^ 2 * (q.1.2 : ℝ) * (q.2 : ℝ) ^ 2) := by
    let F : (ℕ × ℕ) × ℕ → ℝ := fun q => (1 : ℝ) / ((q.1.1 : ℝ) ^ 2 * (q.1.2 : ℝ) * (q.2 : ℝ) ^ 2)
    calc ∑ p ∈ S, (1 : ℝ) / ((p.2 : ℝ) * (Nat.lcm p.1 p.2 : ℝ))
      _ = ∑ p ∈ S, F (φ p) := 𝒩                rfl hφ_val
      _ = ∑ q ∈ S.image φ, F q := (𝓘                (f := F) hφ_inj).symm
      _ ≤ ∑ q ∈ T, F q := by
          apply 𝒯                                    
          · intro q hq
            rcases 𝓌.mp                hq with ⟨p, hp, rfl⟩
            exact hφ_mem p hp
          · intro q _ _; dsimp only [F]; positivity
  have hT_bound : ∑ q ∈ T, (1 : ℝ) / ((q.1.1 : ℝ) ^ 2 * (q.1.2 : ℝ) * (q.2 : ℝ) ^ 2) ≤ 8 := by
    have hT_eq : ∑ q ∈ T, (1 : ℝ) / ((q.1.1 : ℝ) ^ 2 * (q.1.2 : ℝ) * (q.2 : ℝ) ^ 2) =
        (∑ g ∈ 𝒞          1 M, (1 : ℝ) / (g : ℝ) ^ 2) *
        (∑ u ∈ 𝒞          1 M, (1 : ℝ) / (u : ℝ) *
          ∑ v ∈ 𝒞          u M, (1 : ℝ) / (v : ℝ) ^ 2) := by
      simp only [T, 𝒲                , 𝓙                 ]
      rw [𝓓             ]
      apply 𝒩                rfl; intro g _
      rw [𝒱             ]
      apply 𝒩                rfl; intro u hu
      rw [𝒦             ] at hu
      rw [← 𝒲                ]
      have hfilt : (𝒞          1 M).filter (fun v => u ≤ v) = 𝒞          u M := by
        ext v; simp only [𝒜                , 𝒦             ]; omega
      rw [hfilt, 𝒱             , 𝒱             ]
      apply 𝒩                rfl; intro v _; ring
    rw [hT_eq]
    have hg2 : ∑ g ∈ 𝒞          1 M, (1 : ℝ) / (g : ℝ) ^ 2 ≤ 2 := sum_inv_sq_le_two M
    have huv4 : ∑ u ∈ 𝒞          1 M, (1 : ℝ) / (u : ℝ) *
        ∑ v ∈ 𝒞          u M, (1 : ℝ) / (v : ℝ) ^ 2 ≤ 4 := by
      calc ∑ u ∈ 𝒞          1 M, (1 : ℝ) / (u : ℝ) *
            ∑ v ∈ 𝒞          u M, (1 : ℝ) / (v : ℝ) ^ 2
        _ ≤ ∑ u ∈ 𝒞          1 M, (1 : ℝ) / (u : ℝ) * (2 / (u : ℝ)) := by
            apply 𝒰                ; intro u hu
            rw [𝒦             ] at hu
            exact mul_le_mul_of_nonneg_left (sum_inv_sq_from_le u M hu.1) (by positivity)
        _ = 2 * ∑ u ∈ 𝒞          1 M, (1 : ℝ) / (u : ℝ) ^ 2 := by
            rw [𝒱             ]; apply 𝒩                rfl; intro u _; ring
        _ ≤ 2 * 2 := by linarith [sum_inv_sq_le_two M]
        _ = 4 := by norm_num
    have hnn1 : 0 ≤ ∑ g ∈ 𝒞          1 M, (1 : ℝ) / (g : ℝ) ^ 2 :=
      𝓍                 (fun _ _ => by positivity)
    have hnn2 : 0 ≤ ∑ u ∈ 𝒞          1 M, (1 : ℝ) / (u : ℝ) *
        ∑ v ∈ 𝒞          u M, (1 : ℝ) / (v : ℝ) ^ 2 :=
      𝓍                 (fun _ _ => mul_nonneg (by positivity)
        (𝓍                 (fun _ _ => by positivity)))
    nlinarith
  linarith [hsym, hS_eq, hT_le, hT_bound]

lemma harmonic_lower_bound (Y : ℕ) (hY : 1 ≤ Y) :
    𝒢        (Y : ℝ) ≤ ∑ k ∈ 𝒞          1 Y, (1 : ℝ) / (k : ℝ) := by
  have hstrong : 𝒢        ((Y + 1 : ℕ) : ℝ) ≤ ∑ k ∈ 𝒞          1 Y, (1 : ℝ) / (k : ℝ) := by
    induction Y, hY using 𝔙                with
    | base =>
      simp only [𝕪              , 𝓽                   , 𝕚           , div_one]
      have h := 𝓔                          (show (0 : ℝ) < (2 : ℝ) by norm_num)
      norm_num at h ⊢; linarith
    | succ m hm ih =>
      have hIcc : 𝒞          1 (m + 1) = insert (m + 1) (𝒞          1 m) := by
        ext x; simp only [𝒦             , 𝓜                ]; omega
      have hnot : m + 1 ∉ 𝒞          1 m := by simp
      rw [hIcc, 𝓬                 hnot]
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := 𝒬.mpr            (by omega)
      have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := 𝒬.mpr            (by omega)
      have hstep : 𝒢        ((m + 2 : ℕ) : ℝ) - 𝒢        ((m + 1 : ℕ) : ℝ) ≤
          1 / ((m + 1 : ℕ) : ℝ) := by
        rw [← 𝕓            hm2.ne' hm1.ne']
        have h := 𝓔                          (div_pos hm2 hm1)
        have heq : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
          field_simp; push_cast; ring
        linarith
      linarith
  have hle : 𝒢        (Y : ℝ) ≤ 𝒢        ((Y + 1 : ℕ) : ℝ) := by
    apply 𝒽               (𝒬.mpr            (by omega))
    exact_mod_cast 𝕿           Y
  linarith

lemma harmonic_upper_bound (z : ℕ) (hz : 1 ≤ z) :
    ∑ k ∈ 𝒞          1 z, (1 : ℝ) / (k : ℝ) ≤ 𝒢        (z : ℝ) + 1 := by
  induction z, hz using 𝔙                with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc : 𝒞          1 (m + 1) = insert (m + 1) (𝒞          1 m) := by
      ext x; simp only [𝒦             , 𝓜                ]; omega
    have hnot : m + 1 ∉ 𝒞          1 m := by simp
    rw [hIcc, 𝓬                 hnot]
    have hm_pos : (0 : ℝ) < (m : ℝ) := 𝒬.mpr            (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := 𝒬.mpr            (by omega)
    have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ 𝒢        ((m + 1 : ℕ) : ℝ) - 𝒢        (m : ℝ) := by
      have h := 𝓔                          (div_pos hm_pos hm1_pos)
      rw [𝕓            hm_pos.ne' hm1_pos.ne'] at h
      have heq : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        field_simp; push_cast; ring
      linarith
    linarith

lemma cauchy_schwarz_finset {α : Type*} (s : Finset α) (g : α → ℝ) :
    (∑ x ∈ s, g x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (g x) ^ 2 := by
  have h0 : (0 : ℝ) ≤ ∑ x ∈ s, ∑ y ∈ s, (g x - g y) ^ 2 :=
    𝓍                 fun _ _ => 𝓍                 fun _ _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (g x - g y) ^ 2 =
      2 * (s.card : ℝ) * ∑ x ∈ s, (g x) ^ 2 - 2 * (∑ x ∈ s, g x) ^ 2 := by
    have h1 : ∀ x, ∑ y ∈ s, (g x - g y) ^ 2 =
        (s.card : ℝ) * (g x) ^ 2 - 2 * g x * (∑ y ∈ s, g y) + ∑ y ∈ s, (g y) ^ 2 := by
      intro x
      calc ∑ y ∈ s, (g x - g y) ^ 2
        _ = ∑ y ∈ s, ((g x) ^ 2 - 2 * g x * g y + (g y) ^ 2) := by
            apply 𝒩                rfl; intro y _; ring
        _ = (∑ _y ∈ s, (g x) ^ 2) - (∑ y ∈ s, 2 * g x * g y) + ∑ y ∈ s, (g y) ^ 2 := by
            rw [𝓪                     , 𝔖                     ]
        _ = (s.card : ℝ) * (g x) ^ 2 - 2 * g x * (∑ y ∈ s, g y) + ∑ y ∈ s, (g y) ^ 2 := by
            rw [𝓂               , nsmul_eq_mul, ← 𝒱             ]
    simp_rw [h1]
    rw [𝓪                     , 𝔖                     , ← 𝒱             ,
        𝓂               , nsmul_eq_mul]
    have h2 : ∑ x ∈ s, 2 * g x * ∑ y ∈ s, g y = 2 * (∑ x ∈ s, g x) ^ 2 := by
      rw [← 𝓓             , ← 𝒱             ]; ring
    rw [h2]; ring
  linarith

lemma card_multiples_Icc_le (M L : ℕ) (hL : 1 ≤ L) :
    (((𝒞          1 M).filter (fun m => L ∣ m)).card : ℝ) ≤ (M : ℝ) / (L : ℝ) := by
  have hle : ((𝒞          1 M).filter (fun m => L ∣ m)).card ≤ M / L := by
    have hinj : 𝕐         (fun m => m / L)
        (((𝒞          1 M).filter (fun m => L ∣ m) : Finset ℕ) : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      simp only [𝔾             , 𝒜                ] at ha hb
      calc a = L * (a / L) := (𝒴                   ha.2).symm
        _ = L * (b / L) := by rw [hab]
        _ = b := 𝒴                   hb.2
    have hsub : ((𝒞          1 M).filter (fun m => L ∣ m)).image (fun m => m / L) ⊆
        𝒞          1 (M / L) := by
      intro k hk
      rcases 𝓌.mp                hk with ⟨m, hm, rfl⟩
      simp only [𝒜                , 𝒦             ] at hm
      rw [𝒦             ]
      exact ⟨𝓲           (𝓃             (by omega) hm.2) (by omega), 𝔂                    hm.1.2⟩
    calc ((𝒞          1 M).filter (fun m => L ∣ m)).card
      _ = (((𝒞          1 M).filter (fun m => L ∣ m)).image (fun m => m / L)).card :=
          (𝓯                          hinj).symm
      _ ≤ (𝒞          1 (M / L)).card := 𝓀                   hsub
      _ = M / L := by simp
  have hcast : (((𝒞          1 M).filter (fun m => L ∣ m)).card : ℝ) ≤ ((M / L : ℕ) : ℝ) := by
    exact_mod_cast hle
  have hdiv : ((M / L : ℕ) : ℝ) ≤ (M : ℝ) / (L : ℝ) := by
    rw [le_div_iff₀ (𝒬.mpr            (by omega))]
    exact_mod_cast 𝓨                   M L
  linarith

lemma eq_prod_primeFactors_pow {n : ℕ} (hn : n ≠ 0) :
    n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
  have h := Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← h]
  change ∏ p ∈ n.factorization.support, p ^ (n.factorization p) = _
  rw [𝓑                        ]

lemma rad_dvd_self {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, p) ∣ n := by
  conv_rhs => rw [eq_prod_primeFactors_pow hn]
  apply 𝖖                          
  intro q hq
  have h1 : 1 ≤ n.factorization q :=
    𝓇                  (Finsupp.mem_support_iff.mp (𝓑                         n ▸ hq))
  exact dvd_pow_self q (by omega)

lemma rad_squarefree (n : ℕ) : Squarefree (∏ p ∈ n.primeFactors, p) := by
  rw [𝔱                                  ]
  intro p hp hpp
  rcases (hp.prime.dvd_finsetProd_iff _).mp (dvd_trans (dvd_mul_left p p) hpp) with ⟨q, hq, hpq⟩
  have hpeq : p = q := (𝓁                          hp (𝒥                             hq)).mp hpq
  subst hpeq
  have hsplit : (∏ x ∈ n.primeFactors, x) = p * ∏ x ∈ n.primeFactors.erase p, x :=
    (𝖙                     n.primeFactors id hq).symm
  rw [hsplit] at hpp
  have hprest : p ∣ ∏ x ∈ n.primeFactors.erase p, x := (𝔔                        hp.pos).mp hpp
  rcases (hp.prime.dvd_finsetProd_iff _).mp hprest with ⟨q2, hq2, hpq2⟩
  have := (𝓁                          hp
    (𝒥                             (𝖚                       hq2))).mp hpq2
  exact (𝖛.mp                hq2).1 this.symm

lemma rad_primeFactors_eq (n : ℕ) :
    (∏ q ∈ n.primeFactors, q).primeFactors = n.primeFactors := by
  ext p
  have hne : (∏ q ∈ n.primeFactors, q) ≠ 0 :=
    (𝓏               fun q hq => (𝒥                             hq).pos).ne'
  rw [𝓦                   ]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    rcases (hp.prime.dvd_finsetProd_iff _).mp hdvd with ⟨q, hq, hpq⟩
    exact ((𝓁                          hp (𝒥                             hq)).mp hpq) ▸ hq
  · intro hp
    exact ⟨𝒥                             hp, 𝔘                      _ hp, hne⟩

lemma rad_divisors_eq {n : ℕ} (hn : n ≠ 0) :
    (∏ q ∈ n.primeFactors, q).divisors = n.divisors.filter Squarefree := by
  ext d
  have hne : (∏ q ∈ n.primeFactors, q) ≠ 0 :=
    (𝓏               fun q hq => (𝒥                             hq).pos).ne'
  simp only [𝒹               , 𝒜                , hn, hne, ne_eq, not_false_eq_true, and_true]
  constructor
  · intro hd
    exact ⟨dvd_trans hd (rad_dvd_self hn), (rad_squarefree n).squarefree_of_dvd hd⟩
  · rintro ⟨hdn, hdsq⟩
    rw [← 𝓒                                   hdsq]
    apply 𝖕                             
    intro p hp
    exact 𝓦.mpr                    ⟨𝒥                             hp,
      dvd_trans (𝒿                           hp) hdn, hn⟩

def Representable (n : ℕ) : Prop :=
  ∃ m : ℕ, IsSumOfSmallestDivisors n m

lemma pairwise_lt_of_sort (s : Finset ℕ) : (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := 𝖗                    s (· ≤ ·)
  have hnd := 𝕞                 s (· ≤ ·)
  exact (𝓢.mpr                         fun i j hi hj hij => by
    have h1 := 𝓢.mp                         hle i j hi hj hij
    have h2 := 𝓢.mp                         hnd i j hi hj hij
    omega)

lemma sum_take_at (m k' : ℕ) (hk'_pos : 1 ≤ k')
    (hk'_le : k' ≤ (m.divisors.sort (· ≤ ·)).length) :
    let L := m.divisors.sort (· ≤ ·)
    let d0 := L[k' - 1]'(by dsimp [L]; omega)
    (L.take k').sum = ∑ d ∈ m.divisors.filter (fun d => d ≤ d0), d := by
  set L := m.divisors.sort (· ≤ ·)
  have hL_lt : L.Pairwise (· < ·) := pairwise_lt_of_sort m.divisors
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ m.divisors := fun x => 𝓸               (· ≤ ·)
  set d0 := L[k' - 1]'(by omega)
  have htake_nd : (L.take k').Nodup := (𝕞                 m.divisors (· ≤ ·)).take
  have htoFinset : (L.take k').toFinset = m.divisors.filter (fun d => d ≤ d0) := by
    ext x
    rw [Ğ                , 𝒜                ]
    constructor
    · intro hx
      have hxL : x ∈ L := ğ                    hx
      refine ⟨(hL_mem x).mp hxL, ?_⟩
      rw [𝔀                   ] at hx
      rcases hx with ⟨i, hi, rfl⟩
      rw [𝕬               , min_eq_left hk'_le] at hi
      rw [𝕨                ]
      by_cases hieq : i = k' - 1
      · subst hieq; exact le_rfl
      · exact le_of_lt (𝓢.mp                         hL_lt i (k' - 1) (by omega) (by omega) (by omega))
    · rintro ⟨hxd, hxle⟩
      have hxL : x ∈ L := (hL_mem x).mpr hxd
      rw [𝔀                   ] at hxL
      rcases hxL with ⟨i, hi, rfl⟩
      have hik : i < k' := by
        by_contra hge
        have hlt := 𝓢.mp                         hL_lt (k' - 1) i (by omega) hi (by omega)
        change d0 < L[i] at hlt
        omega
      rw [𝔀                   ]
      exact ⟨i, by rw [𝕬               , min_eq_left hk'_le]; exact hik, by rw [𝕨                ]⟩
  change (L.take k').sum = ∑ d ∈ m.divisors.filter (fun d => d ≤ d0), d
  rw [← htoFinset, Ę                 _ htake_nd]
  simp

-- Removing the divisor one shifts the represented sum by one.
lemma shift_rep (N m : ℕ) (hN : 0 < N) :
    OMA.S_erdos_468.InD m N ↔ IsSumOfSmallestDivisors (N + 1) m := by
  let L := m.divisors.sort (· ≤ ·)
  have split (d : ℕ) (hd : d ∈ m.divisors) :
      ∑ x ∈ m.divisors.filter (fun x => x ≤ d), x =
        (∑ x ∈ m.divisors.filter (fun x => 1 < x ∧ x ≤ d), x) + 1 := by
    have hm := (𝒹.mp                hd).2
    have hdpos := 𝒳                       hd
    have heq : m.divisors.filter (fun x => x ≤ d) =
        insert 1 (m.divisors.filter (fun x => 1 < x ∧ x ≤ d)) := by
      ext x
      simp only [𝒜                , 𝓜                ]
      constructor
      · rintro ⟨hx, hle⟩
        have := 𝒳                       hx
        by_cases hx1 : x = 1
        · exact Or.inl hx1
        · exact Or.inr ⟨hx, by omega, hle⟩
      · rintro (rfl | ⟨hx, _, hle⟩)
        · exact ⟨𝓳.mpr                    hm, hdpos⟩
        · exact ⟨hx, hle⟩
    rw [heq, 𝓬                 (by simp)]
    omega
  constructor
  · rintro ⟨d, hd, _, hsum⟩
    have hdL : d ∈ L := (𝓸               (· ≤ ·)).mpr hd
    obtain ⟨i, hi, heq⟩ := 𝔀.mp                    hdL
    refine ⟨i + 1, by omega, ?_⟩
    have h := sum_take_at m (i + 1) (by omega) (by change i + 1 ≤ L.length; omega)
    change (L.take (i+1)).sum = ∑ x ∈ m.divisors.filter (fun x => x ≤ L[i]), x at h
    rw [heq, split d hd, ← hsum] at h
    exact h.symm
  · rintro ⟨k, hk, hsum⟩
    have hm : m ≠ 0 := by
      rintro rfl
      simp at hsum
    have hlen : 0 < L.length := 𝕘                     
      ((𝓸               (· ≤ ·)).mpr (𝓳.mpr                    hm) : 1 ∈ L)
    let j := min k L.length
    have hj : 1 ≤ j := le_min hk hlen
    have hj' : j ≤ L.length := min_le_right _ _
    let d := L[j - 1]'(by omega)
    have hd : d ∈ m.divisors := (𝓸               (· ≤ ·)).mp (𝕭                _)
    have ht : L.take k = L.take j := by
      by_cases h : k ≤ L.length
      · simp [j, min_eq_left h]
      · simp [j, min_eq_right (le_of_not_ge h), 𝔚                      (le_of_not_ge h)]
    change N + 1 = (L.take k).sum at hsum
    rw [ht] at hsum
    have hs := sum_take_at m j hj hj'
    change (L.take j).sum = ∑ x ∈ m.divisors.filter (fun x => x ≤ d), x at hs
    rw [split d hd] at hs
    have he : N = ∑ x ∈ m.divisors.filter (fun x => 1 < x ∧ x ≤ d), x := by omega
    refine ⟨d, hd, ?_, he⟩
    by_contra! h
    have hnil : m.divisors.filter (fun x => 1 < x ∧ x ≤ d) = ∅ := by
      ext x
      simp only [𝒜                , 𝖘                  , iff_false]
      omega
    simp [hnil] at he
    omega

lemma shift_f (N : ℕ) (hN : 0 < N) : OMA.S_erdos_468.f N = f (N + 1) := by
  unfold OMA.S_erdos_468.f f
  congr 1
  ext m
  exact shift_rep N m hN

lemma exists_divisor_cutoff {n m : ℕ} (hn : 1 ≤ n) (hrep : IsSumOfSmallestDivisors n m) :
    1 ≤ m ∧ ∃ c ∈ m.divisors,
      (n : ℝ) = (m : ℝ) * ∑ a ∈ m.divisors.filter (fun a => c ≤ a), (1 : ℝ) / (a : ℝ) := by
  rcases hrep with ⟨k, hk, hsum⟩
  have hm0 : m ≠ 0 := by
    intro h0; subst h0
    simp only [Nat.divisors_zero, 𝖉                , ĕ            , ę           ] at hsum
    omega
  refine ⟨𝓇                  hm0, ?_⟩
  set L := m.divisors.sort (· ≤ ·)
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ m.divisors := fun x => 𝓸               (· ≤ ·)
  have h1_mem : 1 ∈ L := (hL_mem 1).mpr (𝓳.mpr                    hm0)
  have hL_pos : 0 < L.length := 𝕘                      h1_mem
  set k' := min k L.length
  have hk'_pos : 1 ≤ k' := le_min hk hL_pos
  have hk'_le : k' ≤ L.length := min_le_right k L.length
  have htake_eq : L.take k = L.take k' := by
    by_cases hkl : k ≤ L.length
    · simp [k', min_eq_left hkl]
    · simp only [k', min_eq_right (le_of_not_ge hkl)]
      rw [𝔚                      (le_of_not_ge hkl), Ė               ]
  rw [htake_eq] at hsum
  set d0 := L[k' - 1]'(by omega)
  have hd0_mem : d0 ∈ m.divisors := (hL_mem d0).mp (𝕭                _)
  have hn_sum : n = ∑ d ∈ m.divisors.filter (fun d => d ≤ d0), d :=
    hsum.trans (sum_take_at m k' hk'_pos hk'_le)
  set c := m / d0
  have hd0_dvd : d0 ∣ m := 𝒵                       hd0_mem
  have hd0_pos : 0 < d0 := 𝒳                       hd0_mem
  have hc_mul : c * d0 = m := 𝔍                  hd0_dvd
  have hc_mem : c ∈ m.divisors := 𝒹.mpr                ⟨⟨d0, hc_mul.symm⟩, hm0⟩
  refine ⟨c, hc_mem, ?_⟩
  have hcast : (n : ℝ) = ∑ d ∈ m.divisors.filter (fun d => d ≤ d0), (d : ℝ) := by
    rw [hn_sum]; push_cast; rfl
  rw [hcast, 𝒱             ]
  apply 𝔹              (fun d _ => m / d)
  · intro d hd
    simp only [𝒜                ] at hd ⊢
    have hdm := 𝒵                       hd.1
    have hd_pos := 𝒳                       hd.1
    refine ⟨𝒹.mpr                ⟨⟨d, (𝔍                  hdm).symm⟩, hm0⟩, ?_⟩
    have hmul : d * (m / d) = c * d0 := by rw [𝒴                   hdm, hc_mul]
    nlinarith [hd.2, hd_pos]
  · intro d1 hd1 d2 hd2 heq
    simp only [𝒜                ] at hd1 hd2
    have h1 := 𝒴                   (𝒵                       hd1.1)
    have h2 := 𝒴                   (𝒵                       hd2.1)
    have hq_pos : 0 < m / d1 :=
      𝓲           (𝓃             (𝓇                  hm0) (𝒵                       hd1.1))
        (𝒳                       hd1.1)
    have hmul : d1 * (m / d1) = d2 * (m / d1) := by rw [h1, heq, h2]
    exact 𝕆                          hq_pos hmul
  · intro a ha
    simp only [𝒜                ] at ha
    have ham := 𝒵                       ha.1
    have ha_pos := 𝒳                       ha.1
    refine ⟨m / a, ?_, ?_⟩
    · simp only [𝒜                ]
      refine ⟨𝒹.mpr                ⟨⟨a, (𝔍                  ham).symm⟩, hm0⟩, ?_⟩
      have hmul : (m / a) * a = d0 * c := by rw [𝔍                  ham, mul_comm, hc_mul]
      have hc_pos : 0 < c := 𝒳                       hc_mem
      nlinarith [ha.2]
    · have h1 : a * (m / a) = m := 𝒴                   ham
      have hpos : 0 < m / a :=
        𝓲           (𝓃             (𝓇                  hm0) ham) ha_pos
      exact Nat.div_eq_of_eq_mul_left hpos h1.symm
  · intro d hd
    simp only [𝒜                ] at hd
    have hdm := 𝒵                       hd.1
    have hd_pos := 𝒳                       hd.1
    have hq_pos : (0 : ℝ) < ((m / d : ℕ) : ℝ) := by
      exact_mod_cast 𝓲          
        (𝓃             (𝓇                  hm0) hdm) hd_pos
    have hmul : (d : ℝ) * ((m / d : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast 𝒴                   hdm
    rw [mul_one_div, eq_div_iff hq_pos.ne']
    exact hmul

lemma tao_upper_bound (N : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    (((𝒞          1 N).filter (fun n => N ≤ 20 * n ∧ Representable n ∧ (f n : ℝ) ≤ δ * n)).card : ℝ)
      ≤ 6400 * δ ^ 3 * (N : ℝ) := by
  set T := (𝒞          1 N).filter (fun n => N ≤ 20 * n ∧ Representable n ∧ (f n : ℝ) ≤ δ * n)
  set M := Nat.floor (δ * (N : ℝ))
  let Sval : ℕ → ℕ → ℝ := fun m c =>
    ∑ a ∈ m.divisors.filter (fun a => c ≤ a), (1 : ℝ) / (a : ℝ)
  have hmem_wit : ∀ n ∈ T, 1 ≤ f n ∧ f n ≤ M ∧ ∃ c ∈ (f n).divisors,
      (n : ℝ) = (f n : ℝ) * Sval (f n) c := by
    intro n hn
    simp only [T, 𝒜                , 𝒦             ] at hn
    rcases hn with ⟨⟨hn1, hnN⟩, _, hrep, hfn⟩
    have hf_mem : IsSumOfSmallestDivisors n (f n) := Nat.sInf_mem hrep
    rcases exists_divisor_cutoff hn1 hf_mem with ⟨hf1, c, hc, heq⟩
    have hfM : f n ≤ M := by
      apply Nat.le_floor
      have hnle : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
      nlinarith
    exact ⟨hf1, hfM, c, hc, heq⟩
  choose cWit hcWit_spec using fun n (hn : n ∈ T) => (hmem_wit n hn).2.2
  let ψ : ℕ → ℕ × ℕ := fun n => if h : n ∈ T then (f n, cWit n h) else (0, 0)
  let Pairs := (𝒞          1 M ×ˢ 𝒞          1 M).filter (fun p => p.2 ∈ p.1.divisors)
  have hψ_mem : ∀ n ∈ T, ψ n ∈ Pairs := by
    intro n hn
    simp only [ψ, dif_pos hn, Pairs, 𝒜                , 𝒷                 , 𝒦             ]
    have h1 := (hmem_wit n hn).1
    have h2 := (hmem_wit n hn).2.1
    have hc := (hcWit_spec n hn).1
    have hc1 : 1 ≤ cWit n hn := 𝒳                       hc
    have hcM : cWit n hn ≤ M :=
      le_trans (𝓃             (by omega) (𝒵                       hc)) h2
    exact ⟨⟨⟨h1, h2⟩, ⟨hc1, hcM⟩⟩, hc⟩
  have hψ_inj : ∀ n1 ∈ T, ∀ n2 ∈ T, ψ n1 = ψ n2 → n1 = n2 := by
    intro n1 hn1 n2 hn2 heq
    simp only [ψ, dif_pos hn1, dif_pos hn2, Prod.mk.injEq] at heq
    have e1 := (hcWit_spec n1 hn1).2
    have e2 := (hcWit_spec n2 hn2).2
    have hreal : (n1 : ℝ) = (n2 : ℝ) := by rw [e1, e2, heq.1, heq.2]
    exact_mod_cast hreal
  have h1_le : ∀ n ∈ T, (1 : ℝ) ≤ 400 * δ ^ 2 * (Sval (ψ n).1 (ψ n).2) ^ 2 := by
    intro n hn
    have hn' := hn
    simp only [T, 𝒜                , 𝒦             ] at hn'
    simp only [ψ, dif_pos hn]
    have heq := (hcWit_spec n hn).2
    have hN20 : (N : ℝ) ≤ 20 * (n : ℝ) := by exact_mod_cast hn'.2.1
    have hfn_le : (f n : ℝ) ≤ δ * (N : ℝ) := by
      have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn'.1.2
      nlinarith [hn'.2.2.2]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := le_trans hn'.1.1 hn'.1.2
      exact 𝒬.mpr            (by omega)
    have hS_nn : 0 ≤ Sval (f n) (cWit n hn) :=
      𝓍                 (fun _ _ => by positivity)
    have hkey : (N : ℝ) ≤ 20 * δ * (N : ℝ) * Sval (f n) (cWit n hn) := by
      have hmul : (f n : ℝ) * Sval (f n) (cWit n hn) ≤ δ * (N : ℝ) * Sval (f n) (cWit n hn) :=
        mul_le_mul_of_nonneg_right hfn_le hS_nn
      linarith
    have h1_le_lin : (1 : ℝ) ≤ 20 * δ * Sval (f n) (cWit n hn) := by
      nlinarith
    nlinarith
  have hcard_le : (T.card : ℝ) ≤ 400 * δ ^ 2 * ∑ p ∈ Pairs, (Sval p.1 p.2) ^ 2 := by
    let Fp : ℕ × ℕ → ℝ := fun p => (Sval p.1 p.2) ^ 2
    calc (T.card : ℝ) = ∑ _n ∈ T, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ T, 400 * δ ^ 2 * Fp (ψ n) := 𝒰                 h1_le
      _ = 400 * δ ^ 2 * ∑ n ∈ T, Fp (ψ n) := by rw [← 𝒱             ]
      _ = 400 * δ ^ 2 * ∑ p ∈ T.image ψ, Fp p := by rw [𝓘                (f := Fp) hψ_inj]
      _ ≤ 400 * δ ^ 2 * ∑ p ∈ Pairs, Fp p := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply 𝒯                                    
          · intro p hp
            rcases 𝓌.mp                hp with ⟨n, hn, rfl⟩
            exact hψ_mem n hn
          · intro _ _ _; dsimp only [Fp]; positivity
  have hPairs_eq : ∑ p ∈ Pairs, (Sval p.1 p.2) ^ 2 =
      ∑ m ∈ 𝒞          1 M, ∑ c ∈ m.divisors, (Sval m c) ^ 2 := by
    simp only [Pairs, 𝒲                , 𝓙                 ]
    apply 𝒩                rfl; intro m hm
    rw [𝒦             ] at hm
    rw [← 𝒲                ]
    congr 1; ext c
    simp only [𝒜                , 𝒦             ]
    constructor
    · exact fun h => h.2
    · intro hc
      refine ⟨⟨𝒳                       hc, ?_⟩, hc⟩
      exact le_trans (𝓃             (by omega) (𝒵                       hc)) hm.2
  have hsum_le : ∑ m ∈ 𝒞          1 M, ∑ c ∈ m.divisors, (Sval m c) ^ 2 ≤ 16 * (M : ℝ) := by
    have hinner : ∀ m ∈ 𝒞          1 M,
        ∑ c ∈ m.divisors, (Sval m c) ^ 2 ≤
        ∑ a ∈ m.divisors, ∑ b ∈ m.divisors, (1 : ℝ) / (max a b : ℕ) := by
      intro m _
      calc ∑ c ∈ m.divisors, (Sval m c) ^ 2
        _ = ∑ c ∈ m.divisors, ∑ a ∈ m.divisors, ∑ b ∈ m.divisors,
              (if c ≤ a ∧ c ≤ b then (1 : ℝ) / ((a : ℝ) * (b : ℝ)) else 0) := by
            apply 𝒩                rfl; intro c _
            simp only [Sval, sq, 𝒲                ]
            rw [𝓓             ]
            apply 𝒩                rfl; intro a _
            rw [𝒱             ]
            apply 𝒩                rfl; intro b _
            by_cases ha : c ≤ a <;> by_cases hb : c ≤ b <;> simp [ha, hb]; ring
        _ = ∑ a ∈ m.divisors, ∑ b ∈ m.divisors, ∑ c ∈ m.divisors,
              (if c ≤ a ∧ c ≤ b then (1 : ℝ) / ((a : ℝ) * (b : ℝ)) else 0) := by
            rw [𝓉              ]
            apply 𝒩                rfl; intro a _
            rw [𝓉              ]
        _ ≤ ∑ a ∈ m.divisors, ∑ b ∈ m.divisors, (1 : ℝ) / (max a b : ℕ) := by
            apply 𝒰                ; intro a ha
            apply 𝒰                ; intro b hb
            rw [← 𝒲                , 𝓂               , nsmul_eq_mul]
            have hcnt : (m.divisors.filter (fun c => c ≤ a ∧ c ≤ b)).card ≤ min a b := by
              have hsub : m.divisors.filter (fun c => c ≤ a ∧ c ≤ b) ⊆ 𝒞          1 (min a b) := by
                intro c hc
                simp only [𝒜                , 𝒦             ] at hc ⊢
                exact ⟨𝒳                       hc.1, le_min hc.2.1 hc.2.2⟩
              exact le_trans (𝓀                   hsub) (by simp)
            have hcnt' : ((m.divisors.filter (fun c => c ≤ a ∧ c ≤ b)).card : ℝ) ≤
                ((min a b : ℕ) : ℝ) := by exact_mod_cast hcnt
            have ha_pos : (0 : ℝ) < (a : ℝ) := 𝒬.mpr            (𝒳                       ha)
            have hb_pos : (0 : ℝ) < (b : ℝ) := 𝒬.mpr            (𝒳                       hb)
            have hmin_max : ((min a b : ℕ) : ℝ) * ((max a b : ℕ) : ℝ) = (a : ℝ) * (b : ℝ) := by
              rcases le_total a b with hab | hba
              · rw [min_eq_left hab, max_eq_right hab]
              · rw [min_eq_right hba, max_eq_left hba, mul_comm]
            have hmax_pos : (0 : ℝ) < ((max a b : ℕ) : ℝ) := by
              rcases le_total a b with hab | hba
              · rw [max_eq_right hab]; exact hb_pos
              · rw [max_eq_left hba]; exact ha_pos
            have heq : ((min a b : ℕ) : ℝ) * ((1 : ℝ) / ((a : ℝ) * (b : ℝ))) =
                (1 : ℝ) / ((max a b : ℕ) : ℝ) := by
              rw [mul_one_div, div_eq_div_iff (mul_pos ha_pos hb_pos).ne' hmax_pos.ne']
              linarith [hmin_max]
            calc ((m.divisors.filter (fun c => c ≤ a ∧ c ≤ b)).card : ℝ) *
                  ((1 : ℝ) / ((a : ℝ) * (b : ℝ)))
              _ ≤ ((min a b : ℕ) : ℝ) * ((1 : ℝ) / ((a : ℝ) * (b : ℝ))) :=
                  mul_le_mul_of_nonneg_right hcnt' (by positivity)
              _ = (1 : ℝ) / ((max a b : ℕ) : ℝ) := heq
    calc ∑ m ∈ 𝒞          1 M, ∑ c ∈ m.divisors, (Sval m c) ^ 2
      _ ≤ ∑ m ∈ 𝒞          1 M, ∑ a ∈ m.divisors, ∑ b ∈ m.divisors,
            (1 : ℝ) / ((max a b : ℕ) : ℝ) := 𝒰                 hinner
      _ = ∑ m ∈ 𝒞          1 M, ∑ a ∈ 𝒞          1 M, ∑ b ∈ 𝒞          1 M,
            (if Nat.lcm a b ∣ m then (1 : ℝ) / ((max a b : ℕ) : ℝ) else 0) := by
          apply 𝒩                rfl; intro m hm
          rw [𝒦             ] at hm
          have hm0 : m ≠ 0 := by omega
          have hsub : m.divisors ⊆ 𝒞          1 M := fun d hd =>
            𝒦.mpr              ⟨𝒳                       hd,
              le_trans (𝓃             (by omega) (𝒵                       hd)) hm.2⟩
          have hiff : ∀ a b, (Nat.lcm a b ∣ m) ↔ (a ∈ m.divisors ∧ b ∈ m.divisors) := by
            intro a b
            simp only [𝕶              , 𝒹               , hm0, ne_eq, not_false_eq_true, and_true]
          calc ∑ a ∈ m.divisors, ∑ b ∈ m.divisors, (1 : ℝ) / ((max a b : ℕ) : ℝ)
            _ = ∑ a ∈ 𝒞          1 M, if a ∈ m.divisors then
                  (∑ b ∈ 𝒞          1 M, if b ∈ m.divisors then (1 : ℝ) / ((max a b : ℕ) : ℝ) else 0)
                else 0 := by
                rw [← 𝒲                , 𝕀                         , 𝕏.mpr                     hsub]
                apply 𝒩                rfl; intro a _
                rw [← 𝒲                , 𝕀                         , 𝕏.mpr                     hsub]
            _ = ∑ a ∈ 𝒞          1 M, ∑ b ∈ 𝒞          1 M,
                  (if Nat.lcm a b ∣ m then (1 : ℝ) / ((max a b : ℕ) : ℝ) else 0) := by
                apply 𝒩                rfl; intro a _
                by_cases ham : a ∈ m.divisors
                · rw [if_pos ham]
                  apply 𝒩                rfl; intro b _
                  simp only [hiff a b, ham, true_and]
                · rw [if_neg ham, 𝔭                 ]
                  intro b _
                  simp only [hiff a b, ham, false_and, ↓reduceIte]
      _ = ∑ a ∈ 𝒞          1 M, ∑ b ∈ 𝒞          1 M,
            (((𝒞          1 M).filter (fun m => Nat.lcm a b ∣ m)).card : ℝ) *
              ((1 : ℝ) / ((max a b : ℕ) : ℝ)) := by
          rw [𝓉              ]
          apply 𝒩                rfl; intro a _
          rw [𝓉              ]
          apply 𝒩                rfl; intro b _
          rw [← 𝒲                , 𝓂               , nsmul_eq_mul]
      _ ≤ ∑ a ∈ 𝒞          1 M, ∑ b ∈ 𝒞          1 M,
            ((M : ℝ) / (Nat.lcm a b : ℝ)) * ((1 : ℝ) / ((max a b : ℕ) : ℝ)) := by
          apply 𝒰                ; intro a ha
          apply 𝒰                ; intro b hb
          rw [𝒦             ] at ha hb
          have hlcm_pos : 1 ≤ Nat.lcm a b :=
            𝓇                  (𝔡               (by omega) (by omega))
          exact mul_le_mul_of_nonneg_right (card_multiples_Icc_le M (Nat.lcm a b) hlcm_pos)
            (by positivity)
      _ = (M : ℝ) * ∑ a ∈ 𝒞          1 M, ∑ b ∈ 𝒞          1 M,
            (1 : ℝ) / ((max a b : ℕ) * (Nat.lcm a b : ℝ)) := by
          rw [𝒱             ]
          apply 𝒩                rfl; intro a _
          rw [𝒱             ]
          apply 𝒩                rfl; intro b _; ring
      _ ≤ (M : ℝ) * 16 := mul_le_mul_of_nonneg_left (double_sum_max_lcm_le M) (𝒻               _)
      _ = 16 * (M : ℝ) := by ring
  have hM_le : (M : ℝ) ≤ δ * (N : ℝ) := Nat.floor_le (by positivity)
  calc (T.card : ℝ) ≤ 400 * δ ^ 2 * ∑ p ∈ Pairs, (Sval p.1 p.2) ^ 2 := hcard_le
    _ = 400 * δ ^ 2 * ∑ m ∈ 𝒞          1 M, ∑ c ∈ m.divisors, (Sval m c) ^ 2 := by rw [hPairs_eq]
    _ ≤ 400 * δ ^ 2 * (16 * (M : ℝ)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ 400 * δ ^ 2 * (16 * (δ * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_le (by norm_num)) (by positivity)
    _ = 6400 * δ ^ 3 * (N : ℝ) := by ring

lemma list_eq_of_pairwise_lt_iff {L1 L2 : List ℕ}
    (h1 : L1.Pairwise (· < ·)) (h2 : L2.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ L1 ↔ x ∈ L2) : L1 = L2 := by
  induction L1 generalizing L2 with
  | nil =>
    cases L2 with
    | nil => rfl
    | cons b t =>
      exfalso
      have : b ∈ ([] : List ℕ) := (hmem b).mpr (by simp)
      simp at this
  | cons a s ih =>
    cases L2 with
    | nil =>
      exfalso
      have : a ∈ ([] : List ℕ) := (hmem a).mp (by simp)
      simp at this
    | cons b t =>
      rw [Ĝ                 ] at h1 h2
      have hab : a = b := by
        have ha : a ∈ b :: t := (hmem a).mp (by simp)
        have hb : b ∈ a :: s := (hmem b).mpr (by simp)
        rcases 𝕌.mp             ha with rfl | hat
        · rfl
        · rcases 𝕌.mp             hb with rfl | hbs
          · rfl
          · have hlt1 : b < a := h2.1 a hat
            have hlt2 : a < b := h1.1 b hbs
            omega
      subst hab
      congr 1
      apply ih h1.2 h2.2
      intro x
      have hx := hmem x
      simp only [𝕌            ] at hx
      constructor
      · intro hxs
        have hne : x ≠ a := ne_of_gt (h1.1 x hxs)
        exact (hx.mp (Or.inr hxs)).resolve_left hne
      · intro hxt
        have hne : x ≠ a := ne_of_gt (h2.1 x hxt)
        exact (hx.mpr (Or.inr hxt)).resolve_left hne

lemma representable_prime_add_pow_two (r p : ℕ) (hp : p.Prime) (hgt : 2 ^ r < p) :
    Representable (p + (2 ^ (r + 1) - 1)) := by
  refine ⟨2 ^ r * p, r + 2, by omega, ?_⟩
  set L1 : List ℕ := (𝕠          (r + 1)).map (fun j => 2 ^ j)
  set L2 : List ℕ := (𝕠          (r + 1)).map (fun j => 2 ^ j * p)
  set L : List ℕ := L1 ++ L2
  have hL1_lt : L1.Pairwise (· < ·) := by
    rw [𝕧                ]
    exact 𝕗.imp                      (fun {a b} hab => 𝕜                    (by norm_num) hab)
  have hL2_lt : L2.Pairwise (· < ·) := by
    rw [𝕧                ]
    exact 𝕗.imp                      (fun {a b} hab =>
      Nat.mul_lt_mul_of_pos_right (𝕜                    (by norm_num) hab) hp.pos)
  have hL_lt : L.Pairwise (· < ·) := by
    rw [ĝ                   ]
    refine ⟨hL1_lt, hL2_lt, ?_⟩
    intro x hx y hy
    rcases 𝕔.mp            hx with ⟨i, hi, rfl⟩
    rcases 𝕔.mp            hy with ⟨j, hj, rfl⟩
    rw [𝕹             ] at hi hj
    have h1 : 2 ^ i ≤ 2 ^ r := 𝒶                    (by norm_num) (by omega)
    have h2 : p ≤ 2 ^ j * p := 𝔞                      p (𝔟               j)
    omega
  have hcop : (2 ^ r).Coprime p := by
    rcases 𝕦                  r with rfl | hr
    · simp
    · apply 𝕄                   
      have hp2 : p ≠ 2 := by
        have : 2 ≤ 2 ^ r := le_trans (by norm_num : 2 ≤ 2 ^ 1) (𝒶                    (by norm_num) hr)
        omega
      exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr
        (fun h => hp2 ((𝓁                          hp 𝕍            ).mp h))).symm
  have hL_mem : ∀ d, d ∈ L ↔ d ∈ (2 ^ r * p).divisors := by
    intro d
    rw [𝕯               , 𝕮             ]
    simp only [L, L1, L2, Ġ              , 𝕔           , 𝕹             ]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨2 ^ j, 𝒹.mpr                ⟨𝕴               2 (by omega), (𝔟               r).ne'⟩,
          1, 𝓳.mpr                    hp.ne_zero, by ring⟩
      · exact ⟨2 ^ j, 𝒹.mpr                ⟨𝕴               2 (by omega), (𝔟               r).ne'⟩,
          p, 𝒹.mpr                ⟨dvd_rfl, hp.ne_zero⟩, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [𝒹               ] at ha hb
      rw [Nat.dvd_prime_pow 𝕍            ] at ha
      rcases ha.1 with ⟨j, hj, rfl⟩
      rw [𝕽             hp] at hb
      rcases hb.1 with rfl | rfl
      · left; exact ⟨j, by omega, by ring⟩
      · right; exact ⟨j, by omega, rfl⟩
  have hsort : (2 ^ r * p).divisors.sort (· ≤ ·) = L := by
    apply list_eq_of_pairwise_lt_iff (pairwise_lt_of_sort _) hL_lt
    intro x; rw [𝓸              , hL_mem]
  rw [hsort]
  have hL1_len : L1.length = r + 1 := by simp [L1]
  have hL2_cons : L2 = p :: (𝕠          r).map (fun j => 2 ^ (j + 1) * p) := by
    simp only [L2, Ě                     , ģ            , Ģ           , Function.comp_def]
    simp
  have htake : L.take (r + 2) = L1 ++ [p] := by
    rw [show L = L1 ++ L2 from rfl, ė               , hL1_len]
    rw [show r + 2 - (r + 1) = 1 by omega, 𝔚                      (by omega : L1.length ≤ r + 2)]
    rw [hL2_cons]; simp
  rw [htake, 𝕱              , 𝕢                 ]
  have hsum_pow : L1.sum = 2 ^ (r + 1) - 1 := by
    clear hL1_lt hL2_lt hL_lt hcop hL_mem hsort hL1_len hL2_cons htake hgt hp
    induction r with
    | zero => simp [L1]
    | succ k ih =>
      simp only [L1, ě              , Ĥ              , ġ                 , 𝕱              ,
        𝕢                 ] at ih ⊢
      have hpos : 1 ≤ 2 ^ (k + 1) := 𝓺                 
      rw [ih]
      have : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
      omega
  rw [hsum_pow]; omega

def primesUpTo (n : ℕ) : Finset ℕ := (𝒪            (n + 1)).filter Nat.Prime

lemma theta_le (n : ℕ) :
    ∑ p ∈ primesUpTo n, 𝒢        (p : ℝ) ≤ (n : ℝ) * 𝒢        4 := by
  have hprim : primorial n = ∏ p ∈ primesUpTo n, p := rfl
  have hle : (∏ p ∈ primesUpTo n, p : ℕ) ≤ 4 ^ n := hprim ▸ primorial_le_four_pow n
  have hprod_pos : (0 : ℝ) < (∏ p ∈ primesUpTo n, (p : ℝ)) :=
    𝓏               fun p hp => 𝒬.mpr            (𝒜.mp                 hp).2.pos
  have hle_real : (∏ p ∈ primesUpTo n, (p : ℝ)) ≤ (4 : ℝ) ^ n := by
    rw [← 𝓗            ]; exact_mod_cast hle
  calc ∑ p ∈ primesUpTo n, 𝒢        (p : ℝ)
    _ = 𝒢        (∏ p ∈ primesUpTo n, (p : ℝ)) := by
        rw [𝕺             (fun p hp => (𝒬.mpr            (𝒜.mp                 hp).2.pos).ne')]
    _ ≤ 𝒢        ((4 : ℝ) ^ n) := 𝒽               hprod_pos hle_real
    _ = (n : ℝ) * 𝒢        4 := by rw [𝓋           ]

lemma log_four_bounds : 1.386 < 𝒢        4 ∧ 𝒢        4 < 1.387 := by
  have h4 : 𝒢        4 = 2 * 𝒢        2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, 𝓋           ]; norm_num
  rw [h4]
  constructor <;> linarith [𝓫                 , 𝔉                 ]

lemma log_le_four_fourth_root (n : ℕ) (hn : 1 ≤ n) :
    𝒢        (n : ℝ) ≤ 4 * ((𝒾        (𝒾        n) + 1 : ℕ) : ℝ) := by
  set s := 𝒾        (𝒾        n)
  have h1 : n < (𝒾        n + 1) ^ 2 := by
    have := 𝓩                n; nlinarith
  have h2 : 𝒾        n < (s + 1) ^ 2 := by
    have := 𝓩                (𝒾        n); nlinarith
  have h3 : n < (s + 1) ^ 4 := by
    have : 𝒾        n + 1 ≤ (s + 1) ^ 2 := h2
    calc n < (𝒾        n + 1) ^ 2 := h1
      _ ≤ ((s + 1) ^ 2) ^ 2 := 𝓅                   this 2
      _ = (s + 1) ^ 4 := by ring
  have h3R : (n : ℝ) < ((s + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast h3
  have hs_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := 𝒬.mpr            (Nat.succ_pos s)
  calc 𝒢        (n : ℝ) ≤ 𝒢        (((s + 1 : ℕ) : ℝ) ^ 4) :=
        𝒽               (𝒬.mpr            hn) h3R.le
    _ = 4 * 𝒢        ((s + 1 : ℕ) : ℝ) := by rw [𝓋           ]; norm_num
    _ ≤ 4 * (((s + 1 : ℕ) : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (𝓔                          hs_pos) (by norm_num)
    _ ≤ 4 * ((s + 1 : ℕ) : ℝ) := by linarith

lemma pi_upper (n : ℕ) (hn : 2 ^ 20 ≤ n) :
    ((primesUpTo n).card : ℝ) ≤ 3 * (n : ℝ) / 𝒢        (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := 𝒬.mpr            (by omega)
  have hlog_pos : 0 < 𝒢        (n : ℝ) := 𝓣            (by exact_mod_cast (by omega : 1 < n))
  set r := 𝒾        n
  have hsplit : (primesUpTo n).card =
      ((primesUpTo n).filter (fun p => p ≤ r)).card +
      ((primesUpTo n).filter (fun p => ¬ (p ≤ r))).card := by
    rw [𝔥                                     ]
  have hlow : (((primesUpTo n).filter (fun p => p ≤ r)).card : ℝ) ≤ (r : ℝ) := by
    have hsub : (primesUpTo n).filter (fun p => p ≤ r) ⊆ 𝒞          1 r := by
      intro p hp
      simp only [primesUpTo, 𝒜                , 𝒦             ] at hp ⊢
      exact ⟨hp.1.2.pos, hp.2⟩
    exact_mod_cast le_trans (𝓀                   hsub) (by simp)
  have hhigh : (((primesUpTo n).filter (fun p => ¬ (p ≤ r))).card : ℝ) * (𝒢        (n : ℝ) / 2) ≤
      (n : ℝ) * 𝒢        4 := by
    calc (((primesUpTo n).filter (fun p => ¬ (p ≤ r))).card : ℝ) * (𝒢        (n : ℝ) / 2)
      _ = ∑ _p ∈ (primesUpTo n).filter (fun p => ¬ (p ≤ r)), (𝒢        (n : ℝ) / 2) := by
          rw [𝓂               , nsmul_eq_mul]
      _ ≤ ∑ p ∈ (primesUpTo n).filter (fun p => ¬ (p ≤ r)), 𝒢        (p : ℝ) := by
          apply 𝒰                ; intro p hp
          simp only [𝒜                ] at hp
          have hrp : r + 1 ≤ p := by omega
          have hn_lt_p2 : n < p ^ 2 := by
            have := 𝓩                n
            calc n < (r + 1) * (r + 1) := this
              _ ≤ p * p := 𝔊              hrp hrp
              _ = p ^ 2 := (sq p).symm
          have hlog2 : 𝒢        (n : ℝ) ≤ 2 * 𝒢        (p : ℝ) := by
            calc 𝒢        (n : ℝ) ≤ 𝒢        ((p : ℝ) ^ 2) :=
                  𝒽               hn_pos (by exact_mod_cast hn_lt_p2.le)
              _ = 2 * 𝒢        (p : ℝ) := by rw [𝓋           ]; norm_num
          linarith
      _ ≤ ∑ p ∈ primesUpTo n, 𝒢        (p : ℝ) := by
          apply 𝒯                                     (𝓮                    _ _)
          intro p hp _
          exact 𝔃               (by exact_mod_cast (𝒜.mp                 hp).2.one_lt.le)
      _ ≤ (n : ℝ) * 𝒢        4 := theta_le n
  have hhigh' : (((primesUpTo n).filter (fun p => ¬ (p ≤ r))).card : ℝ) ≤
      2 * 𝒢        4 * (n : ℝ) / 𝒢        (n : ℝ) := by
    rw [le_div_iff₀ hlog_pos]; linarith
  have hr_log : (r : ℝ) * 𝒢        (n : ℝ) ≤ 0.2 * (n : ℝ) := by
    set s := 𝒾        r
    have hs_ge : 32 ≤ s := by
      have hr_ge : 1024 ≤ r := by rw [𝓱          ]; omega
      rw [𝓱          ]; omega
    have hs2_le_r : s ^ 2 ≤ r := by have := 𝓰           r; nlinarith
    have hr2_le_n : r ^ 2 ≤ n := by have := 𝓰           n; nlinarith
    have hlog_bd : 𝒢        (n : ℝ) ≤ 4 * ((s + 1 : ℕ) : ℝ) := log_le_four_fourth_root n (by omega)
    have hr_s : (r : ℝ) * (4 * ((s + 1 : ℕ) : ℝ)) ≤ 0.2 * (n : ℝ) := by
      have hnat : 20 * (r * (s + 1)) ≤ n := by
        have h1 : 20 * (s + 1) ≤ r := by
          have : 20 * (s + 1) ≤ s ^ 2 := by nlinarith
          exact le_trans this hs2_le_r
        calc 20 * (r * (s + 1)) = r * (20 * (s + 1)) := by ring
          _ ≤ r * r := 𝓈                   r h1
          _ = r ^ 2 := (sq r).symm
          _ ≤ n := hr2_le_n
      have hreal : (20 : ℝ) * ((r : ℝ) * ((s + 1 : ℕ) : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hnat
      linarith
    have h1 := mul_le_mul_of_nonneg_left hlog_bd (𝒻               r)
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

lemma pi_lower (n : ℕ) (hn : 2 ^ 20 ≤ n) :
    0.6 * (n : ℝ) / 𝒢        (n : ℝ) ≤ ((primesUpTo n).card : ℝ) := by
  set m := n / 2
  have hm4 : 4 ≤ m := by omega
  have h2m_le : 2 * m ≤ n := by omega
  have hcb_pos : 0 < m.centralBinom := Nat.centralBinom_pos m
  have h4m : 4 ^ m < m * m.centralBinom := Nat.four_pow_lt_mul_centralBinom m hm4
  have hcb_le : m.centralBinom ≤ n ^ (primesUpTo n).card := by
    have hsub : m.centralBinom.primeFactors ⊆ primesUpTo n := by
      intro p hp
      rw [𝓦                   ] at hp
      simp only [primesUpTo, 𝒜                , 𝓆               ]
      refine ⟨?_, hp.1⟩
      have hdvd_fac : p ∣ (2 * m).factorial := by
        have hch := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        have hcb_dvd : m.centralBinom ∣ (2 * m).factorial := ⟨m.factorial * (2 * m - m).factorial, by
          unfold 𝕰               ; linarith⟩
        exact dvd_trans hp.2.1 hcb_dvd
      have hple : p ≤ 2 * m := (hp.1.dvd_factorial).mp hdvd_fac
      omega
    calc m.centralBinom
      _ = ∏ p ∈ m.centralBinom.primeFactors, p ^ (m.centralBinom.factorization p) :=
          eq_prod_primeFactors_pow hcb_pos.ne'
      _ ≤ ∏ _p ∈ m.centralBinom.primeFactors, n := by
          apply 𝓾                   
          intro p _
          unfold 𝕰               
          exact le_trans (Nat.pow_factorization_choose_le (by omega)) h2m_le
      _ = n ^ m.centralBinom.primeFactors.card := by rw [𝔎                ]
      _ ≤ n ^ (primesUpTo n).card := 𝒶                    (by omega) (𝓀                   hsub)
  have hkey_nat : 4 ^ m ≤ m * n ^ (primesUpTo n).card :=
    le_trans h4m.le (𝓈                   m hcb_le)
  have hkey_real : (4 : ℝ) ^ m ≤ (m : ℝ) * (n : ℝ) ^ (primesUpTo n).card := by
    exact_mod_cast hkey_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := 𝒬.mpr            (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := 𝒬.mpr            (by omega)
  have hlog_pos : 0 < 𝒢        (n : ℝ) := 𝓣            (by exact_mod_cast (by omega : 1 < n))
  have hlog_ineq : (m : ℝ) * 𝒢        4 ≤ 𝒢        (m : ℝ) + ((primesUpTo n).card : ℝ) * 𝒢        (n : ℝ) := by
    have h := 𝒽               (by positivity : (0 : ℝ) < (4 : ℝ) ^ m) hkey_real
    rw [𝓋           , 𝕒            hm_pos.ne' (pow_pos hn_pos _).ne', 𝓋           ] at h
    exact h
  have hlog_m : 𝒢        (m : ℝ) ≤ 0.01 * (n : ℝ) := by
    have h1 := log_le_four_fourth_root m (by omega)
    set s := 𝒾        (𝒾        m)
    have hs4 : s ^ 4 ≤ m := by
      have ha : s ^ 2 ≤ 𝒾        m := by have := 𝓰           (𝒾        m); nlinarith
      have hb : (𝒾        m) ^ 2 ≤ m := by have := 𝓰           m; nlinarith
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ ≤ (𝒾        m) ^ 2 := 𝓅                   ha 2
        _ ≤ m := hb
    have hs_ge : 20 ≤ s := by
      have : 400 ≤ 𝒾        m := by rw [𝓱          ]; omega
      rw [𝓱          ]; omega
    have hnat : 400 * (s + 1) ≤ n := by
      have hsq : 400 ≤ s ^ 2 := by nlinarith
      have hmul1 : s + 1 ≤ s ^ 2 := by nlinarith
      have : 400 * (s + 1) ≤ s ^ 4 := by
        calc 400 * (s + 1) ≤ s ^ 2 * s ^ 2 := 𝔊              hsq hmul1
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

lemma primes_in_band (N : ℕ) (hN : 2 ^ 30 ≤ N) :
    0.05 * (N : ℝ) / 𝒢        (N : ℝ) ≤
      (((𝓼          (N / 20) (N / 2)).filter Nat.Prime).card : ℝ) := by
  have hlogN_pos : 0 < 𝒢        (N : ℝ) := 𝓣            (by exact_mod_cast (by omega : 1 < N))
  have hlogN_ge : 20 ≤ 𝒢        (N : ℝ) := by
    have h2 : (2 : ℝ) ^ (30 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h := 𝒽               (by positivity : (0 : ℝ) < (2 : ℝ) ^ (30 : ℕ)) h2
    rw [𝓋           ] at h; norm_num at h
    linarith [𝓫                 ]
  have hsub : primesUpTo (N / 20) ⊆ primesUpTo (N / 2) := by
    intro p hp
    simp only [primesUpTo, 𝒜                , 𝓆               ] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hsdiff : (𝓼          (N / 20) (N / 2)).filter Nat.Prime =
      primesUpTo (N / 2) \ primesUpTo (N / 20) := by
    ext p
    simp only [primesUpTo, 𝒜                , 𝔤             , 𝔒               , 𝓆               ]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, hp⟩, fun h => by omega⟩
    · rintro ⟨⟨h2, hp⟩, hnot⟩
      refine ⟨⟨?_, by omega⟩, hp⟩
      by_contra hle; exact hnot ⟨by omega, hp⟩
  have hcard : (((𝓼          (N / 20) (N / 2)).filter Nat.Prime).card : ℝ) =
      ((primesUpTo (N / 2)).card : ℝ) - ((primesUpTo (N / 20)).card : ℝ) := by
    rw [hsdiff, Ā                           hsub, 𝔇            (𝓀                   hsub)]
  rw [hcard]
  have hlow := pi_lower (N / 2) (by omega)
  have hupp := pi_upper (N / 20) (by omega)
  have hlog_half_le : 𝒢        ((N / 2 : ℕ) : ℝ) ≤ 𝒢        (N : ℝ) :=
    𝒽               (𝒬.mpr            (by omega)) (by exact_mod_cast 𝔢               N 2)
  have hlog_half_pos : 0 < 𝒢        ((N / 2 : ℕ) : ℝ) :=
    𝓣            (by exact_mod_cast (by omega : 1 < N / 2))
  have hN2_ge : 0.49 * (N : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by
    have : 49 * N ≤ 100 * (N / 2) := by omega
    have hreal : (49 : ℝ) * (N : ℝ) ≤ 100 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hlow' : 0.29 * (N : ℝ) / 𝒢        (N : ℝ) ≤ ((primesUpTo (N / 2)).card : ℝ) := by
    have h1 : 0.29 * (N : ℝ) / 𝒢        (N : ℝ) ≤ 0.6 * ((N / 2 : ℕ) : ℝ) / 𝒢        ((N / 2 : ℕ) : ℝ) := by
      calc 0.29 * (N : ℝ) / 𝒢        (N : ℝ)
        _ ≤ 0.6 * ((N / 2 : ℕ) : ℝ) / 𝒢        (N : ℝ) := by
            apply div_le_div_of_nonneg_right _ hlogN_pos.le; linarith
        _ ≤ 0.6 * ((N / 2 : ℕ) : ℝ) / 𝒢        ((N / 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hlog_half_pos hlog_half_le
    linarith
  have hlog20_ge : 0.8 * 𝒢        (N : ℝ) ≤ 𝒢        ((N / 20 : ℕ) : ℝ) := by
    have h21 : (N : ℝ) ≤ 21 * ((N / 20 : ℕ) : ℝ) := by
      have : N ≤ 21 * (N / 20) := by omega
      exact_mod_cast this
    have hlog21 : 𝒢        21 ≤ 3.5 := by
      have h1 : 𝒢        (21 : ℝ) ≤ 𝒢        ((2 : ℝ) ^ (5 : ℕ)) :=
        𝒽               (by norm_num) (by norm_num)
      rw [𝓋           ] at h1; norm_num at h1
      linarith [𝔉                 ]
    have h := 𝒽               (𝒬.mpr            (by omega)) h21
    rw [𝕒            (by norm_num) (𝒬.mpr            (by omega)).ne'] at h
    linarith
  have hN20_le : ((N / 20 : ℕ) : ℝ) ≤ (N : ℝ) / 20 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 20)]
    exact_mod_cast 𝓨                   N 20
  have hupp' : ((primesUpTo (N / 20)).card : ℝ) ≤ 0.2 * (N : ℝ) / 𝒢        (N : ℝ) := by
    have h1 : 3 * ((N / 20 : ℕ) : ℝ) / 𝒢        ((N / 20 : ℕ) : ℝ) ≤ 0.2 * (N : ℝ) / 𝒢        (N : ℝ) := by
      calc 3 * ((N / 20 : ℕ) : ℝ) / 𝒢        ((N / 20 : ℕ) : ℝ)
        _ ≤ 3 * ((N : ℝ) / 20) / 𝒢        ((N / 20 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ 3 * ((N : ℝ) / 20) / (0.8 * 𝒢        (N : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) hlog20_ge
        _ = (3 / 16) * (N : ℝ) / 𝒢        (N : ℝ) := by ring
        _ ≤ 0.2 * (N : ℝ) / 𝒢        (N : ℝ) := by
            apply div_le_div_of_nonneg_right _ hlogN_pos.le
            have : (0 : ℝ) ≤ (N : ℝ) := 𝒻               N
            linarith
    linarith
  have hdiff : (0.29 - 0.2) * (N : ℝ) / 𝒢        (N : ℝ) =
      0.29 * (N : ℝ) / 𝒢        (N : ℝ) - 0.2 * (N : ℝ) / 𝒢        (N : ℝ) := by ring
  have hfinal : 0.05 * (N : ℝ) / 𝒢        (N : ℝ) ≤ (0.29 - 0.2) * (N : ℝ) / 𝒢        (N : ℝ) := by
    apply div_le_div_of_nonneg_right _ hlogN_pos.le
    have : (0 : ℝ) ≤ (N : ℝ) := 𝒻               N
    linarith
  linarith

lemma factorial_le_pow (t : ℕ) : t.factorial ≤ t ^ t := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    calc (k + 1) * k.factorial ≤ (k + 1) * k ^ k := 𝓈                   _ ih
      _ ≤ (k + 1) * (k + 1) ^ k := 𝓈                   _ (𝓅                   (𝕿           k) k)

lemma sum_log_div_prime_le (t : ℕ) (ht : 1 ≤ t) :
    ∑ p ∈ primesUpTo t, 𝒢        (p : ℝ) / (p : ℝ) ≤ 𝒢        (t : ℝ) + 𝒢        4 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := 𝒬.mpr            (by omega)
  have hfac_pos : 0 < t.factorial := Nat.factorial_pos t
  have hprod_le : ∏ p ∈ primesUpTo t, p ^ (t / p) ≤ t ^ t := by
    have hsub : primesUpTo t ⊆ t.factorial.primeFactors := by
      intro p hp
      simp only [primesUpTo, 𝒜                , 𝓆               ] at hp
      exact 𝓦.mpr                    ⟨hp.2, hp.2.dvd_factorial.mpr (by omega), hfac_pos.ne'⟩
    have hle_exp : ∀ p ∈ primesUpTo t, t / p ≤ t.factorial.factorization p := by
      intro p hp
      simp only [primesUpTo, 𝒜                , 𝓆               ] at hp
      have : Fact p.Prime := ⟨hp.2⟩
      rw [Nat.factorization_def _ hp.2]
      have hpad := padicValNat_factorial (p := p) (n := t) (b := Nat.log p t + 1) (Nat.lt_succ_self _)
      rw [hpad]
      have h1_mem : 1 ∈ 𝕾          1 (Nat.log p t + 1) := by
        rw [𝖝             ]
        exact ⟨le_rfl, Nat.succ_le_succ (Nat.log_pos hp.2.one_lt (by omega))⟩
      calc t / p = t / p ^ 1 := by simp
        _ ≤ ∑ i ∈ 𝕾          1 (Nat.log p t + 1), t / p ^ i :=
            𝕙                    (f := fun i => t / p ^ i) (fun _ _ => Nat.zero_le _) h1_mem
    calc ∏ p ∈ primesUpTo t, p ^ (t / p)
      _ ≤ ∏ p ∈ primesUpTo t, p ^ (t.factorial.factorization p) :=
          𝓾                    fun p hp => 𝒶                    (𝒜.mp                 hp).2.pos (hle_exp p hp)
      _ ≤ ∏ p ∈ t.factorial.primeFactors, p ^ (t.factorial.factorization p) := by
          apply 𝖑                                        hsub
          intro p hp _
          exact Nat.one_le_pow _ _ (𝒥                             hp).pos
      _ = t.factorial := (eq_prod_primeFactors_pow hfac_pos.ne').symm
      _ ≤ t ^ t := factorial_le_pow t
  have hprod_real : (∏ p ∈ primesUpTo t, (p : ℝ) ^ (t / p)) ≤ (t : ℝ) ^ t := by
    simp_rw [← 𝔈           ]; rw [← 𝓗            ]; exact_mod_cast hprod_le
  have hlog_sum : ∑ p ∈ primesUpTo t, ((t / p : ℕ) : ℝ) * 𝒢        (p : ℝ) ≤ (t : ℝ) * 𝒢        (t : ℝ) := by
    have h := 𝒽              
      (𝓏               fun p hp => pow_pos (𝒬.mpr            (𝒜.mp                 hp).2.pos) _)
      hprod_real
    rw [𝕺             (fun p hp => (pow_pos (𝒬.mpr            (𝒜.mp                 hp).2.pos) _).ne'),
        𝓋           ] at h
    simpa only [𝓋           ] using h
  have hfloor : ∑ p ∈ primesUpTo t, ((t : ℝ) / (p : ℝ) - 1) * 𝒢        (p : ℝ) ≤
      ∑ p ∈ primesUpTo t, ((t / p : ℕ) : ℝ) * 𝒢        (p : ℝ) := by
    apply 𝒰                ; intro p hp
    have hp_prime := (𝒜.mp                 hp).2
    have hlog_nn : 0 ≤ 𝒢        (p : ℝ) := 𝔃               (by exact_mod_cast hp_prime.one_lt.le)
    apply mul_le_mul_of_nonneg_right _ hlog_nn
    have hp_pos : (0 : ℝ) < (p : ℝ) := 𝒬.mpr            hp_prime.pos
    have hmod : t < (t / p + 1) * p := by
      have := 𝔣               t p
      have := 𝖁          t hp_prime.pos
      nlinarith
    have hmodR : (t : ℝ) < (((t / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hmod
    rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
    linarith
  have hrearr : ∑ p ∈ primesUpTo t, ((t : ℝ) / (p : ℝ) - 1) * 𝒢        (p : ℝ) =
      (t : ℝ) * (∑ p ∈ primesUpTo t, 𝒢        (p : ℝ) / (p : ℝ)) -
      ∑ p ∈ primesUpTo t, 𝒢        (p : ℝ) := by
    rw [𝒱             , ← 𝔖                     ]
    apply 𝒩                rfl; intro p _; ring
  have hth := theta_le t
  have hmul : (t : ℝ) * (∑ p ∈ primesUpTo t, 𝒢        (p : ℝ) / (p : ℝ)) ≤
      (t : ℝ) * (𝒢        (t : ℝ) + 𝒢        4) := by linarith
  exact le_of_mul_le_mul_left hmul ht_pos

lemma sum_inv_prime_le :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ Y : ℕ, 1 ≤ Y →
      ∑ p ∈ primesUpTo Y, (1 : ℝ) / (p : ℝ) ≤ C0 + 𝒢        (Y : ℝ) / 24 := by
  let L : ℕ := 2 ^ 36
  refine ⟨(L : ℝ) + 𝒢        4 / 24, by positivity, fun Y hY => ?_⟩
  have hsplit : ∑ p ∈ primesUpTo Y, (1 : ℝ) / (p : ℝ) =
      (∑ p ∈ (primesUpTo Y).filter (fun p => p ≤ L), (1 : ℝ) / (p : ℝ)) +
      (∑ p ∈ (primesUpTo Y).filter (fun p => ¬ (p ≤ L)), (1 : ℝ) / (p : ℝ)) := by
    rw [𝖆                                   ]
  rw [hsplit]
  have hsmall : ∑ p ∈ (primesUpTo Y).filter (fun p => p ≤ L), (1 : ℝ) / (p : ℝ) ≤ (L : ℝ) := by
    calc ∑ p ∈ (primesUpTo Y).filter (fun p => p ≤ L), (1 : ℝ) / (p : ℝ)
      _ ≤ ∑ _p ∈ (primesUpTo Y).filter (fun p => p ≤ L), (1 : ℝ) := by
          apply 𝒰                ; intro p hp
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (𝒜.mp                 (𝒜.mp                 hp).1).2.pos
          exact div_le_one_of_le₀ hp1 (by linarith)
      _ = (((primesUpTo Y).filter (fun p => p ≤ L)).card : ℝ) := by simp
      _ ≤ (L : ℝ) := by
          have hsub : (primesUpTo Y).filter (fun p => p ≤ L) ⊆ 𝒞          1 L := by
            intro p hp
            simp only [primesUpTo, 𝒜                , 𝒦             ] at hp ⊢
            exact ⟨hp.1.2.pos, hp.2⟩
          exact_mod_cast le_trans (𝓀                   hsub) (by simp)
  have hbig : ∑ p ∈ (primesUpTo Y).filter (fun p => ¬ (p ≤ L)), (1 : ℝ) / (p : ℝ) ≤
      (𝒢        (Y : ℝ) + 𝒢        4) / 24 := by
    calc ∑ p ∈ (primesUpTo Y).filter (fun p => ¬ (p ≤ L)), (1 : ℝ) / (p : ℝ)
      _ ≤ ∑ p ∈ (primesUpTo Y).filter (fun p => ¬ (p ≤ L)),
            (𝒢        (p : ℝ) / (p : ℝ)) / 24 := by
          apply 𝒰                ; intro p hp
          simp only [𝒜                ] at hp
          have hp_pos : (0 : ℝ) < (p : ℝ) :=
            𝒬.mpr            (𝒜.mp                 hp.1).2.pos
          have hlogp : 24 ≤ 𝒢        (p : ℝ) := by
            have h2 : (2 : ℝ) ^ (36 : ℕ) ≤ (p : ℝ) := by
              exact_mod_cast (le_of_not_ge hp.2 : L ≤ p)
            have h := 𝒽               (by positivity : (0 : ℝ) < (2 : ℝ) ^ (36 : ℕ)) h2
            rw [𝓋           ] at h; norm_num at h
            linarith [𝓫                 ]
          rw [div_div, div_le_div_iff₀ hp_pos (by positivity)]
          nlinarith
      _ ≤ ∑ p ∈ primesUpTo Y, (𝒢        (p : ℝ) / (p : ℝ)) / 24 := by
          apply 𝒯                                     (𝓮                    _ _)
          intro p hp _
          have h1 : 0 ≤ 𝒢        (p : ℝ) :=
            𝔃               (by exact_mod_cast (𝒜.mp                 hp).2.one_lt.le)
          positivity
      _ = (∑ p ∈ primesUpTo Y, 𝒢        (p : ℝ) / (p : ℝ)) / 24 := by rw [← 𝖈             ]
      _ ≤ (𝒢        (Y : ℝ) + 𝒢        4) / 24 :=
          div_le_div_of_nonneg_right (sum_log_div_prime_le Y hY) (by norm_num)
  linarith

lemma primeFactors_lcm_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [𝔑               , 𝓦                   , 𝔡               ha hb, ha, hb,
    ne_eq, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hdvd⟩
    have hmul : p ∣ a * b := by
      rw [← 𝕃               a b]; exact dvd_mul_of_dvd_right hdvd _
    rcases hp.dvd_mul.mp hmul with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_left a b)⟩
    · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_right a b)⟩

lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [𝔱                                  ]
  intro p hp hpp
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb0 : b ≠ 0 := hb.ne_zero
  have hlcm_ne : Nat.lcm a b ≠ 0 := 𝔡               ha0 hb0
  have hfac : 2 ≤ (Nat.lcm a b).factorization p := by
    have := (𝔄                            (pow_ne_zero 2 hp.ne_zero) hlcm_ne).mpr (by simpa [sq] using hpp)
    simpa [hp.factorization_pow] using this p
  have hfac_lcm : (Nat.lcm a b).factorization p = max (a.factorization p) (b.factorization p) := by
    have h1 := Nat.factorization_lcm ha0 hb0
    exact congrFun (congrArg DFunLike.coe h1) p
  rw [hfac_lcm] at hfac
  rcases le_max_iff.mp hfac with ha2 | hb2
  · have : p * p ∣ a := by
      rw [← sq, ← 𝔄                            (pow_ne_zero 2 hp.ne_zero) ha0]
      intro q
      by_cases hqp : q = p
      · subst hqp; simpa [hp.factorization_pow] using ha2
      · simp [hp.factorization_pow, hqp]
    exact hp.not_isUnit (ha p this)
  · have : p * p ∣ b := by
      rw [← sq, ← 𝔄                            (pow_ne_zero 2 hp.ne_zero) hb0]
      intro q
      by_cases hqp : q = p
      · subst hqp; simpa [hp.factorization_pow] using hb2
      · simp [hp.factorization_pow, hqp]
    exact hp.not_isUnit (hb p this)

lemma sum_divisors_of_prime_prod (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (F : ℕ → ℝ) (hF1 : F 1 = 1)
    (hFmul : ∀ a b, a ≠ 0 → b ≠ 0 → a.Coprime b → F (a * b) = F a * F b) :
    ∑ k ∈ (∏ q ∈ S, q).divisors, F k = ∏ q ∈ S, (1 + F q) := by
  induction S using 𝔨                   with
  | empty => simp [hF1]
  | insert p s hps ih =>
    have hp : p.Prime := hS p (𝔗                      p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (𝔏                        hq)
    set m := ∏ q ∈ s, q
    have hcop : p.Coprime m := by
      refine (hp.coprime_iff_not_dvd).mpr fun hdvd => ?_
      rcases (hp.prime.dvd_finsetProd_iff _).mp hdvd with ⟨q, hqs, hpq⟩
      exact hps ((𝓁                          hp (hs q hqs)).mp hpq ▸ hqs)
    have hdiv_eq : (p * m).divisors = m.divisors ∪ m.divisors.image (fun k => p * k) := by
      ext d
      rw [𝕯               , 𝕮             , 𝔑               , 𝓌               ]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rw [𝒹               ] at ha
        rcases (𝕽             hp).mp ha.1 with rfl | rfl
        · left; simpa using hb
        · right; exact ⟨b, hb, rfl⟩
      · rintro (hd | ⟨k, hk, rfl⟩)
        · exact ⟨1, 𝓳.mpr                    hp.ne_zero, d, hd, one_mul d⟩
        · exact ⟨p, 𝒹.mpr                ⟨dvd_rfl, hp.ne_zero⟩, k, hk, rfl⟩
    have hdisj : Disjoint m.divisors (m.divisors.image (fun k => p * k)) := by
      rw [𝓠                   ]
      intro d hdm hdim
      rcases 𝓌.mp                hdim with ⟨k, _, rfl⟩
      have hpm : p ∣ m := dvd_trans (dvd_mul_right p k) (𝒵                       hdm)
      exact hp.not_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hpm))
    rw [𝔅                  hps, 𝔅                  hps, hdiv_eq, 𝔳                hdisj]
    have himg : ∑ k ∈ m.divisors.image (fun k => p * k), F k = F p * ∑ k ∈ m.divisors, F k := by
      rw [𝓘                (fun a _ b _ h => 𝓶                         hp.pos h)]
      rw [𝒱             ]
      apply 𝒩                rfl; intro k hk
      have hk0 : k ≠ 0 := (𝒳                       hk).ne'
      have hcopk : p.Coprime k := hcop.coprime_dvd_right (𝒵                       hk)
      exact hFmul p k hp.ne_zero hk0 hcopk
    rw [himg, ih hs]; ring

lemma sum_divisors_of_squarefree {d : ℕ} (hd : Squarefree d)
    (F : ℕ → ℝ) (hF1 : F 1 = 1)
    (hFmul : ∀ a b, a ≠ 0 → b ≠ 0 → a.Coprime b → F (a * b) = F a * F b) :
    ∑ k ∈ d.divisors, F k = ∏ q ∈ d.primeFactors, (1 + F q) := by
  have hprod := 𝓒                                   hd
  conv_lhs => rw [← hprod]
  exact sum_divisors_of_prime_prod d.primeFactors
    (fun q hq => 𝒥                             hq) F hF1 hFmul

def muSq (d : ℕ) : ℝ := (-1 : ℝ) ^ d.primeFactors.card

lemma muSq_one : muSq 1 = 1 := by simp [muSq]

lemma muSq_sq (d : ℕ) : (muSq d) ^ 2 = 1 := by
  unfold muSq
  rw [← pow_mul, mul_comm _ 2, pow_mul]
  norm_num

lemma muSq_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    muSq (a * b) = muSq a * muSq b := by
  simp only [muSq, 𝔬                    ha hb]
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    rw [𝓠                   ]
    intro p hpa hpb
    have hp := 𝒥                             hpa
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ 𝔫           (𝒿                           hpa) (𝒿                           hpb))
  rw [𝔶                             hdisj, pow_add]

lemma sum_divisors_muSq {m : ℕ} (hm : Squarefree m) :
    ∑ k ∈ m.divisors, muSq k = if m = 1 then 1 else 0 := by
  rw [sum_divisors_of_squarefree hm muSq muSq_one (fun _ _ ha hb hc => muSq_mul ha hb hc)]
  by_cases hm1 : m = 1
  · subst hm1; simp
  · rw [if_neg hm1]
    have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by
      have := hm.ne_zero; omega)
    rcases hne with ⟨q, hq⟩
    apply 𝖓                   hq
    have hqp := 𝒥                             hq
    simp [muSq, hqp.primeFactors]

lemma div_totient_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) / (n.totient : ℝ) = ∏ q ∈ n.primeFactors, (q : ℝ) / ((q : ℝ) - 1) := by
  have h1 : (n : ℝ) = ∏ q ∈ n.primeFactors, (q : ℝ) ^ (n.factorization q) := by
    simp_rw [← 𝔈           ]; rw [← 𝓗            ]; exact_mod_cast eq_prod_primeFactors_pow hn
  have h2 : (n.totient : ℝ) =
      ∏ q ∈ n.primeFactors, ((q : ℝ) ^ (n.factorization q - 1) * ((q : ℝ) - 1)) := by
    have hnat : n.totient = ∏ q ∈ n.primeFactors, (q ^ (n.factorization q - 1) * (q - 1)) := by
      rw [Nat.totient_eq_prod_factorization hn]
      change ∏ q ∈ n.factorization.support, q ^ (n.factorization q - 1) * (q - 1) = _
      rw [𝓑                        ]
    rw [hnat, 𝓗            ]
    apply 𝓐                 rfl; intro q hq
    have hq1 : 1 ≤ q := (𝒥                             hq).pos
    push_cast [𝔇            hq1]; rfl
  rw [h1, h2, ← 𝓹                      ]
  apply 𝓐                 rfl; intro q hq
  have hqp := 𝒥                             hq
  have hk : 1 ≤ n.factorization q :=
    𝓇                  (Finsupp.mem_support_iff.mp (𝓑                         n ▸ hq))
  have hq_pos : (0 : ℝ) < (q : ℝ) := 𝒬.mpr            hqp.pos
  have hpow : (q : ℝ) ^ (n.factorization q) = (q : ℝ) ^ (n.factorization q - 1) * (q : ℝ) := by
    rw [← pow_succ, 𝔲                  hk]
  rw [hpow, mul_div_mul_left _ _ (pow_pos hq_pos _).ne']

def rho (h d : ℕ) : ℕ :=
  ∏ q ∈ d.primeFactors, if q ∣ h then 1 else 2

noncomputable def gFn (h d : ℕ) : ℝ := (rho h d : ℝ) / (d : ℝ)

noncomputable def hFn (h d : ℕ) : ℝ :=
  ∏ q ∈ d.primeFactors, ((q : ℝ) - (if q ∣ h then 1 else 2)) / (if q ∣ h then 1 else 2)

def SqFree (z : ℕ) : Finset ℕ := (𝒞          1 z).filter Squarefree

lemma rho_one (h : ℕ) : rho h 1 = 1 := by simp [rho]

lemma rho_pos (h d : ℕ) : 0 < rho h d := by
  unfold rho
  apply 𝓏              ; intro q _; split_ifs <;> norm_num

lemma rho_lcm_mul_gcd {h a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    rho h (Nat.lcm a b) * rho h (Nat.gcd a b) = rho h a * rho h b := by
  unfold rho
  rw [primeFactors_lcm_eq ha hb, Nat.primeFactors_gcd ha hb]
  exact 𝖌                      

lemma rho_le_card_divisors {h d : ℕ} (hd : Squarefree d) :
    rho h d ≤ d.divisors.card := by
  rw [𝕫                 hd.ne_zero]
  unfold rho
  apply 𝓾                   
  intro q hq
  have h1 : 1 ≤ d.factorization q :=
    𝓇                  (Finsupp.mem_support_iff.mp (𝓑                         d ▸ hq))
  split_ifs <;> omega

lemma rho_lcm_le_mul {h a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    rho h (Nat.lcm a b) ≤ rho h a * rho h b := by
  have h1 := rho_lcm_mul_gcd (h := h) ha hb
  have h2 := rho_pos h (Nat.gcd a b)
  nlinarith

lemma hFn_one (h : ℕ) : hFn h 1 = 1 := by simp [hFn]

lemma hFn_prime {h q : ℕ} (hq : q.Prime) :
    hFn h q = ((q : ℝ) - (if q ∣ h then 1 else 2)) / (if q ∣ h then 1 else 2) := by
  simp [hFn, hq.primeFactors]

lemma hFn_pos {h : ℕ} (hEven : Even h) (d : ℕ) : 0 < hFn h d := by
  unfold hFn
  apply 𝓏              ; intro q hq
  have hqp := 𝒥                             hq
  have h2h : 2 ∣ h := even_iff_two_dvd.mp hEven
  split_ifs with hqh
  · have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
    linarith
  · have hq3 : 3 ≤ q := by
      have hne2 : q ≠ 2 := fun h2 => hqh (h2 ▸ h2h)
      have := hqp.two_le; omega
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith

lemma hFn_mul_coprime {h a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    hFn h (a * b) = hFn h a * hFn h b := by
  unfold hFn
  rw [𝔬                    ha hb, 𝕟                ]
  rw [𝓠                   ]
  intro p hpa hpb
  have hp := 𝒥                             hpa
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ 𝔫           (𝒿                           hpa)
    (𝒿                           hpb))

lemma gFn_one (h : ℕ) : gFn h 1 = 1 := by simp [gFn, rho_one]

lemma gFn_pos {h d : ℕ} (hd : d ≠ 0) : 0 < gFn h d := by
  unfold gFn
  exact div_pos (𝒬.mpr            (rho_pos h d)) (𝒬.mpr            (𝓇                  hd))

lemma gFn_lcm_eq {h a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    gFn h (Nat.lcm a b) = gFn h a * gFn h b / gFn h (Nat.gcd a b) := by
  unfold gFn
  have hrho : (rho h (Nat.lcm a b) : ℝ) * (rho h (Nat.gcd a b) : ℝ) =
      (rho h a : ℝ) * (rho h b : ℝ) := by exact_mod_cast rho_lcm_mul_gcd ha hb
  have hmul : (Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ) = (a : ℝ) * (b : ℝ) := by
    exact_mod_cast 𝕃               a b
  have haR : (a : ℝ) ≠ 0 := 𝓿.mpr                ha
  have hbR : (b : ℝ) ≠ 0 := 𝓿.mpr                hb
  have hgR : (Nat.gcd a b : ℝ) ≠ 0 := 𝓿.mpr                (𝕝                    ha)
  have hlR : (Nat.lcm a b : ℝ) ≠ 0 := 𝓿.mpr                (𝔡               ha hb)
  have hrg : (rho h (Nat.gcd a b) : ℝ) ≠ 0 := (𝒬.mpr            (rho_pos h _)).ne'
  field_simp
  linear_combination (a : ℝ) * (b : ℝ) * hrho - (rho h a : ℝ) * (rho h b : ℝ) * hmul

lemma inv_gFn_eq_sum_hFn {h d : ℕ} (hd : Squarefree d) :
    1 / gFn h d = ∑ r ∈ d.divisors, hFn h r := by
  rw [sum_divisors_of_squarefree hd (hFn h) (hFn_one h)
    (fun _ _ ha hb hc => hFn_mul_coprime ha hb hc)]
  conv_lhs => unfold gFn rho
  rw [one_div, inv_div]
  have hd_prod : (d : ℝ) = ∏ q ∈ d.primeFactors, (q : ℝ) := by
    rw [← 𝓗            ]; exact_mod_cast (𝓒                                   hd).symm
  rw [hd_prod, 𝓗            , ← 𝓹                      ]
  apply 𝓐                 rfl; intro q hq
  have hqp := 𝒥                             hq
  rw [hFn_prime hqp]
  split_ifs
  · simp
  · simp; ring

lemma inv_gFn_hFn_eq_sum_inv_hFn {h : ℕ} (hEven : Even h) {d : ℕ} (hd : Squarefree d) :
    1 / (gFn h d * hFn h d) = ∑ k ∈ d.divisors, 1 / hFn h k := by
  have hmul : ∀ a b, a ≠ 0 → b ≠ 0 → a.Coprime b →
      1 / hFn h (a * b) = (1 / hFn h a) * (1 / hFn h b) := by
    intro a b ha hb hc; rw [hFn_mul_coprime ha hb hc]; ring
  rw [sum_divisors_of_squarefree hd (fun k => 1 / hFn h k) (by simp [hFn_one]) hmul]
  conv_lhs => unfold gFn rho hFn
  have hd_prod : (d : ℝ) = ∏ q ∈ d.primeFactors, (q : ℝ) := by
    rw [← 𝓗            ]; exact_mod_cast (𝓒                                   hd).symm
  rw [hd_prod, 𝓗            , ← 𝓹                      , ← 𝖏                      ,
      one_div, ← 𝔓                      ]
  apply 𝓐                 rfl; intro q hq
  have hqp := 𝒥                             hq
  rw [hFn_prime hqp]
  have h2h : 2 ∣ h := even_iff_two_dvd.mp hEven
  split_ifs with hqh
  · have hq1 : (q : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
      linarith
    have hq0 : (q : ℝ) ≠ 0 := (𝒬.mpr            hqp.pos).ne'
    field_simp; ring
  · have hq3 : 3 ≤ q := by
      have hne2 : q ≠ 2 := fun h2 => hqh (h2 ▸ h2h)
      have := hqp.two_le; omega
    have hq2 : (q : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      linarith
    have hq0 : (q : ℝ) ≠ 0 := (𝒬.mpr            hqp.pos).ne'
    field_simp; ring

lemma zmod_card_quad_solutions_prod (h : ℕ) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∀ (D : ℕ) [NeZero D], ∏ q ∈ S, q = D →
      (𝓛.filter           (fun a : ZMod D => a * (a + (h : ZMod D)) = 0)).card =
        ∏ q ∈ S, if q ∣ h then 1 else 2 := by
  induction S using 𝔨                   with
  | empty =>
    intro D _ hD
    rw [𝖔                ] at hD ⊢
    subst hD
    have huniv : 𝓛.filter           (fun a : ZMod 1 => a * (a + (h : ZMod 1)) = 0) = {0} := by
      ext a
      simp only [𝒜                , 𝓷              , true_and, 𝓭                   ]
      exact ⟨fun _ => Subsingleton.elim a 0, fun _ => Subsingleton.elim _ _⟩
    rw [huniv, 𝔛                    ]
  | insert p s hps ih =>
    intro D _ hD
    have hp : p.Prime := hS p (𝔗                      p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (𝔏                        hq)
    set m := ∏ q ∈ s, q
    have hm_pos : 0 < m := 𝓏               fun q hq => (hs q hq).pos
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero m := ⟨hm_pos.ne'⟩
    have hcop : p.Coprime m := by
      refine (hp.coprime_iff_not_dvd).mpr fun hdvd => ?_
      rcases (hp.prime.dvd_finsetProd_iff _).mp hdvd with ⟨q, hqs, hpq⟩
      exact hps ((𝓁                          hp (hs q hqs)).mp hpq ▸ hqs)
    rw [𝔅                  hps] at hD ⊢
    subst hD
    let e := Ċ                     hcop
    have hmul_card : (𝓛.filter           (fun a : ZMod (p * m) => a * (a + (h : ZMod (p * m))) = 0)).card =
        (𝓛.filter           (fun a : ZMod p => a * (a + (h : ZMod p)) = 0)).card *
        (𝓛.filter           (fun b : ZMod m => b * (b + (h : ZMod m)) = 0)).card := by
      rw [← 𝔩                  ]
      apply 𝔷               (fun a _ => e a)
      · intro a ha
        simp only [𝒜                , 𝓷              , true_and, 𝒷                 ] at ha ⊢
        have hmap : e (a * (a + (h : ZMod (p * m)))) = 0 := by rw [ha, map_zero]
        rw [map_mul, map_add, map_natCast] at hmap
        exact ⟨congrArg Prod.fst hmap, congrArg Prod.snd hmap⟩
      · intro a1 _ a2 _ h1; exact e.injective h1
      · intro x hx
        simp only [𝒷                 , 𝒜                , 𝓷              , true_and] at hx
        refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
        simp only [𝒜                , 𝓷              , true_and]
        apply e.injective
        rw [map_mul, map_add, map_natCast, map_zero, e.apply_symm_apply]
        exact Prod.ext hx.1 hx.2
    rw [hmul_card, ih hs m rfl]
    congr 1
    have : Fact p.Prime := ⟨hp⟩
    by_cases hph : p ∣ h
    · rw [if_pos hph]
      have hh0 : (h : ZMod p) = 0 := (𝓖                        h p).mpr hph
      have hset : 𝓛.filter           (fun a : ZMod p => a * (a + (h : ZMod p)) = 0) = {0} := by
        ext a; simp [hh0]
      rw [hset, 𝔛                    ]
    · rw [if_neg hph]
      have hhne : (h : ZMod p) ≠ 0 := mt (𝓖                        h p).mp hph
      have hne : (0 : ZMod p) ≠ -(h : ZMod p) := fun h0 => hhne (neg_eq_zero.mp h0.symm)
      have hset : 𝓛.filter           (fun a : ZMod p => a * (a + (h : ZMod p)) = 0) =
          {0, -(h : ZMod p)} := by
        ext a
        simp only [𝒜                , 𝓷              , true_and, 𝓜                ,
          𝓭                   , mul_eq_zero, add_eq_zero_iff_eq_neg]
      rw [hset, ā                hne]

lemma zmod_card_quad_solutions {h D : ℕ} (hD : Squarefree D) [NeZero D] :
    (𝓛.filter           (fun a : ZMod D => a * (a + (h : ZMod D)) = 0)).card = rho h D :=
  zmod_card_quad_solutions_prod h D.primeFactors
    (fun _q hq => 𝒥                             hq) D (𝓒                                   hD)

lemma crt_decomp_solutions (h D x : ℕ) [NeZero D] :
    ((𝒞          1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card =
      ∑ r ∈ 𝓛.filter           (fun a : ZMod D => a * (a + (h : ZMod D)) = 0),
        ((𝒞          1 x).filter (fun n : ℕ => (n : ZMod D) = r)).card := by
  set R : Finset (ZMod D) := 𝓛.filter           (fun a : ZMod D => a * (a + (h : ZMod D)) = 0)
  have hdisj : (R : Set (ZMod D)).PairwiseDisjoint
      (fun r => (𝒞          1 x).filter (fun n : ℕ => (n : ZMod D) = r)) := by
    intro r1 _ r2 _ hne
    rw [Function.onFun, 𝓠                   ]
    intro n h1 h2
    simp only [𝒜                ] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [← Ă                   hdisj]
  congr 1
  ext n
  simp only [𝒜                , 𝖜                 , R, 𝓷              , true_and]
  constructor
  · rintro ⟨hn, hdvd⟩
    refine ⟨(n : ZMod D), ?_, hn, rfl⟩
    have h0 : ((n * (n + h) : ℕ) : ZMod D) = 0 := (𝓖                        _ _).mpr hdvd
    simpa [𝔜           , 𝔵           ] using h0
  · rintro ⟨r, hr, hn, rfl⟩
    refine ⟨hn, (𝓖                        _ _).mp ?_⟩
    simpa [𝔜           , 𝔵           ] using hr

lemma crt_count_solutions_bounds (h D x : ℕ) (hD : Squarefree D) :
    (x : ℝ) * gFn h D - (rho h D : ℝ) ≤
      (((𝒞          1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card : ℝ) ∧
    (((𝒞          1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card : ℝ) ≤
      (x : ℝ) * gFn h D + (rho h D : ℝ) := by
  have hD_pos : 0 < D := 𝓇                  hD.ne_zero
  have : NeZero D := ⟨hD.ne_zero⟩
  set R : Finset (ZMod D) := 𝓛.filter           (fun a : ZMod D => a * (a + (h : ZMod D)) = 0)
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
        dsimp only [b0]; split_ifs with h0; exact le_rfl; exact le_of_lt (ą           r)
      have hb0_cast : (b0 : ZMod D) = r := by
        dsimp only [b0]; split_ifs with h0
        · rw [𝕤                ]; exact ((Ć                r).mp h0).symm
        · exact ć                     r
      let g : ℕ → ℕ := fun q => q * D + b0
      have hinj : 𝕐         g (𝒪            (x / D) : Set ℕ) := by
        intro q1 _ q2 _ heq; dsimp only [g] at heq
        exact 𝕆                          hD_pos (by omega)
      have hsub : (𝒪            (x / D)).image g ⊆ (𝒞          1 x).filter (fun n : ℕ => (n : ZMod D) = r) := by
        intro n hn
        rcases 𝓌.mp                hn with ⟨q, hq, rfl⟩
        rw [𝓆               ] at hq
        simp only [𝒜                , 𝒦             , g]
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · have : (q + 1) * D ≤ (x / D) * D := 𝔁                    D hq
          have := 𝓨                   x D
          nlinarith
        · rw [𝔵           , 𝔜           , 𝕤                , mul_zero, zero_add, hb0_cast]
      calc x / D = (𝒪            (x / D)).card := (𝓻                 _).symm
        _ = ((𝒪            (x / D)).image g).card := (𝓯                          hinj).symm
        _ ≤ ((𝒞          1 x).filter (fun n : ℕ => (n : ZMod D) = r)).card := 𝓀                   hsub
    have hnat_ge : rho h D * (x / D) ≤ ((𝒞          1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card := by
      rw [hdecomp]
      calc rho h D * (x / D) = R.card * (x / D) := by rw [hR_card]
        _ = ∑ _r ∈ R, (x / D) := by rw [𝓂               , smul_eq_mul]
        _ ≤ ∑ r ∈ R, ((𝒞          1 x).filter (fun n : ℕ => (n : ZMod D) = r)).card :=
            𝒰                 fun r _ => hfib_low r
    have hcast : (rho h D : ℝ) * ((x / D : ℕ) : ℝ) ≤
        (((𝒞          1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card : ℝ) := by exact_mod_cast hnat_ge
    have hfl : (x : ℝ) / (D : ℝ) - 1 ≤ ((x / D : ℕ) : ℝ) := by
      have h1 : x < (x / D + 1) * D := by
        have := 𝔣               x D; have := 𝖁          x hD_pos; nlinarith
      have h1R : (x : ℝ) < (((x / D : ℕ) : ℝ) + 1) * (D : ℝ) := by exact_mod_cast h1
      rw [sub_le_iff_le_add, div_le_iff₀ (𝒬.mpr            hD_pos)]; linarith
    have hmul := mul_le_mul_of_nonneg_left hfl (𝒻               (rho h D))
    have hrew : (rho h D : ℝ) * ((x : ℝ) / (D : ℝ) - 1) = (x : ℝ) * gFn h D - (rho h D : ℝ) := by
      unfold gFn; ring
    linarith
  · -- Upper bound
    have hfib_upp : ∀ r : ZMod D,
        ((𝒞          1 x).filter (fun n : ℕ => (n : ZMod D) = r)).card ≤ x / D + 1 := by
      intro r
      set F : Finset ℕ := (𝒞          1 x).filter (fun n : ℕ => (n : ZMod D) = r)
      have hinj : 𝕐         (fun n => (n - 1) / D) (F : Set ℕ) := by
        intro a ha b hb hq
        dsimp only at hq
        simp only [𝔾             , F, 𝒜                , 𝒦             ] at ha hb
        have h1 : (a - 1) % D = (b - 1) % D := by
          have ha1 : a = (a - 1) + 1 := (𝔲                  ha.1.1).symm
          have hb1 : b = (b - 1) + 1 := (𝔲                  hb.1.1).symm
          have hca : ((a - 1 : ℕ) : ZMod D) = ((b - 1 : ℕ) : ZMod D) := by
            have : ((a - 1 : ℕ) : ZMod D) + 1 = ((b - 1 : ℕ) : ZMod D) + 1 := by
              have := ha.2.trans hb.2.symm
              rw [ha1, hb1] at this; simpa [𝔵           ] using this
            exact add_right_cancel this
          exact (Ĉ                            (a - 1) (b - 1) D).mp hca
        have e1 := 𝔣               (a - 1) D
        have e2 := 𝔣               (b - 1) D
        have hmul : D * ((a - 1) / D) = D * ((b - 1) / D) := congrArg (D * ·) hq
        have ha1 : 1 ≤ a := ha.1.1
        have hb1 : 1 ≤ b := hb.1.1
        omega
      have hsub : F.image (fun n => (n - 1) / D) ⊆ 𝒪            (x / D + 1) := by
        intro k hk
        rcases 𝓌.mp                hk with ⟨n, hn, rfl⟩
        simp only [F, 𝒜                , 𝒦             ] at hn
        rw [𝓆               ]
        exact Nat.lt_succ_of_le (𝔂                    (by omega))
      calc F.card = (F.image (fun n => (n - 1) / D)).card := (𝓯                          hinj).symm
        _ ≤ (𝒪            (x / D + 1)).card := 𝓀                   hsub
        _ = x / D + 1 := 𝓻                 _
    have hnat_le : ((𝒞          1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card ≤
        rho h D * (x / D + 1) := by
      rw [hdecomp]
      calc ∑ r ∈ R, ((𝒞          1 x).filter (fun n : ℕ => (n : ZMod D) = r)).card
        _ ≤ ∑ _r ∈ R, (x / D + 1) := 𝒰                 fun r _ => hfib_upp r
        _ = R.card * (x / D + 1) := by rw [𝓂               , smul_eq_mul]
        _ = rho h D * (x / D + 1) := by rw [hR_card]
    have hcast : (((𝒞          1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card : ℝ) ≤
        (rho h D : ℝ) * (((x / D : ℕ) : ℝ) + 1) := by exact_mod_cast hnat_le
    have hdiv : ((x / D : ℕ) : ℝ) ≤ (x : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ (𝒬.mpr            hD_pos)]
      exact_mod_cast 𝓨                   x D
    calc (((𝒞          1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card : ℝ)
      _ ≤ (rho h D : ℝ) * (((x / D : ℕ) : ℝ) + 1) := hcast
      _ ≤ (rho h D : ℝ) * ((x : ℝ) / (D : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (𝒻               _)
      _ = (x : ℝ) * gFn h D + (rho h D : ℝ) := by unfold gFn; ring

lemma geom_sum_inv_le (q : ℝ) (hq : 1 < q) (Y : ℕ) :
    ∑ e ∈ 𝒪            (Y + 1), (1 / q) ^ e ≤ q / (q - 1) := by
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

lemma arith_geom_sum_le (q : ℝ) (hq : 2 < q) (z : ℕ) :
    ∑ e ∈ 𝒞          1 z, ((e : ℝ) + 1) / q ^ e ≤ (2 * q - 1) / (q - 1) ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hexact : ∀ m : ℕ, ∑ e ∈ 𝒞          1 m, ((e : ℝ) + 1) / q ^ e =
      (2 * q - 1) / (q - 1) ^ 2 -
        (((m : ℝ) + 2) * q - ((m : ℝ) + 1)) / (q ^ m * (q - 1) ^ 2) := by
    intro m
    induction m with
    | zero =>
      simp only [show 𝒞          1 0 = ∅ by decide, 𝕣               , Nat.cast_zero, pow_zero,
        one_mul]
      ring
    | succ k ih =>
      have hIcc : 𝒞          1 (k + 1) = insert (k + 1) (𝒞          1 k) := by
        ext x; simp only [𝒦             , 𝓜                ]; omega
      have hnot : k + 1 ∉ 𝒞          1 k := by simp
      rw [hIcc, 𝓬                 hnot, ih]
      have hqk : q ^ k ≠ 0 := (pow_pos hq0 k).ne'
      have hqk1 : q ^ (k + 1) = q ^ k * q := pow_succ q k
      have hq12 : (q - 1) ^ 2 ≠ 0 := (sq_pos_of_pos hq1).ne'
      rw [hqk1]; push_cast
      field_simp
      ring
  rw [hexact z]
  have hrem_nn : 0 ≤ (((z : ℝ) + 2) * q - ((z : ℝ) + 1)) / (q ^ z * (q - 1) ^ 2) := by
    apply div_nonneg
    · nlinarith [𝒻               (α := ℝ) z]
    · positivity
  linarith

lemma selberg_G_step1 (h Y : ℕ) (hh : 0 < h) (hY : 2 ≤ Y) :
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
      have hm0 : m ≠ 0 := by rw [𝒦             ] at hm; omega
      have hdisj : Disjoint (m.primeFactors \ h.primeFactors) (m.primeFactors ∩ h.primeFactors) :=
        𝖋.mono_right                     𝖞                        
      have hunion : (m.primeFactors \ h.primeFactors) ∪ (m.primeFactors ∩ h.primeFactors) =
          m.primeFactors := 𝖊                        _ _
      simp only [splitK, splitU, ← 𝕟                 hdisj, hunion]
      exact (eq_prod_primeFactors_pow hm0).symm
    have hmem : ∀ m ∈ 𝒞          1 Y, (splitK m, splitU m) ∈ Ch ×ˢ Uh := by
      intro m hm
      have hmY : m ≤ Y := (𝒦.mp              hm).2
      have hku := hsplit_eq m hm
      have hk_pos : 1 ≤ splitK m := 𝓏               fun q hq =>
        pow_pos (𝒥                             (𝔒.mp                hq).1).pos _
      have hu_pos : 1 ≤ splitU m := 𝓏               fun q hq =>
        pow_pos (𝒥                             (𝔴.mp                hq).1).pos _
      have hk_le : splitK m ≤ Y := by
        have : splitK m ≤ splitK m * splitU m := Nat.le_mul_of_pos_right _ hu_pos
        omega
      have hu_le : splitU m ≤ Y := by
        have : splitU m ≤ splitK m * splitU m := 𝔞                      _ hk_pos
        omega
      have hk_cop : (splitK m).Coprime h := by
        rw [𝓴                         ]
        by_contra hne
        obtain ⟨p, hp, hpdvd⟩ := 𝓧                        hne
        have hpk : p ∣ splitK m := dvd_trans hpdvd (𝓚                _ _)
        have hph : p ∣ h := dvd_trans hpdvd (𝓥                 _ _)
        rcases (hp.prime.dvd_finsetProd_iff _).mp hpk with ⟨q, hq, hpq⟩
        have hqp := 𝒥                             (𝔒.mp                hq).1
        have hp_eq_q : p = q :=
          (𝓁                          hp hqp).mp (hp.dvd_of_dvd_pow hpq)
        exact (𝔒.mp                hq).2 (hp_eq_q ▸ 𝓦.mpr                    ⟨hp, hph, hh.ne'⟩)
      have hu_pf : (splitU m).primeFactors ⊆ h.primeFactors := by
        intro p hp
        have hpp := 𝒥                             hp
        have hpdvd := 𝒿                           hp
        rcases (hpp.prime.dvd_finsetProd_iff _).mp hpdvd with ⟨q, hq, hpq⟩
        have hqp := 𝒥                             (𝔴.mp                hq).1
        have hp_eq_q : p = q :=
          (𝓁                          hpp hqp).mp (hpp.dvd_of_dvd_pow hpq)
        exact hp_eq_q ▸ (𝔴.mp                hq).2
      simp only [𝒷                 , Ch, Uh, 𝒜                , 𝒦             ]
      exact ⟨⟨⟨hk_pos, hk_le⟩, hk_cop⟩, ⟨⟨hu_pos, hu_le⟩, hu_pf⟩⟩
    have hinj : ∀ m1 ∈ 𝒞          1 Y, ∀ m2 ∈ 𝒞          1 Y,
        (splitK m1, splitU m1) = (splitK m2, splitU m2) → m1 = m2 := by
      intro m1 hm1 m2 hm2 heq
      rw [Prod.mk.injEq] at heq
      rw [← hsplit_eq m1 hm1, ← hsplit_eq m2 hm2, heq.1, heq.2]
    let Fp : ℕ × ℕ → ℝ := fun p => (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))
    have hprod_sum : Sh * ∑ u ∈ Uh, (1 : ℝ) / (u : ℝ) = ∑ p ∈ Ch ×ˢ Uh, Fp p := by
      rw [𝓙                 ]
      simp only [Sh, Fp]
      rw [𝓓             ]
      apply 𝒩                rfl; intro k _
      rw [𝒱             ]
      apply 𝒩                rfl; intro u _; ring
    rw [hprod_sum]
    calc ∑ m ∈ 𝒞          1 Y, (1 : ℝ) / (m : ℝ)
      _ = ∑ m ∈ 𝒞          1 Y, Fp (splitK m, splitU m) := by
          apply 𝒩                rfl; intro m hm
          dsimp only [Fp]
          conv_lhs => rw [← hsplit_eq m hm]
          push_cast; rfl
      _ = ∑ p ∈ (𝒞          1 Y).image (fun m => (splitK m, splitU m)), Fp p :=
          (𝓘                (f := Fp) hinj).symm
      _ ≤ ∑ p ∈ Ch ×ˢ Uh, Fp p := by
          apply 𝒯                                    
          · intro p hp
            rcases 𝓌.mp                hp with ⟨m, hm, rfl⟩
            exact hmem m hm
          · intro _ _ _; dsimp only [Fp]; positivity
  have hUh_le : ∑ u ∈ Uh, (1 : ℝ) / (u : ℝ) ≤ (h : ℝ) / (h.totient : ℝ) := by
    rw [div_totient_eq_prod hh.ne']
    let P := h.primeFactors
    let E := P.pi (fun _ => 𝒪            (Y + 1))
    let enc : ℕ → ∀ q ∈ P, ℕ := fun u q _ => u.factorization q
    have hu_eq : ∀ u ∈ Uh, u = ∏ q ∈ P, q ^ (u.factorization q) := by
      intro u hu
      simp only [Uh, 𝒜                , 𝒦             ] at hu
      conv_lhs => rw [eq_prod_primeFactors_pow (by omega : u ≠ 0)]
      apply 𝖍                  hu.2
      intro q _ hqu
      have : u.factorization q = 0 :=
        Finsupp.notMem_support_iff.mp (𝓑                         u ▸ hqu)
      simp [this]
    have henc_mem : ∀ u ∈ Uh, enc u ∈ E := by
      intro u hu
      simp only [Uh, 𝒜                , 𝒦             ] at hu
      rw [𝕲            ]; intro q hq; rw [𝓆               ]
      have hqp := 𝒥                             hq
      have hpow_le : q ^ (u.factorization q) ≤ u :=
        𝓃             (by omega) (𝕵               u q)
      have hlt : u.factorization q < 2 ^ (u.factorization q) :=
        𝕡                   (n := u.factorization q)
      have h2q : 2 ^ (u.factorization q) ≤ q ^ (u.factorization q) :=
        𝓅                   hqp.two_le _
      have huY : u ≤ Y := hu.1.2
      dsimp only [enc]
      omega
    have henc_val : ∀ u ∈ Uh,
        (1 : ℝ) / (u : ℝ) = ∏ q ∈ P.attach, (1 / (q.1 : ℝ)) ^ (enc u q.1 q.2) := by
      intro u hu
      have hprodR : (u : ℝ) = ∏ q ∈ P.attach, (q.1 : ℝ) ^ (enc u q.1 q.2) := by
        dsimp only [enc]
        rw [𝔯                  P (fun q => (q : ℝ) ^ (u.factorization q))]
        simp_rw [← 𝔈           ]; rw [← 𝓗            ]
        exact_mod_cast hu_eq u hu
      rw [hprodR, one_div, ← 𝔓                      ]
      apply 𝓐                 rfl; intro q _
      rw [one_div, inv_pow]
    have henc_inj : ∀ u1 ∈ Uh, ∀ u2 ∈ Uh, enc u1 = enc u2 → u1 = u2 := by
      intro u1 hu1 u2 hu2 heq
      rw [hu_eq u1 hu1, hu_eq u2 hu2]
      apply 𝓐                 rfl; intro q hq
      have := congrFun (congrFun heq q) hq
      simp only [enc] at this
      rw [this]
    let Fe : (∀ q ∈ P, ℕ) → ℝ := fun f => ∏ q ∈ P.attach, (1 / (q.1 : ℝ)) ^ (f q.1 q.2)
    calc ∑ u ∈ Uh, (1 : ℝ) / (u : ℝ)
      _ = ∑ u ∈ Uh, Fe (enc u) := 𝒩                rfl henc_val
      _ = ∑ f ∈ Uh.image enc, Fe f := (𝓘                (f := Fe) henc_inj).symm
      _ ≤ ∑ f ∈ E, Fe f := by
          apply 𝒯                                    
          · intro f hf
            rcases 𝓌.mp                hf with ⟨u, hu, rfl⟩
            exact henc_mem u hu
          · intro _ _ _; dsimp only [Fe]; exact 𝔮                  (fun _ _ => by positivity)
      _ = ∏ q ∈ P, ∑ e ∈ 𝒪            (Y + 1), (1 / (q : ℝ)) ^ e := by
          rw [𝕩              ]
      _ ≤ ∏ q ∈ P, (q : ℝ) / ((q : ℝ) - 1) := by
          apply 𝓵                  
          · intro _ _; exact 𝓍                 (fun _ _ => by positivity)
          · intro q hq
            have hq1 : (1 : ℝ) < (q : ℝ) := by
              exact_mod_cast (𝒥                             hq).one_lt
            exact geom_sum_inv_le (q : ℝ) hq1 Y
  have hSh_nn : 0 ≤ Sh := 𝓍                 (fun _ _ => by positivity)
  exact le_trans hharm (le_trans hfac_prod (mul_le_mul_of_nonneg_left hUh_le hSh_nn))

lemma selberg_G_step2 (h z : ℕ) (hEven : Even h) :
    (∑ k ∈ (𝒞          1 (𝒾        z)).filter (fun k => k.Coprime h), (1 : ℝ) / (k : ℝ)) ^ 2 ≤
      ∑ r ∈ SqFree z, 1 / hFn h r := by
  set Y := 𝒾        z
  have hY2_le : Y * Y ≤ z := 𝓰           z
  set Ch := (𝒞          1 Y).filter (fun k => k.Coprime h)
  set Sh := ∑ k ∈ Ch, (1 : ℝ) / (k : ℝ)
  set Cz := (𝒞          1 z).filter (fun n => n.Coprime h)
  have hSh2_le : Sh ^ 2 ≤ ∑ n ∈ Cz, (n.divisors.card : ℝ) / (n : ℝ) := by
    have hprod_eq : Sh ^ 2 = ∑ p ∈ Ch ×ˢ Ch, (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) := by
      rw [sq, 𝓙                 ]
      simp only [Sh]
      rw [𝓓             ]
      apply 𝒩                rfl; intro a _
      rw [𝒱             ]
      apply 𝒩                rfl; intro b _; push_cast; ring
    rw [hprod_eq]
    have hmaps : ∀ p ∈ Ch ×ˢ Ch, p.1 * p.2 ∈ Cz := by
      intro p hp
      simp only [𝒷                 , Ch, Cz, 𝒜                , 𝒦             ] at hp ⊢
      exact ⟨⟨𝔪           hp.1.1.1 hp.2.1.1, le_trans (𝔊              hp.1.1.2 hp.2.1.2) hY2_le⟩,
        hp.1.2.mul_left hp.2.2⟩
    rw [← 𝓎                               hmaps]
    apply 𝒰                ; intro n hn
    have hcongr : ∑ p ∈ (Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n),
        (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) =
        (((Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n)).card : ℝ) / (n : ℝ) := by
      rw [𝒩                rfl (fun p hp => by rw [(𝒜.mp                 hp).2])]
      rw [𝓂               , nsmul_eq_mul, mul_one_div]
    rw [hcongr]
    apply div_le_div_of_nonneg_right _ (𝒻               n)
    have hcard : ((Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n)).card ≤ n.divisors.card := by
      have hinj : 𝕐         Prod.fst
          (((Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro p1 hp1 p2 hp2 hfst
        simp only [𝔾             , 𝒜                , 𝒷                 , Ch, 𝒦             ] at hp1 hp2
        ext
        · exact hfst
        · have hmul : p1.1 * p1.2 = p1.1 * p2.2 := by rw [hp1.2, hfst, hp2.2]
          exact 𝓶                         hp1.1.1.1.1 hmul
      have hsub : ((Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n)).image Prod.fst ⊆ n.divisors := by
        intro d hd
        rcases 𝓌.mp                hd with ⟨p, hp, rfl⟩
        simp only [𝒜                ] at hp
        simp only [Cz, 𝒜                , 𝒦             ] at hn
        exact 𝒹.mpr                ⟨⟨p.2, hp.2.symm⟩, by omega⟩
      calc ((Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n)).card
        _ = (((Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n)).image Prod.fst).card :=
            (𝓯                          hinj).symm
        _ ≤ n.divisors.card := 𝓀                   hsub
    exact_mod_cast hcard
  let rad : ℕ → ℕ := fun n => ∏ q ∈ n.primeFactors, q
  set SqCop := (SqFree z).filter (fun r => r.Coprime h)
  have hrad_maps : ∀ n ∈ Cz, rad n ∈ SqCop := by
    intro n hn
    simp only [Cz, SqCop, SqFree, 𝒜                , 𝒦             ] at hn ⊢
    have hrad_pos : 1 ≤ rad n := 𝓏               fun q hq => (𝒥                             hq).pos
    have hrad_dvd : rad n ∣ n := rad_dvd_self (by omega)
    have hrad_le : rad n ≤ z := le_trans (𝓃             (by omega) hrad_dvd) hn.1.2
    exact ⟨⟨⟨hrad_pos, hrad_le⟩, rad_squarefree n⟩, hn.2.coprime_dvd_left hrad_dvd⟩
  have hfiber_le : ∀ r ∈ SqCop,
      ∑ n ∈ Cz.filter (fun n => rad n = r), (n.divisors.card : ℝ) / (n : ℝ) ≤ 1 / hFn h r := by
    intro r hr
    simp only [SqCop, SqFree, 𝒜                , 𝒦             ] at hr
    let P := r.primeFactors
    let E := P.pi (fun _ => 𝒞          1 z)
    let enc : ℕ → ∀ q ∈ P, ℕ := fun n q _ => n.factorization q
    set F := Cz.filter (fun n => rad n = r)
    have hpf_eq : ∀ n ∈ F, n.primeFactors = P := by
      intro n hn
      simp only [F, Cz, 𝒜                , 𝒦             ] at hn
      have hrad_eq : (∏ q ∈ n.primeFactors, q) = r := hn.2
      rw [← rad_primeFactors_eq n, hrad_eq]
    have henc_mem : ∀ n ∈ F, enc n ∈ E := by
      intro n hn
      have hnF := hn
      simp only [F, Cz, 𝒜                , 𝒦             ] at hnF
      rw [𝕲            ]; intro q hq; rw [𝒦             ]
      have hqn : q ∈ n.primeFactors := (hpf_eq n hn).symm ▸ hq
      have hqp := 𝒥                             hqn
      have h1 : 1 ≤ n.factorization q :=
        𝓇                  (Finsupp.mem_support_iff.mp (𝓑                         n ▸ hqn))
      have hpow : q ^ (n.factorization q) ≤ n :=
        𝓃             (by omega) (𝕵               n q)
      have hlt : n.factorization q < 2 ^ (n.factorization q) :=
        𝕡                   (n := n.factorization q)
      have h2q : 2 ^ (n.factorization q) ≤ q ^ (n.factorization q) :=
        𝓅                   hqp.two_le _
      have hnz : n ≤ z := hnF.1.1.2
      dsimp only [enc]
      exact ⟨h1, by omega⟩
    have henc_inj : ∀ n1 ∈ F, ∀ n2 ∈ F, enc n1 = enc n2 → n1 = n2 := by
      intro n1 hn1 n2 hn2 heq
      have h10 : n1 ≠ 0 := by simp only [F, Cz, 𝒜                , 𝒦             ] at hn1; omega
      have h20 : n2 ≠ 0 := by simp only [F, Cz, 𝒜                , 𝒦             ] at hn2; omega
      rw [eq_prod_primeFactors_pow h10, eq_prod_primeFactors_pow h20, hpf_eq n1 hn1, hpf_eq n2 hn2]
      apply 𝓐                 rfl; intro q hq
      have := congrFun (congrFun heq q) hq
      simp only [enc] at this
      rw [this]
    let Fe : (∀ q ∈ P, ℕ) → ℝ := fun f =>
      ∏ q ∈ P.attach, (((f q.1 q.2 : ℝ) + 1) / (q.1 : ℝ) ^ (f q.1 q.2))
    have henc_val : ∀ n ∈ F, (n.divisors.card : ℝ) / (n : ℝ) = Fe (enc n) := by
      intro n hn
      have hn0 : n ≠ 0 := by simp only [F, Cz, 𝒜                , 𝒦             ] at hn; omega
      have hpf := hpf_eq n hn
      dsimp only [Fe, enc]
      have hnum : (n.divisors.card : ℝ) = ∏ q ∈ P.attach, ((n.factorization q.1 : ℝ) + 1) := by
        rw [𝔯                  P (fun q => ((n.factorization q : ℝ) + 1)), 𝕫                 hn0, hpf, 𝓗            ]
        apply 𝓐                 rfl; intro q _; push_cast; rfl
      have hden : (n : ℝ) = ∏ q ∈ P.attach, (q.1 : ℝ) ^ (n.factorization q.1) := by
        rw [𝔯                  P (fun q => (q : ℝ) ^ (n.factorization q))]
        simp_rw [← 𝔈           ]; rw [← 𝓗            ]
        have hnat := eq_prod_primeFactors_pow hn0
        rw [hpf] at hnat
        exact_mod_cast hnat
      rw [hnum, hden, ← 𝓹                      ]
    calc ∑ n ∈ F, (n.divisors.card : ℝ) / (n : ℝ)
      _ = ∑ n ∈ F, Fe (enc n) := 𝒩                rfl henc_val
      _ = ∑ f ∈ F.image enc, Fe f := (𝓘                (f := Fe) henc_inj).symm
      _ ≤ ∑ f ∈ E, Fe f := by
          apply 𝒯                                    
          · intro f hf
            rcases 𝓌.mp                hf with ⟨n, hn, rfl⟩
            exact henc_mem n hn
          · intro _ _ _; dsimp only [Fe]; exact 𝔮                  (fun _ _ => by positivity)
      _ = ∏ q ∈ P, ∑ e ∈ 𝒞          1 z, ((e : ℝ) + 1) / (q : ℝ) ^ e := by
          rw [𝕩              ]
      _ ≤ ∏ q ∈ P, 2 / ((q : ℝ) - 2) := by
          apply 𝓵                  
          · intro _ _; exact 𝓍                 (fun _ _ => by positivity)
          · intro q hq
            have hqp := 𝒥                             hq
            have hq_not_dvd : ¬ q ∣ h := fun hqh =>
              hqp.not_dvd_one (hr.2.gcd_eq_one ▸ 𝔫           (𝒿                           hq) hqh)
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
          rw [one_div, ← 𝔓                      ]
          apply 𝓐                 rfl; intro q hq
          have hqp := 𝒥                             hq
          have hq_not_dvd : ¬ q ∣ h := fun hqh =>
            hqp.not_dvd_one (hr.2.gcd_eq_one ▸ 𝔫           (𝒿                           hq) hqh)
          rw [if_neg hq_not_dvd, inv_div]
  calc Sh ^ 2 ≤ ∑ n ∈ Cz, (n.divisors.card : ℝ) / (n : ℝ) := hSh2_le
    _ = ∑ r ∈ SqCop, ∑ n ∈ Cz.filter (fun n => rad n = r), (n.divisors.card : ℝ) / (n : ℝ) :=
        (𝓎                               hrad_maps _).symm
    _ ≤ ∑ r ∈ SqCop, 1 / hFn h r := 𝒰                 hfiber_le
    _ ≤ ∑ r ∈ SqFree z, 1 / hFn h r :=
        𝒯                                     (𝓮                    _ _)
          (fun r _ _ => (div_pos one_pos (hFn_pos hEven r)).le)

lemma selberg_G_lower_bound (h z : ℕ) (hh : 0 < h) (hEven : Even h) (hz : 4 ≤ z) :
    ((h.totient : ℝ) / (h : ℝ)) ^ 2 * (𝒢        ((𝒾        z : ℕ) : ℝ)) ^ 2 ≤
      ∑ r ∈ SqFree z, 1 / hFn h r := by
  set Y := 𝒾        z
  have hY2 : 2 ≤ Y := by rw [𝓱          ]; omega
  set Sh := ∑ k ∈ (𝒞          1 Y).filter (fun k => k.Coprime h), (1 : ℝ) / (k : ℝ)
  have hStep1 := selberg_G_step1 h Y hh hY2
  have hStep2 := selberg_G_step2 h z hEven
  have hht_pos : 0 < (h.totient : ℝ) := 𝒬.mpr            (𝕁.mpr               hh)
  have hh_pos : 0 < (h : ℝ) := 𝒬.mpr            hh
  have hlogY_nn : 0 ≤ 𝒢        (Y : ℝ) := 𝔃               (by exact_mod_cast (by omega : 1 ≤ Y))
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

noncomputable def selbergG (h z : ℕ) : ℝ := ∑ r ∈ SqFree z, 1 / hFn h r

noncomputable def selbergLam (h z d : ℕ) : ℝ :=
  if d ∈ SqFree z then
    (muSq d / (gFn h d * selbergG h z)) * ∑ r ∈ (SqFree z).filter (fun r => d ∣ r), 1 / hFn h r
  else 0

lemma selbergG_pos {h z : ℕ} (hEven : Even h) (hz : 1 ≤ z) : 0 < selbergG h z := by
  have h1_mem : 1 ∈ SqFree z := by
    simp only [SqFree, 𝒜                , 𝒦             ]
    exact ⟨⟨le_rfl, hz⟩, squarefree_one⟩
  have h1 : 0 < 1 / hFn h 1 := div_pos one_pos (hFn_pos hEven 1)
  have hle : 1 / hFn h 1 ≤ selbergG h z :=
    𝕙                    (fun r _ => (div_pos one_pos (hFn_pos hEven r)).le) h1_mem
  linarith

lemma selbergLam_one {h z : ℕ} (hEven : Even h) (hz : 1 ≤ z) : selbergLam h z 1 = 1 := by
  have h1_mem : 1 ∈ SqFree z := by
    simp only [SqFree, 𝒜                , 𝒦             ]
    exact ⟨⟨le_rfl, hz⟩, squarefree_one⟩
  have hG_pos := selbergG_pos hEven hz
  simp only [selbergLam, if_pos h1_mem, muSq_one, gFn_one, one_mul, one_dvd, 𝖟                 ]
  change 1 / selbergG h z * selbergG h z = 1
  exact one_div_mul_cancel hG_pos.ne'

lemma selbergLam_abs_le_one {h z : ℕ} (hEven : Even h) (hz : 1 ≤ z)
    {d : ℕ} (hd : d ∈ SqFree z) : |selbergLam h z d| ≤ 1 := by
  have hd' := hd
  simp only [SqFree, 𝒜                , 𝒦             ] at hd'
  have hG_pos := selbergG_pos hEven hz
  simp only [selbergLam, if_pos hd]
  have hmu_abs : |muSq d| = 1 := by simp [muSq]
  have hg_pos : 0 < gFn h d := gFn_pos (by omega)
  have hsum_nn : 0 ≤ ∑ r ∈ (SqFree z).filter (fun r => d ∣ r), 1 / hFn h r :=
    𝓍                 fun r _ => (div_pos one_pos (hFn_pos hEven r)).le
  rw [abs_mul, abs_div, hmu_abs, abs_of_pos (mul_pos hg_pos hG_pos), abs_of_nonneg hsum_nn]
  have hfactor : ∑ r ∈ (SqFree z).filter (fun r => d ∣ r), 1 / hFn h r =
      (1 / hFn h d) * ∑ m ∈ (SqFree (z / d)).filter (fun m => m.Coprime d), 1 / hFn h m := by
    rw [𝒱             ]
    apply 𝔹              (fun r _ => r / d)
    · intro r hr
      simp only [𝒜                , SqFree, 𝒦             ] at hr ⊢
      have hdm : d * (r / d) = r := 𝒴                   hr.2
      have hm1 : 1 ≤ r / d := 𝓲           (𝓃             (by omega) hr.2) (by omega)
      have hmle : r / d ≤ z / d := 𝔂                    hr.1.1.2
      have hmsq : Squarefree (r / d) := hr.1.2.squarefree_of_dvd ⟨d, by linarith [hdm]⟩
      have hmcop : (r / d).Coprime d := by
        rw [𝓴                         ]
        by_contra hne
        obtain ⟨p, hp, hpdvd⟩ := 𝓧                        hne
        exact hp.not_isUnit (hr.1.2 p (hdm ▸ 𝕂              
          (dvd_trans hpdvd (𝓥                 _ _)) (dvd_trans hpdvd (𝓚                _ _))))
      exact ⟨⟨⟨hm1, hmle⟩, hmsq⟩, hmcop⟩
    · intro r1 hr1 r2 hr2 hq
      simp only [𝒜                ] at hr1 hr2
      rw [← 𝒴                   hr1.2, ← 𝒴                   hr2.2, hq]
    · intro m hm
      simp only [𝒜                , SqFree, 𝒦             ] at hm
      refine ⟨d * m, ?_, 𝕕                       m (by omega)⟩
      simp only [𝒜                , SqFree, 𝒦             ]
      have hdm_le : d * m ≤ z :=
        le_trans (𝓈                   d hm.1.1.2) (𝕻              z d)
      have hdm_sq : Squarefree (d * m) :=
        (𝕥                  hm.2.symm).mpr ⟨hd'.2, hm.1.2⟩
      exact ⟨⟨⟨𝔪           (by omega) hm.1.1.1, hdm_le⟩, hdm_sq⟩, dvd_mul_right d m⟩
    · intro r hr
      simp only [𝒜                , SqFree, 𝒦             ] at hr
      have hdm : d * (r / d) = r := 𝒴                   hr.2
      have hm0 : r / d ≠ 0 := (𝓲           (𝓃             (by omega) hr.2) (by omega)).ne'
      have hmcop : d.Coprime (r / d) := by
        rw [𝓴                         ]
        by_contra hne
        obtain ⟨p, hp, hpdvd⟩ := 𝓧                        hne
        exact hp.not_isUnit (hr.1.2 p (hdm ▸ 𝕂              
          (dvd_trans hpdvd (𝓚                _ _)) (dvd_trans hpdvd (𝓥                 _ _))))
      conv_lhs => rw [← hdm, hFn_mul_coprime (by omega) hm0 hmcop]
      ring
  rw [hfactor, show 1 / (gFn h d * selbergG h z) * ((1 / hFn h d) *
      ∑ m ∈ (SqFree (z / d)).filter (fun m => m.Coprime d), 1 / hFn h m) =
      ((1 / (gFn h d * hFn h d)) *
      ∑ m ∈ (SqFree (z / d)).filter (fun m => m.Coprime d), 1 / hFn h m) / selbergG h z by ring]
  rw [div_le_one hG_pos, inv_gFn_hFn_eq_sum_inv_hFn hEven hd'.2]
  set S2 := (SqFree (z / d)).filter (fun m => m.Coprime d)
  rw [𝓓             ]
  have hprod_sum : ∑ k ∈ d.divisors, (1 / hFn h k) * ∑ m ∈ S2, 1 / hFn h m =
      ∑ p ∈ d.divisors ×ˢ S2, 1 / hFn h (p.1 * p.2) := by
    rw [𝓙                 ]
    apply 𝒩                rfl; intro k hk
    rw [𝒱             ]
    apply 𝒩                rfl; intro m hm
    simp only [S2, 𝒜                , SqFree, 𝒦             ] at hm
    have hk0 : k ≠ 0 := (𝒳                       hk).ne'
    have hm0 : m ≠ 0 := by omega
    have hcop : k.Coprime m := hm.2.symm.coprime_dvd_left (𝒵                       hk)
    rw [hFn_mul_coprime hk0 hm0 hcop]; ring
  rw [hprod_sum]
  have hinj : ∀ p1 ∈ d.divisors ×ˢ S2, ∀ p2 ∈ d.divisors ×ˢ S2, p1.1 * p1.2 = p2.1 * p2.2 → p1 = p2 := by
    intro p1 hp1 p2 hp2 heq
    simp only [𝒷                 , S2, 𝒜                , SqFree, 𝒦             ] at hp1 hp2
    have h1d : p1.1 ∣ d := 𝒵                       hp1.1
    have h2d : p2.1 ∣ d := 𝒵                       hp2.1
    have hk1 : p1.1 = Nat.gcd (p1.1 * p1.2) d := by
      rw [𝔧                                p1.1 hp1.2.2, 𝕸               h1d]
    have hk2 : p2.1 = Nat.gcd (p2.1 * p2.2) d := by
      rw [𝔧                                p2.1 hp2.2.2, 𝕸               h2d]
    have hfst : p1.1 = p2.1 := by rw [hk1, hk2, heq]
    ext
    · exact hfst
    · rw [hfst] at heq
      exact 𝓶                         (𝒳                       hp2.1) heq
  have hsub : (d.divisors ×ˢ S2).image (fun p => p.1 * p.2) ⊆ SqFree z := by
    intro r hr
    rcases 𝓌.mp                hr with ⟨p, hp, rfl⟩
    simp only [𝒷                 , S2, 𝒜                , SqFree, 𝒦             ] at hp ⊢
    have h1d := 𝒵                       hp.1
    have hk_le : p.1 ≤ d := 𝓃             (by omega) h1d
    have hkm_le : p.1 * p.2 ≤ z :=
      le_trans (𝔊              hk_le hp.2.1.1.2) (𝕻              z d)
    have hk_sq : Squarefree p.1 := hd'.2.squarefree_of_dvd h1d
    have hcop : p.1.Coprime p.2 := hp.2.2.symm.coprime_dvd_left h1d
    exact ⟨⟨𝔪           (𝒳                       hp.1) hp.2.1.1.1, hkm_le⟩,
      (𝕥                  hcop).mpr ⟨hk_sq, hp.2.1.2⟩⟩
  calc ∑ p ∈ d.divisors ×ˢ S2, 1 / hFn h (p.1 * p.2)
    _ = ∑ r ∈ (d.divisors ×ˢ S2).image (fun p => p.1 * p.2), 1 / hFn h r :=
        (𝓘                (f := fun r => 1 / hFn h r) hinj).symm
    _ ≤ selbergG h z := 𝒯                                     hsub
        (fun r _ _ => (div_pos one_pos (hFn_pos hEven r)).le)

lemma selberg_main_quad {h z : ℕ} (hEven : Even h) (hz : 1 ≤ z) :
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
      simp only [SqFree, 𝒜                , 𝒦             ] at hd1 hd2
      rw [gFn_lcm_eq (by omega) (by omega)]
      have hgcd_sq : Squarefree (Nat.gcd d1 d2) := hd1.2.squarefree_of_dvd (𝓚                _ _)
      have hinv := inv_gFn_eq_sum_hFn (h := h) hgcd_sq
      have hfilt : (SqFree z).filter (fun r => r ∣ d1 ∧ r ∣ d2) = (Nat.gcd d1 d2).divisors := by
        ext r
        simp only [𝒜                , SqFree, 𝒦             , 𝒹               ,
          Nat.dvd_gcd_iff, ne_eq, 𝕝                    (by omega : d1 ≠ 0), not_false_eq_true, and_true]
        constructor
        · exact fun h => h.2
        · rintro ⟨hr1, hr2⟩
          refine ⟨⟨⟨𝔦                     hr1 (by omega),
            le_trans (𝓃             (by omega) hr1) hd1.1.2⟩,
            hd1.2.squarefree_of_dvd hr1⟩, hr1, hr2⟩
      rw [← 𝒲                , hfilt, ← 𝓓             , ← 𝓓             , ← hinv]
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
          rw [𝓉              ]
          trans ∑ d2 ∈ SqFree z, ∑ r ∈ SqFree z, ∑ d1 ∈ SqFree z,
              if r ∣ d1 ∧ r ∣ d2 then
                hFn h r * (selbergLam h z d1 * gFn h d1) * (selbergLam h z d2 * gFn h d2) else 0
          · apply 𝒩                rfl; intro d2 _; exact 𝓉              
          · rw [𝓉              ]
            apply 𝒩                rfl; intro r _; exact 𝓉              
      _ = ∑ r ∈ SqFree z, hFn h r *
            (∑ d ∈ (SqFree z).filter (fun d => r ∣ d), selbergLam h z d * gFn h d) ^ 2 := by
          apply 𝒩                rfl; intro r _
          simp only [sq, 𝒲                ]
          rw [𝓓             , 𝒱             ]
          apply 𝒩                rfl; intro d1 _
          rw [𝒱             , 𝒱             ]
          apply 𝒩                rfl; intro d2 _
          by_cases h1 : r ∣ d1 <;> by_cases h2 : r ∣ d2 <;> simp [h1, h2]; ring
  rw [h1]
  have hinner : ∀ r ∈ SqFree z,
      ∑ d ∈ (SqFree z).filter (fun d => r ∣ d), selbergLam h z d * gFn h d =
        muSq r / (selbergG h z * hFn h r) := by
    intro r hr
    have hr' := hr
    simp only [SqFree, 𝒜                , 𝒦             ] at hr'
    have hterm : ∀ d ∈ (SqFree z).filter (fun d => r ∣ d),
        selbergLam h z d * gFn h d =
          (1 / selbergG h z) * (muSq d * ∑ u ∈ (SqFree z).filter (fun u => d ∣ u), 1 / hFn h u) := by
      intro d hd
      have hd_mem := (𝒜.mp                 hd).1
      have hd0 : d ≠ 0 := by
        simp only [SqFree, 𝒜                , 𝒦             ] at hd_mem; omega
      simp only [selbergLam, if_pos hd_mem]
      have hgne := (gFn_pos (h := h) hd0).ne'
      field_simp
    rw [𝒩                rfl hterm, ← 𝒱             ]
    have hswap : ∑ d ∈ (SqFree z).filter (fun d => r ∣ d),
        muSq d * ∑ u ∈ (SqFree z).filter (fun u => d ∣ u), 1 / hFn h u =
        ∑ u ∈ (SqFree z).filter (fun u => r ∣ u),
          (1 / hFn h u) * ∑ d ∈ (SqFree z).filter (fun d => r ∣ d ∧ d ∣ u), muSq d := by
      have hL : ∑ d ∈ (SqFree z).filter (fun d => r ∣ d),
          muSq d * ∑ u ∈ (SqFree z).filter (fun u => d ∣ u), 1 / hFn h u =
          ∑ d ∈ SqFree z, ∑ u ∈ SqFree z, if r ∣ d ∧ d ∣ u then muSq d * (1 / hFn h u) else 0 := by
        rw [𝒲                ]
        apply 𝒩                rfl; intro d _
        by_cases hrd : r ∣ d
        · rw [if_pos hrd, 𝒱             , 𝒲                ]
          apply 𝒩                rfl; intro u _
          by_cases hdu : d ∣ u <;> simp [hrd, hdu]
        · rw [if_neg hrd, 𝔭                 ]
          intro u _; simp [hrd]
      have hR : ∑ u ∈ (SqFree z).filter (fun u => r ∣ u),
          (1 / hFn h u) * ∑ d ∈ (SqFree z).filter (fun d => r ∣ d ∧ d ∣ u), muSq d =
          ∑ u ∈ SqFree z, ∑ d ∈ SqFree z, if r ∣ d ∧ d ∣ u then muSq d * (1 / hFn h u) else 0 := by
        rw [𝒲                ]
        apply 𝒩                rfl; intro u _
        by_cases hru : r ∣ u
        · rw [if_pos hru, 𝒱             , 𝒲                ]
          apply 𝒩                rfl; intro d _
          by_cases h1 : r ∣ d ∧ d ∣ u
          · simp [h1, mul_comm]
          · simp [h1]
        · rw [if_neg hru, 𝔭                 ]
          intro d _
          have hnot : ¬ (r ∣ d ∧ d ∣ u) := fun ⟨a, b⟩ => hru (dvd_trans a b)
          simp [hnot]
      rw [hL, hR, 𝓉              ]
    rw [hswap]
    have hmob : ∀ u ∈ (SqFree z).filter (fun u => r ∣ u),
        ∑ d ∈ (SqFree z).filter (fun d => r ∣ d ∧ d ∣ u), muSq d =
        if u = r then muSq r else 0 := by
      intro u hu
      simp only [𝒜                , SqFree, 𝒦             ] at hu
      set m := u / r
      have hrm : r * m = u := 𝒴                   hu.2
      have hm0 : m ≠ 0 := (𝓲           (𝓃             (by omega) hu.2) (by omega)).ne'
      have hmsq : Squarefree m := hu.1.2.squarefree_of_dvd ⟨r, by linarith [hrm]⟩
      have hrcop : r.Coprime m := by
        rw [𝓴                         ]
        by_contra hne
        obtain ⟨p, hp, hpdvd⟩ := 𝓧                        hne
        exact hp.not_isUnit (hu.1.2 p (hrm ▸ 𝕂              
          (dvd_trans hpdvd (𝓚                _ _)) (dvd_trans hpdvd (𝓥                 _ _))))
      have hsum_eq : ∑ d ∈ (SqFree z).filter (fun d => r ∣ d ∧ d ∣ u), muSq d =
          muSq r * ∑ k ∈ m.divisors, muSq k := by
        rw [𝒱             ]
        apply 𝔹              (fun d _ => d / r)
        · intro d hd
          simp only [𝒜                ] at hd
          refine 𝒹.mpr                ⟨?_, hm0⟩
          have hd_eq : r * (d / r) = d := 𝒴                   hd.2.1
          have : r * (d / r) ∣ r * m := by rw [hd_eq, hrm]; exact hd.2.2
          exact (𝔔                        (show 0 < r by omega)).mp this
        · intro d1 hd1 d2 hd2 hq
          simp only [𝒜                ] at hd1 hd2
          rw [← 𝒴                   hd1.2.1, ← 𝒴                   hd2.2.1, hq]
        · intro k hk
          have hkm := 𝒵                       hk
          have hk_pos := 𝒳                       hk
          refine ⟨r * k, ?_, 𝕕                       k (by omega)⟩
          simp only [𝒜                , SqFree, 𝒦             ]
          have hrk_dvd : r * k ∣ u := hrm ▸ Nat.mul_dvd_mul_left r hkm
          exact ⟨⟨⟨𝔪           (by omega) hk_pos,
            le_trans (𝓃             (by omega) hrk_dvd) hu.1.1.2⟩,
            hu.1.2.squarefree_of_dvd hrk_dvd⟩, dvd_mul_right r k, hrk_dvd⟩
        · intro d hd
          simp only [𝒜                ] at hd
          have hd_eq : r * (d / r) = d := 𝒴                   hd.2.1
          have hk_dvd : d / r ∣ m :=
            (𝔔                        (show 0 < r by omega)).mp (by rw [hd_eq, hrm]; exact hd.2.2)
          have hk0 : d / r ≠ 0 := (𝔦                     hk_dvd (𝓇                  hm0)).ne'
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
      rw [𝖇                    r]
      · simp
      · intro u _ hne; simp [hne]
      · intro hnot; exfalso; exact hnot (𝒜.mpr                 ⟨hr, dvd_rfl⟩)
    rw [hsingle]; ring
  calc ∑ r ∈ SqFree z, hFn h r *
        (∑ d ∈ (SqFree z).filter (fun d => r ∣ d), selbergLam h z d * gFn h d) ^ 2
    _ = ∑ r ∈ SqFree z, hFn h r * (muSq r / (selbergG h z * hFn h r)) ^ 2 :=
        𝒩                rfl fun r hr => by rw [hinner r hr]
    _ = (1 / (selbergG h z) ^ 2) * ∑ r ∈ SqFree z, 1 / hFn h r := by
        rw [𝒱             ]
        apply 𝒩                rfl; intro r _
        have hpos := (hFn_pos hEven r).ne'
        have hGne := hG_pos.ne'
        have hmu2 := muSq_sq r
        rw [div_pow, hmu2]; field_simp
    _ = 1 / selbergG h z := by
        change (1 / (selbergG h z) ^ 2) * selbergG h z = 1 / selbergG h z
        field_simp

lemma selberg_err_bound (h z : ℕ) (hz : 1 ≤ z) :
    ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h (Nat.lcm d1 d2) : ℝ) ≤
      (z : ℝ) ^ 2 * (𝒢        (z : ℝ) + 1) ^ 2 := by
  have h1 : ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h (Nat.lcm d1 d2) : ℝ) ≤
      (∑ d ∈ 𝒞          1 z, (d.divisors.card : ℝ)) ^ 2 := by
    calc ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h (Nat.lcm d1 d2) : ℝ)
      _ ≤ ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h d1 : ℝ) * (rho h d2 : ℝ) := by
          apply 𝒰                ; intro d1 hd1
          apply 𝒰                ; intro d2 hd2
          have hd10 : d1 ≠ 0 := (𝒜.mp                 hd1).2.ne_zero
          have hd20 : d2 ≠ 0 := (𝒜.mp                 hd2).2.ne_zero
          exact_mod_cast rho_lcm_le_mul (h := h) hd10 hd20
      _ = (∑ d ∈ SqFree z, (rho h d : ℝ)) ^ 2 := by
          rw [sq, 𝓓             ]; apply 𝒩                rfl; intro d1 _; rw [𝒱             ]
      _ ≤ (∑ d ∈ 𝒞          1 z, (d.divisors.card : ℝ)) ^ 2 := by
          apply pow_le_pow_left₀ (𝓍                 (fun _ _ => 𝒻               _))
          calc ∑ d ∈ SqFree z, (rho h d : ℝ)
            _ ≤ ∑ d ∈ SqFree z, (d.divisors.card : ℝ) :=
                𝒰                 fun d hd => by exact_mod_cast rho_le_card_divisors (𝒜.mp                 hd).2
            _ ≤ ∑ d ∈ 𝒞          1 z, (d.divisors.card : ℝ) :=
                𝒯                                     (𝓮                    _ _)
                  (fun _ _ _ => 𝒻               _)
  have hdiv_sum : ∑ d ∈ 𝒞          1 z, (d.divisors.card : ℝ) ≤
      (z : ℝ) * (𝒢        (z : ℝ) + 1) := by
    have hcount : ∑ d ∈ 𝒞          1 z, (d.divisors.card : ℝ) =
        ∑ a ∈ 𝒞          1 z, (((𝒞          1 z).filter (fun d => a ∣ d)).card : ℝ) := by
      have h1 : ∀ d ∈ 𝒞          1 z, (d.divisors.card : ℝ) =
          ∑ a ∈ 𝒞          1 z, if a ∣ d then (1 : ℝ) else 0 := by
        intro d hd
        rw [𝒦             ] at hd
        rw [← 𝒲                , 𝓂               , nsmul_eq_mul, mul_one]
        congr 1; congr 1; ext a
        have hd0 : d ≠ 0 := by omega
        simp only [𝒜                , 𝒦             , 𝒹               , hd0, ne_eq,
          not_false_eq_true, and_true]
        exact ⟨fun h => ⟨⟨𝔦                     h (by omega), le_trans (𝓃             (by omega) h) hd.2⟩, h⟩,
          fun h => h.2⟩
      rw [𝒩                rfl h1, 𝓉              ]
      apply 𝒩                rfl; intro a _
      rw [← 𝒲                , 𝓂               , nsmul_eq_mul, mul_one]
    rw [hcount]
    calc ∑ a ∈ 𝒞          1 z, (((𝒞          1 z).filter (fun d => a ∣ d)).card : ℝ)
      _ ≤ ∑ a ∈ 𝒞          1 z, (z : ℝ) / (a : ℝ) := by
          apply 𝒰                ; intro a ha
          exact card_multiples_Icc_le z a (𝒦.mp              ha).1
      _ = (z : ℝ) * ∑ a ∈ 𝒞          1 z, (1 : ℝ) / (a : ℝ) := by
          rw [𝒱             ]; apply 𝒩                rfl; intro a _; ring
      _ ≤ (z : ℝ) * (𝒢        (z : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_upper_bound z hz) (𝒻               z)
  calc ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h (Nat.lcm d1 d2) : ℝ)
    _ ≤ (∑ d ∈ 𝒞          1 z, (d.divisors.card : ℝ)) ^ 2 := h1
    _ ≤ ((z : ℝ) * (𝒢        (z : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ (𝓍                 (fun _ _ => 𝒻               _)) hdiv_sum 2
    _ = (z : ℝ) ^ 2 * (𝒢        (z : ℝ) + 1) ^ 2 := by ring

lemma selberg_roots_log (x : ℕ) (hx : 1000000 ^ 4 ≤ x) :
    let z := 𝒾        (𝒾        x)
    let Y := 𝒾        z
    let W := 𝒾        Y
    1000000 ≤ z ∧ 1000 ≤ Y ∧ 31 ≤ W ∧ z ^ 4 ≤ x ∧ Y ^ 2 ≤ z ∧ W ^ 2 ≤ Y ∧ 2 ≤ x ∧
      𝒢        (x : ℝ) / 10 ≤ 𝒢        (Y : ℝ) ∧ 𝒢        (x : ℝ) ≤ 24 * (W : ℝ) := by
  intro z Y W
  have hz_ge : 1000000 ≤ z := by
    have h1 : 1000000 ^ 2 ≤ 𝒾        x := by
      rw [𝓱          ]
      calc 1000000 ^ 2 * 1000000 ^ 2 = 1000000 ^ 4 := by ring
        _ ≤ x := hx
    rw [𝓱          ]
    calc 1000000 * 1000000 = 1000000 ^ 2 := by ring
      _ ≤ 𝒾        x := h1
  have hY_ge : 1000 ≤ Y := by
    rw [𝓱          ]; exact le_trans (by norm_num) hz_ge
  have hW_ge : 31 ≤ W := by
    rw [𝓱          ]; exact le_trans (by norm_num) hY_ge
  have hz4_le : z ^ 4 ≤ x := by
    have ha : z ^ 2 ≤ 𝒾        x := by have := 𝓰           (𝒾        x); nlinarith
    have hb : (𝒾        x) ^ 2 ≤ x := by have := 𝓰           x; nlinarith
    calc z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ ≤ (𝒾        x) ^ 2 := 𝓅                   ha 2
      _ ≤ x := hb
  have hx_ge_2 : 2 ≤ x := by
    have : 2 ≤ z ^ 4 := by
      calc 2 ≤ 1000000 := by norm_num
        _ ≤ z := hz_ge
        _ ≤ z ^ 4 := le_self_pow₀ (by omega) (by norm_num)
    omega
  clear hx
  have hY2_le : Y ^ 2 ≤ z := by have := 𝓰           z; nlinarith
  have hW2_le : W ^ 2 ≤ Y := by have := 𝓰           Y; nlinarith
  have hx_lt_Y10 : x < Y ^ 10 := by
    have h1 : x < (𝒾        x + 1) ^ 2 := by have := 𝓩                x; nlinarith
    have h2 : 𝒾        x + 1 ≤ (z + 1) ^ 2 := by have := 𝓩                (𝒾        x); nlinarith
    have h3 : z + 1 ≤ (Y + 1) ^ 2 := by have := 𝓩                z; nlinarith
    have hx_lt_z4 : x < (z + 1) ^ 4 :=
      lt_of_lt_of_le h1 (by calc (𝒾        x + 1) ^ 2 ≤ ((z + 1) ^ 2) ^ 2 := 𝓅                   h2 2
        _ = (z + 1) ^ 4 := by ring)
    have hY1_le : Y + 1 ≤ 2 * Y := by omega
    calc x < (z + 1) ^ 4 := hx_lt_z4
      _ ≤ ((Y + 1) ^ 2) ^ 4 := 𝓅                   h3 4
      _ = (Y + 1) ^ 8 := by ring
      _ ≤ (2 * Y) ^ 8 := 𝓅                   hY1_le 8
      _ = 256 * Y ^ 8 := by ring
      _ ≤ Y ^ 2 * Y ^ 8 := 𝔁                    _ (by nlinarith)
      _ = Y ^ 10 := by ring
  have hY_lt_W2 : Y < 2 * W ^ 2 := by
    have h1 : Y < (W + 1) ^ 2 := by have := 𝓩                Y; nlinarith
    nlinarith
  have hx_lt_W24 : x < W ^ 24 := by
    have hW4 : 1024 ≤ W ^ 4 := by
      have : 32 ≤ W ^ 2 := by nlinarith
      calc 1024 = 32 * 32 := by norm_num
        _ ≤ W ^ 2 * W ^ 2 := 𝔊              this this
        _ = W ^ 4 := by ring
    calc x < Y ^ 10 := hx_lt_Y10
      _ ≤ (2 * W ^ 2) ^ 10 := 𝓅                   hY_lt_W2.le 10
      _ = 1024 * W ^ 20 := by ring
      _ ≤ W ^ 4 * W ^ 20 := 𝔁                    _ hW4
      _ = W ^ 24 := by ring
  have hlogY_ge : 𝒢        (x : ℝ) / 10 ≤ 𝒢        (Y : ℝ) := by
    have h := 𝒽               (𝒬.mpr            (by omega))
      (by exact_mod_cast hx_lt_Y10.le : (x : ℝ) ≤ (Y : ℝ) ^ 10)
    rw [𝓋           ] at h; norm_num at h; linarith
  have hlogx_le_W : 𝒢        (x : ℝ) ≤ 24 * (W : ℝ) := by
    have h := 𝒽               (𝒬.mpr            (by omega))
      (by exact_mod_cast hx_lt_W24.le : (x : ℝ) ≤ (W : ℝ) ^ 24)
    rw [𝓋           ] at h
    have hWlog := 𝓔                          (𝒬.mpr            (by omega : 0 < W))
    norm_num at h; linarith
  exact ⟨hz_ge, hY_ge, hW_ge, hz4_le, hY2_le, hW2_le, hx_ge_2, hlogY_ge, hlogx_le_W⟩

lemma selberg_roots_err (x z Y W : ℕ)
    (hz_ge : 1000000 ≤ z) (hY_ge : 1000 ≤ Y) (hW_ge : 31 ≤ W)
    (hz4_le : z ^ 4 ≤ x) (hY2_le : Y ^ 2 ≤ z) (hW2_le : W ^ 2 ≤ Y)
    (hx_ge_2 : 2 ≤ x) (hlogx_le_W : 𝒢        (x : ℝ) ≤ 24 * (W : ℝ)) :
    (z : ℝ) ≤ (x : ℝ) / (𝒢        (x : ℝ)) ^ 2 ∧
      (z : ℝ) ^ 2 * (𝒢        (z : ℝ) + 1) ^ 2 ≤ (x : ℝ) / (𝒢        (x : ℝ)) ^ 2 := by
  have hlogx_pos : 0 < 𝒢        (x : ℝ) := 𝓣            (by exact_mod_cast (by omega : 1 < x))
  constructor
  · rw [le_div_iff₀ (sq_pos_of_pos hlogx_pos)]
    have hlog2 : (𝒢        (x : ℝ)) ^ 2 ≤ (24 * (W : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogx_pos.le hlogx_le_W 2
    have hnat : z * (576 * W ^ 2) ≤ x := by
      have h1 : 576 * W ^ 2 ≤ z := by
        have : 576 * W ^ 2 ≤ 576 * Y := 𝓈                   576 hW2_le
        have : 576 * Y ≤ Y ^ 2 := by nlinarith
        omega
      have hz2_le_z4 : z ^ 2 ≤ z ^ 4 := by
        have : 1 ≤ z ^ 2 := by nlinarith
        calc z ^ 2 = z ^ 2 * 1 := (mul_one _).symm
          _ ≤ z ^ 2 * z ^ 2 := 𝓈                   _ this
          _ = z ^ 4 := by ring
      calc z * (576 * W ^ 2) ≤ z * z := 𝓈                   z h1
        _ = z ^ 2 := (sq z).symm
        _ ≤ z ^ 4 := hz2_le_z4
        _ ≤ x := hz4_le
    have hreal : (z : ℝ) * (576 * (W : ℝ) ^ 2) ≤ (x : ℝ) := by exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_left hlog2 (𝒻               z)
    nlinarith
  · rw [le_div_iff₀ (sq_pos_of_pos hlogx_pos)]
    have hzx : z ≤ x := by
      have : z ≤ z ^ 4 := le_self_pow₀ (by omega) (by norm_num)
      omega
    have hlogz_le : 𝒢        (z : ℝ) ≤ 𝒢        (x : ℝ) :=
      𝒽               (𝒬.mpr            (by omega)) (by exact_mod_cast hzx)
    have hlog_add : 𝒢        (x : ℝ) + 1 ≤ 25 * (W : ℝ) := by
      have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 1 ≤ W)
      linarith
    have hlog4 : (𝒢        (z : ℝ) + 1) ^ 2 * (𝒢        (x : ℝ)) ^ 2 ≤ (25 * (W : ℝ)) ^ 4 := by
      have hlogz_nn : 0 ≤ 𝒢        (z : ℝ) :=
        𝔃               (show (1 : ℝ) ≤ (z : ℝ) by exact_mod_cast (by omega : 1 ≤ z))
      have h1 : (𝒢        (z : ℝ) + 1) ^ 2 ≤ (25 * (W : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h2 : (𝒢        (x : ℝ)) ^ 2 ≤ (25 * (W : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlogx_pos.le (by linarith) 2
      have := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      linarith [show (25 * (W : ℝ)) ^ 2 * (25 * (W : ℝ)) ^ 2 = (25 * (W : ℝ)) ^ 4 by ring]
    have hnat : z ^ 2 * (390625 * W ^ 4) ≤ x := by
      have hW4 : W ^ 4 ≤ Y ^ 2 := by
        calc W ^ 4 = (W ^ 2) ^ 2 := by ring
          _ ≤ Y ^ 2 := 𝓅                   hW2_le 2
      have h390 : 390625 * Y ^ 2 ≤ z ^ 2 := by
        have hY4 : Y ^ 4 ≤ z ^ 2 := by
          calc Y ^ 4 = (Y ^ 2) ^ 2 := by ring
            _ ≤ z ^ 2 := 𝓅                   hY2_le 2
        have hY2_big : 390625 ≤ Y ^ 2 := by nlinarith
        calc 390625 * Y ^ 2 ≤ Y ^ 2 * Y ^ 2 := 𝔁                    _ hY2_big
          _ = Y ^ 4 := by ring
          _ ≤ z ^ 2 := hY4
      calc z ^ 2 * (390625 * W ^ 4) ≤ z ^ 2 * (390625 * Y ^ 2) :=
            𝓈                   _ (𝓈                   _ hW4)
        _ ≤ z ^ 2 * z ^ 2 := 𝓈                   _ h390
        _ = z ^ 4 := by ring
        _ ≤ x := hz4_le
    have hreal : (z : ℝ) ^ 2 * (390625 * (W : ℝ) ^ 4) ≤ (x : ℝ) := by exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_left hlog4 (sq_nonneg (z : ℝ))
    have hpow25 : (25 * (W : ℝ)) ^ 4 = 390625 * (W : ℝ) ^ 4 := by ring
    linarith [hpow25]

lemma selberg_sieve_upper (x h z : ℕ) (hz : 1 ≤ z) (hEven : Even h) :
    (((𝒞          1 x).filter (fun p => p.Prime ∧ (p + h).Prime)).card : ℝ) ≤
      (z : ℝ) + (x : ℝ) / selbergG h z + (z : ℝ) ^ 2 * (𝒢        (z : ℝ) + 1) ^ 2 := by
  set P := (𝒞          1 x).filter (fun p => p.Prime ∧ (p + h).Prime)
  set P1 := P.filter (fun p => p ≤ z)
  set P2 := P.filter (fun p => ¬ (p ≤ z))
  have hP_split : (P.card : ℝ) = (P1.card : ℝ) + (P2.card : ℝ) := by
    exact_mod_cast (𝔥                                      (s := P) (p := fun p => p ≤ z)).symm
  have hP1_le : (P1.card : ℝ) ≤ (z : ℝ) := by
    have hsub : P1 ⊆ 𝒞          1 z := fun p hp => by
      simp only [P1, P, 𝒜                , 𝒦             ] at hp ⊢
      exact ⟨hp.1.1.1, hp.2⟩
    exact_mod_cast le_trans (𝓀                   hsub) (by simp)
  have hP2_le : (P2.card : ℝ) ≤
      ∑ n ∈ 𝒞          1 x, (∑ d ∈ (SqFree z).filter (fun d => d ∣ n * (n + h)), selbergLam h z d) ^ 2 := by
    have hsub : P2 ⊆ 𝒞          1 x := fun p hp => (𝒜.mp                 (𝒜.mp                 hp).1).1
    calc (P2.card : ℝ) = ∑ _p ∈ P2, (1 : ℝ) := by simp
      _ = ∑ p ∈ P2, (∑ d ∈ (SqFree z).filter (fun d => d ∣ p * (p + h)), selbergLam h z d) ^ 2 := by
          apply 𝒩                rfl; intro p hp
          simp only [P2, P, 𝒜                , 𝒦             ] at hp
          have honly1 : (SqFree z).filter (fun d => d ∣ p * (p + h)) = {1} := by
            ext d
            simp only [𝒜                , SqFree, 𝒦             , 𝓭                   ]
            constructor
            · rintro ⟨⟨⟨hd1, hdz⟩, _⟩, hdvd⟩
              by_contra hne1
              obtain ⟨q, hqp, hqd⟩ := 𝓧                        hne1
              have hq_le : q ≤ z := le_trans (𝓃             (by omega) hqd) hdz
              rcases hqp.dvd_mul.mp (dvd_trans hqd hdvd) with hq1 | hq2
              · have : q = p := (𝓁                          hqp hp.1.2.1).mp hq1; omega
              · have : q = p + h := (𝓁                          hqp hp.1.2.2).mp hq2; omega
            · rintro rfl
              exact ⟨⟨⟨le_rfl, hz⟩, squarefree_one⟩, one_dvd _⟩
          rw [honly1, 𝓽                   , selbergLam_one hEven hz]; norm_num
      _ ≤ ∑ n ∈ 𝒞          1 x,
            (∑ d ∈ (SqFree z).filter (fun d => d ∣ n * (n + h)), selbergLam h z d) ^ 2 :=
          𝒯                                     hsub (fun _ _ _ => sq_nonneg _)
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
      simp only [sq, 𝒲                ]
      rw [𝓓             ]
      apply 𝒩                rfl; intro d1 _
      rw [𝒱             ]
      apply 𝒩                rfl; intro d2 _
      by_cases h1 : d1 ∣ n * (n + h) <;> by_cases h2 : d2 ∣ n * (n + h) <;>
        simp [𝕶              , h1, h2]
    rw [𝒩                rfl h1, 𝓉              ]
    apply 𝒩                rfl; intro d1 _
    rw [𝓉              ]
    apply 𝒩                rfl; intro d2 _
    rw [← 𝒲                , 𝓂               , nsmul_eq_mul, mul_comm]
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
          𝒰                 fun d1 hd1 => 𝒰                 fun d2 hd2 => hstep d1 hd1 d2 hd2
      _ = (x : ℝ) * (∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
            selbergLam h z d1 * selbergLam h z d2 * gFn h (Nat.lcm d1 d2)) +
          ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h (Nat.lcm d1 d2) : ℝ) := by
          simp_rw [𝓪                     ]
          congr 1
          rw [𝒱             ]; apply 𝒩                rfl; intro d1 _
          rw [𝒱             ]; apply 𝒩                rfl; intro d2 _; ring
      _ = (x : ℝ) / selbergG h z +
          ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h (Nat.lcm d1 d2) : ℝ) := by
          rw [selberg_main_quad hEven hz]; ring
  have herr_le := selberg_err_bound h z hz
  linarith

lemma selberg_shifted_primes (x h : ℕ) (hx : 1000000 ^ 4 ≤ x) (hh : 0 < h) (hEven : Even h) :
    (((𝒞          1 x).filter (fun p => p.Prime ∧ (p + h).Prime)).card : ℝ) ≤
      200 * (x : ℝ) / (𝒢        (x : ℝ)) ^ 2 * ((h : ℝ) / (h.totient : ℝ)) ^ 2 := by
  set z := 𝒾        (𝒾        x)
  set Y := 𝒾        z
  set W := 𝒾        Y
  obtain ⟨hz_ge, hY_ge, hW_ge, hz4_le, hY2_le, hW2_le, hx_ge_2, hlogY_ge, hlogx_le_W⟩ :=
    selberg_roots_log x hx
  clear hx
  obtain ⟨hz_le_main, herr_le_main⟩ :=
    selberg_roots_err x z Y W hz_ge hY_ge hW_ge hz4_le hY2_le hW2_le hx_ge_2 hlogx_le_W
  have hsieve := selberg_sieve_upper x h z (by omega) hEven
  have hlogx_pos : 0 < 𝒢        (x : ℝ) := 𝓣            (by exact_mod_cast (by omega : 1 < x))
  have hht_pos : 0 < (h.totient : ℝ) := 𝒬.mpr            (𝕁.mpr               hh)
  have hh_pos : 0 < (h : ℝ) := 𝒬.mpr            hh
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
          div_le_div_of_nonneg_left (𝒻               x) hden_pos h1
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

noncomputable def ord2 (d : ℕ) : ℕ := orderOf (2 : ZMod d)

lemma ord2_pos_of_odd {d : ℕ} (hd : Odd d) : 1 ≤ ord2 d := by
  have hcop : (2 : ℕ).Coprime d := 𝖂                (Nat.coprime_two_right.mpr hd)
  have hd0 : d ≠ 0 := by rcases hd with ⟨k, rfl⟩; omega
  have : NeZero d := ⟨hd0⟩
  have hunit : IsUnit (2 : ZMod d) := (ĉ                       2 d).mpr hcop
  rcases hunit with ⟨u, hu⟩
  have hfin : IsOfFinOrder u := isOfFinOrder_of_finite u
  have hord_eq : ord2 d = orderOf u := by
    unfold ord2; rw [← hu, orderOf_units]
  rw [hord_eq]
  exact 𝓇                  (orderOf_pos_iff.mpr hfin).ne'

lemma ord2_dvd_of_dvd_two_pow_sub_one {d m : ℕ} (hd : d ∣ 2 ^ m - 1) :
    ord2 d ∣ m := by
  apply orderOf_dvd_of_pow_eq_one
  have h0 : ((2 ^ m - 1 : ℕ) : ZMod d) = 0 := (𝓖                        _ _).mpr hd
  have h1 : (2 : ZMod d) ^ m - 1 = 0 := by
    have hge : 1 ≤ 2 ^ m := 𝓺                 
    rw [𝔇            hge, 𝔈           ] at h0
    simpa using h0
  exact sub_eq_zero.mp h1

lemma dvd_two_pow_ord2_sub_one (d : ℕ) :
    d ∣ 2 ^ ord2 d - 1 := by
  have hpow : (2 : ZMod d) ^ ord2 d = 1 := pow_orderOf_eq_one (2 : ZMod d)
  rw [← 𝓖                       ]
  have hge : 1 ≤ 2 ^ ord2 d := 𝓺                 
  rw [𝔇            hge, 𝔈           ]
  simpa using sub_eq_zero.mpr hpow

noncomputable def romW (d : ℕ) : ℝ := (3 : ℝ) ^ d.primeFactors.card / (d.totient : ℝ)

lemma romW_one : romW 1 = 1 := by simp [romW]

lemma romW_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    romW (a * b) = romW a * romW b := by
  simp only [romW, 𝕳               hcop, 𝔬                    ha hb]
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    rw [𝓠                   ]; intro p hpa hpb
    have hp := 𝒥                             hpa
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ 𝔫           (𝒿                           hpa)
      (𝒿                           hpb))
  rw [𝔶                             hdisj, pow_add, 𝔜           ]; ring

lemma romW_prime {q : ℕ} (hq : q.Prime) : romW q = 3 / ((q : ℝ) - 1) := by
  simp only [romW, hq.primeFactors, 𝔛                    , pow_one, Nat.totient_prime hq,
    𝔇            hq.pos, 𝕚           ]

lemma prod_two_pow_sub_one_odd (s : Finset ℕ) (hs : ∀ j ∈ s, 1 ≤ j) :
    Odd (∏ j ∈ s, (2 ^ j - 1)) := by
  induction s using 𝔨                   with
  | empty => simp
  | insert a t hat ih =>
    rw [𝔅                  hat]
    apply Odd.mul
    · have ha1 := hs a (𝔗                      a t)
      rcases even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : a ≠ 0)) with ⟨c, hc⟩
      have : 2 ≤ 2 ^ a := le_trans (by norm_num : 2 ≤ 2 ^ 1) (𝒶                    (by norm_num) ha1)
      exact ⟨c - 1, by omega⟩
    · exact ih fun j hj => hs j (𝔏                        hj)

lemma romanoff_prod_bound (C0 : ℝ)
    (hC0 : ∀ Y : ℕ, 1 ≤ Y → ∑ p ∈ primesUpTo Y, (1 : ℝ) / (p : ℝ) ≤ C0 + 𝒢        (Y : ℝ) / 24)
    (T : ℕ) (hT : 2 ≤ T) (M : ℕ) (hM_pos : 0 < M) (hM_lt : M < 2 ^ (T ^ 2)) :
    ∏ q ∈ M.primeFactors, (1 + 3 / ((q : ℝ) - 1)) ≤
      𝓊        (6 * C0 + 3) * 𝒸         (T : ℝ) := by
  have hsplit_p : ∏ q ∈ M.primeFactors, (1 + 3 / ((q : ℝ) - 1)) =
      (∏ q ∈ M.primeFactors.filter (fun q => q ≤ T ^ 2), (1 + 3 / ((q : ℝ) - 1))) *
      (∏ q ∈ M.primeFactors.filter (fun q => ¬ (q ≤ T ^ 2)), (1 + 3 / ((q : ℝ) - 1))) := by
    rw [𝖒                                     ]
  rw [hsplit_p]
  have hcard_M : M.primeFactors.card ≤ T ^ 2 := by
    have hpow : 2 ^ M.primeFactors.card ≤ M := by
      calc 2 ^ M.primeFactors.card = ∏ _q ∈ M.primeFactors, 2 := (𝔎                 2).symm
        _ ≤ ∏ q ∈ M.primeFactors, q :=
            𝓾                    fun q hq => (𝒥                             hq).two_le
        _ ≤ M := 𝓃             hM_pos (rad_dvd_self hM_pos.ne')
    have hlt : 2 ^ M.primeFactors.card < 2 ^ (T ^ 2) := lt_of_le_of_lt hpow hM_lt
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt)
  have hlarge : ∏ q ∈ M.primeFactors.filter (fun q => ¬ (q ≤ T ^ 2)), (1 + 3 / ((q : ℝ) - 1)) ≤
      𝓊        3 := by
    calc ∏ q ∈ M.primeFactors.filter (fun q => ¬ (q ≤ T ^ 2)), (1 + 3 / ((q : ℝ) - 1))
      _ ≤ ∏ _q ∈ M.primeFactors.filter (fun q => ¬ (q ≤ T ^ 2)), 𝓊        (3 / ((T ^ 2 : ℕ) : ℝ)) := by
          apply 𝓵                  
          · intro q hq
            have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
              exact_mod_cast (𝒥                             (𝒜.mp                 hq).1).two_le
            have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
            positivity
          · intro q hq
            simp only [𝒜                ] at hq
            have hq_ge : T ^ 2 ≤ q - 1 := by omega
            have hT2_pos : (0 : ℝ) < ((T ^ 2 : ℕ) : ℝ) := 𝒬.mpr            (by nlinarith)
            have hle : 3 / ((q : ℝ) - 1) ≤ 3 / ((T ^ 2 : ℕ) : ℝ) := by
              apply div_le_div_of_nonneg_left (by norm_num) hT2_pos
              have : ((T ^ 2 : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hq_ge
              rw [𝔇            (𝒥                             hq.1).pos, 𝕚           ] at this
              exact this
            linarith [𝕛                   (3 / ((T ^ 2 : ℕ) : ℝ))]
      _ = 𝓊        (((M.primeFactors.filter (fun q => ¬ (q ≤ T ^ 2))).card : ℝ) *
            (3 / ((T ^ 2 : ℕ) : ℝ))) := by
          rw [𝔎                , ← Ĕ               ]
      _ ≤ 𝓊        3 := by
          apply 𝔸.mpr              
          have hc : ((M.primeFactors.filter (fun q => ¬ (q ≤ T ^ 2))).card : ℝ) ≤ ((T ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast le_trans (𝓀                   (𝓮                    _ _)) hcard_M
          have hT2_pos : (0 : ℝ) < ((T ^ 2 : ℕ) : ℝ) := 𝒬.mpr            (by nlinarith)
          calc ((M.primeFactors.filter (fun q => ¬ (q ≤ T ^ 2))).card : ℝ) * (3 / ((T ^ 2 : ℕ) : ℝ))
            _ ≤ ((T ^ 2 : ℕ) : ℝ) * (3 / ((T ^ 2 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
            _ = 3 := by field_simp
  have hsmall : ∏ q ∈ M.primeFactors.filter (fun q => q ≤ T ^ 2), (1 + 3 / ((q : ℝ) - 1)) ≤
      𝓊        (6 * C0) * 𝒸         (T : ℝ) := by
    have hsub_p : M.primeFactors.filter (fun q => q ≤ T ^ 2) ⊆ primesUpTo (T ^ 2) := by
      intro q hq
      simp only [𝒜                , primesUpTo, 𝓆               ] at hq ⊢
      exact ⟨by omega, 𝒥                             hq.1⟩
    have h1 : ∏ q ∈ M.primeFactors.filter (fun q => q ≤ T ^ 2), (1 + 3 / ((q : ℝ) - 1)) ≤
        𝓊        (6 * ∑ q ∈ primesUpTo (T ^ 2), (1 : ℝ) / (q : ℝ)) := by
      calc ∏ q ∈ M.primeFactors.filter (fun q => q ≤ T ^ 2), (1 + 3 / ((q : ℝ) - 1))
        _ ≤ ∏ q ∈ M.primeFactors.filter (fun q => q ≤ T ^ 2), 𝓊        (6 / (q : ℝ)) := by
            apply 𝓵                  
            · intro q hq
              have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
                exact_mod_cast (𝒥                             (𝒜.mp                 hq).1).two_le
              have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
              positivity
            · intro q hq
              have hqp := 𝒥                             (𝒜.mp                 hq).1
              have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
              have hle : 3 / ((q : ℝ) - 1) ≤ 6 / (q : ℝ) := by
                rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
              linarith [𝕛                   (6 / (q : ℝ))]
        _ = 𝓊        (∑ q ∈ M.primeFactors.filter (fun q => q ≤ T ^ 2), 6 / (q : ℝ)) := by
            rw [ē           ]
        _ ≤ 𝓊        (∑ q ∈ primesUpTo (T ^ 2), 6 / (q : ℝ)) := by
            apply 𝔸.mpr              
            exact 𝒯                                     hsub_p (fun _ _ _ => by positivity)
        _ = 𝓊        (6 * ∑ q ∈ primesUpTo (T ^ 2), (1 : ℝ) / (q : ℝ)) := by
            congr 1; rw [𝒱             ]; apply 𝒩                rfl; intro q _; ring
    have hinv := hC0 (T ^ 2) (by nlinarith)
    have hlogT2 : 𝒢        ((T ^ 2 : ℕ) : ℝ) = 2 * 𝒢        (T : ℝ) := by
      push_cast; rw [𝓋           ]; norm_num
    have h6 : 6 * ∑ q ∈ primesUpTo (T ^ 2), (1 : ℝ) / (q : ℝ) ≤
        6 * C0 + 𝒢        (T : ℝ) / 2 := by
      linarith [hinv, hlogT2]
    have hT_pos : (0 : ℝ) < (T : ℝ) := 𝒬.mpr            (by omega)
    have hexp_sqrt : 𝓊        (𝒢        (T : ℝ) / 2) = 𝒸         (T : ℝ) := by
      rw [Ď                , ď                    hT_pos]; ring_nf
    calc ∏ q ∈ M.primeFactors.filter (fun q => q ≤ T ^ 2), (1 + 3 / ((q : ℝ) - 1))
      _ ≤ 𝓊        (6 * ∑ q ∈ primesUpTo (T ^ 2), (1 : ℝ) / (q : ℝ)) := h1
      _ ≤ 𝓊        (6 * C0 + 𝒢        (T : ℝ) / 2) := 𝔸.mpr               h6
      _ = 𝓊        (6 * C0) * 𝒸         (T : ℝ) := by rw [𝕼           , hexp_sqrt]
  have hlarge_nn : 0 ≤ ∏ q ∈ M.primeFactors.filter (fun q => ¬ (q ≤ T ^ 2)), (1 + 3 / ((q : ℝ) - 1)) :=
    𝔮                  fun q hq => by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (𝒥                             (𝒜.mp                 hq).1).two_le
      have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      positivity
  calc (∏ q ∈ M.primeFactors.filter (fun q => q ≤ T ^ 2), (1 + 3 / ((q : ℝ) - 1))) *
        (∏ q ∈ M.primeFactors.filter (fun q => ¬ (q ≤ T ^ 2)), (1 + 3 / ((q : ℝ) - 1)))
    _ ≤ (𝓊        (6 * C0) * 𝒸         (T : ℝ)) * 𝓊        3 :=
        mul_le_mul hsmall hlarge hlarge_nn (by positivity)
    _ = 𝓊        (6 * C0 + 3) * 𝒸         (T : ℝ) := by
        rw [mul_right_comm, ← 𝕼           ]

noncomputable def romF (m : ℕ) : ℝ :=
  (((2 ^ m - 1 : ℕ) : ℝ) / (((2 ^ m - 1).totient : ℕ) : ℝ)) ^ 2

noncomputable def romSqSum (m : ℕ) : ℝ :=
  ∑ d ∈ (2 ^ m - 1).divisors.filter Squarefree, romW d

lemma romanoff_term_le (m : ℕ) (hm : 1 ≤ m) :
    romF m ≤ romSqSum m := by
  unfold romF romSqSum
  have hm_ne : 2 ^ m - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ m := le_trans (by norm_num : 2 ≤ 2 ^ 1) (𝒶                    (by norm_num) hm)
    omega
  have hsum_eq : ∑ d ∈ (2 ^ m - 1).divisors.filter Squarefree, romW d =
      ∏ q ∈ (2 ^ m - 1).primeFactors, (1 + romW q) := by
    rw [← rad_divisors_eq hm_ne,
        sum_divisors_of_squarefree (rad_squarefree _) romW romW_one (fun _ _ ha hb hc => romW_mul ha hb hc),
        rad_primeFactors_eq]
  rw [div_totient_eq_prod hm_ne, ← 𝖎              , hsum_eq]
  apply 𝓵                  
  · intro _ _; positivity
  · intro q hq
    have hqp := 𝒥                             hq
    rw [romW_prime hqp]
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have heq1 : ((q : ℝ) / ((q : ℝ) - 1)) ^ 2 = 1 + (2 * (q : ℝ) - 1) / ((q : ℝ) - 1) ^ 2 := by
      field_simp; ring
    rw [heq1]
    have hcmp : (2 * (q : ℝ) - 1) / ((q : ℝ) - 1) ^ 2 ≤ 3 / ((q : ℝ) - 1) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hq1_pos) hq1_pos]; nlinarith
    linarith

def romMall (K : ℕ) : ℕ := ∏ j ∈ 𝒞          1 K, (2 ^ j - 1)

noncomputable def romDset (K : ℕ) : Finset ℕ :=
  (romMall K).divisors.filter (fun d => Squarefree d ∧ ord2 d ≤ K)

lemma romanoff_swap_sum (K : ℕ) :
    ∑ m ∈ 𝒞          1 K, romSqSum m ≤
      (K : ℝ) * ∑ d ∈ romDset K, romW d / (ord2 d : ℝ) := by
  simp only [romSqSum]
  have hMall_pos : 0 < romMall K := 𝓏               fun j hj => by
    have hj1 : 1 ≤ j := (𝒦.mp              hj).1
    have : 2 ≤ 2 ^ j := le_trans (by norm_num : 2 ≤ 2 ^ 1) (𝒶                    (by norm_num) hj1)
    omega
  have hMall_odd : Odd (romMall K) :=
    prod_two_pow_sub_one_odd (𝒞          1 K) (fun j hj => (𝒦.mp              hj).1)
  have hre : ∑ m ∈ 𝒞          1 K, ∑ d ∈ (2 ^ m - 1).divisors.filter Squarefree, romW d =
      ∑ d ∈ romDset K, (((𝒞          1 K).filter (fun m => d ∣ 2 ^ m - 1)).card : ℝ) * romW d := by
    have h1 : ∀ m ∈ 𝒞          1 K,
        ∑ d ∈ (2 ^ m - 1).divisors.filter Squarefree, romW d =
        ∑ d ∈ romDset K, if d ∣ 2 ^ m - 1 then romW d else 0 := by
      intro m hm
      rw [← 𝒲                ]
      congr 1; ext d
      have hm_ne : 2 ^ m - 1 ≠ 0 := by
        have hm1 : 1 ≤ m := (𝒦.mp              hm).1
        have : 2 ≤ 2 ^ m := le_trans (by norm_num : 2 ≤ 2 ^ 1) (𝒶                    (by norm_num) hm1)
        omega
      simp only [𝒜                , romDset, 𝒹               , hMall_pos.ne', hm_ne, ne_eq,
        not_false_eq_true, and_true]
      constructor
      · rintro ⟨hdvd, hsq⟩
        have hdvd_all : d ∣ romMall K := dvd_trans hdvd (𝔘                      _ hm)
        have hord_le : ord2 d ≤ K :=
          le_trans (𝓃             (by have := (𝒦.mp              hm).1; omega)
            (ord2_dvd_of_dvd_two_pow_sub_one hdvd)) (𝒦.mp              hm).2
        exact ⟨⟨hdvd_all, hsq, hord_le⟩, hdvd⟩
      · rintro ⟨⟨_, hsq, _⟩, hdvd⟩; exact ⟨hdvd, hsq⟩
    rw [𝒩                rfl h1, 𝓉              ]
    apply 𝒩                rfl; intro d _
    rw [← 𝒲                , 𝓂               , nsmul_eq_mul]
  rw [hre, 𝒱             ]
  apply 𝒰                ; intro d hd
  have hd_odd : Odd d := hMall_odd.of_dvd_nat (𝒹.mp                (𝒜.mp                 hd).1).1
  have hord_pos : 1 ≤ ord2 d := ord2_pos_of_odd hd_odd
  have hcnt : (((𝒞          1 K).filter (fun m => d ∣ 2 ^ m - 1)).card : ℝ) ≤
      (K : ℝ) / (ord2 d : ℝ) := by
    have hsubm : (𝒞          1 K).filter (fun m => d ∣ 2 ^ m - 1) ⊆
        (𝒞          1 K).filter (fun m => ord2 d ∣ m) := by
      intro m hm; simp only [𝒜                ] at hm ⊢
      exact ⟨hm.1, ord2_dvd_of_dvd_two_pow_sub_one hm.2⟩
    exact le_trans (by exact_mod_cast 𝓀                   hsubm) (card_multiples_Icc_le K (ord2 d) hord_pos)
  have hw_nn : 0 ≤ romW d := by unfold romW; positivity
  calc (((𝒞          1 K).filter (fun m => d ∣ 2 ^ m - 1)).card : ℝ) * romW d
    _ ≤ ((K : ℝ) / (ord2 d : ℝ)) * romW d := mul_le_mul_of_nonneg_right hcnt hw_nn
    _ = (K : ℝ) * (romW d / (ord2 d : ℝ)) := by ring

lemma romanoff_dyadic_slice (C0 : ℝ)
    (hC0 : ∀ Y : ℕ, 1 ≤ Y → ∑ p ∈ primesUpTo Y, (1 : ℝ) / (p : ℝ) ≤ C0 + 𝒢        (Y : ℝ) / 24)
    (Dset : Finset ℕ) (hD : ∀ d ∈ Dset, Odd d ∧ Squarefree d) (s : ℕ) :
    ∑ d ∈ Dset.filter (fun d => Nat.log 2 (ord2 d) = s), romW d / (ord2 d : ℝ) ≤
      2 * 𝓊        (6 * C0 + 3) * (1 / 𝒸         2) ^ s := by
  set T := 2 ^ (s + 1)
  have hT2 : 2 ≤ T := le_trans (by norm_num : 2 ≤ 2 ^ 1) (𝒶                    (by norm_num) (by omega))
  set MT := ∏ j ∈ 𝒞          1 (T - 1), (2 ^ j - 1)
  have hMT_pos : 0 < MT := 𝓏               fun j hj => by
    have hj1 := (𝒦.mp              hj).1
    have : 2 ≤ 2 ^ j := le_trans (by norm_num : 2 ≤ 2 ^ 1) (𝒶                    (by norm_num) hj1)
    omega
  have hMT_lt : MT < 2 ^ (T ^ 2) := by
    calc MT = ∏ j ∈ 𝒞          1 (T - 1), (2 ^ j - 1) := rfl
      _ < ∏ _j ∈ 𝒞          1 (T - 1), 2 ^ T := by
          apply 𝖐                              
          · intro j hj; exact 𝔐                 (by
              have := (𝒦.mp              hj).1
              calc 1 < 2 ^ 1 := by norm_num
                _ ≤ 2 ^ j := 𝒶                    (by norm_num) this)
          · intro j hj
            have hjT : j ≤ T - 1 := (𝒦.mp              hj).2
            have : 2 ^ j ≤ 2 ^ T := 𝒶                    (by norm_num) (by omega)
            have : 1 ≤ 2 ^ j := 𝓺                 
            omega
          · exact ⟨1, 𝒦.mpr              ⟨le_rfl, by omega⟩⟩
      _ = (2 ^ T) ^ (T - 1) := by rw [𝔎                ]; simp
      _ = 2 ^ (T * (T - 1)) := by rw [← pow_mul]
      _ ≤ 2 ^ (T ^ 2) := 𝒶                    (by norm_num) (by rw [sq]; exact 𝓈                   T (𝖀          T 1))
  have hsub_MT : Dset.filter (fun d => Nat.log 2 (ord2 d) = s) ⊆ MT.divisors.filter Squarefree := by
    intro d hd
    simp only [𝒜                , 𝒹               ] at hd ⊢
    obtain ⟨hd_odd, hd_sq⟩ := hD d hd.1
    have hord_pos : 1 ≤ ord2 d := ord2_pos_of_odd hd_odd
    have hord_lt : ord2 d < T := by
      have := 𝕎                        (by norm_num : 1 < 2) (ord2 d)
      rw [hd.2] at this; exact this
    have hmem_Icc : ord2 d ∈ 𝒞          1 (T - 1) := 𝒦.mpr              ⟨hord_pos, by omega⟩
    have hdvd_MT : d ∣ MT := dvd_trans (dvd_two_pow_ord2_sub_one d) (𝔘                      _ hmem_Icc)
    exact ⟨⟨hdvd_MT, hMT_pos.ne'⟩, hd_sq⟩
  have hdiv_ge : ∀ d ∈ Dset.filter (fun d => Nat.log 2 (ord2 d) = s),
      romW d / (ord2 d : ℝ) ≤ (2 / (T : ℝ)) * romW d := by
    intro d hd
    simp only [𝒜                ] at hd
    have hord_pos : 1 ≤ ord2 d := ord2_pos_of_odd (hD d hd.1).1
    have hord_ge : 2 ^ s ≤ ord2 d := by
      have := 𝔰                   2 (by omega : ord2 d ≠ 0)
      rw [hd.2] at this; exact this
    have h2s : (T : ℝ) / 2 ≤ (ord2 d : ℝ) := by
      have hT_eq : T = 2 * 2 ^ s := by simp [T, pow_succ, mul_comm]
      have hR : (T : ℝ) = 2 * ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast hT_eq
      have hgeR : ((2 ^ s : ℕ) : ℝ) ≤ (ord2 d : ℝ) := by exact_mod_cast hord_ge
      linarith
    have hT_pos : (0 : ℝ) < (T : ℝ) := 𝒬.mpr            (by omega)
    have hord_posR : (0 : ℝ) < (ord2 d : ℝ) := 𝒬.mpr            hord_pos
    have hw_nn : 0 ≤ romW d := by unfold romW; positivity
    rw [div_eq_mul_inv, mul_comm (2 / (T : ℝ))]
    apply mul_le_mul_of_nonneg_left _ hw_nn
    rw [inv_eq_one_div, div_le_div_iff₀ hord_posR hT_pos]; linarith
  have hsum_MT : ∑ d ∈ MT.divisors.filter Squarefree, romW d =
      ∏ q ∈ MT.primeFactors, (1 + 3 / ((q : ℝ) - 1)) := by
    rw [← rad_divisors_eq hMT_pos.ne',
        sum_divisors_of_squarefree (rad_squarefree MT) romW romW_one (fun _ _ ha hb hc => romW_mul ha hb hc),
        rad_primeFactors_eq]
    apply 𝓐                 rfl; intro q hq
    rw [romW_prime (𝒥                             hq)]
  have hprod_bd := romanoff_prod_bound C0 hC0 T hT2 MT hMT_pos hMT_lt
  have hsqrt_T : 𝒸         (T : ℝ) / (T : ℝ) = (1 / 𝒸         2) ^ (s + 1) := by
    have hT_eq : (T : ℝ) = (2 : ℝ) ^ (s + 1) := by exact_mod_cast (rfl : T = 2 ^ (s + 1))
    have h2_eq : (2 : ℝ) ^ (s + 1) = (𝒸         2) ^ (s + 1) * (𝒸         2) ^ (s + 1) := by
      rw [← mul_pow, đ                  (by norm_num)]
    have hsqrt_pow : 𝒸         ((2 : ℝ) ^ (s + 1)) = (𝒸         2) ^ (s + 1) := by
      rw [h2_eq, ← sq, ċ            (by positivity)]
    have hne : (𝒸         2) ^ (s + 1) ≠ 0 := by positivity
    rw [hT_eq, hsqrt_pow, h2_eq, div_mul_eq_div_div, div_self hne, one_div_pow]
  have hle_s : (1 / 𝒸         2) ^ (s + 1) ≤ (1 / 𝒸         2) ^ s := by
    rw [pow_succ]
    have h1 : 1 / 𝒸         2 ≤ 1 := by
      rw [div_le_one (𝕊.mpr             (by norm_num))]
      exact Đ.mpr                (by norm_num)
    exact mul_le_of_le_one_right (by positivity) h1
  calc ∑ d ∈ Dset.filter (fun d => Nat.log 2 (ord2 d) = s), romW d / (ord2 d : ℝ)
    _ ≤ ∑ d ∈ Dset.filter (fun d => Nat.log 2 (ord2 d) = s), (2 / (T : ℝ)) * romW d :=
        𝒰                 hdiv_ge
    _ = (2 / (T : ℝ)) * ∑ d ∈ Dset.filter (fun d => Nat.log 2 (ord2 d) = s), romW d := by
        rw [← 𝒱             ]
    _ ≤ (2 / (T : ℝ)) * ∑ d ∈ MT.divisors.filter Squarefree, romW d := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact 𝒯                                     hsub_MT (fun _ _ _ => by unfold romW; positivity)
    _ = (2 / (T : ℝ)) * ∏ q ∈ MT.primeFactors, (1 + 3 / ((q : ℝ) - 1)) := by rw [hsum_MT]
    _ ≤ (2 / (T : ℝ)) * (𝓊        (6 * C0 + 3) * 𝒸         (T : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_bd (by positivity)
    _ = 2 * 𝓊        (6 * C0 + 3) * (𝒸         (T : ℝ) / (T : ℝ)) := by ring
    _ = 2 * 𝓊        (6 * C0 + 3) * (1 / 𝒸         2) ^ (s + 1) := by rw [hsqrt_T]
    _ ≤ 2 * 𝓊        (6 * C0 + 3) * (1 / 𝒸         2) ^ s :=
        mul_le_mul_of_nonneg_left hle_s (by positivity)

lemma romanoff_geom_sum (K : ℕ) :
    ∑ s ∈ 𝒪            (K + 1), (1 / 𝒸         2) ^ s ≤ 4 := by
  have hr_lt : (1 / 𝒸         2) < 1 := by
    rw [div_lt_one (𝕊.mpr             (by norm_num))]
    rw [← Č            ]; exact č                 (by norm_num) (by norm_num)
  rw [geom_sum_eq hr_lt.ne]
  have hneg : 1 / 𝒸         2 - 1 ≠ 0 := by linarith
  have hpos : 0 < 1 - 1 / 𝒸         2 := by linarith
  have hrew : ((1 / 𝒸         2) ^ (K + 1) - 1) / (1 / 𝒸         2 - 1) =
      (1 - (1 / 𝒸         2) ^ (K + 1)) / (1 - 1 / 𝒸         2) := by
    rw [div_eq_div_iff hneg hpos.ne']; ring
  rw [hrew]
  have hden_ge : (1 : ℝ) / 4 ≤ 1 - 1 / 𝒸         2 := by
    have hsqrt2 : (4 : ℝ) / 3 ≤ 𝒸         2 := by
      rw [Ē            (by norm_num) (by norm_num)]; norm_num
    have hinv : 1 / 𝒸         2 ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (𝕊.mpr             (by norm_num)) (by norm_num)]; linarith
    linarith
  have hnum_le : 1 - (1 / 𝒸         2) ^ (K + 1) ≤ 1 := by
    have : 0 ≤ (1 / 𝒸         2) ^ (K + 1) := by positivity
    linarith
  calc (1 - (1 / 𝒸         2) ^ (K + 1)) / (1 - 1 / 𝒸         2)
    _ ≤ 1 / (1 - 1 / 𝒸         2) := div_le_div_of_nonneg_right hnum_le hpos.le
    _ ≤ 1 / (1 / 4) := div_le_div_of_nonneg_left zero_le_one (by norm_num) hden_ge
    _ = 4 := by norm_num

lemma romanoff_sum_bound :
    ∃ C_R : ℝ, 0 < C_R ∧ ∀ K : ℕ, 1 ≤ K →
      ∑ m ∈ 𝒞          1 K, romF m ≤ C_R * (K : ℝ) := by
  rcases sum_inv_prime_le with ⟨C0, _, hC0⟩
  let C_const : ℝ := 6 * C0 + 3
  refine ⟨8 * 𝓊        C_const, by positivity, fun K _ => ?_⟩
  have hMall_odd : Odd (romMall K) :=
    prod_two_pow_sub_one_odd (𝒞          1 K) (fun j hj => (𝒦.mp              hj).1)
  have hD : ∀ d ∈ romDset K, Odd d ∧ Squarefree d := fun d hd => by
    simp only [romDset, 𝒜                , 𝒹               ] at hd
    exact ⟨hMall_odd.of_dvd_nat hd.1.1, hd.2.1⟩
  have hmaps : ∀ d ∈ romDset K, Nat.log 2 (ord2 d) ∈ 𝒪            (K + 1) := fun d hd => by
    simp only [romDset, 𝒜                ] at hd
    rw [𝓆               ]
    have : Nat.log 2 (ord2 d) ≤ ord2 d := Nat.log_le_self 2 (ord2 d)
    omega
  have hdyadic : ∑ d ∈ romDset K, romW d / (ord2 d : ℝ) ≤ 8 * 𝓊        C_const := by
    rw [← 𝓎                               hmaps]
    calc ∑ s ∈ 𝒪            (K + 1), ∑ d ∈ (romDset K).filter (fun d => Nat.log 2 (ord2 d) = s),
          romW d / (ord2 d : ℝ)
      _ ≤ ∑ s ∈ 𝒪            (K + 1), 2 * 𝓊        C_const * (1 / 𝒸         2) ^ s :=
          𝒰                 fun s _ => romanoff_dyadic_slice C0 hC0 (romDset K) hD s
      _ = 2 * 𝓊        C_const * ∑ s ∈ 𝒪            (K + 1), (1 / 𝒸         2) ^ s := by
          rw [← 𝒱             ]
      _ ≤ 2 * 𝓊        C_const * 4 := mul_le_mul_of_nonneg_left (romanoff_geom_sum K) (by positivity)
      _ = 8 * 𝓊        C_const := by ring
  calc ∑ m ∈ 𝒞          1 K, romF m
    _ ≤ ∑ m ∈ 𝒞          1 K, romSqSum m :=
        𝒰                 fun m hm => romanoff_term_le m (𝒦.mp              hm).1
    _ ≤ (K : ℝ) * ∑ d ∈ romDset K, romW d / (ord2 d : ℝ) := romanoff_swap_sum K
    _ ≤ (K : ℝ) * (8 * 𝓊        C_const) :=
        mul_le_mul_of_nonneg_left hdyadic (𝒻               K)
    _ = 8 * 𝓊        C_const * (K : ℝ) := by ring

lemma romanoff_second_moment_identity (K : ℕ) (P A : Finset ℕ)
    (hmaps : ∀ rp ∈ 𝒪            K ×ˢ P, rp.2 + (2 ^ (rp.1 + 1) - 1) ∈ A) :
    ∑ n ∈ A, (((𝒪            K ×ˢ P).filter (fun rp => rp.2 + (2 ^ (rp.1 + 1) - 1) = n)).card : ℝ) ^ 2 =
      ∑ r1 ∈ 𝒪            K, ∑ r2 ∈ 𝒪            K,
        ((P.filter (fun p1 => ∃ p2 ∈ P, p1 + (2 ^ (r1 + 1) - 1) = p2 + (2 ^ (r2 + 1) - 1))).card : ℝ) := by
  let φ : ℕ × ℕ → ℕ := fun rp => rp.2 + (2 ^ (rp.1 + 1) - 1)
  set Q := ((𝒪            K ×ˢ P) ×ˢ (𝒪            K ×ˢ P)).filter (fun q => φ q.1 = φ q.2)
  have hLHS : ∑ n ∈ A, (((𝒪            K ×ˢ P).filter (fun rp => φ rp = n)).card) ^ 2 = Q.card := by
    have hmapsQ : ∀ q ∈ Q, φ q.1 ∈ A := fun q hq =>
      hmaps q.1 (𝒷.mp                  (𝒜.mp                 hq).1).1
    have hQsum : Q.card = ∑ _q ∈ Q, (1 : ℕ) := by simp
    rw [hQsum, ← 𝓎                               hmapsQ (fun _ => (1 : ℕ))]
    apply 𝒩                rfl; intro n _
    rw [𝓂               , smul_eq_mul, mul_one, sq, ← 𝔩                  ]
    congr 1; ext q
    simp only [Q, 𝒜                , 𝒷                 ]
    constructor
    · rintro ⟨⟨hq1, h1n⟩, ⟨hq2, h2n⟩⟩; exact ⟨⟨⟨hq1, hq2⟩, h1n.trans h2n.symm⟩, h1n⟩
    · rintro ⟨⟨⟨hq1, hq2⟩, h12⟩, h1n⟩; exact ⟨⟨hq1, h1n⟩, ⟨hq2, h12.symm.trans h1n⟩⟩
  have hRHS : ∑ r1 ∈ 𝒪            K, ∑ r2 ∈ 𝒪            K,
      (P.filter (fun p1 => ∃ p2 ∈ P, p1 + (2 ^ (r1 + 1) - 1) = p2 + (2 ^ (r2 + 1) - 1))).card = Q.card := by
    let proj : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ := fun q => (q.1.1, q.2.1)
    have hmapsP : ∀ q ∈ Q, proj q ∈ 𝒪            K ×ˢ 𝒪            K := by
      intro q hq
      simp only [Q, 𝒜                , 𝒷                 ] at hq
      exact 𝒷.mpr                  ⟨hq.1.1.1, hq.1.2.1⟩
    have hQsum : Q.card = ∑ _q ∈ Q, (1 : ℕ) := by simp
    rw [hQsum, ← 𝓎                               hmapsP (fun _ => (1 : ℕ))]
    simp only [𝓂               , smul_eq_mul, mul_one, 𝓙                 ]
    apply 𝒩                rfl; intro r1 hr1
    apply 𝒩                rfl; intro r2 hr2
    apply 𝔷               (fun p1 _ => ((r1, p1), (r2, p1 + (2 ^ (r1 + 1) - 1) - (2 ^ (r2 + 1) - 1))))
    · intro p1 hp1
      simp only [𝒜                ] at hp1 ⊢
      rcases hp1.2 with ⟨p2, hp2P, heq⟩
      have hp2_eq : p1 + (2 ^ (r1 + 1) - 1) - (2 ^ (r2 + 1) - 1) = p2 := by omega
      rw [hp2_eq]
      simp only [Q, proj, 𝒜                , 𝒷                 , φ]
      exact ⟨⟨⟨⟨hr1, hp1.1⟩, ⟨hr2, hp2P⟩⟩, heq⟩, trivial⟩
    · intro a1 _ a2 _ heq; exact congrArg (fun x => x.1.2) heq
    · intro q hq
      simp only [𝒜                , Q, proj, 𝒷                 , Prod.mk.injEq, φ] at hq
      rcases hq with ⟨⟨⟨⟨_, hp1⟩, ⟨_, hp2⟩⟩, hφeq⟩, rfl, rfl⟩
      refine ⟨q.1.2, 𝒜.mpr                 ⟨hp1, ⟨q.2.2, hp2, hφeq⟩⟩, ?_⟩
      have hq2 : q.1.2 + (2 ^ (q.1.1 + 1) - 1) - (2 ^ (q.2.1 + 1) - 1) = q.2.2 := by omega
      ext <;> simp [hq2]
  have hnat : ∑ n ∈ A, (((𝒪            K ×ˢ P).filter (fun rp => φ rp = n)).card) ^ 2 =
      ∑ r1 ∈ 𝒪            K, ∑ r2 ∈ 𝒪            K,
        (P.filter (fun p1 => ∃ p2 ∈ P, p1 + (2 ^ (r1 + 1) - 1) = p2 + (2 ^ (r2 + 1) - 1))).card :=
    hLHS.trans hRHS.symm
  exact_mod_cast hnat

lemma ten6_pow4_le_div2 {N : ℕ} (hN : 2 * 1000000 ^ 4 ≤ N) :
    1000000 ^ 4 ≤ N / 2 :=
  (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by rw [mul_comm]; exact hN)

lemma two_pow30_le_two_ten6_pow4 : 2 ^ 30 ≤ 2 * 1000000 ^ 4 := by
  have h10 : 2 ^ 10 ≤ 1000000 := by norm_num
  have h30 : 2 ^ 30 ≤ 1000000 ^ 3 := by
    calc 2 ^ 30 = (2 ^ 10) ^ 3 := by norm_num
      _ ≤ 1000000 ^ 3 := 𝓅                   h10 3
  have h34 : 1000000 ^ 3 ≤ 1000000 ^ 4 :=
    𝒶                    (by norm_num) (by norm_num)
  have h42 : 1000000 ^ 4 ≤ 2 * 1000000 ^ 4 := 𝔞                      _ (by norm_num)
  exact le_trans h30 (le_trans h34 h42)

noncomputable def pairCount (N r1 r2 : ℕ) : ℝ :=
  let P := (𝓼          (N / 20) (N / 2)).filter Nat.Prime
  ((P.filter (fun p1 => ∃ p2 ∈ P, p1 + (2 ^ (r1 + 1) - 1) = p2 + (2 ^ (r2 + 1) - 1))).card : ℝ)

lemma pairCount_symm (N r1 r2 : ℕ) : pairCount N r1 r2 = pairCount N r2 r1 := by
  set P := (𝓼          (N / 20) (N / 2)).filter Nat.Prime
  change ((P.filter (fun p1 => ∃ p2 ∈ P, p1 + (2 ^ (r1 + 1) - 1) = p2 + (2 ^ (r2 + 1) - 1))).card : ℝ) =
    ((P.filter (fun p1 => ∃ p2 ∈ P, p1 + (2 ^ (r2 + 1) - 1) = p2 + (2 ^ (r1 + 1) - 1))).card : ℝ)
  congr 1
  apply 𝔷               (fun p1 _ => p1 + (2 ^ (r1 + 1) - 1) - (2 ^ (r2 + 1) - 1))
  · intro p1 hp1
    simp only [𝒜                ] at hp1 ⊢
    rcases hp1.2 with ⟨p2, hp2, heq⟩
    have hp2_eq : p1 + (2 ^ (r1 + 1) - 1) - (2 ^ (r2 + 1) - 1) = p2 := by omega
    rw [hp2_eq]; exact ⟨hp2, p1, hp1.1, heq.symm⟩
  · intro a1 ha1 a2 ha2 heq
    simp only [𝒜                ] at ha1 ha2
    rcases ha1.2 with ⟨_, _, e1⟩; rcases ha2.2 with ⟨_, _, e2⟩; omega
  · intro p2 hp2
    simp only [𝒜                ] at hp2
    rcases hp2.2 with ⟨p1, hp1, heq⟩
    exact ⟨p1, 𝒜.mpr                 ⟨hp1, p2, hp2.1, heq.symm⟩, by omega⟩

lemma pairCount_le_shifted (N r1 r2 : ℕ) (hlt : r1 < r2) :
    pairCount N r1 r2 ≤
      (((𝒞          1 (N / 2)).filter
        (fun p => p.Prime ∧ (p + 2 ^ (r1 + 1) * (2 ^ (r2 - r1) - 1)).Prime)).card : ℝ) := by
  rw [pairCount_symm]
  simp only [pairCount]
  set P := (𝓼          (N / 20) (N / 2)).filter Nat.Prime
  set h := 2 ^ (r1 + 1) * (2 ^ (r2 - r1) - 1)
  have hh_diff : 2 ^ (r2 + 1) - 2 ^ (r1 + 1) = h := by
    have hpow : 2 ^ (r2 + 1) = 2 ^ (r1 + 1) * 2 ^ (r2 - r1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, show h = 2 ^ (r1 + 1) * (2 ^ (r2 - r1) - 1) from rfl, Nat.mul_sub_left_distrib, mul_one]
  have hsub : P.filter (fun p2 => ∃ p1 ∈ P, p2 + (2 ^ (r2 + 1) - 1) = p1 + (2 ^ (r1 + 1) - 1)) ⊆
      (𝒞          1 (N / 2)).filter (fun p => p.Prime ∧ (p + h).Prime) := by
    intro p2 hp2
    simp only [𝒜                , P, 𝔤             , 𝒦             ] at hp2 ⊢
    rcases hp2 with ⟨⟨⟨hlo, hhi⟩, hp2p⟩, ⟨p1, ⟨_, hp1p⟩, heq⟩⟩
    have h1 : 1 ≤ 2 ^ (r1 + 1) := 𝓺                 
    have h2 : 2 ^ (r1 + 1) ≤ 2 ^ (r2 + 1) := 𝒶                    (by norm_num) (by omega)
    have hp2h : p2 + h = p1 := by omega
    exact ⟨⟨by omega, hhi⟩, hp2p, hp2h ▸ hp1p⟩
  exact_mod_cast 𝓀                   hsub

lemma totient_ratio_two_pow_mul (r1 m : ℕ) (hm1 : 1 ≤ m) :
    ((2 ^ (r1 + 1) * (2 ^ m - 1) : ℕ) : ℝ) /
      (((2 ^ (r1 + 1) * (2 ^ m - 1)).totient : ℕ) : ℝ) =
      2 * (((2 ^ m - 1 : ℕ) : ℝ) / (((2 ^ m - 1).totient : ℕ) : ℝ)) := by
  have h2m_gt1 : 1 < 2 ^ m := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := 𝒶                    (by norm_num) hm1
  have hodd : Odd (2 ^ m - 1) := by
    rcases even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : m ≠ 0)) with ⟨c, hc⟩
    exact ⟨c - 1, by omega⟩
  have hcop : (2 ^ (r1 + 1)).Coprime (2 ^ m - 1) :=
    𝕄                    _ (Nat.coprime_two_left.mpr hodd)
  have htot_mul : (2 ^ (r1 + 1) * (2 ^ m - 1)).totient = (2 ^ (r1 + 1)).totient * (2 ^ m - 1).totient :=
    𝕳               hcop
  have htot_2 : (2 ^ (r1 + 1)).totient = 2 ^ r1 := by
    rw [Nat.totient_prime_pow 𝕍             (by omega)]; simp
  have h2r_ne : ((2 : ℝ) ^ r1) ≠ 0 := by positivity
  have htot_ne : (((2 ^ m - 1).totient : ℕ) : ℝ) ≠ 0 :=
    𝓿.mpr                (𝕁.mpr               (by omega)).ne'
  have hcast_h : ((2 ^ (r1 + 1) * (2 ^ m - 1) : ℕ) : ℝ) = (2 : ℝ) ^ r1 * 2 * ((2 ^ m - 1 : ℕ) : ℝ) := by
    have : 2 ^ (r1 + 1) * (2 ^ m - 1) = 2 ^ r1 * 2 * (2 ^ m - 1) := by simp [pow_succ]
    exact_mod_cast this
  have hcast_t : (((2 ^ (r1 + 1) * (2 ^ m - 1)).totient : ℕ) : ℝ) =
      (2 : ℝ) ^ r1 * (((2 ^ m - 1).totient : ℕ) : ℝ) := by
    rw [htot_mul, htot_2]; push_cast; rfl
  rw [hcast_h, hcast_t]
  field_simp

lemma log_half_ge (N : ℕ) (hN : 2 ^ 30 ≤ N) :
    0.9 * 𝒢        (N : ℝ) ≤ 𝒢        ((N / 2 : ℕ) : ℝ) := by
  have hlogN_ge : 20 ≤ 𝒢        (N : ℝ) := by
    have h2 : (2 : ℝ) ^ (30 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h1 := 𝒽               (by positivity : (0 : ℝ) < (2 : ℝ) ^ (30 : ℕ)) h2
    rw [𝓋           ] at h1; norm_num at h1
    linarith [𝓫                 ]
  have h3 : (N : ℝ) ≤ 3 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 3 * (N / 2))
  have hlog3 : 𝒢        (3 : ℝ) ≤ 2 := by
    have := 𝓔                          (show (0 : ℝ) < 3 by norm_num); linarith
  have h1 := 𝒽               (𝒬.mpr            (by omega)) h3
  rw [𝕒            (by norm_num) (𝒬.mpr            (by omega)).ne'] at h1
  linarith

lemma pairCount_offdiag_step1 (N r1 r2 : ℕ) (hN : 2 * 1000000 ^ 4 ≤ N) (hlt : r1 < r2) :
    pairCount N r1 r2 ≤
      200 * ((N / 2 : ℕ) : ℝ) / (𝒢        ((N / 2 : ℕ) : ℝ)) ^ 2 *
        (((2 ^ (r1 + 1) * (2 ^ (r2 - r1) - 1) : ℕ) : ℝ) /
          (((2 ^ (r1 + 1) * (2 ^ (r2 - r1) - 1)).totient : ℕ) : ℝ)) ^ 2 := by
  have hm1 : 1 ≤ r2 - r1 := 𝔐                 hlt
  have h2m_gt1 : 1 < 2 ^ (r2 - r1) :=
    lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (𝒶                    (by norm_num) hm1)
  have hh_pos : 0 < 2 ^ (r1 + 1) * (2 ^ (r2 - r1) - 1) :=
    𝔪           (𝔟               _) (𝔐                 h2m_gt1)
  have hh_even : Even (2 ^ (r1 + 1) * (2 ^ (r2 - r1) - 1)) :=
    even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero r1)) _)
  exact le_trans (pairCount_le_shifted N r1 r2 hlt)
    (selberg_shifted_primes (N / 2) (2 ^ (r1 + 1) * (2 ^ (r2 - r1) - 1))
      (ten6_pow4_le_div2 hN) hh_pos hh_even)

lemma pairCount_offdiag_coeff (N : ℕ) (hN_ge_2_30 : 2 ^ 30 ≤ N) :
    200 * ((N / 2 : ℕ) : ℝ) / (𝒢        ((N / 2 : ℕ) : ℝ)) ^ 2 * 4 ≤
      2000 * (N : ℝ) / (𝒢        (N : ℝ)) ^ 2 := by
  have hlogN_pos : 0 < 𝒢        (N : ℝ) := 𝓣            (by exact_mod_cast (by omega : 1 < N))
  have hlog_half_ge : 0.9 * 𝒢        (N : ℝ) ≤ 𝒢        ((N / 2 : ℕ) : ℝ) := log_half_ge N hN_ge_2_30
  have hN2_le : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast 𝓨                   N 2
  have hsq_log : (0.9 * 𝒢        (N : ℝ)) ^ 2 ≤ (𝒢        ((N / 2 : ℕ) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlog_half_ge 2
  calc 200 * ((N / 2 : ℕ) : ℝ) / (𝒢        ((N / 2 : ℕ) : ℝ)) ^ 2 * 4
    _ ≤ 200 * ((N : ℝ) / 2) / (𝒢        ((N / 2 : ℕ) : ℝ)) ^ 2 * 4 := by
        have h1 := div_le_div_of_nonneg_right
          (show 200 * ((N / 2 : ℕ) : ℝ) ≤ 200 * ((N : ℝ) / 2) by linarith)
          (sq_nonneg (𝒢        ((N / 2 : ℕ) : ℝ)))
        linarith
    _ ≤ 200 * ((N : ℝ) / 2) / (0.9 * 𝒢        (N : ℝ)) ^ 2 * 4 := by
        have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 200 * ((N : ℝ) / 2))
          (sq_pos_of_pos (by positivity)) hsq_log
        linarith
    _ = (400 / 0.81) * (N : ℝ) / (𝒢        (N : ℝ)) ^ 2 := by ring
    _ ≤ 2000 * (N : ℝ) / (𝒢        (N : ℝ)) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        have : (0 : ℝ) ≤ (N : ℝ) := 𝒻               N; linarith

lemma pairCount_offdiag_bound (N r1 r2 : ℕ) (hN : 2 * 1000000 ^ 4 ≤ N) (hlt : r1 < r2) :
    pairCount N r1 r2 ≤
      2000 * (N : ℝ) / (𝒢        (N : ℝ)) ^ 2 * romF (r2 - r1) := by
  have hm1 : 1 ≤ r2 - r1 := 𝔐                 hlt
  have hstep12 := pairCount_offdiag_step1 N r1 r2 hN hlt
  have hcoeff := pairCount_offdiag_coeff N (le_trans two_pow30_le_two_ten6_pow4 hN)
  clear hN
  rw [totient_ratio_two_pow_mul r1 (r2 - r1) hm1] at hstep12
  have hsq : (2 * (((2 ^ (r2 - r1) - 1 : ℕ) : ℝ) / (((2 ^ (r2 - r1) - 1).totient : ℕ) : ℝ))) ^ 2 =
      4 * romF (r2 - r1) := by
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]; rfl
  rw [hsq, ← mul_assoc] at hstep12
  exact le_trans hstep12 (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))

lemma romanoff_K_bounds (N : ℕ) (hN : 2 ^ 30 ≤ N) :
    let K := Nat.log 2 (N / 20)
    1 ≤ K ∧ 0.5 * 𝒢        (N : ℝ) ≤ (K : ℝ) ∧ (K : ℝ) ≤ 2 * 𝒢        (N : ℝ) := by
  intro K
  have hlogN_ge : 20 ≤ 𝒢        (N : ℝ) := by
    have h2 : (2 : ℝ) ^ (30 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h := 𝒽               (by positivity : (0 : ℝ) < (2 : ℝ) ^ (30 : ℕ)) h2
    rw [𝓋           ] at h; norm_num at h
    linarith [𝓫                 ]
  have hK_pow_le : 2 ^ K ≤ N / 20 := 𝔰                   2 (by omega)
  have hK_pow_gt : N / 20 < 2 ^ (K + 1) := 𝕎                        (by norm_num) (N / 20)
  have hK_ge_1 : 1 ≤ K := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ N / 20)
  have hK_lower : 0.5 * 𝒢        (N : ℝ) ≤ (K : ℝ) := by
    have h1 : (N : ℝ) / 21 ≤ ((N / 20 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 21)]
      exact_mod_cast (by omega : N ≤ (N / 20) * 21)
    have h2 : (N : ℝ) / 21 < (2 : ℝ) ^ (K + 1) := lt_of_le_of_lt h1 (by exact_mod_cast hK_pow_gt)
    have hlog := 𝒽               (by positivity) h2.le
    rw [𝕓            (𝒬.mpr            (by omega)).ne' (by norm_num), 𝓋           ] at hlog
    have hlog21 : 𝒢        21 ≤ 3.5 := by
      have h1' := 𝒽               (by norm_num : (0 : ℝ) < 21) (show (21 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) by norm_num)
      rw [𝓋           ] at h1'; norm_num at h1'
      linarith [𝔉                 ]
    push_cast at hlog
    nlinarith [𝔉                 ]
  have hK_upper : (K : ℝ) ≤ 2 * 𝒢        (N : ℝ) := by
    have h1 : (2 : ℝ) ^ K ≤ (N : ℝ) := by
      exact_mod_cast le_trans hK_pow_le (𝔢               N 20)
    have hlog := 𝒽               (by positivity : (0 : ℝ) < (2 : ℝ) ^ K) h1
    rw [𝓋           ] at hlog
    nlinarith [𝓫                 ]
  exact ⟨hK_ge_1, hK_lower, hK_upper⟩

lemma romanoff_split_tri (N K : ℕ) :
    ∑ r1 ∈ 𝒪            K, ∑ r2 ∈ 𝒪            K, pairCount N r1 r2 =
      (∑ r ∈ 𝒪            K, pairCount N r r) +
        2 * ∑ r1 ∈ 𝒪            K, ∑ r2 ∈ (𝒪            K).filter (fun r2 => r1 < r2), pairCount N r1 r2 := by
  have h1 : ∀ r1 ∈ 𝒪            K, ∑ r2 ∈ 𝒪            K, pairCount N r1 r2 =
      pairCount N r1 r1 +
      (∑ r2 ∈ (𝒪            K).filter (fun r2 => r1 < r2), pairCount N r1 r2) +
      (∑ r2 ∈ (𝒪            K).filter (fun r2 => r2 < r1), pairCount N r1 r2) := by
    intro r1 hr1
    have hdisj1 : Disjoint ({r1} : Finset ℕ) ((𝒪            K).filter (fun r2 => r1 < r2)) := by simp
    have hdisj2 : Disjoint ({r1} ∪ (𝒪            K).filter (fun r2 => r1 < r2))
        ((𝒪            K).filter (fun r2 => r2 < r1)) := by
      rw [𝓠                   ]; intro x hx1 hx2
      simp only [𝔑               , 𝓭                   , 𝒜                ] at hx1 hx2; omega
    have hunion : 𝒪            K = ({r1} ∪ (𝒪            K).filter (fun r2 => r1 < r2)) ∪
        (𝒪            K).filter (fun r2 => r2 < r1) := by
      ext x
      simp only [𝔑               , 𝓭                   , 𝒜                , 𝓆               ]
      rw [𝓆               ] at hr1; omega
    conv_lhs => rw [hunion]
    rw [𝔳                hdisj2, 𝔳                hdisj1, 𝓽                   ]
  rw [𝒩                rfl h1]
  simp_rw [𝓪                     ]
  have hlower : ∑ r1 ∈ 𝒪            K, ∑ r2 ∈ (𝒪            K).filter (fun r2 => r2 < r1), pairCount N r1 r2 =
      ∑ r1 ∈ 𝒪            K, ∑ r2 ∈ (𝒪            K).filter (fun r2 => r1 < r2), pairCount N r1 r2 := by
    simp_rw [𝒲                ]
    rw [𝓉              ]
    apply 𝒩                rfl; intro r2 _
    apply 𝒩                rfl; intro r1 _
    by_cases hlt : r2 < r1
    · rw [if_pos hlt, if_pos hlt, pairCount_symm]
    · rw [if_neg hlt, if_neg hlt]
  rw [hlower]; ring

lemma romanoff_diag_bound (N : ℕ) (hN : 2 ^ 30 ≤ N) :
    ∑ r ∈ 𝒪            (Nat.log 2 (N / 20)), pairCount N r r ≤ 10 * (N : ℝ) := by
  set K := Nat.log 2 (N / 20)
  set P := (𝓼          (N / 20) (N / 2)).filter Nat.Prime
  have hK_upper : (K : ℝ) ≤ 2 * 𝒢        (N : ℝ) := (romanoff_K_bounds N hN).2.2
  have hlogN_pos : 0 < 𝒢        (N : ℝ) := 𝓣            (by exact_mod_cast (by omega : 1 < N))
  have hpc_diag : ∀ r, pairCount N r r = (P.card : ℝ) := by
    intro r; simp only [pairCount, P]; congr 1; congr 1; ext p
    simp only [𝒜                , and_iff_left_iff_imp]; intro hp; exact ⟨p, hp, rfl⟩
  simp_rw [hpc_diag, 𝓂               , 𝓻                , nsmul_eq_mul]
  have hP_le : (P.card : ℝ) ≤ 3 * ((N / 2 : ℕ) : ℝ) / 𝒢        ((N / 2 : ℕ) : ℝ) := by
    have hsub : P ⊆ primesUpTo (N / 2) := by
      intro p hp
      simp only [P, primesUpTo, 𝒜                , 𝔤             , 𝓆               ] at hp ⊢
      exact ⟨by omega, hp.2⟩
    exact le_trans (by exact_mod_cast 𝓀                   hsub) (pi_upper (N / 2) (by omega))
  have hlog_half_ge : 0.9 * 𝒢        (N : ℝ) ≤ 𝒢        ((N / 2 : ℕ) : ℝ) := log_half_ge N hN
  have hN2_le : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast 𝓨                   N 2
  have hP_le2 : (P.card : ℝ) ≤ 5 * (N : ℝ) / 𝒢        (N : ℝ) := by
    calc (P.card : ℝ) ≤ 3 * ((N / 2 : ℕ) : ℝ) / 𝒢        ((N / 2 : ℕ) : ℝ) := hP_le
      _ ≤ 3 * ((N : ℝ) / 2) / 𝒢        ((N / 2 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ 3 * ((N : ℝ) / 2) / (0.9 * 𝒢        (N : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hlog_half_ge
      _ = (5 / 3) * (N : ℝ) / 𝒢        (N : ℝ) := by ring
      _ ≤ 5 * (N : ℝ) / 𝒢        (N : ℝ) := by
          apply div_le_div_of_nonneg_right _ hlogN_pos.le
          have : (0 : ℝ) ≤ (N : ℝ) := 𝒻               N; linarith
  calc (K : ℝ) * (P.card : ℝ)
    _ ≤ (2 * 𝒢        (N : ℝ)) * (5 * (N : ℝ) / 𝒢        (N : ℝ)) :=
        mul_le_mul hK_upper hP_le2 (𝒻               _) (by positivity)
    _ = 10 * (N : ℝ) := by field_simp; ring

lemma romanoff_offdiag_bound (C_R : ℝ) (hCR_pos : 0 < C_R)
    (hCR : ∀ K : ℕ, 1 ≤ K → ∑ m ∈ 𝒞          1 K, romF m ≤ C_R * (K : ℝ))
    (N : ℕ) (hN : 2 * 1000000 ^ 4 ≤ N) :
    let K := Nat.log 2 (N / 20)
    ∑ r1 ∈ 𝒪            K, ∑ r2 ∈ (𝒪            K).filter (fun r2 => r1 < r2), pairCount N r1 r2 ≤
      8000 * C_R * (N : ℝ) := by
  intro K
  have hN_ge_2_30 : 2 ^ 30 ≤ N := le_trans two_pow30_le_two_ten6_pow4 hN
  have hstep1 : ∑ r1 ∈ 𝒪            K, ∑ r2 ∈ (𝒪            K).filter (fun r2 => r1 < r2), pairCount N r1 r2 ≤
      ∑ r1 ∈ 𝒪            K, ∑ r2 ∈ (𝒪            K).filter (fun r2 => r1 < r2),
        (2000 * (N : ℝ) / (𝒢        (N : ℝ)) ^ 2) * romF (r2 - r1) :=
    𝒰                 fun r1 _ => 𝒰                 fun r2 hr2 =>
      pairCount_offdiag_bound N r1 r2 hN (𝒜.mp                 hr2).2
  clear hN
  obtain ⟨hK_ge_1, _, hK_upper⟩ := romanoff_K_bounds N hN_ge_2_30
  have hlogN_pos : 0 < 𝒢        (N : ℝ) := 𝓣            (by exact_mod_cast (by omega : 1 < N))
  calc ∑ r1 ∈ 𝒪            K, ∑ r2 ∈ (𝒪            K).filter (fun r2 => r1 < r2), pairCount N r1 r2
    _ ≤ ∑ r1 ∈ 𝒪            K, ∑ r2 ∈ (𝒪            K).filter (fun r2 => r1 < r2),
          (2000 * (N : ℝ) / (𝒢        (N : ℝ)) ^ 2) * romF (r2 - r1) := hstep1
    _ = (2000 * (N : ℝ) / (𝒢        (N : ℝ)) ^ 2) *
          ∑ r1 ∈ 𝒪            K, ∑ r2 ∈ (𝒪            K).filter (fun r2 => r1 < r2), romF (r2 - r1) := by
        rw [𝒱             ]; apply 𝒩                rfl; intro r1 _; rw [𝒱             ]
    _ ≤ (2000 * (N : ℝ) / (𝒢        (N : ℝ)) ^ 2) *
          ∑ _r1 ∈ 𝒪            K, ∑ m ∈ 𝒞          1 K, romF m := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply 𝒰                ; intro r1 hr1
        have hinj : ∀ a ∈ (𝒪            K).filter (fun r2 => r1 < r2),
            ∀ b ∈ (𝒪            K).filter (fun r2 => r1 < r2), a - r1 = b - r1 → a = b := by
          intro a ha b hb heq
          simp only [𝒜                ] at ha hb; omega
        have hsub : ((𝒪            K).filter (fun r2 => r1 < r2)).image (fun r2 => r2 - r1) ⊆
            𝒞          1 K := by
          intro m hm
          rcases 𝓌.mp                hm with ⟨r2, hr2, rfl⟩
          simp only [𝒜                , 𝓆               , 𝒦             ] at hr2 ⊢; omega
        rw [← 𝓘                (f := romF) hinj]
        exact 𝒯                                     hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ (2000 * (N : ℝ) / (𝒢        (N : ℝ)) ^ 2) * ((K : ℝ) * (C_R * (K : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [𝓂               , 𝓻                , nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hCR K hK_ge_1) (𝒻               K)
    _ ≤ (2000 * (N : ℝ) / (𝒢        (N : ℝ)) ^ 2) * (C_R * (2 * 𝒢        (N : ℝ)) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hK2 : (K : ℝ) ^ 2 ≤ (2 * 𝒢        (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (𝒻               K) hK_upper 2
        nlinarith [hCR_pos]
    _ = 8000 * C_R * (N : ℝ) := by field_simp; ring

lemma romanoff_lower_density :
    ∃ c0 : ℝ, 0 < c0 ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      c0 * (N : ℝ) ≤
        (((𝒞          1 N).filter (fun n => N ≤ 20 * n ∧ Representable n)).card : ℝ) := by
  rcases romanoff_sum_bound with ⟨C_R, hCR_pos, hCR⟩
  refine ⟨(0.025 : ℝ) ^ 2 / (10 + 16000 * C_R), by positivity, 2 * 1000000 ^ 4, fun N hN => ?_⟩
  have hN_ge_2_30 : 2 ^ 30 ≤ N := le_trans two_pow30_le_two_ten6_pow4 hN
  have hoff := romanoff_offdiag_bound C_R hCR_pos hCR N hN
  clear hN
  set K := Nat.log 2 (N / 20)
  set P := (𝓼          (N / 20) (N / 2)).filter Nat.Prime
  set A := (𝒞          1 N).filter (fun n => N ≤ 20 * n ∧ Representable n)
  obtain ⟨_, hK_lower, _⟩ := romanoff_K_bounds N hN_ge_2_30
  have hK_pow_le : 2 ^ K ≤ N / 20 := 𝔰                   2 (by omega)
  have hlogN_pos : 0 < 𝒢        (N : ℝ) := 𝓣            (by exact_mod_cast (by omega : 1 < N))
  have hφ_maps : ∀ rp ∈ 𝒪            K ×ˢ P, rp.2 + (2 ^ (rp.1 + 1) - 1) ∈ A := by
    intro rp hrp
    simp only [𝒷                 , 𝓆               , P, 𝒜                , 𝔤             ] at hrp
    rcases hrp with ⟨hr, ⟨hp_lo, hp_hi⟩, hp_prime⟩
    have h2r1_le : 2 ^ (rp.1 + 1) ≤ N / 20 :=
      le_trans (𝒶                    (by norm_num) (by omega)) hK_pow_le
    have h2r_lt : 2 ^ rp.1 < rp.2 := by
      have : 2 ^ rp.1 ≤ 2 ^ (rp.1 + 1) := 𝒶                    (by norm_num) (by omega)
      omega
    have hrep := representable_prime_add_pow_two rp.1 rp.2 hp_prime h2r_lt
    simp only [A, 𝒜                , 𝒦             ]
    exact ⟨⟨by omega, by omega⟩, by omega, hrep⟩
  let repCnt : ℕ → ℝ := fun n =>
    (((𝒪            K ×ˢ P).filter (fun rp => rp.2 + (2 ^ (rp.1 + 1) - 1) = n)).card : ℝ)
  have hfirst : 0.025 * (N : ℝ) ≤ ∑ n ∈ A, repCnt n := by
    have hsum_eq : ∑ n ∈ A, repCnt n = (K : ℝ) * (P.card : ℝ) := by
      have hnat : ∑ n ∈ A, ((𝒪            K ×ˢ P).filter (fun rp => rp.2 + (2 ^ (rp.1 + 1) - 1) = n)).card =
          (𝒪            K ×ˢ P).card := by
        simpa using 𝓎                               hφ_maps (fun _ => (1 : ℕ))
      have hcast : ∑ n ∈ A, repCnt n = ((𝒪            K ×ˢ P).card : ℝ) := by
        simp only [repCnt]; exact_mod_cast hnat
      rw [hcast, 𝔩                  , 𝓻                , 𝔜           ]
    rw [hsum_eq]
    calc 0.025 * (N : ℝ) = (0.5 * 𝒢        (N : ℝ)) * (0.05 * (N : ℝ) / 𝒢        (N : ℝ)) := by
          field_simp; ring
      _ ≤ (K : ℝ) * (P.card : ℝ) :=
          mul_le_mul hK_lower (primes_in_band N hN_ge_2_30) (by positivity) (by positivity)
  have hsecond : ∑ n ∈ A, (repCnt n) ^ 2 ≤ (10 + 16000 * C_R) * (N : ℝ) := by
    have hsq_eq : ∑ n ∈ A, (repCnt n) ^ 2 =
        ∑ r1 ∈ 𝒪            K, ∑ r2 ∈ 𝒪            K, pairCount N r1 r2 :=
      romanoff_second_moment_identity K P A hφ_maps
    rw [hsq_eq, romanoff_split_tri]
    have hdiag := romanoff_diag_bound N hN_ge_2_30
    linarith
  have hcs := cauchy_schwarz_finset A repCnt
  have hN_pos : (0 : ℝ) < (N : ℝ) := 𝒬.mpr            (by omega)
  have hden_pos : (0 : ℝ) < 10 + 16000 * C_R := by linarith
  have hsq_first : (0.025 * (N : ℝ)) ^ 2 ≤ (∑ n ∈ A, repCnt n) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hfirst 2
  have hcs2 : (0.025 * (N : ℝ)) ^ 2 ≤ (A.card : ℝ) * ((10 + 16000 * C_R) * (N : ℝ)) :=
    le_trans hsq_first (le_trans hcs (mul_le_mul_of_nonneg_left hsecond (𝒻               _)))
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  nlinarith

-- The claimed limit makes every representable integer in a large band satisfy
-- the small-witness condition, so the two counting estimates contradict each other.
theorem contradict_limit (h : Tendsto
    (fun N : ℕ => (OMA.S_erdos_468.f N : ℝ) / (N : ℝ)) atTop (𝓝 0)) : False := by
  rcases romanoff_lower_density with ⟨c0, hc0_pos, N0, hN0⟩
  set δ : ℝ := min (1 / 2) (c0 / 12800)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le1 : δ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hδ_le_c : δ ≤ c0 / 12800 := min_le_right _ _
  have hδ3 : 6400 * δ ^ 3 ≤ c0 / 2 := by
    have h1 : δ ^ 3 ≤ δ := by nlinarith [sq_nonneg δ]
    linarith
  have hev := h.eventually (gt_mem_nhds hδ_pos)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  let N := max N0 (20 * (M + 2))
  have hN : N0 ≤ N := le_max_left _ _
  have hM' : 20 * (M + 2) ≤ N := le_max_right _ _
  have hgood (n : ℕ) (hn : N ≤ 20 * n) : (f n : ℝ) ≤ δ * n := by
    have hn' : n - 1 ≥ M := by omega
    have hpos : 0 < n - 1 := by omega
    have heq : n - 1 + 1 = n := by omega
    have hh : (OMA.S_erdos_468.f (n-1) : ℝ) / ((n-1 : ℕ) : ℝ) < δ := hM _ hn'
    rw [shift_f _ hpos, heq] at hh
    have hl := (div_lt_iff₀ (𝒬.mpr            hpos : (0:ℝ) < ((n-1 : ℕ):ℝ))).mp hh
    exact hl.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast 𝖀          n 1) hδ_pos.le)
  have hfilters : (𝒞          1 N).filter (fun n => N ≤ 20 * n ∧ Representable n) =
      (𝒞          1 N).filter (fun n => N ≤ 20 * n ∧ Representable n ∧ (f n : ℝ) ≤ δ * n) := by
    ext n
    simp only [𝒜                ]
    exact ⟨fun ⟨ha, hb, hc⟩ => ⟨ha, hb, hc, hgood n hb⟩, fun ⟨ha, hb, hc, _⟩ => ⟨ha, hb, hc⟩⟩
  have hl := hN0 N hN
  rw [hfilters] at hl
  have hu := tao_upper_bound N δ hδ_pos
  have hp : (0 : ℝ) < N := 𝒬.mpr            (by omega)
  have hsmall := mul_le_mul_of_nonneg_right hδ3 hp.le
  nlinarith [mul_pos hc0_pos hp]

end OMAerdos468

theorem OMA.disproof : ¬ (type_of% @OMA.S_erdos_468.main) := by
  exact OMAerdos468.contradict_limit
