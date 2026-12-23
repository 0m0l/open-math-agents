import FormalConjectures.Wikipedia.LonelyRunnerConjecture
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
open ENNReal renaming toReal_ofReal → 𝔞,ofReal_ne_top → 𝔟,toReal_mul → 𝖁,sum_lt_top → 𝖂,ofReal → 𝖚,toReal_zero → ď,toReal_natCast → Đ,toReal_mono → đ,sum_ne_top → Ē,ofReal_of_nonpos → ē,ofReal_le_ofReal → Ĕ
open Filter.Eventually renaming of_forall → 𝔂
open Finset renaming mem_filter → 𝒜,range → 𝒝,mem_product → 𝒞,mem_image → 𝒠,Icc → 𝒡,sum_congr → 𝒢,card_le_card → 𝒧,sum_le_sum → 𝒨,mem_biUnion → 𝒩,sum_le_sum_of_subset_of_nonneg → 𝒪,filter_subset → 𝒬,card_image_of_injOn → 𝒭,mem_Icc → 𝒰,univ → 𝒱,card_eq_sum_card_fiberwise → 𝒷,mem_range → 𝒹,mem_erase → 𝒺,mul_sum → 𝒻,mem_insert → 𝒽,not_nonempty_iff_eq_empty → 𝒾,mem_powerset → 𝓀,mem_of_mem_erase → 𝓁,Ico → 𝓋,mem_offDiag → 𝓍,mem_Ico → 𝓏,mem_image_of_mem → 𝓐,mem_union_right → 𝓑,mem_union → 𝓔,mem_union_left → 𝓖,mem_coe → 𝓙,mem_singleton → 𝓚,union_subset → 𝓜,mem_map → 𝓠,mem_insert_of_mem → 𝓡,mem_univ → 𝓥,eq_of_subset_of_card_le → 𝓬,le_sup → 𝓭,sum_div → 𝓯,single_le_sum → 𝓰,sum_insert → 𝓲,sum_filter → 𝓳,prod_pos → 𝓴,sum_mul → 𝓹,sum_eq_zero → 𝓺,min'_mem → 𝓿,sum_nonneg → 𝔀,disjoint_left → 𝔁,sum_bij → 𝔃,card_map → 𝔇,measurableSet_biUnion → 𝔈,card_insert_of_notMem → 𝔉,card_insert_le → 𝔌,prod_congr → 𝔍,card_image_le → 𝔐,add_sum_erase → 𝔑,sum_image → 𝔒,sum_empty → 𝔓,sum_product → 𝔖,exists_max_image → 𝔗,card_empty → 𝔚,sum_sub_distrib → 𝔛,mem_insert_self → 𝔜,card_biUnion_le → 𝔝,filter_eq_self → 𝔢,sum_const → 𝔣,mem_sdiff → 𝔤,card_union_of_disjoint → 𝔦,coe_map → 𝔫,prod_subset → 𝔭,prod_inv_distrib → 𝔳,card_fin → 𝔵,min'_le → 𝔿,sum_singleton → 𝕁,sum_eq_single → 𝕂,card_union_le → 𝕃,sum_filter_add_sum_filter_not → 𝕄,card_sdiff_add_card_eq_card → 𝕈,mem_attach → 𝕐,coe_subset → 𝕑,coe_insert → 𝕒,sum_fiberwise_of_maps_to → 𝕔,mem_inter → 𝕗,sum_comm → 𝕜,card_pos → 𝕝,card_bij → 𝕞,ssubset_iff_of_subset → 𝕟,nonempty_iff_ne_empty → 𝕠,mem_Ioo → 𝕣,filter_eq_empty_iff → 𝕤,mem_singleton_self → 𝕨,card_erase_add_one → 𝕩,sum_product_right → 𝕫,sum_union_inter → 𝕯,prod_const_one → 𝕰,mem_map_of_mem → 𝕱,measurable_sum → 𝕲,insert_subset → 𝕷,sdiff_subset → 𝕻,prod_eq_zero → 𝕼,offDiag_card → 𝕽,card_lt_card → 𝕾,card_le_univ → 𝕿,card_eq_zero → 𝖀,prod_nonneg → 𝖄,card_filter → 𝖅,coe_filter → 𝖏,card_range → 𝖐,sum_boole → 𝖓,prod_add → 𝖙,card → Ć,univ_inter → ĕ,sum_sdiff → Ė,sum_range_sub → ė,sum_range_eq_add_Ico → Ę,sum_pair → ę,sum_nbij → Ě,sum_biUnion → ě,sum_add_distrib → Ĝ,sum_Ico_succ_top → ĝ,product_subset_product → Ğ,prod_sum → ğ,prod_neg → Ġ,prod_le_prod → ġ,prod_insert → Ģ,prod_eq_one → ģ,prod_dvd_prod_of_subset → Ĥ,prod_const → ĥ,prod_attach → Ħ,one_lt_card → ħ,mem_pi → Ĩ,inter_subset_right → ĩ,inter_subset_left → Ī,induction → ī,image_subset_image → Ĭ,filter_subset_filter → ĭ,filter_mem_eq_inter → Į,filter_insert → į,exists_mem_notMem_of_card_lt_card → İ,dvd_prod_of_mem → ı,card_singleton → Ĳ,card_product → ĳ,card_le_card_of_injOn → Ĵ,card_image_of_injective → ĵ,card_erase_lt_of_mem → Ķ,biUnion_subset_biUnion_of_subset_left → ķ,Ioo → ĸ,Ico_self → Ĺ
open Function renaming onFun → 𝔶,comp_apply → 𝕀
open Int renaming natAbs_zero → 𝓧,natAbs_neg → 𝔡,cast_lt → 𝕅,natAbs_of_nonneg → 𝖎,natAbs → 𝖔,natAbs_pos → ą,natAbs_eq → Ĉ,cast_neg → Ċ
open List renaming mem_cons_self → 𝔘,mem_cons → 𝔧,mem_cons_of_mem → 𝔨,pairwise_cons → 𝔮,getElem_of_mem → 𝖍,mem_singleton → 𝖒,getElem_mem → 𝖝,pairwise_singleton → ń,pairwise_iff_getElem → Ņ,not_mem_nil → ņ,mem_singleton_self → Ň
open MeasureTheory renaming integral_indicator → 𝓓,volume → 𝕡,measureReal_nonneg → ċ,integral_add_right_eq_self → Č
open Nat renaming cast_nonneg → 𝒤,mul_div_cancel' → 𝒦,gcd_pos_of_pos_left → 𝒲,prime_of_mem_primeFactors → 𝒳,factorization_eq_zero_of_not_prime → 𝒵,le_of_dvd → 𝓄,factorization_mul → 𝓅,mul_pos → 𝓆,support_factorization → 𝓇,factorization_eq_zero_of_not_dvd → 𝓈,totient → 𝓉,mem_primeFactors → 𝓊,factorization_pow → 𝓗,div_div_eq_div_mul → 𝓛,factorization_gcd → 𝓦,cast_le → 𝓨,divisors → 𝓪,pos_of_ne_zero → 𝓮,gcd_dvd_right → 𝓵,ordProj_dvd → 𝓶,coprime_div_gcd_div_gcd → 𝓷,div_pos → 𝓸,gcd_dvd_left → 𝓻,prod_factorization_pow_eq_self → 𝓽,factorization_div → 𝓾,mem_divisors → 𝔅,div_mul_cancel → 𝔊,div_dvd_of_dvd → 𝔋,cast_zero → 𝔎,factorization_inj → 𝔏,mul_le_mul_right → 𝔔,Coprime → 𝔪,lt_of_lt_of_le → 𝔯,eq_of_mul_eq_mul_left → 𝔱,floor_le → 𝔷,cast_sub → 𝔸,cast_mul → 𝔹,factorization_prod → 𝔺,div_le_self → 𝔾,mul_le_mul → 𝕆,le_floor → 𝕙,cast_max → 𝕚,cast_div → 𝕛,le_ceil → 𝕢,one_le_cast → 𝕥,factorization_le_iff_dvd → 𝕧,prime_dvd_prime_iff_eq → 𝕬,eq_of_mul_eq_mul_right → 𝕭,floor → 𝕳,gcd_comm → 𝕸,cast_sum → 𝕹,cast_one → 𝕺,pos_of_dvd_of_pos → 𝖃,gcdB → 𝖆,gcdA → 𝖇,ceil → 𝖈,mul_max_mul_left → 𝖋,div_le_div_right → 𝖌,mul_le_mul_left → 𝖑,sub_add_cancel → 𝖗,add_sub_cancel → 𝖘,le_induction → 𝖟,cast_ne_zero → Ā,sum_totient → Ă,le_mul_self → ă,cast_div_le → Ą,cast_pos → ĉ
open Real renaming sqrt → 𝒣,rpow_nonneg → 𝒥,rpow_mul → 𝒯,rpow_one → 𝒴,sqrt_le_sqrt → 𝒶,rpow_le_rpow → 𝒸,volume_Ico → 𝒼,sqrt_nonneg → 𝒿,rpow_natCast → 𝓂,rpow_pos_of_pos → 𝓌,mul_rpow → 𝓎,rpow_le_rpow_of_exponent_ge → 𝓘,rpow_neg → 𝓢,rpow_add → 𝓣,zero_rpow → 𝓩,mul_self_sqrt → 𝓼,log → 𝔄,sqrt_sq → 𝔆,norm_eq_abs → 𝔕,rpow_le_one → 𝔥,sum_mul_le_sqrt_mul_sqrt → 𝔩,inv_rpow → 𝔲,rpow_le_one_of_one_le_of_nonpos → 𝕇,sqrt_pos → 𝕉,sqrt_mul → 𝕊,rpow_sub → 𝕌,one_rpow → 𝕍,div_rpow → 𝕎,exp → 𝕕,sqrt_eq_rpow → 𝕖,rpow_le_rpow_of_exponent_le → 𝕘,rpow_le_rpow_of_nonpos → 𝕦,log_le_sub_one_of_pos → 𝕪,rpow_two → 𝕮,sq_sqrt → 𝕴,exp_pos → 𝕵,rpow_lt_rpow → 𝖕,rpow_add_one → 𝖖,one_lt_rpow → 𝖜,log_le_log → 𝖞,log_exp → ć,volume_preimage_mul_left → Ļ,tendsto_sum_range_one_div_nat_succ_atTop → ļ,sqrt_one → Ľ,rpow_neg_one → ľ,rpow_lt_one_of_one_lt_of_neg → Ŀ,rpow_def_of_pos → ŀ,geom_mean_le_arith_mean2_weighted → Ł,finsetProd_rpow → ł,add_one_le_exp → Ń
open Set renaming indicator → 𝓃,InjOn → 𝓒,disjoint_left → 𝓫,mem_iUnion → 𝓱,mem_Ico → 𝔙,indicator_apply → 𝔬,mem_image → 𝔴,mem_union → 𝕏,mem_insert_iff → 𝕓,indicator_of_notMem → 𝕶,indicator_of_mem → 𝖉,mem_ofPred_eq → 𝖛,inter_assoc → ā


/-!
Module 1a: Green-Walker concentration lemma (Lemma 2.1) and GCD extremal bound (Theorem 1.1 / 6.2).
Zero MeasureTheory, pure finite algebra and p-adic valuations.
-/

namespace LRMod1

open Finset BigOperators

section Helpers

lemma rpow_two_mul_half {a p : ℝ} (ha : 0 ≤ a) : (a ^ (p / 2)) ^ 2 = a ^ p := by
  rw [← 𝓂, ← 𝒯 ha]
  norm_num

lemma sum_rpow_half_cs {S' S'' : Finset ℤ} {x y : ℤ → ℝ} {q' : ℝ}
    (hx : ∀ i ∈ S', 0 ≤ x i) (hy : ∀ j ∈ S'', 0 ≤ y j)
    (m : ℤ) (hm : ∀ i ∈ S', i + m ∈ S'') :
    ∑ i ∈ S', (x i * y (i + m)) ^ (q' / 2) ≤ 𝒣 (∑ i ∈ S', x i ^ q') * 𝒣 (∑ j ∈ S'', y j ^ q') := by
  have h1 : ∑ i ∈ S', (x i * y (i + m)) ^ (q' / 2) =
      ∑ i ∈ S', (x i ^ (q' / 2)) * (y (i + m) ^ (q' / 2)) := by
    refine 𝒢 rfl fun i hi => ?_
    exact 𝓎 (hx i hi) (hy (i + m) (hm i hi))
  rw [h1]
  refine (𝔩 S' (fun i => x i ^ (q' / 2))
    (fun i => y (i + m) ^ (q' / 2))).trans ?_
  have hsq1 : ∑ i ∈ S', (x i ^ (q' / 2)) ^ 2 = ∑ i ∈ S', x i ^ q' := 𝒢 rfl fun i hi => rpow_two_mul_half (hx i hi)
  have hsq2 : ∑ i ∈ S', (y (i + m) ^ (q' / 2)) ^ 2 ≤ ∑ j ∈ S'', y j ^ q' := by
    have heq : ∑ i ∈ S', (y (i + m) ^ (q' / 2)) ^ 2 = ∑ i ∈ S', y (i + m) ^ q' := 𝒢 rfl fun i hi => rpow_two_mul_half (hy (i + m) (hm i hi))
    rw [heq]
    have hinj : 𝓒 (fun i : ℤ => i + m) (S' : Set ℤ) := fun a _ b _ h => add_right_cancel h
    rw [← 𝔒 (f := fun j => y j ^ q') (g := fun i => i + m) (by
      intro a ha b hb h; exact hinj ha hb h)]
    refine 𝒪 ?_ ?_
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := 𝒠.mp hj
      exact hm i hi
    · intro j hj _
      exact 𝒥 (hy j hj) _
  rw [hsq1]
  exact mul_le_mul_of_nonneg_left (𝒶 hsq2) (𝒿 _)

lemma geom_sum_nat_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ d ∈ 𝒝 N, r ^ d ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne]
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  have h2 : 0 ≤ r ^ N := pow_nonneg hr0 N
  have heq : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    rw [show r ^ N - 1 = -(1 - r ^ N) by ring, show r - 1 = -(1 - r) by ring, neg_div_neg_eq]
  rw [heq, div_le_div_iff_of_pos_right h1]
  linarith

lemma sum_natAbs_pow_le {M : Finset ℤ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ m ∈ M, r ^ m.natAbs ≤ 1 + 2 * r / (1 - r) := by
  by_cases hM : M.Nonempty
  · obtain ⟨D, hD⟩ : ∃ D : ℕ, ∀ m ∈ M, m.natAbs < D := by
      refine ⟨(M.image 𝖔).sup id + 1, fun m hm => ?_⟩
      have hle : m.natAbs ≤ (M.image 𝖔).sup id := 𝓭 (f := id) (𝓐 𝖔 hm)
      omega
    let T : Finset ℤ := ĸ (-(D : ℤ)) (D : ℤ)
    have hMT : M ⊆ T := by
      intro m hm
      have h := hD m hm
      rw [𝕣]
      omega
    have hsub : ∑ m ∈ M, r ^ m.natAbs ≤ ∑ m ∈ T, r ^ m.natAbs := 𝒪 hMT (fun _ _ _ => pow_nonneg hr0 _)
    refine hsub.trans ?_
    have hsplit : ∑ m ∈ T, r ^ m.natAbs =
        r ^ (0 : ℕ) + ∑ d ∈ 𝓋 1 D, (r ^ d + r ^ d) := by
      have h0 : (0 : ℤ) ∈ T := by
        rw [𝕣]
        have : 0 < D := by
          obtain ⟨m0, hm0⟩ := hM
          have := hD m0 hm0
          omega
        omega
      have hT_eq : T = insert 0 ((𝓋 1 D).biUnion fun d => ({(d : ℤ), -(d : ℤ)} : Finset ℤ)) := by
        ext z
        simp only [T, 𝕣, 𝓏, 𝒽, 𝒩, 𝓚]
        constructor
        · intro hz
          by_cases h0z : z = 0
          · exact Or.inl h0z
          · right
            have hpos : 1 ≤ z.natAbs := ą.mpr h0z
            have hlt : z.natAbs < D := by
              rcases Ĉ z with h | h <;> omega
            refine ⟨z.natAbs, ⟨hpos, hlt⟩, ?_⟩
            rcases Ĉ z with h | h
            · left; exact h
            · right; omega
        · rintro (rfl | ⟨d, ⟨hd1, hd2⟩, rfl | rfl⟩)
          · have : 0 < D := by
              obtain ⟨m0, hm0⟩ := hM
              have := hD m0 hm0
              omega
            omega
          · omega
          · omega
      rw [hT_eq, 𝓲]
      · simp only [𝓧]
        congr 1
        rw [ě]
        · refine 𝒢 rfl fun d hd => ?_
          rw [𝓏] at hd
          rw [ę (by omega : (d : ℤ) ≠ -(d : ℤ))]
          simp
        · intro d1 hd1 d2 hd2 hne
          simp only [𝓙, 𝓏] at hd1 hd2
          rw [𝔶, 𝔁]
          intro z hz1 hz2
          simp only [𝒽, 𝓚] at hz1 hz2
          omega
      · simp only [𝒩, 𝓏, 𝒽, 𝓚]
        rintro ⟨d, ⟨hd1, _⟩, h | h⟩ <;> omega
    rw [hsplit, pow_zero]
    have hsum2 : ∑ d ∈ 𝓋 1 D, (r ^ d + r ^ d) =
        2 * r * ∑ k ∈ 𝒝 (D - 1), r ^ k := by
      have h1 : ∑ d ∈ 𝓋 1 D, (r ^ d + r ^ d) = 2 * ∑ d ∈ 𝓋 1 D, r ^ d := by
        rw [𝒻]
        refine 𝒢 rfl fun d _ => by ring
      rw [h1, mul_assoc]
      congr 1
      rw [𝒻]
      have hDpos : 1 ≤ D := by
        obtain ⟨m0, hm0⟩ := hM
        have := hD m0 hm0
        omega
      have hbij : ∑ d ∈ 𝓋 1 D, r ^ d = ∑ k ∈ 𝒝 (D - 1), r ^ (k + 1) := by
        refine 𝔃 (fun d _ => d - 1) ?_ ?_ ?_ ?_
        · intro d hd; rw [𝓏] at hd; rw [𝒹]; omega
        · intro d1 hd1 d2 hd2 h; rw [𝓏] at hd1 hd2; omega
        · intro k hk; rw [𝒹] at hk
          exact ⟨k + 1, 𝓏.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro d hd; rw [𝓏] at hd; congr 1; omega
      rw [hbij]
      refine 𝒢 rfl fun k _ => by rw [pow_succ']
    rw [hsum2]
    have hgeom := geom_sum_nat_le hr0 hr1 (D - 1)
    have hmul : 2 * r * ∑ k ∈ 𝒝 (D - 1), r ^ k ≤ 2 * r * (1 / (1 - r)) :=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    linarith [show 2 * r * (1 / (1 - r)) = 2 * r / (1 - r) by ring]
  · rw [𝒾.mp hM, 𝔓]
    have : 0 < 1 - r := sub_pos.mpr hr1
    positivity

lemma sum_natAbs_pow_ne_zero_le {M : Finset ℤ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h0 : (0 : ℤ) ∉ M) :
    ∑ m ∈ M, r ^ m.natAbs ≤ 2 * r / (1 - r) := by
  have h := sum_natAbs_pow_le (M := insert 0 M) hr0 hr1
  rw [𝓲 h0, 𝓧, pow_zero] at h
  linarith

lemma sum_natAbs_ge_two_le {M : Finset ℤ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h2 : ∀ m ∈ M, 2 ≤ m.natAbs) :
    ∑ m ∈ M, r ^ (m.natAbs - 2) ≤ 2 / (1 - r) := by
  have h1 : ∑ m ∈ M, r ^ (m.natAbs - 2) * r ^ 2 = ∑ m ∈ M, r ^ m.natAbs := by
    refine 𝒢 rfl fun m hm => ?_
    rw [← pow_add, 𝖗 (h2 m hm)]
  by_cases hr : r = 0
  · subst hr
    have hsub : M ⊆ ({(2 : ℤ), -(2 : ℤ)} : Finset ℤ) ∪ M.filter (fun m => 3 ≤ m.natAbs) := by
      intro m hm
      have := h2 m hm
      by_cases h3 : 3 ≤ m.natAbs
      · exact 𝓑 _ (𝒜.mpr ⟨hm, h3⟩)
      · refine 𝓖 _ ?_
        simp only [𝒽, 𝓚]
        omega
    have h0' : ∑ m ∈ M, (0 : ℝ) ^ (m.natAbs - 2) ≤
        ∑ m ∈ M.filter (fun m => m.natAbs = 2), (1 : ℝ) := by
      rw [← 𝕄 M (fun m => m.natAbs = 2)]
      have hzero : ∑ m ∈ M.filter (fun m => ¬ m.natAbs = 2), (0 : ℝ) ^ (m.natAbs - 2) = 0 := by
        refine 𝓺 fun m hm => ?_
        rw [𝒜] at hm
        have := h2 m hm.1
        rw [zero_pow (by omega)]
      rw [hzero, add_zero]
      refine le_of_eq (𝒢 rfl fun m hm => ?_)
      rw [𝒜] at hm
      simp [hm.2]
    have hcard : (M.filter (fun m => m.natAbs = 2)).card ≤ 2 := by
      have hsub2 : M.filter (fun m => m.natAbs = 2) ⊆ ({(2 : ℤ), -(2 : ℤ)} : Finset ℤ) := by
        intro m hm
        rw [𝒜] at hm
        simp only [𝒽, 𝓚]
        omega
      exact (𝒧 hsub2).trans (by decide)
    calc ∑ m ∈ M, (0 : ℝ) ^ (m.natAbs - 2)
        ≤ (M.filter (fun m => m.natAbs = 2)).card := by simpa using h0'
      _ ≤ 2 := by exact_mod_cast hcard
      _ = 2 / (1 - 0) := by norm_num
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hnot0 : (0 : ℤ) ∉ M := fun h => by have := h2 0 h; simp at this
    have hnot1 : (1 : ℤ) ∉ M := fun h => by have := h2 1 h; simp at this
    have hnotm1 : (-1 : ℤ) ∉ M := fun h => by have := h2 (-1) h; simp at this
    have hall := sum_natAbs_pow_le (M := insert 0 (insert 1 (insert (-1) M))) hr0 hr1
    rw [𝓲 (by simp [hnot0]), 𝓲 (by simp [hnot1]), 𝓲 (by simp [hnotm1])] at hall
    simp only [𝓧, pow_zero, Int.natAbs_one, pow_one,
      show (-1 : ℤ).natAbs = 1 by decide] at hall
    have hMsum : ∑ m ∈ M, r ^ m.natAbs ≤ 2 * r ^ 2 / (1 - r) := by
      have hpos1 : 0 < 1 - r := sub_pos.mpr hr1
      have hid : 2 * r / (1 - r) - 2 * r = 2 * r ^ 2 / (1 - r) := by
        field_simp; ring
      linarith
    rw [← h1, ← 𝓹] at hMsum
    have hr2pos : 0 < r ^ 2 := pow_pos hrpos 2
    have hmul : (∑ m ∈ M, r ^ (m.natAbs - 2)) * r ^ 2 ≤ (2 / (1 - r)) * r ^ 2 := by
      linarith [show (2 / (1 - r)) * r ^ 2 = 2 * r ^ 2 / (1 - r) by ring]
    exact le_of_mul_le_mul_right hmul hr2pos

end Helpers

section Concentration

/-- Explicit constant C_Q for Green-Walker Lemma 2.1 (Hu-Jing Lemma 6.1). -/
noncomputable def gwConst (Q : ℝ) : ℝ :=
  let q' := Q / (Q - 1)
  let B := 60 / (1 - q' / 2)
  11 * (2 : ℝ) ^ (2 / q') * B ^ (2 * Q - 2) + 6 * (2 : ℝ) ^ (1 / q') * B ^ (Q - 1)

lemma gwConst_pos {Q : ℝ} (hQ2 : 2 < Q) : 0 < gwConst Q := by
  unfold gwConst
  dsimp only
  have hQ1 : 0 < Q - 1 := by linarith
  have hq'2 : Q / (Q - 1) / 2 < 1 := by
    rw [div_lt_one (by norm_num), div_lt_iff₀ hQ1]
    linarith
  have hden : 0 < 1 - Q / (Q - 1) / 2 := sub_pos.mpr hq'2
  have hB : 0 < 60 / (1 - Q / (Q - 1) / 2) := div_pos (by norm_num) hden
  positivity

set_option maxHeartbeats 800000 in
/-- Green-Walker Lemma 2.1 / Hu-Jing Lemma 6.1 on a finite support S ⊆ ℤ. -/
theorem gw_concentration {Q : ℝ} (hQ2 : 2 < Q) (hQ3 : Q < 3)
    (S : Finset ℤ) (α β : ℤ → ℝ) (μ : ℤ × ℤ → ℝ)
    (hα0 : ∀ i ∈ S, 0 ≤ α i) (hβ0 : ∀ j ∈ S, 0 ≤ β j)
    (hα1 : ∑ i ∈ S, α i = 1) (hβ1 : ∑ j ∈ S, β j = 1)
    (hμ0 : ∀ p ∈ S ×ˢ S, 0 ≤ μ p) (hμ1 : ∑ p ∈ S ×ˢ S, μ p = 1)
    {c lam : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 4 / 5)
    (hμ : ∀ i ∈ S, ∀ j ∈ S, μ (i, j) ≤ c * lam ^ (i - j).natAbs * (α i * β j) ^ (1 - 1 / Q)) :
    (1 / 9 : ℝ) ≤ c ∧
      ∃ k ∈ S, ∑ p ∈ (S ×ˢ S).filter (fun p => 2 ≤ (p.1 - k).natAbs + (p.2 - k).natAbs), μ p ≤
        gwConst Q * lam ^ (2 * Q - 2) := by
  have hQpos : 0 < Q := by linarith
  have hQ1 : 0 < Q - 1 := by linarith
  set q' : ℝ := Q / (Q - 1) with hq'_def
  have hq'pos : 0 < q' := div_pos hQpos hQ1
  have hq'gt1 : 1 < q' := by
    rw [hq'_def, one_lt_div hQ1]; linarith
  have hq'lt2 : q' < 2 := by
    rw [hq'_def, div_lt_iff₀ hQ1]; linarith
  have h1q' : 1 / q' = 1 - 1 / Q := by
    rw [hq'_def]; field_simp
  have hq'half_lt1 : q' / 2 < 1 := by linarith
  have hq'half_pos : 0 < q' / 2 := by linarith
  have hlam_lt1 : lam < 1 := by linarith
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [𝒾.mp hemp, 𝔓] at hα1
    norm_num at hα1
  let x : ℤ → ℝ := fun i => (α i) ^ (1 / q')
  let y : ℤ → ℝ := fun j => (β j) ^ (1 / q')
  have hx0 : ∀ i ∈ S, 0 ≤ x i := fun i hi => 𝒥 (hα0 i hi) _
  have hy0 : ∀ j ∈ S, 0 ≤ y j := fun j hj => 𝒥 (hβ0 j hj) _
  have hxq' : ∀ i ∈ S, x i ^ q' = α i := fun i hi => by
    dsimp only [x]
    rw [← 𝒯 (hα0 i hi), one_div_mul_cancel hq'pos.ne', 𝒴]
  have hyq' : ∀ j ∈ S, y j ^ q' = β j := fun j hj => by
    dsimp only [y]
    rw [← 𝒯 (hβ0 j hj), one_div_mul_cancel hq'pos.ne', 𝒴]
  have hxsum : ∑ i ∈ S, x i ^ q' = 1 := by
    rw [𝒢 rfl hxq', hα1]
  have hysum : ∑ j ∈ S, y j ^ q' = 1 := by
    rw [𝒢 rfl hyq', hβ1]
  have hxle1 : ∀ i ∈ S, x i ≤ 1 := fun i hi => by
    have hαle1 : α i ≤ 1 := by
      rw [← hα1]
      exact 𝓰 hα0 hi
    exact 𝔥 (hα0 i hi) hαle1 (by positivity)
  have hyle1 : ∀ j ∈ S, y j ≤ 1 := fun j hj => by
    have hβle1 : β j ≤ 1 := by
      rw [← hβ1]
      exact 𝓰 hβ0 hj
    exact 𝔥 (hβ0 j hj) hβle1 (by positivity)
  have hμxy : ∀ i ∈ S, ∀ j ∈ S, μ (i, j) ≤ c * lam ^ (i - j).natAbs * (x i * y j) := by
    intro i hi j hj
    have h := hμ i hi j hj
    rw [← h1q', 𝓎 (hα0 i hi) (hβ0 j hj)] at h
    exact h
  -- Part 1: 1/9 ≤ c
  have hc_lb : (1 / 9 : ℝ) ≤ c := by
    let M : Finset ℤ := (S ×ˢ S).image (fun p => p.2 - p.1)
    have hpart : ∑ p ∈ S ×ˢ S, μ p =
        ∑ m ∈ M, ∑ p ∈ (S ×ˢ S).filter (fun p => p.2 - p.1 = m), μ p := by
      exact (𝕔 (fun p hp => 𝓐 _ hp) μ).symm
    have hfiber : ∀ m ∈ M,
        ∑ p ∈ (S ×ˢ S).filter (fun p => p.2 - p.1 = m), μ p ≤ c * lam ^ m.natAbs := by
      intro m _
      let S_m : Finset ℤ := S.filter (fun i => i + m ∈ S)
      have hbij : ∑ p ∈ (S ×ˢ S).filter (fun p => p.2 - p.1 = m), μ p =
          ∑ i ∈ S_m, μ (i, i + m) := by
        refine 𝔃 (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [𝒜, 𝒞, S_m] at hp ⊢
          exact ⟨hp.1.1, by rw [show p.1 + m = p.2 by omega]; exact hp.1.2⟩
        · intro p1 hp1 p2 hp2 h
          simp only [𝒜] at hp1 hp2
          ext
          · exact h
          · omega
        · intro i hi
          simp only [𝒜, S_m] at hi
          refine ⟨(i, i + m), ?_, rfl⟩
          simp [hi.1, hi.2]
        · intro p hp
          simp only [𝒜] at hp
          congr 1; ext <;> [rfl; omega]
      rw [hbij]
      calc ∑ i ∈ S_m, μ (i, i + m)
          ≤ ∑ i ∈ S_m, c * lam ^ m.natAbs * (x i * y (i + m)) ^ (q' / 2) := by
            refine 𝒨 fun i hi => ?_
            simp only [𝒜, S_m] at hi
            have h1 := hμxy i hi.1 (i + m) hi.2
            have habs : (i - (i + m)).natAbs = m.natAbs := by
              rw [show i - (i + m) = -m by ring, 𝔡]
            rw [habs] at h1
            have hxy0 : 0 ≤ x i * y (i + m) := mul_nonneg (hx0 i hi.1) (hy0 _ hi.2)
            have hxy1 : x i * y (i + m) ≤ 1 := mul_le_one₀ (hxle1 i hi.1) (hy0 _ hi.2) (hyle1 _ hi.2)
            have hrpow : x i * y (i + m) ≤ (x i * y (i + m)) ^ (q' / 2) := by
              by_cases hz : x i * y (i + m) = 0
              · rw [hz, 𝓩 hq'half_pos.ne']
              · have hpos : 0 < x i * y (i + m) := lt_of_le_of_ne hxy0 (Ne.symm hz)
                simpa using 𝓘 hpos hxy1 hq'half_lt1.le
            exact h1.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
        _ = c * lam ^ m.natAbs * ∑ i ∈ S_m, (x i * y (i + m)) ^ (q' / 2) := by
            rw [𝒻]
        _ ≤ c * lam ^ m.natAbs * (𝒣 (∑ i ∈ S_m, x i ^ q') * 𝒣 (∑ j ∈ S, y j ^ q')) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact sum_rpow_half_cs (fun i hi => hx0 i (𝒜.mp hi).1) hy0 m
              (fun i hi => (𝒜.mp hi).2)
        _ ≤ c * lam ^ m.natAbs * (𝒣 1 * 𝒣 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hxsub : ∑ i ∈ S_m, x i ^ q' ≤ 1 := by
              rw [← hxsum]
              exact 𝒪 (𝒬 _ _)
                (fun i hi _ => 𝒥 (hx0 i hi) _)
            rw [hysum]
            exact mul_le_mul_of_nonneg_right (𝒶 hxsub) (𝒿 _)
        _ = c * lam ^ m.natAbs := by simp
    have htotal : (1 : ℝ) ≤ c * 9 := by
      calc (1 : ℝ) = ∑ p ∈ S ×ˢ S, μ p := hμ1.symm
        _ = ∑ m ∈ M, ∑ p ∈ (S ×ˢ S).filter (fun p => p.2 - p.1 = m), μ p := hpart
        _ ≤ ∑ m ∈ M, c * lam ^ m.natAbs := 𝒨 hfiber
        _ = c * ∑ m ∈ M, lam ^ m.natAbs := by rw [𝒻]
        _ ≤ c * (1 + 2 * lam / (1 - lam)) :=
            mul_le_mul_of_nonneg_left (sum_natAbs_pow_le hlam0.le hlam_lt1) hc0.le
        _ ≤ c * 9 := by
            refine mul_le_mul_of_nonneg_left ?_ hc0.le
            have h1mlam : 0 < 1 - lam := by linarith
            rw [show (9 : ℝ) = 1 + 8 by norm_num]
            have : 2 * lam / (1 - lam) ≤ 8 := by
              rw [div_le_iff₀ h1mlam]; linarith
            linarith
    linarith
  refine ⟨hc_lb, ?_⟩
  -- Part 2: Concentration around maximizer k ∈ S of x i * y i
  obtain ⟨k, hkS, hkmax⟩ := 𝔗 S (fun i => x i * y i) hS_ne
  refine ⟨k, hkS, ?_⟩
  set γ : ℝ := 1 - x k * y k with hγ_def
  have hγ0 : 0 ≤ γ := by
    have : x k * y k ≤ 1 := mul_le_one₀ (hxle1 k hkS) (hy0 k hkS) (hyle1 k hkS)
    linarith
  have hγ1 : γ ≤ 1 := by
    have : 0 ≤ x k * y k := mul_nonneg (hx0 k hkS) (hy0 k hkS)
    linarith
  have hxk_ge : 1 - γ ≤ x k := by
    have : x k * y k ≤ x k * 1 := mul_le_mul_of_nonneg_left (hyle1 k hkS) (hx0 k hkS)
    linarith
  have hyk_ge : 1 - γ ≤ y k := by
    have : x k * y k ≤ 1 * y k := mul_le_mul_of_nonneg_right (hxle1 k hkS) (hy0 k hkS)
    linarith
  have h1mγ_ge : 1 - 2 * γ ≤ (1 - γ) ^ q' := by
    have h1mγ0 : 0 ≤ 1 - γ := by linarith
    have h1mγ1 : 1 - γ ≤ 1 := by linarith
    have hpow : (1 - γ) ^ (2 : ℝ) ≤ (1 - γ) ^ q' := by
      by_cases hz : 1 - γ = 0
      · rw [hz, 𝓩 (by norm_num), 𝓩 hq'pos.ne']
      · exact 𝓘 (lt_of_le_of_ne h1mγ0 (Ne.symm hz)) h1mγ1 hq'lt2.le
    have hsq : (1 - γ) ^ (2 : ℝ) = (1 - γ) ^ (2 : ℕ) := 𝕮 (1 - γ)
    rw [hsq] at hpow
    nlinarith
  have hx_tail : ∑ i ∈ S.erase k, x i ^ q' ≤ 2 * γ := by
    have h1 : x k ^ q' + ∑ i ∈ S.erase k, x i ^ q' = 1 := by
      rw [𝔑 S (fun i => x i ^ q') hkS, hxsum]
    have h2 : (1 - γ) ^ q' ≤ x k ^ q' := 𝒸 (by linarith) hxk_ge hq'pos.le
    linarith
  have hy_tail : ∑ j ∈ S.erase k, y j ^ q' ≤ 2 * γ := by
    have h1 : y k ^ q' + ∑ j ∈ S.erase k, y j ^ q' = 1 := by
      rw [𝔑 S (fun j => y j ^ q') hkS, hysum]
    have h2 : (1 - γ) ^ q' ≤ y k ^ q' := 𝒸 (by linarith) hyk_ge hq'pos.le
    linarith
  have hx_pt : ∀ i ∈ S.erase k, x i ≤ (2 * γ) ^ (1 / q') := by
    intro i hi
    have hiS : i ∈ S := 𝓁 hi
    have hle : x i ^ q' ≤ 2 * γ :=
      (𝓰 (fun u hu => 𝒥 (hx0 u (𝓁 hu)) _) hi).trans hx_tail
    have hpow := 𝒸 (𝒥 (hx0 i hiS) _) hle (by positivity : (0 : ℝ) ≤ 1 / q')
    rwa [← 𝒯 (hx0 i hiS), mul_one_div_cancel hq'pos.ne', 𝒴] at hpow
  have hy_pt : ∀ j ∈ S.erase k, y j ≤ (2 * γ) ^ (1 / q') := by
    intro j hj
    have hjS : j ∈ S := 𝓁 hj
    have hle : y j ^ q' ≤ 2 * γ :=
      (𝓰 (fun u hu => 𝒥 (hy0 u (𝓁 hu)) _) hj).trans hy_tail
    have hpow := 𝒸 (𝒥 (hy0 j hjS) _) hle (by positivity : (0 : ℝ) ≤ 1 / q')
    rwa [← 𝒯 (hy0 j hjS), mul_one_div_cancel hq'pos.ne', 𝒴] at hpow
  -- Trivial case γ = 0
  by_cases hγz : γ = 0
  · have hzero : ∑ p ∈ (S ×ˢ S).filter (fun p => 2 ≤ (p.1 - k).natAbs + (p.2 - k).natAbs), μ p = 0 := by
      refine 𝓺 fun p hp => ?_
      simp only [𝒜, 𝒞] at hp
      have hne : p.1 ≠ k ∨ p.2 ≠ k := by
        by_contra h
        push Not at h
        rw [h.1, h.2, sub_self, 𝓧] at hp
        omega
      have hprod0 : x p.1 * y p.2 = 0 := by
        rcases hne with h1 | h2
        · have hxle := hx_pt p.1 (𝒺.mpr ⟨h1, hp.1.1⟩)
          rw [hγz, mul_zero, 𝓩 (by positivity)] at hxle
          have : x p.1 = 0 := le_antisymm hxle (hx0 p.1 hp.1.1)
          rw [this, zero_mul]
        · have hyle := hy_pt p.2 (𝒺.mpr ⟨h2, hp.1.2⟩)
          rw [hγz, mul_zero, 𝓩 (by positivity)] at hyle
          have : y p.2 = 0 := le_antisymm hyle (hy0 p.2 hp.1.2)
          rw [this, mul_zero]
      have hle := hμxy p.1 hp.1.1 p.2 hp.1.2
      rw [hprod0, mul_zero] at hle
      exact le_antisymm hle (hμ0 p (𝒞.mpr hp.1))
    rw [hzero]
    exact mul_nonneg (gwConst_pos hQ2).le (𝒥 hlam0.le _)
  have hγpos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγz)
  have h2γpos : 0 < 2 * γ := by positivity
  have hμ1' : ∀ i ∈ S, ∀ j ∈ S, μ (i, j) ≤ lam ^ (i - j).natAbs * (x i * y j) := by
    intro i hi j hj
    have h := hμxy i hi j hj
    calc μ (i, j) ≤ c * lam ^ (i - j).natAbs * (x i * y j) := h
      _ ≤ 1 * lam ^ (i - j).natAbs * (x i * y j) := by
          gcongr
          exact mul_nonneg (hx0 i hi) (hy0 j hj)
      _ = lam ^ (i - j).natAbs * (x i * y j) := by ring
  -- Define the 6 sets partitioning S ×ˢ S
  let S1 := (S ×ˢ S).filter (fun p => p.1 ≠ k ∧ p.2 ≠ k ∧ p.1 ≠ p.2)
  let S2 := (S ×ˢ S).filter (fun p => p.1 = k ∧ 2 ≤ (p.2 - k).natAbs)
  let S3 := (S ×ˢ S).filter (fun p => p.2 = k ∧ 2 ≤ (p.1 - k).natAbs)
  let S4 := (S ×ˢ S).filter (fun p =>
    (p.1 = k ∧ (p.2 - k).natAbs = 1) ∨ (p.2 = k ∧ (p.1 - k).natAbs = 1))
  let S5 := (S ×ˢ S).filter (fun p => p.1 = p.2 ∧ p.1 ≠ k)
  let S56 := (S ×ˢ S).filter (fun p => p.1 = p.2)
  -- Bound B1
  have hB1 : ∑ p ∈ S1, μ p ≤ 10 * lam * (2 * γ) ^ (2 / q') := by
    let M1 : Finset ℤ := S1.image (fun p => p.2 - p.1)
    have h0M1 : (0 : ℤ) ∉ M1 := by
      simp only [M1, 𝒠, S1, 𝒜]
      rintro ⟨p, ⟨_, _, _, hne⟩, heq⟩
      omega
    have hpart : ∑ p ∈ S1, μ p = ∑ m ∈ M1, ∑ p ∈ S1.filter (fun p => p.2 - p.1 = m), μ p :=
      (𝕔 (fun p hp => 𝓐 _ hp) μ).symm
    have hfib : ∀ m ∈ M1,
        ∑ p ∈ S1.filter (fun p => p.2 - p.1 = m), μ p ≤ lam ^ m.natAbs * (2 * γ) ^ (2 / q') := by
      intro m _
      let T : Finset ℤ := (S.erase k).filter (fun i => i + m ∈ S.erase k ∧ i ≠ i + m)
      have hbij : ∑ p ∈ S1.filter (fun p => p.2 - p.1 = m), μ p = ∑ i ∈ T, μ (i, i + m) := by
        refine 𝔃 (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [𝒜, S1, 𝒞, T, 𝒺] at hp ⊢
          refine ⟨⟨hp.1.2.1, hp.1.1.1⟩, ⟨?_, ?_⟩, ?_⟩
          · have : p.1 + m = p.2 := by omega
            rw [this]; exact hp.1.2.2.1
          · have : p.1 + m = p.2 := by omega
            rw [this]; exact hp.1.1.2
          · omega
        · intro p1 hp1 p2 hp2 h
          simp only [𝒜] at hp1 hp2
          ext <;> [exact h; omega]
        · intro i hi
          simp only [𝒜, T, 𝒺] at hi
          refine ⟨(i, i + m), ?_, rfl⟩
          simp [S1, hi.1.1, hi.1.2, hi.2.1.1, hi.2.1.2, hi.2.2]
        · intro p hp
          simp only [𝒜] at hp
          congr 1; ext <;> [rfl; omega]
      rw [hbij]
      have hpt : ∀ i ∈ T, μ (i, i + m) ≤
          lam ^ m.natAbs * (2 * γ) ^ (2 / q' - 1) * (x i * y (i + m)) ^ (q' / 2) := by
        intro i hi
        simp only [𝒜, T, 𝒺] at hi
        have h1 := hμ1' i hi.1.2 (i + m) hi.2.1.2
        rw [show (i - (i + m)).natAbs = m.natAbs by
          rw [show i - (i + m) = -m by ring, 𝔡]] at h1
        have hxy_le : x i * y (i + m) ≤ (2 * γ) ^ (2 / q') := by
          have h1' := hx_pt i (𝒺.mpr hi.1)
          have h2' := hy_pt (i + m) (𝒺.mpr hi.2.1)
          calc x i * y (i + m)
              ≤ (2 * γ) ^ (1 / q') * (2 * γ) ^ (1 / q') :=
                mul_le_mul h1' h2' (hy0 _ hi.2.1.2) (𝒥 h2γpos.le _)
            _ = (2 * γ) ^ (2 / q') := by
                rw [← 𝓣 h2γpos]; congr 1; ring
        have hxy0 : 0 ≤ x i * y (i + m) := mul_nonneg (hx0 i hi.1.2) (hy0 _ hi.2.1.2)
        have hdecomp : x i * y (i + m) ≤ (2 * γ) ^ (2 / q' - 1) * (x i * y (i + m)) ^ (q' / 2) := by
          have hpow1 : (x i * y (i + m)) ^ (1 - q' / 2) ≤ ((2 * γ) ^ (2 / q')) ^ (1 - q' / 2) := 𝒸 hxy0 hxy_le (by linarith)
          rw [← 𝒯 h2γpos.le,
              show 2 / q' * (1 - q' / 2) = 2 / q' - 1 by field_simp] at hpow1
          calc x i * y (i + m)
              = (x i * y (i + m)) ^ (1 - q' / 2) * (x i * y (i + m)) ^ (q' / 2) := by
                by_cases hz : x i * y (i + m) = 0
                · rw [hz, 𝓩 (by linarith), zero_mul]
                · rw [← 𝓣 (lt_of_le_of_ne hxy0 (Ne.symm hz)),
                      sub_add_cancel, 𝒴]
            _ ≤ (2 * γ) ^ (2 / q' - 1) * (x i * y (i + m)) ^ (q' / 2) :=
                mul_le_mul_of_nonneg_right hpow1 (𝒥 hxy0 _)
        calc μ (i, i + m)
            ≤ lam ^ m.natAbs * (x i * y (i + m)) := h1
          _ ≤ lam ^ m.natAbs * ((2 * γ) ^ (2 / q' - 1) * (x i * y (i + m)) ^ (q' / 2)) :=
              mul_le_mul_of_nonneg_left hdecomp (pow_nonneg hlam0.le _)
          _ = lam ^ m.natAbs * (2 * γ) ^ (2 / q' - 1) * (x i * y (i + m)) ^ (q' / 2) := by ring
      calc ∑ i ∈ T, μ (i, i + m)
          ≤ ∑ i ∈ T, lam ^ m.natAbs * (2 * γ) ^ (2 / q' - 1) * (x i * y (i + m)) ^ (q' / 2) := 𝒨 hpt
        _ = lam ^ m.natAbs * (2 * γ) ^ (2 / q' - 1) * ∑ i ∈ T, (x i * y (i + m)) ^ (q' / 2) := by
            rw [𝒻]
        _ ≤ lam ^ m.natAbs * (2 * γ) ^ (2 / q' - 1) *
              (𝒣 (∑ i ∈ T, x i ^ q') * 𝒣 (∑ j ∈ S.erase k, y j ^ q')) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact sum_rpow_half_cs
              (fun i hi => hx0 i (𝓁 (𝒜.mp hi).1))
              (fun j hj => hy0 j (𝓁 hj))
              m (fun i hi => (𝒜.mp hi).2.1)
        _ ≤ lam ^ m.natAbs * (2 * γ) ^ (2 / q' - 1) * (𝒣 (2 * γ) * 𝒣 (2 * γ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hxT : ∑ i ∈ T, x i ^ q' ≤ 2 * γ :=
              (𝒪 (𝒬 _ _)
                (fun i hi _ => 𝒥 (hx0 i (𝓁 hi)) _)).trans hx_tail
            exact mul_le_mul (𝒶 hxT) (𝒶 hy_tail)
              (𝒿 _) (𝒿 _)
        _ = lam ^ m.natAbs * (2 * γ) ^ (2 / q') := by
            rw [𝓼 h2γpos.le, mul_assoc]
            congr 1
            rw [show (2 * γ) ^ (2 / q') = (2 * γ) ^ (2 / q' - 1) * (2 * γ) by
              rw [← 𝖖 h2γpos.ne', sub_add_cancel]]
    calc ∑ p ∈ S1, μ p
        = ∑ m ∈ M1, ∑ p ∈ S1.filter (fun p => p.2 - p.1 = m), μ p := hpart
      _ ≤ ∑ m ∈ M1, lam ^ m.natAbs * (2 * γ) ^ (2 / q') := 𝒨 hfib
      _ = (∑ m ∈ M1, lam ^ m.natAbs) * (2 * γ) ^ (2 / q') := by rw [𝓹]
      _ ≤ (2 * lam / (1 - lam)) * (2 * γ) ^ (2 / q') :=
          mul_le_mul_of_nonneg_right (sum_natAbs_pow_ne_zero_le hlam0.le hlam_lt1 h0M1)
            (𝒥 h2γpos.le _)
      _ ≤ 10 * lam * (2 * γ) ^ (2 / q') := by
          refine mul_le_mul_of_nonneg_right ?_ (𝒥 h2γpos.le _)
          have h1mlam : 0 < 1 - lam := by linarith
          rw [div_le_iff₀ h1mlam]; nlinarith [hlam0, hlam1]
  -- Helper for B2 and B3
  have hB23_aux : ∀ (w : ℤ → ℝ), (∀ j ∈ S, 0 ≤ w j) →
      (∑ j ∈ S.erase k, w j ^ q' ≤ 2 * γ) →
      (∀ j ∈ S.erase k, w j ≤ (2 * γ) ^ (1 / q')) →
      ∑ j ∈ S.filter (fun j => 2 ≤ (j - k).natAbs), lam ^ (j - k).natAbs * w j ≤
        3 * lam ^ 2 * (2 * γ) ^ (1 / q') := by
    intro w hw0 hw_tail hw_pt
    let J := S.filter (fun j => 2 ≤ (j - k).natAbs)
    have hJsub : J ⊆ S.erase k := by
      intro j hj
      simp only [J, 𝒜, 𝒺] at hj ⊢
      exact ⟨by intro heq; rw [heq, sub_self, 𝓧] at hj; omega, hj.1⟩
    have hpt : ∀ j ∈ J, lam ^ (j - k).natAbs * w j ≤
        lam ^ 2 * (2 * γ) ^ (1 / q' - 1 / 2) * ((4 / 5 : ℝ) ^ ((j - k).natAbs - 2) * w j ^ (q' / 2)) := by
      intro j hj
      have hjS : j ∈ S := (𝒜.mp hj).1
      have hge2 : 2 ≤ (j - k).natAbs := (𝒜.mp hj).2
      have hlam_bd : lam ^ (j - k).natAbs ≤ lam ^ 2 * (4 / 5 : ℝ) ^ ((j - k).natAbs - 2) := by
        calc lam ^ (j - k).natAbs
            = lam ^ (2 + ((j - k).natAbs - 2)) := by congr 1; omega
          _ = lam ^ 2 * lam ^ ((j - k).natAbs - 2) := pow_add _ _ _
          _ ≤ lam ^ 2 * (4 / 5 : ℝ) ^ ((j - k).natAbs - 2) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam0.le hlam1 _) (pow_nonneg hlam0.le 2)
      have hw_decomp : w j ≤ (2 * γ) ^ (1 / q' - 1 / 2) * w j ^ (q' / 2) := by
        have h1 : w j ^ (1 - q' / 2) ≤ ((2 * γ) ^ (1 / q')) ^ (1 - q' / 2) := 𝒸 (hw0 j hjS) (hw_pt j (hJsub hj)) (by linarith)
        rw [← 𝒯 h2γpos.le,
            show 1 / q' * (1 - q' / 2) = 1 / q' - 1 / 2 by field_simp] at h1
        calc w j
            = w j ^ (1 - q' / 2) * w j ^ (q' / 2) := by
              by_cases hz : w j = 0
              · rw [hz, 𝓩 (by linarith), zero_mul]
              · rw [← 𝓣 (lt_of_le_of_ne (hw0 j hjS) (Ne.symm hz)),
                    sub_add_cancel, 𝒴]
          _ ≤ (2 * γ) ^ (1 / q' - 1 / 2) * w j ^ (q' / 2) :=
              mul_le_mul_of_nonneg_right h1 (𝒥 (hw0 j hjS) _)
      calc lam ^ (j - k).natAbs * w j
          ≤ (lam ^ 2 * (4 / 5 : ℝ) ^ ((j - k).natAbs - 2)) *
              ((2 * γ) ^ (1 / q' - 1 / 2) * w j ^ (q' / 2)) :=
            mul_le_mul hlam_bd hw_decomp (hw0 j hjS) (by positivity)
        _ = lam ^ 2 * (2 * γ) ^ (1 / q' - 1 / 2) *
              ((4 / 5 : ℝ) ^ ((j - k).natAbs - 2) * w j ^ (q' / 2)) := by ring
    calc ∑ j ∈ J, lam ^ (j - k).natAbs * w j
        ≤ ∑ j ∈ J, lam ^ 2 * (2 * γ) ^ (1 / q' - 1 / 2) *
            ((4 / 5 : ℝ) ^ ((j - k).natAbs - 2) * w j ^ (q' / 2)) := 𝒨 hpt
      _ = lam ^ 2 * (2 * γ) ^ (1 / q' - 1 / 2) *
            ∑ j ∈ J, (4 / 5 : ℝ) ^ ((j - k).natAbs - 2) * w j ^ (q' / 2) := by rw [𝒻]
      _ ≤ lam ^ 2 * (2 * γ) ^ (1 / q' - 1 / 2) *
            (𝒣 (∑ j ∈ J, ((4 / 5         : ℝ) ^ ((j - k).natAbs - 2)) ^ 2) * 𝒣 (∑ j ∈ J, (w j ^ (q' / 2)) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact 𝔩 J _ _
      _ ≤ lam ^ 2 * (2 * γ) ^ (1 / q' - 1 / 2) * (3 * 𝒣 (2 * γ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hgeom : ∑ j ∈ J, ((4 / 5 : ℝ) ^ ((j - k).natAbs - 2)) ^ 2 ≤ 9 := by
            let MJ := J.image (fun j => j - k)
            have hinj : 𝓒 (fun j : ℤ => j - k) (J : Set ℤ) := fun a _ b _ h => sub_left_inj.mp h
            have heq : ∑ j ∈ J, ((4 / 5 : ℝ) ^ ((j - k).natAbs - 2)) ^ 2 =
                ∑ m ∈ MJ, (16 / 25 : ℝ) ^ (m.natAbs - 2) := by
              rw [𝔒 (fun a ha b hb h => hinj ha hb h)]
              refine 𝒢 rfl fun j _ => ?_
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [heq]
            have hge2 : ∀ m ∈ MJ, 2 ≤ m.natAbs := by
              intro m hm
              obtain ⟨j, hj, rfl⟩ := 𝒠.mp hm
              exact (𝒜.mp hj).2
            have hbd := sum_natAbs_ge_two_le (M := MJ) (r := (16 / 25 : ℝ)) (by norm_num) (by norm_num) hge2
            linarith
          have hwJ : ∑ j ∈ J, (w j ^ (q' / 2)) ^ 2 ≤ 2 * γ := by
            have heq : ∑ j ∈ J, (w j ^ (q' / 2)) ^ 2 = ∑ j ∈ J, w j ^ q' := 𝒢 rfl fun j hj => rpow_two_mul_half (hw0 j (𝒜.mp hj).1)
            rw [heq]
            exact (𝒪 hJsub
              (fun j hj _ => 𝒥 (hw0 j (𝓁 hj)) _)).trans hw_tail
          have hsq3 : 𝒣 (∑ j ∈ J, ((4 / 5 : ℝ) ^ ((j - k).natAbs - 2)) ^ 2) ≤ 3 := by
            calc 𝒣 _ ≤ 𝒣 9 := 𝒶 hgeom
              _ = 3 := by norm_num
          exact mul_le_mul hsq3 (𝒶 hwJ) (𝒿 _) (by norm_num)
      _ = 3 * lam ^ 2 * (2 * γ) ^ (1 / q') := by
          rw [𝕖]
          have hadd : (2 * γ) ^ (1 / q' - 1 / 2) * (2 * γ) ^ (1 / 2 : ℝ) = (2 * γ) ^ (1 / q') := by
            rw [← 𝓣 h2γpos]; congr 1; ring
          calc lam ^ 2 * (2 * γ) ^ (1 / q' - 1 / 2) * (3 * (2 * γ) ^ (1 / 2 : ℝ))
              = 3 * lam ^ 2 * ((2 * γ) ^ (1 / q' - 1 / 2) * (2 * γ) ^ (1 / 2 : ℝ)) := by ring
            _ = 3 * lam ^ 2 * (2 * γ) ^ (1 / q') := by rw [hadd]
  -- Bound B2
  have hB2 : ∑ p ∈ S2, μ p ≤ 3 * lam ^ 2 * (2 * γ) ^ (1 / q') := by
    have hbij : ∑ p ∈ S2, μ p = ∑ j ∈ S.filter (fun j => 2 ≤ (j - k).natAbs), μ (k, j) := by
      refine 𝔃 (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro p hp; simp only [S2, 𝒜, 𝒞] at hp ⊢
        exact ⟨hp.1.2, hp.2.2⟩
      · intro p1 hp1 p2 hp2 h; simp only [S2, 𝒜] at hp1 hp2
        exact Prod.ext (hp1.2.1.trans hp2.2.1.symm) h
      · intro j hj; simp only [𝒜] at hj
        exact ⟨(k, j), by simp [S2, hkS, hj.1, hj.2], rfl⟩
      · intro p hp; simp only [S2, 𝒜] at hp
        exact congrArg μ (Prod.ext hp.2.1 rfl)
    rw [hbij]
    refine (𝒨 fun j hj => ?_).trans (hB23_aux y hy0 hy_tail hy_pt)
    have hjS := (𝒜.mp hj).1
    have h1 := hμ1' k hkS j hjS
    rw [show (k - j).natAbs = (j - k).natAbs by rw [← 𝔡, neg_sub]] at h1
    calc μ (k, j) ≤ lam ^ (j - k).natAbs * (x k * y j) := h1
      _ ≤ lam ^ (j - k).natAbs * (1 * y j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hxle1 k hkS) (hy0 j hjS)) (pow_nonneg hlam0.le _)
      _ = lam ^ (j - k).natAbs * y j := by ring
  -- Bound B3
  have hB3 : ∑ p ∈ S3, μ p ≤ 3 * lam ^ 2 * (2 * γ) ^ (1 / q') := by
    have hbij : ∑ p ∈ S3, μ p = ∑ i ∈ S.filter (fun i => 2 ≤ (i - k).natAbs), μ (i, k) := by
      refine 𝔃 (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp; simp only [S3, 𝒜, 𝒞] at hp ⊢
        exact ⟨hp.1.1, hp.2.2⟩
      · intro p1 hp1 p2 hp2 h; simp only [S3, 𝒜] at hp1 hp2
        exact Prod.ext h (hp1.2.1.trans hp2.2.1.symm)
      · intro i hi; simp only [𝒜] at hi
        exact ⟨(i, k), by simp [S3, hkS, hi.1, hi.2], rfl⟩
      · intro p hp; simp only [S3, 𝒜] at hp
        exact congrArg μ (Prod.ext rfl hp.2.1)
    rw [hbij]
    refine (𝒨 fun i hi => ?_).trans (hB23_aux x hx0 hx_tail hx_pt)
    have hiS := (𝒜.mp hi).1
    have h1 := hμ1' i hiS k hkS
    calc μ (i, k) ≤ lam ^ (i - k).natAbs * (x i * y k) := h1
      _ ≤ lam ^ (i - k).natAbs * (x i * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hyle1 k hkS) (hx0 i hiS)) (pow_nonneg hlam0.le _)
      _ = lam ^ (i - k).natAbs * x i := by ring
  -- Bound B4
  have hB4 : ∑ p ∈ S4, μ p ≤ 4 * lam * (2 * γ) ^ (1 / q') := by
    have hcard : S4.card ≤ 4 := by
      let F : Finset (ℤ × ℤ) := {(k, k + 1), (k, k - 1), (k + 1, k), (k - 1, k)}
      have hsub : S4 ⊆ F := by
        intro p hp
        simp only [S4, 𝒜] at hp
        simp only [F, 𝒽, 𝓚, Prod.ext_iff]
        rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : p.2 = k + 1 ∨ p.2 = k - 1 := by omega
          rcases this with h | h <;> [left; (right; left)] <;> exact ⟨h1, h⟩
        · have : p.1 = k + 1 ∨ p.1 = k - 1 := by omega
          rcases this with h | h <;> [(right; right; left); (right; right; right)] <;> exact ⟨h, h1⟩
      have hF : F.card ≤ 4 := by
        have h1 := 𝔌 (k, k + 1) ({(k, k - 1), (k + 1, k), (k - 1, k)} : Finset (ℤ × ℤ))
        have h2 := 𝔌 (k, k - 1) ({(k + 1, k), (k - 1, k)} : Finset (ℤ × ℤ))
        have h3 := 𝔌 (k + 1, k) ({(k - 1, k)} : Finset (ℤ × ℤ))
        have h4 : ({(k - 1, k)} : Finset (ℤ × ℤ)).card = 1 := Ĳ _
        dsimp only [F]
        omega
      exact (𝒧 hsub).trans hF
    have hpt : ∀ p ∈ S4, μ p ≤ lam * (2 * γ) ^ (1 / q') := by
      intro p hp
      simp only [S4, 𝒜, 𝒞] at hp
      have h1 := hμ1' p.1 hp.1.1 p.2 hp.1.2
      rcases hp.2 with ⟨hpk, hdist⟩ | ⟨hpk, hdist⟩
      · have habs : (p.1 - p.2).natAbs = 1 := by
          rw [hpk, ← 𝔡, neg_sub, hdist]
        rw [habs, pow_one] at h1
        have hne : p.2 ≠ k := by intro h; rw [h, sub_self, 𝓧] at hdist; omega
        calc μ p ≤ lam * (x p.1 * y p.2) := h1
          _ ≤ lam * (1 * (2 * γ) ^ (1 / q')) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (hxle1 p.1 hp.1.1) (hy_pt p.2 (𝒺.mpr ⟨hne, hp.1.2⟩))
                (hy0 p.2 hp.1.2) zero_le_one) hlam0.le
          _ = lam * (2 * γ) ^ (1 / q') := by ring
      · have habs : (p.1 - p.2).natAbs = 1 := by rw [hpk, hdist]
        rw [habs, pow_one] at h1
        have hne : p.1 ≠ k := by intro h; rw [h, sub_self, 𝓧] at hdist; omega
        calc μ p ≤ lam * (x p.1 * y p.2) := h1
          _ ≤ lam * ((2 * γ) ^ (1 / q') * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (hx_pt p.1 (𝒺.mpr ⟨hne, hp.1.1⟩))
                (hyle1 p.2 hp.1.2) (hy0 p.2 hp.1.2) (𝒥 h2γpos.le _)) hlam0.le
          _ = lam * (2 * γ) ^ (1 / q') := by ring
    calc ∑ p ∈ S4, μ p ≤ ∑ _p ∈ S4, lam * (2 * γ) ^ (1 / q') := 𝒨 hpt
      _ = (S4.card : ℝ) * (lam * (2 * γ) ^ (1 / q')) := by simp
      _ ≤ 4 * (lam * (2 * γ) ^ (1 / q')) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 4 * lam * (2 * γ) ^ (1 / q') := by ring
  -- Bound B5
  have hB5 : ∑ p ∈ S5, μ p ≤ (2 * γ) ^ (2 / q') := by
    have hbij : ∑ p ∈ S5, μ p = ∑ i ∈ S.erase k, μ (i, i) := by
      refine 𝔃 (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp; simp only [S5, 𝒜, 𝒞, 𝒺] at hp ⊢
        exact ⟨hp.2.2, hp.1.1⟩
      · intro p1 hp1 p2 hp2 h; simp only [S5, 𝒜] at hp1 hp2
        ext <;> [exact h; exact hp1.2.1.symm.trans (h.trans hp2.2.1)]
      · intro i hi; simp only [𝒺] at hi
        exact ⟨(i, i), by simp [S5, hi.1, hi.2], rfl⟩
      · intro p hp; simp only [S5, 𝒜] at hp
        exact congrArg μ (Prod.ext rfl hp.2.1.symm)
    rw [hbij]
    have hpt : ∀ i ∈ S.erase k, μ (i, i) ≤ (2 * γ) ^ (2 / q' - 1) * (x i * y i) ^ (q' / 2) := by
      intro i hi
      have hiS := 𝓁 hi
      have h1 := hμ1' i hiS i hiS
      simp only [sub_self, 𝓧, pow_zero, one_mul] at h1
      have hxy0 : 0 ≤ x i * y i := mul_nonneg (hx0 i hiS) (hy0 i hiS)
      have hxy_le : x i * y i ≤ (2 * γ) ^ (2 / q') := by
        calc x i * y i ≤ (2 * γ) ^ (1 / q') * (2 * γ) ^ (1 / q') :=
              mul_le_mul (hx_pt i hi) (hy_pt i hi) (hy0 i hiS) (𝒥 h2γpos.le _)
          _ = (2 * γ) ^ (2 / q') := by rw [← 𝓣 h2γpos]; congr 1; ring
      have hpow1 : (x i * y i) ^ (1 - q' / 2) ≤ ((2 * γ) ^ (2 / q')) ^ (1 - q' / 2) := 𝒸 hxy0 hxy_le (by linarith)
      rw [← 𝒯 h2γpos.le,
          show 2 / q' * (1 - q' / 2) = 2 / q' - 1 by field_simp] at hpow1
      refine h1.trans ?_
      calc x i * y i
          = (x i * y i) ^ (1 - q' / 2) * (x i * y i) ^ (q' / 2) := by
            by_cases hz : x i * y i = 0
            · rw [hz, 𝓩 (by linarith), zero_mul]
            · rw [← 𝓣 (lt_of_le_of_ne hxy0 (Ne.symm hz)),
                  sub_add_cancel, 𝒴]
        _ ≤ (2 * γ) ^ (2 / q' - 1) * (x i * y i) ^ (q' / 2) :=
            mul_le_mul_of_nonneg_right hpow1 (𝒥 hxy0 _)
    calc ∑ i ∈ S.erase k, μ (i, i)
        ≤ ∑ i ∈ S.erase k, (2 * γ) ^ (2 / q' - 1) * (x i * y i) ^ (q' / 2) := 𝒨 hpt
      _ = (2 * γ) ^ (2 / q' - 1) * ∑ i ∈ S.erase k, (x i * y i) ^ (q' / 2) := by rw [𝒻]
      _ ≤ (2 * γ) ^ (2 / q' - 1) *
            (𝒣 (∑ i ∈ S.erase k, x i ^ q') * 𝒣 (∑ j ∈ S.erase k, y j ^ q')) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa using sum_rpow_half_cs
            (fun i hi => hx0 i (𝓁 hi))
            (fun j hj => hy0 j (𝓁 hj))
            0 (fun i hi => by simpa using hi)
      _ ≤ (2 * γ) ^ (2 / q' - 1) * (𝒣 (2 * γ) * 𝒣 (2 * γ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (𝒶 hx_tail) (𝒶 hy_tail)
            (𝒿 _) (𝒿 _)
      _ = (2 * γ) ^ (2 / q') := by
          rw [𝓼 h2γpos.le, ← 𝖖 h2γpos.ne', sub_add_cancel]
  -- Bound B5 + B6
  have hB56 : ∑ p ∈ S56, μ p ≤ 1 - (1 - q' / 2) * γ := by
    have hbij : ∑ p ∈ S56, μ p = ∑ i ∈ S, μ (i, i) := by
      refine 𝔃 (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp; exact (𝒞.mp (𝒜.mp hp).1).1
      · intro p1 hp1 p2 hp2 h; simp only [S56, 𝒜] at hp1 hp2
        ext <;> [exact h; exact hp1.2.symm.trans (h.trans hp2.2)]
      · intro i hi; exact ⟨(i, i), by simp [S56, hi], rfl⟩
      · intro p hp; simp only [S56, 𝒜] at hp
        exact congrArg μ (Prod.ext rfl hp.2.symm)
    rw [hbij]
    have hpt : ∀ i ∈ S, μ (i, i) ≤ (1 - γ) ^ (1 - q' / 2) * (x i * y i) ^ (q' / 2) := by
      intro i hi
      have h1 := hμ1' i hi i hi
      simp only [sub_self, 𝓧, pow_zero, one_mul] at h1
      have hxy0 : 0 ≤ x i * y i := mul_nonneg (hx0 i hi) (hy0 i hi)
      have hxy_le : x i * y i ≤ 1 - γ := by
        have := hkmax i hi
        linarith
      have hpow1 : (x i * y i) ^ (1 - q' / 2) ≤ (1 - γ) ^ (1 - q' / 2) := 𝒸 hxy0 hxy_le (by linarith)
      refine h1.trans ?_
      calc x i * y i
          = (x i * y i) ^ (1 - q' / 2) * (x i * y i) ^ (q' / 2) := by
            by_cases hz : x i * y i = 0
            · rw [hz, 𝓩 (by linarith), zero_mul]
            · rw [← 𝓣 (lt_of_le_of_ne hxy0 (Ne.symm hz)),
                  sub_add_cancel, 𝒴]
        _ ≤ (1 - γ) ^ (1 - q' / 2) * (x i * y i) ^ (q' / 2) :=
            mul_le_mul_of_nonneg_right hpow1 (𝒥 hxy0 _)
    have hAMGM : (1 - γ) ^ (1 - q' / 2) ≤ 1 - (1 - q' / 2) * γ := by
      have h := Ł (by linarith : (0 : ℝ) ≤ 1 - q' / 2)
        (by linarith : (0 : ℝ) ≤ q' / 2) (by linarith : (0 : ℝ) ≤ 1 - γ) zero_le_one (by ring)
      rw [𝕍, mul_one] at h
      linarith
    calc ∑ i ∈ S, μ (i, i)
        ≤ ∑ i ∈ S, (1 - γ) ^ (1 - q' / 2) * (x i * y i) ^ (q' / 2) := 𝒨 hpt
      _ = (1 - γ) ^ (1 - q' / 2) * ∑ i ∈ S, (x i * y i) ^ (q' / 2) := by rw [𝒻]
      _ ≤ (1 - γ) ^ (1 - q' / 2) * (𝒣 (∑ i ∈ S, x i ^ q') * 𝒣 (∑ j ∈ S, y j ^ q')) := by
          refine mul_le_mul_of_nonneg_left ?_ (𝒥 (by linarith) _)
          simpa using sum_rpow_half_cs hx0 hy0 0 (fun i hi => by simpa using hi)
      _ = (1 - γ) ^ (1 - q' / 2) := by rw [hxsum, hysum]; simp
      _ ≤ 1 - (1 - q' / 2) * γ := hAMGM
  -- Cover S ×ˢ S by S1 ∪ S2 ∪ S3 ∪ S4 ∪ S56 to upper bound γ
  have hcover_all : S ×ˢ S ⊆ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S56 := by
    intro p hp
    simp only [𝓔, S1, S2, S3, S4, S56, 𝒜]
    by_cases heq : p.1 = p.2
    · exact Or.inr ⟨hp, heq⟩
    · by_cases h1 : p.1 = k
      · have hne2 : p.2 ≠ k := by omega
        by_cases hd : 2 ≤ (p.2 - k).natAbs
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, h1, hd⟩)))
        · exact Or.inl (Or.inr ⟨hp, Or.inl ⟨h1, by omega⟩⟩)
      · by_cases h2 : p.2 = k
        · by_cases hd : 2 ≤ (p.1 - k).natAbs
          · exact Or.inl (Or.inl (Or.inr ⟨hp, h2, hd⟩))
          · exact Or.inl (Or.inr ⟨hp, Or.inr ⟨h2, by omega⟩⟩)
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hp, h1, h2, heq⟩)))
  have h1le : (1 : ℝ) ≤ ∑ p ∈ S1, μ p + ∑ p ∈ S2, μ p + ∑ p ∈ S3, μ p + ∑ p ∈ S4, μ p + ∑ p ∈ S56, μ p := by
    rw [← hμ1]
    have hsub := 𝒪 hcover_all (fun p hp _ => by
      have hp' : p ∈ S ×ˢ S := by
        simp only [𝓔, S1, S2, S3, S4, S56, 𝒜] at hp
        rcases hp with (((h | h) | h) | h) | h <;> exact h.1
      exact hμ0 p hp')
    have hnonneg : ∀ p ∈ S ×ˢ S, 0 ≤ μ p := hμ0
    have hu : ∀ A B : Finset (ℤ × ℤ), A ⊆ S ×ˢ S → B ⊆ S ×ˢ S →
        ∑ p ∈ A ∪ B, μ p ≤ ∑ p ∈ A, μ p + ∑ p ∈ B, μ p := by
      intro A B hA _
      have heq := 𝕯 (s₁ := A) (s₂ := B) (f := μ)
      have hnn : 0 ≤ ∑ p ∈ A ∩ B, μ p := 𝔀 fun p hp => hμ0 p (hA (𝕗.mp hp).1)
      linarith
    have hsub1 : S1 ⊆ S ×ˢ S := 𝒬 _ _
    have hsub2 : S2 ⊆ S ×ˢ S := 𝒬 _ _
    have hsub3 : S3 ⊆ S ×ˢ S := 𝒬 _ _
    have hsub4 : S4 ⊆ S ×ˢ S := 𝒬 _ _
    have hsub56 : S56 ⊆ S ×ˢ S := 𝒬 _ _
    calc ∑ p ∈ S ×ˢ S, μ p
        ≤ ∑ p ∈ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S56, μ p := hsub
      _ ≤ ∑ p ∈ S1 ∪ S2 ∪ S3 ∪ S4, μ p + ∑ p ∈ S56, μ p :=
          hu _ _ (𝓜 (𝓜 (𝓜 hsub1 hsub2) hsub3) hsub4) hsub56
      _ ≤ ∑ p ∈ S1 ∪ S2 ∪ S3, μ p + ∑ p ∈ S4, μ p + ∑ p ∈ S56, μ p := by
          gcongr; exact hu _ _ (𝓜 (𝓜 hsub1 hsub2) hsub3) hsub4
      _ ≤ ∑ p ∈ S1 ∪ S2, μ p + ∑ p ∈ S3, μ p + ∑ p ∈ S4, μ p + ∑ p ∈ S56, μ p := by
          gcongr; exact hu _ _ (𝓜 hsub1 hsub2) hsub3
      _ ≤ ∑ p ∈ S1, μ p + ∑ p ∈ S2, μ p + ∑ p ∈ S3, μ p + ∑ p ∈ S4, μ p + ∑ p ∈ S56, μ p := by
          gcongr; exact hu _ _ hsub1 hsub2
  have h2γ_2q' : (2 * γ) ^ (2 / q') ≤ 2 * (2 * γ) ^ (1 / q') := by
    rw [show 2 / q' = 1 / q' + 1 / q' by ring, 𝓣 h2γpos]
    have hle2 : (2 * γ) ^ (1 / q') ≤ 2 := by
      have h1 : (2 * γ) ^ (1 / q') ≤ (2 : ℝ) ^ (1 / q') := 𝒸 h2γpos.le (by linarith) (by positivity)
      have h2 : (2 : ℝ) ^ (1 / q') ≤ (2 : ℝ) ^ (1 : ℝ) := 𝕘 (by norm_num) (by rw [div_le_one hq'pos]; exact hq'gt1.le)
      linarith [𝒴 (2 : ℝ)]
    have hnn := 𝒥 h2γpos.le (1 / q')
    exact mul_le_mul_of_nonneg_right hle2 hnn
  have hlam2 : lam ^ 2 ≤ lam := by
    calc lam ^ 2 = lam * lam := sq lam
      _ ≤ lam * 1 := mul_le_mul_of_nonneg_left hlam_lt1.le hlam0.le
      _ = lam := mul_one lam
  have hγ_step : (1 - q' / 2) * γ ≤ 60 * lam * γ ^ (1 / q') := by
    have h2pow : (2 : ℝ) ^ (1 / q') ≤ 2 := by
      have hle1 : (1 : ℝ) / q' ≤ 1 := by rw [div_le_one hq'pos]; exact hq'gt1.le
      have h := 𝕘 (by norm_num                                : (1 : ℝ) ≤ 2) hle1
      simpa only [𝒴] using h
    have h30 : (1 - q' / 2) * γ ≤ 30 * lam * (2 * γ) ^ (1 / q') := by
      have ha : 3 * lam ^ 2 * (2 * γ) ^ (1 / q') ≤ 3 * lam * (2 * γ) ^ (1 / q') := by
        have hnn := 𝒥 h2γpos.le (1 / q')
        have hmul := mul_le_mul_of_nonneg_right hlam2 hnn
        linarith
      have hb : 10 * lam * (2 * γ) ^ (2 / q') ≤ 20 * lam * (2 * γ) ^ (1 / q') := by
        have hmul := mul_le_mul_of_nonneg_left h2γ_2q' hlam0.le
        linarith
      linarith [h1le, hB1, hB2, hB3, hB4, hB56, ha, hb]
    rw [𝓎 (by norm_num) hγpos.le] at h30
    have hmul2 : 30 * lam * ((2 : ℝ) ^ (1 / q') * γ ^ (1 / q')) ≤ 30 * lam * (2 * γ ^ (1 / q')) := by
      gcongr
    linarith [h30, hmul2]
  set B : ℝ := 60 / (1 - q' / 2) with hB_def
  have hBpos : 0 < B := div_pos (by norm_num) (by linarith)
  have hγ_ub : γ ≤ (B * lam) ^ Q := by
    have h1 : γ ^ (1 / Q) ≤ B * lam := by
      have hdiv : γ / γ ^ (1 / q') ≤ B * lam := by
        rw [div_le_iff₀ (𝓌 hγpos _), hB_def]
        have hden : 0 < 1 - q' / 2 := by linarith
        have := (le_div_iff₀' hden).mpr hγ_step
        linarith [show 60 / (1 - q' / 2) * lam * γ ^ (1 / q') =
          (60 * lam * γ ^ (1 / q')) / (1 - q' / 2) by ring]
      have hpow : γ / γ ^ (1 / q') = γ ^ (1 / Q) := by
        calc γ / γ ^ (1 / q')
            = γ ^ (1 : ℝ) / γ ^ (1 / q') := by rw [𝒴]
          _ = γ ^ ((1 : ℝ) - 1 / q') := (𝕌 hγpos _ _).symm
          _ = γ ^ (1 / Q) := by congr 1; rw [h1q']; ring
      rwa [hpow] at hdiv
    have hpowQ := 𝒸 (𝒥 hγpos.le _) h1 hQpos.le
    rwa [← 𝒯 hγpos.le, one_div_mul_cancel hQpos.ne', 𝒴] at hpowQ
  -- Cover tail {|i - k| + |j - k| ≥ 2} by S1 ∪ S2 ∪ S3 ∪ S5
  let Stail := (S ×ˢ S).filter (fun p => 2 ≤ (p.1 - k).natAbs + (p.2 - k).natAbs)
  have htail_sub : Stail ⊆ S1 ∪ S2 ∪ S3 ∪ S5 := by
    intro p hp
    simp only [Stail, 𝒜, 𝓔, S1, S2, S3, S5] at hp ⊢
    by_cases h1 : p.1 = k
    · have h2 : 2 ≤ (p.2 - k).natAbs := by
        rw [h1, sub_self, 𝓧, zero_add] at hp; exact hp.2
      exact Or.inl (Or.inl (Or.inr ⟨hp.1, h1, h2⟩))
    · by_cases h2 : p.2 = k
      · have h1' : 2 ≤ (p.1 - k).natAbs := by
          rw [h2, sub_self, 𝓧, add_zero] at hp; exact hp.2
        exact Or.inl (Or.inr ⟨hp.1, h2, h1'⟩)
      · by_cases heq : p.1 = p.2
        · exact Or.inr ⟨hp.1, heq, h1⟩
        · exact Or.inl (Or.inl (Or.inl ⟨hp.1, h1, h2, heq⟩))
  have htail_sum : ∑ p ∈ Stail, μ p ≤
      ∑ p ∈ S1, μ p + ∑ p ∈ S2, μ p + ∑ p ∈ S3, μ p + ∑ p ∈ S5, μ p := by
    have hsub1 : S1 ⊆ S ×ˢ S := 𝒬 _ _
    have hsub2 : S2 ⊆ S ×ˢ S := 𝒬 _ _
    have hsub3 : S3 ⊆ S ×ˢ S := 𝒬 _ _
    have hsub5 : S5 ⊆ S ×ˢ S := 𝒬 _ _
    have hu : ∀ A B : Finset (ℤ × ℤ), A ⊆ S ×ˢ S → B ⊆ S ×ˢ S →
        ∑ p ∈ A ∪ B, μ p ≤ ∑ p ∈ A, μ p + ∑ p ∈ B, μ p := by
      intro A B hA _
      have heq := 𝕯 (s₁ := A) (s₂ := B) (f := μ)
      have hnn : 0 ≤ ∑ p ∈ A ∩ B, μ p := 𝔀 fun p hp => hμ0 p (hA (𝕗.mp hp).1)
      linarith
    calc ∑ p ∈ Stail, μ p
        ≤ ∑ p ∈ S1 ∪ S2 ∪ S3 ∪ S5, μ p := 𝒪 htail_sub (fun p hp _ => by
            simp only [𝓔, S1, S2, S3, S5, 𝒜] at hp
            rcases hp with ((h | h) | h) | h <;> exact hμ0 p h.1)
      _ ≤ ∑ p ∈ S1 ∪ S2 ∪ S3, μ p + ∑ p ∈ S5, μ p :=
          hu _ _ (𝓜 (𝓜 hsub1 hsub2) hsub3) hsub5
      _ ≤ ∑ p ∈ S1 ∪ S2, μ p + ∑ p ∈ S3, μ p + ∑ p ∈ S5, μ p := by
          gcongr; exact hu _ _ (𝓜 hsub1 hsub2) hsub3
      _ ≤ ∑ p ∈ S1, μ p + ∑ p ∈ S2, μ p + ∑ p ∈ S3, μ p + ∑ p ∈ S5, μ p := by
          gcongr; exact hu _ _ hsub1 hsub2
  have hterm1 : (2 * γ) ^ (2 / q') ≤ (2 : ℝ) ^ (2 / q') * B ^ (2 * Q - 2) * lam ^ (2 * Q - 2) := by
    have h1 : (2 * γ) ^ (2 / q') ≤ (2 * (B * lam) ^ Q) ^ (2 / q') := 𝒸 h2γpos.le (by linarith) (by positivity)
    rw [𝓎 (by norm_num) (𝒥 (by positivity) _),
        ← 𝒯 (by positivity),
        show Q * (2 / q') = 2 * Q - 2 by rw [hq'_def]; field_simp, 𝓎 hBpos.le hlam0.le, ← mul_assoc] at h1
    exact h1
  have hterm2 : lam ^ 2 * (2 * γ) ^ (1 / q') ≤
      (2 : ℝ) ^ (1 / q') * B ^ (Q - 1) * lam ^ (2 * Q - 2) := by
    have h1 : (2 * γ) ^ (1 / q') ≤ (2 * (B * lam) ^ Q) ^ (1 / q') := 𝒸 h2γpos.le (by linarith) (by positivity)
    rw [𝓎 (by norm_num) (𝒥 (by positivity) _),
        ← 𝒯 (by positivity),
        show Q * (1 / q') = Q - 1 by rw [hq'_def]; field_simp, 𝓎 hBpos.le hlam0.le] at h1
    have hlam_exp : lam ^ 2 * lam ^ (Q - 1) ≤ lam ^ (2 * Q - 2) := by
      rw [← 𝓂 lam 2, ← 𝓣 hlam0]
      exact 𝓘 hlam0 hlam_lt1.le (by norm_num; linarith)
    calc lam ^ 2 * (2 * γ) ^ (1 / q')
        ≤ lam ^ 2 * ((2 : ℝ) ^ (1 / q') * (B ^ (Q - 1) * lam ^ (Q - 1))) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hlam0.le 2)
      _ = (2 : ℝ) ^ (1 / q') * B ^ (Q - 1) * (lam ^ 2 * lam ^ (Q - 1)) := by ring
      _ ≤ (2 : ℝ) ^ (1 / q') * B ^ (Q - 1) * lam ^ (2 * Q - 2) :=
          mul_le_mul_of_nonneg_left hlam_exp (by positivity)
  have h10lam : 10 * lam * (2 * γ) ^ (2 / q') + (2 * γ) ^ (2 / q') ≤ 11 * (2 * γ) ^ (2 / q') := by
    have hmul := mul_le_mul_of_nonneg_right hlam_lt1.le (𝒥 h2γpos.le (2 / q'))
    linarith
  unfold gwConst
  dsimp only
  rw [← hq'_def, ← hB_def]
  calc ∑ p ∈ Stail, μ p
      ≤ ∑ p ∈ S1, μ p + ∑ p ∈ S2, μ p + ∑ p ∈ S3, μ p + ∑ p ∈ S5, μ p := htail_sum
    _ ≤ 10 * lam * (2 * γ) ^ (2 / q') + 3 * lam ^ 2 * (2 * γ) ^ (1 / q') +
          3 * lam ^ 2 * (2 * γ) ^ (1 / q') + (2 * γ) ^ (2 / q') := by linarith
    _ ≤ 11 * (2 * γ) ^ (2 / q') + 6 * (lam ^ 2 * (2 * γ) ^ (1 / q')) := by linarith
    _ ≤ 11 * ((2 : ℝ) ^ (2 / q') * B ^ (2 * Q - 2) * lam ^ (2 * Q - 2)) +
          6 * ((2 : ℝ) ^ (1 / q') * B ^ (Q - 1) * lam ^ (2 * Q - 2)) := by
        gcongr
    _ = (11 * (2 : ℝ) ^ (2 / q') * B ^ (2 * Q - 2) +
          6 * (2 : ℝ) ^ (1 / q') * B ^ (Q - 1)) * lam ^ (2 * Q - 2) := by ring

end Concentration

end LRMod1

/-!
Module 1b: Algebraic Type I loss and Hu-Jing Section 5 (Dense rational box -> Type I loss).
-/

namespace LRMod1Box

open Finset BigOperators

noncomputable def typeILoss (V : Finset ℕ) (δ : ℝ) : ℝ := by
  classical
  exact 2 * δ * ∑ q ∈ V.biUnion 𝓪, (𝓉 q : ℝ) *
    ((∑ v ∈ V.filter (q ∣ ·), (1 : ℝ) / (v : ℝ)) -
      if h : (V.filter (q ∣ ·)).Nonempty then (1 : ℝ) / ((V.filter (q ∣ ·)).min' h : ℝ) else 0)

lemma typeILoss_linear (V : Finset ℕ) (δ₁ δ₂ : ℝ) (hδ₂ : δ₂ ≠ 0) :
    typeILoss V δ₁ = (δ₁ / δ₂) * typeILoss V δ₂ := by
  unfold typeILoss
  field_simp

lemma typeILoss_mono {U V : Finset ℕ} (hUV : U ⊆ V) (_hV : ∀ v ∈ V, 0 < v) {δ : ℝ} (hδ : 0 ≤ δ) :
    typeILoss U δ ≤ typeILoss V δ := by
  classical
  unfold typeILoss
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hdiv : U.biUnion 𝓪 ⊆ V.biUnion 𝓪 := ķ 𝓪 hUV
  have hterm_nonneg : ∀ q ∈ V.biUnion 𝓪,
      0 ≤ (𝓉 q : ℝ) * ((∑ v ∈ V.filter (q ∣ ·), (1 : ℝ) / (v : ℝ)) -
        if h : (V.filter (q ∣ ·)).Nonempty then (1 : ℝ) / ((V.filter (q ∣ ·)).min' h : ℝ) else 0) := by
    intro q _
    refine mul_nonneg (𝒤 _) ?_
    split_ifs with h
    · have hmin : (V.filter (q ∣ ·)).min' h ∈ V.filter (q ∣ ·) := 𝓿 _ h
      have hle : (1 : ℝ) / ((V.filter (q ∣ ·)).min' h : ℝ) ≤ ∑ v ∈ V.filter (q ∣ ·), (1 : ℝ) / (v : ℝ) := 𝓰 (f := fun v : ℕ => (1 : ℝ) / (v : ℝ)) (fun _ _ => by positivity) hmin
      linarith
    · rw [sub_zero]
      exact 𝔀 (fun v _ => by positivity)
  calc ∑ q ∈ U.biUnion 𝓪, (𝓉 q : ℝ) *
        ((∑ v ∈ U.filter (q ∣ ·), (1 : ℝ) / (v : ℝ)) -
          if h : (U.filter (q ∣ ·)).Nonempty then (1 : ℝ) / ((U.filter (q ∣ ·)).min' h : ℝ) else 0)
      ≤ ∑ q ∈ U.biUnion 𝓪, (𝓉 q : ℝ) *
        ((∑ v ∈ V.filter (q ∣ ·), (1 : ℝ) / (v : ℝ)) -
          if h : (V.filter (q ∣ ·)).Nonempty then (1 : ℝ) / ((V.filter (q ∣ ·)).min' h : ℝ) else 0) := by
        refine 𝒨 fun q _ => mul_le_mul_of_nonneg_left ?_ (𝒤 _)
        have hfsub : U.filter (q ∣ ·) ⊆ V.filter (q ∣ ·) := ĭ _ hUV
        by_cases hU : (U.filter (q ∣ ·)).Nonempty
        · have hVne : (V.filter (q ∣ ·)).Nonempty := hU.mono hfsub
          rw [dif_pos hU, dif_pos hVne]
          set u0 := (U.filter (q ∣ ·)).min' hU
          set v0 := (V.filter (q ∣ ·)).min' hVne
          have hu0_mem : u0 ∈ U.filter (q ∣ ·) := 𝓿 _ hU
          have hv0_mem : v0 ∈ V.filter (q ∣ ·) := 𝓿 _ hVne
          have hv0_le_u0 : v0 ≤ u0 := 𝔿 _ u0 (hfsub hu0_mem)
          have hsub_erase : (U.filter (q ∣ ·)).erase u0 ⊆ (V.filter (q ∣ ·)).erase v0 := by
            intro x hx
            rw [𝒺] at hx ⊢
            have hlt : u0 < x := lt_of_le_of_ne (𝔿 _ x hx.2) (Ne.symm hx.1)
            exact ⟨by omega, hfsub hx.2⟩
          have hsumU : (∑ v ∈ U.filter (q ∣ ·), (1 : ℝ) / (v : ℝ)) - (1 : ℝ) / (u0 : ℝ) =
              ∑ v ∈ (U.filter (q ∣ ·)).erase u0, (1 : ℝ) / (v : ℝ) := by
            rw [← 𝔑 _ _ hu0_mem]; ring
          have hsumV : (∑ v ∈ V.filter (q ∣ ·), (1 : ℝ) / (v : ℝ)) - (1 : ℝ) / (v0 : ℝ) =
              ∑ v ∈ (V.filter (q ∣ ·)).erase v0, (1 : ℝ) / (v : ℝ) := by
            rw [← 𝔑 _ _ hv0_mem]; ring
          rw [hsumU, hsumV]
          exact 𝒪 hsub_erase (fun v _ _ => by positivity)
        · rw [dif_neg hU, 𝒾.mp hU, 𝔓, sub_zero]
          split_ifs with hVne
          · have hmin := 𝓿 _ hVne
            have := 𝓰 (f := fun v : ℕ => (1 : ℝ) / (v : ℝ))
              (fun v _ => by positivity) hmin
            linarith
          · rw [sub_zero]; exact 𝔀 (fun _ _ => by positivity)
    _ ≤ ∑ q ∈ V.biUnion 𝓪, (𝓉 q : ℝ) *
        ((∑ v ∈ V.filter (q ∣ ·), (1 : ℝ) / (v : ℝ)) -
          if h : (V.filter (q ∣ ·)).Nonempty then (1 : ℝ) / ((V.filter (q ∣ ·)).min' h : ℝ) else 0) := 𝒪 hdiv (fun q hq _ => hterm_nonneg q hq)

lemma typeILoss_ge_of_matching {U : Finset ℕ} (hU : ∀ u ∈ U, 0 < u) {δ : ℝ} (hδ : 0 ≤ δ)
    (M : Finset (ℕ × ℕ))
    (hM_mem : ∀ p ∈ M, p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 < p.2)
    (hM_snd_inj : 𝓒 Prod.snd (M : Set (ℕ × ℕ))) :
    2 * δ * ∑ p ∈ M, (Nat.gcd p.1 p.2 : ℝ) / (p.2 : ℝ) ≤ typeILoss U δ := by
  classical
  unfold typeILoss
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let Q := U.biUnion 𝓪
  have hswap : ∑ p ∈ M, (Nat.gcd p.1 p.2 : ℝ) / (p.2 : ℝ) =
      ∑ q ∈ Q, (𝓉 q : ℝ) * ∑ p ∈ M.filter (fun p => q ∣ p.1 ∧ q ∣ p.2), (1 : ℝ) / (p.2 : ℝ) := by
    have h1 : ∀ p ∈ M, (Nat.gcd p.1 p.2 : ℝ) / (p.2 : ℝ) =
        ∑ q ∈ Q, if q ∣ p.1 ∧ q ∣ p.2 then (𝓉 q : ℝ) * ((1 : ℝ) / (p.2 : ℝ)) else 0 := by
      intro p hp
      have hp1 : p.1 ∈ U := (hM_mem p hp).1
      have hp2 : p.2 ∈ U := (hM_mem p hp).2.1
      have hgpos : 0 < Nat.gcd p.1 p.2 := 𝒲 p.2 (hU p.1 hp1)
      have hsub : (Nat.gcd p.1 p.2).divisors ⊆ Q := by
        intro q hq
        rw [𝔅] at hq
        exact 𝒩.mpr ⟨p.1, hp1, 𝔅.mpr ⟨hq.1.trans (𝓻 _ _), (hU p.1 hp1).ne'⟩⟩
      have hfilt : Q.filter (fun q => q ∣ p.1 ∧ q ∣ p.2) = (Nat.gcd p.1 p.2).divisors := by
        ext q
        simp only [𝒜, 𝔅]
        constructor
        · intro h; exact ⟨Nat.dvd_gcd h.2.1 h.2.2, hgpos.ne'⟩
        · intro h; exact ⟨hsub (𝔅.mpr h),
            h.1.trans (𝓻 _ _), h.1.trans (𝓵 _ _)⟩
      rw [← 𝓳, hfilt, ← 𝓹]
      have htot : (∑ q ∈ (Nat.gcd p.1 p.2).divisors, (𝓉 q : ℝ)) = (Nat.gcd p.1 p.2 : ℝ) := by
        exact_mod_cast Ă (Nat.gcd p.1 p.2)
      rw [htot]
      ring
    calc ∑ p ∈ M, (Nat.gcd p.1 p.2 : ℝ) / (p.2 : ℝ)
        = ∑ p ∈ M, ∑ q ∈ Q, if q ∣ p.1 ∧ q ∣ p.2 then (𝓉 q : ℝ) * ((1 : ℝ) / (p.2 : ℝ)) else 0 := 𝒢 rfl h1
      _ = ∑ q ∈ Q, ∑ p ∈ M, if q ∣ p.1 ∧ q ∣ p.2 then (𝓉 q : ℝ) * ((1 : ℝ) / (p.2 : ℝ)) else 0 := 𝕜
      _ = ∑ q ∈ Q, (𝓉 q : ℝ) * ∑ p ∈ M.filter (fun p => q ∣ p.1 ∧ q ∣ p.2), (1 : ℝ) / (p.2 : ℝ) := by
          refine 𝒢 rfl fun q _ => ?_
          rw [← 𝓳, 𝒻]
  rw [hswap]
  refine 𝒨 fun q _ => mul_le_mul_of_nonneg_left ?_ (𝒤 _)
  let Mq := M.filter (fun p => q ∣ p.1 ∧ q ∣ p.2)
  by_cases hMq : Mq.Nonempty
  · obtain ⟨p0, hp0⟩ := hMq
    have hp0' := 𝒜.mp hp0
    have hUq : (U.filter (q ∣ ·)).Nonempty :=
      ⟨p0.1, 𝒜.mpr ⟨(hM_mem p0 hp0'.1).1, hp0'.2.1⟩⟩
    rw [dif_pos hUq]
    set v0 := (U.filter (q ∣ ·)).min' hUq
    have hv0_mem : v0 ∈ U.filter (q ∣ ·) := 𝓿 _ hUq
    have hsumU : (∑ v ∈ U.filter (q ∣ ·), (1 : ℝ) / (v : ℝ)) - (1 : ℝ) / (v0 : ℝ) =
        ∑ v ∈ (U.filter (q ∣ ·)).erase v0, (1 : ℝ) / (v : ℝ) := by
      rw [← 𝔑 _ _ hv0_mem]; ring
    rw [hsumU]
    have hinj : 𝓒 Prod.snd (Mq : Set (ℕ × ℕ)) :=
      hM_snd_inj.mono (by exact_mod_cast 𝒬 _ M)
    rw [← 𝔒 (f := fun v : ℕ => (1 : ℝ) / (v : ℝ)) (g := Prod.snd)
      (fun a ha b hb h => hinj ha hb h)]
    refine 𝒪 ?_ (fun _ _ _ => by positivity)
    intro w hw
    obtain ⟨p, hp, rfl⟩ := 𝒠.mp hw
    have hp' := 𝒜.mp hp
    have hmem1 : p.1 ∈ U.filter (q ∣ ·) := 𝒜.mpr ⟨(hM_mem p hp'.1).1, hp'.2.1⟩
    have hmem2 : p.2 ∈ U.filter (q ∣ ·) := 𝒜.mpr ⟨(hM_mem p hp'.1).2.1, hp'.2.2⟩
    have hv0_le : v0 ≤ p.1 := 𝔿 _ p.1 hmem1
    have hlt : p.1 < p.2 := (hM_mem p hp'.1).2.2
    exact 𝒺.mpr ⟨by omega, hmem2⟩
  · change ∑ p ∈ Mq, (1 : ℝ) / (p.2 : ℝ) ≤ _
    rw [𝒾.mp hMq, 𝔓]
    split_ifs with hUq
    · have hmin := 𝓿 _ hUq
      have := 𝓰 (f := fun v : ℕ => (1 : ℝ) / (v : ℝ))
        (fun _ _ => by positivity) hmin
      linarith
    · rw [sub_zero]; exact 𝔀 (fun _ _ => by positivity)

section SmoothRough

lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ 𝒝 N, r ^ k ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq hr1.ne, inv_eq_one_div]
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  have h2 : 0 ≤ r ^ N := pow_nonneg hr0 N
  have heq : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    rw [show r ^ N - 1 = -(1 - r ^ N) by ring, show r - 1 = -(1 - r) by ring, neg_div_neg_eq]
  rw [heq, div_le_div_iff_of_pos_right h1]
  linarith

lemma prod_geometric_ge_smooth_sum (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {α : ℝ} (hα : 0 < α) (A : ℕ) :
    ∑ s ∈ (𝒡 1 A).filter (fun s => s.primeFactors ⊆ P), ((s : ℝ) ^ α)⁻¹ ≤
      ∏ p ∈ P, (1 - ((p : ℝ) ^ α)⁻¹)⁻¹ := by
  classical
  let E := A + 1
  have h1 : ∑ s ∈ (𝒡 1 A).filter (fun s => s.primeFactors ⊆ P), ((s : ℝ) ^ α)⁻¹ ≤
      ∏ p ∈ P, ∑ k ∈ 𝒝 E, (((p : ℝ) ^ α)⁻¹) ^ k := by
    rw [ğ]
    let φ : ℕ → (∀ p ∈ P, ℕ) := fun s p _ => s.factorization p
    have hmaps : ∀ s ∈ (𝒡 1 A).filter (fun s => s.primeFactors ⊆ P),
        φ s ∈ P.pi (fun _ => 𝒝 E) := by
      intro s hs
      rw [Ĩ]
      intro p hp
      rw [𝒹]
      simp only [𝒜, 𝒰] at hs
      have hp2 : 2 ≤ p := (hP p hp).two_le
      have hpow : p ^ s.factorization p ≤ s := by
        by_cases hdiv : p ∣ s
        · exact 𝓄 (by omega) (𝓶 s p)
        · rw [𝓈 hdiv, pow_zero]; omega
      have hlt : s.factorization p < 2 ^ s.factorization p := Nat.lt_two_pow_self
      have h2le : 2 ^ s.factorization p ≤ p ^ s.factorization p := Nat.pow_le_pow_left hp2 _
      dsimp only [φ, E]
      omega
    have hval : ∀ s ∈ (𝒡 1 A).filter (fun s => s.primeFactors ⊆ P),
        ((s : ℝ) ^ α)⁻¹ = ∏ p ∈ P.attach, (((p.1 : ℝ) ^ α)⁻¹) ^ (φ s p.1 p.2) := by
      intro s hs
      simp only [𝒜, 𝒰] at hs
      have hs0 : s ≠ 0 := by omega
      have hprod : ∏ p ∈ P, p ^ s.factorization p = s := by
        have hsupp : s.factorization.support ⊆ P := by
          rw [𝓇]; exact hs.2
        calc ∏ p ∈ P, p ^ s.factorization p
            = ∏ p ∈ s.factorization.support, p ^ s.factorization p :=
              (𝔭 hsupp fun p _ hpnot => by
                rw [Finsupp.notMem_support_iff.mp hpnot, pow_zero]).symm
          _ = s := 𝓽 hs0
      have hprodR : (s : ℝ) = ∏ p ∈ P, (p : ℝ) ^ s.factorization p := by
        exact_mod_cast hprod.symm
      rw [hprodR]
      have hrpow : (∏ p ∈ P, (p : ℝ) ^ s.factorization p) ^ α =
          ∏ p ∈ P, ((p : ℝ) ^ α) ^ s.factorization p := by
        rw [← ł P _ (fun p _ => by positivity)]
        refine 𝔍 rfl fun p _ => ?_
        rw [← 𝓂, ← 𝒯 (𝒤 p), mul_comm, 𝒯 (𝒤 p), 𝓂]
      rw [hrpow, ← 𝔳]
      rw [← Ħ (s := P) (f := fun p => (((p : ℝ) ^ α) ^ s.factorization p)⁻¹)]
      refine 𝔍 rfl fun p _ => ?_
      rw [inv_pow]
    have hinj : 𝓒 φ ((𝒡 1 A).filter (fun s => s.primeFactors ⊆ P) : Set ℕ) := by
      intro s1 hs1 s2 hs2 heq
      simp only [𝓙, 𝒜, 𝒰] at hs1 hs2
      have hs10 : s1 ≠ 0 := by omega
      have hs20 : s2 ≠ 0 := by omega
      have hsupp1 : s1.factorization.support ⊆ P := by rw [𝓇]; exact hs1.2
      have hsupp2 : s2.factorization.support ⊆ P := by rw [𝓇]; exact hs2.2
      have hprod1 : ∏ p ∈ P, p ^ s1.factorization p = s1 := by
        calc ∏ p ∈ P, p ^ s1.factorization p
            = ∏ p ∈ s1.factorization.support, p ^ s1.factorization p :=
              (𝔭 hsupp1 fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp, pow_zero]).symm
          _ = s1 := 𝓽 hs10
      have hprod2 : ∏ p ∈ P, p ^ s2.factorization p = s2 := by
        calc ∏ p ∈ P, p ^ s2.factorization p
            = ∏ p ∈ s2.factorization.support, p ^ s2.factorization p :=
              (𝔭 hsupp2 fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp, pow_zero]).symm
          _ = s2 := 𝓽 hs20
      rw [← hprod1, ← hprod2]
      refine 𝔍 rfl fun p hp => ?_
      have hpeq : φ s1 p hp = φ s2 p hp := congrFun (congrFun heq p) hp
      exact congrArg (p ^ ·) hpeq
    calc ∑ s ∈ (𝒡 1 A).filter (fun s => s.primeFactors ⊆ P), ((s : ℝ) ^ α)⁻¹
        = ∑ s ∈ (𝒡 1 A).filter (fun s => s.primeFactors ⊆ P),
            ∏ p ∈ P.attach, (((p.1 : ℝ) ^ α)⁻¹) ^ (φ s p.1 p.2) := 𝒢 rfl hval
      _ = ∑ f ∈ ((𝒡 1 A).filter (fun s => s.primeFactors ⊆ P)).image φ,
            ∏ p ∈ P.attach, (((p.1 : ℝ) ^ α)⁻¹) ^ (f p.1 p.2) := by
          rw [𝔒 (fun a ha b hb h => hinj ha hb h)]
      _ ≤ ∑ f ∈ P.pi (fun _ => 𝒝 E),
            ∏ p ∈ P.attach, (((p.1 : ℝ) ^ α)⁻¹) ^ (f p.1 p.2) := by
          refine 𝒪 ?_ (fun _ _ _ => 𝖄 (fun _ _ => by positivity))
          intro f hf
          obtain ⟨s, hs, rfl⟩ := 𝒠.mp hf
          exact hmaps s hs
  refine h1.trans ?_
  refine ġ (fun p _ => 𝔀 (fun _ _ => by positivity)) fun p hp => ?_
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (hP p hp).one_lt
  have hr1 : ((p : ℝ) ^ α)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    exact Or.inr (𝖜 hp1 hα)
  exact geom_sum_le_inv (by positivity) hr1 E

lemma exists_prime_finset_prod_le {C : ℝ} (hC : 0 < C) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 / (8 * C) := by
  have htend := ļ
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨X, hX⟩ := htend (8 * C)
  let P := (𝒡 1 X).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (𝒜.mp hp).2
  refine ⟨P, hP, ?_⟩
  have hXbound : 8 * C ≤ ∑ i ∈ 𝒝 X, (1 : ℝ) / ((i : ℝ) + 1) := hX X le_rfl
  have hsum_eq : ∑ i ∈ 𝒝 X, (1 : ℝ) / ((i : ℝ) + 1) =
      ∑ s ∈ (𝒡 1 X).filter (fun s => s.primeFactors ⊆ P), ((s : ℝ) ^ (1 : ℝ))⁻¹ := by
    have hall : (𝒡 1 X).filter (fun s => s.primeFactors ⊆ P) = 𝒡 1 X := by
      rw [𝔢]
      intro s hs p hp
      rw [𝓊] at hp
      rw [𝒰] at hs
      refine 𝒜.mpr ⟨𝒰.mpr ⟨hp.1.pos, 𝓄 (by omega) hp.2.1 |>.trans hs.2⟩, hp.1⟩
    rw [hall]
    refine 𝔃 (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [𝒹] at hi; rw [𝒰]; omega
    · intro a _ b _ h; omega
    · intro s hs; rw [𝒰] at hs
      exact ⟨s - 1, 𝒹.mpr (by omega), by omega⟩
    · intro i _
      simp [𝒴]
  have hprod := prod_geometric_ge_smooth_sum P hP zero_lt_one X
  rw [← hsum_eq] at hprod
  have hprod_eq : ∏ p ∈ P, (1 - ((p : ℝ) ^ (1 : ℝ))⁻¹)⁻¹ = (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ := by
    rw [← 𝔳]
    refine 𝔍 rfl fun p _ => ?_
    rw [𝒴, one_div]
  rw [hprod_eq] at hprod
  have hpos_prod : 0 < ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) := by
    refine 𝓴 fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    have : (1 : ℝ) / p < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have h8C : 8 * C ≤ (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ := hXbound.trans hprod
  rw [le_inv_comm₀ (by positivity) hpos_prod] at h8C
  simpa [one_div] using h8C

def smoothPart (P : Finset ℕ) (a : ℕ) : ℕ :=
  ∏ p ∈ P, p ^ a.factorization p

def roughPart (P : Finset ℕ) (a : ℕ) : ℕ :=
  a / smoothPart P a

lemma smoothPart_pos (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (a : ℕ) :
    0 < smoothPart P a := 𝓴 fun p hp => pow_pos (hP p hp).pos _

lemma smoothPart_dvd (P : Finset ℕ) {a : ℕ} (ha : 0 < a) :
    smoothPart P a ∣ a := by
  unfold smoothPart
  have h1 : ∏ p ∈ P ∩ a.primeFactors, p ^ a.factorization p = ∏ p ∈ P, p ^ a.factorization p := by
    refine 𝔭 Ī fun p hp hpnot => ?_
    have hnotpf : p ∉ a.primeFactors := fun h => hpnot (𝕗.mpr ⟨hp, h⟩)
    rw [← 𝓇, Finsupp.notMem_support_iff] at hnotpf
    rw [hnotpf, pow_zero]
  rw [← h1]
  have h2 := 𝓽 ha.ne'
  rw [Finsupp.prod, 𝓇] at h2
  have h3 : ∏ p ∈ P ∩ a.primeFactors, p ^ a.factorization p ∣ ∏ p ∈ a.primeFactors, p ^ a.factorization p := Ĥ (P ∩ a.primeFactors) a.primeFactors
      (fun p => p ^ a.factorization p) ĩ
  rwa [h2] at h3

lemma smoothPart_mul_roughPart (P : Finset ℕ) {a : ℕ} (ha : 0 < a) :
    smoothPart P a * roughPart P a = a := 𝒦 (smoothPart_dvd P ha)

lemma smoothPart_primeFactors_subset (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (a : ℕ) :
    (smoothPart P a).primeFactors ⊆ P := by
  intro q hq
  rw [𝓊] at hq
  have hdvd := hq.2.1
  unfold smoothPart at hdvd
  obtain ⟨p, hpP, hp⟩ := (hq.1.prime.dvd_finsetProd_iff _).mp hdvd
  have hqp : q ∣ p := hq.1.prime.dvd_of_dvd_pow hp
  have heq : q = p := (𝕬 hq.1 (hP p hpP)).mp hqp
  rwa [heq]

lemma roughPart_not_dvd (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {a : ℕ} (ha : 0 < a)
    {p : ℕ} (hp : p ∈ P) : ¬ p ∣ roughPart P a := by
  intro hdvd
  have hmul := smoothPart_mul_roughPart P ha
  have hpow_dvd : p ^ a.factorization p ∣ smoothPart P a := ı _ hp
  have hsucc : p ^ (a.factorization p + 1) ∣ smoothPart P a * roughPart P a := by
    rw [pow_succ]
    exact mul_dvd_mul hpow_dvd hdvd
  rw [hmul] at hsucc
  have hle := ((hP p hp).pow_dvd_iff_le_factorization ha.ne').mp hsucc
  omega

lemma count_smooth_gt_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (A S : ℕ) (hS : 1 ≤ S) :
    (((𝒡 1 A).filter (fun a => S < smoothPart P a)).card : ℝ) ≤
      (A : ℝ) * (∏ p ∈ P, (1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹)⁻¹) / 𝒣 (S : ℝ) := by
  classical
  let BadS := (𝒡 1 A).filter (fun s => S < s ∧ s.primeFactors ⊆ P)
  have hcover : (𝒡 1 A).filter (fun a => S < smoothPart P a) ⊆
      BadS.biUnion (fun s => (𝒡 1 A).filter (fun a => s ∣ a)) := by
    intro a ha
    simp only [𝒜, 𝒰] at ha
    refine 𝒩.mpr ⟨smoothPart P a, ?_, ?_⟩
    · refine 𝒜.mpr ⟨𝒰.mpr ⟨smoothPart_pos P hP a,
        (𝓄 (by omega) (smoothPart_dvd P (by omega))).trans ha.1.2⟩,
        ha.2, smoothPart_primeFactors_subset P hP a⟩
    · exact 𝒜.mpr ⟨𝒰.mpr ha.1, smoothPart_dvd P (by omega)⟩
  have hmult_card : ∀ s : ℕ, 0 < s → (((𝒡 1 A).filter (fun a => s ∣ a)).card : ℝ) ≤ (A : ℝ) / (s : ℝ) := by
    intro s hs
    have hcard : ((𝒡 1 A).filter (fun a => s ∣ a)).card ≤ A / s := by
      have hinj : ((𝒡 1 A).filter (fun a => s ∣ a)).image (· / s) ⊆ 𝒡 1 (A / s) := by
        intro q hq
        obtain ⟨a, ha, rfl⟩ := 𝒠.mp hq
        simp only [𝒜, 𝒰] at ha ⊢
        exact ⟨𝓸 (𝓄 (by omega) ha.2) hs, 𝖌 ha.1.2⟩
      have hbij : 𝓒 (· / s) ((𝒡 1 A).filter (fun a => s ∣ a) : Set ℕ) := by
        intro a ha b hb h
        dsimp only at h
        simp only [𝓙, 𝒜] at ha hb
        calc a = s * (a / s) := (𝒦 ha.2).symm
          _ = s * (b / s) := by rw [h]
          _ = b := 𝒦 hb.2
      calc ((𝒡 1 A).filter (fun a => s ∣ a)).card
          = (((𝒡 1 A).filter (fun a => s ∣ a)).image (· / s)).card :=
            (𝒭 hbij).symm
        _ ≤ (𝒡 1 (A / s)).card := 𝒧 hinj
        _ = A / s := by simp
    exact (𝓨.mpr hcard).trans (Ą)
  have h1 : (((𝒡 1 A).filter (fun a => S < smoothPart P a)).card : ℝ) ≤
      (A : ℝ) * ∑ s ∈ BadS, (1 : ℝ) / (s : ℝ) := by
    have hc := (𝒧 hcover).trans 𝔝
    have hcR : (((𝒡 1 A).filter (fun a => S < smoothPart P a)).card : ℝ) ≤
        ∑ s ∈ BadS, (((𝒡 1 A).filter (fun a => s ∣ a)).card : ℝ) := by
      exact_mod_cast hc
    refine hcR.trans ?_
    rw [𝒻]
    refine 𝒨 fun s hs => ?_
    have hs1 : 1 ≤ s := (𝒰.mp (𝒜.mp hs).1).1
    have hm := hmult_card s (by omega)
    rwa [mul_one_div]
  have h2 : ∑ s ∈ BadS, (1 : ℝ) / (s : ℝ) ≤
      (1 / 𝒣 (S : ℝ)) * ∑ s ∈ (𝒡 1 A).filter (fun s => s.primeFactors ⊆ P),
        ((s : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    rw [𝒻]
    have hsub : BadS ⊆ (𝒡 1 A).filter (fun s => s.primeFactors ⊆ P) := by
      intro s hs
      simp only [BadS, 𝒜] at hs ⊢
      exact ⟨hs.1, hs.2.2⟩
    refine (𝒨 fun s hs => ?_).trans
      (𝒪 hsub (fun _ _ _ => by positivity))
    have hs_gt : S < s := (𝒜.mp hs).2.1
    have hSpos : (0 : ℝ) < S := by exact_mod_cast hS
    have hspos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    have hsqrt_le : 𝒣 (S : ℝ) ≤ 𝒣 (s : ℝ) := 𝒶 (by exact_mod_cast hs_gt.le)
    rw [← 𝕖]
    have hsq : 𝒣 (s : ℝ) * 𝒣 (s : ℝ) = (s : ℝ) := 𝓼 hspos.le
    have hle_prod : 𝒣 (S : ℝ) * 𝒣 (s : ℝ) ≤ (s : ℝ) := by
      calc 𝒣 (S : ℝ) * 𝒣 (s : ℝ) ≤ 𝒣 (s : ℝ) * 𝒣 (s : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt_le (𝒿 _)
        _ = (s : ℝ) := hsq
    have h1div : 1 / (s : ℝ) ≤ 1 / (𝒣 (S : ℝ) * 𝒣 (s : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos (𝕉.mpr hSpos) (𝕉.mpr hspos)) hle_prod
    have hrhs : 1 / (𝒣 (S : ℝ) * 𝒣 (s : ℝ)) = 1 / 𝒣 (S : ℝ) * (𝒣 (s : ℝ))⁻¹ := by
      field_simp
    linarith
  have h3 := prod_geometric_ge_smooth_sum P hP (by norm_num : (0 : ℝ) < 1 / 2) A
  calc (((𝒡 1 A).filter (fun a => S < smoothPart P a)).card : ℝ)
      ≤ (A : ℝ) * ∑ s ∈ BadS, (1 : ℝ) / (s : ℝ) := h1
    _ ≤ (A : ℝ) * ((1 / 𝒣 (S : ℝ)) *
          ∑ s ∈ (𝒡 1 A).filter (fun s => s.primeFactors ⊆ P), ((s : ℝ) ^ (1 / 2 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left h2 (𝒤 A)
    _ ≤ (A : ℝ) * ((1 / 𝒣 (S : ℝ)) * ∏ p ∈ P, (1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹)⁻¹) := by
        gcongr
    _ = (A : ℝ) * (∏ p ∈ P, (1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹)⁻¹) / 𝒣 (S : ℝ) := by ring

lemma prime_finset_prod_dvd_iff {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime) (a : ℕ) :
    (∏ p ∈ D, p) ∣ a ↔ ∀ p ∈ D, p ∣ a := by
  classical
  induction D using ī with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hD p (𝔜 _ _)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hD q (𝓡 hq)
    rw [Ģ hps]
    have hcop : 𝔪 p (∏ q ∈ s, q) := by
      refine 𝔪.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact (Nat.coprime_primes hp (hs q hq)).mpr hne
    constructor
    · intro h
      have h1 : p ∣ a := (dvd_mul_right p (∏ q ∈ s, q)).trans h
      have h2 : (∏ q ∈ s, q) ∣ a := (dvd_mul_left (∏ q ∈ s, q) p).trans h
      intro q hq
      rw [𝒽] at hq
      rcases hq with rfl | hq
      · exact h1
      · exact (ih hs).mp h2 q hq
    · intro h
      exact hcop.mul_dvd_of_dvd_of_dvd (h p (𝔜 _ _))
        ((ih hs).mpr fun q hq => h q (𝓡 hq))

lemma count_rough_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (A : ℕ) :
    (((𝒡 1 A).filter (fun a => ∀ p ∈ P, ¬ p ∣ a)).card : ℝ) ≤
      (A : ℝ) * ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) + (2 : ℝ) ^ P.card := by
  classical
  have hind : ∀ a ∈ 𝒡 1 A,
      (if ∀ p ∈ P, ¬ p ∣ a then (1 : ℝ) else 0) =
        ∑ D ∈ P.powerset, (-1 : ℝ) ^ D.card * (if (∏ p ∈ D, p) ∣ a then (1 : ℝ) else 0) := by
    intro a _
    have hprod_ind : (if ∀ p ∈ P, ¬ p ∣ a then (1 : ℝ) else 0) =
        ∏ p ∈ P, ((if p ∣ a then (-1 : ℝ) else 0) + 1) := by
      by_cases h : ∀ p ∈ P, ¬ p ∣ a
      · rw [if_pos h]
        exact (ģ fun p hp => by simp [h p hp]).symm
      · rw [if_neg h]
        push Not at h
        obtain ⟨p, hpP, hpa⟩ := h
        exact (𝕼 hpP (by simp [hpa])).symm
    rw [hprod_ind, 𝖙]
    refine 𝒢 rfl fun D hD => ?_
    have hDP : D ⊆ P := 𝓀.mp hD
    rw [𝕰, mul_one]
    by_cases hdvd : (∏ p ∈ D, p) ∣ a
    · rw [if_pos hdvd, mul_one]
      have hall := (prime_finset_prod_dvd_iff (fun p hp => hP p (hDP hp)) a).mp hdvd
      rw [𝔍 rfl (fun p hp => by rw [if_pos (hall p hp)]), ĥ]
    · rw [if_neg hdvd, mul_zero]
      have hnotall : ¬ ∀ p ∈ D, p ∣ a := fun h => hdvd ((prime_finset_prod_dvd_iff (fun p hp => hP p (hDP hp)) a).mpr h)
      push Not at hnotall
      obtain ⟨p, hpD, hpa⟩ := hnotall
      exact 𝕼 hpD (by rw [if_neg hpa])
  have hsum_card : (((𝒡 1 A).filter (fun a => ∀ p ∈ P, ¬ p ∣ a)).card : ℝ) =
      ∑ D ∈ P.powerset, (-1 : ℝ) ^ D.card * ((A / ∏ p ∈ D, p : ℕ) : ℝ) := by
    calc (((𝒡 1 A).filter (fun a => ∀ p ∈ P, ¬ p ∣ a)).card : ℝ)
        = ∑ a ∈ 𝒡 1 A, if ∀ p ∈ P, ¬ p ∣ a then (1 : ℝ) else 0 := by
          rw [𝖓]
      _ = ∑ a ∈ 𝒡 1 A,
            ∑ D ∈ P.powerset, (-1 : ℝ) ^ D.card * (if (∏ p ∈ D, p) ∣ a then (1 : ℝ) else 0) := 𝒢 rfl hind
      _ = ∑ D ∈ P.powerset,
            (-1 : ℝ) ^ D.card * ∑ a ∈ 𝒡 1 A, (if (∏ p ∈ D, p) ∣ a then (1 : ℝ) else 0) := by
          rw [𝕜]
          refine 𝒢 rfl fun D _ => by rw [𝒻]
      _ = ∑ D ∈ P.powerset, (-1 : ℝ) ^ D.card * ((A / ∏ p ∈ D, p : ℕ) : ℝ) := by
          refine 𝒢 rfl fun D hD => ?_
          congr 1
          rw [𝖓]
          congr 1
          have hdpos : 0 < ∏ p ∈ D, p := 𝓴 fun p hp => (hP p (𝓀.mp hD hp)).pos
          have hbij : ((𝒡 1 A).filter (fun a => (∏ p ∈ D, p) ∣ a)).card = (𝒡 1 (A / ∏ p ∈ D, p)).card := by
            refine 𝕞 (fun a _ => a / ∏ p ∈ D, p) ?_ ?_ ?_
            · intro a ha
              simp only [𝒜, 𝒰] at ha ⊢
              exact ⟨𝓸 (𝓄 (by omega) ha.2) hdpos, 𝖌 ha.1.2⟩
            · intro a ha b hb h
              simp only [𝒜] at ha hb
              calc a = (∏ p ∈ D, p) * (a / ∏ p ∈ D, p) := (𝒦 ha.2).symm
                _ = (∏ p ∈ D, p) * (b / ∏ p ∈ D, p) := by rw [h]
                _ = b := 𝒦 hb.2
            · intro q hq
              simp only [𝒰] at hq
              refine ⟨(∏ p ∈ D, p) * q, ?_, Nat.mul_div_cancel_left q hdpos⟩
              refine 𝒜.mpr ⟨𝒰.mpr ⟨?_, ?_⟩, dvd_mul_right _ _⟩
              · exact 𝓆 hdpos (by omega)
              · exact (𝖑 _ hq.2).trans (Nat.mul_div_le A _)
          simpa using hbij
  have hmain : (A : ℝ) * ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) =
      ∑ D ∈ P.powerset, (-1 : ℝ) ^ D.card * ((A : ℝ) / ((∏ p ∈ D, p : ℕ) : ℝ)) := by
    have hprod : ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) =
        ∑ D ∈ P.powerset, (-1 : ℝ) ^ D.card * (1 / ((∏ p ∈ D, p : ℕ) : ℝ)) := by
      have : ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) = ∏ p ∈ P, ((-((1 : ℝ) / (p : ℝ))) + 1) := by
        refine 𝔍 rfl fun p _ => by ring
      rw [this, 𝖙]
      refine 𝒢 rfl fun D _ => ?_
      rw [𝕰, mul_one, Ġ]
      simp_rw [one_div]
      rw [𝔳]
      push_cast
      ring
    rw [hprod, 𝒻]
    refine 𝒢 rfl fun D _ => by ring
  rw [hsum_card]
  have hdiff : ∑ D ∈ P.powerset, (-1 : ℝ) ^ D.card * ((A / ∏ p ∈ D, p : ℕ) : ℝ) -
      ∑ D ∈ P.powerset, (-1 : ℝ) ^ D.card * ((A : ℝ) / ((∏ p ∈ D, p : ℕ) : ℝ)) ≤ (2 : ℝ) ^ P.card := by
    rw [← 𝔛]
    calc ∑ D ∈ P.powerset, ((-1 : ℝ) ^ D.card * ((A / ∏ p ∈ D, p : ℕ) : ℝ) -
            (-1 : ℝ) ^ D.card * ((A : ℝ) / ((∏ p ∈ D, p : ℕ) : ℝ)))
        ≤ ∑ _D ∈ P.powerset, (1 : ℝ) := by
          refine 𝒨 fun D hD => ?_
          have hdpos : 0 < ∏ p ∈ D, p := 𝓴 fun p hp => (hP p (𝓀.mp hD hp)).pos
          have hdposR : (0 : ℝ) < ((∏ p ∈ D, p : ℕ) : ℝ) := by exact_mod_cast hdpos
          have hfloor_le : ((A / ∏ p ∈ D, p : ℕ) : ℝ) ≤ (A : ℝ) / ((∏ p ∈ D, p : ℕ) : ℝ) := Ą
          have hfloor_ge : (A : ℝ) / ((∏ p ∈ D, p : ℕ) : ℝ) - 1 ≤ ((A / ∏ p ∈ D, p : ℕ) : ℝ) := by
            rw [sub_le_iff_le_add, div_le_iff₀ hdposR]
            have hlt : A < (A / ∏ p ∈ D, p + 1) * (∏ p ∈ D, p) := by
              have := Nat.div_add_mod A (∏ p ∈ D, p)
              have hmod := Nat.mod_lt A hdpos
              nlinarith
            have hltR : (A : ℝ) < (((A / ∏ p ∈ D, p : ℕ) : ℝ) + 1) * ((∏ p ∈ D, p : ℕ) : ℝ) := by
              exact_mod_cast hlt
            linarith
          have habs : |((A / ∏ p ∈ D, p : ℕ) : ℝ) - (A : ℝ) / ((∏ p ∈ D, p : ℕ) : ℝ)| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith
          calc (-1 : ℝ) ^ D.card * ((A / ∏ p ∈ D, p : ℕ) : ℝ) -
                (-1 : ℝ) ^ D.card * ((A : ℝ) / ((∏ p ∈ D, p : ℕ) : ℝ))
              = (-1 : ℝ) ^ D.card * (((A / ∏ p ∈ D, p : ℕ) : ℝ) - (A : ℝ) / ((∏ p ∈ D, p : ℕ) : ℝ)) := by ring
            _ ≤ |(-1 : ℝ) ^ D.card * (((A / ∏ p ∈ D, p : ℕ) : ℝ) - (A : ℝ) / ((∏ p ∈ D, p : ℕ) : ℝ))| := le_abs_self _
            _ = |((A / ∏ p ∈ D, p : ℕ) : ℝ) - (A : ℝ) / ((∏ p ∈ D, p : ℕ) : ℝ)| := by
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            _ ≤ 1 := habs
      _ = (2 : ℝ) ^ P.card := by simp
  linarith

end SmoothRough

section MaximalMatching

lemma exists_maximal_matching (U : Finset ℕ) (E : ℕ → ℕ → Prop) [DecidableRel E]
    (hEsym : ∀ u v, E u v → E v u) :
    ∃ M : Finset (ℕ × ℕ),
      (∀ p ∈ M, p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 < p.2 ∧ E p.1 p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint ({p.1, p.2} : Finset ℕ) {q.1, q.2}) ∧
      (∀ u ∈ U \ M.biUnion (fun p => ({p.1, p.2} : Finset ℕ)),
        ∀ v ∈ U \ M.biUnion (fun p => ({p.1, p.2} : Finset ℕ)), u ≠ v → ¬ E u v) := by
  classical
  let AllEdges := (U ×ˢ U).filter (fun p => p.1 < p.2 ∧ E p.1 p.2)
  let Valid := AllEdges.powerset.filter (fun M =>
    ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint ({p.1, p.2} : Finset ℕ) {q.1, q.2})
  have hVne : Valid.Nonempty := ⟨∅, by simp [Valid]⟩
  obtain ⟨M, hM, hMmax⟩ := 𝔗 Valid Ć hVne
  rw [𝒜, 𝓀] at hM
  refine ⟨M, ?_, hM.2, ?_⟩
  · intro p hp
    have := 𝒜.mp (hM.1 hp)
    exact ⟨(𝒞.mp this.1).1, (𝒞.mp this.1).2, this.2.1, this.2.2⟩
  · intro u hu v hv huv hEuv
    rw [𝔤] at hu hv
    -- Orient the pair so first < second
    let e : ℕ × ℕ := if u < v then (u, v) else (v, u)
    have he_all : e ∈ AllEdges := by
      simp only [AllEdges, 𝒜, 𝒞, e]
      split_ifs with hlt
      · exact ⟨⟨hu.1, hv.1⟩, hlt, hEuv⟩
      · exact ⟨⟨hv.1, hu.1⟩, lt_of_le_of_ne (not_lt.mp hlt) huv.symm, hEsym u v hEuv⟩
    have he_notM : e ∉ M := by
      intro hmem
      have huin : u ∈ M.biUnion (fun p => ({p.1, p.2} : Finset ℕ)) := by
        refine 𝒩.mpr ⟨e, hmem, ?_⟩
        simp only [e]; split_ifs <;> simp
      exact hu.2 huin
    have he_disj : ∀ p ∈ M, Disjoint ({e.1, e.2} : Finset ℕ) {p.1, p.2} := by
      intro p hp
      rw [𝔁]
      intro x hxe hxp
      have hxin : x ∈ M.biUnion (fun q => ({q.1, q.2} : Finset ℕ)) :=
        𝒩.mpr ⟨p, hp, hxp⟩
      have hxe' : x = u ∨ x = v := by
        simp only [e, 𝒽, 𝓚] at hxe
        split_ifs at hxe <;> tauto
      rcases hxe' with rfl | rfl
      · exact hu.2 hxin
      · exact hv.2 hxin
    have hM' : insert e M ∈ Valid := by
      rw [𝒜, 𝓀]
      refine ⟨𝕷 he_all hM.1, ?_⟩
      intro p hp q hq hpq
      rw [𝒽] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · exact absurd rfl hpq
      · exact he_disj q hq
      · exact (he_disj p hp).symm
      · exact hM.2 p hp q hq hpq
    have hle := hMmax (insert e M) hM'
    rw [𝔉 he_notM] at hle
    omega

end MaximalMatching

set_option maxHeartbeats 800000 in
/-- Hu-Jing Lemma 5.1: A dense rational box forces a uniform positive Type I loss. -/
theorem dense_rational_box {C : ℝ} (hC : 1 ≤ C) :
    ∃ κ > 0, ∀ (U : Finset ℕ), 2 ≤ U.card → (∀ u ∈ U, 0 < u) →
      ∀ (ξ : ℚ), 0 < ξ → ∀ (A B : ℕ), 1 ≤ A → 1 ≤ B → ((A : ℝ) * (B : ℝ) ≤ C * (U.card : ℝ)) →
      (∀ u ∈ U, ∃ a b : ℕ, 1 ≤ a ∧ a ≤ A ∧ 1 ≤ b ∧ b ≤ B ∧ (u : ℚ) = ξ * (a : ℚ) / (b : ℚ)) →
      κ ≤ typeILoss U (1 / (2 * (U.card : ℝ))) := by
  classical
  obtain ⟨P, hPprime, hdP⟩ := exists_prime_finset_prod_le (show (0 : ℝ) < C by linarith)
  set A_P : ℝ := ∏ p ∈ P, (1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹)⁻¹ with hAP_def
  have hAP_pos : 0 < A_P := by
    refine 𝓴 fun p hp => inv_pos.mpr ?_
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (hPprime p hp).one_lt
    have : ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; exact Or.inr (𝖜 hp1 (by norm_num))
    linarith
  let S : ℕ := max 1 (𝖈 ((8 * C * A_P) ^ 2))
  have hS1 : 1 ≤ S := le_max_left _ _
  have hS_bd : A_P / 𝒣 (S : ℝ) ≤ 1 / (8 * C) := by
    have hSge : (8 * C * A_P) ^ 2 ≤ (S : ℝ) :=
      (𝕢 _).trans (𝓨.mpr (le_max_right 1 _))
    have hsqrt : 8 * C * A_P ≤ 𝒣 (S : ℝ) := by
      rw [← 𝔆 (by positivity : (0 : ℝ) ≤ 8 * C * A_P)]
      exact 𝒶 hSge
    rw [div_le_div_iff₀ (𝕉.mpr (by exact_mod_cast hS1)) (by positivity)]
    linarith
  let N0 : ℕ := max 2 (𝖈 ((8 * C * (2 : ℝ) ^ P.card) ^ 2))
  have hN0_pos : 0 < N0 := by omega
  let κ : ℝ := min (1 / (4 * ((S : ℝ) ^ 2))) (1 / (C * ((N0 : ℝ) ^ 2)))
  have hκ_pos : 0 < κ := by
    have hSpos : (0 : ℝ) < S := by exact_mod_cast hS1
    have hN0R : (0 : ℝ) < N0 := by exact_mod_cast hN0_pos
    exact lt_min (by positivity) (by positivity)
  refine ⟨κ, hκ_pos, ?_⟩
  intro U hUcard hUpos ξ hξ A B hA1 hB1 hAB hrep
  set m := U.card with hm_def
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  -- Pick a representation (a_u, b_u) for each u ∈ U
  let repA : ℕ → ℕ := fun u => if h : u ∈ U then (hrep u h).choose else 1
  let repB : ℕ → ℕ := fun u => if h : u ∈ U then (hrep u h).choose_spec.choose else 1
  have hrep_spec : ∀ u ∈ U, 1 ≤ repA u ∧ repA u ≤ A ∧ 1 ≤ repB u ∧ repB u ≤ B ∧
      (u : ℚ) = ξ * (repA u : ℚ) / (repB u : ℚ) := by
    intro u hu
    simp only [repA, repB, dif_pos hu]
    exact (hrep u hu).choose_spec.choose_spec
  have hrep_inj : 𝓒 (fun u => (repA u, repB u)) (U : Set ℕ) := by
    intro u hu v hv heq
    have hu' := hrep_spec u hu
    have hv' := hrep_spec v hv
    have ha : repA u = repA v := congrArg Prod.fst heq
    have hb : repB u = repB v := congrArg Prod.snd heq
    have hq : (u : ℚ) = (v : ℚ) := by rw [hu'.2.2.2.2, hv'.2.2.2.2, ha, hb]
    exact_mod_cast hq
  -- Small case: m < N0 -> one pair suffices
  by_cases hm_small : m < N0
  · obtain ⟨u, hu, v, hv, huv⟩ := ħ.mp (by omega : 1 < U.card)
    let p : ℕ × ℕ := if u < v then (u, v) else (v, u)
    have hp1 : p.1 ∈ U := by simp only [p]; split_ifs <;> assumption
    have hp2 : p.2 ∈ U := by simp only [p]; split_ifs <;> assumption
    have hplt : p.1 < p.2 := by simp only [p]; split_ifs with h <;> omega
    have hmatch := typeILoss_ge_of_matching hUpos (by positivity : (0 : ℝ) ≤ 1 / (2 * (m : ℝ)))
      ({p} : Finset (ℕ × ℕ)) (by simp [hp1, hp2, hplt]) (by simp)
    rw [𝕁] at hmatch
    -- Bound p.2 / gcd(p.1, p.2) ≤ A * B ≤ C * m
    have hr1 := hrep_spec p.1 hp1
    have hr2 := hrep_spec p.2 hp2
    have hcross : p.1 * (repB p.1 * repA p.2) = p.2 * (repA p.1 * repB p.2) := by
      have h1Q : (p.1 : ℚ) * (repB p.1 : ℚ) = ξ * (repA p.1 : ℚ) := by
        rw [hr1.2.2.2.2]; field_simp [show (repB p.1 : ℚ) ≠ 0 by exact_mod_cast (by omega : repB p.1 ≠ 0)]
      have h2Q : (p.2 : ℚ) * (repB p.2 : ℚ) = ξ * (repA p.2 : ℚ) := by
        rw [hr2.2.2.2.2]; field_simp [show (repB p.2 : ℚ) ≠ 0 by exact_mod_cast (by omega : repB p.2 ≠ 0)]
      have hQ : (p.1 : ℚ) * ((repB p.1 : ℚ) * (repA p.2 : ℚ)) =
          (p.2 : ℚ) * ((repA p.1 : ℚ) * (repB p.2 : ℚ)) := by
        calc (p.1 : ℚ) * ((repB p.1 : ℚ) * (repA p.2 : ℚ))
            = ((p.1 : ℚ) * (repB p.1 : ℚ)) * (repA p.2 : ℚ) := by ring
          _ = (ξ * (repA p.1 : ℚ)) * (repA p.2 : ℚ) := by rw [h1Q]
          _ = (ξ * (repA p.2 : ℚ)) * (repA p.1 : ℚ) := by ring
          _ = ((p.2 : ℚ) * (repB p.2 : ℚ)) * (repA p.1 : ℚ) := by rw [h2Q]
          _ = (p.2 : ℚ) * ((repA p.1 : ℚ) * (repB p.2 : ℚ)) := by ring
      exact_mod_cast hQ
    have hratio : p.2 / Nat.gcd p.1 p.2 ≤ repB p.1 * repA p.2 := by
      set g := Nat.gcd p.1 p.2
      have hgpos : 0 < g := 𝒲 p.2 (hUpos p.1 hp1)
      have hcop : 𝔪 (p.1 / g) (p.2 / g) := 𝓷 hgpos
      have hdvd : (p.2 / g) ∣ (p.1 / g) * (repB p.1 * repA p.2) := by
        use repA p.1 * repB p.2
        have h1 : g * ((p.1 / g) * (repB p.1 * repA p.2)) = g * ((p.2 / g) * (repA p.1 * repB p.2)) := by
          calc g * ((p.1 / g) * (repB p.1 * repA p.2))
              = (g * (p.1 / g)) * (repB p.1 * repA p.2) := by ring
            _ = p.1 * (repB p.1 * repA p.2) := by rw [𝒦 (𝓻 _ _)]
            _ = p.2 * (repA p.1 * repB p.2) := hcross
            _ = (g * (p.2 / g)) * (repA p.1 * repB p.2) := by rw [𝒦 (𝓵 _ _)]
            _ = g * ((p.2 / g) * (repA p.1 * repB p.2)) := by ring
        exact 𝔱 hgpos h1
      have hdvd' : (p.2 / g) ∣ repB p.1 * repA p.2 := hcop.symm.dvd_of_dvd_mul_left hdvd
      exact 𝓄 (𝓆 (by omega) (by omega)) hdvd'
    have hp2_le : (p.2 : ℝ) ≤ (C * (m : ℝ)) * (Nat.gcd p.1 p.2 : ℝ) := by
      have hmul_le : repB p.1 * repA p.2 ≤ B * A := 𝕆 hr1.2.2.2.1 hr2.2.1
      have h1 : p.2 ≤ (B * A) * Nat.gcd p.1 p.2 := by
        calc p.2 = (p.2 / Nat.gcd p.1 p.2) * Nat.gcd p.1 p.2 :=
              (𝔊 (𝓵 _ _)).symm
          _ ≤ (repB p.1 * repA p.2) * Nat.gcd p.1 p.2 := 𝔔 _ hratio
          _ ≤ (B * A) * Nat.gcd p.1 p.2 := 𝔔 _ hmul_le
      have h1R : (p.2 : ℝ) ≤ ((A : ℝ) * (B : ℝ)) * (Nat.gcd p.1 p.2 : ℝ) := by
        have : (p.2 : ℝ) ≤ ((B : ℝ) * (A : ℝ)) * (Nat.gcd p.1 p.2 : ℝ) := by exact_mod_cast h1
        linarith
      exact h1R.trans (mul_le_mul_of_nonneg_right hAB (𝒤 _))
    have hlow : 1 / (C * (N0 : ℝ) ^ 2) ≤ 2 * (1 / (2 * (m : ℝ))) * ((Nat.gcd p.1 p.2 : ℝ) / (p.2 : ℝ)) := by
      have hp2pos : (0 : ℝ) < p.2 := by exact_mod_cast hUpos p.2 hp2
      have hCm_pos : 0 < C * (m : ℝ) := mul_pos (by linarith) hm_pos
      have hfrac : 1 / (C * (m : ℝ)) ≤ (Nat.gcd p.1 p.2 : ℝ) / (p.2 : ℝ) := by
        rw [div_le_div_iff₀ hCm_pos hp2pos]
        linarith
      have hN0ge : (m : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hm_small.le
      have hCm2_pos : 0 < C * (m : ℝ) ^ 2 := mul_pos (by linarith) (pow_pos hm_pos 2)
      calc 1 / (C * (N0 : ℝ) ^ 2)
          ≤ 1 / (C * (m : ℝ) ^ 2) := by
            refine one_div_le_one_div_of_le hCm2_pos ?_
            have : (m : ℝ) ^ 2 ≤ (N0 : ℝ) ^ 2 := by nlinarith
            nlinarith
        _ = (1 / (m : ℝ)) * (1 / (C * (m : ℝ))) := by field_simp [hm_pos.ne', (show C ≠ 0 by linarith)]
        _ ≤ (1 / (m : ℝ)) * ((Nat.gcd p.1 p.2 : ℝ) / (p.2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hfrac (one_div_nonneg.mpr hm_pos.le)
        _ = 2 * (1 / (2 * (m : ℝ))) * ((Nat.gcd p.1 p.2 : ℝ) / (p.2 : ℝ)) := by
            have hmne : (m : ℝ) ≠ 0 := hm_pos.ne'
            have h2m : (2 : ℝ) * (m : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hmne
            rw [show 2 * (1 / (2 * (m : ℝ))) = 1 / (m : ℝ) by field_simp [hmne]]
    exact (min_le_right _ _).trans (hlow.trans hmatch)
  -- Large case: N0 ≤ m
  push Not at hm_small
  -- Independent set bound: any U0 ⊆ U with pairwise reduced ratio height > S^2 has card ≤ m / 2
  have hindep_bound : ∀ U0 ⊆ U,
      (∀ u ∈ U0, ∀ v ∈ U0, u ≠ v → S ^ 2 * Nat.gcd u v < max u v) →
      (U0.card : ℝ) ≤ (m : ℝ) / 2 := by
    intro U0 hU0U hU0_sep
    let BadA := U0.filter (fun u => S < smoothPart P (repA u))
    let BadB := U0.filter (fun u => S < smoothPart P (repB u))
    let Good := U0.filter (fun u => smoothPart P (repA u) ≤ S ∧ smoothPart P (repB u) ≤ S)
    have hBadA : (BadA.card : ℝ) ≤ (m : ℝ) / 8 := by
      have himg : BadA.image (fun u => (repA u, repB u)) ⊆
          ((𝒡 1 A).filter (fun a => S < smoothPart P a)) ×ˢ 𝒡 1 B := by
        intro p hp
        obtain ⟨u, hu, rfl⟩ := 𝒠.mp hp
        have hu' := 𝒜.mp hu
        have hr := hrep_spec u (hU0U hu'.1)
        exact 𝒞.mpr ⟨𝒜.mpr ⟨𝒰.mpr ⟨hr.1, hr.2.1⟩, hu'.2⟩,
          𝒰.mpr ⟨hr.2.2.1, hr.2.2.2.1⟩⟩
      have hcard : BadA.card ≤ ((𝒡 1 A).filter (fun a => S < smoothPart P a)).card * B := by
        calc BadA.card
            = (BadA.image (fun u => (repA u, repB u))).card :=
              (𝒭 (hrep_inj.mono (by exact_mod_cast (𝒬 _ U0).trans hU0U))).symm
          _ ≤ (((𝒡 1 A).filter (fun a => S < smoothPart P a)) ×ˢ 𝒡 1 B).card := 𝒧 himg
          _ = ((𝒡 1 A).filter (fun a => S < smoothPart P a)).card * B := by simp
      have hcardR : (BadA.card : ℝ) ≤ (((𝒡 1 A).filter (fun a => S < smoothPart P a)).card : ℝ) * (B : ℝ) := by
        exact_mod_cast hcard
      calc (BadA.card : ℝ)
          ≤ (((𝒡 1 A).filter (fun a => S < smoothPart P a)).card : ℝ) * (B : ℝ) := hcardR
        _ ≤ ((A : ℝ) * A_P / 𝒣 (S : ℝ)) * (B : ℝ) :=
            mul_le_mul_of_nonneg_right (count_smooth_gt_le P hPprime A S hS1) (𝒤 B)
        _ = ((A : ℝ) * (B : ℝ)) * (A_P / 𝒣 (S : ℝ)) := by ring
        _ ≤ (C * (m : ℝ)) * (1 / (8 * C)) :=
            mul_le_mul hAB hS_bd (by positivity) (by positivity)
        _ = (m : ℝ) / 8 := by field_simp
    have hBadB : (BadB.card : ℝ) ≤ (m : ℝ) / 8 := by
      have himg : BadB.image (fun u => (repA u, repB u)) ⊆
          𝒡 1 A ×ˢ ((𝒡 1 B).filter (fun b => S < smoothPart P b)) := by
        intro p hp
        obtain ⟨u, hu, rfl⟩ := 𝒠.mp hp
        have hu' := 𝒜.mp hu
        have hr := hrep_spec u (hU0U hu'.1)
        exact 𝒞.mpr ⟨𝒰.mpr ⟨hr.1, hr.2.1⟩,
          𝒜.mpr ⟨𝒰.mpr ⟨hr.2.2.1, hr.2.2.2.1⟩, hu'.2⟩⟩
      have hcard : BadB.card ≤ A * ((𝒡 1 B).filter (fun b => S < smoothPart P b)).card := by
        calc BadB.card
            = (BadB.image (fun u => (repA u, repB u))).card :=
              (𝒭 (hrep_inj.mono (by exact_mod_cast (𝒬 _ U0).trans hU0U))).symm
          _ ≤ (𝒡 1 A ×ˢ ((𝒡 1 B).filter (fun b => S < smoothPart P b))).card := 𝒧 himg
          _ = A * ((𝒡 1 B).filter (fun b => S < smoothPart P b)).card := by simp
      have hcardR : (BadB.card : ℝ) ≤ (A : ℝ) * (((𝒡 1 B).filter (fun b => S < smoothPart P b)).card : ℝ) := by
        exact_mod_cast hcard
      calc (BadB.card : ℝ)
          ≤ (A : ℝ) * (((𝒡 1 B).filter (fun b => S < smoothPart P b)).card : ℝ) := hcardR
        _ ≤ (A : ℝ) * ((B : ℝ) * A_P / 𝒣 (S : ℝ)) :=
            mul_le_mul_of_nonneg_left (count_smooth_gt_le P hPprime B S hS1) (𝒤 A)
        _ = ((A : ℝ) * (B : ℝ)) * (A_P / 𝒣 (S : ℝ)) := by ring
        _ ≤ (C * (m : ℝ)) * (1 / (8 * C)) :=
            mul_le_mul hAB hS_bd (by positivity) (by positivity)
        _ = (m : ℝ) / 8 := by field_simp
    -- On Good, (roughPart P (repA u), roughPart P (repB u)) is injective!
    have hrough_inj : 𝓒 (fun u => (roughPart P (repA u), roughPart P (repB u))) (Good : Set ℕ) := by
      intro u hu v hv heq
      by_contra huv
      simp only [𝓙, Good, 𝒜] at hu hv
      have hru := hrep_spec u (hU0U hu.1)
      have hrv := hrep_spec v (hU0U hv.1)
      have hreqA : roughPart P (repA u) = roughPart P (repA v) := congrArg Prod.fst heq
      have hreqB : roughPart P (repB u) = roughPart P (repB v) := congrArg Prod.snd heq
      have hsm_uA := smoothPart_mul_roughPart P (by omega : 0 < repA u)
      have hsm_uB := smoothPart_mul_roughPart P (by omega : 0 < repB u)
      have hsm_vA := smoothPart_mul_roughPart P (by omega : 0 < repA v)
      have hsm_vB := smoothPart_mul_roughPart P (by omega : 0 < repB v)
      have hroughA_pos : 0 < roughPart P (repA u) := by
        by_contra h0; push Not at h0; have : roughPart P (repA u) = 0 := by omega
        rw [this, mul_zero] at hsm_uA; omega
      have hroughB_pos : 0 < roughPart P (repB u) := by
        by_contra h0; push Not at h0; have : roughPart P (repB u) = 0 := by omega
        rw [this, mul_zero] at hsm_uB; omega
      -- Cross-multiply u/v = (sA(u)*sB(v)) / (sA(v)*sB(u))
      have hcross : u * (smoothPart P (repA v) * smoothPart P (repB u)) =
          v * (smoothPart P (repA u) * smoothPart P (repB v)) := by
        have h1Q : (u : ℚ) * (repB u : ℚ) = ξ * (repA u : ℚ) := by
          rw [hru.2.2.2.2]; field_simp [show (repB u : ℚ) ≠ 0 by exact_mod_cast (by omega : repB u ≠ 0)]
        have h2Q : (v : ℚ) * (repB v : ℚ) = ξ * (repA v : ℚ) := by
          rw [hrv.2.2.2.2]; field_simp [show (repB v : ℚ) ≠ 0 by exact_mod_cast (by omega : repB v ≠ 0)]
        have hfull : u * (repB u * repA v) = v * (repA u * repB v) := by
          have hQ : (u : ℚ) * ((repB u : ℚ) * (repA v : ℚ)) = (v : ℚ) * ((repA u : ℚ) * (repB v : ℚ)) := by
            calc (u : ℚ) * ((repB u : ℚ) * (repA v : ℚ))
                = ((u : ℚ) * (repB u : ℚ)) * (repA v : ℚ) := by ring
              _ = (ξ * (repA u : ℚ)) * (repA v : ℚ) := by rw [h1Q]
              _ = (ξ * (repA v : ℚ)) * (repA u : ℚ) := by ring
              _ = ((v : ℚ) * (repB v : ℚ)) * (repA u : ℚ) := by rw [h2Q]
              _ = (v : ℚ) * ((repA u : ℚ) * (repB v : ℚ)) := by ring
          exact_mod_cast hQ
        have hmul_cancel : (roughPart P (repA u) * roughPart P (repB u)) *
            (u * (smoothPart P (repA v) * smoothPart P (repB u))) =
            (roughPart P (repA u) * roughPart P (repB u)) *
            (v * (smoothPart P (repA u) * smoothPart P (repB v))) := by
          calc (roughPart P (repA u) * roughPart P (repB u)) *
                (u * (smoothPart P (repA v) * smoothPart P (repB u)))
              = u * ((smoothPart P (repB u) * roughPart P (repB u)) *
                  (smoothPart P (repA v) * roughPart P (repA v))) := by rw [← hreqA]; ring
            _ = u * (repB u * repA v) := by rw [hsm_uB, hsm_vA]
            _ = v * (repA u * repB v) := hfull
            _ = v * ((smoothPart P (repA u) * roughPart P (repA u)) *
                  (smoothPart P (repB v) * roughPart P (repB v))) := by rw [hsm_uA, hsm_vB]
            _ = (roughPart P (repA u) * roughPart P (repB u)) *
                (v * (smoothPart P (repA u) * smoothPart P (repB v))) := by rw [← hreqB]; ring
        exact 𝔱 (𝓆 hroughA_pos hroughB_pos) hmul_cancel
      set g := Nat.gcd u v
      have hgpos : 0 < g := 𝒲 v (hUpos u (hU0U hu.1))
      have hcop : 𝔪 (u / g) (v / g) := 𝓷 hgpos
      have hdiv_eq : (u / g) * (smoothPart P (repA v) * smoothPart P (repB u)) =
          (v / g) * (smoothPart P (repA u) * smoothPart P (repB v)) := by
        apply 𝔱 hgpos
        calc g * ((u / g) * (smoothPart P (repA v) * smoothPart P (repB u)))
            = (g * (u / g)) * (smoothPart P (repA v) * smoothPart P (repB u)) := by ring
          _ = u * (smoothPart P (repA v) * smoothPart P (repB u)) := by rw [𝒦 (𝓻 _ _)]
          _ = v * (smoothPart P (repA u) * smoothPart P (repB v)) := hcross
          _ = (g * (v / g)) * (smoothPart P (repA u) * smoothPart P (repB v)) := by rw [𝒦 (𝓵 _ _)]
          _ = g * ((v / g) * (smoothPart P (repA u) * smoothPart P (repB v))) := by ring
      have hu_le : u / g ≤ S ^ 2 := by
        have hdvd : (u / g) ∣ smoothPart P (repA u) * smoothPart P (repB v) :=
          hcop.dvd_of_dvd_mul_left ⟨smoothPart P (repA v) * smoothPart P (repB u), hdiv_eq.symm⟩
        have hpos : 0 < smoothPart P (repA u) * smoothPart P (repB v) := 𝓆 (smoothPart_pos P hPprime _) (smoothPart_pos P hPprime _)
        exact (𝓄 hpos hdvd).trans (by rw [sq]; exact 𝕆 hu.2.1 hv.2.2)
      have hv_le : v / g ≤ S ^ 2 := by
        have hdvd : (v / g) ∣ smoothPart P (repA v) * smoothPart P (repB u) :=
          hcop.symm.dvd_of_dvd_mul_left ⟨smoothPart P (repA u) * smoothPart P (repB v), hdiv_eq⟩
        have hpos : 0 < smoothPart P (repA v) * smoothPart P (repB u) := 𝓆 (smoothPart_pos P hPprime _) (smoothPart_pos P hPprime _)
        exact (𝓄 hpos hdvd).trans (by rw [sq]; exact 𝕆 hv.2.1 hu.2.2)
      have hmax_le : max u v ≤ S ^ 2 * g := by
        rw [max_le_iff]
        constructor
        · calc u = (u / g) * g := (𝔊 (𝓻 _ _)).symm
            _ ≤ S ^ 2 * g := 𝔔 g hu_le
        · calc v = (v / g) * g := (𝔊 (𝓵 _ _)).symm
            _ ≤ S ^ 2 * g := 𝔔 g hv_le
      have hsep := hU0_sep u hu.1 v hv.1 huv
      dsimp only [g] at hmax_le
      omega
    -- Bound Good.card ≤ m / 4 by counting rough parts along the larger of A, B
    have hABge : m ≤ A * B := by
      have himg : U.image (fun u => (repA u, repB u)) ⊆ 𝒡 1 A ×ˢ 𝒡 1 B := by
        intro p hp
        obtain ⟨u, hu, rfl⟩ := 𝒠.mp hp
        have hr := hrep_spec u hu
        exact 𝒞.mpr ⟨𝒰.mpr ⟨hr.1, hr.2.1⟩, 𝒰.mpr ⟨hr.2.2.1, hr.2.2.2.1⟩⟩
      calc m = (U.image (fun u => (repA u, repB u))).card := (𝒭 hrep_inj).symm
        _ ≤ (𝒡 1 A ×ˢ 𝒡 1 B).card := 𝒧 himg
        _ = A * B := by simp
    have hGood : (Good.card : ℝ) ≤ (m : ℝ) / 4 := by
      have hbound_side : ∀ (X Y : ℕ), 1 ≤ X → 1 ≤ Y → Y ≤ X → ((X : ℝ) * (Y : ℝ) ≤ C * (m : ℝ)) →
          m ≤ X * Y →
          (((𝒡 1 X).filter (fun x => ∀ p ∈ P, ¬ p ∣ x)).card : ℝ) * (Y : ℝ) ≤ (m : ℝ) / 4 := by
        intro X Y hX1 hY1 hYX hXY_ub hXY_lb
        have hXsq : (m : ℝ) ≤ (X : ℝ) ^ 2 := by
          have : m ≤ X * X := hXY_lb.trans (𝖑 X hYX)
          have hR : (m : ℝ) ≤ (X : ℝ) * (X : ℝ) := by exact_mod_cast this
          linarith [sq (X : ℝ)]
        have hXge_sqrt : 𝒣 (m : ℝ) ≤ (X : ℝ) := by
          rw [← 𝔆 (𝒤 X)]
          exact 𝒶 hXsq
        have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
        have hY_ub : (Y : ℝ) ≤ C * (m : ℝ) / (X : ℝ) := by
          rw [le_div_iff₀ hXpos]; linarith
        have hterm2 : (2 : ℝ) ^ P.card * (Y : ℝ) ≤ (m : ℝ) / 8 := by
          have hN0_bd : 8 * C * (2 : ℝ) ^ P.card ≤ 𝒣 (m : ℝ) := by
            have h1 : (8 * C * (2 : ℝ) ^ P.card) ^ 2 ≤ (N0 : ℝ) :=
              (𝕢 _).trans (𝓨.mpr (le_max_right 2 _))
            have h2 : (N0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_small
            rw [← 𝔆 (by positivity            : (0 : ℝ) ≤ 8 * C * (2 : ℝ) ^ P.card)]
            exact 𝒶 (h1.trans h2)
          calc (2 : ℝ) ^ P.card * (Y : ℝ)
              ≤ (2 : ℝ) ^ P.card * (C * (m : ℝ) / (X : ℝ)) :=
                mul_le_mul_of_nonneg_left hY_ub (by positivity)
            _ ≤ (2 : ℝ) ^ P.card * (C * (m : ℝ) / 𝒣 (m : ℝ)) := by
                gcongr
            _ = (C * (2 : ℝ) ^ P.card) * 𝒣 (m : ℝ) := by
                have hsq : (m : ℝ) = 𝒣 (m : ℝ) * 𝒣 (m : ℝ) := (𝓼 hm_pos.le).symm
                have hsqpos : 0 < 𝒣 (m : ℝ) := 𝕉.mpr hm_pos
                field_simp
                rw [𝕴 hm_pos.le]
            _ ≤ (𝒣 (m : ℝ) / 8) * 𝒣 (m : ℝ) := by
                have : C * (2 : ℝ) ^ P.card ≤ 𝒣 (m : ℝ) / 8 := by linarith
                exact mul_le_mul_of_nonneg_right this (𝒿 _)
            _ = (m : ℝ) / 8 := by
                have := 𝓼 hm_pos.le
                linarith
        calc (((𝒡 1 X).filter (fun x => ∀ p ∈ P, ¬ p ∣ x)).card : ℝ) * (Y : ℝ)
            ≤ ((X : ℝ) * ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) + (2 : ℝ) ^ P.card) * (Y : ℝ) :=
              mul_le_mul_of_nonneg_right (count_rough_le P hPprime X) (𝒤 Y)
          _ = ((X : ℝ) * (Y : ℝ)) * (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))) + (2 : ℝ) ^ P.card * (Y : ℝ) := by ring
          _ ≤ (C * (m : ℝ)) * (1 / (8 * C)) + (m : ℝ) / 8 := by
              refine add_le_add ?_ hterm2
              refine mul_le_mul hXY_ub hdP ?_ (by positivity)
              refine 𝖄 fun p hp => ?_
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hPprime p hp).two_le
              have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by positivity)]; linarith
              linarith
          _ = (m : ℝ) / 4 := by field_simp; ring
      rcases le_total B A with hBA | hAB_le
      · have himg : Good.image (fun u => (roughPart P (repA u), roughPart P (repB u))) ⊆
            ((𝒡 1 A).filter (fun a => ∀ p ∈ P, ¬ p ∣ a)) ×ˢ 𝒡 1 B := by
          intro p hp
          obtain ⟨u, hu, rfl⟩ := 𝒠.mp hp
          have hr := hrep_spec u (hU0U (𝒜.mp hu).1)
          have hrA_pos : 0 < roughPart P (repA u) := by
            have hmul := smoothPart_mul_roughPart P (by omega : 0 < repA u)
            by_contra h0; push Not at h0; have hz : roughPart P (repA u) = 0 := by omega
            rw [hz, mul_zero] at hmul; omega
          have hrB_pos : 0 < roughPart P (repB u) := by
            have hmul := smoothPart_mul_roughPart P (by omega : 0 < repB u)
            by_contra h0; push Not at h0; have hz : roughPart P (repB u) = 0 := by omega
            rw [hz, mul_zero] at hmul; omega
          exact 𝒞.mpr ⟨𝒜.mpr ⟨𝒰.mpr
            ⟨hrA_pos, (𝔾 _ _).trans hr.2.1⟩,
            fun q hq => roughPart_not_dvd P hPprime (by omega) hq⟩,
            𝒰.mpr ⟨hrB_pos, (𝔾 _ _).trans hr.2.2.2.1⟩⟩
        have hcard : Good.card ≤ ((𝒡 1 A).filter (fun a => ∀ p ∈ P, ¬ p ∣ a)).card * B := by
          calc Good.card
              = (Good.image (fun u => (roughPart P (repA u), roughPart P (repB u)))).card :=
                (𝒭 hrough_inj).symm
            _ ≤ (((𝒡 1 A).filter (fun a => ∀ p ∈ P, ¬ p ∣ a)) ×ˢ 𝒡 1 B).card := 𝒧 himg
            _ = ((𝒡 1 A).filter (fun a => ∀ p ∈ P, ¬ p ∣ a)).card * B := by simp
        have hcardR : (Good.card : ℝ) ≤
            (((𝒡 1 A).filter (fun a => ∀ p ∈ P, ¬ p ∣ a)).card          : ℝ) * (B : ℝ) := by
          exact_mod_cast hcard
        exact hcardR.trans (hbound_side A B hA1 hB1 hBA hAB hABge)
      · have himg : Good.image (fun u => (roughPart P (repA u), roughPart P (repB u))) ⊆
            𝒡 1 A ×ˢ ((𝒡 1 B).filter (fun b => ∀ p ∈ P, ¬ p ∣ b)) := by
          intro p hp
          obtain ⟨u, hu, rfl⟩ := 𝒠.mp hp
          have hr := hrep_spec u (hU0U (𝒜.mp hu).1)
          have hrA_pos : 0 < roughPart P (repA u) := by
            have hmul := smoothPart_mul_roughPart P (by omega : 0 < repA u)
            by_contra h0; push Not at h0; have hz : roughPart P (repA u) = 0 := by omega
            rw [hz, mul_zero] at hmul; omega
          have hrB_pos : 0 < roughPart P (repB u) := by
            have hmul := smoothPart_mul_roughPart P (by omega : 0 < repB u)
            by_contra h0; push Not at h0; have hz : roughPart P (repB u) = 0 := by omega
            rw [hz, mul_zero] at hmul; omega
          exact 𝒞.mpr ⟨𝒰.mpr ⟨hrA_pos, (𝔾 _ _).trans hr.2.1⟩,
            𝒜.mpr ⟨𝒰.mpr ⟨hrB_pos, (𝔾 _ _).trans hr.2.2.2.1⟩,
            fun q hq => roughPart_not_dvd P hPprime (by omega) hq⟩⟩
        have hcard : Good.card ≤ A * ((𝒡 1 B).filter (fun b => ∀ p ∈ P, ¬ p ∣ b)).card := by
          calc Good.card
              = (Good.image (fun u => (roughPart P (repA u), roughPart P (repB u)))).card :=
                (𝒭 hrough_inj).symm
            _ ≤ (𝒡 1 A ×ˢ ((𝒡 1 B).filter (fun b => ∀ p ∈ P, ¬ p ∣ b))).card := 𝒧 himg
            _ = A * ((𝒡 1 B).filter (fun b => ∀ p ∈ P, ¬ p ∣ b)).card := by simp
        have hcardR : (Good.card : ℝ) ≤
            (((𝒡 1 B).filter (fun b => ∀ p ∈ P, ¬ p ∣ b)).card          : ℝ) * (A : ℝ) := by
          have : (Good.card : ℝ) ≤ (A : ℝ) * (((𝒡 1 B).filter (fun b => ∀ p ∈ P, ¬ p ∣ b)).card : ℝ) := by
            exact_mod_cast hcard
          linarith
        exact hcardR.trans (hbound_side B A hB1 hA1 hAB_le (by linarith) (by linarith))
    have hcover : U0 ⊆ BadA ∪ BadB ∪ Good := by
      intro u hu
      simp only [𝓔, BadA, BadB, Good, 𝒜]
      by_cases h1 : S < smoothPart P (repA u)
      · exact Or.inl (Or.inl ⟨hu, h1⟩)
      · by_cases h2 : S < smoothPart P (repB u)
        · exact Or.inl (Or.inr ⟨hu, h2⟩)
        · exact Or.inr ⟨hu, not_lt.mp h1, not_lt.mp h2⟩
    have hc := (𝒧 hcover).trans ((𝕃 _ _).trans
      (Nat.add_le_add_right (𝕃 _ _) _))
    have hcR : (U0.card : ℝ) ≤ (BadA.card : ℝ) + (BadB.card : ℝ) + (Good.card : ℝ) := by
      exact_mod_cast hc
    linarith
  -- Construct a maximal matching in U with edge predicate max u v ≤ S^2 * gcd u v
  let E : ℕ → ℕ → Prop := fun u v => max u v ≤ S ^ 2 * Nat.gcd u v
  have hEsym : ∀ u v, E u v → E v u := by
    intro u v h; simp only [E, max_comm, 𝕸] at h ⊢; exact h
  obtain ⟨M, hMmem, hMdisj, hMindep⟩ := exists_maximal_matching U E hEsym
  let VM := M.biUnion (fun p => ({p.1, p.2} : Finset ℕ))
  have hU'_bound : ((U \ VM).card : ℝ) ≤ (m : ℝ) / 2 := by
    refine hindep_bound (U \ VM) 𝕻 fun u hu v hv huv => ?_
    exact not_le.mp (hMindep u hu v hv huv)
  have hVM_card : VM.card ≤ 2 * M.card := by
    calc VM.card ≤ ∑ p ∈ M, ({p.1, p.2} : Finset ℕ).card := 𝔝
      _ ≤ ∑ _p ∈ M, 2 := 𝒨 fun p _ => by
          calc ({p.1, p.2} : Finset ℕ).card ≤ 1 + ({p.2} : Finset ℕ).card := 𝔌 _ _
            _ = 2 := by simp
      _ = 2 * M.card := by simp [mul_comm]
  have hMcard : (m : ℝ) / 4 ≤ (M.card : ℝ) := by
    have h1 : m ≤ (U \ VM).card + VM.card := by
      have := 𝒧 (show U ⊆ (U \ VM) ∪ VM from fun x hx => by
        by_cases h : x ∈ VM
        · exact 𝓑 _ h
        · exact 𝓖 _ (𝔤.mpr ⟨hx, h⟩))
      exact this.trans (𝕃 _ _)
    have h1R : (m : ℝ) ≤ ((U \ VM).card : ℝ) + (VM.card : ℝ) := by exact_mod_cast h1
    have hVMR : (VM.card : ℝ) ≤ 2 * (M.card : ℝ) := by exact_mod_cast hVM_card
    linarith
  have hMsnd_inj : 𝓒 Prod.snd (M : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    by_contra hpq
    have hd := hMdisj p hp q hq hpq
    rw [𝔁] at hd
    exact hd (𝓡 (𝕨 p.2))
      (by rw [heq]; exact 𝓡 (𝕨 q.2))
  have hmatch := typeILoss_ge_of_matching hUpos (by positivity : (0 : ℝ) ≤ 1 / (2 * (m : ℝ)))
    M (fun p hp => ⟨(hMmem p hp).1, (hMmem p hp).2.1, (hMmem p hp).2.2.1⟩) hMsnd_inj
  have hsum_lb : (M.card : ℝ) * (1 / ((S : ℝ) ^ 2)) ≤ ∑ p ∈ M, (Nat.gcd p.1 p.2 : ℝ) / (p.2 : ℝ) := by
    calc (M.card : ℝ) * (1 / ((S : ℝ) ^ 2))
        = ∑ _p ∈ M, (1 / ((S : ℝ) ^ 2)) := by simp
      _ ≤ ∑ p ∈ M, (Nat.gcd p.1 p.2 : ℝ) / (p.2 : ℝ) := by
          refine 𝒨 fun p hp => ?_
          have hp' := hMmem p hp
          have hp2pos : (0 : ℝ) < p.2 := by exact_mod_cast hUpos p.2 hp'.2.1
          have hE : p.2 ≤ S ^ 2 * Nat.gcd p.1 p.2 := by
            have := hp'.2.2.2
            simp only [E] at this
            rwa [max_eq_right hp'.2.2.1.le] at this
          have hER : (p.2 : ℝ) ≤ (S : ℝ) ^ 2 * (Nat.gcd p.1 p.2 : ℝ) := by exact_mod_cast hE
          have hS2pos : (0 : ℝ) < (S : ℝ) ^ 2 := pow_pos (by exact_mod_cast hS1) 2
          rw [div_le_div_iff₀ hS2pos hp2pos]
          linarith
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS1
  have hlow : 1 / (4 * (S : ℝ) ^ 2) ≤ 2 * (1 / (2 * (m : ℝ))) * ∑ p ∈ M, (Nat.gcd p.1 p.2 : ℝ) / (p.2 : ℝ) := by
    calc 1 / (4 * (S : ℝ) ^ 2)
        = (1 / (m : ℝ)) * (((m : ℝ) / 4) * (1 / (S : ℝ) ^ 2)) := by field_simp [hm_pos.ne', hSpos.ne']
      _ ≤ (1 / (m : ℝ)) * ((M.card : ℝ) * (1 / (S : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMcard (by positivity)) (by positivity)
      _ ≤ (1 / (m : ℝ)) * ∑ p ∈ M, (Nat.gcd p.1 p.2 : ℝ) / (p.2 : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_lb (by positivity)
      _ = 2 * (1 / (2 * (m : ℝ))) * ∑ p ∈ M, (Nat.gcd p.1 p.2 : ℝ) / (p.2 : ℝ) := by
          field_simp [hm_pos.ne']
  exact (min_le_left _ _).trans (hlow.trans hmatch)

end LRMod1Box

/-!
Module 1c:
1. Elementary telescoping tail bound for ∑ n^{-(1+α)}
2. Shared p-adic defect counting (Green-Walker Prop 1.3 + Hu-Jing Prop 7.1)
3. Green-Walker GCD extremal bound (Theorem 1.1 / Hu-Jing Theorem 6.2) at q₀ = 9/4
4. Hu-Jing rational box extraction (Prop 7.1) and linear Type I loss (Theorem 7.2)
-/

namespace LRMod1GCD

open Finset BigOperators

section TailBound

lemma rpow_step_le_diff {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (-(1 + α)) ≤ (1 / α) * (((n - 1 : ℕ) : ℝ) ^ (-α) - (n : ℝ) ^ (-α)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hnm1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [𝔸 (by omega : 1 ≤ n)]; simp
  set t : ℝ := ((n - 1 : ℕ) : ℝ) / (n : ℝ) with ht_def
  have ht_pos : 0 < t := div_pos hnm1_pos hn_pos
  have hlog : 𝔄 t ≤ t - 1 := 𝕪 ht_pos
  have hexp : 1 + α * (1 - t) ≤ t ^ (-α) := by
    rw [ŀ ht_pos]
    have h1 : α * (1 - t) ≤ 𝔄 t * (-α) := by nlinarith
    have h2 := Ń (𝔄 t * (-α))
    linarith
  have h1mt : 1 - t = 1 / (n : ℝ) := by
    rw [ht_def, hnm1_eq]; field_simp; ring
  have htrpow : t ^ (-α) = ((n - 1 : ℕ) : ℝ) ^ (-α) / (n : ℝ) ^ (-α) := 𝕎 hnm1_pos.le hn_pos.le (-α)
  rw [h1mt, htrpow] at hexp
  have hnα_pos : 0 < (n : ℝ) ^ (-α) := 𝓌 hn_pos (-α)
  have hmul : α * (1 / (n : ℝ)) * (n : ℝ) ^ (-α) ≤
      (((n - 1 : ℕ) : ℝ) ^ (-α) / (n : ℝ) ^ (-α) - 1) * (n : ℝ) ^ (-α) := by
    refine mul_le_mul_of_nonneg_right ?_ hnα_pos.le
    linarith
  have hrhs : (((n - 1 : ℕ) : ℝ) ^ (-α) / (n : ℝ) ^ (-α) - 1) * (n : ℝ) ^ (-α) =
      ((n - 1 : ℕ) : ℝ) ^ (-α) - (n : ℝ) ^ (-α) := by
    field_simp
  have hlhs : (1 / (n : ℝ)) * (n : ℝ) ^ (-α) = (n : ℝ) ^ (-(1 + α)) := by
    rw [one_div, ← ľ, ← 𝓣 hn_pos]
    congr 1; ring
  rw [hrhs, mul_assoc, hlhs] at hmul
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hα]
  exact hmul

lemma sum_Ico_rpow_diff_le {α : ℝ} {M K : ℕ} (hMK : M ≤ K) :
    ∑ n ∈ 𝓋 M K, (((n - 1 : ℕ) : ℝ) ^ (-α) - (n : ℝ) ^ (-α)) ≤
      ((M - 1 : ℕ) : ℝ) ^ (-α) := by
  induction K, hMK using 𝖟 with
  | base =>
    simp only [Ĺ, 𝔓]
    exact 𝒥 (𝒤 _) _
  | succ k hMk ih =>
    have htele : ∑ n ∈ 𝓋 M (k + 1), (((n - 1 : ℕ) : ℝ) ^ (-α) - (n : ℝ) ^ (-α)) =
        ((M - 1 : ℕ) : ℝ) ^ (-α) - (k : ℝ) ^ (-α) := by
      clear ih
      induction k, hMk using 𝖟 with
      | base =>
        rw [Nat.Ico_succ_singleton, 𝕁]
      | succ j hMj ihj =>
        rw [ĝ (by omega : M ≤ j + 1), ihj]
        simp only [𝖘]
        ring
    rw [htele]
    have hnn : 0 ≤ (k : ℝ) ^ (-α) := 𝒥 (𝒤 k) _
    linarith

lemma rpow_tail_sum_le {α : ℝ} (hα : 0 < α) {M : ℕ} (hM : 2 ≤ M) (F : Finset ℕ)
    (hF : ∀ n ∈ F, M ≤ n) :
    ∑ n ∈ F, (n : ℝ) ^ (-(1 + α)) ≤ (1 / α) * ((M - 1 : ℕ) : ℝ) ^ (-α) := by
  let K : ℕ := max M (F.sup id + 1)
  have hsub : F ⊆ 𝓋 M K := by
    intro n hn
    rw [𝓏]
    have hle : n ≤ F.sup id := 𝓭 (f := id) hn
    exact ⟨hF n hn, lt_of_lt_of_le (Nat.lt_succ_of_le hle) (le_max_right _ _)⟩
  calc ∑ n ∈ F, (n : ℝ) ^ (-(1 + α))
      ≤ ∑ n ∈ 𝓋 M K, (n : ℝ) ^ (-(1 + α)) := 𝒪 hsub (fun _ _ _ => 𝒥 (𝒤 _) _)
    _ ≤ ∑ n ∈ 𝓋 M K, (1 / α) * (((n - 1 : ℕ) : ℝ) ^ (-α) - (n : ℝ) ^ (-α)) := 𝒨 fun n hn => rpow_step_le_diff hα (by rw [𝓏] at hn; omega)
    _ = (1 / α) * ∑ n ∈ 𝓋 M K, (((n - 1 : ℕ) : ℝ) ^ (-α) - (n : ℝ) ^ (-α)) := by
        rw [← 𝒻]
    _ ≤ (1 / α) * ((M - 1 : ℕ) : ℝ) ^ (-α) :=
        mul_le_mul_of_nonneg_left (sum_Ico_rpow_diff_le (le_max_left _ _)) (by positivity)

lemma exists_tail_threshold {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    ∃ p0 : ℕ, 2 ≤ p0 ∧ ∀ F : Finset ℕ, (∀ n ∈ F, p0 < n) →
      C * ∑ n ∈ F, (n : ℝ) ^ (-(1 + α)) ≤ 1 / 2 := by
  let p0 : ℕ := max 2 (𝖈 ((2 * C / α) ^ (1 / α)))
  refine ⟨p0, le_max_left _ _, fun F hF => ?_⟩
  have hM : 2 ≤ p0 + 1 := by omega
  have hsub : ∀ n ∈ F, p0 + 1 ≤ n := fun n hn => hF n hn
  have htail := rpow_tail_sum_le hα hM F hsub
  simp only [𝖘] at htail
  have hp0_ge : (2 * C / α) ^ (1 / α) ≤ (p0 : ℝ) :=
    (𝕢 _).trans (by exact_mod_cast le_max_right 2 _)
  have hp0_pos : (0 : ℝ) < p0 := by exact_mod_cast (by omega : 0 < p0)
  have hp0_rpow : 2 * C / α ≤ (p0 : ℝ) ^ α := by
    have h := 𝒸 (𝒥 (by positivity) _) hp0_ge hα.le
    rwa [← 𝒯 (by positivity), one_div_mul_cancel hα.ne', 𝒴] at h
  have hinv : (p0 : ℝ) ^ (-α) ≤ α / (2 * C) := by
    rw [𝓢 hp0_pos.le, inv_le_comm₀ (𝓌 hp0_pos α) (by positivity)]
    simpa [inv_div] using hp0_rpow
  calc C * ∑ n ∈ F, (n : ℝ) ^ (-(1 + α))
      ≤ C * ((1 / α) * (p0 : ℝ) ^ (-α)) := mul_le_mul_of_nonneg_left htail hC.le
    _ ≤ C * ((1 / α) * (α / (2 * C))) := by gcongr
    _ = 1 / 2 := by field_simp

end TailBound

section DefectCounting

def defPlus (N a : ℕ) : ℕ :=
  ∏ p ∈ a.primeFactors, if N.factorization p + 1 = a.factorization p then p else 1

def defMinus (N a : ℕ) : ℕ :=
  ∏ p ∈ N.primeFactors, if a.factorization p + 1 = N.factorization p then p else 1

def defect (N a : ℕ) : ℕ := defPlus N a * defMinus N a

lemma defPlus_pos (N a : ℕ) : 0 < defPlus N a := by
  refine 𝓴 fun p hp => ?_
  split_ifs
  · exact (𝒳 hp).pos
  · exact one_pos

lemma defMinus_pos (N a : ℕ) : 0 < defMinus N a := by
  refine 𝓴 fun p hp => ?_
  split_ifs
  · exact (𝒳 hp).pos
  · exact one_pos

lemma defect_pos (N a : ℕ) : 0 < defect N a := 𝓆 (defPlus_pos N a) (defMinus_pos N a)

lemma factorization_defPlus {N a p : ℕ} (hp : p.Prime) :
    (defPlus N a).factorization p = if N.factorization p + 1 = a.factorization p then 1 else 0 := by
  unfold defPlus
  have hne : ∀ q ∈ a.primeFactors, (if N.factorization q + 1 = a.factorization q then q else 1) ≠ 0 := by
    intro q hq
    split_ifs
    · exact (𝒳 hq).ne_zero
    · exact one_ne_zero
  rw [𝔺 hne, Finsupp.finsetSum_apply]
  have hterm : ∀ q ∈ a.primeFactors,
      (if N.factorization q + 1 = a.factorization q then q else 1).factorization p =
        if q = p ∧ N.factorization q + 1 = a.factorization q then 1 else 0 := by
    intro q hq
    have hqprime : q.Prime := 𝒳 hq
    by_cases hcond : N.factorization q + 1 = a.factorization q
    · rw [if_pos hcond, hqprime.factorization]
      by_cases hqp : q = p
      · subst hqp; simp [hcond]
      · simp [hqp, hcond, Finsupp.single_eq_of_ne (Ne.symm hqp)]
    · rw [if_neg hcond, Nat.factorization_one, Finsupp.zero_apply, if_neg (fun h => hcond h.2)]
  rw [𝒢 rfl hterm]
  by_cases hcond : N.factorization p + 1 = a.factorization p
  · have hp_mem : p ∈ a.primeFactors := by
      rw [← 𝓇, Finsupp.mem_support_iff]
      omega
    rw [if_pos hcond, 𝕂 p]
    · simp [hcond]
    · intro q _ hqp; simp [hqp]
    · intro h; exact absurd hp_mem h
  · rw [if_neg hcond]
    refine 𝓺 fun q _ => ?_
    by_cases hqp : q = p
    · subst hqp; simp [hcond]
    · simp [hqp]

lemma factorization_defMinus {N a p : ℕ} (hp : p.Prime) :
    (defMinus N a).factorization p = if a.factorization p + 1 = N.factorization p then 1 else 0 :=
  factorization_defPlus hp

lemma mul_defMinus_eq_mul_defPlus {N a : ℕ} (hN : 0 < N) (ha : 0 < a)
    (hval : ∀ p, p.Prime → ((a.factorization p : ℤ) - (N.factorization p : ℤ)).natAbs ≤ 1) :
    a * defMinus N a = N * defPlus N a := by
  have hlhs_ne : a * defMinus N a ≠ 0 := (𝓆 ha (defMinus_pos N a)).ne'
  have hrhs_ne : N * defPlus N a ≠ 0 := (𝓆 hN (defPlus_pos N a)).ne'
  rw [← 𝔏 hlhs_ne hrhs_ne]
  ext p
  by_cases hp : p.Prime
  · rw [𝓅 ha.ne' (defMinus_pos N a).ne', 𝓅 hN.ne' (defPlus_pos N a).ne',
        Finsupp.add_apply, Finsupp.add_apply,
        factorization_defMinus hp, factorization_defPlus hp]
    have hv := hval p hp
    split_ifs <;> omega
  · rw [𝒵 _ hp, 𝒵 _ hp]

lemma defect_mul_defect_mul_gcd_sq {N a b : ℕ} (_hN : 0 < N) (ha : 0 < a) (hb : 0 < b)
    (hval : ∀ p, p.Prime →
      ((a.factorization p : ℤ) - (N.factorization p : ℤ)).natAbs +
      ((b.factorization p : ℤ) - (N.factorization p : ℤ)).natAbs ≤ 1) :
    defect N a * defect N b * (Nat.gcd a b) ^ 2 = a * b := by
  have hgpos : 0 < Nat.gcd a b := 𝒲 b ha
  have hlhs_ne : defect N a * defect N b * (Nat.gcd a b) ^ 2 ≠ 0 :=
    (𝓆 (𝓆 (defect_pos N a) (defect_pos N b)) (pow_pos hgpos 2)).ne'
  have hrhs_ne : a * b ≠ 0 := (𝓆 ha hb).ne'
  rw [← 𝔏 hlhs_ne hrhs_ne]
  ext p
  by_cases hp : p.Prime
  · rw [𝓅 (𝓆 (defect_pos N a) (defect_pos N b)).ne' (pow_pos hgpos 2).ne', 𝓅 (defect_pos N a).ne' (defect_pos N b).ne']
    unfold defect
    rw [𝓅 (defPlus_pos N a).ne' (defMinus_pos N a).ne', 𝓅 (defPlus_pos N b).ne' (defMinus_pos N b).ne', 𝓗, 𝓦 ha.ne' hb.ne', 𝓅 ha.ne' hb.ne']
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.inf_apply]
    rw [factorization_defPlus hp, factorization_defMinus hp,
        factorization_defPlus hp, factorization_defMinus hp]
    have hv := hval p hp
    split_ifs <;> omega
  · rw [𝒵 _ hp, 𝒵 _ hp]

lemma count_defect_le {N : ℕ} (hN : 0 < N) {A T : ℝ} (hA : 0 < A) (hT : 0 ≤ T)
    (S : Finset ℕ)
    (hS : ∀ a ∈ S, 0 < a ∧ A ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * A ∧
      ∀ p, p.Prime → ((a.factorization p : ℤ) - (N.factorization p : ℤ)).natAbs ≤ 1) :
    ((S.filter (fun a => (defect N a : ℝ) ≤ T)).card : ℝ) ≤ 2 * T := by
  classical
  let Sf := S.filter (fun a => (defect N a : ℝ) ≤ T)
  let B1 : ℕ := 𝕳 (𝒣 (2 * A * T / (N : ℝ)))
  let B2 : ℕ := 𝕳 (𝒣 ((N : ℝ) * T / A))
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hinj : 𝓒 (fun a => (defPlus N a, defMinus N a)) (Sf : Set ℕ) := by
    intro a ha b hb heq
    have haS := hS a (𝒜.mp ha).1
    have hbS := hS b (𝒜.mp hb).1
    have h1 := mul_defMinus_eq_mul_defPlus hN haS.1 haS.2.2.2
    have h2 := mul_defMinus_eq_mul_defPlus hN hbS.1 hbS.2.2.2
    have hp : defPlus N a = defPlus N b := congrArg Prod.fst heq
    have hm : defMinus N a = defMinus N b := congrArg Prod.snd heq
    have hmul : a * defMinus N a = b * defMinus N a := by rw [h1, hp, ← h2, hm]
    exact 𝕭 (defMinus_pos N a) hmul
  have himg : Sf.image (fun a => (defPlus N a, defMinus N a)) ⊆ 𝒡 1 B1 ×ˢ 𝒡 1 B2 := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := 𝒠.mp hp
    have ha_f := 𝒜.mp ha
    have haS := hS a ha_f.1
    have hrel := mul_defMinus_eq_mul_defPlus hN haS.1 haS.2.2.2
    have hrelR : (a : ℝ) * (defMinus N a : ℝ) = (N : ℝ) * (defPlus N a : ℝ) := by exact_mod_cast hrel
    have hdefR : (defPlus N a : ℝ) * (defMinus N a : ℝ) = (defect N a : ℝ) := by
      unfold defect; push_cast; rfl
    have hplus_sq : (defPlus N a : ℝ) ^ 2 ≤ 2 * A * T / (N : ℝ) := by
      have h1 : (N : ℝ) * (defPlus N a : ℝ) ^ 2 = (a : ℝ) * (defect N a : ℝ) := by
        calc (N : ℝ) * (defPlus N a : ℝ) ^ 2
            = ((N : ℝ) * (defPlus N a : ℝ)) * (defPlus N a : ℝ) := by ring
          _ = ((a : ℝ) * (defMinus N a : ℝ)) * (defPlus N a : ℝ) := by rw [hrelR]
          _ = (a : ℝ) * ((defPlus N a : ℝ) * (defMinus N a : ℝ)) := by ring
          _ = (a : ℝ) * (defect N a : ℝ) := by rw [hdefR]
      rw [le_div_iff₀' hNposR, h1]
      exact mul_le_mul haS.2.2.1 ha_f.2 (𝒤 _) (by positivity)
    have hminus_sq : (defMinus N a : ℝ) ^ 2 ≤ (N : ℝ) * T / A := by
      have h1 : (a : ℝ) * (defMinus N a : ℝ) ^ 2 = (N : ℝ) * (defect N a : ℝ) := by
        calc (a : ℝ) * (defMinus N a : ℝ) ^ 2
            = ((a : ℝ) * (defMinus N a : ℝ)) * (defMinus N a : ℝ) := by ring
          _ = ((N : ℝ) * (defPlus N a : ℝ)) * (defMinus N a : ℝ) := by rw [hrelR]
          _ = (N : ℝ) * ((defPlus N a : ℝ) * (defMinus N a : ℝ)) := by ring
          _ = (N : ℝ) * (defect N a : ℝ) := by rw [hdefR]
      rw [le_div_iff₀' hA]
      have h2 : A * (defMinus N a : ℝ) ^ 2 ≤ (a : ℝ) * (defMinus N a : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right haS.2.1 (sq_nonneg _)
      have h3 : (N : ℝ) * (defect N a : ℝ) ≤ (N : ℝ) * T :=
        mul_le_mul_of_nonneg_left ha_f.2 hNposR.le
      linarith
    have hplus_le : defPlus N a ≤ B1 := by
      refine 𝕙 ?_
      rw [← 𝔆 (𝒤 (defPlus N a))]
      exact 𝒶 hplus_sq
    have hminus_le : defMinus N a ≤ B2 := by
      refine 𝕙 ?_
      rw [← 𝔆 (𝒤 (defMinus N a))]
      exact 𝒶 hminus_sq
    exact 𝒞.mpr ⟨𝒰.mpr ⟨defPlus_pos N a, hplus_le⟩,
      𝒰.mpr ⟨defMinus_pos N a, hminus_le⟩⟩
  have hcard : Sf.card ≤ B1 * B2 := by
    calc Sf.card = (Sf.image (fun a => (defPlus N a, defMinus N a))).card :=
          (𝒭 hinj).symm
      _ ≤ (𝒡 1 B1 ×ˢ 𝒡 1 B2).card := 𝒧 himg
      _ = B1 * B2 := by simp
  have hcardR : (Sf.card : ℝ) ≤ (B1 : ℝ) * (B2 : ℝ) := by exact_mod_cast hcard
  have hB1 : (B1 : ℝ) ≤ 𝒣 (2 * A * T / (N : ℝ)) := 𝔷 (𝒿 _)
  have hB2 : (B2 : ℝ) ≤ 𝒣 ((N : ℝ) * T / A) := 𝔷 (𝒿 _)
  have hprod : 𝒣 (2 * A * T / (N : ℝ)) * 𝒣 ((N : ℝ) * T / A) ≤ 2 * T := by
    rw [← 𝕊 (by positivity)]
    have heq : (2 * A * T / (N : ℝ)) * ((N : ℝ) * T / A) = 2 * T ^ 2 := by field_simp
    rw [heq]
    have h2le4 : 2 * T ^ 2 ≤ (2 * T) ^ 2 := by nlinarith
    calc 𝒣 (2 * T ^ 2) ≤ 𝒣 ((2 * T) ^ 2) := 𝒶 h2le4
      _ = 2 * T := 𝔆 (by positivity)
  exact hcardR.trans ((mul_le_mul hB1 hB2 (𝒤 B2) (𝒿 _)).trans hprod)

lemma exists_high_degree_subset {X Y : Finset ℕ} {E : Finset (ℕ × ℕ)}
    (hYne : Y.Nonempty) (hEsub : E ⊆ X ×ˢ Y) {ρ : ℝ} (hρ : 0 < ρ)
    (hEdens : (ρ / 2) * (X.card : ℝ) * (Y.card : ℝ) ≤ (E.card : ℝ)) :
    let Xhigh := X.filter (fun u => (ρ / 4) * (Y.card : ℝ) ≤ ((E.filter (fun e => e.1 = u)).card : ℝ))
    (ρ / 4) * (X.card : ℝ) ≤ (Xhigh.card : ℝ) := by
  classical
  intro Xhigh
  have hsum : (E.card : ℝ) = ∑ u ∈ X, ((E.filter (fun e => e.1 = u)).card : ℝ) := by
    have hN : E.card = ∑ u ∈ X, (E.filter (fun e => e.1 = u)).card := 𝒷 (f := Prod.fst) (s := E) (t := X)
        (fun e he => (𝒞.mp (hEsub he)).1)
    exact_mod_cast hN
  have hdeg_le : ∀ u ∈ X, ((E.filter (fun e => e.1 = u)).card : ℝ) ≤ (Y.card : ℝ) := by
    intro u _
    have h1 : (E.filter (fun e => e.1 = u)).card ≤ Y.card := by
      have himg : (E.filter (fun e => e.1 = u)).image Prod.snd ⊆ Y := by
        intro y hy
        obtain ⟨e, he, rfl⟩ := 𝒠.mp hy
        exact (𝒞.mp (hEsub (𝒜.mp he).1)).2
      have hinj : 𝓒 Prod.snd (E.filter (fun e => e.1 = u) : Set (ℕ × ℕ)) := by
        intro e1 he1 e2 he2 h
        have h1' := (𝒜.mp he1).2
        have h2' := (𝒜.mp he2).2
        ext <;> [exact h1'.trans h2'.symm; exact h]
      calc (E.filter (fun e => e.1 = u)).card
          = ((E.filter (fun e => e.1 = u)).image Prod.snd).card := (𝒭 hinj).symm
        _ ≤ Y.card := 𝒧 himg
    exact_mod_cast h1
  let Xlow := X.filter (fun u => ¬ ((ρ / 4) * (Y.card : ℝ) ≤ ((E.filter (fun e => e.1 = u)).card : ℝ)))
  have hsplit : ∑ u ∈ X, ((E.filter (fun e => e.1 = u)).card : ℝ) =
      ∑ u ∈ Xhigh, ((E.filter (fun e => e.1 = u)).card : ℝ) +
      ∑ u ∈ Xlow, ((E.filter (fun e => e.1 = u)).card : ℝ) :=
    (𝕄 X _ _).symm
  have hpart1 : ∑ u ∈ Xhigh, ((E.filter (fun e => e.1 = u)).card : ℝ) ≤ (Xhigh.card : ℝ) * (Y.card : ℝ) := by
    calc ∑ u ∈ Xhigh, ((E.filter (fun e => e.1 = u)).card : ℝ)
        ≤ ∑ _u ∈ Xhigh, (Y.card : ℝ) := 𝒨 fun u hu => hdeg_le u (𝒜.mp hu).1
      _ = (Xhigh.card : ℝ) * (Y.card : ℝ) := by simp
  have hpart2 : ∑ u ∈ Xlow, ((E.filter (fun e => e.1 = u)).card : ℝ) ≤
      (X.card : ℝ) * ((ρ / 4) * (Y.card : ℝ)) := by
    calc ∑ u ∈ Xlow, ((E.filter (fun e => e.1 = u)).card : ℝ)
        ≤ ∑ _u ∈ Xlow, ((ρ / 4) * (Y.card : ℝ)) := 𝒨 fun u hu => le_of_lt (not_le.mp (𝒜.mp hu).2)
      _ = (Xlow.card : ℝ) * ((ρ / 4) * (Y.card : ℝ)) := by simp
      _ ≤ (X.card : ℝ) * ((ρ / 4) * (Y.card : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast 𝒧 (𝒬 _ X)) (by positivity)
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hYne.card_pos
  have hineq : (ρ / 4) * (X.card : ℝ) * (Y.card : ℝ) ≤ (Xhigh.card : ℝ) * (Y.card : ℝ) := by linarith
  exact le_of_mul_le_mul_right hineq hYpos

end DefectCounting

section GreenWalkerGCD

def allPrimes (X Y : Finset ℕ) : Finset ℕ :=
  (X ∪ Y).biUnion Nat.primeFactors

def smlPrimes (p0 : ℕ) (X Y : Finset ℕ) : Finset ℕ :=
  (allPrimes X Y).filter (· ≤ p0)

lemma padic_slice_props {p : ℕ} (hp_prime : p.Prime)
    {A B D : ℝ} (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    {X Y : Finset ℕ} {E : Finset (ℕ × ℕ)}
    (_hEsub : E ⊆ X ×ˢ Y)
    (hX : ∀ x ∈ X, 0 < x ∧ A ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2 * A)
    (hY : ∀ y ∈ Y, 0 < y ∧ B ≤ (y : ℝ) ∧ (y : ℝ) ≤ 2 * B)
    (hE : ∀ e ∈ E, D ≤ (Nat.gcd e.1 e.2 : ℝ))
    (in_ jn_ : ℕ)
    (hEij : (E.filter (fun e => e.1 ∈ X.filter (fun x => x.factorization p = in_) ∧
      e.2 ∈ Y.filter (fun y => y.factorization p = jn_))).Nonempty) :
    let Xi := X.filter (fun x => x.factorization p = in_)
    let Yj := Y.filter (fun y => y.factorization p = jn_)
    let Eij := E.filter (fun e => e.1 ∈ Xi ∧ e.2 ∈ Yj)
    let Xbar := Xi.image (· / p ^ in_)
    let Ybar := Yj.image (· / p ^ jn_)
    let Ebar := Eij.image (fun e => (e.1 / p ^ in_, e.2 / p ^ jn_))
    Xbar.card = Xi.card ∧ Ybar.card = Yj.card ∧ Ebar.card = Eij.card ∧
    Xbar.Nonempty ∧ Ybar.Nonempty ∧ Ebar.Nonempty ∧ Ebar ⊆ Xbar ×ˢ Ybar ∧
    p ∉ allPrimes Xbar Ybar ∧ allPrimes Xbar Ybar ⊆ (allPrimes X Y).erase p ∧
    (∀ u ∈ Xbar, 0 < u ∧ A / (p : ℝ) ^ in_ ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * (A / (p : ℝ) ^ in_)) ∧
    (∀ v ∈ Ybar, 0 < v ∧ B / (p : ℝ) ^ jn_ ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * (B / (p : ℝ) ^ jn_)) ∧
    (∀ e ∈ Ebar, D / (p : ℝ) ^ min in_ jn_ ≤ (Nat.gcd e.1 e.2 : ℝ)) ∧
    ((D / (p : ℝ) ^ min in_ jn_) ^ 2 / ((A / (p : ℝ) ^ in_) * (B / (p : ℝ) ^ jn_)) =
      (D ^ 2 / (A * B)) * (p : ℝ) ^ ((in_ : ℤ) - (jn_ : ℤ)).natAbs) := by
  classical
  intro Xi Yj Eij Xbar Ybar Ebar
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hpi_pos : 0 < p ^ in_ := pow_pos hp_prime.pos in_
  have hpj_pos : 0 < p ^ jn_ := pow_pos hp_prime.pos jn_
  have hpi_dvd : ∀ x ∈ Xi, p ^ in_ ∣ x := fun x hx => by
    rw [← (𝒜.mp hx).2]; exact 𝓶 x p
  have hpj_dvd : ∀ y ∈ Yj, p ^ jn_ ∣ y := fun y hy => by
    rw [← (𝒜.mp hy).2]; exact 𝓶 y p
  have hXbar_card : Xbar.card = Xi.card := by
    refine 𝒭 fun x1 hx1 x2 hx2 h => ?_
    calc x1 = p ^ in_ * (x1 / p ^ in_) := (𝒦 (hpi_dvd x1 hx1)).symm
      _ = p ^ in_ * (x2 / p ^ in_) := by rw [h]
      _ = x2 := 𝒦 (hpi_dvd x2 hx2)
  have hYbar_card : Ybar.card = Yj.card := by
    refine 𝒭 fun y1 hy1 y2 hy2 h => ?_
    calc y1 = p ^ jn_ * (y1 / p ^ jn_) := (𝒦 (hpj_dvd y1 hy1)).symm
      _ = p ^ jn_ * (y2 / p ^ jn_) := by rw [h]
      _ = y2 := 𝒦 (hpj_dvd y2 hy2)
  have hEbar_card : Ebar.card = Eij.card := by
    refine 𝒭 fun e1 he1 e2 he2 h => ?_
    have he1' := 𝒜.mp he1
    have he2' := 𝒜.mp he2
    have h1 : e1.1 / p ^ in_ = e2.1 / p ^ in_ := congrArg Prod.fst h
    have h2 : e1.2 / p ^ jn_ = e2.2 / p ^ jn_ := congrArg Prod.snd h
    ext
    · calc e1.1 = p ^ in_ * (e1.1 / p ^ in_) := (𝒦 (hpi_dvd _ he1'.2.1)).symm
        _ = p ^ in_ * (e2.1 / p ^ in_) := by rw [h1]
        _ = e2.1 := 𝒦 (hpi_dvd _ he2'.2.1)
    · calc e1.2 = p ^ jn_ * (e1.2 / p ^ jn_) := (𝒦 (hpj_dvd _ he1'.2.2)).symm
        _ = p ^ jn_ * (e2.2 / p ^ jn_) := by rw [h2]
        _ = e2.2 := 𝒦 (hpj_dvd _ he2'.2.2)
  have hp_not_all : p ∉ allPrimes Xbar Ybar := by
    intro hmem
    obtain ⟨u, hu, hpu⟩ := 𝒩.mp hmem
    have hpdvd : p ∣ u := (𝓊.mp hpu).2.1
    rcases 𝓔.mp hu with huX | huY
    · obtain ⟨x, hx, rfl⟩ := 𝒠.mp huX
      have hx' := 𝒜.mp hx
      have hxpos := (hX x hx'.1).1
      have hsucc : p ^ (in_ + 1) ∣ x := by
        rw [pow_succ, ← 𝒦 (hpi_dvd x hx)]
        exact mul_dvd_mul_left (p ^ in_) hpdvd
      have := (hp_prime.pow_dvd_iff_le_factorization hxpos.ne').mp hsucc
      omega
    · obtain ⟨y, hy, rfl⟩ := 𝒠.mp huY
      have hy' := 𝒜.mp hy
      have hypos := (hY y hy'.1).1
      have hsucc : p ^ (jn_ + 1) ∣ y := by
        rw [pow_succ, ← 𝒦 (hpj_dvd y hy)]
        exact mul_dvd_mul_left (p ^ jn_) hpdvd
      have := (hp_prime.pow_dvd_iff_le_factorization hypos.ne').mp hsucc
      omega
  have hall_sub : allPrimes Xbar Ybar ⊆ (allPrimes X Y).erase p := by
    intro q hq
    have hqne : q ≠ p := fun heq => hp_not_all (heq ▸ hq)
    refine 𝒺.mpr ⟨hqne, ?_⟩
    obtain ⟨u, hu, hqu⟩ := 𝒩.mp hq
    have hq' := 𝓊.mp hqu
    rcases 𝓔.mp hu with huX | huY
    · obtain ⟨x, hx, rfl⟩ := 𝒠.mp huX
      have hxX := (𝒜.mp hx).1
      exact 𝒩.mpr ⟨x, 𝓖 Y hxX,
        𝓊.mpr ⟨hq'.1, hq'.2.1.trans (𝔋 (hpi_dvd x hx)), (hX x hxX).1.ne'⟩⟩
    · obtain ⟨y, hy, rfl⟩ := 𝒠.mp huY
      have hyY := (𝒜.mp hy).1
      exact 𝒩.mpr ⟨y, 𝓑 X hyY,
        𝓊.mpr ⟨hq'.1, hq'.2.1.trans (𝔋 (hpj_dvd y hy)), (hY y hyY).1.ne'⟩⟩
  have hEbar_ne : Ebar.Nonempty := hEij.image _
  have hXbar_ne : Xbar.Nonempty := by
    obtain ⟨e, he⟩ := hEij
    exact ⟨e.1 / p ^ in_, 𝓐 _ (𝒜.mp he).2.1⟩
  have hYbar_ne : Ybar.Nonempty := by
    obtain ⟨e, he⟩ := hEij
    exact ⟨e.2 / p ^ jn_, 𝓐 _ (𝒜.mp he).2.2⟩
  have hEbar_sub : Ebar ⊆ Xbar ×ˢ Ybar := by
    intro e he
    obtain ⟨e0, he0, rfl⟩ := 𝒠.mp he
    have he0' := 𝒜.mp he0
    exact 𝒞.mpr ⟨𝓐 _ he0'.2.1, 𝓐 _ he0'.2.2⟩
  have hXbar_bd : ∀ u ∈ Xbar, 0 < u ∧ A / (p : ℝ) ^ in_ ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * (A / (p : ℝ) ^ in_) := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := 𝒠.mp hu
    have hxX := hX x (𝒜.mp hx).1
    have hdvd := hpi_dvd x hx
    have hcast : ((x / p ^ in_ : ℕ) : ℝ) = (x : ℝ) / (p : ℝ) ^ in_ := by
      rw [𝕛 hdvd (by positivity)]; push_cast; rfl
    refine ⟨𝓸 (𝓄 hxX.1 hdvd) hpi_pos, ?_, ?_⟩
    · rw [hcast]; exact div_le_div_of_nonneg_right hxX.2.1 (by positivity)
    · rw [hcast, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hxX.2.2 (by positivity)
  have hYbar_bd : ∀ v ∈ Ybar, 0 < v ∧ B / (p : ℝ) ^ jn_ ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * (B / (p : ℝ) ^ jn_) := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := 𝒠.mp hv
    have hyY := hY y (𝒜.mp hy).1
    have hdvd := hpj_dvd y hy
    have hcast : ((y / p ^ jn_ : ℕ) : ℝ) = (y : ℝ) / (p : ℝ) ^ jn_ := by
      rw [𝕛 hdvd (by positivity)]; push_cast; rfl
    refine ⟨𝓸 (𝓄 hyY.1 hdvd) hpj_pos, ?_, ?_⟩
    · rw [hcast]; exact div_le_div_of_nonneg_right hyY.2.1 (by positivity)
    · rw [hcast, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hyY.2.2 (by positivity)
  have hEbar_gcd : ∀ e ∈ Ebar, D / (p : ℝ) ^ min in_ jn_ ≤ (Nat.gcd e.1 e.2 : ℝ) := by
    intro e he
    obtain ⟨e0, he0, rfl⟩ := 𝒠.mp he
    have he0' := 𝒜.mp he0
    have hxpos := (hX e0.1 (𝒜.mp he0'.2.1).1).1
    have hypos := (hY e0.2 (𝒜.mp he0'.2.2).1).1
    have hgcd_eq : Nat.gcd (e0.1 / p ^ in_) (e0.2 / p ^ jn_) * p ^ min in_ jn_ = Nat.gcd e0.1 e0.2 := by
      have h1ne : (e0.1 / p ^ in_) ≠ 0 := (𝓸 (𝓄 hxpos (hpi_dvd _ he0'.2.1)) hpi_pos).ne'
      have h2ne : (e0.2 / p ^ jn_) ≠ 0 := (𝓸 (𝓄 hypos (hpj_dvd _ he0'.2.2)) hpj_pos).ne'
      have hlhs : Nat.gcd (e0.1 / p ^ in_) (e0.2 / p ^ jn_) * p ^ min in_ jn_ ≠ 0 :=
        (𝓆 (𝒲 _ (𝓮 h1ne)) (pow_pos hp_prime.pos _)).ne'
      have hrhs : Nat.gcd e0.1 e0.2 ≠ 0 := (𝒲 _ hxpos).ne'
      rw [← 𝔏 hlhs hrhs]
      ext q
      by_cases hq : q.Prime
      · rw [𝓅 (𝒲 _ (𝓮 h1ne)).ne'
            (pow_pos hp_prime.pos _).ne', 𝓦 h1ne h2ne, 𝓦 hxpos.ne' hypos.ne', 𝓗, Finsupp.add_apply, Finsupp.inf_apply, Finsupp.inf_apply,
            Finsupp.smul_apply, smul_eq_mul, 𝓾 (hpi_dvd _ he0'.2.1), 𝓾 (hpj_dvd _ he0'.2.2),
            Finsupp.tsub_apply, Finsupp.tsub_apply, 𝓗, 𝓗,
            Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
        by_cases hqp : q = p
        · subst hqp
          have hfx := (𝒜.mp he0'.2.1).2
          have hfy := (𝒜.mp he0'.2.2).2
          rw [hq.factorization_self, hfx, hfy]; simp
        · rw [hp_prime.factorization, Finsupp.single_eq_of_ne hqp]; simp
      · rw [𝒵 _ hq, 𝒵 _ hq]
    have hgcdR : (Nat.gcd (e0.1 / p ^ in_) (e0.2 / p ^ jn_) : ℝ) * (p : ℝ) ^ min in_ jn_ =
        (Nat.gcd e0.1 e0.2 : ℝ) := by exact_mod_cast hgcd_eq
    rw [div_le_iff₀ (pow_pos hp_pos _), hgcdR]
    exact hE e0 he0'.1
  have hratio : (D / (p : ℝ) ^ min in_ jn_) ^ 2 / ((A / (p : ℝ) ^ in_) * (B / (p : ℝ) ^ jn_)) =
      (D ^ 2 / (A * B)) * (p : ℝ) ^ ((in_ : ℤ) - (jn_ : ℤ)).natAbs := by
    have hexp : in_ + jn_ = 2 * min in_ jn_ + ((in_ : ℤ) - (jn_ : ℤ)).natAbs := by omega
    have hpow : (p : ℝ) ^ in_ * (p : ℝ) ^ jn_ =
        ((p : ℝ) ^ min in_ jn_) ^ 2 * (p : ℝ) ^ ((in_ : ℤ) - (jn_ : ℤ)).natAbs := by
      rw [← pow_add, ← pow_mul, mul_comm (min in_ jn_) 2, ← pow_add, hexp]
    have hDne := hD.ne'
    have hAne := hA.ne'
    have hBne := hB.ne'
    have hpne := hp_pos.ne'
    field_simp
    exact hpow
  exact ⟨hXbar_card, hYbar_card, hEbar_card, hXbar_ne, hYbar_ne, hEbar_ne, hEbar_sub,
    hp_not_all, hall_sub, hXbar_bd, hYbar_bd, hEbar_gcd, hratio⟩

private lemma gw_slice_algebra {ρ α β μ p_real Kbase Knew Kstep : ℝ} {d : ℕ}
    (hρ : 0 < ρ) (hα : 0 < α) (hβ : 0 < β) (hμ : 0 < μ) (hp : 0 < p_real)
    (hKbase : 0 < Kbase) (hKstep : 0 < Kstep)
    (hpow : Knew * Kstep ≤ Kbase)
    {M : ℝ} (hMbad : Kbase < ρ ^ (9 / 4 : ℝ) * M)
    (hih : (ρ * (μ / (α * β))) ^ (9 / 4 : ℝ) * (M * (α * β)) * p_real ^ d ≤ Knew) :
    μ ≤ Kstep ^ (-(4 / 9 : ℝ)) * (p_real ^ (-(4 / 9 : ℝ))) ^ d * (α * β) ^ (1 - 1 / (9 / 4 : ℝ)) := by
  have hlhs_eq : (ρ * (μ / (α * β))) ^ (9 / 4 : ℝ) * (M * (α * β)) * p_real ^ d =
      (ρ ^ (9 / 4 : ℝ) * M) * (μ ^ (9 / 4 : ℝ) * (α * β) ^ (-(5 / 4 : ℝ)) * p_real ^ d) := by
    rw [𝓎 hρ.le (by positivity), 𝕎 hμ.le (by positivity)]
    have hcomb : (α * β) / (α * β) ^ (9 / 4 : ℝ) = (α * β) ^ (-(5 / 4 : ℝ)) := by
      calc (α * β) / (α * β) ^ (9 / 4 : ℝ)
          = (α * β) ^ (1 : ℝ) / (α * β) ^ (9 / 4 : ℝ) := by rw [𝒴]
        _ = (α * β) ^ ((1 : ℝ) - 9 / 4) := (𝕌 (mul_pos hα hβ) _ _).symm
        _ = (α * β) ^ (-(5 / 4 : ℝ)) := by norm_num
    have hstep : (μ ^ (9 / 4 : ℝ) / (α * β) ^ (9 / 4 : ℝ)) * (α * β) =
        μ ^ (9 / 4 : ℝ) * (α * β) ^ (-(5 / 4 : ℝ)) := by rw [← hcomb]; ring
    calc ρ ^ (9 / 4 : ℝ) * (μ ^ (9 / 4 : ℝ) / (α * β) ^ (9 / 4 : ℝ)) * (M * (α * β)) * p_real ^ d
        = (ρ ^ (9 / 4 : ℝ) * M) * (((μ ^ (9 / 4 : ℝ) / (α * β) ^ (9 / 4 : ℝ)) * (α * β)) * p_real ^ d) := by ring
      _ = _ := by rw [hstep]
  rw [hlhs_eq] at hih
  have hprod_le1 : μ ^ (9 / 4 : ℝ) * (α * β) ^ (-(5 / 4 : ℝ)) * p_real ^ d * Kstep ≤ 1 := by
    have h1 : Kbase * (μ ^ (9 / 4 : ℝ) * (α * β) ^ (-(5 / 4 : ℝ)) * p_real ^ d) ≤ Knew :=
      (mul_le_mul_of_nonneg_right hMbad.le (by positivity)).trans hih
    have h2 : Kbase * (μ ^ (9 / 4 : ℝ) * (α * β) ^ (-(5 / 4 : ℝ)) * p_real ^ d * Kstep) ≤ Kbase * 1 := by
      calc _ = (Kbase * (μ ^ (9 / 4 : ℝ) * (α * β) ^ (-(5 / 4 : ℝ)) * p_real ^ d)) * Kstep := by ring
        _ ≤ Knew * Kstep := mul_le_mul_of_nonneg_right h1 hKstep.le
        _ ≤ Kbase := hpow
        _ = Kbase * 1 := by ring
    exact le_of_mul_le_mul_left h2 hKbase
  have hμpow : μ ^ (9 / 4 : ℝ) ≤ Kstep⁻¹ * (p_real ^ d)⁻¹ * (α * β) ^ (5 / 4 : ℝ) := by
    have hneg : (α * β) ^ (-(5 / 4 : ℝ)) = ((α * β) ^ (5 / 4 : ℝ))⁻¹ := 𝓢 (mul_pos hα hβ).le _
    rw [hneg] at hprod_le1
    have hαβ_pos : 0 < (α * β) ^ (5 / 4 : ℝ) := 𝓌 (mul_pos hα hβ) _
    have hfac_pos : 0 < p_real ^ d * Kstep := mul_pos (pow_pos hp d) hKstep
    have hmul : μ ^ (9 / 4 : ℝ) * (p_real ^ d * Kstep) ≤ (α * β) ^ (5 / 4 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hprod_le1 hαβ_pos.le
      have heq : μ ^ (9 / 4 : ℝ) * ((α * β) ^ (5 / 4 : ℝ))⁻¹ * p_real ^ d * Kstep * (α * β) ^ (5 / 4 : ℝ) =
          μ ^ (9 / 4 : ℝ) * (p_real ^ d * Kstep) := by field_simp
      linarith
    calc μ ^ (9 / 4 : ℝ)
        ≤ (α * β) ^ (5 / 4 : ℝ) / (p_real ^ d * Kstep) := (le_div_iff₀ hfac_pos).mpr hmul
      _ = Kstep⁻¹ * (p_real ^ d)⁻¹ * (α * β) ^ (5 / 4 : ℝ) := by rw [div_eq_mul_inv, mul_inv]; ring
  have h49 := 𝒸 (𝒥 hμ.le _) hμpow (by norm_num                                : (0 : ℝ) ≤ 4 / 9)
  rw [← 𝒯 hμ.le, show (9 / 4             : ℝ) * (4 / 9) = 1 by norm_num, 𝒴] at h49
  rw [𝓎 (by positivity) (by positivity), 𝓎 (by positivity) (by positivity)] at h49
  have h1 : (Kstep⁻¹) ^ (4 / 9 : ℝ) = Kstep ^ (-(4 / 9 : ℝ)) := by
    rw [𝔲 hKstep.le, 𝓢 hKstep.le]
  have h2 : ((p_real ^ d)⁻¹) ^ (4 / 9 : ℝ) = (p_real ^ (-(4 / 9 : ℝ))) ^ d := by
    rw [𝔲 (pow_nonneg hp.le d), ← 𝓢 (pow_nonneg hp.le d),
        ← 𝓂 p_real, ← 𝒯 hp.le, ← 𝓂 (p_real ^ _),
        ← 𝒯 hp.le]
    congr 1; ring
  have h3 : ((α * β) ^ (5 / 4 : ℝ)) ^ (4 / 9 : ℝ) = (α * β) ^ (1 - 1 / (9 / 4 : ℝ)) := by
    rw [← 𝒯 (mul_pos hα hβ).le]
    congr 1; norm_num
  rwa [h1, h2, h3] at h49

set_option maxHeartbeats 800000 in
/-- Green-Walker Theorem 1.1 / Hu-Jing Theorem 6.2 at q₀ = 9/4 (taking concentration as input). -/
theorem gw_gcd_9_4
    (hConc : ∀ {Q : ℝ}, 2 < Q → Q < 3 → ∃ C_Q > 0,
      ∀ (S : Finset ℤ) (α β : ℤ → ℝ) (μ : ℤ × ℤ → ℝ),
        (∀ i ∈ S, 0 ≤ α i) → (∀ j ∈ S, 0 ≤ β j) →
        (∑ i ∈ S, α i = 1) → (∑ j ∈ S, β j = 1) →
        (∀ p ∈ S ×ˢ S, 0 ≤ μ p) → (∑ p ∈ S ×ˢ S, μ p = 1) →
        ∀ {c lam : ℝ}, 0 < c → c ≤ 1 → 0 < lam → lam ≤ 4 / 5 →
        (∀ i ∈ S, ∀ j ∈ S, μ (i, j) ≤ c * lam ^ (i - j).natAbs * (α i * β j) ^ (1 - 1 / Q)) →
        (1 / 9 : ℝ) ≤ c ∧
        ∃ k ∈ S, ∑ p ∈ (S ×ˢ S).filter (fun p => 2 ≤ (p.1 - k).natAbs + (p.2 - k).natAbs), μ p ≤
          C_Q * lam ^ (2 * Q - 2)) :
    ∃ K0 : ℝ, 1 ≤ K0 ∧
      ∀ (A B D : ℝ), 0 < A → 0 < B → 0 < D →
      ∀ (X Y : Finset ℕ) (E : Finset (ℕ × ℕ)),
        X.Nonempty → Y.Nonempty → E.Nonempty → E ⊆ X ×ˢ Y →
        (∀ x ∈ X, 0 < x ∧ A ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2 * A) →
        (∀ y ∈ Y, 0 < y ∧ B ≤ (y : ℝ) ∧ (y : ℝ) ≤ 2 * B) →
        (∀ e ∈ E, D ≤ (Nat.gcd e.1 e.2 : ℝ)) →
        let ρ : ℝ := (E.card : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))
        ρ ^ (9 / 4 : ℝ) * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) ≤ K0 := by
  classical
  obtain ⟨C0, hC0_pos, hC0⟩ := hConc (Q := (9 / 4 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨p0, hp0_ge2, hp0_tail⟩ := exists_tail_threshold hC0_pos (α := (1 / 9 : ℝ)) (by norm_num)
  -- Core inductive claim with factor 2000 ^ (1 + #smlPrimes p0 X Y)
  have hcore : ∀ n : ℕ, ∀ (A B D : ℝ), 0 < A → 0 < B → 0 < D →
      ∀ (X Y : Finset ℕ) (E : Finset (ℕ × ℕ)),
        (allPrimes X Y).card = n →
        X.Nonempty → Y.Nonempty → E.Nonempty → E ⊆ X ×ˢ Y →
        (∀ x ∈ X, 0 < x ∧ A ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2 * A) →
        (∀ y ∈ Y, 0 < y ∧ B ≤ (y : ℝ) ∧ (y : ℝ) ≤ 2 * B) →
        (∀ e ∈ E, D ≤ (Nat.gcd e.1 e.2 : ℝ)) →
        ((E.card : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))) ^ (9 / 4 : ℝ) *
          (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) ≤
          (2000 : ℝ) ^ (1 + (smlPrimes p0 X Y).card) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A B D hA hB hD X Y E hcard hXne hYne hEne hEsub hX hY hE
      set ρ : ℝ := (E.card : ℝ) / ((X.card : ℝ) * (Y.card : ℝ)) with hρ_def
      have hXpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hXne.card_pos
      have hYpos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hYne.card_pos
      have hEpos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hEne.card_pos
      have hρpos : 0 < ρ := div_pos hEpos (mul_pos hXpos hYpos)
      have hρle1 : ρ ≤ 1 := by
        rw [hρ_def, div_le_one (mul_pos hXpos hYpos)]
        have : E.card ≤ X.card * Y.card := by
          simpa using 𝒧 hEsub
        exact_mod_cast this
      by_contra hbad
      push Not at hbad
      -- Step 1: For every prime p ∈ allPrimes X Y, apply IH on slices to get concentration
      have hlocal : ∀ p ∈ allPrimes X Y,
          p0 < p ∧ ∃ kp : ℕ,
            (((E.filter (fun e => ¬ (((e.1.factorization p : ℤ) - (kp : ℤ)).natAbs +
              ((e.2.factorization p : ℤ) - (kp : ℤ)).natAbs ≤ 1))).card : ℝ) ≤
              C0 * (p : ℝ) ^ (-(1 + 1 / 9 : ℝ)) * (E.card : ℝ)) := by
        intro p hp_all
        have hp_prime : p.Prime := by
          obtain ⟨u, _, hu⟩ := 𝒩.mp hp_all
          exact 𝒳 hu
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        let maxE : ℕ := (X ∪ Y).sup (fun u => u.factorization p)
        let S : Finset ℤ := (𝒝 (maxE + 1)).image (fun i : ℕ => (i : ℤ))
        let Xi : ℤ → Finset ℕ := fun i => X.filter (fun x => (x.factorization p : ℤ) = i)
        let Yj : ℤ → Finset ℕ := fun j => Y.filter (fun y => (y.factorization p : ℤ) = j)
        let Eij : ℤ → ℤ → Finset (ℕ × ℕ) := fun i j => E.filter (fun e => e.1 ∈ Xi i ∧ e.2 ∈ Yj j)
        let α : ℤ → ℝ := fun i => ((Xi i).card : ℝ) / (X.card : ℝ)
        let β : ℤ → ℝ := fun j => ((Yj j).card : ℝ) / (Y.card : ℝ)
        let μ : ℤ × ℤ → ℝ := fun q => ((Eij q.1 q.2).card : ℝ) / (E.card : ℝ)
        have hα0 : ∀ i ∈ S, 0 ≤ α i := fun i _ => by positivity
        have hβ0 : ∀ j ∈ S, 0 ≤ β j := fun j _ => by positivity
        have hμ0 : ∀ q ∈ S ×ˢ S, 0 ≤ μ q := fun q _ => by positivity
        have hX_maps : ∀ x ∈ X, (x.factorization p : ℤ) ∈ S := fun x hx => by
          refine 𝒠.mpr ⟨x.factorization p, 𝒹.mpr ?_, rfl⟩
          have hle : x.factorization p ≤ maxE := 𝓭 (f := fun u => u.factorization p) (𝓖 Y hx)
          omega
        have hY_maps : ∀ y ∈ Y, (y.factorization p : ℤ) ∈ S := fun y hy => by
          refine 𝒠.mpr ⟨y.factorization p, 𝒹.mpr ?_, rfl⟩
          have hle : y.factorization p ≤ maxE := 𝓭 (f := fun u => u.factorization p) (𝓑 X hy)
          omega
        have hα1 : ∑ i ∈ S, α i = 1 := by
          simp only [α, ← 𝓯]
          rw [div_eq_one_iff_eq hXpos.ne']
          have hN : ∑ i ∈ S, (Xi i).card = X.card :=
            (𝒷
              (f := fun x : ℕ => (x.factorization p : ℤ)) (s := X) (t := S)
              (fun x hx => hX_maps x hx)).symm
          exact_mod_cast hN
        have hβ1 : ∑ j ∈ S, β j = 1 := by
          simp only [β, ← 𝓯]
          rw [div_eq_one_iff_eq hYpos.ne']
          have hN : ∑ j ∈ S, (Yj j).card = Y.card :=
            (𝒷
              (f := fun y : ℕ => (y.factorization p : ℤ)) (s := Y) (t := S)
              (fun y hy => hY_maps y hy)).symm
          exact_mod_cast hN
        have hμ1 : ∑ q ∈ S ×ˢ S, μ q = 1 := by
          simp only [μ, ← 𝓯]
          rw [div_eq_one_iff_eq hEpos.ne']
          have hE_maps : ∀ e ∈ E, ((e.1.factorization p : ℤ), (e.2.factorization p : ℤ)) ∈ S ×ˢ S := fun e he =>
            𝒞.mpr ⟨hX_maps e.1 (𝒞.mp (hEsub he)).1,
              hY_maps e.2 (𝒞.mp (hEsub he)).2⟩
          have hN : ∑ q ∈ S ×ˢ S, (Eij q.1 q.2).card = E.card := by
            have h1 := (𝒷
              (f := fun e : ℕ × ℕ => ((e.1.factorization p : ℤ), (e.2.factorization p : ℤ)))
              (s := E) (t := S ×ˢ S) (fun e he => hE_maps e he)).symm
            rw [← h1]
            refine 𝒢 rfl fun q _ => ?_
            congr 1; ext e
            simp only [Eij, Xi, Yj, 𝒜, Prod.ext_iff]
            constructor
            · rintro ⟨he, ⟨_, h1'⟩, ⟨_, h2'⟩⟩; exact ⟨he, h1', h2'⟩
            · rintro ⟨he, h1', h2'⟩
              have hmem := 𝒞.mp (hEsub he)
              exact ⟨he, ⟨hmem.1, h1'⟩, ⟨hmem.2, h2'⟩⟩
          exact_mod_cast hN
        set c_p : ℝ := if p ≤ p0 then (2000 : ℝ) ^ (-(4 / 9 : ℝ)) else 1 with hcp_def
        have hcp0 : 0 < c_p := by dsimp [c_p]; split_ifs <;> positivity
        have hcp1 : c_p ≤ 1 := by
          dsimp [c_p]; split_ifs
          · exact 𝕇 (by norm_num) (by norm_num)
          · exact le_rfl
        set lam : ℝ := (p : ℝ) ^ (-(4 / 9 : ℝ)) with hlam_def
        have hlam0 : 0 < lam := 𝓌 hp_pos _
        have hlam1 : lam ≤ 4 / 5 := by
          have h1 : lam ≤ (2 : ℝ) ^ (-(4 / 9 : ℝ)) := 𝕦 (by norm_num) hp2 (by norm_num)
          have h2 : (2 : ℝ) ^ (-(4 / 9 : ℝ)) ≤ 4 / 5 := by
            rw [𝓢 (by norm_num), inv_le_comm₀ (by positivity) (by norm_num)]
            have hpow : ((5 / 4 : ℝ) ^ (9 : ℕ)) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
            have h9 : ((5 / 4 : ℝ) ^ (9 : ℝ)) ≤ ((2 : ℝ) ^ (4 / 9 : ℝ)) ^ (9 : ℝ) := by
              rw [← 𝒯 (by norm_num), show (4 / 9             : ℝ) * 9 = 4 by norm_num]
              exact_mod_cast hpow
            have hroot := 𝒸 (by positivity) h9 (by norm_num                 : (0 : ℝ) ≤ 1 / 9)
            rw [← 𝒯 (by norm_num), ← 𝒯 (by positivity),
              show (9 : ℝ) * (1 / 9) = 1 by norm_num, 𝒴, 𝒴] at hroot
            calc ((4 / 5 : ℝ))⁻¹ = 5 / 4 := by norm_num
              _ ≤ (2 : ℝ) ^ (4 / 9 : ℝ) := hroot
          exact h1.trans h2
        -- Key slice inequality μ(i, j) ≤ c_p * lam^|i-j| * (α_i β_j)^(5/9)
        have hμ_bd : ∀ i ∈ S, ∀ j ∈ S,
            μ (i, j) ≤ c_p * lam ^ (i - j).natAbs * (α i * β j) ^ (1 - 1 / (9 / 4 : ℝ)) := by
          intro i hiS j hjS
          by_cases hEij : (Eij i j).Nonempty
          · obtain ⟨in_, _, rfl⟩ := 𝒠.mp hiS
            obtain ⟨jn_, _, rfl⟩ := 𝒠.mp hjS
            have hXi_eq : Xi (in_ : ℤ) = X.filter (fun x => x.factorization p = in_) := by
              ext x; simp [Xi]
            have hYj_eq : Yj (jn_ : ℤ) = Y.filter (fun y => y.factorization p = jn_) := by
              ext y; simp [Yj]
            have hEij_eq : Eij (in_ : ℤ) (jn_ : ℤ) =
                E.filter (fun e => e.1 ∈ X.filter (fun x => x.factorization p = in_) ∧
                  e.2 ∈ Y.filter (fun y => y.factorization p = jn_)) := by
              simp [Eij, hXi_eq, hYj_eq]
            have hEij' : (E.filter (fun e => e.1 ∈ X.filter (fun x => x.factorization p = in_) ∧
                e.2 ∈ Y.filter (fun y => y.factorization p = jn_))).Nonempty := hEij_eq ▸ hEij
            obtain ⟨hXbar_card, hYbar_card, hEbar_card, hXbar_ne, hYbar_ne, hEbar_ne, hEbar_sub,
              _, hall_sub, hXbar_bd, hYbar_bd, hEbar_gcd, hratio⟩ :=
              padic_slice_props hp_prime hA hB hD hEsub hX hY hE in_ jn_ hEij'
            let Xbar := (X.filter (fun x => x.factorization p = in_)).image (· / p ^ in_)
            let Ybar := (Y.filter (fun y => y.factorization p = jn_)).image (· / p ^ jn_)
            let Ebar := (E.filter (fun e => e.1 ∈ X.filter (fun x => x.factorization p = in_) ∧
              e.2 ∈ Y.filter (fun y => y.factorization p = jn_))).image (fun e => (e.1 / p ^ in_, e.2 / p ^ jn_))
            have hcard_lt : (allPrimes Xbar Ybar).card < n := by
              rw [← hcard]
              exact (𝒧 hall_sub).trans_lt (Ķ hp_all)
            have hsml_le : (smlPrimes p0 Xbar Ybar).card + (if p ≤ p0 then 1 else 0) ≤ (smlPrimes p0 X Y).card := by
              by_cases hple : p ≤ p0
              · rw [if_pos hple]
                have hsub : smlPrimes p0 Xbar Ybar ⊆ (smlPrimes p0 X Y).erase p := by
                  intro q hq
                  have hq' := 𝒜.mp hq
                  have hq2 := 𝒺.mp (hall_sub hq'.1)
                  exact 𝒺.mpr ⟨hq2.1, 𝒜.mpr ⟨hq2.2, hq'.2⟩⟩
                have hp_sml : p ∈ smlPrimes p0 X Y := 𝒜.mpr ⟨hp_all, hple⟩
                have hle := 𝒧 hsub
                have hlt := 𝕩 hp_sml
                omega
              · rw [if_neg hple, add_zero]
                refine 𝒧 fun q hq => ?_
                have hq' := 𝒜.mp hq
                exact 𝒜.mpr ⟨(𝒺.mp (hall_sub hq'.1)).2, hq'.2⟩
            have hih := ih (allPrimes Xbar Ybar).card hcard_lt
              (A / (p : ℝ) ^ in_) (B / (p : ℝ) ^ jn_) (D / (p : ℝ) ^ min in_ jn_)
              (div_pos hA (pow_pos hp_pos in_)) (div_pos hB (pow_pos hp_pos jn_))
              (div_pos hD (pow_pos hp_pos (min in_ jn_)))
              Xbar Ybar Ebar rfl hXbar_ne hYbar_ne hEbar_ne hEbar_sub hXbar_bd hYbar_bd hEbar_gcd
            have hXbar_card' : Xbar.card = (Xi (in_ : ℤ)).card := by rw [hXi_eq]; exact hXbar_card
            have hYbar_card' : Ybar.card = (Yj (jn_ : ℤ)).card := by rw [hYj_eq]; exact hYbar_card
            have hEbar_card' : Ebar.card = (Eij (in_ : ℤ) (jn_ : ℤ)).card := by rw [hEij_eq]; exact hEbar_card
            have hαpos : 0 < α in_ := div_pos (by exact_mod_cast hXbar_card' ▸ hXbar_ne.card_pos) hXpos
            have hβpos : 0 < β jn_ := div_pos (by exact_mod_cast hYbar_card' ▸ hYbar_ne.card_pos) hYpos
            have hμpos : 0 < μ (in_, jn_) := div_pos (by exact_mod_cast hEbar_card' ▸ hEbar_ne.card_pos) hEpos
            have hXicard_eq : ((Xi (in_ : ℤ)).card : ℝ) = (X.card : ℝ) * α in_ := by
              dsimp only [α]; exact (mul_div_cancel₀ _ hXpos.ne').symm
            have hYjcard_eq : ((Yj (jn_ : ℤ)).card : ℝ) = (Y.card : ℝ) * β jn_ := by
              dsimp only [β]; exact (mul_div_cancel₀ _ hYpos.ne').symm
            have hEijcard_eq : ((Eij (in_ : ℤ) (jn_ : ℤ)).card : ℝ) = (E.card : ℝ) * μ (in_, jn_) := by
              dsimp only [μ]; exact (mul_div_cancel₀ _ hEpos.ne').symm
            have hXY_eq : (Xbar.card : ℝ) * (Ybar.card : ℝ) = (X.card : ℝ) * (Y.card : ℝ) * (α in_ * β jn_) := by
              rw [hXbar_card', hYbar_card', hXicard_eq, hYjcard_eq]; ring
            have hρ'_eq : (Ebar.card : ℝ) / ((Xbar.card : ℝ) * (Ybar.card : ℝ)) =
                ρ * (μ (in_, jn_) / (α in_ * β jn_)) := by
              rw [hEbar_card', hEijcard_eq, hXY_eq, hρ_def]
              exact mul_div_mul_comm _ _ _ _
            have hih' : (ρ * (μ (in_, jn_) / (α in_ * β jn_))) ^ (9 / 4 : ℝ) *
                (((X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B))) * (α in_ * β jn_)) *
                (p : ℝ) ^ ((in_ : ℤ) - (jn_ : ℤ)).natAbs ≤
                (2000 : ℝ) ^ (1 + (smlPrimes p0 Xbar Ybar).card) := by
              have hrew : ((Ebar.card : ℝ) / ((Xbar.card : ℝ) * (Ybar.card : ℝ))) ^ (9 / 4 : ℝ) *
                  (Xbar.card : ℝ) * (Ybar.card : ℝ) *
                  ((D / (p : ℝ) ^ min in_ jn_) ^ 2 / ((A / (p : ℝ) ^ in_) * (B / (p : ℝ) ^ jn_))) =
                  (ρ * (μ (in_, jn_) / (α in_ * β jn_))) ^ (9 / 4 : ℝ) *
                  (((X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B))) * (α in_ * β jn_)) *
                  (p : ℝ) ^ ((in_ : ℤ) - (jn_ : ℤ)).natAbs := by
                rw [hρ'_eq, mul_assoc ((ρ * _) ^ _), hXY_eq, hratio]; ring
              rwa [hrew] at hih
            have hpow_cmp : (2000 : ℝ) ^ (1 + (smlPrimes p0 Xbar Ybar).card) *
                (2000 : ℝ) ^ (if p ≤ p0 then 1 else 0) ≤ (2000 : ℝ) ^ (1 + (smlPrimes p0 X Y).card) := by
              rw [← pow_add]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
            have hMbad : (2000 : ℝ) ^ (1 + (smlPrimes p0 X Y).card) <
                ρ ^ (9 / 4 : ℝ) * ((X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B))) := by
              linarith
            have halg := gw_slice_algebra hρpos hαpos hβpos hμpos hp_pos
              (by positivity : (0 : ℝ) < (2000 : ℝ) ^ (1 + (smlPrimes p0 X Y).card))
              (by positivity : (0 : ℝ) < (2000 : ℝ) ^ (if p ≤ p0 then 1 else 0))
              hpow_cmp hMbad hih'
            have hcp_eq : ((2000 : ℝ) ^ (if p ≤ p0 then 1 else 0)) ^ (-(4 / 9 : ℝ)) = c_p := by
              dsimp only [c_p]; split_ifs <;> simp only [pow_one, pow_zero, 𝕍]
            rw [hcp_eq, ← hlam_def] at halg
            exact halg
          · have hzero : μ (i, j) = 0 := by
              dsimp [μ]
              rw [𝒾.mp hEij, 𝔚, 𝔎, zero_div]
            rw [hzero]
            exact mul_nonneg (mul_nonneg hcp0.le (pow_nonneg hlam0.le _))
              (𝒥 (mul_nonneg (hα0 i hiS) (hβ0 j hjS)) _)
        -- Apply concentration lemma!
        obtain ⟨hcp_ge, k, hkS, hconc_bd⟩ := hC0 S α β μ hα0 hβ0 hα1 hβ1 hμ0 hμ1 hcp0 hcp1 hlam0 hlam1 hμ_bd
        -- First deduce p0 < p from 1/9 ≤ c_p!
        have hp_gt : p0 < p := by
          by_contra hle
          push Not at hle
          rw [hcp_def, if_pos hle] at hcp_ge
          have h2000 : (2000 : ℝ) ^ (-(4 / 9 : ℝ)) < 1 / 9 := by
            rw [𝓢 (by norm_num), one_div, inv_lt_inv₀ (by positivity) (by norm_num)]
            have hpow : (9 : ℝ) ^ (9 : ℕ) < (2000 : ℝ) ^ (4 : ℕ) := by norm_num
            have h9 : (9 : ℝ) ^ (9 : ℝ) < ((2000 : ℝ) ^ (4 / 9 : ℝ)) ^ (9 : ℝ) := by
              rw [← 𝒯 (by norm_num), show (4 / 9             : ℝ) * 9 = 4 by norm_num]
              exact_mod_cast hpow
            have := 𝖕 (by positivity) h9 (by norm_num                 : (0 : ℝ) < 1 / 9)
            rwa [← 𝒯 (by norm_num), ← 𝒯 (by positivity),
              show (9 : ℝ) * (1 / 9) = 1 by norm_num, 𝒴, 𝒴] at this
          linarith
        -- Extract kp : ℕ from k ∈ S
        obtain ⟨kp, _, rfl⟩ := 𝒠.mp hkS
        refine ⟨hp_gt, kp, ?_⟩
        -- Match filtered edge set to tail sum of μ
        have hlam_exp : lam ^ (2 * (9 / 4 : ℝ) - 2) = (p : ℝ) ^ (-(1 + 1 / 9 : ℝ)) := by
          rw [hlam_def, ← 𝒯 hp_pos.le]
          congr 1; norm_num
        rw [hlam_exp] at hconc_bd
        have hfilt_eq : (((E.filter (fun e => ¬ (((e.1.factorization p : ℤ) - (kp : ℤ)).natAbs +
            ((e.2.factorization p : ℤ) - (kp : ℤ)).natAbs ≤ 1))).card : ℝ) / (E.card : ℝ)) =
            ∑ q ∈ (S ×ˢ S).filter (fun q => 2 ≤ (q.1 - (kp : ℤ)).natAbs + (q.2 - (kp : ℤ)).natAbs), μ q := by
          simp only [μ, ← 𝓯]
          congr 1
          have hN : (E.filter (fun e => ¬ (((e.1.factorization p : ℤ) - (kp : ℤ)).natAbs +
              ((e.2.factorization p : ℤ) - (kp : ℤ)).natAbs ≤ 1))).card =
              ∑ q ∈ (S ×ˢ S).filter (fun q => 2 ≤ (q.1 - (kp : ℤ)).natAbs + (q.2 - (kp : ℤ)).natAbs),
                (Eij q.1 q.2).card := by
            let Ebad := E.filter (fun e => ¬ (((e.1.factorization p : ℤ) - (kp : ℤ)).natAbs +
              ((e.2.factorization p : ℤ) - (kp : ℤ)).natAbs ≤ 1))
            let Stail := (S ×ˢ S).filter (fun q => 2 ≤ (q.1 - (kp : ℤ)).natAbs + (q.2 - (kp : ℤ)).natAbs)
            have hmaps : ∀ e ∈ Ebad, ((e.1.factorization p : ℤ), (e.2.factorization p : ℤ)) ∈ Stail := by
              intro e he
              have he' := 𝒜.mp he
              have hmem := 𝒞.mp (hEsub he'.1)
              exact 𝒜.mpr ⟨𝒞.mpr ⟨hX_maps _ hmem.1, hY_maps _ hmem.2⟩,
                by omega⟩
            rw [𝒷
              (f := fun e : ℕ × ℕ => ((e.1.factorization p : ℤ), (e.2.factorization p : ℤ)))
              (s := Ebad) (t := Stail) (fun e he => hmaps e he)]
            refine 𝒢 rfl fun q hq => ?_
            have hq' := 𝒜.mp hq
            congr 1; ext e
            simp only [Ebad, Eij, Xi, Yj, 𝒜, Prod.ext_iff]
            constructor
            · rintro ⟨⟨he, _⟩, h1', h2'⟩
              have hmem := 𝒞.mp (hEsub he)
              exact ⟨he, ⟨hmem.1, h1'⟩, ⟨hmem.2, h2'⟩⟩
            · rintro ⟨he, ⟨_, h1'⟩, ⟨_, h2'⟩⟩
              refine ⟨⟨he, ?_⟩, h1', h2'⟩
              rw [h1', h2']; omega
          exact_mod_cast hN
        rw [← hfilt_eq, div_le_iff₀ hEpos] at hconc_bd
        exact hconc_bd
      -- Step 2: Intersect over all primes p ∈ allPrimes X Y to get E' of size ≥ |E|/2 and N
      let kp_fn : ℕ → ℕ := fun p => if h : p ∈ allPrimes X Y then (hlocal p h).2.choose else 0
      let N : ℕ := ∏ p ∈ allPrimes X Y, p ^ kp_fn p
      have hNpos : 0 < N := 𝓴 fun p hp => by
        obtain ⟨u, _, hu⟩ := 𝒩.mp hp
        exact pow_pos (𝒳 hu).pos _
      have hNfac : ∀ p, p.Prime → N.factorization p = if p ∈ allPrimes X Y then kp_fn p else 0 := by
        intro p hp
        unfold N
        have hne : ∀ q ∈ allPrimes X Y, q ^ kp_fn q ≠ 0 := fun q hq => by
          obtain ⟨u, _, hu⟩ := 𝒩.mp hq
          exact (pow_pos (𝒳 hu).pos _).ne'
        rw [𝔺 hne, Finsupp.finsetSum_apply]
        have hterm : ∀ q ∈ allPrimes X Y, (q ^ kp_fn q).factorization p = if q = p then kp_fn q else 0 := by
          intro q hq
          obtain ⟨u, _, hu⟩ := 𝒩.mp hq
          have hqp : q.Prime := 𝒳 hu
          rw [𝓗, Finsupp.smul_apply, smul_eq_mul]
          by_cases heq : q = p
          · subst heq; simp [hqp.factorization_self]
          · rw [hqp.factorization, Finsupp.single_eq_of_ne (Ne.symm heq)]; simp [heq]
        rw [𝒢 rfl hterm]
        by_cases hmem : p ∈ allPrimes X Y
        · rw [if_pos hmem, 𝕂 p]
          · simp
          · intro q _ hqp; simp [hqp]
          · intro h; exact absurd hmem h
        · rw [if_neg hmem]
          refine 𝓺 fun q hq => ?_
          have hne' : q ≠ p := fun heq => hmem (heq ▸ hq)
          simp [hne']
      let E' := E.filter (fun e => ∀ p, p.Prime →
        ((e.1.factorization p : ℤ) - (N.factorization p : ℤ)).natAbs +
        ((e.2.factorization p : ℤ) - (N.factorization p : ℤ)).natAbs ≤ 1)
      have hE'_card : (E.card : ℝ) / 2 ≤ (E'.card : ℝ) := by
        have hbad_sub : E \ E' ⊆ (allPrimes X Y).biUnion (fun p =>
            E.filter (fun e => ¬ (((e.1.factorization p : ℤ) - (kp_fn p : ℤ)).natAbs +
              ((e.2.factorization p : ℤ) - (kp_fn p : ℤ)).natAbs ≤ 1))) := by
          intro e he
          rw [𝔤] at he
          have hnot : ¬ ∀ p, p.Prime →
              ((e.1.factorization p : ℤ) - (N.factorization p : ℤ)).natAbs +
              ((e.2.factorization p : ℤ) - (N.factorization p : ℤ)).natAbs ≤ 1 := by
            intro h; exact he.2 (𝒜.mpr ⟨he.1, h⟩)
          push Not at hnot
          obtain ⟨p, hp, hgt⟩ := hnot
          have hp_all : p ∈ allPrimes X Y := by
            by_contra hnotmem
            have hN0 : N.factorization p = 0 := by rw [hNfac p hp, if_neg hnotmem]
            have hmemXY := 𝒞.mp (hEsub he.1)
            have he1_0 : e.1.factorization p = 0 := by
              by_contra hnz
              have hpf : p ∈ e.1.primeFactors := by
                rw [← 𝓇, Finsupp.mem_support_iff]; exact hnz
              exact hnotmem (𝒩.mpr ⟨e.1, 𝓖 Y hmemXY.1, hpf⟩)
            have he2_0 : e.2.factorization p = 0 := by
              by_contra hnz
              have hpf : p ∈ e.2.primeFactors := by
                rw [← 𝓇, Finsupp.mem_support_iff]; exact hnz
              exact hnotmem (𝒩.mpr ⟨e.2, 𝓑 X hmemXY.2, hpf⟩)
            rw [hN0, he1_0, he2_0] at hgt; simp at hgt
          refine 𝒩.mpr ⟨p, hp_all, 𝒜.mpr ⟨he.1, ?_⟩⟩
          rw [hNfac p hp, if_pos hp_all] at hgt
          omega
        have hbad_card : ((E \ E').card : ℝ) ≤ (E.card : ℝ) / 2 := by
          have hc1 := (𝒧 hbad_sub).trans 𝔝
          have hc1R : ((E \ E').card : ℝ) ≤ ∑ p ∈ allPrimes X Y,
              ((E.filter (fun e => ¬ (((e.1.factorization p : ℤ) - (kp_fn p : ℤ)).natAbs +
                ((e.2.factorization p : ℤ) - (kp_fn p : ℤ)).natAbs ≤ 1))).card : ℝ) := by
            exact_mod_cast hc1
          refine hc1R.trans ?_
          have hsum_le : ∑ p ∈ allPrimes X Y,
              ((E.filter (fun e => ¬ (((e.1.factorization p : ℤ) - (kp_fn p : ℤ)).natAbs +
                ((e.2.factorization p : ℤ) - (kp_fn p : ℤ)).natAbs ≤ 1))).card : ℝ) ≤
              (C0 * ∑ p ∈ allPrimes X Y, (p : ℝ) ^ (-(1 + 1 / 9 : ℝ))) * (E.card : ℝ) := by
            rw [𝒻, 𝓹]
            refine 𝒨 fun p hp => ?_
            have hspec := (hlocal p hp).2.choose_spec
            simpa only [kp_fn, dif_pos hp] using hspec
          have htail := hp0_tail (allPrimes X Y) (fun p hp => (hlocal p hp).1)
          exact hsum_le.trans (by nlinarith)
        have hadd : E'.card + (E \ E').card = E.card := by
          have hsub : E' ⊆ E := 𝒬 _ E
          have h := 𝕈 hsub
          omega
        have haddR : (E'.card : ℝ) + ((E \ E').card : ℝ) = (E.card : ℝ) := by exact_mod_cast hadd
        linarith
      -- Step 3: Defect counting (Green-Walker Prop 1.3) gives |X||Y| ≤ 1024 ρ^(-2) AB/D^2, contradiction!
      have hE'sub : E' ⊆ X ×ˢ Y := (𝒬 _ E).trans hEsub
      have hE'dens : (ρ / 2) * (X.card : ℝ) * (Y.card : ℝ) ≤ (E'.card : ℝ) := by
        have : (E.card : ℝ) = ρ * (X.card : ℝ) * (Y.card : ℝ) := by
          dsimp [ρ]; field_simp
        linarith
      let Xhigh := X.filter (fun u => (ρ / 4) * (Y.card : ℝ) ≤ ((E'.filter (fun e => e.1 = u)).card : ℝ))
      have hXhigh_card : (ρ / 4) * (X.card : ℝ) ≤ (Xhigh.card : ℝ) :=
        exists_high_degree_subset hYne hE'sub hρpos hE'dens
      have hXhigh_spec : ∀ u ∈ Xhigh, 0 < u ∧ A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * A ∧
          ∀ p, p.Prime → ((u.factorization p : ℤ) - (N.factorization p : ℤ)).natAbs ≤ 1 := by
        intro u hu
        have hu' := 𝒜.mp hu
        have huX := hX u hu'.1
        refine ⟨huX.1, huX.2.1, huX.2.2, ?_⟩
        have hne : (E'.filter (fun e => e.1 = u)).Nonempty := by
          rw [𝕠]
          intro hemp
          have : (0 : ℝ) < (ρ / 4) * (Y.card : ℝ) := by positivity
          rw [hemp, 𝔚, 𝔎] at hu'
          linarith
        obtain ⟨e, he⟩ := hne
        have he' := 𝒜.mp he
        have heE' := (𝒜.mp he'.1).2
        intro p hp
        have := heE' p hp
        rw [he'.2] at this
        omega
      -- Some u ∈ Xhigh has defect N u > ρ * |X| / 16
      have hu_ex : ∃ u ∈ Xhigh, (ρ / 16) * (X.card : ℝ) < (defect N u : ℝ) := by
        by_contra hall
        push Not at hall
        have hfilt : Xhigh.filter (fun u => (defect N u : ℝ) ≤ (ρ / 16) * (X.card : ℝ)) = Xhigh :=
          𝔢.mpr hall
        have hbd := count_defect_le hNpos hA (by positivity : (0 : ℝ) ≤ (ρ / 16) * (X.card : ℝ)) Xhigh hXhigh_spec
        rw [hfilt] at hbd
        have hpos : 0 < ρ * (X.card : ℝ) := mul_pos hρpos hXpos
        linarith
      obtain ⟨u, huHigh, hu_def⟩ := hu_ex
      let Yu := (E'.filter (fun e => e.1 = u)).image Prod.snd
      have hYu_card : (ρ / 4) * (Y.card : ℝ) ≤ (Yu.card : ℝ) := by
        have hinj : 𝓒 Prod.snd (E'.filter (fun e => e.1 = u) : Set (ℕ × ℕ)) := by
          intro e1 he1 e2 he2 h
          ext <;> [exact (𝒜.mp he1).2.trans (𝒜.mp he2).2.symm; exact h]
        rw [𝒭 hinj]
        exact (𝒜.mp huHigh).2
      have hYu_spec : ∀ v ∈ Yu, 0 < v ∧ B ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * B ∧
          ∀ p, p.Prime → ((v.factorization p : ℤ) - (N.factorization p : ℤ)).natAbs ≤ 1 := by
        intro v hv
        obtain ⟨e, he, rfl⟩ := 𝒠.mp hv
        have he' := 𝒜.mp he
        have hvY := hY e.2 (𝒞.mp (hE'sub he'.1)).2
        have heE' := (𝒜.mp he'.1).2
        refine ⟨hvY.1, hvY.2.1, hvY.2.2, fun p hp => ?_⟩
        have := heE' p hp
        omega
      have hv_ex : ∃ v ∈ Yu, (ρ / 16) * (Y.card : ℝ) < (defect N v : ℝ) := by
        by_contra hall
        push Not at hall
        have hfilt : Yu.filter (fun v => (defect N v : ℝ) ≤ (ρ / 16) * (Y.card : ℝ)) = Yu :=
          𝔢.mpr hall
        have hbd := count_defect_le hNpos hB (by positivity : (0 : ℝ) ≤ (ρ / 16) * (Y.card : ℝ)) Yu hYu_spec
        rw [hfilt] at hbd
        have hpos : 0 < ρ * (Y.card : ℝ) := mul_pos hρpos hYpos
        linarith
      obtain ⟨v, hvYu, hv_def⟩ := hv_ex
      obtain ⟨e, he, hv_eq⟩ := 𝒠.mp hvYu
      have he' := 𝒜.mp he
      have huv_E' : (u, v) ∈ E' := by
        have : (u, v) = e := by ext <;> [exact he'.2.symm; exact hv_eq.symm]
        rw [this]; exact he'.1
      have huv_E : (u, v) ∈ E := (𝒜.mp huv_E').1
      have huv_val := (𝒜.mp huv_E').2
      have huX := hX u (𝒜.mp huHigh).1
      have hvY := hY v (𝒞.mp (hEsub huv_E)).2
      have hprod_eq := defect_mul_defect_mul_gcd_sq hNpos huX.1 hvY.1 huv_val
      have hprodR : (defect N u : ℝ) * (defect N v : ℝ) * (Nat.gcd u v : ℝ) ^ 2 = (u : ℝ) * (v : ℝ) := by
        exact_mod_cast hprod_eq
      have hgcd_ge : D ≤ (Nat.gcd u v : ℝ) := hE (u, v) huv_E
      have hdef_ub : (defect N u : ℝ) * (defect N v : ℝ) * D ^ 2 ≤ 4 * A * B := by
        calc (defect N u : ℝ) * (defect N v : ℝ) * D ^ 2
            ≤ (defect N u : ℝ) * (defect N v : ℝ) * (Nat.gcd u v : ℝ) ^ 2 := by
              gcongr
          _ = (u : ℝ) * (v : ℝ) := hprodR
          _ ≤ (2 * A) * (2 * B) := mul_le_mul huX.2.2 hvY.2.2 (𝒤 v) (by positivity)
          _ = 4 * A * B := by ring
      have hdef_lb : ((ρ / 16) * (X.card : ℝ)) * ((ρ / 16) * (Y.card : ℝ)) * D ^ 2 <
          (defect N u : ℝ) * (defect N v : ℝ) * D ^ 2 := by
        have h1 : ((ρ / 16) * (X.card : ℝ)) * ((ρ / 16) * (Y.card : ℝ)) <
            (defect N u : ℝ) * (defect N v : ℝ) :=
          mul_lt_mul hu_def hv_def.le (by positivity) (𝒤 _)
        exact mul_lt_mul_of_pos_right h1 (pow_pos hD 2)
      have h1024 : ρ ^ 2 * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) ≤ 1024 := by
        have h1 : ρ ^ 2 * (X.card : ℝ) * (Y.card : ℝ) * D ^ 2 ≤ 1024 * (A * B) := by linarith
        rw [mul_div_assoc', div_le_iff₀ (mul_pos hA hB)]
        linarith
      have hρpow : ρ ^ (9 / 4 : ℝ) ≤ ρ ^ (2 : ℝ) := 𝓘 hρpos hρle1 (by norm_num)
      rw [𝕮] at hρpow
      have hlhs_le : ρ ^ (9 / 4 : ℝ) * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) ≤ 1024 := by
        calc ρ ^ (9 / 4 : ℝ) * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B))
            ≤ ρ ^ 2 * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) := by gcongr
          _ ≤ 1024 := h1024
      have h2000_ge : (2000 : ℝ) ≤ (2000 : ℝ) ^ (1 + (smlPrimes p0 X Y).card) := by
        calc (2000 : ℝ) = (2000 : ℝ) ^ (1 : ℕ) := by ring
          _ ≤ (2000 : ℝ) ^ (1 + (smlPrimes p0 X Y).card) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
  -- Conclude with K0 = 2000 ^ (1 + (p0 + 1))
  refine ⟨(2000 : ℝ) ^ (1 + (p0 + 1)), by
    calc (1 : ℝ) ≤ (2000 : ℝ) ^ (0 : ℕ) := by norm_num
      _ ≤ (2000 : ℝ) ^ (1 + (p0 + 1)) := pow_le_pow_right₀ (by norm_num) (by omega), ?_⟩
  intro A B D hA hB hD X Y E hXne hYne hEne hEsub hX hY hE
  have h1 := hcore (allPrimes X Y).card A B D hA hB hD X Y E rfl hXne hYne hEne hEsub hX hY hE
  have hsml_card : (smlPrimes p0 X Y).card ≤ p0 + 1 := by
    have hsub : smlPrimes p0 X Y ⊆ 𝒝 (p0 + 1) := by
      intro q hq
      rw [𝒹]
      have := (𝒜.mp hq).2
      omega
    exact (𝒧 hsub).trans (by simp)
  exact h1.trans (pow_le_pow_right₀ (by norm_num) (by omega))

end GreenWalkerGCD

end LRMod1GCD

namespace LRMod1Extract

open Finset BigOperators
open LRMod1 LRMod1Box LRMod1GCD

section MPExtraction

private lemma mp_slice_algebra {ρ z α β μ p_real Kstep : ℝ} {d : ℕ}
    (hρ : 0 < ρ) (hz : 0 < z) (hα : 0 < α) (hβ : 0 < β) (hμ : 0 < μ)
    (hp : 0 < p_real) (hKstep : 0 < Kstep)
    (hmax : (ρ * (μ / (α * β))) ^ (5 / 2 : ℝ) * (α * β) * p_real ^ d *
        (z * (α * β)) ^ (1 / 20 : ℝ) * Kstep ≤
      ρ ^ (5 / 2 : ℝ) * z ^ (1 / 20 : ℝ)) :
    μ ≤ Kstep ^ (-(2 / 5 : ℝ)) * (p_real ^ (-(2 / 5 : ℝ))) ^ d *
      (α * β) ^ (1 - 1 / (50 / 21 : ℝ)) := by
  have hαβ : 0 < α * β := mul_pos hα hβ
  have hlhs : (ρ * (μ / (α * β))) ^ (5 / 2 : ℝ) * (α * β) * p_real ^ d *
      (z * (α * β)) ^ (1 / 20 : ℝ) * Kstep =
      (ρ ^ (5 / 2 : ℝ) * z ^ (1 / 20 : ℝ)) *
      (μ ^ (5 / 2 : ℝ) * (α * β) ^ (-(29 / 20 : ℝ)) * p_real ^ d * Kstep) := by
    rw [𝓎 hρ.le (by positivity), 𝕎 hμ.le hαβ.le, 𝓎 hz.le hαβ.le]
    have hcomb : (α * β) * (α * β) ^ (1 / 20 : ℝ) / (α * β) ^ (5 / 2 : ℝ) =
        (α * β) ^ (-(29 / 20 : ℝ)) := by
      calc (α * β) * (α * β) ^ (1 / 20 : ℝ) / (α * β) ^ (5 / 2 : ℝ)
          = (α * β) ^ (1 : ℝ) * (α * β) ^ (1 / 20 : ℝ) / (α * β) ^ (5 / 2 : ℝ) := by
            rw [𝒴]
        _ = (α * β) ^ ((1 : ℝ) + 1 / 20) / (α * β) ^ (5 / 2 : ℝ) := by
            rw [← 𝓣 hαβ]
        _ = (α * β) ^ ((1 : ℝ) + 1 / 20 - 5 / 2) := (𝕌 hαβ _ _).symm
        _ = (α * β) ^ (-(29 / 20 : ℝ)) := by norm_num
    have hstep : (μ ^ (5 / 2 : ℝ) / (α * β) ^ (5 / 2 : ℝ)) * (α * β) * (α * β) ^ (1 / 20 : ℝ) =
        μ ^ (5 / 2 : ℝ) * (α * β) ^ (-(29 / 20 : ℝ)) := by
      rw [← hcomb]; ring
    calc ρ ^ (5 / 2 : ℝ) * (μ ^ (5 / 2 : ℝ) / (α * β) ^ (5 / 2 : ℝ)) * (α * β) * p_real ^ d *
          (z ^ (1 / 20 : ℝ) * (α * β) ^ (1 / 20 : ℝ)) * Kstep
        = (ρ ^ (5 / 2 : ℝ) * z ^ (1 / 20 : ℝ)) *
          (((μ ^ (5 / 2 : ℝ) / (α * β) ^ (5 / 2 : ℝ)) * (α * β) * (α * β) ^ (1 / 20 : ℝ)) *
            p_real ^ d * Kstep) := by ring
      _ = _ := by rw [hstep]
  rw [hlhs] at hmax
  have hbase_pos : 0 < ρ ^ (5 / 2 : ℝ) * z ^ (1 / 20 : ℝ) := by positivity
  have hprod_le1 : μ ^ (5 / 2 : ℝ) * (α * β) ^ (-(29 / 20 : ℝ)) * p_real ^ d * Kstep ≤ 1 := by
    have h2 : (ρ ^ (5 / 2 : ℝ) * z ^ (1 / 20 : ℝ)) *
        (μ ^ (5 / 2 : ℝ) * (α * β) ^ (-(29 / 20 : ℝ)) * p_real ^ d * Kstep) ≤
        (ρ ^ (5 / 2 : ℝ) * z ^ (1 / 20 : ℝ)) * 1 := by linarith
    exact le_of_mul_le_mul_left h2 hbase_pos
  have hμpow : μ ^ (5 / 2 : ℝ) ≤ Kstep⁻¹ * (p_real ^ d)⁻¹ * (α * β) ^ (29 / 20 : ℝ) := by
    have hneg : (α * β) ^ (-(29 / 20 : ℝ)) = ((α * β) ^ (29 / 20 : ℝ))⁻¹ := 𝓢 hαβ.le _
    rw [hneg] at hprod_le1
    have hαβ_pos : 0 < (α * β) ^ (29 / 20 : ℝ) := 𝓌 hαβ _
    have hfac_pos : 0 < p_real ^ d * Kstep := mul_pos (pow_pos hp d) hKstep
    have hmul : μ ^ (5 / 2 : ℝ) * (p_real ^ d * Kstep) ≤ (α * β) ^ (29 / 20 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hprod_le1 hαβ_pos.le
      have heq : μ ^ (5 / 2 : ℝ) * ((α * β) ^ (29 / 20 : ℝ))⁻¹ * p_real ^ d * Kstep *
          (α * β) ^ (29 / 20 : ℝ) = μ ^ (5 / 2 : ℝ) * (p_real ^ d * Kstep) := by field_simp
      linarith
    calc μ ^ (5 / 2 : ℝ)
        ≤ (α * β) ^ (29 / 20 : ℝ) / (p_real ^ d * Kstep) := (le_div_iff₀ hfac_pos).mpr hmul
      _ = Kstep⁻¹ * (p_real ^ d)⁻¹ * (α * β) ^ (29 / 20 : ℝ) := by rw [div_eq_mul_inv, mul_inv]; ring
  have h25 := 𝒸 (𝒥 hμ.le _) hμpow (by norm_num                                : (0 : ℝ) ≤ 2 / 5)
  rw [← 𝒯 hμ.le, show (5 / 2             : ℝ) * (2 / 5) = 1 by norm_num, 𝒴] at h25
  rw [𝓎 (by positivity) (by positivity), 𝓎 (by positivity) (by positivity)] at h25
  have h1 : (Kstep⁻¹) ^ (2 / 5 : ℝ) = Kstep ^ (-(2 / 5 : ℝ)) := by
    rw [𝔲 hKstep.le, 𝓢 hKstep.le]
  have h2 : ((p_real ^ d)⁻¹) ^ (2 / 5 : ℝ) = (p_real ^ (-(2 / 5 : ℝ))) ^ d := by
    rw [𝔲 (pow_nonneg hp.le d), ← 𝓢 (pow_nonneg hp.le d),
        ← 𝓂 p_real, ← 𝒯 hp.le, ← 𝓂 (p_real ^ _),
        ← 𝒯 hp.le]
    congr 1; ring
  have h3 : ((α * β) ^ (29 / 20 : ℝ)) ^ (2 / 5 : ℝ) = (α * β) ^ (1 - 1 / (50 / 21 : ℝ)) := by
    rw [← 𝒯 hαβ.le]
    congr 1; norm_num
  rwa [h1, h2, h3] at h25

private lemma gcd_div_mul_gcd_eq {x y dX dY : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hdX : dX ∣ x) (hdY : dY ∣ y)
    (hdisj : ∀ p : ℕ, p.Prime → p ∣ dX * dY → ¬ p ∣ x / dX ∧ ¬ p ∣ y / dY) :
    Nat.gcd (x / dX) (y / dY) * Nat.gcd dX dY = Nat.gcd x y := by
  have hdX_pos : 0 < dX := 𝖃 hdX hx
  have hdY_pos : 0 < dY := 𝖃 hdY hy
  have hxd_pos : 0 < x / dX := 𝓸 (𝓄 hx hdX) hdX_pos
  have hyd_pos : 0 < y / dY := 𝓸 (𝓄 hy hdY) hdY_pos
  have hlhs_ne : Nat.gcd (x / dX) (y / dY) * Nat.gcd dX dY ≠ 0 :=
    (𝓆 (𝒲 _ hxd_pos) (𝒲 _ hdX_pos)).ne'
  have hrhs_ne : Nat.gcd x y ≠ 0 := (𝒲 _ hx).ne'
  rw [← 𝔏 hlhs_ne hrhs_ne]
  ext p
  by_cases hp : p.Prime
  · rw [𝓅 (𝒲 _ hxd_pos).ne'
          (𝒲 _ hdX_pos).ne', 𝓦 hxd_pos.ne' hyd_pos.ne', 𝓦 hdX_pos.ne' hdY_pos.ne', 𝓦 hx.ne' hy.ne',
        Finsupp.add_apply, Finsupp.inf_apply, Finsupp.inf_apply, Finsupp.inf_apply, 𝓾 hdX, 𝓾 hdY,
        Finsupp.tsub_apply, Finsupp.tsub_apply]
    by_cases hpdvd : p ∣ dX * dY
    · have ⟨h1, h2⟩ := hdisj p hp hpdvd
      have hx0 : (x / dX).factorization p = 0 := 𝓈 h1
      have hy0 : (y / dY).factorization p = 0 := 𝓈 h2
      rw [𝓾 hdX, Finsupp.tsub_apply] at hx0
      rw [𝓾 hdY, Finsupp.tsub_apply] at hy0
      have hleX : dX.factorization p ≤ x.factorization p :=
        (𝕧 hdX_pos.ne' hx.ne').mpr hdX p
      have hleY : dY.factorization p ≤ y.factorization p :=
        (𝕧 hdY_pos.ne' hy.ne').mpr hdY p
      omega
    · have hndX : ¬ p ∣ dX := fun h => hpdvd (dvd_mul_of_dvd_left h dY)
      have hndY : ¬ p ∣ dY := fun h => hpdvd (dvd_mul_of_dvd_right h dX)
      rw [𝓈 hndX, 𝓈 hndY]
      simp
  · rw [𝒵 _ hp, 𝒵 _ hp]

private lemma gcd_mul_pow_eq {dX dY p i j : ℕ}
    (hdX : 0 < dX) (hdY : 0 < dY) (hp : p.Prime) (hndX : ¬ p ∣ dX) (hndY : ¬ p ∣ dY) :
    Nat.gcd (dX * p ^ i) (dY * p ^ j) = Nat.gcd dX dY * p ^ min i j := by
  have hlhs_ne : Nat.gcd (dX * p ^ i) (dY * p ^ j) ≠ 0 :=
    (𝒲 _ (𝓆 hdX (pow_pos hp.pos i))).ne'
  have hrhs_ne : Nat.gcd dX dY * p ^ min i j ≠ 0 :=
    (𝓆 (𝒲 _ hdX) (pow_pos hp.pos _)).ne'
  rw [← 𝔏 hlhs_ne hrhs_ne]
  ext q
  by_cases hq : q.Prime
  · rw [𝓦 (𝓆 hdX (pow_pos hp.pos i)).ne'
          (𝓆 hdY (pow_pos hp.pos j)).ne', 𝓅 (𝒲 _ hdX).ne' (pow_pos hp.pos _).ne', 𝓦 hdX.ne' hdY.ne', 𝓅 hdX.ne' (pow_pos hp.pos i).ne', 𝓅 hdY.ne' (pow_pos hp.pos j).ne', 𝓗, 𝓗, 𝓗,
        Finsupp.add_apply, Finsupp.inf_apply, Finsupp.inf_apply,
        Finsupp.add_apply, Finsupp.add_apply,
        Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
    by_cases hqp : q = p
    · subst hqp
      rw [𝓈 hndX, 𝓈 hndY,
          hq.factorization_self]
      simp
    · rw [hp.factorization, Finsupp.single_eq_of_ne hqp]; simp
  · rw [𝒵 _ hq, 𝒵 _ hq]

set_option maxHeartbeats 600000 in
private lemma mp_extract_box_of_local
    {A B D F0 K0 CQ : ℝ} (hApos : 0 < A) (hBpos : 0 < B) (hDpos : 0 < D)
    (hF0pos : 0 < F0) (hK0pos : 0 < K0) (hCQ_pos : 0 < CQ)
    {p0 : ℕ}
    (hp0_tail : ∀ F : Finset ℕ, (∀ n ∈ F, p0 < n) → CQ * ∑ n ∈ F, (n : ℝ) ^ (-(1 + 11 / 105 : ℝ)) ≤ 1 / 2)
    {X Y Y0 Ys : Finset ℕ} {E : Finset (ℕ × ℕ)} {dY : ℕ}
    (hXne : X.Nonempty) (hYne : Y.Nonempty) (hEne : E.Nonempty) (hEsub : E ⊆ X ×ˢ Y)
    (hXbd : ∀ u ∈ X, 0 < u ∧ A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * A)
    (hYbd : ∀ v ∈ Y, 0 < v ∧ B ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * B)
    (hEbd : ∀ e ∈ E, D ≤ (Nat.gcd e.1 e.2 : ℝ))
    (hdY_pos : 0 < dY) (hYs_sub : Ys ⊆ Y0) (hdY_dvd : ∀ y ∈ Ys, dY ∣ y)
    (hY_eq_img : Y = Ys.image (· / dY))
    {ρ z : ℝ} (hρ_def : ρ = (E.card : ℝ) / ((X.card : ℝ) * (Y.card : ℝ)))
    (hρpos : 0 < ρ) (hz_Y : z * (Y0.card : ℝ) ≤ (Y.card : ℝ))
    (hρ_lb : (F0 / K0) ^ (4 : ℕ) ≤ ρ) (hz_lb : (F0 / K0) ^ (20 : ℕ) ≤ z)
    (hF0_le_Q : F0 ≤ ρ ^ 2 * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)))
    (hlocal : ∀ p ∈ allPrimes X Y,
      p0 < p ∧ ∃ kp : ℕ,
        (((E.filter (fun e => ¬ (((e.1.factorization p : ℤ) - (kp : ℤ)).natAbs +
          ((e.2.factorization p : ℤ) - (kp : ℤ)).natAbs ≤ 1))).card : ℝ) ≤
          CQ * (p : ℝ) ^ (-(1 + 11 / 105 : ℝ)) * (E.card : ℝ))) :
    ∃ (U : Finset ℕ) (ξ : ℚ) (AU BU : ℕ),
      U ⊆ Y0 ∧
      (1 / 4 : ℝ) * (F0 / K0) ^ (24 : ℕ) * (Y0.card : ℝ) ≤ (U.card : ℝ) ∧
      0 < ξ ∧ 0 < AU ∧ 0 < BU ∧
      ((AU : ℝ) * (BU : ℝ) ≤ (512 / F0) * (U.card : ℝ)) ∧
      ∀ u ∈ U, ∃ a b : ℕ, 1 ≤ a ∧ a ≤ AU ∧ 1 ≤ b ∧ b ≤ BU ∧
        (u : ℚ) = ξ * (a : ℚ) / (b : ℚ) := by
  classical
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hXne.card_pos
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hYne.card_pos
  have hEpos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hEne.card_pos
  let kp_fn : ℕ → ℕ := fun p => if h : p ∈ allPrimes X Y then (hlocal p h).2.choose else 0
  let N : ℕ := ∏ p ∈ allPrimes X Y, p ^ kp_fn p
  have hNpos : 0 < N := 𝓴 fun p hp => by
    obtain ⟨u, _, hu⟩ := 𝒩.mp hp
    exact pow_pos (𝒳 hu).pos _
  have hNfac : ∀ p, p.Prime → N.factorization p = if p ∈ allPrimes X Y then kp_fn p else 0 := by
    intro p hp
    unfold N
    have hne : ∀ q ∈ allPrimes X Y, q ^ kp_fn q ≠ 0 := fun q hq => by
      obtain ⟨u, _, hu⟩ := 𝒩.mp hq
      exact (pow_pos (𝒳 hu).pos _).ne'
    rw [𝔺 hne, Finsupp.finsetSum_apply]
    have hterm : ∀ q ∈ allPrimes X Y, (q ^ kp_fn q).factorization p = if q = p then kp_fn q else 0 := by
      intro q hq
      obtain ⟨u, _, hu⟩ := 𝒩.mp hq
      have hqp : q.Prime := 𝒳 hu
      rw [𝓗, Finsupp.smul_apply, smul_eq_mul]
      by_cases heq : q = p
      · subst heq; simp [hqp.factorization_self]
      · rw [hqp.factorization, Finsupp.single_eq_of_ne (Ne.symm heq)]; simp [heq]
    rw [𝒢 rfl hterm]
    by_cases hmem : p ∈ allPrimes X Y
    · rw [if_pos hmem, 𝕂 p]
      · simp
      · intro q _ hqp; simp [hqp]
      · intro h; exact absurd hmem h
    · rw [if_neg hmem]
      refine 𝓺 fun q hq => ?_
      have hne' : q ≠ p := fun heq => hmem (heq ▸ hq)
      simp [hne']
  let E' := E.filter (fun e => ∀ p, p.Prime →
    ((e.1.factorization p : ℤ) - (N.factorization p : ℤ)).natAbs +
    ((e.2.factorization p : ℤ) - (N.factorization p : ℤ)).natAbs ≤ 1)
  have hE'_card : (E.card : ℝ) / 2 ≤ (E'.card : ℝ) := by
    have hbad_sub : E \ E' ⊆ (allPrimes X Y).biUnion (fun p =>
        E.filter (fun e => ¬ (((e.1.factorization p : ℤ) - (kp_fn p : ℤ)).natAbs +
          ((e.2.factorization p : ℤ) - (kp_fn p : ℤ)).natAbs ≤ 1))) := by
      intro e he
      rw [𝔤] at he
      have hnot : ¬ ∀ p, p.Prime →
          ((e.1.factorization p : ℤ) - (N.factorization p : ℤ)).natAbs +
          ((e.2.factorization p : ℤ) - (N.factorization p : ℤ)).natAbs ≤ 1 := fun h =>
        he.2 (𝒜.mpr ⟨he.1, h⟩)
      push Not at hnot
      obtain ⟨p, hp, hgt⟩ := hnot
      have hp_all : p ∈ allPrimes X Y := by
        by_contra hnotmem
        have hN0 : N.factorization p = 0 := by rw [hNfac p hp, if_neg hnotmem]
        have hmemXY := 𝒞.mp (hEsub he.1)
        have he1_0 : e.1.factorization p = 0 := by
          by_contra hnz
          have hpf : p ∈ e.1.primeFactors := by
            rw [← 𝓇, Finsupp.mem_support_iff]; exact hnz
          exact hnotmem (𝒩.mpr ⟨e.1, 𝓖 Y hmemXY.1, hpf⟩)
        have he2_0 : e.2.factorization p = 0 := by
          by_contra hnz
          have hpf : p ∈ e.2.primeFactors := by
            rw [← 𝓇, Finsupp.mem_support_iff]; exact hnz
          exact hnotmem (𝒩.mpr ⟨e.2, 𝓑 X hmemXY.2, hpf⟩)
        rw [hN0, he1_0, he2_0] at hgt; simp at hgt
      refine 𝒩.mpr ⟨p, hp_all, 𝒜.mpr ⟨he.1, ?_⟩⟩
      rw [hNfac p hp, if_pos hp_all] at hgt
      omega
    have hbad_card : ((E \ E').card : ℝ) ≤ (E.card : ℝ) / 2 := by
      have hc1 := (𝒧 hbad_sub).trans 𝔝
      have hc1R : ((E \ E').card : ℝ) ≤ ∑ p ∈ allPrimes X Y,
          ((E.filter (fun e => ¬ (((e.1.factorization p : ℤ) - (kp_fn p : ℤ)).natAbs +
            ((e.2.factorization p : ℤ) - (kp_fn p : ℤ)).natAbs ≤ 1))).card : ℝ) := by
        exact_mod_cast hc1
      refine hc1R.trans ?_
      have hsum_le : ∑ p ∈ allPrimes X Y,
          ((E.filter (fun e => ¬ (((e.1.factorization p : ℤ) - (kp_fn p : ℤ)).natAbs +
            ((e.2.factorization p : ℤ) - (kp_fn p : ℤ)).natAbs ≤ 1))).card : ℝ) ≤
          (CQ * ∑ p ∈ allPrimes X Y, (p : ℝ) ^ (-(1 + 11 / 105 : ℝ))) * (E.card : ℝ) := by
        rw [𝒻, 𝓹]
        refine 𝒨 fun p hp => ?_
        have hspec := (hlocal p hp).2.choose_spec
        simpa only [kp_fn, dif_pos hp] using hspec
      have htail := hp0_tail (allPrimes X Y) (fun p hp => (hlocal p hp).1)
      have hCQ_nn : 0 ≤ CQ := hCQ_pos.le
      exact hsum_le.trans (by nlinarith)
    have hadd : E'.card + (E \ E').card = E.card := by
      have hsub : E' ⊆ E := 𝒬 _ E
      have h := 𝕈 hsub; omega
    have haddR : (E'.card : ℝ) + ((E \ E').card : ℝ) = (E.card : ℝ) := by exact_mod_cast hadd
    linarith
  have hE'sub : E' ⊆ X ×ˢ Y := (𝒬 _ E).trans hEsub
  have hE'dens : (ρ / 2) * (X.card : ℝ) * (Y.card : ℝ) ≤ (E'.card : ℝ) := by
    have hEeq : (E.card : ℝ) = ρ * (X.card : ℝ) * (Y.card : ℝ) := by
      rw [hρ_def, mul_assoc, div_mul_cancel₀ _ (mul_pos hXpos hYpos).ne']
    linarith
  let Xhigh := X.filter (fun u => (ρ / 4) * (Y.card : ℝ) ≤ ((E'.filter (fun e => e.1 = u)).card : ℝ))
  have hXhigh_card : (ρ / 4) * (X.card : ℝ) ≤ (Xhigh.card : ℝ) :=
    exists_high_degree_subset hYne hE'sub hρpos hE'dens
  have hXhigh_spec : ∀ u ∈ Xhigh, 0 < u ∧ A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * A ∧
      ∀ p, p.Prime → ((u.factorization p : ℤ) - (N.factorization p : ℤ)).natAbs ≤ 1 := by
    intro u hu
    have hu' := 𝒜.mp hu
    have huX := hXbd u hu'.1
    refine ⟨huX.1, huX.2.1, huX.2.2, ?_⟩
    have hne : (E'.filter (fun e => e.1 = u)).Nonempty := by
      rw [𝕠]
      intro hemp
      have : (0 : ℝ) < (ρ / 4) * (Y.card : ℝ) := by positivity
      rw [hemp, 𝔚, 𝔎] at hu'; linarith
    obtain ⟨e, he⟩ := hne
    have he' := 𝒜.mp he
    have heE' := (𝒜.mp he'.1).2
    intro p hp; have := heE' p hp; rw [he'.2] at this; omega
  have hu_ex : ∃ u ∈ Xhigh, (ρ / 16) * (X.card : ℝ) < (defect N u : ℝ) := by
    by_contra hall
    push Not at hall
    have hfilt : Xhigh.filter (fun u => (defect N u : ℝ) ≤ (ρ / 16) * (X.card : ℝ)) = Xhigh :=
      𝔢.mpr hall
    have hbd := count_defect_le hNpos hApos (by positivity : (0 : ℝ) ≤ (ρ / 16) * (X.card : ℝ)) Xhigh hXhigh_spec
    rw [hfilt] at hbd
    have hpos : 0 < ρ * (X.card : ℝ) := mul_pos hρpos hXpos
    linarith
  obtain ⟨u, huHigh, hu_def⟩ := hu_ex
  let U' := (E'.filter (fun e => e.1 = u)).image Prod.snd
  have hU'_sub : U' ⊆ Y := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := 𝒠.mp hv
    exact (𝒞.mp (hE'sub (𝒜.mp he).1)).2
  have hU'_card : (ρ / 4) * (Y.card : ℝ) ≤ (U'.card : ℝ) := by
    have hinj : 𝓒 Prod.snd (E'.filter (fun e => e.1 = u) : Set (ℕ × ℕ)) := by
      intro e1 he1 e2 he2 h
      ext <;> [exact (𝒜.mp he1).2.trans (𝒜.mp he2).2.symm; exact h]
    rw [𝒭 hinj]
    exact (𝒜.mp huHigh).2
  have hU'_ne : U'.Nonempty := by
    rw [← 𝕝]
    have : (0 : ℝ) < (U'.card : ℝ) := lt_of_lt_of_le (by positivity) hU'_card
    exact_mod_cast this
  let Q0 : ℝ := A * B / D ^ 2
  have hQ0_pos : 0 < Q0 := by dsimp only [Q0]; positivity
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  let AU : ℕ := 𝕳 (𝒣 (128 * Q0 * B / ((N : ℝ) * ρ * (X.card : ℝ))))
  let BU : ℕ := 𝕳 (𝒣 (64 * (N : ℝ) * Q0 / (B * ρ * (X.card : ℝ))))
  have hU'_rep : ∀ v ∈ U',
      1 ≤ defPlus N v ∧ defPlus N v ≤ AU ∧ 1 ≤ defMinus N v ∧ defMinus N v ≤ BU ∧
      v * defMinus N v = N * defPlus N v := by
    intro v hv
    obtain ⟨e, he, hv_eq⟩ := 𝒠.mp hv
    have he' := 𝒜.mp he
    have huv_E' : (u, v) ∈ E' := by
      have : (u, v) = e := by ext <;> [exact he'.2.symm; exact hv_eq.symm]
      rw [this]; exact he'.1
    have huv_E : (u, v) ∈ E := (𝒜.mp huv_E').1
    have huv_val := (𝒜.mp huv_E').2
    have huX := hXbd u (𝒜.mp huHigh).1
    have hvY := hYbd v (hU'_sub hv)
    have hv_val : ∀ p, p.Prime → ((v.factorization p : ℤ) - (N.factorization p : ℤ)).natAbs ≤ 1 :=
      fun p hp => by have h := huv_val p hp; dsimp only at h; omega
    have hrel := mul_defMinus_eq_mul_defPlus hNpos hvY.1 hv_val
    have hprodR : (defect N u : ℝ) * (defect N v : ℝ) * (Nat.gcd u v : ℝ) ^ 2 = (u : ℝ) * (v : ℝ) := by
      exact_mod_cast defect_mul_defect_mul_gcd_sq hNpos huX.1 hvY.1 huv_val
    have hgcd_ge : D ≤ (Nat.gcd u v : ℝ) := hEbd (u, v) huv_E
    have hdef_ub : (defect N u : ℝ) * (defect N v : ℝ) ≤ 4 * Q0 := by
      have hsq : D ^ 2 ≤ (Nat.gcd u v : ℝ) ^ 2 := pow_le_pow_left₀ hDpos.le hgcd_ge 2
      have h1 : (defect N u : ℝ) * (defect N v : ℝ) * D ^ 2 ≤ 4 * A * B := by
        calc (defect N u : ℝ) * (defect N v : ℝ) * D ^ 2
            ≤ (defect N u : ℝ) * (defect N v : ℝ) * (Nat.gcd u v : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (u : ℝ) * (v : ℝ) := hprodR
          _ ≤ (2 * A) * (2 * B) := mul_le_mul huX.2.2 hvY.2.2 (𝒤 v) (by positivity)
          _ = 4 * A * B := by ring
      dsimp only [Q0]
      rw [show 4 * (A * B / D ^ 2) = 4 * A * B / D ^ 2 by ring, le_div_iff₀ (pow_pos hDpos 2)]
      exact h1
    have hv_def : (defect N v : ℝ) ≤ 64 * Q0 / (ρ * (X.card : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hρpos hXpos)]
      have h1 : ((ρ / 16) * (X.card : ℝ)) * (defect N v : ℝ) ≤ 4 * Q0 := by
        calc ((ρ / 16) * (X.card : ℝ)) * (defect N v : ℝ)
            ≤ (defect N u : ℝ) * (defect N v : ℝ) := mul_le_mul_of_nonneg_right hu_def.le (𝒤 _)
          _ ≤ 4 * Q0 := hdef_ub
      linarith
    have hrelR : (v : ℝ) * (defMinus N v : ℝ) = (N : ℝ) * (defPlus N v : ℝ) := by exact_mod_cast hrel
    have hdefR : (defPlus N v : ℝ) * (defMinus N v : ℝ) = (defect N v : ℝ) := by
      unfold defect; push_cast; rfl
    have hplus_sq : (defPlus N v : ℝ) ^ 2 ≤ 128 * Q0 * B / ((N : ℝ) * ρ * (X.card : ℝ)) := by
      have h1 : (N : ℝ) * (defPlus N v : ℝ) ^ 2 = (v : ℝ) * (defect N v : ℝ) := by
        calc (N : ℝ) * (defPlus N v : ℝ) ^ 2
            = ((N : ℝ) * (defPlus N v : ℝ)) * (defPlus N v : ℝ) := by ring
          _ = ((v : ℝ) * (defMinus N v : ℝ)) * (defPlus N v : ℝ) := by rw [hrelR]
          _ = (v : ℝ) * ((defPlus N v : ℝ) * (defMinus N v : ℝ)) := by ring
          _ = (v : ℝ) * (defect N v : ℝ) := by rw [hdefR]
      rw [show 128 * Q0 * B / ((N : ℝ) * ρ * (X.card : ℝ)) =
          (2 * B * (64 * Q0 / (ρ * (X.card : ℝ)))) / (N : ℝ) by ring, le_div_iff₀' hNposR, h1]
      exact mul_le_mul hvY.2.2 hv_def (𝒤 _) (by positivity)
    have hminus_sq : (defMinus N v : ℝ) ^ 2 ≤ 64 * (N : ℝ) * Q0 / (B * ρ * (X.card : ℝ)) := by
      have h1 : (v : ℝ) * (defMinus N v : ℝ) ^ 2 = (N : ℝ) * (defect N v : ℝ) := by
        calc (v : ℝ) * (defMinus N v : ℝ) ^ 2
            = ((v : ℝ) * (defMinus N v : ℝ)) * (defMinus N v : ℝ) := by ring
          _ = ((N : ℝ) * (defPlus N v : ℝ)) * (defMinus N v : ℝ) := by rw [hrelR]
          _ = (N : ℝ) * ((defPlus N v : ℝ) * (defMinus N v : ℝ)) := by ring
          _ = (N : ℝ) * (defect N v : ℝ) := by rw [hdefR]
      rw [show 64 * (N : ℝ) * Q0 / (B * ρ * (X.card : ℝ)) =
          ((N : ℝ) * (64 * Q0 / (ρ * (X.card : ℝ)))) / B by ring, le_div_iff₀' hBpos]
      have h2 : B * (defMinus N v : ℝ) ^ 2 ≤ (v : ℝ) * (defMinus N v : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hvY.2.1 (sq_nonneg _)
      have h3 : (N : ℝ) * (defect N v : ℝ) ≤ (N : ℝ) * (64 * Q0 / (ρ * (X.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hv_def hNposR.le
      linarith
    refine ⟨defPlus_pos N v, 𝕙 ?_, defMinus_pos N v, 𝕙 ?_, hrel⟩
    · rw [← 𝔆 (𝒤 (defPlus N v))]; exact 𝒶 hplus_sq
    · rw [← 𝔆 (𝒤 (defMinus N v))]; exact 𝒶 hminus_sq
  have hAU_pos : 0 < AU := by obtain ⟨v0, hv0⟩ := hU'_ne; have h := hU'_rep v0 hv0; omega
  have hBU_pos : 0 < BU := by obtain ⟨v0, hv0⟩ := hU'_ne; have h := hU'_rep v0 hv0; omega
  let U : Finset ℕ := U'.image (· * dY)
  have hU_sub : U ⊆ Y0 := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := 𝒠.mp hw
    have hvY : v ∈ Y := hU'_sub hv
    rw [hY_eq_img] at hvY
    obtain ⟨y, hy, rfl⟩ := 𝒠.mp hvY
    rw [𝔊 (hdY_dvd y hy)]
    exact hYs_sub hy
  have hU_card : U.card = U'.card := 𝒭 fun v1 _ v2 _ h => 𝕭 hdY_pos h
  have hU_lb : (1 / 4 : ℝ) * (F0 / K0) ^ (24 : ℕ) * (Y0.card : ℝ) ≤ (U.card : ℝ) := by
    rw [hU_card]
    have hstep1 : (F0 / K0) ^ (20 : ℕ) * (Y0.card : ℝ) ≤ z * (Y0.card : ℝ) :=
      mul_le_mul_of_nonneg_right hz_lb (𝒤 _)
    have hstep2 : (F0 / K0) ^ (4 : ℕ) * ((F0 / K0) ^ (20 : ℕ) * (Y0.card : ℝ)) ≤ ρ * (Y.card : ℝ) :=
      mul_le_mul hρ_lb (hstep1.trans hz_Y) (by positivity) hρpos.le
    calc (1 / 4 : ℝ) * (F0 / K0) ^ (24 : ℕ) * (Y0.card : ℝ)
        = (1 / 4 : ℝ) * ((F0 / K0) ^ (4 : ℕ) * ((F0 / K0) ^ (20 : ℕ) * (Y0.card : ℝ))) := by ring
      _ ≤ (1 / 4 : ℝ) * (ρ * (Y.card : ℝ)) := mul_le_mul_of_nonneg_left hstep2 (by norm_num)
      _ = (ρ / 4) * (Y.card : ℝ) := by ring
      _ ≤ (U'.card : ℝ) := hU'_card
  have harea : (AU : ℝ) * (BU : ℝ) ≤ (512 / F0) * (U.card : ℝ) := by
    rw [hU_card]
    have hAU_le : (AU : ℝ) ≤ 𝒣 (128 * Q0 * B / ((N : ℝ) * ρ * (X.card : ℝ))) := 𝔷 (𝒿 _)
    have hBU_le : (BU : ℝ) ≤ 𝒣 (64 * (N : ℝ) * Q0 / (B * ρ * (X.card : ℝ))) := 𝔷 (𝒿 _)
    have hprod_le : (AU : ℝ) * (BU : ℝ) ≤ 128 * Q0 / (ρ * (X.card : ℝ)) := by
      calc (AU : ℝ) * (BU : ℝ)
          ≤ 𝒣 (128 * Q0 * B / ((N : ℝ) * ρ * (X.card : ℝ))) * 𝒣 (64 * (N : ℝ) * Q0 / (B * ρ * (X.card : ℝ))) :=
            mul_le_mul hAU_le hBU_le (𝒤 BU) (𝒿 _)
        _ = 𝒣 ((128 * Q0 * B / ((N : ℝ) * ρ * (X.card : ℝ))) *
              (64 * (N : ℝ) * Q0 / (B * ρ * (X.card : ℝ)))) :=
            (𝕊 (by positivity) _).symm
        _ = 𝒣 (8192 * (Q0 / (ρ * (X.card : ℝ))) ^ 2) := by
            congr 1; field_simp [hBpos.ne', hNposR.ne', hρpos.ne', hXpos.ne']; ring
        _ ≤ 𝒣 ((128 * (Q0 / (ρ * (X.card : ℝ)))) ^ 2) := by
            refine 𝒶 ?_
            have : (0 : ℝ) ≤ (Q0 / (ρ * (X.card : ℝ))) ^ 2 := sq_nonneg _
            nlinarith
        _ = 128 * Q0 / (ρ * (X.card : ℝ)) := by
            rw [𝔆 (mul_nonneg (by norm_num) (div_nonneg hQ0_pos.le (mul_nonneg hρpos.le hXpos.le)))]; ring
    have hQ0_F0 : Q0 / (ρ ^ 2 * (X.card : ℝ) * (Y.card : ℝ)) ≤ 1 / F0 := by
      have hQ0_inv : D ^ 2 / (A * B) = 1 / Q0 := by dsimp only [Q0]; rw [one_div_div]
      have hF0_le : F0 ≤ ρ ^ 2 * (X.card : ℝ) * (Y.card : ℝ) / Q0 := by
        rw [hQ0_inv] at hF0_le_Q; linarith [show ρ ^ 2 * (X.card : ℝ) * (Y.card : ℝ) * (1 / Q0) =
          ρ ^ 2 * (X.card : ℝ) * (Y.card : ℝ) / Q0 by ring]
      rw [div_le_div_iff₀ (by positivity) hF0pos, one_mul]
      rwa [le_div_iff₀ hQ0_pos, mul_comm] at hF0_le
    calc (AU : ℝ) * (BU : ℝ)
        ≤ 128 * Q0 / (ρ * (X.card : ℝ)) := hprod_le
      _ = (512 * (Q0 / (ρ ^ 2 * (X.card : ℝ) * (Y.card : ℝ)))) * ((ρ / 4) * (Y.card : ℝ)) := by
          field_simp [hρpos.ne', hXpos.ne', hYpos.ne']; ring
      _ ≤ (512 * (1 / F0)) * (U'.card : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ0_F0 (by norm_num)) hU'_card (by positivity) (by positivity)
      _ = (512 / F0) * (U'.card : ℝ) := by ring
  let ξ : ℚ := ((N * dY : ℕ) : ℚ)
  have hξ_pos : 0 < ξ := by dsimp only [ξ]; exact_mod_cast 𝓆 hNpos hdY_pos
  refine ⟨U, ξ, AU, BU, hU_sub, hU_lb, hξ_pos, hAU_pos, hBU_pos, harea, ?_⟩
  intro w hw
  obtain ⟨v, hv, rfl⟩ := 𝒠.mp hw
  obtain ⟨ha1, ha2, hb1, hb2, hrel⟩ := hU'_rep v hv
  refine ⟨defPlus N v, defMinus N v, ha1, ha2, hb1, hb2, ?_⟩
  have hrelQ : (v : ℚ) * (defMinus N v : ℚ) = (N : ℚ) * (defPlus N v : ℚ) := by exact_mod_cast hrel
  have hb_ne : (defMinus N v : ℚ) ≠ 0 := by exact_mod_cast (by omega : 0 < defMinus N v).ne'
  dsimp only [ξ]
  rw [eq_div_iff hb_ne]
  push_cast
  calc (v : ℚ) * (dY : ℚ) * (defMinus N v : ℚ)
      = ((v : ℚ) * (defMinus N v : ℚ)) * (dY : ℚ) := by ring
    _ = ((N : ℚ) * (defPlus N v : ℚ)) * (dY : ℚ) := by rw [hrelQ]
    _ = (N : ℚ) * (dY : ℚ) * (defPlus N v : ℚ) := by ring

set_option maxHeartbeats 1200000 in
/-- Hu-Jing Proposition 7.1: Extraction of a dense rational box with cardinality penalty. -/
theorem mp_extraction
    (hConc : ∀ {Q : ℝ}, 2 < Q → Q < 3 → ∃ C_Q > 0,
      ∀ (S : Finset ℤ) (α β : ℤ → ℝ) (μ : ℤ × ℤ → ℝ),
        (∀ i ∈ S, 0 ≤ α i) → (∀ j ∈ S, 0 ≤ β j) →
        (∑ i ∈ S, α i = 1) → (∑ j ∈ S, β j = 1) →
        (∀ p ∈ S ×ˢ S, 0 ≤ μ p) → (∑ p ∈ S ×ˢ S, μ p = 1) →
        ∀ {c lam : ℝ}, 0 < c → c ≤ 1 → 0 < lam → lam ≤ 4 / 5 →
        (∀ i ∈ S, ∀ j ∈ S, μ (i, j) ≤ c * lam ^ (i - j).natAbs * (α i * β j) ^ (1 - 1 / Q)) →
        (1 / 9 : ℝ) ≤ c ∧
        ∃ k ∈ S, ∑ p ∈ (S ×ˢ S).filter (fun p => 2 ≤ (p.1 - k).natAbs + (p.2 - k).natAbs), μ p ≤
          C_Q * lam ^ (2 * Q - 2))
    {K0 : ℝ} (hK0_ge : 1 ≤ K0)
    (hGCD : ∀ (A B D : ℝ), 0 < A → 0 < B → 0 < D →
      ∀ (X Y : Finset ℕ) (E : Finset (ℕ × ℕ)),
        X.Nonempty → Y.Nonempty → E.Nonempty → E ⊆ X ×ˢ Y →
        (∀ x ∈ X, 0 < x ∧ A ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2 * A) →
        (∀ y ∈ Y, 0 < y ∧ B ≤ (y : ℝ) ∧ (y : ℝ) ≤ 2 * B) →
        (∀ e ∈ E, D ≤ (Nat.gcd e.1 e.2 : ℝ)) →
        ((E.card : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))) ^ (9 / 4 : ℝ) *
          (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) ≤ K0) :
    ∃ p0 : ℕ, 2 ≤ p0 ∧
      ∀ (A0 B0 D0 : ℝ), 0 < A0 → 0 < B0 → 0 < D0 →
      ∀ (X0 Y0 : Finset ℕ) (E0 : Finset (ℕ × ℕ)),
        X0.Nonempty → Y0.Nonempty → E0.Nonempty → E0 ⊆ X0 ×ˢ Y0 →
        (∀ x ∈ X0, 0 < x ∧ A0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2 * A0) →
        (∀ y ∈ Y0, 0 < y ∧ B0 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 2 * B0) →
        (∀ e ∈ E0, D0 ≤ (Nat.gcd e.1 e.2 : ℝ)) →
        let ρ0 : ℝ := (E0.card : ℝ) / ((X0.card : ℝ) * (Y0.card : ℝ))
        let F0 : ℝ := ρ0 ^ (5 / 2 : ℝ) * (X0.card : ℝ) * (Y0.card : ℝ) *
          (D0 ^ 2 / (A0 * B0)) / (2000 : ℝ) ^ (p0 + 1)
        ∃ (U : Finset ℕ) (ξ : ℚ) (AU BU : ℕ),
          U ⊆ Y0 ∧
          (1 / 4 : ℝ) * (F0 / K0) ^ (24 : ℕ) * (Y0.card : ℝ) ≤ (U.card : ℝ) ∧
          0 < ξ ∧ 0 < AU ∧ 0 < BU ∧
          ((AU : ℝ) * (BU : ℝ) ≤ (512 / F0) * (U.card : ℝ)) ∧
          ∀ u ∈ U, ∃ a b : ℕ, 1 ≤ a ∧ a ≤ AU ∧ 1 ≤ b ∧ b ≤ BU ∧
            (u : ℚ) = ξ * (a : ℚ) / (b : ℚ) := by
  classical
  obtain ⟨CQ, hCQ_pos, hCQ⟩ := hConc (Q := (50 / 21 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨p0, hp0_ge2, hp0_tail⟩ := exists_tail_threshold hCQ_pos (α := (11 / 105 : ℝ)) (by norm_num)
  refine ⟨p0, hp0_ge2, ?_⟩
  intro A0 B0 D0 hA0 hB0 hD0 X0 Y0 E0 hX0ne hY0ne hE0ne hE0sub hX0 hY0 hE0
  intro ρ0 F0
  have hX0pos : (0 : ℝ) < (X0.card : ℝ) := by exact_mod_cast hX0ne.card_pos
  have hY0pos : (0 : ℝ) < (Y0.card : ℝ) := by exact_mod_cast hY0ne.card_pos
  have hE0pos : (0 : ℝ) < (E0.card : ℝ) := by exact_mod_cast hE0ne.card_pos
  have hρ0pos : 0 < ρ0 := div_pos hE0pos (mul_pos hX0pos hY0pos)
  have hF0pos : 0 < F0 := by
    dsimp only [F0]; positivity
  have hK0pos : 0 < K0 := lt_of_lt_of_le zero_lt_one hK0_ge
  let MX : ℕ := X0.sup id
  let MY : ℕ := Y0.sup id
  have hMX_pos : 1 ≤ MX := by
    obtain ⟨x, hx⟩ := hX0ne
    have hle : x ≤ MX := 𝓭 (f := id) hx
    have := (hX0 x hx).1; omega
  have hMY_pos : 1 ≤ MY := by
    obtain ⟨y, hy⟩ := hY0ne
    have hle : y ≤ MY := 𝓭 (f := id) hy
    have := (hY0 y hy).1; omega
  -- State space: (Xs, Ys, Es, dX, dY)
  let Univ := X0.powerset ×ˢ Y0.powerset ×ˢ E0.powerset ×ˢ 𝒡 1 MX ×ˢ 𝒡 1 MY
  let IsValid : Finset ℕ × Finset ℕ × Finset (ℕ × ℕ) × ℕ × ℕ → Prop := fun s =>
    s.1.Nonempty ∧ s.2.1.Nonempty ∧ s.2.2.1.Nonempty ∧ s.2.2.1 ⊆ s.1 ×ˢ s.2.1 ∧
    1 ≤ s.2.2.2.1 ∧ 1 ≤ s.2.2.2.2 ∧
    (∀ x ∈ s.1, s.2.2.2.1 ∣ x) ∧ (∀ y ∈ s.2.1, s.2.2.2.2 ∣ y) ∧
    (∀ p ∈ allPrimes X0 Y0, p ∣ s.2.2.2.1 * s.2.2.2.2 →
      (∀ x ∈ s.1, ¬ p ∣ x / s.2.2.2.1) ∧ (∀ y ∈ s.2.1, ¬ p ∣ y / s.2.2.2.2))
  let ValidStates := Univ.filter IsValid
  let scX : Finset ℕ × Finset ℕ × Finset (ℕ × ℕ) × ℕ × ℕ → Finset ℕ :=
    fun s => s.1.image (· / s.2.2.2.1)
  let scY : Finset ℕ × Finset ℕ × Finset (ℕ × ℕ) × ℕ × ℕ → Finset ℕ :=
    fun s => s.2.1.image (· / s.2.2.2.2)
  let scE : Finset ℕ × Finset ℕ × Finset (ℕ × ℕ) × ℕ × ℕ → Finset (ℕ × ℕ) :=
    fun s => s.2.2.1.image (fun e => (e.1 / s.2.2.2.1, e.2 / s.2.2.2.2))
  let score : Finset ℕ × Finset ℕ × Finset (ℕ × ℕ) × ℕ × ℕ → ℝ := fun s =>
    let ρs := (s.2.2.1.card : ℝ) / ((s.1.card : ℝ) * (s.2.1.card : ℝ))
    let zs := ((s.1.card : ℝ) * (s.2.1.card : ℝ)) / ((X0.card : ℝ) * (Y0.card : ℝ))
    let As := A0 / (s.2.2.2.1 : ℝ)
    let Bs := B0 / (s.2.2.2.2 : ℝ)
    let Ds := D0 / (Nat.gcd s.2.2.2.1 s.2.2.2.2 : ℝ)
    let rs := (smlPrimes p0 (scX s) (scY s)).card
    ρs ^ (5 / 2 : ℝ) * (s.1.card : ℝ) * (s.2.1.card : ℝ) *
      (Ds ^ 2 / (As * Bs)) * zs ^ (1 / 20 : ℝ) / (2000 : ℝ) ^ rs
  let s0 : Finset ℕ × Finset ℕ × Finset (ℕ × ℕ) × ℕ × ℕ := (X0, Y0, E0, 1, 1)
  have hs0_mem : s0 ∈ ValidStates := by
    refine 𝒜.mpr ⟨?_, hX0ne, hY0ne, hE0ne, hE0sub, le_rfl, le_rfl,
      fun _ _ => one_dvd _, fun _ _ => one_dvd _, fun p hp hpdvd => ?_⟩
    · refine 𝒞.mpr ⟨𝓀.mpr Subset.rfl,
        𝒞.mpr ⟨𝓀.mpr Subset.rfl,
        𝒞.mpr ⟨𝓀.mpr Subset.rfl,
        𝒞.mpr ⟨𝒰.mpr ⟨le_rfl, hMX_pos⟩,
        𝒰.mpr ⟨le_rfl, hMY_pos⟩⟩⟩⟩⟩
    · obtain ⟨u, _, hu⟩ := 𝒩.mp hp
      exact absurd hpdvd (𝒳 hu).not_dvd_one
  have hs0_ge : F0 ≤ score s0 := by
    have hscX0 : scX s0 = X0 := by simp [scX, s0]
    have hscY0 : scY s0 = Y0 := by simp [scY, s0]
    have hz0 : ((X0.card : ℝ) * (Y0.card : ℝ)) / ((X0.card : ℝ) * (Y0.card : ℝ)) = 1 :=
      div_self (mul_pos hX0pos hY0pos).ne'
    have hr0 : (smlPrimes p0 X0 Y0).card ≤ p0 + 1 := by
      have hsub : smlPrimes p0 X0 Y0 ⊆ 𝒝 (p0 + 1) := fun q hq => by
        rw [𝒹]; have := (𝒜.mp hq).2; omega
      exact (𝒧 hsub).trans (by simp)
    have hsc0_eq : score s0 = ρ0 ^ (5 / 2 : ℝ) * (X0.card : ℝ) * (Y0.card : ℝ) *
        (D0 ^ 2 / (A0 * B0)) / (2000 : ℝ) ^ (smlPrimes p0 X0 Y0).card := by
      dsimp only [score, s0, ρ0]
      rw [hscX0, hscY0, hz0, 𝕍, mul_one]
      simp
    rw [hsc0_eq]
    dsimp only [F0]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact pow_le_pow_right₀ (by norm_num) hr0
  obtain ⟨smax, hsmax_mem, hsmax_max⟩ := 𝔗 ValidStates score ⟨s0, hs0_mem⟩
  have hF0_le_max : F0 ≤ score smax := hs0_ge.trans (hsmax_max s0 hs0_mem)
  -- Unpack smax
  rcases smax with ⟨Xs, Ys, Es, dX, dY⟩
  have hsmax_univ := (𝒜.mp hsmax_mem).1
  have hsmax_val := (𝒜.mp hsmax_mem).2
  dsimp only [IsValid] at hsmax_val
  have hXs_sub : Xs ⊆ X0 := 𝓀.mp (𝒞.mp hsmax_univ).1
  have hYs_sub : Ys ⊆ Y0 := 𝓀.mp (𝒞.mp (𝒞.mp hsmax_univ).2).1
  have hEs_sub0 : Es ⊆ E0 := 𝓀.mp (𝒞.mp (𝒞.mp (𝒞.mp hsmax_univ).2).2).1
  obtain ⟨hXs_ne, hYs_ne, hEs_ne, hEs_sub, hdX1, hdY1, hdX_dvd, hdY_dvd, hdisj⟩ := hsmax_val
  let X := scX (Xs, Ys, Es, dX, dY)
  let Y := scY (Xs, Ys, Es, dX, dY)
  let E := scE (Xs, Ys, Es, dX, dY)
  let A : ℝ := A0 / (dX : ℝ)
  let B : ℝ := B0 / (dY : ℝ)
  let D : ℝ := D0 / (Nat.gcd dX dY : ℝ)
  have hdX_pos : (0 : ℝ) < (dX : ℝ) := by exact_mod_cast (by omega : 0 < dX)
  have hdY_pos : (0 : ℝ) < (dY : ℝ) := by exact_mod_cast (by omega : 0 < dY)
  have hgcd_d_pos : (0 : ℝ) < (Nat.gcd dX dY : ℝ) := by
    exact_mod_cast 𝒲 dY (by omega : 0 < dX)
  have hApos : 0 < A := div_pos hA0 hdX_pos
  have hBpos : 0 < B := div_pos hB0 hdY_pos
  have hDpos : 0 < D := div_pos hD0 hgcd_d_pos
  have hX_card : X.card = Xs.card := by
    refine 𝒭 fun x1 hx1 x2 hx2 h => ?_
    calc x1 = dX * (x1 / dX) := (𝒦 (hdX_dvd x1 hx1)).symm
      _ = dX * (x2 / dX) := by rw [h]
      _ = x2 := 𝒦 (hdX_dvd x2 hx2)
  have hY_card : Y.card = Ys.card := by
    refine 𝒭 fun y1 hy1 y2 hy2 h => ?_
    calc y1 = dY * (y1 / dY) := (𝒦 (hdY_dvd y1 hy1)).symm
      _ = dY * (y2 / dY) := by rw [h]
      _ = y2 := 𝒦 (hdY_dvd y2 hy2)
  have hE_card : E.card = Es.card := by
    refine 𝒭 fun e1 he1 e2 he2 h => ?_
    have he1' := 𝒞.mp (hEs_sub he1)
    have he2' := 𝒞.mp (hEs_sub he2)
    have h1 : e1.1 / dX = e2.1 / dX := congrArg Prod.fst h
    have h2 : e1.2 / dY = e2.2 / dY := congrArg Prod.snd h
    ext
    · calc e1.1 = dX * (e1.1 / dX) := (𝒦 (hdX_dvd _ he1'.1)).symm
        _ = dX * (e2.1 / dX) := by rw [h1]
        _ = e2.1 := 𝒦 (hdX_dvd _ he2'.1)
    · calc e1.2 = dY * (e1.2 / dY) := (𝒦 (hdY_dvd _ he1'.2)).symm
        _ = dY * (e2.2 / dY) := by rw [h2]
        _ = e2.2 := 𝒦 (hdY_dvd _ he2'.2)
  have hXne : X.Nonempty := hXs_ne.image _
  have hYne : Y.Nonempty := hYs_ne.image _
  have hEne : E.Nonempty := hEs_ne.image _
  have hEsub : E ⊆ X ×ˢ Y := by
    intro e he
    obtain ⟨e0, he0, rfl⟩ := 𝒠.mp he
    have he0' := 𝒞.mp (hEs_sub he0)
    exact 𝒞.mpr ⟨𝓐 _ he0'.1, 𝓐 _ he0'.2⟩
  have hXbd : ∀ u ∈ X, 0 < u ∧ A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * A := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := 𝒠.mp hu
    have hx0 := hX0 x (hXs_sub hx)
    have hdvd := hdX_dvd x hx
    have hcast : ((x / dX : ℕ) : ℝ) = (x : ℝ) / (dX : ℝ) := 𝕛 hdvd hdX_pos.ne'
    refine ⟨𝓸 (𝓄 hx0.1 hdvd) (𝔯 zero_lt_one hdX1), ?_, ?_⟩
    · rw [hcast]; exact div_le_div_of_nonneg_right hx0.2.1 hdX_pos.le
    · rw [hcast]; dsimp only [A]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hx0.2.2 hdX_pos.le
  have hYbd : ∀ v ∈ Y, 0 < v ∧ B ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * B := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := 𝒠.mp hv
    have hy0 := hY0 y (hYs_sub hy)
    have hdvd := hdY_dvd y hy
    have hcast : ((y / dY : ℕ) : ℝ) = (y : ℝ) / (dY : ℝ) := 𝕛 hdvd hdY_pos.ne'
    refine ⟨𝓸 (𝓄 hy0.1 hdvd) (𝔯 zero_lt_one hdY1), ?_, ?_⟩
    · rw [hcast]; exact div_le_div_of_nonneg_right hy0.2.1 hdY_pos.le
    · rw [hcast]; dsimp only [B]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hy0.2.2 hdY_pos.le
  have hEbd : ∀ e ∈ E, D ≤ (Nat.gcd e.1 e.2 : ℝ) := by
    intro e he
    obtain ⟨e0, he0, rfl⟩ := 𝒠.mp he
    have he0' := 𝒞.mp (hEs_sub he0)
    have hx0 := (hX0 e0.1 (hXs_sub he0'.1)).1
    have hy0 := (hY0 e0.2 (hYs_sub he0'.2)).1
    have hgeq : Nat.gcd (e0.1 / dX) (e0.2 / dY) * Nat.gcd dX dY = Nat.gcd e0.1 e0.2 := by
      refine gcd_div_mul_gcd_eq hx0 hy0 (hdX_dvd _ he0'.1) (hdY_dvd _ he0'.2) fun p hp hpdvd => ?_
      have hp_all0 : p ∈ allPrimes X0 Y0 := by
        rcases hp.dvd_mul.mp hpdvd with h1 | h2
        · exact 𝒩.mpr ⟨e0.1, 𝓖 Y0 (hXs_sub he0'.1),
            𝓊.mpr ⟨hp, h1.trans (hdX_dvd _ he0'.1), hx0.ne'⟩⟩
        · exact 𝒩.mpr ⟨e0.2, 𝓑 X0 (hYs_sub he0'.2),
            𝓊.mpr ⟨hp, h2.trans (hdY_dvd _ he0'.2), hy0.ne'⟩⟩
      have ⟨h1, h2⟩ := hdisj p hp_all0 hpdvd
      exact ⟨h1 e0.1 he0'.1, h2 e0.2 he0'.2⟩
    have hgeqR : (Nat.gcd (e0.1 / dX) (e0.2 / dY) : ℝ) * (Nat.gcd dX dY : ℝ) = (Nat.gcd e0.1 e0.2 : ℝ) := by
      exact_mod_cast hgeq
    dsimp only [D]
    rw [div_le_iff₀ hgcd_d_pos, hgeqR]
    exact hE0 e0 (hEs_sub0 he0)
  -- Density ρ and proportion z of maximizer
  set ρ : ℝ := (E.card : ℝ) / ((X.card : ℝ) * (Y.card : ℝ)) with hρ_def
  set z : ℝ := ((X.card : ℝ) * (Y.card : ℝ)) / ((X0.card : ℝ) * (Y0.card : ℝ)) with hz_def
  set r : ℕ := (smlPrimes p0 X Y).card with hr_def
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hXne.card_pos
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hYne.card_pos
  have hEpos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hEne.card_pos
  have hρpos : 0 < ρ := div_pos hEpos (mul_pos hXpos hYpos)
  have hρle1 : ρ ≤ 1 := by
    rw [hρ_def, div_le_one (mul_pos hXpos hYpos)]
    have : E.card ≤ X.card * Y.card := by simpa using 𝒧 hEsub
    exact_mod_cast this
  have hzpos : 0 < z := div_pos (mul_pos hXpos hYpos) (mul_pos hX0pos hY0pos)
  have hzle1 : z ≤ 1 := by
    rw [hz_def, div_le_one (mul_pos hX0pos hY0pos)]
    have h1 : X.card ≤ X0.card := hX_card ▸ 𝒧 hXs_sub
    have h2 : Y.card ≤ Y0.card := hY_card ▸ 𝒧 hYs_sub
    exact_mod_cast 𝕆 h1 h2
  have hscore_eq : score (Xs, Ys, Es, dX, dY) =
      ρ ^ (5 / 2 : ℝ) * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) *
        z ^ (1 / 20 : ℝ) / (2000 : ℝ) ^ r := by
    dsimp only [score]
    rw [← hX_card, ← hY_card, ← hE_card]
  -- Step 1: Lower bounds on ρ and z using hGCD
  have hgcd_max := hGCD A B D hApos hBpos hDpos X Y E hXne hYne hEne hEsub hXbd hYbd hEbd
  have hmax_le : score (Xs, Ys, Es, dX, dY) ≤ K0 * ρ ^ (1 / 4 : ℝ) * z ^ (1 / 20 : ℝ) := by
    rw [hscore_eq]
    have h2000_ge1 : (1 : ℝ) ≤ (2000 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    have hρ_split : ρ ^ (5 / 2 : ℝ) = ρ ^ (9 / 4 : ℝ) * ρ ^ (1 / 4 : ℝ) := by
      rw [← 𝓣 hρpos]; congr 1; norm_num
    have hnum : ρ ^ (5 / 2 : ℝ) * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) * z ^ (1 / 20 : ℝ) ≤
        K0 * ρ ^ (1 / 4 : ℝ) * z ^ (1 / 20 : ℝ) := by
      rw [hρ_split]
      have h1 : (ρ ^ (9 / 4 : ℝ) * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B))) *
          (ρ ^ (1 / 4 : ℝ) * z ^ (1 / 20 : ℝ)) ≤ K0 * (ρ ^ (1 / 4 : ℝ) * z ^ (1 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_right hgcd_max (mul_nonneg (𝒥 hρpos.le _) (𝒥 hzpos.le _))
      linarith
    exact (div_le_self (by positivity) h2000_ge1).trans hnum
  have hρ_lb : (F0 / K0) ^ (4 : ℕ) ≤ ρ := by
    have h1 : F0 / K0 ≤ ρ ^ (1 / 4 : ℝ) := by
      have hzpow : z ^ (1 / 20 : ℝ) ≤ 1 := 𝔥 hzpos.le hzle1 (by norm_num)
      rw [div_le_iff₀ hK0pos]
      calc F0 ≤ K0 * ρ ^ (1 / 4 : ℝ) * z ^ (1 / 20 : ℝ) := hF0_le_max.trans hmax_le
        _ ≤ K0 * ρ ^ (1 / 4 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hzpow (mul_nonneg hK0pos.le (𝒥 hρpos.le _))
        _ = ρ ^ (1 / 4 : ℝ) * K0 := by ring
    have h4 := pow_le_pow_left₀ (div_pos hF0pos hK0pos).le h1 4
    have hpow4 : (ρ ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = ρ := by
      rw [← 𝓂, ← 𝒯 hρpos.le]; norm_num
    rwa [hpow4] at h4
  have hz_lb : (F0 / K0) ^ (20 : ℕ) ≤ z := by
    have h1 : F0 / K0 ≤ z ^ (1 / 20 : ℝ) := by
      have hρpow : ρ ^ (1 / 4 : ℝ) ≤ 1 := 𝔥 hρpos.le hρle1 (by norm_num)
      rw [div_le_iff₀ hK0pos]
      calc F0 ≤ K0 * ρ ^ (1 / 4 : ℝ) * z ^ (1 / 20 : ℝ) := hF0_le_max.trans hmax_le
        _ ≤ K0 * 1 * z ^ (1 / 20 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρpow hK0pos.le) (𝒥 hzpos.le _)
        _ = z ^ (1 / 20 : ℝ) * K0 := by ring
    have h20 := pow_le_pow_left₀ (div_pos hF0pos hK0pos).le h1 20
    have hpow20 : (z ^ (1 / 20 : ℝ)) ^ (20 : ℕ) = z := by
      rw [← 𝓂, ← 𝒯 hzpos.le]; norm_num
    rwa [hpow20] at h20
  -- Step 2: Local concentration at every prime p ∈ allPrimes X Y
  have hlocal : ∀ p ∈ allPrimes X Y,
      p0 < p ∧ ∃ kp : ℕ,
        (((E.filter (fun e => ¬ (((e.1.factorization p : ℤ) - (kp : ℤ)).natAbs +
          ((e.2.factorization p : ℤ) - (kp : ℤ)).natAbs ≤ 1))).card : ℝ) ≤
          CQ * (p : ℝ) ^ (-(1 + 11 / 105 : ℝ)) * (E.card : ℝ)) := by
    intro p hp_all
    have hp_prime : p.Prime := by
      obtain ⟨u, _, hu⟩ := 𝒩.mp hp_all
      exact 𝒳 hu
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    -- Prove p ∤ dX * dY using hdisj!
    have hp_all0 : p ∈ allPrimes X0 Y0 := by
      obtain ⟨u, hu, hpu⟩ := 𝒩.mp hp_all
      have hpdvd := (𝓊.mp hpu).2.1
      rcases 𝓔.mp hu with huX | huY
      · obtain ⟨x, hx, rfl⟩ := 𝒠.mp huX
        exact 𝒩.mpr ⟨x, 𝓖 Y0 (hXs_sub hx),
          𝓊.mpr ⟨hp_prime, hpdvd.trans (𝔋 (hdX_dvd x hx)),
            (hX0 x (hXs_sub hx)).1.ne'⟩⟩
      · obtain ⟨y, hy, rfl⟩ := 𝒠.mp huY
        exact 𝒩.mpr ⟨y, 𝓑 X0 (hYs_sub hy),
          𝓊.mpr ⟨hp_prime, hpdvd.trans (𝔋 (hdY_dvd y hy)),
            (hY0 y (hYs_sub hy)).1.ne'⟩⟩
    have hp_ndvd_prod : ¬ p ∣ dX * dY := by
      intro hpdvd
      have ⟨h1, h2⟩ := hdisj p hp_all0 hpdvd
      obtain ⟨u, hu, hpu⟩ := 𝒩.mp hp_all
      have hpdvd_u := (𝓊.mp hpu).2.1
      rcases 𝓔.mp hu with huX | huY
      · obtain ⟨x, hx, rfl⟩ := 𝒠.mp huX
        exact h1 x hx hpdvd_u
      · obtain ⟨y, hy, rfl⟩ := 𝒠.mp huY
        exact h2 y hy hpdvd_u
    have hp_ndvd_dX : ¬ p ∣ dX := fun h => hp_ndvd_prod (dvd_mul_of_dvd_left h dY)
    have hp_ndvd_dY : ¬ p ∣ dY := fun h => hp_ndvd_prod (dvd_mul_of_dvd_right h dX)
    let maxE : ℕ := (X ∪ Y).sup (fun u => u.factorization p)
    let S : Finset ℤ := (𝒝 (maxE + 1)).image (fun i : ℕ => (i : ℤ))
    let Xi : ℤ → Finset ℕ := fun i => X.filter (fun x => (x.factorization p : ℤ) = i)
    let Yj : ℤ → Finset ℕ := fun j => Y.filter (fun y => (y.factorization p : ℤ) = j)
    let Eij : ℤ → ℤ → Finset (ℕ × ℕ) := fun i j => E.filter (fun e => e.1 ∈ Xi i ∧ e.2 ∈ Yj j)
    let α : ℤ → ℝ := fun i => ((Xi i).card : ℝ) / (X.card : ℝ)
    let β : ℤ → ℝ := fun j => ((Yj j).card : ℝ) / (Y.card : ℝ)
    let μ : ℤ × ℤ → ℝ := fun q => ((Eij q.1 q.2).card : ℝ) / (E.card : ℝ)
    have hα0 : ∀ i ∈ S, 0 ≤ α i := fun i _ => div_nonneg (𝒤 _) hXpos.le
    have hβ0 : ∀ j ∈ S, 0 ≤ β j := fun j _ => div_nonneg (𝒤 _) hYpos.le
    have hμ0 : ∀ q ∈ S ×ˢ S, 0 ≤ μ q := fun q _ => div_nonneg (𝒤 _) hEpos.le
    have hX_maps : ∀ x ∈ X, (x.factorization p : ℤ) ∈ S := fun x hx => by
      refine 𝒠.mpr ⟨x.factorization p, 𝒹.mpr ?_, rfl⟩
      have hle : x.factorization p ≤ maxE := 𝓭 (f := fun u => u.factorization p) (𝓖 Y hx)
      omega
    have hY_maps : ∀ y ∈ Y, (y.factorization p : ℤ) ∈ S := fun y hy => by
      refine 𝒠.mpr ⟨y.factorization p, 𝒹.mpr ?_, rfl⟩
      have hle : y.factorization p ≤ maxE := 𝓭 (f := fun u => u.factorization p) (𝓑 X hy)
      omega
    have hα1 : ∑ i ∈ S, α i = 1 := by
      simp only [α, ← 𝓯]
      rw [div_eq_one_iff_eq hXpos.ne']
      exact_mod_cast (𝒷
        (f := fun x : ℕ => (x.factorization p : ℤ)) (s := X) (t := S) (fun x hx => hX_maps x hx)).symm
    have hβ1 : ∑ j ∈ S, β j = 1 := by
      simp only [β, ← 𝓯]
      rw [div_eq_one_iff_eq hYpos.ne']
      exact_mod_cast (𝒷
        (f := fun y : ℕ => (y.factorization p : ℤ)) (s := Y) (t := S) (fun y hy => hY_maps y hy)).symm
    have hμ1 : ∑ q ∈ S ×ˢ S, μ q = 1 := by
      simp only [μ, ← 𝓯]
      rw [div_eq_one_iff_eq hEpos.ne']
      have hE_maps : ∀ e ∈ E, ((e.1.factorization p : ℤ), (e.2.factorization p : ℤ)) ∈ S ×ˢ S := fun e he =>
        𝒞.mpr ⟨hX_maps e.1 (𝒞.mp (hEsub he)).1,
          hY_maps e.2 (𝒞.mp (hEsub he)).2⟩
      have hN : ∑ q ∈ S ×ˢ S, (Eij q.1 q.2).card = E.card := by
        have h1 := (𝒷
          (f := fun e : ℕ × ℕ => ((e.1.factorization p : ℤ), (e.2.factorization p : ℤ)))
          (s := E) (t := S ×ˢ S) (fun e he => hE_maps e he)).symm
        rw [← h1]
        refine 𝒢 rfl fun q _ => ?_
        congr 1; ext e
        simp only [Eij, Xi, Yj, 𝒜, Prod.ext_iff]
        constructor
        · rintro ⟨he, ⟨_, h1'⟩, ⟨_, h2'⟩⟩; exact ⟨he, h1', h2'⟩
        · rintro ⟨he, h1', h2'⟩
          have hmem := 𝒞.mp (hEsub he)
          exact ⟨he, ⟨hmem.1, h1'⟩, ⟨hmem.2, h2'⟩⟩
      exact_mod_cast hN
    set c_p : ℝ := if p ≤ p0 then (2000 : ℝ) ^ (-(2 / 5 : ℝ)) else 1 with hcp_def
    have hcp0 : 0 < c_p := by
      dsimp only [c_p]; split_ifs
      · exact 𝓌 (by norm_num) _
      · exact zero_lt_one
    have hcp1 : c_p ≤ 1 := by
      dsimp only [c_p]; split_ifs
      · exact 𝕇 (by norm_num) (by norm_num)
      · exact le_rfl
    set lam : ℝ := (p : ℝ) ^ (-(2 / 5 : ℝ)) with hlam_def
    have hlam0 : 0 < lam := 𝓌 hp_pos _
    have hlam1 : lam ≤ 4 / 5 := by
      have h1 : lam ≤ (2 : ℝ) ^ (-(2 / 5 : ℝ)) := 𝕦 (by norm_num) hp2 (by norm_num)
      have h2 : (2 : ℝ) ^ (-(2 / 5 : ℝ)) ≤ 4 / 5 := by
        rw [𝓢 (by norm_num), inv_le_comm₀ (by positivity) (by norm_num)]
        have hpow : ((5 / 4 : ℝ) ^ (5 : ℕ)) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
        have h5 : ((5 / 4 : ℝ) ^ (5 : ℝ)) ≤ ((2 : ℝ) ^ (2 / 5 : ℝ)) ^ (5 : ℝ) := by
          rw [← 𝒯 (by norm_num), show (2 / 5             : ℝ) * 5 = 2 by norm_num]
          exact_mod_cast hpow
        have hroot := 𝒸 (by positivity) h5 (by norm_num                 : (0 : ℝ) ≤ 1 / 5)
        rw [← 𝒯 (by norm_num), ← 𝒯 (by positivity),
            show (5 : ℝ) * (1 / 5) = 1 by norm_num, 𝒴, 𝒴] at hroot
        calc ((4 / 5 : ℝ))⁻¹ = 5 / 4 := by norm_num
          _ ≤ (2 : ℝ) ^ (2 / 5 : ℝ) := hroot
      exact h1.trans h2
    have hμ_bd : ∀ i ∈ S, ∀ j ∈ S,
        μ (i, j) ≤ c_p * lam ^ (i - j).natAbs * (α i * β j) ^ (1 - 1 / (50 / 21 : ℝ)) := by
      intro i hiS j hjS
      by_cases hEij : (Eij i j).Nonempty
      · obtain ⟨in_, _, rfl⟩ := 𝒠.mp hiS
        obtain ⟨jn_, _, rfl⟩ := 𝒠.mp hjS
        have hXi_eq : Xi (in_ : ℤ) = X.filter (fun x => x.factorization p = in_) := by
          ext x; simp [Xi]
        have hYj_eq : Yj (jn_ : ℤ) = Y.filter (fun y => y.factorization p = jn_) := by
          ext y; simp [Yj]
        have hEij_eq : Eij (in_ : ℤ) (jn_ : ℤ) =
            E.filter (fun e => e.1 ∈ X.filter (fun x => x.factorization p = in_) ∧
              e.2 ∈ Y.filter (fun y => y.factorization p = jn_)) := by
          simp [Eij, hXi_eq, hYj_eq]
        have hEij' : (E.filter (fun e => e.1 ∈ X.filter (fun x => x.factorization p = in_) ∧
            e.2 ∈ Y.filter (fun y => y.factorization p = jn_))).Nonempty := hEij_eq ▸ hEij
        obtain ⟨hXbar_card, hYbar_card, hEbar_card, hXbar_ne, hYbar_ne, hEbar_ne, _,
          _, hall_sub, _, _, _, hratio⟩ :=
          padic_slice_props hp_prime hApos hBpos hDpos hEsub hXbd hYbd hEbd in_ jn_ hEij'
        let Xbar := (X.filter (fun x => x.factorization p = in_)).image (· / p ^ in_)
        let Ybar := (Y.filter (fun y => y.factorization p = jn_)).image (· / p ^ jn_)
        let Ebar := (E.filter (fun e => e.1 ∈ X.filter (fun x => x.factorization p = in_) ∧
          e.2 ∈ Y.filter (fun y => y.factorization p = jn_))).image (fun e => (e.1 / p ^ in_, e.2 / p ^ jn_))
        -- Construct corresponding new valid state s_new!
        let Xs_new := Xs.filter (fun x => (x / dX).factorization p = in_)
        let Ys_new := Ys.filter (fun y => (y / dY).factorization p = jn_)
        let Es_new := Es.filter (fun e => e.1 ∈ Xs_new ∧ e.2 ∈ Ys_new)
        let dX_new := dX * p ^ in_
        let dY_new := dY * p ^ jn_
        let s_new := (Xs_new, Ys_new, Es_new, dX_new, dY_new)
        have hXs_new_img : Xs_new.image (· / dX) = X.filter (fun u => u.factorization p = in_) := by
          ext u
          simp only [Xs_new, X, scX, 𝒠, 𝒜]
          constructor
          · rintro ⟨x, ⟨hx, hfac⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hfac⟩
          · rintro ⟨⟨x, hx, rfl⟩, hfac⟩; exact ⟨x, ⟨hx, hfac⟩, rfl⟩
        have hYs_new_img : Ys_new.image (· / dY) = Y.filter (fun v => v.factorization p = jn_) := by
          ext v
          simp only [Ys_new, Y, scY, 𝒠, 𝒜]
          constructor
          · rintro ⟨y, ⟨hy, hfac⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, hfac⟩
          · rintro ⟨⟨y, hy, rfl⟩, hfac⟩; exact ⟨y, ⟨hy, hfac⟩, rfl⟩
        have hscX_new : scX s_new = Xbar := by
          ext u
          simp only [scX, s_new, Xbar, dX_new, ← hXs_new_img, 𝒠]
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨x / dX, ⟨x, hx, rfl⟩, 𝓛 x dX (p ^ in_)⟩
          · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨x, hx, (𝓛 x dX (p ^ in_)).symm⟩
        have hscY_new : scY s_new = Ybar := by
          ext v
          simp only [scY, s_new, Ybar, dY_new, ← hYs_new_img, 𝒠]
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact ⟨y / dY, ⟨y, hy, rfl⟩, 𝓛 y dY (p ^ jn_)⟩
          · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
            exact ⟨y, hy, (𝓛 y dY (p ^ jn_)).symm⟩
        have hEs_new_ne : Es_new.Nonempty := by
          obtain ⟨e, he⟩ := hEij'
          have he' := 𝒜.mp he
          obtain ⟨e0, he0, rfl⟩ := 𝒠.mp he'.1
          have he0' := 𝒞.mp (hEs_sub he0)
          exact ⟨e0, 𝒜.mpr ⟨he0,
            𝒜.mpr ⟨he0'.1, (𝒜.mp he'.2.1).2⟩,
            𝒜.mpr ⟨he0'.2, (𝒜.mp he'.2.2).2⟩⟩⟩
        have hXs_new_ne : Xs_new.Nonempty := by
          obtain ⟨e0, he0⟩ := hEs_new_ne; exact ⟨e0.1, (𝒜.mp he0).2.1⟩
        have hYs_new_ne : Ys_new.Nonempty := by
          obtain ⟨e0, he0⟩ := hEs_new_ne; exact ⟨e0.2, (𝒜.mp he0).2.2⟩
        have hdX_new_dvd : ∀ x ∈ Xs_new, dX_new ∣ x := fun x hx => by
          have hx' := 𝒜.mp hx
          have h1 := hdX_dvd x hx'.1
          have h2 : p ^ in_ ∣ x / dX := by rw [← hx'.2]; exact 𝓶 (x / dX) p
          rw [← 𝒦 h1]
          exact mul_dvd_mul_left dX h2
        have hdY_new_dvd : ∀ y ∈ Ys_new, dY_new ∣ y := fun y hy => by
          have hy' := 𝒜.mp hy
          have h1 := hdY_dvd y hy'.1
          have h2 : p ^ jn_ ∣ y / dY := by rw [← hy'.2]; exact 𝓶 (y / dY) p
          rw [← 𝒦 h1]
          exact mul_dvd_mul_left dY h2
        have hs_new_mem : s_new ∈ ValidStates := by
          refine 𝒜.mpr ⟨?_, hXs_new_ne, hYs_new_ne, hEs_new_ne,
            fun e he => 𝒞.mpr (𝒜.mp he).2, 𝓆 (by omega) (pow_pos hp_prime.pos in_), 𝓆 (by omega) (pow_pos hp_prime.pos jn_),
            hdX_new_dvd, hdY_new_dvd, ?_⟩
          · obtain ⟨x0, hx0⟩ := hXs_new_ne
            obtain ⟨y0, hy0⟩ := hYs_new_ne
            have hdX_le : dX_new ≤ MX :=
              (𝓄 (hX0 x0 (hXs_sub (𝒜.mp hx0).1)).1 (hdX_new_dvd x0 hx0)).trans
                (𝓭 (f := id) (hXs_sub (𝒜.mp hx0).1))
            have hdY_le : dY_new ≤ MY :=
              (𝓄 (hY0 y0 (hYs_sub (𝒜.mp hy0).1)).1 (hdY_new_dvd y0 hy0)).trans
                (𝓭 (f := id) (hYs_sub (𝒜.mp hy0).1))
            refine 𝒞.mpr ⟨𝓀.mpr ((𝒬 _ Xs).trans hXs_sub),
              𝒞.mpr ⟨𝓀.mpr ((𝒬 _ Ys).trans hYs_sub),
              𝒞.mpr ⟨𝓀.mpr ((𝒬 _ Es).trans hEs_sub0),
              𝒞.mpr ⟨𝒰.mpr ⟨𝓆 (by omega) (pow_pos hp_prime.pos in_), hdX_le⟩,
              𝒰.mpr ⟨𝓆 (by omega) (pow_pos hp_prime.pos jn_), hdY_le⟩⟩⟩⟩⟩
          · intro q hq_all0 hqdvd
            have hq_prime : q.Prime := by
              obtain ⟨u, _, hu⟩ := 𝒩.mp hq_all0
              exact 𝒳 hu
            have hmul_eq : dX_new * dY_new = (dX * dY) * p ^ (in_ + jn_) := by
              dsimp only [dX_new, dY_new]; rw [pow_add]; ring
            rw [hmul_eq] at hqdvd
            rcases hq_prime.dvd_mul.mp hqdvd with hq1 | hq2
            · have ⟨h1, h2⟩ := hdisj q hq_all0 hq1
              refine ⟨fun x hx hdiv => ?_, fun y hy hdiv => ?_⟩
              · rw [← 𝓛] at hdiv
                have hpi_dvd : p ^ in_ ∣ x / dX := by
                  rw [← (𝒜.mp hx).2]; exact 𝓶 _ p
                exact h1 x (𝒜.mp hx).1 (hdiv.trans (𝔋 hpi_dvd))
              · rw [← 𝓛] at hdiv
                have hpj_dvd : p ^ jn_ ∣ y / dY := by
                  rw [← (𝒜.mp hy).2]; exact 𝓶 _ p
                exact h2 y (𝒜.mp hy).1 (hdiv.trans (𝔋 hpj_dvd))
            · have hqp : q = p := (𝕬 hq_prime hp_prime).mp (hq_prime.dvd_of_dvd_pow hq2)
              refine ⟨fun x hx hdiv => ?_, fun y hy hdiv => ?_⟩
              · rw [hqp, ← 𝓛] at hdiv
                have hx' := 𝒜.mp hx
                have hpi_dvd : p ^ in_ ∣ x / dX := by rw [← hx'.2]; exact 𝓶 _ p
                have hxd_pos : 0 < x / dX := 𝓸 (𝓄 (hX0 x (hXs_sub hx'.1)).1 (hdX_dvd x hx'.1)) (𝔯 zero_lt_one hdX1)
                have hsucc : p ^ (in_ + 1) ∣ x / dX := by
                  rw [pow_succ, ← 𝒦 hpi_dvd]; exact mul_dvd_mul_left _ hdiv
                have := (hp_prime.pow_dvd_iff_le_factorization hxd_pos.ne').mp hsucc
                omega
              · rw [hqp, ← 𝓛] at hdiv
                have hy' := 𝒜.mp hy
                have hpj_dvd : p ^ jn_ ∣ y / dY := by rw [← hy'.2]; exact 𝓶 _ p
                have hyd_pos : 0 < y / dY := 𝓸 (𝓄 (hY0 y (hYs_sub hy'.1)).1 (hdY_dvd y hy'.1)) (𝔯 zero_lt_one hdY1)
                have hsucc : p ^ (jn_ + 1) ∣ y / dY := by
                  rw [pow_succ, ← 𝒦 hpj_dvd]; exact mul_dvd_mul_left _ hdiv
                have := (hp_prime.pow_dvd_iff_le_factorization hyd_pos.ne').mp hsucc
                omega
        -- Compare cardinalities of Xs_new, Ys_new, Es_new with Xi, Yj, Eij
        have hXs_new_card : Xs_new.card = (Xi (in_ : ℤ)).card := by
          rw [hXi_eq, ← hXs_new_img]
          refine (𝒭 fun x1 hx1 x2 hx2 h => ?_).symm
          have h1 := hdX_dvd x1 (𝒜.mp hx1).1
          have h2 := hdX_dvd x2 (𝒜.mp hx2).1
          calc x1 = dX * (x1 / dX) := (𝒦 h1).symm
            _ = dX * (x2 / dX) := by rw [h]
            _ = x2 := 𝒦 h2
        have hYs_new_card : Ys_new.card = (Yj (jn_ : ℤ)).card := by
          rw [hYj_eq, ← hYs_new_img]
          refine (𝒭 fun y1 hy1 y2 hy2 h => ?_).symm
          have h1 := hdY_dvd y1 (𝒜.mp hy1).1
          have h2 := hdY_dvd y2 (𝒜.mp hy2).1
          calc y1 = dY * (y1 / dY) := (𝒦 h1).symm
            _ = dY * (y2 / dY) := by rw [h]
            _ = y2 := 𝒦 h2
        have hEs_new_card : Es_new.card = (Eij (in_ : ℤ) (jn_ : ℤ)).card := by
          have himg : Es_new.image (fun e => (e.1 / dX, e.2 / dY)) = Eij (in_ : ℤ) (jn_ : ℤ) := by
            rw [hEij_eq]
            ext e
            simp only [Es_new, Xs_new, Ys_new, E, scE, X, scX, Y, scY, 𝒠, 𝒜]
            constructor
            · rintro ⟨e0, ⟨he0, ⟨hx0, hfx⟩, ⟨hy0, hfy⟩⟩, rfl⟩
              exact ⟨⟨e0, he0, rfl⟩, ⟨⟨e0.1, hx0, rfl⟩, hfx⟩, ⟨⟨e0.2, hy0, rfl⟩, hfy⟩⟩
            · rintro ⟨⟨e0, he0, rfl⟩, ⟨_, hfx⟩, ⟨_, hfy⟩⟩
              have he0' := 𝒞.mp (hEs_sub he0)
              exact ⟨e0, ⟨he0, ⟨he0'.1, hfx⟩, ⟨he0'.2, hfy⟩⟩, rfl⟩
          rw [← himg]
          refine (𝒭 fun e1 he1 e2 he2 h => ?_).symm
          have he1' := 𝒞.mp (hEs_sub (𝒜.mp he1).1)
          have he2' := 𝒞.mp (hEs_sub (𝒜.mp he2).1)
          have h1 : e1.1 / dX = e2.1 / dX := congrArg Prod.fst h
          have h2 : e1.2 / dY = e2.2 / dY := congrArg Prod.snd h
          ext
          · calc e1.1 = dX * (e1.1 / dX) := (𝒦 (hdX_dvd _ he1'.1)).symm
              _ = dX * (e2.1 / dX) := by rw [h1]
              _ = e2.1 := 𝒦 (hdX_dvd _ he2'.1)
          · calc e1.2 = dY * (e1.2 / dY) := (𝒦 (hdY_dvd _ he1'.2)).symm
              _ = dY * (e2.2 / dY) := by rw [h2]
              _ = e2.2 := 𝒦 (hdY_dvd _ he2'.2)
        have hmax_le_s := hsmax_max s_new hs_new_mem
        -- Relate score s_new to score smax and call mp_slice_algebra!
        have hαpos : 0 < α in_ := div_pos (by exact_mod_cast hXs_new_card ▸ hXs_new_ne.card_pos) hXpos
        have hβpos : 0 < β jn_ := div_pos (by exact_mod_cast hYs_new_card ▸ hYs_new_ne.card_pos) hYpos
        have hμpos : 0 < μ (in_, jn_) := div_pos (by exact_mod_cast hEs_new_card ▸ hEs_new_ne.card_pos) hEpos
        have hXicard_eq : ((Xi (in_ : ℤ)).card : ℝ) = (X.card : ℝ) * α in_ := by
          dsimp only [α]; exact (mul_div_cancel₀ _ hXpos.ne').symm
        have hYjcard_eq : ((Yj (jn_ : ℤ)).card : ℝ) = (Y.card : ℝ) * β jn_ := by
          dsimp only [β]; exact (mul_div_cancel₀ _ hYpos.ne').symm
        have hEijcard_eq : ((Eij (in_ : ℤ) (jn_ : ℤ)).card : ℝ) = (E.card : ℝ) * μ (in_, jn_) := by
          dsimp only [μ]; exact (mul_div_cancel₀ _ hEpos.ne').symm
        have hXY_new : (Xs_new.card : ℝ) * (Ys_new.card : ℝ) = (X.card : ℝ) * (Y.card : ℝ) * (α in_ * β jn_) := by
          rw [hXs_new_card, hYs_new_card, hXicard_eq, hYjcard_eq]; ring
        have hρ_new : (Es_new.card : ℝ) / ((Xs_new.card : ℝ) * (Ys_new.card : ℝ)) =
            ρ * (μ (in_, jn_) / (α in_ * β jn_)) := by
          rw [hEs_new_card, hEijcard_eq, hXY_new, hρ_def]; exact mul_div_mul_comm _ _ _ _
        have hz_new : ((Xs_new.card : ℝ) * (Ys_new.card : ℝ)) / ((X0.card : ℝ) * (Y0.card : ℝ)) =
            z * (α in_ * β jn_) := by
          rw [hXY_new, hz_def]; exact mul_div_right_comm _ _ _
        have hgcd_new : Nat.gcd dX_new dY_new = Nat.gcd dX dY * p ^ min in_ jn_ :=
          gcd_mul_pow_eq (by omega) (by omega) hp_prime hp_ndvd_dX hp_ndvd_dY
        have hratio_new : (D0 / (Nat.gcd dX_new dY_new : ℝ)) ^ 2 /
            ((A0 / (dX_new : ℝ)) * (B0 / (dY_new : ℝ))) =
            (D ^ 2 / (A * B)) * (p : ℝ) ^ ((in_ : ℤ) - (jn_ : ℤ)).natAbs := by
          rw [hgcd_new]
          have h1 : D0 / ((Nat.gcd dX dY * p ^ min in_ jn_ : ℕ) : ℝ) = D / (p : ℝ) ^ min in_ jn_ := by
            push_cast; dsimp only [D]; rw [div_div]
          have h2 : A0 / (dX_new : ℝ) = A / (p : ℝ) ^ in_ := by
            dsimp only [dX_new, A]; push_cast; rw [div_div]
          have h3 : B0 / (dY_new : ℝ) = B / (p : ℝ) ^ jn_ := by
            dsimp only [dY_new, B]; push_cast; rw [div_div]
          rw [h1, h2, h3]; exact hratio
        have hsml_le : (smlPrimes p0 Xbar Ybar).card + (if p ≤ p0 then 1 else 0) ≤ r := by
          rw [hr_def]
          by_cases hple : p ≤ p0
          · rw [if_pos hple]
            have hsub : smlPrimes p0 Xbar Ybar ⊆ (smlPrimes p0 X Y).erase p := fun q hq => by
              have hq' := 𝒜.mp hq
              have hq2 := 𝒺.mp (hall_sub hq'.1)
              exact 𝒺.mpr ⟨hq2.1, 𝒜.mpr ⟨hq2.2, hq'.2⟩⟩
            have hp_sml : p ∈ smlPrimes p0 X Y := 𝒜.mpr ⟨hp_all, hple⟩
            have hle := 𝒧 hsub
            have hlt := 𝕩 hp_sml
            omega
          · rw [if_neg hple, add_zero]
            refine 𝒧 fun q hq => ?_
            have hq' := 𝒜.mp hq
            exact 𝒜.mpr ⟨(𝒺.mp (hall_sub hq'.1)).2, hq'.2⟩
        have hpow_cmp : (2000 : ℝ) ^ (smlPrimes p0 Xbar Ybar).card * (2000 : ℝ) ^ (if p ≤ p0 then 1 else 0) ≤
            (2000 : ℝ) ^ r := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hsml_le
        have hscore_new_eq : score s_new =
            ((X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B))) *
            ((ρ * (μ (in_, jn_) / (α in_ * β jn_))) ^ (5 / 2 : ℝ) * (α in_ * β jn_) *
              (p : ℝ) ^ ((in_ : ℤ) - (jn_ : ℤ)).natAbs * (z * (α in_ * β jn_)) ^ (1 / 20 : ℝ)) /
            (2000 : ℝ) ^ (smlPrimes p0 Xbar Ybar).card := by
          dsimp only [score, s_new]
          rw [hscX_new, hscY_new, hρ_new, hz_new, mul_assoc ((ρ * _) ^ _), hXY_new, hratio_new]
          ring
        rw [hscore_new_eq, hscore_eq] at hmax_le_s
        have hM_pos : 0 < (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) :=
          mul_pos (mul_pos hXpos hYpos) (div_pos (pow_pos hDpos 2) (mul_pos hApos hBpos))
        have hKnew_pos : 0 < (2000 : ℝ) ^ (smlPrimes p0 Xbar Ybar).card := pow_pos (by norm_num) _
        have hKr_pos : 0 < (2000 : ℝ) ^ r := pow_pos (by norm_num) _
        have hKstep_pos : 0 < (2000 : ℝ) ^ (if p ≤ p0 then 1 else 0) := pow_pos (by norm_num) _
        have hmain_le : (ρ * (μ (in_, jn_) / (α in_ * β jn_))) ^ (5 / 2 : ℝ) * (α in_ * β jn_) *
            (p : ℝ) ^ ((in_ : ℤ) - (jn_ : ℤ)).natAbs * (z * (α in_ * β jn_)) ^ (1 / 20 : ℝ) *
            (2000 : ℝ) ^ (if p ≤ p0 then 1 else 0) ≤
            ρ ^ (5 / 2 : ℝ) * z ^ (1 / 20 : ℝ) := by
          have h1 := (div_le_div_iff₀ hKnew_pos hKr_pos).mp hmax_le_s
          have h2 : ((X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B))) * (2000 : ℝ) ^ r *
              ((ρ * (μ (in_, jn_) / (α in_ * β jn_))) ^ (5 / 2 : ℝ) * (α in_ * β jn_) *
                (p : ℝ) ^ ((in_ : ℤ) - (jn_ : ℤ)).natAbs * (z * (α in_ * β jn_)) ^ (1 / 20 : ℝ) *
                (2000 : ℝ) ^ (if p ≤ p0 then 1 else 0)) ≤
              ((X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B))) * (2000 : ℝ) ^ r *
              (ρ ^ (5 / 2 : ℝ) * z ^ (1 / 20 : ℝ)) := by
            have hrhs_eq : ρ ^ (5 / 2 : ℝ) * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) *
                z ^ (1 / 20 : ℝ) * (2000 : ℝ) ^ (smlPrimes p0 Xbar Ybar).card =
                ((X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B))) *
                (ρ ^ (5 / 2 : ℝ) * z ^ (1 / 20 : ℝ)) * (2000 : ℝ) ^ (smlPrimes p0 Xbar Ybar).card := by ring
            have hmul := mul_le_mul_of_nonneg_right h1 hKstep_pos.le
            calc _ = ((X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) *
                    ((ρ * (μ (in_, jn_) / (α in_ * β jn_))) ^ (5 / 2 : ℝ) * (α in_ * β jn_) *
                      (p : ℝ) ^ ((in_ : ℤ) - (jn_ : ℤ)).natAbs * (z * (α in_ * β jn_)) ^ (1 / 20 : ℝ)) *
                    (2000 : ℝ) ^ r) * (2000 : ℝ) ^ (if p ≤ p0 then 1 else 0) := by ring
              _ ≤ (ρ ^ (5 / 2 : ℝ) * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) *
                    z ^ (1 / 20 : ℝ) * (2000 : ℝ) ^ (smlPrimes p0 Xbar Ybar).card) *
                    (2000 : ℝ) ^ (if p ≤ p0 then 1 else 0) := hmul
              _ = ((X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B))) *
                    (ρ ^ (5 / 2 : ℝ) * z ^ (1 / 20 : ℝ)) *
                    ((2000 : ℝ) ^ (smlPrimes p0 Xbar Ybar).card * (2000 : ℝ) ^ (if p ≤ p0 then 1 else 0)) := by
                    rw [hrhs_eq]; ring
              _ ≤ ((X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B))) *
                    (ρ ^ (5 / 2 : ℝ) * z ^ (1 / 20 : ℝ)) * (2000 : ℝ) ^ r :=
                    mul_le_mul_of_nonneg_left hpow_cmp
                      (mul_nonneg hM_pos.le (mul_nonneg (𝒥 hρpos.le _) (𝒥 hzpos.le _)))
              _ = _ := by ring
          exact le_of_mul_le_mul_left h2 (mul_pos hM_pos hKr_pos)
        have halg := mp_slice_algebra hρpos hzpos hαpos hβpos hμpos hp_pos hKstep_pos hmain_le
        have hcp_eq : ((2000 : ℝ) ^ (if p ≤ p0 then 1 else 0)) ^ (-(2 / 5 : ℝ)) = c_p := by
          dsimp only [c_p]; split_ifs <;> simp only [pow_one, pow_zero, 𝕍]
        rw [hcp_eq, ← hlam_def] at halg
        exact halg
      · have hzero : μ (i, j) = 0 := by
          dsimp only [μ]
          rw [𝒾.mp hEij, 𝔚, 𝔎, zero_div]
        rw [hzero]
        exact mul_nonneg (mul_nonneg hcp0.le (pow_nonneg hlam0.le _))
          (𝒥 (mul_nonneg (hα0 i hiS) (hβ0 j hjS)) _)
    obtain ⟨hcp_ge, k, hkS, hconc_bd⟩ := hCQ S α β μ hα0 hβ0 hα1 hβ1 hμ0 hμ1 hcp0 hcp1 hlam0 hlam1 hμ_bd
    have hp_gt : p0 < p := by
      by_contra hle
      push Not at hle
      rw [hcp_def, if_pos hle] at hcp_ge
      have h2000 : (2000 : ℝ) ^ (-(2 / 5 : ℝ)) < 1 / 9 := by
        rw [𝓢 (by norm_num), one_div, inv_lt_inv₀ (by positivity) (by norm_num)]
        have hpow : (9 : ℝ) ^ (5 : ℕ) < (2000 : ℝ) ^ (2 : ℕ) := by norm_num
        have h5 : (9 : ℝ) ^ (5 : ℝ) < ((2000 : ℝ) ^ (2 / 5 : ℝ)) ^ (5 : ℝ) := by
          rw [← 𝒯 (by norm_num), show (2 / 5             : ℝ) * 5 = 2 by norm_num]
          exact_mod_cast hpow
        have hroot := 𝖕 (by positivity) h5 (by norm_num                 : (0 : ℝ) < 1 / 5)
        rwa [← 𝒯 (by norm_num), ← 𝒯 (by positivity),
          show (5 : ℝ) * (1 / 5) = 1 by norm_num, 𝒴, 𝒴] at hroot
      linarith
    obtain ⟨kp, _, rfl⟩ := 𝒠.mp hkS
    refine ⟨hp_gt, kp, ?_⟩
    have hlam_exp : lam ^ (2 * (50 / 21 : ℝ) - 2) = (p : ℝ) ^ (-(1 + 11 / 105 : ℝ)) := by
      rw [hlam_def, ← 𝒯 hp_pos.le]; congr 1; norm_num
    rw [hlam_exp] at hconc_bd
    have hfilt_eq : (((E.filter (fun e => ¬ (((e.1.factorization p : ℤ) - (kp : ℤ)).natAbs +
        ((e.2.factorization p : ℤ) - (kp : ℤ)).natAbs ≤ 1))).card : ℝ) / (E.card : ℝ)) =
        ∑ q ∈ (S ×ˢ S).filter (fun q => 2 ≤ (q.1 - (kp : ℤ)).natAbs + (q.2 - (kp : ℤ)).natAbs), μ q := by
      simp only [μ, ← 𝓯]
      congr 1
      let Ebad := E.filter (fun e => ¬ (((e.1.factorization p : ℤ) - (kp : ℤ)).natAbs +
        ((e.2.factorization p : ℤ) - (kp : ℤ)).natAbs ≤ 1))
      let Stail := (S ×ˢ S).filter (fun q => 2 ≤ (q.1 - (kp : ℤ)).natAbs + (q.2 - (kp : ℤ)).natAbs)
      have hmaps : ∀ e ∈ Ebad, ((e.1.factorization p : ℤ), (e.2.factorization p : ℤ)) ∈ Stail := fun e he => by
        have he' := 𝒜.mp he
        have hmem := 𝒞.mp (hEsub he'.1)
        exact 𝒜.mpr ⟨𝒞.mpr ⟨hX_maps _ hmem.1, hY_maps _ hmem.2⟩, by omega⟩
      have hN : Ebad.card = ∑ q ∈ Stail, (Eij q.1 q.2).card := by
        rw [𝒷
          (f := fun e : ℕ × ℕ => ((e.1.factorization p : ℤ), (e.2.factorization p : ℤ)))
          (s := Ebad) (t := Stail) (fun e he => hmaps e he)]
        refine 𝒢 rfl fun q hq => ?_
        have hq' := 𝒜.mp hq
        congr 1; ext e
        simp only [Ebad, Eij, Xi, Yj, 𝒜, Prod.ext_iff]
        constructor
        · rintro ⟨⟨he, _⟩, h1', h2'⟩
          have hmem := 𝒞.mp (hEsub he)
          exact ⟨he, ⟨hmem.1, h1'⟩, ⟨hmem.2, h2'⟩⟩
        · rintro ⟨he, ⟨_, h1'⟩, ⟨_, h2'⟩⟩
          refine ⟨⟨he, ?_⟩, h1', h2'⟩
          rw [h1', h2']; omega
      have hNR : (Ebad.card : ℝ) = ∑ q ∈ Stail, ((Eij q.1 q.2).card : ℝ) := by exact_mod_cast hN
      exact hNR
    rw [← hfilt_eq, div_le_iff₀ hEpos] at hconc_bd
    exact hconc_bd
  -- Step 3-4: Delegate to mp_extract_box_of_local!
  have hY_ratio : z * (Y0.card : ℝ) ≤ (Y.card : ℝ) := by
    have hXle : (X.card : ℝ) ≤ (X0.card : ℝ) := by
      exact_mod_cast hX_card ▸ 𝒧 hXs_sub
    rw [hz_def]
    have h1 : (X.card : ℝ) * (Y.card : ℝ) / ((X0.card : ℝ) * (Y0.card : ℝ)) * (Y0.card : ℝ) =
        ((X.card : ℝ) / (X0.card : ℝ)) * (Y.card : ℝ) := by
      rw [mul_div_mul_comm, mul_assoc, div_mul_cancel₀ _ hY0pos.ne']
    rw [h1]
    have hdiv : (X.card : ℝ) / (X0.card : ℝ) ≤ 1 := (div_le_one hX0pos).mpr hXle
    calc ((X.card : ℝ) / (X0.card : ℝ)) * (Y.card : ℝ) ≤ 1 * (Y.card : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv hYpos.le
      _ = (Y.card : ℝ) := one_mul _
  have hF0_le_Q : F0 ≤ ρ ^ 2 * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) := by
    have hFmax_le : score (Xs, Ys, Es, dX, dY) ≤ ρ ^ 2 * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) := by
      rw [hscore_eq]
      have h2000_ge1 : (1 : ℝ) ≤ (2000 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      have hρ2 : ρ ^ (5 / 2 : ℝ) ≤ ρ ^ (2 : ℝ) := 𝓘 hρpos hρle1 (by norm_num)
      rw [𝕮] at hρ2
      have hz1 : z ^ (1 / 20 : ℝ) ≤ 1 := 𝔥 hzpos.le hzle1 (by norm_num)
      have h1 : ρ ^ (5 / 2 : ℝ) * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) * z ^ (1 / 20 : ℝ) ≤
          ρ ^ 2 * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) := by
        have hstep1 : ρ ^ (5 / 2 : ℝ) * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) ≤
            ρ ^ 2 * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) := by
          have hnn : 0 ≤ (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) :=
            mul_nonneg (mul_nonneg hXpos.le hYpos.le) (div_nonneg (sq_nonneg _) (mul_nonneg hApos.le hBpos.le))
          have hm := mul_le_mul_of_nonneg_right hρ2 hnn
          linarith
        have hrhs_nn : 0 ≤ ρ ^ 2 * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hXpos.le) hYpos.le)
            (div_nonneg (sq_nonneg _) (mul_nonneg hApos.le hBpos.le))
        calc ρ ^ (5 / 2 : ℝ) * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) * z ^ (1 / 20 : ℝ)
            ≤ (ρ ^ 2 * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B))) * 1 :=
              mul_le_mul hstep1 hz1 (𝒥 hzpos.le _) hrhs_nn
          _ = ρ ^ 2 * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) := mul_one _
      have hnum_nn : 0 ≤ ρ ^ (5 / 2 : ℝ) * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) * z ^ (1 / 20 : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (𝒥 hρpos.le _) hXpos.le) hYpos.le)
          (div_nonneg (sq_nonneg _) (mul_nonneg hApos.le hBpos.le))) (𝒥 hzpos.le _)
      exact (div_le_self hnum_nn h2000_ge1).trans h1
    exact hF0_le_max.trans hFmax_le
  exact mp_extract_box_of_local hApos hBpos hDpos hF0pos hK0pos hCQ_pos hp0_tail
    hXne hYne hEne hEsub hXbd hYbd hEbd (by omega : 0 < dY) hYs_sub hdY_dvd rfl
    hρ_def hρpos hY_ratio hρ_lb hz_lb hF0_le_Q hlocal

end MPExtraction

section MPLinearTypeI

private lemma schur_exp_bound {J : ℕ} (f g : ℕ → ℝ) (_hf : ∀ j, 0 ≤ f j) (_hg : ∀ j, 0 ≤ g j)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ j ∈ 𝒝 J, ∑ k ∈ 𝒝 J, r ^ ((j : ℤ) - (k : ℤ)).natAbs * g j * f k ≤
      (1 + 2 * r / (1 - r)) * 𝒣 (∑ j ∈ 𝒝 J, g j ^ 2) * 𝒣 (∑ k ∈ 𝒝 J, f k ^ 2) := by
  let B0 : ℝ := 1 + 2 * r / (1 - r)
  have hrow : ∀ j ∈ 𝒝 J, ∑ k ∈ 𝒝 J, r ^ ((j : ℤ) - (k : ℤ)).natAbs ≤ B0 := by
    intro j _
    let M : Finset ℤ := (𝒝 J).image (fun k : ℕ => (j : ℤ) - (k : ℤ))
    have hinj : 𝓒 (fun k : ℕ => (j : ℤ) - (k : ℤ)) (𝒝 J : Set ℕ) := by
      intro k1 _ k2 _ h; dsimp only at h; omega
    have hsum : ∑ k ∈ 𝒝 J, r ^ ((j : ℤ) - (k : ℤ)).natAbs = ∑ m ∈ M, r ^ m.natAbs :=
      (𝔒 (f := fun m : ℤ => r ^ m.natAbs) (fun k1 hk1 k2 hk2 h => hinj hk1 hk2 h)).symm
    rw [hsum]
    exact sum_natAbs_pow_le hr0 hr1
  have hcol : ∀ k ∈ 𝒝 J, ∑ j ∈ 𝒝 J, r ^ ((j : ℤ) - (k : ℤ)).natAbs ≤ B0 := by
    intro k _
    let M : Finset ℤ := (𝒝 J).image (fun j : ℕ => (j : ℤ) - (k : ℤ))
    have hinj : 𝓒 (fun j : ℕ => (j : ℤ) - (k : ℤ)) (𝒝 J : Set ℕ) := by
      intro j1 _ j2 _ h; dsimp only at h; omega
    have hsum : ∑ j ∈ 𝒝 J, r ^ ((j : ℤ) - (k : ℤ)).natAbs = ∑ m ∈ M, r ^ m.natAbs :=
      (𝔒 (f := fun m : ℤ => r ^ m.natAbs) (fun j1 hj1 j2 hj2 h => hinj hj1 hj2 h)).symm
    rw [hsum]
    exact sum_natAbs_pow_le hr0 hr1
  have hcs := 𝔩 (𝒝 J ×ˢ 𝒝 J)
    (fun p => 𝒣 (r ^ ((p.1 : ℤ) - (p.2 : ℤ)).natAbs) * g p.1)
    (fun p => 𝒣 (r ^ ((p.1 : ℤ) - (p.2 : ℤ)).natAbs) * f p.2)
  have hlhs : ∑ j ∈ 𝒝 J, ∑ k ∈ 𝒝 J, r ^ ((j : ℤ) - (k : ℤ)).natAbs * g j * f k =
      ∑ p ∈ 𝒝 J ×ˢ 𝒝 J,
        (𝒣 (r ^ ((p.1 : ℤ) - (p.2 : ℤ)).natAbs) * g p.1) *
        (𝒣 (r ^ ((p.1 : ℤ) - (p.2 : ℤ)).natAbs) * f p.2) := by
    rw [𝔖]
    refine 𝒢 rfl fun j _ => 𝒢 rfl fun k _ => ?_
    have hsq : 𝒣 (r ^ ((j : ℤ) - (k : ℤ)).natAbs) * 𝒣 (r ^ ((j : ℤ) - (k : ℤ)).natAbs) =
        r ^ ((j : ℤ) - (k : ℤ)).natAbs := 𝓼 (pow_nonneg hr0 _)
    calc r ^ ((j : ℤ) - (k : ℤ)).natAbs * g j * f k
        = (𝒣 (r ^ ((j : ℤ) - (k : ℤ)).natAbs) * 𝒣 (r ^ ((j : ℤ) - (k : ℤ)).natAbs)) *
          g j * f k := by rw [hsq]
      _ = _ := by ring
  have h1 : ∑ p ∈ 𝒝 J ×ˢ 𝒝 J,
      (𝒣 (r ^ ((p.1         : ℤ) - (p.2 : ℤ)).natAbs) * g p.1) ^ 2 ≤
      B0 * ∑ j ∈ 𝒝 J, g j ^ 2 := by
    rw [𝔖, 𝒻]
    refine 𝒨 fun j hj => ?_
    have heq : ∑ k ∈ 𝒝 J, (𝒣 (r ^ ((j : ℤ) - (k : ℤ)).natAbs) * g j) ^ 2 =
        (∑ k ∈ 𝒝 J, r ^ ((j : ℤ) - (k : ℤ)).natAbs) * g j ^ 2 := by
      rw [𝓹]
      refine 𝒢 rfl fun k _ => ?_
      rw [mul_pow, 𝕴 (pow_nonneg hr0 _)]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (hrow j hj) (sq_nonneg _)
  have h2 : ∑ p ∈ 𝒝 J ×ˢ 𝒝 J,
      (𝒣 (r ^ ((p.1 : ℤ) - (p.2 : ℤ)).natAbs) * f p.2) ^ 2 ≤
      B0 * ∑ k ∈ 𝒝 J, f k ^ 2 := by
    rw [𝕫, 𝒻]
    refine 𝒨 fun k hk => ?_
    have heq : ∑ j ∈ 𝒝 J, (𝒣 (r ^ ((j : ℤ) - (k : ℤ)).natAbs) * f k) ^ 2 =
        (∑ j ∈ 𝒝 J, r ^ ((j : ℤ) - (k : ℤ)).natAbs) * f k ^ 2 := by
      rw [𝓹]
      refine 𝒢 rfl fun j _ => ?_
      rw [mul_pow, 𝕴 (pow_nonneg hr0 _)]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (hcol k hk) (sq_nonneg _)
  have hB0_nn : 0 ≤ B0 := by dsimp only [B0]; have : 0 < 1 - r := sub_pos.mpr hr1; positivity
  rw [hlhs]
  calc _ ≤ 𝒣 (B0 * ∑ j ∈ 𝒝 J, g j ^ 2) * 𝒣 (B0 * ∑ k ∈ 𝒝 J, f k ^ 2) :=
        hcs.trans (mul_le_mul (𝒶 h1) (𝒶 h2) (𝒿 _) (𝒿 _))
    _ = (𝒣 B0 * 𝒣 (∑ j ∈ 𝒝 J, g j ^ 2)) *
          (𝒣 B0 * 𝒣 (∑ k ∈ 𝒝 J, f k ^ 2)) := by
        rw [𝕊 hB0_nn, 𝕊 hB0_nn]
    _ = (𝒣 B0 * 𝒣 B0) * 𝒣 (∑ j ∈ 𝒝 J, g j ^ 2) * 𝒣 (∑ k ∈ 𝒝 J, f k ^ 2) := by ring
    _ = B0 * 𝒣 (∑ j ∈ 𝒝 J, g j ^ 2) * 𝒣 (∑ k ∈ 𝒝 J, f k ^ 2) := by
        rw [𝓼 hB0_nn]

private lemma dyadic_block_gcd_bound
    {K0 C : ℝ} (hK0pos : 0 < K0) (hCpos : 0 < C)
    (hGCD : ∀ (A B D : ℝ), 0 < A → 0 < B → 0 < D →
      ∀ (X Y : Finset ℕ) (E : Finset (ℕ × ℕ)),
        X.Nonempty → Y.Nonempty → E.Nonempty → E ⊆ X ×ˢ Y →
        (∀ x ∈ X, 0 < x ∧ A ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2 * A) →
        (∀ y ∈ Y, 0 < y ∧ B ≤ (y : ℝ) ∧ (y : ℝ) ≤ 2 * B) →
        (∀ e ∈ E, D ≤ (Nat.gcd e.1 e.2 : ℝ)) →
        let ρ : ℝ := (E.card : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))
        ρ ^ (9 / 4 : ℝ) * (X.card : ℝ) * (Y.card : ℝ) * (D ^ 2 / (A * B)) ≤ K0)
    {V : Finset ℕ} (hVpos : ∀ v ∈ V, 0 < v) (hn_pos : (0 : ℝ) < (V.card : ℝ))
    (j k : ℕ) :
    let Vj := V.filter (fun v => 2 ^ j ≤ v ∧ v < 2 ^ (j + 1))
    let Vk := V.filter (fun v => 2 ^ k ≤ v ∧ v < 2 ^ (k + 1))
    let Eall := V.offDiag.filter (fun p => (max p.1 p.2 : ℝ) ≤ C * (V.card : ℝ) * (Nat.gcd p.1 p.2 : ℝ))
    let Ejk := Eall.filter (fun e => e.1 ∈ Vj ∧ e.2 ∈ Vk)
    ((Ejk.card : ℝ) ≤ (4 * K0 * C ^ 2) ^ (4 / 9 : ℝ) * (V.card : ℝ) ^ 2 *
      ((2 : ℝ) ^ (-(4 / 9 : ℝ))) ^ ((j : ℤ) - (k : ℤ)).natAbs *
      ((Vj.card : ℝ) / (V.card : ℝ)) ^ (5 / 9 : ℝ) * ((Vk.card : ℝ) / (V.card : ℝ)) ^ (5 / 9 : ℝ)) := by
  classical
  intro Vj Vk Eall Ejk
  let n : ℕ := V.card
  let aj : ℝ := (Vj.card : ℝ) / (n : ℝ)
  let ak : ℝ := (Vk.card : ℝ) / (n : ℝ)
  let r : ℝ := (2 : ℝ) ^ (-(4 / 9 : ℝ))
  have hr0 : 0 < r := 𝓌 (by norm_num) _
  by_cases hEne : Ejk.Nonempty
  · have hXne : Vj.Nonempty := by obtain ⟨e, he⟩ := hEne; exact ⟨e.1, (𝒜.mp he).2.1⟩
    have hYne : Vk.Nonempty := by obtain ⟨e, he⟩ := hEne; exact ⟨e.2, (𝒜.mp he).2.2⟩
    let Aj : ℝ := (2 : ℝ) ^ j
    let Bk : ℝ := (2 : ℝ) ^ k
    let Djk : ℝ := max Aj Bk / (2 * C * (n : ℝ))
    have hAj : 0 < Aj := by dsimp only [Aj]; positivity
    have hBk : 0 < Bk := by dsimp only [Bk]; positivity
    have hDjk : 0 < Djk := div_pos (lt_of_lt_of_le hAj (le_max_left _ _)) (by positivity)
    have hXbd : ∀ u ∈ Vj, 0 < u ∧ Aj ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * Aj := fun u hu => by
      have hu' := 𝒜.mp hu
      refine ⟨hVpos u hu'.1, by dsimp only [Aj]; exact_mod_cast hu'.2.1, ?_⟩
      have hlt : (u : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast hu'.2.2
      rw [pow_succ, mul_comm] at hlt; exact hlt.le
    have hYbd : ∀ v ∈ Vk, 0 < v ∧ Bk ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * Bk := fun v hv => by
      have hv' := 𝒜.mp hv
      refine ⟨hVpos v hv'.1, by dsimp only [Bk]; exact_mod_cast hv'.2.1, ?_⟩
      have hlt : (v : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hv'.2.2
      rw [pow_succ, mul_comm] at hlt; exact hlt.le
    have hEbd : ∀ e ∈ Ejk, Djk ≤ (Nat.gcd e.1 e.2 : ℝ) := fun e he => by
      have he' := 𝒜.mp he
      have he_all := (𝒜.mp he'.1).2
      have hmax_le : max Aj Bk ≤ max (e.1 : ℝ) (e.2 : ℝ) :=
        max_le_max (hXbd e.1 he'.2.1).2.1 (hYbd e.2 he'.2.2).2.1
      dsimp only [Djk]
      rw [div_le_iff₀ (by positivity)]
      have h1 : max Aj Bk ≤ C * (n : ℝ) * (Nat.gcd e.1 e.2 : ℝ) := hmax_le.trans he_all
      have hnn : 0 ≤ C * (n : ℝ) * (Nat.gcd e.1 e.2 : ℝ) := by positivity
      linarith
    have hgcd := hGCD Aj Bk Djk hAj hBk hDjk Vj Vk Ejk hXne hYne hEne
      (fun e he => 𝒞.mpr (𝒜.mp he).2) hXbd hYbd hEbd
    dsimp only at hgcd
    have hratio_jk : Djk ^ 2 / (Aj * Bk) = (2 : ℝ) ^ ((j : ℤ) - (k : ℤ)).natAbs / (4 * C ^ 2 * (n : ℝ) ^ 2) := by
      dsimp only [Djk, Aj, Bk]
      have hmax_sq : (max ((2 : ℝ) ^ j) ((2 : ℝ) ^ k)) ^ 2 / ((2 : ℝ) ^ j * (2 : ℝ) ^ k) =
          (2 : ℝ) ^ ((j : ℤ) - (k : ℤ)).natAbs := by
        rcases le_total j k with hjk | hkj
        · have hle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hjk
          rw [max_eq_right hle]
          have hexp : j + ((j : ℤ) - (k : ℤ)).natAbs = k := by omega
          have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ ((j : ℤ) - (k : ℤ)).natAbs = (2 : ℝ) ^ k := by
            rw [← pow_add, hexp]
          rw [div_eq_iff (by positivity)]
          calc ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ k * (2 : ℝ) ^ k := sq _
            _ = ((2 : ℝ) ^ j * (2 : ℝ) ^ ((j : ℤ) - (k : ℤ)).natAbs) * (2 : ℝ) ^ k := by rw [hpow]
            _ = (2 : ℝ) ^ ((j : ℤ) - (k : ℤ)).natAbs * ((2 : ℝ) ^ j * (2 : ℝ) ^ k) := by ring
        · have hle : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hkj
          rw [max_eq_left hle]
          have hexp : k + ((j : ℤ) - (k : ℤ)).natAbs = j := by omega
          have hpow : (2 : ℝ) ^ k * (2 : ℝ) ^ ((j : ℤ) - (k : ℤ)).natAbs = (2 : ℝ) ^ j := by
            rw [← pow_add, hexp]
          rw [div_eq_iff (by positivity)]
          calc ((2 : ℝ) ^ j) ^ 2 = (2 : ℝ) ^ j * (2 : ℝ) ^ j := sq _
            _ = (2 : ℝ) ^ j * ((2 : ℝ) ^ k * (2 : ℝ) ^ ((j : ℤ) - (k : ℤ)).natAbs) := by rw [hpow]
            _ = (2 : ℝ) ^ ((j : ℤ) - (k : ℤ)).natAbs * ((2 : ℝ) ^ j * (2 : ℝ) ^ k) := by ring
      calc (max ((2 : ℝ) ^ j) ((2 : ℝ) ^ k) / (2 * C * (n : ℝ))) ^ 2 / ((2 : ℝ) ^ j * (2 : ℝ) ^ k)
          = ((max ((2 : ℝ) ^ j) ((2 : ℝ) ^ k)) ^ 2 / ((2 : ℝ) ^ j * (2 : ℝ) ^ k)) / (4 * C ^ 2 * (n : ℝ) ^ 2) := by
            field_simp [hCpos.ne', hn_pos.ne']; ring
        _ = (2 : ℝ) ^ ((j : ℤ) - (k : ℤ)).natAbs / (4 * C ^ 2 * (n : ℝ) ^ 2) := by rw [hmax_sq]
    rw [hratio_jk] at hgcd
    have haj_pos : 0 < aj := div_pos (by exact_mod_cast hXne.card_pos) hn_pos
    have hak_pos : 0 < ak := div_pos (by exact_mod_cast hYne.card_pos) hn_pos
    have he_pos : 0 < (Ejk.card : ℝ) / (n : ℝ) ^ 2 := div_pos (by exact_mod_cast hEne.card_pos) (pow_pos hn_pos 2)
    have hVj_eq_a : (Vj.card : ℝ) = aj * (n : ℝ) := by dsimp only [aj]; exact (div_mul_cancel₀ _ hn_pos.ne').symm
    have hVk_eq_a : (Vk.card : ℝ) = ak * (n : ℝ) := by dsimp only [ak]; exact (div_mul_cancel₀ _ hn_pos.ne').symm
    have hpow94 : ((Ejk.card : ℝ) / (n : ℝ) ^ 2) ^ (9 / 4 : ℝ) ≤
        (4 * K0 * C ^ 2) * ((2 : ℝ) ^ ((j : ℤ) - (k : ℤ)).natAbs)⁻¹ * (aj * ak) ^ (5 / 4 : ℝ) := by
      have hrew : (Ejk.card : ℝ) / ((Vj.card : ℝ) * (Vk.card : ℝ)) =
          ((Ejk.card : ℝ) / (n : ℝ) ^ 2) / (aj * ak) := by
        rw [hVj_eq_a, hVk_eq_a]; field_simp [hn_pos.ne', haj_pos.ne', hak_pos.ne']
      rw [hrew, 𝕎 he_pos.le (mul_pos haj_pos hak_pos).le, hVj_eq_a, hVk_eq_a] at hgcd
      have hcomb : (aj * ak) / (aj * ak) ^ (9 / 4 : ℝ) = ((aj * ak) ^ (5 / 4 : ℝ))⁻¹ := by
        rw [← 𝓢 (mul_pos haj_pos hak_pos).le]
        calc (aj * ak) / (aj * ak) ^ (9 / 4 : ℝ)
            = (aj * ak) ^ (1 : ℝ) / (aj * ak) ^ (9 / 4 : ℝ) := by rw [𝒴]
          _ = (aj * ak) ^ ((1 : ℝ) - 9 / 4) := (𝕌 (mul_pos haj_pos hak_pos) _ _).symm
          _ = (aj * ak) ^ (-(5 / 4 : ℝ)) := by norm_num
      have hlhs_eq : ((Ejk.card : ℝ) / (n : ℝ) ^ 2) ^ (9 / 4 : ℝ) / (aj * ak) ^ (9 / 4 : ℝ) *
          (aj * (n : ℝ)) * (ak * (n : ℝ)) *
          ((2 : ℝ) ^ ((j : ℤ) - (k : ℤ)).natAbs / (4 * C ^ 2 * (n : ℝ) ^ 2)) =
          (((Ejk.card : ℝ) / (n : ℝ) ^ 2) ^ (9 / 4 : ℝ) *
            (2 : ℝ) ^ ((j : ℤ) - (k : ℤ)).natAbs) /
            ((aj * ak) ^ (5 / 4 : ℝ) * (4 * C ^ 2)) := by
        have h1 : ((Ejk.card : ℝ) / (n : ℝ) ^ 2) ^ (9 / 4 : ℝ) / (aj * ak) ^ (9 / 4 : ℝ) *
            (aj * (n : ℝ)) * (ak * (n : ℝ)) *
            ((2 : ℝ) ^ ((j : ℤ) - (k : ℤ)).natAbs / (4 * C ^ 2 * (n : ℝ) ^ 2)) =
            ((Ejk.card : ℝ) / (n : ℝ) ^ 2) ^ (9 / 4 : ℝ) *
            ((aj * ak) / (aj * ak) ^ (9 / 4 : ℝ)) *
            ((2 : ℝ) ^ ((j : ℤ) - (k : ℤ)).natAbs / (4 * C ^ 2)) := by
          have hn2 : (n : ℝ) ^ 2 ≠ 0 := (pow_pos hn_pos 2).ne'
          calc _ = ((Ejk.card : ℝ) / (n : ℝ) ^ 2) ^ (9 / 4 : ℝ) *
                ((aj * ak) / (aj * ak) ^ (9 / 4 : ℝ)) *
                ((2 : ℝ) ^ ((j : ℤ) - (k : ℤ)).natAbs / (4 * C ^ 2)) *
                ((n : ℝ) ^ 2 / (n : ℝ) ^ 2) := by ring
            _ = _ := by rw [div_self hn2, mul_one]
        rw [h1, hcomb]; ring
      have hden_pos : 0 < (aj * ak) ^ (5 / 4 : ℝ) * (4 * C ^ 2) :=
        mul_pos (𝓌 (mul_pos haj_pos hak_pos) _) (mul_pos (by norm_num) (pow_pos hCpos 2))
      rw [hlhs_eq, div_le_iff₀ hden_pos] at hgcd
      rw [show (4 * K0 * C ^ 2) * ((2 : ℝ) ^ ((j : ℤ) - (k : ℤ)).natAbs)⁻¹ * (aj * ak) ^ (5 / 4 : ℝ) =
          (K0 * ((aj * ak) ^ (5 / 4 : ℝ) * (4 * C ^ 2))) / (2 : ℝ) ^ ((j : ℤ) - (k : ℤ)).natAbs by ring]
      exact (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)).mpr hgcd
    have h49 := 𝒸 (𝒥 he_pos.le _) hpow94 (by norm_num                                : (0 : ℝ) ≤ 4 / 9)
    have h4KC_nn : 0 ≤ 4 * K0 * C ^ 2 := by positivity
    have h2inv_nn : 0 ≤ ((2 : ℝ) ^ ((j : ℤ) - (k : ℤ)).natAbs)⁻¹ := inv_nonneg.mpr (pow_nonneg (by norm_num) _)
    have hajak_nn : 0 ≤ (aj * ak) ^ (5 / 4 : ℝ) := 𝒥 (mul_pos haj_pos hak_pos).le _
    rw [← 𝒯 he_pos.le, show (9 / 4 : ℝ) * (4 / 9) = 1 by norm_num, 𝒴, 𝓎 (mul_nonneg h4KC_nn h2inv_nn) hajak_nn, 𝓎 h4KC_nn h2inv_nn] at h49
    have hr_pow : (((2 : ℝ) ^ ((j : ℤ) - (k : ℤ)).natAbs)⁻¹) ^ (4 / 9 : ℝ) =
        r ^ ((j : ℤ) - (k : ℤ)).natAbs := by
      dsimp only [r]
      rw [𝔲 (pow_nonneg (by norm_num) _), ← 𝓢 (pow_nonneg (by norm_num) _),
          ← 𝓂 (2 : ℝ), ← 𝒯 (by norm_num),
          ← 𝓂 ((2 : ℝ) ^ _), ← 𝒯 (by norm_num)]
      congr 1; ring
    have ha_pow : ((aj * ak) ^ (5 / 4 : ℝ)) ^ (4 / 9 : ℝ) = aj ^ (5 / 9 : ℝ) * ak ^ (5 / 9 : ℝ) := by
      rw [← 𝒯 (mul_pos haj_pos hak_pos).le, show (5 / 4 : ℝ) * (4 / 9) = 5 / 9 by norm_num, 𝓎 haj_pos.le hak_pos.le]
    rw [hr_pow, ha_pow] at h49
    rw [div_le_iff₀ (pow_pos hn_pos 2)] at h49
    dsimp only [aj, ak, r, n] at h49 ⊢
    linarith
  · rw [𝒾.mp hEne, 𝔚, 𝔎]
    have h1 : 0 ≤ (4 * K0 * C ^ 2) ^ (4 / 9 : ℝ) := 𝒥 (by positivity) _
    have h2 : 0 ≤ (V.card : ℝ) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ((2 : ℝ) ^ (-(4 / 9 : ℝ))) ^ ((j : ℤ) - (k : ℤ)).natAbs := pow_nonneg hr0.le _
    have h4 : 0 ≤ ((Vj.card : ℝ) / (V.card : ℝ)) ^ (5 / 9 : ℝ) := 𝒥 (by positivity) _
    have h5 : 0 ≤ ((Vk.card : ℝ) / (V.card : ℝ)) ^ (5 / 9 : ℝ) := 𝒥 (by positivity) _
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4) h5

set_option maxHeartbeats 1200000 in
/-- Hu-Jing Theorem 7.2: Many pairs with bounded reduced ratio force linear Type I loss. -/
theorem hu_jing_typeILoss :
    ∀ (C : ℝ), 1 ≤ C → ∀ (ε : ℝ), 0 < ε → ∃ κ > 0,
      ∀ (V : Finset ℕ), 2 ≤ V.card → (∀ v ∈ V, 0 < v) →
        ε * (V.card : ℝ) ^ 2 ≤
          ((V.offDiag.filter (fun p => p.1 < p.2 ∧
            (max p.1 p.2 : ℝ) ≤ C * (V.card : ℝ) * (Nat.gcd p.1 p.2 : ℝ))).card : ℝ) →
        κ ≤ typeILoss V (1 / (2 * (V.card : ℝ))) := by
  classical
  -- Obtain concentration, GCD bound, and rational box extraction constants once!
  have hConc : ∀ {Q : ℝ}, 2 < Q → Q < 3 → ∃ C_Q > 0,
      ∀ (S : Finset ℤ) (α β : ℤ → ℝ) (μ : ℤ × ℤ → ℝ),
        (∀ i ∈ S, 0 ≤ α i) → (∀ j ∈ S, 0 ≤ β j) →
        (∑ i ∈ S, α i = 1) → (∑ j ∈ S, β j = 1) →
        (∀ p ∈ S ×ˢ S, 0 ≤ μ p) → (∑ p ∈ S ×ˢ S, μ p = 1) →
        ∀ {c lam : ℝ}, 0 < c → c ≤ 1 → 0 < lam → lam ≤ 4 / 5 →
        (∀ i ∈ S, ∀ j ∈ S, μ (i, j) ≤ c * lam ^ (i - j).natAbs * (α i * β j) ^ (1 - 1 / Q)) →
        (1 / 9 : ℝ) ≤ c ∧
        ∃ k ∈ S, ∑ p ∈ (S ×ˢ S).filter (fun p => 2 ≤ (p.1 - k).natAbs + (p.2 - k).natAbs), μ p ≤
          C_Q * lam ^ (2 * Q - 2) := fun {Q} hQ2 hQ3 =>
    ⟨gwConst Q, gwConst_pos hQ2, fun S α β μ hα0 hβ0 hα1 hβ1 hμ0 hμ1 {_ _} hc0 hc1 hlam0 hlam1 hμ =>
      gw_concentration hQ2 hQ3 S α β μ hα0 hβ0 hα1 hβ1 hμ0 hμ1 hc0 hc1 hlam0 hlam1 hμ⟩
  obtain ⟨K0, hK0_ge, hGCD⟩ := gw_gcd_9_4 hConc
  obtain ⟨p0, _hp0_ge2, hExtract⟩ := mp_extraction hConc hK0_ge hGCD
  intro C hC ε hε
  have hCpos : 0 < C := by linarith
  have hK0pos : 0 < K0 := by linarith
  let r : ℝ := (2 : ℝ) ^ (-(4 / 9 : ℝ))
  have hr0 : 0 < r := 𝓌 (by norm_num) _
  have hr1 : r < 1 := Ŀ (by norm_num) (by norm_num)
  let B0 : ℝ := 1 + 2 * r / (1 - r)
  have hB0pos : 0 < B0 := by dsimp only [B0]; have : 0 < 1 - r := sub_pos.mpr hr1; positivity
  let LC : ℝ := (4 * K0 * C ^ 2) ^ (4 / 9 : ℝ)
  have hLCpos : 0 < LC := by dsimp only [LC]; positivity
  let η : ℝ := min (1 / 2) ((ε / (2 * LC * B0)) ^ (18 : ℕ))
  have hηpos : 0 < η := lt_min (by norm_num) (pow_pos (div_pos hε (by positivity)) 18)
  have hη_bound : 2 * LC * B0 * η ^ (1 / 18 : ℝ) ≤ ε := by
    have h1 : η ≤ (ε / (2 * LC * B0)) ^ (18 : ℕ) := min_le_right _ _
    have h2 : η ^ (1 / 18 : ℝ) ≤ ((ε / (2 * LC * B0)) ^ (18 : ℕ)) ^ (1 / 18 : ℝ) := 𝒸 hηpos.le h1 (by norm_num)
    have h3 : ((ε / (2 * LC * B0)) ^ (18 : ℕ)) ^ (1 / 18 : ℝ) = ε / (2 * LC * B0) := by
      rw [← 𝓂, ← 𝒯 (div_pos hε (by positivity)).le]; norm_num
    rw [h3] at h2
    calc 2 * LC * B0 * η ^ (1 / 18 : ℝ)
        ≤ 2 * LC * B0 * (ε / (2 * LC * B0)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ε := by field_simp [hLCpos.ne', hB0pos.ne']
  let f' : ℝ := (ε * η ^ 2) ^ (5 / 2 : ℝ) * η ^ 2 / (4 * C ^ 2 * (2000 : ℝ) ^ (p0 + 1))
  have hf'pos : 0 < f' := by dsimp only [f']; positivity
  let θ : ℝ := (η / 4) * (f' / K0) ^ (24 : ℕ)
  have hθpos : 0 < θ := by dsimp only [θ]; positivity
  let C' : ℝ := max 1 (512 / f')
  have hC'ge : 1 ≤ C' := le_max_left _ _
  obtain ⟨κ_box, hκ_box_pos, hBox⟩ := dense_rational_box hC'ge
  let n0 : ℕ := max 2 (𝖈 (2 / θ))
  have hn0_pos : (0 : ℝ) < (n0 : ℝ) := by exact_mod_cast (by omega : 0 < n0)
  let κ : ℝ := min (θ * κ_box) (1 / (C * (n0 : ℝ) ^ 2))
  have hκpos : 0 < κ := lt_min (mul_pos hθpos hκ_box_pos) (by positivity)
  refine ⟨κ, hκpos, ?_⟩
  intro V hVcard hVpos hPairs
  let n : ℕ := V.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- Case 1: Small n < n0 — use a single pair from hPairs
  by_cases hn_small : n < n0
  · let Unord := V.offDiag.filter (fun p => p.1 < p.2 ∧
      (max p.1 p.2 : ℝ) ≤ C * (n : ℝ) * (Nat.gcd p.1 p.2 : ℝ))
    have hUnord_ne : Unord.Nonempty := by
      rw [← 𝕝]
      have : (0 : ℝ) < (Unord.card : ℝ) := lt_of_lt_of_le (by positivity) hPairs
      exact_mod_cast this
    obtain ⟨p, hp⟩ := hUnord_ne
    have hp' := 𝒜.mp hp
    have hp_od := 𝓍.mp hp'.1
    have hmax : (max p.1 p.2 : ℝ) = (p.2 : ℝ) := by
      have : p.1 ≤ p.2 := hp'.2.1.le
      rw [max_eq_right (by exact_mod_cast this)]
    have hp2_le : (p.2 : ℝ) ≤ C * (n : ℝ) * (Nat.gcd p.1 p.2 : ℝ) := hmax ▸ hp'.2.2
    let M : Finset (ℕ × ℕ) := {p}
    have hmatch := typeILoss_ge_of_matching hVpos (by positivity : (0 : ℝ) ≤ 1 / (2 * (n : ℝ))) M
      (fun q hq => by
        rw [𝓚.mp hq]
        exact ⟨hp_od.1, hp_od.2.1, hp'.2.1⟩)
      (fun q1 hq1 q2 hq2 _ => by
        rw [𝓙, 𝓚] at hq1 hq2
        exact hq1.trans hq2.symm)
    rw [𝕁] at hmatch
    have hlow : 1 / (C * (n0 : ℝ) ^ 2) ≤ 2 * (1 / (2 * (n : ℝ))) * ((Nat.gcd p.1 p.2 : ℝ) / (p.2 : ℝ)) := by
      have hp2pos : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast hVpos p.2 hp_od.2.1
      have hCn_pos : 0 < C * (n : ℝ) := mul_pos hCpos hn_pos
      have hfrac : 1 / (C * (n : ℝ)) ≤ (Nat.gcd p.1 p.2 : ℝ) / (p.2 : ℝ) := by
        rw [div_le_div_iff₀ hCn_pos hp2pos]; linarith
      have hn0ge : (n : ℝ) ≤ (n0 : ℝ) := by exact_mod_cast hn_small.le
      have hCn2_pos : 0 < C * (n : ℝ) ^ 2 := mul_pos hCpos (pow_pos hn_pos 2)
      calc 1 / (C * (n0 : ℝ) ^ 2)
          ≤ 1 / (C * (n : ℝ) ^ 2) := by
            refine one_div_le_one_div_of_le hCn2_pos ?_
            have : (n : ℝ) ^ 2 ≤ (n0 : ℝ) ^ 2 := by nlinarith
            nlinarith
        _ = (1 / (n : ℝ)) * (1 / (C * (n : ℝ))) := by field_simp [hn_pos.ne', hCpos.ne']
        _ ≤ (1 / (n : ℝ)) * ((Nat.gcd p.1 p.2 : ℝ) / (p.2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hfrac (one_div_nonneg.mpr hn_pos.le)
        _ = 2 * (1 / (2 * (n : ℝ))) * ((Nat.gcd p.1 p.2 : ℝ) / (p.2 : ℝ)) := by
            rw [show 2 * (1 / (2 * (n : ℝ))) = 1 / (n : ℝ) by field_simp [hn_pos.ne']]
    exact (min_le_right _ _).trans (hlow.trans hmatch)
  -- Case 2: Large n ≥ n0
  push Not at hn_small
  let Eall := V.offDiag.filter (fun p => (max p.1 p.2 : ℝ) ≤ C * (n : ℝ) * (Nat.gcd p.1 p.2 : ℝ))
  have hEall_card : 2 * ε * (n : ℝ) ^ 2 ≤ (Eall.card : ℝ) := by
    let Elt := V.offDiag.filter (fun p => p.1 < p.2 ∧
      (max p.1 p.2 : ℝ) ≤ C * (n : ℝ) * (Nat.gcd p.1 p.2 : ℝ))
    let Egt := Elt.image Prod.swap
    have hdisj_lt_gt : Disjoint Elt Egt := by
      rw [𝔁]
      intro p hp1 hp2
      have h1 := (𝒜.mp hp1).2.1
      obtain ⟨q, hq, hswap⟩ := 𝒠.mp hp2
      have h2 := (𝒜.mp hq).2.1
      have hp1_eq : p.1 = q.2 := congrArg Prod.fst hswap.symm
      have hp2_eq : p.2 = q.1 := congrArg Prod.snd hswap.symm
      omega
    have hsub : Elt ∪ Egt ⊆ Eall := by
      intro p hp
      rcases 𝓔.mp hp with hp1 | hp2
      · have h1 := 𝒜.mp hp1
        exact 𝒜.mpr ⟨h1.1, h1.2.2⟩
      · obtain ⟨q, hq, rfl⟩ := 𝒠.mp hp2
        have hq' := 𝒜.mp hq
        have hqod := 𝓍.mp hq'.1
        refine 𝒜.mpr ⟨𝓍.mpr ⟨hqod.2.1, hqod.1, hqod.2.2.symm⟩, ?_⟩
        simpa only [Prod.swap, max_comm, 𝕸] using hq'.2.2
    have hcard_gt : Egt.card = Elt.card := 𝒭 fun _ _ _ _ h => Prod.swap_injective h
    have hleN : 2 * Elt.card ≤ Eall.card := by
      have h := 𝒧 hsub
      rw [𝔦 hdisj_lt_gt, hcard_gt] at h
      omega
    have hleR : 2 * (Elt.card : ℝ) ≤ (Eall.card : ℝ) := by exact_mod_cast hleN
    linarith
  -- Dyadic partition of V
  let J : ℕ := Nat.log 2 (V.sup id) + 1
  let Vj : ℕ → Finset ℕ := fun j => V.filter (fun v => 2 ^ j ≤ v ∧ v < 2 ^ (j + 1))
  let a : ℕ → ℝ := fun j => ((Vj j).card : ℝ) / (n : ℝ)
  let Ejk : ℕ → ℕ → Finset (ℕ × ℕ) := fun j k => Eall.filter (fun e => e.1 ∈ Vj j ∧ e.2 ∈ Vj k)
  have hV_maps : ∀ v ∈ V, Nat.log 2 v ∈ 𝒝 J := fun v hv => by
    rw [𝒹]
    have hle : v ≤ V.sup id := 𝓭 (f := id) hv
    have := Nat.log_mono_right (b := 2) hle
    omega
  have hVj_eq : ∀ j ∈ 𝒝 J, Vj j = V.filter (fun v => Nat.log 2 v = j) := by
    intro j _
    ext v
    simp only [Vj, 𝒜]
    refine and_congr_right fun hv => ?_
    have hvpos := hVpos v hv
    constructor
    · rintro ⟨h1, h2⟩
      have hge : j ≤ Nat.log 2 v := (Nat.le_log_iff_pow_le (by norm_num) hvpos.ne').mpr h1
      have hlt : Nat.log 2 v < j + 1 := (Nat.log_lt_iff_lt_pow (by norm_num) hvpos.ne').mpr h2
      omega
    · intro heq; subst heq
      exact ⟨Nat.pow_log_le_self 2 hvpos.ne', Nat.lt_pow_succ_log_self (by norm_num) v⟩
  have hsum_a : ∑ j ∈ 𝒝 J, a j = 1 := by
    simp only [a, ← 𝓯]
    rw [div_eq_one_iff_eq hn_pos.ne']
    have hN : ∑ j ∈ 𝒝 J, (Vj j).card = V.card := by
      have h1 := (𝒷
        (f := fun v : ℕ => Nat.log 2 v) (s := V) (t := 𝒝 J) (fun v hv => hV_maps v hv)).symm
      rw [← h1]
      exact 𝒢 rfl fun j hj => by rw [hVj_eq j hj]
    exact_mod_cast hN
  have ha0 : ∀ j, 0 ≤ a j := fun j => by positivity
  have ha1 : ∀ j ∈ 𝒝 J, a j ≤ 1 := fun j _ => by
    dsimp only [a]; rw [div_le_one hn_pos]
    exact_mod_cast 𝒧 (𝒬 _ V)
  have hsum_Eall : (Eall.card : ℝ) = ∑ j ∈ 𝒝 J, ∑ k ∈ 𝒝 J, ((Ejk j k).card : ℝ) := by
    have hE_maps : ∀ e ∈ Eall, (Nat.log 2 e.1, Nat.log 2 e.2) ∈ 𝒝 J ×ˢ 𝒝 J := fun e he => by
      have hod := 𝓍.mp (𝒜.mp he).1
      exact 𝒞.mpr ⟨hV_maps e.1 hod.1, hV_maps e.2 hod.2.1⟩
    have hN0 : Eall.card = ∑ p ∈ 𝒝 J ×ˢ 𝒝 J, (Ejk p.1 p.2).card := by
      rw [𝒷
        (f := fun e : ℕ × ℕ => (Nat.log 2 e.1, Nat.log 2 e.2))
        (s := Eall) (t := 𝒝 J ×ˢ 𝒝 J) (fun e he => hE_maps e he)]
      refine 𝒢 rfl fun p hp => ?_
      have hp' := 𝒞.mp hp
      congr 1; ext e
      simp only [Ejk, 𝒜, Prod.ext_iff, hVj_eq p.1 hp'.1, hVj_eq p.2 hp'.2]
      constructor
      · rintro ⟨he, h1, h2⟩
        have hod := 𝓍.mp (𝒜.mp he).1
        exact ⟨he, ⟨hod.1, h1⟩, ⟨hod.2.1, h2⟩⟩
      · rintro ⟨he, ⟨_, h1⟩, ⟨_, h2⟩⟩
        exact ⟨he, h1, h2⟩
    have hN : Eall.card = ∑ j ∈ 𝒝 J, ∑ k ∈ 𝒝 J, (Ejk j k).card := by
      simpa [𝔖] using hN0
    exact_mod_cast hN
  -- Green-Walker bound on each pair of dyadic blocks (j, k)
  have hEjk_bd : ∀ j ∈ 𝒝 J, ∀ k ∈ 𝒝 J,
      ((Ejk j k).card : ℝ) ≤ LC * (n : ℝ) ^ 2 * r ^ ((j : ℤ) - (k : ℤ)).natAbs *
        (a j) ^ (5 / 9 : ℝ) * (a k) ^ (5 / 9 : ℝ) := fun j _ k _ =>
    dyadic_block_gcd_bound hK0pos hCpos hGCD hVpos hn_pos j k
  -- Small vs large dyadic blocks via Schur's test!
  let Large := (𝒝 J).filter (fun j => η ≤ a j)
  let f : ℕ → ℝ := fun j => (a j) ^ (5 / 9 : ℝ)
  let g : ℕ → ℝ := fun j => if a j < η then (a j) ^ (5 / 9 : ℝ) else 0
  have hf_nn : ∀ j, 0 ≤ f j := fun j => 𝒥 (ha0 j) _
  have hg_nn : ∀ j, 0 ≤ g j := fun j => by dsimp only [g]; split_ifs; exact hf_nn j; exact le_rfl
  have hf_l2 : ∑ j ∈ 𝒝 J, f j ^ 2 ≤ 1 := by
    calc ∑ j ∈ 𝒝 J, f j ^ 2
        ≤ ∑ j ∈ 𝒝 J, a j := by
          refine 𝒨 fun j hj => ?_
          dsimp only [f]
          rw [← 𝓂, ← 𝒯 (ha0 j), show (5 / 9 : ℝ) * (2 : ℕ) = 10 / 9 by norm_num]
          by_cases h0 : a j = 0
          · rw [h0, 𝓩 (by norm_num)]
          · have hpos : 0 < a j := lt_of_le_of_ne (ha0 j) (Ne.symm h0)
            calc (a j) ^ (10 / 9 : ℝ) ≤ (a j) ^ (1 : ℝ) := 𝓘 hpos (ha1 j hj) (by norm_num)
              _ = a j := 𝒴 _
      _ = 1 := hsum_a
  have hg_l2 : ∑ j ∈ 𝒝 J, g j ^ 2 ≤ η ^ (1 / 9 : ℝ) := by
    calc ∑ j ∈ 𝒝 J, g j ^ 2
        ≤ ∑ j ∈ 𝒝 J, η ^ (1 / 9 : ℝ) * a j := by
          refine 𝒨 fun j _ => ?_
          dsimp only [g]
          split_ifs with hlt
          · rw [← 𝓂, ← 𝒯 (ha0 j),
                show (5 / 9 : ℝ) * (2 : ℕ) = 1 / 9 + 1 by norm_num]
            by_cases h0 : a j = 0
            · rw [h0, 𝓩 (by norm_num), mul_zero]
            · have hpos : 0 < a j := lt_of_le_of_ne (ha0 j) (Ne.symm h0)
              rw [𝓣 hpos, 𝒴]
              exact mul_le_mul_of_nonneg_right (𝒸 hpos.le hlt.le (by norm_num)) hpos.le
          · rw [sq, zero_mul]; exact mul_nonneg (𝒥 hηpos.le _) (ha0 j)
      _ = η ^ (1 / 9 : ℝ) * ∑ j ∈ 𝒝 J, a j := (𝒻 _ _ _).symm
      _ = η ^ (1 / 9 : ℝ) := by rw [hsum_a, mul_one]
  have hschur : ∑ j ∈ 𝒝 J, ∑ k ∈ 𝒝 J,
      r ^ ((j : ℤ) - (k : ℤ)).natAbs * g j * f k ≤ B0 * η ^ (1 / 18 : ℝ) := by
    have h1 := schur_exp_bound (J := J) f g hf_nn hg_nn hr0.le hr1
    have hsq_g : 𝒣 (∑ j ∈ 𝒝 J, g j ^ 2) ≤ η ^ (1 / 18 : ℝ) := by
      calc 𝒣 (∑ j ∈ 𝒝 J, g j ^ 2)
          ≤ 𝒣 (η ^ (1 / 9 : ℝ)) := 𝒶 hg_l2
        _ = (η ^ (1 / 9 : ℝ)) ^ (1 / 2 : ℝ) := 𝕖 _
        _ = η ^ (1 / 18 : ℝ) := by rw [← 𝒯 hηpos.le]; congr 1; norm_num
    have hsq_f : 𝒣 (∑ k ∈ 𝒝 J, f k ^ 2) ≤ 1 := by
      calc 𝒣 (∑ k ∈ 𝒝 J, f k ^ 2) ≤ 𝒣 1 := 𝒶 hf_l2
        _ = 1 := Ľ
    calc _ ≤ B0 * 𝒣 (∑ j ∈ 𝒝 J, g j ^ 2) * 𝒣 (∑ k ∈ 𝒝 J, f k ^ 2) := h1
      _ ≤ B0 * η ^ (1 / 18 : ℝ) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq_g hB0pos.le) hsq_f (𝒿 _) (by positivity)
      _ = B0 * η ^ (1 / 18 : ℝ) := mul_one _
  -- Bound pairs not in Large ×ˢ Large by ε n²
  have hnot_large : ∑ p ∈ (𝒝 J ×ˢ 𝒝 J) \ (Large ×ˢ Large), ((Ejk p.1 p.2).card : ℝ) ≤
      ε * (n : ℝ) ^ 2 := by
    have hpt : ∀ p ∈ (𝒝 J ×ˢ 𝒝 J) \ (Large ×ˢ Large),
        ((Ejk p.1 p.2).card : ℝ) ≤
          LC * (n : ℝ) ^ 2 * (r ^ ((p.1 : ℤ) - (p.2 : ℤ)).natAbs * g p.1 * f p.2 +
            r ^ ((p.2 : ℤ) - (p.1 : ℤ)).natAbs * g p.2 * f p.1) := by
      intro p hp
      have hp' := 𝔤.mp hp
      have hpr := 𝒞.mp hp'.1
      have hbd := hEjk_bd p.1 hpr.1 p.2 hpr.2
      have hnot : ¬ (η ≤ a p.1 ∧ η ≤ a p.2) := fun h =>
        hp'.2 (𝒞.mpr ⟨𝒜.mpr ⟨hpr.1, h.1⟩, 𝒜.mpr ⟨hpr.2, h.2⟩⟩)
      have hlt : a p.1 < η ∨ a p.2 < η := by by_contra h; push Not at h; exact hnot h
      have hsymm : ((p.2 : ℤ) - (p.1 : ℤ)).natAbs = ((p.1 : ℤ) - (p.2 : ℤ)).natAbs := by
        rw [← 𝔡, neg_sub]
      rcases hlt with h1 | h2
      · have hg1 : g p.1 = f p.1 := if_pos h1
        have hnn : 0 ≤ r ^ ((p.2 : ℤ) - (p.1 : ℤ)).natAbs * g p.2 * f p.1 :=
          mul_nonneg (mul_nonneg (pow_nonneg hr0.le _) (hg_nn p.2)) (hf_nn p.1)
        calc ((Ejk p.1 p.2).card : ℝ)
            ≤ LC * (n : ℝ) ^ 2 * (r ^ ((p.1 : ℤ) - (p.2 : ℤ)).natAbs * f p.1 * f p.2) := by
              dsimp only [f]; linarith
          _ = LC * (n : ℝ) ^ 2 * (r ^ ((p.1 : ℤ) - (p.2 : ℤ)).natAbs * g p.1 * f p.2) := by rw [hg1]
          _ ≤ LC * (n : ℝ) ^ 2 * (r ^ ((p.1 : ℤ) - (p.2 : ℤ)).natAbs * g p.1 * f p.2 +
                r ^ ((p.2 : ℤ) - (p.1 : ℤ)).natAbs * g p.2 * f p.1) := by
              refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnn) (by positivity)
      · have hg2 : g p.2 = f p.2 := if_pos h2
        have hnn : 0 ≤ r ^ ((p.1 : ℤ) - (p.2 : ℤ)).natAbs * g p.1 * f p.2 :=
          mul_nonneg (mul_nonneg (pow_nonneg hr0.le _) (hg_nn p.1)) (hf_nn p.2)
        calc ((Ejk p.1 p.2).card : ℝ)
            ≤ LC * (n : ℝ) ^ 2 * (r ^ ((p.2 : ℤ) - (p.1 : ℤ)).natAbs * f p.2 * f p.1) := by
              rw [hsymm]; dsimp only [f]; linarith
          _ = LC * (n : ℝ) ^ 2 * (r ^ ((p.2 : ℤ) - (p.1 : ℤ)).natAbs * g p.2 * f p.1) := by rw [hg2]
          _ ≤ LC * (n : ℝ) ^ 2 * (r ^ ((p.1 : ℤ) - (p.2 : ℤ)).natAbs * g p.1 * f p.2 +
                r ^ ((p.2 : ℤ) - (p.1 : ℤ)).natAbs * g p.2 * f p.1) := by
              refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hnn) (by positivity)
    calc ∑ p ∈ (𝒝 J ×ˢ 𝒝 J) \ (Large ×ˢ Large), ((Ejk p.1 p.2).card : ℝ)
        ≤ ∑ p ∈ (𝒝 J ×ˢ 𝒝 J) \ (Large ×ˢ Large),
            LC * (n : ℝ) ^ 2 * (r ^ ((p.1 : ℤ) - (p.2 : ℤ)).natAbs * g p.1 * f p.2 +
              r ^ ((p.2 : ℤ) - (p.1 : ℤ)).natAbs * g p.2 * f p.1) := 𝒨 hpt
      _ ≤ ∑ p ∈ 𝒝 J ×ˢ 𝒝 J,
            LC * (n : ℝ) ^ 2 * (r ^ ((p.1 : ℤ) - (p.2 : ℤ)).natAbs * g p.1 * f p.2 +
              r ^ ((p.2 : ℤ) - (p.1 : ℤ)).natAbs * g p.2 * f p.1) := 𝒪 𝕻 fun p _ _ =>
            mul_nonneg (by positivity) (add_nonneg
              (mul_nonneg (mul_nonneg (pow_nonneg hr0.le _) (hg_nn p.1)) (hf_nn p.2))
              (mul_nonneg (mul_nonneg (pow_nonneg hr0.le _) (hg_nn p.2)) (hf_nn p.1)))
      _ = LC * (n : ℝ) ^ 2 * ((∑ j ∈ 𝒝 J, ∑ k ∈ 𝒝 J,
              r ^ ((j : ℤ) - (k : ℤ)).natAbs * g j * f k) +
            (∑ k ∈ 𝒝 J, ∑ j ∈ 𝒝 J,
              r ^ ((k : ℤ) - (j : ℤ)).natAbs * g k * f j)) := by
          rw [← 𝒻, Ĝ, 𝔖, 𝕫]
      _ ≤ LC * (n : ℝ) ^ 2 * (B0 * η ^ (1 / 18 : ℝ) + B0 * η ^ (1 / 18 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hschur hschur) (by positivity)
      _ = (2 * LC * B0 * η ^ (1 / 18 : ℝ)) * (n : ℝ) ^ 2 := by ring
      _ ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hη_bound (sq_nonneg _)
  -- Hence Large ×ˢ Large holds at least ε n² ordered pairs
  have hlarge_sum : ε * (n : ℝ) ^ 2 ≤ ∑ p ∈ Large ×ˢ Large, ((Ejk p.1 p.2).card : ℝ) := by
    have hsub : Large ×ˢ Large ⊆ 𝒝 J ×ˢ 𝒝 J := Ğ (𝒬 _ _) (𝒬 _ _)
    have hsplit := Ė hsub (f := fun p : ℕ × ℕ => ((Ejk p.1 p.2).card : ℝ))
    have htot : ∑ p ∈ 𝒝 J ×ˢ 𝒝 J, ((Ejk p.1 p.2).card : ℝ) = (Eall.card : ℝ) := by
      rw [𝔖]; exact hsum_Eall.symm
    linarith [hEall_card, hnot_large, hsplit, htot]
  have hLarge_ne : (Large ×ˢ Large).Nonempty := by
    by_contra hemp
    rw [𝒾.mp hemp, 𝔓] at hlarge_sum
    have : (0 : ℝ) < ε * (n : ℝ) ^ 2 := by positivity
    linarith
  have hLarge_card_le : (Large.card : ℝ) ≤ 1 / η := by
    rw [le_div_iff₀ hηpos]
    calc (Large.card : ℝ) * η = ∑ _j ∈ Large, η := by simp
      _ ≤ ∑ j ∈ Large, a j := 𝒨 fun j hj => (𝒜.mp hj).2
      _ ≤ ∑ j ∈ 𝒝 J, a j := 𝒪 (𝒬 _ _) fun j _ _ => ha0 j
      _ = 1 := hsum_a
  obtain ⟨⟨j, k⟩, hjk_mem, hjk_max⟩ := 𝔗 (Large ×ˢ Large) (fun p => ((Ejk p.1 p.2).card : ℝ)) hLarge_ne
  have hjL := (𝒞.mp hjk_mem).1
  have hkL := (𝒞.mp hjk_mem).2
  have hj_large : η ≤ a j := (𝒜.mp hjL).2
  have hk_large : η ≤ a k := (𝒜.mp hkL).2
  have hejk_lb : ε * η ^ 2 * (n : ℝ) ^ 2 ≤ ((Ejk j k).card : ℝ) := by
    have hcard_sq : ((Large ×ˢ Large).card : ℝ) ≤ 1 / η ^ 2 := by
      rw [ĳ, 𝔹, show (1 : ℝ) / η ^ 2 = (1 / η) * (1 / η) by ring]
      exact mul_le_mul hLarge_card_le hLarge_card_le (𝒤 _) (by positivity)
    have hsum_le : ∑ p ∈ Large ×ˢ Large, ((Ejk p.1 p.2).card : ℝ) ≤
        ((Large ×ˢ Large).card : ℝ) * ((Ejk j k).card : ℝ) := by
      calc _ ≤ ∑ _p ∈ Large ×ˢ Large, ((Ejk j k).card : ℝ) := 𝒨 fun p hp => hjk_max p hp
        _ = ((Large ×ˢ Large).card : ℝ) * ((Ejk j k).card : ℝ) := by simp
    have h1 : ε * (n : ℝ) ^ 2 ≤ (1 / η ^ 2) * ((Ejk j k).card : ℝ) :=
      hlarge_sum.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hcard_sq (𝒤 _)))
    rw [one_div, inv_mul_eq_div, le_div_iff₀' (pow_pos hηpos 2)] at h1
    linarith
  -- Apply mp_extraction to (Vj j, Vj k, Ejk j k)!
  have hEne : (Ejk j k).Nonempty := by
    rw [← 𝕝]
    have : (0 : ℝ) < ((Ejk j k).card : ℝ) := lt_of_lt_of_le (by positivity) hejk_lb
    exact_mod_cast this
  have hXne : (Vj j).Nonempty := by obtain ⟨e, he⟩ := hEne; exact ⟨e.1, (𝒜.mp he).2.1⟩
  have hYne : (Vj k).Nonempty := by obtain ⟨e, he⟩ := hEne; exact ⟨e.2, (𝒜.mp he).2.2⟩
  let Aj : ℝ := (2 : ℝ) ^ j
  let Bk : ℝ := (2 : ℝ) ^ k
  let Djk : ℝ := max Aj Bk / (2 * C * (n : ℝ))
  have hAj : 0 < Aj := by dsimp only [Aj]; positivity
  have hBk : 0 < Bk := by dsimp only [Bk]; positivity
  have hDjk : 0 < Djk := div_pos (lt_of_lt_of_le hAj (le_max_left _ _)) (by positivity)
  have hXbd : ∀ u ∈ Vj j, 0 < u ∧ Aj ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * Aj := fun u hu => by
    have hu' := 𝒜.mp hu
    refine ⟨hVpos u hu'.1, by dsimp only [Aj]; exact_mod_cast hu'.2.1, ?_⟩
    have hlt : (u : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast hu'.2.2
    rw [pow_succ, mul_comm] at hlt; exact hlt.le
  have hYbd : ∀ v ∈ Vj k, 0 < v ∧ Bk ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * Bk := fun v hv => by
    have hv' := 𝒜.mp hv
    refine ⟨hVpos v hv'.1, by dsimp only [Bk]; exact_mod_cast hv'.2.1, ?_⟩
    have hlt : (v : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hv'.2.2
    rw [pow_succ, mul_comm] at hlt; exact hlt.le
  have hEbd : ∀ e ∈ Ejk j k, Djk ≤ (Nat.gcd e.1 e.2 : ℝ) := fun e he => by
    have he' := 𝒜.mp he
    have he_all := (𝒜.mp he'.1).2
    have hmax_le : max Aj Bk ≤ max (e.1 : ℝ) (e.2 : ℝ) :=
      max_le_max (hXbd e.1 he'.2.1).2.1 (hYbd e.2 he'.2.2).2.1
    dsimp only [Djk]; rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) hCpos) hn_pos)]
    have h1 : max Aj Bk ≤ C * (n : ℝ) * (Nat.gcd e.1 e.2 : ℝ) := hmax_le.trans he_all
    have hnn : 0 ≤ C * (n : ℝ) * (Nat.gcd e.1 e.2 : ℝ) :=
      mul_nonneg (mul_nonneg hCpos.le hn_pos.le) (𝒤 _)
    linarith
  obtain ⟨U, ξ, AU, BU, hU_sub_Vk, hU_lb_Vk, hξ_pos, hAU_pos, hBU_pos, harea_F0, hU_rep⟩ :=
    hExtract Aj Bk Djk hAj hBk hDjk (Vj j) (Vj k) (Ejk j k) hXne hYne hEne
      (fun e he => 𝒞.mpr (𝒜.mp he).2) hXbd hYbd hEbd
  -- Lower bound F0 ≥ f'
  have hVj_lb : η * (n : ℝ) ≤ ((Vj j).card : ℝ) := by
    have := mul_le_mul_of_nonneg_right hj_large hn_pos.le
    dsimp only [a] at this; rwa [div_mul_cancel₀ _ hn_pos.ne'] at this
  have hVk_lb : η * (n : ℝ) ≤ ((Vj k).card : ℝ) := by
    have := mul_le_mul_of_nonneg_right hk_large hn_pos.le
    dsimp only [a] at this; rwa [div_mul_cancel₀ _ hn_pos.ne'] at this
  have hVj_ub : ((Vj j).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast 𝒧 (𝒬 _ V)
  have hVk_ub : ((Vj k).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast 𝒧 (𝒬 _ V)
  have hρjk_lb : ε * η ^ 2 ≤ ((Ejk j k).card : ℝ) / (((Vj j).card : ℝ) * ((Vj k).card : ℝ)) := by
    rw [le_div_iff₀ (mul_pos (by exact_mod_cast hXne.card_pos) (by exact_mod_cast hYne.card_pos))]
    have hmul_ub : ((Vj j).card : ℝ) * ((Vj k).card : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
      mul_le_mul hVj_ub hVk_ub (𝒤 _) hn_pos.le
    calc ε * η ^ 2 * (((Vj j).card : ℝ) * ((Vj k).card : ℝ))
        ≤ ε * η ^ 2 * ((n : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul_ub (mul_nonneg hε.le (sq_nonneg _))
      _ = ε * η ^ 2 * (n : ℝ) ^ 2 := by ring
      _ ≤ ((Ejk j k).card : ℝ) := hejk_lb
  have hratio_lb : 1 / (4 * C ^ 2 * (n : ℝ) ^ 2) ≤ Djk ^ 2 / (Aj * Bk) := by
    dsimp only [Djk]
    have hmax_ge : Aj * Bk ≤ (max Aj Bk) ^ 2 := by
      rcases le_total Aj Bk with hle | hle
      · rw [max_eq_right hle]; nlinarith
      · rw [max_eq_left hle]; nlinarith
    have hden_nn : 0 ≤ 4 * C ^ 2 * (n : ℝ) ^ 2 * (Aj * Bk) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)) (mul_nonneg hAj.le hBk.le)
    have h1 : (Aj * Bk) / (4 * C ^ 2 * (n : ℝ) ^ 2 * (Aj * Bk)) ≤
        (max Aj Bk) ^ 2 / (4 * C ^ 2 * (n : ℝ) ^ 2 * (Aj * Bk)) :=
      div_le_div_of_nonneg_right hmax_ge hden_nn
    have h2 : (Aj * Bk) / (4 * C ^ 2 * (n : ℝ) ^ 2 * (Aj * Bk)) = 1 / (4 * C ^ 2 * (n : ℝ) ^ 2) := by
      rw [show (Aj * Bk) / (4 * C ^ 2 * (n : ℝ) ^ 2 * (Aj * Bk)) =
        (1 * (Aj * Bk)) / ((4 * C ^ 2 * (n : ℝ) ^ 2) * (Aj * Bk)) by ring]
      exact mul_div_mul_right 1 _ (mul_pos hAj hBk).ne'
    have h3 : (max Aj Bk / (2 * C * (n : ℝ))) ^ 2 / (Aj * Bk) =
        (max Aj Bk) ^ 2 / (4 * C ^ 2 * (n : ℝ) ^ 2 * (Aj * Bk)) := by
      rw [div_pow, div_div]; congr 1; ring
    rw [h3, ← h2]; exact h1
  let F0_jk : ℝ := (((Ejk j k).card : ℝ) / (((Vj j).card : ℝ) * ((Vj k).card : ℝ))) ^ (5 / 2 : ℝ) *
    ((Vj j).card : ℝ) * ((Vj k).card : ℝ) * (Djk ^ 2 / (Aj * Bk)) / (2000 : ℝ) ^ (p0 + 1)
  have hf'_le_F0 : f' ≤ F0_jk := by
    dsimp only [f', F0_jk]
    have hεη_nn : 0 ≤ ε * η ^ 2 := mul_nonneg hε.le (sq_nonneg _)
    have hρjk_nn : 0 ≤ ((Ejk j k).card : ℝ) / (((Vj j).card : ℝ) * ((Vj k).card : ℝ)) :=
      div_nonneg (𝒤 _) (mul_nonneg (𝒤 _) (𝒤 _))
    have hρpow : (ε * η ^ 2) ^ (5 / 2 : ℝ) ≤
        (((Ejk j k).card : ℝ) / (((Vj j).card : ℝ) * ((Vj k).card : ℝ))) ^ (5 / 2 : ℝ) := 𝒸 hεη_nn hρjk_lb (by norm_num)
    have hρpow_nn : 0 ≤ (((Ejk j k).card : ℝ) / (((Vj j).card : ℝ) * ((Vj k).card : ℝ))) ^ (5 / 2 : ℝ) := 𝒥 hρjk_nn _
    have h1a : (ε * η ^ 2) ^ (5 / 2 : ℝ) * (η * (n : ℝ)) ≤
        (((Ejk j k).card : ℝ) / (((Vj j).card : ℝ) * ((Vj k).card : ℝ))) ^ (5 / 2 : ℝ) * ((Vj j).card : ℝ) :=
      mul_le_mul hρpow hVj_lb (mul_nonneg hηpos.le hn_pos.le) hρpow_nn
    have h1a_nn : 0 ≤ (((Ejk j k).card : ℝ) / (((Vj j).card : ℝ) * ((Vj k).card : ℝ))) ^ (5 / 2 : ℝ) *
        ((Vj j).card : ℝ) := mul_nonneg hρpow_nn (𝒤 _)
    have h1b : (ε * η ^ 2) ^ (5 / 2 : ℝ) * (η * (n : ℝ)) * (η * (n : ℝ)) ≤
        (((Ejk j k).card : ℝ) / (((Vj j).card : ℝ) * ((Vj k).card : ℝ))) ^ (5 / 2 : ℝ) *
        ((Vj j).card : ℝ) * ((Vj k).card : ℝ) :=
      mul_le_mul h1a hVk_lb (mul_nonneg hηpos.le hn_pos.le) h1a_nn
    have h1b_nn : 0 ≤ (((Ejk j k).card : ℝ) / (((Vj j).card : ℝ) * ((Vj k).card : ℝ))) ^ (5 / 2 : ℝ) *
        ((Vj j).card : ℝ) * ((Vj k).card : ℝ) := mul_nonneg h1a_nn (𝒤 _)
    have h1 : (ε * η ^ 2) ^ (5 / 2 : ℝ) * (η * (n : ℝ)) * (η * (n : ℝ)) * (1 / (4 * C ^ 2 * (n : ℝ) ^ 2)) ≤
        (((Ejk j k).card : ℝ) / (((Vj j).card : ℝ) * ((Vj k).card : ℝ))) ^ (5 / 2 : ℝ) *
        ((Vj j).card : ℝ) * ((Vj k).card : ℝ) * (Djk ^ 2 / (Aj * Bk)) :=
      mul_le_mul h1b hratio_lb (div_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))) h1b_nn
    have h2 : (ε * η ^ 2) ^ (5 / 2 : ℝ) * (η * (n : ℝ)) * (η * (n : ℝ)) * (1 / (4 * C ^ 2 * (n : ℝ) ^ 2)) /
        (2000 : ℝ) ^ (p0 + 1) =
        (ε * η ^ 2) ^ (5 / 2 : ℝ) * η ^ 2 / (4 * C ^ 2 * (2000 : ℝ) ^ (p0 + 1)) := by
      have hn2 : (n : ℝ) ^ 2 ≠ 0 := (pow_pos hn_pos 2).ne'
      calc (ε * η ^ 2) ^ (5 / 2 : ℝ) * (η * (n : ℝ)) * (η * (n : ℝ)) * (1 / (4 * C ^ 2 * (n : ℝ) ^ 2)) /
            (2000 : ℝ) ^ (p0 + 1)
          = ((ε * η ^ 2) ^ (5 / 2 : ℝ) * η ^ 2 / (4 * C ^ 2 * (2000 : ℝ) ^ (p0 + 1))) *
            ((n : ℝ) ^ 2 / (n : ℝ) ^ 2) := by ring
        _ = (ε * η ^ 2) ^ (5 / 2 : ℝ) * η ^ 2 / (4 * C ^ 2 * (2000 : ℝ) ^ (p0 + 1)) := by
            rw [div_self hn2, mul_one]
    rw [← h2]
    exact div_le_div_of_nonneg_right h1 (pow_nonneg (by norm_num) _)
  -- Deduce |U| ≥ θ * n ≥ 2 and apply dense_rational_box!
  have hU_sub_V : U ⊆ V := hU_sub_Vk.trans (𝒬 _ V)
  have hU_lb_n : θ * (n : ℝ) ≤ (U.card : ℝ) := by
    have hpow24 : (f' / K0) ^ (24 : ℕ) ≤ (F0_jk / K0) ^ (24 : ℕ) :=
      pow_le_pow_left₀ (div_nonneg hf'pos.le hK0pos.le) (div_le_div_of_nonneg_right hf'_le_F0 hK0pos.le) 24
    have hmul24 : (f' / K0) ^ (24 : ℕ) * (η * (n : ℝ)) ≤ (F0_jk / K0) ^ (24 : ℕ) * ((Vj k).card : ℝ) :=
      mul_le_mul hpow24 hVk_lb (mul_nonneg hηpos.le hn_pos.le) (pow_nonneg (div_nonneg (hf'pos.le.trans hf'_le_F0) hK0pos.le) 24)
    calc θ * (n : ℝ)
        = (1 / 4 : ℝ) * ((f' / K0) ^ (24 : ℕ) * (η * (n : ℝ))) := by dsimp only [θ]; ring
      _ ≤ (1 / 4 : ℝ) * ((F0_jk / K0) ^ (24 : ℕ) * ((Vj k).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul24 (by norm_num)
      _ = (1 / 4 : ℝ) * (F0_jk / K0) ^ (24 : ℕ) * ((Vj k).card : ℝ) := by ring
      _ ≤ (U.card : ℝ) := hU_lb_Vk
  have hU_ge2 : 2 ≤ U.card := by
    have h2_le_θn : (2 : ℝ) ≤ θ * (n : ℝ) := by
      have hceil : 2 / θ ≤ (n0 : ℝ) := (𝕢 (2 / θ)).trans (by exact_mod_cast le_max_right 2 _)
      have hn_ge : (n0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_small
      have h1 : 2 / θ ≤ (n : ℝ) := hceil.trans hn_ge
      rwa [div_le_iff₀ hθpos, mul_comm] at h1
    have h2R : (2 : ℝ) ≤ (U.card : ℝ) := h2_le_θn.trans hU_lb_n
    exact_mod_cast h2R
  have harea_C' : (AU : ℝ) * (BU : ℝ) ≤ C' * (U.card : ℝ) := by
    have hdiv512 : 512 / F0_jk ≤ 512 / f' := div_le_div_of_nonneg_left (by norm_num) hf'pos hf'_le_F0
    calc (AU : ℝ) * (BU : ℝ)
        ≤ (512 / F0_jk) * (U.card : ℝ) := harea_F0
      _ ≤ (512 / f') * (U.card : ℝ) := mul_le_mul_of_nonneg_right hdiv512 (𝒤 _)
      _ ≤ C' * (U.card : ℝ) := mul_le_mul_of_nonneg_right (le_max_right 1 _) (𝒤 _)
  have hUpos : ∀ u ∈ U, 0 < u := fun u hu => hVpos u (hU_sub_V hu)
  have hbox_U := hBox U hU_ge2 hUpos ξ hξ_pos AU BU hAU_pos hBU_pos harea_C' hU_rep
  -- Transfer Type I loss from U at 1/(2|U|) to V at 1/(2n)!
  have hU_card_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
  have hloss : θ * κ_box ≤ typeILoss V (1 / (2 * (n : ℝ))) := by
    have h2u_pos : (0 : ℝ) < 1 / (2 * (U.card : ℝ)) := div_pos zero_lt_one (mul_pos (by norm_num) hU_card_pos)
    have h2n_nn : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) := div_nonneg zero_le_one (mul_nonneg (by norm_num) hn_pos.le)
    calc θ * κ_box
        ≤ ((U.card : ℝ) / (n : ℝ)) * κ_box := by
          refine mul_le_mul_of_nonneg_right ?_ hκ_box_pos.le
          rwa [le_div_iff₀ hn_pos]
      _ ≤ ((U.card : ℝ) / (n : ℝ)) * typeILoss U (1 / (2 * (U.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hbox_U (div_nonneg hU_card_pos.le hn_pos.le)
      _ = ((1 / (2 * (n : ℝ))) / (1 / (2 * (U.card : ℝ)))) * typeILoss U (1 / (2 * (U.card : ℝ))) := by
          congr 1; rw [div_div_div_eq, one_mul, mul_one, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
      _ = typeILoss U (1 / (2 * (n : ℝ))) :=
          (typeILoss_linear U (1 / (2 * (n : ℝ))) (1 / (2 * (U.card : ℝ))) h2u_pos.ne').symm
      _ ≤ typeILoss V (1 / (2 * (n : ℝ))) := typeILoss_mono hU_sub_V hVpos h2n_nn
  exact (min_le_left _ _).trans hloss

end MPLinearTypeI

end LRMod1Extract

/-!
Dilation Spillover Inequality (Section 4 of Hu and Jing, arXiv:2610.23790).

Self-contained formalization of:
1. Lemma 4.1: Greedy k-coloring of half-open intervals on R.
2. Lemma 4.2a: Monotonicity of union measure under center scaling (derivative-free).
3. Lemma 4.2b: Real dilation inequality for excess multiplicity integrals.
4. Lemma 4.3: Periodic lift to [0, 1) via a two-sided integer-endpoint sandwich.
5. Proposition 4.4 (dilation_spillover): Dilation spillover inequality for pVol and wVol.
-/

namespace LRMod2

open MeasureTheory Finset BigOperators

def bohrLift (v : ℕ) (δ : ℝ) : Set ℝ :=
  ⋃ m : ℤ, Set.Ico (((m : ℝ) - δ) / (v : ℝ)) (((m : ℝ) + δ) / (v : ℝ))

noncomputable def multFunc (V : Finset ℕ) (δ : ℝ) (x : ℝ) : ℕ := by
  classical
  exact (V.filter (fun v => x ∈ bohrLift v δ)).card

noncomputable def wVol (V : Finset ℕ) (δ : ℝ) : ℝ :=
  ∫ x in Set.Ico (0 : ℝ) 1, max ((multFunc V δ x : ℝ) - 1) 0

noncomputable def pVol (V : Finset ℕ) (δ : ℝ) : ℝ :=
  ∫ x in Set.Ico (0 : ℝ) 1, (multFunc V δ x : ℝ) * ((multFunc V δ x : ℝ) - 1)

section GreedyColoring

private def rLt {m : ℕ} (r : Fin m → ℝ) (i j : Fin m) : Prop :=
  r i < r j ∨ (r i = r j ∧ i < j)

private lemma rLt_irrefl {m : ℕ} (r : Fin m → ℝ) (i : Fin m) : ¬ rLt r i i := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private lemma rLt_trans {m : ℕ} (r : Fin m → ℝ) {i j k : Fin m}
    (hij : rLt r i j) (hjk : rLt r j k) : rLt r i k := by
  rcases hij with h1 | ⟨e1, h1⟩ <;> rcases hjk with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩

private lemma rLt_asymm {m : ℕ} (r : Fin m → ℝ) {i j : Fin m}
    (h : rLt r i j) : ¬ rLt r j i :=
  fun h' => rLt_irrefl r i (rLt_trans r h h')

private lemma rLt_trichotomy {m : ℕ} (r : Fin m → ℝ) {i j : Fin m} (hij : i ≠ j) :
    rLt r i j ∨ rLt r j i := by
  rcases lt_trichotomy (r i) (r j) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy i j with h' | h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact (hij h').elim
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

private lemma r_le_of_rLt {m : ℕ} (r : Fin m → ℝ) {i j : Fin m}
    (h : rLt r i j) : r i ≤ r j := by
  rcases h with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

private lemma rLt_castSucc_iff {m : ℕ} (r : Fin (m + 1) → ℝ) (i j : Fin m) :
    rLt (r ∘ Fin.castSucc) i j ↔ rLt r i.castSucc j.castSucc := by
  simp only [rLt, 𝕀, Fin.castSucc_lt_castSucc_iff]

private noncomputable def rRank {m : ℕ} (r : Fin m → ℝ) (S : Finset (Fin m)) (a : Fin m) : ℕ := by
  classical
  exact (S.filter (fun b => rLt r a b)).card

private noncomputable def topK {m : ℕ} (r : Fin m → ℝ) (k : ℕ) (S : Finset (Fin m)) :
    Finset (Fin m) := by
  classical
  exact S.filter (fun a => rRank r S a < k)

private lemma mem_topK {m : ℕ} (r : Fin m → ℝ) (k : ℕ) (S : Finset (Fin m)) (a : Fin m) :
    a ∈ topK r k S ↔ a ∈ S ∧ rRank r S a < k := by
  classical
  simp only [topK, 𝒜]

private lemma topK_subset {m : ℕ} (r : Fin m → ℝ) (k : ℕ) (S : Finset (Fin m)) :
    topK r k S ⊆ S := by
  intro a ha
  exact ((mem_topK r k S a).mp ha).1

private lemma rRank_lt_of_rLt {m : ℕ} (r : Fin m → ℝ) {S : Finset (Fin m)} {a b : Fin m}
    (hb : b ∈ S) (hab : rLt r a b) : rRank r S b < rRank r S a := by
  classical
  simp only [rRank]
  refine 𝕾 ?_
  rw [𝕟]
  · refine ⟨b, ?_, ?_⟩
    · simp only [𝒜]
      exact ⟨hb, hab⟩
    · simp only [𝒜]
      intro h
      exact rLt_irrefl r b h.2
  · intro c hc
    simp only [𝒜] at hc ⊢
    exact ⟨hc.1, rLt_trans r hab hc.2⟩

private lemma rRank_injOn {m : ℕ} (r : Fin m → ℝ) (S : Finset (Fin m)) :
    𝓒 (rRank r S) (S : Set (Fin m)) := by
  intro a ha b hb hEq
  by_contra hne
  rcases rLt_trichotomy r hne with h | h
  · exact (ne_of_lt (rRank_lt_of_rLt r hb h)) hEq.symm
  · exact (ne_of_lt (rRank_lt_of_rLt r ha h)) hEq

private lemma rRank_lt_card {m : ℕ} (r : Fin m → ℝ) {S : Finset (Fin m)} {a : Fin m}
    (ha : a ∈ S) : rRank r S a < S.card := by
  classical
  simp only [rRank]
  refine 𝕾 ?_
  rw [𝕟 (𝒬 _ _)]
  refine ⟨a, ha, ?_⟩
  simp only [𝒜]
  intro h
  exact rLt_irrefl r a h.2

private lemma image_rRank_eq_range {m : ℕ} (r : Fin m → ℝ) (S : Finset (Fin m)) :
    S.image (rRank r S) = 𝒝 S.card := by
  refine 𝓬 ?_ ?_
  · intro n hn
    obtain ⟨a, ha, rfl⟩ := 𝒠.mp hn
    exact 𝒹.mpr (rRank_lt_card r ha)
  · rw [𝖐, 𝒭 (rRank_injOn r S)]

private lemma exists_rRank_eq {m : ℕ} (r : Fin m → ℝ) {S : Finset (Fin m)} {d : ℕ}
    (hd : d < S.card) : ∃ u ∈ S, rRank r S u = d := by
  have hmem : d ∈ S.image (rRank r S) := by
    rw [image_rRank_eq_range]
    exact 𝒹.mpr hd
  exact 𝒠.mp hmem

private lemma card_topK {m : ℕ} (r : Fin m → ℝ) (k : ℕ) (S : Finset (Fin m)) :
    (topK r k S).card = min S.card k := by
  have hinj : 𝓒 (rRank r S) (topK r k S : Set (Fin m)) :=
    (rRank_injOn r S).mono (𝕑.mpr (topK_subset r k S))
  rw [← 𝒭 hinj]
  have himg : (topK r k S).image (rRank r S) = 𝒝 (min S.card k) := by
    ext n
    simp only [𝒠, mem_topK, 𝒹, lt_min_iff]
    constructor
    · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩
      exact ⟨rRank_lt_card r ha, hlt⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨a, ha, rfl⟩ := exists_rRank_eq r h1
      exact ⟨a, ⟨ha, h2⟩, rfl⟩
  rw [himg, 𝖐]

private lemma rRank_eq_of_upper {m : ℕ} (r : Fin m → ℝ) {S' A : Finset (Fin m)}
    (hsub : S' ⊆ A) (hup : ∀ a ∈ S', ∀ b ∈ A, rLt r a b → b ∈ S')
    {a : Fin m} (ha : a ∈ S') : rRank r S' a = rRank r A a := by
  classical
  simp only [rRank]
  congr 1
  ext b
  simp only [𝒜]
  exact ⟨fun ⟨hb, hlt⟩ => ⟨hsub hb, hlt⟩, fun ⟨hb, hlt⟩ => ⟨hup a ha b hb hlt, hlt⟩⟩

private lemma rRank_map_castSucc {m : ℕ} (r : Fin (m + 1) → ℝ) (S' : Finset (Fin m)) (a : Fin m) :
    rRank r (S'.map Fin.castSuccEmb) a.castSucc = rRank (r ∘ Fin.castSucc) S' a := by
  classical
  simp only [rRank]
  have heq : (S'.map Fin.castSuccEmb).filter (fun b => rLt r a.castSucc b) =
      (S'.filter (fun b => rLt (r ∘ Fin.castSucc) a b)).map Fin.castSuccEmb := by
    ext b
    simp only [𝒜, 𝓠, Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hlt⟩
      exact ⟨j, ⟨hj, (rLt_castSucc_iff r a j).mpr hlt⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hlt⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, (rLt_castSucc_iff r a j).mp hlt⟩
  rw [heq, 𝔇]

private lemma topK_map_castSucc {m : ℕ} (r : Fin (m + 1) → ℝ) (k : ℕ) (S' : Finset (Fin m)) :
    topK r k (S'.map Fin.castSuccEmb) = (topK (r ∘ Fin.castSucc) k S').map Fin.castSuccEmb := by
  ext b
  simp only [mem_topK, 𝓠, Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, hlt⟩
    rw [rRank_map_castSucc] at hlt
    exact ⟨j, ⟨hj, hlt⟩, rfl⟩
  · rintro ⟨j, ⟨hj, hlt⟩, rfl⟩
    refine ⟨⟨j, hj, rfl⟩, ?_⟩
    rw [rRank_map_castSucc]
    exact hlt

private lemma greedy_coloring_monotone :
    ∀ (m : ℕ) (l r : Fin m → ℝ), Monotone l → ∀ (k : ℕ), 0 < k →
      ∃ col : Fin m → Fin k,
        ∀ x : ℝ, 𝓒 col
            (topK r k (𝒱.filter (fun i : Fin m => x ∈ Set.Ico (l i) (r i))) :
              Set (Fin m)) := by
  intro m
  induction m with
  | zero =>
    intro l r _ k _
    refine ⟨Fin.elim0, fun x a ha => ?_⟩
    exact Fin.elim0 a
  | succ m ih =>
    intro l r hl k hk
    classical
    let l' : Fin m → ℝ := l ∘ Fin.castSucc
    let r' : Fin m → ℝ := r ∘ Fin.castSucc
    have hl' : Monotone l' := fun i j hij => hl (Fin.castSucc_le_castSucc_iff.mpr hij)
    obtain ⟨col', hcol'⟩ := ih l' r' hl' k hk
    let S : ℝ → Finset (Fin (m + 1)) := fun x =>
      𝒱.filter (fun i : Fin (m + 1) => x ∈ Set.Ico (l i) (r i))
    let S' : ℝ → Finset (Fin m) := fun x =>
      𝒱.filter (fun i : Fin m => x ∈ Set.Ico (l' i) (r' i))
    let A : Finset (Fin m) := S' (l (Fin.last m))
    have hS_not_mem : ∀ x : ℝ, x ∉ Set.Ico (l (Fin.last m)) (r (Fin.last m)) →
        S x = (S' x).map Fin.castSuccEmb := by
      intro x hx
      ext b
      simp only [S, S', 𝒜, 𝓥, true_and, 𝓠,
        Fin.castSuccEmb_apply]
      refine Fin.lastCases ?_ ?_ b
      · constructor
        · intro h; exact (hx h).elim
        · rintro ⟨j, _, hj⟩; exact (Fin.castSucc_ne_last j hj).elim
      · intro j
        constructor
        · intro h; exact ⟨j, h, rfl⟩
        · rintro ⟨i, hi, hij⟩
          have hEq : i = j := Fin.castSucc_injective m hij
          exact hEq ▸ hi
    have hS_mem : ∀ x : ℝ, x ∈ Set.Ico (l (Fin.last m)) (r (Fin.last m)) →
        S x = insert (Fin.last m) ((S' x).map Fin.castSuccEmb) := by
      intro x hx
      ext b
      simp only [S, S', 𝒜, 𝓥, true_and, 𝒽, 𝓠, Fin.castSuccEmb_apply]
      refine Fin.lastCases ?_ ?_ b
      · exact ⟨fun _ => Or.inl rfl, fun _ => hx⟩
      · intro j
        constructor
        · intro h; exact Or.inr ⟨j, h, rfl⟩
        · rintro (h | ⟨i, hi, hij⟩)
          · exact (Fin.castSucc_ne_last j h).elim
          · have hEq : i = j := Fin.castSucc_injective m hij
            exact hEq ▸ hi
    have hS'_sub_A : ∀ x : ℝ, l (Fin.last m) ≤ x → S' x ⊆ A := by
      intro x hx i hi
      simp only [S', A, 𝒜, 𝓥, true_and, 𝔙] at hi ⊢
      exact ⟨hl (Fin.le_last i.castSucc), lt_of_le_of_lt hx hi.2⟩
    have hS'_upper_A : ∀ x : ℝ, l (Fin.last m) ≤ x →
        ∀ a ∈ S' x, ∀ b ∈ A, rLt r' a b → b ∈ S' x := by
      intro x hx a ha b hb hab
      simp only [S', A, 𝒜, 𝓥, true_and, 𝔙] at ha hb ⊢
      exact ⟨le_trans (hl (Fin.le_last b.castSucc)) hx, lt_of_lt_of_le ha.2 (r_le_of_rLt r' hab)⟩
    have hsnoc_not_mem : ∀ (c_last : Fin k) (x : ℝ),
        x ∉ Set.Ico (l (Fin.last m)) (r (Fin.last m)) →
        𝓒 (Fin.snoc col' c_last) (topK r k (S x) : Set (Fin (m + 1))) := by
      intro c_last x hx
      rw [hS_not_mem x hx, topK_map_castSucc]
      intro a ha b hb hEq
      simp only [𝔫, 𝔴, 𝓙, Fin.castSuccEmb_apply] at ha hb
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨j, hj, rfl⟩ := hb
      simp only [Fin.snoc_castSucc] at hEq
      exact congrArg Fin.castSucc (hcol' x hi hj hEq)
    by_cases hA : A.card < k
    · have hlt_univ : (A.image col').card < (𝒱 : Finset (Fin k)).card := by
        calc (A.image col').card ≤ A.card := 𝔐
          _ < k := hA
          _ = (𝒱 : Finset (Fin k)).card := (𝔵 k).symm
      obtain ⟨c_last, _, hc_not⟩ := İ hlt_univ
      refine ⟨Fin.snoc col' c_last, fun x => ?_⟩
      by_cases hx : x ∈ Set.Ico (l (Fin.last m)) (r (Fin.last m))
      · refine 𝓒.mono (𝕑.mpr (topK_subset r k (S x))) ?_
        rw [hS_mem x hx]
        have hsubA : S' x ⊆ A := hS'_sub_A x hx.1
        have htop_eq : topK r' k (S' x) = S' x := by
          ext i
          simp only [mem_topK, and_iff_left_iff_imp]
          intro hi
          exact lt_trans (rRank_lt_card r' hi) (lt_of_le_of_lt (𝒧 hsubA) hA)
        have hinjS' : 𝓒 col' (S' x : Set (Fin m)) := by
          rw [← htop_eq]
          exact hcol' x
        intro a ha b hb hEq
        simp only [𝕒, 𝔫, 𝕓, 𝔴, 𝓙, Fin.castSuccEmb_apply] at ha hb
        rcases ha with rfl | ⟨i, hi, rfl⟩ <;> rcases hb with rfl | ⟨j, hj, rfl⟩
        · rfl
        · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
          exfalso
          exact hc_not (𝒠.mpr ⟨j, hsubA hj, hEq.symm⟩)
        · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
          exfalso
          exact hc_not (𝒠.mpr ⟨i, hsubA hi, hEq⟩)
        · simp only [Fin.snoc_castSucc] at hEq
          exact congrArg Fin.castSucc (hinjS' hi hj hEq)
      · exact hsnoc_not_mem c_last x hx
    · push Not at hA
      have hk1 : k - 1 < A.card := by omega
      obtain ⟨u, huA, huRank⟩ := exists_rRank_eq r' hk1
      have huTopA : u ∈ topK r' k A := (mem_topK r' k A u).mpr ⟨huA, by omega⟩
      let c_last : Fin k := col' u
      refine ⟨Fin.snoc col' c_last, fun x => ?_⟩
      by_cases hx : x ∈ Set.Ico (l (Fin.last m)) (r (Fin.last m))
      · have hsubA : S' x ⊆ A := hS'_sub_A x hx.1
        have hupA : ∀ a ∈ S' x, ∀ b ∈ A, rLt r' a b → b ∈ S' x := hS'_upper_A x hx.1
        have hrank_eq : ∀ a ∈ S' x, rRank r' (S' x) a = rRank r' A a :=
          fun a ha => rRank_eq_of_upper r' hsubA hupA ha
        by_cases hS'k : (S' x).card < k
        · refine 𝓒.mono (𝕑.mpr (topK_subset r k (S x))) ?_
          rw [hS_mem x hx]
          have hS'_sub_topA : S' x ⊆ topK r' k A := by
            intro a ha
            rw [mem_topK]
            refine ⟨hsubA ha, ?_⟩
            rw [← hrank_eq a ha]
            exact lt_trans (rRank_lt_card r' ha) hS'k
          have hu_not_S' : u ∉ S' x := by
            intro huS'
            have hlt : rRank r' (S' x) u < (S' x).card := rRank_lt_card r' huS'
            rw [hrank_eq u huS', huRank] at hlt
            omega
          have hinjTopA : 𝓒 col' (topK r' k A : Set (Fin m)) := hcol' (l (Fin.last m))
          intro a ha b hb hEq
          simp only [𝕒, 𝔫, 𝕓, 𝔴, 𝓙, Fin.castSuccEmb_apply] at ha hb
          rcases ha with rfl | ⟨i, hi, rfl⟩ <;> rcases hb with rfl | ⟨j, hj, rfl⟩
          · rfl
          · simp only [Fin.snoc_last, Fin.snoc_castSucc, c_last] at hEq
            have hju : u = j := hinjTopA huTopA (hS'_sub_topA hj) hEq
            exact (hu_not_S' (hju ▸ hj)).elim
          · simp only [Fin.snoc_last, Fin.snoc_castSucc, c_last] at hEq
            have hiu : i = u := hinjTopA (hS'_sub_topA hi) huTopA hEq
            exact (hu_not_S' (hiu ▸ hi)).elim
          · simp only [Fin.snoc_castSucc] at hEq
            exact congrArg Fin.castSucc (hinjTopA (hS'_sub_topA hi) (hS'_sub_topA hj) hEq)
        · push Not at hS'k
          have htopS'_sub : topK r' k (S' x) ⊆ topK r' k A := by
            intro a ha
            rw [mem_topK] at ha ⊢
            refine ⟨hsubA ha.1, ?_⟩
            rw [← hrank_eq a ha.1]
            exact ha.2
          have htopS'_eq : topK r' k (S' x) = topK r' k A := by
            refine 𝓬 htopS'_sub ?_
            rw [card_topK, card_topK, min_eq_right hA, min_eq_right hS'k]
          have huTopS' : u ∈ topK r' k (S' x) := htopS'_eq ▸ huTopA
          have huS' : u ∈ S' x := topK_subset r' k (S' x) huTopS'
          have huRankS' : rRank r' (S' x) u = k - 1 := (hrank_eq u huS').trans huRank
          let U : Finset (Fin m) := (S' x).filter (fun b => rLt r' u b)
          have hU_card : U.card = k - 1 := huRankS'
          have hu_not_U : u ∉ U := by
            simp only [U, 𝒜]
            intro h
            exact rLt_irrefl r' u h.2
          have hU_sub_top : U ⊆ topK r' k (S' x) := by
            intro b hb
            simp only [U, 𝒜] at hb
            rw [mem_topK]
            refine ⟨hb.1, ?_⟩
            have hlt : rRank r' (S' x) b < rRank r' (S' x) u := rRank_lt_of_rLt r' hb.1 hb.2
            omega
          have htop_eq_ins : topK r' k (S' x) = insert u U := by
            refine (𝓬 ?_ ?_).symm
            · exact 𝕷 huTopS' hU_sub_top
            · rw [card_topK, min_eq_right hS'k, 𝔉 hu_not_U, hU_card]
              omega
          have hS_card : (S x).card = (S' x).card + 1 := by
            rw [hS_mem x hx, 𝔉, 𝔇]
            simp only [𝓠, Fin.castSuccEmb_apply, not_exists, not_and]
            intro i _
            exact Fin.castSucc_ne_last i
          have htopS_card : (topK r k (S x)).card = k := by
            rw [card_topK, hS_card, min_eq_right (by omega)]
          have hne_last : Fin.last m ≠ u.castSucc := (Fin.castSucc_ne_last u).symm
          rcases rLt_trichotomy r hne_last with hlast_lt | hu_lt_last
          · have hsub_top : (topK r' k (S' x)).map Fin.castSuccEmb ⊆ topK r k (S x) := by
              intro b hb
              simp only [𝓠, Fin.castSuccEmb_apply] at hb
              obtain ⟨a, ha, rfl⟩ := hb
              rw [mem_topK]
              have haS' : a ∈ S' x := topK_subset r' k (S' x) ha
              refine ⟨?_, ?_⟩
              · rw [hS_mem x hx]
                exact 𝓡 (𝕱 Fin.castSuccEmb haS')
              · have hlast_lt_a : rLt r (Fin.last m) a.castSucc := by
                  rw [htop_eq_ins, 𝒽] at ha
                  rcases ha with rfl | haU
                  · exact hlast_lt
                  · simp only [U, 𝒜] at haU
                    exact rLt_trans r hlast_lt ((rLt_castSucc_iff r u a).mp haU.2)
                have hfilt_eq : (S x).filter (fun c => rLt r a.castSucc c) =
                    ((S' x).map Fin.castSuccEmb).filter (fun c => rLt r a.castSucc c) := by
                  rw [hS_mem x hx, į]
                  rw [if_neg (rLt_asymm r hlast_lt_a)]
                have hrank_a : rRank r (S x) a.castSucc = rRank r' (S' x) a := by
                  calc rRank r (S x) a.castSucc
                      = ((S x).filter (fun c => rLt r a.castSucc c)).card := rfl
                    _ = (((S' x).map Fin.castSuccEmb).filter (fun c => rLt r a.castSucc c)).card :=
                        congrArg Ć hfilt_eq
                    _ = rRank r (S' x |>.map Fin.castSuccEmb) a.castSucc := rfl
                    _ = rRank r' (S' x) a := rRank_map_castSucc r (S' x) a
                rw [hrank_a]
                exact ((mem_topK r' k (S' x) a).mp ha).2
            have htopS_eq : topK r k (S x) = (topK r' k (S' x)).map Fin.castSuccEmb := by
              refine (𝓬 hsub_top ?_).symm
              rw [htopS_card, 𝔇, card_topK, min_eq_right hS'k]
            rw [htopS_eq]
            intro a ha b hb hEq
            simp only [𝔫, 𝔴, 𝓙,
              Fin.castSuccEmb_apply] at ha hb
            obtain ⟨i, hi, rfl⟩ := ha
            obtain ⟨j, hj, rfl⟩ := hb
            simp only [Fin.snoc_castSucc] at hEq
            exact congrArg Fin.castSucc (hcol' x hi hj hEq)
          · have hlast_not_U : Fin.last m ∉ U.map Fin.castSuccEmb := by
              simp only [𝓠, Fin.castSuccEmb_apply, not_exists, not_and]
              intro i _
              exact Fin.castSucc_ne_last i
            have hsub_top : insert (Fin.last m) (U.map Fin.castSuccEmb) ⊆ topK r k (S x) := by
              intro b hb
              rw [𝒽] at hb
              rcases hb with rfl | hbU
              · rw [mem_topK]
                refine ⟨?_, ?_⟩
                · rw [hS_mem x hx]
                  exact 𝔜 _ _
                · have hfilt_sub : (S x).filter (fun c => rLt r (Fin.last m) c) ⊆
                      U.map Fin.castSuccEmb := by
                    intro c hc
                    simp only [𝒜] at hc
                    rw [hS_mem x hx, 𝒽] at hc
                    rcases hc.1 with rfl | hc'
                    · exact (rLt_irrefl r (Fin.last m) hc.2).elim
                    · simp only [𝓠, Fin.castSuccEmb_apply] at hc' ⊢
                      obtain ⟨j, hjS', rfl⟩ := hc'
                      refine ⟨j, ?_, rfl⟩
                      simp only [U, 𝒜]
                      exact ⟨hjS', (rLt_castSucc_iff r u j).mpr (rLt_trans r hu_lt_last hc.2)⟩
                  have hle : rRank r (S x) (Fin.last m) ≤ (U.map Fin.castSuccEmb).card := 𝒧 hfilt_sub
                  rw [𝔇, hU_card] at hle
                  omega
              · simp only [𝓠, Fin.castSuccEmb_apply] at hbU
                obtain ⟨a, haU, rfl⟩ := hbU
                have haS' : a ∈ S' x := (𝒜.mp haU).1
                have hua : rLt r' u a := (𝒜.mp haU).2
                rw [mem_topK]
                refine ⟨?_, ?_⟩
                · rw [hS_mem x hx]
                  exact 𝓡 (𝕱 Fin.castSuccEmb haS')
                · have hfilt_sub : (S x).filter (fun c => rLt r a.castSucc c) ⊆
                      insert (Fin.last m)
                        (((S' x).map Fin.castSuccEmb).filter (fun c => rLt r a.castSucc c)) := by
                    intro c hc
                    simp only [𝒜] at hc
                    rw [hS_mem x hx, 𝒽] at hc
                    rcases hc.1 with rfl | hc'
                    · exact 𝔜 _ _
                    · exact 𝓡 (𝒜.mpr ⟨hc', hc.2⟩)
                  have hle : rRank r (S x) a.castSucc ≤ rRank r' (S' x) a + 1 := by
                    calc rRank r (S x) a.castSucc
                        ≤ (insert (Fin.last m) (((S' x).map Fin.castSuccEmb).filter
                            (fun c => rLt r a.castSucc c))).card := 𝒧 hfilt_sub
                      _ ≤ (((S' x).map Fin.castSuccEmb).filter
                            (fun c => rLt r a.castSucc c)).card + 1 := 𝔌 _ _
                      _ = rRank r' (S' x) a + 1 := by
                            exact congrArg (· + 1) (rRank_map_castSucc r (S' x) a)
                  have hlt_u : rRank r' (S' x) a < rRank r' (S' x) u :=
                    rRank_lt_of_rLt r' haS' hua
                  omega
            have htopS_eq : topK r k (S x) = insert (Fin.last m) (U.map Fin.castSuccEmb) := by
              refine (𝓬 hsub_top ?_).symm
              rw [htopS_card, 𝔉 hlast_not_U, 𝔇, hU_card]
              omega
            rw [htopS_eq]
            have hinjTopS' : 𝓒 col' (topK r' k (S' x) : Set (Fin m)) := hcol' x
            intro a ha b hb hEq
            simp only [𝕒, 𝔫, 𝕓, 𝔴, 𝓙, Fin.castSuccEmb_apply] at ha hb
            rcases ha with rfl | ⟨i, hi, rfl⟩ <;> rcases hb with rfl | ⟨j, hj, rfl⟩
            · rfl
            · simp only [Fin.snoc_last, Fin.snoc_castSucc, c_last] at hEq
              have hju : u = j := hinjTopS' huTopS' (hU_sub_top hj) hEq
              exact (hu_not_U (hju ▸ hj)).elim
            · simp only [Fin.snoc_last, Fin.snoc_castSucc, c_last] at hEq
              have hiu : i = u := hinjTopS' (hU_sub_top hi) huTopS' hEq
              exact (hu_not_U (hiu ▸ hi)).elim
            · simp only [Fin.snoc_castSucc] at hEq
              exact congrArg Fin.castSucc (hinjTopS' (hU_sub_top hi) (hU_sub_top hj) hEq)
      · exact hsnoc_not_mem c_last x hx

/-- Lemma 4.1 (Greedy k-coloring of half-open intervals on R). -/
lemma greedy_interval_coloring {m : ℕ} (l r : Fin m → ℝ) {k : ℕ} (hk : 0 < k) :
    ∃ col : Fin m → Fin k,
      ∀ x : ℝ,
        ((𝒱.filter (fun i : Fin m => x ∈ Set.Ico (l i) (r i))).image col).card =
          min (𝒱.filter (fun i : Fin m => x ∈ Set.Ico (l i) (r i))).card k := by
  classical
  let σ : Equiv.Perm (Fin m) := Tuple.sort l
  have hlσ : Monotone (l ∘ σ) := Tuple.monotone_sort l
  obtain ⟨col0, hcol0⟩ := greedy_coloring_monotone m (l ∘ σ) (r ∘ σ) hlσ k hk
  refine ⟨col0 ∘ σ.symm, fun x => ?_⟩
  let S : Finset (Fin m) := 𝒱.filter (fun i : Fin m => x ∈ Set.Ico (l i) (r i))
  let S0 : Finset (Fin m) := 𝒱.filter (fun i : Fin m => x ∈ Set.Ico (l (σ i)) (r (σ i)))
  have hS_eq : S = S0.map σ.toEmbedding := by
    ext i
    simp only [S, S0, 𝒜, 𝓥, true_and, 𝓠,
      Equiv.toEmbedding_apply]
    constructor
    · intro hi
      refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
      simpa only [σ.apply_symm_apply] using hi
    · rintro ⟨j, hj, rfl⟩
      exact hj
  have himg_eq : S.image (col0 ∘ σ.symm) = S0.image col0 := by
    rw [hS_eq]
    ext c
    simp only [𝒠, 𝓠, Equiv.toEmbedding_apply, 𝕀]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j, hj, by rw [Equiv.symm_apply_apply]⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨σ j, ⟨j, hj, rfl⟩, by rw [Equiv.symm_apply_apply]⟩
  have hcard_S : S.card = S0.card := by
    rw [hS_eq, 𝔇]
  rw [himg_eq, hcard_S]
  apply le_antisymm
  · rw [le_min_iff]
    refine ⟨𝔐, ?_⟩
    calc (S0.image col0).card ≤ (𝒱 : Finset (Fin k)).card := 𝕿 _
      _ = k := 𝔵 k
  · have hsub : (topK (r ∘ σ) k S0).image col0 ⊆ S0.image col0 := Ĭ (topK_subset (r ∘ σ) k S0)
    calc min S0.card k
        = (topK (r ∘ σ) k S0).card := (card_topK (r ∘ σ) k S0).symm
      _ = ((topK (r ∘ σ) k S0).image col0).card :=
          (𝒭 (hcol0 x)).symm
      _ ≤ (S0.image col0).card := 𝒧 hsub

end GreedyColoring

section UnionMonotonicity

private lemma ico_union_ico_of_le {u v a b : ℝ} (hua : u ≤ a) (hav : a ≤ v) :
    Set.Ico u v ∪ Set.Ico a b = Set.Ico u (max v b) := by
  ext x
  simp only [𝕏, 𝔙, lt_max_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨le_trans hua h1, Or.inr h2⟩
  · rintro ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · by_cases hxv : x < v
      · exact Or.inl ⟨h1, hxv⟩
      · push Not at hxv
        exact Or.inr ⟨le_trans hav hxv, h2⟩

private lemma decompose_monotone_ico :
    ∀ (m : ℕ) (a b : Fin m → ℝ), Monotone a → (∀ i, a i < b i) →
      ∃ L : List (ℝ × ℝ),
        L.Pairwise (fun p q => q.2 ≤ p.1) ∧
        (∀ p ∈ L, p.1 < p.2) ∧
        (∀ p ∈ L, ∃ i : Fin m, p.1 = a i) ∧
        (⋃ p ∈ L, Set.Ico p.1 p.2) = (⋃ i : Fin m, Set.Ico (a i) (b i)) ∧
        (∀ i : Fin m, ∃ p ∈ L, Set.Ico (a i) (b i) ⊆ Set.Ico p.1 p.2) := by
  intro m
  induction m with
  | zero =>
    intro a b _ _
    refine ⟨[], List.Pairwise.nil, by simp, by simp, by simp, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro a b ha hab
    let a' : Fin m → ℝ := a ∘ Fin.castSucc
    let b' : Fin m → ℝ := b ∘ Fin.castSucc
    have ha' : Monotone a' := fun i j hij => ha (Fin.castSucc_le_castSucc_iff.mpr hij)
    have hab' : ∀ i, a' i < b' i := fun i => hab i.castSucc
    obtain ⟨L, hpair, hlt, hleft, hunion, hcov⟩ := ih a' b' ha' hab'
    have hunion_succ :
        (⋃ i : Fin (m + 1), Set.Ico (a i) (b i)) =
          Set.Ico (a (Fin.last m)) (b (Fin.last m)) ∪
            (⋃ i : Fin m, Set.Ico (a' i) (b' i)) := by
      ext x
      simp only [𝓱, 𝕏]
      constructor
      · rintro ⟨i, hi⟩
        exact Fin.lastCases (fun h => Or.inl h) (fun j h => Or.inr ⟨j, h⟩) i hi
      · rintro (h | ⟨j, hj⟩)
        · exact ⟨Fin.last m, h⟩
        · exact ⟨j.castSucc, hj⟩
    cases L with
    | nil =>
      refine ⟨[(a (Fin.last m), b (Fin.last m))], ?_, ?_, ?_, ?_, ?_⟩
      · exact ń _ _
      · intro p hp
        simp only [𝖒] at hp
        subst hp
        exact hab (Fin.last m)
      · intro p hp
        simp only [𝖒] at hp
        subst hp
        exact ⟨Fin.last m, rfl⟩
      · rw [hunion_succ, ← hunion]
        simp
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · exact ⟨(a (Fin.last m), b (Fin.last m)), Ň _, subset_rfl⟩
        · intro j
          obtain ⟨p, hp, _⟩ := hcov j
          exact (ņ hp).elim
    | cons hd rest =>
      rcases hd with ⟨u, v⟩
      have hu_lt_v : u < v := hlt (u, v) 𝔘
      have hpair_hd : ∀ q ∈ rest, q.2 ≤ u := (𝔮.mp hpair).1
      have hpair_rest : rest.Pairwise (fun p q => q.2 ≤ p.1) := (𝔮.mp hpair).2
      obtain ⟨i0, hi0⟩ := hleft (u, v) 𝔘
      dsimp only at hi0
      have hu_le_last : u ≤ a (Fin.last m) := by
        rw [hi0]
        exact ha (Fin.le_last i0.castSucc)
      by_cases hov : a (Fin.last m) ≤ v
      · refine ⟨(u, max v (b (Fin.last m))) :: rest, ?_, ?_, ?_, ?_, ?_⟩
        · rw [𝔮]
          exact ⟨hpair_hd, hpair_rest⟩
        · intro p hp
          rcases 𝔧.mp hp with rfl | hp'
          · exact lt_of_lt_of_le hu_lt_v (le_max_left _ _)
          · exact hlt p (𝔨 _ hp')
        · intro p hp
          rcases 𝔧.mp hp with rfl | hp'
          · exact ⟨i0.castSucc, hi0⟩
          · obtain ⟨j, hj⟩ := hleft p (𝔨 _ hp')
            exact ⟨j.castSucc, hj⟩
        · rw [hunion_succ, ← hunion]
          have h1 : (⋃ p ∈ (u, max v (b (Fin.last m))) :: rest, Set.Ico p.1 p.2) =
              Set.Ico u (max v (b (Fin.last m))) ∪ (⋃ p ∈ rest, Set.Ico p.1 p.2) := by
            ext x; simp
          have h2 : (⋃ p ∈ (u, v) :: rest, Set.Ico p.1 p.2) =
              Set.Ico u v ∪ (⋃ p ∈ rest, Set.Ico p.1 p.2) := by
            ext x; simp
          rw [h1, h2, ← ico_union_ico_of_le hu_le_last hov]
          ext x
          simp only [𝕏]
          tauto
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · refine ⟨(u, max v (b (Fin.last m))), 𝔘, ?_⟩
            rw [← ico_union_ico_of_le hu_le_last hov]
            exact Set.subset_union_right
          · intro j
            obtain ⟨p, hp, hsub⟩ := hcov j
            rcases 𝔧.mp hp with rfl | hp'
            · refine ⟨(u, max v (b (Fin.last m))), 𝔘, ?_⟩
              exact hsub.trans (Set.Ico_subset_Ico_right (le_max_left _ _))
            · exact ⟨p, 𝔨 _ hp', hsub⟩
      · push Not at hov
        refine ⟨(a (Fin.last m), b (Fin.last m)) :: (u, v) :: rest, ?_, ?_, ?_, ?_, ?_⟩
        · rw [𝔮]
          refine ⟨?_, hpair⟩
          intro q hq
          rcases 𝔧.mp hq with rfl | hq'
          · exact le_of_lt hov
          · exact le_trans (hpair_hd q hq') (le_trans (le_of_lt hu_lt_v) (le_of_lt hov))
        · intro p hp
          rcases 𝔧.mp hp with rfl | hp'
          · exact hab (Fin.last m)
          · exact hlt p hp'
        · intro p hp
          rcases 𝔧.mp hp with rfl | hp'
          · exact ⟨Fin.last m, rfl⟩
          · obtain ⟨j, hj⟩ := hleft p hp'
            exact ⟨j.castSucc, hj⟩
        · rw [hunion_succ, ← hunion]
          ext x
          simp
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · exact ⟨(a (Fin.last m), b (Fin.last m)), 𝔘, subset_rfl⟩
          · intro j
            obtain ⟨p, hp, hsub⟩ := hcov j
            exact ⟨p, 𝔨 _ hp, hsub⟩

private lemma decompose_ico {m : ℕ} (a b : Fin m → ℝ) (hab : ∀ i, a i < b i) :
    ∃ (n : ℕ) (u v : Fin n → ℝ),
      Pairwise (fun p q : Fin n => Disjoint (Set.Ico (u p) (v p)) (Set.Ico (u q) (v q))) ∧
      (∀ q : Fin n, u q < v q) ∧
      (⋃ q : Fin n, Set.Ico (u q) (v q)) = (⋃ i : Fin m, Set.Ico (a i) (b i)) ∧
      (∀ i : Fin m, ∃ q : Fin n, Set.Ico (a i) (b i) ⊆ Set.Ico (u q) (v q)) := by
  let σ : Equiv.Perm (Fin m) := Tuple.sort a
  obtain ⟨L, hpair, hlt, _, hunion, hcov⟩ :=
    decompose_monotone_ico m (a ∘ σ) (b ∘ σ) (Tuple.monotone_sort a) (fun i => hab (σ i))
  refine ⟨L.length, fun q => L[q].1, fun q => L[q].2, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    have hdisj : ∀ {p q : Fin L.length}, p < q →
        Disjoint (Set.Ico L[p].1 L[p].2) (Set.Ico L[q].1 L[q].2) := by
      intro p q hlt_pq
      have hle : L[q].2 ≤ L[p].1 :=
        (Ņ.mp hpair) p.val q.val p.isLt q.isLt hlt_pq
      rw [𝓫]
      intro x hx1 hx2
      exact not_lt.mpr (le_trans hx2.2.le hle) (lt_of_lt_of_le (lt_of_le_of_lt hx1.1 hx2.2) (by linarith [hx1.1, hx2.2, hle]))
    rcases lt_or_gt_of_ne hpq with h | h
    · exact hdisj h
    · exact (hdisj h).symm
  · intro q
    exact hlt L[q] (𝖝 q.isLt)
  · have hL_eq : (⋃ q : Fin L.length, Set.Ico L[q].1 L[q].2) =
        (⋃ p ∈ L, Set.Ico p.1 p.2) := by
      ext x
      simp only [𝓱]
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨L[q], 𝖝 q.isLt, hq⟩
      · rintro ⟨p, hp, hxp⟩
        obtain ⟨idx, hidx, rfl⟩ := 𝖍 hp
        exact ⟨⟨idx, hidx⟩, hxp⟩
    have hσ_eq : (⋃ i : Fin m, Set.Ico (a (σ i)) (b (σ i))) =
        (⋃ i : Fin m, Set.Ico (a i) (b i)) := by
      ext x
      simp only [𝓱]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨σ i, hi⟩
      · rintro ⟨i, hi⟩; exact ⟨σ.symm i, by simpa only [σ.apply_symm_apply] using hi⟩
    rw [hL_eq, hunion]
    exact hσ_eq
  · intro i
    obtain ⟨p, hp, hsub⟩ := hcov (σ.symm i)
    obtain ⟨idx, hidx, rfl⟩ := 𝖍 hp
    refine ⟨⟨idx, hidx⟩, ?_⟩
    change Set.Ico (a i) (b i) ⊆ Set.Ico L[idx].1 L[idx].2
    simpa only [𝕀, σ.apply_symm_apply] using hsub

/-- Lemma 4.2a: Monotonicity of union measure under center scaling (derivative-free). -/
lemma volume_iUnion_center_scale_mono {m : ℕ} (c r : Fin m → ℝ) (hr : ∀ i, 0 < r i)
    {t₁ t₂ : ℝ} (ht1 : 0 ≤ t₁) (ht12 : t₁ ≤ t₂) :
    volume (⋃ i : Fin m, Set.Ico (t₁ * c i - r i) (t₁ * c i + r i)) ≤
      volume (⋃ i : Fin m, Set.Ico (t₂ * c i - r i) (t₂ * c i + r i)) := by
  classical
  let J : ℝ → Fin m → Set ℝ := fun lam i => Set.Ico (lam * c i - r i) (lam * c i + r i)
  have hab2 : ∀ i : Fin m, t₂ * c i - r i < t₂ * c i + r i := fun i => by linarith [hr i]
  obtain ⟨n, u, v, hdisj, huv, hunion, hcov⟩ :=
    decompose_ico (fun i => t₂ * c i - r i) (fun i => t₂ * c i + r i) hab2
  let K : Fin n → Set ℝ := fun q => Set.Ico (u q) (v q)
  let S : Fin n → Finset (Fin m) := fun q => 𝒱.filter (fun i => J t₂ i ⊆ K q)
  have hsub_all : (⋃ i : Fin m, J t₁ i) ⊆ ⋃ q : Fin n, ⋃ i ∈ S q, J t₁ i := by
    intro x hx
    simp only [𝓱] at hx ⊢
    obtain ⟨i, hi⟩ := hx
    obtain ⟨q, hq⟩ := hcov i
    exact ⟨q, i, 𝒜.mpr ⟨𝓥 i, hq⟩, hi⟩
  have hpiece : ∀ q : Fin n, volume (⋃ i ∈ S q, J t₁ i) ≤ volume (K q) := by
    intro q
    by_cases hne : (S q).Nonempty
    · obtain ⟨i0, hi0, hmin⟩ := (S q).exists_min_image (fun i => t₁ * c i - r i) hne
      obtain ⟨j0, hj0, hmax⟩ := (S q).exists_max_image (fun i => t₁ * c i + r i) hne
      have hsub_q : (⋃ i ∈ S q, J t₁ i) ⊆
          Set.Ico (t₁ * c i0 - r i0) (t₁ * c j0 + r j0) := by
        intro x hx
        simp only [𝓱] at hx
        obtain ⟨i, hi, hxi⟩ := hx
        exact ⟨le_trans (hmin i hi) hxi.1, lt_of_lt_of_le hxi.2 (hmax i hi)⟩
      have hi0_sub : J t₂ i0 ⊆ K q := (𝒜.mp hi0).2
      have hj0_sub : J t₂ j0 ⊆ K q := (𝒜.mp hj0).2
      have hi0_l : u q ≤ t₂ * c i0 - r i0 :=
        (hi0_sub ⟨le_rfl, hab2 i0⟩).1
      have hj0_l : u q ≤ t₂ * c j0 - r j0 :=
        (hj0_sub ⟨le_rfl, hab2 j0⟩).1
      have hright_bound : ∀ i : Fin m, J t₂ i ⊆ K q → t₂ * c i + r i ≤ v q := by
        intro i hi_sub
        by_contra hgt
        push Not at hgt
        have hmid_lt : max (t₂ * c i - r i) (v q) < t₂ * c i + r i :=
          max_lt (hab2 i) hgt
        let mid : ℝ := (max (t₂ * c i - r i) (v q) + (t₂ * c i + r i)) / 2
        have hmid_mem : mid ∈ J t₂ i := by
          refine ⟨?_, ?_⟩
          · have : t₂ * c i - r i ≤ max (t₂ * c i - r i) (v q) := le_max_left _ _
            dsimp only [mid]
            linarith
          · dsimp only [mid]
            linarith
        have hmid_lt_vq : mid < v q := (hi_sub hmid_mem).2
        have : v q ≤ max (t₂ * c i - r i) (v q) := le_max_right _ _
        dsimp only [mid] at hmid_lt_vq
        linarith
      have hi0_r : t₂ * c i0 + r i0 ≤ v q := hright_bound i0 hi0_sub
      have hj0_r : t₂ * c j0 + r j0 ≤ v q := hright_bound j0 hj0_sub
      have hlen_le : (t₁ * c j0 + r j0) - (t₁ * c i0 - r i0) ≤ v q - u q := by
        rcases le_total (c i0) (c j0) with hcij | hcji
        · have h1 : t₁ * (c j0 - c i0) ≤ t₂ * (c j0 - c i0) :=
            mul_le_mul_of_nonneg_right ht12 (sub_nonneg.mpr hcij)
          linarith
        · have h1 : t₁ * (c i0 - c j0) ≥ 0 := mul_nonneg ht1 (sub_nonneg.mpr hcji)
          have h2 : t₂ * (c i0 - c j0) ≥ 0 :=
            mul_nonneg (le_trans ht1 ht12) (sub_nonneg.mpr hcji)
          linarith
      calc volume (⋃ i ∈ S q, J t₁ i)
          ≤ volume (Set.Ico (t₁ * c i0 - r i0) (t₁ * c j0 + r j0)) := measure_mono hsub_q
        _ = 𝖚 ((t₁ * c j0 + r j0) - (t₁ * c i0 - r i0)) := 𝒼
        _ ≤ 𝖚 (v q - u q) := Ĕ hlen_le
        _ = volume (K q) := 𝒼.symm
    · rw [𝒾] at hne
      simp [hne]
  calc volume (⋃ i : Fin m, J t₁ i)
      ≤ volume (⋃ q : Fin n, ⋃ i ∈ S q, J t₁ i) := measure_mono hsub_all
    _ ≤ ∑ q : Fin n, volume (⋃ i ∈ S q, J t₁ i) := measure_iUnion_fintype_le volume _
    _ ≤ ∑ q : Fin n, volume (K q) := 𝒨 (fun q _ => hpiece q)
    _ = volume (⋃ q : Fin n, K q) := by
        rw [measure_iUnion hdisj (fun _ => measurableSet_Ico), tsum_fintype]
    _ = volume (⋃ i : Fin m, J t₂ i) := by rw [hunion]

lemma volume_biUnion_center_scale_mono {α : Type*} (S : Finset α) (c r : α → ℝ)
    (hr : ∀ i ∈ S, 0 < r i) {t₁ t₂ : ℝ} (ht1 : 0 ≤ t₁) (ht12 : t₁ ≤ t₂) :
    volume (⋃ i ∈ S, Set.Ico (t₁ * c i - r i) (t₁ * c i + r i)) ≤
      volume (⋃ i ∈ S, Set.Ico (t₂ * c i - r i) (t₂ * c i + r i)) := by
  let e : S ≃ Fin S.card := S.equivFin
  have heq : ∀ lam : ℝ,
      (⋃ i ∈ S, Set.Ico (lam * c i - r i) (lam * c i + r i)) =
        (⋃ j : Fin S.card,
          Set.Ico (lam * c (e.symm j).1 - r (e.symm j).1)
            (lam * c (e.symm j).1 + r (e.symm j).1)) := by
    intro lam
    ext x
    simp only [𝓱]
    constructor
    · rintro ⟨i, hi, hx⟩
      refine ⟨e ⟨i, hi⟩, ?_⟩
      simpa only [Equiv.symm_apply_apply] using hx
    · rintro ⟨j, hj⟩
      exact ⟨(e.symm j).1, (e.symm j).2, hj⟩
  rw [heq t₁, heq t₂]
  exact volume_iUnion_center_scale_mono
    (fun j => c (e.symm j).1) (fun j => r (e.symm j).1)
    (fun j => hr (e.symm j).1 (e.symm j).2) ht1 ht12

end UnionMonotonicity

section RealDilation

private lemma volume_biUnion_ico_ne_top {α : Type*} (S : Finset α) (a b : α → ℝ) :
    volume (⋃ i ∈ S, Set.Ico (a i) (b i)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_biUnion_finset_le S (fun i => Set.Ico (a i) (b i)))
  exact Ē.mpr (fun i _ => by rw [𝒼]; exact 𝔟)

private lemma integrable_indicator_ico_union {α : Type*} (S : Finset α) (a b : α → ℝ) :
    Integrable (𝓃 (⋃ i ∈ S, Set.Ico (a i) (b i)) (fun _ : ℝ => (1 : ℝ))) := by
  have hm : MeasurableSet (⋃ i ∈ S, Set.Ico (a i) (b i)) := 𝔈 S (fun _ _ => measurableSet_Ico)
  rw [integrable_indicator_iff hm]
  exact integrableOn_const (hs := volume_biUnion_ico_ne_top S a b)

private lemma integral_indicator_ico_union {α : Type*} (S : Finset α) (a b : α → ℝ) :
    (∫ x : ℝ, 𝓃 (⋃ i ∈ S, Set.Ico (a i) (b i)) (fun _ : ℝ => (1 : ℝ)) x) =
      (volume (⋃ i ∈ S, Set.Ico (a i) (b i))).toReal := by
  have hm : MeasurableSet (⋃ i ∈ S, Set.Ico (a i) (b i)) := 𝔈 S (fun _ _ => measurableSet_Ico)
  rw [𝓓 hm, setIntegral_const, smul_eq_mul, mul_one, Measure.real]

private lemma card_filter_eq_sum_indicator {m : ℕ} (A : Fin m → Set ℝ) (x : ℝ)
    [DecidablePred fun i : Fin m => x ∈ A i] :
    ((𝒱.filter (fun i : Fin m => x ∈ A i)).card : ℝ) =
      ∑ i : Fin m, 𝓃 (A i) (fun _ : ℝ => (1 : ℝ)) x := by
  have h1 : ∀ i : Fin m, 𝓃 (A i) (fun _ : ℝ => (1 : ℝ)) x =
      if x ∈ A i then (1 : ℝ) else 0 := fun i => 𝔬 (A i) (fun _ => (1 : ℝ)) x
  simp_rw [h1]
  rw [← 𝓳, 𝔣, nsmul_eq_mul, mul_one]

private lemma card_image_col_eq_sum_indicator {m k : ℕ} (A : Fin m → Set ℝ)
    (col : Fin m → Fin k) (x : ℝ) [DecidablePred fun i : Fin m => x ∈ A i] :
    (((𝒱.filter (fun i : Fin m => x ∈ A i)).image col).card : ℝ) =
      ∑ c : Fin k, 𝓃 (⋃ i ∈ 𝒱.filter (fun i : Fin m => col i = c), A i)
          (fun _ : ℝ => (1 : ℝ)) x := by
  classical
  have hmem : ∀ c : Fin k,
      (x ∈ ⋃ i ∈ 𝒱.filter (fun i : Fin m => col i = c), A i) ↔
        c ∈ (𝒱.filter (fun i : Fin m => x ∈ A i)).image col := by
    intro c
    simp only [𝓱, 𝒜, 𝓥, true_and, 𝒠]
    constructor
    · rintro ⟨i, rfl, hxi⟩; exact ⟨i, hxi, rfl⟩
    · rintro ⟨i, hxi, rfl⟩; exact ⟨i, rfl, hxi⟩
  have h1 : ∀ c : Fin k, 𝓃 (⋃ i ∈ 𝒱.filter (fun i : Fin m => col i = c), A i)
        (fun _ : ℝ => (1 : ℝ)) x =
        if c ∈ (𝒱.filter (fun i : Fin m => x ∈ A i)).image col then (1 : ℝ) else 0 := by
    intro c
    rw [𝔬]
    simp only [hmem c]
  simp_rw [h1]
  rw [← 𝓳, Į, ĕ, 𝔣,
    nsmul_eq_mul, mul_one]

private lemma measurable_count_ico {m : ℕ} (a b : Fin m → ℝ) :
    Measurable (fun x : ℝ =>
      ((𝒱.filter (fun i : Fin m => x ∈ Set.Ico (a i) (b i))).card : ℝ)) := by
  have heq : (fun x : ℝ =>
      ((𝒱.filter (fun i : Fin m => x ∈ Set.Ico (a i) (b i))).card : ℝ)) =
      fun x : ℝ => ∑ i : Fin m, 𝓃 (Set.Ico (a i) (b i)) (fun _ : ℝ => (1 : ℝ)) x := by
    ext x
    exact card_filter_eq_sum_indicator (fun i => Set.Ico (a i) (b i)) x
  rw [heq]
  exact 𝕲 𝒱
    (fun i _ => measurable_const.indicator measurableSet_Ico)

private lemma integrable_count_ico {m : ℕ} (a b : Fin m → ℝ) :
    Integrable (fun x : ℝ =>
      ((𝒱.filter (fun i : Fin m => x ∈ Set.Ico (a i) (b i))).card : ℝ)) := by
  have heq : (fun x : ℝ =>
      ((𝒱.filter (fun i : Fin m => x ∈ Set.Ico (a i) (b i))).card : ℝ)) =
      fun x : ℝ => ∑ i : Fin m, 𝓃 (Set.Ico (a i) (b i)) (fun _ : ℝ => (1 : ℝ)) x := by
    ext x
    exact card_filter_eq_sum_indicator (fun i => Set.Ico (a i) (b i)) x
  rw [heq]
  refine integrable_finsetSum 𝒱 (fun i _ => ?_)
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (hs := by rw [𝒼]; exact 𝔟)

private lemma integrable_min_count_ico {m : ℕ} (a b : Fin m → ℝ) (k : ℕ) :
    Integrable (fun x : ℝ =>
      min ((𝒱.filter (fun i : Fin m => x ∈ Set.Ico (a i) (b i))).card : ℝ) (k : ℝ)) := by
  refine (integrable_count_ico a b).mono'
    ((measurable_count_ico a b).min measurable_const).aestronglyMeasurable
    (𝔂 fun x => ?_)
  rw [𝔕, abs_of_nonneg (le_min (𝒤 _) (𝒤 _))]
  exact min_le_left _ _

private lemma integrable_excess_count_ico {m : ℕ} (a b : Fin m → ℝ) (k : ℕ) :
    Integrable (fun x : ℝ =>
      max (((𝒱.filter (fun i : Fin m => x ∈ Set.Ico (a i) (b i))).card : ℝ) - (k : ℝ))
        0) := by
  refine (integrable_count_ico a b).mono'
    (((measurable_count_ico a b).sub measurable_const).max measurable_const).aestronglyMeasurable
    (𝔂 fun x => ?_)
  rw [𝔕, abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [𝒤 (α := ℝ) k]) (𝒤 _)

/-- Lemma 4.2b (Real dilation inequality). -/
lemma real_dilation_excess_mono {m : ℕ} (c r : Fin m → ℝ) (hr : ∀ i, 0 < r i)
    (k : ℕ) (hk : 0 < k) {s₁ s₂ : ℝ} (hs1 : 0 < s₁) (hs12 : s₁ ≤ s₂) :
    (1 / s₁) *
        (∫ x : ℝ,
          max (((𝒱.filter (fun i : Fin m =>
            x ∈ Set.Ico (c i - s₁ * r i) (c i + s₁ * r i))).card : ℝ) - (k : ℝ)) 0) ≤
      (1 / s₂) *
        (∫ x : ℝ,
          max (((𝒱.filter (fun i : Fin m =>
            x ∈ Set.Ico (c i - s₂ * r i) (c i + s₂ * r i))).card : ℝ) - (k : ℝ)) 0) := by
  classical
  let J : ℝ → Fin m → Set ℝ := fun lam i => Set.Ico (lam * c i - r i) (lam * c i + r i)
  let Ntilde : ℝ → ℝ → ℕ := fun lam x =>
    (𝒱.filter (fun i : Fin m => x ∈ J lam i)).card
  have hsum_Ntilde : ∀ lam : ℝ, (∫ x : ℝ, (Ntilde lam x : ℝ)) = ∑ i : Fin m, 2 * r i := by
    intro lam
    have heq : (fun x : ℝ => (Ntilde lam x : ℝ)) =
        fun x : ℝ => ∑ i : Fin m, 𝓃 (J lam i) (fun _ : ℝ => (1 : ℝ)) x := by
      ext x
      exact card_filter_eq_sum_indicator (J lam) x
    rw [heq, integral_finsetSum]
    · refine 𝒢 rfl (fun i _ => ?_)
      rw [𝓓 measurableSet_Ico, setIntegral_const, smul_eq_mul,
        mul_one, Measure.real, 𝒼]
      have hdiff : (lam * c i + r i) - (lam * c i - r i) = 2 * r i := by ring
      rw [hdiff, 𝔞 (by linarith [hr i])]
    · intro i _
      rw [integrable_indicator_iff measurableSet_Ico]
      exact integrableOn_const (hs := by rw [𝒼]; exact 𝔟)
  have hmin_mono : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
      (∫ x : ℝ, min (Ntilde t₁ x : ℝ) (k : ℝ)) ≤ (∫ x : ℝ, min (Ntilde t₂ x : ℝ) (k : ℝ)) := by
    intro t₁ t₂ ht1 ht12
    obtain ⟨col, hcol⟩ :=
      greedy_interval_coloring (fun i => t₁ * c i - r i) (fun i => t₁ * c i + r i) hk
    let cls : Fin k → Finset (Fin m) := fun a => 𝒱.filter (fun i => col i = a)
    have hpt1 : (fun x : ℝ => min (Ntilde t₁ x : ℝ) (k : ℝ)) =
        fun x : ℝ => ∑ a : Fin k, 𝓃 (⋃ i ∈ cls a, J t₁ i) (fun _ : ℝ => (1 : ℝ)) x := by
      ext x
      rw [← card_image_col_eq_sum_indicator (J t₁) col x, hcol x, Nat.cast_min]
    have hpt2 : ∀ x : ℝ,
        (∑ a : Fin k, 𝓃 (⋃ i ∈ cls a, J t₂ i) (fun _ : ℝ => (1 : ℝ)) x) ≤
          min (Ntilde t₂ x : ℝ) (k : ℝ) := by
      intro x
      rw [← card_image_col_eq_sum_indicator (J t₂) col x]
      rw [le_min_iff]
      refine ⟨𝓨.mpr 𝔐, 𝓨.mpr ?_⟩
      calc ((𝒱.filter (fun i : Fin m => x ∈ J t₂ i)).image col).card
          ≤ (𝒱 : Finset (Fin k)).card := 𝕿 _
        _ = k := 𝔵 k
    have hint1 : ∀ a : Fin k,
        Integrable (𝓃 (⋃ i ∈ cls a, J t₁ i) (fun _ : ℝ => (1 : ℝ))) :=
      fun a => integrable_indicator_ico_union (cls a) _ _
    have hint2 : ∀ a : Fin k,
        Integrable (𝓃 (⋃ i ∈ cls a, J t₂ i) (fun _ : ℝ => (1 : ℝ))) :=
      fun a => integrable_indicator_ico_union (cls a) _ _
    calc (∫ x : ℝ, min (Ntilde t₁ x : ℝ) (k : ℝ))
        = ∫ x : ℝ, ∑ a : Fin k, 𝓃 (⋃ i ∈ cls a, J t₁ i) (fun _ : ℝ => (1 : ℝ)) x := by rw [hpt1]
      _ = ∑ a : Fin k,
            ∫ x : ℝ, 𝓃 (⋃ i ∈ cls a, J t₁ i) (fun _ : ℝ => (1 : ℝ)) x :=
          integral_finsetSum 𝒱 (fun a _ => hint1 a)
      _ = ∑ a : Fin k, (volume (⋃ i ∈ cls a, J t₁ i)).toReal := 𝒢 rfl (fun a _ => integral_indicator_ico_union (cls a) _ _)
      _ ≤ ∑ a : Fin k, (volume (⋃ i ∈ cls a, J t₂ i)).toReal := by
          refine 𝒨 (fun a _ => ?_)
          exact đ (volume_biUnion_ico_ne_top (cls a) _ _)
            (volume_biUnion_center_scale_mono (cls a) c r (fun i _ => hr i) ht1 ht12)
      _ = ∑ a : Fin k,
            ∫ x : ℝ, 𝓃 (⋃ i ∈ cls a, J t₂ i) (fun _ : ℝ => (1 : ℝ)) x := 𝒢 rfl (fun a _ => (integral_indicator_ico_union (cls a) _ _).symm)
      _ = ∫ x : ℝ, ∑ a : Fin k, 𝓃 (⋃ i ∈ cls a, J t₂ i) (fun _ : ℝ => (1 : ℝ)) x :=
          (integral_finsetSum 𝒱 (fun a _ => hint2 a)).symm
      _ ≤ ∫ x : ℝ, min (Ntilde t₂ x : ℝ) (k : ℝ) :=
          integral_mono (integrable_finsetSum 𝒱 (fun a _ => hint2 a))
            (integrable_min_count_ico _ _ k) hpt2
  have hexcess_anti : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
      (∫ x : ℝ, max ((Ntilde t₂ x : ℝ) - (k : ℝ)) 0) ≤
        (∫ x : ℝ, max ((Ntilde t₁ x : ℝ) - (k : ℝ)) 0) := by
    intro t₁ t₂ ht1 ht12
    have hsplit : ∀ lam : ℝ,
        (∫ x : ℝ, min (Ntilde lam x : ℝ) (k : ℝ)) +
          (∫ x : ℝ, max ((Ntilde lam x : ℝ) - (k : ℝ)) 0) = ∑ i : Fin m, 2 * r i := by
      intro lam
      rw [← integral_add (integrable_min_count_ico _ _ k) (integrable_excess_count_ico _ _ k)]
      have hpt : (fun x : ℝ => min (Ntilde lam x : ℝ) (k : ℝ) +
          max ((Ntilde lam x : ℝ) - (k : ℝ)) 0) = fun x : ℝ => (Ntilde lam x : ℝ) := by
        ext x
        by_cases hle : (Ntilde lam x : ℝ) ≤ (k : ℝ)
        · rw [min_eq_left hle, max_eq_right (sub_nonpos.mpr hle), add_zero]
        · push Not at hle
          rw [min_eq_right (le_of_lt hle), max_eq_left (sub_nonneg.mpr (le_of_lt hle))]
          ring
      rw [hpt, hsum_Ntilde lam]
    have h1 := hsplit t₁
    have h2 := hsplit t₂
    have hm := hmin_mono ht1 ht12
    linarith
  have hrescale : ∀ {s : ℝ}, 0 < s →
      (1 / s) *
        (∫ x : ℝ,
          max (((𝒱.filter (fun i : Fin m =>
            x ∈ Set.Ico (c i - s * r i) (c i + s * r i))).card : ℝ) - (k : ℝ)) 0) =
        ∫ y : ℝ, max ((Ntilde (1 / s) y : ℝ) - (k : ℝ)) 0 := by
    intro s hs
    let f : ℝ → ℝ := fun x =>
      max (((𝒱.filter (fun i : Fin m =>
        x ∈ Set.Ico (c i - s * r i) (c i + s * r i))).card : ℝ) - (k : ℝ)) 0
    have hcomp : ∀ y : ℝ, f (s * y) = max ((Ntilde (1 / s) y : ℝ) - (k : ℝ)) 0 := by
      intro y
      have hfilt :
          𝒱.filter (fun i : Fin m =>
            s * y ∈ Set.Ico (c i - s * r i) (c i + s * r i)) =
          𝒱.filter (fun i : Fin m => y ∈ J (1 / s) i) := by
        ext i
        simp only [J, 𝒜, 𝓥, true_and, 𝔙]
        constructor
        · rintro ⟨h1, h2⟩
          constructor
          · have h1' : (c i - s * r i) / s ≤ (s * y) / s := div_le_div_of_nonneg_right h1 hs.le
            have hs0 : s ≠ 0 := hs.ne'
            field_simp [hs0] at h1' ⊢
            linarith
          · have h2' : (s * y) / s < (c i + s * r i) / s := div_lt_div_of_pos_right h2 hs
            have hs0 : s ≠ 0 := hs.ne'
            field_simp [hs0] at h2' ⊢
            linarith
        · rintro ⟨h1, h2⟩
          have hs0 : s ≠ 0 := hs.ne'
          constructor
          · have h1' : s * ((1 / s) * c i - r i) ≤ s * y := mul_le_mul_of_nonneg_left h1 hs.le
            field_simp [hs0] at h1'
            linarith
          · have h2' : s * y < s * ((1 / s) * c i + r i) := mul_lt_mul_of_pos_left h2 hs
            field_simp [hs0] at h2'
            linarith
      simp only [f, Ntilde, hfilt]
    have hmul := Measure.integral_comp_mul_left f s
    rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hs), ← one_div] at hmul
    rw [← hmul]
    exact integral_congr_ae (𝔂 hcomp)
  have hs2 : 0 < s₂ := lt_of_lt_of_le hs1 hs12
  rw [hrescale hs1, hrescale hs2]
  have hinv_le : 1 / s₂ ≤ 1 / s₁ := one_div_le_one_div_of_le hs1 hs12
  exact hexcess_anti (by positivity) hinv_le

end RealDilation

section PeriodicLift

private lemma bohrLift_measurableSet (v : ℕ) (δ : ℝ) : MeasurableSet (bohrLift v δ) :=
  MeasurableSet.iUnion (fun _ => measurableSet_Ico)

private lemma bohrLift_add_int {v : ℕ} (hv : 0 < v) (δ : ℝ) (x : ℝ) (z : ℤ) :
    x + (z : ℝ) ∈ bohrLift v δ ↔ x ∈ bohrLift v δ := by
  have hv0 : (v : ℝ) ≠ 0 := Ā.mpr hv.ne'
  simp only [bohrLift, 𝓱, 𝔙]
  constructor
  · rintro ⟨m, h1, h2⟩
    refine ⟨m - z * (v : ℤ), ?_, ?_⟩
    · have heq : (((m - z * (v : ℤ) : ℤ) : ℝ) - δ) / (v : ℝ) =
          ((m : ℝ) - δ) / (v : ℝ) - (z : ℝ) := by
        push_cast
        field_simp [hv0]
        ring
      rw [heq]; linarith
    · have heq : (((m - z * (v : ℤ) : ℤ) : ℝ) + δ) / (v : ℝ) =
          ((m : ℝ) + δ) / (v : ℝ) - (z : ℝ) := by
        push_cast
        field_simp [hv0]
        ring
      rw [heq]; linarith
  · rintro ⟨m, h1, h2⟩
    refine ⟨m + z * (v : ℤ), ?_, ?_⟩
    · have heq : (((m + z * (v : ℤ) : ℤ) : ℝ) - δ) / (v : ℝ) =
          ((m : ℝ) - δ) / (v : ℝ) + (z : ℝ) := by
        push_cast
        field_simp [hv0]
        ring
      rw [heq]; linarith
    · have heq : (((m + z * (v : ℤ) : ℤ) : ℝ) + δ) / (v : ℝ) =
          ((m : ℝ) + δ) / (v : ℝ) + (z : ℝ) := by
        push_cast
        field_simp [hv0]
        ring
      rw [heq]; linarith

private lemma multFunc_add_int {V : Finset ℕ} (hV : ∀ v ∈ V, 0 < v) (δ : ℝ) (x : ℝ) (z : ℤ) :
    multFunc V δ (x + (z : ℝ)) = multFunc V δ x := by
  classical
  simp only [multFunc]
  congr 1
  ext v
  simp only [𝒜]
  constructor
  · rintro ⟨hv, hx⟩; exact ⟨hv, (bohrLift_add_int (hV v hv) δ x z).mp hx⟩
  · rintro ⟨hv, hx⟩; exact ⟨hv, (bohrLift_add_int (hV v hv) δ x z).mpr hx⟩

private lemma multFunc_le_card (V : Finset ℕ) (δ : ℝ) (x : ℝ) :
    multFunc V δ x ≤ V.card := by
  classical
  exact 𝒧 (𝒬 _ _)

private lemma measurable_multFunc (V : Finset ℕ) (δ : ℝ) :
    Measurable (fun x : ℝ => (multFunc V δ x : ℝ)) := by
  classical
  have heq : (fun x : ℝ => (multFunc V δ x : ℝ)) =
      fun x : ℝ => ∑ v ∈ V, 𝓃 (bohrLift v δ) (fun _ : ℝ => (1 : ℝ)) x := by
    ext x
    simp only [multFunc]
    have h1 : ∀ v : ℕ, 𝓃 (bohrLift v δ) (fun _ : ℝ => (1 : ℝ)) x =
        if x ∈ bohrLift v δ then (1 : ℝ) else 0 :=
      fun v => 𝔬 (bohrLift v δ) (fun _ => (1 : ℝ)) x
    simp_rw [h1]
    rw [← 𝓳, 𝔣, nsmul_eq_mul, mul_one]
  rw [heq]
  exact 𝕲 V (fun v _ => measurable_const.indicator (bohrLift_measurableSet v δ))

private lemma integrableOn_ico_of_measurable_bounded {f : ℝ → ℝ} {a b C : ℝ}
    (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C) :
    IntegrableOn f (Set.Ico a b) := by
  have hvol : volume (Set.Ico a b) ≠ ⊤ := by
    rw [𝒼]
    exact 𝔟
  refine Integrable.mono' (g := fun _ => max C 0) (integrableOn_const (hs := hvol))
    hf.aestronglyMeasurable (𝔂 fun x => ?_)
  exact le_trans (hC x) (le_max_left _ _)

private lemma setIntegral_Ico_int_shift {f : ℝ → ℝ} (hper : ∀ x : ℝ, ∀ z : ℤ, f (x + (z : ℝ)) = f x)
    (c : ℤ) :
    (∫ x in Set.Ico (c : ℝ) ((c : ℝ) + 1), f x) = ∫ x in Set.Ico (0 : ℝ) 1, f x := by
  rw [← 𝓓 measurableSet_Ico,
    ← 𝓓 measurableSet_Ico,
    ← Č (f := 𝓃 (Set.Ico (c : ℝ) ((c : ℝ) + 1)) f)
      (c : ℝ)]
  congr 1
  ext x
  simp only [𝔬, 𝔙]
  have hiff : ((c : ℝ) ≤ x + (c : ℝ) ∧ x + (c : ℝ) < (c : ℝ) + 1) ↔ (0 ≤ x ∧ x < 1) := by
    constructor <;> (rintro ⟨h1, h2⟩; constructor <;> linarith)
  by_cases hx : 0 ≤ x ∧ x < 1
  · rw [if_pos (hiff.mpr hx), if_pos hx, hper x c]
  · rw [if_neg (mt hiff.mp hx), if_neg hx]

private lemma setIntegral_Ico_int_length {f : ℝ → ℝ}
    (hper : ∀ x : ℝ, ∀ z : ℤ, f (x + (z : ℝ)) = f x)
    (hint : ∀ a b : ℝ, IntegrableOn f (Set.Ico a b))
    (a : ℤ) (n : ℕ) :
    (∫ x in Set.Ico (a : ℝ) ((a : ℝ) + (n : ℝ)), f x) =
      (n : ℝ) * ∫ x in Set.Ico (0 : ℝ) 1, f x := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hunion : Set.Ico (a : ℝ) ((a : ℝ) + ((n + 1 : ℕ) : ℝ)) =
        Set.Ico (a : ℝ) ((a : ℝ) + (n : ℝ)) ∪
          Set.Ico ((a : ℝ) + (n : ℝ)) ((a : ℝ) + (n : ℝ) + 1) := by
      ext x
      simp only [𝔙, 𝕏, Nat.cast_add, 𝕺]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hxn : x < (a : ℝ) + (n : ℝ)
        · exact Or.inl ⟨h1, hxn⟩
        · push Not at hxn
          exact Or.inr ⟨hxn, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by linarith⟩
        · exact ⟨by linarith [𝒤 (α := ℝ) n], by linarith⟩
    have hdisj : Disjoint (Set.Ico (a : ℝ) ((a : ℝ) + (n : ℝ)))
        (Set.Ico ((a : ℝ) + (n : ℝ)) ((a : ℝ) + (n : ℝ) + 1)) := by
      rw [𝓫]
      intro x hx1 hx2
      linarith [hx1.2, hx2.1]
    rw [hunion, setIntegral_union hdisj measurableSet_Ico (hint _ _) (hint _ _), ih]
    have hshift : (∫ x in Set.Ico ((a : ℝ) + (n : ℝ)) ((a : ℝ) + (n : ℝ) + 1), f x) =
        ∫ x in Set.Ico (0 : ℝ) 1, f x := by
      have hcast : ((a + (n : ℤ) : ℤ) : ℝ) = (a : ℝ) + (n : ℝ) := by push_cast; rfl
      rw [← hcast]
      exact setIntegral_Ico_int_shift hper (a + (n : ℤ))
    rw [hshift]
    push_cast
    ring

private noncomputable def liftIdx (V : Finset ℕ) (L : ℕ) : Finset (ℕ × ℤ) :=
  V.biUnion (fun v =>
    (𝓋 (-(L : ℤ) * (v : ℤ)) (((L : ℤ) + 1) * (v : ℤ))).image (fun m => (v, m)))

private lemma mem_liftIdx {V : Finset ℕ} {L : ℕ} {p : ℕ × ℤ} :
    p ∈ liftIdx V L ↔ p.1 ∈ V ∧ -(L : ℤ) * (p.1 : ℤ) ≤ p.2 ∧ p.2 < ((L : ℤ) + 1) * (p.1 : ℤ) := by
  simp only [liftIdx, 𝒩, 𝒠, 𝓏]
  constructor
  · rintro ⟨v, hv, m, ⟨h1, h2⟩, rfl⟩
    exact ⟨hv, h1, h2⟩
  · rintro ⟨hv, h1, h2⟩
    exact ⟨p.1, hv, p.2, ⟨h1, h2⟩, rfl⟩

/-- Lemma 4.3 (Periodic lift to [0, 1) for excess multiplicity of bohrLift). -/
lemma periodic_dilation_excess_mono (V : Finset ℕ) (hV : ∀ v ∈ V, 0 < v)
    (k : ℕ) (hk : 0 < k) {δ₀ δ₁ : ℝ} (hδ0 : 0 < δ₀) (hδ01 : δ₀ ≤ δ₁) (hδ1 : δ₁ < 1 / 2) :
    (1 / δ₀) * (∫ x in Set.Ico (0 : ℝ) 1, max ((multFunc V δ₀ x : ℝ) - (k : ℝ)) 0) ≤
      (1 / δ₁) * (∫ x in Set.Ico (0 : ℝ) 1, max ((multFunc V δ₁ x : ℝ) - (k : ℝ)) 0) := by
  classical
  have hδ0_lt : δ₀ < 1 / 2 := lt_of_le_of_lt hδ01 hδ1
  have hδ1_pos : 0 < δ₁ := lt_of_lt_of_le hδ0 hδ01
  let g : ℝ → ℝ → ℝ := fun δ x => max ((multFunc V δ x : ℝ) - (k : ℝ)) 0
  have hg_per : ∀ δ : ℝ, ∀ x : ℝ, ∀ z : ℤ, g δ (x + (z : ℝ)) = g δ x := by
    intro δ x z
    simp only [g, multFunc_add_int hV δ x z]
  have hg_int : ∀ δ a b : ℝ, IntegrableOn (g δ) (Set.Ico a b) := by
    intro δ a b
    refine integrableOn_ico_of_measurable_bounded (C := (V.card : ℝ)) ?_ ?_
    · exact ((measurable_multFunc V δ).sub measurable_const).max measurable_const
    · intro x
      rw [𝔕, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [𝓨 (α := ℝ).mpr (multFunc_le_card V δ x), 𝒤 (α := ℝ) k]) (𝒤 _)
  have hmain_L : ∀ L : ℕ, 1 ≤ L →
      ((2 * L - 1 : ℕ) : ℝ) * ((1 / δ₀) * ∫ x in Set.Ico (0 : ℝ) 1, g δ₀ x) ≤
        ((2 * L + 3 : ℕ) : ℝ) * ((1 / δ₁) * ∫ x in Set.Ico (0 : ℝ) 1, g δ₁ x) := by
    intro L hL
    let S : Finset (ℕ × ℤ) := liftIdx V L
    let e : S ≃ Fin S.card := S.equivFin
    let c : Fin S.card → ℝ := fun j => ((e.symm j).1.2 : ℝ) / ((e.symm j).1.1 : ℝ)
    let r : Fin S.card → ℝ := fun j => 1 / ((e.symm j).1.1 : ℝ)
    have hr : ∀ j : Fin S.card, 0 < r j := by
      intro j
      have hv : (e.symm j).1.1 ∈ V := (mem_liftIdx.mp (e.symm j).2).1
      have hpos : (0 : ℝ) < ((e.symm j).1.1 : ℝ) := ĉ.mpr (hV _ hv)
      exact one_div_pos.mpr hpos
    have hI_eq : ∀ (δ : ℝ) (j : Fin S.card),
        Set.Ico (c j - δ * r j) (c j + δ * r j) =
          Set.Ico ((((e.symm j).1.2 : ℝ) - δ) / ((e.symm j).1.1 : ℝ))
            ((((e.symm j).1.2 : ℝ) + δ) / ((e.symm j).1.1 : ℝ)) := by
      intro δ j
      have hv : (e.symm j).1.1 ∈ V := (mem_liftIdx.mp (e.symm j).2).1
      have hv0 : ((e.symm j).1.1 : ℝ) ≠ 0 := Ā.mpr (hV _ hv).ne'
      simp only [c, r]
      congr 1 <;> field_simp [hv0]
    let NL : ℝ → ℝ → ℕ := fun δ x =>
      (𝒱.filter (fun j : Fin S.card =>
        x ∈ Set.Ico (c j - δ * r j) (c j + δ * r j))).card
    have hNL_card : ∀ (δ : ℝ) (x : ℝ),
        NL δ x = (S.filter (fun p =>
          x ∈ Set.Ico (((p.2 : ℝ) - δ) / (p.1 : ℝ)) (((p.2 : ℝ) + δ) / (p.1 : ℝ)))).card := by
      intro δ x
      simp only [NL]
      have hbij : 𝒱.filter (fun j : Fin S.card =>
          x ∈ Set.Ico (c j - δ * r j) (c j + δ * r j)) =
          (S.attach.filter (fun p =>
            x ∈ Set.Ico (((p.1.2 : ℝ) - δ) / (p.1.1 : ℝ))
              (((p.1.2 : ℝ) + δ) / (p.1.1 : ℝ)))).map e.toEmbedding := by
        ext j
        simp only [𝒜, 𝓥, true_and, 𝓠, 𝕐, Equiv.toEmbedding_apply, hI_eq δ j]
        constructor
        · intro hj
          exact ⟨e.symm j, hj, e.apply_symm_apply j⟩
        · rintro ⟨p, hp, rfl⟩
          simpa only [Equiv.symm_apply_apply] using hp
      rw [hbij, 𝔇]
      refine 𝕞 (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [𝒜, 𝕐, true_and] at hp ⊢
        exact ⟨p.2, hp⟩
      · intro p1 _ p2 _ h
        exact Subtype.ext h
      · intro p hp
        simp only [𝒜] at hp
        exact ⟨⟨p, hp.1⟩, 𝒜.mpr ⟨𝕐 _ _, hp.2⟩, rfl⟩
    have hNL_le : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 → ∀ x : ℝ, NL δ x ≤ multFunc V δ x := by
      intro δ hδ_pos hδ_lt x
      rw [hNL_card δ x]
      simp only [multFunc]
      refine Ĵ Prod.fst ?_ ?_
      · intro p hp
        simp only [𝖏, 𝖛] at hp ⊢
        refine ⟨(mem_liftIdx.mp hp.1).1, ?_⟩
        exact 𝓱.mpr ⟨p.2, hp.2⟩
      · intro p1 hp1 p2 hp2 hfst
        simp only [𝖏, 𝖛, 𝔙] at hp1 hp2
        have hv1 : 0 < p1.1 := hV p1.1 (mem_liftIdx.mp hp1.1).1
        have hv1r : (0 : ℝ) < (p1.1 : ℝ) := ĉ.mpr hv1
        have hlt1 : (((p1.2 : ℝ) - δ) / (p1.1 : ℝ)) < (((p2.2 : ℝ) + δ) / (p1.1 : ℝ)) :=
          lt_of_le_of_lt hp1.2.1 (hfst ▸ hp2.2.2)
        have hlt2 : (((p2.2 : ℝ) - δ) / (p1.1 : ℝ)) < (((p1.2 : ℝ) + δ) / (p1.1 : ℝ)) :=
          lt_of_le_of_lt (hfst ▸ hp2.2.1) hp1.2.2
        have h1 : (p1.2 : ℝ) - δ < (p2.2 : ℝ) + δ := by
          have := mul_lt_mul_of_pos_right hlt1 hv1r
          field_simp [hv1r.ne'] at this
          exact this
        have h2 : (p2.2 : ℝ) - δ < (p1.2 : ℝ) + δ := by
          have := mul_lt_mul_of_pos_right hlt2 hv1r
          field_simp [hv1r.ne'] at this
          exact this
        have hm_eq : p1.2 = p2.2 := by
          have hlt1' : (p1.2 : ℝ) < ((p2.2 + 1 : ℤ) : ℝ) := by push_cast; linarith
          have hlt2' : (p2.2 : ℝ) < ((p1.2 + 1 : ℤ) : ℝ) := by push_cast; linarith
          have hi1 : p1.2 < p2.2 + 1 := 𝕅.mp hlt1'
          have hi2 : p2.2 < p1.2 + 1 := 𝕅.mp hlt2'
          omega
        exact Prod.ext hfst hm_eq
    have hNL_eq_in : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
        ∀ x ∈ Set.Ico (-(L : ℝ) + 1) (L : ℝ), NL δ x = multFunc V δ x := by
      intro δ hδ_pos hδ_lt x hx
      apply le_antisymm (hNL_le hδ_pos hδ_lt x)
      rw [hNL_card δ x]
      simp only [multFunc]
      have hcard_ge : (V.filter (fun v => x ∈ bohrLift v δ)).card ≤
          (S.filter (fun p =>
            x ∈ Set.Ico (((p.2 : ℝ) - δ) / (p.1 : ℝ)) (((p.2 : ℝ) + δ) / (p.1 : ℝ)))).card := by
        have hsurj : V.filter (fun v => x ∈ bohrLift v δ) ⊆
            (S.filter (fun p =>
              x ∈ Set.Ico (((p.2 : ℝ) - δ) / (p.1 : ℝ))
                (((p.2 : ℝ) + δ) / (p.1 : ℝ)))).image Prod.fst := by
          intro v hv
          simp only [𝒜, 𝒠, Prod.exists] at hv ⊢
          obtain ⟨m, hm⟩ := 𝓱.mp hv.2
          refine ⟨v, m, ⟨?_, hm⟩, rfl⟩
          rw [mem_liftIdx]
          refine ⟨hv.1, ?_, ?_⟩
          · have hv1 : 1 ≤ v := hV v hv.1
            have hvr : (1 : ℝ) ≤ (v : ℝ) := 𝕥.mpr hv1
            have hv0 : (0 : ℝ) < (v : ℝ) := by linarith
            have hx_lt : (-(L : ℝ) + 1) * (v : ℝ) < (m : ℝ) + δ := by
              have h1 : -(L : ℝ) + 1 < ((m : ℝ) + δ) / (v : ℝ) := lt_of_le_of_lt hx.1 hm.2
              have h2 := mul_lt_mul_of_pos_right h1 hv0
              field_simp [hv0.ne'] at h2
              exact h2
            have hgt : ((-(L : ℤ) * (v : ℤ) : ℤ) : ℝ) < (m : ℝ) := by
              push_cast
              nlinarith
            exact le_of_lt (𝕅.mp hgt)
          · have hv1 : 1 ≤ v := hV v hv.1
            have hvr : (1 : ℝ) ≤ (v : ℝ) := 𝕥.mpr hv1
            have hv0 : (0 : ℝ) < (v : ℝ) := by linarith
            have hx_gt : (m : ℝ) - δ < (L : ℝ) * (v : ℝ) := by
              have h1 : ((m : ℝ) - δ) / (v : ℝ) < (L : ℝ) := lt_of_le_of_lt hm.1 hx.2
              have h2 := mul_lt_mul_of_pos_right h1 hv0
              field_simp [hv0.ne'] at h2
              linarith
            have hlt : (m : ℝ) < ((((L : ℤ) + 1) * (v : ℤ) : ℤ) : ℝ) := by
              push_cast
              nlinarith
            exact 𝕅.mp hlt
        exact le_trans (𝒧 hsurj) 𝔐
      exact hcard_ge
    have hNL_zero_out : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
        ∀ x : ℝ, x ∉ Set.Ico (-(L : ℝ) - 1) ((L : ℝ) + 2) → NL δ x = 0 := by
      intro δ hδ_pos hδ_lt x hx
      rw [hNL_card δ x, 𝖀, 𝕤]
      intro p hp hxp
      apply hx
      obtain ⟨hv, hm1, hm2⟩ := mem_liftIdx.mp hp
      have hv1 : 1 ≤ p.1 := hV p.1 hv
      have hvr : (1 : ℝ) ≤ (p.1 : ℝ) := 𝕥.mpr hv1
      have hv0 : (0 : ℝ) < (p.1 : ℝ) := by linarith
      have hm1r : -(L : ℝ) * (p.1 : ℝ) ≤ (p.2 : ℝ) := by
        have := Int.cast_le (R := ℝ).mpr hm1
        push_cast at this
        exact this
      have hm2r : (p.2 : ℝ) < ((L : ℝ) + 1) * (p.1 : ℝ) := by
        have := 𝕅 (R := ℝ).mpr hm2
        push_cast at this
        exact this
      constructor
      · have h1 : (-(L : ℝ) - 1) * (p.1 : ℝ) ≤ (p.2 : ℝ) - δ := by nlinarith
        have h2 : -(L : ℝ) - 1 ≤ ((p.2 : ℝ) - δ) / (p.1 : ℝ) := by
          rw [le_div_iff₀ hv0]
          exact h1
        exact le_trans h2 hxp.1
      · have h1 : (p.2 : ℝ) + δ < ((L : ℝ) + 2) * (p.1 : ℝ) := by nlinarith
        have h2 : ((p.2 : ℝ) + δ) / (p.1 : ℝ) < (L : ℝ) + 2 := by
          rw [div_lt_iff₀ hv0]
          exact h1
        exact lt_trans hxp.2 h2
    have hlower : ((2 * L - 1 : ℕ) : ℝ) * (∫ x in Set.Ico (0 : ℝ) 1, g δ₀ x) ≤
        ∫ x : ℝ, max ((NL δ₀ x : ℝ) - (k : ℝ)) 0 := by
      have h1 : (∫ x in Set.Ico (-(L : ℝ) + 1) (L : ℝ), g δ₀ x) =
          ((2 * L - 1 : ℕ) : ℝ) * ∫ x in Set.Ico (0 : ℝ) 1, g δ₀ x := by
        have ha : ((-(L : ℤ) + 1 : ℤ) : ℝ) = -(L : ℝ) + 1 := by push_cast; rfl
        have hb : ((-(L : ℤ) + 1 : ℤ) : ℝ) + ((2 * L - 1 : ℕ) : ℝ) = (L : ℝ) := by
          have h2L : 1 ≤ 2 * L := by omega
          rw [𝔸 h2L]
          push_cast
          ring
        rw [← ha, ← hb]
        exact setIntegral_Ico_int_length (hg_per δ₀) (hg_int δ₀) (-(L : ℤ) + 1) (2 * L - 1)
      rw [← h1, ← 𝓓 measurableSet_Ico]
      refine integral_mono ((integrable_indicator_iff measurableSet_Ico).mpr (hg_int δ₀ _ _))
        (integrable_excess_count_ico _ _ k) (fun x => ?_)
      by_cases hx : x ∈ Set.Ico (-(L : ℝ) + 1) (L : ℝ)
      · rw [𝖉 hx]
        simp only [g, hNL_eq_in hδ0 hδ0_lt x hx, le_refl]
      · rw [𝕶 hx]
        exact le_max_right _ _
    have hupper : (∫ x : ℝ, max ((NL δ₁ x : ℝ) - (k : ℝ)) 0) ≤
        ((2 * L + 3 : ℕ) : ℝ) * (∫ x in Set.Ico (0 : ℝ) 1, g δ₁ x) := by
      have h1 : (∫ x in Set.Ico (-(L : ℝ) - 1) ((L : ℝ) + 2), g δ₁ x) =
          ((2 * L + 3 : ℕ) : ℝ) * ∫ x in Set.Ico (0 : ℝ) 1, g δ₁ x := by
        have ha : ((-(L : ℤ) - 1 : ℤ) : ℝ) = -(L : ℝ) - 1 := by push_cast; rfl
        have hb : ((-(L : ℤ) - 1 : ℤ) : ℝ) + ((2 * L + 3 : ℕ) : ℝ) = (L : ℝ) + 2 := by
          push_cast
          ring
        rw [← ha, ← hb]
        exact setIntegral_Ico_int_length (hg_per δ₁) (hg_int δ₁) (-(L : ℤ) - 1) (2 * L + 3)
      rw [← h1, ← 𝓓 measurableSet_Ico]
      refine integral_mono (integrable_excess_count_ico _ _ k)
        ((integrable_indicator_iff measurableSet_Ico).mpr (hg_int δ₁ _ _)) (fun x => ?_)
      by_cases hx : x ∈ Set.Ico (-(L : ℝ) - 1) ((L : ℝ) + 2)
      · rw [𝖉 hx]
        simp only [g]
        exact max_le_max_right 0
          (sub_le_sub_right (𝓨.mpr (hNL_le hδ1_pos hδ1 x)) (k : ℝ))
      · rw [𝕶 hx, hNL_zero_out hδ1_pos hδ1 x hx]
        simp only [𝔎, zero_sub]
        exact max_le (neg_nonpos.mpr (𝒤 k)) le_rfl
    have hdil := real_dilation_excess_mono c r hr k hk hδ0 hδ01
    have hmul0 : ((2 * L - 1 : ℕ) : ℝ) * ((1 / δ₀) * ∫ x in Set.Ico (0 : ℝ) 1, g δ₀ x) ≤
        (1 / δ₀) * ∫ x : ℝ, max ((NL δ₀ x : ℝ) - (k : ℝ)) 0 := by
      calc ((2 * L - 1 : ℕ) : ℝ) * ((1 / δ₀) * ∫ x in Set.Ico (0 : ℝ) 1, g δ₀ x)
          = (1 / δ₀) * (((2 * L - 1 : ℕ) : ℝ) * ∫ x in Set.Ico (0 : ℝ) 1, g δ₀ x) := by ring
        _ ≤ (1 / δ₀) * ∫ x : ℝ, max ((NL δ₀ x : ℝ) - (k : ℝ)) 0 :=
            mul_le_mul_of_nonneg_left hlower (by positivity)
    have hmul1 : (1 / δ₁) * ∫ x : ℝ, max ((NL δ₁ x : ℝ) - (k : ℝ)) 0 ≤
        ((2 * L + 3 : ℕ) : ℝ) * ((1 / δ₁) * ∫ x in Set.Ico (0 : ℝ) 1, g δ₁ x) := by
      calc (1 / δ₁) * ∫ x : ℝ, max ((NL δ₁ x : ℝ) - (k : ℝ)) 0
          ≤ (1 / δ₁) * (((2 * L + 3 : ℕ) : ℝ) * ∫ x in Set.Ico (0 : ℝ) 1, g δ₁ x) :=
            mul_le_mul_of_nonneg_left hupper (by positivity)
        _ = ((2 * L + 3 : ℕ) : ℝ) * ((1 / δ₁) * ∫ x in Set.Ico (0 : ℝ) 1, g δ₁ x) := by ring
    exact le_trans hmul0 (le_trans hdil hmul1)
  let A0 : ℝ := (1 / δ₀) * ∫ x in Set.Ico (0 : ℝ) 1, g δ₀ x
  let A1 : ℝ := (1 / δ₁) * ∫ x in Set.Ico (0 : ℝ) 1, g δ₁ x
  by_contra hgt
  push Not at hgt
  have hdiff : 0 < A0 - A1 := sub_pos.mpr hgt
  obtain ⟨N, hN⟩ := exists_nat_gt ((A0 + 3 * A1) / (2 * (A0 - A1)))
  let L : ℕ := max N 1
  have hL1 : 1 ≤ L := le_max_right N 1
  have hLN : (N : ℝ) ≤ (L : ℝ) := 𝓨.mpr (le_max_left N 1)
  have hineq := hmain_L L hL1
  have h2L : 1 ≤ 2 * L := by omega
  rw [𝔸 h2L] at hineq
  push_cast at hineq
  have hmul_N : (A0 + 3 * A1) < (L : ℝ) * (2 * (A0 - A1)) := by
    have hlt1 : (A0 + 3 * A1) / (2 * (A0 - A1)) < (L : ℝ) := lt_of_lt_of_le hN hLN
    have h2pos : 0 < 2 * (A0 - A1) := by linarith
    exact (div_lt_iff₀ h2pos).mp hlt1
  linarith

end PeriodicLift

section MainTheorem

private lemma layer_cake_nat_identity :
    ∀ (a n : ℕ), a ≤ n →
      (a : ℝ) * ((a : ℝ) - 1) - 2 * max ((a : ℝ) - 1) 0 =
        2 * ∑ k ∈ 𝓋 2 n, max ((a : ℝ) - (k : ℝ)) 0 := by
  intro a
  induction a with
  | zero =>
    intro n _
    have hsum : ∑ k ∈ 𝓋 2 n, max ((0 : ℝ) - (k : ℝ)) 0 = 0 := 𝓺 (fun k _ => max_eq_right (by linarith [𝒤 (α := ℝ) k]))
    simp only [𝔎]
    rw [hsum]
    simp
  | succ a ih =>
    intro n han
    cases a with
    | zero =>
      have hsum : ∑ k ∈ 𝓋 2 n, max ((1 : ℝ) - (k : ℝ)) 0 = 0 := by
        refine 𝓺 (fun k hk => ?_)
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr (𝓏.mp hk).1
        exact max_eq_right (by linarith)
      simp [hsum]
    | succ a =>
      have hprev := ih n (by omega)
      have ha1 : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by push_cast; linarith [𝒤 (α := ℝ) a]
      have ha2 : (1 : ℝ) ≤ ((a + 2 : ℕ) : ℝ) := by push_cast; linarith [𝒤 (α := ℝ) a]
      have hdiff_sum :
          (∑ k ∈ 𝓋 2 n, max (((a + 2 : ℕ) : ℝ) - (k : ℝ)) 0) -
            (∑ k ∈ 𝓋 2 n, max (((a + 1 : ℕ) : ℝ) - (k : ℝ)) 0) = (a : ℝ) := by
        rw [← 𝔛]
        have hterm : ∀ k ∈ 𝓋 2 n,
            max (((a + 2 : ℕ) : ℝ) - (k : ℝ)) 0 - max (((a + 1 : ℕ) : ℝ) - (k : ℝ)) 0 =
              if k < a + 2 then (1 : ℝ) else 0 := by
          intro k _
          by_cases hlt : k < a + 2
          · rw [if_pos hlt]
            have hle1 : (k : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := 𝓨.mpr (by omega)
            have hle2 : (k : ℝ) ≤ ((a + 2 : ℕ) : ℝ) := 𝓨.mpr (by omega)
            rw [max_eq_left (sub_nonneg.mpr hle2), max_eq_left (sub_nonneg.mpr hle1)]
            push_cast
            ring
          · rw [if_neg hlt]
            have hge2 : ((a + 2 : ℕ) : ℝ) ≤ (k : ℝ) := 𝓨.mpr (by omega)
            have hge1 : ((a + 1 : ℕ) : ℝ) ≤ (k : ℝ) := 𝓨.mpr (by omega)
            rw [max_eq_right (sub_nonpos.mpr hge2), max_eq_right (sub_nonpos.mpr hge1), sub_self]
        rw [𝒢 rfl hterm, ← 𝓳, 𝔣, nsmul_eq_mul,
          mul_one]
        have hfilt : (𝓋 2 n).filter (fun k => k < a + 2) = 𝓋 2 (a + 2) := by
          ext k
          simp only [𝒜, 𝓏]
          omega
        rw [hfilt, Nat.card_Ico]
        have : a + 2 - 2 = a := by omega
        rw [this]
      rw [max_eq_left (sub_nonneg.mpr ha2)]
      rw [max_eq_left (sub_nonneg.mpr ha1)] at hprev
      have hcast2 : ((a + 1 + 1 : ℕ) : ℝ) = ((a + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast2]
      push_cast at hprev hdiff_sum ⊢
      linarith

theorem dilation_spillover (V : Finset ℕ) (hV : ∀ v ∈ V, 0 < v)
    {δ₀ δ₁ : ℝ} (hδ0 : 0 < δ₀) (hδ01 : δ₀ ≤ δ₁) (hδ1 : δ₁ < 1 / 2) :
    (δ₁ / δ₀) * (pVol V δ₀ - 2 * wVol V δ₀) ≤ pVol V δ₁ - 2 * wVol V δ₁ := by
  have hδ1_pos : 0 < δ₁ := lt_of_lt_of_le hδ0 hδ01
  let n : ℕ := V.card
  have hdecomp : ∀ δ : ℝ,
      pVol V δ - 2 * wVol V δ =
        2 * ∑ k ∈ 𝓋 2 n,
          ∫ x in Set.Ico (0 : ℝ) 1, max ((multFunc V δ x : ℝ) - (k : ℝ)) 0 := by
    intro δ
    have hp_int : IntegrableOn
        (fun x : ℝ => (multFunc V δ x : ℝ) * ((multFunc V δ x : ℝ) - 1)) (Set.Ico (0 : ℝ) 1) := by
      refine integrableOn_ico_of_measurable_bounded (C := (n : ℝ) * ((n : ℝ) + 1)) ?_ ?_
      · exact (measurable_multFunc V δ).mul ((measurable_multFunc V δ).sub measurable_const)
      · intro x
        have hm : (multFunc V δ x : ℝ) ≤ (n : ℝ) := 𝓨.mpr (multFunc_le_card V δ x)
        have h0 : (0 : ℝ) ≤ (multFunc V δ x : ℝ) := 𝒤 _
        rw [𝔕, abs_mul, abs_of_nonneg h0]
        have hsub : |(multFunc V δ x : ℝ) - 1| ≤ (n : ℝ) + 1 := by
          rw [abs_le]
          constructor <;> linarith
        exact mul_le_mul hm hsub (abs_nonneg _) (𝒤 _)
    have hw_int : IntegrableOn
        (fun x : ℝ => max ((multFunc V δ x : ℝ) - 1) 0) (Set.Ico (0 : ℝ) 1) := by
      refine integrableOn_ico_of_measurable_bounded (C := (n : ℝ)) ?_ ?_
      · exact ((measurable_multFunc V δ).sub measurable_const).max measurable_const
      · intro x
        rw [𝔕, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [𝓨 (α := ℝ).mpr (multFunc_le_card V δ x)])
          (𝒤 _)
    have hk_int : ∀ k : ℕ, IntegrableOn
        (fun x : ℝ => max ((multFunc V δ x : ℝ) - (k : ℝ)) 0) (Set.Ico (0 : ℝ) 1) := by
      intro k
      refine integrableOn_ico_of_measurable_bounded (C := (n : ℝ)) ?_ ?_
      · exact ((measurable_multFunc V δ).sub measurable_const).max measurable_const
      · intro x
        rw [𝔕, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [𝓨 (α := ℝ).mpr (multFunc_le_card V δ x), 𝒤 (α := ℝ) k]) (𝒤 _)
    unfold pVol wVol
    rw [← integral_const_mul, ← integral_sub hp_int (hw_int.const_mul 2)]
    have hpt : (fun x : ℝ =>
        (multFunc V δ x : ℝ) * ((multFunc V δ x : ℝ) - 1) -
          2 * max ((multFunc V δ x : ℝ) - 1) 0) =
        fun x : ℝ =>
          2 * ∑ k ∈ 𝓋 2 n, max ((multFunc V δ x : ℝ) - (k : ℝ)) 0 := by
      ext x
      exact layer_cake_nat_identity (multFunc V δ x) n (multFunc_le_card V δ x)
    rw [hpt, integral_const_mul, integral_finsetSum _ (fun k _ => hk_int k)]
  rw [hdecomp δ₀, hdecomp δ₁]
  have hsum :
      (δ₁ / δ₀) *
          (∑ k ∈ 𝓋 2 n,
            ∫ x in Set.Ico (0 : ℝ) 1, max ((multFunc V δ₀ x : ℝ) - (k : ℝ)) 0) ≤
        ∑ k ∈ 𝓋 2 n,
          ∫ x in Set.Ico (0 : ℝ) 1, max ((multFunc V δ₁ x : ℝ) - (k : ℝ)) 0 := by
    rw [𝒻]
    refine 𝒨 (fun k hk => ?_)
    have hk_pos : 0 < k := by
      have := (𝓏.mp hk).1
      omega
    have hper := periodic_dilation_excess_mono V hV k hk_pos hδ0 hδ01 hδ1
    have hmul := mul_le_mul_of_nonneg_left hper hδ1_pos.le
    have h1 : δ₁ * ((1 / δ₀) * ∫ x in Set.Ico (0 : ℝ) 1, max ((multFunc V δ₀ x : ℝ) - (k : ℝ)) 0) =
        (δ₁ / δ₀) * ∫ x in Set.Ico (0 : ℝ) 1, max ((multFunc V δ₀ x : ℝ) - (k : ℝ)) 0 := by
      ring
    have h2 : δ₁ * ((1 / δ₁) * ∫ x in Set.Ico (0 : ℝ) 1, max ((multFunc V δ₁ x : ℝ) - (k : ℝ)) 0) =
        ∫ x in Set.Ico (0 : ℝ) 1, max ((multFunc V δ₁ x : ℝ) - (k : ℝ)) 0 := by
      field_simp [hδ1_pos.ne']
    linarith
  linarith

end MainTheorem

end LRMod2

/-!
Module 3 of the Hu-Jing proof of Tao's 2017 theorem on the Lonely Runner Conjecture.

This file proves:
1. Single Bohr set measure and base identities for multiplicity, uncovered measure, excess
   multiplicity, and pair overlaps (Section 3.1, Lemma 3.1).
2. Type I loss bound `typeILoss V (1 / (2 * V.card)) ≤ gVol V (1 / (2 * V.card))`.
3. Type II pair intersection bounds (Section 3.2, Lemma 3.3).
4. Main assembly `tao_2017_of_inputs` combining the arithmetic theorem (Module 1) and the
   dilation spillover inequality (Module 2) to prove Tao's 2017 Lonely Runner theorem.
-/

namespace LRMod3

open MeasureTheory Set Filter
open scoped BigOperators

/- ### Core definitions (shared with Modules 1 and 2) -/

def bohrLift (v : ℕ) (δ : ℝ) : Set ℝ :=
  ⋃ m : ℤ, Set.Ico (((m : ℝ) - δ) / (v : ℝ)) (((m : ℝ) + δ) / (v : ℝ))

noncomputable def multFunc (V : Finset ℕ) (δ : ℝ) (x : ℝ) : ℕ := by
  classical
  exact (V.filter (fun v => x ∈ bohrLift v δ)).card

noncomputable def gVol (V : Finset ℕ) (δ : ℝ) : ℝ :=
  𝕡.real {x ∈ Set.Ico (0 : ℝ) 1 | multFunc V δ x = 0}

noncomputable def wVol (V : Finset ℕ) (δ : ℝ) : ℝ :=
  ∫ x in Set.Ico (0 : ℝ) 1, max ((multFunc V δ x : ℝ) - 1) 0

noncomputable def pVol (V : Finset ℕ) (δ : ℝ) : ℝ :=
  ∫ x in Set.Ico (0 : ℝ) 1, (multFunc V δ x : ℝ) * ((multFunc V δ x : ℝ) - 1)

noncomputable def typeILoss (V : Finset ℕ) (δ : ℝ) : ℝ := by
  classical
  exact 2 * δ * ∑ q ∈ V.biUnion 𝓪, (𝓉 q : ℝ) *
    ((∑ v ∈ V.filter (q ∣ ·), (1 : ℝ) / (v : ℝ)) -
      if h : (V.filter (q ∣ ·)).Nonempty then (1 : ℝ) / ((V.filter (q ∣ ·)).min' h : ℝ) else 0)

/- ### Section 1: Bohr cells and single Bohr set measure -/

def bohrCell (v : ℕ) (δ : ℝ) (m : ℤ) : Set ℝ :=
  Set.Ico (((m : ℝ) - δ) / (v : ℝ)) (((m : ℝ) + δ) / (v : ℝ))

lemma bohrLift_eq_iUnion (v : ℕ) (δ : ℝ) :
    bohrLift v δ = ⋃ m : ℤ, bohrCell v δ m := rfl

lemma measurableSet_bohrCell (v : ℕ) (δ : ℝ) (m : ℤ) :
    MeasurableSet (bohrCell v δ m) :=
  measurableSet_Ico

lemma measurableSet_bohrLift (v : ℕ) (δ : ℝ) :
    MeasurableSet (bohrLift v δ) :=
  MeasurableSet.iUnion fun _ => measurableSet_Ico

lemma mem_bohrCell_iff {v : ℕ} (hv : 0 < v) {δ : ℝ} {m : ℤ} {x : ℝ} :
    x ∈ bohrCell v δ m ↔ (m : ℝ) - δ ≤ (v : ℝ) * x ∧ (v : ℝ) * x < (m : ℝ) + δ := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  simp only [bohrCell, mem_Ico, div_le_iff₀ hvR, lt_div_iff₀ hvR, mul_comm x (v : ℝ)]

lemma bohrCell_mono {v : ℕ} (hv : 0 < v) {δ₀ δ₁ : ℝ} (hδ : δ₀ ≤ δ₁) (m : ℤ) :
    bohrCell v δ₀ m ⊆ bohrCell v δ₁ m := by
  intro x hx
  rw [mem_bohrCell_iff hv] at hx ⊢
  exact ⟨by linarith, by linarith⟩

lemma bohrLift_mono {v : ℕ} (hv : 0 < v) {δ₀ δ₁ : ℝ} (hδ : δ₀ ≤ δ₁) :
    bohrLift v δ₀ ⊆ bohrLift v δ₁ :=
  iUnion_mono fun m => bohrCell_mono hv hδ m

lemma bohrCell_pairwiseDisjoint {v : ℕ} (hv : 0 < v) {δ : ℝ} (hδ : δ < 1 / 2) :
    Pairwise fun m₁ m₂ => Disjoint (bohrCell v δ m₁) (bohrCell v δ m₂) := by
  intro m₁ m₂ hne
  rw [𝓫]
  intro x hx₁ hx₂
  rw [mem_bohrCell_iff hv] at hx₁ hx₂
  have h1 : ((m₁ - m₂ : ℤ) : ℝ) < 1 := by push_cast; linarith
  have h2 : ((m₂ - m₁ : ℤ) : ℝ) < 1 := by push_cast; linarith
  have h1' : m₁ - m₂ < 1 := by exact_mod_cast h1
  have h2' : m₂ - m₁ < 1 := by exact_mod_cast h2
  omega

lemma mem_bohrCell_add_int {v : ℕ} (hv : 0 < v) {δ : ℝ} {m k : ℤ} {x : ℝ} :
    x + (k : ℝ) ∈ bohrCell v δ (m + (v : ℤ) * k) ↔ x ∈ bohrCell v δ m := by
  rw [mem_bohrCell_iff hv, mem_bohrCell_iff hv]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma mem_bohrLift_add_int {v : ℕ} (hv : 0 < v) {δ : ℝ} (k : ℤ) {x : ℝ} :
    x + (k : ℝ) ∈ bohrLift v δ ↔ x ∈ bohrLift v δ := by
  simp only [bohrLift_eq_iUnion, mem_iUnion]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m - (v : ℤ) * k, ?_⟩
    have hm' : x + (k : ℝ) ∈ bohrCell v δ ((m - (v : ℤ) * k) + (v : ℤ) * k) := by
      simpa using hm
    exact (mem_bohrCell_add_int hv).mp hm'
  · rintro ⟨m, hm⟩
    exact ⟨m + (v : ℤ) * k, (mem_bohrCell_add_int hv).mpr hm⟩

lemma mem_bohrLift_mul {d u : ℕ} (hd : 0 < d) (hu : 0 < u) {δ : ℝ} {x : ℝ} :
    x ∈ bohrLift (d * u) δ ↔ (d : ℝ) * x ∈ bohrLift u δ := by
  have hdu : 0 < d * u := 𝓆 hd hu
  simp only [bohrLift_eq_iUnion, mem_iUnion, mem_bohrCell_iff hdu, mem_bohrCell_iff hu]
  have hmul : ((d * u : ℕ) : ℝ) * x = (u : ℝ) * ((d : ℝ) * x) := by push_cast; ring
  simp only [hmul]

lemma volume_real_Ico_eq {a b : ℝ} (hab : a ≤ b) :
    volume.real (Set.Ico a b) = b - a := by
  simp [Measure.real, 𝒼, 𝔞 (sub_nonneg.mpr hab)]

def wrappedCell (v : ℕ) (δ : ℝ) (a : ℕ) : Set ℝ :=
  if a = 0 then
    Set.Ico 0 (δ / (v : ℝ)) ∪ Set.Ico (1 - δ / (v : ℝ)) 1
  else
    Set.Ico (((a : ℝ) - δ) / (v : ℝ)) (((a : ℝ) + δ) / (v : ℝ))

lemma measurableSet_wrappedCell (v : ℕ) (δ : ℝ) (a : ℕ) :
    MeasurableSet (wrappedCell v δ a) := by
  unfold wrappedCell
  split_ifs
  · exact measurableSet_Ico.union measurableSet_Ico
  · exact measurableSet_Ico

lemma Ico_inter_bohrLift_eq_biUnion_wrappedCell {v : ℕ} (hv : 0 < v) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ = ⋃ a ∈ 𝒝 v, wrappedCell v δ a := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  ext x
  simp only [mem_inter_iff, mem_Ico, bohrLift_eq_iUnion, mem_iUnion, 𝒹]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, m, hm⟩
    rw [mem_bohrCell_iff hv] at hm
    have hvx0 : 0 ≤ (v : ℝ) * x := mul_nonneg hvR.le hx0
    have hvx1 : (v : ℝ) * x < (v : ℝ) := (mul_lt_iff_lt_one_right hvR).mpr hx1
    have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith
    have hm_lt : (m : ℝ) < (v : ℝ) + 1 := by linarith
    have hm_ge : (0 : ℤ) ≤ m := by
      have : (-1 : ℤ) < m := by exact_mod_cast hm_gt
      omega
    have hm_le : m ≤ (v : ℤ) := by
      have : m < (v : ℤ) + 1 := by exact_mod_cast hm_lt
      omega
    by_cases hm0 : m = 0
    · refine ⟨0, hv, ?_⟩
      simp only [wrappedCell, ↓reduceIte, mem_union, mem_Ico]
      left
      refine ⟨hx0, (lt_div_iff₀ hvR).mpr ?_⟩
      subst hm0; simp at hm; linarith
    · by_cases hmv : m = (v : ℤ)
      · refine ⟨0, hv, ?_⟩
        simp only [wrappedCell, ↓reduceIte, mem_union, mem_Ico]
        right
        refine ⟨?_, hx1⟩
        have h1 : (v : ℝ) - δ ≤ (v : ℝ) * x := by subst hmv; push_cast at hm; linarith
        have h2 : 1 - x ≤ δ / (v : ℝ) := by rw [le_div_iff₀ hvR]; linarith
        linarith
      · have hpos : 0 < m := lt_of_le_of_ne hm_ge (Ne.symm hm0)
        have hltv : m < (v : ℤ) := lt_of_le_of_ne hm_le hmv
        refine ⟨m.toNat, by omega, ?_⟩
        have hne : m.toNat ≠ 0 := by omega
        have hcast : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_ge
        simp only [wrappedCell, hne, ↓reduceIte, mem_Ico, hcast, div_le_iff₀ hvR, lt_div_iff₀ hvR]
        exact ⟨by linarith, by linarith⟩
  · rintro ⟨a, ha, hxa⟩
    unfold wrappedCell at hxa
    split_ifs at hxa with ha0
    · rcases hxa with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h2' : (v : ℝ) * x < δ := by rwa [lt_div_iff₀ hvR, mul_comm] at h2
        have hdv : δ / (v : ℝ) < 1 := (div_lt_one hvR).mpr (by linarith)
        refine ⟨⟨h1, h2.trans hdv⟩, 0, ?_⟩
        rw [mem_bohrCell_iff hv]
        simp; exact ⟨by linarith [mul_nonneg hvR.le h1], h2'⟩
      · have h1' : (v : ℝ) - δ ≤ (v : ℝ) * x := by
          have : 1 - x ≤ δ / (v : ℝ) := by linarith
          rw [le_div_iff₀ hvR] at this
          linarith
        have hdv : δ / (v : ℝ) < 1 := (div_lt_one hvR).mpr (by linarith)
        refine ⟨⟨by linarith, h2⟩, (v : ℤ), ?_⟩
        rw [mem_bohrCell_iff hv]
        push_cast
        have hvx : (v : ℝ) * x < (v : ℝ) := (mul_lt_iff_lt_one_right hvR).mpr h2
        exact ⟨h1', by linarith only [hvx, hδ0]⟩
    · have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast 𝓮 ha0
      have hav : (a : ℝ) ≤ (v : ℝ) - 1 := by
        have : a + 1 ≤ v := ha
        have : (a : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast this
        linarith
      rcases hxa with ⟨h1, h2⟩
      have hx0 : 0 ≤ x := by
        have : 0 ≤ ((a : ℝ) - δ) / (v : ℝ) := div_nonneg (by linarith) hvR.le
        linarith
      have hx1 : x < 1 := by
        have : ((a : ℝ) + δ) / (v : ℝ) < 1 := (div_lt_one hvR).mpr (by linarith)
        linarith
      refine ⟨⟨hx0, hx1⟩, (a : ℤ), ?_⟩
      rw [mem_bohrCell_iff hv]
      rw [div_le_iff₀ hvR, mul_comm] at h1
      rw [lt_div_iff₀ hvR, mul_comm] at h2
      exact ⟨by push_cast; exact h1, by push_cast; exact h2⟩

lemma wrappedCell_pairwiseDisjoint {v : ℕ} (hv : 0 < v) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    (𝒝 v : Set ℕ).PairwiseDisjoint (wrappedCell v δ) := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hsub0 : wrappedCell v δ 0 ⊆ bohrCell v δ 0 ∪ bohrCell v δ (v : ℤ) := by
    intro x hx
    simp only [wrappedCell, ↓reduceIte, mem_union, mem_Ico] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [mem_bohrCell_iff hv]
      rw [lt_div_iff₀ hvR, mul_comm] at h2
      exact ⟨by simp; linarith [mul_nonneg hvR.le h1], by simp; exact h2⟩
    · right
      rw [mem_bohrCell_iff hv]
      have : 1 - x ≤ δ / (v : ℝ) := by linarith
      rw [le_div_iff₀ hvR] at this
      push_cast
      have hvx : (v : ℝ) * x < (v : ℝ) := (mul_lt_iff_lt_one_right hvR).mpr h2
      exact ⟨by linarith only [this], by linarith only [hvx, hδ0]⟩
  have hsubPos : ∀ a ≠ 0, wrappedCell v δ a = bohrCell v δ (a : ℤ) := by
    intro a ha
    simp [wrappedCell, ha, bohrCell]
  have hpd := bohrCell_pairwiseDisjoint hv hδ
  intro a ha b hb hab
  simp only [𝓙, 𝒹] at ha hb
  rw [𝔶]
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b ≠ 0 := hab.symm
    rw [hsubPos b hb0]
    refine Disjoint.mono_left hsub0 ?_
    rw [disjoint_union_left]
    exact ⟨hpd (by omega), hpd (by omega)⟩
  · by_cases hb0 : b = 0
    · subst hb0
      rw [hsubPos a ha0]
      refine Disjoint.mono_right hsub0 ?_
      rw [disjoint_union_right]
      exact ⟨hpd (by omega), hpd (by omega)⟩
    · rw [hsubPos a ha0, hsubPos b hb0]
      exact hpd (by exact_mod_cast hab)

lemma volume_real_wrappedCell {v : ℕ} (hv : 0 < v) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (a : ℕ) :
    volume.real (wrappedCell v δ a) = 2 * δ / (v : ℝ) := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  unfold wrappedCell
  split_ifs with ha0
  · have hdisj : Disjoint (Set.Ico (0 : ℝ) (δ / (v : ℝ))) (Set.Ico (1 - δ / (v : ℝ)) 1) := by
      rw [𝓫]
      intro x hx1 hx2
      have hdv : δ / (v : ℝ) < 1 / 2 := by
        calc δ / (v : ℝ) ≤ δ / 1 := div_le_div_of_nonneg_left hδ0.le one_pos hv1
          _ = δ := div_one δ
          _ < 1 / 2 := hδ
      linarith [hx1.2, hx2.1]
    have hfin1 : volume (Set.Ico (0 : ℝ) (δ / (v : ℝ))) ≠ ⊤ := by simp [𝒼]
    have hfin2 : volume (Set.Ico (1 - δ / (v : ℝ)) 1) ≠ ⊤ := by simp [𝒼]
    rw [measureReal_union hdisj measurableSet_Ico hfin1 hfin2]
    rw [volume_real_Ico_eq (by positivity), volume_real_Ico_eq (by linarith [div_pos hδ0 hvR])]
    ring
  · have hle : ((a : ℝ) - δ) / (v : ℝ) ≤ ((a : ℝ) + δ) / (v : ℝ) := by
      apply div_le_div_of_nonneg_right _ hvR.le
      linarith
    rw [volume_real_Ico_eq hle]
    ring

lemma volume_real_Ico_inter_bohrLift {v : ℕ} (hv : 0 < v) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    volume.real (Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ) = 2 * δ := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  rw [Ico_inter_bohrLift_eq_biUnion_wrappedCell hv hδ0 hδ]
  rw [measureReal_biUnion_finset (wrappedCell_pairwiseDisjoint hv hδ0 hδ)
    (fun a _ => measurableSet_wrappedCell v δ a)
    (fun a _ => by
      unfold wrappedCell
      split_ifs
      · exact (measure_union_le _ _).trans_lt (by simp [𝒼]) |>.ne
      · simp [𝒼])]
  calc
    ∑ a ∈ 𝒝 v, volume.real (wrappedCell v δ a)
        = ∑ _a ∈ 𝒝 v, (2 * δ / (v : ℝ)) := 𝒢 rfl fun a _ => volume_real_wrappedCell hv hδ0 hδ a
    _ = (v : ℝ) * (2 * δ / (v : ℝ)) := by simp
    _ = 2 * δ := by field_simp

/- ### Section 2: Base identities and Type I loss bound (Section 3.1) -/

lemma multFunc_eq_sum_indicator (V : Finset ℕ) (δ : ℝ) (x : ℝ) :
    (multFunc V δ x : ℝ) = ∑ v ∈ V, (bohrLift v δ).indicator (fun _ => (1 : ℝ)) x := by
  classical
  unfold multFunc
  rw [𝖅, 𝕹]
  refine 𝒢 rfl fun v _ => ?_
  by_cases hx : x ∈ bohrLift v δ <;> simp [hx]

lemma setIntegral_indicator_one_Ico {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ x in Set.Ico (0 : ℝ) 1, s.indicator (fun _ => (1 : ℝ)) x =
      volume.real (Set.Ico (0 : ℝ) 1 ∩ s) := by
  have h1 : (fun x => s.indicator (fun _ => (1 : ℝ)) x) = s.indicator (1 : ℝ → ℝ) := rfl
  rw [h1, integral_indicator_one hs]
  simp only [Measure.real, Measure.restrict_apply hs, Set.inter_comm]

lemma integrableOn_indicator_one_Ico {s : Set ℝ} (hs : MeasurableSet s) :
    IntegrableOn (s.indicator (fun _ => (1 : ℝ))) (Set.Ico (0 : ℝ) 1) volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    simp [𝒼]
  exact (integrable_const (1 : ℝ)).indicator hs

lemma zero_multFunc_eq_compl_biUnion (V : Finset ℕ) (δ : ℝ) :
    {x : ℝ | multFunc V δ x = 0} = (⋃ v ∈ V, bohrLift v δ)ᶜ := by
  classical
  ext x
  simp only [mem_ofPred_eq, multFunc, 𝖀, 𝕤,
    mem_compl_iff, mem_iUnion, not_exists]

lemma measurableSet_zero_multFunc (V : Finset ℕ) (δ : ℝ) :
    MeasurableSet {x : ℝ | multFunc V δ x = 0} := by
  rw [zero_multFunc_eq_compl_biUnion]
  exact (𝔈 V fun v _ => measurableSet_bohrLift v δ).compl

lemma gVol_eq_one_sub_union (V : Finset ℕ) (δ : ℝ) :
    gVol V δ = 1 - volume.real (Set.Ico (0 : ℝ) 1 ∩ ⋃ v ∈ V, bohrLift v δ) := by
  unfold gVol
  have hset : {x ∈ Set.Ico (0 : ℝ) 1 | multFunc V δ x = 0} =
      Set.Ico (0 : ℝ) 1 \ (Set.Ico (0 : ℝ) 1 ∩ ⋃ v ∈ V, bohrLift v δ) := by
    ext x
    have := Set.ext_iff.mp (zero_multFunc_eq_compl_biUnion V δ) x
    simp only [mem_ofPred_eq, mem_compl_iff] at this
    simp only [mem_ofPred_eq, Set.mem_sdiff, mem_inter_iff, this]
    tauto
  rw [hset]
  have hm : MeasurableSet (Set.Ico (0 : ℝ) 1 ∩ ⋃ v ∈ V, bohrLift v δ) :=
    measurableSet_Ico.inter (𝔈 V fun v _ => measurableSet_bohrLift v δ)
  have hfin : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤ := by simp [𝒼]
  rw [measureReal_sdiff (μ := volume) inter_subset_left hm hfin,
    volume_real_Ico_eq (by norm_num : (0 : ℝ) ≤ 1)]
  ring

lemma setIntegral_multFunc {V : Finset ℕ} (hV : ∀ v ∈ V, 0 < v) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    ∫ x in Set.Ico (0 : ℝ) 1, (multFunc V δ x : ℝ) = 2 * δ * (V.card : ℝ) := by
  have hfun : (fun x => (multFunc V δ x : ℝ)) =
      fun x => ∑ v ∈ V, (bohrLift v δ).indicator (fun _ => (1 : ℝ)) x := by
    ext x; exact multFunc_eq_sum_indicator V δ x
  rw [hfun, integral_finsetSum V (fun v _ => integrableOn_indicator_one_Ico (measurableSet_bohrLift v δ))]
  calc
    ∑ v ∈ V, ∫ x in Set.Ico (0 : ℝ) 1, (bohrLift v δ).indicator (fun _ => (1 : ℝ)) x
        = ∑ v ∈ V, volume.real (Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ) := 𝒢 rfl fun v _ => setIntegral_indicator_one_Ico (measurableSet_bohrLift v δ)
    _ = ∑ _v ∈ V, (2 * δ) := 𝒢 rfl fun v hv => volume_real_Ico_inter_bohrLift (hV v hv) hδ0 hδ
    _ = 2 * δ * (V.card : ℝ) := by simp [mul_comm]

lemma wVol_eq {V : Finset ℕ} (hV : ∀ v ∈ V, 0 < v) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    wVol V δ = 2 * δ * (V.card : ℝ) - 1 + gVol V δ := by
  have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    simp [𝒼]
  let Z : Set ℝ := {x : ℝ | multFunc V δ x = 0}
  have hZm : MeasurableSet Z := measurableSet_zero_multFunc V δ
  have hpt : ∀ x : ℝ, max ((multFunc V δ x : ℝ) - 1) 0 =
      ((multFunc V δ x : ℝ) - (1 : ℝ)) + Z.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : multFunc V δ x = 0
    · have hxZ : x ∈ Z := hx
      simp [hx, hxZ]
    · have hxZ : x ∉ Z := hx
      have hge : (1 : ℝ) ≤ (multFunc V δ x : ℝ) := by exact_mod_cast 𝓮 hx
      simp [hxZ, max_eq_left (sub_nonneg.mpr hge)]
  have hintM : IntegrableOn (fun x => (multFunc V δ x : ℝ)) (Set.Ico (0 : ℝ) 1) volume := by
    have hfun : (fun x => (multFunc V δ x : ℝ)) =
        fun x => ∑ v ∈ V, (bohrLift v δ).indicator (fun _ => (1 : ℝ)) x := by
      ext x; exact multFunc_eq_sum_indicator V δ x
    rw [hfun]
    exact integrable_finsetSum V fun v _ => integrableOn_indicator_one_Ico (measurableSet_bohrLift v δ)
  have hint1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ico (0 : ℝ) 1) volume :=
    integrable_const (1 : ℝ)
  have hintM1 : IntegrableOn (fun x => (multFunc V δ x : ℝ) - (1 : ℝ)) (Set.Ico (0 : ℝ) 1) volume :=
    hintM.sub hint1
  have hintZ : IntegrableOn (Z.indicator (fun _ => (1 : ℝ))) (Set.Ico (0 : ℝ) 1) volume :=
    integrableOn_indicator_one_Ico hZm
  unfold wVol
  simp_rw [hpt]
  rw [integral_add hintM1 hintZ, integral_sub hintM hint1]
  rw [setIntegral_multFunc hV hδ0 hδ, setIntegral_const, setIntegral_indicator_one_Ico hZm]
  rw [volume_real_Ico_eq (by norm_num : (0 : ℝ) ≤ 1)]
  simp only [smul_eq_mul, mul_one, sub_zero]
  have hZeq : Set.Ico (0 : ℝ) 1 ∩ Z = {x ∈ Set.Ico (0 : ℝ) 1 | multFunc V δ x = 0} := rfl
  rw [hZeq]
  rfl

noncomputable def pairInter (u v : ℕ) (δ : ℝ) : ℝ :=
  𝕡.real (Set.Ico (0 : ℝ) 1 ∩ bohrLift u δ ∩ bohrLift v δ)

noncomputable def pairQ (u v : ℕ) (δ : ℝ) : ℝ :=
  pairInter u v δ - 2 * δ * (Nat.gcd u v : ℝ) / (max u v : ℝ)

noncomputable def qVol (V : Finset ℕ) (δ : ℝ) : ℝ :=
  ∑ p ∈ V.offDiag, pairQ p.1 p.2 δ

lemma pVol_eq_sum_pairInter (V : Finset ℕ) (δ : ℝ) :
    pVol V δ = ∑ p ∈ V.offDiag, pairInter p.1 p.2 δ := by
  classical
  have hpt : ∀ x : ℝ, (multFunc V δ x : ℝ) * ((multFunc V δ x : ℝ) - 1) =
      ∑ p ∈ V.offDiag, (bohrLift p.1 δ ∩ bohrLift p.2 δ).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    let S := V.filter (fun v => x ∈ bohrLift v δ)
    have hS : multFunc V δ x = S.card := rfl
    have hfilt : V.offDiag.filter (fun p => x ∈ bohrLift p.1 δ ∩ bohrLift p.2 δ) = S.offDiag := by
      ext ⟨u, v⟩
      simp only [𝒜, 𝓍, mem_inter_iff, S]
      tauto
    have hsum : ∑ p ∈ V.offDiag, (bohrLift p.1 δ ∩ bohrLift p.2 δ).indicator (fun _ => (1 : ℝ)) x =
        (S.offDiag.card : ℝ) := by
      rw [← hfilt, 𝖅, 𝕹]
      refine 𝒢 rfl fun p _ => ?_
      by_cases hp : x ∈ bohrLift p.1 δ ∩ bohrLift p.2 δ <;> simp [hp]
    rw [hsum, hS, 𝕽, 𝔸 (ă S.card), 𝔹]
    ring
  unfold pVol
  simp_rw [hpt]
  rw [integral_finsetSum V.offDiag fun p _ =>
    integrableOn_indicator_one_Ico ((measurableSet_bohrLift p.1 δ).inter (measurableSet_bohrLift p.2 δ))]
  refine 𝒢 rfl fun p _ => ?_
  rw [setIntegral_indicator_one_Ico ((measurableSet_bohrLift p.1 δ).inter (measurableSet_bohrLift p.2 δ))]
  unfold pairInter
  rw [ā]

lemma pVol_sub_qVol (V : Finset ℕ) (δ : ℝ) :
    pVol V δ - qVol V δ =
      2 * δ * ∑ p ∈ V.offDiag, (Nat.gcd p.1 p.2 : ℝ) / (max p.1 p.2 : ℝ) := by
  rw [pVol_eq_sum_pairInter, qVol, ← 𝔛, 𝒻]
  refine 𝒢 rfl fun p _ => ?_
  unfold pairQ
  ring

/- ### Type I loss bound (Lemma 3.1) -/

def reducedCell (δ : ℝ) (v q r : ℕ) : Set ℝ :=
  if r = 0 then
    Set.Ico 0 (δ / (v : ℝ)) ∪ Set.Ico (1 - δ / (v : ℝ)) 1
  else
    Set.Ico ((r : ℝ) / (q : ℝ) - δ / (v : ℝ)) ((r : ℝ) / (q : ℝ) + δ / (v : ℝ))

lemma volume_real_reducedCell_le {δ : ℝ} (hδ0 : 0 < δ) {v q r : ℕ} (hv : 0 < v) :
    volume.real (reducedCell δ v q r) ≤ 2 * δ / (v : ℝ) := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hdv : 0 < δ / (v : ℝ) := div_pos hδ0 hvR
  unfold reducedCell
  split_ifs with hr
  · calc
      volume.real (Set.Ico (0 : ℝ) (δ / (v : ℝ)) ∪ Set.Ico (1 - δ / (v : ℝ)) 1)
          ≤ volume.real (Set.Ico (0 : ℝ) (δ / (v : ℝ))) +
            volume.real (Set.Ico (1 - δ / (v : ℝ)) 1) := measureReal_union_le _ _
      _ = δ / (v : ℝ) + (1 - (1 - δ / (v : ℝ))) := by
        rw [volume_real_Ico_eq hdv.le, volume_real_Ico_eq (by linarith)]
        ring
      _ = 2 * δ / (v : ℝ) := by ring
  · rw [volume_real_Ico_eq (by linarith)]
    ring_nf; rfl

lemma reducedCell_anti {δ : ℝ} (hδ0 : 0 < δ) {v₀ v q r : ℕ} (hv₀ : 0 < v₀) (hle : v₀ ≤ v) :
    reducedCell δ v q r ⊆ reducedCell δ v₀ q r := by
  have hv₀R : (0 : ℝ) < v₀ := by exact_mod_cast hv₀
  have hleR : (v₀ : ℝ) ≤ v := by exact_mod_cast hle
  have hdiv : δ / (v : ℝ) ≤ δ / (v₀ : ℝ) := div_le_div_of_nonneg_left hδ0.le hv₀R hleR
  unfold reducedCell
  split_ifs with hr
  · intro x hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2.trans_le hdiv⟩
    · exact Or.inr ⟨by linarith, h2⟩
  · intro x ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

lemma sum_totient_div_eq_card {V : Finset ℕ} (hV : ∀ v ∈ V, 0 < v) :
    ∑ q ∈ V.biUnion 𝓪, (𝓉 q : ℝ) *
      (∑ v ∈ V.filter (q ∣ ·), (1 : ℝ) / (v : ℝ)) = (V.card : ℝ) := by
  classical
  let D := V.biUnion 𝓪
  calc
    ∑ q ∈ D, (𝓉 q : ℝ) * (∑ v ∈ V.filter (q ∣ ·), (1 : ℝ) / (v : ℝ))
        = ∑ q ∈ D, ∑ v ∈ V, if q ∣ v then (𝓉 q : ℝ) / (v : ℝ) else 0 := by
      refine 𝒢 rfl fun q _ => ?_
      rw [𝒻, 𝓳]
      refine 𝒢 rfl fun v _ => ?_
      split_ifs <;> ring
    _ = ∑ v ∈ V, ∑ q ∈ D, if q ∣ v then (𝓉 q : ℝ) / (v : ℝ) else 0 := 𝕜
    _ = ∑ v ∈ V, ∑ q ∈ v.divisors, (𝓉 q : ℝ) / (v : ℝ) := by
      refine 𝒢 rfl fun v hv => ?_
      rw [← 𝓳]
      refine 𝒢 ?_ (fun _ _ => rfl)
      ext q
      simp only [𝒜, D, 𝒩, 𝔅]
      have hv0 : v ≠ 0 := (hV v hv).ne'
      constructor
      · rintro ⟨_, hqv⟩; exact ⟨hqv, hv0⟩
      · rintro ⟨hqv, _⟩; exact ⟨⟨v, hv, hqv, hv0⟩, hqv⟩
    _ = ∑ v ∈ V, (1 : ℝ) := by
      refine 𝒢 rfl fun v hv => ?_
      rw [← 𝓯, ← 𝕹, Ă]
      have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast (hV v hv).ne'
      exact div_self hvR
    _ = (V.card : ℝ) := by simp

lemma typeILoss_le_gVol {V : Finset ℕ} (hV : ∀ v ∈ V, 0 < v) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    typeILoss V δ ≤ gVol V δ + 2 * δ * (V.card : ℝ) - 1 := by
  classical
  let D := V.biUnion 𝓪
  let minDiv (q : ℕ) : ℕ :=
    if h : (V.filter (q ∣ ·)).Nonempty then (V.filter (q ∣ ·)).min' h else 1
  have hcover : Set.Ico (0 : ℝ) 1 ∩ ⋃ v ∈ V, bohrLift v δ ⊆
      ⋃ q ∈ D, ⋃ r ∈ (𝒝 q).filter (q.Coprime ·),
        reducedCell δ (minDiv q) q r := by
    intro x ⟨hxIco, hxU⟩
    simp only [mem_iUnion] at hxU
    rcases hxU with ⟨v, hv, hxv⟩
    have hxI : x ∈ Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ := ⟨hxIco, hxv⟩
    rw [Ico_inter_bohrLift_eq_biUnion_wrappedCell (hV v hv) hδ0 hδ] at hxI
    simp only [mem_iUnion, 𝒹] at hxI
    rcases hxI with ⟨a, ha, hxa⟩
    let g := Nat.gcd a v
    let q := v / g
    let r := a / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_right a (hV v hv)
    have hqv_mul : q * g = v := 𝔊 (𝓵 a v)
    have hra_mul : r * g = a := 𝔊 (𝓻 a v)
    have hqv : q ∣ v := ⟨g, hqv_mul.symm⟩
    have hqD : q ∈ D := 𝒩.mpr ⟨v, hv, 𝔅.mpr ⟨hqv, (hV v hv).ne'⟩⟩
    have hrq : r < q := by
      by_contra h
      push Not at h
      have : v ≤ a := by
        calc v = q * g := hqv_mul.symm
          _ ≤ r * g := 𝔔 g h
          _ = a := hra_mul
      omega
    have hcop : q.Coprime r := (𝓷 hg).symm
    have hne : (V.filter (q ∣ ·)).Nonempty := ⟨v, 𝒜.mpr ⟨hv, hqv⟩⟩
    have hmin_mem : minDiv q ∈ V.filter (q ∣ ·) := by
      simp only [minDiv, hne, ↓reduceDIte]
      exact 𝓿 _ hne
    have hmin_pos : 0 < minDiv q := hV _ (𝒜.mp hmin_mem).1
    have hmin_le : minDiv q ≤ v := by
      simp only [minDiv, hne, ↓reduceDIte]
      exact 𝔿 _ v (𝒜.mpr ⟨hv, hqv⟩)
    have hwrap_eq : wrappedCell v δ a = reducedCell δ v q r := by
      have ha0_iff : a = 0 ↔ r = 0 := by
        constructor
        · intro ha0; subst ha0; simp [r]
        · intro hr0; rw [← hra_mul, hr0, zero_mul]
      have hdiv_eq : (a : ℝ) / (v : ℝ) = (r : ℝ) / (q : ℝ) := by
        have haR : (a : ℝ) = (r : ℝ) * (g : ℝ) := by exact_mod_cast hra_mul.symm
        have hvR : (v : ℝ) = (q : ℝ) * (g : ℝ) := by exact_mod_cast hqv_mul.symm
        have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
        rw [haR, hvR, mul_div_mul_right _ _ hgR]
      unfold wrappedCell reducedCell
      by_cases ha0 : a = 0
      · have hr0 : r = 0 := ha0_iff.mp ha0
        simp [ha0, hr0]
      · have hr0 : r ≠ 0 := mt ha0_iff.mpr ha0
        simp only [ha0, hr0, ↓reduceIte, sub_div, add_div, hdiv_eq]
    rw [hwrap_eq] at hxa
    have hsub := reducedCell_anti hδ0 hmin_pos hmin_le hxa
    simp only [mem_iUnion, 𝒜, 𝒹]
    exact ⟨q, hqD, r, ⟨hrq, hcop⟩, hsub⟩
  have hfin_red : ∀ (q r : ℕ), volume (reducedCell δ (minDiv q) q r) < ⊤ := by
    intro q r
    unfold reducedCell
    split_ifs
    · exact (measure_union_le _ _).trans_lt (by simp [𝒼])
    · simp [𝒼]
  have hfin_U : volume (⋃ q ∈ D, ⋃ r ∈ (𝒝 q).filter (q.Coprime ·),
      reducedCell δ (minDiv q) q r) ≠ ⊤ := by
    refine ((measure_biUnion_finset_le D _).trans_lt ?_).ne
    refine 𝖂.mpr fun q _ => ?_
    exact (measure_biUnion_finset_le _ _).trans_lt (𝖂.mpr fun r _ => hfin_red q r)
  have hvol_le : volume.real (Set.Ico (0 : ℝ) 1 ∩ ⋃ v ∈ V, bohrLift v δ) ≤
      ∑ q ∈ D, (𝓉 q : ℝ) * (2 * δ / (minDiv q : ℝ)) := by
    calc
      volume.real (Set.Ico (0 : ℝ) 1 ∩ ⋃ v ∈ V, bohrLift v δ)
          ≤ volume.real (⋃ q ∈ D, ⋃ r ∈ (𝒝 q).filter (q.Coprime ·),
              reducedCell δ (minDiv q) q r) :=
        measureReal_mono hcover hfin_U
      _ ≤ ∑ q ∈ D, volume.real (⋃ r ∈ (𝒝 q).filter (q.Coprime ·),
              reducedCell δ (minDiv q) q r) :=
        measureReal_biUnion_finset_le D _
      _ ≤ ∑ q ∈ D, ∑ r ∈ (𝒝 q).filter (q.Coprime ·),
              volume.real (reducedCell δ (minDiv q) q r) := 𝒨 fun q _ => measureReal_biUnion_finset_le _ _
      _ ≤ ∑ q ∈ D, ∑ _r ∈ (𝒝 q).filter (q.Coprime ·),
              (2 * δ / (minDiv q : ℝ)) := by
        refine 𝒨 fun q hq => 𝒨 fun r _ => ?_
        have hmin_pos : 0 < minDiv q := by
          unfold minDiv
          split_ifs with hne
          · exact hV _ (𝒜.mp (𝓿 _ hne)).1
          · norm_num
        exact volume_real_reducedCell_le hδ0 hmin_pos
      _ = ∑ q ∈ D, (𝓉 q : ℝ) * (2 * δ / (minDiv q : ℝ)) := by
        refine 𝒢 rfl fun q _ => ?_
        rw [𝔣, nsmul_eq_mul, ← Nat.totient_eq_card_coprime]
  have hloss : typeILoss V δ =
      2 * δ * (V.card : ℝ) - ∑ q ∈ D, (𝓉 q : ℝ) * (2 * δ / (minDiv q : ℝ)) := by
    unfold typeILoss
    have hsplit : ∑ q ∈ D, (𝓉 q : ℝ) *
        ((∑ v ∈ V.filter (q ∣ ·), (1 : ℝ) / (v : ℝ)) -
          if h : (V.filter (q ∣ ·)).Nonempty then
            (1 : ℝ) / ((V.filter (q ∣ ·)).min' h : ℝ)
          else 0) =
        (∑ q ∈ D, (𝓉 q : ℝ) * ∑ v ∈ V.filter (q ∣ ·), (1 : ℝ) / (v : ℝ)) -
        (∑ q ∈ D, (𝓉 q : ℝ) * ((1 : ℝ) / (minDiv q : ℝ))) := by
      rw [← 𝔛]
      refine 𝒢 rfl fun q hq => ?_
      have hne : (V.filter (q ∣ ·)).Nonempty := by
        rcases 𝒩.mp hq with ⟨v, hv, hqv⟩
        exact ⟨v, 𝒜.mpr ⟨hv, (𝔅.mp hqv).1⟩⟩
      simp only [minDiv, hne, ↓reduceDIte]
      ring
    rw [hsplit, sum_totient_div_eq_card hV, mul_sub, 𝒻]
    congr 1
    refine 𝒢 rfl fun q _ => ?_
    ring
  rw [gVol_eq_one_sub_union]
  linarith

lemma typeILoss_le_gVol_baseline {V : Finset ℕ} (hn : 2 ≤ V.card) (hV : ∀ v ∈ V, 0 < v) :
    typeILoss V (1 / (2 * (V.card : ℝ))) ≤ gVol V (1 / (2 * (V.card : ℝ))) := by
  have hnR : (2 : ℝ) ≤ V.card := by exact_mod_cast hn
  have hδ0 : 0 < 1 / (2 * (V.card : ℝ)) := by positivity
  have hδ : 1 / (2 * (V.card : ℝ)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h := typeILoss_le_gVol hV hδ0 hδ
  have hcancel : 2 * (1 / (2 * (V.card : ℝ))) * (V.card : ℝ) = 1 := by
    field_simp
  linarith

/- ### Section 3: Type II pair intersection bounds (Section 3.2, Lemma 3.3) -/

lemma volume_real_Ico_inter_mul_periodic {S : Set ℝ} (hSm : MeasurableSet S)
    (hSper : ∀ k : ℤ, ∀ x : ℝ, x + (k : ℝ) ∈ S ↔ x ∈ S) {d : ℕ} (hd : 0 < d) :
    volume.real (Set.Ico (0 : ℝ) 1 ∩ ((fun x => (d : ℝ) * x) ⁻¹' S)) =
      volume.real (Set.Ico (0 : ℝ) 1 ∩ S) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hpre : Set.Ico (0 : ℝ) 1 ∩ ((fun x => (d : ℝ) * x) ⁻¹' S) =
      (fun x => (d : ℝ) * x) ⁻¹' (Set.Ico (0 : ℝ) (d : ℝ) ∩ S) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ico]
    constructor
    · rintro ⟨⟨h0, h1⟩, hxS⟩
      exact ⟨⟨mul_nonneg hdR.le h0, (mul_lt_iff_lt_one_right hdR).mpr h1⟩, hxS⟩
    · rintro ⟨⟨h0, h1⟩, hxS⟩
      exact ⟨⟨nonneg_of_mul_nonneg_right h0 hdR, (mul_lt_iff_lt_one_right hdR).mp h1⟩, hxS⟩
  have hsplit : Set.Ico (0 : ℝ) (d : ℝ) ∩ S =
      ⋃ k ∈ 𝒝 d, (Set.Ico (k : ℝ) ((k : ℝ) + 1) ∩ S) := by
    ext y
    simp only [mem_inter_iff, mem_Ico, mem_iUnion, 𝒹]
    constructor
    · rintro ⟨⟨h0, hd_lt⟩, hyS⟩
      refine ⟨⌊y⌋₊, ?_, ⟨𝔷 h0, Nat.lt_floor_add_one y⟩, hyS⟩
      exact (Nat.floor_lt h0).mpr hd_lt
    · rintro ⟨k, hk, ⟨hk1, hk2⟩, hyS⟩
      have hk_le : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hk
      exact ⟨⟨le_trans (𝒤 k) hk1, lt_of_lt_of_le hk2 hk_le⟩, hyS⟩
  have hdisj : (𝒝 d : Set ℕ).PairwiseDisjoint
      (fun k => Set.Ico (k : ℝ) ((k : ℝ) + 1) ∩ S) := by
    intro k₁ _ k₂ _ hne
    rw [𝔶, 𝓫]
    intro y ⟨⟨h1, h2⟩, _⟩ ⟨⟨h3, h4⟩, _⟩
    have hk1 : (k₁ : ℝ) < (k₂ : ℝ) + 1 := by linarith
    have hk2 : (k₂ : ℝ) < (k₁ : ℝ) + 1 := by linarith
    have hk1' : k₁ < k₂ + 1 := by exact_mod_cast hk1
    have hk2' : k₂ < k₁ + 1 := by exact_mod_cast hk2
    omega
  have hshift : ∀ k : ℕ, volume (Set.Ico (k : ℝ) ((k : ℝ) + 1) ∩ S) =
      volume (Set.Ico (0 : ℝ) 1 ∩ S) := by
    intro k
    have hset : (fun x : ℝ => x + (k : ℝ)) ⁻¹' (Set.Ico (k : ℝ) ((k : ℝ) + 1) ∩ S) =
        Set.Ico (0 : ℝ) 1 ∩ S := by
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_Ico]
      have hp := hSper (k : ℤ) x
      push_cast at hp
      exact ⟨fun ⟨⟨h1, h2⟩, hS⟩ => ⟨⟨by linarith, by linarith⟩, hp.mp hS⟩,
        fun ⟨⟨h1, h2⟩, hS⟩ => ⟨⟨by linarith, by linarith⟩, hp.mpr hS⟩⟩
    rw [← hset, measure_preimage_add_right]
  have hvol_d : volume (Set.Ico (0 : ℝ) (d : ℝ) ∩ S) =
      (d : ENNReal) * volume (Set.Ico (0 : ℝ) 1 ∩ S) := by
    rw [hsplit, measure_biUnion_finset hdisj (fun k _ => measurableSet_Ico.inter hSm)]
    calc
      ∑ k ∈ 𝒝 d, volume (Set.Ico (k : ℝ) ((k : ℝ) + 1) ∩ S)
          = ∑ _k ∈ 𝒝 d, volume (Set.Ico (0 : ℝ) 1 ∩ S) := 𝒢 rfl fun k _ => hshift k
      _ = (d : ENNReal) * volume (Set.Ico (0 : ℝ) 1 ∩ S) := by simp
  rw [hpre, Measure.real, Ļ hdR.ne', hvol_d]
  rw [abs_of_pos (inv_pos.mpr hdR), 𝖁, 𝖁, 𝔞 (inv_nonneg.mpr hdR.le), Đ]
  rw [← mul_assoc, inv_mul_cancel₀ hdR.ne', one_mul]
  rfl

lemma pairInter_mul_left {d u v : ℕ} (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) (δ : ℝ) :
    pairInter (d * u) (d * v) δ = pairInter u v δ := by
  unfold pairInter
  have h1 : Set.Ico (0 : ℝ) 1 ∩ bohrLift (d * u) δ ∩ bohrLift (d * v) δ =
      Set.Ico (0 : ℝ) 1 ∩ ((fun x => (d : ℝ) * x) ⁻¹' (bohrLift u δ ∩ bohrLift v δ)) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_bohrLift_mul hd hu, mem_bohrLift_mul hd hv]
    tauto
  have h2 : Set.Ico (0 : ℝ) 1 ∩ bohrLift u δ ∩ bohrLift v δ =
      Set.Ico (0 : ℝ) 1 ∩ (bohrLift u δ ∩ bohrLift v δ) := ā _ _ _
  rw [h1, h2]
  refine volume_real_Ico_inter_mul_periodic
    ((measurableSet_bohrLift u δ).inter (measurableSet_bohrLift v δ)) ?_ hd
  intro k x
  simp only [mem_inter_iff, mem_bohrLift_add_int hu k, mem_bohrLift_add_int hv k]

lemma pairQ_reduce_gcd {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (δ : ℝ) :
    pairQ u v δ = pairQ (u / Nat.gcd u v) (v / Nat.gcd u v) δ := by
  let d := Nat.gcd u v
  let u' := u / d
  let v' := v / d
  have hd : 0 < d := 𝒲 v hu
  have hu_eq : d * u' = u := 𝒦 (𝓻 u v)
  have hv_eq : d * v' = v := 𝒦 (𝓵 u v)
  have hu' : 0 < u' := 𝓮 fun h0 => by
    rw [h0, mul_zero] at hu_eq; exact hu.ne' hu_eq.symm
  have hv' : 0 < v' := 𝓮 fun h0 => by
    rw [h0, mul_zero] at hv_eq; exact hv.ne' hv_eq.symm
  have hcop : Nat.gcd u' v' = 1 := 𝓷 hd
  have hmaxN : max u v = d * max u' v' := by
    rw [← hu_eq, ← hv_eq, 𝖋]
  have hmax : max (u : ℝ) (v : ℝ) = (d : ℝ) * max (u' : ℝ) (v' : ℝ) := by
    rw [← 𝕚, hmaxN, 𝔹, 𝕚]
  unfold pairQ
  have hpi : pairInter u v δ = pairInter u' v' δ := by
    conv_lhs => rw [← hu_eq, ← hv_eq]
    exact pairInter_mul_left hd hu' hv' δ
  change pairInter u v δ - 2 * δ * (d : ℝ) / max (u : ℝ) (v : ℝ) =
    pairInter u' v' δ - 2 * δ * (Nat.gcd u' v' : ℝ) / max (u' : ℝ) (v' : ℝ)
  rw [hpi, hcop, hmax]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp

lemma volume_Ico_inter_iUnion_int_translate {I : Set ℝ} (hIm : MeasurableSet I)
    (hdisj : Pairwise fun l₁ l₂ : ℤ =>
      Disjoint ((fun x => x - (l₁ : ℝ)) ⁻¹' I) ((fun x => x - (l₂ : ℝ)) ⁻¹' I)) :
    volume (Set.Ico (0 : ℝ) 1 ∩ ⋃ l : ℤ, (fun x => x - (l : ℝ)) ⁻¹' I) = volume I := by
  rw [Set.inter_iUnion]
  have hdisj1 : Pairwise fun l₁ l₂ : ℤ =>
      Disjoint (Set.Ico (0 : ℝ) 1 ∩ (fun x => x - (l₁ : ℝ)) ⁻¹' I)
        (Set.Ico (0 : ℝ) 1 ∩ (fun x => x - (l₂ : ℝ)) ⁻¹' I) := fun l₁ l₂ hne =>
    (hdisj hne).mono inter_subset_right inter_subset_right
  have hm1 : ∀ l : ℤ, MeasurableSet (Set.Ico (0 : ℝ) 1 ∩ (fun x => x - (l : ℝ)) ⁻¹' I) := fun l =>
    measurableSet_Ico.inter (hIm.preimage (measurable_id.sub measurable_const))
  rw [measure_iUnion hdisj1 hm1]
  have hshift : ∀ l : ℤ, volume (Set.Ico (0 : ℝ) 1 ∩ (fun x => x - (l : ℝ)) ⁻¹' I) =
      volume (Set.Ico (-(l : ℝ)) (1 - (l : ℝ)) ∩ I) := by
    intro l
    have hset : (fun y : ℝ => y + (l : ℝ)) ⁻¹' (Set.Ico (0 : ℝ) 1 ∩ (fun x => x - (l : ℝ)) ⁻¹' I) =
        Set.Ico (-(l : ℝ)) (1 - (l : ℝ)) ∩ I := by
      ext y
      simp only [mem_preimage, mem_inter_iff, mem_Ico, add_sub_cancel_right]
      exact ⟨fun ⟨⟨h1, h2⟩, hI⟩ => ⟨⟨by linarith, by linarith⟩, hI⟩,
        fun ⟨⟨h1, h2⟩, hI⟩ => ⟨⟨by linarith, by linarith⟩, hI⟩⟩
    rw [← hset, measure_preimage_add_right]
  simp_rw [hshift]
  have hdisj2 : Pairwise fun l₁ l₂ : ℤ =>
      Disjoint (Set.Ico (-(l₁ : ℝ)) (1 - (l₁ : ℝ)) ∩ I)
        (Set.Ico (-(l₂ : ℝ)) (1 - (l₂ : ℝ)) ∩ I) := by
    intro l₁ l₂ hne
    rw [𝓫]
    intro y ⟨⟨h1, h2⟩, _⟩ ⟨⟨h3, h4⟩, _⟩
    have hl1 : ((l₂ - l₁ : ℤ) : ℝ) < 1 := by push_cast; linarith
    have hl2 : ((l₁ - l₂ : ℤ) : ℝ) < 1 := by push_cast; linarith
    have hl1' : l₂ - l₁ < 1 := by exact_mod_cast hl1
    have hl2' : l₁ - l₂ < 1 := by exact_mod_cast hl2
    omega
  have hm2 : ∀ l : ℤ, MeasurableSet (Set.Ico (-(l : ℝ)) (1 - (l : ℝ)) ∩ I) := fun _ =>
    measurableSet_Ico.inter hIm
  rw [← measure_iUnion hdisj2 hm2]
  congr 1
  ext y
  simp only [mem_iUnion, mem_inter_iff, mem_Ico]
  constructor
  · rintro ⟨_, _, hyI⟩; exact hyI
  · intro hyI
    refine ⟨-⌊y⌋, ⟨?_, ?_⟩, hyI⟩
    · simp [Int.floor_le y]
    · simp only [Ċ, sub_neg_eq_add]
      linarith [Int.lt_floor_add_one y]

def overlapF (r₁ r₂ y : ℝ) : ℝ :=
  max 0 (min (2 * min r₁ r₂) (r₁ + r₂ - |y|))

lemma overlapF_even (r₁ r₂ y : ℝ) : overlapF r₁ r₂ (-y) = overlapF r₁ r₂ y := by
  simp [overlapF]

lemma overlapF_nonneg (r₁ r₂ y : ℝ) : 0 ≤ overlapF r₁ r₂ y :=
  le_max_left _ _

lemma volume_real_Ico_inter_Ico (c₁ c₂ r₁ r₂ : ℝ) :
    volume.real (Set.Ico (c₁ - r₁) (c₁ + r₁) ∩ Set.Ico (c₂ - r₂) (c₂ + r₂)) =
      overlapF r₁ r₂ (c₁ - c₂) := by
  rw [Set.Ico_inter_Ico, Measure.real, 𝒼]
  have halg : min (c₁ + r₁) (c₂ + r₂) - max (c₁ - r₁) (c₂ - r₂) =
      min (2 * min r₁ r₂) (r₁ + r₂ - |c₁ - c₂|) := by
    apply le_antisymm
    · refine le_min ?_ ?_
      · rcases le_total r₁ r₂ with hr | hr
        · rw [min_eq_left hr]
          linarith [min_le_left (c₁ + r₁) (c₂ + r₂), le_max_left (c₁ - r₁) (c₂ - r₂)]
        · rw [min_eq_right hr]
          linarith [min_le_right (c₁ + r₁) (c₂ + r₂), le_max_right (c₁ - r₁) (c₂ - r₂)]
      · rcases le_total c₁ c₂ with hc | hc
        · rw [abs_of_nonpos (sub_nonpos.mpr hc)]
          linarith [min_le_left (c₁ + r₁) (c₂ + r₂), le_max_right (c₁ - r₁) (c₂ - r₂)]
        · rw [abs_of_nonneg (sub_nonneg.mpr hc)]
          linarith [min_le_right (c₁ + r₁) (c₂ + r₂), le_max_left (c₁ - r₁) (c₂ - r₂)]
    · have hle1 : min (2 * min r₁ r₂) (r₁ + r₂ - |c₁ - c₂|) ≤ 2 * r₁ :=
        (min_le_left _ _).trans (by linarith [min_le_left r₁ r₂])
      have hle2 : min (2 * min r₁ r₂) (r₁ + r₂ - |c₁ - c₂|) ≤ 2 * r₂ :=
        (min_le_left _ _).trans (by linarith [min_le_right r₁ r₂])
      have hle3 : min (2 * min r₁ r₂) (r₁ + r₂ - |c₁ - c₂|) ≤ r₁ + r₂ - (c₁ - c₂) :=
        (min_le_right _ _).trans (by linarith [le_abs_self (c₁ - c₂)])
      have hle4 : min (2 * min r₁ r₂) (r₁ + r₂ - |c₁ - c₂|) ≤ r₁ + r₂ - (c₂ - c₁) :=
        (min_le_right _ _).trans (by linarith [neg_le_abs (c₁ - c₂)])
      rw [le_sub_iff_add_le, add_comm]
      refine le_min ?_ ?_
      · rcases max_choice (c₁ - r₁) (c₂ - r₂) with hmax | hmax <;> rw [hmax] <;> linarith
      · rcases max_choice (c₁ - r₁) (c₂ - r₂) with hmax | hmax <;> rw [hmax] <;> linarith
  rw [halg]
  unfold overlapF
  by_cases h : 0 ≤ min (2 * min r₁ r₂) (r₁ + r₂ - |c₁ - c₂|)
  · rw [𝔞 h, max_eq_right h]
  · push Not at h
    rw [ē h.le, ď, max_eq_left h.le]

lemma sum_Icc_neg_pos (M : ℕ) (g : ℤ → ℝ) (heven : ∀ j : ℤ, g (-j) = g j) :
    ∑ j ∈ 𝒡 (-(M : ℤ)) (M : ℤ), g j =
      g 0 + 2 * ∑ j ∈ 𝒡 (1 : ℕ) M, g (j : ℤ) := by
  induction M with
  | zero =>
    simp
  | succ k ih =>
    have h1 : 𝒡 (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert (-((k + 1 : ℕ) : ℤ))
          (insert ((k + 1 : ℕ) : ℤ) (𝒡 (-(k : ℤ)) (k : ℤ))) := by
      ext j
      simp only [𝒰, 𝒽]
      omega
    have hmem1 : -((k + 1 : ℕ) : ℤ) ∉
        insert ((k + 1 : ℕ) : ℤ) (𝒡 (-(k : ℤ)) (k : ℤ)) := by
      simp only [𝒽, 𝒰]; omega
    have hmem2 : ((k + 1 : ℕ) : ℤ) ∉ 𝒡 (-(k : ℤ)) (k : ℤ) := by
      simp only [𝒰]; omega
    have h2 : 𝒡 (1 : ℕ) (k + 1) = insert (k + 1) (𝒡 (1 : ℕ) k) := by
      ext j
      simp only [𝒰, 𝒽]
      omega
    have hmem3 : k + 1 ∉ 𝒡 (1 : ℕ) k := by simp
    rw [h1, 𝓲 hmem1, 𝓲 hmem2, ih, heven,
      h2, 𝓲 hmem3]
    ring

lemma pairQ_coprime_eq_sum {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hcop : 𝔪 u v)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    pairQ u v δ = 2 * ∑ j ∈ 𝒡 (1 : ℕ) (u + v),
      overlapF (δ / (u : ℝ)) (δ / (v : ℝ)) ((j : ℝ) / ((u : ℝ) * (v : ℝ))) := by
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  let m0 (j : ℤ) : ℤ := j * 𝖆 u v
  let n0 (j : ℤ) : ℤ := -(j * 𝖇 u v)
  have hbez : ∀ j : ℤ, (v : ℤ) * m0 j - (u : ℤ) * n0 j = j := by
    intro j
    have hg := Nat.gcd_eq_gcd_ab u v
    rw [hcop.gcd_eq_one, 𝕺] at hg
    dsimp only [m0, n0]
    have h1 : (u : ℤ) * 𝖇 u v + (v : ℤ) * 𝖆 u v = 1 := hg.symm
    calc
      (v : ℤ) * (j * 𝖆 u v) - (u : ℤ) * (-(j * 𝖇 u v))
          = j * ((u : ℤ) * 𝖇 u v + (v : ℤ) * 𝖆 u v) := by ring
      _ = j * 1 := by rw [h1]
      _ = j := mul_one j
  have hsol : ∀ j m n : ℤ, (v : ℤ) * m - (u : ℤ) * n = j ↔
      ∃ l : ℤ, m = m0 j + (u : ℤ) * l ∧ n = n0 j + (v : ℤ) * l := by
    intro j m n
    constructor
    · intro h
      have hdiff : (v : ℤ) * (m - m0 j) = (u : ℤ) * (n - n0 j) := by
        linarith [hbez j]
      have hdvd : (u : ℤ) ∣ (v : ℤ) * (m - m0 j) := ⟨n - n0 j, hdiff⟩
      have hdvd' : (u : ℤ) ∣ m - m0 j := hcop.isCoprime.dvd_of_dvd_mul_left hdvd
      rcases hdvd' with ⟨l, hl⟩
      refine ⟨l, by linarith, ?_⟩
      have hmul : (u : ℤ) * ((v : ℤ) * l) = (u : ℤ) * (n - n0 j) := by
        calc
          (u : ℤ) * ((v : ℤ) * l) = (v : ℤ) * ((u : ℤ) * l) := by ring
          _ = (v : ℤ) * (m - m0 j) := by rw [← hl]
          _ = (u : ℤ) * (n - n0 j) := hdiff
      have huZ : (u : ℤ) ≠ 0 := by exact_mod_cast hu.ne'
      have hcancel := mul_left_cancel₀ huZ hmul
      linarith
    · rintro ⟨l, rfl, rfl⟩
      linarith [hbez j]
  let J (j : ℤ) : Set ℝ := bohrCell u δ (m0 j) ∩ bohrCell v δ (n0 j)
  let B (j : ℤ) : Set ℝ := Set.Ico (0 : ℝ) 1 ∩ ⋃ l : ℤ, (fun x => x - (l : ℝ)) ⁻¹' J j
  have htrans : ∀ j l : ℤ, (fun x => x - (l : ℝ)) ⁻¹' J j =
      bohrCell u δ (m0 j + (u : ℤ) * l) ∩ bohrCell v δ (n0 j + (v : ℤ) * l) := by
    intro j l
    ext x
    simp only [mem_preimage, mem_inter_iff, J]
    have h1 := mem_bohrCell_add_int hu (δ := δ) (m := m0 j) (k := l) (x := x - (l : ℝ))
    have h2 := mem_bohrCell_add_int hv (δ := δ) (m := n0 j) (k := l) (x := x - (l : ℝ))
    rw [sub_add_cancel] at h1 h2
    exact ⟨fun ⟨a, b⟩ => ⟨h1.mpr a, h2.mpr b⟩, fun ⟨a, b⟩ => ⟨h1.mp a, h2.mp b⟩⟩
  let M : ℕ := u + v
  have hdecomp : Set.Ico (0 : ℝ) 1 ∩ bohrLift u δ ∩ bohrLift v δ =
      ⋃ j ∈ 𝒡 (-(M : ℤ)) (M : ℤ), B j := by
    ext x
    simp only [mem_inter_iff, bohrLift_eq_iUnion, mem_iUnion, 𝒰, B]
    constructor
    · rintro ⟨⟨hxIco, m, hm⟩, n, hn⟩
      let j : ℤ := (v : ℤ) * m - (u : ℤ) * n
      have hmn : (v : ℤ) * m - (u : ℤ) * n = j := rfl
      rw [mem_bohrCell_iff hu] at hm
      rw [mem_bohrCell_iff hv] at hn
      have hj_lt : (j : ℝ) < δ * ((u : ℝ) + (v : ℝ)) := by
        have h1 : (v : ℝ) * ((m : ℝ) - δ) ≤ (v : ℝ) * ((u : ℝ) * x) :=
          mul_le_mul_of_nonneg_left hm.1 hvR.le
        have h2 : (u : ℝ) * ((v : ℝ) * x) < (u : ℝ) * ((n : ℝ) + δ) :=
          mul_lt_mul_of_pos_left hn.2 huR
        have : (j : ℝ) = (v : ℝ) * (m : ℝ) - (u : ℝ) * (n : ℝ) := by push_cast [j]; ring
        linarith
      have hj_gt : -(δ * ((u : ℝ) + (v : ℝ))) < (j : ℝ) := by
        have h1 : (v : ℝ) * ((u : ℝ) * x) < (v : ℝ) * ((m : ℝ) + δ) :=
          mul_lt_mul_of_pos_left hm.2 hvR
        have h2 : (u : ℝ) * ((n : ℝ) - δ) ≤ (u : ℝ) * ((v : ℝ) * x) :=
          mul_le_mul_of_nonneg_left hn.1 huR.le
        have : (j : ℝ) = (v : ℝ) * (m : ℝ) - (u : ℝ) * (n : ℝ) := by push_cast [j]; ring
        linarith
      have hM : δ * ((u : ℝ) + (v : ℝ)) ≤ (M : ℝ) := by
        have hMc : (M : ℝ) = (u : ℝ) + (v : ℝ) := by push_cast [M]; ring
        rw [hMc]
        exact mul_le_of_le_one_left (by positivity) (by linarith only [hδ])
      have hj_le : j ≤ (M : ℤ) := by
        have : (j : ℝ) < (M : ℝ) := lt_of_lt_of_le hj_lt hM
        exact_mod_cast this.le
      have hj_ge : -(M : ℤ) ≤ j := by
        have : -(M : ℝ) < (j : ℝ) := lt_of_le_of_lt (neg_le_neg hM) hj_gt
        exact_mod_cast this.le
      rcases (hsol j m n).mp hmn with ⟨l, hm_eq, hn_eq⟩
      refine ⟨j, ⟨hj_ge, hj_le⟩, hxIco, l, ?_⟩
      rw [htrans, ← hm_eq, ← hn_eq]
      exact ⟨(mem_bohrCell_iff hu).mpr hm, (mem_bohrCell_iff hv).mpr hn⟩
    · rintro ⟨j, _, hxIco, l, hx⟩
      rw [htrans] at hx
      exact ⟨⟨hxIco, m0 j + (u : ℤ) * l, hx.1⟩, n0 j + (v : ℤ) * l, hx.2⟩
  have hdisjB : (𝒡 (-(M : ℤ)) (M : ℤ) : Set ℤ).PairwiseDisjoint B := by
    intro j₁ _ j₂ _ hne
    rw [𝔶, 𝓫]
    intro x ⟨_, hx₁⟩ ⟨_, hx₂⟩
    simp only [mem_iUnion] at hx₁ hx₂
    rcases hx₁ with ⟨l₁, hl₁⟩
    rcases hx₂ with ⟨l₂, hl₂⟩
    rw [htrans] at hl₁ hl₂
    have hm_eq : m0 j₁ + (u : ℤ) * l₁ = m0 j₂ + (u : ℤ) * l₂ := by
      by_contra h
      exact 𝓫.mp (bohrCell_pairwiseDisjoint hu hδ h) hl₁.1 hl₂.1
    have hn_eq : n0 j₁ + (v : ℤ) * l₁ = n0 j₂ + (v : ℤ) * l₂ := by
      by_contra h
      exact 𝓫.mp (bohrCell_pairwiseDisjoint hv hδ h) hl₁.2 hl₂.2
    have h1 := (hsol j₁ _ _).mpr ⟨l₁, rfl, rfl⟩
    have h2 := (hsol j₂ _ _).mpr ⟨l₂, rfl, rfl⟩
    rw [hm_eq, hn_eq] at h1
    exact hne (h1.symm.trans h2)
  have hvolB : ∀ j : ℤ, volume.real (B j) =
      overlapF (δ / (u : ℝ)) (δ / (v : ℝ)) ((j : ℝ) / ((u : ℝ) * (v : ℝ))) := by
    intro j
    have hdisjL : Pairwise fun l₁ l₂ : ℤ =>
        Disjoint ((fun x => x - (l₁ : ℝ)) ⁻¹' J j) ((fun x => x - (l₂ : ℝ)) ⁻¹' J j) := by
      intro l₁ l₂ hne
      rw [htrans, htrans]
      have hm_ne : m0 j + (u : ℤ) * l₁ ≠ m0 j + (u : ℤ) * l₂ := by
        intro heq
        have huZ : (u : ℤ) ≠ 0 := by exact_mod_cast hu.ne'
        exact hne (mul_left_cancel₀ huZ (add_left_cancel heq))
      exact (bohrCell_pairwiseDisjoint hu hδ hm_ne).mono inter_subset_left inter_subset_left
    have hJm : MeasurableSet (J j) :=
      (measurableSet_bohrCell u δ _).inter (measurableSet_bohrCell v δ _)
    have hvB : volume (B j) = volume (J j) :=
      volume_Ico_inter_iUnion_int_translate hJm hdisjL
    rw [Measure.real, hvB]
    have hJeq : J j = Set.Ico ((m0 j : ℝ) / (u : ℝ) - δ / (u : ℝ))
        ((m0 j : ℝ) / (u : ℝ) + δ / (u : ℝ)) ∩
        Set.Ico ((n0 j : ℝ) / (v : ℝ) - δ / (v : ℝ))
        ((n0 j : ℝ) / (v : ℝ) + δ / (v : ℝ)) := by
      simp only [J, bohrCell, sub_div, add_div]
    change volume.real (J j) = _
    rw [hJeq, volume_real_Ico_inter_Ico]
    congr 1
    have hbj : ((v : ℤ) * m0 j - (u : ℤ) * n0 j : ℝ) = (j : ℝ) := by exact_mod_cast hbez j
    push_cast at hbj
    field_simp
    linarith
  have hmB : ∀ j : ℤ, MeasurableSet (B j) := fun j =>
    measurableSet_Ico.inter (MeasurableSet.iUnion fun _ =>
      ((measurableSet_bohrCell u δ _).inter (measurableSet_bohrCell v δ _)).preimage
        (measurable_id.sub measurable_const))
  have hfinB : ∀ j : ℤ, volume (B j) ≠ ⊤ := fun j =>
    (measure_mono inter_subset_left).trans_lt (by simp [𝒼]) |>.ne
  have hpi : pairInter u v δ =
      ∑ j ∈ 𝒡 (-(M : ℤ)) (M : ℤ),
        overlapF (δ / (u : ℝ)) (δ / (v : ℝ)) ((j : ℝ) / ((u : ℝ) * (v : ℝ))) := by
    unfold pairInter
    rw [hdecomp, measureReal_biUnion_finset hdisjB (fun j _ => hmB j) (fun j _ => hfinB j)]
    exact 𝒢 rfl fun j _ => hvolB j
  have heven : ∀ j : ℤ,
      overlapF (δ / (u : ℝ)) (δ / (v : ℝ)) (((-j : ℤ) : ℝ) / ((u : ℝ) * (v : ℝ))) =
      overlapF (δ / (u : ℝ)) (δ / (v : ℝ)) ((j : ℝ) / ((u : ℝ) * (v : ℝ))) := by
    intro j
    rw [Ċ, neg_div, overlapF_even]
  rw [sum_Icc_neg_pos M _ heven] at hpi
  have hj0 : overlapF (δ / (u : ℝ)) (δ / (v : ℝ)) (((0 : ℤ) : ℝ) / ((u : ℝ) * (v : ℝ))) =
      2 * δ * (Nat.gcd u v : ℝ) / (max u v : ℝ) := by
    rw [hcop.gcd_eq_one]
    simp only [Int.cast_zero, zero_div, overlapF, abs_zero, sub_zero, 𝕺, mul_one]
    have hmin_le : 2 * min (δ / (u : ℝ)) (δ / (v : ℝ)) ≤ δ / (u : ℝ) + δ / (v : ℝ) := by
      linarith [min_le_left (δ / (u : ℝ)) (δ / (v : ℝ)), min_le_right (δ / (u : ℝ)) (δ / (v : ℝ))]
    have hmin_nonneg : 0 ≤ 2 * min (δ / (u : ℝ)) (δ / (v : ℝ)) := by
      have : 0 ≤ min (δ / (u : ℝ)) (δ / (v : ℝ)) := le_min (by positivity) (by positivity)
      linarith
    rw [min_eq_left hmin_le, max_eq_right hmin_nonneg]
    rcases le_total u v with huv | hvu
    · have huvR : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
      have hdiv : δ / (v : ℝ) ≤ δ / (u : ℝ) := div_le_div_of_nonneg_left hδ0.le huR huvR
      rw [min_eq_right hdiv, max_eq_right huvR]
      ring
    · have hvuR : (v : ℝ) ≤ (u : ℝ) := by exact_mod_cast hvu
      have hdiv : δ / (u : ℝ) ≤ δ / (v : ℝ) := div_le_div_of_nonneg_left hδ0.le hvR hvuR
      rw [min_eq_left hdiv, max_eq_left hvuR]
      ring
  unfold pairQ
  rw [hpi, hj0]
  push_cast
  ring

/- ### Elementary trapezoid antiderivative for Riemann sum comparison -/

def trapF (a b y : ℝ) : ℝ :=
  max 0 (min (2 * a) (a + b - y))

noncomputable def trapG (a b y : ℝ) : ℝ :=
  if y ≤ b - a then 2 * a * y
  else if y ≤ a + b then 2 * a * b - (a + b - y) ^ 2 / 2
  else 2 * a * b

lemma trapF_anti {a b x y : ℝ} (hxy : x ≤ y) :
    trapF a b y ≤ trapF a b x := by
  unfold trapF
  exact max_le_max_left 0 (min_le_min_left _ (by linarith))

lemma trapG_step_seg1 {a b x y : ℝ} (ha : 0 ≤ a) (hxy : x ≤ y) (hy : y ≤ b - a) :
    trapF a b y * (y - x) ≤ trapG a b y - trapG a b x ∧
    trapG a b y - trapG a b x ≤ trapF a b x * (y - x) := by
  have hx' : x ≤ b - a := hxy.trans hy
  have hGx : trapG a b x = 2 * a * x := if_pos hx'
  have hGy : trapG a b y = 2 * a * y := if_pos hy
  have hFx : trapF a b x = 2 * a := by
    unfold trapF
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have hFy : trapF a b y = 2 * a := by
    unfold trapF
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  rw [hGx, hGy, hFx, hFy]
  exact ⟨by linarith, by linarith⟩

lemma trapG_step_seg2 {a b x y : ℝ} (hx1 : b - a ≤ x) (hxy : x ≤ y) (hy2 : y ≤ a + b) :
    trapF a b y * (y - x) ≤ trapG a b y - trapG a b x ∧
    trapG a b y - trapG a b x ≤ trapF a b x * (y - x) := by
  have hx2 : x ≤ a + b := hxy.trans hy2
  have hy1 : b - a ≤ y := hx1.trans hxy
  have hGx : trapG a b x = 2 * a * b - (a + b - x) ^ 2 / 2 := by
    unfold trapG
    split_ifs with h1
    · have : x = b - a := le_antisymm h1 hx1
      subst this; ring
    · rfl
  have hGy : trapG a b y = 2 * a * b - (a + b - y) ^ 2 / 2 := by
    unfold trapG
    split_ifs with h1
    · have : y = b - a := le_antisymm h1 hy1
      subst this; ring
    · rfl
  have hFx : trapF a b x = a + b - x := by
    unfold trapF
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hFy : trapF a b y = a + b - y := by
    unfold trapF
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  rw [hGx, hGy, hFx, hFy]
  exact ⟨by nlinarith, by nlinarith⟩

lemma trapG_step_seg3 {a b x y : ℝ} (ha : 0 ≤ a) (hx : a + b ≤ x) (hxy : x ≤ y) :
    trapF a b y * (y - x) ≤ trapG a b y - trapG a b x ∧
    trapG a b y - trapG a b x ≤ trapF a b x * (y - x) := by
  have hy : a + b ≤ y := hx.trans hxy
  have hGx : trapG a b x = 2 * a * b := by
    unfold trapG
    split_ifs with h1 h2
    · have : a = 0 := by linarith
      subst this; ring
    · have : x = a + b := le_antisymm h2 hx
      subst this; ring
    · rfl
  have hGy : trapG a b y = 2 * a * b := by
    unfold trapG
    split_ifs with h1 h2
    · have : a = 0 := by linarith
      subst this; ring
    · have : y = a + b := le_antisymm h2 hy
      subst this; ring
    · rfl
  have hFx : trapF a b x = 0 := by
    unfold trapF
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hFy : trapF a b y = 0 := by
    unfold trapF
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  rw [hGx, hGy, hFx, hFy]
  exact ⟨by linarith, by linarith⟩

lemma trapG_step_trans {a b x z y : ℝ} (hxz : x ≤ z) (hzy : z ≤ y)
    (h1 : trapF a b z * (z - x) ≤ trapG a b z - trapG a b x ∧
          trapG a b z - trapG a b x ≤ trapF a b x * (z - x))
    (h2 : trapF a b y * (y - z) ≤ trapG a b y - trapG a b z ∧
          trapG a b y - trapG a b z ≤ trapF a b z * (y - z)) :
    trapF a b y * (y - x) ≤ trapG a b y - trapG a b x ∧
    trapG a b y - trapG a b x ≤ trapF a b x * (y - x) := by
  have hFyFz : trapF a b y ≤ trapF a b z := trapF_anti hzy
  have hFzFx : trapF a b z ≤ trapF a b x := trapF_anti hxz
  constructor <;> nlinarith

lemma trapG_step_bounds {a b x y : ℝ} (ha : 0 ≤ a) (hxy : x ≤ y) :
    trapF a b y * (y - x) ≤ trapG a b y - trapG a b x ∧
    trapG a b y - trapG a b x ≤ trapF a b x * (y - x) := by
  by_cases hx1 : x ≤ b - a
  · by_cases hy1 : y ≤ b - a
    · exact trapG_step_seg1 ha hxy hy1
    · push Not at hy1
      by_cases hy2 : y ≤ a + b
      · exact trapG_step_trans hx1 hy1.le
          (trapG_step_seg1 ha hx1 le_rfl)
          (trapG_step_seg2 le_rfl hy1.le hy2)
      · push Not at hy2
        have hba_ab : b - a ≤ a + b := by linarith
        exact trapG_step_trans (hx1.trans hba_ab) hy2.le
          (trapG_step_trans hx1 hba_ab
            (trapG_step_seg1 ha hx1 le_rfl)
            (trapG_step_seg2 le_rfl hba_ab le_rfl))
          (trapG_step_seg3 ha le_rfl hy2.le)
  · push Not at hx1
    by_cases hx2 : x ≤ a + b
    · by_cases hy2 : y ≤ a + b
      · exact trapG_step_seg2 hx1.le hxy hy2
      · push Not at hy2
        exact trapG_step_trans hx2 hy2.le
          (trapG_step_seg2 hx1.le hx2 le_rfl)
          (trapG_step_seg3 ha le_rfl hy2.le)
    · push Not at hx2
      exact trapG_step_seg3 ha hx2.le hxy

lemma pairQ_bounds_coprime {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hcop : 𝔪 u v)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    0 ≤ pairQ u v δ ∧
    4 * δ ^ 2 - 4 * δ / (max u v : ℝ) ≤ pairQ u v δ ∧
    pairQ u v δ ≤ 4 * δ ^ 2 := by
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  let r₁ := δ / (u : ℝ)
  let r₂ := δ / (v : ℝ)
  let a := min r₁ r₂
  let b := max r₁ r₂
  have ha : 0 ≤ a := le_min (by positivity) (by positivity)
  have hab : a ≤ b := min_le_max
  have hab_add : a + b = r₁ + r₂ := min_add_max r₁ r₂
  have hab_mul : a * b = r₁ * r₂ := min_mul_max r₁ r₂
  have hof : ∀ y : ℝ, 0 ≤ y → overlapF r₁ r₂ y = trapF a b y := by
    intro y hy
    simp only [overlapF, trapF, abs_of_nonneg hy, a, b, hab_add]
  let h : ℝ := 1 / ((u : ℝ) * (v : ℝ))
  have hh : 0 < h := by positivity
  let M : ℕ := u + v
  have hG0 : trapG a b 0 = 0 := by
    unfold trapG
    rw [if_pos (by linarith)]
    ring
  have hMh_ge : a + b ≤ (M : ℝ) * h := by
    have hM : (M : ℝ) * h = 1 / (u : ℝ) + 1 / (v : ℝ) := by
      dsimp only [M, h]; push_cast; field_simp; ring
    rw [hM, hab_add]
    dsimp only [r₁, r₂]
    have h1 : δ / (u : ℝ) ≤ 1 / (u : ℝ) := div_le_div_of_nonneg_right (by linarith) huR.le
    have h2 : δ / (v : ℝ) ≤ 1 / (v : ℝ) := div_le_div_of_nonneg_right (by linarith) hvR.le
    linarith
  have hGM : trapG a b ((M : ℝ) * h) = 2 * a * b := by
    unfold trapG
    split_ifs with h1 h2
    · have ha0 : a = 0 := by linarith
      rw [ha0]; ring
    · have : (M : ℝ) * h = a + b := le_antisymm h2 hMh_ge
      rw [this]; ring
    · rfl
  have htele : ∑ k ∈ 𝒝 M,
      (trapG a b (((k + 1 : ℕ) : ℝ) * h) - trapG a b ((k : ℝ) * h)) = 2 * a * b := by
    rw [ė (fun k => trapG a b ((k : ℝ) * h)) M]
    simp [hG0, hGM]
  have hsum_lower :
      (∑ k ∈ 𝒝 M, trapF a b (((k + 1 : ℕ) : ℝ) * h)) * h ≤ 2 * a * b := by
    rw [← htele, 𝓹]
    refine 𝒨 fun k _ => ?_
    have hle : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) hh.le
    have hstep := trapG_step_bounds ha (b := b) hle
    have hdiff : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h := by push_cast; ring
    rw [hdiff] at hstep
    exact hstep.1
  have hsum_upper :
      2 * a * b ≤ (∑ k ∈ 𝒝 M, trapF a b ((k : ℝ) * h)) * h := by
    rw [← htele, 𝓹]
    refine 𝒨 fun k _ => ?_
    have hle : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) hh.le
    have hstep := trapG_step_bounds ha (b := b) hle
    have hdiff : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h := by push_cast; ring
    rw [hdiff] at hstep
    exact hstep.2
  have hshift_sum : ∑ k ∈ 𝒝 M, trapF a b (((k + 1 : ℕ) : ℝ) * h) =
      ∑ j ∈ 𝒡 (1 : ℕ) M, trapF a b ((j : ℝ) * h) := by
    refine Ě (· + 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [𝒹] at hk
      simp only [𝒰]; omega
    · intro k₁ _ k₂ _ heq
      dsimp at heq; omega
    · intro j hj
      simp only [𝓙, 𝒰] at hj
      exact ⟨j - 1, 𝓙.mpr (𝒹.mpr (by omega)), by dsimp; omega⟩
    · intro k _; rfl
  have hQ_eq : pairQ u v δ = 2 * ∑ j ∈ 𝒡 (1 : ℕ) M, trapF a b ((j : ℝ) * h) := by
    rw [pairQ_coprime_eq_sum hu hv hcop hδ0 hδ]
    congr 1
    refine 𝒢 rfl fun j _ => ?_
    have harg : (j : ℝ) / ((u : ℝ) * (v : ℝ)) = (j : ℝ) * h := by dsimp only [h]; ring
    rw [harg, hof _ (by positivity)]
  have hrange_le : ∑ k ∈ 𝒝 M, trapF a b ((k : ℝ) * h) ≤
      trapF a b 0 + ∑ j ∈ 𝒡 (1 : ℕ) M, trapF a b ((j : ℝ) * h) := by
    have hMpos : 0 < M := by omega
    rw [Ę _ hMpos]
    simp only [𝔎, zero_mul, add_le_add_iff_left]
    refine 𝒪 ?_ (fun j _ _ => le_max_left _ _)
    intro j hj
    simp only [𝓏] at hj
    simp only [𝒰]; omega
  have h2ab : 2 * (2 * a * b) / h = 4 * δ ^ 2 := by
    rw [mul_assoc 2 a b, hab_mul]
    dsimp only [r₁, r₂, h]
    field_simp
    ring
  have hF0 : trapF a b 0 = 2 * δ / max (u : ℝ) (v : ℝ) := by
    unfold trapF
    rw [sub_zero, min_eq_left (by linarith), max_eq_right (by linarith)]
    dsimp only [a, r₁, r₂]
    rcases le_total u v with huv | hvu
    · have huvR : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
      have hdiv : δ / (v : ℝ) ≤ δ / (u : ℝ) := div_le_div_of_nonneg_left hδ0.le huR huvR
      rw [min_eq_right hdiv, max_eq_right huvR]; ring
    · have hvuR : (v : ℝ) ≤ (u : ℝ) := by exact_mod_cast hvu
      have hdiv : δ / (u : ℝ) ≤ δ / (v : ℝ) := div_le_div_of_nonneg_left hδ0.le hvR hvuR
      rw [min_eq_left hdiv, max_eq_left hvuR]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ_eq]
    exact mul_nonneg (by norm_num) (𝔀 fun _ _ => le_max_left _ _)
  · rw [hQ_eq]
    have h1 : 2 * a * b ≤ (trapF a b 0 + ∑ j ∈ 𝒡 (1 : ℕ) M, trapF a b ((j : ℝ) * h)) * h :=
      hsum_upper.trans (mul_le_mul_of_nonneg_right hrange_le hh.le)
    have h2 : 2 * (2 * a * b) / h ≤
        2 * trapF a b 0 + 2 * ∑ j ∈ 𝒡 (1 : ℕ) M, trapF a b ((j : ℝ) * h) := by
      rw [div_le_iff₀ hh]
      linarith
    rw [h2ab, hF0] at h2
    have h4 : 2 * (2 * δ / max (u : ℝ) (v : ℝ)) = 4 * δ / max (u : ℝ) (v : ℝ) := by ring
    linarith
  · rw [hQ_eq]
    rw [hshift_sum] at hsum_lower
    have h1 : 2 * ∑ j ∈ 𝒡 (1 : ℕ) M, trapF a b ((j : ℝ) * h) ≤ 2 * (2 * a * b) / h := by
      rw [le_div_iff₀ hh]
      linarith
    rwa [h2ab] at h1

theorem pair_intersection_bounds {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    0 ≤ pairQ u v δ ∧
    4 * δ ^ 2 - 4 * δ * (Nat.gcd u v : ℝ) / (max u v : ℝ) ≤ pairQ u v δ ∧
    pairQ u v δ ≤ 4 * δ ^ 2 := by
  let d := Nat.gcd u v
  let u' := u / d
  let v' := v / d
  have hd : 0 < d := 𝒲 v hu
  have hu_eq : d * u' = u := 𝒦 (𝓻 u v)
  have hv_eq : d * v' = v := 𝒦 (𝓵 u v)
  have hu' : 0 < u' := 𝓮 fun h0 => by
    rw [h0, mul_zero] at hu_eq; exact hu.ne' hu_eq.symm
  have hv' : 0 < v' := 𝓮 fun h0 => by
    rw [h0, mul_zero] at hv_eq; exact hv.ne' hv_eq.symm
  have hcop : 𝔪 u' v' := 𝓷 hd
  have hmaxN : max u v = d * max u' v' := by
    rw [← hu_eq, ← hv_eq, 𝖋]
  have hmax : max (u : ℝ) (v : ℝ) = (d : ℝ) * max (u' : ℝ) (v' : ℝ) := by
    rw [← 𝕚, hmaxN, 𝔹, 𝕚]
  have hb := pairQ_bounds_coprime hu' hv' hcop hδ0 hδ
  rw [← pairQ_reduce_gcd hu hv δ] at hb
  refine ⟨hb.1, ?_, hb.2.2⟩
  have hfrac : 4 * δ * (Nat.gcd u v : ℝ) / max (u : ℝ) (v : ℝ) = 4 * δ / max (u' : ℝ) (v' : ℝ) := by
    change 4 * δ * (d : ℝ) / max (u : ℝ) (v : ℝ) = 4 * δ / max (u' : ℝ) (v' : ℝ)
    rw [hmax]
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  rw [hfrac]
  exact hb.2.1

/- ### Section 4: Assembly of Tao's 2017 theorem (Section 8) -/

lemma offDiag_symm_card (V : Finset ℕ) (P : ℕ → ℕ → Prop) [DecidablePred (fun p : ℕ × ℕ => P p.1 p.2)]
    (hPsym : ∀ a b, P a b ↔ P b a) :
    (V.offDiag.filter (fun p => P p.1 p.2)).card =
      2 * (V.offDiag.filter (fun p => p.1 < p.2 ∧ P p.1 p.2)).card := by
  classical
  let S := V.offDiag.filter (fun p => P p.1 p.2)
  let S1 := V.offDiag.filter (fun p => p.1 < p.2 ∧ P p.1 p.2)
  let S2 := V.offDiag.filter (fun p => p.2 < p.1 ∧ P p.1 p.2)
  have hunion : S = S1 ∪ S2 := by
    ext ⟨a, b⟩
    simp only [S, S1, S2, 𝓔, 𝒜, 𝓍]
    constructor
    · rintro ⟨⟨ha, hb, hne⟩, hP⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨⟨ha, hb, hne⟩, h, hP⟩
      · exact Or.inr ⟨⟨ha, hb, hne⟩, h, hP⟩
    · rintro (⟨h, _, hP⟩ | ⟨h, _, hP⟩) <;> exact ⟨h, hP⟩
  have hdisj : Disjoint S1 S2 := by
    rw [𝔁]
    intro p hp1 hp2
    simp only [S1, S2, 𝒜] at hp1 hp2
    omega
  have hcard_eq : S2.card = S1.card := by
    refine 𝕞 (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ h
      simp only [S1, S2, 𝒜, 𝓍] at h ⊢
      exact ⟨⟨h.1.2.1, h.1.1, h.1.2.2.symm⟩, h.2.1, (hPsym a b).mp h.2.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro ⟨a, b⟩ h
      refine ⟨(b, a), ?_, rfl⟩
      simp only [S1, S2, 𝒜, 𝓍] at h ⊢
      exact ⟨⟨h.1.2.1, h.1.1, h.1.2.2.symm⟩, h.2.1, (hPsym a b).mp h.2.2⟩
  change S.card = 2 * S1.card
  rw [hunion, 𝔦 hdisj, hcard_eq, two_mul]

lemma gVol_lower_bound_of_inputs
    (hArith : ∀ (C : ℝ), 1 ≤ C → ∀ (ε : ℝ), 0 < ε → ∃ κ > 0,
      ∀ (V : Finset ℕ), 2 ≤ V.card → (∀ v ∈ V, 0 < v) →
        ε * (V.card : ℝ) ^ 2 ≤
          ((V.offDiag.filter (fun p => p.1 < p.2 ∧
            (max p.1 p.2 : ℝ) ≤ C * (V.card : ℝ) * (Nat.gcd p.1 p.2 : ℝ))).card : ℝ) →
        κ ≤ typeILoss V (1 / (2 * (V.card : ℝ))))
    (hSpill : ∀ (V : Finset ℕ), (∀ v ∈ V, 0 < v) →
      ∀ {δ₀ δ₁ : ℝ}, 0 < δ₀ → δ₀ ≤ δ₁ → δ₁ < 1 / 2 →
        (δ₁ / δ₀) * (pVol V δ₀ - 2 * wVol V δ₀) ≤ pVol V δ₁ - 2 * wVol V δ₁) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ ≤ 5 / 96 ∧
      ∀ (V : Finset ℕ), 2 ≤ V.card → (∀ v ∈ V, 0 < v) →
        κ₀ ≤ gVol V (1 / (2 * (V.card : ℝ))) := by
  classical
  obtain ⟨κ₁, hκ₁, hDense⟩ := hArith 64 (by norm_num) (1 / 64) (by norm_num)
  refine ⟨min κ₁ (5 / 96), lt_min hκ₁ (by norm_num), min_le_right _ _, ?_⟩
  intro V hn hV
  let n : ℕ := V.card
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < n := by linarith
  let δ₀ : ℝ := 1 / (2 * (n : ℝ))
  let δ₁ : ℝ := 3 / (4 * (n : ℝ))
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hδ₀_le : δ₀ ≤ δ₁ := by
    dsimp [δ₀, δ₁]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hδ₁_lt : δ₁ < 1 / 2 := by
    dsimp [δ₁]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hδ₀_lt : δ₀ < 1 / 2 := lt_of_le_of_lt hδ₀_le hδ₁_lt
  have hδ₁_pos : 0 < δ₁ := lt_of_lt_of_le hδ₀_pos hδ₀_le
  let Sunord := V.offDiag.filter (fun p => p.1 < p.2 ∧
    (max p.1 p.2 : ℝ) ≤ 64 * (n : ℝ) * (Nat.gcd p.1 p.2 : ℝ))
  by_cases hcase : (1 / 64 : ℝ) * (n : ℝ) ^ 2 ≤ (Sunord.card : ℝ)
  · exact (min_le_left _ _).trans ((hDense V hn hV hcase).trans (typeILoss_le_gVol_baseline hn hV))
  · push Not at hcase
    let Sord := V.offDiag.filter (fun p =>
      (max p.1 p.2 : ℝ) ≤ 64 * (n : ℝ) * (Nat.gcd p.1 p.2 : ℝ))
    let Sgood := V.offDiag.filter (fun p =>
      ¬ ((max p.1 p.2 : ℝ) ≤ 64 * (n : ℝ) * (Nat.gcd p.1 p.2 : ℝ)))
    have hSord_card : Sord.card = 2 * Sunord.card :=
      offDiag_symm_card V (fun a b => (max a b : ℝ) ≤ 64 * (n : ℝ) * (Nat.gcd a b : ℝ))
        (fun a b => by rw [max_comm, 𝕸])
    have hSord_lt : (Sord.card : ℝ) < (1 / 32 : ℝ) * (n : ℝ) ^ 2 := by
      have : (Sord.card : ℝ) = 2 * (Sunord.card : ℝ) := by exact_mod_cast hSord_card
      linarith
    have hcard_split : Sord.card + Sgood.card = V.offDiag.card := by
      have hun : Sord ∪ Sgood = V.offDiag := by
        ext p
        simp only [Sord, Sgood, 𝓔, 𝒜]
        tauto
      have hdj : Disjoint Sord Sgood := by
        rw [𝔁]
        intro p hp1 hp2
        simp only [Sord, Sgood, 𝒜] at hp1 hp2
        exact hp2.2 hp1.2
      rw [← 𝔦 hdj, hun]
    have hoffDiag_card : (V.offDiag.card : ℝ) = (n : ℝ) ^ 2 - (n : ℝ) := by
      rw [𝕽, 𝔸 (ă V.card), 𝔹]
      dsimp [n]; ring
    have hSgood_ge : (n : ℝ) ^ 2 - (n : ℝ) - (1 / 32 : ℝ) * (n : ℝ) ^ 2 ≤ (Sgood.card : ℝ) := by
      have hcast : (Sord.card : ℝ) + (Sgood.card : ℝ) = (V.offDiag.card : ℝ) := by
        exact_mod_cast hcard_split
      linarith
    have hQ0_lower : 1 - 1 / (n : ℝ) - 1 / 16 ≤ qVol V δ₀ := by
      have hsub : Sgood ⊆ V.offDiag := 𝒬 _ _
      have hnonneg : ∀ p ∈ V.offDiag, 0 ≤ pairQ p.1 p.2 δ₀ := fun p hp => by
        rcases 𝓍.mp hp with ⟨h1, h2, _⟩
        exact (pair_intersection_bounds (hV _ h1) (hV _ h2) hδ₀_pos hδ₀_lt).1
      have hgood_term : ∀ p ∈ Sgood, (31 / 32 : ℝ) / (n : ℝ) ^ 2 ≤ pairQ p.1 p.2 δ₀ := by
        intro p hp
        rcases 𝒜.mp hp with ⟨hpO, hngt⟩
        rcases 𝓍.mp hpO with ⟨h1, h2, _⟩
        push Not at hngt
        have hpb := (pair_intersection_bounds (hV _ h1) (hV _ h2) hδ₀_pos hδ₀_lt).2.1
        have hmax_pos : (0 : ℝ) < (max p.1 p.2 : ℝ) := by
          exact_mod_cast lt_of_lt_of_le (hV _ h1) (le_max_left _ _)
        have hfrac : (Nat.gcd p.1 p.2 : ℝ) / (max p.1 p.2 : ℝ) ≤ 1 / (64 * (n : ℝ)) := by
          rw [div_le_div_iff₀ hmax_pos (by positivity)]
          linarith
        have h4d2 : 4 * δ₀ ^ 2 = 1 / (n : ℝ) ^ 2 := by dsimp [δ₀]; field_simp; ring
        have h4d : 4 * δ₀ * (Nat.gcd p.1 p.2 : ℝ) / (max p.1 p.2 : ℝ) ≤
            (1 / 32 : ℝ) / (n : ℝ) ^ 2 := by
          have : 4 * δ₀ * (Nat.gcd p.1 p.2 : ℝ) / (max p.1 p.2 : ℝ) =
              (2 / (n : ℝ)) * ((Nat.gcd p.1 p.2 : ℝ) / (max p.1 p.2 : ℝ)) := by
            dsimp [δ₀]; field_simp; ring
          rw [this]
          calc
            (2 / (n : ℝ)) * ((Nat.gcd p.1 p.2 : ℝ) / (max p.1 p.2 : ℝ))
                ≤ (2 / (n : ℝ)) * (1 / (64 * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hfrac (by positivity)
            _ = (1 / 32 : ℝ) / (n : ℝ) ^ 2 := by field_simp; ring
        have hsub31 : (31 / 32 : ℝ) / (n : ℝ) ^ 2 = 1 / (n : ℝ) ^ 2 - (1 / 32 : ℝ) / (n : ℝ) ^ 2 := by
          ring
        linarith
      calc
        1 - 1 / (n : ℝ) - 1 / 16
            ≤ (31 / 32 : ℝ) * (1 - 1 / (n : ℝ) - 1 / 32) := by
          have : 0 ≤ 1 / (n : ℝ) := by positivity
          linarith
        _ = ((n : ℝ) ^ 2 - (n : ℝ) - (1 / 32 : ℝ) * (n : ℝ) ^ 2) *
              ((31 / 32 : ℝ) / (n : ℝ) ^ 2) := by
          field_simp
        _ ≤ (Sgood.card : ℝ) * ((31 / 32 : ℝ) / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hSgood_ge (by positivity)
        _ = ∑ _p ∈ Sgood, ((31 / 32 : ℝ) / (n : ℝ) ^ 2) := by simp
        _ ≤ ∑ p ∈ Sgood, pairQ p.1 p.2 δ₀ := 𝒨 hgood_term
        _ ≤ ∑ p ∈ V.offDiag, pairQ p.1 p.2 δ₀ := 𝒪 hsub fun p hp _ => hnonneg p hp
    have hQ1_upper : qVol V δ₁ ≤ (9 / 4 : ℝ) * (1 - 1 / (n : ℝ)) := by
      calc
        qVol V δ₁ = ∑ p ∈ V.offDiag, pairQ p.1 p.2 δ₁ := rfl
        _ ≤ ∑ _p ∈ V.offDiag, (4 * δ₁ ^ 2) := by
          refine 𝒨 fun p hp => ?_
          rcases 𝓍.mp hp with ⟨h1, h2, _⟩
          exact (pair_intersection_bounds (hV _ h1) (hV _ h2) hδ₁_pos hδ₁_lt).2.2
        _ = (V.offDiag.card : ℝ) * (4 * δ₁ ^ 2) := by simp
        _ = ((n : ℝ) ^ 2 - (n : ℝ)) * (4 * (3 / (4 * (n : ℝ))) ^ 2) := by rw [hoffDiag_card]
        _ = (9 / 4 : ℝ) * (1 - 1 / (n : ℝ)) := by field_simp; ring
    have hratio : δ₁ / δ₀ = 3 / 2 := by dsimp [δ₀, δ₁]; field_simp; ring
    have hw0 : wVol V δ₀ = gVol V δ₀ := by
      rw [wVol_eq hV hδ₀_pos hδ₀_lt]
      have : 2 * δ₀ * (n : ℝ) = 1 := by dsimp [δ₀]; field_simp
      change 2 * δ₀ * (n : ℝ) - 1 + gVol V δ₀ = gVol V δ₀
      linarith
    have hw1 : (1 / 2 : ℝ) ≤ wVol V δ₁ := by
      rw [wVol_eq hV hδ₁_pos hδ₁_lt]
      have : 2 * δ₁ * (n : ℝ) = 3 / 2 := by dsimp [δ₁]; field_simp; ring
      have hg1 : 0 ≤ gVol V δ₁ := ċ
      change (1 / 2 : ℝ) ≤ 2 * δ₁ * (n : ℝ) - 1 + gVol V δ₁
      linarith
    have hsp := hSpill V hV hδ₀_pos hδ₀_le hδ₁_lt
    have hlin0 := pVol_sub_qVol V δ₀
    have hlin1 := pVol_sub_qVol V δ₁
    have hlin_cancel : pVol V δ₁ - (δ₁ / δ₀) * pVol V δ₀ =
        qVol V δ₁ - (δ₁ / δ₀) * qVol V δ₀ := by
      have h1 : pVol V δ₁ - qVol V δ₁ = (δ₁ / δ₀) * (pVol V δ₀ - qVol V δ₀) := by
        rw [hlin0, hlin1]
        field_simp [hδ₀_pos.ne']
      linarith
    have hspQ : (3 / 2 : ℝ) * (qVol V δ₀ - 2 * gVol V δ₀) ≤ qVol V δ₁ - 2 * wVol V δ₁ := by
      rw [hratio, hw0] at hsp
      rw [hratio] at hlin_cancel
      linarith only [hsp, hlin_cancel]
    have h3g : (5 / 32 : ℝ) ≤ 3 * gVol V δ₀ := by
      have hnpos_inv : 0 ≤ 1 / (n : ℝ) := by positivity
      linarith only [hspQ, hQ0_lower, hQ1_upper, hw1, hnpos_inv]
    exact (min_le_right _ _).trans (by linarith only [h3g])

lemma exists_lonely_time_pos {V : Finset ℕ} (hn : 2 ≤ V.card) (hV : ∀ v ∈ V, 0 < v)
    {κ₀ : ℝ} (hκ₀_pos : 0 < κ₀) (hκ₀_le : κ₀ ≤ 5 / 96)
    (hg : κ₀ ≤ gVol V (1 / (2 * (V.card : ℝ)))) :
    ∃ t : AddCircle (1 : ℝ), ∀ v ∈ V,
      1 / (2 * (V.card : ℝ)) + (κ₀ / 4) / (V.card : ℝ) ≤ dist ((v : ℤ) • t) 0 := by
  let n : ℕ := V.card
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let δ₀ : ℝ := 1 / (2 * (n : ℝ))
  let δ : ℝ := 1 / (2 * (n : ℝ)) + (κ₀ / 4) / (n : ℝ)
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hδ₀_le : δ₀ ≤ δ := by dsimp [δ₀, δ]; linarith [show 0 < (κ₀ / 4) / (n : ℝ) by positivity]
  have hδ_pos : 0 < δ := lt_of_lt_of_le hδ₀_pos hδ₀_le
  have hδ_lt : δ < 1 / 2 := by
    dsimp [δ]
    have h1 : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : (κ₀ / 4) / (n : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h3 : (κ₀ / 4) / (n : ℝ) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hδ₀_lt : δ₀ < 1 / 2 := lt_of_le_of_lt hδ₀_le hδ_lt
  have hsub : Set.Ico (0 : ℝ) 1 ∩ (⋃ v ∈ V, bohrLift v δ) ⊆
      (Set.Ico (0 : ℝ) 1 ∩ (⋃ v ∈ V, bohrLift v δ₀)) ∪
        ⋃ v ∈ V, (Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ) \ (Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ₀) := by
    intro x ⟨hxI, hxU⟩
    by_cases h0 : x ∈ ⋃ v ∈ V, bohrLift v δ₀
    · exact Or.inl ⟨hxI, h0⟩
    · right
      simp only [mem_iUnion] at hxU h0 ⊢
      push Not at h0
      rcases hxU with ⟨v, hv, hxv⟩
      exact ⟨v, hv, ⟨hxI, hxv⟩, fun h => h0 v hv h.2⟩
  have hvol_diff : ∀ v ∈ V,
      volume.real ((Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ) \ (Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ₀)) =
        2 * (δ - δ₀) := by
    intro v hv
    have hmono : Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ₀ ⊆ Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ :=
      inter_subset_inter_right _ (bohrLift_mono (hV v hv) hδ₀_le)
    have hm0 : MeasurableSet (Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ₀) :=
      measurableSet_Ico.inter (measurableSet_bohrLift v δ₀)
    have hfin : volume (Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ) ≠ ⊤ :=
      (measure_mono inter_subset_left).trans_lt (by simp [𝒼]) |>.ne
    rw [measureReal_sdiff (μ := volume) hmono hm0 hfin,
      volume_real_Ico_inter_bohrLift (hV v hv) hδ_pos hδ_lt,
      volume_real_Ico_inter_bohrLift (hV v hv) hδ₀_pos hδ₀_lt]
    ring
  have hvol_lt : volume.real (Set.Ico (0 : ℝ) 1 ∩ (⋃ v ∈ V, bohrLift v δ)) < 1 := by
    have h1 : volume.real (Set.Ico (0 : ℝ) 1 ∩ (⋃ v ∈ V, bohrLift v δ₀)) ≤ 1 - κ₀ := by
      have := gVol_eq_one_sub_union V δ₀
      linarith
    have hsub_Ico :
        (Set.Ico (0 : ℝ) 1 ∩ (⋃ v ∈ V, bohrLift v δ₀)) ∪
          ⋃ v ∈ V, (Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ) \ (Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ₀) ⊆
        Set.Ico (0 : ℝ) 1 := by
      refine union_subset inter_subset_left ?_
      refine iUnion₂_subset fun v _ => Set.sdiff_subset.trans inter_subset_left
    have hfin_rhs :
        volume ((Set.Ico (0 : ℝ) 1 ∩ (⋃ v ∈ V, bohrLift v δ₀)) ∪
          ⋃ v ∈ V, (Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ) \ (Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ₀)) ≠ ⊤ :=
      ((measure_mono hsub_Ico).trans_lt (by simp [𝒼])).ne
    have h2 : volume.real (Set.Ico (0 : ℝ) 1 ∩ (⋃ v ∈ V, bohrLift v δ)) ≤
        volume.real (Set.Ico (0 : ℝ) 1 ∩ (⋃ v ∈ V, bohrLift v δ₀)) +
        ∑ v ∈ V, volume.real ((Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ) \
          (Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ₀)) :=
      (measureReal_mono hsub hfin_rhs).trans
        ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_biUnion_finset_le V _)))
    have hsum : ∑ v ∈ V, volume.real ((Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ) \
          (Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ₀)) = κ₀ / 2 := by
      calc
        ∑ v ∈ V, volume.real ((Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ) \
            (Set.Ico (0 : ℝ) 1 ∩ bohrLift v δ₀))
            = ∑ _v ∈ V, (2 * (δ - δ₀)) := 𝒢 rfl hvol_diff
        _ = (n : ℝ) * (2 * (δ - δ₀)) := by simp [n]
        _ = κ₀ / 2 := by dsimp [δ, δ₀]; field_simp; ring
    linarith
  have hne : (Set.Ico (0 : ℝ) 1 \ ⋃ v ∈ V, bohrLift v δ).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have heq : Set.Ico (0 : ℝ) 1 ∩ (⋃ v ∈ V, bohrLift v δ) = Set.Ico (0 : ℝ) 1 :=
      Set.inter_eq_left.mpr hempty
    rw [heq, volume_real_Ico_eq (by norm_num : (0 : ℝ) ≤ 1)] at hvol_lt
    linarith
  rcases hne with ⟨x, _, hx_not⟩
  refine ⟨(x : AddCircle (1 : ℝ)), fun v hv => ?_⟩
  have hxv : x ∉ bohrLift v δ := fun h => hx_not (mem_iUnion₂.mpr ⟨v, hv, h⟩)
  have hdist_m : ∀ m : ℤ, δ ≤ |(v : ℝ) * x - (m : ℝ)| := by
    intro m
    by_contra hlt
    push Not at hlt
    rw [abs_lt] at hlt
    apply hxv
    rw [bohrLift_eq_iUnion, mem_iUnion]
    refine ⟨m, ?_⟩
    rw [mem_bohrCell_iff (hV v hv)]
    exact ⟨by linarith, by linarith⟩
  rw [← AddCircle.coe_zsmul 1, dist_zero_right, AddCircle.norm_eq 1]
  simp only [inv_one, one_mul, mul_one, zsmul_eq_mul, Int.cast_natCast]
  exact hdist_m (round ((v : ℝ) * x))

private lemma signed_speeds_of_positive {n : ℕ} {d : ℝ}
    (hpos : ∀ v : Fin n ↪ ℕ, (∀ i, 0 < v i) →
      ∃ t : AddCircle (1 : ℝ), ∀ i, d ≤ dist ((v i : ℤ) • t) 0)
    (v : Fin n → ℤ) (hv : ∀ i, v i ≠ 0) :
    ∃ t : AddCircle (1 : ℝ), ∀ i, d ≤ dist (v i • t) 0 := by
  classical
  let s : Finset ℕ := 𝒱.image fun i : Fin n => (v i).natAbs - 1
  have hs : s.card ≤ n := by
    simpa [s] using (𝔐 (s := (𝒱 : Finset (Fin n)))
      (f := fun i => (v i).natAbs - 1))
  obtain ⟨S, hS, hcard⟩ := Infinite.exists_superset_card_eq s n hs
  let e := (S.equivFinOfCardEq hcard).symm
  let w : Fin n ↪ ℕ := ⟨fun j => (e j).val + 1, by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    exact Nat.add_right_cancel hij⟩
  obtain ⟨t, ht⟩ := hpos w (fun _ => Nat.zero_lt_succ _)
  refine ⟨t, fun i => ?_⟩
  have hi : (v i).natAbs - 1 ∈ S := hS (𝒠.mpr ⟨i, 𝓥 _, rfl⟩)
  let a : S := ⟨(v i).natAbs - 1, hi⟩
  have hw : w (e.symm a) = (v i).natAbs := by
    change (e (e.symm a)).val + 1 = _
    rw [Equiv.apply_symm_apply]
    change (v i).natAbs - 1 + 1 = (v i).natAbs
    exact 𝖗 (ą.mpr (hv i))
  have htime := ht (e.symm a)
  rw [hw] at htime
  rcases le_or_gt 0 (v i) with hi | hi
  · have he : ((v i).natAbs : ℤ) = v i := 𝖎 hi
    simpa only [he] using htime
  · have he : ((v i).natAbs : ℤ) = -(v i) := by
      simpa only [𝔡] using 𝖎 (neg_nonneg.mpr hi.le)
    simpa only [he, neg_zsmul, dist_zero_right, norm_neg] using htime

private lemma log_gain_le (x k : ℝ) (hx : 𝕕 (𝕕 1) ≤ x) (hk : 0 ≤ k) :
    k * 𝔄 x / (x ^ 2 * 𝔄 (𝔄 x) ^ 2) ≤ k / x := by
  have hxpos : 0 < x := (𝕵 _).trans_le hx
  have hlog : 𝕕 1 ≤ 𝔄 x := by
    simpa only [ć] using 𝖞 (𝕵 (𝕕 1)) hx
  have hloglog : 1 ≤ 𝔄 (𝔄 x) := by
    simpa only [ć] using 𝖞 (𝕵 1) hlog
  have hsq : (1 : ℝ) ≤ 𝔄 (𝔄 x) ^ 2 := by nlinarith
  have hxlog : 𝔄 x ≤ x := (𝕪 hxpos).trans (by linarith)
  apply (div_le_div_iff₀ (by positivity) hxpos).2
  calc
    k * 𝔄 x * x ≤ k * x * x := by gcongr
    _ = k * x ^ 2 := by ring
    _ ≤ k * (x ^ 2 * 𝔄 (𝔄 x) ^ 2) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) hsq

theorem tao_2017_of_inputs
    (hArith : ∀ (C : ℝ), 1 ≤ C → ∀ (ε : ℝ), 0 < ε → ∃ κ > 0,
      ∀ (V : Finset ℕ), 2 ≤ V.card → (∀ v ∈ V, 0 < v) →
        ε * (V.card : ℝ) ^ 2 ≤
          ((V.offDiag.filter (fun p => p.1 < p.2 ∧
            (max p.1 p.2 : ℝ) ≤ C * (V.card : ℝ) * (Nat.gcd p.1 p.2 : ℝ))).card : ℝ) →
        κ ≤ typeILoss V (1 / (2 * (V.card : ℝ))))
    (hSpill : ∀ (V : Finset ℕ), (∀ v ∈ V, 0 < v) →
      ∀ {δ₀ δ₁ : ℝ}, 0 < δ₀ → δ₀ ≤ δ₁ → δ₁ < 1 / 2 →
        (δ₁ / δ₀) * (pVol V δ₀ - 2 * wVol V δ₀) ≤ pVol V δ₁ - 2 * wVol V δ₁) :
    type_of% @LonelyRunnerConjecture.lonely_runner_conjecture.variants.tao_2017 := by
  obtain ⟨κ₀, hκ₀_pos, hκ₀_le, hG⟩ := gVol_lower_bound_of_inputs hArith hSpill
  refine ⟨κ₀ / 4, by positivity, ?_⟩
  have hcast : ∀ᶠ n : ℕ in atTop, 𝕕 (𝕕 1) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (2 : ℕ), hcast] with n hn hnx
  have hnpos : 0 < n := by omega
  unfold LonelyRunnerConjecture.deltaGap
  apply le_csInf
  · let w : Fin n ↪ ℤ := ⟨fun i => (i.val : ℤ) + 1, by
      intro i j h
      change (i.val : ℤ) + 1 = (j.val : ℤ) + 1 at h
      apply Fin.ext
      omega⟩
    exact ⟨LonelyRunnerConjecture.deltaTuple w, w,
      fun i => by change (i.val : ℤ) + 1 ≠ 0; omega, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    have ht : ∃ t : AddCircle (1 : ℝ), ∀ i : Fin n,
        1 / (2 * (n : ℝ)) + (κ₀ / 4) / (n : ℝ) ≤ dist (v i • t) 0 := by
      refine signed_speeds_of_positive (fun w hw => ?_) v hv
      let V : Finset ℕ := 𝒱.image w
      have hcard : V.card = n := by
        rw [ĵ _ w.injective, 𝔵]
      have hVpos : ∀ u ∈ V, 0 < u := by
        intro u hu
        rcases 𝒠.mp hu with ⟨i, _, rfl⟩
        exact hw i
      have hVn : 2 ≤ V.card := by omega
      obtain ⟨t, ht⟩ := exists_lonely_time_pos hVn hVpos hκ₀_pos hκ₀_le (hG V hVn hVpos)
      rw [hcard] at ht
      exact ⟨t, fun i => ht (w i) (𝒠.mpr ⟨i, 𝓥 _, rfl⟩)⟩
    unfold LonelyRunnerConjecture.deltaTuple
    refine (add_le_add le_rfl (log_gain_le (n : ℝ) (κ₀ / 4) hnx (by positivity))).trans ?_
    apply le_csSup
    · refine ⟨1 / 2, ?_⟩
      rintro r ⟨t, htr⟩
      refine (htr ⟨0, hnpos⟩).trans ?_
      simpa [dist_zero_right] using AddCircle.norm_le_half_period (1 : ℝ) (by norm_num)
        (x := v ⟨0, hnpos⟩ • t)
    · exact ht

end LRMod3

theorem OMA.solution :
    type_of% @LonelyRunnerConjecture.lonely_runner_conjecture.variants.tao_2017 :=
  LRMod3.tao_2017_of_inputs LRMod1Extract.hu_jing_typeILoss LRMod2.dilation_spillover
