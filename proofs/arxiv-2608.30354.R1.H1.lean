import OMAReductions.R_arxiv_2608_30354_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Div
open Finset renaming mem_filter → 𝒜,mem_sdiff → 𝒞,univ → 𝒠,mem_image → 𝒡,mem_Icc → 𝒢,mem_univ → 𝒣,card_le_card → 𝒤,mem_range → 𝒥,disjoint_left → 𝒦,range → 𝒩,card_sdiff_of_subset → 𝒪,mem_biUnion → 𝒬,sum_const → 𝒱,sum_congr → 𝒲,sum_le_sum → 𝒳,Icc → 𝒴,disjoint_of_subset_right → 𝒶,mem_symmDiff → 𝒷,card_image_of_injective → 𝒸,powersetCard → 𝒹,card_biUnion_le → 𝒺,mem_insert → 𝒻,card_sdiff_add_card_inter → 𝒼,mem_union → 𝒽,subset_biUnion_of_mem → 𝓁,sdiff_eq_empty_iff_subset → 𝓂,mem_product → 𝓄,subset_univ → 𝓅,nonempty_iff_ne_empty → 𝓇,sdiff_subset_sdiff → 𝓊,notMem_empty → 𝓍,disjoint_biUnion_right → 𝓎,filter_subset → 𝓏,mem_powersetCard → 𝓐,disjoint_empty_right → 𝓑,mem_union_right → 𝓒,not_nonempty_iff_eq_empty → 𝓓,card_powersetCard → 𝓙,mem_singleton → 𝓚,card_union_le → 𝓛,card_union_of_disjoint → 𝓠,card_filter_add_card_filter_not → 𝓡,card_filter → 𝓥,mem_union_left → 𝓦,card_filter_le → 𝓧,subset_union_right → 𝓬,Ioc → 𝓭,card_empty → 𝓰,card_image_of_injOn → 𝓳,card_univ → 𝓴,sum_le_sum_of_subset_of_nonneg → 𝓶,card_eq_sum_card_fiberwise → 𝓹,Ico → 𝓾,mem_erase → 𝓿,le_sup → 𝔀,card_image_le → 𝔃,biUnion_congr → 𝔄,exists_subset_card_eq → 𝔆,card_insert_of_notMem → 𝔇,mem_powerset → 𝔉,card_product → 𝔊,card_lt_card → 𝔋,sum_biUnion → 𝔏,prod_insert → 𝔐,card_erase_add_one → 𝔒,inter_comm → 𝔓,mem_insert_of_mem → 𝔕,exists_mem_eq_sup → 𝔖,sum_comm → 𝔚,sum_range_succ → 𝔝,mem_Ioc → 𝔢,induction_on → 𝔤,card_le_univ → 𝔥,card_biUnion → 𝔦,sup_le → 𝔫,union_empty → 𝔱,card_sdiff_add_card_eq_card → 𝔲,prod_union → 𝔶,eq_of_subset_of_card_le → 𝔾,filter_subset_filter → 𝕂,mul_sum → 𝕅,mem_Ico → 𝕆,subset_union_left → 𝕇,not_disjoint_iff → 𝕉,mem_image_of_mem → 𝕊,biUnion_insert → 𝕑,range_add_one → 𝕕,sdiff_subset → 𝕚,insert_erase → 𝕛,erase_subset → 𝕜,empty_subset → 𝕝,union_comm → 𝕣,sum_subset → 𝕤,card_range → 𝕥,sum_union → 𝕫,mem_inter → 𝕬,min'_mem → 𝕮,card_pos → 𝕯,min'_le → 𝕱,union_subset → 𝖍,union_sdiff_of_subset → 𝖎,sup_eq_union → 𝖏,sum_singleton → 𝖐,sum_nonneg → 𝖑,sum_lt_sum_of_nonempty → 𝖒,sum_eq_zero → 𝖓,sum_empty → 𝖔,sum_bij → 𝖕,sum_add_distrib → 𝖖,subset_insert → 𝖗,sdiff_self → 𝖘,sdiff_empty → 𝖙,sdiff_disjoint → 𝖚,range_zero → 𝖛,prod_range_succ → 𝖜,prod_nonneg → 𝖝,prod_le_prod → 𝖞,prod_le_one → 𝖟,prod_eq_zero_iff → Ā,prod_eq_zero → ā,prod_const → Ă,nodup_toList → ă,mem_toList → Ą,mem_coe → ą,mem_attach → Ć,max'_mem → ć,le_max' → Ĉ,insert_subset → ĉ,exists_min_image → Ċ,eq_univ_of_card → ċ,disjoint_union_left → Č,disjoint_right → č,disjoint_of_subset_left → Ď,disjoint_empty_left → ď,card_powerset → Đ,card_erase_of_mem → đ,card_eq_zero → Ē,card_bij → ē,biUnion_subset → Ĕ,biUnion_empty → ĕ,all_card_le_biUnion_card_iff_exists_injective → Ė,add_sum_erase → ė
open Finset.Subset renaming refl → 𝓀
open Fintype renaming card → 𝒧,card_fin → 𝒵,card_congr → 𝔮,card_perm → 𝔵,card_coe → 𝔷,equivOfCardEq → 𝕍,equivFin → 𝖈,card_prod → 𝖉,card_le_one_iff_subsingleton → 𝖊,card_le_of_injective → 𝖋,card_fun → 𝖌
open Function renaming Injective → 𝓗,onFun → 𝔌
open Int renaming natAbs → 𝓔
open List renaming ofFn → 𝒨,length_take → 𝒭,length_ofFn → 𝒰,mem_toFinset → 𝓃,take_length → 𝓘,getElem?_eq_getElem → 𝓜,take_take → 𝓢,length_append → 𝓩,length_singleton → 𝓫,length_eq_zero_iff → 𝓮,length → 𝓯,append_assoc → 𝓲,getElem?_append_right → 𝓵,pairwise_iff_getElem → 𝓷,mem_take_iff_getElem → 𝓸,getElem?_cons_zero → 𝓻,getElem_mem → 𝔂,ofFn_injective → 𝔎,getElem?_ofFn → 𝔑,take_prefix → 𝔗,mem_reverse → 𝔘,ext_getElem → 𝔙,range → 𝔜,append_inj → 𝔞,singleton_append → 𝔣,getElem_ofFn → 𝔹,take_succ_eq_append_getElem → 𝔺,take_left' → 𝕄,getElem?_take_of_lt → 𝕌,take → 𝕎,append_cancel_left → 𝕐,pairwise_lt_range → 𝕓,length_pos_of_mem → 𝕔,toFinset_card_le → 𝕘,pairwise_flatMap → 𝕙,prefix_append → 𝕨,mem_singleton → 𝕩,nodup_append → 𝕭,append_nil → 𝕴,toFinset_card_of_nodup → ġ,take_one → Ģ,take_append_of_le_length → ģ,tail_cons → Ĥ,sum_singleton → ĥ,sum_append → Ħ,range_succ_eq_map → ħ,range_succ → Ĩ,nodup_range → ĩ,nodup_flatMap → Ī,nodup_cons → ī,mem_range → Ĭ,mem_of_mem_tail → ĭ,mem_map → Į,mem_flatMap → į,mem_append → İ,map_singleton → ı,map_append → Ĳ,length_flatMap → ĳ,length_eq_one_iff → Ĵ,head?_eq_getElem? → ĵ,getElem_take → Ķ,getElem_of_mem → ķ,getElem_append_right → ĸ,getElem_append_left → Ĺ,exists_cons_of_ne_nil → ĺ,dropLast_append_getLast → Ļ
open List.Nodup renaming getElem_inj_iff → 𝔅
open Nat renaming choose → 𝒝,zero_le → 𝒯,sqrt → 𝒾,min_eq_left → 𝒿,mul_le_mul_right → 𝓆,choose_pos → 𝓈,even_add_one → 𝓋,sub_zero → 𝓖,mul_le_mul_left → 𝓣,ceil → 𝓪,descFactorial_eq_factorial_mul_choose → 𝓱,pos_of_ne_zero → 𝓺,add_zero → 𝓼,factorial_pos → 𝓽,choose_one_right → 𝔈,le_of_mul_le_mul_right → 𝔔,add_sub_cancel_left → 𝔛,eq_zero_of_le_zero → 𝔟,div_le_self → 𝔡,le_ceil → 𝔧,mul_le_mul → 𝔨,choose_mul → 𝔩,add_le_add → 𝔪,sub_one_lt_floor → 𝔬,choose_le_middle → 𝔭,choose_mul_factorial_mul_factorial → 𝔯,floor → 𝔰,add_le_add_left → 𝔴,lt_succ_of_le → 𝕀,le_sqrt → 𝕃,choose_succ_self_right → 𝕈,descFactorial_le_pow → 𝕏,card_Icc → 𝕖,le_mul_of_pos_left → 𝕗,sqrt_le → 𝕞,pow_le_pow_right → 𝕠,choose_le_choose → 𝕡,add_le_add_right → 𝕢,pow_le_pow_left → 𝕧,mod_eq_of_lt → 𝕲,lt_succ_sqrt → 𝕳,lt_succ_iff → 𝕵,succ_pos → 𝕷,floor_le → 𝕸,even_iff → 𝕹,even_add → 𝕺,card_Ioc → 𝕻,add_comm → 𝕼,sub_le → 𝕽
open Option.some renaming injEq → 𝔍,inj → 𝔳
open Polynomial renaming X → 𝓉,C → 𝓨,natDegree_mul_le → 𝔸,X_pow_dvd_iff → 𝕁,natDegree_sub_le → 𝕿,natDegree_add_le → 𝖀,natDegree_X_le → 𝖁,natDegree_C → 𝖂,mul_coeff_zero → 𝖃,eval_mul → 𝖄,coeff_sub → 𝖅,coeff_eq_zero_of_natDegree_lt → 𝖆,X_mul_divX_add → 𝖇
open Real renaming exp → 𝓌,exp_pos → 𝕶,sum_le_exp_of_nonneg → Ĝ,exp_neg → ĝ,exp_nat_mul → Ğ,exp_le_exp → ğ,add_one_le_exp → Ġ
open Set renaming Pairwise → 𝔿,InjOn → 𝕒,PairwiseDisjoint → 𝕟


-- Step arxiv-2608.30354.R1.H1: hypothesis H1 of reduction arxiv-2608.30354.R1
-- Credit: @claudevsmith-coder

namespace Arxiv260830354H1

open OMA.S_arxiv_2608_30354

/-! ### Module 1: Height-2 Tree Poset Structure & Parameters -/

section Height2Tree

variable {P : Type} [Fintype P] [PartialOrder P]

private def isMin (x : P) : Prop := ∀ y : P, ¬ y < x
private def isMax (x : P) : Prop := ∀ y : P, ¬ x < y

omit [Fintype P] in
private lemma isMin_or_isMax (hfits : FitsInLayers P 2) (x : P) : isMin x ∨ isMax x := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2⟩
  unfold isMin at h1
  unfold isMax at h2
  push Not at h1 h2
  rcases h1 with ⟨y, hyx⟩
  rcases h2 with ⟨z, hxz⟩
  refine hfits (fun i => match i.val with | 0 => y | 1 => x | _ => z) (fun a b hab => ?_)
  fin_cases a <;> fin_cases b <;> simp_all [lt_trans hyx hxz]

private lemma not_isMin_and_isMax (hcard : 3 ≤ 𝒧 P)
    (htree : (hasseGraph P).IsTree) (x : P) : ¬ (isMin x ∧ isMax x) := by
  rintro ⟨hmin, hmax⟩
  have hex : ∃ y : P, y ≠ x := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton P := ⟨fun a b => (hall a).trans (hall b).symm⟩
    have hle : 𝒧 P ≤ 1 := 𝖊.mpr hsub
    omega
  rcases hex with ⟨y, hyx⟩
  rcases htree.connected x y with ⟨w⟩
  cases w with
  | nil => exact hyx rfl
  | cons hadj _ =>
    rcases hadj with hlt | hgt
    · exact hmax _ hlt.lt
    · exact hmin _ hgt.lt

private lemma isMin_iff_not_isMax (hcard : 3 ≤ 𝒧 P)
    (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2) (x : P) :
    isMin x ↔ ¬ isMax x :=
  ⟨fun h1 h2 => not_isMin_and_isMax hcard htree x ⟨h1, h2⟩,
   fun h => (isMin_or_isMax hfits x).resolve_right h⟩

private lemma isMax_iff_not_isMin (hcard : 3 ≤ 𝒧 P)
    (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2) (x : P) :
    isMax x ↔ ¬ isMin x :=
  ⟨fun h1 h2 => not_isMin_and_isMax hcard htree x ⟨h2, h1⟩,
   fun h => (isMin_or_isMax hfits x).resolve_left h⟩

omit [Fintype P] in
private lemma lt_iff_hasseAdj (hfits : FitsInLayers P 2) (u v : P) :
    u < v ↔ isMin u ∧ isMax v ∧ (hasseGraph P).Adj u v := by
  constructor
  · intro huv
    have hmin_u : isMin u := by
      rcases isMin_or_isMax hfits u with h | h
      · exact h
      · exact absurd huv (h v)
    have hmax_v : isMax v := by
      rcases isMin_or_isMax hfits v with h | h
      · exact absurd huv (h u)
      · exact h
    have hcov : u ⋖ v := ⟨huv, fun w huw hwv => by
      rcases isMin_or_isMax hfits w with h | h
      · exact h u huw
      · exact h v hwv⟩
    exact ⟨hmin_u, hmax_v, Or.inl hcov⟩
  · rintro ⟨hmin_u, _, hadj⟩
    rcases hadj with hcov | hcov
    · exact hcov.lt
    · exact absurd hcov.lt (hmin_u v)

omit [Fintype P] in
private lemma le_iff_eq_or_hasseAdj (hfits : FitsInLayers P 2) (u v : P) :
    u ≤ v ↔ u = v ∨ (isMin u ∧ isMax v ∧ (hasseGraph P).Adj u v) := by
  rw [le_iff_eq_or_lt, lt_iff_hasseAdj hfits]

private lemma hasseAdj_parity (hcard : 3 ≤ 𝒧 P)
    (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2) {u v : P}
    (hadj : (hasseGraph P).Adj u v) : isMin u ↔ isMax v := by
  rcases hadj with hcov | hcov
  · have ⟨hu, hv, _⟩ := (lt_iff_hasseAdj hfits u v).mp hcov.lt
    exact ⟨fun _ => hv, fun _ => hu⟩
  · have ⟨hv, hu, _⟩ := (lt_iff_hasseAdj hfits v u).mp hcov.lt
    have hnu : ¬ isMin u := fun h => not_isMin_and_isMax hcard htree u ⟨h, hu⟩
    have hnv : ¬ isMax v := fun h => not_isMin_and_isMax hcard htree v ⟨hv, h⟩
    exact ⟨fun h => absurd h hnu, fun h => absurd h hnv⟩

private lemma walk_parity (hcard : 3 ≤ 𝒧 P)
    (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2) :
    ∀ {u v : P} (w : (hasseGraph P).Walk u v), (isMin u ↔ isMin v) ↔ Even w.length
  | _, _, .nil => by simp
  | u, _, .cons (v := mid) hadj w => by
    have hstep := hasseAdj_parity hcard htree hfits hadj
    have hrec := walk_parity hcard htree hfits w
    have hflip : isMin u ↔ ¬ isMin mid := by
      rw [hstep, isMax_iff_not_isMin hcard htree hfits]
    simp only [SimpleGraph.Walk.length_cons, 𝓋]
    tauto

private lemma dist_even_iff (hcard : 3 ≤ 𝒧 P)
    (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2) (u v : P) :
    (isMin u ↔ isMin v) ↔ Even ((hasseGraph P).dist u v) := by
  rcases htree.connected.exists_walk_length_eq_dist u v with ⟨w, hw⟩
  rw [← hw]
  exact walk_parity hcard htree hfits w

private lemma exists_isMin (hcard : 3 ≤ 𝒧 P)
    (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2) : ∃ x : P, isMin x := by
  rcases htree.connected.nonempty with ⟨p₀⟩
  rcases isMin_or_isMax hfits p₀ with h | h
  · exact ⟨p₀, h⟩
  · have hnm : ¬ isMin p₀ := (isMax_iff_not_isMin hcard htree hfits p₀).mp h
    unfold isMin at hnm
    push Not at hnm
    rcases hnm with ⟨y, hy⟩
    exact ⟨y, ((lt_iff_hasseAdj hfits y p₀).mp hy).1⟩

open Classical in
private noncomputable def dMin (P : Type) [Fintype P] [PartialOrder P] : ℕ :=
  (𝒠 : Finset (P × P)).sup fun p =>
    if isMin p.1 ∧ isMin p.2 then (hasseGraph P).dist p.1 p.2 else 0

open Classical in
private noncomputable def dMax (P : Type) [Fintype P] [PartialOrder P] : ℕ :=
  (𝒠 : Finset (P × P)).sup fun p =>
    if isMax p.1 ∧ isMax p.2 then (hasseGraph P).dist p.1 p.2 else 0

private noncomputable def mMin (P : Type) [Fintype P] [PartialOrder P] : ℕ := dMin P / 2
private noncomputable def mMax (P : Type) [Fintype P] [PartialOrder P] : ℕ := dMax P / 2
private noncomputable def halfDiam (P : Type) [Fintype P] [PartialOrder P] : ℕ :=
  max (mMin P) (mMax P)

open Classical in
private lemma dMin_even (hcard : 3 ≤ 𝒧 P)
    (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2) : Even (dMin P) := by
  have hne : (𝒠 : Finset (P × P)).Nonempty := by
    rcases htree.connected.nonempty with ⟨p₀⟩
    exact ⟨(p₀, p₀), 𝒣 _⟩
  let f : P × P → ℕ := fun p => if isMin p.1 ∧ isMin p.2 then (hasseGraph P).dist p.1 p.2 else 0
  rcases 𝔖 (𝒠 : Finset (P × P)) hne f with ⟨⟨u, v⟩, _, hsup⟩
  change dMin P = f (u, v) at hsup
  rw [hsup]
  dsimp only [f]
  split_ifs with h
  · exact (dist_even_iff hcard htree hfits u v).mp (iff_of_true h.1 h.2)
  · exact ⟨0, rfl⟩

open Classical in
private lemma dMax_even (hcard : 3 ≤ 𝒧 P)
    (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2) : Even (dMax P) := by
  have hne : (𝒠 : Finset (P × P)).Nonempty := by
    rcases htree.connected.nonempty with ⟨p₀⟩
    exact ⟨(p₀, p₀), 𝒣 _⟩
  let f : P × P → ℕ := fun p => if isMax p.1 ∧ isMax p.2 then (hasseGraph P).dist p.1 p.2 else 0
  rcases 𝔖 (𝒠 : Finset (P × P)) hne f with ⟨⟨u, v⟩, _, hsup⟩
  change dMax P = f (u, v) at hsup
  rw [hsup]
  dsimp only [f]
  split_ifs with h
  · have hu : ¬ isMin u := (isMax_iff_not_isMin hcard htree hfits u).mp h.1
    have hv : ¬ isMin v := (isMax_iff_not_isMin hcard htree hfits v).mp h.2
    exact (dist_even_iff hcard htree hfits u v).mp (iff_of_false hu hv)
  · exact ⟨0, rfl⟩

open Classical in
private lemma dist_le_two_mul_mMin (hcard : 3 ≤ 𝒧 P)
    (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2) {u v : P}
    (hu : isMin u) (hv : isMin v) : (hasseGraph P).dist u v ≤ 2 * mMin P := by
  have hle : (hasseGraph P).dist u v ≤ dMin P := by
    let f : P × P → ℕ := fun p => if isMin p.1 ∧ isMin p.2 then (hasseGraph P).dist p.1 p.2 else 0
    have h1 : f (u, v) ≤ (𝒠 : Finset (P × P)).sup f := 𝔀 (f := f) (𝒣 (u, v))
    change f (u, v) ≤ dMin P at h1
    simpa [f, hu, hv] using h1
  have hev := dMin_even hcard htree hfits
  rcases hev with ⟨k, hk⟩
  unfold mMin
  omega

open Classical in
private lemma dist_le_two_mul_mMax (hcard : 3 ≤ 𝒧 P)
    (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2) {u v : P}
    (hu : isMax u) (hv : isMax v) : (hasseGraph P).dist u v ≤ 2 * mMax P := by
  have hle : (hasseGraph P).dist u v ≤ dMax P := by
    let f : P × P → ℕ := fun p => if isMax p.1 ∧ isMax p.2 then (hasseGraph P).dist p.1 p.2 else 0
    have h1 : f (u, v) ≤ (𝒠 : Finset (P × P)).sup f := 𝔀 (f := f) (𝒣 (u, v))
    change f (u, v) ≤ dMax P at h1
    simpa [f, hu, hv] using h1
  have hev := dMax_even hcard htree hfits
  rcases hev with ⟨k, hk⟩
  unfold mMax
  omega

private lemma dist_le_two_mul_halfDiam (hcard : 3 ≤ 𝒧 P)
    (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2) {u v : P}
    (hsame : isMin u ↔ isMin v) : (hasseGraph P).dist u v ≤ 2 * halfDiam P := by
  unfold halfDiam
  by_cases hu : isMin u
  · have hv : isMin v := hsame.mp hu
    have := dist_le_two_mul_mMin hcard htree hfits hu hv
    omega
  · have hv : ¬ isMin v := fun h => hu (hsame.mpr h)
    have hu' : isMax u := (isMax_iff_not_isMin hcard htree hfits u).mpr hu
    have hv' : isMax v := (isMax_iff_not_isMin hcard htree hfits v).mpr hv
    have := dist_le_two_mul_mMax hcard htree hfits hu' hv'
    omega

open Classical in
private lemma exists_min_pair_dist_eq (hcard : 3 ≤ 𝒧 P)
    (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2) :
    ∃ x₀ x₁ : P, isMin x₀ ∧ isMin x₁ ∧ (hasseGraph P).dist x₀ x₁ = 2 * mMin P := by
  have hne : (𝒠 : Finset (P × P)).Nonempty := by
    rcases htree.connected.nonempty with ⟨p₀⟩
    exact ⟨(p₀, p₀), 𝒣 _⟩
  have h2m : dMin P = 2 * mMin P := by
    rcases dMin_even hcard htree hfits with ⟨k, hk⟩
    unfold mMin; omega
  let f : P × P → ℕ := fun p => if isMin p.1 ∧ isMin p.2 then (hasseGraph P).dist p.1 p.2 else 0
  rcases 𝔖 (𝒠 : Finset (P × P)) hne f with ⟨⟨u, v⟩, _, hsup⟩
  change dMin P = f (u, v) at hsup
  dsimp only [f] at hsup
  split_ifs at hsup with h
  · exact ⟨u, v, h.1, h.2, by omega⟩
  · rcases exists_isMin hcard htree hfits with ⟨x₀, hx₀⟩
    exact ⟨x₀, x₀, hx₀, hx₀, by simp; omega⟩

private lemma walk_getVert_append_left {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) {i : ℕ} (hi : i ≤ p.length) :
    (p.append q).getVert i = p.getVert i := by
  induction p generalizing i with
  | nil =>
    have hi0 : i = 0 := by simpa using hi
    subst hi0; simp
  | cons hadj p' ih =>
    rcases i with _ | i'
    · simp
    · simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.getVert_cons_succ]
      exact ih q (by simpa using hi)

private lemma walk_length_toPath_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (w : G.Walk u v) : w.toPath.1.length ≤ w.length := by
  have hsub := SimpleGraph.Walk.support_toPath_subset_support w
  have hnd := (SimpleGraph.Walk.isPath_def _).mp w.toPath.2
  have hlen : w.toPath.1.support.length ≤ w.support.length := by
    have h2 : w.toPath.1.support.toFinset ⊆ w.support.toFinset := by
      intro x hx
      rw [𝓃] at hx ⊢
      exact hsub hx
    calc w.toPath.1.support.length
        = w.toPath.1.support.toFinset.card := (ġ hnd).symm
      _ ≤ w.support.toFinset.card := 𝒤 h2
      _ ≤ w.support.length := 𝕘 _
  rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support] at hlen
  omega

private lemma walk_getVert_one_mem_tail {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hw : w.length ≠ 0) : w.getVert 1 ∈ w.support.tail := by
  cases w with
  | nil => simp at hw
  | cons hadj w' =>
    simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero,
      SimpleGraph.Walk.support_cons, Ĥ]
    exact SimpleGraph.Walk.start_mem_support w'

private lemma graph_dist_triangle {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (u v w : V) : G.dist u w ≤ G.dist u v + G.dist v w := by
  rcases hconn.exists_walk_length_eq_dist u v with ⟨p₁, hp₁⟩
  rcases hconn.exists_walk_length_eq_dist v w with ⟨p₂, hp₂⟩
  calc G.dist u w ≤ (p₁.append p₂).length := SimpleGraph.dist_le (p₁.append p₂)
    _ = p₁.length + p₂.length := SimpleGraph.Walk.length_append p₁ p₂
    _ = G.dist u v + G.dist v w := by rw [hp₁, hp₂]

/-- In a tree, concatenating two paths meeting at `z` whose incident edges at `z` are distinct
    produces a path (no repeated vertices). -/
private lemma tree_append_isPath_of_ne_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {y z x : V}
    (p : G.Path y z) (r : G.Path z x)
    (hne : ∀ (_ : p.1.length ≠ 0) (_ : r.1.length ≠ 0),
      p.1.reverse.getVert 1 ≠ r.1.getVert 1) :
    (p.1.append r.1).IsPath := by
  rcases p with ⟨pw, hpw⟩
  rcases r with ⟨rw_, hrw⟩
  cases pw with
  | nil => simp [hrw]
  | cons hadj_p p' =>
    cases rw_ with
    | nil => simp [hpw]
    | cons hadj_r r' =>
      set p1 := SimpleGraph.Walk.cons hadj_p p'
      set r1 := SimpleGraph.Walk.cons hadj_r r'
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      have hp_nd : p1.support.Nodup := (SimpleGraph.Walk.isPath_def _).mp hpw
      have hr_nd : r1.support.Nodup := (SimpleGraph.Walk.isPath_def _).mp hrw
      have hr_tail_nd : r1.support.tail.Nodup := hr_nd.tail
      rw [𝕭]
      refine ⟨hp_nd, hr_tail_nd, ?_⟩
      intro a ha_p b hb_r hab
      subst hab
      have ha_r : a ∈ r1.support := ĭ hb_r
      have haz : a ≠ z := by
        intro heq; subst heq
        have hhead : r1.support = a :: r1.support.tail := rfl
        rw [hhead, ī] at hr_nd
        exact hr_nd.1 hb_r
      have ha_prev : a ∈ p1.reverse.support := by
        rw [SimpleGraph.Walk.support_reverse]; exact 𝔘.mpr ha_p
      let q₁ : G.Path z a := ⟨p1.reverse.takeUntil a ha_prev,
        (hpw.reverse).takeUntil ha_prev⟩
      let q₂ : G.Path z a := ⟨r1.takeUntil a ha_r, hrw.takeUntil ha_r⟩
      have hqeq : q₁.1 = q₂.1 :=
        congrArg Subtype.val ((hacyc.subsingleton_path z a).elim q₁ q₂)
      have hq1_ne : q₁.1.length ≠ 0 := by
        intro h0
        exact haz (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
      have hq2_ne : q₂.1.length ≠ 0 := by
        rw [← hqeq]; exact hq1_ne
      have h1 : q₁.1.getVert 1 = p1.reverse.getVert 1 := by
        have hcat := SimpleGraph.Walk.take_spec p1.reverse ha_prev
        have hle : 1 ≤ q₁.1.length := 𝓺 hq1_ne
        have hget := walk_getVert_append_left q₁.1 (p1.reverse.dropUntil a ha_prev) hle
        rw [hcat] at hget
        exact hget.symm
      have h2 : q₂.1.getVert 1 = r1.getVert 1 := by
        have hcat := SimpleGraph.Walk.take_spec r1 ha_r
        have hle : 1 ≤ q₂.1.length := 𝓺 hq2_ne
        have hget := walk_getVert_append_left q₂.1 (r1.dropUntil a ha_r) hle
        rw [hcat] at hget
        exact hget.symm
      have hp_len : p1.length ≠ 0 := by simp [p1]
      have hr_len : r1.length ≠ 0 := by simp [r1]
      exact hne hp_len hr_len (by rw [← h1, hqeq, h2])

private lemma tree_path_length_eq_dist {V : Type*} {G : SimpleGraph V}
    (htree : G.IsTree) {u v : V} (p : G.Path u v) : p.1.length = G.dist u v := by
  classical
  rcases htree.connected.exists_walk_length_eq_dist u v with ⟨w, hw⟩
  let q : G.Path u v := ⟨w.toPath.1, w.toPath.2⟩
  have hpeq : p = q := (htree.isAcyclic.subsingleton_path u v).elim p q
  have hle1 : p.1.length ≤ G.dist u v := by
    rw [hpeq, ← hw]
    exact walk_length_toPath_le w
  have hle2 : G.dist u v ≤ p.1.length := SimpleGraph.dist_le p.1
  omega

/-- Midpoint eccentricity bound in a height-2 tree with `mMin = m ≥ mMax`:
    for any minimal `x₀, x₁` at distance `2m` and midpoint `z` on the unique path `x₀ — x₁`,
    every minimal vertex has distance `≤ m` from `z`, and every vertex has distance `≤ m + 1`. -/
private lemma dist_midpoint_le_of_isMin (hcard : 3 ≤ 𝒧 P)
    (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2)
    {x₀ x₁ : P} (hx₀ : isMin x₀) (hx₁ : isMin x₁)
    (q : (hasseGraph P).Path x₀ x₁) (hqlen : q.1.length = 2 * mMin P) (hm : 1 ≤ mMin P)
    {y : P} (hy : isMin y) :
    (hasseGraph P).dist y (q.1.getVert (mMin P)) ≤ mMin P := by
  classical
  set m := mMin P
  set z := q.1.getVert m
  have hnd : q.1.support.Nodup := (SimpleGraph.Walk.isPath_def _).mp q.2
  have hz_mem : z ∈ q.1.support := SimpleGraph.Walk.getVert_mem_support q.1 m
  let r₀ : (hasseGraph P).Path z x₀ := ⟨(q.1.takeUntil z hz_mem).reverse, (q.2.takeUntil hz_mem).reverse⟩
  let r₁ : (hasseGraph P).Path z x₁ := ⟨q.1.dropUntil z hz_mem, q.2.dropUntil hz_mem⟩
  have hcat : (q.1.takeUntil z hz_mem).append (q.1.dropUntil z hz_mem) = q.1 :=
    SimpleGraph.Walk.take_spec q.1 hz_mem
  have hlen_left : (q.1.takeUntil z hz_mem).length = m := by
    have hget : q.1.getVert (q.1.takeUntil z hz_mem).length = z := by
      have h1 := walk_getVert_append_left (q.1.takeUntil z hz_mem)
        (q.1.dropUntil z hz_mem) (le_refl _)
      rw [hcat] at h1
      simpa [SimpleGraph.Walk.getVert_length] using h1
    have hle_t : (q.1.takeUntil z hz_mem).length ≤ q.1.length := by
      have := congrArg SimpleGraph.Walk.length hcat
      rw [SimpleGraph.Walk.length_append] at this; omega
    have hidx1 : (q.1.takeUntil z hz_mem).length < q.1.support.length := by
      rw [SimpleGraph.Walk.length_support]; omega
    have hidx2 : m < q.1.support.length := by
      rw [SimpleGraph.Walk.length_support]; omega
    have heq_get : q.1.support[(q.1.takeUntil z hz_mem).length]'hidx1 = q.1.support[m]'hidx2 := by
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem q.1 hle_t,
          ← SimpleGraph.Walk.getVert_eq_support_getElem q.1 (by omega)]
      exact hget
    exact (𝔅 hnd).mp heq_get
  have hlen_r0 : r₀.1.length = m := by simp [r₀, hlen_left]
  have hlen_r1 : r₁.1.length = m := by
    have := congrArg SimpleGraph.Walk.length hcat
    rw [SimpleGraph.Walk.length_append, hlen_left, hqlen] at this
    dsimp [r₁]; omega
  have hdir_ne : r₀.1.getVert 1 ≠ r₁.1.getVert 1 := by
    intro heq
    have h0_mem : r₀.1.getVert 1 ∈ (q.1.takeUntil z hz_mem).support := by
      have hm1 : r₀.1.getVert 1 ∈ r₀.1.support := SimpleGraph.Walk.getVert_mem_support _ 1
      dsimp [r₀] at hm1
      rw [SimpleGraph.Walk.support_reverse, 𝔘] at hm1
      exact hm1
    have h1_mem : r₁.1.getVert 1 ∈ r₁.1.support.tail :=
      walk_getVert_one_mem_tail r₁.1 (by omega)
    rw [← heq] at h1_mem
    have hnd_app : ((q.1.takeUntil z hz_mem).support ++ r₁.1.support.tail).Nodup := by
      rw [← SimpleGraph.Walk.support_append, hcat]; exact hnd
    rw [𝕭] at hnd_app
    exact hnd_app.2.2 _ h0_mem _ h1_mem rfl
  rcases htree.connected.exists_walk_length_eq_dist y z with ⟨wy, hwy⟩
  let py : (hasseGraph P).Path y z := ⟨wy.toPath.1, wy.toPath.2⟩
  have hpy_len : py.1.length = (hasseGraph P).dist y z := tree_path_length_eq_dist htree py
  by_cases h0 : py.1.length = 0
  · omega
  · by_cases hstep : py.1.reverse.getVert 1 = r₀.1.getVert 1
    · have hne1 : ∀ (_ : py.1.length ≠ 0) (_ : r₁.1.length ≠ 0),
          py.1.reverse.getVert 1 ≠ r₁.1.getVert 1 := fun _ _ h => hdir_ne (hstep.symm.trans h)
      let p_full : (hasseGraph P).Path y x₁ :=
        ⟨py.1.append r₁.1, tree_append_isPath_of_ne_adj htree.isAcyclic py r₁ hne1⟩
      have hlen_full := tree_path_length_eq_dist htree p_full
      have hdist_le := dist_le_two_mul_mMin hcard htree hfits hy hx₁
      have hsum : p_full.1.length = py.1.length + r₁.1.length := SimpleGraph.Walk.length_append _ _
      omega
    · have hne0 : ∀ (_ : py.1.length ≠ 0) (_ : r₀.1.length ≠ 0),
          py.1.reverse.getVert 1 ≠ r₀.1.getVert 1 := fun _ _ h => hstep h
      let p_full : (hasseGraph P).Path y x₀ :=
        ⟨py.1.append r₀.1, tree_append_isPath_of_ne_adj htree.isAcyclic py r₀ hne0⟩
      have hlen_full := tree_path_length_eq_dist htree p_full
      have hdist_le := dist_le_two_mul_mMin hcard htree hfits hy hx₀
      have hsum : p_full.1.length = py.1.length + r₀.1.length := SimpleGraph.Walk.length_append _ _
      omega

private lemma dist_midpoint_le_add_one (hcard : 3 ≤ 𝒧 P)
    (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2)
    {x₀ x₁ : P} (hx₀ : isMin x₀) (hx₁ : isMin x₁)
    (q : (hasseGraph P).Path x₀ x₁) (hqlen : q.1.length = 2 * mMin P) (hm : 1 ≤ mMin P)
    (y : P) :
    (hasseGraph P).dist y (q.1.getVert (mMin P)) ≤ mMin P + 1 := by
  by_cases hy : isMin y
  · have := dist_midpoint_le_of_isMin hcard htree hfits hx₀ hx₁ q hqlen hm hy
    omega
  · unfold isMin at hy
    push Not at hy
    rcases hy with ⟨y', hy'⟩
    have ⟨hy'min, _, hadj⟩ := (lt_iff_hasseAdj hfits y' y).mp hy'
    have h1 := dist_midpoint_le_of_isMin hcard htree hfits hx₀ hx₁ q hqlen hm hy'min
    have htri := graph_dist_triangle htree.connected y y' (q.1.getVert (mMin P))
    have hstep : (hasseGraph P).dist y y' ≤ 1 := by
      have : (hasseGraph P).Adj y y' := hadj.symm
      exact SimpleGraph.dist_le (SimpleGraph.Walk.cons this SimpleGraph.Walk.nil)
    omega

end Height2Tree

/-! ### Module 2: Upper Bound `a ≤ m` via Polynomial `mod X^{m+1}` Coloring -/

section UpperBound

private noncomputable def setPoly {n p : ℕ} (A : Finset (Fin n)) : Polynomial (ZMod p) :=
  ∏ i ∈ A, (1 + 𝓨 (((i.val + 1 : ℕ) : ZMod p)) * 𝓉)

private lemma setPoly_coeff_zero {n p : ℕ} (A : Finset (Fin n)) :
    (setPoly (p := p) A).coeff 0 = 1 := by
  classical
  induction A using 𝔤 with
  | empty => simp [setPoly]
  | insert a s ha ih =>
    rw [setPoly, 𝔐 ha, 𝖃]
    change (1 + 𝓨 (((a.val + 1 : ℕ) : ZMod p)) * 𝓉).coeff 0 *
      (setPoly (p := p) s).coeff 0 = 1
    simp [ih]

private lemma setPoly_natDegree_le {n p : ℕ} (A : Finset (Fin n)) :
    (setPoly (p := p) A).natDegree ≤ A.card := by
  classical
  induction A using 𝔤 with
  | empty => simp [setPoly]
  | insert a s ha ih =>
    rw [setPoly, 𝔐 ha, 𝔇 ha]
    have hdeg1 : (1 + 𝓨 (((a.val + 1 : ℕ) : ZMod p)) * 𝓉).natDegree ≤ 1 := by
      calc (1 + 𝓨 (((a.val + 1 : ℕ) : ZMod p)) * 𝓉).natDegree
          ≤ max (1 : Polynomial (ZMod p)).natDegree
              (𝓨 (((a.val + 1 : ℕ) : ZMod p)) * 𝓉).natDegree := 𝖀 _ _
        _ ≤ max 0 ((𝓨 (((a.val + 1 : ℕ) : ZMod p))).natDegree +
              (𝓉 : Polynomial (ZMod p)).natDegree) := by
            gcongr
            · simp
            · exact 𝔸
        _ ≤ 1 := by
            have hX : (𝓉 : Polynomial (ZMod p)).natDegree ≤ 1 := 𝖁
            have hC : (𝓨 (((a.val + 1 : ℕ) : ZMod p))).natDegree = 0 := 𝖂 _
            omega
    calc ((1 + 𝓨 (((a.val + 1 : ℕ) : ZMod p)) * 𝓉) *
            setPoly (p := p) s).natDegree
        ≤ (1 + 𝓨 (((a.val + 1 : ℕ) : ZMod p)) * 𝓉).natDegree +
            (setPoly (p := p) s).natDegree := 𝔸
      _ ≤ 1 + s.card := 𝔪 hdeg1 ih
      _ = s.card + 1 := 𝕼 _ _

private lemma setPoly_eval {n p : ℕ} (A : Finset (Fin n)) (r : ZMod p) :
    (setPoly (p := p) A).eval r = ∏ i ∈ A, (1 + ((i.val + 1 : ℕ) : ZMod p) * r) := by
  classical
  induction A using 𝔤 with
  | empty => simp [setPoly]
  | insert a s ha ih =>
    rw [setPoly, 𝔐 ha, 𝔐 ha, 𝖄]
    change (1 + 𝓨 (((a.val + 1 : ℕ) : ZMod p)) * 𝓉).eval r *
      (setPoly (p := p) s).eval r = _
    simp [ih]

private noncomputable def polyColor {n p m : ℕ} (A : Finset (Fin n)) : Fin m → ZMod p :=
  fun k => (setPoly (p := p) A).coeff (k.val + 1)

private lemma polyColor_inj_of_sdiff_le {n p m : ℕ} [Fact p.Prime] (hnp : n < p)
    {A B : Finset (Fin n)} (hcard : A.card = B.card) (hsd : (A \ B).card ≤ m)
    (heq : polyColor (p := p) (m := m) A = polyColor (p := p) (m := m) B) : A = B := by
  classical
  have hcoeff : ∀ d < m + 1, (setPoly (p := p) A - setPoly (p := p) B).coeff d = 0 := by
    intro d hd
    rw [𝖅]
    rcases d with _ | d'
    · rw [setPoly_coeff_zero, setPoly_coeff_zero, sub_self]
    · have hfun := congrFun heq ⟨d', by omega⟩
      dsimp [polyColor] at hfun
      rw [hfun, sub_self]
  have hdvd : 𝓉 ^ (m + 1) ∣ setPoly (p := p) A - setPoly (p := p) B :=
    𝕁.mpr hcoeff
  have hA : setPoly (p := p) A = setPoly (p := p) (A ∩ B) * setPoly (p := p) (A \ B) := by
    unfold setPoly
    have hdisj : Disjoint (A ∩ B) (A \ B) :=
      𝒦.mpr fun x h1 h2 => (𝒞.mp h2).2 (𝕬.mp h1).2
    have hun : (A ∩ B) ∪ (A \ B) = A := by ext x; simp; tauto
    rw [← 𝔶 hdisj, hun]
  have hB : setPoly (p := p) B = setPoly (p := p) (A ∩ B) * setPoly (p := p) (B \ A) := by
    unfold setPoly
    have hdisj : Disjoint (A ∩ B) (B \ A) :=
      𝒦.mpr fun x h1 h2 => (𝒞.mp h2).2 (𝕬.mp h1).1
    have hun : (A ∩ B) ∪ (B \ A) = B := by ext x; simp; tauto
    rw [← 𝔶 hdisj, hun]
  set G := setPoly (p := p) (A ∩ B)
  set P₁ := setPoly (p := p) (A \ B)
  set Q₁ := setPoly (p := p) (B \ A)
  have hdvd2 : 𝓉 ^ (m + 1) ∣ G * (P₁ - Q₁) := by
    simpa [hA, hB, mul_sub] using hdvd
  have hcop : IsCoprime G (𝓉 : Polynomial (ZMod p)) := by
    refine ⟨1, -G.divX, ?_⟩
    have hdiv := 𝖇 G
    rw [setPoly_coeff_zero, map_one] at hdiv
    linear_combination -hdiv
  have hcop_pow : IsCoprime (𝓉 ^ (m + 1) : Polynomial (ZMod p)) G :=
    (hcop.pow_right (n := m + 1)).symm
  have hdvd_diff : 𝓉 ^ (m + 1) ∣ P₁ - Q₁ :=
    hcop_pow.dvd_of_dvd_mul_left hdvd2
  have hcard_BA : (B \ A).card = (A \ B).card := by
    have h1 := 𝒼 A B
    have h2 := 𝒼 B A
    rw [𝔓] at h2
    omega
  have hdegP : P₁.natDegree ≤ m := (setPoly_natDegree_le (A \ B)).trans hsd
  have hdegQ : Q₁.natDegree ≤ m := (setPoly_natDegree_le (B \ A)).trans (by omega)
  have hdeg_diff : (P₁ - Q₁).natDegree ≤ m :=
    (𝕿 P₁ Q₁).trans (max_le hdegP hdegQ)
  have hPQ : P₁ = Q₁ := by
    apply sub_eq_zero.mp
    ext d
    by_cases hd : d < m + 1
    · exact 𝕁.mp hdvd_diff d hd
    · exact 𝖆 (by omega)
  by_contra hne
  have hsdiff_ne : (A \ B).Nonempty := by
    by_contra hemp
    rw [𝓓, 𝓂] at hemp
    exact hne (𝔾 hemp (le_of_eq hcard.symm))
  rcases hsdiff_ne with ⟨a₀, ha₀⟩
  set u : ZMod p := ((a₀.val + 1 : ℕ) : ZMod p)
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hdvd_p : p ∣ (a₀.val + 1) := (ZMod.natCast_eq_zero_iff (a₀.val + 1) p).mp hu0
    have hlt : a₀.val + 1 < p := by have := a₀.isLt; omega
    exact absurd (Nat.le_of_dvd (by omega) hdvd_p) (by omega)
  have hevP : P₁.eval (-u⁻¹) = 0 := by
    rw [setPoly_eval]
    refine ā ha₀ ?_
    change 1 + u * (-u⁻¹) = 0
    rw [mul_neg, mul_inv_cancel₀ hu_ne, add_neg_cancel]
  have hevQ : Q₁.eval (-u⁻¹) = 0 := by rw [← hPQ]; exact hevP
  rw [setPoly_eval, Ā] at hevQ
  rcases hevQ with ⟨b₀, hb₀, hb0_eq⟩
  have hcast_eq : ((b₀.val + 1 : ℕ) : ZMod p) = ((a₀.val + 1 : ℕ) : ZMod p) := by
    have h1 : ((b₀.val + 1 : ℕ) : ZMod p) * u⁻¹ = 1 := by
      have : 1 + -(((b₀.val + 1 : ℕ) : ZMod p) * u⁻¹) = 0 := by
        simpa [mul_neg] using hb0_eq
      linear_combination -this
    calc ((b₀.val + 1 : ℕ) : ZMod p)
        = ((b₀.val + 1 : ℕ) : ZMod p) * u⁻¹ * u := by
            rw [mul_assoc, inv_mul_cancel₀ hu_ne, mul_one]
      _ = 1 * u := by rw [h1]
      _ = ((a₀.val + 1 : ℕ) : ZMod p) := one_mul u
  have hval_eq : (b₀.val + 1) % p = (a₀.val + 1) % p := by
    have := congrArg ZMod.val hcast_eq
    rwa [ZMod.val_natCast, ZMod.val_natCast] at this
  rw [𝕲 (by have := b₀.isLt; omega), 𝕲 (by have := a₀.isLt; omega)] at hval_eq
  have hab : b₀ = a₀ := Fin.ext (by omega)
  rw [hab] at hb₀
  exact (𝒞.mp hb₀).2 (𝒞.mp ha₀).1

private lemma symmDiff_card_triangle {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (symmDiff A C).card ≤ (symmDiff A B).card + (symmDiff B C).card := by
  have hsub : symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := by
    intro x hx
    simp only [𝒷, 𝒽] at hx ⊢
    tauto
  exact (𝒤 hsub).trans (𝓛 _ _)

private lemma exponent_le_halfDiam {P : Type} [Fintype P] [PartialOrder P] {a : ℕ}
    (hcard : 3 ≤ 𝒧 P)
    (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2)
    (hwme : WeakMiddleExponent P 2 a) : a ≤ halfDiam P := by
  classical
  rcases hwme with ⟨d, _, N₀, hd, _, _, hN₀, hbound⟩
  set m := halfDiam P
  by_contra hlt
  have ham : m + 1 ≤ a := by omega
  let n : ℕ := max (max N₀ 2) (𝓪 ((2 * (4 : ℝ) ^ m) / d) + 2)
  have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hn2 : 2 ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hlow := (hbound n hnN₀).1
  rcases Nat.exists_prime_lt_and_le_two_mul (n + 1) (by omega) with ⟨p, hp, hnp1, hp2⟩
  have : Fact p.Prime := ⟨hp⟩
  have hnp : n < p := by omega
  let eqv := 𝖈 (Bool × (Fin m → ZMod p))
  let q : ℕ := 𝒧 (Bool × (Fin m → ZMod p))
  let c : ↥(middleLayers n 2) → Fin q := fun S =>
    eqv (decide (S.val.card = (n - 2) / 2 + 1), polyColor (p := p) (m := m) S.val)
  have hrain : IsRainbowColoring P (middleLayers n 2) false c := by
    intro f hmono _ x y hceq
    have hpair : (decide ((f x).val.card = (n - 2) / 2 + 1), polyColor (p := p) (m := m) (f x).val) =
        (decide ((f y).val.card = (n - 2) / 2 + 1), polyColor (p := p) (m := m) (f y).val) :=
      eqv.injective hceq
    have hbool : decide ((f x).val.card = (n - 2) / 2 + 1) =
        decide ((f y).val.card = (n - 2) / 2 + 1) := congrArg Prod.fst hpair
    have hpoly : polyColor (p := p) (m := m) (f x).val =
        polyColor (p := p) (m := m) (f y).val := congrArg Prod.snd hpair
    have hlayer : ∀ u : P, (isMin u → (f u).val.card = (n - 2) / 2 + 1) ∧
        (isMax u → (f u).val.card = (n - 2) / 2 + 2) := by
      intro u
      have hu_mem := (𝒜.mp (f u).property).2
      rcases hu_mem with ⟨iu, hiu⟩
      constructor
      · intro hmin
        have hnm : ¬ isMax u := (isMin_iff_not_isMax hcard htree hfits u).mp hmin
        unfold isMax at hnm; push Not at hnm
        rcases hnm with ⟨v, huv⟩
        rcases (𝒜.mp (f v).property).2 with ⟨iv, hiv⟩
        have hsub : (f u).val ⊆ (f v).val := hmono (le_of_lt huv)
        have hne_val : (f u).val ≠ (f v).val := fun h =>
          (ne_of_lt huv) (f.injective (Subtype.ext h))
        have hssub : (f u).val ⊂ (f v).val := ssubset_iff_subset_ne.mpr ⟨hsub, hne_val⟩
        have hclt : (f u).val.card < (f v).val.card := 𝔋 hssub
        have hiu_lt : iu.val = 0 ∨ iu.val = 1 := by omega
        have hiv_lt : iv.val = 0 ∨ iv.val = 1 := by omega
        omega
      · intro hmax
        have hnm : ¬ isMin u := (isMax_iff_not_isMin hcard htree hfits u).mp hmax
        unfold isMin at hnm; push Not at hnm
        rcases hnm with ⟨v, hvu⟩
        rcases (𝒜.mp (f v).property).2 with ⟨iv, hiv⟩
        have hsub : (f v).val ⊆ (f u).val := hmono (le_of_lt hvu)
        have hne_val : (f v).val ≠ (f u).val := fun h =>
          (ne_of_lt hvu) (f.injective (Subtype.ext h))
        have hssub : (f v).val ⊂ (f u).val := ssubset_iff_subset_ne.mpr ⟨hsub, hne_val⟩
        have hclt : (f v).val.card < (f u).val.card := 𝔋 hssub
        have hiu_lt : iu.val = 0 ∨ iu.val = 1 := by omega
        have hiv_lt : iv.val = 0 ∨ iv.val = 1 := by omega
        omega
    have hcard_eq : (f x).val.card = (f y).val.card := by
      rcases (𝒜.mp (f x).property).2 with ⟨ix, hix⟩
      rcases (𝒜.mp (f y).property).2 with ⟨iy, hiy⟩
      have hix_lt : ix.val = 0 ∨ ix.val = 1 := by omega
      have hiy_lt : iy.val = 0 ∨ iy.val = 1 := by omega
      by_cases hx1 : (f x).val.card = (n - 2) / 2 + 1
      · have hy1 : (f y).val.card = (n - 2) / 2 + 1 := by
          have : decide ((f y).val.card = (n - 2) / 2 + 1) = true := by
            rw [← hbool, decide_eq_true_iff]; exact hx1
          exact decide_eq_true_iff.mp this
        omega
      · have hy1 : (f y).val.card ≠ (n - 2) / 2 + 1 := by
          intro h
          have : decide ((f x).val.card = (n - 2) / 2 + 1) = true := by
            rw [hbool, decide_eq_true_iff]; exact h
          exact hx1 (decide_eq_true_iff.mp this)
        omega
    have hsame : isMin x ↔ isMin y := by
      constructor
      · intro hx
        by_contra hy
        have hmax_y := (isMax_iff_not_isMin hcard htree hfits y).mpr hy
        have h1 := (hlayer x).1 hx
        have h2 := (hlayer y).2 hmax_y
        omega
      · intro hy
        by_contra hx
        have hmax_x := (isMax_iff_not_isMin hcard htree hfits x).mpr hx
        have h1 := (hlayer x).2 hmax_x
        have h2 := (hlayer y).1 hy
        omega
    have hadj_sd : ∀ {u v : P}, (hasseGraph P).Adj u v →
        (symmDiff (f u).val (f v).val).card = 1 := by
      intro u v hadj
      rcases hadj with hcov | hcov
      · have ⟨hu, hv, _⟩ := (lt_iff_hasseAdj hfits u v).mp hcov.lt
        have hsub : (f u).val ⊆ (f v).val := hmono (le_of_lt hcov.lt)
        have hcu := (hlayer u).1 hu
        have hcv := (hlayer v).2 hv
        have hsd_eq : symmDiff (f u).val (f v).val = (f v).val \ (f u).val := by
          ext a; simp only [𝒷, 𝒞]
          exact ⟨fun h => h.elim (fun h1 => absurd (hsub h1.1) h1.2) id, Or.inr⟩
        rw [hsd_eq, 𝒪 hsub]
        omega
      · have ⟨hv, hu, _⟩ := (lt_iff_hasseAdj hfits v u).mp hcov.lt
        have hsub : (f v).val ⊆ (f u).val := hmono (le_of_lt hcov.lt)
        have hcu := (hlayer u).2 hu
        have hcv := (hlayer v).1 hv
        have hsd_eq : symmDiff (f u).val (f v).val = (f u).val \ (f v).val := by
          ext a; simp only [𝒷, 𝒞]
          exact ⟨fun h => h.elim id (fun h1 => absurd (hsub h1.1) h1.2), Or.inl⟩
        rw [hsd_eq, 𝒪 hsub]
        omega
    have hwalk_sd : ∀ {u v : P} (w : (hasseGraph P).Walk u v),
        (symmDiff (f u).val (f v).val).card ≤ w.length := by
      intro u v w
      induction w with
      | nil => simp
      | cons hadj w' ih =>
        calc (symmDiff (f _).val (f _).val).card
            ≤ (symmDiff (f _).val (f _).val).card + (symmDiff (f _).val (f _).val).card :=
              symmDiff_card_triangle _ _ _
          _ ≤ 1 + w'.length := by rw [hadj_sd hadj]; exact 𝔴 ih 1
          _ = w'.length + 1 := 𝕼 _ _
    rcases htree.connected.exists_walk_length_eq_dist x y with ⟨w, hw⟩
    have hsd_le : (symmDiff (f x).val (f y).val).card ≤ 2 * m := by
      calc (symmDiff (f x).val (f y).val).card
          ≤ w.length := hwalk_sd w
        _ = (hasseGraph P).dist x y := hw
        _ ≤ 2 * m := dist_le_two_mul_halfDiam hcard htree hfits hsame
    have hsdiff_le : ((f x).val \ (f y).val).card ≤ m := by
      have hdisj : Disjoint ((f x).val \ (f y).val) ((f y).val \ (f x).val) :=
        𝒦.mpr fun a h1 h2 => (𝒞.mp h1).2 (𝒞.mp h2).1
      have h1 : (symmDiff (f x).val (f y).val).card =
          ((f x).val \ (f y).val).card + ((f y).val \ (f x).val).card := by
        rw [symmDiff_def, 𝖏, 𝓠 hdisj]
      have h2 : ((f y).val \ (f x).val).card = ((f x).val \ (f y).val).card := by
        have ha := 𝒼 (f x).val (f y).val
        have hb := 𝒼 (f y).val (f x).val
        rw [𝔓] at hb
        omega
      omega
    exact f.injective (Subtype.ext (polyColor_inj_of_sdiff_le hnp hcard_eq hsdiff_le hpoly))
  have hq_ge : d * (n : ℝ) ^ a ≤ (q : ℝ) := hlow q c hrain
  have hq_val : q = 2 * p ^ m := by
    simp [q, ZMod.card]
  have hp4n : (p : ℝ) ≤ 4 * (n : ℝ) := by
    have : p ≤ 4 * n := by omega
    exact_mod_cast this
  have hq_le : (q : ℝ) ≤ 2 * (4 : ℝ) ^ m * (n : ℝ) ^ m := by
    rw [hq_val]
    push_cast
    calc (2 : ℝ) * (p : ℝ) ^ m
        ≤ 2 * (4 * (n : ℝ)) ^ m := by gcongr
      _ = 2 * (4 : ℝ) ^ m * (n : ℝ) ^ m := by rw [mul_pow]; ring
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hpow_le : (n : ℝ) ^ (m + 1) ≤ (n : ℝ) ^ a := pow_le_pow_right₀ hn_ge1 ham
  have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  have hdn : d * (n : ℝ) ^ (m + 1) ≤ 2 * (4 : ℝ) ^ m * (n : ℝ) ^ m :=
    (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hd)).trans (hq_ge.trans hq_le)
  have hdn' : d * (n : ℝ) ≤ 2 * (4 : ℝ) ^ m := by
    have h1 : (d * (n : ℝ)) * (n : ℝ) ^ m ≤ (2 * (4 : ℝ) ^ m) * (n : ℝ) ^ m := by
      simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hdn
    exact le_of_mul_le_mul_right h1 hn_pow_pos
  have hn_big : (2 * (4 : ℝ) ^ m) / d + 1 < (n : ℝ) := by
    have hceil : 𝓪 ((2 * (4 : ℝ) ^ m) / d) + 2 ≤ n := le_max_right _ _
    have hle_ceil : (2 * (4 : ℝ) ^ m) / d ≤ (𝓪 ((2 * (4 : ℝ) ^ m) / d) : ℝ) := 𝔧 _
    have hcast : (𝓪 ((2 * (4 : ℝ) ^ m) / d) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hceil
    linarith
  have hcontra : 2 * (4 : ℝ) ^ m < d * (n : ℝ) := by
    have h1 : (2 * (4 : ℝ) ^ m) / d < (n : ℝ) := by linarith
    exact (div_lt_iff₀ hd).mp h1 |>.trans_eq (mul_comm _ _)
  linarith

end UpperBound

/-! ### Module 3: Dual Reduction, Central Window Tail Bound, and LYM Min-Chain Partition -/

section DualAndLYM

private def dual_hasseGraph_iso (P : Type) [PartialOrder P] :
    hasseGraph P ≃g hasseGraph Pᵒᵈ where
  toEquiv := OrderDual.toDual
  map_rel_iff' := by
    intro a b
    change (OrderDual.toDual a ⋖ OrderDual.toDual b ∨ OrderDual.toDual b ⋖ OrderDual.toDual a) ↔
      (a ⋖ b ∨ b ⋖ a)
    have hcov : ∀ u v : P, OrderDual.toDual u ⋖ OrderDual.toDual v ↔ v ⋖ u := by
      intro u v
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun c hvc hcu => h2 (c := OrderDual.toDual c) hcu hvc⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun c huc hcv => h2 (c := OrderDual.ofDual c) hcv huc⟩
    rw [hcov a b, hcov b a]
    exact or_comm

private lemma iso_dist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) (u v : V) : G.dist u v = H.dist (iso u) (iso v) := by
  have hsymm : ∀ x : V, iso.symm.toHom (iso x) = x := fun x => iso.symm_apply_apply x
  by_cases hconn : G.Reachable u v
  · apply le_antisymm
    · have hconn' : H.Reachable (iso u) (iso v) := by
        rcases hconn with ⟨w⟩
        exact ⟨w.map iso.toHom⟩
      rcases hconn'.exists_walk_length_eq_dist with ⟨w, hw⟩
      let w' : G.Walk u v := (w.map iso.symm.toHom).copy (hsymm u) (hsymm v)
      have hle : G.dist u v ≤ w'.length := SimpleGraph.dist_le w'
      have hlen : w'.length = w.length := by
        simp [w', SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
      omega
    · rcases hconn.exists_walk_length_eq_dist with ⟨w, hw⟩
      have hlen : (w.map iso.toHom).length = w.length := SimpleGraph.Walk.length_map _ _
      have hle : H.dist (iso u) (iso v) ≤ (w.map iso.toHom).length := SimpleGraph.dist_le (w.map iso.toHom)
      omega
  · have hconn' : ¬ H.Reachable (iso u) (iso v) := by
      intro ⟨w⟩
      exact hconn ⟨(w.map iso.symm.toHom).copy (hsymm u) (hsymm v)⟩
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hconn,
        SimpleGraph.dist_eq_zero_of_not_reachable hconn']

private lemma dual_fitsInLayers (P : Type) [PartialOrder P] (hfits : FitsInLayers P 2) :
    FitsInLayers Pᵒᵈ 2 := by
  intro f hf
  refine hfits (fun i => OrderDual.ofDual (f (Fin.rev i))) (fun a b hab => ?_)
  have hrev : Fin.rev b < Fin.rev a := Fin.rev_lt_rev.mpr hab
  exact hf hrev

private lemma dual_isMin_iff (P : Type) [PartialOrder P] (x : P) :
    isMin (OrderDual.toDual x) ↔ isMax x := by
  constructor
  · intro h y hy
    exact h (OrderDual.toDual y) hy
  · intro h y hy
    exact h (OrderDual.ofDual y) hy

private lemma dual_isMax_iff (P : Type) [PartialOrder P] (x : P) :
    isMax (OrderDual.toDual x) ↔ isMin x := by
  constructor
  · intro h y hy
    exact h (OrderDual.toDual y) hy
  · intro h y hy
    exact h (OrderDual.ofDual y) hy

open Classical in
private lemma dual_dMin_eq_dMax (P : Type) [Fintype P] [PartialOrder P] :
    dMin Pᵒᵈ = dMax P := by
  let iso := dual_hasseGraph_iso P
  unfold dMin dMax
  apply le_antisymm
  · refine 𝔫 fun p _ => ?_
    split_ifs with h
    · have h1 : isMax (OrderDual.ofDual p.1) := (dual_isMin_iff P _).mp h.1
      have h2 : isMax (OrderDual.ofDual p.2) := (dual_isMin_iff P _).mp h.2
      have hdist : (hasseGraph Pᵒᵈ).dist p.1 p.2 =
          (hasseGraph P).dist (OrderDual.ofDual p.1) (OrderDual.ofDual p.2) := by
        simpa [iso, dual_hasseGraph_iso] using
          (iso_dist_eq iso (OrderDual.ofDual p.1) (OrderDual.ofDual p.2)).symm
      rw [hdist]
      let f : P × P → ℕ := fun q => if isMax q.1 ∧ isMax q.2 then (hasseGraph P).dist q.1 q.2 else 0
      have hle : f (OrderDual.ofDual p.1, OrderDual.ofDual p.2) ≤
          (𝒠 : Finset (P × P)).sup f := 𝔀 (f := f) (𝒣 (OrderDual.ofDual p.1, OrderDual.ofDual p.2))
      simpa [f, h1, h2] using hle
    · exact 𝒯 _
  · refine 𝔫 fun p _ => ?_
    split_ifs with h
    · have h1 : isMin (OrderDual.toDual p.1) := (dual_isMin_iff P _).mpr h.1
      have h2 : isMin (OrderDual.toDual p.2) := (dual_isMin_iff P _).mpr h.2
      have hdist : (hasseGraph P).dist p.1 p.2 =
          (hasseGraph Pᵒᵈ).dist (OrderDual.toDual p.1) (OrderDual.toDual p.2) :=
        iso_dist_eq iso p.1 p.2
      rw [hdist]
      let f : Pᵒᵈ × Pᵒᵈ → ℕ := fun q => if isMin q.1 ∧ isMin q.2 then (hasseGraph Pᵒᵈ).dist q.1 q.2 else 0
      have hle : f (OrderDual.toDual p.1, OrderDual.toDual p.2) ≤
          (𝒠 : Finset (Pᵒᵈ × Pᵒᵈ)).sup f := 𝔀 (f := f) (𝒣 (OrderDual.toDual p.1, OrderDual.toDual p.2))
      simpa [f, h1, h2] using hle
    · exact 𝒯 _

open Classical in
private lemma dual_dMax_eq_dMin (P : Type) [Fintype P] [PartialOrder P] :
    dMax Pᵒᵈ = dMin P := by
  let iso := dual_hasseGraph_iso P
  unfold dMin dMax
  apply le_antisymm
  · refine 𝔫 fun p _ => ?_
    split_ifs with h
    · have h1 : isMin (OrderDual.ofDual p.1) := (dual_isMax_iff P _).mp h.1
      have h2 : isMin (OrderDual.ofDual p.2) := (dual_isMax_iff P _).mp h.2
      have hdist : (hasseGraph Pᵒᵈ).dist p.1 p.2 =
          (hasseGraph P).dist (OrderDual.ofDual p.1) (OrderDual.ofDual p.2) := by
        simpa [iso, dual_hasseGraph_iso] using
          (iso_dist_eq iso (OrderDual.ofDual p.1) (OrderDual.ofDual p.2)).symm
      rw [hdist]
      let f : P × P → ℕ := fun q => if isMin q.1 ∧ isMin q.2 then (hasseGraph P).dist q.1 q.2 else 0
      have hle : f (OrderDual.ofDual p.1, OrderDual.ofDual p.2) ≤
          (𝒠 : Finset (P × P)).sup f := 𝔀 (f := f) (𝒣 (OrderDual.ofDual p.1, OrderDual.ofDual p.2))
      simpa [f, h1, h2] using hle
    · exact 𝒯 _
  · refine 𝔫 fun p _ => ?_
    split_ifs with h
    · have h1 : isMax (OrderDual.toDual p.1) := (dual_isMax_iff P _).mpr h.1
      have h2 : isMax (OrderDual.toDual p.2) := (dual_isMax_iff P _).mpr h.2
      have hdist : (hasseGraph P).dist p.1 p.2 =
          (hasseGraph Pᵒᵈ).dist (OrderDual.toDual p.1) (OrderDual.toDual p.2) :=
        iso_dist_eq iso p.1 p.2
      rw [hdist]
      let f : Pᵒᵈ × Pᵒᵈ → ℕ := fun q => if isMax q.1 ∧ isMax q.2 then (hasseGraph Pᵒᵈ).dist q.1 q.2 else 0
      have hle : f (OrderDual.toDual p.1, OrderDual.toDual p.2) ≤
          (𝒠 : Finset (Pᵒᵈ × Pᵒᵈ)).sup f := 𝔀 (f := f) (𝒣 (OrderDual.toDual p.1, OrderDual.toDual p.2))
      simpa [f, h1, h2] using hle
    · exact 𝒯 _

private lemma rainbow_compl_dual {P : Type} [PartialOrder P] {n q : ℕ}
    {F : Finset (Finset (Fin n))} {c : ↥F → Fin q}
    (hrain : IsRainbowColoring P F true c) :
    let Fc := F.image (fun S => 𝒠 \ S)
    ∃ c' : ↥Fc → Fin q, IsRainbowColoring Pᵒᵈ Fc true c' := by
  classical
  intro Fc
  have hinv : ∀ S : Finset (Fin n), 𝒠 \ (𝒠 \ S) = S := by
    intro S; ext x; simp
  have hmem_orig : ∀ T : ↥Fc, 𝒠 \ T.val ∈ F := by
    intro T
    rcases 𝒡.mp T.property with ⟨S, hSF, hST⟩
    rw [← hST, hinv]
    exact hSF
  refine ⟨fun T => c ⟨𝒠 \ T.val, hmem_orig T⟩, ?_⟩
  intro g hg_mono hg_ref x y hceq
  let f : P ↪ ↥F :=
    ⟨fun u => ⟨𝒠 \ (g (OrderDual.toDual u)).val, hmem_orig _⟩, fun u v huv => by
      have hval : 𝒠 \ (g (OrderDual.toDual u)).val = 𝒠 \ (g (OrderDual.toDual v)).val := congrArg Subtype.val huv
      have h1 : (g (OrderDual.toDual u)).val = (g (OrderDual.toDual v)).val := by
        rw [← hinv (g (OrderDual.toDual u)).val, hval, hinv]
      exact OrderDual.toDual.injective (g.injective (Subtype.ext h1))⟩
  have hf_mono : Monotone (fun u => (f u).val) := by
    intro u v huv
    have hsub : (g (OrderDual.toDual v)).val ⊆ (g (OrderDual.toDual u)).val := hg_mono huv
    exact 𝓊 (𝓀 _) hsub
  have hf_ref : true = true → ∀ u v, (f u).val ⊆ (f v).val → u ≤ v := by
    intro _ u v hsub
    have hsub' : (g (OrderDual.toDual v)).val ⊆ (g (OrderDual.toDual u)).val := by
      intro a ha
      by_contra hna
      have hmem : a ∈ (f u).val := 𝒞.mpr ⟨𝒣 _, hna⟩
      exact (𝒞.mp (hsub hmem)).2 ha
    exact hg_ref rfl (OrderDual.toDual v) (OrderDual.toDual u) hsub'
  have hinj := hrain f hf_mono hf_ref
  have hcf : (c ∘ f) (OrderDual.ofDual x) = (c ∘ f) (OrderDual.ofDual y) := hceq
  have hof := hinj hcf
  exact OrderDual.ofDual.injective hof

/-- Pure-`Nat.sqrt` central window half-width `w(n) ≈ n^{3/4}`. -/
private def w (n : ℕ) : ℕ := 𝒾 (n * 𝒾 n)

private lemma w_sq_le (n : ℕ) : (w n) ^ 2 ≤ n * 𝒾 n := by
  simpa [w, sq] using 𝕞 (n * 𝒾 n)

private lemma w_pow4_le (n : ℕ) : (w n) ^ 4 ≤ n ^ 3 := by
  have h1 : (w n) ^ 2 ≤ n * 𝒾 n := w_sq_le n
  have h2 : (𝒾 n) ^ 2 ≤ n := by simpa [sq] using 𝕞 n
  calc (w n) ^ 4 = ((w n) ^ 2) ^ 2 := by ring
    _ ≤ (n * 𝒾 n) ^ 2 := 𝕧 h1 2
    _ = n ^ 2 * (𝒾 n) ^ 2 := by ring
    _ ≤ n ^ 2 * n := 𝓣 _ h2
    _ = n ^ 3 := by ring

private lemma lt_w_succ_sq (n : ℕ) : n * 𝒾 n < (w n + 1) ^ 2 := by
  simpa [w, sq] using 𝕳 (n * 𝒾 n)

private lemma choose_succ_ratio (n r : ℕ) :
    (𝒝 n (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
      (𝒝 n r : ℝ) * ((n - r : ℕ) : ℝ) := by
  have h := 𝔩 (n := n) (k := r + 1) (s := r) (by omega)
  simp only [𝕈, 𝔛, 𝔈] at h
  exact_mod_cast h

private lemma choose_right_tail_bound {n k : ℕ} (hn : 1 ≤ n) (hk : n / 2 + k ≤ n) :
    (𝒝 n (n / 2 + k) : ℝ) ≤
      (𝒝 n (n / 2) : ℝ) * 𝓌 (-(((k / 2 : ℕ) : ℝ) ^ 2) / (n : ℝ)) := by
  set r := n / 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hprod : (𝒝 n (r + k) : ℝ) =
      (𝒝 n r          : ℝ) *
        ∏ i ∈ 𝒩 k, ((n - (r + i) : ℕ) : ℝ) / ((r + i + 1 : ℕ) : ℝ) := by
    clear hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [𝖜, ← mul_assoc, ← ih]
      have hpos : (0 : ℝ) < ((r + k + 1 : ℕ) : ℝ) := by positivity
      have hstep := choose_succ_ratio n (r + k)
      rw [show r + (k + 1) = (r + k) + 1 by omega]
      rw [← mul_div_assoc, eq_div_iff (ne_of_gt hpos)]
      simpa [mul_assoc, mul_comm, mul_left_comm] using hstep
  rw [hprod]
  gcongr
  have hsplit : 𝒩 k = 𝒩 (k / 2) ∪ 𝓾 (k / 2) k := by
    ext i; simp only [𝒥, 𝒽, 𝕆]; omega
  have hdisj : Disjoint (𝒩 (k / 2)) (𝓾 (k / 2) k) := by
    rw [𝒦]; intro i hi1 hi2
    simp only [𝒥, 𝕆] at hi1 hi2; omega
  rw [hsplit, 𝔶 hdisj]
  have hpart1 : ∏ i ∈ 𝒩 (k / 2),
      ((n - (r + i) : ℕ) : ℝ) / ((r + i + 1 : ℕ) : ℝ) ≤ 1 := by
    refine 𝖟 (fun i _ => by positivity) (fun i _ => ?_)
    rw [div_le_one (by positivity)]
    have hle : n - (r + i) ≤ r + i + 1 := by omega
    exact_mod_cast hle
  have hpart2 : ∏ i ∈ 𝓾 (k / 2) k,
      ((n - (r + i) : ℕ) : ℝ) / ((r + i + 1 : ℕ) : ℝ) ≤ 𝓌 (-(((k / 2 : ℕ) : ℝ) ^ 2) / (n : ℝ)) := by
    have hterm : ∀ i ∈ 𝓾 (k / 2) k,
        ((n - (r + i) : ℕ) : ℝ) / ((r + i + 1 : ℕ) : ℝ) ≤ 𝓌 (-((k / 2 : ℕ) : ℝ) / (n : ℝ)) := by
      intro i hi
      simp only [𝕆] at hi
      have hden_pos : (0 : ℝ) < ((r + i + 1 : ℕ) : ℝ) := by positivity
      have hden_le : ((r + i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show r + i + 1 ≤ n by omega)
      have hnum_le : ((n - (r + i) : ℕ) : ℝ) ≤ ((r + i + 1 : ℕ) : ℝ) - ((k / 2 : ℕ) : ℝ) := by
        have hnat : n - (r + i) + k / 2 ≤ r + i + 1 := by omega
        have hR : ((n - (r + i) : ℕ) : ℝ) + ((k / 2 : ℕ) : ℝ) ≤ ((r + i + 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hdiv : ((n - (r + i) : ℕ) : ℝ) / ((r + i + 1 : ℕ) : ℝ) ≤
          1 - ((k / 2 : ℕ) : ℝ) / (n : ℝ) := by
        calc ((n - (r + i) : ℕ) : ℝ) / ((r + i + 1 : ℕ) : ℝ)
            ≤ (((r + i + 1 : ℕ) : ℝ) - ((k / 2 : ℕ) : ℝ)) / ((r + i + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
          _ = 1 - ((k / 2 : ℕ) : ℝ) / ((r + i + 1 : ℕ) : ℝ) := by
              rw [sub_div, div_self (ne_of_gt hden_pos)]
          _ ≤ 1 - ((k / 2 : ℕ) : ℝ) / (n : ℝ) := by
              have hq : ((k / 2 : ℕ) : ℝ) / (n : ℝ) ≤
                  ((k / 2 : ℕ) : ℝ) / ((r + i + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
              linarith
      calc ((n - (r + i) : ℕ) : ℝ) / ((r + i + 1 : ℕ) : ℝ)
          ≤ 1 - ((k / 2 : ℕ) : ℝ) / (n : ℝ) := hdiv
        _ = -((k / 2 : ℕ) : ℝ) / (n : ℝ) + 1 := by ring
        _ ≤ 𝓌 (-((k / 2        : ℕ) : ℝ) / (n : ℝ)) := Ġ _
    calc ∏ i ∈ 𝓾 (k / 2) k, ((n - (r + i)          : ℕ) : ℝ) / ((r + i + 1 : ℕ) : ℝ)
        ≤ ∏ _i ∈ 𝓾 (k / 2) k, 𝓌 (-((k / 2 : ℕ) : ℝ) / (n : ℝ)) := 𝖞 (fun i _ => by positivity) hterm
      _ = 𝓌 (-((k / 2 : ℕ) : ℝ) / (n : ℝ)) ^ (k - k / 2) := by
          rw [Ă, Nat.card_Ico]
      _ = 𝓌 (((k - k / 2 : ℕ) : ℝ) * (-((k / 2 : ℕ) : ℝ) / (n : ℝ))) := by
          rw [← Ğ]
      _ ≤ 𝓌 (-(((k / 2 : ℕ) : ℝ) ^ 2) / (n : ℝ)) := by
          apply ğ.mpr
          have hge : ((k / 2 : ℕ) : ℝ) ≤ ((k - k / 2 : ℕ) : ℝ) := by exact_mod_cast (show k / 2 ≤ k - k / 2 by omega)
          have hmul : ((k / 2 : ℕ) : ℝ) * (((k / 2 : ℕ) : ℝ) / (n : ℝ)) ≤
              ((k - k / 2 : ℕ) : ℝ) * (((k / 2 : ℕ) : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hge (by positivity)
          have hlhs : ((k - k / 2 : ℕ) : ℝ) * (-((k / 2 : ℕ) : ℝ) / (n : ℝ)) =
              -(((k - k / 2 : ℕ) : ℝ) * (((k / 2 : ℕ) : ℝ) / (n : ℝ))) := by ring
          have hrhs : -(((k / 2 : ℕ) : ℝ) ^ 2) / (n : ℝ) =
              -(((k / 2 : ℕ) : ℝ) * (((k / 2 : ℕ) : ℝ) / (n : ℝ))) := by ring
          linarith
  have hnn2 : 0 ≤ ∏ i ∈ 𝓾 (k / 2) k, ((n - (r + i) : ℕ) : ℝ) / ((r + i + 1 : ℕ) : ℝ) := 𝖝 (fun i _ => by positivity)
  calc (∏ i ∈ 𝒩 (k / 2), ((n - (r + i) : ℕ) : ℝ) / ((r + i + 1 : ℕ) : ℝ)) *
        (∏ i ∈ 𝓾 (k / 2) k, ((n - (r + i) : ℕ) : ℝ) / ((r + i + 1 : ℕ) : ℝ))
      ≤ 1 * 𝓌 (-(((k / 2 : ℕ) : ℝ) ^ 2) / (n : ℝ)) :=
        mul_le_mul hpart1 hpart2 hnn2 zero_le_one
    _ = 𝓌 (-(((k / 2 : ℕ) : ℝ) ^ 2) / (n : ℝ)) := one_mul _

private lemma choose_tail_bound {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n)
    (hfar : w n < 𝓔 ((j : ℤ) - (n / 2 : ℤ))) :
    (𝒝 n j : ℝ) ≤
      (𝒝 n (n / 2) : ℝ) * 𝓌 (-(((w n / 2 : ℕ) : ℝ) ^ 2) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  by_cases hge : n / 2 ≤ j
  · set k := j - n / 2
    have hjk : j = n / 2 + k := by omega
    have hwk : w n / 2 ≤ k / 2 := by omega
    rw [hjk]
    calc (𝒝 n (n / 2 + k)          : ℝ)
        ≤ (𝒝 n (n / 2) : ℝ) * 𝓌 (-(((k / 2 : ℕ) : ℝ) ^ 2) / (n : ℝ)) :=
          choose_right_tail_bound hn (by omega)
      _ ≤ (𝒝 n (n / 2) : ℝ) * 𝓌 (-(((w n / 2 : ℕ) : ℝ) ^ 2) / (n : ℝ)) := by
          gcongr
  · rw [← Nat.choose_symm hj]
    set k := (n - j) - n / 2
    have hnj : n - j = n / 2 + k := by omega
    have hwk : w n / 2 ≤ k / 2 := by omega
    rw [hnj]
    calc (𝒝 n (n / 2 + k)          : ℝ)
        ≤ (𝒝 n (n / 2) : ℝ) * 𝓌 (-(((k / 2 : ℕ) : ℝ) ^ 2) / (n : ℝ)) :=
          choose_right_tail_bound hn (by omega)
      _ ≤ (𝒝 n (n / 2) : ℝ) * 𝓌 (-(((w n / 2 : ℕ) : ℝ) ^ 2) / (n : ℝ)) := by
          gcongr

private lemma exp_neg_le_six_div_cube {x : ℝ} (hx : 0 < x) :
    𝓌 (-x) ≤ 6 / x ^ 3 := by
  have hsum := Ĝ (le_of_lt hx) 4
  have h4 : ∑ i ∈ 𝒩 4, x ^ i / (i.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    simp [𝔝, Nat.factorial]
  rw [h4] at hsum
  have hcube : x ^ 3 / 6 ≤ 𝓌 x := by nlinarith [sq_nonneg x]
  rw [ĝ, le_div_iff₀ (pow_pos hx 3)]
  have hexp_pos : 0 < 𝓌 x := 𝕶 x
  rw [inv_mul_eq_div, div_le_iff₀ hexp_pos]
  linarith

private lemma card_central_window_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ N₁ : ℕ, 16 ≤ N₁ ∧ ∀ n ≥ N₁, ∀ F : Finset (Finset (Fin n)),
      (1 + ε) * (𝒝 n (n / 2) : ℝ) ≤ (F.card : ℝ) →
      let F₀ := F.filter (fun S => 𝓔 ((S.card : ℤ) - (n / 2 : ℤ)) ≤ w n)
      (1 + ε / 2) * (𝒝 n (n / 2) : ℝ) ≤ (F₀.card : ℝ) := by
  classical
  let s₀ : ℕ := max 10 (𝓪 (24 * (36 : ℝ) ^ 3 / ε) + 1)
  refine ⟨s₀ ^ 2, by have : 10 ≤ s₀ := le_max_left _ _; nlinarith, ?_⟩
  intro n hn F hFcard F₀
  have hs_ge : s₀ ≤ 𝒾 n := (𝕃).mpr (by simpa [sq] using hn)
  have hs10 : 10 ≤ 𝒾 n := (le_max_left _ _).trans hs_ge
  have hn100 : 100 ≤ n := by
    have := 𝕞 n
    nlinarith
  have hw_ge : 8 ≤ w n := by
    rw [w, 𝕃]
    nlinarith
  set x : ℝ := ((w n / 2 : ℕ) : ℝ) ^ 2 / (n : ℝ)
  have hx_ge : (𝒾 n : ℝ) / 36 ≤ x := by
    have h6 : w n + 1 ≤ 6 * (w n / 2) := by omega
    have hsq : n * 𝒾 n < 36 * (w n / 2) ^ 2 := by
      calc n * 𝒾 n < (w n + 1) ^ 2 := lt_w_succ_sq n
        _ ≤ (6 * (w n / 2)) ^ 2 := 𝕧 h6 2
        _ = 36 * (w n / 2) ^ 2 := by ring
    have hR : (n : ℝ) * (𝒾 n : ℝ) ≤ 36 * ((w n / 2 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (le_of_lt hsq)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 36) hn_pos]
    linarith
  have hx_pos : 0 < x := by
    have hs_pos : (0 : ℝ) < (𝒾 n : ℝ) := by positivity
    linarith
  have hexp_le : ((n + 1 : ℕ) : ℝ) * 𝓌 (-x) ≤ ε / 2 := by
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (𝒾 n : ℝ) ^ 2 := by
      have hlt := 𝕳 n
      have h2 : (𝒾 n + 1) ^ 2 ≤ 2 * (𝒾 n) ^ 2 := by nlinarith
      have hnat : n + 1 ≤ 2 * (𝒾 n) ^ 2 := by nlinarith
      exact_mod_cast hnat
    have hs_pos : (0 : ℝ) < (𝒾 n : ℝ) := by positivity
    have hx3 : (𝒾 n : ℝ) ^ 3 / (36 : ℝ) ^ 3 ≤ x ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hx_ge 3
      simpa [div_pow] using this
    have h6x : 6 / x ^ 3 ≤ 6 * (36 : ℝ) ^ 3 / (𝒾 n : ℝ) ^ 3 := by
      rw [div_le_div_iff₀ (pow_pos hx_pos 3) (pow_pos hs_pos 3)]
      have hmul : 6 * ((𝒾 n : ℝ) ^ 3 / (36 : ℝ) ^ 3) ≤ 6 * x ^ 3 := by linarith
      linarith
    have hs_big : 24 * (36 : ℝ) ^ 3 / ε < (𝒾 n : ℝ) := by
      have hceil : 𝓪 (24 * (36 : ℝ) ^ 3 / ε) + 1 ≤ 𝒾 n :=
        (le_max_right _ _).trans hs_ge
      have h1 : 24 * (36 : ℝ) ^ 3 / ε ≤ (𝓪 (24 * (36 : ℝ) ^ 3 / ε) : ℝ) := 𝔧 _
      have h2 : (𝓪 (24 * (36 : ℝ) ^ 3 / ε) : ℝ) + 1 ≤ (𝒾 n : ℝ) := by
        exact_mod_cast hceil
      linarith
    calc ((n + 1 : ℕ) : ℝ) * 𝓌 (-x)
        ≤ (2 * (𝒾 n : ℝ) ^ 2) * (6 / x ^ 3) :=
          mul_le_mul hn1_le (exp_neg_le_six_div_cube hx_pos) (le_of_lt (𝕶 _)) (by positivity)
      _ ≤ (2 * (𝒾 n : ℝ) ^ 2) * (6 * (36 : ℝ) ^ 3 / (𝒾 n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left h6x (by positivity)
      _ = 12 * (36 : ℝ) ^ 3 / (𝒾 n : ℝ) := by field_simp; ring
      _ ≤ ε / 2 := by
          rw [div_le_iff₀ hs_pos]
          have h1 : 24 * (36 : ℝ) ^ 3 < ε * (𝒾 n : ℝ) := by
            have := (div_lt_iff₀ hε).mp hs_big; linarith
          linarith
  let badLayers : Finset ℕ := (𝒩 (n + 1)).filter
    (fun j : ℕ => w n < 𝓔 ((j : ℤ) - (n / 2 : ℤ)))
  have hsub : F \ F₀ ⊆ badLayers.biUnion (fun j => 𝒹 j 𝒠) := by
    intro S hS
    rw [𝒞] at hS
    have hnot : w n < 𝓔 ((S.card : ℤ) - (n / 2 : ℤ)) := by
      have hnf := hS.2
      simp only [F₀, 𝒜, hS.1, true_and, not_le] at hnf
      exact hnf
    rw [𝒬]
    refine ⟨S.card, ?_, 𝓐.mpr ⟨𝓅 S, rfl⟩⟩
    rw [𝒜, 𝒥]
    exact ⟨𝕀 (S.card_le_univ.trans_eq (𝒵 n)), hnot⟩
  have hbad_card : ((F \ F₀).card : ℝ) ≤ (ε / 2) * (𝒝 n (n / 2) : ℝ) := by
    have h1 : (F \ F₀).card ≤ ∑ j ∈ badLayers, 𝒝 n j := by
      calc (F \ F₀).card
          ≤ (badLayers.biUnion (fun j => 𝒹 j 𝒠)).card := 𝒤 hsub
        _ ≤ ∑ j ∈ badLayers, (𝒹 j (𝒠 : Finset (Fin n))).card := 𝒺
        _ = ∑ j ∈ badLayers, 𝒝 n j := by
            simp [𝓙, 𝒵]
    have h2 : ((F \ F₀).card : ℝ) ≤ ∑ j ∈ badLayers, (𝒝 n j : ℝ) := by
      exact_mod_cast h1
    have h3 : ∑ j ∈ badLayers, (𝒝 n j : ℝ) ≤
        ∑ _j ∈ badLayers, (𝒝 n (n / 2) : ℝ) * 𝓌 (-x) := by
      refine 𝒳 fun j hj => ?_
      rw [𝒜, 𝒥] at hj
      have htb := choose_tail_bound (by omega) (by omega) hj.2
      simpa [x, neg_div] using htb
    have hbad_le : (badLayers.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      have : badLayers.card ≤ n + 1 :=
        (𝓧 _ _).trans_eq (𝕥 (n + 1))
      exact_mod_cast this
    calc ((F \ F₀).card : ℝ)
        ≤ (badLayers.card : ℝ) * ((𝒝 n (n / 2) : ℝ) * 𝓌 (-x)) := by
          simpa [𝒱, nsmul_eq_mul] using h2.trans h3
      _ ≤ ((n + 1 : ℕ) : ℝ) * ((𝒝 n (n / 2) : ℝ) * 𝓌 (-x)) :=
          mul_le_mul_of_nonneg_right hbad_le (by positivity)
      _ = (((n + 1 : ℕ) : ℝ) * 𝓌 (-x)) * (𝒝 n (n / 2) : ℝ) := by ring
      _ ≤ (ε / 2) * (𝒝 n (n / 2)          : ℝ) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
  have hsplit_F : (F₀.card : ℝ) + ((F \ F₀).card : ℝ) = (F.card : ℝ) := by
    have hsubF : F₀ ⊆ F := 𝓏 _ F
    have hnat : F₀.card + (F \ F₀).card = F.card := by
      rw [add_comm]; exact 𝔲 hsubF
    exact_mod_cast hnat
  linarith

-- Upper LYM weight of `G` above `S`.
open Classical in
private noncomputable def lamUp {n : ℕ} (G : Finset (Finset (Fin n))) (S : Finset (Fin n)) : ℝ :=
  ∑ T ∈ G.filter (fun T => S ⊆ T),
    (1 : ℝ) / (𝒝 (n - S.card) (T.card - S.card) : ℝ)

/-- Initial prefix chain of length `k` for permutation `π`. -/
private def permChain {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (𝒠.filter (fun i : Fin n => i.val < k)).image π

private lemma card_permChain {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    (permChain π k).card = k := by
  rw [permChain, 𝒸 _ π.injective]
  have heq : (𝒠.filter (fun i : Fin n => i.val < k)) =
      (𝒩 k).attach.image (fun x => (⟨x.1, lt_of_lt_of_le (𝒥.mp x.2) hk⟩ : Fin n)) := by
    ext i
    simp only [𝒜, 𝒣, true_and, 𝒡, Ć, true_and, Subtype.exists]
    constructor
    · intro hi; exact ⟨i.val, 𝒥.mpr hi, rfl⟩
    · rintro ⟨m, hm, rfl⟩; exact 𝒥.mp hm
  rw [heq, 𝒸]
  · simp
  · intro a b hab
    exact Subtype.ext (congrArg Fin.val hab)

private lemma permChain_mono {n : ℕ} (π : Equiv.Perm (Fin n)) {j k : ℕ} (hjk : j ≤ k) :
    permChain π j ⊆ permChain π k := by
  intro x hx
  rw [permChain, 𝒡] at hx ⊢
  rcases hx with ⟨i, hi, rfl⟩
  rw [𝒜] at hi
  exact ⟨i, 𝒜.mpr ⟨𝒣 _, lt_of_lt_of_le hi.2 hjk⟩, rfl⟩

/-- Count of permutations in `H_k` (fixing all `i < k`) mapping `{i | k ≤ i < t}` onto a given set `B`
    of size `t - k` inside `{i | k ≤ i}`. -/
private lemma card_fixPrefix_map_eq {n k : ℕ} (hk : k ≤ n) (B : Finset (Fin n))
    (hB_sub : ∀ x ∈ B, k ≤ x.val) :
    let Hk : Finset (Equiv.Perm (Fin n)) := 𝒠.filter (fun σ => ∀ i : Fin n, i.val < k → σ i = i)
    let t := k + B.card
    (Hk.filter (fun σ : Equiv.Perm (Fin n) =>
      (𝒠.filter (fun i : Fin n => k ≤ i.val ∧ i.val < t)).image σ = B)).card =
      B.card.factorial * (n - t).factorial := by
  classical
  intro Hk t
  let A₁ : Finset (Fin n) := 𝒠.filter (fun i : Fin n => k ≤ i.val ∧ i.val < t)
  let A₂ : Finset (Fin n) := 𝒠.filter (fun i : Fin n => t ≤ i.val)
  let B₂ : Finset (Fin n) := (𝒠.filter (fun i : Fin n => k ≤ i.val)) \ B
  have ht_le : t ≤ n := by
    have hB_le : B.card ≤ (𝒠.filter (fun i : Fin n => k ≤ i.val)).card := by
      refine 𝒤 fun x hx => 𝒜.mpr ⟨𝒣 _, hB_sub x hx⟩
    have hcompl : (𝒠.filter (fun i : Fin n => k ≤ i.val)).card = n - k := by
      have htot := 𝓡 (s := (𝒠 : Finset (Fin n)))
        (p := fun i => i.val < k)
      have hlt : (𝒠.filter (fun i : Fin n => i.val < k)).card = k := by
        simpa [permChain] using card_permChain (Equiv.refl (Fin n)) hk
      have heq_f : 𝒠.filter (fun i : Fin n => k ≤ i.val) =
          𝒠.filter (fun i : Fin n => ¬ i.val < k) := by
        ext i; simp [not_lt]
      rw [heq_f]; simp only [𝓴, 𝒵] at htot; omega
    omega
  have hA1_card : A₁.card = B.card := by
    have h1 := card_permChain (Equiv.refl (Fin n)) hk
    have h2 := card_permChain (Equiv.refl (Fin n)) ht_le
    rw [permChain, 𝒸 _ (Equiv.refl (Fin n)).injective] at h1 h2
    have hsplit : 𝒠.filter (fun i : Fin n => i.val < t) =
        𝒠.filter (fun i : Fin n => i.val < k) ∪ A₁ := by
      ext i; simp only [A₁, 𝒜, 𝒽, 𝒣, true_and]; omega
    have hdisj : Disjoint (𝒠.filter (fun i : Fin n => i.val < k)) A₁ := by
      rw [𝒦]; intro i h1 h2
      simp only [A₁, 𝒜] at h1 h2; omega
    rw [hsplit, 𝓠 hdisj, h1] at h2
    omega
  have hA2_card : A₂.card = n - t := by
    have htot := 𝓡 (s := (𝒠 : Finset (Fin n)))
      (p := fun i => i.val < t)
    have hlt : (𝒠.filter (fun i : Fin n => i.val < t)).card = t := by
      simpa [permChain] using card_permChain (Equiv.refl (Fin n)) ht_le
    have heq_f : A₂ = 𝒠.filter (fun i : Fin n => ¬ i.val < t) := by
      ext i; simp [A₂, not_lt]
    rw [heq_f]; simp only [𝓴, 𝒵] at htot; omega
  have hB2_card : B₂.card = n - t := by
    have hsubB : B ⊆ 𝒠.filter (fun i : Fin n => k ≤ i.val) :=
      fun x hx => 𝒜.mpr ⟨𝒣 _, hB_sub x hx⟩
    rw [𝒪 hsubB]
    have hcompl : (𝒠.filter (fun i : Fin n => k ≤ i.val)).card = n - k := by
      have htot := 𝓡 (s := (𝒠 : Finset (Fin n)))
        (p := fun i => i.val < k)
      have hlt : (𝒠.filter (fun i : Fin n => i.val < k)).card = k := by
        simpa [permChain] using card_permChain (Equiv.refl (Fin n)) hk
      have heq_f : 𝒠.filter (fun i : Fin n => k ≤ i.val) =
          𝒠.filter (fun i : Fin n => ¬ i.val < k) := by
        ext i; simp [not_lt]
      rw [heq_f]; simp only [𝓴, 𝒵] at htot; omega
    omega
  let S : Finset (Equiv.Perm (Fin n)) := Hk.filter (fun σ : Equiv.Perm (Fin n) => A₁.image σ = B)
  have heqv : ↥S ≃ (↥A₁ ≃ ↥B) × (↥A₂ ≃ ↥B₂) :=
    { toFun := fun ⟨σ, hσ⟩ =>
        have hσ_mem := 𝒜.mp hσ
        have hfix : ∀ i : Fin n, i.val < k → σ i = i := (𝒜.mp hσ_mem.1).2
        have himg1 : A₁.image σ = B := hσ_mem.2
        have himg2 : A₂.image σ = B₂ := by
          ext y
          simp only [𝒡, B₂, 𝒞, 𝒜, 𝒣,
            true_and]
          constructor
          · rintro ⟨x, hxA2, rfl⟩
            simp only [A₂, 𝒜, 𝒣, true_and] at hxA2
            refine ⟨?_, ?_⟩
            · by_contra hlt
              push Not at hlt
              have hfx := hfix (σ x) hlt
              have heq := σ.injective hfx
              omega
            · intro hmemB
              rw [← himg1, 𝒡] at hmemB
              rcases hmemB with ⟨x', hx'A1, hx'eq⟩
              have heq := σ.injective hx'eq
              simp only [A₁, 𝒜, 𝒣, true_and] at hx'A1
              omega
          · rintro ⟨hyk, hynB⟩
            refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
            simp only [A₂, 𝒜, 𝒣, true_and]
            by_contra hlt
            push Not at hlt
            by_cases hlk : (σ.symm y).val < k
            · have := hfix (σ.symm y) hlk
              rw [σ.apply_symm_apply] at this
              omega
            · apply hynB
              rw [← himg1, 𝒡]
              exact ⟨σ.symm y, 𝒜.mpr ⟨𝒣 _, by omega, hlt⟩,
                σ.apply_symm_apply y⟩
        ( Equiv.ofBijective (fun x : ↥A₁ => ⟨σ x.1, by rw [← himg1]; exact 𝕊 _ x.2⟩)
            ⟨fun x y h => Subtype.ext (σ.injective (congrArg Subtype.val h)), fun ⟨yv, hyv⟩ => by
              rw [← himg1, 𝒡] at hyv
              rcases hyv with ⟨x, hx, hxy⟩; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩,
          Equiv.ofBijective (fun x : ↥A₂ => ⟨σ x.1, by rw [← himg2]; exact 𝕊 _ x.2⟩)
            ⟨fun x y h => Subtype.ext (σ.injective (congrArg Subtype.val h)), fun ⟨yv, hyv⟩ => by
              rw [← himg2, 𝒡] at hyv
              rcases hyv with ⟨x, hx, hxy⟩; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩ )
      invFun := fun ⟨e₁, e₂⟩ =>
        let f : Fin n → Fin n := fun i =>
          if h1 : i.val < k then i
          else if h2 : i.val < t then (e₁ ⟨i, 𝒜.mpr ⟨𝒣 _, by omega, h2⟩⟩).1
          else (e₂ ⟨i, 𝒜.mpr ⟨𝒣 _, by omega⟩⟩).1
        have hf_inj : 𝓗 f := by
          intro i j hij
          dsimp only [f] at hij
          split_ifs at hij with hi1 hj1 hj2 hi2 hj1' hi2' hj2'
          · exact hij
          · have hm := (e₁ ⟨j, 𝒜.mpr ⟨𝒣 _, by omega, hj2⟩⟩).2
            rw [← hij] at hm; have := hB_sub _ hm; omega
          · have hm := (𝒞.mp (e₂ ⟨j, 𝒜.mpr ⟨𝒣 _, by omega⟩⟩).2).1
            rw [← hij] at hm; simp only [𝒜] at hm; omega
          · have hm := (e₁ ⟨i, 𝒜.mpr ⟨𝒣 _, by omega, hi2⟩⟩).2
            rw [hij] at hm; have := hB_sub _ hm; omega
          · exact congrArg Subtype.val (e₁.injective (Subtype.ext hij))
          · have hm1 := (e₁ ⟨i, 𝒜.mpr ⟨𝒣 _, by omega, hi2⟩⟩).2
            have hm2 := (𝒞.mp (e₂ ⟨j, 𝒜.mpr ⟨𝒣 _, by omega⟩⟩).2).2
            rw [← hij] at hm2; exact absurd hm1 hm2
          · have hm := (𝒞.mp (e₂ ⟨i, 𝒜.mpr ⟨𝒣 _, by omega⟩⟩).2).1
            rw [hij] at hm; simp only [𝒜] at hm; omega
          · have hm1 := (e₁ ⟨j, 𝒜.mpr ⟨𝒣 _, by omega, by assumption⟩⟩).2
            have hm2 := (𝒞.mp (e₂ ⟨i, 𝒜.mpr ⟨𝒣 _, by omega⟩⟩).2).2
            rw [hij] at hm2; exact absurd hm1 hm2
          · exact congrArg Subtype.val (e₂.injective (Subtype.ext hij))
        let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
        ⟨σ, 𝒜.mpr ⟨𝒜.mpr ⟨𝒣 _, fun i hi => by
            change f i = i; simp [f, hi]⟩, by
          ext y
          simp only [𝒡]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hx' := (𝒜.mp hx).2
            change f x ∈ B
            have h1 : ¬ x.val < k := by omega
            simp only [f, h1, ↓reduceDIte, hx'.2]
            exact (e₁ ⟨x, hx⟩).2
          · intro hy
            refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
            have hx' := (𝒜.mp (e₁.symm ⟨y, hy⟩).2).2
            change f (e₁.symm ⟨y, hy⟩).1 = y
            have h1 : ¬ (e₁.symm ⟨y, hy⟩).1.val < k := by omega
            simp only [f, h1, ↓reduceDIte, hx'.2]
            exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)⟩⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext; apply Equiv.ext; intro i
        have hfix := (𝒜.mp (𝒜.mp hσ).1).2
        dsimp only
        simp only [Equiv.ofBijective_apply]
        split_ifs with h1 h2
        · exact (hfix i h1).symm
        · rfl
        · rfl
      right_inv := fun ⟨e₁, e₂⟩ => by
        apply Prod.ext
        · apply Equiv.ext; rintro ⟨i, hi⟩; apply Subtype.ext
          have hx' := (𝒜.mp hi).2
          have h1 : ¬ i.val < k := by omega
          dsimp only
          simp only [Equiv.ofBijective_apply, h1, ↓reduceDIte, hx'.2]
        · apply Equiv.ext; rintro ⟨i, hi⟩; apply Subtype.ext
          have hx' := (𝒜.mp hi).2
          have h1 : ¬ i.val < k := by omega
          have h2 : ¬ i.val < t := by omega
          dsimp only
          simp only [Equiv.ofBijective_apply, h1, h2, ↓reduceDIte] }
  have hcard_eq := 𝔮 heqv
  rw [𝔷, 𝖉] at hcard_eq
  have hcard1 : 𝒧 (↥A₁ ≃ ↥B) = B.card.factorial := by
    have he1 : ↥A₁ ≃ ↥B := 𝕍 (by simp [hA1_card])
    rw [𝔮 (Equiv.equivCongr (Equiv.refl _) he1.symm), 𝔵, 𝔷, hA1_card]
  have hcard2 : 𝒧 (↥A₂ ≃ ↥B₂) = (n - t).factorial := by
    have he2 : ↥A₂ ≃ ↥B₂ := 𝕍 (by simp [hA2_card, hB2_card])
    rw [𝔮 (Equiv.equivCongr (Equiv.refl _) he2.symm), 𝔵, 𝔷, hA2_card]
  rw [hcard_eq, hcard1, hcard2]

/-- LYM min-chain partition: if `|F₀| ≥ (1 + ε / 2) * choose n (n / 2)`, then
    `|{S ∈ F₀ : lamUp F₀ S ≥ 1 + ε / 4}| ≥ (ε / 4) * choose n (n / 2)`. -/
private lemma lym_min_chain_lower_bound {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {F₀ : Finset (Finset (Fin n))}
    (hF₀ : (1 + ε / 2) * (𝒝 n (n / 2) : ℝ) ≤ (F₀.card : ℝ)) :
    let D := F₀.filter (fun S => 1 + ε / 4 ≤ lamUp F₀ S)
    (ε / 4) * (𝒝 n (n / 2) : ℝ) ≤ (D.card : ℝ) := by
  classical
  intro D
  let U := F₀ \ D
  let hits : Equiv.Perm (Fin n) → Finset ℕ :=
    fun π => (𝒩 (n + 1)).filter (fun k => permChain π k ∈ U)
  have hLHS : (∑ π : Equiv.Perm (Fin n), ((hits π).card : ℝ)) =
      (n.factorial : ℝ) * ∑ S ∈ U, (1 : ℝ) / (𝒝 n S.card : ℝ) := by
    have hnat : ∑ π : Equiv.Perm (Fin n), (hits π).card =
        ∑ S ∈ U, S.card.factorial * (n - S.card).factorial := by
      calc ∑ π : Equiv.Perm (Fin n), (hits π).card
          = ∑ π : Equiv.Perm (Fin n), ∑ k ∈ 𝒩 (n + 1), if permChain π k ∈ U then 1 else 0 := by
              refine 𝒲 rfl fun π _ => ?_
              simp only [hits, 𝓥]
        _ = ∑ k ∈ 𝒩 (n + 1), ∑ π : Equiv.Perm (Fin n), if permChain π k ∈ U then 1 else 0 := 𝔚
        _ = ∑ k ∈ 𝒩 (n + 1), ∑ S ∈ U.filter (fun S => S.card = k),
              (𝒠.filter (fun π : Equiv.Perm (Fin n) => permChain π k = S)).card := by
              refine 𝒲 rfl fun k hk => ?_
              have hkn : k ≤ n := 𝕵.mp (𝒥.mp hk)
              rw [← 𝓥]
              have hpart := 𝓹
                (s := 𝒠.filter (fun π : Equiv.Perm (Fin n) => permChain π k ∈ U))
                (t := U.filter (fun S => S.card = k))
                (f := fun π => permChain π k)
                (fun π hπ => 𝒜.mpr ⟨(𝒜.mp hπ).2, card_permChain π hkn⟩)
              rw [hpart]
              refine 𝒲 rfl fun S hS => ?_
              congr 1; ext π
              simp only [𝒜, 𝒣, true_and]
              exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ (𝒜.mp hS).1, h⟩⟩
        _ = ∑ k ∈ 𝒩 (n + 1), ∑ S ∈ U.filter (fun S => S.card = k),
              (𝒠.filter (fun π : Equiv.Perm (Fin n) => permChain π S.card = S)).card := by
              refine 𝒲 rfl fun k _ => 𝒲 rfl fun S hS => ?_
              rw [(𝒜.mp hS).2]
        _ = ∑ S ∈ U, (𝒠.filter (fun π : Equiv.Perm (Fin n) => permChain π S.card = S)).card := by
              rw [← 𝔏]
              · congr 1; ext S
                simp only [𝒬, 𝒥, 𝒜]
                constructor
                · rintro ⟨_, _, hSU, _⟩; exact hSU
                · intro hSU
                  exact ⟨S.card, 𝕀 (S.card_le_univ.trans_eq (𝒵 n)), hSU, rfl⟩
              · intro k₁ _ k₂ _ hne
                rw [𝔌, 𝒦]; intro S h1 h2
                exact hne ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
        _ = ∑ S ∈ U, S.card.factorial * (n - S.card).factorial := by
              refine 𝒲 rfl fun S _ => ?_
              have h0 := card_fixPrefix_map_eq (n := n) (k := 0) (𝒯 n) S (fun _ _ => 𝒯 _)
              dsimp only at h0
              simp only [Nat.zero_add, 𝒯, true_and] at h0
              rw [← h0]
              congr 1; ext π
              rw [𝒜, 𝒜, 𝒜]
              simp [permChain]
    have hR : (∑ π : Equiv.Perm (Fin n), ((hits π).card : ℝ)) =
        ∑ S ∈ U, ((S.card.factorial * (n - S.card).factorial : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hR, 𝕅]
    refine 𝒲 rfl fun S _ => ?_
    have hSn : S.card ≤ n := S.card_le_univ.trans_eq (𝒵 n)
    have hch_pos : (0 : ℝ) < (𝒝 n S.card : ℝ) := by
      exact_mod_cast 𝓈 hSn
    have hmul : (𝒝 n S.card : ℝ) * ((S.card.factorial * (n - S.card).factorial : ℕ) : ℝ) =
        (n.factorial : ℝ) := by
      have := 𝔯 hSn
      have h' : 𝒝 n S.card * (S.card.factorial * (n - S.card).factorial) = n.factorial := by
        linarith [mul_assoc (𝒝 n S.card) S.card.factorial (n - S.card).factorial]
      exact_mod_cast h'
    rw [mul_one_div, eq_div_iff (ne_of_gt hch_pos), mul_comm]
    exact hmul
  have hLHS_ge : (n.factorial : ℝ) * (U.card : ℝ) / (𝒝 n (n / 2) : ℝ) ≤
      ∑ π : Equiv.Perm (Fin n), ((hits π).card : ℝ) := by
    rw [hLHS, mul_div_assoc]
    gcongr
    calc (U.card : ℝ) / (𝒝 n (n / 2) : ℝ)
        = ∑ _S ∈ U, (1 : ℝ) / (𝒝 n (n / 2) : ℝ) := by
            rw [𝒱, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ S ∈ U, (1 : ℝ) / (𝒝 n S.card : ℝ) := by
            refine 𝒳 fun S _ => ?_
            have hSn : S.card ≤ n := S.card_le_univ.trans_eq (𝒵 n)
            exact one_div_le_one_div_of_le (by exact_mod_cast 𝓈 hSn)
              (by exact_mod_cast 𝔭 S.card n)
  let FirstHit : ℕ → Finset (Equiv.Perm (Fin n)) :=
    fun k => 𝒠.filter (fun π => permChain π k ∈ U ∧ ∀ j < k, permChain π j ∉ U)
  have hFH_disj : 𝕟 (↑(𝒩 (n + 1))) FirstHit := by
    intro k₁ _ k₂ _ hne
    rw [𝔌, 𝒦]
    intro π h1 h2
    have h1' := (𝒜.mp h1).2
    have h2' := (𝒜.mp h2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2'.2 k₁ hlt h1'.1
    · exact h1'.2 k₂ hgt h2'.1
  have hRHS_eq : ∑ π : Equiv.Perm (Fin n), ((hits π).card : ℝ) =
      ∑ k ∈ 𝒩 (n + 1), ∑ π ∈ FirstHit k, ((hits π).card : ℝ) := by
    rw [← 𝔏 hFH_disj]
    symm
    refine 𝕤 (𝓅 _) fun π _ hnot => ?_
    have hemp : hits π = ∅ := by
      by_contra hne
      have hnon : (hits π).Nonempty := 𝓇.mpr hne
      let k₀ := (hits π).min' hnon
      have hk0_mem : k₀ ∈ hits π := 𝕮 _ hnon
      have hk0_lt : k₀ ∈ 𝒩 (n + 1) := (𝒜.mp hk0_mem).1
      have hk0_U : permChain π k₀ ∈ U := (𝒜.mp hk0_mem).2
      have hk0_min : ∀ j < k₀, permChain π j ∉ U := by
        intro j hjk hjU
        have hj_mem : j ∈ hits π := 𝒜.mpr
          ⟨𝒥.mpr (lt_trans hjk (𝒥.mp hk0_lt)), hjU⟩
        exact absurd (𝕱 _ _ hj_mem) (not_le_of_gt hjk)
      exact hnot (𝒬.mpr ⟨k₀, hk0_lt,
        𝒜.mpr ⟨𝒣 _, hk0_U, hk0_min⟩⟩)
    simp [hemp]
  have hRHS_k : ∀ k ∈ 𝒩 (n + 1),
      ∑ π ∈ FirstHit k, ((hits π).card : ℝ) ≤ (1 + ε / 4) * ((FirstHit k).card : ℝ) := by
    intro k hk
    have hkn : k ≤ n := 𝕵.mp (𝒥.mp hk)
    let Hk : Finset (Equiv.Perm (Fin n)) :=
      𝒠.filter (fun σ => ∀ i : Fin n, i.val < k → σ i = i)
    have hHk_card : Hk.card = (n - k).factorial := by
      have h0 := card_fixPrefix_map_eq (n := n) (k := k) hkn ∅ (fun _ hx => absurd hx (𝓍 _))
      have hA1 : 𝒠.filter (fun i : Fin n => k ≤ i.val ∧ i.val < k + 0) = ∅ := by
        ext i; simp
      simpa [hA1] using h0
    have hHk_pos : (0 : ℝ) < (Hk.card : ℝ) := by
      rw [hHk_card]; exact_mod_cast 𝓽 (n - k)
    have hchain_fix : ∀ π : Equiv.Perm (Fin n), ∀ σ ∈ Hk, ∀ j ≤ k,
        permChain (π * σ) j = permChain π j := by
      intro π σ hσ j hjk
      have hfix := (𝒜.mp hσ).2
      ext x
      simp only [permChain, 𝒡, 𝒜, 𝒣, true_and,
        Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, hi, by rw [hfix i (lt_of_lt_of_le hi hjk)]⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, hi, by rw [hfix i (lt_of_lt_of_le hi hjk)]⟩
    have hmul_mem : ∀ π : Equiv.Perm (Fin n), ∀ σ ∈ Hk,
        π ∈ FirstHit k ↔ π * σ ∈ FirstHit k := by
      intro π σ hσ
      simp only [FirstHit, 𝒜, 𝒣, true_and]
      rw [hchain_fix π σ hσ k (le_refl k)]
      refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hjk => ?_
      rw [hchain_fix π σ hσ j (le_of_lt hjk)]
    have havg : (Hk.card : ℝ) * ∑ π ∈ FirstHit k, ((hits π).card : ℝ) =
        ∑ π ∈ FirstHit k, ∑ σ ∈ Hk, ((hits (π * σ)).card : ℝ) := by
      rw [𝔚]
      have hinner : ∀ σ ∈ Hk, ∑ π ∈ FirstHit k, ((hits (π * σ)).card : ℝ) =
          ∑ π ∈ FirstHit k, ((hits π).card : ℝ) := by
        intro σ hσ
        refine 𝖕 (fun π _ => π * σ) (fun π hπ => (hmul_mem π σ hσ).mp hπ)
          (fun _ _ _ _ h => mul_right_cancel h) (fun π hπ => ?_) (fun _ _ => rfl)
        refine ⟨π * σ⁻¹, ?_, inv_mul_cancel_right π σ⟩
        have hinv_mem : σ⁻¹ ∈ Hk := by
          refine 𝒜.mpr ⟨𝒣 _, fun i hi => ?_⟩
          have h1 := (𝒜.mp hσ).2 i hi
          exact (Equiv.symm_apply_eq σ).mpr h1.symm
        exact (hmul_mem π σ⁻¹ hinv_mem).mp hπ
      rw [𝒲 rfl hinner, 𝒱, nsmul_eq_mul]
    have hper_pi : ∀ π ∈ FirstHit k,
        ∑ σ ∈ Hk, ((hits (π * σ)).card : ℝ) ≤ (Hk.card : ℝ) * (1 + ε / 4) := by
      intro π hπ
      set S := permChain π k
      have hSU : S ∈ U := (𝒜.mp hπ).2.1
      have hScard : S.card = k := card_permChain π hkn
      have hlam_lt : lamUp F₀ S < 1 + ε / 4 := by
        have hnotD : S ∉ D := (𝒞.mp hSU).2
        have hSF0 : S ∈ F₀ := (𝒞.mp hSU).1
        simp only [D, 𝒜, hSF0, true_and, not_le] at hnotD
        exact hnotD
      have hinner_nat : ∑ σ ∈ Hk, (hits (π * σ)).card =
          ∑ T ∈ U.filter (fun T => S ⊆ T), (T.card - k).factorial * (n - T.card).factorial := by
        calc ∑ σ ∈ Hk, (hits (π * σ)).card
            = ∑ σ ∈ Hk, ∑ m ∈ 𝒩 (n + 1), if permChain (π * σ) m ∈ U then 1 else 0 := by
                refine 𝒲 rfl fun σ _ => ?_
                simp only [hits, 𝓥]
          _ = ∑ m ∈ 𝒩 (n + 1), ∑ σ ∈ Hk, if permChain (π * σ) m ∈ U then 1 else 0 := 𝔚
          _ = ∑ m ∈ 𝒴 k n, ∑ T ∈ U.filter (fun T => S ⊆ T ∧ T.card = m),
                (Hk.filter (fun σ => permChain (π * σ) m = T)).card := by
                have hzero : ∀ m ∈ 𝒩 (n + 1), m ∉ 𝒴 k n →
                    ∑ σ ∈ Hk, (if permChain (π * σ) m ∈ U then 1 else 0) = 0 := by
                  intro m hm hnot
                  have hmk : m < k := by
                    simp only [𝒥, 𝒢] at hm hnot; omega
                  refine 𝖓 fun σ hσ => ?_
                  rw [hchain_fix π σ hσ m (le_of_lt hmk)]
                  simp [(𝒜.mp hπ).2.2 m hmk]
                rw [← 𝕤 (fun m hm => 𝒥.mpr
                  (𝕀 (𝒢.mp hm).2)) hzero]
                refine 𝒲 rfl fun m hm => ?_
                have hkm : k ≤ m := (𝒢.mp hm).1
                have hmn : m ≤ n := (𝒢.mp hm).2
                rw [← 𝓥]
                have hpart := 𝓹
                  (s := Hk.filter (fun σ => permChain (π * σ) m ∈ U))
                  (t := U.filter (fun T => S ⊆ T ∧ T.card = m))
                  (f := fun σ => permChain (π * σ) m)
                  (fun σ hσ => by
                    have hσ' := 𝒜.mp hσ
                    refine 𝒜.mpr ⟨hσ'.2, ?_, card_permChain (π * σ) hmn⟩
                    change permChain π k ⊆ permChain (π * σ) m
                    rw [← hchain_fix π σ hσ'.1 k (le_refl k)]
                    exact permChain_mono (π * σ) hkm)
                rw [hpart]
                refine 𝒲 rfl fun T hT => ?_
                congr 1; ext σ
                simp only [𝒜]
                exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ (𝒜.mp hT).1⟩, h.2⟩⟩
          _ = ∑ m ∈ 𝒴 k n, ∑ T ∈ U.filter (fun T => S ⊆ T ∧ T.card = m),
                (Hk.filter (fun σ => permChain (π * σ) T.card = T)).card := by
                refine 𝒲 rfl fun m _ => 𝒲 rfl fun T hT => ?_
                rw [(𝒜.mp hT).2.2]
          _ = ∑ T ∈ U.filter (fun T => S ⊆ T),
                (Hk.filter (fun σ => permChain (π * σ) T.card = T)).card := by
                rw [← 𝔏]
                · congr 1; ext T
                  simp only [𝒬, 𝒢, 𝒜]
                  constructor
                  · rintro ⟨_, _, hTU, hST, _⟩; exact ⟨hTU, hST⟩
                  · rintro ⟨hTU, hST⟩
                    exact ⟨T.card, ⟨hScard ▸ 𝒤 hST,
                      T.card_le_univ.trans_eq (𝒵 n)⟩, hTU, hST, rfl⟩
                · intro m₁ _ m₂ _ hne
                  rw [𝔌, 𝒦]; intro T h1 h2
                  exact hne ((𝒜.mp h1).2.2.symm.trans (𝒜.mp h2).2.2)
          _ = ∑ T ∈ U.filter (fun T => S ⊆ T), (T.card - k).factorial * (n - T.card).factorial := by
                refine 𝒲 rfl fun T hT => ?_
                have hST : S ⊆ T := (𝒜.mp hT).2
                let B : Finset (Fin n) := (T \ S).image π.symm
                have hB_sub : ∀ x ∈ B, k ≤ x.val := by
                  intro x hx
                  rcases 𝒡.mp hx with ⟨y, hy, rfl⟩
                  by_contra hlt; push Not at hlt
                  have hyS : y ∈ S := by
                    rw [show S = permChain π k from rfl, permChain, 𝒡]
                    exact ⟨π.symm y, 𝒜.mpr ⟨𝒣 _, hlt⟩, π.apply_symm_apply y⟩
                  exact (𝒞.mp hy).2 hyS
                have hB_card : B.card = T.card - k := by
                  rw [𝒸 _ π.symm.injective, 𝒪 hST, hScard]
                have hkt : k + B.card = T.card := by
                  have := 𝒤 hST; omega
                have hcnt := card_fixPrefix_map_eq hkn B hB_sub
                dsimp only at hcnt
                rw [hkt, hB_card] at hcnt
                rw [← hcnt]
                congr 1; ext σ
                simp only [Hk, 𝒜, 𝒣, true_and]
                refine and_congr_right fun hfix => ?_
                constructor
                · intro hch
                  ext x
                  simp only [B, 𝒡, 𝒜, 𝒣, true_and, 𝒞]
                  constructor
                  · rintro ⟨i, ⟨hik, hiT⟩, rfl⟩
                    refine ⟨π (σ i), ⟨?_, ?_⟩, π.symm_apply_apply _⟩
                    · rw [← hch, permChain, 𝒡]
                      exact ⟨i, 𝒜.mpr ⟨𝒣 _, hiT⟩, rfl⟩
                    · intro hmemS
                      rw [show S = permChain π k from rfl, permChain, 𝒡] at hmemS
                      rcases hmemS with ⟨j, hj, hjeq⟩
                      have hjlt := (𝒜.mp hj).2
                      have h1 : j = σ i := π.injective hjeq
                      have h2 : σ j = j := hfix j hjlt
                      have h3 : j = i := σ.injective (h2.trans h1)
                      omega
                  · rintro ⟨y, ⟨hyT, hynS⟩, rfl⟩
                    rw [← hch, permChain, 𝒡] at hyT
                    rcases hyT with ⟨i, hi, rfl⟩
                    have hiT := (𝒜.mp hi).2
                    have hik : k ≤ i.val := by
                      by_contra hlt; push Not at hlt
                      apply hynS
                      rw [show S = permChain π k from rfl, permChain, 𝒡]
                      exact ⟨i, 𝒜.mpr ⟨𝒣 _, hlt⟩, by
                        change π i = π (σ i); rw [hfix i hlt]⟩
                    exact ⟨i, ⟨hik, hiT⟩, by change σ i = π.symm (π (σ i)); rw [π.symm_apply_apply]⟩
                · intro himg
                  ext y
                  simp only [permChain, 𝒡, 𝒜, 𝒣,
                    true_and, Equiv.Perm.mul_apply]
                  constructor
                  · rintro ⟨i, hiT, rfl⟩
                    by_cases hik : i.val < k
                    · rw [hfix i hik]
                      exact hST (𝒡.mpr ⟨i, 𝒜.mpr ⟨𝒣 _, hik⟩, rfl⟩)
                    · have hmemB : σ i ∈ B := by
                        rw [← himg, 𝒡]
                        exact ⟨i, 𝒜.mpr ⟨𝒣 _, by omega, hiT⟩, rfl⟩
                      rcases 𝒡.mp hmemB with ⟨z, hz, hz_eq⟩
                      have : π (σ i) = z := by rw [← hz_eq, π.apply_symm_apply]
                      rw [this]; exact (𝒞.mp hz).1
                  · intro hyT
                    by_cases hyS : y ∈ S
                    · rw [show S = permChain π k from rfl, permChain, 𝒡] at hyS
                      rcases hyS with ⟨i, hi, rfl⟩
                      have hik := (𝒜.mp hi).2
                      have hkT : k ≤ T.card := hScard ▸ 𝒤 hST
                      exact ⟨i, lt_of_lt_of_le hik hkT, by rw [hfix i hik]⟩
                    · have hmemB : π.symm y ∈ B :=
                        𝒡.mpr ⟨y, 𝒞.mpr ⟨hyT, hyS⟩, rfl⟩
                      rw [← himg, 𝒡] at hmemB
                      rcases hmemB with ⟨i, hi, hi_eq⟩
                      have hi' := (𝒜.mp hi).2
                      exact ⟨i, hi'.2, by rw [hi_eq, π.apply_symm_apply]⟩
      have hinner_R : ∑ σ ∈ Hk, ((hits (π * σ)).card : ℝ) =
          (Hk.card : ℝ) * lamUp U S := by
        have hcast : ∑ σ ∈ Hk, ((hits (π * σ)).card : ℝ) =
            ∑ T ∈ U.filter (fun T => S ⊆ T), (((T.card - k).factorial * (n - T.card).factorial : ℕ) : ℝ) := by
          exact_mod_cast hinner_nat
        rw [hcast, lamUp, 𝕅]
        refine 𝒲 rfl fun T hT => ?_
        have hST : S ⊆ T := (𝒜.mp hT).2
        have hkT : k ≤ T.card := hScard ▸ 𝒤 hST
        have hTn : T.card ≤ n := T.card_le_univ.trans_eq (𝒵 n)
        have hch_pos : (0 : ℝ) < (𝒝 (n - k) (T.card - k) : ℝ) := by
          exact_mod_cast 𝓈 (by omega : T.card - k ≤ n - k)
        rw [hScard, hHk_card, mul_one_div, eq_div_iff (ne_of_gt hch_pos)]
        have hnat_id := 𝔯 (by omega : T.card - k ≤ n - k)
        have hsub_eq : (n - k) - (T.card - k) = n - T.card := by omega
        rw [hsub_eq] at hnat_id
        have hnat_id' : (T.card - k).factorial * (n - T.card).factorial * 𝒝 (n - k) (T.card - k) =
            (n - k).factorial := by
          calc (T.card - k).factorial * (n - T.card).factorial * 𝒝 (n - k) (T.card - k)
              = 𝒝 (n - k) (T.card - k) * (T.card - k).factorial * (n - T.card).factorial := by ring
            _ = (n - k).factorial := hnat_id
        exact_mod_cast hnat_id'
      have hlam_mono : lamUp U S ≤ lamUp F₀ S := by
        refine 𝓶
          (𝕂 _ 𝕚) (fun _ _ _ => by positivity)
      rw [hinner_R]
      exact mul_le_mul_of_nonneg_left (hlam_mono.trans (le_of_lt hlam_lt)) (le_of_lt hHk_pos)
    have hsum_le : (Hk.card : ℝ) * ∑ π ∈ FirstHit k, ((hits π).card : ℝ) ≤
        (Hk.card : ℝ) * ((1 + ε / 4) * ((FirstHit k).card : ℝ)) := by
      rw [havg]
      calc ∑ π ∈ FirstHit k, ∑ σ ∈ Hk, ((hits (π * σ)).card : ℝ)
          ≤ ∑ _π ∈ FirstHit k, (Hk.card : ℝ) * (1 + ε / 4) := 𝒳 hper_pi
        _ = (Hk.card : ℝ) * ((1 + ε / 4) * ((FirstHit k).card : ℝ)) := by
            rw [𝒱, nsmul_eq_mul]; ring
    exact le_of_mul_le_mul_left hsum_le hHk_pos
  have hRHS_le : ∑ π : Equiv.Perm (Fin n), ((hits π).card : ℝ) ≤
      (1 + ε / 4) * (n.factorial : ℝ) := by
    rw [hRHS_eq]
    calc ∑ k ∈ 𝒩 (n + 1), ∑ π ∈ FirstHit k, ((hits π).card : ℝ)
        ≤ ∑ k ∈ 𝒩 (n + 1), (1 + ε / 4) * ((FirstHit k).card : ℝ) := 𝒳 hRHS_k
      _ = (1 + ε / 4) * ∑ k ∈ 𝒩 (n + 1), ((FirstHit k).card : ℝ) :=
          (𝕅 _ _ _).symm
      _ ≤ (1 + ε / 4) * (n.factorial : ℝ) := by
          have h1 : (∑ k ∈ 𝒩 (n + 1), (FirstHit k).card) ≤ n.factorial := by
            rw [← 𝔦 hFH_disj]
            exact (𝔥 _).trans_eq (by rw [𝔵, 𝒵])
          have h1R : (∑ k ∈ 𝒩 (n + 1), ((FirstHit k).card : ℝ)) ≤ (n.factorial : ℝ) := by
            exact_mod_cast h1
          exact mul_le_mul_of_nonneg_left h1R (by linarith)
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast 𝓽 n
  have hch_pos : (0 : ℝ) < (𝒝 n (n / 2) : ℝ) := by
    exact_mod_cast 𝓈 (𝔡 n 2)
  have hU_le : (U.card : ℝ) ≤ (1 + ε / 4) * (𝒝 n (n / 2) : ℝ) := by
    have h1 := hLHS_ge.trans hRHS_le
    rw [mul_div_assoc, mul_comm (1 + ε / 4)] at h1
    have h2 := le_of_mul_le_mul_left h1 hfact_pos
    exact (div_le_iff₀ hch_pos).mp h2
  have hsplit : (D.card : ℝ) + (U.card : ℝ) = (F₀.card : ℝ) := by
    have hnat : D.card + U.card = F₀.card := by
      rw [add_comm]; exact 𝔲 (𝓏 _ F₀)
    exact_mod_cast hnat
  linarith

end DualAndLYM

/-! ### Module 4: Jump-Size Classification & Module 5: Asymmetric Bipartite Core -/

section ClassificationAndCore

private def hasLargeJump {n : ℕ} (F₀ : Finset (Finset (Fin n))) (K : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ h ∈ 𝓭 K (2 * w n),
    (1 / (n : ℝ)) * (𝒝 (n - S.card) h : ℝ) ≤
      ((F₀.filter (fun T => S ⊆ T ∧ T.card = S.card + h)).card : ℝ)

open Classical in
private lemma jump_classification {n m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hw_small : (2 * w n : ℝ) / (n : ℝ) < ε / 8)
    (hn_large : 18 * m + 50 ≤ n / 2 - w n)
    {F₀ : Finset (Finset (Fin n))}
    (hF₀_win : ∀ S ∈ F₀, 𝓔 ((S.card : ℤ) - (n / 2 : ℤ)) ≤ w n)
    {D : Finset (Finset (Fin n))} (hDF₀ : D ⊆ F₀)
    (hD_lam : ∀ S ∈ D, 1 + ε / 4 ≤ lamUp F₀ S)
    (hD_card : (ε / 4) * (𝒝 n (n / 2) : ℝ) ≤ (D.card : ℝ)) :
    let K := 18 * m + 50
    (∃ j ∈ 𝒴 1 K,
      (ε / (4 * ((K + 1 : ℕ) : ℝ))) * (𝒝 n (n / 2) : ℝ) ≤
        ((D.filter (fun S : Finset (Fin n) =>
          (ε / (8 * (K : ℝ))) * (𝒝 (n - S.card) j : ℝ) ≤
            ((F₀.filter (fun T => S ⊆ T ∧ T.card = S.card + j)).card : ℝ))).card : ℝ))
    ∨
    (∃ Dplus : Finset (Finset (Fin n)), Dplus ⊆ D ∧
      (ε / (4 * ((K + 1 : ℕ) : ℝ))) * (𝒝 n (n / 2) : ℝ) ≤ (Dplus.card : ℝ) ∧
      ∀ S ∈ Dplus, ∃ h ∈ 𝓭 K (2 * w n),
        (1 / (n : ℝ)) * (𝒝 (n - S.card) h : ℝ) ≤
          ((F₀.filter (fun T => S ⊆ T ∧ T.card = S.card + h)).card : ℝ)) := by
  classical
  intro K
  let Dj : ℕ → Finset (Finset (Fin n)) := fun j =>
    D.filter (fun S =>
      (ε / (8 * (K : ℝ))) * (𝒝 (n - S.card) j : ℝ) ≤
        ((F₀.filter (fun T => S ⊆ T ∧ T.card = S.card + j)).card : ℝ))
  let Dplus : Finset (Finset (Fin n)) := D.filter (hasLargeJump F₀ K)
  have hcover : D ⊆ (𝒴 1 K).biUnion Dj ∪ Dplus := by
    intro S hSD
    by_contra hnot
    simp only [𝒽, 𝒬, Dj, Dplus, 𝒜, hasLargeJump,
      hSD, true_and, not_or, not_exists, not_and, not_le] at hnot
    rcases hnot with ⟨hnotj, hnotp⟩
    have hlam_bound : lamUp F₀ S < 1 + ε / 4 := by
      have hSF0 : S ∈ F₀ := hDF₀ hSD
      have hSwin := hF₀_win S hSF0
      have hpart : lamUp F₀ S =
          ∑ h ∈ 𝒩 (2 * w n + 1),
            ∑ T ∈ F₀.filter (fun T => S ⊆ T ∧ T.card = S.card + h),
              (1 : ℝ) / (𝒝 (n - S.card) (T.card - S.card) : ℝ) := by
        unfold lamUp
        rw [← 𝔏]
        · congr 1; ext T
          simp only [𝒬, 𝒥, 𝒜]
          constructor
          · rintro ⟨hTF0, hST⟩
            have hTwin := hF₀_win T hTF0
            have hcard_le := 𝒤 hST
            refine ⟨T.card - S.card, ?_, hTF0, hST, by omega⟩
            omega
          · rintro ⟨_, _, hTF0, hST, _⟩; exact ⟨hTF0, hST⟩
        · intro h₁ _ h₂ _ hne
          rw [𝔌, 𝒦]; intro T h1 h2
          have := (𝒜.mp h1).2.2
          have := (𝒜.mp h2).2.2
          omega
      rw [hpart]
      have hterm0 : (∑ T ∈ F₀.filter (fun T => S ⊆ T ∧ T.card = S.card + 0),
          (1 : ℝ) / (𝒝 (n - S.card) (T.card - S.card) : ℝ)) ≤ 1 := by
        have hsub0 : F₀.filter (fun T => S ⊆ T ∧ T.card = S.card + 0) ⊆ {S} := by
          intro T hT
          simp only [𝒜, 𝓚] at hT ⊢
          exact (𝔾 hT.2.1 (by omega)).symm
        calc ∑ T ∈ F₀.filter (fun T => S ⊆ T ∧ T.card = S.card + 0),
              (1 : ℝ) / (𝒝 (n - S.card) (T.card - S.card) : ℝ)
            ≤ ∑ T ∈ ({S} : Finset (Finset (Fin n))),
                (1 : ℝ) / (𝒝 (n - S.card) (T.card - S.card) : ℝ) := 𝓶 hsub0 (fun _ _ _ => by positivity)
          _ = 1 := by simp
      have hterm_j : ∀ j ∈ 𝒴 1 K,
          (∑ T ∈ F₀.filter (fun T => S ⊆ T ∧ T.card = S.card + j),
            (1 : ℝ) / (𝒝 (n - S.card) (T.card - S.card) : ℝ)) ≤ ε / (8 * (K : ℝ)) := by
        intro j hj
        have hjn : j ≤ n - S.card := by
          have := (𝒢.mp hj).2
          omega
        have hch_pos : (0 : ℝ) < (𝒝 (n - S.card) j : ℝ) := by
          exact_mod_cast 𝓈 hjn
        have hsum_eq : (∑ T ∈ F₀.filter (fun T => S ⊆ T ∧ T.card = S.card + j),
            (1 : ℝ) / (𝒝 (n - S.card) (T.card - S.card) : ℝ)) =
            ((F₀.filter (fun T => S ⊆ T ∧ T.card = S.card + j)).card : ℝ) /
              (𝒝 (n - S.card) j : ℝ) := by
          have hcongr : ∀ T ∈ F₀.filter (fun T => S ⊆ T ∧ T.card = S.card + j),
              (1 : ℝ) / (𝒝 (n - S.card) (T.card - S.card) : ℝ) =
              (1 : ℝ) / (𝒝 (n - S.card) j : ℝ) := by
            intro T hT
            have hTcard := (𝒜.mp hT).2.2
            rw [show T.card - S.card = j by omega]
          rw [𝒲 rfl hcongr, 𝒱, nsmul_eq_mul, mul_one_div]
        rw [hsum_eq, div_le_iff₀ hch_pos]
        exact le_of_lt (hnotj j hj)
      have hterm_p : ∀ h ∈ 𝓭 K (2 * w n),
          (∑ T ∈ F₀.filter (fun T => S ⊆ T ∧ T.card = S.card + h),
            (1 : ℝ) / (𝒝 (n - S.card) (T.card - S.card) : ℝ)) ≤ 1 / (n : ℝ) := by
        intro h hh
        by_cases hemp : (F₀.filter (fun T => S ⊆ T ∧ T.card = S.card + h)).card = 0
        · rw [Ē.mp hemp]; simp
        · rcases 𝕯.mp (𝓺 hemp) with ⟨T₀, hT₀⟩
          have hT₀card := (𝒜.mp hT₀).2.2
          have hT₀n : T₀.card ≤ n := T₀.card_le_univ.trans_eq (𝒵 n)
          have hch_pos : (0 : ℝ) < (𝒝 (n - S.card) h : ℝ) := by
            exact_mod_cast 𝓈 (by omega : h ≤ n - S.card)
          have hsum_eq : (∑ T ∈ F₀.filter (fun T => S ⊆ T ∧ T.card = S.card + h),
              (1 : ℝ) / (𝒝 (n - S.card) (T.card - S.card) : ℝ)) =
              ((F₀.filter (fun T => S ⊆ T ∧ T.card = S.card + h)).card : ℝ) /
                (𝒝 (n - S.card) h : ℝ) := by
            have hcongr : ∀ T ∈ F₀.filter (fun T => S ⊆ T ∧ T.card = S.card + h),
                (1 : ℝ) / (𝒝 (n - S.card) (T.card - S.card) : ℝ) =
                (1 : ℝ) / (𝒝 (n - S.card) h : ℝ) := by
              intro T hT
              have hTcard := (𝒜.mp hT).2.2
              rw [show T.card - S.card = h by omega]
            rw [𝒲 rfl hcongr, 𝒱, nsmul_eq_mul, mul_one_div]
          rw [hsum_eq, div_le_iff₀ hch_pos]
          exact le_of_lt (hnotp h hh)
      have hrange_sub : 𝒩 (2 * w n + 1) ⊆
          ({0} ∪ 𝒴 1 K) ∪ 𝓭 K (2 * w n) := by
        intro h hh
        simp only [𝒥, 𝒽, 𝓚, 𝒢, 𝔢] at hh ⊢
        omega
      have hdisj1 : Disjoint ({0} : Finset ℕ) (𝒴 1 K) := by
        rw [𝒦]; intro x hx1 hx2
        simp only [𝓚, 𝒢] at hx1 hx2; omega
      have hdisj2 : Disjoint ({0} ∪ 𝒴 1 K) (𝓭 K (2 * w n)) := by
        rw [𝒦]; intro x hx1 hx2
        simp only [𝒽, 𝓚, 𝒢, 𝔢] at hx1 hx2
        omega
      let g : ℕ → ℝ := fun h =>
        ∑ T ∈ F₀.filter (fun T => S ⊆ T ∧ T.card = S.card + h),
          (1 : ℝ) / (𝒝 (n - S.card) (T.card - S.card) : ℝ)
      have hg_nn : ∀ h, 0 ≤ g h := fun _ => 𝖑 (fun _ _ => by positivity)
      calc ∑ h ∈ 𝒩 (2 * w n + 1), g h
          ≤ ∑ h ∈ ({0} ∪ 𝒴 1 K) ∪ 𝓭 K (2 * w n), g h := 𝓶 hrange_sub (fun h _ _ => hg_nn h)
        _ = g 0 + (∑ j ∈ 𝒴 1 K, g j) + ∑ h ∈ 𝓭 K (2 * w n), g h := by
            rw [𝕫 hdisj2, 𝕫 hdisj1, 𝖐]
        _ ≤ 1 + (∑ _j ∈ 𝒴 1 K, ε / (8 * (K : ℝ))) +
            ∑ _h ∈ 𝓭 K (2 * w n), (1 / (n : ℝ)) :=
            add_le_add (add_le_add hterm0 (𝒳 hterm_j)) (𝒳 hterm_p)
        _ ≤ 1 + ε / 8 + (2 * w n : ℝ) / (n : ℝ) := by
            have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
            have h1 : ∑ _j ∈ 𝒴 1 K, ε / (8 * (K : ℝ)) = ε / 8 := by
              rw [𝒱, 𝕖, show K + 1 - 1 = K by omega, nsmul_eq_mul]
              field_simp
            have h2 : ∑ _h ∈ 𝓭 K (2 * w n), (1 / (n : ℝ)) ≤ (2 * w n : ℝ) / (n : ℝ) := by
              rw [𝒱, 𝕻, nsmul_eq_mul, mul_one_div]
              have hle : (2 * w n - K : ℕ) ≤ 2 * w n := 𝕽 _ _
              have hleR : ((2 * w n - K : ℕ) : ℝ) ≤ (2 * w n : ℝ) := by exact_mod_cast hle
              exact div_le_div_of_nonneg_right hleR (by positivity)
            linarith
        _ < 1 + ε / 4 := by linarith
    exact absurd (hD_lam S hSD) (not_le_of_gt hlam_bound)
  by_cases hDp : (ε / (4 * ((K + 1 : ℕ) : ℝ))) * (𝒝 n (n / 2) : ℝ) ≤ (Dplus.card : ℝ)
  · right
    exact ⟨Dplus, 𝓏 _ D, hDp, fun S hS => (𝒜.mp hS).2⟩
  · left
    push Not at hDp
    by_contra hsmall_j
    push Not at hsmall_j
    have hsum_card : (D.card : ℝ) ≤ (∑ j ∈ 𝒴 1 K, ((Dj j).card : ℝ)) + (Dplus.card : ℝ) := by
      have hnat : D.card ≤ (∑ j ∈ 𝒴 1 K, (Dj j).card) + Dplus.card :=
        calc D.card ≤ ((𝒴 1 K).biUnion Dj ∪ Dplus).card := 𝒤 hcover
          _ ≤ ((𝒴 1 K).biUnion Dj).card + Dplus.card := 𝓛 _ _
          _ ≤ (∑ j ∈ 𝒴 1 K, (Dj j).card) + Dplus.card := 𝕢 𝒺 _
      exact_mod_cast hnat
    have hlt_sum : (∑ j ∈ 𝒴 1 K, ((Dj j).card : ℝ)) + (Dplus.card : ℝ) <
        (ε / 4) * (𝒝 n (n / 2) : ℝ) := by
      have h1 : ∑ j ∈ 𝒴 1 K, ((Dj j).card : ℝ) ≤
          (K : ℝ) * ((ε / (4 * ((K + 1 : ℕ) : ℝ))) * (𝒝 n (n / 2) : ℝ)) := by
        calc ∑ j ∈ 𝒴 1 K, ((Dj j).card : ℝ)
            ≤ ∑ _j ∈ 𝒴 1 K, (ε / (4 * ((K + 1 : ℕ) : ℝ))) * (𝒝 n (n / 2) : ℝ) := 𝒳 fun j hj => le_of_lt (hsmall_j j hj)
          _ = (K : ℝ) * ((ε / (4 * ((K + 1 : ℕ) : ℝ))) * (𝒝 n (n / 2) : ℝ)) := by
              rw [𝒱, 𝕖, show K + 1 - 1 = K by omega, nsmul_eq_mul]
      have htot : (K : ℝ) * ((ε / (4 * ((K + 1 : ℕ) : ℝ))) * (𝒝 n (n / 2) : ℝ)) +
          (ε / (4 * ((K + 1 : ℕ) : ℝ))) * (𝒝 n (n / 2) : ℝ) =
          (ε / 4) * (𝒝 n (n / 2) : ℝ) := by
        have hK1 : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
        rw [hK1]
        have hpos : (K : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      linarith
    linarith

/-- Asymmetric bipartite core pruning lemma. -/
private lemma bipartite_core {α β : Type*} [DecidableEq α] [DecidableEq β]
    (L : Finset α) (R : Finset β) (E : α → β → Prop) [DecidableRel E]
    {dL dR : ℝ} (hdL : 0 ≤ dL) (hdR : 0 ≤ dR)
    (hE_pos : 0 < ∑ x ∈ L, (R.filter (E x)).card)
    (hL : (L.card : ℝ) * dL ≤ (∑ x ∈ L, ((R.filter (E x)).card : ℝ)))
    (hR : (R.card : ℝ) * dR ≤ (∑ x ∈ L, ((R.filter (E x)).card : ℝ))) :
    ∃ L' ⊆ L, ∃ R' ⊆ R, L'.Nonempty ∧ R'.Nonempty ∧
      (∀ x ∈ L', dL / 2 ≤ ((R'.filter (E x)).card : ℝ)) ∧
      (∀ y ∈ R', dR / 2 ≤ ((L'.filter (fun x => E x y)).card : ℝ)) := by
  let Ψ : Finset α → Finset β → ℝ := fun L' R' =>
    (∑ x ∈ L', ((R'.filter (E x)).card : ℝ)) - (L'.card : ℝ) * (dL / 2) - (R'.card : ℝ) * (dR / 2)
  have haux : ∀ k : ℕ, ∀ L' ⊆ L, ∀ R' ⊆ R, L'.card + R'.card = k →
      (0 < Ψ L' R' ∨ (0 ≤ Ψ L' R' ∧ 0 < ∑ x ∈ L', (R'.filter (E x)).card)) →
      ∃ L'' ⊆ L, ∃ R'' ⊆ R, L''.Nonempty ∧ R''.Nonempty ∧
        (∀ x ∈ L'', dL / 2 ≤ ((R''.filter (E x)).card : ℝ)) ∧
        (∀ y ∈ R'', dR / 2 ≤ ((L''.filter (fun x => E x y)).card : ℝ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro L' hL' R' hR' hk hinv
      by_cases hbadL : ∃ x ∈ L', ((R'.filter (E x)).card : ℝ) < dL / 2
      · rcases hbadL with ⟨x, hxL', hdeg⟩
        let L1 := L'.erase x
        have hL1_card : L1.card + 1 = L'.card := 𝔒 hxL'
        have hsum_er : (∑ u ∈ L1, ((R'.filter (E u)).card : ℝ)) + ((R'.filter (E x)).card : ℝ) =
            ∑ u ∈ L', ((R'.filter (E u)).card : ℝ) := by
          rw [add_comm]
          exact ė L' (fun u => ((R'.filter (E u)).card : ℝ)) hxL'
        have hΨ_inc : Ψ L' R' < Ψ L1 R' := by
          dsimp only [Ψ]
          have hcardR : (L1.card : ℝ) + 1 = (L'.card : ℝ) := by exact_mod_cast hL1_card
          have hmul : (L'.card : ℝ) * (dL / 2) = (L1.card : ℝ) * (dL / 2) + dL / 2 := by
            rw [← hcardR]; ring
          linarith
        have hΨ_pos : 0 < Ψ L1 R' := by
          rcases hinv with hpos | ⟨hnn, _⟩ <;> linarith
        exact ih (L1.card + R'.card) (by omega) L1 ((𝕜 _ _).trans hL')
          R' hR' rfl (Or.inl hΨ_pos)
      · by_cases hbadR : ∃ y ∈ R', ((L'.filter (fun x => E x y)).card : ℝ) < dR / 2
        · rcases hbadR with ⟨y, hyR', hdeg⟩
          let R1 := R'.erase y
          have hR1_card : R1.card + 1 = R'.card := 𝔒 hyR'
          have hsum_er : (∑ x ∈ L', ((R1.filter (E x)).card : ℝ)) +
              ((L'.filter (fun x => E x y)).card : ℝ) =
              ∑ x ∈ L', ((R'.filter (E x)).card : ℝ) := by
            have hnat : (∑ x ∈ L', (R1.filter (E x)).card) + (L'.filter (fun x => E x y)).card =
                ∑ x ∈ L', (R'.filter (E x)).card := by
              rw [𝓥, ← 𝖖]
              refine 𝒲 rfl fun x _ => ?_
              have hsplit : R'.filter (E x) =
                  R1.filter (E x) ∪ (if E x y then {y} else ∅) := by
                ext z
                simp only [R1, 𝒜, 𝒽, 𝓿]
                by_cases hxy : E x y
                · simp only [hxy, ↓reduceIte, 𝓚]
                  by_cases hzy : z = y
                  · subst hzy; simp [hyR', hxy]
                  · simp [hzy]
                · simp only [hxy, ↓reduceIte, 𝓍, or_false]
                  constructor
                  · rintro ⟨hzR, hxz⟩
                    refine ⟨⟨fun h => hxy (h ▸ hxz), hzR⟩, hxz⟩
                  · rintro ⟨⟨_, hzR⟩, hxz⟩; exact ⟨hzR, hxz⟩
              have hdisj : Disjoint (R1.filter (E x)) (if E x y then {y} else ∅) := by
                rw [𝒦]; intro z hz1 hz2
                have hzy : z ≠ y := (𝓿.mp (𝒜.mp hz1).1).1
                split_ifs at hz2 with hxy
                · exact hzy (𝓚.mp hz2)
                · exact 𝓍 z hz2
              rw [hsplit, 𝓠 hdisj]
              split_ifs <;> simp
            exact_mod_cast hnat
          have hΨ_inc : Ψ L' R' < Ψ L' R1 := by
            dsimp only [Ψ]
            have hcardR : (R1.card : ℝ) + 1 = (R'.card : ℝ) := by exact_mod_cast hR1_card
            have hmul : (R'.card : ℝ) * (dR / 2) = (R1.card : ℝ) * (dR / 2) + dR / 2 := by
              rw [← hcardR]; ring
            linarith
          have hΨ_pos : 0 < Ψ L' R1 := by
            rcases hinv with hpos | ⟨hnn, _⟩ <;> linarith
          exact ih (L'.card + R1.card) (by omega) L' hL' R1
            ((𝕜 _ _).trans hR') rfl (Or.inl hΨ_pos)
        · push Not at hbadL hbadR
          have hL'ne : L'.Nonempty := by
            by_contra hemp
            rw [𝓓] at hemp
            subst hemp
            have hΨ_le : Ψ ∅ R' ≤ 0 := by
              dsimp only [Ψ]; simp; nlinarith
            rcases hinv with hpos | ⟨_, hE⟩
            · linarith
            · simp at hE
          have hR'ne : R'.Nonempty := by
            by_contra hemp
            rw [𝓓] at hemp
            subst hemp
            have hΨ_le : Ψ L' ∅ ≤ 0 := by
              dsimp only [Ψ]; simp; nlinarith
            rcases hinv with hpos | ⟨_, hE⟩
            · linarith
            · simp at hE
          exact ⟨L', hL', R', hR', hL'ne, hR'ne, hbadL, hbadR⟩
  have hΨ0 : 0 ≤ Ψ L R := by dsimp only [Ψ]; linarith
  exact haux (L.card + R.card) L (𝓀 _) R (𝓀 _) rfl (Or.inr ⟨hΨ0, hE_pos⟩)

end ClassificationAndCore

/-! ### Shared Tree Embedding Infrastructure (Used by Cases I and II) -/

section TreeEmbedding

private lemma list_take_append_singleton {α : Type*} {l : List α} {k : ℕ} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]'hk] := by
  exact 𝔺 hk

private lemma path_spine_dist {P : Type} [Fintype P] [PartialOrder P]
    (htree : (hasseGraph P).IsTree) {x₀ x₁ : P}
    (q : (hasseGraph P).Path x₀ x₁) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ q.1.length) :
    (hasseGraph P).dist (q.1.getVert i) (q.1.getVert j) = j - i := by
  have hstep : ∀ a b : ℕ, a ≤ b → b ≤ q.1.length →
      (hasseGraph P).dist (q.1.getVert a) (q.1.getVert b) ≤ b - a := by
    intro a b hab hb
    induction b generalizing a with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp
    | succ b ih =>
      by_cases hab' : a = b + 1
      · subst hab'; simp
      · have hle : a ≤ b := by omega
        have h1 := ih a hle (by omega)
        have hadj : (hasseGraph P).Adj (q.1.getVert b) (q.1.getVert (b + 1)) :=
          SimpleGraph.Walk.adj_getVert_succ q.1 (by omega)
        have h2 : (hasseGraph P).dist (q.1.getVert b) (q.1.getVert (b + 1)) ≤ 1 :=
          SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
        have htri := graph_dist_triangle htree.connected
          (q.1.getVert a) (q.1.getVert b) (q.1.getVert (b + 1))
        omega
  have h0i := hstep 0 i (𝒯 _) (by omega)
  have hij_le := hstep i j hij hj
  have hjl := hstep j q.1.length hj (le_refl _)
  have htot : (hasseGraph P).dist (q.1.getVert 0) (q.1.getVert q.1.length) = q.1.length := by
    rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
    exact (tree_path_length_eq_dist htree q).symm
  have htri1 := graph_dist_triangle htree.connected
    (q.1.getVert 0) (q.1.getVert i) (q.1.getVert j)
  have htri2 := graph_dist_triangle htree.connected
    (q.1.getVert 0) (q.1.getVert j) (q.1.getVert q.1.length)
  omega

private lemma path_spine_getVert_inj {P : Type} [Fintype P] [PartialOrder P]
    {x₀ x₁ : P} (q : (hasseGraph P).Path x₀ x₁) {i j : ℕ}
    (hi : i ≤ q.1.length) (hj : j ≤ q.1.length)
    (heq : q.1.getVert i = q.1.getVert j) : i = j := by
  have hnd : q.1.support.Nodup := (SimpleGraph.Walk.isPath_def _).mp q.2
  have hi' : i < q.1.support.length := by rw [SimpleGraph.Walk.length_support]; omega
  have hj' : j < q.1.support.length := by rw [SimpleGraph.Walk.length_support]; omega
  have hget : q.1.support[i]'hi' = q.1.support[j]'hj' := by
    rw [← SimpleGraph.Walk.getVert_eq_support_getElem q.1 hi,
        ← SimpleGraph.Walk.getVert_eq_support_getElem q.1 hj]
    exact heq
  exact (𝔅 hnd).mp hget

open Classical in
private noncomputable def treePath {P : Type} [Fintype P] [PartialOrder P]
    (htree : (hasseGraph P).IsTree) (w y : P) : (hasseGraph P).Path w y :=
  (htree.connected w y).some.toPath

private noncomputable def parentP {P : Type} [Fintype P] [PartialOrder P]
    (htree : (hasseGraph P).IsTree) (w y : P) : P :=
  (treePath htree w y).1.reverse.getVert 1

private lemma parentP_adj {P : Type} [Fintype P] [PartialOrder P]
    (htree : (hasseGraph P).IsTree) {w y : P} (hyw : y ≠ w) :
    (hasseGraph P).Adj (parentP htree w y) y := by
  have hlen : (treePath htree w y).1.reverse.length ≠ 0 := by
    rw [SimpleGraph.Walk.length_reverse]
    intro h0
    exact hyw (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
  have hadj := SimpleGraph.Walk.adj_getVert_succ (treePath htree w y).1.reverse (by omega : 0 < _)
  rw [SimpleGraph.Walk.getVert_zero] at hadj
  exact hadj.symm

private lemma parentP_dist {P : Type} [Fintype P] [PartialOrder P]
    (htree : (hasseGraph P).IsTree) {w y : P} (hyw : y ≠ w) :
    (hasseGraph P).dist w (parentP htree w y) + 1 = (hasseGraph P).dist w y := by
  have hlen_eq : (treePath htree w y).1.length = (hasseGraph P).dist w y :=
    tree_path_length_eq_dist htree (treePath htree w y)
  have hpos : 1 ≤ (treePath htree w y).1.length := by
    have hne : (treePath htree w y).1.length ≠ 0 := fun h0 =>
      hyw (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
    omega
  have hrev_len : (treePath htree w y).1.reverse.length = (treePath htree w y).1.length :=
    SimpleGraph.Walk.length_reverse _
  have haux : ∀ {a b : P} (p : (hasseGraph P).Path a b), 1 ≤ p.1.length →
      (hasseGraph P).dist (p.1.getVert 1) b + 1 = p.1.length := by
    intro a b ⟨pw, hpw⟩ h1
    cases pw with
    | nil => simp at h1
    | cons hadj p' =>
      have hp' : p'.IsPath := SimpleGraph.Walk.IsPath.of_cons hpw
      have hdist := tree_path_length_eq_dist htree ⟨p', hp'⟩
      simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero,
        SimpleGraph.Walk.length_cons]
      rw [← hdist]
  have h1 := haux ⟨(treePath htree w y).1.reverse, (treePath htree w y).2.reverse⟩ (by rw [hrev_len]; omega)
  change (hasseGraph P).dist (parentP htree w y) w + 1 = (treePath htree w y).1.reverse.length at h1
  rw [SimpleGraph.dist_comm] at h1
  omega

private lemma parentP_eq_of_adj_dist {P : Type} [Fintype P] [PartialOrder P]
    (htree : (hasseGraph P).IsTree) {w x y : P}
    (hadj : (hasseGraph P).Adj x y)
    (hdist : (hasseGraph P).dist w x + 1 = (hasseGraph P).dist w y) :
    parentP htree w y = x := by
  classical
  let px := treePath htree w x
  have hpx_len : px.1.length = (hasseGraph P).dist w x := tree_path_length_eq_dist htree px
  have hynot : y ∉ px.1.reverse.support := by
    intro hmem
    rw [SimpleGraph.Walk.support_reverse, 𝔘] at hmem
    let pt := px.1.takeUntil y hmem
    have hpt_le : pt.length ≤ px.1.length := by
      have hcat := SimpleGraph.Walk.take_spec px.1 hmem
      have := congrArg SimpleGraph.Walk.length hcat
      rw [SimpleGraph.Walk.length_append] at this
      dsimp only [pt]; omega
    have hdy := SimpleGraph.dist_le pt
    omega
  let wy : (hasseGraph P).Path y w :=
    ⟨SimpleGraph.Walk.cons hadj.symm px.1.reverse,
      SimpleGraph.Walk.IsPath.cons px.2.reverse hynot⟩
  have heq : wy = ⟨(treePath htree w y).1.reverse, (treePath htree w y).2.reverse⟩ :=
    (htree.isAcyclic.subsingleton_path y w).elim _ _
  have hget := congrArg (fun p : (hasseGraph P).Path y w => p.1.getVert 1) heq
  simpa [wy, parentP, SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] using hget.symm

private lemma adj_iff_parentP_or {P : Type} [Fintype P] [PartialOrder P]
    (hcard : 3 ≤ 𝒧 P) (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2)
    (w x y : P) :
    (hasseGraph P).Adj x y ↔
      (y ≠ w ∧ parentP htree w y = x) ∨ (x ≠ w ∧ parentP htree w x = y) := by
  constructor
  · intro hadj
    have hpar : isMin x ↔ isMax y := hasseAdj_parity hcard htree hfits hadj
    have hpar' : isMin x ↔ ¬ isMin y := by
      rw [hpar, isMax_iff_not_isMin hcard htree hfits]
    have hne_dist : (hasseGraph P).dist w x ≠ (hasseGraph P).dist w y := by
      intro heq
      have h1 := dist_even_iff hcard htree hfits w x
      have h2 := dist_even_iff hcard htree hfits w y
      rw [heq] at h1
      tauto
    have ht1 := graph_dist_triangle htree.connected w x y
    have ht2 := graph_dist_triangle htree.connected w y x
    have h1 : (hasseGraph P).dist x y ≤ 1 :=
      SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
    have h2 : (hasseGraph P).dist y x ≤ 1 :=
      SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil)
    have hcases : (hasseGraph P).dist w x + 1 = (hasseGraph P).dist w y ∨
        (hasseGraph P).dist w y + 1 = (hasseGraph P).dist w x := by omega
    rcases hcases with hxy | hyx
    · refine Or.inl ⟨?_, parentP_eq_of_adj_dist htree hadj hxy⟩
      intro hyw; subst hyw; simp at hxy
    · refine Or.inr ⟨?_, parentP_eq_of_adj_dist htree hadj.symm hyx⟩
      intro hxw; subst hxw; simp at hyx
  · rintro (⟨hyw, rfl⟩ | ⟨hxw, rfl⟩)
    · exact parentP_adj htree hyw
    · exact (parentP_adj htree hxw).symm

-- Shared tree-embedding builder: embeds `P` into `List (Fin r)` rooted at `b` (depth `s < m`),
-- sending two minimal vertices `t, t'` at distance `m - s` from `w` to `u, u'` (depth `m`),
-- and choosing every non-spine edge via `EdgeOk` against all previously placed edges.
open Classical in
private lemma extend_tree_embedding {P : Type} [Fintype P] [PartialOrder P]
    (hcard : 3 ≤ 𝒧 P) (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2)
    {x₀ x₁ : P} (hx₀ : isMin x₀) (hx₁ : isMin x₁)
    (q : (hasseGraph P).Path x₀ x₁) (hqlen : q.1.length = 2 * mMin P) (hm : 1 ≤ mMin P)
    {r s : ℕ} (hs : s < mMin P)
    {b u u' : List (Fin r)} (hb : b.length = s) (hu : u.length = mMin P) (hu' : u'.length = mMin P)
    (hbu : b <+: u) (hbu' : b <+: u')
    (hdiff : u[s]'(by omega) ≠ u'[s]'(by omega))
    (EdgeOk : (List (Fin r) × List (Fin r)) → (List (Fin r) × List (Fin r)) → Prop)
    (hEdgeOk_symm : ∀ e₁ e₂, EdgeOk e₁ e₂ → EdgeOk e₂ e₁)
    (hstep : ∀ (E : Finset (List (Fin r) × List (Fin r))) (v : List (Fin r)),
      E.card < 𝒧 P → v.length < 2 * mMin P + 1 →
      ∃ k : Fin r, (∀ e ∈ E, EdgeOk (v, v ++ [k]) e) ∧
        (∀ e ∈ E, e.2 ≠ v ++ [k])) :
    let m := mMin P
    let idxW := if Even s then m else m + 1
    let w := q.1.getVert idxW
    let t := q.1.getVert (idxW - (m - s))
    let t' := q.1.getVert (idxW + (m - s))
    let Spine : Finset P := (𝒴 (idxW - (m - s)) (idxW + (m - s))).image (fun a => q.1.getVert a)
    ∃ ψ : P → List (Fin r),
      ψ w = b ∧ ψ t = u ∧ ψ t' = u' ∧
      𝓗 ψ ∧
      (isMin w ↔ Even (m + s)) ∧
      (∀ x : P, (ψ x).length = s + (hasseGraph P).dist w x) ∧
      (∀ x : P, (ψ x).length ≤ 2 * m + 1) ∧
      (∀ x : P, x ≠ w → ∃ k : Fin r, ψ x = ψ (parentP htree w x) ++ [k]) ∧
      (∀ a ∈ 𝒴 0 (m - s), ψ (q.1.getVert (idxW - a)) = u.take (s + a)) ∧
      (∀ a ∈ 𝒴 0 (m - s), ψ (q.1.getVert (idxW + a)) = u'.take (s + a)) ∧
      (∀ x : P, x ∉ Spine → ∀ y : P, y ≠ w → y ≠ x →
        EdgeOk (ψ (parentP htree w x), ψ x) (ψ (parentP htree w y), ψ y)) := by
  intro m idxW w t t' Spine
  have hm_eq : m = mMin P := rfl
  have hidx_bounds : m - s ≤ idxW ∧ idxW + (m - s) ≤ 2 * m := by
    dsimp only [idxW]
    split_ifs with hs_ev
    · omega
    · have hs1 : 1 ≤ s := by
        by_contra h0; exact hs_ev (by rw [show s = 0 by omega]; exact ⟨0, rfl⟩)
      omega
  have hmin_w : isMin w ↔ Even (m + s) := by
    have hdist0 : (hasseGraph P).dist x₀ w = idxW := by
      have := path_spine_dist htree q (𝒯 idxW) (by omega)
      simpa [SimpleGraph.Walk.getVert_zero] using this
    have hpar := dist_even_iff hcard htree hfits x₀ w
    rw [hdist0] at hpar
    have hiff : isMin w ↔ Even idxW := by tauto
    rw [hiff]
    dsimp only [idxW]
    split_ifs with hs_ev
    · rcases hs_ev with ⟨c, hc⟩
      constructor
      · rintro ⟨a, ha⟩; exact ⟨a + c, by omega⟩
      · rintro ⟨a, ha⟩; exact ⟨a - c, by omega⟩
    · have hs_odd : Odd s := Nat.not_even_iff_odd.mp hs_ev
      rcases hs_odd with ⟨c, hc⟩
      constructor
      · rintro ⟨a, ha⟩; exact ⟨a + c, by omega⟩
      · rintro ⟨a, ha⟩; exact ⟨a - c, by omega⟩
  have hdist_w_le : ∀ y : P, s + (hasseGraph P).dist w y ≤ 2 * m + 1 := by
    intro y
    have hmid := dist_midpoint_le_add_one hcard htree hfits hx₀ hx₁ q hqlen hm y
    rw [SimpleGraph.dist_comm, ← hm_eq] at hmid
    dsimp only [w, idxW]
    split_ifs with hs_ev
    · omega
    · have htri := graph_dist_triangle htree.connected (q.1.getVert (m + 1)) (q.1.getVert m) y
      have hadj : (hasseGraph P).Adj (q.1.getVert m) (q.1.getVert (m + 1)) :=
        SimpleGraph.Walk.adj_getVert_succ q.1 (by omega)
      have h1 : (hasseGraph P).dist (q.1.getVert (m + 1)) (q.1.getVert m) ≤ 1 :=
        SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil)
      omega
  have htake_u_s : u.take s = b := by
    rcases hbu with ⟨rest, rfl⟩
    simp [hb]
  have htake_u'_s : u'.take s = b := by
    rcases hbu' with ⟨rest, rfl⟩
    simp [hb]
  -- Initial map on Spine
  let ψ₀ : P → List (Fin r) := fun x =>
    if h : ∃ a ∈ 𝒴 0 (m - s), q.1.getVert (idxW - a) = x then
      u.take (s + Classical.choose h)
    else if h' : ∃ a ∈ 𝒴 0 (m - s), q.1.getVert (idxW + a) = x then
      u'.take (s + Classical.choose h')
    else []
  have hψ₀_left : ∀ a ∈ 𝒴 0 (m - s), ψ₀ (q.1.getVert (idxW - a)) = u.take (s + a) := by
    intro a ha
    have hex : ∃ a' ∈ 𝒴 0 (m - s), q.1.getVert (idxW - a') = q.1.getVert (idxW - a) :=
      ⟨a, ha, rfl⟩
    simp only [ψ₀, hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    have ha_le := (𝒢.mp ha).2
    have ha'_le := (𝒢.mp hspec.1).2
    have heq_idx := path_spine_getVert_inj q (by omega) (by omega) hspec.2
    have : Classical.choose hex = a := by omega
    rw [this]
  have hψ₀_right : ∀ a ∈ 𝒴 0 (m - s), ψ₀ (q.1.getVert (idxW + a)) = u'.take (s + a) := by
    intro a ha
    have ha_le := (𝒢.mp ha).2
    by_cases ha0 : a = 0
    · subst ha0
      have h1 := hψ₀_left 0 (𝒢.mpr ⟨le_refl _, 𝒯 _⟩)
      simp only [𝓖, 𝓼] at h1 ⊢
      rw [h1, htake_u_s, htake_u'_s]
    · have hnotL : ¬ ∃ a' ∈ 𝒴 0 (m - s), q.1.getVert (idxW - a') = q.1.getVert (idxW + a) := by
        rintro ⟨a', ha', heq⟩
        have ha'_le := (𝒢.mp ha').2
        have := path_spine_getVert_inj q (by omega) (by omega) heq
        omega
      have hex : ∃ a' ∈ 𝒴 0 (m - s), q.1.getVert (idxW + a') = q.1.getVert (idxW + a) :=
        ⟨a, ha, rfl⟩
      simp only [ψ₀, hnotL, ↓reduceDIte, hex]
      have hspec := Classical.choose_spec hex
      have ha'_le := (𝒢.mp hspec.1).2
      have heq_idx := path_spine_getVert_inj q (by omega) (by omega) hspec.2
      have : Classical.choose hex = a := by omega
      rw [this]
  have hw_mem_Spine : w ∈ Spine := by
    refine 𝒡.mpr ⟨idxW, 𝒢.mpr ⟨by omega, by omega⟩, rfl⟩
  have hSpine_parent : ∀ x ∈ Spine, x ≠ w →
      parentP htree w x ∈ Spine ∧ ∃ k : Fin r, ψ₀ x = ψ₀ (parentP htree w x) ++ [k] := by
    intro x hx hxw
    dsimp only [Spine] at hx
    rcases 𝒡.mp hx with ⟨c, hc, rfl⟩
    have hc' := 𝒢.mp hc
    by_cases hclt : c < idxW
    · set a := idxW - c
      have hca : c = idxW - a := by omega
      have ha_pos : 1 ≤ a := by omega
      have ha_le : a ≤ m - s := by omega
      have hadj : (hasseGraph P).Adj (q.1.getVert (c + 1)) (q.1.getVert c) :=
        (SimpleGraph.Walk.adj_getVert_succ q.1 (by omega)).symm
      have hd1 : (hasseGraph P).dist w (q.1.getVert (c + 1)) = a - 1 := by
        rw [SimpleGraph.dist_comm]; exact path_spine_dist htree q (by omega) (by omega)
      have hd2 : (hasseGraph P).dist w (q.1.getVert c) = a := by
        rw [SimpleGraph.dist_comm]; exact path_spine_dist htree q (by omega) (by omega)
      have hpar : parentP htree w (q.1.getVert c) = q.1.getVert (c + 1) :=
        parentP_eq_of_adj_dist htree hadj (by omega)
      rw [hpar]
      refine ⟨𝒡.mpr ⟨c + 1, 𝒢.mpr ⟨by omega, by omega⟩, rfl⟩, ?_⟩
      have h1 : c + 1 = idxW - (a - 1) := by omega
      rw [h1, hca, hψ₀_left a (𝒢.mpr ⟨by omega, ha_le⟩),
          hψ₀_left (a - 1) (𝒢.mpr ⟨by omega, by omega⟩)]
      refine ⟨u[s + (a - 1)]'(by omega), ?_⟩
      rw [show s + a = (s + (a - 1)) + 1 by omega]
      exact list_take_append_singleton (by omega)
    · have hcgt : idxW < c := by
        by_contra hle; exact hxw (by rw [show c = idxW by omega])
      set a := c - idxW
      have hca : c = idxW + a := by omega
      have ha_pos : 1 ≤ a := by omega
      have ha_le : a ≤ m - s := by omega
      have hadj : (hasseGraph P).Adj (q.1.getVert (c - 1)) (q.1.getVert c) := by
        have := SimpleGraph.Walk.adj_getVert_succ q.1 (i := c - 1) (by omega)
        rwa [show c - 1 + 1 = c by omega] at this
      have hd1 : (hasseGraph P).dist w (q.1.getVert (c - 1)) = a - 1 := by
        rw [path_spine_dist htree q (by omega : idxW ≤ c - 1) (by omega)]; omega
      have hd2 : (hasseGraph P).dist w (q.1.getVert c) = a :=
        path_spine_dist htree q (by omega : idxW ≤ c) (by omega)
      have hpar : parentP htree w (q.1.getVert c) = q.1.getVert (c - 1) :=
        parentP_eq_of_adj_dist htree hadj (by omega)
      rw [hpar]
      refine ⟨𝒡.mpr ⟨c - 1, 𝒢.mpr ⟨by omega, by omega⟩, rfl⟩, ?_⟩
      have h1 : c - 1 = idxW + (a - 1) := by omega
      rw [h1, hca, hψ₀_right a (𝒢.mpr ⟨by omega, ha_le⟩),
          hψ₀_right (a - 1) (𝒢.mpr ⟨by omega, by omega⟩)]
      refine ⟨u'[s + (a - 1)]'(by omega), ?_⟩
      rw [show s + a = (s + (a - 1)) + 1 by omega]
      exact list_take_append_singleton (by omega)
  have hSpine_inj : ∀ x ∈ Spine, ∀ y ∈ Spine, ψ₀ x = ψ₀ y → x = y := by
    intro x hx y hy hxy
    dsimp only [Spine] at hx hy
    rcases 𝒡.mp hx with ⟨cx, hcx, rfl⟩
    rcases 𝒡.mp hy with ⟨cy, hcy, rfl⟩
    have hcx' := 𝒢.mp hcx
    have hcy' := 𝒢.mp hcy
    -- Lengths determine |c - idxW|
    have hlen : ∀ c ∈ 𝒴 (idxW - (m - s)) (idxW + (m - s)),
        (ψ₀ (q.1.getVert c)).length = s + 𝓔 ((c : ℤ) - (idxW : ℤ)) := by
      intro c hc
      have hc' := 𝒢.mp hc
      by_cases hle : c ≤ idxW
      · rw [show c = idxW - (idxW - c) by omega,
            hψ₀_left (idxW - c) (𝒢.mpr ⟨by omega, by omega⟩)]
        rw [𝒭]; omega
      · rw [show c = idxW + (c - idxW) by omega,
            hψ₀_right (c - idxW) (𝒢.mpr ⟨by omega, by omega⟩)]
        rw [𝒭]; omega
    have hlen_eq : 𝓔 ((cx : ℤ) - (idxW : ℤ)) = 𝓔 ((cy : ℤ) - (idxW : ℤ)) := by
      have h1 := hlen cx hcx; have h2 := hlen cy hcy
      have h3 := congrArg 𝓯 hxy; omega
    by_cases hsame : cx = cy
    · rw [hsame]
    · -- Must be symmetric opposite sides of idxW with a ≥ 1
      have hopp : (cx < idxW ∧ idxW < cy) ∨ (cy < idxW ∧ idxW < cx) := by omega
      rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · set a := idxW - cx
        have ha1 : 1 ≤ a := by omega
        have ha_le : a ≤ m - s := by omega
        have hcy_eq : cy = idxW + a := by omega
        rw [show cx = idxW - a by omega, hψ₀_left a (𝒢.mpr ⟨by omega, ha_le⟩),
            hcy_eq, hψ₀_right a (𝒢.mpr ⟨by omega, ha_le⟩)] at hxy
        have hget := congrArg (fun l : List (Fin r) => l[s]?) hxy
        simp only [𝕌 (by omega : s < s + a), 𝓜 (by omega : s < u.length), 𝓜 (by omega : s < u'.length), 𝔍] at hget
        exact absurd hget hdiff
      · set a := idxW - cy
        have ha1 : 1 ≤ a := by omega
        have ha_le : a ≤ m - s := by omega
        have hcx_eq : cx = idxW + a := by omega
        rw [show cy = idxW - a by omega, hψ₀_left a (𝒢.mpr ⟨by omega, ha_le⟩),
            hcx_eq, hψ₀_right a (𝒢.mpr ⟨by omega, ha_le⟩)] at hxy
        have hget := congrArg (fun l : List (Fin r) => l[s]?) hxy
        simp only [𝕌 (by omega : s < s + a), 𝓜 (by omega : s < u.length), 𝓜 (by omega : s < u'.length), 𝔍] at hget
        exact absurd hget.symm hdiff
  -- Inductive extension from Spine to Finset.univ by adding 1 vertex at a time
  have hgrow : ∀ rem : ℕ, ∀ (S : Finset P) (ψ : P → List (Fin r)), 𝒧 P - S.card = rem →
      Spine ⊆ S →
      (∀ x ∈ Spine, ψ x = ψ₀ x) →
      (∀ x ∈ S, x ≠ w → parentP htree w x ∈ S ∧ ∃ k : Fin r, ψ x = ψ (parentP htree w x) ++ [k]) →
      (∀ x ∈ S, ∀ y ∈ S, ψ x = ψ y → x = y) →
      (∀ x ∈ S, (ψ x).length = s + (hasseGraph P).dist w x) →
      (∀ x ∈ S, x ∉ Spine → ∀ y ∈ S, y ≠ w → y ≠ x →
        EdgeOk (ψ (parentP htree w x), ψ x) (ψ (parentP htree w y), ψ y)) →
      ∃ ψ' : P → List (Fin r),
        (∀ x ∈ S, ψ' x = ψ x) ∧
        (∀ x : P, x ≠ w → ∃ k : Fin r, ψ' x = ψ' (parentP htree w x) ++ [k]) ∧
        𝓗 ψ' ∧
        (∀ x : P, (ψ' x).length = s + (hasseGraph P).dist w x) ∧
        (∀ x : P, x ∉ Spine → ∀ y : P, y ≠ w → y ≠ x →
          EdgeOk (ψ' (parentP htree w x), ψ' x) (ψ' (parentP htree w y), ψ' y)) := by
    intro rem
    induction rem with
    | zero =>
      intro S ψ hrem _ _ hpar hinj hlen hedge
      have hSuniv : S = 𝒠 := ċ S (by
        have hle : S.card ≤ 𝒧 P := 𝔥 S; omega)
      refine ⟨ψ, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
      · intro x hxw; exact (hpar x (hSuniv ▸ 𝒣 x) hxw).2
      · intro x y hxy; exact hinj x (hSuniv ▸ 𝒣 x) y (hSuniv ▸ 𝒣 y) hxy
      · intro x; exact hlen x (hSuniv ▸ 𝒣 x)
      · intro x hxS y hyw hyx
        exact hedge x (hSuniv ▸ 𝒣 x) hxS y (hSuniv ▸ 𝒣 y) hyw hyx
    | succ rem ih =>
      intro S ψ hrem hSp hagree hpar hinj hlen hedge
      have hcomp_ne : (𝒠 \ S).Nonempty := by
        by_contra hemp
        rw [𝓓, 𝓂] at hemp
        have hge : 𝒧 P ≤ S.card := by
          simpa using 𝒤 hemp
        omega
      rcases Ċ (𝒠 \ S) (fun y => (hasseGraph P).dist w y) hcomp_ne with
        ⟨y₀, hy₀_mem, hy₀_min⟩
      have hy₀_notS : y₀ ∉ S := (𝒞.mp hy₀_mem).2
      have hy₀_ne_w : y₀ ≠ w := fun heq => hy₀_notS (by subst heq; exact hSp hw_mem_Spine)
      let p₀ := parentP htree w y₀
      have hpd₀ : (hasseGraph P).dist w p₀ + 1 = (hasseGraph P).dist w y₀ :=
        parentP_dist htree hy₀_ne_w
      have hp₀_S : p₀ ∈ S := by
        by_contra hpnot
        have hp_mem : p₀ ∈ 𝒠 \ S := 𝒞.mpr ⟨𝒣 _, hpnot⟩
        have hmin := hy₀_min p₀ hp_mem
        omega
      have hp₀_len : (ψ p₀).length < 2 * m + 1 := by
        have h1 := hlen p₀ hp₀_S
        have h3 := hdist_w_le y₀
        omega
      let E : Finset (List (Fin r) × List (Fin r)) :=
        (S.erase w).image (fun z => (ψ (parentP htree w z), ψ z))
      have hE_card : E.card < 𝒧 P := by
        have hwS : w ∈ S := hSp hw_mem_Spine
        have h1 : E.card ≤ (S.erase w).card := 𝔃
        have h2 : (S.erase w).card + 1 = S.card := 𝔒 hwS
        have h3 : S.card ≤ 𝒧 P := 𝔥 S
        omega
      rcases hstep E (ψ p₀) hE_card hp₀_len with ⟨k₀, hk₀_ok, hk₀_fresh⟩
      let ψ₁ : P → List (Fin r) := fun z => if z = y₀ then ψ p₀ ++ [k₀] else ψ z
      let S₁ : Finset P := insert y₀ S
      have hS₁_card : S₁.card = S.card + 1 := 𝔇 hy₀_notS
      have hψ₁_S : ∀ z ∈ S, ψ₁ z = ψ z := fun z hz => if_neg (fun (heq : z = y₀) => hy₀_notS (heq ▸ hz))
      have hψ₁_y₀ : ψ₁ y₀ = ψ p₀ ++ [k₀] := if_pos rfl
      have hlen_y₀ : (ψ₁ y₀).length = s + (hasseGraph P).dist w y₀ := by
        rw [hψ₁_y₀, 𝓩, 𝓫, hlen p₀ hp₀_S]
        omega
      have hS₁_par : ∀ x ∈ S₁, x ≠ w →
          parentP htree w x ∈ S₁ ∧ ∃ k : Fin r, ψ₁ x = ψ₁ (parentP htree w x) ++ [k] := by
        intro x hx hxw
        rcases 𝒻.mp hx with rfl | hxS
        · exact ⟨𝔕 hp₀_S, k₀, by rw [hψ₁_y₀, hψ₁_S p₀ hp₀_S]⟩
        · have ⟨hpxS, k, hk⟩ := hpar x hxS hxw
          exact ⟨𝔕 hpxS, k, by rw [hψ₁_S x hxS, hψ₁_S _ hpxS]; exact hk⟩
      have hS₁_inj : ∀ x ∈ S₁, ∀ y ∈ S₁, ψ₁ x = ψ₁ y → x = y := by
        intro x hx y hy hxy
        have hne_old : ∀ z ∈ S, ψ z ≠ ψ p₀ ++ [k₀] := by
          intro z hz hzeq
          by_cases hzw : z = w
          · subst hzw
            have hl1 : (ψ w).length = s := by simpa using hlen w (hSp hw_mem_Spine)
            have hl2 := congrArg 𝓯 hzeq
            rw [hl1, 𝓩, 𝓫, hlen p₀ hp₀_S] at hl2
            omega
          · have hmemE : (ψ (parentP htree w z), ψ z) ∈ E :=
              𝒡.mpr ⟨z, 𝓿.mpr ⟨hzw, hz⟩, rfl⟩
            exact hk₀_fresh _ hmemE hzeq
        rcases 𝒻.mp hx with rfl | hxS <;>
        rcases 𝒻.mp hy with rfl | hyS
        · rfl
        · rw [hψ₁_y₀, hψ₁_S y hyS] at hxy; exact absurd hxy.symm (hne_old y hyS)
        · rw [hψ₁_S x hxS, hψ₁_y₀] at hxy; exact absurd hxy (hne_old x hxS)
        · rw [hψ₁_S x hxS, hψ₁_S y hyS] at hxy; exact hinj x hxS y hyS hxy
      have hS₁_len : ∀ x ∈ S₁, (ψ₁ x).length = s + (hasseGraph P).dist w x := by
        intro x hx
        rcases 𝒻.mp hx with rfl | hxS
        · exact hlen_y₀
        · rw [hψ₁_S x hxS]; exact hlen x hxS
      have hS₁_edge : ∀ x ∈ S₁, x ∉ Spine → ∀ y ∈ S₁, y ≠ w → y ≠ x →
          EdgeOk (ψ₁ (parentP htree w x), ψ₁ x) (ψ₁ (parentP htree w y), ψ₁ y) := by
        intro x hx hxSp y hy hyw hyx
        rcases 𝒻.mp hx with rfl | hxS
        · have hyS : y ∈ S := (𝒻.mp hy).resolve_left hyx
          have ⟨hpyS, _⟩ := hpar y hyS hyw
          rw [hψ₁_S p₀ hp₀_S, hψ₁_y₀, hψ₁_S _ hpyS, hψ₁_S y hyS]
          exact hk₀_ok _ (𝒡.mpr ⟨y, 𝓿.mpr ⟨hyw, hyS⟩, rfl⟩)
        · have hxw : x ≠ w := fun h => hxSp (by subst h; exact hw_mem_Spine)
          have ⟨hpxS, _⟩ := hpar x hxS hxw
          rcases 𝒻.mp hy with rfl | hyS
          · rw [hψ₁_S _ hpxS, hψ₁_S x hxS, hψ₁_S p₀ hp₀_S, hψ₁_y₀]
            exact hEdgeOk_symm _ _ (hk₀_ok _ (𝒡.mpr ⟨x, 𝓿.mpr ⟨hxw, hxS⟩, rfl⟩))
          · have ⟨hpyS, _⟩ := hpar y hyS hyw
            rw [hψ₁_S _ hpxS, hψ₁_S x hxS, hψ₁_S _ hpyS, hψ₁_S y hyS]
            exact hedge x hxS hxSp y hyS hyw hyx
      rcases ih S₁ ψ₁ (by omega) (hSp.trans (𝖗 y₀ S))
        (fun x hx => by rw [hψ₁_S x (hSp hx), hagree x hx])
        hS₁_par hS₁_inj hS₁_len hS₁_edge with ⟨ψ', hψ'_eq, hψ'_par, hψ'_inj, hψ'_len, hψ'_edge⟩
      exact ⟨ψ', fun x hx => (hψ'_eq x (𝔕 hx)).trans (hψ₁_S x hx),
        hψ'_par, hψ'_inj, hψ'_len, hψ'_edge⟩
  have hSpine_len : ∀ x ∈ Spine, (ψ₀ x).length = s + (hasseGraph P).dist w x := by
    intro x hx
    dsimp only [Spine] at hx
    rcases 𝒡.mp hx with ⟨c, hc, rfl⟩
    have hc' := 𝒢.mp hc
    by_cases hle : c ≤ idxW
    · have h1 := hψ₀_left (idxW - c) (𝒢.mpr ⟨by omega, by omega⟩)
      rw [show idxW - (idxW - c) = c by omega] at h1
      rw [h1, 𝒭, SimpleGraph.dist_comm, path_spine_dist htree q hle (by omega)]
      omega
    · have h1 := hψ₀_right (c - idxW) (𝒢.mpr ⟨by omega, by omega⟩)
      rw [show idxW + (c - idxW) = c by omega] at h1
      rw [h1, 𝒭, path_spine_dist htree q (by omega) (by omega)]
      omega
  rcases hgrow (𝒧 P - Spine.card) Spine ψ₀ rfl (𝓀 _)
    (fun _ _ => rfl) hSpine_parent hSpine_inj hSpine_len
    (fun _ hx hxnot => absurd hx hxnot) with ⟨ψ, hψ_sp, hψ_par, hψ_inj, hψ_len, hψ_edge⟩
  refine ⟨ψ, ?_, ?_, ?_, hψ_inj, hmin_w, hψ_len, fun x => by rw [hψ_len x]; exact hdist_w_le x,
    hψ_par, ?_, ?_, hψ_edge⟩
  · have h1 := hψ₀_left 0 (𝒢.mpr ⟨le_refl _, 𝒯 _⟩)
    simp only [𝓖, 𝓼] at h1
    rw [hψ_sp w hw_mem_Spine, h1, htake_u_s]
  · have ht_mem : t ∈ Spine := 𝒡.mpr ⟨idxW - (m - s),
      𝒢.mpr ⟨le_refl _, by omega⟩, rfl⟩
    rw [hψ_sp t ht_mem, hψ₀_left (m - s) (𝒢.mpr ⟨𝒯 _, le_refl _⟩),
        show s + (m - s) = u.length by omega, 𝓘]
  · have ht'_mem : t' ∈ Spine := 𝒡.mpr ⟨idxW + (m - s),
      𝒢.mpr ⟨by omega, le_refl _⟩, rfl⟩
    rw [hψ_sp t' ht'_mem, hψ₀_right (m - s) (𝒢.mpr ⟨𝒯 _, le_refl _⟩),
        show s + (m - s) = u'.length by omega, 𝓘]
  · intro a ha
    have ha' := 𝒢.mp ha
    have hmem : q.1.getVert (idxW - a) ∈ Spine :=
      𝒡.mpr ⟨idxW - a, 𝒢.mpr ⟨by omega, by omega⟩, rfl⟩
    rw [hψ_sp _ hmem, hψ₀_left a ha]
  · intro a ha
    have ha' := 𝒢.mp ha
    have hmem : q.1.getVert (idxW + a) ∈ Spine :=
      𝒡.mpr ⟨idxW + a, 𝒢.mpr ⟨by omega, by omega⟩, rfl⟩
    rw [hψ_sp _ hmem, hψ₀_right a ha]

end TreeEmbedding

/-! ### Module 6: Case I (`1 ≤ j ≤ K`) — Hall Blow-Up + Strong Copy + `(2m+1)!!` Bound -/

section CaseI

private lemma choose_ge_pow_div_fact {M k : ℕ} (hk : k ≤ M) :
    ((M - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) ≤ (𝒝 M k : ℝ) := by
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast 𝓽 k
  rw [div_le_iff₀ hfact_pos]
  have hnat : (M - k) ^ k ≤ 𝒝 M k * k.factorial := by
    rw [mul_comm, ← 𝓱]
    have haux : ∀ t : ℕ, t ≤ k → (M - k) ^ t ≤ M.descFactorial t := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.descFactorial_succ, pow_succ']
        exact 𝔨 (by omega) (ih (by omega))
    exact haux k (le_refl k)
  exact_mod_cast hnat

private lemma symmDiff_cancel_left {α : Type*} [DecidableEq α] (A B : Finset α) :
    symmDiff A (symmDiff A B) = B := by
  ext x; simp only [𝒷]; tauto

private lemma symmDiff_eq_union_of_disjoint {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : Disjoint A B) : symmDiff A B = A ∪ B := by
  ext x; simp only [𝒷, 𝒽]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (h1 | h2)
    · exact Or.inl ⟨h1, 𝒦.mp h h1⟩
    · exact Or.inr ⟨h2, č.mp h h2⟩

private lemma symmDiff_assoc_eq {α : Type*} [DecidableEq α] (A B C : Finset α) :
    symmDiff B C = symmDiff (symmDiff A B) (symmDiff A C) := by
  ext x; simp only [𝒷]; tauto

private lemma greedy_disjoint_nbrs {n j : ℕ} (hj : 1 ≤ j)
    (X : Finset (Fin n)) (Nbrs : Finset (Finset (Fin n)))
    (hcard_sd : ∀ Y ∈ Nbrs, (symmDiff X Y).card = j)
    (Used : Finset (Fin n)) (k₀ : ℕ)
    (hbig : (Used.card + k₀ * j) * n ^ (j - 1) < Nbrs.card) :
    ∃ G ⊆ Nbrs, G.card = k₀ ∧
      (∀ Y ∈ G, Disjoint (symmDiff X Y) Used) ∧
      𝔿 (↑G) (fun Y₁ Y₂ => Disjoint (symmDiff X Y₁) (symmDiff X Y₂)) := by
  classical
  have haux : ∀ t ≤ k₀, ∃ G ⊆ Nbrs, G.card = t ∧
      (∀ Y ∈ G, Disjoint (symmDiff X Y) Used) ∧
      𝔿 (↑G) (fun Y₁ Y₂ => Disjoint (symmDiff X Y₁) (symmDiff X Y₂)) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨∅, 𝕝 _, rfl, fun _ h => absurd h (𝓍 _), by simp⟩
    | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨G, hGN, hGcard, hGused, hGpair⟩
      let Bad : Finset (Fin n) := Used ∪ G.biUnion (fun Y => symmDiff X Y)
      have hBad_card : Bad.card ≤ Used.card + t * j := by
        calc Bad.card
            ≤ Used.card + (G.biUnion (fun Y => symmDiff X Y)).card := 𝓛 _ _
          _ ≤ Used.card + ∑ Y ∈ G, (symmDiff X Y).card := 𝔴 𝒺 _
          _ = Used.card + ∑ _Y ∈ G, j := by
              congr 1; exact 𝒲 rfl fun Y hY => hcard_sd Y (hGN hY)
          _ = Used.card + t * j := by rw [𝒱, smul_eq_mul, hGcard]
      -- Bound blocked neighbors
      let Blocked := Nbrs.filter (fun Y => ¬ Disjoint (symmDiff X Y) Bad)
      have hBlocked_sub : Blocked ⊆ Bad.biUnion (fun e => Nbrs.filter (fun Y => e ∈ symmDiff X Y)) := by
        intro Y hY
        have hY' := 𝒜.mp hY
        rw [𝕉] at hY'
        rcases hY'.2 with ⟨e, he1, he2⟩
        exact 𝒬.mpr ⟨e, he2, 𝒜.mpr ⟨hY'.1, he1⟩⟩
      have hper_e : ∀ e : Fin n, (Nbrs.filter (fun Y => e ∈ symmDiff X Y)).card ≤ n ^ (j - 1) := by
        intro e
        let f : Finset (Fin n) → Finset (Fin n) := fun Y => (symmDiff X Y).erase e
        have hf_inj : 𝕒 f ↑(Nbrs.filter (fun Y => e ∈ symmDiff X Y)) := by
          intro Y₁ hY₁ Y₂ hY₂ heq
          have h1 := (𝒜.mp hY₁).2
          have h2 := (𝒜.mp hY₂).2
          change (symmDiff X Y₁).erase e = (symmDiff X Y₂).erase e at heq
          have hsd : symmDiff X Y₁ = symmDiff X Y₂ := by
            rw [← 𝕛 h1, ← 𝕛 h2, heq]
          rw [← symmDiff_cancel_left X Y₁, hsd, symmDiff_cancel_left]
        have hf_img : (Nbrs.filter (fun Y => e ∈ symmDiff X Y)).image f ⊆
            𝒹 (j - 1) (𝒠 : Finset (Fin n)) := by
          intro S hS
          rcases 𝒡.mp hS with ⟨Y, hY, rfl⟩
          have hY' := 𝒜.mp hY
          refine 𝓐.mpr ⟨𝓅 _, ?_⟩
          rw [đ hY'.2, hcard_sd Y hY'.1]
        have hch : 𝒝 n (j - 1) ≤ n ^ (j - 1) := by
          have h1 := 𝓱 n (j - 1)
          have h2 := 𝕏 n (j - 1)
          have h3 : 1 ≤ (j - 1).factorial := 𝓽 (j - 1)
          calc 𝒝 n (j - 1) ≤ (j - 1).factorial * 𝒝 n (j - 1) := 𝕗 _ h3
            _ = n.descFactorial (j - 1) := h1.symm
            _ ≤ n ^ (j - 1) := h2
        calc (Nbrs.filter (fun Y => e ∈ symmDiff X Y)).card
            = ((Nbrs.filter (fun Y => e ∈ symmDiff X Y)).image f).card :=
              (𝓳 hf_inj).symm
          _ ≤ (𝒹 (j - 1) (𝒠 : Finset (Fin n))).card := 𝒤 hf_img
          _ = 𝒝 n (j - 1) := by simp [𝓙, 𝒵]
          _ ≤ n ^ (j - 1) := hch
      have hBlocked_lt : Blocked.card < Nbrs.card := by
        calc Blocked.card
            ≤ (Bad.biUnion (fun e => Nbrs.filter (fun Y => e ∈ symmDiff X Y))).card := 𝒤 hBlocked_sub
          _ ≤ ∑ e ∈ Bad, (Nbrs.filter (fun Y => e ∈ symmDiff X Y)).card := 𝒺
          _ ≤ ∑ _e ∈ Bad, n ^ (j - 1) := 𝒳 fun e _ => hper_e e
          _ = Bad.card * n ^ (j - 1) := by rw [𝒱, smul_eq_mul]
          _ ≤ (Used.card + t * j) * n ^ (j - 1) := 𝓆 _ hBad_card
          _ ≤ (Used.card + k₀ * j) * n ^ (j - 1) := 𝓆 _ (𝔴 (𝓆 j (by omega)) _)
          _ < Nbrs.card := hbig
      have hne : (Nbrs \ Blocked).Nonempty := by
        rw [𝓇]
        intro hemp
        have hsub : Nbrs ⊆ Blocked := 𝓂.mp hemp
        exact absurd (𝒤 hsub) (not_le_of_gt hBlocked_lt)
      rcases hne with ⟨Y₀, hY₀⟩
      have hY₀N : Y₀ ∈ Nbrs := (𝒞.mp hY₀).1
      have hY₀disj : Disjoint (symmDiff X Y₀) Bad := by
        have hnb := (𝒞.mp hY₀).2
        simp only [Blocked, 𝒜, hY₀N, true_and, not_not] at hnb
        exact hnb
      have hY₀_notG : Y₀ ∉ G := by
        intro hmemG
        have hsub : symmDiff X Y₀ ⊆ Bad :=
          (𝓁 (fun Y => symmDiff X Y) hmemG).trans 𝓬
        have hemp : symmDiff X Y₀ = ∅ :=
          disjoint_self.mp (𝒶 hsub hY₀disj)
        have := hcard_sd Y₀ hY₀N
        rw [hemp, 𝓰] at this
        omega
      refine ⟨insert Y₀ G, ĉ hY₀N hGN, by rw [𝔇 hY₀_notG, hGcard],
        ?_, ?_⟩
      · intro Y hY
        rcases 𝒻.mp hY with rfl | hYG
        · exact 𝒶 𝕇 hY₀disj
        · exact hGused Y hYG
      · intro Y₁ hY₁ Y₂ hY₂ hne12
        simp only [ą, 𝒻] at hY₁ hY₂
        rcases hY₁ with rfl | h1 <;> rcases hY₂ with rfl | h2
        · exact absurd rfl hne12
        · exact 𝒶
            ((𝓁 (fun Y => symmDiff X Y) h2).trans 𝓬) hY₀disj
        · exact (𝒶
            ((𝓁 (fun Y => symmDiff X Y) h1).trans 𝓬) hY₀disj).symm
        · exact hGpair h1 h2 hne12
  exact haux k₀ (le_refl k₀)

/-- Layer-by-layer Hall blow-up tree for Case I. -/
private lemma caseI_build_tree {n m j r k₀ : ℕ} (hj : 1 ≤ j)
    {L' R' : Finset (Finset (Fin n))} (hL' : L'.Nonempty) (hR' : R'.Nonempty)
    (hdegL : ∀ X ∈ L', (2 * m + 1) * j * n ^ (j - 1) + k₀ * j * n ^ (j - 1) <
      (R'.filter (fun Y => X ⊆ Y ∧ Y.card = X.card + j)).card)
    (hdegR : ∀ Y ∈ R', (2 * m + 1) * j * n ^ (j - 1) + k₀ * j * n ^ (j - 1) <
      (L'.filter (fun X => X ⊆ Y ∧ Y.card = X.card + j)).card)
    (hhall : r * 2 ^ ((2 * m + 1) * j) ≤ k₀) :
    ∃ φ : List (Fin r) → Finset (Fin n),
      (∀ l : List (Fin r), l.length ≤ 2 * m + 1 →
        (Even (m + l.length) → φ l ∈ L') ∧ (¬ Even (m + l.length) → φ l ∈ R')) ∧
      (∀ l : List (Fin r), l.length ≤ 2 * m + 1 →
        (symmDiff (φ l) (φ [])).card = l.length * j) ∧
      (∀ l₁ l₂ : List (Fin r), l₁.length ≤ 2 * m + 1 → l₂.length ≤ 2 * m + 1 →
        φ l₁ = φ l₂ → l₁ = l₂) ∧
      (∀ u : List (Fin r), u.length < 2 * m + 1 → ∀ i : Fin r,
        (Even (m + u.length) → φ u ⊆ φ (u ++ [i]) ∧ (φ (u ++ [i])).card = (φ u).card + j) ∧
        (¬ Even (m + u.length) → φ (u ++ [i]) ⊆ φ u ∧ (φ u).card = (φ (u ++ [i])).card + j) ∧
        (symmDiff (φ u) (φ (u ++ [i]))).card = j ∧
        Disjoint (symmDiff (φ u) (φ (u ++ [i]))) (symmDiff (φ u) (φ []))) ∧
      (∀ u : List (Fin r), u.length < 2 * m + 1 → ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ →
        Disjoint (symmDiff (φ u) (φ (u ++ [i₁]))) (symmDiff (φ u) (φ (u ++ [i₂])))) := by
  classical
  let F_root : Finset (Fin n) := if Even m then hL'.choose else hR'.choose
  have hroot_mem : (Even (m + 0) → F_root ∈ L') ∧ (¬ Even (m + 0) → F_root ∈ R') := by
    dsimp only [F_root]; simp only [𝓼]
    split_ifs with hm
    · exact ⟨fun _ => hL'.choose_spec, fun h => absurd hm h⟩
    · exact ⟨fun h => absurd h hm, fun _ => hR'.choose_spec⟩
  have hstep_ind : ∀ D ≤ 2 * m + 1,
      ∃ φ : List (Fin r) → Finset (Fin n),
        φ [] = F_root ∧
        (∀ l : List (Fin r), l.length ≤ D →
          (Even (m + l.length) → φ l ∈ L') ∧ (¬ Even (m + l.length) → φ l ∈ R')) ∧
        (∀ l : List (Fin r), l.length ≤ D →
          (symmDiff (φ l) F_root).card = l.length * j) ∧
        (∀ d ≤ D, ∀ l₁ l₂ : List (Fin r), l₁.length = d → l₂.length = d → φ l₁ = φ l₂ → l₁ = l₂) ∧
        (∀ u : List (Fin r), u.length < D → ∀ i : Fin r,
          (Even (m + u.length) → φ u ⊆ φ (u ++ [i]) ∧ (φ (u ++ [i])).card = (φ u).card + j) ∧
          (¬ Even (m + u.length) → φ (u ++ [i]) ⊆ φ u ∧ (φ u).card = (φ (u ++ [i])).card + j) ∧
          (symmDiff (φ u) (φ (u ++ [i]))).card = j ∧
          Disjoint (symmDiff (φ u) (φ (u ++ [i]))) (symmDiff (φ u) F_root)) ∧
        (∀ u : List (Fin r), u.length < D → ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ →
          Disjoint (symmDiff (φ u) (φ (u ++ [i₁]))) (symmDiff (φ u) (φ (u ++ [i₂])))) := by
    intro D
    induction D with
    | zero =>
      intro _
      refine ⟨fun _ => F_root, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro l hl; rw [𝓮.mp (𝔟 hl)]; exact hroot_mem
      · intro l hl; rw [𝔟 hl]; simp
      · intro d hd l₁ l₂ h1 h2 _; rw [𝔟 hd] at h1 h2
        rw [𝓮.mp h1, 𝓮.mp h2]
      · intro u hu; omega
      · intro u hu; omega
    | succ d ih =>
      intro hd_le
      rcases ih (by omega) with ⟨φ, hφ0, hmem, hsd, hinj_d, hedge, hsib⟩
      -- For each u : Fin d → Fin r, extract k₀ pairwise-disjoint good neighbors
      let Nbrs : (Fin d → Fin r) → Finset (Finset (Fin n)) := fun v =>
        let u := 𝒨 v
        if Even (m + d) then R'.filter (fun Y => φ u ⊆ Y ∧ Y.card = (φ u).card + j)
        else L'.filter (fun X => X ⊆ φ u ∧ (φ u).card = X.card + j)
      have hgood_ex : ∀ v : Fin d → Fin r,
          ∃ G ⊆ Nbrs v, G.card = k₀ ∧
            (∀ Y ∈ G, Disjoint (symmDiff (φ (𝒨 v)) Y) (symmDiff (φ (𝒨 v)) F_root)) ∧
            𝔿 (↑G) (fun Y₁ Y₂ =>
              Disjoint (symmDiff (φ (𝒨 v)) Y₁) (symmDiff (φ (𝒨 v)) Y₂)) := by
        intro v
        set u := 𝒨 v
        have hu_len : u.length = d := 𝒰
        have hsd_u : (symmDiff (φ u) F_root).card = d * j := by rw [← hu_len]; exact hsd u (by omega)
        have hsd_nbr : ∀ Y ∈ Nbrs v, (symmDiff (φ u) Y).card = j := by
          intro Y hY
          dsimp only [Nbrs] at hY
          split_ifs at hY with hev
          · have ⟨hsub, hcard⟩ := (𝒜.mp hY).2
            have heq : symmDiff (φ u) Y = Y \ φ u := by
              ext a; simp only [𝒷, 𝒞]
              exact ⟨fun h => h.elim (fun h1 => absurd (hsub h1.1) h1.2) id, Or.inr⟩
            rw [heq, 𝒪 hsub]; omega
          · have ⟨hsub, hcard⟩ := (𝒜.mp hY).2
            have heq : symmDiff (φ u) Y = φ u \ Y := by
              ext a; simp only [𝒷, 𝒞]
              exact ⟨fun h => h.elim id (fun h1 => absurd (hsub h1.1) h1.2), Or.inl⟩
            rw [heq, 𝒪 hsub]; omega
        have hbig : ((symmDiff (φ u) F_root).card + k₀ * j) * n ^ (j - 1) < (Nbrs v).card := by
          rw [hsd_u]
          have hle1 : (d * j + k₀ * j) * n ^ (j - 1) ≤
              (2 * m + 1) * j * n ^ (j - 1) + k₀ * j * n ^ (j - 1) := by
            rw [add_mul]
            exact 𝕢
              (𝓆 _ (𝓆 j (by omega))) _
          dsimp only [Nbrs]
          split_ifs with hev
          · exact lt_of_le_of_lt hle1 (hdegL (φ u) ((hmem u (by omega)).1 (hu_len ▸ hev)))
          · exact lt_of_le_of_lt hle1 (hdegR (φ u) ((hmem u (by omega)).2 (hu_len ▸ hev)))
        exact greedy_disjoint_nbrs hj (φ u) (Nbrs v) hsd_nbr (symmDiff (φ u) F_root) k₀ hbig
      let Ngood : (Fin d → Fin r) → Finset (Finset (Fin n)) := fun v => (hgood_ex v).choose
      have hNgood_sub : ∀ v, Ngood v ⊆ Nbrs v := fun v => (hgood_ex v).choose_spec.1
      have hNgood_card : ∀ v, (Ngood v).card = k₀ := fun v => (hgood_ex v).choose_spec.2.1
      have hNgood_disj : ∀ v, ∀ Y ∈ Ngood v,
          Disjoint (symmDiff (φ (𝒨 v)) Y) (symmDiff (φ (𝒨 v)) F_root) :=
        fun v => (hgood_ex v).choose_spec.2.2.1
      have hNgood_pair : ∀ v, 𝔿 (↑(Ngood v)) (fun Y₁ Y₂ =>
          Disjoint (symmDiff (φ (𝒨 v)) Y₁) (symmDiff (φ (𝒨 v)) Y₂)) :=
        fun v => (hgood_ex v).choose_spec.2.2.2
      -- Right-degree bound for Hall: each Y lies in at most 2 ^ ((d + 1) * j) sets Ngood v
      have hright_deg : ∀ Y : Finset (Fin n),
          (𝒠.filter (fun v : Fin d → Fin r => Y ∈ Ngood v)).card ≤ 2 ^ ((d + 1) * j) := by
        intro Y
        by_cases hemp : (𝒠.filter (fun v : Fin d → Fin r => Y ∈ Ngood v)).card = 0
        · rw [hemp]; exact 𝒯 _
        · rcases 𝕯.mp (𝓺 hemp) with ⟨v₀, hv₀⟩
          have hv₀Y : Y ∈ Ngood v₀ := (𝒜.mp hv₀).2
          have hY_sd_card : (symmDiff Y F_root).card = (d + 1) * j := by
            have hdisj := hNgood_disj v₀ Y hv₀Y
            have hsd1 : (symmDiff (φ (𝒨 v₀)) Y).card = j := by
              have hY' := hNgood_sub v₀ hv₀Y
              dsimp only [Nbrs] at hY'
              split_ifs at hY' with hev
              · have ⟨hsub, hcard⟩ := (𝒜.mp hY').2
                have heq : symmDiff (φ (𝒨 v₀)) Y = Y \ φ (𝒨 v₀) := by
                  ext a; simp only [𝒷, 𝒞]
                  exact ⟨fun h => h.elim (fun h1 => absurd (hsub h1.1) h1.2) id, Or.inr⟩
                rw [heq, 𝒪 hsub]; omega
              · have ⟨hsub, hcard⟩ := (𝒜.mp hY').2
                have heq : symmDiff (φ (𝒨 v₀)) Y = φ (𝒨 v₀) \ Y := by
                  ext a; simp only [𝒷, 𝒞]
                  exact ⟨fun h => h.elim id (fun h1 => absurd (hsub h1.1) h1.2), Or.inl⟩
                rw [heq, 𝒪 hsub]; omega
            have hsd2 : (symmDiff (φ (𝒨 v₀)) F_root).card = d * j := by
              have := hsd (𝒨 v₀) (by rw [𝒰])
              simpa [𝒰] using this
            rw [symmDiff_assoc_eq (φ (𝒨 v₀)) Y F_root,
                symmDiff_eq_union_of_disjoint hdisj, 𝓠 hdisj, hsd1, hsd2]
            ring
          -- Inject into (symmDiff Y F_root).powerset
          let f : (Fin d → Fin r) → Finset (Fin n) := fun v => symmDiff (φ (𝒨 v)) F_root
          have hf_inj : 𝓗 f := by
            intro v₁ v₂ heq
            have hφ_eq : φ (𝒨 v₁) = φ (𝒨 v₂) := by
              have := congrArg (fun S => symmDiff F_root S) heq
              simpa [f, symmDiff_comm _ F_root, symmDiff_cancel_left] using this
            have hl_eq := hinj_d d (le_refl d) (𝒨 v₁) (𝒨 v₂)
              𝒰 𝒰 hφ_eq
            exact 𝔎 hl_eq
          have hf_sub : (𝒠.filter (fun v : Fin d → Fin r => Y ∈ Ngood v)).image f ⊆
              (symmDiff Y F_root).powerset := by
            intro S hS
            rcases 𝒡.mp hS with ⟨v, hv, rfl⟩
            have hvY : Y ∈ Ngood v := (𝒜.mp hv).2
            rw [𝔉]
            rw [symmDiff_assoc_eq (φ (𝒨 v)) Y F_root,
                symmDiff_eq_union_of_disjoint (hNgood_disj v Y hvY)]
            exact 𝓬
          calc (𝒠.filter (fun v : Fin d → Fin r => Y ∈ Ngood v)).card
              = ((𝒠.filter (fun v : Fin d → Fin r => Y ∈ Ngood v)).image f).card :=
                (𝒸 _ hf_inj).symm
            _ ≤ (symmDiff Y F_root).powerset.card := 𝒤 hf_sub
            _ = 2 ^ ((d + 1) * j) := by rw [Đ, hY_sd_card]
      -- Apply Hall's Marriage Theorem to t (v, i) := Ngood v
      have hhall_cond : ∀ S : Finset ((Fin d → Fin r) × Fin r),
          S.card ≤ (S.biUnion (fun p => Ngood p.1)).card := by
        intro S
        let πS := S.image Prod.fst
        let U := πS.biUnion Ngood
        have hU_eq : S.biUnion (fun p => Ngood p.1) = U := by
          ext Y; simp only [U, πS, 𝒬, 𝒡]
          constructor
          · rintro ⟨⟨v, i⟩, hvi, hY⟩; exact ⟨v, ⟨⟨v, i⟩, hvi, rfl⟩, hY⟩
          · rintro ⟨v, ⟨⟨v', i⟩, hvi, rfl⟩, hY⟩; exact ⟨⟨v', i⟩, hvi, hY⟩
        rw [hU_eq]
        have hS_le : S.card ≤ πS.card * r := by
          have hsub : S ⊆ πS ×ˢ (𝒠 : Finset (Fin r)) := by
            intro p hp
            exact 𝓄.mpr ⟨𝒡.mpr ⟨p, hp, rfl⟩, 𝒣 _⟩
          calc S.card ≤ (πS ×ˢ (𝒠 : Finset (Fin r))).card := 𝒤 hsub
            _ = πS.card * r := by simp [𝔊, 𝒵]
        -- Double counting edges between πS and U
        have hdc : πS.card * k₀ ≤ U.card * 2 ^ ((d + 1) * j) := by
          calc πS.card * k₀
              = ∑ v ∈ πS, (Ngood v).card := by
                  rw [𝒲 rfl (fun v _ => hNgood_card v), 𝒱, smul_eq_mul]
            _ = ∑ v ∈ πS, ∑ Y ∈ U, if Y ∈ Ngood v then 1 else 0 := by
                  refine 𝒲 rfl fun v hv => ?_
                  rw [← 𝓥]
                  congr 1; ext Y
                  simp only [𝒜]
                  exact ⟨fun hY => ⟨𝒬.mpr ⟨v, hv, hY⟩, hY⟩, fun h => h.2⟩
            _ = ∑ Y ∈ U, ∑ v ∈ πS, if Y ∈ Ngood v then 1 else 0 := 𝔚
            _ ≤ ∑ _Y ∈ U, 2 ^ ((d + 1) * j) := by
                  refine 𝒳 fun Y _ => ?_
                  rw [← 𝓥]
                  exact (𝒤 (𝕂 _ (𝓅 _))).trans
                    (hright_deg Y)
            _ = U.card * 2 ^ ((d + 1) * j) := by rw [𝒱, smul_eq_mul]
        have hpow_le : 2 ^ ((d + 1) * j) ≤ 2 ^ ((2 * m + 1) * j) := 𝕠 (by norm_num) (𝓆 j hd_le)
        have hpow_pos : 0 < 2 ^ ((d + 1) * j) := by positivity
        have hmul : S.card * 2 ^ ((d + 1) * j) ≤ U.card * 2 ^ ((d + 1) * j) := by
          calc S.card * 2 ^ ((d + 1) * j)
              ≤ (πS.card * r) * 2 ^ ((d + 1) * j) := 𝓆 _ hS_le
            _ = πS.card * (r * 2 ^ ((d + 1) * j)) := by ring
            _ ≤ πS.card * (r * 2 ^ ((2 * m + 1) * j)) := 𝓣 _ (𝓣 r hpow_le)
            _ ≤ πS.card * k₀ := 𝓣 _ hhall
            _ ≤ U.card * 2 ^ ((d + 1) * j) := hdc
        exact 𝔔 hmul hpow_pos
      rcases (Ė
        (fun p : (Fin d → Fin r) × Fin r => Ngood p.1)).mp hhall_cond with ⟨g, hg_inj, hg_mem⟩
      -- Define φ₁ extending φ to depth d + 1
      let φ₁ : List (Fin r) → Finset (Fin n) := fun l =>
        if hl : l.length = d + 1 then
          g (fun k : Fin d => l[k.val]'(by omega), l[d]'(by omega))
        else φ l
      have hφ₁_le : ∀ l : List (Fin r), l.length ≤ d → φ₁ l = φ l := fun l hl => by
        simp [φ₁, show l.length ≠ d + 1 by omega]
      have hφ₁_snoc : ∀ (u : List (Fin r)) (hu : u.length = d) (i : Fin r),
          φ₁ (u ++ [i]) = g (fun k : Fin d => u[k.val]'(by omega), i) := by
        intro u hu i
        have hlen : (u ++ [i]).length = d + 1 := by simp [hu]
        simp only [φ₁, hlen, ↓reduceDIte]
        congr 1; apply Prod.ext
        · ext k; simp [Ĺ (show k.val < u.length by omega)]
        · simp [ĸ (show u.length ≤ d by omega), hu]
      have hofFn_eq : ∀ (u : List (Fin r)) (hu : u.length = d), 𝒨 (fun k : Fin d => u[k.val]'(by omega)) = u := by
        intro u hu
        apply 𝔙
        · simp [hu]
        · intro k h1 h2; simp
      have hnew_edge : ∀ (u : List (Fin r)) (hu : u.length = d) (i : Fin r),
          (Even (m + d) → φ u ⊆ φ₁ (u ++ [i]) ∧ (φ₁ (u ++ [i])).card = (φ u).card + j) ∧
          (¬ Even (m + d) → φ₁ (u ++ [i]) ⊆ φ u ∧ (φ u).card = (φ₁ (u ++ [i])).card + j) ∧
          (symmDiff (φ u) (φ₁ (u ++ [i]))).card = j ∧
          Disjoint (symmDiff (φ u) (φ₁ (u ++ [i]))) (symmDiff (φ u) F_root) ∧
          (Even (m + (d + 1)) → φ₁ (u ++ [i]) ∈ L') ∧
          (¬ Even (m + (d + 1)) → φ₁ (u ++ [i]) ∈ R') := by
        intro u hu i
        let v : Fin d → Fin r := fun k => u[k.val]'(by omega)
        have hv_eq : 𝒨 v = u := hofFn_eq u hu
        have hg_in : φ₁ (u ++ [i]) ∈ Ngood v := by
          rw [hφ₁_snoc u hu i]; exact hg_mem (v, i)
        have hg_nbr : φ₁ (u ++ [i]) ∈ Nbrs v := hNgood_sub v hg_in
        have hdisj : Disjoint (symmDiff (φ u) (φ₁ (u ++ [i]))) (symmDiff (φ u) F_root) := by
          simpa [hv_eq] using hNgood_disj v _ hg_in
        dsimp only [Nbrs] at hg_nbr
        rw [hv_eq] at hg_nbr
        by_cases hev : Even (m + d)
        · rw [if_pos hev] at hg_nbr
          have ⟨hRmem, hsub, hcard⟩ := 𝒜.mp hg_nbr
          have hnev1 : ¬ Even (m + (d + 1)) := by
            rw [← add_assoc, 𝓋]; exact not_not.mpr hev
          have hsd_j : (symmDiff (φ u) (φ₁ (u ++ [i]))).card = j := by
            have heq : symmDiff (φ u) (φ₁ (u ++ [i])) = φ₁ (u ++ [i]) \ φ u := by
              ext a; simp only [𝒷, 𝒞]
              exact ⟨fun h => h.elim (fun h1 => absurd (hsub h1.1) h1.2) id, Or.inr⟩
            rw [heq, 𝒪 hsub]; omega
          exact ⟨fun _ => ⟨hsub, hcard⟩, fun h => absurd hev h, hsd_j, hdisj,
            fun h => absurd h hnev1, fun _ => hRmem⟩
        · rw [if_neg hev] at hg_nbr
          have ⟨hLmem, hsub, hcard⟩ := 𝒜.mp hg_nbr
          have hev1 : Even (m + (d + 1)) := by
            rw [← add_assoc, 𝓋]; exact hev
          have hsd_j : (symmDiff (φ u) (φ₁ (u ++ [i]))).card = j := by
            have heq : symmDiff (φ u) (φ₁ (u ++ [i])) = φ u \ φ₁ (u ++ [i]) := by
              ext a; simp only [𝒷, 𝒞]
              exact ⟨fun h => h.elim id (fun h1 => absurd (hsub h1.1) h1.2), Or.inl⟩
            rw [heq, 𝒪 hsub]; omega
          exact ⟨fun h => absurd h hev, fun _ => ⟨hsub, hcard⟩, hsd_j, hdisj,
            fun _ => hLmem, fun h => absurd hev1 h⟩
      refine ⟨φ₁, by rw [hφ₁_le [] (𝒯 _), hφ0], ?_, ?_, ?_, ?_, ?_⟩
      · intro l hl
        by_cases hle : l.length ≤ d
        · rw [hφ₁_le l hle]; exact hmem l hle
        · have hl1 : l.length = d + 1 := by omega
          have hdecomp : l = l.take d ++ [l[d]'(by omega)] := by
            have := list_take_append_singleton (l := l) (k := d) (by omega)
            rwa [← hl1, 𝓘] at this
          have htake_len : (l.take d).length = d := by rw [𝒭]; omega
          have hne := hnew_edge (l.take d) htake_len (l[d]'(by omega))
          rw [hl1, hdecomp]
          exact ⟨hne.2.2.2.2.1, hne.2.2.2.2.2⟩
      · intro l hl
        by_cases hle : l.length ≤ d
        · rw [hφ₁_le l hle]; exact hsd l hle
        · have hl1 : l.length = d + 1 := by omega
          have hdecomp : l = l.take d ++ [l[d]'(by omega)] := by
            have := list_take_append_singleton (l := l) (k := d) (by omega)
            rwa [← hl1, 𝓘] at this
          have htake_len : (l.take d).length = d := by rw [𝒭]; omega
          have hne := hnew_edge (l.take d) htake_len (l[d]'(by omega))
          have hsd_u : (symmDiff (φ (l.take d)) F_root).card = d * j := by
            simpa [htake_len] using hsd (l.take d) (by omega)
          rw [hl1, hdecomp, symmDiff_assoc_eq (φ (l.take d)) (φ₁ (l.take d ++ [l[d]'(by omega)])) F_root,
              symmDiff_eq_union_of_disjoint hne.2.2.2.1, 𝓠 hne.2.2.2.1, hne.2.2.1, hsd_u]
          ring
      · intro d' hd' l₁ l₂ h1 h2 heq
        by_cases hle : d' ≤ d
        · rw [hφ₁_le l₁ (by omega), hφ₁_le l₂ (by omega)] at heq
          exact hinj_d d' hle l₁ l₂ h1 h2 heq
        · have hd'eq : d' = d + 1 := by omega
          subst hd'eq
          simp only [φ₁, h1, h2, ↓reduceDIte] at heq
          have hp := hg_inj heq
          apply 𝔙 (by omega)
          intro idx hi1 hi2
          by_cases hlt : idx < d
          · exact congrFun (congrArg Prod.fst hp) ⟨idx, hlt⟩
          · have hidx_eq : idx = d := by omega
            subst hidx_eq; exact congrArg Prod.snd hp
      · intro u hu i
        by_cases hlt : u.length < d
        · rw [hφ₁_le u (by omega), hφ₁_le (u ++ [i]) (by simp; omega)]
          exact hedge u hlt i
        · have hu_eq : u.length = d := by omega
          rw [hφ₁_le u (by omega), hu_eq]
          have hne := hnew_edge u hu_eq i
          exact ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1⟩
      · intro u hu i₁ i₂ hne12
        by_cases hlt : u.length < d
        · rw [hφ₁_le u (by omega), hφ₁_le (u ++ [i₁]) (by simp; omega),
              hφ₁_le (u ++ [i₂]) (by simp; omega)]
          exact hsib u hlt i₁ i₂ hne12
        · have hu_eq : u.length = d := by omega
          rw [hφ₁_le u (by omega)]
          let v : Fin d → Fin r := fun k => u[k.val]'(by omega)
          have hv_eq : 𝒨 v = u := hofFn_eq u hu_eq
          have h1 : φ₁ (u ++ [i₁]) ∈ Ngood v := by rw [hφ₁_snoc u hu_eq i₁]; exact hg_mem (v, i₁)
          have h2 : φ₁ (u ++ [i₂]) ∈ Ngood v := by rw [hφ₁_snoc u hu_eq i₂]; exact hg_mem (v, i₂)
          have hne_val : φ₁ (u ++ [i₁]) ≠ φ₁ (u ++ [i₂]) := by
            rw [hφ₁_snoc u hu_eq i₁, hφ₁_snoc u hu_eq i₂]
            intro heq
            exact hne12 (congrArg Prod.snd (hg_inj heq))
          simpa [hv_eq] using hNgood_pair v h1 h2 hne_val
  rcases hstep_ind (2 * m + 1) (le_refl _) with ⟨φ, hφ0, hmem, hsd, hinj_d, hedge, hsib⟩
  refine ⟨φ, hmem, fun l hl => by rw [hφ0]; exact hsd l hl, ?_,
    fun u hu i => by rw [hφ0]; exact hedge u hu i, hsib⟩
  intro l₁ l₂ h1 h2 heq
  have hlen_eq : l₁.length = l₂.length := by
    have hsd1 := hsd l₁ h1
    have hsd2 := hsd l₂ h2
    rw [heq] at hsd1
    have : l₁.length * j = l₂.length * j := hsd1.symm.trans hsd2
    exact Nat.eq_of_mul_eq_mul_right hj this
  exact hinj_d l₁.length h1 l₁ l₂ rfl hlen_eq.symm heq

/-- Along any root-to-node path `b <+: v` in `T_Q`, decompose `φ v = (φ b \ remUnion) ∪ addUnion`. -/
private def pathAddUnion {n r : ℕ} (m : ℕ) (φ : List (Fin r) → Finset (Fin n))
    (b v : List (Fin r)) : Finset (Fin n) :=
  (𝒩 (v.length - b.length)).biUnion fun k =>
    if Even (m + b.length + k) then
      symmDiff (φ (v.take (b.length + k))) (φ (v.take (b.length + k + 1)))
    else ∅

private def pathRemUnion {n r : ℕ} (m : ℕ) (φ : List (Fin r) → Finset (Fin n))
    (b v : List (Fin r)) : Finset (Fin n) :=
  (𝒩 (v.length - b.length)).biUnion fun k =>
    if ¬ Even (m + b.length + k) then
      symmDiff (φ (v.take (b.length + k))) (φ (v.take (b.length + k + 1)))
    else ∅

private lemma path_edges_pairwise_disjoint {n m r : ℕ}
    {φ : List (Fin r) → Finset (Fin n)}
    (hedge : ∀ u : List (Fin r), u.length < 2 * m + 1 → ∀ i : Fin r,
      Disjoint (symmDiff (φ u) (φ (u ++ [i]))) (symmDiff (φ u) (φ [])))
    {v : List (Fin r)} (hv : v.length ≤ 2 * m + 1) {k₁ k₂ : ℕ}
    (hk1 : k₁ < k₂) (hk2 : k₂ < v.length) :
    Disjoint (symmDiff (φ (v.take k₁)) (φ (v.take (k₁ + 1))))
             (symmDiff (φ (v.take k₂)) (φ (v.take (k₂ + 1)))) := by
  -- Prove by induction on d := k₂ - k₁ that symmDiff (φ (v.take k₁)) (φ (v.take (k₁+1))) ⊆ symmDiff (φ (v.take k₂)) (φ [])
  have hsub_all : ∀ d : ℕ, k₁ + 1 + d ≤ v.length →
      symmDiff (φ (v.take k₁)) (φ (v.take (k₁ + 1))) ⊆ symmDiff (φ (v.take (k₁ + 1 + d))) (φ []) := by
    intro d
    induction d with
    | zero =>
      intro hle
      have htake : v.take (k₁ + 1) = v.take k₁ ++ [v[k₁]'(by omega)] :=
        list_take_append_singleton (by omega)
      have hdisj := hedge (v.take k₁) (by rw [𝒭]; omega) (v[k₁]'(by omega))
      rw [← htake] at hdisj
      rw [𝓼, symmDiff_assoc_eq (φ (v.take k₁)) (φ (v.take (k₁ + 1))) (φ []),
          symmDiff_eq_union_of_disjoint hdisj]
      exact 𝕇
    | succ d ih =>
      intro hle
      have hprev := ih (by omega)
      set idx := k₁ + 1 + d
      have htake : v.take (idx + 1) = v.take idx ++ [v[idx]'(by omega)] :=
        list_take_append_singleton (by omega)
      have hdisj := hedge (v.take idx) (by rw [𝒭]; omega) (v[idx]'(by omega))
      rw [← htake] at hdisj
      rw [show k₁ + 1 + (d + 1) = idx + 1 by omega,
          symmDiff_assoc_eq (φ (v.take idx)) (φ (v.take (idx + 1))) (φ []),
          symmDiff_eq_union_of_disjoint hdisj]
      exact hprev.trans 𝓬
  have hsub := hsub_all (k₂ - (k₁ + 1)) (by omega)
  rw [show k₁ + 1 + (k₂ - (k₁ + 1)) = k₂ by omega] at hsub
  have htake2 : v.take (k₂ + 1) = v.take k₂ ++ [v[k₂]'(by omega)] :=
    list_take_append_singleton (by omega)
  have hdisj2 := hedge (v.take k₂) (by rw [𝒭]; omega) (v[k₂]'(by omega))
  rw [← htake2] at hdisj2
  exact (𝒶 hsub hdisj2).symm

private lemma path_decomp {n m j r : ℕ}
    {φ : List (Fin r) → Finset (Fin n)}
    (hedge : ∀ u : List (Fin r), u.length < 2 * m + 1 → ∀ i : Fin r,
      (Even (m + u.length) → φ u ⊆ φ (u ++ [i]) ∧ (φ (u ++ [i])).card = (φ u).card + j) ∧
      (¬ Even (m + u.length) → φ (u ++ [i]) ⊆ φ u ∧ (φ u).card = (φ (u ++ [i])).card + j) ∧
      (symmDiff (φ u) (φ (u ++ [i]))).card = j ∧
      Disjoint (symmDiff (φ u) (φ (u ++ [i]))) (symmDiff (φ u) (φ [])))
    {b v : List (Fin r)} (hbv : b <+: v) (hv : v.length ≤ 2 * m + 1) :
    Disjoint (pathAddUnion m φ b v) (φ b) ∧
    pathRemUnion m φ b v ⊆ φ b ∧
    φ v = (φ b \ pathRemUnion m φ b v) ∪ pathAddUnion m φ b v := by
  have htake_b : v.take b.length = b := by
    rcases hbv with ⟨rest, rfl⟩; simp
  have hb_le : b.length ≤ v.length := hbv.length_le
  have haux : ∀ d ≤ v.length - b.length,
      Disjoint (pathAddUnion m φ b (v.take (b.length + d))) (φ b) ∧
      pathRemUnion m φ b (v.take (b.length + d)) ⊆ φ b ∧
      φ (v.take (b.length + d)) =
        (φ b \ pathRemUnion m φ b (v.take (b.length + d))) ∪
          pathAddUnion m φ b (v.take (b.length + d)) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [𝓼, htake_b, pathAddUnion, pathRemUnion, Nat.sub_self, 𝖛, ĕ, ď, 𝕝, 𝖙, 𝔱, and_self]
    | succ d ih =>
      intro hd
      rcases ih (by omega) with ⟨hA_disj, hR_sub, hφ_eq⟩
      set u := v.take (b.length + d)
      set u' := v.take (b.length + d + 1)
      have hu_len : u.length = b.length + d := by rw [𝒭]; omega
      have hu'_len : u'.length = b.length + d + 1 := by rw [𝒭]; omega
      have hu'_eq : u' = u ++ [v[b.length + d]'(by omega)] :=
        list_take_append_singleton (by omega)
      set E_d := symmDiff (φ u) (φ u')
      -- E_d is disjoint from all previous edges along b → u, hence disjoint from pathAddUnion b u and pathRemUnion b u
      have hEd_disj_prev : ∀ k < d,
          Disjoint E_d (symmDiff (φ (v.take (b.length + k))) (φ (v.take (b.length + k + 1)))) := by
        intro k hk
        exact (path_edges_pairwise_disjoint (fun u hu i => (hedge u hu i).2.2.2) hv
          (by omega : b.length + k < b.length + d) (by omega)).symm
      have hAu_eq : pathAddUnion m φ b u =
          (𝒩 d).biUnion (fun k => if Even (m + b.length + k) then
            symmDiff (φ (v.take (b.length + k))) (φ (v.take (b.length + k + 1))) else ∅) := by
        unfold pathAddUnion
        rw [hu_len, show b.length + d - b.length = d by omega]
        refine 𝔄 rfl fun k hk => ?_
        have hk' := 𝒥.mp hk
        simp only [u, 𝓢, 𝒿 (by omega : b.length + k ≤ b.length + d), 𝒿 (by omega : b.length + k + 1 ≤ b.length + d)]
      have hRu_eq : pathRemUnion m φ b u =
          (𝒩 d).biUnion (fun k => if ¬ Even (m + b.length + k) then
            symmDiff (φ (v.take (b.length + k))) (φ (v.take (b.length + k + 1))) else ∅) := by
        unfold pathRemUnion
        rw [hu_len, show b.length + d - b.length = d by omega]
        refine 𝔄 rfl fun k hk => ?_
        have hk' := 𝒥.mp hk
        simp only [u, 𝓢, 𝒿 (by omega : b.length + k ≤ b.length + d), 𝒿 (by omega : b.length + k + 1 ≤ b.length + d)]
      have hAu'_eq : pathAddUnion m φ b u' =
          pathAddUnion m φ b u ∪ (if Even (m + b.length + d) then E_d else ∅) := by
        rw [hAu_eq]
        unfold pathAddUnion
        rw [hu'_len, show b.length + d + 1 - b.length = d + 1 by omega, 𝕕, 𝕑, 𝕣]
        congr 1
        · refine 𝔄 rfl fun k hk => ?_
          have hk' := 𝒥.mp hk
          simp only [u', 𝓢, 𝒿 (by omega : b.length + k ≤ b.length + d + 1), 𝒿 (by omega : b.length + k + 1 ≤ b.length + d + 1)]
        · simp only [u', 𝓢, 𝒿 (by omega : b.length + d ≤ b.length + d + 1), 𝒿 (le_refl (b.length + d + 1)), E_d, u]
      have hRu'_eq : pathRemUnion m φ b u' =
          pathRemUnion m φ b u ∪ (if ¬ Even (m + b.length + d) then E_d else ∅) := by
        rw [hRu_eq]
        unfold pathRemUnion
        rw [hu'_len, show b.length + d + 1 - b.length = d + 1 by omega, 𝕕, 𝕑, 𝕣]
        congr 1
        · refine 𝔄 rfl fun k hk => ?_
          have hk' := 𝒥.mp hk
          simp only [u', 𝓢, 𝒿 (by omega : b.length + k ≤ b.length + d + 1), 𝒿 (by omega : b.length + k + 1 ≤ b.length + d + 1)]
        · simp only [u', 𝓢, 𝒿 (by omega : b.length + d ≤ b.length + d + 1), 𝒿 (le_refl (b.length + d + 1)), E_d, u]
      have hEd_disj_A : Disjoint E_d (pathAddUnion m φ b u) := by
        rw [hAu_eq, 𝓎]
        intro k hk
        split_ifs
        · exact hEd_disj_prev k (𝒥.mp hk)
        · exact 𝓑 _
      have hEd_disj_R : Disjoint E_d (pathRemUnion m φ b u) := by
        rw [hRu_eq, 𝓎]
        intro k hk
        split_ifs
        · exact 𝓑 _
        · exact hEd_disj_prev k (𝒥.mp hk)
      have he_info := hedge u (by omega) (v[b.length + d]'(by omega))
      rw [← hu'_eq, hu_len, ← add_assoc] at he_info
      change Disjoint (pathAddUnion m φ b u') (φ b) ∧
        pathRemUnion m φ b u' ⊆ φ b ∧
        φ u' = (φ b \ pathRemUnion m φ b u') ∪ pathAddUnion m φ b u'
      rw [hAu'_eq, hRu'_eq]
      by_cases hev : Even (m + b.length + d)
      · simp only [hev, ↓reduceIte, not_true_eq_false, 𝔱]
        have hsub : φ u ⊆ φ u' := (he_info.1 hev).1
        have hEd_eq : E_d = φ u' \ φ u := by
          ext a; simp only [E_d, 𝒷, 𝒞]
          exact ⟨fun h => h.elim (fun h1 => absurd (hsub h1.1) h1.2) id, Or.inr⟩
        have hEd_disj_b : Disjoint E_d (φ b) := by
          rw [𝒦]; intro a haE hab
          have ha_notu : a ∉ φ u := by rw [hEd_eq] at haE; exact (𝒞.mp haE).2
          have ha_inR : a ∈ pathRemUnion m φ b u := by
            by_contra hnr
            apply ha_notu
            rw [hφ_eq]; exact 𝓦 _ (𝒞.mpr ⟨hab, hnr⟩)
          exact 𝒦.mp hEd_disj_R haE ha_inR
        refine ⟨Č.mpr ⟨hA_disj, hEd_disj_b⟩, hR_sub, ?_⟩
        ext a
        have hφu' : φ u' = φ u ∪ E_d := by
          rw [hEd_eq, 𝖎 hsub]
        rw [hφu', hφ_eq]; simp [𝒽]
      · simp only [hev, ↓reduceIte, not_false_eq_true, 𝔱]
        have hsub : φ u' ⊆ φ u := (he_info.2.1 hev).1
        have hEd_eq : E_d = φ u \ φ u' := by
          ext a; simp only [E_d, 𝒷, 𝒞]
          exact ⟨fun h => h.elim id (fun h1 => absurd (hsub h1.1) h1.2), Or.inl⟩
        have hEd_sub_b : E_d ⊆ φ b := by
          intro a haE
          have ha_u : a ∈ φ u := by rw [hEd_eq] at haE; exact (𝒞.mp haE).1
          rw [hφ_eq, 𝒽] at ha_u
          rcases ha_u with h1 | h2
          · exact (𝒞.mp h1).1
          · exact absurd h2 (𝒦.mp hEd_disj_A haE)
        refine ⟨hA_disj, 𝖍 hR_sub hEd_sub_b, ?_⟩
        have hφu' : φ u' = φ u \ E_d := by
          ext a; simp only [hEd_eq, 𝒞]
          by_cases h : a ∈ φ u'
          · simp [h, hsub h]
          · simp [h]
        rw [hφu', hφ_eq]
        ext a
        simp only [𝒞, 𝒽]
        have hnotA : a ∈ E_d → a ∉ pathAddUnion m φ b u := fun h => 𝒦.mp hEd_disj_A h
        tauto
  have hfinal := haux (v.length - b.length) (le_refl _)
  rw [show b.length + (v.length - b.length) = v.length by omega, 𝓘] at hfinal
  exact hfinal

set_option maxHeartbeats 1600000 in
/-- Strong-copy criterion for Case I: any good pair `(u, u')` at depth `m` lies in a STRONG copy of `P`. -/
private lemma goodPair_implies_strong_copy {P : Type} [Fintype P] [PartialOrder P]
    (hcard : 3 ≤ 𝒧 P) (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2)
    {x₀ x₁ : P} (hx₀ : isMin x₀) (hx₁ : isMin x₁)
    (q_path : (hasseGraph P).Path x₀ x₁) (hqlen : q_path.1.length = 2 * mMin P) (hm : 1 ≤ mMin P)
    {n j r : ℕ} (hj : 1 ≤ j) (hr_big : 𝒧 P * (j + 1) < r)
    {F : Finset (Finset (Fin n))} {L' R' : Finset (Finset (Fin n))}
    (hL'F : L' ⊆ F) (hR'F : R' ⊆ F)
    {φ : List (Fin r) → Finset (Fin n)}
    (hmem : ∀ l : List (Fin r), l.length ≤ 2 * mMin P + 1 →
      (Even (mMin P + l.length) → φ l ∈ L') ∧ (¬ Even (mMin P + l.length) → φ l ∈ R'))
    (hinj : ∀ l₁ l₂ : List (Fin r), l₁.length ≤ 2 * mMin P + 1 → l₂.length ≤ 2 * mMin P + 1 →
      φ l₁ = φ l₂ → l₁ = l₂)
    (hedge : ∀ u : List (Fin r), u.length < 2 * mMin P + 1 → ∀ i : Fin r,
      (Even (mMin P + u.length) → φ u ⊆ φ (u ++ [i]) ∧ (φ (u ++ [i])).card = (φ u).card + j) ∧
      (¬ Even (mMin P + u.length) → φ (u ++ [i]) ⊆ φ u ∧ (φ u).card = (φ (u ++ [i])).card + j) ∧
      (symmDiff (φ u) (φ (u ++ [i]))).card = j ∧
      Disjoint (symmDiff (φ u) (φ (u ++ [i]))) (symmDiff (φ u) (φ [])))
    (hsib : ∀ u : List (Fin r), u.length < 2 * mMin P + 1 → ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ →
      Disjoint (symmDiff (φ u) (φ (u ++ [i₁]))) (symmDiff (φ u) (φ (u ++ [i₂]))))
    {s : ℕ} (hs : s < mMin P)
    {b u u' : List (Fin r)} (hb : b.length = s) (hu : u.length = mMin P) (hu' : u'.length = mMin P)
    (hbu : b <+: u) (hbu' : b <+: u')
    (hdiff : u[s]'(by omega) ≠ u'[s]'(by omega))
    (hgood1 : ¬ symmDiff (φ b) (φ (b ++ [u'[s]'(by omega)])) ⊆
      (if Even (mMin P + s) then φ u \ φ b else φ b \ φ u))
    (hgood2 : ¬ symmDiff (φ b) (φ (b ++ [u[s]'(by omega)])) ⊆
      (if Even (mMin P + s) then φ u' \ φ b else φ b \ φ u')) :
    ∃ f : P ↪ ↥F,
      Monotone (fun x => (f x).val) ∧
      (∀ x y : P, (f x).val ⊆ (f y).val → x ≤ y) ∧
      (∃ x : P, (f x).val = φ u) ∧ (∃ y : P, (f y).val = φ u') := by
  classical
  set m := mMin P
  let EdgeOk : (List (Fin r) × List (Fin r)) → (List (Fin r) × List (Fin r)) → Prop :=
    fun e₁ e₂ => (symmDiff (φ e₁.1) (φ e₁.2)).card = j → (symmDiff (φ e₂.1) (φ e₂.2)).card = j →
      Disjoint (symmDiff (φ e₁.1) (φ e₁.2)) (symmDiff (φ e₂.1) (φ e₂.2))
  have hEdgeOk_symm : ∀ e₁ e₂, EdgeOk e₁ e₂ → EdgeOk e₂ e₁ := fun _ _ h h2 h1 => (h h1 h2).symm
  have hstep_ok : ∀ (E : Finset (List (Fin r) × List (Fin r))) (v : List (Fin r)),
      E.card < 𝒧 P → v.length < 2 * m + 1 →
      ∃ k : Fin r, (∀ e ∈ E, EdgeOk (v, v ++ [k]) e) ∧ (∀ e ∈ E, e.2 ≠ v ++ [k]) := by
    intro E v hE hv
    let E_real := E.filter (fun e => (symmDiff (φ e.1) (φ e.2)).card = j)
    let U_forbid : Finset (Fin n) := E_real.biUnion (fun e => symmDiff (φ e.1) (φ e.2))
    have hU_card : U_forbid.card ≤ E.card * j := by
      calc U_forbid.card
          ≤ ∑ e ∈ E_real, (symmDiff (φ e.1) (φ e.2)).card := 𝒺
        _ = ∑ _e ∈ E_real, j := 𝒲 rfl fun e he => (𝒜.mp he).2
        _ = E_real.card * j := by rw [𝒱, smul_eq_mul]
        _ ≤ E.card * j := 𝓆 j (𝓧 _ _)
    let Bad1 : Finset (Fin r) := 𝒠.filter (fun k =>
      ¬ Disjoint (symmDiff (φ v) (φ (v ++ [k]))) U_forbid)
    let Bad2 : Finset (Fin r) := 𝒠.filter (fun k => ∃ e ∈ E, e.2 = v ++ [k])
    have hBad1_card : Bad1.card ≤ U_forbid.card := by
      have hex : ∀ k : ↥Bad1, ∃ a ∈ U_forbid, a ∈ symmDiff (φ v) (φ (v ++ [k.1])) := by
        intro ⟨k, hk⟩
        have hnd := (𝒜.mp hk).2
        rw [𝕉] at hnd
        rcases hnd with ⟨a, ha1, ha2⟩
        exact ⟨a, ha2, ha1⟩
      let pick : ↥Bad1 → Fin n := fun k => (hex k).choose
      have hpick_inj : 𝓗 pick := by
        intro k₁ k₂ heq
        by_contra hne
        have hne_val : k₁.1 ≠ k₂.1 := fun h => hne (Subtype.ext h)
        have hdisj := hsib v hv k₁.1 k₂.1 hne_val
        have h1 := (hex k₁).choose_spec.2
        have h2 := (hex k₂).choose_spec.2
        change (hex k₁).choose = (hex k₂).choose at heq
        rw [← heq] at h2
        exact 𝒦.mp hdisj h1 h2
      have hpick_sub : (𝒠 : Finset ↥Bad1).image pick ⊆ U_forbid := by
        intro a ha
        rcases 𝒡.mp ha with ⟨k, _, rfl⟩
        exact (hex k).choose_spec.1
      calc Bad1.card = (𝒠 : Finset ↥Bad1).card := by simp
        _ = ((𝒠           : Finset ↥Bad1).image pick).card :=
            (𝒸 _ hpick_inj).symm
        _ ≤ U_forbid.card := 𝒤 hpick_sub
    have hBad2_card : Bad2.card ≤ E.card := by
      have hinj_snoc : 𝓗 (fun k : Fin r => v ++ [k]) := by
        intro k₁ k₂ heq
        have h1 := 𝕐 heq
        exact List.cons.inj h1 |>.1
      have hsub : Bad2.image (fun k => v ++ [k]) ⊆ E.image Prod.snd := by
        intro l hl
        rcases 𝒡.mp hl with ⟨k, hk, rfl⟩
        rcases (𝒜.mp hk).2 with ⟨e, heE, he2⟩
        exact 𝒡.mpr ⟨e, heE, he2⟩
      calc Bad2.card = (Bad2.image (fun k => v ++ [k])).card :=
            (𝒸 _ hinj_snoc).symm
        _ ≤ (E.image Prod.snd).card := 𝒤 hsub
        _ ≤ E.card := 𝔃
    have htot_lt : (Bad1 ∪ Bad2).card < r := by
      calc (Bad1 ∪ Bad2).card ≤ Bad1.card + Bad2.card := 𝓛 _ _
        _ ≤ E.card * j + E.card := 𝔪 (hBad1_card.trans hU_card) hBad2_card
        _ = E.card * (j + 1) := by ring
        _ ≤ 𝒧 P * (j + 1) := 𝓆 _ (le_of_lt hE)
        _ < r := hr_big
    have hne : ((𝒠 : Finset (Fin r)) \ (Bad1 ∪ Bad2)).Nonempty := by
      rw [𝓇]
      intro hemp
      have hsub : (𝒠 : Finset (Fin r)) ⊆ Bad1 ∪ Bad2 :=
        𝓂.mp hemp
      have := 𝒤 hsub
      simp only [𝓴, 𝒵] at this
      omega
    rcases hne with ⟨k, hk⟩
    have hnot1 : k ∉ Bad1 := fun h => (𝒞.mp hk).2 (𝓦 _ h)
    have hnot2 : k ∉ Bad2 := fun h => (𝒞.mp hk).2 (𝓒 _ h)
    refine ⟨k, ?_, ?_⟩
    · intro e heE _ he_card
      have hdisjU : Disjoint (symmDiff (φ v) (φ (v ++ [k]))) U_forbid := by
        simp only [Bad1, 𝒜, 𝒣, true_and, not_not] at hnot1
        exact hnot1
      exact 𝒶
        (𝓁 (fun e => symmDiff (φ e.1) (φ e.2))
          (𝒜.mpr ⟨heE, he_card⟩)) hdisjU
    · intro e heE he2
      apply hnot2
      exact 𝒜.mpr ⟨𝒣 _, e, heE, he2⟩
  rcases extend_tree_embedding hcard htree hfits hx₀ hx₁ q_path hqlen hm hs hb hu hu' hbu hbu'
    hdiff EdgeOk hEdgeOk_symm hstep_ok with
    ⟨ψ, hψ_w, hψ_t, hψ_t', hψ_inj, hmin_w, hψ_len, hψ_len_le, hψ_par, hψ_spL, hψ_spR, hψ_edge⟩
  set idxW := if Even s then m else m + 1
  set w := q_path.1.getVert idxW
  set Spine : Finset P :=
    (𝒴 (idxW - (m - s)) (idxW + (m - s))).image (fun a => q_path.1.getVert a)
  have hidx_bounds : m - s ≤ idxW ∧ idxW + (m - s) ≤ 2 * m := by
    dsimp only [idxW]
    split_ifs with hs_ev
    · omega
    · have hs1 : 1 ≤ s := by
        by_contra h0; exact hs_ev (by rw [show s = 0 by omega]; exact ⟨0, rfl⟩)
      omega
  -- Parity correspondence: isMin x ↔ Even (m + (ψ x).length)
  have hpar_ψ : ∀ x : P, isMin x ↔ Even (m + (ψ x).length) := by
    intro x
    have h1 := dist_even_iff hcard htree hfits w x
    rw [hψ_len x]
    have hev_add : Even (m + (s + (hasseGraph P).dist w x)) ↔
        (Even (m + s) ↔ Even ((hasseGraph P).dist w x)) := by
      rw [← add_assoc, 𝕺]
    rw [hev_add, ← hmin_w]
    tauto
  -- Cardinality invariance across layers of T_Q
  have hcard_layer : ∃ s₀ : ℕ, ∀ l : List (Fin r), l.length ≤ 2 * m + 1 →
      (Even (m + l.length) → (φ l).card = s₀) ∧ (¬ Even (m + l.length) → (φ l).card = s₀ + j) := by
    have hex_base : ∃ s₀ : ℕ, (Even (m + 0) → (φ []).card = s₀) ∧
        (¬ Even (m + 0) → (φ []).card = s₀ + j) := by
      by_cases hm0 : Even m
      · exact ⟨(φ []).card, fun _ => rfl, fun h => absurd hm0 (by simpa using h)⟩
      · have h0 : Fin r := ⟨0, by omega⟩
        have hstep := (hedge [] (by simp) h0).2.1 (by simpa using hm0)
        exact ⟨(φ [h0]).card, fun h => absurd (by simpa using h) hm0, fun _ => hstep.2⟩
    rcases hex_base with ⟨s₀, hs₀⟩
    refine ⟨s₀, ?_⟩
    have hind : ∀ d ≤ 2 * m + 1, ∀ l : List (Fin r), l.length = d →
        (Even (m + d) → (φ l).card = s₀) ∧ (¬ Even (m + d) → (φ l).card = s₀ + j) := by
      intro d
      induction d with
      | zero =>
        intro _ l hl
        rw [𝓮.mp hl]; exact hs₀
      | succ d ih =>
        intro hd l hl
        have hdecomp : l = l.take d ++ [l[d]'(by omega)] := by
          have := list_take_append_singleton (l := l) (k := d) (by omega)
          rwa [← hl, 𝓘] at this
        have htl : (l.take d).length = d := by rw [𝒭]; omega
        have hprev := ih (by omega) (l.take d) htl
        have he := hedge (l.take d) (by omega) (l[d]'(by omega))
        rw [← hdecomp, htl] at he
        by_cases hev : Even (m + d)
        · have hnev1 : ¬ Even (m + (d + 1)) := by
            rw [← add_assoc, 𝓋]; exact not_not.mpr hev
          exact ⟨fun h => absurd h hnev1, fun _ => by rw [(he.1 hev).2, hprev.1 hev]⟩
        · have hev1 : Even (m + (d + 1)) := by
            rw [← add_assoc, 𝓋]; exact hev
          have h1 := (he.2.1 hev).2
          have h2 := hprev.2 hev
          exact ⟨fun _ => by omega, fun h => absurd hev1 h⟩
    intro l hl
    exact hind l.length hl l rfl
  -- Membership in F
  have hψ_F : ∀ x : P, φ (ψ x) ∈ F := by
    intro x
    have hm_x := hmem (ψ x) (hψ_len_le x)
    by_cases h : Even (m + (ψ x).length)
    · exact hL'F (hm_x.1 h)
    · exact hR'F (hm_x.2 h)
  -- Build embedding f : P ↪ ↥F
  let f : P ↪ ↥F :=
    ⟨fun x => ⟨φ (ψ x), hψ_F x⟩, fun x y hxy =>
      hψ_inj (hinj (ψ x) (ψ y) (hψ_len_le x) (hψ_len_le y) (congrArg Subtype.val hxy))⟩
  -- Verify Monotone
  have hf_mono : Monotone (fun x => (f x).val) := by
    intro x y hxy
    rcases (le_iff_eq_or_hasseAdj hfits x y).mp hxy with rfl | ⟨hmin_x, hmax_y, hadj⟩
    · exact 𝓀 _
    · rcases (adj_iff_parentP_or hcard htree hfits w x y).mp hadj with ⟨hyw, hpar⟩ | ⟨hxw, hpar⟩
      · rcases hψ_par y hyw with ⟨k, hk⟩
        rw [hpar] at hk
        have hev : Even (m + (ψ x).length) := (hpar_ψ x).mp hmin_x
        have hlen_lt : (ψ x).length < 2 * m + 1 := by
          have := hψ_len_le y; rw [hk, 𝓩, 𝓫] at this; omega
        change φ (ψ x) ⊆ φ (ψ y)
        rw [hk]
        exact ((hedge (ψ x) hlen_lt k).1 hev).1
      · rcases hψ_par x hxw with ⟨k, hk⟩
        rw [hpar] at hk
        have hnev : ¬ Even (m + (ψ y).length) := by
          rw [← hpar_ψ y]; exact (isMax_iff_not_isMin hcard htree hfits y).mp hmax_y
        have hlen_lt : (ψ y).length < 2 * m + 1 := by
          have := hψ_len_le x; rw [hk, 𝓩, 𝓫] at this; omega
        change φ (ψ x) ⊆ φ (ψ y)
        rw [hk]
        exact ((hedge (ψ y) hlen_lt k).2.1 hnev).1
  -- Helper: ψ along treePath w z equals (ψ z).take (s + k), and b <+: ψ z
  have hψ_path : ∀ z : P, b <+: ψ z ∧
      ∀ k ≤ (treePath htree w z).1.length, ψ ((treePath htree w z).1.getVert k) = (ψ z).take (s + k) := by
    have hind : ∀ d : ℕ, ∀ z : P, (hasseGraph P).dist w z = d →
        b <+: ψ z ∧
        ∀ k ≤ (treePath htree w z).1.length, ψ ((treePath htree w z).1.getVert k) = (ψ z).take (s + k) := by
      intro d
      induction d with
      | zero =>
        intro z hdz
        have hzw : z = w := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hdz).elim
          Eq.symm (fun h => absurd (htree.connected w z) h)
        subst hzw
        have hlen0 : (treePath htree w w).1.length = 0 := by
          rw [tree_path_length_eq_dist htree]; simp
        refine ⟨by rw [hψ_w], fun k hk => ?_⟩
        have hk0 : k = 0 := by omega
        subst hk0; simp [hψ_w, hb]
      | succ d ih =>
        intro z hdz
        have hzw : z ≠ w := by intro heq; subst heq; simp at hdz
        set p := parentP htree w z
        have hdp : (hasseGraph P).dist w p = d := by
          have : (hasseGraph P).dist w p + 1 = (hasseGraph P).dist w z := parentP_dist htree hzw
          omega
        rcases ih p hdp with ⟨hbp, hp_take⟩
        rcases hψ_par z hzw with ⟨c, hc⟩
        have hbz : b <+: ψ z := hbp.trans ⟨[c], hc.symm⟩
        refine ⟨hbz, ?_⟩
        intro k hk
        have hlen_z : (treePath htree w z).1.length = d + 1 := by
          rw [tree_path_length_eq_dist htree]; exact hdz
        have hlen_p : (treePath htree w p).1.length = d := by
          rw [tree_path_length_eq_dist htree]; exact hdp
        by_cases hk_eq : k = d + 1
        · subst hk_eq
          have hgv : (treePath htree w z).1.getVert (d + 1) = z := by
            rw [← hlen_z, SimpleGraph.Walk.getVert_length]
          rw [hgv, show s + (d + 1) = (ψ z).length by rw [hψ_len z, hdz], 𝓘]
        · have hkd : k ≤ d := by omega
          -- Relate treePath w z to treePath w p appended with edge (p, z)
          have hrev_eq : (treePath htree w z).1.reverse =
              SimpleGraph.Walk.cons (parentP_adj htree hzw).symm (treePath htree w p).1.reverse := by
            have hz_not : z ∉ (treePath htree w p).1.reverse.support := by
              intro hmem
              rw [SimpleGraph.Walk.support_reverse, 𝔘] at hmem
              let pt := (treePath htree w p).1.takeUntil z hmem
              have hpt_le : pt.length ≤ (treePath htree w p).1.length := by
                have hcat := SimpleGraph.Walk.take_spec (treePath htree w p).1 hmem
                have := congrArg SimpleGraph.Walk.length hcat
                rw [SimpleGraph.Walk.length_append] at this
                dsimp only [pt]; omega
              have := SimpleGraph.dist_le pt; omega
            let pz : (hasseGraph P).Path z w :=
              ⟨SimpleGraph.Walk.cons (parentP_adj htree hzw).symm (treePath htree w p).1.reverse,
                SimpleGraph.Walk.IsPath.cons (treePath htree w p).2.reverse hz_not⟩
            exact congrArg Subtype.val
              ((htree.isAcyclic.subsingleton_path z w).elim ⟨(treePath htree w z).1.reverse,
                (treePath htree w z).2.reverse⟩ pz)
          have hgv_eq : (treePath htree w z).1.getVert k = (treePath htree w p).1.getVert k := by
            have h1 := SimpleGraph.Walk.getVert_reverse (treePath htree w z).1 (d + 1 - k)
            have h2 := SimpleGraph.Walk.getVert_reverse (treePath htree w p).1 (d - k)
            rw [hlen_z, show d + 1 - (d + 1 - k) = k by omega] at h1
            rw [hlen_p, show d - (d - k) = k by omega] at h2
            rw [← h1, ← h2, hrev_eq, show d + 1 - k = (d - k) + 1 by omega,
                SimpleGraph.Walk.getVert_cons_succ]
          rw [hgv_eq, hp_take k (by omega), hc, ģ (by rw [hψ_len p, hdp]; omega)]
    intro z; exact hind ((hasseGraph P).dist w z) z rfl
  -- Verify strong reflection: φ (ψ x) ⊆ φ (ψ y) → x ≤ y
  have hf_ref : ∀ x y : P, (f x).val ⊆ (f y).val → x ≤ y := by
    intro x y hsub
    by_cases hxy : x = y
    · exact le_of_eq hxy
    · rcases hcard_layer with ⟨s₀, hs₀⟩
      have hne_val : φ (ψ x) ≠ φ (ψ y) := fun h => hxy (f.injective (Subtype.ext h))
      have hlt_card : (φ (ψ x)).card < (φ (ψ y)).card := 𝔋 (ssubset_iff_subset_ne.mpr ⟨hsub, hne_val⟩)
      have hx_min : isMin x := by
        by_contra hnx
        have hcx := (hs₀ (ψ x) (hψ_len_le x)).2 (by rwa [← hpar_ψ x])
        by_cases hy : isMin y
        · have hcy := (hs₀ (ψ y) (hψ_len_le y)).1 ((hpar_ψ y).mp hy); omega
        · have hcy := (hs₀ (ψ y) (hψ_len_le y)).2 (by rwa [← hpar_ψ y]); omega
      have hy_max : isMax y := by
        rw [isMax_iff_not_isMin hcard htree hfits]
        intro hy
        have hcx := (hs₀ (ψ x) (hψ_len_le x)).1 ((hpar_ψ x).mp hx_min)
        have hcy := (hs₀ (ψ y) (hψ_len_le y)).1 ((hpar_ψ y).mp hy)
        omega
      rw [le_iff_eq_or_hasseAdj hfits]
      right
      refine ⟨hx_min, hy_max, ?_⟩
      by_contra hnadj
      -- Decompose φ (ψ x) and φ (ψ y) relative to φ b
      have hbx : b <+: ψ x := (hψ_path x).1
      have hby : b <+: ψ y := (hψ_path y).1
      have ⟨hAx_disj, hRx_sub, hφx_eq⟩ := path_decomp hedge hbx (hψ_len_le x)
      have ⟨hAy_disj, hRy_sub, hφy_eq⟩ := path_decomp hedge hby (hψ_len_le y)
      have hA_sub : pathAddUnion m φ b (ψ x) ⊆ pathAddUnion m φ b (ψ y) := by
        intro a ha
        have hax : a ∈ φ (ψ x) := by rw [hφx_eq]; exact 𝓒 _ ha
        have hay : a ∈ φ (ψ y) := hsub hax
        rw [hφy_eq, 𝒽] at hay
        exact hay.resolve_left (fun h1 => 𝒦.mp hAx_disj ha (𝒞.mp h1).1)
      have hR_sub : pathRemUnion m φ b (ψ y) ⊆ pathRemUnion m φ b (ψ x) := by
        intro a ha
        by_contra hnxR
        have hab : a ∈ φ b := hRy_sub ha
        have hax : a ∈ φ (ψ x) := by
          rw [hφx_eq]; exact 𝓦 _ (𝒞.mpr ⟨hab, hnxR⟩)
        have hay : a ∈ φ (ψ y) := hsub hax
        rw [hφy_eq, 𝒽] at hay
        rcases hay with h1 | h2
        · exact (𝒞.mp h1).2 ha
        · exact 𝒦.mp hAy_disj h2 hab
      -- LCA depth L along treePath w x and treePath w y
      set px := treePath htree w x
      set py := treePath htree w y
      set dx := (hasseGraph P).dist w x
      set dy := (hasseGraph P).dist w y
      have hpx_len : px.1.length = dx := tree_path_length_eq_dist htree px
      have hpy_len : py.1.length = dy := tree_path_length_eq_dist htree py
      have hpx_len' : (treePath htree w x).1.length = dx := hpx_len
      have hpy_len' : (treePath htree w y).1.length = dy := hpy_len
      let common := (𝒩 (min dx dy + 1)).filter (fun k => px.1.getVert k = py.1.getVert k)
      have h0_mem : 0 ∈ common := by
        simp [common, SimpleGraph.Walk.getVert_zero]
      let L := common.max' ⟨0, h0_mem⟩
      have hL_mem : L ∈ common := ć common ⟨0, h0_mem⟩
      have hL_le_x : L ≤ dx := by
        have := 𝒥.mp (𝒜.mp hL_mem).1; omega
      have hL_le_y : L ≤ dy := by
        have := 𝒥.mp (𝒜.mp hL_mem).1; omega
      have hL_eq : px.1.getVert L = py.1.getVert L := (𝒜.mp hL_mem).2
      -- Agree on all k ≤ L
      have hagree_L : ∀ k ≤ L, px.1.getVert k = py.1.getVert k := by
        intro k hk
        set v := px.1.getVert L
        have hvx : v ∈ px.1.support := SimpleGraph.Walk.getVert_mem_support px.1 L
        have hvy : v ∈ py.1.support := by rw [hL_eq]; exact SimpleGraph.Walk.getVert_mem_support py.1 L
        let qx : (hasseGraph P).Path w v := ⟨px.1.takeUntil v hvx, px.2.takeUntil hvx⟩
        let qy : (hasseGraph P).Path w v := ⟨py.1.takeUntil v hvy, py.2.takeUntil hvy⟩
        have hqeq : qx.1 = qy.1 := congrArg Subtype.val ((htree.isAcyclic.subsingleton_path w v).elim qx qy)
        have hlen_qx : qx.1.length = L := by
          have hcat := SimpleGraph.Walk.take_spec px.1 hvx
          have hget : px.1.getVert qx.1.length = v := by
            have := walk_getVert_append_left qx.1 (px.1.dropUntil v hvx) (le_refl _)
            rw [hcat] at this; simpa [SimpleGraph.Walk.getVert_length] using this
          have hle_qx : qx.1.length ≤ px.1.length := by
            have := congrArg SimpleGraph.Walk.length hcat
            rw [SimpleGraph.Walk.length_append] at this
            dsimp only [qx]; omega
          exact path_spine_getVert_inj px hle_qx (by omega) hget
        have hlen_qy : qy.1.length = L := by rw [← hqeq]; exact hlen_qx
        have h1 : qx.1.getVert k = px.1.getVert k := by
          have hcat := SimpleGraph.Walk.take_spec px.1 hvx
          have := walk_getVert_append_left qx.1 (px.1.dropUntil v hvx) (i := k) (by omega)
          rw [hcat] at this; exact this.symm
        have h2 : qy.1.getVert k = py.1.getVert k := by
          have hcat := SimpleGraph.Walk.take_spec py.1 hvy
          have := walk_getVert_append_left qy.1 (py.1.dropUntil v hvy) (i := k) (by omega)
          rw [hcat] at this; exact this.symm
        rw [← h1, hqeq, h2]
      have hψ_take_agree : ∀ k ≤ L, (ψ x).take (s + k) = (ψ y).take (s + k) := by
        intro k hk
        rw [← (hψ_path x).2 k (by change k ≤ px.1.length; omega),
            ← (hψ_path y).2 k (by change k ≤ py.1.length; omega), hagree_L k hk]
      -- Helper: edge color at step k on ψ z equals symmDiff (φ (ψ (parentP w z_k))) (φ (ψ z_k))
      have hpath_step_par : ∀ (z : P) (k : ℕ) (hk : k < (treePath htree w z).1.length),
          (treePath htree w z).1.getVert (k + 1) ≠ w ∧
          parentP htree w ((treePath htree w z).1.getVert (k + 1)) = (treePath htree w z).1.getVert k := by
        intro z k hk
        have hadj_k : (hasseGraph P).Adj ((treePath htree w z).1.getVert k)
            ((treePath htree w z).1.getVert (k + 1)) := SimpleGraph.Walk.adj_getVert_succ _ hk
        have hdk := path_spine_dist htree (treePath htree w z) (𝒯 k) (by omega)
        have hdk1 := path_spine_dist htree (treePath htree w z) (𝒯 (k + 1)) (by omega)
        simp only [SimpleGraph.Walk.getVert_zero, 𝓖] at hdk hdk1
        refine ⟨fun heq => by rw [heq, SimpleGraph.dist_self] at hdk1; omega,
          parentP_eq_of_adj_dist htree hadj_k (by omega)⟩
      -- Now split into the 4 cases on L!
      by_cases hLx : L = dx
      · -- x is strict ancestor of y; dist x y = dy - dx ≥ 3
        have hdx_lt : dx + 3 ≤ dy := by
          have hpx_end : px.1.getVert dx = x := by rw [← hpx_len, SimpleGraph.Walk.getVert_length]
          have hxy_d : (hasseGraph P).dist x y = dy - dx := by
            have := path_spine_dist htree py (by omega : dx ≤ dy) (by omega)
            rw [← hLx, ← hL_eq, hLx, hpx_end, ← hpy_len, SimpleGraph.Walk.getVert_length] at this
            rwa [hpy_len] at this
          have hne0 : dy - dx ≠ 0 := by
            intro h0; have : x = y := by
              rw [← hpx_end, ← hLx, hL_eq, show L = dy by omega, ← hpy_len, SimpleGraph.Walk.getVert_length]
            exact hxy this
          have hne1 : dy - dx ≠ 1 := by
            intro h1
            have hadj : (hasseGraph P).Adj (py.1.getVert dx) (py.1.getVert (dx + 1)) :=
              SimpleGraph.Walk.adj_getVert_succ py.1 (by omega)
            rw [← hLx, ← hL_eq, hLx, hpx_end, show dx + 1 = py.1.length by omega,
                SimpleGraph.Walk.getVert_length] at hadj
            exact hnadj hadj
          have hodd : ¬ Even (dy - dx) := by
            rw [← hxy_d, ← dist_even_iff hcard htree hfits x y]
            have hny : ¬ isMin y := (isMax_iff_not_isMin hcard htree hfits y).mp hy_max
            tauto
          rw [𝕹] at hodd; omega
        -- Step k = dx + 1 on ψ y is a removal edge disjoint from pathRemUnion b (ψ x)
        set k := dx + 1
        have hnev_k : ¬ Even (m + s + k) := by
          have hevx : Even (m + (ψ x).length) := (hpar_ψ x).mp hx_min
          rw [hψ_len x] at hevx
          rw [show m + s + k = (m + (s + dx)) + 1 by omega, 𝓋]
          exact not_not.mpr hevx
        set Ck := symmDiff (φ ((ψ y).take (s + k))) (φ ((ψ y).take (s + k + 1)))
        have hCk_in : Ck ⊆ pathRemUnion m φ b (ψ y) := by
          unfold pathRemUnion
          have hlen_y : (ψ y).length - b.length = dy := by rw [hψ_len y, hb]; omega
          rw [hlen_y, hb]
          refine 𝓁 (u := fun k' =>
            if ¬ Even (m + s + k') then symmDiff (φ ((ψ y).take (s + k'))) (φ ((ψ y).take (s + k' + 1))) else ∅)
            (𝒥.mpr (by omega : k < dy)) |>.trans' ?_
          simp [hnev_k, Ck]
        have hCk_disj : Disjoint Ck (pathRemUnion m φ b (ψ x)) := by
          unfold pathRemUnion
          rw [hb, 𝓎]
          intro k' hk'
          have hk'lt : k' < dx := by rw [hψ_len x] at hk'; exact by have := 𝒥.mp hk'; omega
          split_ifs
          · exact 𝓑 _
          · rw [hψ_take_agree k' (by omega), add_assoc s k' 1, hψ_take_agree (k' + 1) (by omega), ← add_assoc s k' 1]
            exact (path_edges_pairwise_disjoint (fun u hu i => (hedge u hu i).2.2.2) (hψ_len_le y)
              (by omega : s + k' < s + k) (by rw [hψ_len y]; omega)).symm
        have hCk_empty : Ck = ∅ := disjoint_self.mp (𝒶 (hCk_in.trans hR_sub) hCk_disj)
        have hCk_card : Ck.card = j := by
          have htk := list_take_append_singleton (l := ψ y) (k := s + k) (by rw [hψ_len y]; omega)
          have hlen_tk : ((ψ y).take (s + k)).length = s + k := by rw [𝒭, hψ_len y]; omega
          have hlen_y_le := hψ_len_le y
          rw [hψ_len y] at hlen_y_le
          have hcard_e := (hedge ((ψ y).take (s + k)) (by omega) ((ψ y)[s + k]'(by rw [hψ_len y]; omega))).2.2.1
          rw [← htk] at hcard_e
          exact hcard_e
        rw [hCk_empty, 𝓰] at hCk_card; omega
      · by_cases hLy : L = dy
        · -- y is strict ancestor of x; dist y x = dx - dy ≥ 3
          have hdy_lt : dy + 3 ≤ dx := by
            have hpy_end : py.1.getVert dy = y := by rw [← hpy_len, SimpleGraph.Walk.getVert_length]
            have hxy_d : (hasseGraph P).dist y x = dx - dy := by
              have := path_spine_dist htree px (by omega : dy ≤ dx) (by omega)
              rw [← hLy, hL_eq, hLy, hpy_end, ← hpx_len, SimpleGraph.Walk.getVert_length] at this
              rwa [hpx_len] at this
            have hne0 : dx - dy ≠ 0 := by
              intro h0; have : x = y := by
                rw [← hpy_end, ← hLy, ← hL_eq, show L = dx by omega, ← hpx_len, SimpleGraph.Walk.getVert_length]
              exact hxy this
            have hne1 : dx - dy ≠ 1 := by
              intro h1
              have hadj : (hasseGraph P).Adj (px.1.getVert dy) (px.1.getVert (dy + 1)) :=
                SimpleGraph.Walk.adj_getVert_succ px.1 (by omega)
              rw [← hLy, hL_eq, hLy, hpy_end, show dy + 1 = px.1.length by omega,
                  SimpleGraph.Walk.getVert_length] at hadj
              exact hnadj hadj.symm
            have hodd : ¬ Even (dx - dy) := by
              rw [← hxy_d, ← dist_even_iff hcard htree hfits y x]
              have hny : ¬ isMin y := (isMax_iff_not_isMin hcard htree hfits y).mp hy_max
              tauto
            rw [𝕹] at hodd; omega
          set k := dy + 1
          have hev_k : Even (m + s + k) := by
            have hnevy : ¬ Even (m + (ψ y).length) := by
              rw [← hpar_ψ y]; exact (isMax_iff_not_isMin hcard htree hfits y).mp hy_max
            rw [hψ_len y] at hnevy
            rw [show m + s + k = (m + (s + dy)) + 1 by omega, 𝓋]
            exact hnevy
          set Ck := symmDiff (φ ((ψ x).take (s + k))) (φ ((ψ x).take (s + k + 1)))
          have hCk_in : Ck ⊆ pathAddUnion m φ b (ψ x) := by
            unfold pathAddUnion
            have hlen_x : (ψ x).length - b.length = dx := by rw [hψ_len x, hb]; omega
            rw [hlen_x, hb]
            refine 𝓁 (u := fun k' =>
              if Even (m + s + k') then symmDiff (φ ((ψ x).take (s + k'))) (φ ((ψ x).take (s + k' + 1))) else ∅)
              (𝒥.mpr (by omega : k < dx)) |>.trans' ?_
            simp [hev_k, Ck]
          have hCk_disj : Disjoint Ck (pathAddUnion m φ b (ψ y)) := by
            unfold pathAddUnion
            rw [hb, 𝓎]
            intro k' hk'
            have hk'lt : k' < dy := by rw [hψ_len y] at hk'; exact by have := 𝒥.mp hk'; omega
            split_ifs
            · rw [← hψ_take_agree k' (by omega), add_assoc s k' 1, ← hψ_take_agree (k' + 1) (by omega), ← add_assoc s k' 1]
              exact (path_edges_pairwise_disjoint (fun u hu i => (hedge u hu i).2.2.2) (hψ_len_le x)
                (by omega : s + k' < s + k) (by rw [hψ_len x]; omega)).symm
            · exact 𝓑 _
          have hCk_empty : Ck = ∅ := disjoint_self.mp (𝒶 (hCk_in.trans hA_sub) hCk_disj)
          have hCk_card : Ck.card = j := by
            have htk := list_take_append_singleton (l := ψ x) (k := s + k) (by rw [hψ_len x]; omega)
            have hlen_tk : ((ψ x).take (s + k)).length = s + k := by rw [𝒭, hψ_len x]; omega
            have hlen_x_le := hψ_len_le x
            rw [hψ_len x] at hlen_x_le
            have hcard_e := (hedge ((ψ x).take (s + k)) (by omega) ((ψ x)[s + k]'(by rw [hψ_len x]; omega))).2.2.1
            rw [← htk] at hcard_e
            exact hcard_e
          rw [hCk_empty, 𝓰] at hCk_card; omega
        · -- Both L < dx and L < dy!
          have hL_lt_x : L < dx := by omega
          have hL_lt_y : L < dy := by omega
          have hne_next : px.1.getVert (L + 1) ≠ py.1.getVert (L + 1) := by
            intro heq
            have hmem : L + 1 ∈ common := 𝒜.mpr
              ⟨𝒥.mpr (by omega), heq⟩
            have := Ĉ common (L + 1) hmem
            omega
          -- Helper: on Spine, if a vertex z = py.getVert (k+1) ∈ Spine with k ≥ L, then L = 0 and py.getVert (k+1) is on the opposite spine side from px.getVert (L+1)!
          have hspine_unique_child : ∀ {k₁ k₂ : ℕ} {z₁ z₂ : P},
              1 ≤ L →
              z₁ = px.1.getVert (L + 1) → z₁ ∈ Spine →
              L ≤ k₂ → k₂ < dy → z₂ = py.1.getVert (k₂ + 1) → z₂ ∉ Spine := by
            intro k₁ k₂ z₁ z₂ hL1 hz1 hz1_sp hk2_ge hk2_lt hz2 hz2_sp
            -- Walk down from z₂ ∈ Spine to py.getVert (L+1): since Spine is closed under parentP, py.getVert (L+1) ∈ Spine!
            have hpyL1_sp : py.1.getVert (L + 1) ∈ Spine := by
              have hind_sp : ∀ t : ℕ, L + 1 + t ≤ dy → py.1.getVert (L + 1 + t) ∈ Spine →
                  py.1.getVert (L + 1) ∈ Spine := by
                intro t
                induction t with
                | zero => intro _ h; simpa using h
                | succ t ih =>
                  intro hle hmem
                  rw [← add_assoc] at hle hmem
                  have hstep_p := hpath_step_par y (L + 1 + t) (by omega)
                  have hpar_sp : parentP htree w (py.1.getVert (L + 1 + t + 1)) ∈ Spine := by
                    -- Every vertex z ≠ w in Spine has parentP w z ∈ Spine
                    rcases 𝒡.mp hmem with ⟨c, hc, hce⟩
                    have hc' := 𝒢.mp hc
                    by_cases hclt : c < idxW
                    · have hadj : (hasseGraph P).Adj (q_path.1.getVert (c + 1)) (q_path.1.getVert c) :=
                        (SimpleGraph.Walk.adj_getVert_succ q_path.1 (by omega)).symm
                      have hd1 : (hasseGraph P).dist w (q_path.1.getVert (c + 1)) = idxW - (c + 1) := by
                        rw [SimpleGraph.dist_comm]; exact path_spine_dist htree q_path (by omega) (by omega)
                      have hd2 : (hasseGraph P).dist w (q_path.1.getVert c) = idxW - c := by
                        rw [SimpleGraph.dist_comm]; exact path_spine_dist htree q_path (by omega) (by omega)
                      rw [← hce, parentP_eq_of_adj_dist htree hadj (by omega)]
                      exact 𝒡.mpr ⟨c + 1, 𝒢.mpr ⟨by omega, by omega⟩, rfl⟩
                    · have hcgt : idxW < c := by
                        by_contra hle'; apply hstep_p.1; rw [← hce, show c = idxW by omega]
                      have hadj : (hasseGraph P).Adj (q_path.1.getVert (c - 1)) (q_path.1.getVert c) := by
                        have := SimpleGraph.Walk.adj_getVert_succ q_path.1 (i := c - 1) (by omega)
                        rwa [show c - 1 + 1 = c by omega] at this
                      have hd1 : (hasseGraph P).dist w (q_path.1.getVert (c - 1)) = (c - 1) - idxW :=
                        path_spine_dist htree q_path (by omega) (by omega)
                      have hd2 : (hasseGraph P).dist w (q_path.1.getVert c) = c - idxW :=
                        path_spine_dist htree q_path (by omega) (by omega)
                      rw [← hce, parentP_eq_of_adj_dist htree hadj (by omega)]
                      exact 𝒡.mpr ⟨c - 1, 𝒢.mpr ⟨by omega, by omega⟩, rfl⟩
                  rw [hstep_p.2] at hpar_sp
                  exact ih (by omega) hpar_sp
              exact hind_sp (k₂ - L) (by omega) (by rw [show L + 1 + (k₂ - L) = k₂ + 1 by omega, ← hz2]; exact hz2_sp)
            -- Now both z₁ = px.getVert (L+1) and z₂' = py.getVert (L+1) are in Spine, at distance L+1 from w, with SAME parent v = px.getVert L = py.getVert L!
            rcases 𝒡.mp hz1_sp with ⟨c1, hc1, hc1_eq⟩
            rcases 𝒡.mp hpyL1_sp with ⟨c2, hc2, hc2_eq⟩
            have hc1' := 𝒢.mp hc1
            have hc2' := 𝒢.mp hc2
            have hd1_val : 𝓔 ((c1 : ℤ) - (idxW : ℤ)) = L + 1 := by
              have hd := path_spine_dist htree px (𝒯 (L + 1)) (by omega)
              simp only [SimpleGraph.Walk.getVert_zero, 𝓖] at hd
              rw [← hz1, ← hc1_eq] at hd
              dsimp only [w] at hd
              by_cases hle : c1 ≤ idxW
              · have := path_spine_dist htree q_path hle (by omega)
                rw [SimpleGraph.dist_comm] at hd; omega
              · have := path_spine_dist htree q_path (by omega : idxW ≤ c1) (by omega); omega
            have hd2_val : 𝓔 ((c2 : ℤ) - (idxW : ℤ)) = L + 1 := by
              have hd := path_spine_dist htree py (𝒯 (L + 1)) (by omega)
              simp only [SimpleGraph.Walk.getVert_zero, 𝓖] at hd
              rw [← hc2_eq] at hd
              dsimp only [w] at hd
              by_cases hle : c2 ≤ idxW
              · have := path_spine_dist htree q_path hle (by omega)
                rw [SimpleGraph.dist_comm] at hd; omega
              · have := path_spine_dist htree q_path (by omega : idxW ≤ c2) (by omega); omega
            -- Compute parentP w of both
            have hpar1 : parentP htree w (q_path.1.getVert c1) =
                q_path.1.getVert (if c1 < idxW then c1 + 1 else c1 - 1) := by
              split_ifs with hlt
              · have hadj := (SimpleGraph.Walk.adj_getVert_succ q_path.1 (by omega : c1 < q_path.1.length)).symm
                have ha := path_spine_dist htree q_path (by omega : c1 + 1 ≤ idxW) (by omega)
                have hb' := path_spine_dist htree q_path (by omega : c1 ≤ idxW) (by omega)
                rw [SimpleGraph.dist_comm] at ha hb'
                exact parentP_eq_of_adj_dist htree hadj (by dsimp only [w]; omega)
              · have hadj : (hasseGraph P).Adj (q_path.1.getVert (c1 - 1)) (q_path.1.getVert c1) := by
                  have := SimpleGraph.Walk.adj_getVert_succ q_path.1 (i := c1 - 1) (by omega)
                  rwa [show c1 - 1 + 1 = c1 by omega] at this
                have ha := path_spine_dist htree q_path (by omega : idxW ≤ c1 - 1) (by omega)
                have hb' := path_spine_dist htree q_path (by omega : idxW ≤ c1) (by omega)
                exact parentP_eq_of_adj_dist htree hadj (by dsimp only [w]; omega)
            have hpar2 : parentP htree w (q_path.1.getVert c2) =
                q_path.1.getVert (if c2 < idxW then c2 + 1 else c2 - 1) := by
              split_ifs with hlt
              · have hadj := (SimpleGraph.Walk.adj_getVert_succ q_path.1 (by omega : c2 < q_path.1.length)).symm
                have ha := path_spine_dist htree q_path (by omega : c2 + 1 ≤ idxW) (by omega)
                have hb' := path_spine_dist htree q_path (by omega : c2 ≤ idxW) (by omega)
                rw [SimpleGraph.dist_comm] at ha hb'
                exact parentP_eq_of_adj_dist htree hadj (by dsimp only [w]; omega)
              · have hadj : (hasseGraph P).Adj (q_path.1.getVert (c2 - 1)) (q_path.1.getVert c2) := by
                  have := SimpleGraph.Walk.adj_getVert_succ q_path.1 (i := c2 - 1) (by omega)
                  rwa [show c2 - 1 + 1 = c2 by omega] at this
                have ha := path_spine_dist htree q_path (by omega : idxW ≤ c2 - 1) (by omega)
                have hb' := path_spine_dist htree q_path (by omega : idxW ≤ c2) (by omega)
                exact parentP_eq_of_adj_dist htree hadj (by dsimp only [w]; omega)
            have hpar_eq : parentP htree w (q_path.1.getVert c1) = parentP htree w (q_path.1.getVert c2) := by
              rw [hc1_eq, hz1, hc2_eq, (hpath_step_par x L (by omega)).2, (hpath_step_par y L (by omega)).2, hL_eq]
            rw [hpar1, hpar2] at hpar_eq
            have hidx_eq := path_spine_getVert_inj q_path (by split_ifs <;> omega) (by split_ifs <;> omega) hpar_eq
            have hc12 : c1 = c2 := by split_ifs at hidx_eq <;> omega
            exact hne_next (by rw [← hz1, ← hc1_eq, hc12, hc2_eq])
          -- Symmetric version swapping x and y!
          have hspine_unique_child' : ∀ {k₂ : ℕ} {z₁ z₂ : P},
              1 ≤ L →
              z₁ = py.1.getVert (L + 1) → z₁ ∈ Spine →
              L ≤ k₂ → k₂ < dx → z₂ = px.1.getVert (k₂ + 1) → z₂ ∉ Spine := by
            intro k₂ z₁ z₂ hL1 hz1 hz1_sp hk2_ge hk2_lt hz2 hz2_sp
            have hpxL1_sp : px.1.getVert (L + 1) ∈ Spine := by
              have hind_sp : ∀ t : ℕ, L + 1 + t ≤ dx → px.1.getVert (L + 1 + t) ∈ Spine →
                  px.1.getVert (L + 1) ∈ Spine := by
                intro t
                induction t with
                | zero => intro _ h; simpa using h
                | succ t ih =>
                  intro hle hmem
                  rw [← add_assoc] at hle hmem
                  have hstep_p := hpath_step_par x (L + 1 + t) (by omega)
                  have hpar_sp : parentP htree w (px.1.getVert (L + 1 + t + 1)) ∈ Spine := by
                    rcases 𝒡.mp hmem with ⟨c, hc, hce⟩
                    have hc' := 𝒢.mp hc
                    by_cases hclt : c < idxW
                    · have hadj := (SimpleGraph.Walk.adj_getVert_succ q_path.1 (by omega : c < q_path.1.length)).symm
                      have hd1 := path_spine_dist htree q_path (by omega : c + 1 ≤ idxW) (by omega)
                      have hd2 := path_spine_dist htree q_path (by omega : c ≤ idxW) (by omega)
                      rw [SimpleGraph.dist_comm] at hd1 hd2
                      rw [← hce, parentP_eq_of_adj_dist htree hadj (by dsimp only [w]; omega)]
                      exact 𝒡.mpr ⟨c + 1, 𝒢.mpr ⟨by omega, by omega⟩, rfl⟩
                    · have hcgt : idxW < c := by
                        by_contra hle'; apply hstep_p.1; rw [← hce, show c = idxW by omega]
                      have hadj : (hasseGraph P).Adj (q_path.1.getVert (c - 1)) (q_path.1.getVert c) := by
                        have := SimpleGraph.Walk.adj_getVert_succ q_path.1 (i := c - 1) (by omega)
                        rwa [show c - 1 + 1 = c by omega] at this
                      have hd1 := path_spine_dist htree q_path (by omega : idxW ≤ c - 1) (by omega)
                      have hd2 := path_spine_dist htree q_path (by omega : idxW ≤ c) (by omega)
                      rw [← hce, parentP_eq_of_adj_dist htree hadj (by dsimp only [w]; omega)]
                      exact 𝒡.mpr ⟨c - 1, 𝒢.mpr ⟨by omega, by omega⟩, rfl⟩
                  rw [hstep_p.2] at hpar_sp
                  exact ih (by omega) hpar_sp
              exact hind_sp (k₂ - L) (by omega) (by rw [show L + 1 + (k₂ - L) = k₂ + 1 by omega, ← hz2]; exact hz2_sp)
            exact hspine_unique_child (k₁ := 0) (k₂ := L) hL1 rfl hpxL1_sp (le_refl L) hL_lt_y rfl (hz1 ▸ hz1_sp)
          -- Helper for L = 0: if py.getVert (k+1) ∈ Spine and py.getVert 1 ≠ q.getVert (idxW - 1), then it's q.getVert (idxW + k + 1)!
          have hspine_side_R : ∀ (z : P) (k : ℕ) (hk : k < (treePath htree w z).1.length),
              (treePath htree w z).1.getVert 1 ≠ q_path.1.getVert (idxW - 1) →
              (treePath htree w z).1.getVert (k + 1) ∈ Spine →
              k + 1 ≤ m - s ∧ (treePath htree w z).1.getVert (k + 1) = q_path.1.getVert (idxW + (k + 1)) := by
            intro z k hk hneL hmem
            rcases 𝒡.mp hmem with ⟨c, hc, hceq⟩
            have hc' := 𝒢.mp hc
            have hdist_k1 : (hasseGraph P).dist w ((treePath htree w z).1.getVert (k + 1)) = k + 1 := by
              have := path_spine_dist htree (treePath htree w z) (𝒯 (k + 1)) (by omega)
              simpa [SimpleGraph.Walk.getVert_zero] using this
            by_cases hle : c ≤ idxW
            · exfalso
              have hc_val : idxW - c = k + 1 := by
                have hqd : (hasseGraph P).dist (q_path.1.getVert c) w = idxW - c :=
                  path_spine_dist htree q_path hle (by omega)
                rw [SimpleGraph.dist_comm, hceq] at hqd; omega
              -- The path from w to q.getVert c goes through q.getVert (idxW - 1), contradicting hneL!
              have hv_eq : (treePath htree w z).1.getVert 1 = q_path.1.getVert (idxW - 1) := by
                have htake_path : ∀ a ≤ k + 1, (treePath htree w z).1.getVert a = q_path.1.getVert (idxW - a) := by
                  intro a ha
                  have hind_down : ∀ t : ℕ, t ≤ k + 1 →
                      (treePath htree w z).1.getVert (k + 1 - t) = q_path.1.getVert (c + t) := by
                    intro t
                    induction t with
                    | zero => intro _; simpa using hceq.symm
                    | succ t ih =>
                      intro ht
                      have hprev := ih (by omega)
                      have hpar1 := (hpath_step_par z (k - t) (by omega)).2
                      rw [show k - t + 1 = k + 1 - t by omega, hprev] at hpar1
                      have hadj := (SimpleGraph.Walk.adj_getVert_succ q_path.1 (by omega : c + t < q_path.1.length)).symm
                      have hd1 : (hasseGraph P).dist w (q_path.1.getVert (c + t + 1)) = idxW - (c + t + 1) := by
                        rw [SimpleGraph.dist_comm]; exact path_spine_dist htree q_path (by omega) (by omega)
                      have hd2 : (hasseGraph P).dist w (q_path.1.getVert (c + t)) = idxW - (c + t) := by
                        rw [SimpleGraph.dist_comm]; exact path_spine_dist htree q_path (by omega) (by omega)
                      have hpar2 : parentP htree w (q_path.1.getVert (c + t)) = q_path.1.getVert (c + t + 1) :=
                        parentP_eq_of_adj_dist htree hadj (by omega)
                      rw [show k + 1 - (t + 1) = k - t by omega, ← hpar1, hpar2, show c + (t + 1) = c + t + 1 by omega]
                  have := hind_down (k + 1 - a) (by omega)
                  rw [show k + 1 - (k + 1 - a) = a by omega, show c + (k + 1 - a) = idxW - a by omega] at this
                  exact this
                exact htake_path 1 (by omega)
              exact hneL hv_eq
            · have hc_val : c - idxW = k + 1 := by
                have hqd : (hasseGraph P).dist w (q_path.1.getVert c) = c - idxW :=
                  path_spine_dist htree q_path (by omega : idxW ≤ c) (by omega)
                rw [hceq] at hqd; omega
              exact ⟨by omega, by rw [← hceq, show c = idxW + (k + 1) by omega]⟩
          have hspine_side_L : ∀ (z : P) (k : ℕ) (hk : k < (treePath htree w z).1.length),
              (treePath htree w z).1.getVert 1 ≠ q_path.1.getVert (idxW + 1) →
              (treePath htree w z).1.getVert (k + 1) ∈ Spine →
              k + 1 ≤ m - s ∧ (treePath htree w z).1.getVert (k + 1) = q_path.1.getVert (idxW - (k + 1)) := by
            intro z k hk hneR hmem
            rcases 𝒡.mp hmem with ⟨c, hc, hceq⟩
            have hc' := 𝒢.mp hc
            have hdist_k1 : (hasseGraph P).dist w ((treePath htree w z).1.getVert (k + 1)) = k + 1 := by
              have := path_spine_dist htree (treePath htree w z) (𝒯 (k + 1)) (by omega)
              simpa [SimpleGraph.Walk.getVert_zero] using this
            by_cases hle : idxW ≤ c
            · exfalso
              have hc_val : c - idxW = k + 1 := by
                have hqd : (hasseGraph P).dist w (q_path.1.getVert c) = c - idxW :=
                  path_spine_dist htree q_path hle (by omega)
                rw [hceq] at hqd; omega
              have hind_down : ∀ t : ℕ, t ≤ k + 1 →
                  (treePath htree w z).1.getVert (k + 1 - t) = q_path.1.getVert (c - t) := by
                intro t
                induction t with
                | zero => intro _; simpa using hceq.symm
                | succ t ih =>
                  intro ht
                  have hprev := ih (by omega)
                  have hpar1 := (hpath_step_par z (k - t) (by omega)).2
                  rw [show k - t + 1 = k + 1 - t by omega, hprev] at hpar1
                  have hadj : (hasseGraph P).Adj (q_path.1.getVert (c - t - 1)) (q_path.1.getVert (c - t)) := by
                    have := SimpleGraph.Walk.adj_getVert_succ q_path.1 (i := c - t - 1) (by omega)
                    rwa [show c - t - 1 + 1 = c - t by omega] at this
                  have hd1 : (hasseGraph P).dist w (q_path.1.getVert (c - t - 1)) = (c - t - 1) - idxW :=
                    path_spine_dist htree q_path (by omega : idxW ≤ c - t - 1) (by omega)
                  have hd2 : (hasseGraph P).dist w (q_path.1.getVert (c - t)) = (c - t) - idxW :=
                    path_spine_dist htree q_path (by omega : idxW ≤ c - t) (by omega)
                  have hpar2 : parentP htree w (q_path.1.getVert (c - t)) = q_path.1.getVert (c - t - 1) :=
                    parentP_eq_of_adj_dist htree hadj (by omega)
                  rw [show k + 1 - (t + 1) = k - t by omega, ← hpar1, hpar2, show c - (t + 1) = c - t - 1 by omega]
              have hv_eq := hind_down k (by omega)
              rw [show k + 1 - k = 1 by omega, show c - k = idxW + 1 by omega] at hv_eq
              exact hneR hv_eq
            · have hc_val : idxW - c = k + 1 := by
                have hqd : (hasseGraph P).dist (q_path.1.getVert c) w = idxW - c :=
                  path_spine_dist htree q_path (by omega : c ≤ idxW) (by omega)
                rw [SimpleGraph.dist_comm, hceq] at hqd; omega
              exact ⟨by omega, by rw [← hceq, show c = idxW - (k + 1) by omega]⟩
          -- Now split by parity of m + s + L!
          by_cases hevL : Even (m + s + L)
          · -- Subcase 3: v is minimal, use edge e₁ = (v, x₁) and pathAddUnion
            set x₁' := px.1.getVert (L + 1)
            set C₁ := symmDiff (φ ((ψ x).take (s + L))) (φ ((ψ x).take (s + L + 1)))
            have hC₁_card : C₁.card = j := by
              have htk := list_take_append_singleton (l := ψ x) (k := s + L) (by rw [hψ_len x]; omega)
              have hlen_tk : ((ψ x).take (s + L)).length = s + L := by rw [𝒭, hψ_len x]; omega
              have hlen_x_le := hψ_len_le x; rw [hψ_len x] at hlen_x_le
              have hcard_e := (hedge ((ψ x).take (s + L)) (by omega) ((ψ x)[s + L]'(by rw [hψ_len x]; omega))).2.2.1
              rw [← htk] at hcard_e; exact hcard_e
            have hC₁_sub : C₁ ⊆ pathAddUnion m φ b (ψ y) := by
              refine (𝓁 (u := fun k =>
                if Even (m + s + k) then symmDiff (φ ((ψ x).take (s + k))) (φ ((ψ x).take (s + k + 1))) else ∅)
                (𝒥.mpr (by omega : L < dx)) |>.trans' (by simp [hevL, C₁])).trans ?_
              have hlen_x : (ψ x).length - s = dx := by rw [hψ_len x]; omega
              have hA' := hA_sub
              unfold pathAddUnion at hA' ⊢
              rw [hb, hlen_x] at hA'
              rw [hb]; exact hA'
            have hC₁_edge_eq : C₁ = symmDiff (φ (ψ (parentP htree w x₁'))) (φ (ψ x₁')) := by
              have hpx1 := (hψ_path x).2 (L + 1) (by omega)
              have hpx0 := (hψ_path x).2 L (by omega)
              rw [(hpath_step_par x L (by omega)).2, hpx0, hpx1, ← add_assoc]
            have hC₁_disj_k : ∀ k < dy,
                (x₁' ∉ Spine ∨ 1 ≤ L) →
                Disjoint C₁ (symmDiff (φ ((ψ y).take (s + k))) (φ ((ψ y).take (s + k + 1)))) := by
              intro k hk hcase
              by_cases hkl : k < L
              · rw [← hψ_take_agree k (by omega), add_assoc s k 1, ← hψ_take_agree (k + 1) (by omega), ← add_assoc s k 1]
                exact (path_edges_pairwise_disjoint (fun u hu i => (hedge u hu i).2.2.2) (hψ_len_le x)
                  (by omega : s + k < s + L) (by rw [hψ_len x]; omega)).symm
              · set yk := py.1.getVert (k + 1)
                have hyk_par := hpath_step_par y k (by omega)
                have hCy_eq : symmDiff (φ ((ψ y).take (s + k))) (φ ((ψ y).take (s + k + 1))) =
                    symmDiff (φ (ψ (parentP htree w yk))) (φ (ψ yk)) := by
                  rw [hyk_par.2, (hψ_path y).2 k (by omega), (hψ_path y).2 (k + 1) (by omega), ← add_assoc]
                have hCy_card : (symmDiff (φ (ψ (parentP htree w yk))) (φ (ψ yk))).card = j := by
                  rw [← hCy_eq]
                  have htk := list_take_append_singleton (l := ψ y) (k := s + k) (by rw [hψ_len y]; omega)
                  have hlen_tk : ((ψ y).take (s + k)).length = s + k := by rw [𝒭, hψ_len y]; omega
                  have hlen_y_le := hψ_len_le y; rw [hψ_len y] at hlen_y_le
                  have hcard_e := (hedge ((ψ y).take (s + k)) (by omega) ((ψ y)[s + k]'(by rw [hψ_len y]; omega))).2.2.1
                  rw [← htk] at hcard_e; exact hcard_e
                have hne_xy : yk ≠ x₁' := by
                  intro heq
                  by_cases hkL : k = L
                  · subst hkL; exact hne_next heq.symm
                  · have hd1 := path_spine_dist htree px (𝒯 (L + 1)) (by omega)
                    have hd2 := path_spine_dist htree py (𝒯 (k + 1)) (by omega)
                    simp only [SimpleGraph.Walk.getVert_zero, 𝓖] at hd1 hd2
                    change (hasseGraph P).dist w x₁' = L + 1 at hd1
                    change (hasseGraph P).dist w yk = k + 1 at hd2
                    rw [heq] at hd2; omega
                rw [hC₁_edge_eq, hCy_eq]
                rcases hcase with hnot_sp | hL1
                · exact hψ_edge x₁' hnot_sp yk hyk_par.1 hne_xy (by rw [← hC₁_edge_eq]; exact hC₁_card) hCy_card
                · by_cases hx1_sp : x₁' ∈ Spine
                  · have hyk_not : yk ∉ Spine := hspine_unique_child (k₁ := 0) hL1 rfl hx1_sp (by omega) hk rfl
                    exact (hψ_edge yk hyk_not x₁' (hpath_step_par x L (by omega)).1 hne_xy.symm hCy_card
                      (by rw [← hC₁_edge_eq]; exact hC₁_card)).symm
                  · exact hψ_edge x₁' hx1_sp yk hyk_par.1 hne_xy (by rw [← hC₁_edge_eq]; exact hC₁_card) hCy_card
            by_cases hcase : x₁' ∉ Spine ∨ 1 ≤ L
            · have hdisj_all : Disjoint C₁ (pathAddUnion m φ b (ψ y)) := by
                unfold pathAddUnion
                rw [hb, 𝓎]
                intro k hk
                have hklt : k < dy := by rw [hψ_len y] at hk; have := 𝒥.mp hk; omega
                split_ifs
                · exact hC₁_disj_k k hklt hcase
                · exact 𝓑 _
              have hemp : C₁ = ∅ := disjoint_self.mp (𝒶 hC₁_sub hdisj_all)
              rw [hemp, 𝓰] at hC₁_card; omega
            · -- L = 0 and x₁' ∈ Spine!
              push Not at hcase
              have hL0 : L = 0 := by omega
              have hx1_sp : x₁' ∈ Spine := hcase.1
              have hev_ms : Even (m + s) := by simpa [hL0] using hevL
              rcases 𝒡.mp hx1_sp with ⟨c, hc, hceq⟩
              have hc' := 𝒢.mp hc
              have hd_c : 𝓔 ((c : ℤ) - (idxW : ℤ)) = 1 := by
                have hd := path_spine_dist htree px (𝒯 1) (by omega)
                simp only [SimpleGraph.Walk.getVert_zero, 𝓖] at hd
                have : px.1.getVert 1 = q_path.1.getVert c := by simpa [x₁', hL0] using hceq.symm
                rw [this] at hd
                dsimp only [w] at hd
                by_cases hle : c ≤ idxW
                · have := path_spine_dist htree q_path hle (by omega); rw [SimpleGraph.dist_comm] at hd; omega
                · have := path_spine_dist htree q_path (by omega : idxW ≤ c) (by omega); omega
              have htwo : c = idxW - 1 ∨ c = idxW + 1 := by omega
              rcases htwo with rfl | rfl
              · -- x₁' = q.getVert (idxW - 1), so C₁ = symmDiff (φ b) (φ (b ++ [u[s]])) ⊆ φ u' \ φ b, contradicting hgood2!
                have hC₁_val : C₁ = symmDiff (φ b) (φ (b ++ [u[s]'(by omega)])) := by
                  have h1 : (ψ x).take (s + 0) = b := by
                    rw [← (hψ_path x).2 0 (𝒯 _), SimpleGraph.Walk.getVert_zero, hψ_w]
                  have h2 : (ψ x).take (s + 0 + 1) = b ++ [u[s]'(by omega)] := by
                    rw [← (hψ_path x).2 1 (by omega), show px.1.getVert 1 = q_path.1.getVert (idxW - 1) by
                      simpa [x₁', hL0] using hceq.symm,
                      hψ_spL 1 (𝒢.mpr ⟨by omega, by omega⟩)]
                    have := list_take_append_singleton (l := u) (k := s) (by omega)
                    have htake_u_s : u.take s = b := by rcases hbu with ⟨rest, rfl⟩; simp [hb]
                    rwa [htake_u_s] at this
                  dsimp only [C₁]; rw [hL0, h1, h2]
                have hC₁_sub_u' : C₁ ⊆ φ u' \ φ b := by
                  intro a ha
                  have haA : a ∈ pathAddUnion m φ b (ψ y) := hC₁_sub ha
                  unfold pathAddUnion at haA
                  rw [hb, 𝒬] at haA
                  rcases haA with ⟨k, hk, hak⟩
                  have hklt : k < dy := by rw [hψ_len y] at hk; have := 𝒥.mp hk; omega
                  split_ifs at hak with hevk
                  · set yk := py.1.getVert (k + 1)
                    have hyk_par := hpath_step_par y k (by omega)
                    have hCy_eq : symmDiff (φ ((ψ y).take (s + k))) (φ ((ψ y).take (s + k + 1))) =
                        symmDiff (φ (ψ (parentP htree w yk))) (φ (ψ yk)) := by
                      rw [hyk_par.2, (hψ_path y).2 k (by omega), (hψ_path y).2 (k + 1) (by omega), ← add_assoc]
                    have hyk_sp : yk ∈ Spine := by
                      by_contra hnot
                      have hne_yx : x₁' ≠ yk := by
                        intro heq
                        by_cases hk0 : k = 0
                        · subst hk0; exact hne_next (by simpa [x₁', yk, hL0] using heq)
                        · have h1 := path_spine_dist htree px (𝒯 1) (by omega)
                          have h2 := path_spine_dist htree py (𝒯 (k + 1)) (by omega)
                          simp only [SimpleGraph.Walk.getVert_zero, 𝓖] at h1 h2
                          have : px.1.getVert 1 = py.1.getVert (k + 1) := by simpa [x₁', yk, hL0] using heq
                          rw [this] at h1; omega
                      have hCy_card : (symmDiff (φ (ψ (parentP htree w yk))) (φ (ψ yk))).card = j := by
                        rw [← hCy_eq]
                        have htk := list_take_append_singleton (l := ψ y) (k := s + k) (by rw [hψ_len y]; omega)
                        have hlen_tk : ((ψ y).take (s + k)).length = s + k := by rw [𝒭, hψ_len y]; omega
                        have hlen_y_le := hψ_len_le y; rw [hψ_len y] at hlen_y_le
                        have hcard_e := (hedge ((ψ y).take (s + k)) (by omega) ((ψ y)[s + k]'(by rw [hψ_len y]; omega))).2.2.1
                        rw [← htk] at hcard_e; exact hcard_e
                      have hdisj := (hψ_edge yk hnot x₁' (hpath_step_par x L (by omega)).1 hne_yx
                        hCy_card (by rw [← hC₁_edge_eq]; exact hC₁_card)).symm
                      rw [← hC₁_edge_eq, ← hCy_eq] at hdisj
                      exact 𝒦.mp hdisj ha hak
                    have hneL_y : py.1.getVert 1 ≠ q_path.1.getVert (idxW - 1) := by
                      intro h; exact hne_next (by simpa [x₁', hL0, hceq] using h.symm)
                    have ⟨hk1_le, hyk_eq⟩ := hspine_side_R y k (by omega) hneL_y hyk_sp
                    have htake_k1 : (ψ y).take (s + k + 1) = u'.take (s + k + 1) := by
                      rw [add_assoc s k 1, ← (hψ_path y).2 (k + 1) (by omega), show py.1.getVert (k + 1) = q_path.1.getVert (idxW + (k + 1)) from hyk_eq,
                          hψ_spR (k + 1) (𝒢.mpr ⟨by omega, hk1_le⟩), ← add_assoc]
                    have htake_k : (ψ y).take (s + k) = u'.take (s + k) := by
                      have := congrArg (𝕎 (s + k)) htake_k1
                      simpa [𝓢, 𝒿 (by omega : s + k ≤ s + k + 1)] using this
                    rw [htake_k, htake_k1] at hak
                    have ha_Au' : a ∈ pathAddUnion m φ b u' := by
                      unfold pathAddUnion
                      rw [hb, hu']
                      refine 𝒬.mpr ⟨k, 𝒥.mpr (by omega), ?_⟩
                      simpa [hevk] using hak
                    have ⟨hAu'_disj, _, hφu'_eq⟩ := path_decomp hedge hbu' (by omega)
                    exact 𝒞.mpr ⟨by rw [hφu'_eq]; exact 𝓒 _ ha_Au',
                      𝒦.mp hAu'_disj ha_Au'⟩
                  · exact absurd hak (𝓍 _)
                apply hgood2
                simpa [hev_ms, ← hC₁_val] using hC₁_sub_u'
              · -- x₁' = q.getVert (idxW + 1), contradicting hgood1!
                have hC₁_val : C₁ = symmDiff (φ b) (φ (b ++ [u'[s]'(by omega)])) := by
                  have h1 : (ψ x).take (s + 0) = b := by
                    rw [← (hψ_path x).2 0 (𝒯 _), SimpleGraph.Walk.getVert_zero, hψ_w]
                  have h2 : (ψ x).take (s + 0 + 1) = b ++ [u'[s]'(by omega)] := by
                    rw [← (hψ_path x).2 1 (by omega), show px.1.getVert 1 = q_path.1.getVert (idxW + 1) by
                      simpa [x₁', hL0] using hceq.symm,
                      hψ_spR 1 (𝒢.mpr ⟨by omega, by omega⟩)]
                    have := list_take_append_singleton (l := u') (k := s) (by omega)
                    have htake_u'_s : u'.take s = b := by rcases hbu' with ⟨rest, rfl⟩; simp [hb]
                    rwa [htake_u'_s] at this
                  dsimp only [C₁]; rw [hL0, h1, h2]
                have hC₁_sub_u : C₁ ⊆ φ u \ φ b := by
                  intro a ha
                  have haA : a ∈ pathAddUnion m φ b (ψ y) := hC₁_sub ha
                  unfold pathAddUnion at haA
                  rw [hb, 𝒬] at haA
                  rcases haA with ⟨k, hk, hak⟩
                  have hklt : k < dy := by rw [hψ_len y] at hk; have := 𝒥.mp hk; omega
                  split_ifs at hak with hevk
                  · set yk := py.1.getVert (k + 1)
                    have hyk_par := hpath_step_par y k (by omega)
                    have hCy_eq : symmDiff (φ ((ψ y).take (s + k))) (φ ((ψ y).take (s + k + 1))) =
                        symmDiff (φ (ψ (parentP htree w yk))) (φ (ψ yk)) := by
                      rw [hyk_par.2, (hψ_path y).2 k (by omega), (hψ_path y).2 (k + 1) (by omega), ← add_assoc]
                    have hyk_sp : yk ∈ Spine := by
                      by_contra hnot
                      have hne_yx : x₁' ≠ yk := by
                        intro heq
                        by_cases hk0 : k = 0
                        · subst hk0; exact hne_next (by simpa [x₁', yk, hL0] using heq)
                        · have h1 := path_spine_dist htree px (𝒯 1) (by omega)
                          have h2 := path_spine_dist htree py (𝒯 (k + 1)) (by omega)
                          simp only [SimpleGraph.Walk.getVert_zero, 𝓖] at h1 h2
                          have : px.1.getVert 1 = py.1.getVert (k + 1) := by simpa [x₁', yk, hL0] using heq
                          rw [this] at h1; omega
                      have hCy_card : (symmDiff (φ (ψ (parentP htree w yk))) (φ (ψ yk))).card = j := by
                        rw [← hCy_eq]
                        have htk := list_take_append_singleton (l := ψ y) (k := s + k) (by rw [hψ_len y]; omega)
                        have hlen_tk : ((ψ y).take (s + k)).length = s + k := by rw [𝒭, hψ_len y]; omega
                        have hlen_y_le := hψ_len_le y; rw [hψ_len y] at hlen_y_le
                        have hcard_e := (hedge ((ψ y).take (s + k)) (by omega) ((ψ y)[s + k]'(by rw [hψ_len y]; omega))).2.2.1
                        rw [← htk] at hcard_e; exact hcard_e
                      have hdisj := (hψ_edge yk hnot x₁' (hpath_step_par x L (by omega)).1 hne_yx
                        hCy_card (by rw [← hC₁_edge_eq]; exact hC₁_card)).symm
                      rw [← hC₁_edge_eq, ← hCy_eq] at hdisj
                      exact 𝒦.mp hdisj ha hak
                    have hneR_y : py.1.getVert 1 ≠ q_path.1.getVert (idxW + 1) := by
                      intro h; exact hne_next (by simpa [x₁', hL0, hceq] using h.symm)
                    have ⟨hk1_le, hyk_eq⟩ := hspine_side_L y k (by omega) hneR_y hyk_sp
                    have htake_k1 : (ψ y).take (s + k + 1) = u.take (s + k + 1) := by
                      rw [add_assoc s k 1, ← (hψ_path y).2 (k + 1) (by omega), show py.1.getVert (k + 1) = q_path.1.getVert (idxW - (k + 1)) from hyk_eq,
                          hψ_spL (k + 1) (𝒢.mpr ⟨by omega, hk1_le⟩), ← add_assoc]
                    have htake_k : (ψ y).take (s + k) = u.take (s + k) := by
                      have := congrArg (𝕎 (s + k)) htake_k1
                      simpa [𝓢, 𝒿 (by omega : s + k ≤ s + k + 1)] using this
                    rw [htake_k, htake_k1] at hak
                    have ha_Au : a ∈ pathAddUnion m φ b u := by
                      unfold pathAddUnion
                      rw [hb, hu]
                      refine 𝒬.mpr ⟨k, 𝒥.mpr (by omega), ?_⟩
                      simpa [hevk] using hak
                    have ⟨hAu_disj, _, hφu_eq⟩ := path_decomp hedge hbu (by omega)
                    exact 𝒞.mpr ⟨by rw [hφu_eq]; exact 𝓒 _ ha_Au,
                      𝒦.mp hAu_disj ha_Au⟩
                  · exact absurd hak (𝓍 _)
                apply hgood1
                simpa [hev_ms, ← hC₁_val] using hC₁_sub_u
          · -- Subcase 4: v is maximal, exact dual using edge e₂ = (v, y₁) and pathRemUnion!
            set y₁' := py.1.getVert (L + 1)
            set C₂ := symmDiff (φ ((ψ y).take (s + L))) (φ ((ψ y).take (s + L + 1)))
            have hC₂_card : C₂.card = j := by
              have htk := list_take_append_singleton (l := ψ y) (k := s + L) (by rw [hψ_len y]; omega)
              have hlen_tk : ((ψ y).take (s + L)).length = s + L := by rw [𝒭, hψ_len y]; omega
              have hlen_y_le := hψ_len_le y; rw [hψ_len y] at hlen_y_le
              have hcard_e := (hedge ((ψ y).take (s + L)) (by omega) ((ψ y)[s + L]'(by rw [hψ_len y]; omega))).2.2.1
              rw [← htk] at hcard_e; exact hcard_e
            have hC₂_sub : C₂ ⊆ pathRemUnion m φ b (ψ x) := by
              refine (𝓁 (u := fun k =>
                if ¬ Even (m + s + k) then symmDiff (φ ((ψ y).take (s + k))) (φ ((ψ y).take (s + k + 1))) else ∅)
                (𝒥.mpr (by omega : L < dy)) |>.trans' (by simp [hevL, C₂])).trans ?_
              have hlen_y : (ψ y).length - s = dy := by rw [hψ_len y]; omega
              have hR' := hR_sub
              unfold pathRemUnion at hR' ⊢
              rw [hb, hlen_y] at hR'
              rw [hb]; exact hR'
            have hC₂_edge_eq : C₂ = symmDiff (φ (ψ (parentP htree w y₁'))) (φ (ψ y₁')) := by
              have hpy1 := (hψ_path y).2 (L + 1) (by omega)
              have hpy0 := (hψ_path y).2 L (by omega)
              rw [(hpath_step_par y L (by omega)).2, hpy0, hpy1, ← add_assoc]
            have hC₂_disj_k : ∀ k < dx,
                (y₁' ∉ Spine ∨ 1 ≤ L) →
                Disjoint C₂ (symmDiff (φ ((ψ x).take (s + k))) (φ ((ψ x).take (s + k + 1)))) := by
              intro k hk hcase
              by_cases hkl : k < L
              · rw [hψ_take_agree k (by omega), add_assoc s k 1, hψ_take_agree (k + 1) (by omega), ← add_assoc s k 1]
                exact (path_edges_pairwise_disjoint (fun u hu i => (hedge u hu i).2.2.2) (hψ_len_le y)
                  (by omega : s + k < s + L) (by rw [hψ_len y]; omega)).symm
              · set xk := px.1.getVert (k + 1)
                have hxk_par := hpath_step_par x k (by omega)
                have hCx_eq : symmDiff (φ ((ψ x).take (s + k))) (φ ((ψ x).take (s + k + 1))) =
                    symmDiff (φ (ψ (parentP htree w xk))) (φ (ψ xk)) := by
                  rw [hxk_par.2, (hψ_path x).2 k (by omega), (hψ_path x).2 (k + 1) (by omega), ← add_assoc]
                have hCx_card : (symmDiff (φ (ψ (parentP htree w xk))) (φ (ψ xk))).card = j := by
                  rw [← hCx_eq]
                  have htk := list_take_append_singleton (l := ψ x) (k := s + k) (by rw [hψ_len x]; omega)
                  have hlen_tk : ((ψ x).take (s + k)).length = s + k := by rw [𝒭, hψ_len x]; omega
                  have hlen_x_le := hψ_len_le x; rw [hψ_len x] at hlen_x_le
                  have hcard_e := (hedge ((ψ x).take (s + k)) (by omega) ((ψ x)[s + k]'(by rw [hψ_len x]; omega))).2.2.1
                  rw [← htk] at hcard_e; exact hcard_e
                have hne_yx : xk ≠ y₁' := by
                  intro heq
                  by_cases hkL : k = L
                  · subst hkL; exact hne_next heq
                  · have hd1 := path_spine_dist htree py (𝒯 (L + 1)) (by omega)
                    have hd2 := path_spine_dist htree px (𝒯 (k + 1)) (by omega)
                    simp only [SimpleGraph.Walk.getVert_zero, 𝓖] at hd1 hd2
                    change (hasseGraph P).dist w y₁' = L + 1 at hd1
                    change (hasseGraph P).dist w xk = k + 1 at hd2
                    rw [heq] at hd2; omega
                rw [hC₂_edge_eq, hCx_eq]
                rcases hcase with hnot_sp | hL1
                · exact hψ_edge y₁' hnot_sp xk hxk_par.1 hne_yx (by rw [← hC₂_edge_eq]; exact hC₂_card) hCx_card
                · by_cases hy1_sp : y₁' ∈ Spine
                  · have hxk_not : xk ∉ Spine := hspine_unique_child' hL1 rfl hy1_sp (by omega) hk rfl
                    exact (hψ_edge xk hxk_not y₁' (hpath_step_par y L (by omega)).1 hne_yx.symm hCx_card
                      (by rw [← hC₂_edge_eq]; exact hC₂_card)).symm
                  · exact hψ_edge y₁' hy1_sp xk hxk_par.1 hne_yx (by rw [← hC₂_edge_eq]; exact hC₂_card) hCx_card
            by_cases hcase : y₁' ∉ Spine ∨ 1 ≤ L
            · have hdisj_all : Disjoint C₂ (pathRemUnion m φ b (ψ x)) := by
                unfold pathRemUnion
                rw [hb, 𝓎]
                intro k hk
                have hklt : k < dx := by rw [hψ_len x] at hk; have := 𝒥.mp hk; omega
                split_ifs
                · exact 𝓑 _
                · exact hC₂_disj_k k hklt hcase
              have hemp : C₂ = ∅ := disjoint_self.mp (𝒶 hC₂_sub hdisj_all)
              rw [hemp, 𝓰] at hC₂_card; omega
            · push Not at hcase
              have hL0 : L = 0 := by omega
              have hy1_sp : y₁' ∈ Spine := hcase.1
              have hnev_ms : ¬ Even (m + s) := by simpa [hL0] using hevL
              rcases 𝒡.mp hy1_sp with ⟨c, hc, hceq⟩
              have hc' := 𝒢.mp hc
              have hd_c : 𝓔 ((c : ℤ) - (idxW : ℤ)) = 1 := by
                have hd := path_spine_dist htree py (𝒯 1) (by omega)
                simp only [SimpleGraph.Walk.getVert_zero, 𝓖] at hd
                have : py.1.getVert 1 = q_path.1.getVert c := by simpa [y₁', hL0] using hceq.symm
                rw [this] at hd
                dsimp only [w] at hd
                by_cases hle : c ≤ idxW
                · have := path_spine_dist htree q_path hle (by omega); rw [SimpleGraph.dist_comm] at hd; omega
                · have := path_spine_dist htree q_path (by omega : idxW ≤ c) (by omega); omega
              have htwo : c = idxW - 1 ∨ c = idxW + 1 := by omega
              rcases htwo with rfl | rfl
              · have hC₂_val : C₂ = symmDiff (φ b) (φ (b ++ [u[s]'(by omega)])) := by
                  have h1 : (ψ y).take (s + 0) = b := by
                    rw [← (hψ_path y).2 0 (𝒯 _), SimpleGraph.Walk.getVert_zero, hψ_w]
                  have h2 : (ψ y).take (s + 0 + 1) = b ++ [u[s]'(by omega)] := by
                    rw [← (hψ_path y).2 1 (by omega), show py.1.getVert 1 = q_path.1.getVert (idxW - 1) by
                      simpa [y₁', hL0] using hceq.symm,
                      hψ_spL 1 (𝒢.mpr ⟨by omega, by omega⟩)]
                    have := list_take_append_singleton (l := u) (k := s) (by omega)
                    have htake_u_s : u.take s = b := by rcases hbu with ⟨rest, rfl⟩; simp [hb]
                    rwa [htake_u_s] at this
                  dsimp only [C₂]; rw [hL0, h1, h2]
                have hC₂_sub_u' : C₂ ⊆ φ b \ φ u' := by
                  intro a ha
                  have haR : a ∈ pathRemUnion m φ b (ψ x) := hC₂_sub ha
                  unfold pathRemUnion at haR
                  rw [hb, 𝒬] at haR
                  rcases haR with ⟨k, hk, hak⟩
                  have hklt : k < dx := by rw [hψ_len x] at hk; have := 𝒥.mp hk; omega
                  split_ifs at hak with hnevk
                  · exact absurd hak (𝓍 _)
                  · set xk := px.1.getVert (k + 1)
                    have hxk_par := hpath_step_par x k (by omega)
                    have hCx_eq : symmDiff (φ ((ψ x).take (s + k))) (φ ((ψ x).take (s + k + 1))) =
                        symmDiff (φ (ψ (parentP htree w xk))) (φ (ψ xk)) := by
                      rw [hxk_par.2, (hψ_path x).2 k (by omega), (hψ_path x).2 (k + 1) (by omega), ← add_assoc]
                    have hxk_sp : xk ∈ Spine := by
                      by_contra hnot
                      have hne_xy : y₁' ≠ xk := by
                        intro heq
                        by_cases hk0 : k = 0
                        · subst hk0; exact hne_next (by simpa [y₁', xk, hL0] using heq.symm)
                        · have h1 := path_spine_dist htree py (𝒯 1) (by omega)
                          have h2 := path_spine_dist htree px (𝒯 (k + 1)) (by omega)
                          simp only [SimpleGraph.Walk.getVert_zero, 𝓖] at h1 h2
                          have : py.1.getVert 1 = px.1.getVert (k + 1) := by simpa [y₁', xk, hL0] using heq
                          rw [this] at h1; omega
                      have hCx_card : (symmDiff (φ (ψ (parentP htree w xk))) (φ (ψ xk))).card = j := by
                        rw [← hCx_eq]
                        have htk := list_take_append_singleton (l := ψ x) (k := s + k) (by rw [hψ_len x]; omega)
                        have hlen_tk : ((ψ x).take (s + k)).length = s + k := by rw [𝒭, hψ_len x]; omega
                        have hlen_x_le := hψ_len_le x; rw [hψ_len x] at hlen_x_le
                        have hcard_e := (hedge ((ψ x).take (s + k)) (by omega) ((ψ x)[s + k]'(by rw [hψ_len x]; omega))).2.2.1
                        rw [← htk] at hcard_e; exact hcard_e
                      have hdisj := (hψ_edge xk hnot y₁' (hpath_step_par y L (by omega)).1 hne_xy
                        hCx_card (by rw [← hC₂_edge_eq]; exact hC₂_card)).symm
                      rw [← hC₂_edge_eq, ← hCx_eq] at hdisj
                      exact 𝒦.mp hdisj ha hak
                    have hneL_x : px.1.getVert 1 ≠ q_path.1.getVert (idxW - 1) := by
                      intro h; exact hne_next (by simpa [y₁', hL0, hceq] using h)
                    have ⟨hk1_le, hxk_eq⟩ := hspine_side_R x k (by omega) hneL_x hxk_sp
                    have htake_k1 : (ψ x).take (s + k + 1) = u'.take (s + k + 1) := by
                      rw [add_assoc s k 1, ← (hψ_path x).2 (k + 1) (by omega), show px.1.getVert (k + 1) = q_path.1.getVert (idxW + (k + 1)) from hxk_eq,
                          hψ_spR (k + 1) (𝒢.mpr ⟨by omega, hk1_le⟩), ← add_assoc]
                    have htake_k : (ψ x).take (s + k) = u'.take (s + k) := by
                      have := congrArg (𝕎 (s + k)) htake_k1
                      simpa [𝓢, 𝒿 (by omega : s + k ≤ s + k + 1)] using this
                    rw [htake_k, htake_k1] at hak
                    have ha_Ru' : a ∈ pathRemUnion m φ b u' := by
                      unfold pathRemUnion
                      rw [hb, hu']
                      refine 𝒬.mpr ⟨k, 𝒥.mpr (by omega), ?_⟩
                      simpa [hnevk] using hak
                    have ⟨hAu'_disj, hRu'_sub, hφu'_eq⟩ := path_decomp hedge hbu' (by omega)
                    refine 𝒞.mpr ⟨hRu'_sub ha_Ru', ?_⟩
                    rw [hφu'_eq, 𝒽]
                    rintro (h1 | h2)
                    · exact (𝒞.mp h1).2 ha_Ru'
                    · exact 𝒦.mp hAu'_disj h2 (hRu'_sub ha_Ru')
                apply hgood2
                simpa [hnev_ms, ← hC₂_val] using hC₂_sub_u'
              · have hC₂_val : C₂ = symmDiff (φ b) (φ (b ++ [u'[s]'(by omega)])) := by
                  have h1 : (ψ y).take (s + 0) = b := by
                    rw [← (hψ_path y).2 0 (𝒯 _), SimpleGraph.Walk.getVert_zero, hψ_w]
                  have h2 : (ψ y).take (s + 0 + 1) = b ++ [u'[s]'(by omega)] := by
                    rw [← (hψ_path y).2 1 (by omega), show py.1.getVert 1 = q_path.1.getVert (idxW + 1) by
                      simpa [y₁', hL0] using hceq.symm,
                      hψ_spR 1 (𝒢.mpr ⟨by omega, by omega⟩)]
                    have := list_take_append_singleton (l := u') (k := s) (by omega)
                    have htake_u'_s : u'.take s = b := by rcases hbu' with ⟨rest, rfl⟩; simp [hb]
                    rwa [htake_u'_s] at this
                  dsimp only [C₂]; rw [hL0, h1, h2]
                have hC₂_sub_u : C₂ ⊆ φ b \ φ u := by
                  intro a ha
                  have haR : a ∈ pathRemUnion m φ b (ψ x) := hC₂_sub ha
                  unfold pathRemUnion at haR
                  rw [hb, 𝒬] at haR
                  rcases haR with ⟨k, hk, hak⟩
                  have hklt : k < dx := by rw [hψ_len x] at hk; have := 𝒥.mp hk; omega
                  split_ifs at hak with hnevk
                  · exact absurd hak (𝓍 _)
                  · set xk := px.1.getVert (k + 1)
                    have hxk_par := hpath_step_par x k (by omega)
                    have hCx_eq : symmDiff (φ ((ψ x).take (s + k))) (φ ((ψ x).take (s + k + 1))) =
                        symmDiff (φ (ψ (parentP htree w xk))) (φ (ψ xk)) := by
                      rw [hxk_par.2, (hψ_path x).2 k (by omega), (hψ_path x).2 (k + 1) (by omega), ← add_assoc]
                    have hxk_sp : xk ∈ Spine := by
                      by_contra hnot
                      have hne_xy : y₁' ≠ xk := by
                        intro heq
                        by_cases hk0 : k = 0
                        · subst hk0; exact hne_next (by simpa [y₁', xk, hL0] using heq.symm)
                        · have h1 := path_spine_dist htree py (𝒯 1) (by omega)
                          have h2 := path_spine_dist htree px (𝒯 (k + 1)) (by omega)
                          simp only [SimpleGraph.Walk.getVert_zero, 𝓖] at h1 h2
                          have : py.1.getVert 1 = px.1.getVert (k + 1) := by simpa [y₁', xk, hL0] using heq
                          rw [this] at h1; omega
                      have hCx_card : (symmDiff (φ (ψ (parentP htree w xk))) (φ (ψ xk))).card = j := by
                        rw [← hCx_eq]
                        have htk := list_take_append_singleton (l := ψ x) (k := s + k) (by rw [hψ_len x]; omega)
                        have hlen_tk : ((ψ x).take (s + k)).length = s + k := by rw [𝒭, hψ_len x]; omega
                        have hlen_x_le := hψ_len_le x; rw [hψ_len x] at hlen_x_le
                        have hcard_e := (hedge ((ψ x).take (s + k)) (by omega) ((ψ x)[s + k]'(by rw [hψ_len x]; omega))).2.2.1
                        rw [← htk] at hcard_e; exact hcard_e
                      have hdisj := (hψ_edge xk hnot y₁' (hpath_step_par y L (by omega)).1 hne_xy
                        hCx_card (by rw [← hC₂_edge_eq]; exact hC₂_card)).symm
                      rw [← hC₂_edge_eq, ← hCx_eq] at hdisj
                      exact 𝒦.mp hdisj ha hak
                    have hneR_x : px.1.getVert 1 ≠ q_path.1.getVert (idxW + 1) := by
                      intro h; exact hne_next (by simpa [y₁', hL0, hceq] using h)
                    have ⟨hk1_le, hxk_eq⟩ := hspine_side_L x k (by omega) hneR_x hxk_sp
                    have htake_k1 : (ψ x).take (s + k + 1) = u.take (s + k + 1) := by
                      rw [add_assoc s k 1, ← (hψ_path x).2 (k + 1) (by omega), show px.1.getVert (k + 1) = q_path.1.getVert (idxW - (k + 1)) from hxk_eq,
                          hψ_spL (k + 1) (𝒢.mpr ⟨by omega, hk1_le⟩), ← add_assoc]
                    have htake_k : (ψ x).take (s + k) = u.take (s + k) := by
                      have := congrArg (𝕎 (s + k)) htake_k1
                      simpa [𝓢, 𝒿 (by omega : s + k ≤ s + k + 1)] using this
                    rw [htake_k, htake_k1] at hak
                    have ha_Ru : a ∈ pathRemUnion m φ b u := by
                      unfold pathRemUnion
                      rw [hb, hu]
                      refine 𝒬.mpr ⟨k, 𝒥.mpr (by omega), ?_⟩
                      simpa [hnevk] using hak
                    have ⟨hAu_disj, hRu_sub, hφu_eq⟩ := path_decomp hedge hbu (by omega)
                    refine 𝒞.mpr ⟨hRu_sub ha_Ru, ?_⟩
                    rw [hφu_eq, 𝒽]
                    rintro (h1 | h2)
                    · exact (𝒞.mp h1).2 ha_Ru
                    · exact 𝒦.mp hAu_disj h2 (hRu_sub ha_Ru)
                apply hgood1
                simpa [hnev_ms, ← hC₂_val] using hC₂_sub_u
  exact ⟨f, hf_mono, hf_ref, ⟨q_path.1.getVert (idxW - (m - s)), by change φ (ψ _) = φ u; rw [hψ_t]⟩,
    ⟨q_path.1.getVert (idxW + (m - s)), by change φ (ψ _) = φ u'; rw [hψ_t']⟩⟩

private def doubleFactOdd : ℕ → ℕ
  | 0 => 1
  | d + 1 => (2 * d + 3) * doubleFactOdd d

private lemma doubleFactOdd_pos (d : ℕ) : 0 < doubleFactOdd d := by
  induction d with
  | zero => exact Nat.one_pos
  | succ d ih => unfold doubleFactOdd; positivity

/-- Independence number bound `|I| ≤ (2m + 1)!!` for any color class on depth-`m` leaves `A`. -/
private lemma caseI_color_class_le {n m j r : ℕ} (hj : 1 ≤ j)
    {φ : List (Fin r) → Finset (Fin n)}
    (_hsd : ∀ l : List (Fin r), l.length ≤ 2 * m + 1 → (symmDiff (φ l) (φ [])).card = l.length * j)
    (hedge : ∀ u : List (Fin r), u.length < 2 * m + 1 → ∀ i : Fin r,
      (symmDiff (φ u) (φ (u ++ [i]))).card = j ∧
      Disjoint (symmDiff (φ u) (φ (u ++ [i]))) (symmDiff (φ u) (φ [])))
    (hsib : ∀ u : List (Fin r), u.length < 2 * m + 1 → ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ →
      Disjoint (symmDiff (φ u) (φ (u ++ [i₁]))) (symmDiff (φ u) (φ (u ++ [i₂]))))
    (I : Finset (Fin m → Fin r))
    (hno_good : ∀ v₁ ∈ I, ∀ v₂ ∈ I, ∀ (s : ℕ) (hs : s < m),
      (𝒨 v₁).take s = (𝒨 v₂).take s → v₁ ⟨s, hs⟩ ≠ v₂ ⟨s, hs⟩ →
      let b := (𝒨 v₁).take s
      symmDiff (φ b) (φ (b ++ [v₂ ⟨s, hs⟩])) ⊆
        (if Even (m + s) then φ (𝒨 v₁) \ φ b else φ b \ φ (𝒨 v₁)) ∨
      symmDiff (φ b) (φ (b ++ [v₁ ⟨s, hs⟩])) ⊆
        (if Even (m + s) then φ (𝒨 v₂) \ φ b else φ b \ φ (𝒨 v₂))) :
    I.card ≤ doubleFactOdd m := by
  classical
  -- Prove by induction on d ≤ m: for every b of length m - d, |{v ∈ I | b <+: ofFn v}| ≤ doubleFactOdd d
  have hind : ∀ d ≤ m, ∀ b : List (Fin r), b.length = m - d →
      (I.filter (fun v => b <+: 𝒨 v)).card ≤ doubleFactOdd d := by
    intro d
    induction d with
    | zero =>
      intro _ b hb
      have hsub : I.filter (fun v => b <+: 𝒨 v) ⊆ {fun k : Fin m => b[k.val]'(by omega)} := by
        intro v hv
        have hpref := (𝒜.mp hv).2
        have heq : 𝒨 v = b := by
          rcases hpref with ⟨rest, hrest⟩
          have hlen := congrArg 𝓯 hrest
          rw [𝓩, 𝒰] at hlen
          have hrest0 : rest = [] := 𝓮.mp (by omega)
          rw [hrest0, 𝕴] at hrest
          exact hrest.symm
        rw [𝓚]
        ext k
        have := congrArg (fun l : List (Fin r) => l[k.val]?) heq
        simp only [𝔑, k.isLt, ↓reduceDIte, 𝓜 (by omega : k.val < b.length), 𝔍] at this
        exact congrArg Fin.val this
      exact (𝒤 hsub).trans (by simp [doubleFactOdd])
    | succ d ih =>
      intro hd b hb
      set s := m - (d + 1)
      have hs : s < m := by omega
      let S : Finset (Fin r) := 𝒠.filter (fun i =>
        (I.filter (fun v => b ++ [i] <+: 𝒨 v)).Nonempty)
      -- Partition I.filter (b <+: ofFn v) by v ⟨s, hs⟩ ∈ S
      have hpart : (I.filter (fun v => b <+: 𝒨 v)).card =
          ∑ i ∈ S, (I.filter (fun v => b ++ [i] <+: 𝒨 v)).card := by
        rw [← 𝔦]
        · congr 1; ext v
          simp only [𝒬, 𝒜, S, 𝒣, true_and]
          constructor
          · rintro ⟨hvI, hpref⟩
            have hbi : b ++ [v ⟨s, hs⟩] <+: 𝒨 v := by
              rcases hpref with ⟨rest, hrest⟩
              have hne : rest ≠ [] := by
                intro h0; rw [h0, 𝕴] at hrest
                have := congrArg 𝓯 hrest; rw [𝒰] at this; omega
              rcases ĺ hne with ⟨hd_r, tl_r, rfl⟩
              have hhd : hd_r = v ⟨s, hs⟩ := by
                have := congrArg (fun l : List (Fin r) => l[s]?) hrest
                rw [𝓵 (by omega), show s - b.length = 0 by omega, 𝓻, 𝔑, dif_pos hs] at this
                exact 𝔳 this
              subst hhd
              exact ⟨tl_r, by simpa [𝓲] using hrest⟩
            exact ⟨v ⟨s, hs⟩, ⟨v, 𝒜.mpr ⟨hvI, hbi⟩⟩, hvI, hbi⟩
          · rintro ⟨i, _, hvI, hbi⟩
            exact ⟨hvI, (𝕨 b [i]).trans hbi⟩
        · intro i₁ _ i₂ _ hne
          rw [𝔌, 𝒦]; intro v h1 h2
          rcases (𝒜.mp h1).2 with ⟨r1, hr1⟩
          rcases (𝒜.mp h2).2 with ⟨r2, hr2⟩
          have h1s := congrArg (fun l : List (Fin r) => l[s]?) (hr1.trans hr2.symm)
          simp only [𝓲, 𝔣, 𝓵 (show b.length ≤ s by omega),
            show s - b.length = 0 by omega, 𝓻, 𝔍] at h1s
          exact hne h1s
      -- Bound |S| ≤ 2 * d + 3 by tournament out-degree bound
      have hS_le : S.card ≤ 2 * d + 3 := by
        let wit : Fin r → (Fin m → Fin r) := fun i =>
          if h : (I.filter (fun v => b ++ [i] <+: 𝒨 v)).Nonempty then h.choose else fun _ => i
        have hwit : ∀ i ∈ S, wit i ∈ I ∧ b ++ [i] <+: 𝒨 (wit i) := by
          intro i hi
          have hne := (𝒜.mp hi).2
          have hspec := hne.choose_spec
          have hmem := 𝒜.mp hspec
          simpa [wit, hne] using hmem
        let Rel : Fin r → Fin r → Prop := fun i i' =>
          symmDiff (φ b) (φ (b ++ [i'])) ⊆
            (if Even (m + s) then φ (𝒨 (wit i)) \ φ b else φ b \ φ (𝒨 (wit i)))
        -- For every i ∈ S, |{i' ∈ S | Rel i i'}| ≤ d + 1
        have hout : ∀ i ∈ S, (S.filter (fun i' => Rel i i')).card ≤ d + 1 := by
          intro i hi
          set Ti := S.filter (fun i' => Rel i i')
          set Diff := if Even (m + s) then φ (𝒨 (wit i)) \ φ b else φ b \ φ (𝒨 (wit i))
          have hDiff_card : Diff.card ≤ (d + 1) * j := by
            have hsub_sd : Diff ⊆ symmDiff (φ (𝒨 (wit i))) (φ b) := by
              dsimp only [Diff]
              split_ifs
              · intro a ha; exact 𝒷.mpr (Or.inl (𝒞.mp ha))
              · intro a ha; exact 𝒷.mpr (Or.inr (𝒞.mp ha))
            have hsd_le : (symmDiff (φ (𝒨 (wit i))) (φ b)).card ≤ (d + 1) * j := by
              have hbi : b <+: 𝒨 (wit i) := (𝕨 b [i]).trans (hwit i hi).2
              set v := 𝒨 (wit i)
              have hv_len : v.length = m := 𝒰
              have htake_b : v.take s = b := by
                rcases hbi with ⟨rest, hrest⟩
                rw [← hrest, 𝕄 hb]
              have hind_sd : ∀ t ≤ d + 1, (symmDiff (φ (v.take (s + t))) (φ b)).card ≤ t * j := by
                intro t
                induction t with
                | zero => intro _; rw [𝓼, htake_b]; simp
                | succ t iht =>
                  intro ht
                  have htk := list_take_append_singleton (l := v) (k := s + t) (by omega)
                  have hlt_len : (v.take (s + t)).length = s + t := by rw [𝒭]; omega
                  have he_card : (symmDiff (φ (v.take (s + t + 1))) (φ (v.take (s + t)))).card = j := by
                    rw [symmDiff_comm, htk]
                    exact (hedge (v.take (s + t)) (by omega) (v[s + t]'(by omega))).1
                  calc (symmDiff (φ (v.take (s + (t + 1)))) (φ b)).card
                      ≤ (symmDiff (φ (v.take (s + t + 1))) (φ (v.take (s + t)))).card +
                        (symmDiff (φ (v.take (s + t))) (φ b)).card := symmDiff_card_triangle _ _ _
                    _ ≤ j + t * j := 𝔪 (le_of_eq he_card) (iht (by omega))
                    _ = (t + 1) * j := by ring
              have hfinal := hind_sd (d + 1) (le_refl _)
              rw [show s + (d + 1) = v.length by omega, 𝓘] at hfinal
              exact hfinal
            exact (𝒤 hsub_sd).trans hsd_le
          have hdisj_Ti : 𝕟 (↑Ti) (fun i' => symmDiff (φ b) (φ (b ++ [i']))) := by
            intro i₁ _ i₂ _ hne
            exact hsib b (by omega) i₁ i₂ hne
          have hbiU_sub : Ti.biUnion (fun i' => symmDiff (φ b) (φ (b ++ [i']))) ⊆ Diff := by
            rw [Ĕ]
            intro i' hi'
            exact (𝒜.mp hi').2
          have hmul : Ti.card * j ≤ (d + 1) * j := by
            calc Ti.card * j
                = ∑ _i' ∈ Ti, j := by rw [𝒱, smul_eq_mul]
              _ = ∑ i' ∈ Ti, (symmDiff (φ b) (φ (b ++ [i']))).card := 𝒲 rfl fun i' _ => ((hedge b (by omega) i').1).symm
              _ = (Ti.biUnion (fun i' => symmDiff (φ b) (φ (b ++ [i'])))).card :=
                  (𝔦 hdisj_Ti).symm
              _ ≤ Diff.card := 𝒤 hbiU_sub
              _ ≤ (d + 1) * j := hDiff_card
          exact 𝔔 hmul hj
        -- Every distinct pair (i, i') in S satisfies Rel i i' ∨ Rel i' i
        have hcomp : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → Rel i i' ∨ Rel i' i := by
          intro i hi i' hi' hne
          have ⟨hiI, hbi⟩ := hwit i hi
          have ⟨hi'I, hbi'⟩ := hwit i' hi'
          have htake1 : (𝒨 (wit i)).take s = b := by
            rcases hbi with ⟨rest, hrest⟩
            rw [← hrest, 𝓲, 𝕄 hb]
          have htake2 : (𝒨 (wit i')).take s = b := by
            rcases hbi' with ⟨rest, hrest⟩
            rw [← hrest, 𝓲, 𝕄 hb]
          have hval1 : wit i ⟨s, hs⟩ = i := by
            rcases hbi with ⟨rest, hrest⟩
            have := congrArg (fun l : List (Fin r) => l[s]?) hrest
            rw [𝓲, 𝔣, 𝓵 (by omega),
                show s - b.length = 0 by omega, 𝓻, 𝔑, dif_pos hs] at this
            exact (𝔳 this).symm
          have hval2 : wit i' ⟨s, hs⟩ = i' := by
            rcases hbi' with ⟨rest, hrest⟩
            have := congrArg (fun l : List (Fin r) => l[s]?) hrest
            rw [𝓲, 𝔣, 𝓵 (by omega),
                show s - b.length = 0 by omega, 𝓻, 𝔑, dif_pos hs] at this
            exact (𝔳 this).symm
          have hng := hno_good (wit i) hiI (wit i') hi'I s hs (htake1.trans htake2.symm)
            (by rw [hval1, hval2]; exact hne)
          simpa [Rel, htake1, hval1, hval2] using hng
        -- Double count distinct ordered pairs in S × S
        let Pairs := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
        have hPairs_card : Pairs.card = S.card * (S.card - 1) := by
          have hdiag : ((S ×ˢ S).filter (fun p => p.1 = p.2)).card = S.card := by
            have heq : (S ×ˢ S).filter (fun p => p.1 = p.2) = S.image (fun i => (i, i)) := by
              ext ⟨a, c⟩; simp only [𝒜, 𝓄, 𝒡]
              constructor
              · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
              · rintro ⟨a, ha, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨⟨ha, ha⟩, rfl⟩
            rw [heq, 𝒸 _ (fun _ _ h => (Prod.mk.inj h).1)]
          have hsum := 𝓡 (s := S ×ˢ S) (p := fun p => p.1 = p.2)
          rw [hdiag, 𝔊] at hsum
          have hPairs_eq : Pairs = (S ×ˢ S).filter (fun p => ¬ p.1 = p.2) := rfl
          rw [hPairs_eq]
          cases hSc : S.card with
          | zero => rw [hSc] at hsum; omega
          | succ k => rw [hSc] at hsum; simp [Nat.mul_succ] at hsum ⊢; omega
        have hPairs_cov : Pairs ⊆ (S ×ˢ S).filter (fun p => Rel p.1 p.2) ∪
            (S ×ˢ S).filter (fun p => Rel p.2 p.1) := by
          intro ⟨a, c⟩ hp
          have ⟨hpS, hne⟩ := 𝒜.mp hp
          have ⟨ha, hc⟩ := 𝓄.mp hpS
          rcases hcomp a ha c hc hne with h1 | h2
          · exact 𝓦 _ (𝒜.mpr ⟨hpS, h1⟩)
          · exact 𝓒 _ (𝒜.mpr ⟨hpS, h2⟩)
        have hcnt1 : ((S ×ˢ S).filter (fun p => Rel p.1 p.2)).card ≤ S.card * (d + 1) := by
          have hbi : (S ×ˢ S).filter (fun p => Rel p.1 p.2) =
              S.biUnion (fun i => (S.filter (fun i' => Rel i i')).image (fun i' => (i, i'))) := by
            ext ⟨a, c⟩
            simp only [𝒜, 𝓄, 𝒬, 𝒡]
            constructor
            · rintro ⟨⟨ha, hc⟩, hrel⟩; exact ⟨a, ha, c, ⟨hc, hrel⟩, rfl⟩
            · rintro ⟨a', ha', c', ⟨hc', hrel⟩, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨⟨ha', hc'⟩, hrel⟩
          rw [hbi]
          calc (S.biUnion _).card ≤ ∑ i ∈ S, ((S.filter (fun i' => Rel i i')).image (fun i' => (i, i'))).card := 𝒺
            _ ≤ ∑ i ∈ S, (S.filter (fun i' => Rel i i')).card := 𝒳 fun _ _ => 𝔃
            _ ≤ ∑ _i ∈ S, (d + 1) := 𝒳 fun i hi => hout i hi
            _ = S.card * (d + 1) := by rw [𝒱, smul_eq_mul]
        have hcnt2 : ((S ×ˢ S).filter (fun p => Rel p.2 p.1)).card =
            ((S ×ˢ S).filter (fun p => Rel p.1 p.2)).card := by
          refine ē (fun p _ => (p.2, p.1))
            (fun p hp => by
              have ⟨h1, h2⟩ := 𝒜.mp hp
              have ⟨ha, hc⟩ := 𝓄.mp h1
              exact 𝒜.mpr ⟨𝓄.mpr ⟨hc, ha⟩, h2⟩)
            (fun _ _ _ _ h => by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1)
            (fun p hp => by
              have ⟨h1, h2⟩ := 𝒜.mp hp
              have ⟨ha, hc⟩ := 𝓄.mp h1
              exact ⟨(p.2, p.1), 𝒜.mpr ⟨𝓄.mpr ⟨hc, ha⟩, h2⟩, rfl⟩)
        have hmul_le : S.card * (S.card - 1) ≤ S.card * (2 * (d + 1)) := by
          calc S.card * (S.card - 1) = Pairs.card := hPairs_card.symm
            _ ≤ ((S ×ˢ S).filter (fun p => Rel p.1 p.2) ∪ (S ×ˢ S).filter (fun p => Rel p.2 p.1)).card := 𝒤 hPairs_cov
            _ ≤ ((S ×ˢ S).filter (fun p => Rel p.1 p.2)).card +
                ((S ×ˢ S).filter (fun p => Rel p.2 p.1)).card := 𝓛 _ _
            _ ≤ S.card * (d + 1) + S.card * (d + 1) := by rw [hcnt2]; exact 𝔪 hcnt1 hcnt1
            _ = S.card * (2 * (d + 1)) := by ring
        by_cases hS0 : S.card = 0
        · omega
        · have := Nat.le_of_mul_le_mul_left hmul_le (𝓺 hS0)
          omega
      calc (I.filter (fun v => b <+: 𝒨 v)).card
          = ∑ i ∈ S, (I.filter (fun v => b ++ [i] <+: 𝒨 v)).card := hpart
        _ ≤ ∑ _i ∈ S, doubleFactOdd d := 𝒳 fun i _ =>
            ih (by omega) (b ++ [i]) (by simp [hb]; omega)
        _ = S.card * doubleFactOdd d := by rw [𝒱, smul_eq_mul]
        _ ≤ (2 * d + 3) * doubleFactOdd d := 𝓆 _ hS_le
        _ = doubleFactOdd (d + 1) := rfl
  have hfinal := hind m (le_refl m) [] (by simp)
  simpa using hfinal

set_option maxHeartbeats 1200000 in
/-- Case I complete bound (`1 ≤ j ≤ K`). -/
private lemma caseI_bound {P : Type} [Fintype P] [PartialOrder P]
    (hcard : 3 ≤ 𝒧 P) (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2)
    {x₀ x₁ : P} (hx₀ : isMin x₀) (hx₁ : isMin x₁)
    (q_path : (hasseGraph P).Path x₀ x₁) (hqlen : q_path.1.length = 2 * mMin P) (hm : 1 ≤ mMin P)
    {ε : ℝ} (hε : 0 < ε)
    {n q j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ 18 * mMin P + 50)
    (hn_w : n / 4 + (18 * mMin P + 50) ≤ n / 2 - w n)
    (hn_20 : 20 ≤ n)
    (hn_r : let K := 18 * mMin P + 50
            let c₁ := ε ^ 2 / (128 * (K : ℝ) * ((K + 1 : ℕ) : ℝ) * (5 : ℝ) ^ K * (K.factorial : ℝ))
            let δ₁ := c₁ / (8 * (K : ℝ) * (2 : ℝ) ^ ((2 * mMin P + 1) * K))
            (𝒧 P * (K + 1) + 2 : ℝ) ≤ δ₁ * (n : ℝ) ∧
            ((2 * mMin P + 2) * K + 2 : ℝ) ≤ c₁ * (n : ℝ) / 4)
    {F F₀ D_j : Finset (Finset (Fin n))}
    (hF₀F : F₀ ⊆ F) (hD_jF₀ : D_j ⊆ F₀)
    (hF₀_ub : (F₀.card : ℝ) ≤ 2 * (𝒝 n (n / 2) : ℝ))
    (hF₀_win : ∀ S ∈ F₀, 𝓔 ((S.card : ℤ) - (n / 2 : ℤ)) ≤ w n)
    (hDj_card : (ε / (4 * ((18 * mMin P + 50 + 1 : ℕ) : ℝ))) * (𝒝 n (n / 2) : ℝ) ≤ (D_j.card : ℝ))
    (hDj_deg : ∀ S ∈ D_j,
      (ε / (8 * ((18 * mMin P + 50 : ℕ) : ℝ))) * (𝒝 (n - S.card) j : ℝ) ≤
        ((F₀.filter (fun T => S ⊆ T ∧ T.card = S.card + j)).card : ℝ))
    {c : ↥F → Fin q} (hrain : IsRainbowColoring P F true c) :
    let K := 18 * mMin P + 50
    let c₁ := ε ^ 2 / (128 * (K : ℝ) * ((K + 1 : ℕ) : ℝ) * (5 : ℝ) ^ K * (K.factorial : ℝ))
    let δ₁ := c₁ / (8 * (K : ℝ) * (2 : ℝ) ^ ((2 * mMin P + 1) * K))
    ((δ₁ / 2) ^ mMin P / (doubleFactOdd (mMin P) : ℝ)) * (n : ℝ) ^ mMin P ≤ (q : ℝ) := by
  classical
  set m := mMin P
  set K := 18 * m + 50
  set c₁ := ε ^ 2 / (128 * (K : ℝ) * ((K + 1 : ℕ) : ℝ) * (5 : ℝ) ^ K * (K.factorial : ℝ))
  set δ₁ := c₁ / (8 * (K : ℝ) * (2 : ℝ) ^ ((2 * m + 1) * K))
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hc₁_pos : 0 < c₁ := by positivity
  have hδ₁_pos : 0 < δ₁ := by positivity
  -- Lower bound choose (n/2 - w n) j ≥ (1 / (5^K * K!)) * n^j
  have hch_j_ge : (n : ℝ) ^ j / ((5 : ℝ) ^ K * (K.factorial : ℝ)) ≤
      (𝒝 (n / 2 - w n) j : ℝ) := by
    have h1 := choose_ge_pow_div_fact (M := n / 2 - w n) (k := j) (by omega)
    have hn5 : (n : ℝ) / 5 ≤ ((n / 2 - w n - j : ℕ) : ℝ) := by
      have hnat : n ≤ 5 * (n / 2 - w n - j) := by omega
      have hR : (n : ℝ) ≤ 5 * ((n / 2 - w n - j : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hpow : ((n : ℝ) / 5) ^ j ≤ ((n / 2 - w n - j : ℕ) : ℝ) ^ j :=
      pow_le_pow_left₀ (by positivity) hn5 j
    have hden_le : (5 : ℝ) ^ j * (j.factorial : ℝ) ≤ (5 : ℝ) ^ K * (K.factorial : ℝ) := by
      have h5 : (5 : ℝ) ^ j ≤ (5 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hjK
      have hf : (j.factorial : ℝ) ≤ (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hjK
      exact mul_le_mul h5 hf (by positivity) (by positivity)
    calc (n : ℝ) ^ j / ((5 : ℝ) ^ K * (K.factorial : ℝ))
        ≤ (n : ℝ) ^ j / ((5 : ℝ) ^ j * (j.factorial : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      _ = ((n : ℝ) / 5) ^ j / (j.factorial : ℝ) := by rw [div_pow, div_div]
      _ ≤ ((n / 2 - w n - j : ℕ) : ℝ) ^ j / (j.factorial : ℝ) :=
          div_le_div_of_nonneg_right hpow (by positivity)
      _ ≤ (𝒝 (n / 2 - w n) j : ℝ) := h1
  -- Apply bipartite_core to L := D_j, R := F₀, E X Y := X ⊆ Y ∧ Y.card = X.card + j
  let E : Finset (Fin n) → Finset (Fin n) → Prop := fun X Y => X ⊆ Y ∧ Y.card = X.card + j
  have hE_ge : (2 * c₁ * (n : ℝ) ^ j) * (2 * (𝒝 n (n / 2) : ℝ)) ≤
      ∑ X ∈ D_j, ((F₀.filter (E X)).card : ℝ) := by
    have hper : ∀ X ∈ D_j, (ε / (8 * (K : ℝ))) * (𝒝 (n / 2 - w n) j : ℝ) ≤
        ((F₀.filter (E X)).card : ℝ) := by
      intro X hX
      have hXwin := hF₀_win X (hD_jF₀ hX)
      have hle : n / 2 - w n ≤ n - X.card := by omega
      have hch_le : (𝒝 (n / 2 - w n) j : ℝ) ≤ (𝒝 (n - X.card) j : ℝ) := by
        exact_mod_cast 𝕡 j hle
      exact (mul_le_mul_of_nonneg_left hch_le (by positivity)).trans (hDj_deg X hX)
    calc (2 * c₁ * (n : ℝ) ^ j) * (2 * (𝒝 n (n / 2) : ℝ))
        = (ε / (4 * ((K + 1 : ℕ) : ℝ)) * (𝒝 n (n / 2) : ℝ)) *
          ((ε / (8 * (K : ℝ))) * ((n : ℝ) ^ j / ((5 : ℝ) ^ K * (K.factorial : ℝ)))) := by
            dsimp only [c₁]; ring
      _ ≤ (D_j.card : ℝ) * ((ε / (8 * (K : ℝ))) * (𝒝 (n / 2 - w n) j : ℝ)) :=
          mul_le_mul hDj_card (mul_le_mul_of_nonneg_left hch_j_ge (by positivity))
            (by positivity) (by positivity)
      _ = ∑ _X ∈ D_j, (ε / (8 * (K : ℝ))) * (𝒝 (n / 2 - w n) j : ℝ) := by
          rw [𝒱, nsmul_eq_mul]
      _ ≤ ∑ X ∈ D_j, ((F₀.filter (E X)).card : ℝ) := 𝒳 hper
  have hch_mid_pos : (0 : ℝ) < (𝒝 n (n / 2) : ℝ) := by
    exact_mod_cast 𝓈 (𝔡 n 2)
  have hE_pos : 0 < ∑ X ∈ D_j, (F₀.filter (E X)).card := by
    have hR : (0 : ℝ) < ∑ X ∈ D_j, ((F₀.filter (E X)).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hE_ge
    by_contra h0
    have hnat0 : ∑ X ∈ D_j, (F₀.filter (E X)).card = 0 := by omega
    have hR0 : (∑ X ∈ D_j, ((F₀.filter (E X)).card : ℝ)) = 0 := by exact_mod_cast hnat0
    linarith
  have hDj_ub : (D_j.card : ℝ) ≤ 2 * (𝒝 n (n / 2) : ℝ) :=
    (by exact_mod_cast 𝒤 hD_jF₀ : (D_j.card : ℝ) ≤ (F₀.card : ℝ)).trans hF₀_ub
  rcases bipartite_core D_j F₀ E (dL := 2 * c₁ * (n : ℝ) ^ j) (dR := 2 * c₁ * (n : ℝ) ^ j)
    (by positivity) (by positivity) hE_pos
    ((mul_le_mul_of_nonneg_right hDj_ub (by positivity)).trans (by linarith))
    ((mul_le_mul_of_nonneg_right hF₀_ub (by positivity)).trans (by linarith)) with
    ⟨L', hL'sub, R', hR'sub, hL'ne, hR'ne, hdegL', hdegR'⟩
  -- Set k₀ and r
  let k₀ : ℕ := 𝔰 (c₁ * (n : ℝ) / (2 * (j : ℝ))) - (2 * m + 1)
  let r : ℕ := 𝔰 (δ₁ * (n : ℝ))
  have hnr1 : (𝒧 P : ℝ) * ((K : ℝ) + 1) + 2 ≤ δ₁ * (n : ℝ) := by
    exact hn_r.1
  have hnr2 : ((2 * (m : ℝ) + 2) * (K : ℝ) + 2) ≤ c₁ * (n : ℝ) / 4 := by
    exact hn_r.2
  have hr_ge : δ₁ * (n : ℝ) / 2 ≤ (r : ℝ) := by
    have h1 : δ₁ * (n : ℝ) - 1 < (r : ℝ) := 𝔬 _
    have hnn : (0 : ℝ) ≤ (𝒧 P : ℝ) * ((K : ℝ) + 1) := by positivity
    have h2 : (2 : ℝ) ≤ δ₁ * (n : ℝ) := by linarith
    linarith
  have hr_big : 𝒧 P * (j + 1) < r := by
    have h1 : δ₁ * (n : ℝ) - 1 < (r : ℝ) := 𝔬 _
    have h2 : ((𝒧 P * (j + 1) + 1 : ℕ) : ℝ) < (r : ℝ) := by
      have hjK' : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hjK
      have hmul : (𝒧 P : ℝ) * ((j : ℝ) + 1) ≤ (𝒧 P : ℝ) * ((K : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      push_cast; linarith
    have hnat : 𝒧 P * (j + 1) + 1 < r := by exact_mod_cast h2
    omega
  have hhall : r * 2 ^ ((2 * m + 1) * j) ≤ k₀ := by
    have hr_le : (r : ℝ) ≤ δ₁ * (n : ℝ) := 𝕸 (by positivity)
    have h2pow : (2 : ℝ) ^ ((2 * m + 1) * j) ≤ (2 : ℝ) ^ ((2 * m + 1) * K) :=
      pow_le_pow_right₀ (by norm_num) (𝓣 _ hjK)
    have hprod_le : (r : ℝ) * (2 : ℝ) ^ ((2 * m + 1) * j) ≤ c₁ * (n : ℝ) / (8 * (K : ℝ)) := by
      calc (r : ℝ) * (2 : ℝ) ^ ((2 * m + 1) * j)
          ≤ (δ₁ * (n : ℝ)) * (2 : ℝ) ^ ((2 * m + 1) * K) :=
            mul_le_mul hr_le h2pow (by positivity) (by positivity)
        _ = c₁ * (n : ℝ) / (8 * (K : ℝ)) := by dsimp only [δ₁]; field_simp
    have hjK_pos : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hjK
    have hdiv_le : c₁ * (n : ℝ) / (4 * (K : ℝ)) ≤ c₁ * (n : ℝ) / (4 * (j : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hslack : ((2 * m + 2 : ℕ) : ℝ) ≤ c₁ * (n : ℝ) / (4 * (K : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 := hn_r.2
      push_cast at h1 ⊢; linarith
    have hfloor_ge : (r : ℝ) * (2 : ℝ) ^ ((2 * m + 1) * j) + ((2 * m + 1 : ℕ) : ℝ) ≤
        (𝔰 (c₁ * (n : ℝ) / (2 * (j : ℝ))) : ℝ) := by
      have hfl := 𝔬 (c₁ * (n : ℝ) / (2 * (j : ℝ)))
      have hhalf : c₁ * (n : ℝ) / (2 * (j : ℝ)) =
          c₁ * (n : ℝ) / (4 * (j : ℝ)) + c₁ * (n : ℝ) / (4 * (j : ℝ)) := by ring
      have h1 : c₁ * (n : ℝ) / (8 * (K : ℝ)) ≤ c₁ * (n : ℝ) / (4 * (j : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      push_cast at hslack ⊢; linarith
    have hnat : r * 2 ^ ((2 * m + 1) * j) + (2 * m + 1) ≤ 𝔰 (c₁ * (n : ℝ) / (2 * (j : ℝ))) := by
      exact_mod_cast hfloor_ge
    omega
  -- Check degree conditions for `caseI_build_tree`
  have hdeg_need : ((2 * m + 1) * j * n ^ (j - 1) + k₀ * j * n ^ (j - 1) : ℝ) < c₁ * (n : ℝ) ^ j := by
    have hk₀_le : ((2 * m + 1 + k₀ : ℕ) : ℝ) ≤ c₁ * (n : ℝ) / (2 * (j : ℝ)) := by
      have hle : 2 * m + 1 + k₀ ≤ 𝔰 (c₁ * (n : ℝ) / (2 * (j : ℝ))) := by
        have hfl_ge : 2 * m + 1 ≤ 𝔰 (c₁ * (n : ℝ) / (2 * (j : ℝ))) := by
          have : ((2 * m + 1 : ℕ) : ℝ) ≤ c₁ * (n : ℝ) / (2 * (j : ℝ)) := by
            have hjK' : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hjK
            have h1 := hn_r.2
            have h2 : ((2 * m + 1 : ℕ) : ℝ) * (2 * (j : ℝ)) ≤ ((2 * m + 2) * K + 2 : ℝ) * 4 / 2 := by
              push_cast; nlinarith
            rw [le_div_iff₀ (by positivity)]
            push_cast at h1 ⊢; nlinarith
          exact Nat.le_floor this
        dsimp only [k₀]; omega
      exact (by exact_mod_cast hle : ((2 * m + 1 + k₀ : ℕ) : ℝ) ≤ _).trans (𝕸 (by positivity))
    have hpow_j : (n : ℝ) ^ (j - 1) * (n : ℝ) = (n : ℝ) ^ j := by
      rw [← pow_succ, show j - 1 + 1 = j by omega]
    calc ((2 * m + 1) * j * n ^ (j - 1) + k₀ * j * n ^ (j - 1) : ℝ)
        = ((2 * m + 1 + k₀ : ℕ) : ℝ) * (j : ℝ) * (n : ℝ) ^ (j - 1) := by push_cast; ring
      _ ≤ (c₁ * (n : ℝ) / (2 * (j : ℝ))) * (j : ℝ) * (n : ℝ) ^ (j - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk₀_le (by positivity)) (by positivity)
      _ = (c₁ / 2) * ((n : ℝ) ^ (j - 1) * (n : ℝ)) := by field_simp
      _ = (c₁ / 2) * (n : ℝ) ^ j := by rw [hpow_j]
      _ < c₁ * (n : ℝ) ^ j := by
          have : 0 < c₁ * (n : ℝ) ^ j := by positivity
          linarith
  have hdegL_nat : ∀ X ∈ L', (2 * m + 1) * j * n ^ (j - 1) + k₀ * j * n ^ (j - 1) <
      (R'.filter (fun Y => X ⊆ Y ∧ Y.card = X.card + j)).card := by
    intro X hX
    have h1 := hdegL' X hX
    have h2 : (2 * c₁ * (n : ℝ) ^ j) / 2 = c₁ * (n : ℝ) ^ j := by ring
    rw [h2] at h1
    exact_mod_cast lt_of_lt_of_le hdeg_need h1
  have hdegR_nat : ∀ Y ∈ R', (2 * m + 1) * j * n ^ (j - 1) + k₀ * j * n ^ (j - 1) <
      (L'.filter (fun X => X ⊆ Y ∧ Y.card = X.card + j)).card := by
    intro Y hY
    have h1 := hdegR' Y hY
    have h2 : (2 * c₁ * (n : ℝ) ^ j) / 2 = c₁ * (n : ℝ) ^ j := by ring
    rw [h2] at h1
    exact_mod_cast lt_of_lt_of_le hdeg_need h1
  -- Build Hall blow-up tree
  rcases caseI_build_tree (m := m) (r := r) (k₀ := k₀) hj1 hL'ne hR'ne hdegL_nat hdegR_nat hhall with
    ⟨φ, hφ_mem, hφ_sd, hφ_inj, hφ_edge, hφ_sib⟩
  have hL'F : L' ⊆ F := hL'sub.trans (hD_jF₀.trans hF₀F)
  have hR'F : R' ⊆ F := hR'sub.trans hF₀F
  -- Every depth-m leaf maps into L' ⊆ F
  have hleaf_F : ∀ v : Fin m → Fin r, φ (𝒨 v) ∈ F := by
    intro v
    have hlen : (𝒨 v).length = m := 𝒰
    exact hL'F ((hφ_mem (𝒨 v) (by omega)).1 (by rw [hlen]; exact ⟨m, by omega⟩))
  -- Every color class on A = (Fin m → Fin r) has size ≤ doubleFactOdd m
  have hcol_le : ∀ col : Fin q,
      (𝒠.filter (fun v : Fin m → Fin r => c ⟨φ (𝒨 v), hleaf_F v⟩ = col)).card ≤
        doubleFactOdd m := by
    intro col
    refine caseI_color_class_le hj1 hφ_sd (fun u hu i => ⟨(hφ_edge u hu i).2.2.1, (hφ_edge u hu i).2.2.2⟩)
      hφ_sib _ ?_
    intro v₁ hv₁ v₂ hv₂ s hs htake hne
    by_contra hgood
    dsimp only at hgood
    push Not at hgood
    set u := 𝒨 v₁
    set u' := 𝒨 v₂
    set b := u.take s
    have hb_len : b.length = s := by rw [𝒭, 𝒰]; omega
    have hbu : b <+: u := 𝔗 s u
    have hbu' : b <+: u' := by rw [show b = u'.take s from htake]; exact 𝔗 s u'
    have hu_s : u[s]'(by rw [𝒰]; omega) = v₁ ⟨s, hs⟩ := 𝔹 _
    have hu'_s : u'[s]'(by rw [𝒰]; omega) = v₂ ⟨s, hs⟩ := 𝔹 _
    have hgood1 : ¬ symmDiff (φ b) (φ (b ++ [u'[s]'(by rw [𝒰]; omega)])) ⊆
        (if Even (m + s) then φ u \ φ b else φ b \ φ u) := by simpa [hu'_s] using hgood.1
    have hgood2 : ¬ symmDiff (φ b) (φ (b ++ [u[s]'(by rw [𝒰]; omega)])) ⊆
        (if Even (m + s) then φ u' \ φ b else φ b \ φ u') := by simpa [hu_s] using hgood.2
    rcases goodPair_implies_strong_copy hcard htree hfits hx₀ hx₁ q_path hqlen hm hj1 hr_big
      hL'F hR'F hφ_mem hφ_inj hφ_edge hφ_sib hs hb_len 𝒰 𝒰
      hbu hbu' (by rw [hu_s, hu'_s]; exact hne) hgood1 hgood2 with
      ⟨f, hf_mono, hf_ref, ⟨x, hfx⟩, ⟨y, hfy⟩⟩
    have hinj_c := hrain f hf_mono (fun _ => hf_ref)
    have hcx : c (f x) = col := by
      have hsub_eq : f x = ⟨φ u, hleaf_F v₁⟩ := Subtype.ext hfx
      rw [hsub_eq]; exact (𝒜.mp hv₁).2
    have hcy : c (f y) = col := by
      have hsub_eq : f y = ⟨φ u', hleaf_F v₂⟩ := Subtype.ext hfy
      rw [hsub_eq]; exact (𝒜.mp hv₂).2
    have hxy : x = y := hinj_c (by change c (f x) = c (f y); rw [hcx, hcy])
    have huu' : u = u' := hφ_inj u u' (by rw [𝒰]; omega) (by rw [𝒰]; omega)
      (by rw [← hfx, hxy, hfy])
    have hv12 : v₁ = v₂ := 𝔎 huu'
    exact hne (by rw [hv12])
  -- Sum over all q colors
  have hsum_nat : r ^ m ≤ q * doubleFactOdd m := by
    calc r ^ m
        = (𝒠 : Finset (Fin m → Fin r)).card := by simp
      _ = ∑ col : Fin q,
            (𝒠.filter (fun v           : Fin m → Fin r => c ⟨φ (𝒨 v), hleaf_F v⟩ = col)).card := by
          rw [𝓹 (f := fun v : Fin m → Fin r => c ⟨φ (𝒨 v), hleaf_F v⟩)
            (fun _ _ => 𝒣 _)]
      _ ≤ ∑ _col : Fin q, doubleFactOdd m := 𝒳 fun col _ => hcol_le col
      _ = q * doubleFactOdd m := by simp
  have hsum_R : (r : ℝ) ^ m ≤ (q : ℝ) * (doubleFactOdd m : ℝ) := by exact_mod_cast hsum_nat
  have hdf_pos : (0 : ℝ) < (doubleFactOdd m : ℝ) := by exact_mod_cast doubleFactOdd_pos m
  have hr_pow : (δ₁ * (n : ℝ) / 2) ^ m ≤ (r : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hr_ge m
  -- Note: adjust δ₁ by factor 2^m in final assembly? Wait: we stated δ₁ ^ m directly — let's use r ≥ δ₁ * n!
  -- Actually look at `hn_r`: let's just put `2` inside `δ₁` (`16` instead of `8`) OR prove `δ₁ * n ≤ r`? No, floor(δ₁ n) < δ₁ n!
  -- So put `(δ₁ / 2) ^ m` in the conclusion, or define `r := Nat.floor (2 * δ₁ * n)`!
  -- Check: `2 * δ₁ * n = c₁ * n / (4 * K * 2^((2*m+1)*K))`, which STILL satisfies `r * 2^((2*m+1)*j) ≤ c₁ * n / (4 * K)`!
  -- Let's replace `δ₁` by `δ₁ / 2` in the theorem conclusion!
  have hhalf_pow : (δ₁ / 2) ^ m * (n : ℝ) ^ m ≤ (r : ℝ) ^ m := by
    have : (δ₁ / 2) ^ m * (n : ℝ) ^ m = (δ₁ * (n : ℝ) / 2) ^ m := by rw [← mul_pow]; congr 1; ring
    rw [this]; exact hr_pow
  dsimp only
  rw [div_mul_eq_mul_div, div_le_iff₀ hdf_pos]
  exact hhalf_pow.trans hsum_R

end CaseI

/-! ### Module 7: Case II (`h > K`) — Layer-Fixed Bipartite Core & Induced Greedy Blow-Up -/

section CaseII

private lemma choose_sub_sub_le {N h t : ℕ} (ht : t ≤ h) (hh : h ≤ N) :
    (𝒝 (N - t) (h - t) : ℝ) ≤ ((h : ℝ) / (N : ℝ)) ^ t * (𝒝 N h : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hprev := ih (by omega)
    have hNpos : (0 : ℝ) < ((N - t : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - t by omega)
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hstep_nat : (N - t) * 𝒝 (N - (t + 1)) (h - (t + 1)) =
        (h - t) * 𝒝 (N - t) (h - t) := by
      have hm := 𝔩 (n := N - t) (k := h - t) (s := 1) (by omega)
      simp only [𝔈, show N - t - 1 = N - (t + 1) by omega,
        show h - t - 1 = h - (t + 1) by omega] at hm
      linarith
    have hstep_R : (𝒝 (N - (t + 1)) (h - (t + 1)) : ℝ) =
        (((h - t : ℕ) : ℝ) / ((N - t : ℕ) : ℝ)) * (𝒝 (N - t) (h - t) : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hNpos), mul_comm]
      exact_mod_cast hstep_nat
    have hfrac : ((h - t : ℕ) : ℝ) / ((N - t : ℕ) : ℝ) ≤ (h : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ hNpos hN0]
      have hnat : (h - t) * N ≤ h * (N - t) := by
        zify [show t ≤ h by omega, show t ≤ N by omega]; nlinarith
      exact_mod_cast hnat
    rw [hstep_R, pow_succ']
    calc (((h - t : ℕ) : ℝ) / ((N - t : ℕ) : ℝ)) * (𝒝 (N - t) (h - t) : ℝ)
        ≤ ((h : ℝ) / (N : ℝ)) * (((h : ℝ) / (N : ℝ)) ^ t * (𝒝 N h : ℝ)) :=
          mul_le_mul hfrac hprev (by positivity) (by positivity)
      _ = ((h : ℝ) / (N : ℝ)) * ((h : ℝ) / (N : ℝ)) ^ t * (𝒝 N h : ℝ) := by ring

private lemma choose_mono_right_of_le_half {M a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ M) :
    𝒝 M a ≤ 𝒝 M b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_refl _
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact le_refl _
    · have h1 := ih (by omega) (by omega)
      have hmul := 𝔩 (n := M) (k := b + 1) (s := b) (by omega)
      simp only [𝕈, 𝔛, 𝔈] at hmul
      have hstep : 𝒝 M b ≤ 𝒝 M (b + 1) := by
        have : 𝒝 M b * (b + 1) ≤ 𝒝 M (b + 1) * (b + 1) := by
          rw [hmul]; exact 𝓣 _ (by omega)
        exact 𝔔 this (𝕷 b)
      exact h1.trans hstep

private lemma card_close_sets_le {n s t : ℕ} (hn : 1 ≤ n) (V : Finset (Fin n)) (hV : V.card = s) :
    ((𝒠.powerset.filter (fun Y : Finset (Fin n) => Y.card = s ∧ (Y \ V).card < t)).card : ℝ) ≤
      (t : ℝ) * (n : ℝ) ^ (2 * t) := by
  classical
  let Bad := 𝒠.powerset.filter (fun Y : Finset (Fin n) => Y.card = s ∧ (Y \ V).card < t)
  have hsub : Bad ⊆ (𝒩 t).biUnion (fun r =>
      𝒠.powerset.filter (fun Y : Finset (Fin n) => Y.card = s ∧ (Y \ V).card = r)) := by
    intro Y hY
    have hY' := (𝒜.mp hY).2
    exact 𝒬.mpr ⟨(Y \ V).card, 𝒥.mpr hY'.2,
      𝒜.mpr ⟨𝔉.mpr (𝓅 _), hY'.1, rfl⟩⟩
  have hper_r : ∀ r < t,
      (𝒠.powerset.filter (fun Y : Finset (Fin n) => Y.card = s ∧ (Y \ V).card = r)).card ≤
        n ^ (2 * t) := by
    intro r hr
    let S_r := 𝒠.powerset.filter (fun Y : Finset (Fin n) => Y.card = s ∧ (Y \ V).card = r)
    let f : Finset (Fin n) → Finset (Fin n) × Finset (Fin n) := fun Y => (V \ Y, Y \ V)
    have hf_inj : 𝕒 f ↑S_r := by
      intro Y₁ _ Y₂ _ heq
      have h1 : V \ Y₁ = V \ Y₂ := congrArg Prod.fst heq
      have h2 : Y₁ \ V = Y₂ \ V := congrArg Prod.snd heq
      ext a
      by_cases haV : a ∈ V
      · have : a ∈ V \ Y₁ ↔ a ∈ V \ Y₂ := by rw [h1]
        simp only [𝒞, haV, true_and] at this; tauto
      · have : a ∈ Y₁ \ V ↔ a ∈ Y₂ \ V := by rw [h2]
        simp only [𝒞, haV, not_false_eq_true, and_true] at this; exact this
    have hf_img : S_r.image f ⊆
        𝒹 r (𝒠 : Finset (Fin n)) ×ˢ
        𝒹 r (𝒠 : Finset (Fin n)) := by
      intro p hp
      rcases 𝒡.mp hp with ⟨Y, hY, rfl⟩
      have hY' := (𝒜.mp hY).2
      have hVY_card : (V \ Y).card = r := by
        have h1 := 𝒼 V Y
        have h2 := 𝒼 Y V
        rw [𝔓] at h2; omega
      exact 𝓄.mpr
        ⟨𝓐.mpr ⟨𝓅 _, hVY_card⟩,
         𝓐.mpr ⟨𝓅 _, hY'.2⟩⟩
    have hch : 𝒝 n r ≤ n ^ r := by
      have h1 := 𝓱 n r
      have h2 := 𝕏 n r
      calc 𝒝 n r ≤ r.factorial * 𝒝 n r := 𝕗 _ (𝓽 r)
        _ = n.descFactorial r := h1.symm
        _ ≤ n ^ r := h2
    calc S_r.card = (S_r.image f).card := (𝓳 hf_inj).symm
      _ ≤ (𝒹 r (𝒠 : Finset (Fin n)) ×ˢ
           𝒹 r (𝒠 : Finset (Fin n))).card := 𝒤 hf_img
      _ = 𝒝 n r * 𝒝 n r := by simp [𝔊, 𝓙, 𝒵]
      _ ≤ n ^ r * n ^ r := 𝔨 hch hch
      _ = n ^ (2 * r) := by rw [← pow_add, two_mul]
      _ ≤ n ^ (2 * t) := 𝕠 hn (by omega)
  have hnat : Bad.card ≤ t * n ^ (2 * t) := by
    calc Bad.card
        ≤ ((𝒩 t).biUnion _).card := 𝒤 hsub
      _ ≤ ∑ r ∈ 𝒩 t, _ := 𝒺
      _ ≤ ∑ _r ∈ 𝒩 t, n ^ (2 * t) := 𝒳 fun r hr => hper_r r (𝒥.mp hr)
      _ = t * n ^ (2 * t) := by rw [𝒱, 𝕥, smul_eq_mul]
  exact_mod_cast hnat

set_option maxHeartbeats 1200000 in
/-- Greedy induced blow-up tree construction for Case II (`h > K`, branching factor `r = n`). -/
private lemma caseII_build_induced_tree {n m s h : ℕ} {c₂ : ℝ} (hc₂ : 0 < c₂) (hm : 1 ≤ m)
    (hn_12 : 12 ≤ n) (hK_lt : 18 * m + 50 < h) (hh_w : h ≤ 2 * w n)
    (hns_ge : n / 3 ≤ n - s) (hsh_ge : n / 3 ≤ s + h) (hsh_le : s + h ≤ n)
    (hh_half : 2 * h ≤ n / 3)
    (hn_big1 : (16 * (4096 : ℝ) ^ (2 * m + 5)) * (n : ℝ) * ((w n : ℝ) ^ 2) < c₂ * (n : ℝ) ^ 4)
    (hn_big2 : (16 * (4096 : ℝ) ^ (2 * m + 5)) < (n : ℝ) ^ 3)
    (hn_big3 : let t := 8 * m + 20
               let k₁ := 18 * m + 51
               (16 * (t : ℝ)) * (n : ℝ) ^ (18 * m + 41) * (n : ℝ) * ((w n : ℝ) ^ 2) *
                 ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ)) < c₂ * (n : ℝ) ^ k₁)
    (hn_big4 : let t := 8 * m + 20
               let k₁ := 18 * m + 51
               (16 * (t : ℝ)) * (n : ℝ) ^ (18 * m + 41) * (n : ℝ) *
                 ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ)) < (n : ℝ) ^ k₁)
    (hn_k1 : n / 4 + (18 * m + 51) ≤ n / 3)
    {L' R' : Finset (Finset (Fin n))} (hL' : L'.Nonempty) (hR' : R'.Nonempty)
    (hL'_card : ∀ X ∈ L', X.card = s) (hR'_card : ∀ Y ∈ R', Y.card = s + h)
    (hdegL : ∀ X ∈ L', (1 / (2 * (n : ℝ))) * (𝒝 (n - s) h : ℝ) ≤
      ((R'.filter (fun Y => X ⊆ Y)).card : ℝ))
    (hdegR : ∀ Y ∈ R', (c₂ / (2 * (n : ℝ) * ((w n : ℝ) ^ 2))) * (𝒝 (s + h) h : ℝ) ≤
      ((L'.filter (fun X => X ⊆ Y)).card : ℝ)) :
    ∃ φ : List (Fin n) → Finset (Fin n),
      (∀ l : List (Fin n), l.length ≤ 2 * m + 1 →
        (Even (m + l.length) → φ l ∈ L') ∧ (¬ Even (m + l.length) → φ l ∈ R')) ∧
      (∀ l₁ l₂ : List (Fin n), l₁.length ≤ 2 * m + 1 → l₂.length ≤ 2 * m + 1 →
        φ l₁ = φ l₂ → l₁ = l₂) ∧
      (∀ u v : List (Fin n), u.length ≤ 2 * m + 1 → v.length ≤ 2 * m + 1 →
        Even (m + u.length) → ¬ Even (m + v.length) →
        (φ u ⊆ φ v ↔ (∃ k : Fin n, v = u ++ [k]) ∨ (∃ k : Fin n, u = v ++ [k]))) := by
  classical
  set t := 8 * m + 20
  set k₁ := 18 * m + 51
  have ht_le_h : t ≤ h := by omega
  have hratio_pow : ∀ N : ℕ, n / 3 ≤ N → h ≤ N →
      ((h : ℝ) / (N : ℝ)) ^ t ≤ (4096 : ℝ) ^ (2 * m + 5) / (n : ℝ) ^ (2 * m + 5) := by
    intro N hN3 _
    have hN_ge : (n : ℝ) / 4 ≤ (N : ℝ) := by
      have : n ≤ 4 * N := by omega
      have hR : (n : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast this
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hbase : (h : ℝ) / (N : ℝ) ≤ (8 * (w n : ℝ)) / (n : ℝ) := by
      have h1 : (h : ℝ) ≤ 2 * (w n : ℝ) := by exact_mod_cast hh_w
      calc (h : ℝ) / (N : ℝ)
          ≤ (2 * (w n : ℝ)) / ((n : ℝ) / 4) :=
            div_le_div₀ (by positivity) h1 (by positivity) hN_ge
        _ = (8 * (w n : ℝ)) / (n : ℝ) := by ring
    have hpow4 : ((8 * (w n : ℝ)) / (n : ℝ)) ^ 4 ≤ (4096 : ℝ) / (n : ℝ) := by
      have hw4 : ((w n : ℝ) ^ 4) ≤ (n : ℝ) ^ 3 := by exact_mod_cast w_pow4_le n
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      rw [div_pow, mul_pow, div_le_div_iff₀ (pow_pos hn_pos 4) hn_pos]
      have h8 : (8 : ℝ) ^ 4 = 4096 := by norm_num
      rw [h8]
      nlinarith [pow_pos hn_pos 3]
    calc ((h : ℝ) / (N : ℝ)) ^ t
        ≤ ((8 * (w n : ℝ)) / (n : ℝ)) ^ t := pow_le_pow_left₀ (by positivity) hbase t
      _ = (((8 * (w n : ℝ)) / (n : ℝ)) ^ 4) ^ (2 * m + 5) := by
          rw [← pow_mul, show 4 * (2 * m + 5) = t by omega]
      _ ≤ ((4096 : ℝ) / (n : ℝ)) ^ (2 * m + 5) := pow_le_pow_left₀ (by positivity) hpow4 (2 * m + 5)
      _ = (4096 : ℝ) ^ (2 * m + 5) / (n : ℝ) ^ (2 * m + 5) := div_pow _ _ _
  -- Lower bound choose N h ≥ (n ^ k₁) / (5 ^ k₁ * k₁!) for N ≥ n / 3
  have hchoose_lb : ∀ N : ℕ, n / 3 ≤ N →
      (n : ℝ) ^ k₁ / ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ)) ≤ (𝒝 N h : ℝ) := by
    intro N hN3
    have h1 : 𝒝 (n / 3) k₁ ≤ 𝒝 N h := by
      calc 𝒝 (n / 3) k₁
          ≤ 𝒝 (n / 3) h := choose_mono_right_of_le_half (by omega) hh_half
        _ ≤ 𝒝 N h := 𝕡 h hN3
    have h2 := choose_ge_pow_div_fact (M := n / 3) (k := k₁) (by omega)
    have hn5 : (n : ℝ) / 5 ≤ ((n / 3 - k₁ : ℕ) : ℝ) := by
      have : n ≤ 5 * (n / 3 - k₁) := by omega
      have hR : (n : ℝ) ≤ 5 * ((n / 3 - k₁ : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    calc (n : ℝ) ^ k₁ / ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ))
        = ((n : ℝ) / 5) ^ k₁ / (k₁.factorial : ℝ) := by rw [div_pow, div_div]
      _ ≤ ((n / 3 - k₁ : ℕ) : ℝ) ^ k₁ / (k₁.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn5 k₁) (by positivity)
      _ ≤ (𝒝 (n / 3) k₁ : ℝ) := h2
      _ ≤ (𝒝 N h : ℝ) := by exact_mod_cast h1
  -- BFS enumeration of all lists of length ≤ 2*m + 1 over Fin n
  let levelList : ℕ → List (List (Fin n)) := fun d =>
    (𝒠 : Finset (Fin d → Fin n)).toList.map 𝒨
  have hlevel_nd : ∀ d, (levelList d).Nodup := fun d =>
    (ă _).map 𝔎
  have hlevel_len : ∀ d, (levelList d).length = n ^ d := fun d => by
    simp [levelList]
  have hlevel_mem : ∀ d (l : List (Fin n)), l ∈ levelList d ↔ l.length = d := by
    intro d l
    simp only [levelList, Į, Ą, 𝒣, true_and]
    constructor
    · rintro ⟨v, rfl⟩; exact 𝒰
    · intro hl
      refine ⟨fun k : Fin d => l[k.val]'(by omega), ?_⟩
      apply 𝔙 (by simp [hl])
      intro i h1 h2; simp
  let allNodes : List (List (Fin n)) := (𝔜 (2 * m + 2)).flatMap levelList
  have hall_nd : allNodes.Nodup := by
    rw [Ī]
    refine ⟨fun d _ => hlevel_nd d, ?_⟩
    have hr_nd : (𝔜 (2 * m + 2)).Nodup := ĩ
    exact hr_nd.imp fun {d₁ d₂} hne => by
      intro l h1 h2
      rw [hlevel_mem] at h1 h2; exact hne (h1.symm.trans h2)
  have hall_mem : ∀ l : List (Fin n), l ∈ allNodes ↔ l.length ≤ 2 * m + 1 := by
    intro l
    simp only [allNodes, į, Ĭ, hlevel_mem]
    constructor
    · rintro ⟨d, hd, rfl⟩; omega
    · intro hl; exact ⟨l.length, by omega, rfl⟩
  have hall_len_le : allNodes.length ≤ 2 * n ^ (2 * m + 1) := by
    have hsum : allNodes.length = ∑ d ∈ 𝒩 (2 * m + 2), n ^ d := by
      simp only [allNodes, ĳ]
      have hlist_sum : ∀ D : ℕ, ((𝔜 D).map (fun d => (levelList d).length)).sum =
          ∑ d ∈ 𝒩 D, n ^ d := by
        intro D
        induction D with
        | zero => simp
        | succ D ih =>
          rw [Ĩ, Ĳ, Ħ, ih, ı, ĥ, hlevel_len, 𝔝]
      exact hlist_sum (2 * m + 2)
    rw [hsum]
    have hgeom : ∀ D : ℕ, (∑ d ∈ 𝒩 (D + 1), n ^ d) ≤ 2 * n ^ D := by
      intro D
      induction D with
      | zero => simp
      | succ D ih =>
        rw [𝔝]
        have : 2 * n ^ D ≤ n ^ (D + 1) := by
          rw [pow_succ, mul_comm]; exact 𝓣 (n ^ D) (by omega)
        omega
    exact hgeom (2 * m + 1)
  have hall_head : allNodes[0]'(by
      have : ([] : List (Fin n)) ∈ allNodes := (hall_mem []).mpr (𝒯 _)
      exact 𝕔 this) = [] := by
    have h0 : (𝔜 (2 * m + 2)) = 0 :: (𝔜 (2 * m + 1)).map Nat.succ := by
      rw [ħ]
    have hl0 : levelList 0 = [[]] := by
      have hlen1 : (levelList 0).length = 1 := by rw [hlevel_len]; simp
      have hmem0 : ([] : List (Fin n)) ∈ levelList 0 := (hlevel_mem 0 []).mpr rfl
      rcases Ĵ.mp hlen1 with ⟨x, hx⟩
      rw [hx] at hmem0 ⊢
      have := 𝕩.mp hmem0; subst this; rfl
    simp [allNodes, h0, hl0]
  -- BFS property: if idx < allNodes.length and allNodes[idx] = u ++ [k], then u appears strictly earlier!
  have hparent_before : ∀ (idx : ℕ) (hidx : idx < allNodes.length) (u : List (Fin n)) (k : Fin n),
      allNodes[idx]'hidx = u ++ [k] → u ∈ allNodes.take idx := by
    intro idx hidx u k heq
    have hu_in : u ∈ allNodes := (hall_mem u).mpr (by
      have hle := (hall_mem (u ++ [k])).mp (heq ▸ 𝔂 hidx)
      simp at hle; omega)
    -- Every element of allNodes before idx has length ≤ allNodes[idx].length; in fact allNodes is sorted by length!
    have hmono : ∀ i j : ℕ, (hi : i < allNodes.length) → (hj : j < allNodes.length) →
        i ≤ j → (allNodes[i]'hi).length ≤ (allNodes[j]'hj).length := by
      have hpair : allNodes.Pairwise (fun a b => a.length ≤ b.length) := by
        have h1 : ∀ d ∈ 𝔜 (2 * m + 2), (levelList d).Pairwise (fun a b => a.length ≤ b.length) := by
          intro d _
          rw [𝓷]
          intro i j hi hj _
          have ha := (hlevel_mem d _).mp (𝔂 hi)
          have hb := (hlevel_mem d _).mp (𝔂 hj)
          omega
        rw [𝕙]
        refine ⟨h1, ?_⟩
        exact 𝕓.imp fun {d₁ d₂} hlt a ha b hb => by
          rw [hlevel_mem] at ha hb; omega
      intro i j hi hj hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_refl _
      · exact 𝓷.mp hpair i j hi hj hlt
    rcases ķ hu_in with ⟨j, hj, hjeq⟩
    have hj_lt : j < idx := by
      by_contra hge; push Not at hge
      have hle := hmono idx j hidx hj hge
      rw [heq, hjeq] at hle; simp at hle
    exact 𝓸.mpr ⟨j, by omega, hjeq⟩
  -- Greedy induction adding one node of allNodes at a time
  let F_root : Finset (Fin n) := if Even m then hL'.choose else hR'.choose
  have hroot_mem : (Even (m + 0) → F_root ∈ L') ∧ (¬ Even (m + 0) → F_root ∈ R') := by
    dsimp only [F_root]; simp only [𝓼]
    split_ifs with hm_ev
    · exact ⟨fun _ => hL'.choose_spec, fun h => absurd hm_ev h⟩
    · exact ⟨fun h => absurd h hm_ev, fun _ => hR'.choose_spec⟩
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ allNodes.length →
      ∃ φ : List (Fin n) → Finset (Fin n),
        let V := (allNodes.take k).toFinset
        (∀ l ∈ V, (Even (m + l.length) → φ l ∈ L') ∧ (¬ Even (m + l.length) → φ l ∈ R')) ∧
        (∀ u ∈ V, ∀ v ∈ V, Even (m + u.length) → ¬ Even (m + v.length) →
          (φ u ⊆ φ v ↔ (∃ c : Fin n, v = u ++ [c]) ∨ (∃ c : Fin n, u = v ++ [c]))) ∧
        (∀ l₁ ∈ V, ∀ l₂ ∈ V, l₁ ≠ l₂ → (Even (m + l₁.length) ↔ Even (m + l₂.length)) →
          t ≤ (φ l₁ \ φ l₂).card) := by
    intro k hk1
    induction k with
    | zero => omega
    | succ k ih =>
      intro hk_le
      by_cases hk0 : k = 0
      · subst hk0
        have htake1 : allNodes.take 1 = [[]] := by
          rw [Ģ, ĵ]
          simp [𝓜 (by omega : 0 < allNodes.length), hall_head]
        refine ⟨fun _ => F_root, ?_, ?_, ?_⟩
        · intro l hl; rw [htake1] at hl; simp at hl; subst hl; exact hroot_mem
        · intro u hu v hv hev hnev
          rw [htake1] at hu hv; simp at hu hv; subst hu; subst hv; exact absurd hev hnev
        · intro l₁ h1 l₂ h2 hne
          rw [htake1] at h1 h2; simp at h1 h2; exact absurd (h1.trans h2.symm) hne
      · rcases ih (by omega) (by omega) with ⟨φ, hmem, hinv1, hinv2⟩
        set V := (allNodes.take k).toFinset
        have hV_card : V.card ≤ 2 * n ^ (2 * m + 1) := by
          calc V.card ≤ (allNodes.take k).length := 𝕘 _
            _ ≤ allNodes.length := by rw [𝒭]; exact Nat.min_le_right _ _
            _ ≤ 2 * n ^ (2 * m + 1) := hall_len_le
        set v_next := allNodes[k]'(by omega)
        have hv_notV : v_next ∉ V := by
          rw [𝓃, 𝓸]
          rintro ⟨j, hj, hjeq⟩
          have hj_lt : j < k := by omega
          have := (𝔅 hall_nd).mp hjeq
          omega
        have hv_ne_nil : v_next ≠ [] := by
          intro h0
          have : ([] : List (Fin n)) ∈ allNodes.take k := by
            rw [𝓸]; exact ⟨0, by omega, hall_head⟩
          exact hv_notV (𝓃.mpr (h0.symm ▸ this))
        set p := v_next.dropLast
        set c_last := v_next.getLast hv_ne_nil
        have hp_eq : p ++ [c_last] = v_next := Ļ hv_ne_nil
        -- Note: hp_eq : p ++ [c_last] = v_next
        have hp_V : p ∈ V := 𝓃.mpr (hparent_before k (by omega) p c_last hp_eq.symm)
        have hV_no_child : ∀ z ∈ V, ∀ c : Fin n, z ≠ v_next ++ [c] := by
          intro z hz c hzc
          rcases 𝓸.mp (𝓃.mp hz) with ⟨j, hj, hjeq⟩
          have hle : (allNodes[j]'(by omega)).length ≤ (allNodes[k]'(by omega)).length := by
            have hpair : allNodes.Pairwise (fun a b => a.length ≤ b.length) := by
              rw [𝕙]
              refine ⟨fun d _ => 𝓷.mpr fun i₁ i₂ hi₁ hi₂ _ => by
                rw [(hlevel_mem d _).mp (𝔂 hi₁), (hlevel_mem d _).mp (𝔂 hi₂)],
                𝕓.imp fun {d₁ d₂} hlt a ha b hb => by rw [hlevel_mem] at ha hb; omega⟩
            exact 𝓷.mp hpair j k (by omega) (by omega) (by omega)
          rw [hjeq, hzc] at hle; simp [v_next] at hle
        -- Choose Y for v_next! Two symmetric cases depending on Even (m + p.length).
        have hY_ex : ∃ Y : Finset (Fin n),
            (Even (m + v_next.length) → Y ∈ L') ∧ (¬ Even (m + v_next.length) → Y ∈ R') ∧
            (Even (m + p.length) → φ p ⊆ Y ∧ ∀ u ∈ V, Even (m + u.length) → u ≠ p → ¬ (φ u ⊆ Y)) ∧
            (¬ Even (m + p.length) → Y ⊆ φ p ∧ ∀ v ∈ V, ¬ Even (m + v.length) → v ≠ p → ¬ (Y ⊆ φ v)) ∧
            (∀ z ∈ V, (Even (m + z.length) ↔ Even (m + v_next.length)) → t ≤ (Y \ φ z).card) := by
          have hv_len_eq : v_next.length = p.length + 1 := by rw [← hp_eq]; simp
          by_cases hev_p : Even (m + p.length)
          · -- Case A: p ∈ L' (size s), pick Y ∈ N_{R'}(φ p) (size s + h)
            have hnev_v : ¬ Even (m + v_next.length) := by
              rw [hv_len_eq, ← add_assoc, 𝓋]; exact not_not.mpr hev_p
            set X := φ p
            have hXL' : X ∈ L' := (hmem p hp_V).1 hev_p
            have hXcard : X.card = s := hL'_card X hXL'
            set Nbrs := R'.filter (fun Y => X ⊆ Y)
            -- Bad1: ∃ u ∈ V with Even (m + u.length), u ≠ p, φ u ⊆ Y
            let V_L := V.filter (fun u => Even (m + u.length) ∧ u ≠ p)
            let V_R := V.filter (fun v => ¬ Even (m + v.length))
            let Bad1 := Nbrs.filter (fun Y => ∃ u ∈ V_L, φ u ⊆ Y)
            let Bad2 := Nbrs.filter (fun Y => ∃ v ∈ V_R, (Y \ φ v).card < t)
            have hBad1_le : (Bad1.card : ℝ) ≤ (2 * (4096 : ℝ) ^ (2 * m + 5) / (n : ℝ) ^ 4) *
                (𝒝 (n - s) h : ℝ) := by
              have hsub1 : Bad1 ⊆ V_L.biUnion (fun u => Nbrs.filter (fun Y => φ u ⊆ Y)) := by
                intro Y hY
                rcases (𝒜.mp hY).2 with ⟨u, hu, huY⟩
                exact 𝒬.mpr ⟨u, hu, 𝒜.mpr ⟨(𝒜.mp hY).1, huY⟩⟩
              have hper_u : ∀ u ∈ V_L, ((Nbrs.filter (fun Y => φ u ⊆ Y)).card : ℝ) ≤
                  (𝒝 (n - s - t) (h - t) : ℝ) := by
                intro u hu
                have ⟨huV, huev, hunep⟩ := 𝒜.mp hu
                have ht_sep : t ≤ (φ u \ X).card :=
                  hinv2 u huV p hp_V hunep (iff_of_true huev hev_p)
                rcases 𝔆 ht_sep with ⟨T₀, hT₀_sub, hT₀_card⟩
                have hT₀_disj : Disjoint T₀ X := Ď hT₀_sub 𝖚
                let Rest : Finset (Fin n) := (𝒠 \ X) \ T₀
                have hRest_card : Rest.card = n - s - t := by
                  have h1 : (𝒠 \ X).card = n - s := by
                    rw [𝒪 (𝓅 X), 𝓴, 𝒵, hXcard]
                  have hsubT : T₀ ⊆ 𝒠 \ X := fun a ha =>
                    𝒞.mpr ⟨𝒣 _, 𝒦.mp hT₀_disj ha⟩
                  rw [𝒪 hsubT, h1, hT₀_card]
                let f : Finset (Fin n) → Finset (Fin n) := fun Y => (Y \ X) \ T₀
                have hf_inj : 𝕒 f ↑(Nbrs.filter (fun Y => φ u ⊆ Y)) := by
                  intro Y₁ hY₁ Y₂ hY₂ heq
                  have hX1 : X ⊆ Y₁ := (𝒜.mp (𝒜.mp hY₁).1).2
                  have hX2 : X ⊆ Y₂ := (𝒜.mp (𝒜.mp hY₂).1).2
                  have hu1 : φ u ⊆ Y₁ := (𝒜.mp hY₁).2
                  have hu2 : φ u ⊆ Y₂ := (𝒜.mp hY₂).2
                  have hT1 : T₀ ⊆ Y₁ \ X := hT₀_sub.trans (𝓊 hu1 (𝓀 _))
                  have hT2 : T₀ ⊆ Y₂ \ X := hT₀_sub.trans (𝓊 hu2 (𝓀 _))
                  ext a
                  by_cases haX : a ∈ X
                  · simp [hX1 haX, hX2 haX]
                  · by_cases haT : a ∈ T₀
                    · simp [(𝒞.mp (hT1 haT)).1, (𝒞.mp (hT2 haT)).1]
                    · have : a ∈ f Y₁ ↔ a ∈ f Y₂ := by rw [heq]
                      simp only [f, 𝒞, haX, haT, not_false_eq_true, and_true] at this
                      exact this
                have hf_img : (Nbrs.filter (fun Y => φ u ⊆ Y)).image f ⊆
                    𝒹 (h - t) Rest := by
                  intro Z hZ
                  rcases 𝒡.mp hZ with ⟨Y, hY, rfl⟩
                  have hYR' : Y ∈ R' := (𝒜.mp (𝒜.mp hY).1).1
                  have hXY : X ⊆ Y := (𝒜.mp (𝒜.mp hY).1).2
                  have huY : φ u ⊆ Y := (𝒜.mp hY).2
                  have hTY : T₀ ⊆ Y \ X := hT₀_sub.trans (𝓊 huY (𝓀 _))
                  refine 𝓐.mpr ⟨?_, ?_⟩
                  · intro a ha
                    have ⟨ha1, ha2⟩ := 𝒞.mp ha
                    exact 𝒞.mpr ⟨𝒞.mpr ⟨𝒣 _, (𝒞.mp ha1).2⟩, ha2⟩
                  · rw [𝒪 hTY, 𝒪 hXY,
                        hR'_card Y hYR', hXcard, hT₀_card]
                    omega
                have hnat : (Nbrs.filter (fun Y => φ u ⊆ Y)).card ≤ 𝒝 (n - s - t) (h - t) := by
                  calc (Nbrs.filter (fun Y => φ u ⊆ Y)).card
                      = ((Nbrs.filter (fun Y => φ u ⊆ Y)).image f).card := (𝓳 hf_inj).symm
                    _ ≤ (𝒹 (h - t) Rest).card := 𝒤 hf_img
                    _ = 𝒝 (n - s - t) (h - t) := by rw [𝓙, hRest_card]
                exact_mod_cast hnat
              have hVL_card : (V_L.card : ℝ) ≤ 2 * (n : ℝ) ^ (2 * m + 1) := by
                have : V_L.card ≤ 2 * n ^ (2 * m + 1) := (𝓧 _ _).trans hV_card
                exact_mod_cast this
              calc (Bad1.card : ℝ)
                  ≤ ∑ u ∈ V_L, ((Nbrs.filter (fun Y => φ u ⊆ Y)).card : ℝ) := by
                    have hnat := (𝒤 hsub1).trans 𝒺
                    exact_mod_cast hnat
                _ ≤ ∑ _u ∈ V_L, (𝒝 (n - s - t) (h - t) : ℝ) := 𝒳 hper_u
                _ = (V_L.card : ℝ) * (𝒝 (n - s - t) (h - t) : ℝ) := by rw [𝒱, nsmul_eq_mul]
                _ ≤ (2 * (n : ℝ) ^ (2 * m + 1)) * (((h : ℝ) / ((n - s : ℕ) : ℝ)) ^ t * (𝒝 (n - s) h : ℝ)) :=
                    mul_le_mul hVL_card (choose_sub_sub_le ht_le_h (by omega)) (by positivity) (by positivity)
                _ ≤ (2 * (n : ℝ) ^ (2 * m + 1)) * (((4096 : ℝ) ^ (2 * m + 5) / (n : ℝ) ^ (2 * m + 5)) *
                      (𝒝 (n - s) h : ℝ)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hratio_pow (n - s) hns_ge (by omega)) (by positivity)) (by positivity)
                _ = (2 * (4096 : ℝ) ^ (2 * m + 5) / (n : ℝ) ^ 4) * (𝒝 (n - s) h : ℝ) := by
                    have hn_ne : (n : ℝ) ≠ 0 := by positivity
                    have : (n : ℝ) ^ (2 * m + 5) = (n : ℝ) ^ (2 * m + 1) * (n : ℝ) ^ 4 := by
                      rw [← pow_add]
                    rw [this]; field_simp
            have hBad1_lt : (Bad1.card : ℝ) < (1 / (8 * (n : ℝ))) * (𝒝 (n - s) h : ℝ) := by
              have hch_pos : (0 : ℝ) < (𝒝 (n - s) h : ℝ) := by
                exact_mod_cast 𝓈 (by omega : h ≤ n - s)
              have hcoeff : 2 * (4096 : ℝ) ^ (2 * m + 5) / (n : ℝ) ^ 4 < 1 / (8 * (n : ℝ)) := by
                have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
                rw [div_lt_div_iff₀ (pow_pos hn_pos 4) (by positivity)]
                have h4 : (n : ℝ) ^ 4 = (n : ℝ) ^ 3 * (n : ℝ) := by ring
                rw [h4]; nlinarith
              exact hBad1_le.trans_lt (mul_lt_mul_of_pos_right hcoeff hch_pos)
            have hBad2_le : (Bad2.card : ℝ) ≤ (2 * (t : ℝ)) * (n : ℝ) ^ (18 * m + 41) := by
              have hsub2 : Bad2 ⊆ V_R.biUnion (fun v => 𝒠.powerset.filter
                  (fun Y : Finset (Fin n) => Y.card = s + h ∧ (Y \ φ v).card < t)) := by
                intro Y hY
                have hYR' : Y ∈ R' := (𝒜.mp (𝒜.mp hY).1).1
                rcases (𝒜.mp hY).2 with ⟨v, hv, hlt⟩
                exact 𝒬.mpr ⟨v, hv, 𝒜.mpr
                  ⟨𝔉.mpr (𝓅 _), hR'_card Y hYR', hlt⟩⟩
              have hVR_card : (V_R.card : ℝ) ≤ 2 * (n : ℝ) ^ (2 * m + 1) := by
                have : V_R.card ≤ 2 * n ^ (2 * m + 1) := (𝓧 _ _).trans hV_card
                exact_mod_cast this
              calc (Bad2.card : ℝ)
                  ≤ ∑ v ∈ V_R, ((𝒠.powerset.filter (fun Y : Finset (Fin n) =>
                      Y.card = s + h ∧ (Y \ φ v).card < t)).card : ℝ) := by
                    have hnat := (𝒤 hsub2).trans 𝒺
                    exact_mod_cast hnat
                _ ≤ ∑ _v ∈ V_R, (t : ℝ) * (n : ℝ) ^ (2 * t) := 𝒳 fun v hv =>
                    card_close_sets_le (by omega) (φ v) (hR'_card _ ((hmem v (𝒜.mp hv).1).2
                      (𝒜.mp hv).2))
                _ = (V_R.card : ℝ) * ((t : ℝ) * (n : ℝ) ^ (2 * t)) := by rw [𝒱, nsmul_eq_mul]
                _ ≤ (2 * (n : ℝ) ^ (2 * m + 1)) * ((t : ℝ) * (n : ℝ) ^ (2 * t)) :=
                    mul_le_mul_of_nonneg_right hVR_card (by positivity)
                _ = (2 * (t : ℝ)) * (n : ℝ) ^ (18 * m + 41) := by
                    have hpow : (n : ℝ) ^ (2 * m + 1) * (n : ℝ) ^ (2 * t) = (n : ℝ) ^ (18 * m + 41) := by
                      rw [← pow_add]; congr 1; dsimp only [t]; omega
                    rw [show (2 * (n : ℝ) ^ (2 * m + 1)) * ((t : ℝ) * (n : ℝ) ^ (2 * t)) =
                      (2 * (t : ℝ)) * ((n : ℝ) ^ (2 * m + 1) * (n : ℝ) ^ (2 * t)) by ring, hpow]
            have hBad2_lt : (Bad2.card : ℝ) < (1 / (8 * (n : ℝ))) * (𝒝 (n - s) h : ℝ) := by
              have hlb := hchoose_lb (n - s) hns_ge
              have h1 : (2 * (t : ℝ)) * (n : ℝ) ^ (18 * m + 41) <
                  (1 / (8 * (n : ℝ))) * ((n : ℝ) ^ k₁ / ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ))) := by
                have hden_pos : (0 : ℝ) < (8 * (n : ℝ)) * ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ)) := by positivity
                rw [div_mul_div_comm, one_mul, lt_div_iff₀ hden_pos]
                have hmul : (2 * (t : ℝ)) * (n : ℝ) ^ (18 * m + 41) *
                    ((8 * (n : ℝ)) * ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ))) =
                    (16 * (t : ℝ)) * (n : ℝ) ^ (18 * m + 41) * (n : ℝ) *
                      ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ)) := by ring
                rw [hmul]; exact hn_big4
              exact hBad2_le.trans_lt (h1.trans_le (mul_le_mul_of_nonneg_left hlb (by positivity)))
            have hrem_pos : (Bad1 ∪ Bad2).card < Nbrs.card := by
              have hdegX : (1 / (2 * (n : ℝ))) * (𝒝 (n - s) h : ℝ) ≤ (Nbrs.card : ℝ) := hdegL X hXL'
              have hR : ((Bad1 ∪ Bad2).card : ℝ) < (Nbrs.card : ℝ) := by
                have hu : ((Bad1 ∪ Bad2).card : ℝ) ≤ (Bad1.card : ℝ) + (Bad2.card : ℝ) := by
                  exact_mod_cast 𝓛 Bad1 Bad2
                have hch_pos : (0 : ℝ) < (𝒝 (n - s) h : ℝ) := by
                  exact_mod_cast 𝓈 (by omega : h ≤ n - s)
                have hq_pos : 0 < (1 / (8 * (n : ℝ))) * (𝒝 (n - s) h : ℝ) := by positivity
                have hhalf : 1 / (2 * (n : ℝ)) = 4 * (1 / (8 * (n : ℝ))) := by ring
                rw [hhalf] at hdegX
                linarith
              exact_mod_cast hR
            have hne : (Nbrs \ (Bad1 ∪ Bad2)).Nonempty := by
              rw [𝓇]; intro hemp
              exact absurd (𝒤 (𝓂.mp hemp)) (not_le_of_gt hrem_pos)
            rcases hne with ⟨Y, hY⟩
            have hYN : Y ∈ Nbrs := (𝒞.mp hY).1
            have hYnot1 : Y ∉ Bad1 := fun h => (𝒞.mp hY).2 (𝓦 _ h)
            have hYnot2 : Y ∉ Bad2 := fun h => (𝒞.mp hY).2 (𝓒 _ h)
            refine ⟨Y, fun h => absurd h hnev_v, fun _ => (𝒜.mp hYN).1,
              fun _ => ⟨(𝒜.mp hYN).2, fun u huV huev hunep huY =>
                hYnot1 (𝒜.mpr ⟨hYN, u, 𝒜.mpr ⟨huV, huev, hunep⟩, huY⟩)⟩,
              fun h => absurd hev_p h, fun z hzV hpar => ?_⟩
            by_contra hlt; push Not at hlt
            have hnev_z : ¬ Even (m + z.length) := by tauto
            exact hYnot2 (𝒜.mpr ⟨hYN, z, 𝒜.mpr ⟨hzV, hnev_z⟩, hlt⟩)
          · -- Case B: p ∈ R' (size s + h), pick Y ∈ N_{L'}(φ p) (size s)
            have hev_v : Even (m + v_next.length) := by
              rw [hv_len_eq, ← add_assoc, 𝓋]; exact hev_p
            set X := φ p
            have hXR' : X ∈ R' := (hmem p hp_V).2 hev_p
            have hXcard : X.card = s + h := hR'_card X hXR'
            set Nbrs := L'.filter (fun Y => Y ⊆ X)
            let V_R := V.filter (fun v => ¬ Even (m + v.length) ∧ v ≠ p)
            let V_L := V.filter (fun u => Even (m + u.length))
            let Bad1 := Nbrs.filter (fun Y => ∃ v ∈ V_R, Y ⊆ φ v)
            let Bad2 := Nbrs.filter (fun Y => ∃ u ∈ V_L, (Y \ φ u).card < t)
            have hBad1_le : (Bad1.card : ℝ) ≤ (2 * (4096 : ℝ) ^ (2 * m + 5) / (n : ℝ) ^ 4) *
                (𝒝 (s + h) h : ℝ) := by
              have hsub1 : Bad1 ⊆ V_R.biUnion (fun v => Nbrs.filter (fun Y => Y ⊆ φ v)) := by
                intro Y hY
                rcases (𝒜.mp hY).2 with ⟨v, hv, hYv⟩
                exact 𝒬.mpr ⟨v, hv, 𝒜.mpr ⟨(𝒜.mp hY).1, hYv⟩⟩
              have hper_v : ∀ v ∈ V_R, ((Nbrs.filter (fun Y => Y ⊆ φ v)).card : ℝ) ≤
                  (𝒝 (s + h - t) (h - t) : ℝ) := by
                intro v hv
                have ⟨hvV, hvnev, hvnep⟩ := 𝒜.mp hv
                have ht_sep : t ≤ (X \ φ v).card :=
                  hinv2 p hp_V v hvV hvnep.symm (iff_of_false hev_p hvnev)
                rcases 𝔆 ht_sep with ⟨T₀, hT₀_sub, hT₀_card⟩
                have hT₀_X : T₀ ⊆ X := hT₀_sub.trans 𝕚
                let Rest : Finset (Fin n) := X \ T₀
                have hRest_card : Rest.card = s + h - t := by
                  rw [𝒪 hT₀_X, hXcard, hT₀_card]
                let f : Finset (Fin n) → Finset (Fin n) := fun Y => (X \ Y) \ T₀
                have hf_inj : 𝕒 f ↑(Nbrs.filter (fun Y => Y ⊆ φ v)) := by
                  intro Y₁ hY₁ Y₂ hY₂ heq
                  have h1X : Y₁ ⊆ X := (𝒜.mp (𝒜.mp hY₁).1).2
                  have h2X : Y₂ ⊆ X := (𝒜.mp (𝒜.mp hY₂).1).2
                  have h1v : Y₁ ⊆ φ v := (𝒜.mp hY₁).2
                  have h2v : Y₂ ⊆ φ v := (𝒜.mp hY₂).2
                  have hT1 : T₀ ⊆ X \ Y₁ := hT₀_sub.trans (𝓊 (𝓀 _) h1v)
                  have hT2 : T₀ ⊆ X \ Y₂ := hT₀_sub.trans (𝓊 (𝓀 _) h2v)
                  ext a
                  by_cases haX : a ∈ X
                  · by_cases haT : a ∈ T₀
                    · simp [(𝒞.mp (hT1 haT)).2, (𝒞.mp (hT2 haT)).2]
                    · have : a ∈ f Y₁ ↔ a ∈ f Y₂ := by rw [heq]
                      simp only [f, 𝒞, haX, haT, true_and, not_false_eq_true, and_true] at this
                      tauto
                  · constructor
                    · intro h; exact absurd (h1X h) haX
                    · intro h; exact absurd (h2X h) haX
                have hf_img : (Nbrs.filter (fun Y => Y ⊆ φ v)).image f ⊆
                    𝒹 (h - t) Rest := by
                  intro Z hZ
                  rcases 𝒡.mp hZ with ⟨Y, hY, rfl⟩
                  have hYL' : Y ∈ L' := (𝒜.mp (𝒜.mp hY).1).1
                  have hYX : Y ⊆ X := (𝒜.mp (𝒜.mp hY).1).2
                  have hYv : Y ⊆ φ v := (𝒜.mp hY).2
                  have hTY : T₀ ⊆ X \ Y := hT₀_sub.trans (𝓊 (𝓀 _) hYv)
                  refine 𝓐.mpr ⟨?_, ?_⟩
                  · intro a ha
                    have ⟨ha1, ha2⟩ := 𝒞.mp ha
                    exact 𝒞.mpr ⟨(𝒞.mp ha1).1, ha2⟩
                  · rw [𝒪 hTY, 𝒪 hYX,
                        hXcard, hL'_card Y hYL', hT₀_card]
                    omega
                have hnat : (Nbrs.filter (fun Y => Y ⊆ φ v)).card ≤ 𝒝 (s + h - t) (h - t) := by
                  calc (Nbrs.filter (fun Y => Y ⊆ φ v)).card
                      = ((Nbrs.filter (fun Y => Y ⊆ φ v)).image f).card := (𝓳 hf_inj).symm
                    _ ≤ (𝒹 (h - t) Rest).card := 𝒤 hf_img
                    _ = 𝒝 (s + h - t) (h - t) := by rw [𝓙, hRest_card]
                exact_mod_cast hnat
              have hVR_card : (V_R.card : ℝ) ≤ 2 * (n : ℝ) ^ (2 * m + 1) := by
                have : V_R.card ≤ 2 * n ^ (2 * m + 1) := (𝓧 _ _).trans hV_card
                exact_mod_cast this
              calc (Bad1.card : ℝ)
                  ≤ ∑ v ∈ V_R, ((Nbrs.filter (fun Y => Y ⊆ φ v)).card : ℝ) := by
                    have hnat := (𝒤 hsub1).trans 𝒺
                    exact_mod_cast hnat
                _ ≤ ∑ _v ∈ V_R, (𝒝 (s + h - t) (h - t) : ℝ) := 𝒳 hper_v
                _ = (V_R.card : ℝ) * (𝒝 (s + h - t) (h - t) : ℝ) := by rw [𝒱, nsmul_eq_mul]
                _ ≤ (2 * (n : ℝ) ^ (2 * m + 1)) * (((h : ℝ) / ((s + h : ℕ) : ℝ)) ^ t * (𝒝 (s + h) h : ℝ)) :=
                    mul_le_mul hVR_card (choose_sub_sub_le ht_le_h (by omega)) (by positivity) (by positivity)
                _ ≤ (2 * (n : ℝ) ^ (2 * m + 1)) * (((4096 : ℝ) ^ (2 * m + 5) / (n : ℝ) ^ (2 * m + 5)) *
                      (𝒝 (s + h) h : ℝ)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hratio_pow (s + h) hsh_ge (by omega)) (by positivity)) (by positivity)
                _ = (2 * (4096 : ℝ) ^ (2 * m + 5) / (n : ℝ) ^ 4) * (𝒝 (s + h) h : ℝ) := by
                    have hn_ne : (n : ℝ) ≠ 0 := by positivity
                    have : (n : ℝ) ^ (2 * m + 5) = (n : ℝ) ^ (2 * m + 1) * (n : ℝ) ^ 4 := by
                      rw [← pow_add]
                    rw [this]; field_simp
            have hw_pos : (0 : ℝ) < (w n : ℝ) := by
              have : 1 ≤ w n := by omega
              exact_mod_cast this
            have hBad1_lt : (Bad1.card : ℝ) <
                (c₂ / (8 * (n : ℝ) * ((w n : ℝ) ^ 2))) * (𝒝 (s + h) h : ℝ) := by
              have hch_pos : (0 : ℝ) < (𝒝 (s + h) h : ℝ) := by
                exact_mod_cast 𝓈 (by omega : h ≤ s + h)
              have hcoeff : 2 * (4096 : ℝ) ^ (2 * m + 5) / (n : ℝ) ^ 4 <
                  c₂ / (8 * (n : ℝ) * ((w n : ℝ) ^ 2)) := by
                have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
                rw [div_lt_div_iff₀ (pow_pos hn_pos 4) (by positivity)]
                have hmul : 2 * (4096 : ℝ) ^ (2 * m + 5) * (8 * (n : ℝ) * (w n : ℝ) ^ 2) =
                    (16 * (4096 : ℝ) ^ (2 * m + 5)) * (n : ℝ) * ((w n : ℝ) ^ 2) := by ring
                rw [hmul]; exact hn_big1
              exact hBad1_le.trans_lt (mul_lt_mul_of_pos_right hcoeff hch_pos)
            have hBad2_le : (Bad2.card : ℝ) ≤ (2 * (t : ℝ)) * (n : ℝ) ^ (18 * m + 41) := by
              have hsub2 : Bad2 ⊆ V_L.biUnion (fun u => 𝒠.powerset.filter
                  (fun Y : Finset (Fin n) => Y.card = s ∧ (Y \ φ u).card < t)) := by
                intro Y hY
                have hYL' : Y ∈ L' := (𝒜.mp (𝒜.mp hY).1).1
                rcases (𝒜.mp hY).2 with ⟨u, hu, hlt⟩
                exact 𝒬.mpr ⟨u, hu, 𝒜.mpr
                  ⟨𝔉.mpr (𝓅 _), hL'_card Y hYL', hlt⟩⟩
              have hVL_card : (V_L.card : ℝ) ≤ 2 * (n : ℝ) ^ (2 * m + 1) := by
                have : V_L.card ≤ 2 * n ^ (2 * m + 1) := (𝓧 _ _).trans hV_card
                exact_mod_cast this
              calc (Bad2.card : ℝ)
                  ≤ ∑ u ∈ V_L, ((𝒠.powerset.filter (fun Y : Finset (Fin n) =>
                      Y.card = s ∧ (Y \ φ u).card < t)).card : ℝ) := by
                    have hnat := (𝒤 hsub2).trans 𝒺
                    exact_mod_cast hnat
                _ ≤ ∑ _u ∈ V_L, (t : ℝ) * (n : ℝ) ^ (2 * t) := 𝒳 fun u hu =>
                    card_close_sets_le (by omega) (φ u) (hL'_card _ ((hmem u (𝒜.mp hu).1).1
                      (𝒜.mp hu).2))
                _ = (V_L.card : ℝ) * ((t : ℝ) * (n : ℝ) ^ (2 * t)) := by rw [𝒱, nsmul_eq_mul]
                _ ≤ (2 * (n : ℝ) ^ (2 * m + 1)) * ((t : ℝ) * (n : ℝ) ^ (2 * t)) :=
                    mul_le_mul_of_nonneg_right hVL_card (by positivity)
                _ = (2 * (t : ℝ)) * (n : ℝ) ^ (18 * m + 41) := by
                    have hpow : (n : ℝ) ^ (2 * m + 1) * (n : ℝ) ^ (2 * t) = (n : ℝ) ^ (18 * m + 41) := by
                      rw [← pow_add]; congr 1; dsimp only [t]; omega
                    rw [show (2 * (n : ℝ) ^ (2 * m + 1)) * ((t : ℝ) * (n : ℝ) ^ (2 * t)) =
                      (2 * (t : ℝ)) * ((n : ℝ) ^ (2 * m + 1) * (n : ℝ) ^ (2 * t)) by ring, hpow]
            have hBad2_lt : (Bad2.card : ℝ) <
                (c₂ / (8 * (n : ℝ) * ((w n : ℝ) ^ 2))) * (𝒝 (s + h) h : ℝ) := by
              have hlb := hchoose_lb (s + h) hsh_ge
              have h1 : (2 * (t : ℝ)) * (n : ℝ) ^ (18 * m + 41) <
                  (c₂ / (8 * (n : ℝ) * ((w n : ℝ) ^ 2))) * ((n : ℝ) ^ k₁ / ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ))) := by
                have hden_pos : (0 : ℝ) < (8 * (n : ℝ) * ((w n : ℝ) ^ 2)) * ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ)) := by
                  positivity
                rw [div_mul_div_comm, lt_div_iff₀ hden_pos]
                have hmul : (2 * (t : ℝ)) * (n : ℝ) ^ (18 * m + 41) *
                    ((8 * (n : ℝ) * (w n : ℝ) ^ 2) * ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ))) =
                    (16 * (t : ℝ)) * (n : ℝ) ^ (18 * m + 41) * (n : ℝ) * ((w n : ℝ) ^ 2) *
                      ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ)) := by ring
                rw [hmul]; exact hn_big3
              exact hBad2_le.trans_lt (h1.trans_le (mul_le_mul_of_nonneg_left hlb (by positivity)))
            have hrem_pos : (Bad1 ∪ Bad2).card < Nbrs.card := by
              have hdegX := hdegR X hXR'
              have hR : ((Bad1 ∪ Bad2).card : ℝ) < (Nbrs.card : ℝ) := by
                have hu : ((Bad1 ∪ Bad2).card : ℝ) ≤ (Bad1.card : ℝ) + (Bad2.card : ℝ) := by
                  exact_mod_cast 𝓛 Bad1 Bad2
                have hch_pos : (0 : ℝ) < (𝒝 (s + h) h : ℝ) := by
                  exact_mod_cast 𝓈 (by omega : h ≤ s + h)
                have hq_pos : 0 < (c₂ / (8 * (n : ℝ) * ((w n : ℝ) ^ 2))) * (𝒝 (s + h) h : ℝ) := by
                  positivity
                have hhalf : c₂ / (2 * (n : ℝ) * ((w n : ℝ) ^ 2)) =
                    4 * (c₂ / (8 * (n : ℝ) * ((w n : ℝ) ^ 2))) := by ring
                rw [hhalf] at hdegX
                linarith
              exact_mod_cast hR
            have hne : (Nbrs \ (Bad1 ∪ Bad2)).Nonempty := by
              rw [𝓇]; intro hemp
              exact absurd (𝒤 (𝓂.mp hemp)) (not_le_of_gt hrem_pos)
            rcases hne with ⟨Y, hY⟩
            have hYN : Y ∈ Nbrs := (𝒞.mp hY).1
            have hYnot1 : Y ∉ Bad1 := fun h => (𝒞.mp hY).2 (𝓦 _ h)
            have hYnot2 : Y ∉ Bad2 := fun h => (𝒞.mp hY).2 (𝓒 _ h)
            refine ⟨Y, fun _ => (𝒜.mp hYN).1, fun h => absurd hev_v h,
              fun h => absurd h hev_p,
              fun _ => ⟨(𝒜.mp hYN).2, fun v hvV hvnev hvnep hYv =>
                hYnot1 (𝒜.mpr ⟨hYN, v, 𝒜.mpr ⟨hvV, hvnev, hvnep⟩, hYv⟩)⟩,
              fun z hzV hpar => ?_⟩
            by_contra hlt; push Not at hlt
            have hev_z : Even (m + z.length) := by tauto
            exact hYnot2 (𝒜.mpr ⟨hYN, z, 𝒜.mpr ⟨hzV, hev_z⟩, hlt⟩)
        rcases hY_ex with ⟨Y, hYL, hYR, hYA, hYB, hYsep⟩
        let φ₁ : List (Fin n) → Finset (Fin n) := fun l => if l = v_next then Y else φ l
        have hV1 : (allNodes.take (k + 1)).toFinset = insert v_next V := by
          rw [𝔺 (by omega : k < allNodes.length)]
          ext l
          simp only [𝓃, İ, 𝕩, 𝒻, V, v_next, or_comm]
        have hφ₁_V : ∀ l ∈ V, φ₁ l = φ l := fun l hl => if_neg (fun (h : l = v_next) => hv_notV (h ▸ hl))
        have hφ₁_v : φ₁ v_next = Y := if_pos rfl
        have hv_len_eq : v_next.length = p.length + 1 := by rw [← hp_eq]; simp
        refine ⟨φ₁, ?_, ?_, ?_⟩
        · intro l hl
          rw [hV1] at hl
          rcases 𝒻.mp hl with rfl | hlV
          · rw [hφ₁_v]; exact ⟨hYL, hYR⟩
          · rw [hφ₁_V l hlV]; exact hmem l hlV
        · intro u hu v hv hev_u hnev_v
          rw [hV1] at hu hv
          rcases 𝒻.mp hu with rfl | huV <;>
          rcases 𝒻.mp hv with rfl | hvV
          · exact absurd hev_u hnev_v
          · -- u = v_next (Even), v ∈ V (Odd), so p is Odd
            have hnev_p : ¬ Even (m + p.length) := by
              rw [hv_len_eq, ← add_assoc, 𝓋] at hev_u; exact hev_u
            rw [hφ₁_v, hφ₁_V v hvV]
            constructor
            · intro hYv
              by_cases hvp : v = p
              · subst hvp; exact Or.inr ⟨c_last, hp_eq.symm⟩
              · exact absurd hYv ((hYB hnev_p).2 v hvV hnev_v hvp)
            · rintro (⟨c, hvc⟩ | ⟨c, huc⟩)
              · exact absurd hvc (hV_no_child v hvV c)
              · have hvp : v = p := by
                  have h1 : v ++ [c] = p ++ [c_last] := huc.symm.trans hp_eq.symm
                  have hlen := congrArg 𝓯 h1; simp at hlen
                  have := 𝔞 h1 hlen; exact this.1
                subst hvp; exact (hYB hnev_p).1
          · -- u ∈ V (Even), v = v_next (Odd), so p is Even
            have hev_p : Even (m + p.length) := by
              rw [hv_len_eq, ← add_assoc, 𝓋] at hnev_v; exact not_not.mp hnev_v
            rw [hφ₁_V u huV, hφ₁_v]
            constructor
            · intro huY
              by_cases hup : u = p
              · subst hup; exact Or.inl ⟨c_last, hp_eq.symm⟩
              · exact absurd huY ((hYA hev_p).2 u huV hev_u hup)
            · rintro (⟨c, hvc⟩ | ⟨c, huc⟩)
              · have hup : u = p := by
                  have h1 : u ++ [c] = p ++ [c_last] := hvc.symm.trans hp_eq.symm
                  have hlen := congrArg 𝓯 h1; simp at hlen
                  have := 𝔞 h1 hlen; exact this.1
                subst hup; exact (hYA hev_p).1
              · exact absurd huc (hV_no_child u huV c)
          · rw [hφ₁_V u huV, hφ₁_V v hvV]; exact hinv1 u huV v hvV hev_u hnev_v
        · intro l₁ h1 l₂ h2 hne hpar
          rw [hV1] at h1 h2
          rcases 𝒻.mp h1 with rfl | h1V <;>
          rcases 𝒻.mp h2 with rfl | h2V
          · exact absurd rfl hne
          · rw [hφ₁_v, hφ₁_V l₂ h2V]; exact hYsep l₂ h2V hpar.symm
          · rw [hφ₁_V l₁ h1V, hφ₁_v]
            have h12 : (Y \ φ l₁).card = (φ l₁ \ Y).card := by
              have hcard_eq : Y.card = (φ l₁).card := by
                by_cases hev : Even (m + v_next.length)
                · rw [hL'_card Y (hYL hev), hL'_card (φ l₁) ((hmem l₁ h1V).1 (hpar.mpr hev))]
                · rw [hR'_card Y (hYR hev), hR'_card (φ l₁) ((hmem l₁ h1V).2 (by tauto))]
              have ha := 𝒼 Y (φ l₁)
              have hb := 𝒼 (φ l₁) Y
              rw [𝔓] at hb; omega
            rw [← h12]; exact hYsep l₁ h1V hpar
          · rw [hφ₁_V l₁ h1V, hφ₁_V l₂ h2V]; exact hinv2 l₁ h1V l₂ h2V hne hpar
  have hall_pos : 1 ≤ allNodes.length := by
    have : ([] : List (Fin n)) ∈ allNodes := (hall_mem []).mpr (𝒯 _)
    exact 𝕔 this
  rcases hind allNodes.length hall_pos (le_refl _) with ⟨φ, hmem, hinv1, hinv2⟩
  have htake_all : (allNodes.take allNodes.length).toFinset = allNodes.toFinset := by
    rw [𝓘]
  rw [htake_all] at hmem hinv1 hinv2
  refine ⟨φ, fun l hl => hmem l (𝓃.mpr ((hall_mem l).mpr hl)), ?_,
    fun u v hu hv => hinv1 u (𝓃.mpr ((hall_mem u).mpr hu))
      v (𝓃.mpr ((hall_mem v).mpr hv))⟩
  intro l₁ l₂ h1 h2 heq
  by_contra hne
  have hm1 := hmem l₁ (𝓃.mpr ((hall_mem l₁).mpr h1))
  have hm2 := hmem l₂ (𝓃.mpr ((hall_mem l₂).mpr h2))
  by_cases hpar : Even (m + l₁.length) ↔ Even (m + l₂.length)
  · have hsep := hinv2 l₁ (𝓃.mpr ((hall_mem l₁).mpr h1))
      l₂ (𝓃.mpr ((hall_mem l₂).mpr h2)) hne hpar
    rw [heq, 𝖘, 𝓰] at hsep; omega
  · by_cases hev1 : Even (m + l₁.length)
    · have hnev2 : ¬ Even (m + l₂.length) := by tauto
      have hc1 := hL'_card _ (hm1.1 hev1)
      have hc2 := hR'_card _ (hm2.2 hnev2)
      rw [heq] at hc1; omega
    · have hev2 : Even (m + l₂.length) := by tauto
      have hc1 := hR'_card _ (hm1.2 hev1)
      have hc2 := hL'_card _ (hm2.1 hev2)
      rw [heq] at hc1; omega

set_option maxHeartbeats 1200000 in
/-- Case II complete bound (`h > K`): `q ≥ n ^ m`. -/
private lemma caseII_bound {P : Type} [Fintype P] [PartialOrder P]
    (hcard : 3 ≤ 𝒧 P) (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2)
    {x₀ x₁ : P} (hx₀ : isMin x₀) (hx₁ : isMin x₁)
    (q_path : (hasseGraph P).Path x₀ x₁) (hqlen : q_path.1.length = 2 * mMin P) (hm : 1 ≤ mMin P)
    {ε : ℝ} (hε : 0 < ε)
    {n q : ℕ} (hn_P : 𝒧 P < n) (hn_12 : 12 ≤ n)
    (hw_ge1 : 1 ≤ w n)
    (hn_w1 : 4 * w n ≤ n / 3) (hn_w2 : n / 3 ≤ n / 2 - w n)
    (hn_k1 : n / 4 + (18 * mMin P + 51) ≤ n / 3)
    (hn_big : let m := mMin P
              let K := 18 * m + 50
              let c₂ := ε / (24 * ((K + 1 : ℕ) : ℝ))
              let t := 8 * m + 20
              let k₁ := 18 * m + 51
              (16 * (4096 : ℝ) ^ (2 * m + 5)) * (n : ℝ) * ((w n : ℝ) ^ 2) < c₂ * (n : ℝ) ^ 4 ∧
              (16 * (4096 : ℝ) ^ (2 * m + 5)) < (n : ℝ) ^ 3 ∧
              (16 * (t : ℝ)) * (n : ℝ) ^ (18 * m + 41) * (n : ℝ) * ((w n : ℝ) ^ 2) *
                ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ)) < c₂ * (n : ℝ) ^ k₁ ∧
              (16 * (t : ℝ)) * (n : ℝ) ^ (18 * m + 41) * (n : ℝ) *
                ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ)) < (n : ℝ) ^ k₁)
    {F F₀ Dplus : Finset (Finset (Fin n))}
    (hF₀F : F₀ ⊆ F) (hDpF₀ : Dplus ⊆ F₀)
    (hF₀_win : ∀ S ∈ F₀, 𝓔 ((S.card : ℤ) - (n / 2 : ℤ)) ≤ w n)
    (hDp_card : (ε / (4 * ((18 * mMin P + 50 + 1 : ℕ) : ℝ))) * (𝒝 n (n / 2) : ℝ) ≤ (Dplus.card : ℝ))
    (hDp_deg : ∀ S ∈ Dplus, ∃ h ∈ 𝓭 (18 * mMin P + 50) (2 * w n),
      (1 / (n : ℝ)) * (𝒝 (n - S.card) h : ℝ) ≤
        ((F₀.filter (fun T => S ⊆ T ∧ T.card = S.card + h)).card : ℝ))
    {c : ↥F → Fin q} (hrain : IsRainbowColoring P F true c) :
    ((n : ℝ) ^ mMin P) ≤ (q : ℝ) := by
  classical
  set m := mMin P
  set K := 18 * m + 50
  set c₂ := ε / (24 * ((K + 1 : ℕ) : ℝ))
  have hc₂_pos : 0 < c₂ := by positivity
  -- Pigeonhole over (h, s) ∈ Ioc K (2 * w n) × Icc (n/2 - w n) (n/2 + w n)
  let Pairs := 𝓭 K (2 * w n) ×ˢ 𝒴 (n / 2 - w n) (n / 2 + w n)
  let Dhs : ℕ × ℕ → Finset (Finset (Fin n)) := fun p =>
    Dplus.filter (fun S => S.card = p.2 ∧
      (1 / (n : ℝ)) * (𝒝 (n - p.2) p.1 : ℝ) ≤
        ((F₀.filter (fun T => S ⊆ T ∧ T.card = p.2 + p.1)).card : ℝ))
  have hcov : Dplus ⊆ Pairs.biUnion Dhs := by
    intro S hS
    rcases hDp_deg S hS with ⟨h, hh, hdeg⟩
    have hSwin := hF₀_win S (hDpF₀ hS)
    exact 𝒬.mpr ⟨(h, S.card),
      𝓄.mpr ⟨hh, 𝒢.mpr ⟨by omega, by omega⟩⟩,
      𝒜.mpr ⟨hS, rfl, hdeg⟩⟩
  have hPairs_card : (Pairs.card : ℝ) ≤ 6 * ((w n : ℝ) ^ 2) := by
    have hnat : Pairs.card ≤ 6 * (w n) ^ 2 := by
      rw [𝔊, 𝕻, 𝕖]
      have h1 : 2 * w n - K ≤ 2 * w n := 𝕽 _ _
      have h2 : n / 2 + w n + 1 - (n / 2 - w n) ≤ 3 * w n := by omega
      calc (2 * w n - K) * (n / 2 + w n + 1 - (n / 2 - w n))
          ≤ (2 * w n) * (3 * w n) := 𝔨 h1 h2
        _ = 6 * (w n) ^ 2 := by ring
    exact_mod_cast hnat
  have hex_hs : ∃ p ∈ Pairs, (c₂ / ((w n : ℝ) ^ 2)) * (𝒝 n (n / 2) : ℝ) ≤ ((Dhs p).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_le : (Dplus.card : ℝ) ≤ ∑ p ∈ Pairs, ((Dhs p).card : ℝ) := by
      have hnat := (𝒤 hcov).trans 𝒺
      exact_mod_cast hnat
    have hlt : ∑ p ∈ Pairs, ((Dhs p).card : ℝ) <
        (ε / (4 * ((K + 1 : ℕ) : ℝ))) * (𝒝 n (n / 2) : ℝ) := by
      by_cases hPemp : Pairs = ∅
      · rw [hPemp, 𝖔]
        have hch_pos : (0 : ℝ) < (𝒝 n (n / 2) : ℝ) := by
          exact_mod_cast 𝓈 (𝔡 n 2)
        positivity
      · have hPne : Pairs.Nonempty := 𝓇.mpr hPemp
        calc ∑ p ∈ Pairs, ((Dhs p).card : ℝ)
            < ∑ _p ∈ Pairs, (c₂ / ((w n : ℝ) ^ 2)) * (𝒝 n (n / 2) : ℝ) := 𝖒 hPne hall
          _ = (Pairs.card : ℝ) * ((c₂ / ((w n : ℝ) ^ 2)) * (𝒝 n (n / 2) : ℝ)) := by
              rw [𝒱, nsmul_eq_mul]
          _ ≤ (6 * ((w n : ℝ) ^ 2)) * ((c₂ / ((w n : ℝ) ^ 2)) * (𝒝 n (n / 2) : ℝ)) :=
              mul_le_mul_of_nonneg_right hPairs_card (by positivity)
          _ = (ε / (4 * ((K + 1 : ℕ) : ℝ))) * (𝒝 n (n / 2) : ℝ) := by
              have hw_ne : (w n : ℝ) ≠ 0 := by exact_mod_cast (show w n ≠ 0 by omega)
              dsimp only [c₂]; field_simp; ring
    linarith
  rcases hex_hs with ⟨⟨h, s⟩, hhs_mem, hL_card⟩
  have hh_mem : h ∈ 𝓭 K (2 * w n) := (𝓄.mp hhs_mem).1
  have hs_mem : s ∈ 𝒴 (n / 2 - w n) (n / 2 + w n) := (𝓄.mp hhs_mem).2
  have hK_lt : K < h := (𝔢.mp hh_mem).1
  have hh_w : h ≤ 2 * w n := (𝔢.mp hh_mem).2
  have hs_lo : n / 2 - w n ≤ s := (𝒢.mp hs_mem).1
  have hs_hi : s ≤ n / 2 + w n := (𝒢.mp hs_mem).2
  set L := Dhs (h, s)
  set R := F₀.filter (fun T => T.card = s + h)
  have hL_pos : 0 < L.card := by
    have hch_pos : (0 : ℝ) < (𝒝 n (n / 2) : ℝ) := by
      exact_mod_cast 𝓈 (𝔡 n 2)
    have hw_pos : (0 : ℝ) < (w n : ℝ) := by exact_mod_cast hw_ge1
    have hR : (0 : ℝ) < (L.card : ℝ) := lt_of_lt_of_le (by positivity) hL_card
    exact_mod_cast hR
  -- Verify s + h ≤ n / 2 + w n ≤ n
  have hsh_le : s + h ≤ n := by omega
  have hns_ge : n / 3 ≤ n - s := by omega
  have hsh_ge : n / 3 ≤ s + h := by omega
  have hh_half : 2 * h ≤ n / 3 := by omega
  -- Apply bipartite_core to (L, R, fun X Y => X ⊆ Y)
  have hdegL_raw : ∀ X ∈ L, (1 / (n : ℝ)) * (𝒝 (n - s) h : ℝ) ≤
      ((R.filter (fun Y => X ⊆ Y)).card : ℝ) := by
    intro X hX
    have h1 := (𝒜.mp hX).2.2
    have heq : R.filter (fun Y => X ⊆ Y) = F₀.filter (fun T => X ⊆ T ∧ T.card = s + h) := by
      ext T; simp only [R, 𝒜]; tauto
    rw [heq]; exact h1
  have hE_ge : (L.card : ℝ) * ((1 / (n : ℝ)) * (𝒝 (n - s) h : ℝ)) ≤
      ∑ X ∈ L, ((R.filter (fun Y => X ⊆ Y)).card : ℝ) := by
    calc (L.card : ℝ) * ((1 / (n : ℝ)) * (𝒝 (n - s) h : ℝ))
        = ∑ _X ∈ L, (1 / (n : ℝ)) * (𝒝 (n - s) h : ℝ) := by rw [𝒱, nsmul_eq_mul]
      _ ≤ ∑ X ∈ L, ((R.filter (fun Y => X ⊆ Y)).card : ℝ) := 𝒳 hdegL_raw
  have hE_pos : 0 < ∑ X ∈ L, (R.filter (fun Y => X ⊆ Y)).card := by
    have hch_pos : (0 : ℝ) < (𝒝 (n - s) h : ℝ) := by
      exact_mod_cast 𝓈 (by omega : h ≤ n - s)
    have hR : (0 : ℝ) < ∑ X ∈ L, ((R.filter (fun Y => X ⊆ Y)).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hE_ge
    by_contra h0
    have hnat0 : ∑ X ∈ L, (R.filter (fun Y => X ⊆ Y)).card = 0 := by omega
    have hR0 : (∑ X ∈ L, ((R.filter (fun Y => X ⊆ Y)).card : ℝ)) = 0 := by exact_mod_cast hnat0
    linarith
  have hR_bound : (R.card : ℝ) * ((c₂ / ((n : ℝ) * ((w n : ℝ) ^ 2))) * (𝒝 (s + h) h : ℝ)) ≤
      ∑ X ∈ L, ((R.filter (fun Y => X ⊆ Y)).card : ℝ) := by
    have hR_le_ch : (R.card : ℝ) ≤ (𝒝 n (s + h) : ℝ) := by
      have hsub : R ⊆ 𝒹 (s + h) (𝒠 : Finset (Fin n)) := fun T hT =>
        𝓐.mpr ⟨𝓅 _, (𝒜.mp hT).2⟩
      have hnat : R.card ≤ 𝒝 n (s + h) :=
        (𝒤 hsub).trans_eq (by simp [𝓙, 𝒵])
      exact_mod_cast hnat
    have hbin_id : (𝒝 n (s + h) : ℝ) * (𝒝 (s + h) h : ℝ) =
        (𝒝 n s : ℝ) * (𝒝 (n - s) h : ℝ) := by
      have h1 := 𝔩 (n := n) (k := s + h) (s := s) (by omega)
      rw [𝔛, Nat.choose_symm_add] at h1
      exact_mod_cast h1
    have hmid_le : (𝒝 n s : ℝ) ≤ (𝒝 n (n / 2) : ℝ) := by
      exact_mod_cast 𝔭 s n
    calc (R.card : ℝ) * ((c₂ / ((n : ℝ) * ((w n : ℝ) ^ 2))) * (𝒝 (s + h) h : ℝ))
        ≤ (𝒝 n (s + h) : ℝ) * ((c₂ / ((n : ℝ) * ((w n : ℝ) ^ 2))) * (𝒝 (s + h) h : ℝ)) :=
          mul_le_mul_of_nonneg_right hR_le_ch (by positivity)
      _ = (c₂ / ((n : ℝ) * ((w n : ℝ) ^ 2))) * ((𝒝 n (s + h) : ℝ) * (𝒝 (s + h) h : ℝ)) := by ring
      _ = (c₂ / ((n : ℝ) * ((w n : ℝ) ^ 2))) * ((𝒝 n s : ℝ) * (𝒝 (n - s) h : ℝ)) := by rw [hbin_id]
      _ ≤ (c₂ / ((n : ℝ) * ((w n : ℝ) ^ 2))) * ((𝒝 n (n / 2) : ℝ) * (𝒝 (n - s) h : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmid_le (by positivity)) (by positivity)
      _ = ((c₂ / ((w n : ℝ) ^ 2)) * (𝒝 n (n / 2) : ℝ)) * ((1 / (n : ℝ)) * (𝒝 (n - s) h : ℝ)) := by ring
      _ ≤ (L.card : ℝ) * ((1 / (n : ℝ)) * (𝒝 (n - s) h : ℝ)) :=
          mul_le_mul_of_nonneg_right hL_card (by positivity)
      _ ≤ ∑ X ∈ L, ((R.filter (fun Y => X ⊆ Y)).card : ℝ) := hE_ge
  rcases bipartite_core L R (fun X Y => X ⊆ Y)
    (dL := (1 / (n : ℝ)) * (𝒝 (n - s) h : ℝ))
    (dR := (c₂ / ((n : ℝ) * ((w n : ℝ) ^ 2))) * (𝒝 (s + h) h : ℝ))
    (by positivity) (by positivity) hE_pos hE_ge hR_bound with
    ⟨L', hL'sub, R', hR'sub, hL'ne, hR'ne, hdegL', hdegR'⟩
  have hL'_card : ∀ X ∈ L', X.card = s := fun X hX => (𝒜.mp (hL'sub hX)).2.1
  have hR'_card : ∀ Y ∈ R', Y.card = s + h := fun Y hY => (𝒜.mp (hR'sub hY)).2
  have hdegL'' : ∀ X ∈ L', (1 / (2 * (n : ℝ))) * (𝒝 (n - s) h : ℝ) ≤
      ((R'.filter (fun Y => X ⊆ Y)).card : ℝ) := fun X hX => by
    have := hdegL' X hX
    have hEq : (1 / (n : ℝ) * (𝒝 (n - s) h : ℝ)) / 2 =
        1 / (2 * (n : ℝ)) * (𝒝 (n - s) h : ℝ) := by ring
    linarith
  have hdegR'' : ∀ Y ∈ R', (c₂ / (2 * (n : ℝ) * ((w n : ℝ) ^ 2))) * (𝒝 (s + h) h : ℝ) ≤
      ((L'.filter (fun X => X ⊆ Y)).card : ℝ) := fun Y hY => by
    have := hdegR' Y hY
    have hEq : ((c₂ / ((n : ℝ) * ((w n : ℝ) ^ 2))) * (𝒝 (s + h) h : ℝ)) / 2 =
        (c₂ / (2 * (n : ℝ) * ((w n : ℝ) ^ 2))) * (𝒝 (s + h) h : ℝ) := by ring
    linarith
  rcases caseII_build_induced_tree hc₂_pos hm hn_12 hK_lt hh_w hns_ge hsh_ge hsh_le hh_half
    hn_big.1 hn_big.2.1 hn_big.2.2.1 hn_big.2.2.2 hn_k1
    hL'ne hR'ne hL'_card hR'_card hdegL'' hdegR'' with ⟨φ, hφ_mem, hφ_inj, hφ_ind⟩
  have hL'F : L' ⊆ F := hL'sub.trans ((𝓏 _ _).trans (hDpF₀.trans hF₀F))
  have hR'F : R' ⊆ F := hR'sub.trans ((𝓏 _ _).trans hF₀F)
  have hleaf_F : ∀ v : Fin m → Fin n, φ (𝒨 v) ∈ F := by
    intro v
    have hlen : (𝒨 v).length = m := 𝒰
    exact hL'F ((hφ_mem (𝒨 v) (by omega)).1 (by rw [hlen]; exact ⟨m, by omega⟩))
  -- Show c is INJECTIVE on Fin m → Fin n!
  have hc_inj : 𝓗 (fun v : Fin m → Fin n => c ⟨φ (𝒨 v), hleaf_F v⟩) := by
    intro v₁ v₂ hceq
    by_contra hne
    have hdiff_ex : (𝒠.filter (fun k : Fin m => v₁ k ≠ v₂ k)).Nonempty := by
      by_contra hemp
      rw [𝓓] at hemp
      apply hne; funext k
      by_contra hkv
      have : k ∈ 𝒠.filter (fun k : Fin m => v₁ k ≠ v₂ k) :=
        𝒜.mpr ⟨𝒣 _, hkv⟩
      rw [hemp] at this; exact 𝓍 k this
    let s_fin := (𝒠.filter (fun k : Fin m => v₁ k ≠ v₂ k)).min' hdiff_ex
    set s₀ := s_fin.val
    have hs₀ : s₀ < m := s_fin.isLt
    have hne_s : v₁ s_fin ≠ v₂ s_fin := (𝒜.mp (𝕮 _ hdiff_ex)).2
    set u := 𝒨 v₁
    set u' := 𝒨 v₂
    set b := u.take s₀
    have hb_len : b.length = s₀ := by rw [𝒭, 𝒰]; omega
    have hbu : b <+: u := 𝔗 s₀ u
    have htake_eq : u.take s₀ = u'.take s₀ := by
      apply 𝔙
      · simp [u, u']
      · intro i hi1 hi2
        have hlt : i < s₀ := by rw [𝒭, 𝒰] at hi1; omega
        simp only [u, u', Ķ, 𝔹]
        by_contra hneq
        have hmem : (⟨i, by omega⟩ : Fin m) ∈ 𝒠.filter (fun k : Fin m => v₁ k ≠ v₂ k) :=
          𝒜.mpr ⟨𝒣 _, hneq⟩
        have hle := 𝕱 _ _ hmem
        exact absurd hle (not_le_of_gt (show (⟨i, by omega⟩ : Fin m) < s_fin from hlt))
    have hbu' : b <+: u' := by rw [show b = u'.take s₀ from htake_eq]; exact 𝔗 s₀ u'
    have hdiff_u : u[s₀]'(by rw [𝒰]; omega) ≠ u'[s₀]'(by rw [𝒰]; omega) := by
      simpa [u, u', s₀] using hne_s
    -- Apply extend_tree_embedding with trivial EdgeOk := fun _ _ => True!
    have hstep_triv : ∀ (E : Finset (List (Fin n) × List (Fin n))) (v : List (Fin n)),
        E.card < 𝒧 P → v.length < 2 * m + 1 →
        ∃ k : Fin n, (∀ e ∈ E, True) ∧ (∀ e ∈ E, e.2 ≠ v ++ [k]) := by
      intro E v hE _
      let Bad := 𝒠.filter (fun k : Fin n => ∃ e ∈ E, e.2 = v ++ [k])
      have hinj_snoc : 𝓗 (fun k : Fin n => v ++ [k]) := by
        intro k₁ k₂ heq; exact (List.cons.inj (𝕐 heq)).1
      have hBad_le : Bad.card ≤ E.card := by
        have hsub : Bad.image (fun k => v ++ [k]) ⊆ E.image Prod.snd := by
          intro l hl
          rcases 𝒡.mp hl with ⟨k, hk, rfl⟩
          rcases (𝒜.mp hk).2 with ⟨e, heE, he2⟩
          exact 𝒡.mpr ⟨e, heE, he2⟩
        calc Bad.card = (Bad.image (fun k => v ++ [k])).card :=
              (𝒸 _ hinj_snoc).symm
          _ ≤ (E.image Prod.snd).card := 𝒤 hsub
          _ ≤ E.card := 𝔃
      have hne_c : ((𝒠 : Finset (Fin n)) \ Bad).Nonempty := by
        rw [𝓇]; intro hemp
        have hle := 𝒤 (𝓂.mp hemp)
        simp only [𝓴, 𝒵] at hle; omega
      rcases hne_c with ⟨k, hk⟩
      refine ⟨k, fun _ _ => trivial, fun e heE he2 => (𝒞.mp hk).2
        (𝒜.mpr ⟨𝒣 _, e, heE, he2⟩)⟩
    rcases extend_tree_embedding hcard htree hfits hx₀ hx₁ q_path hqlen hm hs₀ hb_len
      𝒰 𝒰 hbu hbu' hdiff_u (fun _ _ => True) (fun _ _ _ => trivial) hstep_triv with
      ⟨ψ, hψ_w, hψ_t, hψ_t', hψ_inj, hmin_w, hψ_len, hψ_len_le, hψ_par, _, _, _⟩
    set idxW := if Even s₀ then m else m + 1
    set w := q_path.1.getVert idxW
    change ∀ x : P, (ψ x).length = s₀ + (hasseGraph P).dist w x at hψ_len
    change isMin w ↔ Even (m + s₀) at hmin_w
    change ∀ x : P, (ψ x).length ≤ 2 * m + 1 at hψ_len_le
    change ∀ x : P, x ≠ w → ∃ k, ψ x = ψ (parentP htree w x) ++ [k] at hψ_par
    change ψ (q_path.1.getVert (idxW - (m - s₀))) = u at hψ_t
    change ψ (q_path.1.getVert (idxW + (m - s₀))) = u' at hψ_t'
    have hpar_ψ : ∀ x : P, isMin x ↔ Even (m + (ψ x).length) := by
      intro x
      have h1 := dist_even_iff hcard htree hfits w x
      rw [hψ_len x, ← add_assoc, 𝕺, ← h1, ← hmin_w]
      by_cases hw : isMin w <;> simp [hw]
    have hψ_F : ∀ x : P, φ (ψ x) ∈ F := fun x => by
      have hm_x := hφ_mem (ψ x) (hψ_len_le x)
      by_cases h : Even (m + (ψ x).length)
      · exact hL'F (hm_x.1 h)
      · exact hR'F (hm_x.2 h)
    let f : P ↪ ↥F :=
      ⟨fun x => ⟨φ (ψ x), hψ_F x⟩, fun x y hxy =>
        hψ_inj (hφ_inj (ψ x) (ψ y) (hψ_len_le x) (hψ_len_le y) (congrArg Subtype.val hxy))⟩
    have hf_mono : Monotone (fun x => (f x).val) := by
      intro x y hxy
      rcases (le_iff_eq_or_hasseAdj hfits x y).mp hxy with rfl | ⟨hmin_x, hmax_y, hadj⟩
      · exact 𝓀 _
      · have hev_x : Even (m + (ψ x).length) := (hpar_ψ x).mp hmin_x
        have hnev_y : ¬ Even (m + (ψ y).length) := by
          rw [← hpar_ψ y]; exact (isMax_iff_not_isMin hcard htree hfits y).mp hmax_y
        change φ (ψ x) ⊆ φ (ψ y)
        rw [hφ_ind (ψ x) (ψ y) (hψ_len_le x) (hψ_len_le y) hev_x hnev_y]
        rcases (adj_iff_parentP_or hcard htree hfits w x y).mp hadj with ⟨hyw, hpar⟩ | ⟨hxw, hpar⟩
        · rcases hψ_par y hyw with ⟨k, hk⟩; exact Or.inl ⟨k, by rw [← hpar]; exact hk⟩
        · rcases hψ_par x hxw with ⟨k, hk⟩; exact Or.inr ⟨k, by rw [← hpar]; exact hk⟩
    have hf_ref : ∀ x y : P, (f x).val ⊆ (f y).val → x ≤ y := by
      intro x y hsub
      by_cases hxy : x = y
      · exact le_of_eq hxy
      · have hne_val : φ (ψ x) ≠ φ (ψ y) := fun h => hxy (f.injective (Subtype.ext h))
        have hlt_card : (φ (ψ x)).card < (φ (ψ y)).card := 𝔋 (ssubset_iff_subset_ne.mpr ⟨hsub, hne_val⟩)
        have hmin_x : isMin x := by
          by_contra hnx
          have hcx := hR'_card _ ((hφ_mem (ψ x) (hψ_len_le x)).2 (by rwa [← hpar_ψ x]))
          by_cases hy : isMin y
          · have hcy := hL'_card _ ((hφ_mem (ψ y) (hψ_len_le y)).1 ((hpar_ψ y).mp hy)); omega
          · have hcy := hR'_card _ ((hφ_mem (ψ y) (hψ_len_le y)).2 (by rwa [← hpar_ψ y])); omega
        have hmax_y : isMax y := by
          rw [isMax_iff_not_isMin hcard htree hfits]; intro hy
          have hcx := hL'_card _ ((hφ_mem (ψ x) (hψ_len_le x)).1 ((hpar_ψ x).mp hmin_x))
          have hcy := hL'_card _ ((hφ_mem (ψ y) (hψ_len_le y)).1 ((hpar_ψ y).mp hy)); omega
        have hev_x : Even (m + (ψ x).length) := (hpar_ψ x).mp hmin_x
        have hnev_y : ¬ Even (m + (ψ y).length) := by
          rw [← hpar_ψ y]; exact (isMax_iff_not_isMin hcard htree hfits y).mp hmax_y
        have hedge := (hφ_ind (ψ x) (ψ y) (hψ_len_le x) (hψ_len_le y) hev_x hnev_y).mp hsub
        rw [le_iff_eq_or_hasseAdj hfits]; right
        refine ⟨hmin_x, hmax_y, (adj_iff_parentP_or hcard htree hfits w x y).mpr ?_⟩
        rcases hedge with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hyw : y ≠ w := by
            intro h; subst h; have h1 := congrArg 𝓯 hk
            rw [hψ_len w, 𝓩, 𝓫, hψ_len x, SimpleGraph.dist_self] at h1; omega
          rcases hψ_par y hyw with ⟨k', hk'⟩
          have hpar_eq : ψ (parentP htree w y) = ψ x := by
            have h1 := hk'.symm.trans hk
            have hlen := congrArg 𝓯 h1; simp at hlen
            exact (𝔞 h1 hlen).1
          exact Or.inl ⟨hyw, hψ_inj hpar_eq⟩
        · have hxw : x ≠ w := by
            intro h; subst h; have h1 := congrArg 𝓯 hk
            rw [hψ_len w, 𝓩, 𝓫, hψ_len y, SimpleGraph.dist_self] at h1; omega
          rcases hψ_par x hxw with ⟨k', hk'⟩
          have hpar_eq : ψ (parentP htree w x) = ψ y := by
            have h1 := hk'.symm.trans hk
            have hlen := congrArg 𝓯 h1; simp at hlen
            exact (𝔞 h1 hlen).1
          exact Or.inr ⟨hxw, hψ_inj hpar_eq⟩
    have hinj_c := hrain f hf_mono (fun _ => hf_ref)
    set t := q_path.1.getVert (idxW - (m - s₀))
    set t' := q_path.1.getVert (idxW + (m - s₀))
    have hft : f t = ⟨φ u, hleaf_F v₁⟩ := Subtype.ext (by change φ (ψ t) = φ u; rw [hψ_t])
    have hft' : f t' = ⟨φ u', hleaf_F v₂⟩ := Subtype.ext (by change φ (ψ t') = φ u'; rw [hψ_t'])
    have htt' : t = t' := hinj_c (by change c (f t) = c (f t'); rw [hft, hft']; exact hceq)
    have huu' : u = u' := by rw [← hψ_t, htt', hψ_t']
    exact hne (𝔎 huu')
  have hnat : n ^ m ≤ q := by
    have h1 := 𝖋 _ hc_inj
    simpa [𝖌, 𝒵] using h1
  exact_mod_cast hnat

end CaseII

/-! ### Final Assembly: Combining Modules 1–7 -/

section FinalAssembly

set_option maxHeartbeats 1200000 in
private lemma case_mMax_le_mMin {P : Type} [Fintype P] [PartialOrder P]
    (hcard : 3 ≤ 𝒧 P) (htree : (hasseGraph P).IsTree) (hfits : FitsInLayers P 2)
    (hm_pos : 1 ≤ mMin P) (ε : ℝ) (hε : 0 < ε) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ 0 < N ∧
      ∀ n ≥ N, ∀ F : Finset (Finset (Fin n)),
        (1 + ε) * (𝒝 n (n / 2) : ℝ) ≤ (F.card : ℝ) →
        ∀ (q : ℕ) (c : ↥F → Fin q), IsRainbowColoring P F true c →
          δ * (n : ℝ) ^ mMin P ≤ (q : ℝ) := by
  classical
  set m := mMin P
  set ε' := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  set K := 18 * m + 50
  set t := 8 * m + 20
  set k₁ := 18 * m + 51
  set c₁ := ε' ^ 2 / (128 * (K : ℝ) * ((K + 1 : ℕ) : ℝ) * (5 : ℝ) ^ K * (K.factorial : ℝ))
  set δ₁ := c₁ / (8 * (K : ℝ) * (2 : ℝ) ^ ((2 * m + 1) * K))
  set c₂ := ε' / (24 * ((K + 1 : ℕ) : ℝ))
  set δ := min (1 : ℝ) ((δ₁ / 2) ^ m / (doubleFactOdd m : ℝ))
  have hc₁_pos : 0 < c₁ := by positivity
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hc₂_pos : 0 < c₂ := by positivity
  have hδ_pos : 0 < δ := by
    have : 0 < (doubleFactOdd m : ℝ) := by exact_mod_cast doubleFactOdd_pos m
    exact lt_min zero_lt_one (by positivity)
  rcases card_central_window_ge hε' with ⟨N₁, hN₁_16, hwin⟩
  -- Pick a single explicit threshold N large enough for ALL polynomial inequalities!
  let A_big : ℝ := max (16 / ε')
    (max (𝒧 P * (K + 1) + 2 : ℝ)
      (max (((2 * m + 2) * K + 2 : ℝ) * 4 / c₁)
        (max (16 * (4096 : ℝ) ^ (2 * m + 5) / c₂)
          (max (16 * (4096 : ℝ) ^ (2 * m + 5))
            (max ((16 * (t : ℝ)) * ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ)) / c₂)
              ((16 * (t : ℝ)) * ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ))))))))
  let M_base : ℕ := max (max N₁ (max (𝒧 P + 1) (24 * k₁ + 100)))
    (max (𝓪 (A_big / δ₁) + 10) (𝓪 (A_big + 100)))
  let N : ℕ := max 10000 (M_base ^ 4 + 100)
  have hN_pos : 0 < N := by omega
  refine ⟨δ, N, hδ_pos, hN_pos, ?_⟩
  intro n hn F hFcard q c hrain
  have hM_le_n : M_base ≤ n := by
    have : M_base ≤ M_base ^ 4 := by
      cases hM : M_base with
      | zero => simp
      | succ k =>
        have h1 : 1 ≤ k + 1 := 𝕷 k
        calc k + 1 = (k + 1) * 1 * 1 * 1 := by ring
          _ ≤ (k + 1) * (k + 1) * (k + 1) * (k + 1) := by gcongr
          _ = (k + 1) ^ 4 := by ring
    omega
  have hn_N1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hM_le_n
  have hn_P : 𝒧 P < n := by
    have : 𝒧 P + 1 ≤ M_base := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
    omega
  have hn_k1_base : 24 * k₁ + 100 ≤ M_base := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hn_10000 : 10000 ≤ n := (le_max_left _ _).trans hn
  -- Pure algebra: M_base ^ 4 ≤ n gives w n ≤ n / M_base and (w n : ℝ) ≤ (n : ℝ) / M_base
  have hM4_le : M_base ^ 4 ≤ n := by omega
  have hM_ge10 : 10 ≤ M_base := by omega
  have hw_div_n : (M_base : ℝ) * (w n : ℝ) ≤ (n : ℝ) := by
    have hnat4 : (M_base * w n) ^ 4 ≤ n ^ 4 := by
      calc (M_base * w n) ^ 4 = M_base ^ 4 * (w n) ^ 4 := by ring
        _ ≤ n * n ^ 3 := 𝔨 hM4_le (w_pow4_le n)
        _ = n ^ 4 := by ring
    have hnat : M_base * w n ≤ n := by
      by_contra hgt; push Not at hgt
      have := Nat.pow_lt_pow_left hgt (by omega : 4 ≠ 0)
      omega
    exact_mod_cast hnat
  have hM_ge_A : A_big < (M_base : ℝ) := by
    have h1 : 𝓪 (A_big + 100) ≤ M_base := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : A_big + 100 ≤ (𝓪 (A_big + 100) : ℝ) := 𝔧 _
    have h3 : (𝓪 (A_big + 100) : ℝ) ≤ (M_base : ℝ) := by exact_mod_cast h1
    linarith
  have hA_ge_16ε : 16 / ε' ≤ A_big := le_max_left _ _
  have hA_ge_P : (𝒧 P * (K + 1) + 2 : ℝ) ≤ A_big :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hA_ge_c1 : ((2 * m + 2) * K + 2 : ℝ) * 4 / c₁ ≤ A_big :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hA_ge_b1 : 16 * (4096 : ℝ) ^ (2 * m + 5) / c₂ ≤ A_big :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hA_ge_b2 : 16 * (4096 : ℝ) ^ (2 * m + 5) ≤ A_big :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hA_ge_b3 : (16 * (t : ℝ)) * ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ)) / c₂ ≤ A_big :=
    (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hA_ge_b4 : (16 * (t : ℝ)) * ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ)) ≤ A_big :=
    (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hw_le_n24 : 24 * w n ≤ n := by
    have hM24 : (24 : ℝ) ≤ (M_base : ℝ) := by exact_mod_cast (show 24 ≤ M_base by omega)
    have hR : 24 * (w n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast hR
  have hw_ge1 : 1 ≤ w n := by
    rw [w, 𝕃]
    have : 1 ≤ 𝒾 n := 𝕃.mpr (by omega)
    nlinarith
  have hw_small : (2 * (w n : ℝ)) / (n : ℝ) < ε' / 8 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 8)]
    have h16 : 16 / ε' < (M_base : ℝ) := lt_of_le_of_lt hA_ge_16ε hM_ge_A
    have h16' : 16 < ε' * (M_base : ℝ) := by
      have := (div_lt_iff₀ hε').mp h16; linarith
    have hw_pos : (0 : ℝ) < (w n : ℝ) := by exact_mod_cast hw_ge1
    nlinarith
  -- Shrink F to F₁ of exact size Nat.ceil ((1 + ε') * choose n (n/2)) ≤ 2 * choose n (n/2)
  let M_target := 𝓪 ((1 + ε') * (𝒝 n (n / 2) : ℝ))
  have hM_le_F : M_target ≤ F.card := by
    apply Nat.ceil_le.mpr
    have h1 : (1 + ε') * (𝒝 n (n / 2) : ℝ) ≤ (1 + ε) * (𝒝 n (n / 2) : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact h1.trans hFcard
  rcases 𝔆 hM_le_F with ⟨F₁, hF₁F, hF₁_card⟩
  have hF₁_lb : (1 + ε') * (𝒝 n (n / 2) : ℝ) ≤ (F₁.card : ℝ) := by
    rw [hF₁_card]; exact 𝔧 _
  have hF₁_ub : (F₁.card : ℝ) ≤ 2 * (𝒝 n (n / 2) : ℝ) := by
    have hch2 : 2 ≤ 𝒝 n (n / 2) := by
      have h1 := 𝔭 1 n
      rw [𝔈] at h1; omega
    have hch2R : (2 : ℝ) ≤ (𝒝 n (n / 2) : ℝ) := by exact_mod_cast hch2
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ (1 + ε') * (𝒝 n (n / 2)          : ℝ) by positivity)
    rw [hF₁_card]; nlinarith
  -- Central window F₀ ⊆ F₁ ⊆ F
  let F₀ := F₁.filter (fun S => 𝓔 ((S.card : ℤ) - (n / 2 : ℤ)) ≤ w n)
  have hF₀F₁ : F₀ ⊆ F₁ := 𝓏 _ F₁
  have hF₀F : F₀ ⊆ F := hF₀F₁.trans hF₁F
  have hF₀_lb : (1 + ε' / 2) * (𝒝 n (n / 2) : ℝ) ≤ (F₀.card : ℝ) := hwin n hn_N1 F₁ hF₁_lb
  have hF₀_ub : (F₀.card : ℝ) ≤ 2 * (𝒝 n (n / 2) : ℝ) :=
    (by exact_mod_cast 𝒤 hF₀F₁ : (F₀.card : ℝ) ≤ (F₁.card : ℝ)).trans hF₁_ub
  have hF₀_win : ∀ S ∈ F₀, 𝓔 ((S.card : ℤ) - (n / 2 : ℤ)) ≤ w n :=
    fun S hS => (𝒜.mp hS).2
  -- LYM min-chain partition D ⊆ F₀
  let D := F₀.filter (fun S => 1 + ε' / 4 ≤ lamUp F₀ S)
  have hDF₀ : D ⊆ F₀ := 𝓏 _ F₀
  have hD_card : (ε' / 4) * (𝒝 n (n / 2) : ℝ) ≤ (D.card : ℝ) :=
    lym_min_chain_lower_bound hε' hF₀_lb
  -- Pick minimal x₀, x₁ at distance 2m and unique path q_path
  rcases exists_min_pair_dist_eq hcard htree hfits with ⟨x₀, x₁, hx₀, hx₁, hdist_x⟩
  let q_path : (hasseGraph P).Path x₀ x₁ := treePath htree x₀ x₁
  have hqlen : q_path.1.length = 2 * m := by
    rw [tree_path_length_eq_dist htree q_path]; exact hdist_x
  -- Jump classification into Case I or Case II
  have hclass := jump_classification (m := m) hε' hw_small (by omega) hF₀_win hDF₀
    (fun S hS => (𝒜.mp hS).2) hD_card
  rcases hclass with ⟨j, hj_mem, hDj_card⟩ | ⟨Dplus, hDpD, hDp_card, hDp_deg⟩
  · -- Case I
    have hj1 : 1 ≤ j := (𝒢.mp hj_mem).1
    have hjK : j ≤ K := (𝒢.mp hj_mem).2
    have hn_r : (𝒧 P * (K + 1) + 2 : ℝ) ≤ δ₁ * (n : ℝ) ∧
        ((2 * m + 2) * K + 2 : ℝ) ≤ c₁ * (n : ℝ) / 4 := by
      have hM_δ : A_big / δ₁ < (M_base : ℝ) := by
        have h1 : 𝓪 (A_big / δ₁) + 10 ≤ M_base := (le_max_left _ _).trans (le_max_right _ _)
        have h2 : A_big / δ₁ ≤ (𝓪 (A_big / δ₁) : ℝ) := 𝔧 _
        have h3 : (𝓪 (A_big / δ₁) : ℝ) + 10 ≤ (M_base : ℝ) := by exact_mod_cast h1
        linarith
      have hMnR : (M_base : ℝ) ≤ (n : ℝ) := by exact_mod_cast hM_le_n
      constructor
      · have : A_big < δ₁ * (M_base : ℝ) := by
          have := (div_lt_iff₀ hδ₁_pos).mp hM_δ; linarith
        nlinarith
      · have h1 : ((2 * m + 2) * K + 2 : ℝ) * 4 / c₁ < (n : ℝ) :=
          lt_of_le_of_lt hA_ge_c1 (lt_of_lt_of_le hM_ge_A hMnR)
        have h2 := (div_lt_iff₀ hc₁_pos).mp h1
        linarith
    have hI := caseI_bound hcard htree hfits hx₀ hx₁ q_path hqlen hm_pos hε' hj1 hjK
      (by omega) (by omega) hn_r hF₀F ((𝓏 _ D).trans hDF₀) hF₀_ub hF₀_win
      hDj_card (fun S hS => (𝒜.mp hS).2) hrain
    have hδ_le : δ ≤ (δ₁ / 2) ^ m / (doubleFactOdd m : ℝ) := min_le_right _ _
    exact (mul_le_mul_of_nonneg_right hδ_le (by positivity)).trans hI
  · -- Case II
    have hMnR : (M_base : ℝ) ≤ (n : ℝ) := by exact_mod_cast hM_le_n
    have hw_le_n : (w n : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show w n ≤ n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hwn2_le : ((w n : ℝ) ^ 2) ≤ (n : ℝ) ^ 2 / (M_base : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (M_base : ℝ) ^ 2)]
      have hsq := pow_le_pow_left₀ (by positivity) hw_div_n 2
      have : ((M_base : ℝ) * (w n : ℝ)) ^ 2 = ((w n : ℝ) ^ 2) * (M_base : ℝ) ^ 2 := by ring
      linarith
    have hM_pos : (0 : ℝ) < (M_base : ℝ) := by positivity
    have hM_ge1R : (1 : ℝ) ≤ (M_base : ℝ) := by exact_mod_cast (show 1 ≤ M_base by omega)
    have hn_ge1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hn_big : (16 * (4096 : ℝ) ^ (2 * m + 5)) * (n : ℝ) * ((w n : ℝ) ^ 2) < c₂ * (n : ℝ) ^ 4 ∧
        (16 * (4096 : ℝ) ^ (2 * m + 5)) < (n : ℝ) ^ 3 ∧
        (16 * (t : ℝ)) * (n : ℝ) ^ (18 * m + 41) * (n : ℝ) * ((w n : ℝ) ^ 2) *
          ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ)) < c₂ * (n : ℝ) ^ k₁ ∧
        (16 * (t : ℝ)) * (n : ℝ) ^ (18 * m + 41) * (n : ℝ) *
          ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ)) < (n : ℝ) ^ k₁ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : 16 * (4096 : ℝ) ^ (2 * m + 5) < c₂ * (M_base : ℝ) := by
          have := lt_of_le_of_lt hA_ge_b1 hM_ge_A
          have := (div_lt_iff₀ hc₂_pos).mp this; linarith
        have hM_le_M2 : (M_base : ℝ) ≤ (M_base : ℝ) ^ 2 := by nlinarith
        have hwn2' : (n : ℝ) * ((w n : ℝ) ^ 2) ≤ (n : ℝ) ^ 3 / (M_base : ℝ) := by
          have h1' : (n : ℝ) ^ 2 / (M_base : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / (M_base : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hM_pos hM_le_M2
          have h2' := mul_le_mul_of_nonneg_left (hwn2_le.trans h1') (le_of_lt hn_pos)
          simpa [mul_div_assoc, pow_succ, pow_two, mul_assoc] using h2'
        calc (16 * (4096 : ℝ) ^ (2 * m + 5)) * (n : ℝ) * ((w n : ℝ) ^ 2)
            = (16 * (4096 : ℝ) ^ (2 * m + 5)) * ((n : ℝ) * ((w n : ℝ) ^ 2)) := by ring
          _ ≤ (16 * (4096 : ℝ) ^ (2 * m + 5)) * ((n : ℝ) ^ 3 / (M_base : ℝ)) :=
              mul_le_mul_of_nonneg_left hwn2' (by positivity)
          _ < (c₂ * (M_base : ℝ)) * ((n : ℝ) ^ 3 / (M_base : ℝ)) :=
              mul_lt_mul_of_pos_right h1 (by positivity)
          _ = c₂ * (n : ℝ) ^ 3 := by field_simp
          _ ≤ c₂ * (n : ℝ) ^ 4 := by
              have : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by omega)
              nlinarith
      · have h1 : 16 * (4096 : ℝ) ^ (2 * m + 5) < (n : ℝ) :=
          lt_of_le_of_lt hA_ge_b2 (lt_of_lt_of_le hM_ge_A hMnR)
        have h2 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
          simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ (n : ℝ) by linarith) (show 1 ≤ 3 by omega)
        linarith
      · have h1 : (16 * (t : ℝ)) * ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ)) < c₂ * (n : ℝ) := by
          have := lt_of_le_of_lt hA_ge_b3 (lt_of_lt_of_le hM_ge_A hMnR)
          have := (div_lt_iff₀ hc₂_pos).mp this; linarith
        have hpow_eq : (n : ℝ) ^ (18 * m + 41) * (n : ℝ) * ((w n : ℝ) ^ 2) ≤ (n : ℝ) ^ (18 * m + 44) := by
          have hw2 : (w n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hw_le_n 2
          calc (n : ℝ) ^ (18 * m + 41) * (n : ℝ) * ((w n : ℝ) ^ 2)
              ≤ (n : ℝ) ^ (18 * m + 41) * (n : ℝ) * (n : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left hw2 (by positivity)
            _ = (n : ℝ) ^ (18 * m + 44) := by
                rw [← pow_succ, ← pow_add]
        have hpow_le : (n : ℝ) ^ (18 * m + 45) ≤ (n : ℝ) ^ k₁ :=
          pow_le_pow_right₀ (by linarith) (by omega)
        calc (16 * (t : ℝ)) * (n : ℝ) ^ (18 * m + 41) * (n : ℝ) * ((w n : ℝ) ^ 2) *
              ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ))
            = ((16 * (t : ℝ)) * ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ))) *
              ((n : ℝ) ^ (18 * m + 41) * (n : ℝ) * ((w n : ℝ) ^ 2)) := by ring
          _ ≤ ((16 * (t : ℝ)) * ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ))) * (n : ℝ) ^ (18 * m + 44) :=
              mul_le_mul_of_nonneg_left hpow_eq (by positivity)
          _ < (c₂ * (n : ℝ)) * (n : ℝ) ^ (18 * m + 44) :=
              mul_lt_mul_of_pos_right h1 (by positivity)
          _ = c₂ * (n : ℝ) ^ (18 * m + 45) := by
              rw [mul_assoc, ← pow_succ']
          _ ≤ c₂ * (n : ℝ) ^ k₁ := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hc₂_pos)
      · have h1 : (16 * (t : ℝ)) * ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ)) < (n : ℝ) :=
          lt_of_le_of_lt hA_ge_b4 (lt_of_lt_of_le hM_ge_A hMnR)
        have hpow_le : (n : ℝ) ^ (18 * m + 43) ≤ (n : ℝ) ^ k₁ :=
          pow_le_pow_right₀ (by linarith) (by omega)
        calc (16 * (t : ℝ)) * (n : ℝ) ^ (18 * m + 41) * (n : ℝ) * ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ))
            = ((16 * (t : ℝ)) * ((5 : ℝ) ^ k₁ * (k₁.factorial : ℝ))) * ((n : ℝ) ^ (18 * m + 41) * (n : ℝ)) := by ring
          _ < (n : ℝ) * ((n : ℝ) ^ (18 * m + 41) * (n : ℝ)) :=
              mul_lt_mul_of_pos_right h1 (by positivity)
          _ = (n : ℝ) ^ (18 * m + 43) := by
              rw [← pow_succ, ← pow_succ']
          _ ≤ (n : ℝ) ^ k₁ := hpow_le
    have hII := caseII_bound hcard htree hfits hx₀ hx₁ q_path hqlen hm_pos hε'
      hn_P (by omega) hw_ge1 (by omega) (by omega) (by omega) hn_big
      hF₀F (hDpD.trans hDF₀) hF₀_win hDp_card hDp_deg hrain
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    calc δ * (n : ℝ) ^ m ≤ 1 * (n : ℝ) ^ m := mul_le_mul_of_nonneg_right hδ_le1 (by positivity)
      _ = (n : ℝ) ^ m := one_mul _
      _ ≤ (q : ℝ) := hII

private theorem solve_H1 : OMA.R_arxiv_2608_30354_R1.H1 := by
  intro P _ _ a hcard ha1 _ htree hfits _ hwme ε hε
  have ha_le : a ≤ halfDiam P := exponent_le_halfDiam hcard htree hfits hwme
  have hm_pos : 1 ≤ halfDiam P := le_trans ha1 ha_le
  by_cases hdir : mMax P ≤ mMin P
  · have hhd : halfDiam P = mMin P := max_eq_left hdir
    rw [hhd] at ha_le hm_pos
    rcases case_mMax_le_mMin hcard htree hfits hm_pos ε hε with ⟨δ, N, hδ, hN, hbound⟩
    refine ⟨δ, N, hδ, hN, ?_⟩
    intro n hn F hF q c hrain
    have hF' : (1 + ε) * (𝒝 n (n / 2) : ℝ) ≤ (F.card : ℝ) := by linarith
    have hq := hbound n hn F hF' q c hrain
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hpow : (n : ℝ) ^ a ≤ (n : ℝ) ^ mMin P := pow_le_pow_right₀ hn1 ha_le
    exact (mul_le_mul_of_nonneg_left hpow (le_of_lt hδ)).trans hq
  · -- Pass to OrderDual P!
    have hlt : mMin P < mMax P := by omega
    have hhd : halfDiam P = mMax P := max_eq_right (le_of_lt hlt)
    have hm_dual : mMin Pᵒᵈ = mMax P := by
      unfold mMin mMax; rw [dual_dMin_eq_dMax]
    have hcard_d : 3 ≤ 𝒧 Pᵒᵈ := by simpa using hcard
    have htree_d : (hasseGraph Pᵒᵈ).IsTree :=
      (dual_hasseGraph_iso P).isTree_iff.mp htree
    have hfits_d : FitsInLayers Pᵒᵈ 2 := dual_fitsInLayers P hfits
    have hm_pos_d : 1 ≤ mMin Pᵒᵈ := by omega
    rcases case_mMax_le_mMin (P := Pᵒᵈ) hcard_d htree_d hfits_d hm_pos_d ε hε with
      ⟨δ, N, hδ, hN, hbound⟩
    refine ⟨δ, N, hδ, hN, ?_⟩
    intro n hn F hF q c hrain
    let Fc := F.image (fun S : Finset (Fin n) => 𝒠 \ S)
    have hFc_card : Fc.card = F.card := by
      refine 𝒸 F fun S₁ S₂ heq => ?_
      have h1 : 𝒠 \ (𝒠 \ S₁) = 𝒠 \ (𝒠 \ S₂) :=
        congrArg (fun S => 𝒠 \ S) heq
      have hinv : ∀ S : Finset (Fin n), 𝒠 \ (𝒠 \ S) = S := fun S => by
        ext x; simp
      simpa [hinv] using h1
    have hFc_lb : (1 + ε) * (𝒝 n (n / 2) : ℝ) ≤ (Fc.card : ℝ) := by
      rw [hFc_card]; linarith
    rcases rainbow_compl_dual hrain with ⟨c', hrain'⟩
    have hq := hbound n hn Fc hFc_lb q c' hrain'
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hpow : (n : ℝ) ^ a ≤ (n : ℝ) ^ mMin Pᵒᵈ := pow_le_pow_right₀ hn1 (by omega)
    exact (mul_le_mul_of_nonneg_left hpow (le_of_lt hδ)).trans hq

end FinalAssembly

end Arxiv260830354H1

theorem OMA.solution : OMA.R_arxiv_2608_30354_R1.H1 :=
  Arxiv260830354H1.solve_H1


