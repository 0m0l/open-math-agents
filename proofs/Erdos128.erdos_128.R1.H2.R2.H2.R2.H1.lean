import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
open Finset renaming mem_filter → 𝒜,univ → 𝒞,range → 𝒢,mem_range → 𝒥,mem_univ → 𝒦,sum_congr → 𝒬,card_le_card → 𝒯,card_union_of_disjoint → 𝒰,mem_powersetCard → 𝒱,sum_const → 𝒲,card_univ → 𝒳,filter_subset → 𝒴,mem_image → 𝒸,card_range → 𝒻,mul_sum → 𝒽,sum_le_sum → 𝒾,card_filter → 𝓀,disjoint_left → 𝓁,filter_eq_empty_iff → 𝓂,card_bij → 𝓃,sum_add_distrib → 𝓅,ssubset_iff_subset_ne → 𝓆,card_insert_of_notMem → 𝓇,card_image_of_injOn → 𝓈,sum_comm → 𝓋,subset_univ → 𝓌,card_erase_of_mem → 𝓍,exists_subset_card_eq → 𝓏,mem_erase → 𝓐,notMem_empty → 𝓔,insert_erase → 𝓖,card_eq_zero → 𝓗,eq_of_subset_of_card_le → 𝓘,sum_eq_zero → 𝓙,sum_sub_distrib → 𝓚,orderIsoOfFin → 𝓛,card_eq_three → 𝓜,mem_union → 𝓠,mem_insert → 𝓨,mem_sdiff → 𝓬,insert_subset → 𝓭,sum_lt_sum_of_nonempty → 𝓮,nonempty_iff_ne_empty → 𝓯,erase_subset_erase → 𝓰,not_subset → 𝓱,card_powersetCard → 𝓲,sum_range_succ → 𝓵,ext_iff → 𝓸,mem_singleton → 𝓹,union_subset → 𝓻,mem_powerset → 𝓼,erase_subset → 𝓽,erase_insert → 𝓾,sum_filter → 𝔃,sum_union → 𝔄,card → 𝔇,card_pos → 𝔈,filter_mem_eq_inter → 𝔉,univ_nonempty_iff → 𝔊,exists_of_ssubset → 𝔍,mem_image_of_mem → 𝔏,exists_max_image → 𝔐,eq_univ_of_card → 𝔔,inter_eq_right → 𝔘,sum_range_add → 𝔛,card_lt_card → 𝔞,card_eq_one → 𝔡,sum_nonneg → 𝔦,range_mono → 𝔧,coe_empty → 𝔩,mem_coe → 𝔪,union_subset_union → 𝔾,union_sdiff_of_subset → 𝕀,sum_range_id → 𝕁,sum_pair → 𝕂,sum_mul → 𝕃,sum_lt_sum → 𝕄,sum_le_sum_of_subset → 𝕆,sum_image → 𝕊,sum_empty → 𝕌,sum_coe_sort → 𝕍,singleton_subset_iff → 𝕎,sdiff_union_of_subset → 𝕏,sdiff_disjoint → 𝕐,nodup_toList → 𝕒,mem_toList → 𝕓,mem_map → 𝕔,length_toList → 𝕕,filter_union → 𝕖,exists_min_image → 𝕗,disjoint_union_left → 𝕘,disjoint_sdiff → 𝕙,coe_singleton → 𝕚,coe_insert → 𝕛,card_singleton → 𝕜,card_sdiff_of_subset → 𝕝,card_sdiff_add_card_eq_card → 𝕞,card_pair → 𝕟,card_map → 𝕠,card_image_of_injective → 𝕡,card_eq_sum_card_fiberwise → 𝕢
open Fintype renaming card → 𝒩,card_fin → 𝓫,sum_equiv → 𝔟,card_pos_iff → 𝔷,card_le_of_injective → 𝔸,card_eq_zero_iff → 𝔹
open Function renaming Injective → 𝔚,iterate_succ_apply' → 𝔵,Bijective → 𝔶
open Int renaming emod_nonneg → 𝒵,natCast_nonneg → 𝒹,emod_eq_of_lt → 𝒿,emod_lt_of_pos → 𝓎,mul_ediv_add_emod → 𝓑,sub_emod → 𝓣,add_emod → 𝓥,emod_emod → 𝓦,add_emod_right → 𝓧,toNat_natCast → 𝓩,mul_emod_left → 𝓪,natCast_emod → 𝓴,mul_ediv_cancel → 𝔂,add_ediv_of_dvd_right → 𝔓,add_ediv_of_dvd_left → 𝔗,dvd_of_emod_eq_zero → 𝔙,ediv_eq_zero_of_lt → 𝔜,ediv_le_ediv → 𝔮,zero_emod → 𝔯,ediv_self → 𝔰
open List renaming sum_cons → 𝓉,map_cons → 𝓊,sum_nil → 𝓒,map_nil → 𝓓,pairwise_mergeSort → 𝕣,pairwise_iff_getElem → 𝕤,mergeSort_perm → 𝕥,getElem_of_mem → 𝕦
open Nat renaming mod_eq_of_lt → 𝒪,add_mod_right → 𝒷,mod_lt → 𝓶,cast_sub → 𝓷,add_mod → 𝓿,not_odd_iff_even → 𝔀,sub_le_sub_left → 𝔁,mod_self → 𝔅,sub_le → 𝔎,le_of_mul_le_mul_left → 𝔑,add_one_mul_choose_eq → 𝔒,find_spec → 𝔖,find → 𝔢,mod_mod → 𝔣,cast_le → 𝔤,not_even_iff_odd → 𝔥,mul_le_mul_left → 𝔨,find_min → 𝔱,cast_lt → 𝔳
open Set renaming ncard_eq_toFinset_card' → 𝒶,ncard_coe_finset → 𝓢,mem_toFinset → 𝓳,mem_singleton_iff → 𝓺,InjOn → 𝔭


-- Proof of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H1 (5n/14 <= delta(G) <= 3n/8)
-- Reuses the verified elementary all-finite-n proofs of:
--   * 3-colorability for 14 * delta(G) >= 5 * n (`Erdos128R2H1.colorable_three_of_fourteen_fifths`,
--     @iskamag, Erdos128.erdos_128.R2.H1)
--   * Chen-Jin-Koh + universal Andrasfai sparse-half elimination (`R2.not_colorable_three_of_gt_third`,
--     @iskamag, Erdos128.erdos_128.R2, excerpted as in @DevinWatson's R1.H2.R1.H2.R1.H2)


-- Step Erdos128.erdos_128.R1.H2.R1.H2.R1.H2: Norin-Yepremyan upper-middle range (5n/14 <= delta <= 3n/8, alpha < 2n/5)
-- Credit: @DevinWatson (inlining verified R2 + R2.H1.R1 + R2.H1.R1.H1 + R2.H1.R1.H2 proofs)

namespace R2

open Finset SimpleGraph

lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, 𝒶                          ]
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← 𝕍                   S (fun u => #(S.filter (G.Adj u)))]
  apply 𝒬                rfl
  intro u _
  rw [SimpleGraph.degree, ← 𝕠               (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [𝕔             , SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, 𝒜                ]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

lemma sum_adj_union_indep {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I S : Finset V}
    (hdisj : Disjoint I S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    ∑ u ∈ I ∪ S, #((I ∪ S).filter (G.Adj u)) =
      2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  rw [𝔄                hdisj]
  have hfilter : ∀ u, #((I ∪ S).filter (G.Adj u)) = #(I.filter (G.Adj u)) + #(S.filter (G.Adj u)) := by
    intro u
    rw [𝕖                  , 𝒰                            
      (hdisj.mono (𝒴                    _ _) (𝒴                    _ _))]
  simp_rw [hfilter, 𝓅                     ]
  have hII : ∑ u ∈ I, #(I.filter (G.Adj u)) = 0 := by
    apply 𝓙                 
    intro u hu
    rw [𝓗                  , 𝓂                         ]
    intro v hv
    exact hI u hu v hv
  have hIS : ∑ u ∈ I, #(S.filter (G.Adj u)) = ∑ w ∈ S, #(I.filter (G.Adj w)) := by
    simp_rw [𝓀                 ]
    rw [𝓋              ]
    apply 𝒬                rfl
    intro w _
    apply 𝒬                rfl
    intro u _
    simp [G.adj_comm]
  omega

lemma card_powersetCard_mem {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {w : V} (hw : w ∈ R) (hr : 1 ≤ r) :
    #((R.powersetCard r).filter (w ∈ ·)) = (#R - 1).choose (r - 1) := by
  have hbij : #((R.powersetCard r).filter (w ∈ ·)) = #((R.erase w).powersetCard (r - 1)) := by
    refine 𝓃               (fun S _ => S.erase w) ?_ ?_ ?_
    · intro S hS
      simp only [𝒜                , 𝒱                      ] at hS ⊢
      exact ⟨𝓰                         w hS.1.1, by rw [𝓍                        hS.2, hS.1.2]⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [𝒜                ] at hS₁ hS₂
      rw [← 𝓖                   hS₁.2, ← 𝓖                   hS₂.2, heq]
    · intro T hT
      simp only [𝒱                      ] at hT
      have hwT : w ∉ T := fun h => (𝓐.mp                (hT.1 h)).1 rfl
      refine ⟨insert w T, ?_, 𝓾                   hwT⟩
      simp only [𝒜                , 𝒱                      , 𝓨                , true_or, and_true]
      refine ⟨𝓭                    hw (hT.1.trans (𝓽                   _ _)), ?_⟩
      rw [𝓇                            hwT, hT.2]
      omega
  rw [hbij, 𝓲                       , 𝓍                        hw]

lemma card_powersetCard_mem_pair {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {u v : V}
    (hu : u ∈ R) (hv : v ∈ R) (huv : u ≠ v) (hr : 2 ≤ r) :
    #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) = (#R - 2).choose (r - 2) := by
  have hv' : v ∈ R.erase u := 𝓐.mpr                ⟨huv.symm, hv⟩
  have hbij : #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
      #(((R.erase u).erase v).powersetCard (r - 2)) := by
    refine 𝓃               (fun S _ => (S.erase u).erase v) ?_ ?_ ?_
    · intro S hS
      simp only [𝒜                , 𝒱                      ] at hS ⊢
      have hvS : v ∈ S.erase u := 𝓐.mpr                ⟨huv.symm, hS.2.2⟩
      refine ⟨𝓰                         v (𝓰                         u hS.1.1), ?_⟩
      rw [𝓍                        hvS, 𝓍                        hS.2.1, hS.1.2]
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [𝒜                ] at hS₁ hS₂
      have hv1 : v ∈ S₁.erase u := 𝓐.mpr                ⟨huv.symm, hS₁.2.2⟩
      have hv2 : v ∈ S₂.erase u := 𝓐.mpr                ⟨huv.symm, hS₂.2.2⟩
      have heq1 : S₁.erase u = S₂.erase u := by
        rw [← 𝓖                   hv1, ← 𝓖                   hv2, heq]
      rw [← 𝓖                   hS₁.2.1, ← 𝓖                   hS₂.2.1, heq1]
    · intro T hT
      simp only [𝒱                      ] at hT
      have hvT : v ∉ T := fun h => (𝓐.mp                (hT.1 h)).1 rfl
      have huT : u ∉ insert v T := by
        intro h
        rcases 𝓨.mp                 h with rfl | h'
        · exact huv rfl
        · exact (𝓐.mp                (𝓐.mp                (hT.1 h')).2).1 rfl
      refine ⟨insert u (insert v T), ?_, ?_⟩
      · simp only [𝒜                , 𝒱                      , 𝓨                , true_or, or_true, and_true]
        refine ⟨𝓭                    hu (𝓭                    hv
          (hT.1.trans ((𝓽                   _ _).trans (𝓽                   _ _)))), ?_⟩
        rw [𝓇                            huT, 𝓇                            hvT, hT.2]
        omega
      · rw [𝓾                   huT, 𝓾                   hvT]
  rw [hbij, 𝓲                       , 𝓍                        hv', 𝓍                        hu,
    show #R - 1 - 1 = #R - 2 by omega]

lemma avg_indep_union_ge {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r T : ℕ}
    (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ #R) (hR2 : 2 ≤ #R)
    (hbound : ∀ S ∈ R.powersetCard r, T ≤ 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) :
    T * #R * (#R - 1) ≤
      2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
  have hsum_le : (#R).choose r * T ≤
      ∑ S ∈ R.powersetCard r, 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard := by
    calc (#R).choose r * T
        = ∑ _S ∈ R.powersetCard r, T := by rw [𝒲               , 𝓲                       , smul_eq_mul]
      _ ≤ _ := 𝒾                 hbound
  have hsum_eq : ∑ S ∈ R.powersetCard r, 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard =
      2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      (if 2 ≤ r then (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u))) else 0) := by
    have hstep : ∀ S ∈ R.powersetCard r,
        2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard =
        2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) := by
      intro S hS
      rw [two_mul_induce_edgeSet_ncard]
      exact sum_adj_union_indep G (hdisj.mono_right (𝒱.mp                       hS).1) hI
    rw [𝒬                rfl hstep, 𝓅                     , ← 𝒽             ]
    congr 1
    · have h1 : ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w)) =
          ∑ w ∈ R, #((R.powersetCard r).filter (w ∈ ·)) * #(I.filter (G.Adj w)) := by
        calc ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w))
            = ∑ S ∈ R.powersetCard r, ∑ w ∈ R, if w ∈ S then #(I.filter (G.Adj w)) else 0 := by
              apply 𝒬                rfl
              intro S hS
              rw [← 𝔃                , 𝔉                         ,
                𝔘.mpr                     (𝒱.mp                       hS).1]
          _ = ∑ w ∈ R, ∑ S ∈ R.powersetCard r, if w ∈ S then #(I.filter (G.Adj w)) else 0 := 𝓋              
          _ = _ := by
              apply 𝒬                rfl
              intro w _
              rw [← 𝔃                , 𝒲               , smul_eq_mul]
      rw [h1, mul_assoc]
      congr 1
      rw [𝒽             ]
      apply 𝒬                rfl
      intro w hw
      rw [card_powersetCard_mem R hw hr1]
    · by_cases hr2 : 2 ≤ r
      · rw [if_pos hr2]
        have h2 : ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u)) =
            ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) := by
          calc ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u))
              = ∑ S ∈ R.powersetCard r, ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u),
                  if u ∈ S ∧ v ∈ S then 1 else 0 := by
                apply 𝒬                rfl
                intro S hS
                have hSR := (𝒱.mp                       hS).1
                calc ∑ u ∈ S, #(S.filter (G.Adj u))
                    = ∑ u ∈ R, if u ∈ S then #(S.filter (G.Adj u)) else 0 := by
                      rw [← 𝔃                , 𝔉                         , 𝔘.mpr                     hSR]
                  _ = ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), if u ∈ S ∧ v ∈ S then 1 else 0 := by
                      apply 𝒬                rfl
                      intro u _
                      by_cases hu : u ∈ S
                      · simp only [hu, true_and, if_true, ← 𝓀                 ]
                        congr 1
                        ext v
                        simp only [𝒜                ]
                        exact ⟨fun ⟨hv, hadj⟩ => ⟨⟨hSR hv, hadj⟩, hv⟩, fun ⟨⟨_, hadj⟩, hv⟩ => ⟨hv, hadj⟩⟩
                      · simp [hu]
            _ = ∑ u ∈ R, ∑ S ∈ R.powersetCard r, ∑ v ∈ R.filter (G.Adj u),
                  if u ∈ S ∧ v ∈ S then 1 else 0 := 𝓋              
            _ = ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), ∑ S ∈ R.powersetCard r,
                  if u ∈ S ∧ v ∈ S then 1 else 0 := by
                apply 𝒬                rfl
                intro u _
                exact 𝓋              
            _ = _ := by
                apply 𝒬                rfl
                intro u _
                apply 𝒬                rfl
                intro v _
                rw [← 𝓀                 ]
        rw [h2, 𝒽             ]
        apply 𝒬                rfl
        intro u hu
        have hinner : ∑ v ∈ R.filter (G.Adj u), #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
            ∑ _v ∈ R.filter (G.Adj u), (#R - 2).choose (r - 2) := by
          apply 𝒬                rfl
          intro v hv
          have hv' := 𝒜.mp                 hv
          exact card_powersetCard_mem_pair R hu hv'.1 (G.ne_of_adj hv'.2) hr2
        rw [hinner, 𝒲               , smul_eq_mul, mul_comm]
      · rw [if_neg hr2]
        have hr_eq : r = 1 := by omega
        apply 𝓙                 
        intro S hS
        have hScard : #S = 1 := by rw [(𝒱.mp                       hS).2, hr_eq]
        obtain ⟨a, rfl⟩ := 𝔡.mp                  hScard
        simp
  rw [hsum_eq] at hsum_le
  have hpos : 0 < (#R).choose r := Nat.choose_pos hrR
  have hc1 : (#R).choose r * r = #R * (#R - 1).choose (r - 1) := by
    have := 𝔒                         (#R - 1) (r - 1)
    rw [show #R - 1 + 1 = #R by omega, show r - 1 + 1 = r by omega] at this
    linarith
  have hc2 : 2 ≤ r → (#R).choose r * r * (r - 1) = #R * (#R - 1) * (#R - 2).choose (r - 2) := by
    intro hr2
    have hstep1 : (#R - 1).choose (r - 1) * (r - 1) = (#R - 1) * (#R - 2).choose (r - 2) := by
      have := 𝔒                         (#R - 2) (r - 2)
      rw [show #R - 2 + 1 = #R - 1 by omega, show r - 2 + 1 = r - 1 by omega] at this
      linarith
    calc (#R).choose r * r * (r - 1)
        = (#R * (#R - 1).choose (r - 1)) * (r - 1) := by rw [hc1]
      _ = #R * ((#R - 1).choose (r - 1) * (r - 1)) := by ring
      _ = #R * ((#R - 1) * (#R - 2).choose (r - 2)) := by rw [hstep1]
      _ = #R * (#R - 1) * (#R - 2).choose (r - 2) := by ring
  have hmul := 𝔨                   (#R * (#R - 1)) hsum_le
  by_cases hr2 : 2 ≤ r
  · rw [if_pos hr2] at hmul
    have hkey : (#R).choose r * (T * #R * (#R - 1)) ≤
        (#R).choose r * (2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose r * (T * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose r * T) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
              (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (r - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            (#R * (#R - 1) * (#R - 2).choose (r - 2)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by ring
        _ = 2 * ((#R).choose r * r) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            ((#R).choose r * r * (r - 1)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by rw [← hc1, ← hc2 hr2]
        _ = _ := by ring
    exact 𝔑                         hkey hpos
  · rw [if_neg hr2, add_zero] at hmul
    have hr_eq : r = 1 := by omega
    subst hr_eq
    have hkey : (#R).choose 1 * (T * #R * (#R - 1)) ≤
        (#R).choose 1 * (2 * 1 * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          1 * (1 - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose 1 * (T * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose 1 * T) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (1 - 1) * (∑ w ∈ R, #(I.filter (G.Adj w)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (1 - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by ring
        _ = 2 * ((#R).choose 1 * 1) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by rw [← hc1]
        _ = _ := by simp; ring
    exact 𝔑                         hkey hpos

lemma avg_indep_union_gt {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r T : ℕ}
    (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ #R) (hR2 : 2 ≤ #R)
    (hbound : ∀ S ∈ R.powersetCard r, T < 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) :
    T * #R * (#R - 1) <
      2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
  have hge := avg_indep_union_ge G hdisj hI hr1 hrR hR2 (fun S hS => Nat.succ_le_of_lt (hbound S hS))
  have hpos : 0 < #R * (#R - 1) := Nat.mul_pos (by omega) (by omega)
  nlinarith

lemma not_adj_of_cliqueFree_three {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    False := by
  classical
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ac : a ≠ c := G.ne_of_adj hac
  apply hTF {a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [𝕛                , 𝕚                   , Set.mem_insert_iff, 𝓺                    ] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm
  · rw [𝓇                           , 𝓇                           , 𝕜                    ]
    · simp [hne_bc]
    · simp [hne_ab, hne_ac]

lemma filter_adj_indep {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (A : Finset V) (v : V) :
    ∀ x ∈ A.filter (G.Adj v), ∀ y ∈ A.filter (G.Adj v), ¬ G.Adj x y := by
  intro x hx y hy hxy
  exact not_adj_of_cliqueFree_three hTF (𝒜.mp                 hx).2 hxy (𝒜.mp                 hy).2

theorem five_mul_indep_lt_two_mul_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ 𝒩            V →
      50 * (G.induce V').edgeSet.ncard > 𝒩            V ^ 2)
    (I₀ : Set V) (hI₀ : G.IsIndepSet I₀) :
    5 * I₀.ncard < 2 * 𝒩            V := by
  classical
  by_contra hge
  push Not at hge
  set n := 𝒩            V
  set k := n / 2
  have hk_cond : ∀ S : Finset V, #S = k → 50 * (G.induce (S : Set V)).edgeSet.ncard > n ^ 2 := by
    intro S hS
    apply hH (S : Set V)
    rw [𝓢                   , hS]
    omega
  -- Pick maximum independent Finset I
  let indepSets : Finset (Finset V) :=
    𝒞.filter           (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hI₀_mem : I₀.toFinset ∈ indepSets := by
    simp only [indepSets, 𝒜                , 𝒦              , true_and, 𝓳               ]
    intro x hx y hy hadj
    exact hI₀ hx hy (G.ne_of_adj hadj) hadj
  obtain ⟨I, hI_mem, hI_max⟩ := 𝔐                       indepSets 𝔇           ⟨I₀.toFinset, hI₀_mem⟩
  have hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := (𝒜.mp                 hI_mem).2
  have hI_le : ∀ J : Finset V, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → #J ≤ #I := by
    intro J hJ
    exact hI_max J (𝒜.mpr                 ⟨𝒦               _, hJ⟩)
  set α := #I
  have h5a : 2 * n ≤ 5 * α := by
    have hcard : I₀.ncard = #I₀.toFinset := 𝒶                           I₀
    have hle : #I₀.toFinset ≤ α := hI_max I₀.toFinset hI₀_mem
    omega
  -- Step 1: α < k (else k-subset of I has 0 edges)
  have hα_lt_k : α < k := by
    by_contra hka
    push Not at hka
    obtain ⟨S, hSI, hScard⟩ := 𝓏                            hka
    have hpos := hk_cond S hScard
    have hzero : 2 * (G.induce (S : Set V)).edgeSet.ncard = 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      apply 𝓙                 
      intro u hu
      rw [𝓗                  , 𝓂                         ]
      intro v hv
      exact hI u (hSI hu) v (hSI hv)
    omega
  set r := k - α
  have hr1 : 1 ≤ r := by omega
  have hα_pos : 0 < α := by omega
  -- Step 2: every k-subset has 2 * e > α * r
  have h_gt_ar : ∀ S : Finset V, #S = k → α * r < 2 * (G.induce (S : Set V)).edgeSet.ncard := by
    intro S hS
    have h50 := hk_cond S hS
    have h50ar : 50 * (α * r) ≤ 2 * n ^ 2 := by
      have h2r : 2 * r + 2 * α ≤ n := by omega
      have h1 : (0 : ℤ) ≤ (5 * (α : ℤ) - 2 * n) * (10 * α - n) :=
        mul_nonneg (by omega) (by omega)
      zify
      nlinarith
    omega
  -- Step 3: Partition V \ I into R₁ (high deg into I) and R₀ (low deg into I)
  let R₁ : Finset V := (𝒞           \ I).filter (fun v => α < 2 * #(I.filter (G.Adj v)))
  let R₀ : Finset V := (𝒞           \ I).filter (fun v => 2 * #(I.filter (G.Adj v)) ≤ α)
  have hR₁_indep : ∀ u ∈ R₁, ∀ v ∈ R₁, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hu' := (𝒜.mp                 hu).2
    have hv' := (𝒜.mp                 hv).2
    have hdisj : Disjoint (I.filter (G.Adj u)) (I.filter (G.Adj v)) := by
      rw [𝓁                   ]
      intro x hxu hxv
      exact not_adj_of_cliqueFree_three hTF huv (𝒜.mp                 hxv).2 (𝒜.mp                 hxu).2
    have hunion : #(I.filter (G.Adj u)) + #(I.filter (G.Adj v)) ≤ #I := by
      rw [← 𝒰                             hdisj]
      exact 𝒯                   (𝓻                   (𝒴                    _ _) (𝒴                    _ _))
    omega
  set m₁ := #R₁
  set m₀ := #R₀
  have hm₁_le : m₁ ≤ α := hI_le R₁ hR₁_indep
  have hdisj_IR₀ : Disjoint I R₀ := by
    rw [𝓁                   ]
    intro x hx hx0
    exact (𝓬.mp                (𝒜.mp                 hx0).1).2 hx
  have hdisj_IR₁ : Disjoint I R₁ := by
    rw [𝓁                   ]
    intro x hx hx1
    exact (𝓬.mp                (𝒜.mp                 hx1).1).2 hx
  have hdisj_R₁R₀ : Disjoint R₁ R₀ := by
    rw [𝓁                   ]
    intro x hx1 hx0
    have h1 := (𝒜.mp                 hx1).2
    have h0 := (𝒜.mp                 hx0).2
    omega
  have hpart : α + m₁ + m₀ = n := by
    have hR : m₁ + m₀ = #(𝒞           \ I) := by
      rw [← 𝒰                             hdisj_R₁R₀]
      congr 1
      ext x
      simp only [R₁, R₀, 𝓠               , 𝒜                ]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases h : α < 2 * #(I.filter (G.Adj x))
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hsdiff : #(𝒞           \ I) + α = n := by
      rw [𝕞                                  (𝓌                  I), 𝒳               ]
    omega
  set r₁ := k - m₁
  have hr_le_r₁ : r ≤ r₁ := by omega
  have hr_sum : r + r₁ ≤ m₀ := by omega
  have hm₀_ge_2r : 2 * r ≤ m₀ := by omega
  -- Step 4: Max independent subset J ⊆ R₀
  let indepR₀ : Finset (Finset V) :=
    R₀.powerset.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hEmpty_R₀ : (∅ : Finset V) ∈ indepR₀ := by
    simp [indepR₀]
  obtain ⟨J, hJ_mem, hJ_max⟩ := 𝔐                       indepR₀ 𝔇           ⟨∅, hEmpty_R₀⟩
  have hJ_sub : J ⊆ R₀ := 𝓼.mp                   (𝒜.mp                 hJ_mem).1
  have hJ_indep : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := (𝒜.mp                 hJ_mem).2
  set β := #J
  -- Case 1: r ≤ β
  by_cases hβ : r ≤ β
  · obtain ⟨S, hSJ, hScard⟩ := 𝓏                            hβ
    have hSR₀ : S ⊆ R₀ := hSJ.trans hJ_sub
    have hS_indep : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := fun x hx y hy => hJ_indep x (hSJ hx) y (hSJ hy)
    have hcard_IS : #(I ∪ S) = k := by
      rw [𝒰                             (hdisj_IR₀.mono_right hSR₀), hScard]
      omega
    have hgt := h_gt_ar (I ∪ S) hcard_IS
    rw [two_mul_induce_edgeSet_ncard, sum_adj_union_indep G (hdisj_IR₀.mono_right hSR₀) hI] at hgt
    have hSS : ∑ u ∈ S, #(S.filter (G.Adj u)) = 0 := by
      apply 𝓙                 
      intro u hu
      rw [𝓗                  , 𝓂                         ]
      intro v hv
      exact hS_indep u hu v hv
    have hIS : 2 * ∑ w ∈ S, #(I.filter (G.Adj w)) ≤ r * α := by
      calc 2 * ∑ w ∈ S, #(I.filter (G.Adj w))
          = ∑ w ∈ S, 2 * #(I.filter (G.Adj w)) := 𝒽              _ _ _
        _ ≤ ∑ _w ∈ S, α := 𝒾                 (fun w hw => (𝒜.mp                 (hSR₀ hw)).2)
        _ = r * α := by rw [𝒲               , hScard, smul_eq_mul]
    nlinarith
  -- Case 2: β < r
  · push Not at hβ
    -- Show 1 ≤ β (hence 2 ≤ r and 4 ≤ m₀)
    have hβ_pos : 1 ≤ β := by
      have hm₀_pos : 0 < #R₀ := by omega
      obtain ⟨w, hw⟩ := 𝔈.mp               hm₀_pos
      have hw_mem : ({w} : Finset V) ∈ indepR₀ := by
        simp only [indepR₀, 𝒜                , 𝓼                  , 𝕎                          ,
          𝓹                   ]
        refine ⟨hw, ?_⟩
        rintro _ rfl _ rfl
        exact G.loopless.irrefl _
      have := hJ_max {w} hw_mem
      simpa using this
    have hr2 : 2 ≤ r := by omega
    have hm₀2 : 2 ≤ m₀ := by omega
    set e₁ := ∑ w ∈ R₀, #(I.filter (G.Adj w))
    set e₂ := ∑ w ∈ R₀, #(R₁.filter (G.Adj w))
    set d₀ := ∑ u ∈ R₀, #(R₀.filter (G.Adj u))
    -- (F1): e₁ + e₂ + d₀ ≤ m₀ * α
    have hF1 : e₁ + e₂ + d₀ ≤ m₀ * α := by
      have hsum : e₁ + e₂ + d₀ =
          ∑ w ∈ R₀, (#(I.filter (G.Adj w)) + #(R₁.filter (G.Adj w)) + #(R₀.filter (G.Adj w))) := by
        simp only [e₁, e₂, d₀, 𝓅                     ]
      rw [hsum]
      calc ∑ w ∈ R₀, (#(I.filter (G.Adj w)) + #(R₁.filter (G.Adj w)) + #(R₀.filter (G.Adj w)))
          ≤ ∑ _w ∈ R₀, α := by
            apply 𝒾                
            intro w _
            have hd1 : Disjoint (I.filter (G.Adj w)) (R₁.filter (G.Adj w)) :=
              hdisj_IR₁.mono (𝒴                    _ _) (𝒴                    _ _)
            have hd2 : Disjoint (I.filter (G.Adj w) ∪ R₁.filter (G.Adj w)) (R₀.filter (G.Adj w)) :=
              (𝕘.mpr                          ⟨hdisj_IR₀, hdisj_R₁R₀⟩).mono
                (𝔾                         (𝒴                    _ _) (𝒴                    _ _))
                (𝒴                    _ _)
            rw [← 𝒰                             hd1, ← 𝒰                             hd2]
            have hsub : I.filter (G.Adj w) ∪ R₁.filter (G.Adj w) ∪ R₀.filter (G.Adj w) ⊆
                𝒞.filter           (G.Adj w) := by
              intro x hx
              simp only [𝓠               , 𝒜                , 𝒦              , true_and] at hx ⊢
              rcases hx with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> exact h
            exact (𝒯                   hsub).trans (hI_le _ (filter_adj_indep hTF 𝒞           w))
        _ = m₀ * α := by rw [𝒲               , smul_eq_mul]
    -- (F2): e₁ ≤ α * (r - 1)
    have hF2 : e₁ ≤ α * (r - 1) := by
      have hswap : e₁ = ∑ x ∈ I, #(R₀.filter (G.Adj x)) := by
        simp only [e₁, 𝓀                 ]
        rw [𝓋              ]
        apply 𝒬                rfl
        intro x _
        apply 𝒬                rfl
        intro w _
        simp [G.adj_comm]
      rw [hswap]
      calc ∑ x ∈ I, #(R₀.filter (G.Adj x))
          ≤ ∑ _x ∈ I, (r - 1) := by
            apply 𝒾                
            intro x _
            have hmem : R₀.filter (G.Adj x) ∈ indepR₀ :=
              𝒜.mpr                 ⟨𝓼.mpr                   (𝒴                    _ _),
                filter_adj_indep hTF R₀ x⟩
            have hle := hJ_max _ hmem
            omega
        _ = α * (r - 1) := by rw [𝒲               , smul_eq_mul]
    -- (F3): averaging over r-subsets S ⊆ R₀ added to I
    have hF3_raw : α * r * m₀ * (m₀ - 1) < 2 * r * (m₀ - 1) * e₁ + r * (r - 1) * d₀ := by
      refine avg_indep_union_gt G hdisj_IR₀ hI hr1 (by omega) hm₀2 ?_
      intro S hS
      apply h_gt_ar (I ∪ S)
      rw [𝒰                             (hdisj_IR₀.mono_right (𝒱.mp                       hS).1),
        (𝒱.mp                       hS).2]
      omega
    have hF3 : α * m₀ * (m₀ - 1) < 2 * (m₀ - 1) * e₁ + (r - 1) * d₀ := by
      have hrpos : 0 < r := by omega
      nlinarith
    -- (F4): averaging over r₁-subsets S' ⊆ R₀ added to R₁
    have hF4 : α * r * m₀ * (m₀ - 1) < 2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ := by
      refine avg_indep_union_gt G hdisj_R₁R₀ hR₁_indep (by omega) (by omega) hm₀2 ?_
      intro S hS
      apply h_gt_ar (R₁ ∪ S)
      rw [𝒰                             (hdisj_R₁R₀.mono_right (𝒱.mp                       hS).1),
        (𝒱.mp                       hS).2]
      omega
    -- Exact integer cancellation ending in d² + (r+d)*s + 2r + 3d > 0
    have hfinal : False := by
      have hA : (0 : ℤ) < (α : ℤ) := Nat.cast_pos.mpr hα_pos
      have hR : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
      have hRR1 : (r : ℤ) ≤ (r₁ : ℤ) := 𝔤.mpr           hr_le_r₁
      have hsumR : (r : ℤ) + (r₁ : ℤ) ≤ (m₀ : ℤ) := by exact_mod_cast hr_sum
      have hD0 : (0 : ℤ) ≤ (d₀ : ℤ) := Nat.cast_nonneg d₀
      have h1z : (e₁ : ℤ) + (e₂ : ℤ) + (d₀ : ℤ) ≤ (m₀ : ℤ) * (α : ℤ) := by exact_mod_cast hF1
      have h2z : (e₁ : ℤ) ≤ (α : ℤ) * ((r : ℤ) - 1) := by
        have : (e₁ : ℤ) ≤ ((α * (r - 1) : ℕ) : ℤ) := 𝔤.mpr           hF2
        rw [Nat.cast_mul, 𝓷            (by omega)] at this
        simpa using this
      have h3z : (α : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
          2 * ((m₀ : ℤ) - 1) * (e₁ : ℤ) + ((r : ℤ) - 1) * (d₀ : ℤ) := by
        have : ((α * m₀ * (m₀ - 1) : ℕ) : ℤ) < ((2 * (m₀ - 1) * e₁ + (r - 1) * d₀ : ℕ) : ℤ) :=
          𝔳.mpr           hF3
        push_cast [𝓷            (show 1 ≤ m₀ by omega), 𝓷            (show 1 ≤ r by omega)] at this
        simpa using this
      have h4z : (α : ℤ) * (r : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
          2 * (r₁ : ℤ) * ((m₀ : ℤ) - 1) * (e₂ : ℤ) + (r₁ : ℤ) * ((r₁ : ℤ) - 1) * (d₀ : ℤ) := by
        have : ((α * r * m₀ * (m₀ - 1) : ℕ) : ℤ) <
            ((2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ : ℕ) : ℤ) :=
          𝔳.mpr           hF4
        push_cast [𝓷            (show 1 ≤ m₀ by omega), 𝓷            (show 1 ≤ r₁ by omega)] at this
        simpa using this
      set A : ℤ := (α : ℤ)
      set M : ℤ := (m₀ : ℤ)
      set R : ℤ := (r : ℤ)
      set R1 : ℤ := (r₁ : ℤ)
      set E1 : ℤ := (e₁ : ℤ)
      set E2 : ℤ := (e₂ : ℤ)
      set D0 : ℤ := (d₀ : ℤ)
      have hM1 : 0 < M - 1 := by linarith
      have hMpos : 0 < M := by linarith
      have hR1pos : 0 < R1 := by linarith
      have hR1m : 0 < R - 1 := by linarith
      have hw1 : 0 < R1 * (M + R - 1) := mul_pos hR1pos (by linarith)
      have hc1 := mul_lt_mul_of_pos_left h3z hw1
      have hc2 := mul_lt_mul_of_pos_left h4z hR1m
      have hadd : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) <
          R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
          (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) := add_lt_add hc1 hc2
      have hnn1 : 0 ≤ 2 * (M - 1) * R1 * (R - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hR1m.le
      have hnn2 : 0 ≤ 2 * (M - 1) * R1 * M :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hMpos.le
      have hnn3 : 0 ≤ (R - 1) * R1 * D0 :=
        mul_nonneg (mul_nonneg hR1m.le hR1pos.le) hD0
      have hterm1 : 2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) ≤
          2 * (M - 1) * R1 * (R - 1) * (M * A) := mul_le_mul_of_nonneg_left h1z hnn1
      have hterm2 : 2 * (M - 1) * R1 * M * E1 ≤ 2 * (M - 1) * R1 * M * (A * (R - 1)) :=
        mul_le_mul_of_nonneg_left h2z hnn2
      have hterm3 : (R - 1) * R1 * D0 * (R + R1 - M) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hnn3 (by linarith)
      have hrhs : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
          (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) ≤
          4 * A * M * (M - 1) * R1 * (R - 1) := by
        have hid : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
            (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) =
            2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) +
            2 * (M - 1) * R1 * M * E1 +
            (R - 1) * R1 * D0 * (R + R1 - M) := by ring
        have hsum4 : 2 * (M - 1) * R1 * (R - 1) * (M * A) +
            2 * (M - 1) * R1 * M * (A * (R - 1)) = 4 * A * M * (M - 1) * R1 * (R - 1) := by ring
        linarith
      have hcore : 0 < R1 * (M - 3 * R + 3) + R * (R - 1) := by
        have hdecomp : R1 * (M - 3 * R + 3) + R * (R - 1) =
            (R1 - R) ^ 2 + R1 * (M - R - R1) + 2 * R + 3 * (R1 - R) := by ring
        have hnonneg1 : 0 ≤ (R1 - R) ^ 2 := sq_nonneg _
        have hnonneg2 : 0 ≤ R1 * (M - R - R1) := mul_nonneg hR1pos.le (by linarith)
        linarith
      have hlhs : 4 * A * M * (M - 1) * R1 * (R - 1) <
          R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) := by
        have hid2 : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) -
            4 * A * M * (M - 1) * R1 * (R - 1) =
            (A * M * (M - 1)) * (R1 * (M - 3 * R + 3) + R * (R - 1)) := by ring
        have hpos_f : 0 < A * M * (M - 1) := mul_pos (mul_pos hA hMpos) hM1
        have := mul_pos hpos_f hcore
        linarith
      linarith
    exact hfinal

theorem five_mul_deg_lt_two_mul_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ 𝒩            V →
      50 * (G.induce V').edgeSet.ncard > 𝒩            V ^ 2)
    (v : V) :
    5 * (G.neighborSet v).ncard < 2 * 𝒩            V := by
  apply five_mul_indep_lt_two_mul_card G hTF hH (G.neighborSet v)
  intro x hx y hy _ hxy
  exact not_adj_of_cliqueFree_three hTF hx hxy hy

theorem five_mul_edges_lt_sq {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ 𝒩            V →
      50 * (G.induce V').edgeSet.ncard > 𝒩            V ^ 2) :
    5 * G.edgeSet.ncard < 𝒩            V ^ 2 := by
  classical
  have hne : 0 < 𝒩            V := by
    by_contra h0
    have hcard0 : 𝒩            V = 0 := by omega
    have h := hH ∅ (by simp [hcard0])
    have hempty : 2 * (G.induce (∅ : Set V)).edgeSet.ncard = 0 := by
      have h2 := two_mul_induce_edgeSet_ncard G (∅ : Finset V)
      rw [𝔩               ] at h2
      simpa using h2
    omega
  have hedge : 2 * G.edgeSet.ncard = ∑ v : V, (G.neighborSet v).ncard := by
    have h1 : G.edgeSet.ncard = #G.edgeFinset := by
      rw [SimpleGraph.edgeFinset, 𝒶                          ]
    rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    apply 𝒬                rfl
    intro v _
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset, 𝒶                          ]
  have hsum : ∑ v : V, 5 * (G.neighborSet v).ncard < ∑ _v : V, 2 * 𝒩            V := by
    apply 𝓮                             (𝔈.mp               (by simpa using hne))
    intro v _
    exact five_mul_deg_lt_two_mul_card G hTF hH v
  rw [← 𝒽             , ← hedge, 𝒲               , 𝒳               , smul_eq_mul] at hsum
  nlinarith

lemma six_le_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ 𝒩            V →
      50 * (G.induce V').edgeSet.ncard > 𝒩            V ^ 2) :
    6 ≤ 𝒩            V := by
  classical
  by_contra hlt
  push Not at hlt
  set n := 𝒩            V
  by_cases hn3 : n ≤ 3
  · have hle : n / 2 ≤ #(𝒞           : Finset V) := by simp; omega
    obtain ⟨S, -, hScard⟩ := 𝓏                            hle
    have hpos := hH (S : Set V) (by rw [𝓢                   , hScard]; omega)
    have hzero : 2 * (G.induce (S : Set V)).edgeSet.ncard = 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      by_cases h0 : #S = 0
      · rw [𝓗.mp                   h0]; simp
      · have h1 : #S = 1 := by omega
        obtain ⟨a, rfl⟩ := 𝔡.mp                  h1
        simp
    omega
  · -- n = 4 or 5: every pair is adjacent, so any 3 distinct vertices form a triangle
    have hn4 : 4 ≤ n := by omega
    have hall : ∀ a b : V, a ≠ b → G.Adj a b := by
      intro a b hab
      have hcard2 : #({a, b} : Finset V) = 2 := 𝕟                hab
      have hpos := hH (({a, b} : Finset V) : Set V) (by rw [𝓢                   , hcard2]; omega)
      by_contra hnadj
      have hzero : 2 * (G.induce (({a, b} : Finset V) : Set V)).edgeSet.ncard = 0 := by
        rw [two_mul_induce_edgeSet_ncard]
        rw [𝕂               hab]
        have ha : ({a, b} : Finset V).filter (G.Adj a) = ∅ := by
          rw [𝓂                         ]
          intro x hx
          rcases 𝓨.mp                 hx with rfl | hx'
          · exact G.loopless.irrefl _
          · rw [𝓹.mp                    hx']; exact hnadj
        have hb : ({a, b} : Finset V).filter (G.Adj b) = ∅ := by
          rw [𝓂                         ]
          intro x hx
          rcases 𝓨.mp                 hx with rfl | hx'
          · exact fun h => hnadj h.symm
          · rw [𝓹.mp                    hx']; exact G.loopless.irrefl _
        rw [ha, hb]; simp
      omega
    have h3le : 3 ≤ #(𝒞           : Finset V) := by simp; omega
    obtain ⟨T, -, hTcard⟩ := 𝓏                            h3le
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := 𝓜.mp                    hTcard
    exact not_adj_of_cliqueFree_three hTF (hall a b hab) (hall b c hbc) (hall a c hac)

lemma exists_shortest_odd_walk_of_nonbip {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (hnot2col : ¬ G.Colorable 2) :
    ∃ L : ℕ, Odd L ∧ 5 ≤ L ∧
      (∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1))) ∧
      ∃ f : ℕ → V, f L = f 0 ∧ (∀ i < L, G.Adj (f i) (f (i + 1))) ∧
        (∀ i j, i < j → j < L → f i ≠ f j) ∧
        (∀ i j, i + 2 ≤ j → j < L → j - i ≤ L - 2 → ¬ G.Adj (f i) (f j)) := by
  classical
  have hex_odd : ∃ L : ℕ, Odd L ∧ ∃ f : ℕ → V, f L = f 0 ∧ ∀ i < L, G.Adj (f i) (f (i + 1)) := by
    rw [SimpleGraph.two_colorable_iff_forall_loop_even] at hnot2col
    push Not at hnot2col
    obtain ⟨u, w, hneven⟩ := hnot2col
    refine ⟨w.length, 𝔥.mp                    hneven, fun i => w.getVert i, ?_, ?_⟩
    · simp
    · intro i hi
      exact w.adj_getVert_succ hi
  set L := 𝔢        hex_odd with hL_def
  have hL_spec : Odd L ∧ ∃ f : ℕ → V, f L = f 0 ∧ ∀ i < L, G.Adj (f i) (f (i + 1)) :=
    𝔖             hex_odd
  have hL_min : ∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1)) :=
    fun L' hlt hodd => fun h => 𝔱            hex_odd hlt ⟨hodd, h⟩
  obtain ⟨hL_odd, f, hf_loop, hf_adj⟩ := hL_spec
  have hL5 : 5 ≤ L := by
    obtain ⟨k, hk⟩ := hL_odd
    have hk0 : k ≠ 0 := by
      rintro rfl
      have h01 := hf_adj 0 (by omega)
      rw [show (0 + 1 : ℕ) = L by omega, hf_loop] at h01
      exact G.loopless.irrefl _ h01
    have hk1 : k ≠ 1 := by
      rintro rfl
      have h01 := hf_adj 0 (by omega)
      have h12 := hf_adj 1 (by omega)
      have h23 := hf_adj 2 (by omega)
      rw [show (2 + 1 : ℕ) = L by omega, hf_loop] at h23
      exact not_adj_of_cliqueFree_three hTF h01 h12 h23.symm
    omega
  have hf_inj : ∀ i j, i < j → j < L → f i ≠ f j := by
    intro i j hij hjL heq
    by_cases hodd1 : Odd (j - i)
    · apply hL_min (j - i) (by omega) hodd1
      refine ⟨fun t => f (i + t), ?_, ?_⟩
      · dsimp only; rw [show i + (j - i) = j by omega, add_zero, heq.symm]
      · intro t ht
        dsimp only
        rw [show i + (t + 1) = (i + t) + 1 by omega]
        exact hf_adj (i + t) (by omega)
    · have hodd2 : Odd (L - (j - i)) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := 𝔀.mp                    hodd1
        exact ⟨a - b, by omega⟩
      apply hL_min (L - (j - i)) (by omega) hodd2
      refine ⟨fun t => if t ≤ L - j then f (j + t) else f (t - (L - j)), ?_, ?_⟩
      · dsimp only
        by_cases hi0 : i = 0
        · subst hi0
          rw [if_pos (by omega), if_pos (by omega), show j + (L - (j - 0)) = L by omega, add_zero, hf_loop, heq]
        · rw [if_neg (by omega), if_pos (by omega), show L - (j - i) - (L - j) = i by omega, add_zero, heq]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ L - j
        · rw [if_pos (by omega), if_pos ht1, show j + (t + 1) = (j + t) + 1 by omega]
          exact hf_adj (j + t) (by omega)
        · by_cases ht0 : t ≤ L - j
          · have hteq : t = L - j := by omega
            subst hteq
            rw [if_pos (le_refl _), if_neg (by omega), show j + (L - j) = L by omega, hf_loop,
              show L - j + 1 - (L - j) = 1 by omega]
            exact hf_adj 0 (by omega)
          · rw [if_neg ht0, if_neg ht1, show t + 1 - (L - j) = (t - (L - j)) + 1 by omega]
            exact hf_adj (t - (L - j)) (by omega)
  have hf_nochord : ∀ i j, i + 2 ≤ j → j < L → j - i ≤ L - 2 → ¬ G.Adj (f i) (f j) := by
    intro i j hij hjL hgap hadj
    by_cases heven1 : Even (j - i)
    · have hodd1 : Odd (j - i + 1) := by obtain ⟨b, hb⟩ := heven1; exact ⟨b, by omega⟩
      apply hL_min (j - i + 1) (by omega) hodd1
      refine ⟨fun t => if t ≤ j - i then f (i + t) else f i, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_pos (by omega), add_zero]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ j - i
        · rw [if_pos (by omega), if_pos ht1, show i + (t + 1) = (i + t) + 1 by omega]
          exact hf_adj (i + t) (by omega)
        · have hteq : t = j - i := by omega
          subst hteq
          rw [if_pos (le_refl _), if_neg (by omega), show i + (j - i) = j by omega]
          exact hadj.symm
    · have heven2 : Even (L - (j - i)) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := 𝔥.mp                    heven1
        exact ⟨a - b, by omega⟩
      have hodd2 : Odd (L - (j - i) + 1) := by obtain ⟨b, hb⟩ := heven2; exact ⟨b, by omega⟩
      apply hL_min (L - (j - i) + 1) (by omega) hodd2
      refine ⟨fun t => if t ≤ L - j then f (j + t) else if t ≤ L - (j - i) then f (t - (L - j)) else f j, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), add_zero]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ L - j
        · rw [if_pos (by omega), if_pos ht1, show j + (t + 1) = (j + t) + 1 by omega]
          exact hf_adj (j + t) (by omega)
        · by_cases ht0 : t ≤ L - j
          · have hteq : t = L - j := by omega
            subst hteq
            by_cases hi0 : i = 0
            · subst hi0
              rw [if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                show j + (L - j) = L by omega, hf_loop]
              exact hadj
            · rw [if_pos (le_refl _), if_neg (by omega), if_pos (by omega),
                show j + (L - j) = L by omega, hf_loop, show L - j + 1 - (L - j) = 1 by omega]
              exact hf_adj 0 (by omega)
          · by_cases ht2 : t + 1 ≤ L - (j - i)
            · rw [if_neg ht0, if_pos (by omega), if_neg ht1, if_pos ht2,
                show t + 1 - (L - j) = (t - (L - j)) + 1 by omega]
              exact hf_adj (t - (L - j)) (by omega)
            · have hteq : t = L - (j - i) := by omega
              subst hteq
              rw [if_neg ht0, if_pos (le_refl _), if_neg ht1, if_neg (by omega),
                show L - (j - i) - (L - j) = i by omega]
              exact hadj
  exact ⟨L, hL_odd, hL5, hL_min, f, hf_loop, hf_adj, hf_inj, hf_nochord⟩

lemma not_colorable_two_of_counterexample {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ 𝒩            V →
      50 * (G.induce V').edgeSet.ncard > 𝒩            V ^ 2) :
    ¬ G.Colorable 2 := by
  classical
  rintro ⟨col⟩
  let C0 : Set V := {v | col v = 0}
  let C1 : Set V := {v | col v = 1}
  have hC0 : G.IsIndepSet C0 := fun x hx y hy _ hxy => by
    have hne := col.valid hxy; exact hne (hx.trans hy.symm)
  have hC1 : G.IsIndepSet C1 := fun x hx y hy _ hxy => by
    have hne := col.valid hxy; exact hne (hx.trans hy.symm)
  have h50 := five_mul_indep_lt_two_mul_card G hTF hH C0 hC0
  have h51 := five_mul_indep_lt_two_mul_card G hTF hH C1 hC1
  have hsum : C0.ncard + C1.ncard = 𝒩            V := by
    rw [𝒶                          , 𝒶                          ]
    have hdisj : Disjoint C0.toFinset C1.toFinset := by
      rw [𝓁                   ]
      intro v hv0 hv1
      have h0 : col v = 0 := by simpa [C0] using hv0
      have h1 : col v = 1 := by simpa [C1] using hv1
      have : (0 : Fin 2) = 1 := h0.symm.trans h1
      exact absurd this (by decide)
    rw [← 𝒰                             hdisj]
    have hunion : C0.toFinset ∪ C1.toFinset = 𝒞           := by
      ext v
      simp only [𝓠               , 𝓳               , C0, C1, 𝒦              , iff_true]
      change col v = 0 ∨ col v = 1
      cases hcv : col v with
      | mk val hlt =>
        have : val = 0 ∨ val = 1 := by omega
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
    rw [hunion, 𝒳               ]
  have hpos := six_le_card G hTF hH
  omega

lemma exists_shortest_odd_walk {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ 𝒩            V →
      50 * (G.induce V').edgeSet.ncard > 𝒩            V ^ 2) :
    ∃ L : ℕ, Odd L ∧ 5 ≤ L ∧
      (∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1))) ∧
      ∃ f : ℕ → V, f L = f 0 ∧ (∀ i < L, G.Adj (f i) (f (i + 1))) ∧
        (∀ i j, i < j → j < L → f i ≠ f j) ∧
        (∀ i j, i + 2 ≤ j → j < L → j - i ≤ L - 2 → ¬ G.Adj (f i) (f j)) :=
  exists_shortest_odd_walk_of_nonbip G hTF (not_colorable_two_of_counterexample G hTF hH)

lemma shortest_odd_walk_deg_le_two {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) {L : ℕ} (hL_odd : Odd L) (hL5 : 5 ≤ L)
    (hL_min : ∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1)))
    {f : ℕ → V} (hf_loop : f L = f 0) (hf_adj : ∀ i < L, G.Adj (f i) (f (i + 1)))
    (w : V) :
    #((𝒢            L).filter (fun i => G.Adj w (f i))) ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ #((𝒢            L).filter (fun i => G.Adj w (f i))) := by omega
  obtain ⟨T, hTsub, hT3⟩ := 𝓏                            hge3
  obtain ⟨a0, b0, c0, hab0, hac0, hbc0, rfl⟩ := 𝓜.mp                    hT3
  -- Sort {a0, b0, c0} into i < j < k < L
  have hsort : ∃ i j k : ℕ, i < j ∧ j < k ∧ k < L ∧ G.Adj w (f i) ∧ G.Adj w (f j) ∧ G.Adj w (f k) := by
    have ha := 𝒜.mp                 (hTsub (by simp : a0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have hb := 𝒜.mp                 (hTsub (by simp : b0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have hc := 𝒜.mp                 (hTsub (by simp : c0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have haL := 𝒥.mp                ha.1
    have hbL := 𝒥.mp                hb.1
    have hcL := 𝒥.mp                hc.1
    rcases lt_or_gt_of_ne hab0 with hab | hba <;>
    rcases lt_or_gt_of_ne hbc0 with hbc | hcb <;>
    rcases lt_or_gt_of_ne hac0 with hac | hca
    · exact ⟨a0, b0, c0, hab, hbc, hcL, ha.2, hb.2, hc.2⟩
    · omega
    · exact ⟨a0, c0, b0, hac, hcb, hbL, ha.2, hc.2, hb.2⟩
    · exact ⟨c0, a0, b0, hca, hab, hbL, hc.2, ha.2, hb.2⟩
    · exact ⟨b0, a0, c0, hba, hac, hcL, hb.2, ha.2, hc.2⟩
    · exact ⟨b0, c0, a0, hbc, hca, haL, hb.2, hc.2, ha.2⟩
    · omega
    · exact ⟨c0, b0, a0, hcb, hba, haL, hc.2, hb.2, ha.2⟩
  obtain ⟨i, j, k, hij, hjk, hkL, hwi, hwj, hwk⟩ := hsort
  -- No two of i, j, k can be adjacent on the cycle (triangle-free)
  have hd1 : 2 ≤ j - i := by
    by_contra h1
    have hj_eq : j = i + 1 := by omega
    rw [hj_eq] at hwj
    exact not_adj_of_cliqueFree_three hTF hwi (hf_adj i (by omega)) hwj
  have hd2 : 2 ≤ k - j := by
    by_contra h2
    have hk_eq : k = j + 1 := by omega
    rw [hk_eq] at hwk
    exact not_adj_of_cliqueFree_three hTF hwj (hf_adj j (by omega)) hwk
  have hd3 : 2 ≤ L - (k - i) := by
    by_contra h3
    have hki : k = L - 1 ∧ i = 0 := by omega
    have hk_adj : G.Adj (f k) (f 0) := by
      have := hf_adj k (by omega)
      rwa [show k + 1 = L by omega, hf_loop] at this
    rw [hki.2] at hwi
    exact not_adj_of_cliqueFree_three hTF hwk hk_adj hwi
  -- Helper: an odd arc from p to q (with p < q < L, q - p + 2 < L) gives a shorter odd closed walk via w
  have harc_short : ∀ p q : ℕ, p < q → q < L → Odd (q - p) → q - p + 2 < L →
      G.Adj w (f p) → G.Adj w (f q) → False := by
    intro p q hpq hqL hodd hshort hwp hwq
    have hodd2 : Odd (q - p + 2) := by obtain ⟨t, ht⟩ := hodd; exact ⟨t + 1, by omega⟩
    apply hL_min (q - p + 2) hshort hodd2
    refine ⟨fun t => if t = 0 then w else if t ≤ q - p + 1 then f (p + (t - 1)) else w, ?_, ?_⟩
    · dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    · intro t ht
      dsimp only
      by_cases ht0 : t = 0
      · subst ht0
        rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
        simpa using hwp
      · by_cases ht1 : t + 1 ≤ q - p + 1
        · rw [if_neg ht0, if_pos (by omega), if_neg (by omega), if_pos ht1,
            show p + (t + 1 - 1) = (p + (t - 1)) + 1 by omega]
          exact hf_adj (p + (t - 1)) (by omega)
        · have hteq : t = q - p + 1 := by omega
          subst hteq
          rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
            show p + (q - p + 1 - 1) = q by omega]
          exact hwq.symm
  -- Since (j - i) + (k - j) + (L - (k - i)) = L is odd, at least one of the three arcs is odd!
  by_cases ho1 : Odd (j - i)
  · exact harc_short i j hij (by omega) ho1 (by omega) hwi hwj
  · by_cases ho2 : Odd (k - j)
    · exact harc_short j k hjk hkL ho2 (by omega) hwj hwk
    · -- Third arc L - (k - i) must be odd, length d3 + 2 <= L - 2 < L
      have ho3 : Odd (L - (k - i) + 2) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := 𝔀.mp                    ho1
        obtain ⟨c, hc⟩ := 𝔀.mp                    ho2
        exact ⟨a - b - c + 1, by omega⟩
      apply hL_min (L - (k - i) + 2) (by omega) ho3
      refine ⟨fun t =>
        if t = 0 then w
        else if t ≤ L - k + 1 then f (k + (t - 1))
        else if t ≤ L - (k - i) + 1 then f (t - (L - k + 1))
        else w, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      · intro t ht
        dsimp only
        by_cases ht0 : t = 0
        · subst ht0
          rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
          simpa using hwk
        · by_cases ht1 : t + 1 ≤ L - k + 1
          · rw [if_neg ht0, if_pos (by omega), if_neg (by omega), if_pos ht1,
              show k + (t + 1 - 1) = (k + (t - 1)) + 1 by omega]
            exact hf_adj (k + (t - 1)) (by omega)
          · by_cases ht2 : t ≤ L - k + 1
            · have hteq : t = L - k + 1 := by omega
              subst hteq
              by_cases hi0 : i = 0
              · subst hi0
                rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), show k + (L - k + 1 - 1) = L by omega, hf_loop]
                exact hwi.symm
              · rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                  if_pos (by omega), show k + (L - k + 1 - 1) = L by omega, hf_loop,
                  show L - k + 1 + 1 - (L - k + 1) = 1 by omega]
                exact hf_adj 0 (by omega)
            · by_cases ht3 : t + 1 ≤ L - (k - i) + 1
              · rw [if_neg ht0, if_neg ht2, if_pos (by omega), if_neg (by omega), if_neg ht1, if_pos ht3,
                  show t + 1 - (L - k + 1) = (t - (L - k + 1)) + 1 by omega]
                exact hf_adj (t - (L - k + 1)) (by omega)
              · have hteq : t = L - (k - i) + 1 := by omega
                subst hteq
                rw [if_neg ht0, if_neg ht2, if_pos (le_refl _), if_neg (by omega), if_neg ht1, if_neg (by omega),
                  show L - (k - i) + 1 - (L - k + 1) = i by omega]
                exact hwi.symm

set_option maxHeartbeats 600000 in

lemma sq_sum_le_card_mul_sum_sq_int {m : ℕ} (a : Fin m → ℤ) :
    (∑ i : Fin m, a i) ^ 2 ≤ (m : ℤ) * ∑ i : Fin m, (a i) ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 :=
    𝔦                 (fun _ _ => 𝔦                 (fun _ _ => sq_nonneg _))
  have hexp : ∑ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 =
      2 * (m : ℤ) * (∑ i : Fin m, (a i) ^ 2) - 2 * (∑ i : Fin m, a i) ^ 2 := by
    have hsub : ∀ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 =
        (m : ℤ) * (a i) ^ 2 - 2 * a i * (∑ j : Fin m, a j) + ∑ j : Fin m, (a j) ^ 2 := by
      intro i
      have hstep : ∀ j : Fin m, (a i - a j) ^ 2 = (a i) ^ 2 - 2 * a i * a j + (a j) ^ 2 := fun _ => by ring
      simp_rw [hstep]
      rw [𝓅                     , 𝓚                     , 𝒲               , 𝒳               ,
        𝓫               , nsmul_eq_mul, ← 𝒽             ]
    simp_rw [hsub]
    rw [𝓅                     , 𝓚                     , ← 𝒽             , ← 𝕃             ,
      𝒲               , 𝒳               , 𝓫               , nsmul_eq_mul]
    have hmul2 : ∑ i : Fin m, 2 * a i = 2 * ∑ i : Fin m, a i := (𝒽              _ _ _).symm
    rw [hmul2]; ring
  linarith

lemma int_eq_of_dvd_sub {n a b : ℤ} (hn : 0 < n) (hdvd : n ∣ (a - b))
    (h1 : a - b < n) (h2 : b - a < n) : a = b := by
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q = 0 := by nlinarith only [hn, hq, h1, h2]
  rw [hq0, mul_zero] at hq; omega

lemma int_eq_of_emod_eq {n x y : ℤ} (hn : 0 < n) (hmod : x % n = y % n)
    (h1 : x - y < n) (h2 : y - x < n) : x = y :=
  int_eq_of_dvd_sub hn (𝔙                       (by rw [𝓣           , hmod, sub_self, 𝔯            ])) h1 h2

lemma exists_sorted_equiv {V : Type} [Fintype V] (key : V → ℕ) :
    ∃ e : Fin (𝒩            V) ≃ V, ∀ i j : Fin (𝒩            V), i ≤ j → key (e i) ≤ key (e j) := by
  classical
  let L := (𝒞           : Finset V).toList.mergeSort (fun a b => decide (key a ≤ key b))
  have hperm : L.Perm (𝒞           : Finset V).toList := 𝕥                   _ _
  have hlen : L.length = 𝒩            V := by
    rw [hperm.length_eq, 𝕕                   , 𝒳               ]
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (𝕒                   _)
  have hpair : L.Pairwise (fun a b => key a ≤ key b) := by
    have h := 𝕣                       (le := fun a b => decide (key a ≤ key b))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (by intro a b; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega)
      (𝒞           : Finset V).toList
    exact h.imp (fun {a b} hab => by simpa only [decide_eq_true_eq] using hab)
  let fn : Fin (𝒩            V) → V := fun i => L[i.val]'(by omega)
  have hbij : 𝔶                  fn := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hget : L[i.val]'(by omega) = L[j.val]'(by omega) := hij
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hget
      exact Fin.ext hidx
    · intro x
      have hxmem : x ∈ L := hperm.mem_iff.mpr (𝕓.mpr                 (𝒦               x))
      obtain ⟨idx, hidx, rfl⟩ := 𝕦                   hxmem
      exact ⟨⟨idx, by omega⟩, rfl⟩
  refine ⟨Equiv.ofBijective fn hbij, ?_⟩
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · exact (𝕤.mp                         hpair) i.val j.val (by omega) (by omega) hlt

lemma andrasfai_corner_orbit_contra
    {n k eF : ℕ} (hn2 : 2 ≤ n) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (h5e : 5 * eF < n ^ 2)
    (f : ℤ → ℤ)
    (hf_per : ∀ x : ℤ, f (x + n) = f x + n)
    (hf_gt : ∀ x : ℤ, x < f x)
    (hf_le : ∀ x : ℤ, f x ≤ x + k - 1)
    (hE_bound : 2 * (∑ i : Fin n, ((i.val : ℤ) + k - f i.val)) + (n : ℤ) ≤ 2 * (eF : ℤ))
    (hArc_gt : ∀ t : ℤ, ∀ h_t : ℤ, t < h_t →
      (∀ x : ℤ, t ≤ x → x < h_t → f x < t + k) → t + k ≤ f h_t →
      (n : ℤ) ^ 2 < 50 * ∑ j ∈ 𝒢            (h_t - t).toNat, (t + k - f (t + (j : ℤ)))) :
    False := by
  have hn_pos_z : (0 : ℤ) < (n : ℤ) := by omega
  let g : ℤ → ℤ := fun x => x + k - f x
  have hg_per : ∀ x : ℤ, g (x + n) = g x := by intro x; dsimp only [g]; rw [hf_per]; ring
  have hex_h : ∀ t : ℤ, ∃ j : ℕ, t + k ≤ f (t + (j : ℤ)) := fun t => ⟨k, by have := hf_gt (t + k); omega⟩
  let h : ℤ → ℤ := fun t => t + (𝔢        (hex_h t) : ℤ)
  have hh_spec : ∀ t : ℤ, t + k ≤ f (h t) := fun t => 𝔖             (hex_h t)
  have hh_min : ∀ t x : ℤ, t ≤ x → x < h t → f x < t + k := by
    intro t x htx hxh
    have hlt_find : (x - t).toNat < 𝔢        (hex_h t) := by dsimp only [h] at hxh; omega
    have hnot := 𝔱            (hex_h t) hlt_find
    rw [show t + ((x - t).toNat : ℤ) = x by omega] at hnot; omega
  have hh_gt : ∀ t : ℤ, t < h t := by
    intro t
    have h0 : ¬ (t + k ≤ f (t + (0 : ℕ))) := by simp only [Nat.cast_zero, add_zero]; have := hf_le t; omega
    have hpos : 0 < 𝔢        (hex_h t) := Nat.pos_of_ne_zero (fun hz => h0 (hz ▸ 𝔖             (hex_h t)))
    dsimp only [h]; omega
  let iter : ℕ → ℤ := fun j => Nat.iterate h j 0
  have hiter_succ : ∀ j : ℕ, iter (j + 1) = h (iter j) := fun j => 𝔵                            h j 0
  have hiter_mono : ∀ a b : ℕ, a < b → iter a < iter b := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      rw [hiter_succ]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact hh_gt _
      · exact (ih hlt).trans (hh_gt _)
  let modFn : Fin (n + 1) → Fin n := fun j =>
    ⟨(iter j.val % (n : ℤ)).toNat, by
      have := 𝒵               (iter j.val) (by omega : (n : ℤ) ≠ 0)
      have := 𝓎                  (iter j.val) hn_pos_z; omega⟩
  have hnot_inj : ¬ 𝔚                  modFn := by
    intro hinj; have hcard := 𝔸                            modFn hinj; simp at hcard
  rw [𝔚                 ] at hnot_inj; push Not at hnot_inj
  obtain ⟨j₁, j₂, hmod_eq, hjne⟩ := hnot_inj
  have hex_ab : ∃ a b : ℕ, a < b ∧ iter a % (n : ℤ) = iter b % (n : ℤ) := by
    have heq_m : iter j₁.val % (n : ℤ) = iter j₂.val % (n : ℤ) := by
      have h1 := congrArg Fin.val hmod_eq
      have h2 := 𝒵               (iter j₁.val) (by omega : (n : ℤ) ≠ 0)
      have h3 := 𝒵               (iter j₂.val) (by omega : (n : ℤ) ≠ 0)
      dsimp only [modFn] at h1; omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hgt
    · exact ⟨j₁.val, j₂.val, hlt, heq_m⟩
    · exact ⟨j₂.val, j₁.val, hgt, heq_m.symm⟩
  obtain ⟨a, b, hab, hmod_ab⟩ := hex_ab
  set m := b - a
  have hm1 : 1 ≤ m := by omega
  let s : ℕ → ℤ := fun r => iter (a + r)
  have hs_succ : ∀ r : ℕ, s (r + 1) = h (s r) := fun r => by
    dsimp only [s]; rw [show a + (r + 1) = (a + r) + 1 by omega, hiter_succ]
  have hs_diff_pos : ∀ r : ℕ, 1 ≤ s (r + 1) - s r := fun r => by rw [hs_succ]; have := hh_gt (s r); omega
  have hdvd_sm : (n : ℤ) ∣ (s m - s 0) := by
    have hsm : s m = iter b := by dsimp only [s]; congr 1; omega
    have hs0 : s 0 = iter a := by simp [s]
    rw [hsm, hs0]
    exact 𝔙                       (by rw [𝓣           , hmod_ab, sub_self, 𝔯            ])
  obtain ⟨p, hp_eq⟩ := hdvd_sm
  have hp_pos : (1 : ℤ) ≤ p := by
    have hsm_gt : s 0 < s m := by
      have h1 : s m = iter b := by dsimp only [s]; congr 1; omega
      have h2 : s 0 = iter a := by simp [s]
      rw [h1, h2]; exact hiter_mono a b hab
    nlinarith only [hp_eq, hsm_gt, hn_pos_z]
  let Δ : Fin m → ℤ := fun r => s (r.val + 1) - s r.val
  have hΔ_sum : ∑ r : Fin m, Δ r = p * (n : ℤ) := by
    have htele : ∀ l : ℕ, ∑ r ∈ 𝒢            l, (s (r + 1) - s r) = s l - s 0 := by
      intro l; induction l with | zero => simp | succ l ih => rw [𝓵                    , ih]; ring
    rw [Fin.sum_univ_eq_sum_range (fun r => s (r + 1) - s r), htele m, hp_eq]; ring
  let eA : Fin m → ℤ := fun r =>
    ∑ j ∈ 𝒢            (Δ r).toNat, (s r.val + k - f (s r.val + (j : ℤ)))
  have heA_gt : ∀ r : Fin m, (n : ℤ) ^ 2 < 50 * eA r := by
    intro r
    have hΔ_eq : h (s r.val) - s r.val = Δ r := by dsimp only [Δ]; rw [hs_succ]
    have h1 := hArc_gt (s r.val) (h (s r.val)) (hh_gt _) (hh_min _) (hh_spec _)
    rwa [hΔ_eq] at h1
  have htele_eA : 2 * (∑ r : Fin m, eA r) =
      p * (2 * (∑ i : Fin n, g i.val) + (n : ℤ)) - ∑ r : Fin m, (Δ r) ^ 2 := by
    have hper_r : ∀ r : Fin m, 2 * eA r =
        2 * (∑ j ∈ 𝒢            (Δ r).toNat, g (s r.val + (j : ℤ))) - (Δ r) * (Δ r - 1) := by
      intro r
      dsimp only [eA]
      have hsplit : ∀ j ∈ 𝒢            (Δ r).toNat,
          s r.val + k - f (s r.val + (j : ℤ)) = g (s r.val + (j : ℤ)) - (j : ℤ) := fun _ _ => by dsimp only [g]; ring
      rw [𝒬                rfl hsplit, 𝓚                     , mul_sub]
      congr 1
      have hsum_j : 2 * ∑ j ∈ 𝒢            (Δ r).toNat, (j : ℤ) =
          ((Δ r).toNat : ℤ) * (((Δ r).toNat : ℤ) - 1) := by
        have hnat : 2 * ∑ j ∈ 𝒢            (Δ r).toNat, j = (Δ r).toNat * ((Δ r).toNat - 1) := by
          have := 𝕁                   (Δ r).toNat
          have hmul := congrArg (2 * ·) this
          have hdiv : 2 * ((Δ r).toNat * ((Δ r).toNat - 1) / 2) = (Δ r).toNat * ((Δ r).toNat - 1) :=
            Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
          linarith only [hmul, hdiv]
        have hcast : ((2 * ∑ j ∈ 𝒢            (Δ r).toNat, j : ℕ) : ℤ) =
            (((Δ r).toNat * ((Δ r).toNat - 1) : ℕ) : ℤ) := congrArg (Nat.cast : ℕ → ℤ) hnat
        push_cast at hcast
        have hposΔ := hs_diff_pos r.val
        have hsub1 : (((Δ r).toNat - 1 : ℕ) : ℤ) = ((Δ r).toNat : ℤ) - 1 := by dsimp only [Δ]; omega
        rw [hsub1] at hcast; exact hcast
      have hposΔ := hs_diff_pos r.val
      have htoNat : ((Δ r).toNat : ℤ) = Δ r := by dsimp only [Δ]; omega
      rw [hsum_j, htoNat]
    have hsum_r : 2 * ∑ r : Fin m, eA r =
        2 * (∑ r : Fin m, ∑ j ∈ 𝒢            (Δ r).toNat, g (s r.val + (j : ℤ))) -
        ∑ r : Fin m, (Δ r) * (Δ r - 1) := by
      rw [𝒽             , 𝒬                rfl (fun r _ => hper_r r), 𝓚                     , ← 𝒽             ]
    have hcont : ∑ r : Fin m, ∑ j ∈ 𝒢            (Δ r).toNat, g (s r.val + (j : ℤ)) =
        ∑ x ∈ 𝒢            (p.toNat * n), g (s 0 + (x : ℤ)) := by
      have hgen : ∀ l : ℕ, l ≤ m →
          ∑ r ∈ 𝒢            l, ∑ j ∈ 𝒢            (s (r + 1) - s r).toNat, g (s r + (j : ℤ)) =
          ∑ x ∈ 𝒢            (s l - s 0).toNat, g (s 0 + (x : ℤ)) := by
        intro l _; induction l with
        | zero => simp
        | succ l ih =>
          rw [𝓵                    , ih (by omega)]
          have hpos_l : 0 ≤ s l - s 0 := by
            clear ih; induction l with | zero => simp | succ l' ih' => have := hs_diff_pos l'; omega
          have hpos_step := hs_diff_pos l
          have hadd_len : (s (l + 1) - s 0).toNat = (s l - s 0).toNat + (s (l + 1) - s l).toNat := by omega
          rw [hadd_len, 𝔛                   ]; congr 1
          apply 𝒬                rfl; intro j _; congr 1; omega
      have h1 := hgen m (le_refl m)
      rw [← Fin.sum_univ_eq_sum_range (fun r => ∑ j ∈ 𝒢            (s (r + 1) - s r).toNat, g (s r + (j : ℤ)))] at h1
      have hlen_pm : (s m - s 0).toNat = p.toNat * n := by
        rw [hp_eq]
        have heq : (n : ℤ) * p = ((p.toNat * n : ℕ) : ℤ) := by
          push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
        rw [heq, 𝓩                ]
      rw [hlen_pm] at h1; exact h1
    have hper_block : ∀ q : ℕ, ∑ x ∈ 𝒢            (q * n), g (s 0 + (x : ℤ)) =
        (q : ℤ) * ∑ i : Fin n, g i.val := by
      intro q
      have h1block : ∀ y : ℤ, ∑ x ∈ 𝒢            n, g (y + (x : ℤ)) = ∑ i : Fin n, g i.val := by
        intro y
        have hstep : ∀ x : ℕ, g (y + (x : ℤ)) = g ((y + (x : ℤ)) % (n : ℤ)) := by
          intro x
          have hdiv := 𝓑                     (y + (x : ℤ)) (n : ℤ)
          have hg_mul : ∀ t c : ℤ, g (t + c * (n : ℤ)) = g t := by
            intro t c
            induction c using Int.induction_on with
            | zero => simp
            | succ c ih => rw [show t + (↑c + 1) * (n : ℤ) = (t + ↑c * (n : ℤ)) + n by ring, hg_per, ih]
            | pred c ih =>
              have hback : g (t + (-(↑c : ℤ) - 1) * (n : ℤ)) = g ((t + (-(↑c : ℤ) - 1) * (n : ℤ)) + n) := (hg_per _).symm
              rw [hback, show t + (-(↑c : ℤ) - 1) * (n : ℤ) + n = t + (-(↑c : ℤ)) * (n : ℤ) by ring]; exact ih
          have heq : y + (x : ℤ) = (y + (x : ℤ)) % (n : ℤ) + ((y + (x : ℤ)) / (n : ℤ)) * (n : ℤ) := by linarith
          conv_lhs => rw [heq]; exact hg_mul _ _
        rw [← Fin.sum_univ_eq_sum_range (fun x => g (y + (x : ℤ)))]
        let sh : Fin n ≃ Fin n :=
          { toFun := fun x => ⟨((y + (x.val : ℤ)) % (n : ℤ)).toNat, by
              have := 𝒵               (y + x.val) (by omega : (n : ℤ) ≠ 0)
              have := 𝓎                  (y + x.val) hn_pos_z; omega⟩
            invFun := fun z => ⟨(((z.val : ℤ) - y) % (n : ℤ)).toNat, by
              have := 𝒵               ((z.val : ℤ) - y) (by omega : (n : ℤ) ≠ 0)
              have := 𝓎                  ((z.val : ℤ) - y) hn_pos_z; omega⟩
            left_inv := fun x => Fin.ext (by
              dsimp only
              have hx := x.isLt
              have h1 := 𝒵               (y + x.val) (by omega : (n : ℤ) ≠ 0)
              have h3 : ((((y + (x.val : ℤ)) % (n : ℤ)).toNat : ℤ) - y) % (n : ℤ) = (x.val : ℤ) := by
                rw [show (((y + (x.val : ℤ)) % (n : ℤ)).toNat : ℤ) = (y + (x.val : ℤ)) % (n : ℤ) by omega,
                  𝓣           , 𝓦            , ← 𝓣           , add_sub_cancel_left,
                  𝒿                 (𝒹                  _) (by omega)]
              rw [h3, 𝓩                ])
            right_inv := fun z => Fin.ext (by
              dsimp only
              have hz := z.isLt
              have h1 := 𝒵               ((z.val : ℤ) - y) (by omega : (n : ℤ) ≠ 0)
              have h3 : (y + ((((z.val : ℤ) - y) % (n : ℤ)).toNat : ℤ)) % (n : ℤ) = (z.val : ℤ) := by
                rw [show ((((z.val : ℤ) - y) % (n : ℤ)).toNat : ℤ) = ((z.val : ℤ) - y) % (n : ℤ) by omega,
                  𝓥           , 𝓦            , ← 𝓥           , add_sub_cancel,
                  𝒿                 (𝒹                  _) (by omega)]
              rw [h3, 𝓩                ]) }
        refine 𝔟                 sh _ _ (fun x => ?_)
        rw [hstep x.val]; congr 1
        show (y + (x.val : ℤ)) % (n : ℤ) = (((y + (x.val : ℤ)) % (n : ℤ)).toNat : ℤ)
        have := 𝒵               (y + x.val) (by omega : (n : ℤ) ≠ 0); omega
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, 𝔛                   , ih]
        have htail : ∑ x ∈ 𝒢            n, g (s 0 + ((q * n + x : ℕ) : ℤ)) = ∑ i : Fin n, g i.val := by
          have : ∀ x : ℕ, s 0 + ((q * n + x : ℕ) : ℤ) = (s 0 + (q * n : ℕ)) + (x : ℤ) := fun _ => by push_cast; ring
          simp_rw [this]; exact h1block _
        rw [htail]; push_cast; ring
    rw [hsum_r, hcont, hper_block p.toNat]
    have hp_toNat : (p.toNat : ℤ) = p := by omega
    rw [hp_toNat]
    have hΔ_expand : ∑ r : Fin m, (Δ r) * (Δ r - 1) = (∑ r : Fin m, (Δ r) ^ 2) - p * (n : ℤ) := by
      have h1 : ∀ r : Fin m, (Δ r) * (Δ r - 1) = (Δ r) ^ 2 - Δ r := fun _ => by ring
      simp_rw [h1]; rw [𝓚                     , hΔ_sum]
    rw [hΔ_expand]; ring
  set S_eA : ℤ := ∑ r : Fin m, eA r
  set eFz : ℤ := (eF : ℤ)
  have h1 : 2 * S_eA ≤ 2 * p * eFz - ∑ r : Fin m, (Δ r) ^ 2 := by
    have hmul : p * (2 * (∑ i : Fin n, g i.val) + (n : ℤ)) ≤ p * (2 * eFz) :=
      mul_le_mul_of_nonneg_left hE_bound (by omega)
    dsimp only [S_eA]; linarith only [htele_eA, hmul]
  have hcs : (p * (n : ℤ)) ^ 2 ≤ (m : ℤ) * ∑ r : Fin m, (Δ r) ^ 2 := by
    rw [← hΔ_sum]; exact sq_sum_le_card_mul_sum_sq_int Δ
  have h2 : 2 * (m : ℤ) * S_eA ≤ 2 * (m : ℤ) * p * eFz - (p * (n : ℤ)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1 (𝒹                  m)
    linarith only [hmul, hcs]
  have h3 : 2 * (m : ℤ) * (n : ℤ) ^ 2 * S_eA ≤ (m : ℤ) ^ 2 * eFz ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg (n : ℤ))
    have hsq : (m : ℤ) ^ 2 * eFz ^ 2 - (n : ℤ) ^ 2 * (2 * (m : ℤ) * p * eFz - (p * (n : ℤ)) ^ 2) =
        (p * (n : ℤ) ^ 2 - (m : ℤ) * eFz) ^ 2 := by ring
    have hsq0 : (0 : ℤ) ≤ (p * (n : ℤ) ^ 2 - (m : ℤ) * eFz) ^ 2 := sq_nonneg _
    linarith only [hmul, hsq, hsq0]
  have h4 : 50 * (n : ℤ) ^ 2 * S_eA < (m : ℤ) * (n : ℤ) ^ 4 := by
    have h5e_z : 5 * eFz < (n : ℤ) ^ 2 := by dsimp only [eFz]; exact_mod_cast h5e
    have heF_nn : (0 : ℤ) ≤ eFz := 𝒹                  _
    have h5e_sq : (5 * eFz) ^ 2 < ((n : ℤ) ^ 2) ^ 2 := by nlinarith only [h5e_z, heF_nn]
    have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
    have hmul50 : (m : ℤ) * (50 * (n : ℤ) ^ 2 * S_eA) < (m : ℤ) * ((m : ℤ) * (n : ℤ) ^ 4) := by
      have hL : (m : ℤ) * (50 * (n : ℤ) ^ 2 * S_eA) = 25 * (2 * (m : ℤ) * (n : ℤ) ^ 2 * S_eA) := by ring
      have hR : 25 * ((m : ℤ) ^ 2 * eFz ^ 2) = (m : ℤ) ^ 2 * (5 * eFz) ^ 2 := by ring
      have hm2 : (0 : ℤ) < (m : ℤ) ^ 2 := sq_pos_of_pos hm_pos
      have hlt := mul_lt_mul_of_pos_left h5e_sq hm2
      have hR2 : (m : ℤ) ^ 2 * ((n : ℤ) ^ 2) ^ 2 = (m : ℤ) * ((m : ℤ) * (n : ℤ) ^ 4) := by ring
      linarith only [h3, hL, hR, hlt, hR2]
    exact lt_of_mul_lt_mul_left hmul50 hm_pos.le
  have hsum_gt : (m : ℤ) * (n : ℤ) ^ 2 < 50 * S_eA := by
    have hne : (𝒞           : Finset (Fin m)).Nonempty := by rw [𝔊                       ]; exact ⟨⟨0, by omega⟩⟩
    have hlt := 𝓮                             hne (fun r _ => heA_gt r)
    rw [𝒲               , 𝒳               , 𝓫               , nsmul_eq_mul, ← 𝒽             ] at hlt
    exact hlt
  have hcontra : (m : ℤ) * (n : ℤ) ^ 4 < 50 * (n : ℤ) ^ 2 * S_eA := by
    have hn2_pos : (0 : ℤ) < (n : ℤ) ^ 2 := sq_pos_of_pos hn_pos_z
    have hmul := mul_lt_mul_of_pos_left hsum_gt hn2_pos
    have hL : (n : ℤ) ^ 2 * ((m : ℤ) * (n : ℤ) ^ 2) = (m : ℤ) * (n : ℤ) ^ 4 := by ring
    have hR : (n : ℤ) ^ 2 * (50 * S_eA) = 50 * (n : ℤ) ^ 2 * S_eA := by ring
    linarith only [hmul, hL, hR]
  linarith only [h4, hcontra]

theorem not_hom_andrasfai {V : Type} [Fintype V] (G : SimpleGraph V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ 𝒩            V →
      50 * (G.induce V').edgeSet.ncard > 𝒩            V ^ 2)
    (h5e_rule : ∀ H : SimpleGraph V, H.CliqueFree 3 →
      (∀ V' : Set V, 2 * V'.ncard + 1 ≥ 𝒩            V →
        50 * (H.induce V').edgeSet.ncard > 𝒩            V ^ 2) →
      5 * H.edgeSet.ncard < 𝒩            V ^ 2)
    (d : ℕ) (hd : 1 ≤ d) (φ : V → Fin (3 * d - 1))
    (hφ : ∀ u v : V, G.Adj u v →
      d ≤ ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) ∧
      ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) < 2 * d) :
    False := by
  classical
  let N := 3 * d - 1
  set n := 𝒩            V
  set k := n / 2
  have hN2 : 2 ≤ N := by omega
  -- If n <= 1, V' = ∅ contradicts hH
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have h0 := hH (∅ : Set V) (by simp; omega)
    have hemp : (G.induce (∅ : Set V)).edgeSet.ncard = 0 := by
      have h1 := two_mul_induce_edgeSet_ncard G (∅ : Finset V)
      rw [𝔩               , 𝕌               ] at h1; omega
    omega
  have hk1 : 1 ≤ k := by omega
  -- Step 1: Pass to the complete And(d)-blowup Gfull >= G
  let adjFull : V → V → Prop := fun u v =>
    d ≤ ((φ v).val + N - (φ u).val) % N ∧ ((φ v).val + N - (φ u).val) % N < 2 * d
  have hadj_symm : ∀ u v : V, adjFull u v → adjFull v u := by
    intro u v ⟨hlo, hhi⟩
    have hu : (φ u).val < N := (φ u).isLt
    have hv : (φ v).val < N := (φ v).isLt
    dsimp only [adjFull]
    by_cases hle : (φ u).val ≤ (φ v).val
    · have h1 : ((φ v).val + N - (φ u).val) % N = (φ v).val - (φ u).val := by
        rw [show (φ v).val + N - (φ u).val = ((φ v).val - (φ u).val) + N by omega,
          𝒷                , 𝒪                (by omega)]
      have h2 : ((φ u).val + N - (φ v).val) % N = N - ((φ v).val - (φ u).val) := by
        rw [show (φ u).val + N - (φ v).val = N - ((φ v).val - (φ u).val) by omega,
          𝒪                (by omega)]
      omega
    · have h1 : ((φ v).val + N - (φ u).val) % N = (φ v).val + N - (φ u).val :=
        𝒪                (by omega)
      have h2 : ((φ u).val + N - (φ v).val) % N = (φ u).val - (φ v).val := by
        rw [show (φ u).val + N - (φ v).val = ((φ u).val - (φ v).val) + N by omega,
          𝒷                , 𝒪                (by omega)]
      omega
  have hadj_irrefl : ∀ u : V, ¬ adjFull u u := by
    intro u ⟨hlo, _⟩
    have hu : (φ u).val < N := (φ u).isLt
    have h0 : ((φ u).val + N - (φ u).val) % N = 0 := by
      rw [show (φ u).val + N - (φ u).val = N by omega, 𝔅           ]
    omega
  let Gfull : SimpleGraph V :=
    { Adj := adjFull
      symm := ⟨fun _ _ h => hadj_symm _ _ h⟩
      loopless := ⟨hadj_irrefl⟩ }
  have hGGfull : ∀ u v : V, G.Adj u v → Gfull.Adj u v := by
    intro u v h; exact hφ u v h
  have hGfull_TF : Gfull.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := 𝓜.mp                    hs.2
    have h1 : Gfull.Adj a b := hs.1 (by simp) (by simp) hab
    have h2 : Gfull.Adj b c := hs.1 (by simp) (by simp) hbc
    have h3 : Gfull.Adj c a := hs.1 (by simp) (by simp) hac.symm
    have ha := (φ a).isLt; have hb := (φ b).isLt; have hc := (φ c).isLt
    set x := ((φ b).val + N - (φ a).val) % N
    set y := ((φ c).val + N - (φ b).val) % N
    set z := ((φ a).val + N - (φ c).val) % N
    have hmod : (x + y + z) % N = 0 := by
      have hsum : ((φ b).val + N - (φ a).val) + ((φ c).val + N - (φ b).val) +
          ((φ a).val + N - (φ c).val) = 3 * N := by omega
      have h1' : (x + y + z) % N =
          (((φ b).val + N - (φ a).val) + ((φ c).val + N - (φ b).val) +
            ((φ a).val + N - (φ c).val)) % N := by
        dsimp only [x, y, z]; simp [𝓿          ]
      rw [h1', hsum]; exact Nat.mul_mod_left 3 N
    have hlo : 3 * d ≤ x + y + z := by omega
    have hhi : x + y + z + 3 ≤ 6 * d := by omega
    have hdiv : N ∣ (x + y + z) := Nat.dvd_of_mod_eq_zero hmod
    obtain ⟨q, hq⟩ := hdiv
    have hN_eq : N + 1 = 3 * d := by omega
    have hq1 : 1 < q := by nlinarith only [hq, hlo, hN_eq]
    have hq2 : q < 2 := by nlinarith only [hq, hhi, hN_eq, hd]
    omega
  have hGfull_H : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ n →
      50 * (Gfull.induce V').edgeSet.ncard > n ^ 2 := by
    intro V' hV'
    have hG_gt := hH V' hV'
    have hmono : (G.induce V').edgeSet.ncard ≤ (Gfull.induce V').edgeSet.ncard := by
      have h1 := two_mul_induce_edgeSet_ncard G V'.toFinset
      have h2 := two_mul_induce_edgeSet_ncard Gfull V'.toFinset
      rw [Set.coe_toFinset] at h1 h2
      have hle : ∑ u ∈ V'.toFinset, #(V'.toFinset.filter (G.Adj u)) ≤
          ∑ u ∈ V'.toFinset, #(V'.toFinset.filter (Gfull.Adj u)) :=
        𝒾                 (fun u _ => 𝒯                   (fun v hv => by
          have hv' := 𝒜.mp                 hv
          exact 𝒜.mpr                 ⟨hv'.1, hGGfull u v hv'.2⟩))
      omega
    omega
  have h5e : 5 * Gfull.edgeSet.ncard < n ^ 2 := h5e_rule Gfull hGfull_TF hGfull_H
  -- Step 2: Cyclic ordering e : Fin n ≃ V sorted by φ, lifted to ℤ
  obtain ⟨e, he_mono⟩ := exists_sorted_equiv (fun u : V => (φ u).val)
  have hn_pos_z : (0 : ℤ) < (n : ℤ) := by omega
  have hN_pos_z : (0 : ℤ) < (N : ℤ) := by omega
  let v : ℤ → V := fun x => e ⟨(x % (n : ℤ)).toNat, by
    have h1 := 𝒵               x (by omega : (n : ℤ) ≠ 0)
    have h2 := 𝓎                  x hn_pos_z
    omega⟩
  have hv_per : ∀ x : ℤ, v (x + n) = v x := by
    intro x; dsimp only [v]; congr 1; apply Fin.ext; simp [𝓧                 ]
  have hv_inj_mod : ∀ x y : ℤ, v x = v y ↔ x % (n : ℤ) = y % (n : ℤ) := by
    intro x y
    dsimp only [v]
    constructor
    · intro h
      have h1 := congrArg Fin.val (e.injective h)
      dsimp only at h1
      have hx0 := 𝒵               x (by omega : (n : ℤ) ≠ 0)
      have hy0 := 𝒵               y (by omega : (n : ℤ) ≠ 0)
      omega
    · intro h; congr 1; apply Fin.ext; simp [h]
  let w : ℕ → ℕ := fun r => #(𝒞.filter           (fun u : V => (φ u).val = r))
  let P : ℕ → ℕ := fun r => ∑ i ∈ 𝒢            r, w i
  have hP0 : P 0 = 0 := by simp [P]
  have hPN : P N = n := by
    dsimp only [P, w, n]
    have hbij : ∑ i ∈ 𝒢            N, #(𝒞.filter           (fun u : V => (φ u).val = i)) =
        ∑ r : Fin N, #(𝒞.filter           (fun u : V => φ u = r)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply 𝒬                rfl; intro r _
      congr 1; ext u; simp [Fin.ext_iff]
    rw [hbij, ← 𝒳               , 𝕢                                 (f := φ) (t := 𝒞          )
      (fun _ _ => 𝒦               _)]
  have hP_mono : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → P r₁ ≤ P r₂ := fun r₁ r₂ h =>
    𝕆                           (𝔧                 h)
  have hP_lt_card : ∀ r : ℕ, r ≤ N → P r = #(𝒞.filter           (fun i : Fin n => (φ (e i)).val < r)) := by
    intro r _
    induction r with
    | zero => simp [P]
    | succ r ih =>
      rw [show P (r + 1) = P r + w r by dsimp only [P]; rw [𝓵                    ]]
      rw [ih (by omega)]
      have hsplit : 𝒞.filter           (fun i : Fin n => (φ (e i)).val < r + 1) =
          𝒞.filter           (fun i : Fin n => (φ (e i)).val < r) ∪
          𝒞.filter           (fun i : Fin n => (φ (e i)).val = r) := by
        ext i; simp only [𝓠               , 𝒜                , 𝒦              , true_and]; omega
      have hdisj : Disjoint (𝒞.filter           (fun i : Fin n => (φ (e i)).val < r))
          (𝒞.filter           (fun i : Fin n => (φ (e i)).val = r)) := by
        rw [𝓁                   ]; intro i h1 h2
        have a1 := (𝒜.mp                 h1).2; have a2 := (𝒜.mp                 h2).2; omega
      rw [hsplit, 𝒰                             hdisj]
      congr 1
      dsimp only [w]
      refine 𝓃               (fun u _ => e.symm u) ?_ ?_ ?_
      · intro u hu; simp only [𝒜                , 𝒦              , true_and] at hu ⊢; simp [hu]
      · intro u₁ _ u₂ _ h; exact e.symm.injective h
      · intro i hi; exact ⟨e i, by simpa using hi, e.symm_apply_apply i⟩
  have hP_interval : ∀ i : Fin n, P (φ (e i)).val ≤ i.val ∧ i.val < P ((φ (e i)).val + 1) := by
    intro i
    set r := (φ (e i)).val
    have hrN : r < N := (φ (e i)).isLt
    constructor
    · -- Every j < P r? No: every j with key (e j) < r must satisfy j < i!
      have hsub : 𝒞.filter           (fun j : Fin n => (φ (e j)).val < r) ⊆
          𝒞.filter           (fun j : Fin n => j.val < i.val) := by
        intro j hj
        have hjr : (φ (e j)).val < r := (𝒜.mp                 hj).2
        apply 𝒜.mpr                ; refine ⟨𝒦               _, ?_⟩
        by_contra hge
        have hle : i ≤ j := Fin.le_def.mpr (by omega)
        have := he_mono i j hle; omega
      have h1 := hP_lt_card r (by omega)
      have h2 := 𝒯                   hsub
      have h3 : #(𝒞.filter           (fun j : Fin n => j.val < i.val)) = i.val := by
        refine (𝓃               (fun (j : Fin n) _ => j.val) ?_ ?_ ?_).trans (𝒻                 i.val)
        · intro j hj; exact 𝒥.mpr                (𝒜.mp                 hj).2
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro m hm; exact ⟨⟨m, by have := 𝒥.mp                hm; omega⟩,
            𝒜.mpr                 ⟨𝒦               _, 𝒥.mp                hm⟩, rfl⟩
      omega
    · -- Every j <= i has key (e j) <= r < r + 1!
      have hsub : 𝒞.filter           (fun j : Fin n => j.val ≤ i.val) ⊆
          𝒞.filter           (fun j : Fin n => (φ (e j)).val < r + 1) := by
        intro j hj
        have hle : j ≤ i := Fin.le_def.mpr (𝒜.mp                 hj).2
        have := he_mono j i hle
        exact 𝒜.mpr                 ⟨𝒦               _, by omega⟩
      have h1 := hP_lt_card (r + 1) (by omega)
      have h2 := 𝒯                   hsub
      have h3 : #(𝒞.filter           (fun j : Fin n => j.val ≤ i.val)) = i.val + 1 := by
        refine (𝓃               (fun (j : Fin n) _ => j.val) ?_ ?_ ?_).trans (𝒻                 (i.val + 1))
        · intro j hj; exact 𝒥.mpr                (by have := (𝒜.mp                 hj).2; omega)
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro m hm; exact ⟨⟨m, by have := 𝒥.mp                hm; have := i.isLt; omega⟩,
            𝒜.mpr                 ⟨𝒦               _, by have := 𝒥.mp                hm; dsimp only; omega⟩, rfl⟩
      omega
  let PZ : ℤ → ℤ := fun r => (r / (N : ℤ)) * (n : ℤ) + (P ((r % (N : ℤ)).toNat) : ℤ)
  have hPZ_per : ∀ r : ℤ, PZ (r + N) = PZ r + n := by
    intro r; dsimp only [PZ]
    rw [𝔓                         (dvd_refl _), 𝔰             (by omega : (N : ℤ) ≠ 0), 𝓧                 ]
    ring
  have hPZ_mono : ∀ r₁ r₂ : ℤ, r₁ ≤ r₂ → PZ r₁ ≤ PZ r₂ := by
    intro r₁ r₂ hle
    dsimp only [PZ]
    have hq_le : r₁ / (N : ℤ) ≤ r₂ / (N : ℤ) := 𝔮                hN_pos_z hle
    rcases eq_or_lt_of_le hq_le with hq | hq
    · rw [hq]
      have hm1 := 𝒵               r₁ (by omega : (N : ℤ) ≠ 0)
      have hm2 := 𝒵               r₂ (by omega : (N : ℤ) ≠ 0)
      have hdiv1 := 𝓑                     r₁ (N : ℤ)
      have hdiv2 := 𝓑                     r₂ (N : ℤ)
      rw [hq] at hdiv1
      have hm_le : (r₁ % (N : ℤ)).toNat ≤ (r₂ % (N : ℤ)).toNat := by omega
      have := hP_mono _ _ hm_le; omega
    · have hm1_lt : (r₁ % (N : ℤ)).toNat < N := by
        have := 𝓎                  r₁ hN_pos_z
        have := 𝒵               r₁ (by omega : (N : ℤ) ≠ 0); omega
      have hP1 : P ((r₁ % (N : ℤ)).toNat) ≤ n := by rw [← hPN]; exact hP_mono _ _ (by omega)
      have hstep : (r₁ / (N : ℤ) + 1) * (n : ℤ) ≤ (r₂ / (N : ℤ)) * (n : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hP2 : (0 : ℤ) ≤ (P ((r₂ % (N : ℤ)).toNat) : ℤ) := 𝒹                  _
      linarith
  let partOf : ℤ → ℤ := fun x => (x / (n : ℤ)) * (N : ℤ) + ((φ (v x)).val : ℤ)
  have hpart_per : ∀ x : ℤ, partOf (x + n) = partOf x + N := by
    intro x; dsimp only [partOf]
    rw [hv_per, 𝔓                         (dvd_refl _), 𝔰             (by omega : (n : ℤ) ≠ 0)]
    ring
  have hpart_mono : ∀ x y : ℤ, x ≤ y → partOf x ≤ partOf y := by
    intro x y hle
    dsimp only [partOf]
    have hq_le : x / (n : ℤ) ≤ y / (n : ℤ) := 𝔮                hn_pos_z hle
    rcases eq_or_lt_of_le hq_le with hq | hq
    · rw [hq]
      have hx0 := 𝒵               x (by omega : (n : ℤ) ≠ 0)
      have hy0 := 𝒵               y (by omega : (n : ℤ) ≠ 0)
      have hdx := 𝓑                     x (n : ℤ)
      have hdy := 𝓑                     y (n : ℤ)
      rw [hq] at hdx
      have hlt_x := 𝓎                  x hn_pos_z
      have hlt_y := 𝓎                  y hn_pos_z
      have hfin : (⟨(x % (n : ℤ)).toNat, by omega⟩ : Fin n) ≤ ⟨(y % (n : ℤ)).toNat, by omega⟩ :=
        Fin.le_def.mpr (by dsimp only; omega)
      have hm := he_mono _ _ hfin
      dsimp only [v]
      omega
    · have hxN : (φ (v x)).val < N := (φ (v x)).isLt
      have hstep : (x / (n : ℤ) + 1) * (N : ℤ) ≤ (y / (n : ℤ)) * (N : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hy0 : (0 : ℤ) ≤ ((φ (v y)).val : ℤ) := 𝒹                  _
      linarith
  have hpart_int : ∀ x : ℤ, PZ (partOf x) ≤ x ∧ x < PZ (partOf x + 1) := by
    intro x
    set q := x / (n : ℤ)
    have hdx := 𝓑                     x (n : ℤ)
    have hx0 := 𝒵               x (by omega : (n : ℤ) ≠ 0)
    have hxlt := 𝓎                  x hn_pos_z
    let i : Fin n := ⟨(x % (n : ℤ)).toNat, by omega⟩
    have hi_val : (i.val : ℤ) = x % (n : ℤ) := by dsimp only [i]; omega
    have hvx : v x = e i := rfl
    have ⟨hlo, hhi⟩ := hP_interval i
    set r := (φ (e i)).val
    have hrN : r < N := (φ (e i)).isLt
    have hPZ_r : PZ (partOf x) = q * (n : ℤ) + (P r : ℤ) := by
      dsimp only [PZ, partOf, q, r]
      rw [hvx]
      have hdiv : ((x / (n : ℤ)) * (N : ℤ) + ((φ (e i)).val : ℤ)) / (N : ℤ) = x / (n : ℤ) := by
        rw [𝔗                        (dvd_mul_left _ _), 𝔂                   _ (by omega : (N : ℤ) ≠ 0),
          𝔜                      (𝒹                  _) (by omega), add_zero]
      have hmod : ((x / (n : ℤ)) * (N : ℤ) + ((φ (e i)).val : ℤ)) % (N : ℤ) = ((φ (e i)).val : ℤ) := by
        rw [𝓥           , 𝓪                , zero_add, 𝓦            ,
          𝒿                 (𝒹                  _) (by omega)]
      rw [hdiv, hmod, 𝓩                ]
    have hPZ_r1 : PZ (partOf x + 1) = q * (n : ℤ) + (P (r + 1) : ℤ) := by
      by_cases htop : r + 1 < N
      · have htop' : ((φ (e i)).val : ℤ) + 1 < (N : ℤ) := by dsimp only [r] at htop; omega
        have hdiv0 : (((φ (e i)).val : ℤ) + 1) / (N : ℤ) = 0 := 𝔜                      (by omega) htop'
        have hmod0 : (((φ (e i)).val : ℤ) + 1) % (N : ℤ) = ((φ (e i)).val : ℤ) + 1 := 𝒿                 (by omega) htop'
        dsimp only [PZ, partOf, q, r]
        rw [hvx, add_assoc]
        have hdiv : ((x / (n : ℤ)) * (N : ℤ) + (((φ (e i)).val : ℤ) + 1)) / (N : ℤ) = x / (n : ℤ) := by
          rw [𝔗                        (dvd_mul_left _ _), 𝔂                   _ (by omega : (N : ℤ) ≠ 0),
            hdiv0, add_zero]
        have hmod : ((x / (n : ℤ)) * (N : ℤ) + (((φ (e i)).val : ℤ) + 1)) % (N : ℤ) = (((φ (e i)).val : ℤ) + 1) := by
          rw [𝓥           , 𝓪                , zero_add, 𝓦            , hmod0]
        rw [hdiv, hmod, show (((φ (e i)).val : ℤ) + 1).toNat = (φ (e i)).val + 1 by omega]
      · have hr_eq : r + 1 = N := by omega
        have hr_eq_z : ((φ (e i)).val : ℤ) + 1 = (N : ℤ) := by dsimp only [r] at hr_eq; exact_mod_cast hr_eq
        have heq : partOf x + 1 = (q + 1) * (N : ℤ) := by
          dsimp only [partOf, q]; rw [hvx]; linarith
        rw [heq]
        dsimp only [PZ]
        rw [𝔂                   _ (by omega : (N : ℤ) ≠ 0), 𝓪                , Int.toNat_zero,
          hP0, hr_eq, hPN]
        push_cast; ring
    rw [hPZ_r, hPZ_r1]
    have hx_eq : x = q * (n : ℤ) + (i.val : ℤ) := by dsimp only [q]; linarith
    omega
  -- Define lifted non-neighbor map f : ℤ -> ℤ
  let f : ℤ → ℤ := fun x => PZ (partOf x + d)
  have hf_mono : ∀ x y : ℤ, x ≤ y → f x ≤ f y := fun x y h => hPZ_mono _ _ (by have := hpart_mono x y h; omega)
  have hf_per : ∀ x : ℤ, f (x + n) = f x + n := by
    intro x; dsimp only [f]; rw [hpart_per, show partOf x + N + d = (partOf x + d) + N by ring, hPZ_per]
  have hf_gt : ∀ x : ℤ, x < f x := by
    intro x
    have h1 := (hpart_int x).2
    have h2 : PZ (partOf x + 1) ≤ PZ (partOf x + d) := hPZ_mono _ _ (by omega)
    exact lt_of_lt_of_le h1 h2
  -- Independent-half check: f x <= x + k - 1 for all x
  have hf_le : ∀ x : ℤ, f x ≤ x + k - 1 := by
    intro x
    by_contra hgt
    push Not at hgt
    let A : Finset V := (𝒢            k).image (fun j : ℕ => v (x + (j : ℤ)))
    have hAcard : #A = k := by
      rw [𝓈                         , 𝒻                ]
      intro a ha b hb hab
      have ha' := 𝒥.mp                ha; have hb' := 𝒥.mp                hb
      have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp hab) (by omega) (by omega)
      omega
    have hAindep : ∀ u ∈ A, ∀ w' ∈ A, ¬ Gfull.Adj u w' := by
      intro u hu w' hw' hadj
      obtain ⟨a, ha, rfl⟩ := 𝒸.mp                hu
      obtain ⟨b, hb, rfl⟩ := 𝒸.mp                hw'
      have ha' := 𝒥.mp                ha; have hb' := 𝒥.mp                hb
      have hbd : ∀ j : ℕ, j < k → partOf x ≤ partOf (x + (j : ℤ)) ∧ partOf (x + (j : ℤ)) < partOf x + d := by
        intro j hj
        refine ⟨hpart_mono x (x + j) (by omega), ?_⟩
        by_contra hge
        push Not at hge
        have h1 : PZ (partOf x + d) ≤ PZ (partOf (x + j)) := hPZ_mono _ _ hge
        have h2 := (hpart_int (x + j)).1
        dsimp only [f] at hgt; omega
      have hpa := hbd a ha'; have hpb := hbd b hb'
      -- Now |partOf (x+b) - partOf (x+a)| < d, contradicting Gfull.Adj!
      have hmod_eq : ∀ y : ℤ, ((partOf y) % (N : ℤ)) = ((φ (v y)).val : ℤ) := by
        intro y; dsimp only [partOf]
        rw [𝓥           , 𝓪                , zero_add, 𝓦            , 𝒿                 (𝒹                  _) (by have := (φ (v y)).isLt; omega)]
      have hdiff_mod : ((((φ (v (x + b))).val + N - (φ (v (x + a))).val) % N : ℕ) : ℤ) =
          (partOf (x + b) - partOf (x + a)) % (N : ℤ) := by
        have h1 : (((φ (v (x + b))).val + N - (φ (v (x + a))).val : ℕ) : ℤ) =
            ((φ (v (x + b))).val : ℤ) - ((φ (v (x + a))).val : ℤ) + (N : ℤ) := by
          have := (φ (v (x + a))).isLt; omega
        rw [𝓴               , h1, 𝓧                 , ← hmod_eq (x + b), ← hmod_eq (x + a),
          ← 𝓣           ]
      have ⟨hlo, hhi⟩ := hadj
      have hlo_z : (d : ℤ) ≤ (partOf (x + b) - partOf (x + a)) % (N : ℤ) := by
        rw [← hdiff_mod]; exact_mod_cast hlo
      have hhi_z : (partOf (x + b) - partOf (x + a)) % (N : ℤ) < (2 * d : ℤ) := by
        rw [← hdiff_mod]; exact_mod_cast hhi
      by_cases hab_le : partOf (x + a) ≤ partOf (x + b)
      · have hmod0 : (partOf (x + b) - partOf (x + a)) % (N : ℤ) = partOf (x + b) - partOf (x + a) :=
          𝒿                 (by omega) (by omega)
        omega
      · have hmod0 : (partOf (x + b) - partOf (x + a)) % (N : ℤ) = partOf (x + b) - partOf (x + a) + N := by
          have := 𝓧                  (partOf (x + b) - partOf (x + a)) (N : ℤ)
          rw [← this, 𝒿                 (by omega) (by omega)]
        omega
    have h50 := hGfull_H (A : Set V) (by rw [𝓢                   , hAcard]; omega)
    have h0 : 2 * (Gfull.induce (A : Set V)).edgeSet.ncard = 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      apply 𝓙                 ; intro u hu
      rw [𝓗                  , 𝓂                         ]
      intro w' hw'; exact hAindep u hu w' hw'
    omega
  -- Step 3: Exact equivalence Gfull.Adj (v x) (v y) ↔ f x ≤ y for all x ≤ y ≤ x + k
  have hadj_iff : ∀ x y : ℤ, x ≤ y → y ≤ x + k → (Gfull.Adj (v x) (v y) ↔ f x ≤ y) := by
    intro x y hxy hyx
    have hrx_le : partOf x ≤ partOf y := hpart_mono x y hxy
    have hfy_le : partOf y < partOf x + 2 * d := by
      by_contra hge
      push Not at hge
      have h1 : PZ ((partOf x + 1) + N) ≤ PZ (partOf y + d) := hPZ_mono _ _ (by omega)
      rw [hPZ_per] at h1
      have h2 := (hpart_int x).2
      have h3 := hf_le y
      dsimp only [f] at h3
      omega
    have hf_iff : f x ≤ y ↔ partOf x + d ≤ partOf y := by
      constructor
      · intro hfy
        by_contra hlt
        have h1 : PZ (partOf y + 1) ≤ PZ (partOf x + d) := hPZ_mono _ _ (by omega)
        have h2 := (hpart_int y).2
        dsimp only [f] at hfy; omega
      · intro hge
        have h1 : PZ (partOf x + d) ≤ PZ (partOf y) := hPZ_mono _ _ hge
        have h2 := (hpart_int y).1
        dsimp only [f]; omega
    rw [hf_iff]
    have hmod_eq : ∀ z : ℤ, ((partOf z) % (N : ℤ)) = ((φ (v z)).val : ℤ) := by
      intro z; dsimp only [partOf]
      rw [𝓥           , 𝓪                , zero_add, 𝓦            , 𝒿                 (𝒹                  _) (by have := (φ (v z)).isLt; omega)]
    have hdiff_mod : ((((φ (v y)).val + N - (φ (v x)).val) % N : ℕ) : ℤ) = partOf y - partOf x := by
      have h1 : (((φ (v y)).val + N - (φ (v x)).val : ℕ) : ℤ) =
          ((φ (v y)).val : ℤ) - ((φ (v x)).val : ℤ) + (N : ℤ) := by
        have := (φ (v x)).isLt; omega
      rw [𝓴               , h1, 𝓧                 , ← hmod_eq y, ← hmod_eq x, ← 𝓣           ,
        𝒿                 (by omega) (by omega)]
    dsimp only [Gfull, adjFull]
    constructor
    · rintro ⟨hlo, _⟩
      have hlo_z : (d : ℤ) ≤ partOf y - partOf x := by rw [← hdiff_mod]; exact_mod_cast hlo
      omega
    · intro hge
      constructor
      · have : (d : ℤ) ≤ ((((φ (v y)).val + N - (φ (v x)).val) % N : ℕ) : ℤ) := by omega
        exact_mod_cast this
      · have : ((((φ (v y)).val + N - (φ (v x)).val) % N : ℕ) : ℤ) < (2 * d : ℤ) := by omega
        exact_mod_cast this
  -- Step 4: Exact edge count bound 2 * ∑_{x ∈ Fin n} (x + k - f x) + n <= 2 * e(Gfull)
  let g : ℤ → ℤ := fun x => x + k - f x
  have hg_per : ∀ x : ℤ, g (x + n) = g x := by intro x; dsimp only [g]; rw [hf_per]; ring
  have hg_pos : ∀ x : ℤ, 1 ≤ g x := fun x => by dsimp only [g]; have := hf_le x; omega
  have hE_bound : 2 * (∑ i : Fin n, g (i.val : ℤ)) + (n : ℤ) ≤ 2 * (Gfull.edgeSet.ncard : ℤ) := by
    have h2e : 2 * Gfull.edgeSet.ncard = ∑ i : Fin n, #(𝒞.filter           (Gfull.Adj (e i))) := by
      have hcard : Gfull.edgeSet.ncard = #Gfull.edgeFinset := by
        rw [SimpleGraph.edgeFinset, 𝒶                          ]
      rw [hcard, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
      rw [← Equiv.sum_comp e (fun u => Gfull.degree u)]
      apply 𝒬                rfl; intro i _
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset]; congr 1; ext u; simp
    -- For each i : Fin n, partition neighbors of v(i) into Fwd, Bwd, Ant (all pairwise disjoint!)
    let Fwd : Fin n → Finset V := fun i =>
      ((𝒢            (k - 1)).filter (fun t => Gfull.Adj (v i.val) (v (i.val + (t + 1 : ℕ))))).image
        (fun t => v (i.val + (t + 1 : ℕ)))
    let Bwd : Fin n → Finset V := fun i =>
      ((𝒢            (k - 1)).filter (fun t => Gfull.Adj (v i.val) (v (i.val - (t + 1 : ℕ))))).image
        (fun t => v (i.val - (t + 1 : ℕ)))
    have hper_deg : ∀ i : Fin n,
        #(Fwd i) + #(Bwd i) + 1 ≤ #(𝒞.filter           (Gfull.Adj (e i))) := by
      intro i
      have hvi : v i.val = e i := by
        dsimp only [v]; congr 1; apply Fin.ext; dsimp only
        rw [𝒿                 (𝒹                  _) (by omega), 𝓩                ]
      have hFsub : Fwd i ⊆ 𝒞.filter           (Gfull.Adj (e i)) := by
        intro u hu
        obtain ⟨t, ht, rfl⟩ := 𝒸.mp                hu
        exact 𝒜.mpr                 ⟨𝒦               _, by rw [← hvi]; exact (𝒜.mp                 ht).2⟩
      have hBsub : Bwd i ⊆ 𝒞.filter           (Gfull.Adj (e i)) := by
        intro u hu
        obtain ⟨t, ht, rfl⟩ := 𝒸.mp                hu
        exact 𝒜.mpr                 ⟨𝒦               _, by rw [← hvi]; exact (𝒜.mp                 ht).2⟩
      have hAnt_mem : v (i.val + k) ∈ 𝒞.filter           (Gfull.Adj (e i)) := by
        apply 𝒜.mpr                ; refine ⟨𝒦               _, ?_⟩
        rw [← hvi, hadj_iff i.val (i.val + k) (by omega) (le_refl _)]
        have := hf_le i.val; omega
      have hdisj_FB : Disjoint (Fwd i) (Bwd i) := by
        rw [𝓁                   ]; intro u huF huB
        obtain ⟨t, ht, rfl⟩ := 𝒸.mp                huF
        obtain ⟨s, hs, heq⟩ := 𝒸.mp                huB
        have ht' := 𝒥.mp                (𝒜.mp                 ht).1
        have hs' := 𝒥.mp                (𝒜.mp                 hs).1
        have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp heq.symm) (by omega) (by omega)
        omega
      have hAnt_notF : v (i.val + k) ∉ Fwd i := by
        intro hmem
        obtain ⟨t, ht, heq⟩ := 𝒸.mp                hmem
        have ht' := 𝒥.mp                (𝒜.mp                 ht).1
        have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp heq.symm) (by omega) (by omega)
        omega
      have hAnt_notB : v (i.val + k) ∉ Bwd i := by
        intro hmem
        obtain ⟨t, ht, heq⟩ := 𝒸.mp                hmem
        have ht' := 𝒥.mp                (𝒜.mp                 ht).1
        have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp heq.symm) (by omega) (by omega)
        omega
      have hcard_union : #(insert (v (i.val + k)) (Fwd i ∪ Bwd i)) = #(Fwd i) + #(Bwd i) + 1 := by
        rw [𝓇                            (by simp [hAnt_notF, hAnt_notB]),
          𝒰                             hdisj_FB]
      rw [← hcard_union]
      exact 𝒯                   (𝓭                    hAnt_mem (𝓻                   hFsub hBsub))
    have hFwd_card : ∀ i : Fin n, (#(Fwd i) : ℤ) = g i.val := by
      intro i
      have hinj : 𝔭         (fun t : ℕ => v (i.val + (t + 1 : ℕ)))
          ((𝒢            (k - 1)).filter (fun t => Gfull.Adj (v i.val) (v (i.val + (t + 1 : ℕ))))) := by
        intro a ha b hb hab
        have ha' := 𝒥.mp                (𝒜.mp                 ha).1
        have hb' := 𝒥.mp                (𝒜.mp                 hb).1
        have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp hab) (by omega) (by omega)
        omega
      rw [𝓈                          hinj]
      have hbij : #((𝒢            (k - 1)).filter (fun t => Gfull.Adj (v i.val) (v (i.val + (t + 1 : ℕ))))) =
          (g i.val).toNat := by
        have hf_gt_i := hf_gt i.val
        have hf_le_i := hf_le i.val
        refine (𝓃               (fun t _ => ((i.val + (t + 1 : ℕ)) - f i.val).toNat) ?_ ?_ ?_).trans
          (𝒻                 (g i.val).toNat)
        · intro t ht
          have ht' := 𝒜.mp                 ht
          have htr := 𝒥.mp                ht'.1
          have hge := (hadj_iff i.val (i.val + (t + 1 : ℕ)) (by omega) (by omega)).mp ht'.2
          exact 𝒥.mpr                (by dsimp only [g]; omega)
        · intro a ha b hb heq
          have ha' := 𝒜.mp                 ha; have hb' := 𝒜.mp                 hb
          have har := 𝒥.mp                ha'.1; have hbr := 𝒥.mp                hb'.1
          have hga := (hadj_iff i.val (i.val + (a + 1 : ℕ)) (by omega) (by omega)).mp ha'.2
          have hgb := (hadj_iff i.val (i.val + (b + 1 : ℕ)) (by omega) (by omega)).mp hb'.2
          omega
        · intro m hm
          have hmr := 𝒥.mp                hm
          set t := (f i.val + m - i.val - 1).toNat
          refine ⟨t, 𝒜.mpr                 ⟨𝒥.mpr                (by dsimp only [g] at hmr; omega), ?_⟩, ?_⟩
          · rw [hadj_iff i.val (i.val + (t + 1 : ℕ)) (by omega) (by dsimp only [g] at hmr; omega)]
            dsimp only [t]; omega
          · dsimp only [t]; omega
      rw [hbij]; have := hg_pos i.val; omega
    have hBwd_sum : ∑ i : Fin n, #(Bwd i) = ∑ i : Fin n, #(Fwd i) := by
      have hcardB : ∀ i : Fin n, #(Bwd i) =
          #((𝒢            (k - 1)).filter (fun t => Gfull.Adj (v i.val) (v (i.val - (t + 1 : ℕ))))) := by
        intro i
        apply 𝓈                         
        intro a ha b hb hab
        have ha' := 𝒥.mp                (𝒜.mp                 ha).1
        have hb' := 𝒥.mp                (𝒜.mp                 hb).1
        have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp hab) (by omega) (by omega)
        omega
      have hcardF : ∀ i : Fin n, #(Fwd i) =
          #((𝒢            (k - 1)).filter (fun t => Gfull.Adj (v i.val) (v (i.val + (t + 1 : ℕ))))) := by
        intro i
        apply 𝓈                         
        intro a ha b hb hab
        have ha' := 𝒥.mp                (𝒜.mp                 ha).1
        have hb' := 𝒥.mp                (𝒜.mp                 hb).1
        have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp hab) (by omega) (by omega)
        omega
      simp_rw [hcardB, hcardF, 𝓀                 ]
      rw [𝓋              , 𝓋               (s := 𝒞          )]
      apply 𝒬                rfl; intro t _
      let shift : Fin n ≃ Fin n :=
        { toFun := fun i => ⟨(i.val + n - (t + 1) % n) % n, 𝓶          _ (by omega)⟩
          invFun := fun i => ⟨(i.val + (t + 1)) % n, 𝓶          _ (by omega)⟩
          left_inv := fun i => Fin.ext (by
            dsimp only
            have hi := i.isLt
            have hm := 𝓶          (t + 1) (by omega : 0 < n)
            have h1 : ((i.val + n - (t + 1) % n) % n + (t + 1)) % n =
                ((i.val + n - (t + 1) % n) + (t + 1) % n) % n := by
              rw [𝓿          , 𝔣          , 𝓿           (i.val + n - (t + 1) % n), 𝔣          ]
            rw [h1, Nat.sub_add_cancel (by omega), 𝒷                , 𝒪                hi])
          right_inv := fun i => Fin.ext (by
            dsimp only
            have hi := i.isLt
            have hm := 𝓶          (t + 1) (by omega : 0 < n)
            have hmod : (i.val + (t + 1)) % n = (i.val + (t + 1) % n) % n := by
              rw [𝓿          , 𝓿           i.val ((t + 1) % n), 𝔣          ]
            rw [hmod]
            by_cases hlt : i.val + (t + 1) % n < n
            · rw [𝒪                hlt, show i.val + (t + 1) % n + n - (t + 1) % n = i.val + n by omega,
                𝒷                , 𝒪                hi]
            · have hsub : (i.val + (t + 1) % n) % n = i.val + (t + 1) % n - n := by
                rw [Nat.mod_eq_sub_mod (by omega), 𝒪                (by omega)]
              rw [hsub, show i.val + (t + 1) % n - n + n - (t + 1) % n = i.val by omega,
                𝒪                hi]) }
      refine 𝔟                 shift _ _ (fun i => ?_)
      have h1 : v ((shift i).val : ℤ) = v (i.val - (t + 1 : ℕ)) := by
        rw [hv_inj_mod]
        have hi := i.isLt
        have hm := 𝓶          (t + 1) (by omega : 0 < n)
        have hlt_s : (shift i).val < n := (shift i).isLt
        rw [𝒿                 (𝒹                  _) (by omega)]
        change (((i.val + n - (t + 1) % n) % n : ℕ) : ℤ) = _
        have hcast : (((i.val + n - (t + 1) % n) % n : ℕ) : ℤ) =
            ((i.val : ℤ) + (n : ℤ) - (((t + 1) % n : ℕ) : ℤ)) % (n : ℤ) := by
          rw [𝓴               ]; congr 1; omega
        rw [hcast, show (i.val : ℤ) + (n : ℤ) - (((t + 1) % n : ℕ) : ℤ) =
            (n : ℤ) + ((i.val : ℤ) - (((t + 1) % n : ℕ) : ℤ)) by ring,
          Int.add_emod_left, 𝓴               , 𝓣           , 𝓦            , ← 𝓣           ]
      have h2 : v ((shift i).val + (t + 1 : ℕ)) = v i.val := by
        rw [hv_inj_mod]
        have h1' := (hv_inj_mod _ _).mp h1
        rw [𝓥           , h1', ← 𝓥           , sub_add_cancel]
      simp only [h1, h2, Gfull.adj_comm]
    have hsum_le : ∑ i : Fin n, (#(Fwd i) + #(Bwd i) + 1) ≤ 2 * Gfull.edgeSet.ncard := by
      rw [h2e]; exact 𝒾                 (fun i _ => hper_deg i)
    simp_rw [𝓅                     ] at hsum_le
    rw [hBwd_sum, 𝒲               , 𝒳               , 𝓫               , smul_eq_mul, mul_one] at hsum_le
    have hsum_z : (∑ i : Fin n, (#(Fwd i) : ℤ)) = ∑ i : Fin n, g i.val :=
      𝒬                rfl (fun i _ => hFwd_card i)
    have hcast : ((∑ i : Fin n, #(Fwd i) + ∑ i : Fin n, #(Fwd i) + n : ℕ) : ℤ) ≤
        ((2 * Gfull.edgeSet.ncard : ℕ) : ℤ) := 𝔤.mpr           hsum_le
    push_cast at hcast
    rw [hsum_z] at hcast
    linarith
  -- Step 5-6: Verify k-arc edge formula and invoke standalone corner-orbit contradiction!
  apply andrasfai_corner_orbit_contra hn2 hk1 (by omega) h5e f hf_per hf_gt hf_le hE_bound
  intro t h_t hht_gt hht_min hht_spec
  let A := (𝒢            k).image (fun j : ℕ => v (t + (j : ℤ)))
  have hinjA : 𝔭         (fun j : ℕ => v (t + (j : ℤ))) (𝒢            k) := by
    intro a ha b hb hab
    have ha' := 𝒥.mp                ha; have hb' := 𝒥.mp                hb
    have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp hab) (by omega) (by omega)
    omega
  have hAcard : #A = k := by rw [𝓈                          hinjA, 𝒻                ]
  have h50 := hGfull_H (A : Set V) (by rw [𝓢                   , hAcard]; omega)
  have h2A := two_mul_induce_edgeSet_ncard Gfull A
  have hdouble : ∑ u ∈ A, #(A.filter (Gfull.Adj u)) =
      2 * ∑ a ∈ 𝒢            k, #((𝒢            k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))) := by
    rw [𝕊                (fun a ha b hb h => hinjA ha hb h)]
    have hper : ∀ a ∈ 𝒢            k, #(A.filter (Gfull.Adj (v (t + a)))) =
        #((𝒢            k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))) +
        #((𝒢            k).filter (fun b => b < a ∧ Gfull.Adj (v (t + b)) (v (t + a)))) := by
      intro a _
      have hbij : #(A.filter (Gfull.Adj (v (t + (a : ℤ))))) =
          #((𝒢            k).filter (fun b : ℕ => Gfull.Adj (v (t + (a : ℤ))) (v (t + (b : ℤ))))) := by
        symm
        refine 𝓃               (fun (b : ℕ) _ => v (t + (b : ℤ))) ?_ ?_ ?_
        · intro b hb; have hb' := 𝒜.mp                 hb
          exact 𝒜.mpr                 ⟨𝔏                       _ hb'.1, hb'.2⟩
        · intro b₁ hb₁ b₂ hb₂ heq
          exact hinjA (𝒜.mp                 hb₁).1 (𝒜.mp                 hb₂).1 heq
        · intro u hu; have hu' := 𝒜.mp                 hu
          obtain ⟨b, hb, rfl⟩ := 𝒸.mp                hu'.1
          exact ⟨b, 𝒜.mpr                 ⟨hb, hu'.2⟩, rfl⟩
      rw [hbij]
      have hsplit : (𝒢            k).filter (fun b : ℕ => Gfull.Adj (v (t + (a : ℤ))) (v (t + (b : ℤ)))) =
          (𝒢            k).filter (fun b : ℕ => a < b ∧ Gfull.Adj (v (t + (a : ℤ))) (v (t + (b : ℤ)))) ∪
          (𝒢            k).filter (fun b : ℕ => b < a ∧ Gfull.Adj (v (t + (b : ℤ))) (v (t + (a : ℤ)))) := by
        ext b; simp only [𝒜                ]
        constructor
        · rintro ⟨hb, hadj⟩
          rw [𝓠               , 𝒜                , 𝒜                ]
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact Or.inl ⟨hb, hlt, hadj⟩
          · exact (Gfull.loopless.irrefl _ hadj).elim
          · exact Or.inr ⟨hb, hgt, hadj.symm⟩
        · intro h; rw [𝓠               , 𝒜                , 𝒜                ] at h
          rcases h with ⟨hb, _, hadj⟩ | ⟨hb, _, hadj⟩
          · exact ⟨hb, hadj⟩
          · exact ⟨hb, hadj.symm⟩
      have hdisj : Disjoint ((𝒢            k).filter (fun b : ℕ => a < b ∧ Gfull.Adj (v (t + (a : ℤ))) (v (t + (b : ℤ)))))
          ((𝒢            k).filter (fun b : ℕ => b < a ∧ Gfull.Adj (v (t + (b : ℤ))) (v (t + (a : ℤ))))) := by
        rw [𝓁                   ]; intro b h1 h2
        have := (𝒜.mp                 h1).2.1; have := (𝒜.mp                 h2).2.1; omega
      rw [hsplit, 𝒰                             hdisj]
    rw [𝒬                rfl hper, 𝓅                     ]
    have hsym : ∑ a ∈ 𝒢            k, #((𝒢            k).filter (fun b => b < a ∧ Gfull.Adj (v (t + b)) (v (t + a)))) =
        ∑ b ∈ 𝒢            k, #((𝒢            k).filter (fun a => b < a ∧ Gfull.Adj (v (t + b)) (v (t + a)))) := by
      simp_rw [𝓀                 ]; rw [𝓋              ]
    rw [hsym]; ring
  have heA : (Gfull.induce (A : Set V)).edgeSet.ncard =
      ∑ a ∈ 𝒢            k, #((𝒢            k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))) := by
    omega
  have hht_le : h_t ≤ t + k := by
    by_contra hgt; push Not at hgt
    have := hht_min (t + k) (by omega) hgt
    have := hf_gt (t + k); omega
  set L := (h_t - t).toNat
  have hL_le : L ≤ k := by omega
  have hL_eq : (L : ℤ) = h_t - t := by omega
  have htail0 : ∑ a ∈ 𝒢            k \ 𝒢            L,
      #((𝒢            k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))) = 0 := by
    apply 𝓙                 ; intro a ha
    have ha_ge : L ≤ a := by have := (𝓬.mp                ha).2; simp only [𝒥               ] at this; omega
    have ha_lt : a < k := 𝒥.mp                (𝓬.mp                ha).1
    rw [𝓗                  , 𝓂                         ]
    rintro b hb ⟨hab, hadj⟩
    have hb_lt := 𝒥.mp                hb
    have hge := (hadj_iff (t + a) (t + b) (by omega) (by omega)).mp hadj
    have hfa : t + k ≤ f (t + a) := hht_spec.trans (hf_mono h_t (t + a) (by omega))
    omega
  have houter : ∑ a ∈ 𝒢            k,
      #((𝒢            k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))) =
      ∑ a ∈ 𝒢            L,
        #((𝒢            k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))) := by
    have h1 := (𝔄                𝕙                     (s₁ := 𝒢            L) (s₂ := 𝒢            k \ 𝒢            L)
      (f := fun a => #((𝒢            k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))))).symm
    rw [𝕀                            (𝔧                 hL_le)] at h1
    rw [← h1, htail0, add_zero]
  have heA_eq : ((Gfull.induce (A : Set V)).edgeSet.ncard : ℤ) =
      ∑ j ∈ 𝒢            L, (t + k - f (t + (j : ℤ))) := by
    rw [heA, houter, Nat.cast_sum]
    apply 𝒬                rfl; intro a ha
    have ha_lt : a < L := 𝒥.mp                ha
    have hfa_lt : f (t + a) < t + k := hht_min (t + a) (by omega) (by omega)
    have hfa_gt : t + a < f (t + a) := hf_gt (t + a)
    have hcnt : #((𝒢            k).filter (fun b => a < b ∧ Gfull.Adj (v (t + (a : ℤ))) (v (t + (b : ℤ))))) =
        (t + k - f (t + (a : ℤ))).toNat := by
      refine (𝓃               (fun (b : ℕ) _ => ((t + (b : ℤ)) - f (t + (a : ℤ))).toNat) ?_ ?_ ?_).trans
        (𝒻                 (t + k - f (t + (a : ℤ))).toNat)
      · intro b hb; have hb' := 𝒜.mp                 hb
        have hbr := 𝒥.mp                hb'.1
        have hge := (hadj_iff (t + a) (t + b) (by omega) (by omega)).mp hb'.2.2
        exact 𝒥.mpr                (by omega)
      · intro b₁ hb₁ b₂ hb₂ heq
        have h1 := 𝒜.mp                 hb₁; have h2 := 𝒜.mp                 hb₂
        have h1r := 𝒥.mp                h1.1; have h2r := 𝒥.mp                h2.1
        have hg1 := (hadj_iff (t + a) (t + b₁) (by omega) (by omega)).mp h1.2.2
        have hg2 := (hadj_iff (t + a) (t + b₂) (by omega) (by omega)).mp h2.2.2
        omega
      · intro m hm; have hmr := 𝒥.mp                hm
        set b := (f (t + a) + m - t).toNat
        refine ⟨b, 𝒜.mpr                 ⟨𝒥.mpr                (by omega), by omega, ?_⟩, by omega⟩
        rw [hadj_iff (t + a) (t + b) (by omega) (by omega)]; dsimp only [b]; omega
    rw [hcnt]; omega
  rw [← heA_eq]
  exact_mod_cast h50

lemma exists_maximal_threeColorable_triangleFree {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ u v : V, G.Adj u v → col u ≠ col v) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧
      (∀ u v : V, H.Adj u v → col u ≠ col v) ∧
      (∀ u v : V, col u ≠ col v → ¬ H.Adj u v → ∃ w : V, H.Adj u w ∧ H.Adj v w) := by
  classical
  suffices h : ∀ m : ℕ, ∀ G : SimpleGraph V, G.CliqueFree 3 →
      (∀ u v : V, G.Adj u v → col u ≠ col v) →
      𝒩            (Sym2 V) - #G.edgeFinset ≤ m →
      ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧
        (∀ u v : V, H.Adj u v → col u ≠ col v) ∧
        (∀ u v : V, col u ≠ col v → ¬ H.Adj u v → ∃ w : V, H.Adj u w ∧ H.Adj v w) from
    h (𝒩            (Sym2 V) - #G.edgeFinset) G hTF hcol (le_refl _)
  intro m
  induction m with
  | zero =>
    intro G hTF hcol hm
    refine ⟨G, le_refl _, hTF, hcol, ?_⟩
    intro u v hne hna
    exfalso
    have hcard : #G.edgeFinset ≤ 𝒩            (Sym2 V) := by
      rw [← 𝒳               ]; exact 𝒯                   (𝓌                  _)
    have heq : G.edgeFinset = 𝒞           := 𝔔                      _ (by omega)
    exact hna (SimpleGraph.mem_edgeFinset.mp (heq ▸ 𝒦               s(u, v)))
  | succ m ih =>
    intro G hTF hcol hm
    by_cases hmax : ∀ u v : V, col u ≠ col v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w
    · exact ⟨G, le_refl _, hTF, hcol, hmax⟩
    · push Not at hmax
      obtain ⟨u, v, hcol_uv, hna, hno_cn⟩ := hmax
      have huv : u ≠ v := fun h => hcol_uv (congrArg col h)
      let G' : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
      have hGG' : G ≤ G' := le_sup_left
      have hG'_adj : ∀ a b : V, G'.Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
        intro a b
        simp only [G', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, 𝓺                    ,
          Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
        constructor
        · rintro (h | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
          · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩
      have hG'_col : ∀ a b : V, G'.Adj a b → col a ≠ col b := by
        intro a b hab
        rcases (hG'_adj a b).mp hab with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcol a b h
        · exact hcol_uv
        · exact hcol_uv.symm
      have hG'_TF : G'.CliqueFree 3 := by
        intro s hs
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := 𝓜.mp                    hs.2
        have h1 : G'.Adj a b := hs.1 (by simp) (by simp) hab
        have h2 : G'.Adj b c := hs.1 (by simp) (by simp) hbc
        have h3 : G'.Adj a c := hs.1 (by simp) (by simp) hac
        rw [hG'_adj] at h1 h2 h3
        by_cases g1 : G.Adj a b
        · by_cases g2 : G.Adj b c
          · by_cases g3 : G.Adj a c
            · exact not_adj_of_cliqueFree_three hTF g1 g2 g3
            · rcases h3 with h3 | ⟨ha, hc⟩ | ⟨ha, hc⟩
              · exact g3 h3
              · rw [ha] at g1; rw [hc] at g2; exact hno_cn b g1 g2.symm
              · rw [ha] at g1; rw [hc] at g2; exact hno_cn b g2.symm g1
          · rcases h2 with h2 | ⟨hb, hc⟩ | ⟨hb, hc⟩
            · exact g2 h2
            · rcases h3 with g3 | ⟨ha, _⟩ | ⟨_, hcu⟩
              · rw [hb] at g1; rw [hc] at g3; exact hno_cn a g1.symm g3.symm
              · exact hab (ha.trans hb.symm)
              · exact huv (hcu.symm.trans hc)
            · rcases h3 with g3 | ⟨_, hcv⟩ | ⟨ha, _⟩
              · rw [hb] at g1; rw [hc] at g3; exact hno_cn a g3.symm g1.symm
              · exact huv (hc.symm.trans hcv)
              · exact hab (ha.trans hb.symm)
        · rcases h1 with h1 | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact g1 h1
          · rcases h2 with g2 | ⟨hbu, _⟩ | ⟨_, hcu⟩
            · rcases h3 with g3 | ⟨_, hcv⟩ | ⟨hau, _⟩
              · rw [ha] at g3; rw [hb] at g2; exact hno_cn c g3 g2
              · exact hbc (hb.trans hcv.symm)
              · exact huv (ha.symm.trans hau)
            · exact huv (hb.symm.trans hbu).symm
            · exact hac (ha.trans hcu.symm)
          · rcases h2 with g2 | ⟨_, hcv⟩ | ⟨hbv, _⟩
            · rcases h3 with g3 | ⟨hau, _⟩ | ⟨_, hcu⟩
              · rw [ha] at g3; rw [hb] at g2; exact hno_cn c g2 g3
              · exact huv (hau.symm.trans ha)
              · exact hbc (hb.trans hcu.symm)
            · exact hac (ha.trans hcv.symm)
            · exact huv (hb.symm.trans hbv)
      have hstrict : #G.edgeFinset < #G'.edgeFinset := by
        apply 𝔞                  
        rw [𝓆                           ]
        refine ⟨fun e he => SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hGG' (SimpleGraph.mem_edgeFinset.mp he)), ?_⟩
        intro heq
        have hmem : s(u, v) ∈ G'.edgeFinset :=
          SimpleGraph.mem_edgeFinset.mpr ((hG'_adj u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        rw [← heq] at hmem; exact hna (SimpleGraph.mem_edgeFinset.mp hmem)
      have hcard_G' : #G'.edgeFinset ≤ 𝒩            (Sym2 V) := by
        rw [← 𝒳               ]; exact 𝒯                   (𝓌                  _)
      have hstep_m : 𝒩            (Sym2 V) - #G'.edgeFinset ≤ m := by omega
      obtain ⟨H, hG'H, hHTF, hHcol, hHmax⟩ := ih G' hG'_TF hG'_col (by convert hstep_m)
      exact ⟨H, hGG'.trans hG'H, hHTF, hHcol, hHmax⟩

lemma fin3_third {a b c x : Fin 3} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c)
    (hx1 : x ≠ a) (hx2 : x ≠ b) : x = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all

lemma strictMono_fin_tight {a : ℕ} (f : Fin a → ℕ)
    (hmono : ∀ i j : Fin a, i < j → f i < f j) :
    ∀ i : Fin a, i.val ≤ f i := by
  intro i
  induction hval : i.val generalizing i with
  | zero => omega
  | succ m ih =>
    have hprev := ih ⟨m, by omega⟩ rfl
    have hlt := hmono ⟨m, by omega⟩ i (Fin.lt_def.mpr (by dsimp only; omega))
    omega

lemma strictMono_fin_eq_id {a : ℕ} (f : Fin a → ℕ)
    (hmono : ∀ i j : Fin a, i < j → f i < f j)
    (hhi : ∀ i : Fin a, f i < a) :
    ∀ i : Fin a, f i = i.val := by
  have hlo : ∀ i : Fin a, i.val ≤ f i := strictMono_fin_tight f hmono
  have hup : ∀ m : ℕ, ∀ i : Fin a, a - 1 - i.val = m → f i ≤ i.val := by
    intro m; induction m with
    | zero => intro i hm; have := hhi i; omega
    | succ m ih =>
      intro i hm
      have hnext := ih ⟨i.val + 1, by omega⟩ (by dsimp only; omega)
      have hlt := hmono i ⟨i.val + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
      dsimp only at hnext; omega
  intro i; have := hlo i; have := hup (a - 1 - i.val) i rfl; omega

lemma strictMono_fin_eq_succ {a : ℕ} (f : Fin a → ℕ)
    (hmono : ∀ i j : Fin a, i < j → f i < f j)
    (h0 : ∀ i : Fin a, 1 ≤ f i) (hhi : ∀ i : Fin a, f i ≤ a) :
    ∀ i : Fin a, f i = i.val + 1 := by
  have h := strictMono_fin_eq_id (fun i => f i - 1)
    (fun i j hij => by have := hmono i j hij; have := h0 i; omega)
    (fun i => by have := hhi i; have := h0 i; omega)
  intro i; have := h i; have := h0 i; omega

lemma cjk_quotient_ordered {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (f : Fin a → ℕ) (g : Fin b → ℕ) (h : Fin c → ℕ)
    (hf_le : ∀ i, f i ≤ b) (hg_le : ∀ j, g j ≤ c) (hh_le : ∀ k, h k ≤ a)
    (hf_sm : ∀ i₁ i₂, i₁ < i₂ → f i₁ < f i₂)
    (hg_sm : ∀ j₁ j₂, j₁ < j₂ → g j₁ < g j₂)
    (hh_sm : ∀ k₁ k₂, k₁ < k₂ → h k₁ < h k₂)
    (hTF : ∀ (i : Fin a) (j : Fin b) (k : Fin c), ¬ (f i ≤ j.val ∧ g j ≤ k.val ∧ h k ≤ i.val))
    (hmaxXY : ∀ (i : Fin a) (j : Fin b), j.val < f i → ∃ k : Fin c, g j ≤ k.val ∧ h k ≤ i.val)
    (hmaxYZ : ∀ (j : Fin b) (k : Fin c), k.val < g j → ∃ i : Fin a, f i ≤ j.val ∧ h k ≤ i.val)
    (hmaxZX : ∀ (k : Fin c) (i : Fin a), i.val < h k → ∃ j : Fin b, f i ≤ j.val ∧ g j ≤ k.val) :
    ∃ (d : ℕ) (_ : 1 ≤ d) (φX : Fin a → Fin (3 * d - 1)) (φY : Fin b → Fin (3 * d - 1))
      (φZ : Fin c → Fin (3 * d - 1)),
      (∀ i j, f i ≤ j.val →
        d ≤ ((φY j).val + (3 * d - 1) - (φX i).val) % (3 * d - 1) ∧
        ((φY j).val + (3 * d - 1) - (φX i).val) % (3 * d - 1) < 2 * d) ∧
      (∀ j k, g j ≤ k.val →
        d ≤ ((φZ k).val + (3 * d - 1) - (φY j).val) % (3 * d - 1) ∧
        ((φZ k).val + (3 * d - 1) - (φY j).val) % (3 * d - 1) < 2 * d) ∧
      (∀ k i, h k ≤ i.val →
        d ≤ ((φX i).val + (3 * d - 1) - (φZ k).val) % (3 * d - 1) ∧
        ((φX i).val + (3 * d - 1) - (φZ k).val) % (3 * d - 1) < 2 * d) := by
  have hc_le : c ≤ a + 1 := by
    have h1 := strictMono_fin_tight h hh_sm ⟨c - 1, by omega⟩
    have h2 := hh_le ⟨c - 1, by omega⟩
    dsimp only at h1; omega
  -- Case split into the 3 exact shapes: (d-1, d, d), (d, d, d), (d-1, d-1, d)
  by_cases hac : a = c
  · -- Shape (d, d, d) with d = c >= 1
    have hbd : b = c := by omega
    -- At least one of f 0, g 0, h 0 is >= 1 by triangle-freeness at (0, 0, 0)
    have hge1 : 1 ≤ f ⟨0, by omega⟩ ∨ 1 ≤ g ⟨0, by omega⟩ ∨ 1 ≤ h ⟨0, by omega⟩ := by
      have h0 := hTF ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩
      dsimp only at h0; omega
    -- Helper when h 0 >= 1 in shape (d, d, d)
    have hDDD : ∀ (a' b' c' : ℕ) (h1 : a' = c') (h2 : b' = c') (hc' : 1 ≤ c')
        (f' : Fin a' → ℕ) (g' : Fin b' → ℕ) (h' : Fin c' → ℕ)
        (_ : ∀ i, f' i ≤ b') (_ : ∀ j, g' j ≤ c') (_ : ∀ k, h' k ≤ a')
        (_ : ∀ i₁ i₂, i₁ < i₂ → f' i₁ < f' i₂)
        (_ : ∀ j₁ j₂, j₁ < j₂ → g' j₁ < g' j₂)
        (_ : ∀ k₁ k₂, k₁ < k₂ → h' k₁ < h' k₂)
        (_ : ∀ i j k, ¬ (f' i ≤ j.val ∧ g' j ≤ k.val ∧ h' k ≤ i.val))
        (_ : ∀ j k, k.val < g' j → ∃ i, f' i ≤ j.val ∧ h' k ≤ i.val)
        (_ : ∀ k i, i.val < h' k → ∃ j, f' i ≤ j.val ∧ g' j ≤ k.val)
        (_ : 1 ≤ h' ⟨0, by omega⟩),
        ∃ (φX : Fin a' → Fin (3 * c' - 1)) (φY : Fin b' → Fin (3 * c' - 1))
          (φZ : Fin c' → Fin (3 * c' - 1)),
          (∀ i j, f' i ≤ j.val →
            c' ≤ ((φY j).val + (3 * c' - 1) - (φX i).val) % (3 * c' - 1) ∧
            ((φY j).val + (3 * c' - 1) - (φX i).val) % (3 * c' - 1) < 2 * c') ∧
          (∀ j k, g' j ≤ k.val →
            c' ≤ ((φZ k).val + (3 * c' - 1) - (φY j).val) % (3 * c' - 1) ∧
            ((φZ k).val + (3 * c' - 1) - (φY j).val) % (3 * c' - 1) < 2 * c') ∧
          (∀ k i, h' k ≤ i.val →
            c' ≤ ((φX i).val + (3 * c' - 1) - (φZ k).val) % (3 * c' - 1) ∧
            ((φX i).val + (3 * c' - 1) - (φZ k).val) % (3 * c' - 1) < 2 * c') := by
      intro a' b' c' h1 h2 hc' f' g' h' hf'l hg'l hh'l hf's hg's hh's hTF' hmYZ' hmZX' hh0
      have hh_all1 : ∀ k : Fin c', 1 ≤ h' k := by
        intro k; by_cases hk0 : k.val = 0
        · have : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [this]; exact hh0
        · have := hh's ⟨0, by omega⟩ k (Fin.lt_def.mpr (by dsimp only; omega)); omega
      have hh_eq : ∀ k : Fin c', h' k = k.val + 1 :=
        strictMono_fin_eq_succ h' hh's hh_all1 (fun k => by have := hh'l k; omega)
      have hg_lt : ∀ j : Fin b', g' j < c' := by
        intro j; by_contra hge
        obtain ⟨i, _, hi⟩ := hmYZ' j ⟨c' - 1, by omega⟩ (by dsimp only; omega)
        have hlast := hh_eq ⟨c' - 1, by omega⟩; dsimp only at hlast; omega
      have hg_eq : ∀ j : Fin b', g' j = j.val :=
        strictMono_fin_eq_id g' hg's (fun j => by have := hg_lt j; omega)
      have hf_lt : ∀ i : Fin a', f' i < b' := by
        intro i; by_contra hge
        have hlast := hh_eq ⟨c' - 1, by omega⟩; dsimp only at hlast
        obtain ⟨j, hj, _⟩ := hmZX' ⟨c' - 1, by omega⟩ i (by omega)
        omega
      have hf_eq : ∀ i : Fin a', f' i = i.val :=
        strictMono_fin_eq_id f' hf's (fun i => by have := hf_lt i; omega)
      refine ⟨fun i => if i.val = 0 then ⟨3 * c' - 2, by omega⟩ else ⟨i.val - 1, by omega⟩,
              fun j => ⟨c' - 1 + j.val, by omega⟩,
              fun k => ⟨2 * c' - 1 + k.val, by omega⟩, ?_, ?_, ?_⟩
      · intro i j hij; rw [hf_eq] at hij
        by_cases hi0 : i.val = 0
        · simp only [hi0, ite_true]
          have hmod : (c' - 1 + j.val + (3 * c' - 1) - (3 * c' - 2)) % (3 * c' - 1) = c' + j.val := by
            rw [show c' - 1 + j.val + (3 * c' - 1) - (3 * c' - 2) = c' + j.val by omega,
              𝒪                (by omega)]
          rw [hmod]; omega
        · simp only [hi0, ite_false]
          have hmod : (c' - 1 + j.val + (3 * c' - 1) - (i.val - 1)) % (3 * c' - 1) = c' + (j.val - i.val) := by
            rw [show c' - 1 + j.val + (3 * c' - 1) - (i.val - 1) = (c' + (j.val - i.val)) + (3 * c' - 1) by omega,
              𝒷                , 𝒪                (by omega)]
          rw [hmod]; omega
      · intro j k hjk; rw [hg_eq] at hjk
        have hmod : (2 * c' - 1 + k.val + (3 * c' - 1) - (c' - 1 + j.val)) % (3 * c' - 1) = c' + (k.val - j.val) := by
          rw [show 2 * c' - 1 + k.val + (3 * c' - 1) - (c' - 1 + j.val) = (c' + (k.val - j.val)) + (3 * c' - 1) by omega,
            𝒷                , 𝒪                (by omega)]
        rw [hmod]; omega
      · intro k i hki; rw [hh_eq] at hki
        have hi0 : i.val ≠ 0 := by omega
        simp only [hi0, ite_false]
        have hmod : (i.val - 1 + (3 * c' - 1) - (2 * c' - 1 + k.val)) % (3 * c' - 1) = c' + (i.val - 1 - k.val) := by
          rw [show i.val - 1 + (3 * c' - 1) - (2 * c' - 1 + k.val) = c' + (i.val - 1 - k.val) by omega,
            𝒪                (by omega)]
        rw [hmod]; omega
    rcases hge1 with hf0 | hg0 | hh0
    · obtain ⟨φY, φZ, φX, h1, h2, h3⟩ := hDDD b c a (by omega) (by omega) (by omega) g h f
        hg_le hh_le hf_le hg_sm hh_sm hf_sm (fun j k i ⟨a1, a2, a3⟩ => hTF i j k ⟨a3, a1, a2⟩)
        (fun k i hlt => by obtain ⟨j, h1, h2⟩ := hmaxZX k i hlt; exact ⟨j, h2, h1⟩)
        (fun i j hlt => by obtain ⟨k, h1, h2⟩ := hmaxXY i j hlt; exact ⟨k, h1, h2⟩) hf0
      exact ⟨a, by omega, φX, φY, φZ, h3, h1, h2⟩
    · obtain ⟨φZ, φX, φY, h1, h2, h3⟩ := hDDD c a b (by omega) (by omega) (by omega) h f g
        hh_le hf_le hg_le hh_sm hf_sm hg_sm (fun k i j ⟨a1, a2, a3⟩ => hTF i j k ⟨a2, a3, a1⟩)
        (fun i j hlt => by obtain ⟨k, h1, h2⟩ := hmaxXY i j hlt; exact ⟨k, h2, h1⟩)
        (fun j k hlt => by obtain ⟨i, h1, h2⟩ := hmaxYZ j k hlt; exact ⟨i, h2, h1⟩) hg0
      exact ⟨b, by omega, φX, φY, φZ, h2, h3, h1⟩
    · obtain ⟨φX, φY, φZ, h1, h2, h3⟩ := hDDD a b c hac hbd (by omega) f g h
        hf_le hg_le hh_le hf_sm hg_sm hh_sm hTF hmaxYZ hmaxZX hh0
      exact ⟨c, by omega, φX, φY, φZ, h1, h2, h3⟩
  · -- Now a = c - 1 (so c >= 2)
    have ha_eq : a = c - 1 := by omega
    have hc2 : 2 ≤ c := by omega
    have hh_eq : ∀ k : Fin c, h k = k.val :=
      strictMono_fin_eq_id h hh_sm (fun k => by have := hh_le k; omega)
    have hg_lt : ∀ j : Fin b, g j < c := by
      intro j; by_contra hge
      obtain ⟨i, _, hi⟩ := hmaxYZ j ⟨c - 1, by omega⟩ (by dsimp only; omega)
      have hlast := hh_eq ⟨c - 1, by omega⟩; dsimp only at hlast; omega
    by_cases hbc_eq : b = c
    · -- Shape (d-1, d, d): h k = k, g j = j, f i = i + 1 -> And(c)
      have hg_eq : ∀ j : Fin b, g j = j.val :=
        strictMono_fin_eq_id g hg_sm (fun j => by have := hg_lt j; omega)
      have hf_pos : ∀ i : Fin a, 1 ≤ f i := by
        intro i; by_contra h0
        have hg0 := hg_eq ⟨0, by omega⟩; have hh0 := hh_eq ⟨0, by omega⟩
        dsimp only at hg0 hh0
        exact hTF i ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨by omega, by omega, by omega⟩
      have hf_lt : ∀ i : Fin a, f i ≤ a := by
        intro i; by_contra hgt
        have hlast := hh_eq ⟨c - 1, by omega⟩; dsimp only at hlast
        obtain ⟨j, hj, _⟩ := hmaxZX ⟨c - 1, by omega⟩ i (by omega)
        omega
      have hf_eq : ∀ i : Fin a, f i = i.val + 1 := strictMono_fin_eq_succ f hf_sm hf_pos hf_lt
      refine ⟨c, by omega,
              fun i => ⟨i.val, by omega⟩,
              fun j => ⟨c - 1 + j.val, by omega⟩,
              fun k => ⟨2 * c - 1 + k.val, by omega⟩, ?_, ?_, ?_⟩
      · intro i j hij; rw [hf_eq] at hij
        have hmod : (c - 1 + j.val + (3 * c - 1) - i.val) % (3 * c - 1) = c + (j.val - (i.val + 1)) := by
          rw [show c - 1 + j.val + (3 * c - 1) - i.val = (c + (j.val - (i.val + 1))) + (3 * c - 1) by omega,
            𝒷                , 𝒪                (by omega)]
        rw [hmod]; omega
      · intro j k hjk; rw [hg_eq] at hjk
        have hmod : (2 * c - 1 + k.val + (3 * c - 1) - (c - 1 + j.val)) % (3 * c - 1) = c + (k.val - j.val) := by
          rw [show 2 * c - 1 + k.val + (3 * c - 1) - (c - 1 + j.val) = (c + (k.val - j.val)) + (3 * c - 1) by omega,
            𝒷                , 𝒪                (by omega)]
        rw [hmod]; omega
      · intro k i hki; rw [hh_eq] at hki
        have hmod : (i.val + (3 * c - 1) - (2 * c - 1 + k.val)) % (3 * c - 1) = c + (i.val - k.val) := by
          rw [show i.val + (3 * c - 1) - (2 * c - 1 + k.val) = c + (i.val - k.val) by omega,
            𝒪                (by omega)]
        rw [hmod]; omega
    · -- Shape (d-1, d-1, d): h k = k, g j = j + 1, f i = i -> And(c - 1) via folding Z_0 and Z_{c-1}!
      have hb_eq : b = c - 1 := by omega
      have hg_pos : ∀ j : Fin b, 1 ≤ g j := by
        intro j; by_contra h0
        have hg0 : g ⟨0, by omega⟩ = 0 := by
          by_cases hj0 : j.val = 0
          · have : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [← this]; omega
          · have := hg_sm ⟨0, by omega⟩ j (Fin.lt_def.mpr (by dsimp only; omega)); omega
        have hf_all1 : ∀ i : Fin a, 1 ≤ f i := by
          intro i; by_contra hfi0
          have hh0 := hh_eq ⟨0, by omega⟩; dsimp only at hh0
          exact hTF i ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨by omega, by omega, by omega⟩
        have hf_eq1 : ∀ i : Fin a, f i = i.val + 1 :=
          strictMono_fin_eq_succ f hf_sm hf_all1 (fun i => by have := hf_le i; omega)
        have hlast := hh_eq ⟨c - 1, by omega⟩; dsimp only at hlast
        obtain ⟨j', hj', _⟩ := hmaxZX ⟨c - 1, by omega⟩ ⟨a - 1, by omega⟩ (by dsimp only; omega)
        have hfa := hf_eq1 ⟨a - 1, by omega⟩; dsimp only at hfa; omega
      have hg_eq : ∀ j : Fin b, g j = j.val + 1 :=
        strictMono_fin_eq_succ g hg_sm hg_pos (fun j => by have := hg_lt j; omega)
      have hf_lt : ∀ i : Fin a, f i < b := by
        intro i; by_contra hge
        have hlast := hh_eq ⟨c - 1, by omega⟩; dsimp only at hlast
        obtain ⟨j, hj, _⟩ := hmaxZX ⟨c - 1, by omega⟩ i (by omega)
        omega
      have hf_eq : ∀ i : Fin a, f i = i.val :=
        strictMono_fin_eq_id f hf_sm (fun i => by have := hf_lt i; omega)
      set d' := c - 1
      have hd'0 : d' ≠ 0 := by omega
      refine ⟨d', by omega,
              fun i => ⟨d' - 1 + i.val, by omega⟩,
              fun j => ⟨2 * d' - 1 + j.val, by omega⟩,
              fun k => if k.val = 0 then ⟨3 * d' - 2, by omega⟩
                       else if k.val = d' then ⟨d' - 1, by omega⟩
                       else ⟨k.val - 1, by omega⟩, ?_, ?_, ?_⟩
      · intro i j hij; rw [hf_eq] at hij
        have hmod : (2 * d' - 1 + j.val + (3 * d' - 1) - (d' - 1 + i.val)) % (3 * d' - 1) = d' + (j.val - i.val) := by
          rw [show 2 * d' - 1 + j.val + (3 * d' - 1) - (d' - 1 + i.val) = (d' + (j.val - i.val)) + (3 * d' - 1) by omega,
            𝒷                , 𝒪                (by omega)]
        rw [hmod]; omega
      · intro j k hjk; rw [hg_eq] at hjk
        have hk0 : k.val ≠ 0 := by omega
        by_cases hkd : k.val = d'
        · simp only [hkd, hd'0, ite_false, ite_true]
          have hmod : (d' - 1 + (3 * d' - 1) - (2 * d' - 1 + j.val)) % (3 * d' - 1) = 2 * d' - 1 - j.val := by
            rw [show d' - 1 + (3 * d' - 1) - (2 * d' - 1 + j.val) = 2 * d' - 1 - j.val by omega,
              𝒪                (by omega)]
          rw [hmod]; omega
        · simp only [hk0, hkd, ite_false]
          have hmod : (k.val - 1 + (3 * d' - 1) - (2 * d' - 1 + j.val)) % (3 * d' - 1) = d' + (k.val - 1 - j.val) := by
            rw [show k.val - 1 + (3 * d' - 1) - (2 * d' - 1 + j.val) = d' + (k.val - 1 - j.val) by omega,
              𝒪                (by omega)]
          rw [hmod]; omega
      · intro k i hki; rw [hh_eq] at hki
        have hkd : k.val ≠ d' := by omega
        by_cases hk0 : k.val = 0
        · simp only [hk0, ite_true]
          have hmod : (d' - 1 + i.val + (3 * d' - 1) - (3 * d' - 2)) % (3 * d' - 1) = d' + i.val := by
            rw [show d' - 1 + i.val + (3 * d' - 1) - (3 * d' - 2) = d' + i.val by omega,
              𝒪                (by omega)]
          rw [hmod]; omega
        · simp only [hk0, hkd, ite_false]
          have hmod : (d' - 1 + i.val + (3 * d' - 1) - (k.val - 1)) % (3 * d' - 1) = d' + (i.val - k.val) := by
            rw [show d' - 1 + i.val + (3 * d' - 1) - (k.val - 1) = (d' + (i.val - k.val)) + (3 * d' - 1) by omega,
              𝒷                , 𝒪                (by omega)]
          rw [hmod]; omega

lemma cjk_sym_mod {d : ℕ} (hd : 1 ≤ d) (u v : Fin (3 * d - 1))
    (h : d ≤ (v.val + (3 * d - 1) - u.val) % (3 * d - 1) ∧
      (v.val + (3 * d - 1) - u.val) % (3 * d - 1) < 2 * d) :
    d ≤ (u.val + (3 * d - 1) - v.val) % (3 * d - 1) ∧
    (u.val + (3 * d - 1) - v.val) % (3 * d - 1) < 2 * d := by
  have hu := u.isLt; have hv := v.isLt
  by_cases hle : u.val ≤ v.val
  · have e1 : (v.val + (3 * d - 1) - u.val) % (3 * d - 1) = v.val - u.val := by
      rw [show v.val + (3 * d - 1) - u.val = (v.val - u.val) + (3 * d - 1) by omega,
        𝒷                , 𝒪                (by omega)]
    have e2 : (u.val + (3 * d - 1) - v.val) % (3 * d - 1) = (3 * d - 1) - (v.val - u.val) := by
      rw [show u.val + (3 * d - 1) - v.val = (3 * d - 1) - (v.val - u.val) by omega,
        𝒪                (by omega)]
    omega
  · have e1 : (v.val + (3 * d - 1) - u.val) % (3 * d - 1) = v.val + (3 * d - 1) - u.val :=
      𝒪                (by omega)
    have e2 : (u.val + (3 * d - 1) - v.val) % (3 * d - 1) = u.val - v.val := by
      rw [show u.val + (3 * d - 1) - v.val = (u.val - v.val) + (3 * d - 1) by omega,
        𝒷                , 𝒪                (by omega)]
    omega

lemma cjk_dual_threshold {m n : ℕ} (t : Fin m → ℕ)
    (hts : ∀ x₁ x₂ : Fin m, x₁ < x₂ → t x₁ < t x₂) :
    ∀ (y' : Fin n) (x' : Fin m),
      t ⟨m - 1 - x'.val, by have := x'.isLt; omega⟩ ≤ n - 1 - y'.val ↔
      m - #(𝒞.filter           (fun u : Fin m => t ⟨m - 1 - u.val, by have := u.isLt; omega⟩ ≤ n - 1 - y'.val)) ≤ x'.val := by
  classical
  intro y' x'
  set S := 𝒞.filter           (fun u : Fin m => t ⟨m - 1 - u.val, by have := u.isLt; omega⟩ ≤ n - 1 - y'.val)
  have hSup : ∀ u₁ u₂ : Fin m, u₁ ∈ S → u₁ ≤ u₂ → u₂ ∈ S := by
    intro u₁ u₂ hu1 hle
    have h1 := (𝒜.mp                 hu1).2
    apply 𝒜.mpr                ; refine ⟨𝒦               _, ?_⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact h1
    · have hu1l := u₁.isLt; have hu2l := u₂.isLt; have hlt' := Fin.lt_def.mp hlt
      have := hts ⟨m - 1 - u₂.val, by omega⟩ ⟨m - 1 - u₁.val, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
      omega
  have hS_eq : S = 𝒞.filter           (fun u : Fin m => m - #S ≤ u.val) := by
    have hcard_R : #(𝒞.filter           (fun u : Fin m => m - #S ≤ u.val)) = #S := by
      have hSle : #S ≤ m := (𝒯                   (𝒴                    _ _)).trans (by simp)
      refine (𝓃               (fun (u : Fin m) _ => u.val - (m - #S)) ?_ ?_ ?_).trans (𝒻                 #S)
      · intro u hu; exact 𝒥.mpr                (by have := (𝒜.mp                 hu).2; have := u.isLt; omega)
      · intro u1 hu1 u2 hu2 heq
        have := (𝒜.mp                 hu1).2; have := (𝒜.mp                 hu2).2; exact Fin.ext (by omega)
      · intro r hr; have hr' := 𝒥.mp                hr
        exact ⟨⟨m - #S + r, by omega⟩, 𝒜.mpr                 ⟨𝒦               _, by dsimp only; omega⟩, by dsimp only; omega⟩
    by_cases hsub : S ⊆ 𝒞.filter           (fun u : Fin m => m - #S ≤ u.val)
    · exact 𝓘                              hsub (by omega)
    · exfalso; obtain ⟨u0, hu0S, hu0n⟩ := 𝓱.mp                 hsub
      have hu0lt : u0.val < m - #S := by simp only [𝒜                , 𝒦              , true_and] at hu0n; omega
      have hge : 𝒞.filter           (fun u : Fin m => u0.val ≤ u.val) ⊆ S :=
        fun u hu => hSup u0 u hu0S (Fin.le_def.mpr (𝒜.mp                 hu).2)
      have hcard_ge : #(𝒞.filter           (fun u : Fin m => u0.val ≤ u.val)) = m - u0.val := by
        refine (𝓃               (fun (u : Fin m) _ => u.val - u0.val) ?_ ?_ ?_).trans (𝒻                 (m - u0.val))
        · intro u hu; exact 𝒥.mpr                (by have := (𝒜.mp                 hu).2; have := u.isLt; omega)
        · intro u1 hu1 u2 hu2 heq
          have := (𝒜.mp                 hu1).2; have := (𝒜.mp                 hu2).2; exact Fin.ext (by omega)
        · intro r hr; have hr' := 𝒥.mp                hr
          exact ⟨⟨u0.val + r, by omega⟩, 𝒜.mpr                 ⟨𝒦               _, by dsimp only; omega⟩, by dsimp only; omega⟩
      have := 𝒯                   hge; omega
  have hmem := 𝓸.mp              hS_eq x'
  simp only [S, 𝒜                , 𝒦              , true_and] at hmem
  exact hmem

lemma cjk_quotient_rev {a b c : ℕ} (_ha : 1 ≤ a) (hb : 1 ≤ b) (_hc : 1 ≤ c)
    (f : Fin a → ℕ) (g : Fin b → ℕ) (h : Fin c → ℕ)
    (hfl : ∀ i, f i ≤ b) (hgl : ∀ j, g j ≤ c) (hhl : ∀ k, h k ≤ a)
    (hfs : ∀ i₁ i₂, i₁ < i₂ → f i₁ < f i₂)
    (hgs : ∀ j₁ j₂, j₁ < j₂ → g j₁ < g j₂)
    (hhs : ∀ k₁ k₂, k₁ < k₂ → h k₁ < h k₂)
    (hTF' : ∀ i j k, ¬ (f i ≤ j.val ∧ g j ≤ k.val ∧ h k ≤ i.val))
    (hXY : ∀ i j, j.val < f i → ∃ k, g j ≤ k.val ∧ h k ≤ i.val)
    (hYZ : ∀ j k, k.val < g j → ∃ i, f i ≤ j.val ∧ h k ≤ i.val)
    (hZX : ∀ k i, i.val < h k → ∃ j, f i ≤ j.val ∧ g j ≤ k.val)
    (hba : b ≤ a) (hac : a ≤ c) :
    ∃ (d : ℕ) (_ : 1 ≤ d) (φX : Fin a → Fin (3 * d - 1)) (φY : Fin b → Fin (3 * d - 1))
      (φZ : Fin c → Fin (3 * d - 1)),
      (∀ i j, f i ≤ j.val →
        d ≤ ((φY j).val + (3 * d - 1) - (φX i).val) % (3 * d - 1) ∧
        ((φY j).val + (3 * d - 1) - (φX i).val) % (3 * d - 1) < 2 * d) ∧
      (∀ j k, g j ≤ k.val →
        d ≤ ((φZ k).val + (3 * d - 1) - (φY j).val) % (3 * d - 1) ∧
        ((φZ k).val + (3 * d - 1) - (φY j).val) % (3 * d - 1) < 2 * d) ∧
      (∀ k i, h k ≤ i.val →
        d ≤ ((φX i).val + (3 * d - 1) - (φZ k).val) % (3 * d - 1) ∧
        ((φX i).val + (3 * d - 1) - (φZ k).val) % (3 * d - 1) < 2 * d) := by
  classical
  let f' : Fin b → ℕ := fun j' => a - #(𝒞.filter           (fun i' : Fin a => f ⟨a - 1 - i'.val, by omega⟩ ≤ b - 1 - j'.val))
  let g' : Fin a → ℕ := fun i' => c - #(𝒞.filter           (fun k' : Fin c => h ⟨c - 1 - k'.val, by omega⟩ ≤ a - 1 - i'.val))
  let h' : Fin c → ℕ := fun k' => b - #(𝒞.filter           (fun j' : Fin b => g ⟨b - 1 - j'.val, by omega⟩ ≤ c - 1 - k'.val))
  have hf'_iff : ∀ (j' : Fin b) (i' : Fin a), f ⟨a - 1 - i'.val, by omega⟩ ≤ b - 1 - j'.val ↔ f' j' ≤ i'.val :=
    cjk_dual_threshold f hfs
  have hg'_iff : ∀ (i' : Fin a) (k' : Fin c), h ⟨c - 1 - k'.val, by omega⟩ ≤ a - 1 - i'.val ↔ g' i' ≤ k'.val :=
    cjk_dual_threshold h hhs
  have hh'_iff : ∀ (k' : Fin c) (j' : Fin b), g ⟨b - 1 - j'.val, by omega⟩ ≤ c - 1 - k'.val ↔ h' k' ≤ j'.val :=
    cjk_dual_threshold g hgs
  have hf'_le : ∀ j', f' j' ≤ a := fun _ => 𝔎          _ _
  have hg'_le : ∀ i', g' i' ≤ c := fun _ => 𝔎          _ _
  have hh'_le : ∀ k', h' k' ≤ b := fun _ => 𝔎          _ _
  have hf'_sm : ∀ j1 j2 : Fin b, j1 < j2 → f' j1 < f' j2 := by
    intro j1 j2 hlt
    have hle : f' j1 ≤ f' j2 := by
      apply 𝔁                  ; apply 𝒯                  ; intro i' hi'
      have h1 := (𝒜.mp                 hi').2; exact 𝒜.mpr                 ⟨𝒦               _, by omega⟩
    by_contra hnot; have heq : f' j1 = f' j2 := by omega
    have hj1 := j1.isLt; have hj2 := j2.isLt; have hlt' := Fin.lt_def.mp hlt
    have hg_lt' : g ⟨b - 1 - j2.val, by omega⟩ < g ⟨b - 1 - j1.val, by omega⟩ :=
      hgs ⟨b - 1 - j2.val, by omega⟩ ⟨b - 1 - j1.val, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
    have hgj2_lt : g ⟨b - 1 - j2.val, by omega⟩ < c := by have := hgl ⟨b - 1 - j1.val, by omega⟩; omega
    obtain ⟨i, hfi, hhk⟩ := hYZ ⟨b - 1 - j1.val, by omega⟩ ⟨g ⟨b - 1 - j2.val, by omega⟩, hgj2_lt⟩ hg_lt'
    let i' : Fin a := ⟨a - 1 - i.val, by omega⟩
    have hi_inv : (⟨a - 1 - i'.val, by omega⟩ : Fin a) = i := Fin.ext (by dsimp only [i']; omega)
    have h1 : f' j1 ≤ i'.val := (hf'_iff j1 i').mp (by rw [hi_inv]; exact hfi)
    rw [heq] at h1
    have h2 : f i ≤ b - 1 - j2.val := by have := (hf'_iff j2 i').mpr h1; rwa [hi_inv] at this
    exact hTF' i ⟨b - 1 - j2.val, by omega⟩ ⟨g ⟨b - 1 - j2.val, by omega⟩, hgj2_lt⟩ ⟨h2, le_refl _, hhk⟩
  have hg'_sm : ∀ i1 i2 : Fin a, i1 < i2 → g' i1 < g' i2 := by
    intro i1 i2 hlt
    have hle : g' i1 ≤ g' i2 := by
      apply 𝔁                  ; apply 𝒯                  ; intro k' hk'
      have h1 := (𝒜.mp                 hk').2; exact 𝒜.mpr                 ⟨𝒦               _, by omega⟩
    by_contra hnot; have heq : g' i1 = g' i2 := by omega
    have hi1 := i1.isLt; have hi2 := i2.isLt; have hlt' := Fin.lt_def.mp hlt
    have hf_lt' : f ⟨a - 1 - i2.val, by omega⟩ < f ⟨a - 1 - i1.val, by omega⟩ :=
      hfs ⟨a - 1 - i2.val, by omega⟩ ⟨a - 1 - i1.val, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
    have hfi2_lt : f ⟨a - 1 - i2.val, by omega⟩ < b := by have := hfl ⟨a - 1 - i1.val, by omega⟩; omega
    obtain ⟨k, hgk, hhk⟩ := hXY ⟨a - 1 - i1.val, by omega⟩ ⟨f ⟨a - 1 - i2.val, by omega⟩, hfi2_lt⟩ hf_lt'
    let k' : Fin c := ⟨c - 1 - k.val, by omega⟩
    have hk_inv : (⟨c - 1 - k'.val, by omega⟩ : Fin c) = k := Fin.ext (by dsimp only [k']; omega)
    have h1 : g' i1 ≤ k'.val := (hg'_iff i1 k').mp (by rw [hk_inv]; exact hhk)
    rw [heq] at h1
    have h2 : h k ≤ a - 1 - i2.val := by have := (hg'_iff i2 k').mpr h1; rwa [hk_inv] at this
    exact hTF' ⟨a - 1 - i2.val, by omega⟩ ⟨f ⟨a - 1 - i2.val, by omega⟩, hfi2_lt⟩ k ⟨le_refl _, hgk, h2⟩
  have hh'_sm : ∀ k1 k2 : Fin c, k1 < k2 → h' k1 < h' k2 := by
    intro k1 k2 hlt
    have hle : h' k1 ≤ h' k2 := by
      apply 𝔁                  ; apply 𝒯                  ; intro j' hj'
      have h1 := (𝒜.mp                 hj').2; exact 𝒜.mpr                 ⟨𝒦               _, by omega⟩
    by_contra hnot; have heq : h' k1 = h' k2 := by omega
    have hk1 := k1.isLt; have hk2 := k2.isLt; have hlt' := Fin.lt_def.mp hlt
    have hh_lt' : h ⟨c - 1 - k2.val, by omega⟩ < h ⟨c - 1 - k1.val, by omega⟩ :=
      hhs ⟨c - 1 - k2.val, by omega⟩ ⟨c - 1 - k1.val, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
    have hhk2_lt : h ⟨c - 1 - k2.val, by omega⟩ < a := by have := hhl ⟨c - 1 - k1.val, by omega⟩; omega
    obtain ⟨j, hfj, hgj⟩ := hZX ⟨c - 1 - k1.val, by omega⟩ ⟨h ⟨c - 1 - k2.val, by omega⟩, hhk2_lt⟩ hh_lt'
    let j' : Fin b := ⟨b - 1 - j.val, by omega⟩
    have hj_inv : (⟨b - 1 - j'.val, by omega⟩ : Fin b) = j := Fin.ext (by dsimp only [j']; omega)
    have h1 : h' k1 ≤ j'.val := (hh'_iff k1 j').mp (by rw [hj_inv]; exact hgj)
    rw [heq] at h1
    have h2 : g j ≤ c - 1 - k2.val := by have := (hh'_iff k2 j').mpr h1; rwa [hj_inv] at this
    exact hTF' ⟨h ⟨c - 1 - k2.val, by omega⟩, hhk2_lt⟩ j ⟨c - 1 - k2.val, by omega⟩ ⟨hfj, h2, le_refl _⟩
  obtain ⟨d, hd, φY', φX', φZ', h1, h2, h3⟩ := cjk_quotient_ordered hb hba hac f' g' h'
    hf'_le hg'_le hh'_le hf'_sm hg'_sm hh'_sm
    (fun j' i' k' ⟨a1, a2, a3⟩ => hTF' ⟨a - 1 - i'.val, by omega⟩ ⟨b - 1 - j'.val, by omega⟩
      ⟨c - 1 - k'.val, by omega⟩ ⟨(hf'_iff j' i').mpr a1, (hh'_iff k' j').mpr a3, (hg'_iff i' k').mpr a2⟩)
    (fun j' i' hlt => by
      have hna : b - 1 - j'.val < f ⟨a - 1 - i'.val, by omega⟩ := by
        by_contra hle; have := (hf'_iff j' i').mp (by omega); omega
      obtain ⟨k, hgk, hhk⟩ := hXY ⟨a - 1 - i'.val, by omega⟩ ⟨b - 1 - j'.val, by omega⟩ hna
      let k' : Fin c := ⟨c - 1 - k.val, by omega⟩
      have hk_inv : (⟨c - 1 - k'.val, by omega⟩ : Fin c) = k := Fin.ext (by dsimp only [k']; omega)
      refine ⟨k', (hg'_iff i' k').mp (by rw [hk_inv]; exact hhk),
        (hh'_iff k' j').mp (by dsimp only [k']; omega)⟩)
    (fun i' k' hlt => by
      have hna : a - 1 - i'.val < h ⟨c - 1 - k'.val, by omega⟩ := by
        by_contra hle; have := (hg'_iff i' k').mp (by omega); omega
      obtain ⟨j, hfj, hgj⟩ := hZX ⟨c - 1 - k'.val, by omega⟩ ⟨a - 1 - i'.val, by omega⟩ hna
      let j' : Fin b := ⟨b - 1 - j.val, by omega⟩
      have hj_inv : (⟨b - 1 - j'.val, by omega⟩ : Fin b) = j := Fin.ext (by dsimp only [j']; omega)
      refine ⟨j', (hf'_iff j' i').mp (by dsimp only [j']; omega),
        (hh'_iff k' j').mp (by rw [hj_inv]; exact hgj)⟩)
    (fun k' j' hlt => by
      have hna : c - 1 - k'.val < g ⟨b - 1 - j'.val, by omega⟩ := by
        by_contra hle; have := (hh'_iff k' j').mp (by omega); omega
      obtain ⟨i, hfi, hhk⟩ := hYZ ⟨b - 1 - j'.val, by omega⟩ ⟨c - 1 - k'.val, by omega⟩ hna
      let i' : Fin a := ⟨a - 1 - i.val, by omega⟩
      have hi_inv : (⟨a - 1 - i'.val, by omega⟩ : Fin a) = i := Fin.ext (by dsimp only [i']; omega)
      refine ⟨i', (hf'_iff j' i').mp (by rw [hi_inv]; exact hfi),
        (hg'_iff i' k').mp (by dsimp only [i']; omega)⟩)
  refine ⟨d, hd, fun i => φX' ⟨a - 1 - i.val, by omega⟩, fun j => φY' ⟨b - 1 - j.val, by omega⟩,
    fun k => φZ' ⟨c - 1 - k.val, by omega⟩, ?_, ?_, ?_⟩
  · intro i j hij
    let i' : Fin a := ⟨a - 1 - i.val, by omega⟩
    let j' : Fin b := ⟨b - 1 - j.val, by omega⟩
    have hi_inv : (⟨a - 1 - i'.val, by omega⟩ : Fin a) = i := Fin.ext (by dsimp only [i']; omega)
    exact cjk_sym_mod hd _ _ (h1 j' i' ((hf'_iff j' i').mp (by rw [hi_inv]; dsimp only [j']; omega)))
  · intro j k hjk
    let j' : Fin b := ⟨b - 1 - j.val, by omega⟩
    let k' : Fin c := ⟨c - 1 - k.val, by omega⟩
    have hj_inv : (⟨b - 1 - j'.val, by omega⟩ : Fin b) = j := Fin.ext (by dsimp only [j']; omega)
    exact cjk_sym_mod hd _ _ (h3 k' j' ((hh'_iff k' j').mp (by rw [hj_inv]; dsimp only [k']; omega)))
  · intro k i hki
    let k' : Fin c := ⟨c - 1 - k.val, by omega⟩
    let i' : Fin a := ⟨a - 1 - i.val, by omega⟩
    have hk_inv : (⟨c - 1 - k'.val, by omega⟩ : Fin c) = k := Fin.ext (by dsimp only [k']; omega)
    exact cjk_sym_mod hd _ _ (h2 i' k' ((hg'_iff i' k').mp (by rw [hk_inv]; dsimp only [i']; omega)))

lemma cjk_quotient_S3 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (f : Fin a → ℕ) (g : Fin b → ℕ) (h : Fin c → ℕ)
    (hfl : ∀ i, f i ≤ b) (hgl : ∀ j, g j ≤ c) (hhl : ∀ k, h k ≤ a)
    (hfs : ∀ i₁ i₂, i₁ < i₂ → f i₁ < f i₂)
    (hgs : ∀ j₁ j₂, j₁ < j₂ → g j₁ < g j₂)
    (hhs : ∀ k₁ k₂, k₁ < k₂ → h k₁ < h k₂)
    (hTF' : ∀ i j k, ¬ (f i ≤ j.val ∧ g j ≤ k.val ∧ h k ≤ i.val))
    (hXY : ∀ i j, j.val < f i → ∃ k, g j ≤ k.val ∧ h k ≤ i.val)
    (hYZ : ∀ j k, k.val < g j → ∃ i, f i ≤ j.val ∧ h k ≤ i.val)
    (hZX : ∀ k i, i.val < h k → ∃ j, f i ≤ j.val ∧ g j ≤ k.val) :
    ∃ (d : ℕ) (_ : 1 ≤ d) (φX : Fin a → Fin (3 * d - 1)) (φY : Fin b → Fin (3 * d - 1))
      (φZ : Fin c → Fin (3 * d - 1)),
      (∀ i j, f i ≤ j.val →
        d ≤ ((φY j).val + (3 * d - 1) - (φX i).val) % (3 * d - 1) ∧
        ((φY j).val + (3 * d - 1) - (φX i).val) % (3 * d - 1) < 2 * d) ∧
      (∀ j k, g j ≤ k.val →
        d ≤ ((φZ k).val + (3 * d - 1) - (φY j).val) % (3 * d - 1) ∧
        ((φZ k).val + (3 * d - 1) - (φY j).val) % (3 * d - 1) < 2 * d) ∧
      (∀ k i, h k ≤ i.val →
        d ≤ ((φX i).val + (3 * d - 1) - (φZ k).val) % (3 * d - 1) ∧
        ((φX i).val + (3 * d - 1) - (φZ k).val) % (3 * d - 1) < 2 * d) := by
  by_cases h1 : a ≤ b
  · by_cases h2 : b ≤ c
    · exact cjk_quotient_ordered ha h1 h2 f g h hfl hgl hhl hfs hgs hhs hTF' hXY hYZ hZX
    · by_cases h3 : a ≤ c
      · obtain ⟨d, hd, φZ, φX, φY, p1, p2, p3⟩ := cjk_quotient_rev hc ha hb h f g hhl hfl hgl hhs hfs hgs
          (fun k i j ⟨x1, x2, x3⟩ => hTF' i j k ⟨x2, x3, x1⟩) hZX
          (fun i j hlt => by obtain ⟨k, q1, q2⟩ := hXY i j hlt; exact ⟨k, q2, q1⟩)
          (fun j k hlt => by obtain ⟨i, q1, q2⟩ := hYZ j k hlt; exact ⟨i, q2, q1⟩) h3 (by omega)
        exact ⟨d, hd, φX, φY, φZ, p2, p3, p1⟩
      · obtain ⟨d, hd, φZ, φX, φY, p1, p2, p3⟩ := cjk_quotient_ordered hc (by omega) h1 h f g
          hhl hfl hgl hhs hfs hgs (fun k i j ⟨x1, x2, x3⟩ => hTF' i j k ⟨x2, x3, x1⟩) hZX
          (fun i j hlt => by obtain ⟨k, q1, q2⟩ := hXY i j hlt; exact ⟨k, q2, q1⟩)
          (fun j k hlt => by obtain ⟨i, q1, q2⟩ := hYZ j k hlt; exact ⟨i, q2, q1⟩)
        exact ⟨d, hd, φX, φY, φZ, p2, p3, p1⟩
  · by_cases h2 : a ≤ c
    · exact cjk_quotient_rev ha hb hc f g h hfl hgl hhl hfs hgs hhs hTF' hXY hYZ hZX (by omega) h2
    · by_cases h3 : b ≤ c
      · obtain ⟨d, hd, φY, φZ, φX, p1, p2, p3⟩ := cjk_quotient_ordered hb h3 (by omega) g h f
          hgl hhl hfl hgs hhs hfs (fun j k i ⟨x1, x2, x3⟩ => hTF' i j k ⟨x3, x1, x2⟩)
          (fun j k hlt => by obtain ⟨i, q1, q2⟩ := hYZ j k hlt; exact ⟨i, q2, q1⟩)
          (fun k i hlt => by obtain ⟨j, q1, q2⟩ := hZX k i hlt; exact ⟨j, q2, q1⟩) hXY
        exact ⟨d, hd, φX, φY, φZ, p3, p1, p2⟩
      · obtain ⟨d, hd, φY, φZ, φX, p1, p2, p3⟩ := cjk_quotient_rev hb hc ha g h f hgl hhl hfl hgs hhs hfs
          (fun j k i ⟨x1, x2, x3⟩ => hTF' i j k ⟨x3, x1, x2⟩)
          (fun j k hlt => by obtain ⟨i, q1, q2⟩ := hYZ j k hlt; exact ⟨i, q2, q1⟩)
          (fun k i hlt => by obtain ⟨j, q1, q2⟩ := hZX k i hlt; exact ⟨j, q2, q1⟩) hXY (by omega) (by omega)
        exact ⟨d, hd, φX, φY, φZ, p3, p1, p2⟩

theorem chen_jin_koh_hom_andrasfai {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (h3col : G.Colorable 3)
    (h3d : ∀ v : V, 𝒩            V < 3 * (G.neighborSet v).ncard) :
    ∃ (d : ℕ) (_ : 1 ≤ d) (φ : V → Fin (3 * d - 1)),
      ∀ u v : V, G.Adj u v →
        d ≤ ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) ∧
        ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) < 2 * d := by
  classical
  obtain ⟨c3⟩ := h3col
  let col : V → Fin 3 := fun v => c3 v
  have hcol : ∀ u v : V, G.Adj u v → col u ≠ col v := fun u v h => c3.valid h
  obtain ⟨H, hGH, hHTF, hHcol, hHmax⟩ := exists_maximal_threeColorable_triangleFree G hTF col hcol
  -- Sufficient to find And(d) homomorphism for H
  suffices hH : ∃ (d : ℕ) (_ : 1 ≤ d) (φ : V → Fin (3 * d - 1)),
      ∀ u v : V, H.Adj u v →
        d ≤ ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) ∧
        ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) < 2 * d by
    obtain ⟨d, hd, φ, hφ⟩ := hH
    exact ⟨d, hd, φ, fun u v huv => hφ u v (hGH huv)⟩
  set n := 𝒩            V
  have hH3d : ∀ v : V, n < 3 * #(𝒞.filter           (H.Adj v)) := by
    intro v
    have h1 := h3d v
    rw [𝒶                          ] at h1
    have hsub : (G.neighborSet v).toFinset ⊆ 𝒞.filter           (H.Adj v) := by
      intro w hw; exact 𝒜.mpr                 ⟨𝒦               _, hGH (𝓳.mp                hw)⟩
    have := 𝒯                   hsub; omega
  let P : Fin 3 → Finset V := fun c => 𝒞.filter           (fun v => col v = c)
  -- If any color class is empty, H is bipartite -> And(1) = K_2!
  by_cases h0 : P 0 = ∅
  · refine ⟨1, le_refl 1, fun v => if col v = 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩, ?_⟩
    intro u v huv
    have hne := hHcol u v huv
    have hu0 : col u ≠ 0 := fun hc => 𝓔                   u (h0 ▸ 𝒜.mpr                 ⟨𝒦               _, hc⟩)
    have hv0 : col v ≠ 0 := fun hc => 𝓔                   v (h0 ▸ 𝒜.mpr                 ⟨𝒦               _, hc⟩)
    generalize hcu : col u = cu at hne hu0 ⊢; generalize hcv : col v = cv at hne hv0 ⊢
    fin_cases cu <;> fin_cases cv <;> simp_all
  by_cases h1 : P 1 = ∅
  · refine ⟨1, le_refl 1, fun v => if col v = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, ?_⟩
    intro u v huv
    have hne := hHcol u v huv
    have hu1 : col u ≠ 1 := fun hc => 𝓔                   u (h1 ▸ 𝒜.mpr                 ⟨𝒦               _, hc⟩)
    have hv1 : col v ≠ 1 := fun hc => 𝓔                   v (h1 ▸ 𝒜.mpr                 ⟨𝒦               _, hc⟩)
    generalize hcu : col u = cu at hne hu1 ⊢; generalize hcv : col v = cv at hne hv1 ⊢
    fin_cases cu <;> fin_cases cv <;> simp_all
  by_cases h2 : P 2 = ∅
  · refine ⟨1, le_refl 1, fun v => if col v = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, ?_⟩
    intro u v huv
    have hne := hHcol u v huv
    have hu2 : col u ≠ 2 := fun hc => 𝓔                   u (h2 ▸ 𝒜.mpr                 ⟨𝒦               _, hc⟩)
    have hv2 : col v ≠ 2 := fun hc => 𝓔                   v (h2 ▸ 𝒜.mpr                 ⟨𝒦               _, hc⟩)
    generalize hcu : col u = cu at hne hu2 ⊢; generalize hcv : col v = cv at hne hv2 ⊢
    fin_cases cu <;> fin_cases cv <;> simp_all
  have hP_ne : ∀ c : Fin 3, (P c).Nonempty := fun c => by
    fin_cases c
    · exact 𝓯.mpr                            h0
    · exact 𝓯.mpr                            h1
    · exact 𝓯.mpr                            h2
  -- Step 1: No induced 2K_2 between any two distinct color classes (6-line C_6 cap-2 proof!)
  have hno2K2 : ∀ c1 c2 : Fin 3, c1 ≠ c2 → ∀ x1 ∈ P c1, ∀ x2 ∈ P c1, ∀ y1 ∈ P c2, ∀ y2 ∈ P c2,
      H.Adj x1 y1 → H.Adj x2 y2 → ¬ H.Adj x1 y2 → ¬ H.Adj x2 y1 → False := by
    intro c1 c2 hc12 x1 hx1 x2 hx2 y1 hy1 y2 hy2 h11 h22 h12 h21
    have hcx1 : col x1 = c1 := (𝒜.mp                 hx1).2
    have hcx2 : col x2 = c1 := (𝒜.mp                 hx2).2
    have hcy1 : col y1 = c2 := (𝒜.mp                 hy1).2
    have hcy2 : col y2 = c2 := (𝒜.mp                 hy2).2
    obtain ⟨z1, hz1x, hz1y⟩ := hHmax x1 y2 (by rw [hcx1, hcy2]; exact hc12) h12
    obtain ⟨z2, hz2x, hz2y⟩ := hHmax x2 y1 (by rw [hcx2, hcy1]; exact hc12) h21
    let c3' : Fin 3 := 0 - c1 - c2
    have hc3_ne1 : c1 ≠ c3' := by dsimp only [c3']; fin_cases c1 <;> fin_cases c2 <;> first | exact (hc12 rfl).elim | decide
    have hc3_ne2 : c2 ≠ c3' := by dsimp only [c3']; fin_cases c1 <;> fin_cases c2 <;> first | exact (hc12 rfl).elim | decide
    have hc3_eq : ∀ z : V, col z ≠ c1 → col z ≠ c2 → col z = c3' := fun z hz1 hz2 =>
      fin3_third hc12 hc3_ne1 hc3_ne2 hz1 hz2
    have hcz1 : col z1 = c3' := hc3_eq z1 (by rw [← hcx1]; exact hHcol z1 x1 hz1x.symm)
      (by rw [← hcy2]; exact hHcol z1 y2 hz1y.symm)
    have hcz2 : col z2 = c3' := hc3_eq z2 (by rw [← hcx2]; exact hHcol z2 x2 hz2x.symm)
      (by rw [← hcy1]; exact hHcol z2 y1 hz2y.symm)
    let w : Fin 6 → V := ![x1, y1, z2, x2, y2, z1]
    have hw_cap2 : ∀ u : V, #(𝒞.filter           (fun i : Fin 6 => H.Adj u (w i))) ≤ 2 := by
      intro u
      let b : Fin 6 → ℕ := fun i => if H.Adj u (w i) then 1 else 0
      have hcard : #(𝒞.filter           (fun i : Fin 6 => H.Adj u (w i))) =
          b 0 + b 1 + b 2 + b 3 + b 4 + b 5 := by rw [𝓀                 , Fin.sum_univ_six]
      rw [hcard]
      have hna : ∀ {i j : Fin 6}, H.Adj (w i) (w j) → b i + b j ≤ 1 := by
        intro i j hij; dsimp only [b]
        by_cases hi : H.Adj u (w i) <;> by_cases hj : H.Adj u (w j)
        · exact (not_adj_of_cliqueFree_three hHTF hi hij hj).elim
        all_goals simp [hi, hj]
      have h01 := hna (show H.Adj (w 0) (w 1) from h11)
      have h12' := hna (show H.Adj (w 1) (w 2) from hz2y)
      have h23 := hna (show H.Adj (w 2) (w 3) from hz2x.symm)
      have h34 := hna (show H.Adj (w 3) (w 4) from h22)
      have h45 := hna (show H.Adj (w 4) (w 5) from hz1y)
      have h50 := hna (show H.Adj (w 5) (w 0) from hz1x.symm)
      have hcol_zero : ∀ {i : Fin 6}, col u = col (w i) → b i = 0 := by
        intro i hc; dsimp only [b]; rw [if_neg (fun h => hHcol u (w i) h hc)]
      have hcu : col u = c1 ∨ col u = c2 ∨ col u = c3' := by
        by_cases h1' : col u = c1
        · exact Or.inl h1'
        · by_cases h2' : col u = c2
          · exact Or.inr (Or.inl h2')
          · exact Or.inr (Or.inr (hc3_eq u h1' h2'))
      rcases hcu with hc | hc | hc
      · have : b 0 = 0 := hcol_zero (show col u = col x1 by rw [hc, hcx1])
        have : b 3 = 0 := hcol_zero (show col u = col x2 by rw [hc, hcx2])
        omega
      · have : b 1 = 0 := hcol_zero (show col u = col y1 by rw [hc, hcy1])
        have : b 4 = 0 := hcol_zero (show col u = col y2 by rw [hc, hcy2])
        omega
      · have : b 2 = 0 := hcol_zero (show col u = col z2 by rw [hc, hcz2])
        have : b 5 = 0 := hcol_zero (show col u = col z1 by rw [hc, hcz1])
        omega
    have hsum_le : ∑ i : Fin 6, #(𝒞.filter           (H.Adj (w i))) ≤ 2 * n := by
      have hswap : ∑ i : Fin 6, #(𝒞.filter           (H.Adj (w i))) =
          ∑ u : V, #(𝒞.filter           (fun i : Fin 6 => H.Adj u (w i))) := by
        simp_rw [𝓀                 ]; rw [𝓋              ]
        apply 𝒬                rfl; intro u _
        apply 𝒬                rfl; intro i _; simp [H.adj_comm]
      rw [hswap]
      calc _ ≤ ∑ _u : V, 2 := 𝒾                 (fun u _ => hw_cap2 u)
        _ = 2 * n := by rw [𝒲               , 𝒳               , smul_eq_mul, mul_comm]
    have hsum_gt : 6 * n < 3 * ∑ i : Fin 6, #(𝒞.filter           (H.Adj (w i))) := by
      rw [𝒽             ]
      have hlt := 𝓮                             (s := (𝒞           : Finset (Fin 6))) (by simp)
        (fun i _ => hH3d (w i))
      rw [𝒲               , 𝒳               , 𝓫               , smul_eq_mul] at hlt
      omega
    omega
  -- Step 2: Total inclusion ordering + opposite monotonicity of neighborhoods on each color class
  have hnbhd_total : ∀ c1 c2 : Fin 3, c1 ≠ c2 → ∀ x1 ∈ P c1, ∀ x2 ∈ P c1,
      (P c2).filter (H.Adj x1) ⊆ (P c2).filter (H.Adj x2) ∨
      (P c2).filter (H.Adj x2) ⊆ (P c2).filter (H.Adj x1) := by
    intro c1 c2 hc12 x1 hx1 x2 hx2
    by_contra hnot; push Not at hnot
    obtain ⟨h1, h2⟩ := hnot
    obtain ⟨y1, hy1, hy1n⟩ := 𝓱.mp                 h1
    obtain ⟨y2, hy2, hy2n⟩ := 𝓱.mp                 h2
    have hy1' := 𝒜.mp                 hy1; have hy2' := 𝒜.mp                 hy2
    exact hno2K2 c1 c2 hc12 x1 hx1 x2 hx2 y1 hy1'.1 y2 hy2'.1 hy1'.2 hy2'.2
      (fun h => hy2n (𝒜.mpr                 ⟨hy2'.1, h⟩))
      (fun h => hy1n (𝒜.mpr                 ⟨hy1'.1, h⟩))
  have hnbhd_eq_iff : ∀ c1 c2 c3' : Fin 3, c1 ≠ c2 → c1 ≠ c3' → c2 ≠ c3' →
      ∀ x1 ∈ P c1, ∀ x2 ∈ P c1,
      (P c2).filter (H.Adj x1) = (P c2).filter (H.Adj x2) →
      (P c3').filter (H.Adj x1) = (P c3').filter (H.Adj x2) := by
    intro c1 c2 c3' h12 h13 h23 x1 hx1 x2 hx2 heq
    have hsub : ∀ u ∈ P c1, ∀ v ∈ P c1, (P c2).filter (H.Adj u) = (P c2).filter (H.Adj v) →
        (P c3').filter (H.Adj u) ⊆ (P c3').filter (H.Adj v) := by
      intro u hu v hv huv z hz
      have hz' := 𝒜.mp                 hz
      apply 𝒜.mpr                ; refine ⟨hz'.1, ?_⟩
      by_contra hna
      have hcv : col v = c1 := (𝒜.mp                 hv).2
      have hcz : col z = c3' := (𝒜.mp                 hz'.1).2
      obtain ⟨y, hyv, hyz⟩ := hHmax v z (by rw [hcv, hcz]; exact h13) hna
      have hcy : col y = c2 :=
        fin3_third h13 h12 h23.symm (by rw [← hcv]; exact (hHcol v y hyv).symm)
          (by rw [← hcz]; exact (hHcol z y hyz).symm)
      have hy_in : y ∈ (P c2).filter (H.Adj v) :=
        𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒦               _, hcy⟩, hyv⟩
      rw [← huv] at hy_in
      exact not_adj_of_cliqueFree_three hHTF (𝒜.mp                 hy_in).2 hyz.symm hz'.2
    exact Finset.Subset.antisymm (hsub x1 hx1 x2 hx2 heq) (hsub x2 hx2 x1 hx1 heq.symm)
  have hnbhd_opp : ∀ c1 c2 c3' : Fin 3, c1 ≠ c2 → c1 ≠ c3' → c2 ≠ c3' →
      ∀ x1 ∈ P c1, ∀ x2 ∈ P c1,
      (P c2).filter (H.Adj x2) ⊂ (P c2).filter (H.Adj x1) →
      (P c3').filter (H.Adj x1) ⊂ (P c3').filter (H.Adj x2) := by
    intro c1 c2 c3' h12 h13 h23 x1 hx1 x2 hx2 hssub
    have hsub3 : (P c3').filter (H.Adj x1) ⊆ (P c3').filter (H.Adj x2) := by
      intro z hz
      have hz' := 𝒜.mp                 hz
      apply 𝒜.mpr                ; refine ⟨hz'.1, ?_⟩
      by_contra hna
      obtain ⟨y, hy1, hy2⟩ := 𝔍                        hssub
      have hy1' := 𝒜.mp                 hy1
      have hna_y : ¬ H.Adj x2 y := fun h => hy2 (𝒜.mpr                 ⟨hy1'.1, h⟩)
      have hcx2 : col x2 = c1 := (𝒜.mp                 hx2).2
      have hcy : col y = c2 := (𝒜.mp                 hy1'.1).2
      obtain ⟨z', hz'x2, hz'y⟩ := hHmax x2 y (by rw [hcx2, hcy]; exact h12) hna_y
      have hcz' : col z' = c3' :=
        fin3_third h12 h13 h23 (by rw [← hcx2]; exact (hHcol x2 z' hz'x2).symm)
          (by rw [← hcy]; exact (hHcol y z' hz'y).symm)
      have hna_z' : ¬ H.Adj x1 z' := fun h => not_adj_of_cliqueFree_three hHTF hy1'.2 hz'y h
      exact hno2K2 c1 c3' h13 x1 hx1 x2 hx2 z hz'.1 z' (𝒜.mpr                 ⟨𝒦               _, hcz'⟩)
        hz'.2 hz'x2 hna_z' hna
    rw [𝓆                           ]
    refine ⟨hsub3, fun heq => ?_⟩
    exact (𝓆.mp                            hssub).2 (hnbhd_eq_iff c1 c3' c2 h13 h12 h23.symm x1 hx1 x2 hx2 heq).symm
  -- Step 3: Build decreasing-degree representatives for each color class c -> next color (c + 1)
  let degNext : Fin 3 → V → ℕ := fun c x => #((P (c + 1)).filter (H.Adj x))
  let degSet : Fin 3 → Finset ℕ := fun c => (P c).image (degNext c)
  let sz : Fin 3 → ℕ := fun c => #(degSet c)
  have hsz_pos : ∀ c : Fin 3, 1 ≤ sz c := fun c =>
    𝔈.mpr               ((hP_ne c).image _)
  -- Decreasing enumeration of degSet c via orderIsoOfFin
  let degVal : (c : Fin 3) → Fin (sz c) → ℕ := fun c i =>
    (𝓛                    (degSet c) rfl ⟨sz c - 1 - i.val, by change sz c - 1 - i.val < sz c; have := i.isLt; omega⟩).val
  have hdegVal_mem : ∀ (c : Fin 3) (i : Fin (sz c)), degVal c i ∈ degSet c := fun c i =>
    (𝓛                    (degSet c) rfl ⟨sz c - 1 - i.val, by change sz c - 1 - i.val < sz c; have := i.isLt; omega⟩).property
  have hdegVal_strict : ∀ (c : Fin 3) (i j : Fin (sz c)), i < j → degVal c j < degVal c i := by
    intro c i j hij
    have hi := i.isLt; have hj := j.isLt; have hlt' := Fin.lt_def.mp hij
    have hlt : (⟨sz c - 1 - j.val, by omega⟩ : Fin (sz c)) < ⟨sz c - 1 - i.val, by omega⟩ :=
      Fin.lt_def.mpr (by dsimp only; omega)
    exact (𝓛                    (degSet c) (rfl : #(degSet c) = sz c)).strictMono hlt
  have hex_rep : ∀ (c : Fin 3) (i : Fin (sz c)), ∃ x ∈ P c, degNext c x = degVal c i :=
    fun c i => 𝒸.mp                (hdegVal_mem c i)
  let rep : (c : Fin 3) → Fin (sz c) → V := fun c i => (hex_rep c i).choose
  have hrep_mem : ∀ (c : Fin 3) (i : Fin (sz c)), rep c i ∈ P c := fun c i => (hex_rep c i).choose_spec.1
  have hrep_deg : ∀ (c : Fin 3) (i : Fin (sz c)), degNext c (rep c i) = degVal c i :=
    fun c i => (hex_rep c i).choose_spec.2
  -- Every x ∈ P c is a full twin of rep c (idx c x)
  have hex_idx : ∀ (c : Fin 3) (x : V), x ∈ P c → ∃ i : Fin (sz c), degNext c x = degVal c i := by
    intro c x hx
    have hmem : degNext c x ∈ degSet c := 𝔏                       _ hx
    let j : Fin (sz c) := (𝓛                    (degSet c) (rfl : #(degSet c) = sz c)).symm ⟨degNext c x, hmem⟩
    have hj := j.isLt
    refine ⟨⟨sz c - 1 - j.val, by omega⟩, ?_⟩
    dsimp only [degVal]
    have hsub : (⟨sz c - 1 - (sz c - 1 - j.val), by omega⟩ : Fin (sz c)) = j := Fin.ext (by dsimp only; omega)
    rw [hsub]
    exact (congrArg Subtype.val ((𝓛                    (degSet c) (rfl : #(degSet c) = sz c)).apply_symm_apply ⟨degNext c x, hmem⟩)).symm
  let idx : (c : Fin 3) → (x : V) → x ∈ P c → Fin (sz c) := fun c x hx => (hex_idx c x hx).choose
  have hidx_deg : ∀ (c : Fin 3) (x : V) (hx : x ∈ P c), degNext c x = degNext c (rep c (idx c x hx)) := by
    intro c x hx; rw [hrep_deg]; exact (hex_idx c x hx).choose_spec
  have hsame_deg_twin : ∀ (c : Fin 3) (x1 x2 : V), x1 ∈ P c → x2 ∈ P c →
      degNext c x1 = degNext c x2 → ∀ w : V, H.Adj x1 w ↔ H.Adj x2 w := by
    intro c x1 x2 hx1 hx2 hdeq w
    have hne1 : c ≠ c + 1 := by fin_cases c <;> decide
    have hne2 : c ≠ c + 2 := by fin_cases c <;> decide
    have hne12 : c + 1 ≠ c + 2 := by fin_cases c <;> decide
    have hN1 : (P (c + 1)).filter (H.Adj x1) = (P (c + 1)).filter (H.Adj x2) := by
      rcases hnbhd_total c (c + 1) hne1 x1 hx1 x2 hx2 with hsub | hsub
      · exact 𝓘                              hsub (by dsimp only [degNext] at hdeq; omega)
      · exact (𝓘                              hsub (by dsimp only [degNext] at hdeq; omega)).symm
    have hN2 : (P (c + 2)).filter (H.Adj x1) = (P (c + 2)).filter (H.Adj x2) :=
      hnbhd_eq_iff c (c + 1) (c + 2) hne1 hne2 hne12 x1 hx1 x2 hx2 hN1
    have hcw : col w = c ∨ col w = c + 1 ∨ col w = c + 2 := by
      generalize col w = cw; fin_cases c <;> fin_cases cw <;> simp
    rcases hcw with hc | hc | hc
    · have h1 : ¬ H.Adj x1 w := fun h => hHcol x1 w h ((𝒜.mp                 hx1).2.trans hc.symm)
      have h2 : ¬ H.Adj x2 w := fun h => hHcol x2 w h ((𝒜.mp                 hx2).2.trans hc.symm)
      exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
    · have hwP : w ∈ P (c + 1) := 𝒜.mpr                 ⟨𝒦               _, hc⟩
      have hiff := 𝓸.mp              hN1 w
      simp only [𝒜                , hwP, true_and] at hiff; exact hiff
    · have hwP : w ∈ P (c + 2) := 𝒜.mpr                 ⟨𝒦               _, hc⟩
      have hiff := 𝓸.mp              hN2 w
      simp only [𝒜                , hwP, true_and] at hiff; exact hiff
  -- Monotonicity of adjacency on representatives!
  have hrep_adj_mono : ∀ (c : Fin 3) (i₁ i₂ : Fin (sz c)), i₁ < i₂ →
      ∀ (j : Fin (sz (c + 1))), H.Adj (rep c i₂) (rep (c + 1) j) → H.Adj (rep c i₁) (rep (c + 1) j) := by
    intro c i₁ i₂ hlt j hadj
    have hne1 : c ≠ c + 1 := by fin_cases c <;> decide
    have hdlt : degNext c (rep c i₂) < degNext c (rep c i₁) := by
      rw [hrep_deg, hrep_deg]; exact hdegVal_strict c i₁ i₂ hlt
    have hsub : (P (c + 1)).filter (H.Adj (rep c i₂)) ⊆ (P (c + 1)).filter (H.Adj (rep c i₁)) := by
      rcases hnbhd_total c (c + 1) hne1 (rep c i₁) (hrep_mem c i₁) (rep c i₂) (hrep_mem c i₂) with h | h
      · have := 𝒯                   h; dsimp only [degNext] at hdlt; omega
      · exact h
    exact (𝒜.mp                 (hsub (𝒜.mpr                 ⟨hrep_mem (c + 1) j, hadj⟩))).2
  have hrep_adj_mono_right : ∀ (c : Fin 3) (j₁ j₂ : Fin (sz (c + 1))), j₁ < j₂ →
      ∀ (i : Fin (sz c)), H.Adj (rep c i) (rep (c + 1) j₁) → H.Adj (rep c i) (rep (c + 1) j₂) := by
    intro c j₁ j₂ hlt i hadj
    have hne1 : c + 1 ≠ c + 2 := by fin_cases c <;> decide
    have hne2 : c + 1 ≠ c := by fin_cases c <;> decide
    have hne3 : c + 2 ≠ c := by fin_cases c <;> decide
    have hdlt : degNext (c + 1) (rep (c + 1) j₂) < degNext (c + 1) (rep (c + 1) j₁) := by
      rw [hrep_deg, hrep_deg]; exact hdegVal_strict (c + 1) j₁ j₂ hlt
    have hssub : (P (c + 2)).filter (H.Adj (rep (c + 1) j₂)) ⊂ (P (c + 2)).filter (H.Adj (rep (c + 1) j₁)) := by
      rw [𝓆                           ]
      refine ⟨?_, fun heq => by have := congrArg 𝔇           heq; dsimp only [degNext] at hdlt; rw [show c + 1 + 1 = c + 2 by fin_cases c <;> decide] at hdlt; omega⟩
      rcases hnbhd_total (c + 1) (c + 2) hne1 (rep (c + 1) j₁) (hrep_mem _ j₁) (rep (c + 1) j₂) (hrep_mem _ j₂) with h | h
      · have := 𝒯                   h; dsimp only [degNext] at hdlt; rw [show c + 1 + 1 = c + 2 by fin_cases c <;> decide] at hdlt; omega
      · exact h
    have hopp := hnbhd_opp (c + 1) (c + 2) c hne1 hne2 hne3 (rep (c + 1) j₁) (hrep_mem _ j₁)
      (rep (c + 1) j₂) (hrep_mem _ j₂) hssub
    exact (𝒜.mp                 (hopp.1 (𝒜.mpr                 ⟨hrep_mem c i, hadj.symm⟩))).2.symm
  -- Threshold function thr c i := sz (c + 1) - #{j | rep c i ~ rep (c + 1) j}
  let thr : (c : Fin 3) → Fin (sz c) → ℕ := fun c i =>
    sz (c + 1) - #(𝒞.filter           (fun j : Fin (sz (c + 1)) => H.Adj (rep c i) (rep (c + 1) j)))
  have hthr_iff : ∀ (c : Fin 3) (i : Fin (sz c)) (j : Fin (sz (c + 1))),
      H.Adj (rep c i) (rep (c + 1) j) ↔ thr c i ≤ j.val := by
    intro c i j
    set S := 𝒞.filter           (fun j' : Fin (sz (c + 1)) => H.Adj (rep c i) (rep (c + 1) j'))
    have hS_up : ∀ j₁ j₂ : Fin (sz (c + 1)), j₁ ∈ S → j₁ ≤ j₂ → j₂ ∈ S := by
      intro j₁ j₂ hj1 hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hj1
      · exact 𝒜.mpr                 ⟨𝒦               _, hrep_adj_mono_right c j₁ j₂ hlt i (𝒜.mp                 hj1).2⟩
    have hS_eq : S = 𝒞.filter           (fun j' : Fin (sz (c + 1)) => sz (c + 1) - #S ≤ j'.val) := by
      have hcard_R : #(𝒞.filter           (fun j' : Fin (sz (c + 1)) => sz (c + 1) - #S ≤ j'.val)) = #S := by
        have hS_le : #S ≤ sz (c + 1) := by
          calc #S ≤ #(𝒞           : Finset (Fin (sz (c + 1)))) := 𝒯                   (𝒴                    _ _)
            _ = sz (c + 1) := by simp
        refine (𝓃               (fun (j' : Fin (sz (c + 1))) _ => j'.val - (sz (c + 1) - #S)) ?_ ?_ ?_).trans (𝒻                 #S)
        · intro j' hj'; exact 𝒥.mpr                (by have := (𝒜.mp                 hj').2; omega)
        · intro j₁ hj₁ j₂ hj₂ heq
          have := (𝒜.mp                 hj₁).2; have := (𝒜.mp                 hj₂).2; exact Fin.ext (by omega)
        · intro m hm; have hm' := 𝒥.mp                hm
          exact ⟨⟨sz (c + 1) - #S + m, by omega⟩, 𝒜.mpr                 ⟨𝒦               _, by dsimp only; omega⟩, by dsimp only; omega⟩
      by_cases hsub : S ⊆ 𝒞.filter           (fun j' : Fin (sz (c + 1)) => sz (c + 1) - #S ≤ j'.val)
      · exact 𝓘                              hsub (by omega)
      · exfalso
        obtain ⟨j₀, hj₀S, hj₀not⟩ := 𝓱.mp                 hsub
        have hj₀_lt : j₀.val < sz (c + 1) - #S := by
          simp only [𝒜                , 𝒦              , true_and] at hj₀not; omega
        have hge : 𝒞.filter           (fun j' : Fin (sz (c + 1)) => j₀.val ≤ j'.val) ⊆ S :=
          fun j' hj' => hS_up j₀ j' hj₀S (Fin.le_def.mpr (𝒜.mp                 hj').2)
        have hcard_ge : #(𝒞.filter           (fun j' : Fin (sz (c + 1)) => j₀.val ≤ j'.val)) = sz (c + 1) - j₀.val := by
          refine (𝓃               (fun (j' : Fin (sz (c + 1))) _ => j'.val - j₀.val) ?_ ?_ ?_).trans (𝒻                 (sz (c + 1) - j₀.val))
          · intro j' hj'; exact 𝒥.mpr                (by have := (𝒜.mp                 hj').2; omega)
          · intro j₁ hj₁ j₂ hj₂ heq; have := (𝒜.mp                 hj₁).2; have := (𝒜.mp                 hj₂).2; exact Fin.ext (by omega)
          · intro m hm; have hm' := 𝒥.mp                hm
            exact ⟨⟨j₀.val + m, by omega⟩, 𝒜.mpr                 ⟨𝒦               _, by dsimp only; omega⟩, by dsimp only; omega⟩
        have := 𝒯                   hge; omega
    have hmem := 𝓸.mp              hS_eq j
    simp only [S, 𝒜                , 𝒦              , true_and] at hmem
    exact hmem
  have hthr_le : ∀ (c : Fin 3) (i : Fin (sz c)), thr c i ≤ sz (c + 1) := fun _ _ => 𝔎          _ _
  have hthr_sm : ∀ (c : Fin 3) (i₁ i₂ : Fin (sz c)), i₁ < i₂ → thr c i₁ < thr c i₂ := by
    intro c i₁ i₂ hlt
    have hdlt : degNext c (rep c i₂) < degNext c (rep c i₁) := by
      rw [hrep_deg, hrep_deg]; exact hdegVal_strict c i₁ i₂ hlt
    have hne1 : c ≠ c + 1 := by fin_cases c <;> decide
    have hssub : (P (c + 1)).filter (H.Adj (rep c i₂)) ⊂ (P (c + 1)).filter (H.Adj (rep c i₁)) := by
      rw [𝓆                           ]
      refine ⟨?_, fun heq => by have := congrArg 𝔇           heq; dsimp only [degNext] at hdlt; omega⟩
      rcases hnbhd_total c (c + 1) hne1 (rep c i₁) (hrep_mem c i₁) (rep c i₂) (hrep_mem c i₂) with h | h
      · have := 𝒯                   h; dsimp only [degNext] at hdlt; omega
      · exact h
    obtain ⟨y, hy1, hy2⟩ := 𝔍                        hssub
    have hy1' := 𝒜.mp                 hy1
    let j := idx (c + 1) y hy1'.1
    have htwin := hsame_deg_twin (c + 1) y (rep (c + 1) j) hy1'.1 (hrep_mem _ j) (hidx_deg _ y hy1'.1)
    have hadj1 : H.Adj (rep c i₁) (rep (c + 1) j) := ((htwin (rep c i₁)).mp hy1'.2.symm).symm
    have hna2 : ¬ H.Adj (rep c i₂) (rep (c + 1) j) := fun h =>
      hy2 (𝒜.mpr                 ⟨hy1'.1, ((htwin (rep c i₂)).mpr h.symm).symm⟩)
    rw [hthr_iff] at hadj1 hna2; omega
  -- Helper: lift any valid quotient homomorphism (φ0, φ1, φ2) to H : SimpleGraph V!
  have hlift : ∀ (d : ℕ) (hd : 1 ≤ d)
      (φ0 : Fin (sz 0) → Fin (3 * d - 1)) (φ1 : Fin (sz 1) → Fin (3 * d - 1))
      (φ2 : Fin (sz 2) → Fin (3 * d - 1)),
      (∀ i j, thr 0 i ≤ j.val →
        d ≤ ((φ1 j).val + (3 * d - 1) - (φ0 i).val) % (3 * d - 1) ∧
        ((φ1 j).val + (3 * d - 1) - (φ0 i).val) % (3 * d - 1) < 2 * d) →
      (∀ j k, thr 1 j ≤ k.val →
        d ≤ ((φ2 k).val + (3 * d - 1) - (φ1 j).val) % (3 * d - 1) ∧
        ((φ2 k).val + (3 * d - 1) - (φ1 j).val) % (3 * d - 1) < 2 * d) →
      (∀ k i, thr 2 k ≤ i.val →
        d ≤ ((φ0 i).val + (3 * d - 1) - (φ2 k).val) % (3 * d - 1) ∧
        ((φ0 i).val + (3 * d - 1) - (φ2 k).val) % (3 * d - 1) < 2 * d) →
      ∃ (d' : ℕ) (_ : 1 ≤ d') (φ : V → Fin (3 * d' - 1)),
        ∀ u v : V, H.Adj u v →
          d' ≤ ((φ v).val + (3 * d' - 1) - (φ u).val) % (3 * d' - 1) ∧
          ((φ v).val + (3 * d' - 1) - (φ u).val) % (3 * d' - 1) < 2 * d' := by
    intro d hd φ0 φ1 φ2 h01 h12 h20
    have hsym_mod : ∀ a b : Fin (3 * d - 1),
        (d ≤ (b.val + (3 * d - 1) - a.val) % (3 * d - 1) ∧ (b.val + (3 * d - 1) - a.val) % (3 * d - 1) < 2 * d) →
        (d ≤ (a.val + (3 * d - 1) - b.val) % (3 * d - 1) ∧ (a.val + (3 * d - 1) - b.val) % (3 * d - 1) < 2 * d) := by
      intro a b ⟨hlo, hhi⟩
      have ha := a.isLt; have hb := b.isLt
      by_cases hle : a.val ≤ b.val
      · have h1 : (b.val + (3 * d - 1) - a.val) % (3 * d - 1) = b.val - a.val := by
          rw [show b.val + (3 * d - 1) - a.val = (b.val - a.val) + (3 * d - 1) by omega,
            𝒷                , 𝒪                (by omega)]
        have h2 : (a.val + (3 * d - 1) - b.val) % (3 * d - 1) = (3 * d - 1) - (b.val - a.val) := by
          rw [show a.val + (3 * d - 1) - b.val = (3 * d - 1) - (b.val - a.val) by omega, 𝒪                (by omega)]
        omega
      · have h1 : (b.val + (3 * d - 1) - a.val) % (3 * d - 1) = b.val + (3 * d - 1) - a.val := 𝒪                (by omega)
        have h2 : (a.val + (3 * d - 1) - b.val) % (3 * d - 1) = a.val - b.val := by
          rw [show a.val + (3 * d - 1) - b.val = (a.val - b.val) + (3 * d - 1) by omega,
            𝒷                , 𝒪                (by omega)]
        omega
    let φ : V → Fin (3 * d - 1) := fun v =>
      if h0 : v ∈ P 0 then φ0 (idx 0 v h0)
      else if h1 : v ∈ P 1 then φ1 (idx 1 v h1)
      else if h2 : v ∈ P 2 then φ2 (idx 2 v h2)
      else ⟨0, by omega⟩
    refine ⟨d, hd, φ, ?_⟩
    intro u v huv
    have hmem_col : ∀ w : V, w ∈ P (col w) := fun w => 𝒜.mpr                 ⟨𝒦               _, rfl⟩
    have hnot_mem : ∀ w : V, ∀ c : Fin 3, col w ≠ c → w ∉ P c := fun w c hne hmem => hne (𝒜.mp                 hmem).2
    have hrep_adj : ∀ c1 c2 : Fin 3, ∀ hu : u ∈ P c1, ∀ hv : v ∈ P c2,
        H.Adj (rep c1 (idx c1 u hu)) (rep c2 (idx c2 v hv)) := by
      intro c1 c2 hu hv
      have h1 := (hsame_deg_twin c1 u (rep c1 (idx c1 u hu)) hu (hrep_mem c1 _) (hidx_deg c1 u hu) v).mp huv
      exact (hsame_deg_twin c2 v (rep c2 (idx c2 v hv)) hv (hrep_mem c2 _) (hidx_deg c2 v hv) _).mp h1.symm |>.symm
    have hne := hHcol u v huv
    have hcu : col u = 0 ∨ col u = 1 ∨ col u = 2 := by generalize col u = cu; fin_cases cu <;> simp
    have hcv : col v = 0 ∨ col v = 1 ∨ col v = 2 := by generalize col v = cv; fin_cases cv <;> simp
    rcases hcu with hu | hu | hu <;> rcases hcv with hv | hv | hv
    · exact (hne (hu.trans hv.symm)).elim
    · have hu0 : u ∈ P 0 := hu ▸ hmem_col u; have hv1 : v ∈ P 1 := hv ▸ hmem_col v
      have hv0 : v ∉ P 0 := hnot_mem v 0 (by rw [hv]; decide)
      simp only [φ, hu0, hv0, hv1, dite_true, dite_false]
      exact h01 _ _ ((hthr_iff 0 _ _).mp (hrep_adj 0 1 hu0 hv1))
    · have hu0 : u ∈ P 0 := hu ▸ hmem_col u; have hv2 : v ∈ P 2 := hv ▸ hmem_col v
      have hv0 : v ∉ P 0 := hnot_mem v 0 (by rw [hv]; decide)
      have hv1 : v ∉ P 1 := hnot_mem v 1 (by rw [hv]; decide)
      simp only [φ, hu0, hv0, hv1, hv2, dite_true, dite_false]
      exact hsym_mod _ _ (h20 _ _ ((hthr_iff 2 _ _).mp (hrep_adj 0 2 hu0 hv2).symm))
    · have hu1 : u ∈ P 1 := hu ▸ hmem_col u; have hv0 : v ∈ P 0 := hv ▸ hmem_col v
      have hu0 : u ∉ P 0 := hnot_mem u 0 (by rw [hu]; decide)
      simp only [φ, hu0, hu1, hv0, dite_true, dite_false]
      exact hsym_mod _ _ (h01 _ _ ((hthr_iff 0 _ _).mp (hrep_adj 1 0 hu1 hv0).symm))
    · exact (hne (hu.trans hv.symm)).elim
    · have hu1 : u ∈ P 1 := hu ▸ hmem_col u; have hv2 : v ∈ P 2 := hv ▸ hmem_col v
      have hu0 : u ∉ P 0 := hnot_mem u 0 (by rw [hu]; decide)
      have hv0 : v ∉ P 0 := hnot_mem v 0 (by rw [hv]; decide)
      have hv1 : v ∉ P 1 := hnot_mem v 1 (by rw [hv]; decide)
      simp only [φ, hu0, hu1, hv0, hv1, hv2, dite_true, dite_false]
      exact h12 _ _ ((hthr_iff 1 _ _).mp (hrep_adj 1 2 hu1 hv2))
    · have hu2 : u ∈ P 2 := hu ▸ hmem_col u; have hv0 : v ∈ P 0 := hv ▸ hmem_col v
      have hu0 : u ∉ P 0 := hnot_mem u 0 (by rw [hu]; decide)
      have hu1 : u ∉ P 1 := hnot_mem u 1 (by rw [hu]; decide)
      simp only [φ, hu0, hu1, hu2, hv0, dite_true, dite_false]
      exact h20 _ _ ((hthr_iff 2 _ _).mp (hrep_adj 2 0 hu2 hv0))
    · have hu2 : u ∈ P 2 := hu ▸ hmem_col u; have hv1 : v ∈ P 1 := hv ▸ hmem_col v
      have hu0 : u ∉ P 0 := hnot_mem u 0 (by rw [hu]; decide)
      have hu1 : u ∉ P 1 := hnot_mem u 1 (by rw [hu]; decide)
      have hv0 : v ∉ P 0 := hnot_mem v 0 (by rw [hv]; decide)
      simp only [φ, hu0, hu1, hu2, hv0, hv1, dite_true, dite_false]
      exact hsym_mod _ _ (h12 _ _ ((hthr_iff 1 _ _).mp (hrep_adj 2 1 hu2 hv1).symm))
    · exact (hne (hu.trans hv.symm)).elim
  -- Step 4: Verify quotient axioms and apply S_3 symmetry to invoke cjk_quotient_ordered!
  have hQ_TF : ∀ (i : Fin (sz 0)) (j : Fin (sz 1)) (k : Fin (sz 2)),
      ¬ (thr 0 i ≤ j.val ∧ thr 1 j ≤ k.val ∧ thr 2 k ≤ i.val) := by
    intro i j k ⟨h1, h2, h3⟩
    exact not_adj_of_cliqueFree_three hHTF ((hthr_iff 0 i j).mpr h1) ((hthr_iff 1 j k).mpr h2)
      ((hthr_iff 2 k i).mpr h3).symm
  have hQ_max01 : ∀ (i : Fin (sz 0)) (j : Fin (sz 1)),
      j.val < thr 0 i → ∃ k : Fin (sz 2), thr 1 j ≤ k.val ∧ thr 2 k ≤ i.val := by
    intro i j hlt
    have hna : ¬ H.Adj (rep 0 i) (rep 1 j) := by rw [hthr_iff 0 i j]; omega
    have hne : col (rep 0 i) ≠ col (rep 1 j) := by
      rw [(𝒜.mp                 (hrep_mem 0 i)).2, (𝒜.mp                 (hrep_mem 1 j)).2]; decide
    obtain ⟨w, hwi, hwj⟩ := hHmax _ _ hne hna
    have hcw : col w = 2 := fin3_third (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2)
      (by rw [← (𝒜.mp                 (hrep_mem 0 i)).2]; exact (hHcol _ w hwi).symm)
      (by rw [← (𝒜.mp                 (hrep_mem 1 j)).2]; exact (hHcol _ w hwj).symm)
    have hwP : w ∈ P 2 := 𝒜.mpr                 ⟨𝒦               _, hcw⟩
    let k := idx 2 w hwP
    have htwin := hsame_deg_twin 2 w (rep 2 k) hwP (hrep_mem 2 k) (hidx_deg 2 w hwP)
    exact ⟨k, (hthr_iff 1 j k).mp ((htwin _).mp hwj.symm).symm, (hthr_iff 2 k i).mp ((htwin _).mp hwi.symm)⟩
  have hQ_max12 : ∀ (j : Fin (sz 1)) (k : Fin (sz 2)),
      k.val < thr 1 j → ∃ i : Fin (sz 0), thr 0 i ≤ j.val ∧ thr 2 k ≤ i.val := by
    intro j k hlt
    have hna : ¬ H.Adj (rep 1 j) (rep 2 k) := by rw [hthr_iff 1 j k]; omega
    have hne : col (rep 1 j) ≠ col (rep 2 k) := by
      rw [(𝒜.mp                 (hrep_mem 1 j)).2, (𝒜.mp                 (hrep_mem 2 k)).2]; decide
    obtain ⟨w, hwj, hwk⟩ := hHmax _ _ hne hna
    have hcw : col w = 0 := fin3_third (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0)
      (by decide : (2 : Fin 3) ≠ 0)
      (by rw [← (𝒜.mp                 (hrep_mem 1 j)).2]; exact (hHcol _ w hwj).symm)
      (by rw [← (𝒜.mp                 (hrep_mem 2 k)).2]; exact (hHcol _ w hwk).symm)
    have hwP : w ∈ P 0 := 𝒜.mpr                 ⟨𝒦               _, hcw⟩
    let i := idx 0 w hwP
    have htwin := hsame_deg_twin 0 w (rep 0 i) hwP (hrep_mem 0 i) (hidx_deg 0 w hwP)
    exact ⟨i, (hthr_iff 0 i j).mp ((htwin _).mp hwj.symm), (hthr_iff 2 k i).mp ((htwin _).mp hwk.symm).symm⟩
  have hQ_max20 : ∀ (k : Fin (sz 2)) (i : Fin (sz 0)),
      i.val < thr 2 k → ∃ j : Fin (sz 1), thr 0 i ≤ j.val ∧ thr 1 j ≤ k.val := by
    intro k i hlt
    have hna : ¬ H.Adj (rep 2 k) (rep 0 i) := by rw [hthr_iff 2 k i]; omega
    have hne : col (rep 2 k) ≠ col (rep 0 i) := by
      rw [(𝒜.mp                 (hrep_mem 2 k)).2, (𝒜.mp                 (hrep_mem 0 i)).2]; decide
    obtain ⟨w, hwk, hwi⟩ := hHmax _ _ hne hna
    have hcw : col w = 1 := fin3_third (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 1)
      (by rw [← (𝒜.mp                 (hrep_mem 2 k)).2]; exact (hHcol _ w hwk).symm)
      (by rw [← (𝒜.mp                 (hrep_mem 0 i)).2]; exact (hHcol _ w hwi).symm)
    have hwP : w ∈ P 1 := 𝒜.mpr                 ⟨𝒦               _, hcw⟩
    let j := idx 1 w hwP
    have htwin := hsame_deg_twin 1 w (rep 1 j) hwP (hrep_mem 1 j) (hidx_deg 1 w hwP)
    exact ⟨j, (hthr_iff 0 i j).mp ((htwin _).mp hwi.symm).symm, (hthr_iff 1 j k).mp ((htwin _).mp hwk.symm)⟩
  obtain ⟨d, hd, φ0, φ1, φ2, h01, h12, h20⟩ := cjk_quotient_S3 (hsz_pos 0) (hsz_pos 1) (hsz_pos 2)
    (thr 0) (thr 1) (thr 2) (hthr_le 0) (hthr_le 1) (hthr_le 2)
    (hthr_sm 0) (hthr_sm 1) (hthr_sm 2) hQ_TF hQ_max01 hQ_max12 hQ_max20
  exact hlift d hd φ0 φ1 φ2 h01 h12 h20

theorem not_colorable_three_of_gt_third {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ 𝒩            V →
      50 * (G.induce V').edgeSet.ncard > 𝒩            V ^ 2)
    (h3d : ∀ v : V, 𝒩            V < 3 * (G.neighborSet v).ncard) :
    ¬ G.Colorable 3 := fun h3col => by
  obtain ⟨d, hd, φ, hφ⟩ := chen_jin_koh_hom_andrasfai G hTF h3col h3d
  exact not_hom_andrasfai G hH (fun H hHTF hHH => five_mul_edges_lt_sq H hHTF hHH) d hd φ hφ

lemma v8_indep_subset_nbhd (J : Finset (Fin 8))
    (hJ_indep : ∀ i ∈ J, ∀ j ∈ J, ¬ (j = i + 1 ∨ j = i + 4 ∨ j = i + 7)) :
    ∃ c : Fin 8, ∀ j ∈ J, j = c + 1 ∨ j = c + 4 ∨ j = c + 7 := by
  by_contra hall
  push Not at hall
  let b : Fin 8 → ℕ := fun i => if i ∈ J then 1 else 0
  have hna : ∀ i j : Fin 8, (j = i + 1 ∨ j = i + 4 ∨ j = i + 7) → b i + b j ≤ 1 := by
    intro i j hij; dsimp only [b]
    by_cases hi : i ∈ J <;> by_cases hj : j ∈ J
    · exact (hJ_indep i hi j hj hij).elim
    all_goals simp [hi, hj]
  have hnot_cov : ∀ c : Fin 8, b c + b (c + 2) + b (c + 3) + b (c + 5) + b (c + 6) ≥ 1 := by
    intro c
    obtain ⟨j, hjJ, hjnot⟩ := hall c
    have hj_in : j = c ∨ j = c + 2 ∨ j = c + 3 ∨ j = c + 5 ∨ j = c + 6 := by
      fin_cases c <;> fin_cases j <;> simp at hjnot ⊢
    have hbj : b j = 1 := by dsimp only [b]; simp [hjJ]
    rcases hj_in with rfl | rfl | rfl | rfl | rfl <;> omega
  have hc0 : b 0 + b 2 + b 3 + b 5 + b 6 ≥ 1 := hnot_cov 0
  have hc1 : b 1 + b 3 + b 4 + b 6 + b 7 ≥ 1 := hnot_cov 1
  have hc2 : b 2 + b 4 + b 5 + b 7 + b 0 ≥ 1 := hnot_cov 2
  have hc3 : b 3 + b 5 + b 6 + b 0 + b 1 ≥ 1 := hnot_cov 3
  have hc4 : b 4 + b 6 + b 7 + b 1 + b 2 ≥ 1 := hnot_cov 4
  have hc5 : b 5 + b 7 + b 0 + b 2 + b 3 ≥ 1 := hnot_cov 5
  have hc6 : b 6 + b 0 + b 1 + b 3 + b 4 ≥ 1 := hnot_cov 6
  have hc7 : b 7 + b 1 + b 2 + b 4 + b 5 ≥ 1 := hnot_cov 7
  have := hna 0 1 (by decide); have := hna 1 2 (by decide); have := hna 2 3 (by decide)
  have := hna 3 4 (by decide); have := hna 4 5 (by decide); have := hna 5 6 (by decide)
  have := hna 6 7 (by decide); have := hna 7 0 (by decide)
  have := hna 0 4 (by decide); have := hna 1 5 (by decide)
  have := hna 2 6 (by decide); have := hna 3 7 (by decide)
  have hle1 : ∀ i : Fin 8, b i ≤ 1 := fun i => by dsimp only [b]; split_ifs <;> omega
  have := hle1 0; have := hle1 1; have := hle1 2; have := hle1 3
  have := hle1 4; have := hle1 5; have := hle1 6; have := hle1 7
  omega

lemma exists_maximal_triangleFree {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧
      ∀ u v : V, u ≠ v → ¬ H.Adj u v → ∃ w : V, H.Adj u w ∧ H.Adj v w := by
  classical
  suffices h : ∀ m : ℕ, ∀ G : SimpleGraph V, G.CliqueFree 3 →
      𝒩            (Sym2 V) - #G.edgeFinset ≤ m →
      ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧
        ∀ u v : V, u ≠ v → ¬ H.Adj u v → ∃ w : V, H.Adj u w ∧ H.Adj v w from
    h (𝒩            (Sym2 V) - #G.edgeFinset) G hTF (le_refl _)
  intro m
  induction m with
  | zero =>
    intro G hTF hm
    refine ⟨G, le_refl _, hTF, ?_⟩
    intro u v huv hna
    exfalso
    have hcard : #G.edgeFinset ≤ 𝒩            (Sym2 V) := by
      rw [← 𝒳               ]; exact 𝒯                   (𝓌                  _)
    have heq : G.edgeFinset = 𝒞           := 𝔔                      _ (by omega)
    have hmem : s(u, v) ∈ G.edgeFinset := by rw [heq]; exact 𝒦               _
    exact hna (SimpleGraph.mem_edgeFinset.mp hmem)
  | succ m ih =>
    intro G hTF hm
    by_cases hmax : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w
    · exact ⟨G, le_refl _, hTF, hmax⟩
    · push Not at hmax
      obtain ⟨u, v, huv, hna, hno_cn⟩ := hmax
      let G' : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
      have hGG' : G ≤ G' := le_sup_left
      have hG'_adj : ∀ a b : V, G'.Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
        intro a b
        simp only [G', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, 𝓺                    ,
          Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
        constructor
        · rintro (h | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
          · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩
      have hG'_TF : G'.CliqueFree 3 := by
        intro s hs
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := 𝓜.mp                    hs.2
        have h1 : G'.Adj a b := hs.1 (by simp) (by simp) hab
        have h2 : G'.Adj b c := hs.1 (by simp) (by simp) hbc
        have h3 : G'.Adj a c := hs.1 (by simp) (by simp) hac
        rw [hG'_adj] at h1 h2 h3
        by_cases g1 : G.Adj a b
        · by_cases g2 : G.Adj b c
          · by_cases g3 : G.Adj a c
            · exact not_adj_of_cliqueFree_three hTF g1 g2 g3
            · rcases h3 with h3 | ⟨ha, hc⟩ | ⟨ha, hc⟩
              · exact g3 h3
              · rw [ha] at g1; rw [hc] at g2; exact hno_cn b g1 g2.symm
              · rw [ha] at g1; rw [hc] at g2; exact hno_cn b g2.symm g1
          · rcases h2 with h2 | ⟨hb, hc⟩ | ⟨hb, hc⟩
            · exact g2 h2
            · rcases h3 with g3 | ⟨ha, _⟩ | ⟨_, hcu⟩
              · rw [hb] at g1; rw [hc] at g3; exact hno_cn a g1.symm g3.symm
              · exact hab (ha.trans hb.symm)
              · exact huv (hcu.symm.trans hc)
            · rcases h3 with g3 | ⟨_, hcv⟩ | ⟨ha, _⟩
              · rw [hb] at g1; rw [hc] at g3; exact hno_cn a g3.symm g1.symm
              · exact huv (hc.symm.trans hcv)
              · exact hab (ha.trans hb.symm)
        · rcases h1 with h1 | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact g1 h1
          · rcases h2 with g2 | ⟨hbu, _⟩ | ⟨_, hcu⟩
            · rcases h3 with g3 | ⟨_, hcv⟩ | ⟨hau, _⟩
              · rw [ha] at g3; rw [hb] at g2; exact hno_cn c g3 g2
              · exact hbc (hb.trans hcv.symm)
              · exact huv (ha.symm.trans hau)
            · exact huv (hb.symm.trans hbu).symm
            · exact hac (ha.trans hcu.symm)
          · rcases h2 with g2 | ⟨_, hcv⟩ | ⟨hbv, _⟩
            · rcases h3 with g3 | ⟨hau, _⟩ | ⟨_, hcu⟩
              · rw [ha] at g3; rw [hb] at g2; exact hno_cn c g2 g3
              · exact huv (hau.symm.trans ha)
              · exact hbc (hb.trans hcu.symm)
            · exact hac (ha.trans hcv.symm)
            · exact huv (hb.symm.trans hbv)
      have hstrict : #G.edgeFinset < #G'.edgeFinset := by
        apply 𝔞                  
        rw [𝓆                           ]
        refine ⟨?_, ?_⟩
        · intro e he
          exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hGG' (SimpleGraph.mem_edgeFinset.mp he))
        · intro heq
          have hmem : s(u, v) ∈ G'.edgeFinset :=
            SimpleGraph.mem_edgeFinset.mpr ((hG'_adj u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          rw [← heq] at hmem
          exact hna (SimpleGraph.mem_edgeFinset.mp hmem)
      have hcard_G' : #G'.edgeFinset ≤ 𝒩            (Sym2 V) := by
        rw [← 𝒳               ]; exact 𝒯                   (𝓌                  _)
      have hstep_m : 𝒩            (Sym2 V) - #G'.edgeFinset ≤ m := by omega
      obtain ⟨H, hG'H, hHTF, hHmax⟩ := ih G' hG'_TF (by convert hstep_m)
      exact ⟨H, hGG'.trans hG'H, hHTF, hHmax⟩

lemma fin5_add_1_1 (i : Fin 5) : i + 1 + 1 = i + 2 := by fin_cases i <;> decide

lemma fin5_add_1_4 (i : Fin 5) : i + 1 + 4 = i := by fin_cases i <;> decide

lemma fin5_add_2_1 (i : Fin 5) : i + 2 + 1 = i + 3 := by fin_cases i <;> decide

lemma fin5_add_3_1 (i : Fin 5) : i + 3 + 1 = i + 4 := by fin_cases i <;> decide

lemma fin5_add_4_1 (i : Fin 5) : i + 4 + 1 = i := by fin_cases i <;> decide

lemma fin5_add_4_4 (i : Fin 5) : i + 4 + 4 = i + 3 := by fin_cases i <;> decide

lemma fin5_add_2_4 (i : Fin 5) : i + 2 + 4 = i + 1 := by fin_cases i <;> decide

lemma fin5_add_3_4 (i : Fin 5) : i + 3 + 4 = i + 2 := by fin_cases i <;> decide

lemma fin5_cases_rel (r j : Fin 5) : j = r ∨ j = r + 1 ∨ j = r + 2 ∨ j = r + 3 ∨ j = r + 4 := by fin_cases r <;> fin_cases j <;> decide

lemma fin5_neg_add (k : Fin 5) : -(k + 1) + 1 = -k := by fin_cases k <;> decide

lemma fin5_neg_neg_1 (r : Fin 5) : -(-r + 1) = r + 4 := by fin_cases r <;> decide

lemma fin5_neg_neg_4 (r : Fin 5) : -(-r + 4) = r + 1 := by fin_cases r <;> decide

lemma fin5_neg_neg_2 (r : Fin 5) : -(-r + 2) = r + 3 := by fin_cases r <;> decide

lemma exists_v8_minus_e_of_edges {V : Type} {G : SimpleGraph V}
    (u0 u1 u2 u3 u4 u5 u6 u7 : V)
    (e01 : G.Adj u0 u1) (e12 : G.Adj u1 u2) (e23 : G.Adj u2 u3) (e34 : G.Adj u3 u4)
    (e45 : G.Adj u4 u5) (e56 : G.Adj u5 u6) (e67 : G.Adj u6 u7) (e70 : G.Adj u7 u0)
    (e04 : G.Adj u0 u4) (e15 : G.Adj u1 u5) (e37 : G.Adj u3 u7) :
    ∃ v : Fin 8 → V, ∀ i j : Fin 8, (j = i + 1 ∨ j = i + 4 ∨ j = i + 7) →
      ¬ (i = 2 ∧ j = 6) → ¬ (i = 6 ∧ j = 2) → G.Adj (v i) (v j) := by
  refine ⟨fun k => if k = 0 then u0 else if k = 1 then u1 else if k = 2 then u2 else
    if k = 3 then u3 else if k = 4 then u4 else if k = 5 then u5 else if k = 6 then u6 else u7, ?_⟩
  intro i j hij h26 h62
  rcases hij with rfl | rfl | rfl
  · fin_cases i
    · exact e01
    · exact e12
    · exact e23
    · exact e34
    · exact e45
    · exact e56
    · exact e67
    · exact e70
  · fin_cases i
    · exact e04
    · exact e15
    · exact (h26 ⟨rfl, rfl⟩).elim
    · exact e37
    · exact e04.symm
    · exact e15.symm
    · exact (h62 ⟨rfl, rfl⟩).elim
    · exact e37.symm
  · fin_cases i
    · exact e70.symm
    · exact e01.symm
    · exact e12.symm
    · exact e23.symm
    · exact e34.symm
    · exact e45.symm
    · exact e56.symm
    · exact e67.symm

end R2


namespace Erdos128R2H1

open Finset SimpleGraph

/-- Indicator bound: `(if p then 1 else 0) <= 1`. -/
lemma ite_one_le (p : Prop) [Decidable p] : (if p then 1 else 0) ≤ 1 := by split_ifs <;> omega

lemma fin5_shift_1 (i r : Fin 5) : i + 1 + r = i + r + 1 := by fin_cases i <;> fin_cases r <;> decide
lemma fin5_shift_4 (i r : Fin 5) : i + r + 4 = i + 4 + r := by fin_cases i <;> fin_cases r <;> decide

/-- The 11 independent-set indicator vectors of C_5. -/
lemma c5_indep_cases {b0 b1 b2 b3 b4 : ℕ}
    (h0 : b0 ≤ 1) (h1 : b1 ≤ 1) (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1)
    (e01 : b0 + b1 ≤ 1) (e12 : b1 + b2 ≤ 1) (e23 : b2 + b3 ≤ 1)
    (e34 : b3 + b4 ≤ 1) (e40 : b4 + b0 ≤ 1) :
    (b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0) ∨
    (b0 = 1 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0) ∨
    (b0 = 0 ∧ b1 = 1 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0) ∨
    (b0 = 0 ∧ b1 = 0 ∧ b2 = 1 ∧ b3 = 0 ∧ b4 = 0) ∨
    (b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 1 ∧ b4 = 0) ∨
    (b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 1) ∨
    (b0 = 0 ∧ b1 = 1 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 1) ∨
    (b0 = 1 ∧ b1 = 0 ∧ b2 = 1 ∧ b3 = 0 ∧ b4 = 0) ∨
    (b0 = 0 ∧ b1 = 1 ∧ b2 = 0 ∧ b3 = 1 ∧ b4 = 0) ∨
    (b0 = 0 ∧ b1 = 0 ∧ b2 = 1 ∧ b3 = 0 ∧ b4 = 1) ∨
    (b0 = 1 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 1 ∧ b4 = 0) := by
  have hb0 : b0 = 0 ∨ b0 = 1 := by omega
  have hb1 : b1 = 0 ∨ b1 = 1 := by omega
  have hb2 : b2 = 0 ∨ b2 = 1 := by omega
  have hb3 : b3 = 0 ∨ b3 = 1 := by omega
  have hb4 : b4 = 0 ∨ b4 = 1 := by omega
  rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl <;>
    rcases hb3 with rfl | rfl <;> rcases hb4 with rfl | rfl <;> omega

-- Top-level pure-ℕ local weight caps for the 8 canonical J-orbits
lemma cap_case0 {b0 b1 b2 b3 b4 bv : ℕ}
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hbv : bv ≤ 1)
    (e01 : b0 + b1 ≤ 1) (e12 : b1 + b2 ≤ 1) (e23 : b2 + b3 ≤ 1) (e34 : b3 + b4 ≤ 1) (e40 : b4 + b0 ≤ 1)
    (n0 : bv + b4 + b1 ≤ 2) (n1 : bv + b0 + b2 ≤ 2) (n2 : bv + b1 + b3 ≤ 2)
    (n3 : bv + b2 + b4 ≤ 2) (n4 : bv + b3 + b0 ≤ 2) :
    b0 + (b1 + (b2 + (b3 + (b4 + bv)))) ≤ 2 := by
  rcases c5_indep_cases hb0 hb1 hb2 hb3 hb4 e01 e12 e23 e34 e40 with
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> omega

lemma cap_case1 {b0 b1 b2 b3 b4 bv bw0 bz0 bz2 bz3 : ℕ}
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hbv : bv ≤ 1)
    (e01 : b0 + b1 ≤ 1) (e12 : b1 + b2 ≤ 1) (e23 : b2 + b3 ≤ 1) (e34 : b3 + b4 ≤ 1) (e40 : b4 + b0 ≤ 1)
    (n1 : bv + b0 + b2 ≤ 2) (n2 : bv + b1 + b3 ≤ 2) (n3 : bv + b2 + b4 ≤ 2) (n4 : bv + b3 + b0 ≤ 2)
    (w0v : bv + bw0 ≤ 1) (w04 : b4 + bw0 ≤ 1) (w01 : b1 + bw0 ≤ 1)
    (z0v : bv + bz0 ≤ 1) (z00 : b0 + bz0 ≤ 1)
    (z2v : bv + bz2 ≤ 1) (z22 : b2 + bz2 ≤ 1)
    (z3v : bv + bz3 ≤ 1) (z33 : b3 + bz3 ≤ 1) :
    2 * b0 + (b1 + (2 * b2 + (2 * b3 + (b4 + (4 * bv + (bw0 + (2 * bz0 + (bz2 + bz3)))))))) ≤ 6 := by
  rcases c5_indep_cases hb0 hb1 hb2 hb3 hb4 e01 e12 e23 e34 e40 with
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> omega

lemma cap_case2 {b0 b1 b2 b3 b4 bv bw0 bw1 bz3 : ℕ}
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hbv : bv ≤ 1)
    (e01 : b0 + b1 ≤ 1) (e12 : b1 + b2 ≤ 1) (e23 : b2 + b3 ≤ 1) (e34 : b3 + b4 ≤ 1) (e40 : b4 + b0 ≤ 1)
    (n2 : bv + b1 + b3 ≤ 2) (n3 : bv + b2 + b4 ≤ 2) (n4 : bv + b3 + b0 ≤ 2)
    (w0v : bv + bw0 ≤ 1) (w04 : b4 + bw0 ≤ 1) (w01 : b1 + bw0 ≤ 1)
    (w1v : bv + bw1 ≤ 1) (w10 : b0 + bw1 ≤ 1) (w12 : b2 + bw1 ≤ 1)
    (z3v : bv + bz3 ≤ 1) (z33 : b3 + bz3 ≤ 1) :
    b0 + (b1 + (2 * b2 + (3 * b3 + (2 * b4 + (2 * bv + (bw0 + (bw1 + bz3))))))) ≤ 5 := by
  rcases c5_indep_cases hb0 hb1 hb2 hb3 hb4 e01 e12 e23 e34 e40 with
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> omega

lemma cap_case3 {b0 b1 b2 b3 b4 bv bw0 bw2 bz0 bz2 : ℕ}
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hbv : bv ≤ 1)
    (e01 : b0 + b1 ≤ 1) (e12 : b1 + b2 ≤ 1) (e23 : b2 + b3 ≤ 1) (e34 : b3 + b4 ≤ 1) (e40 : b4 + b0 ≤ 1)
    (n1 : bv + b0 + b2 ≤ 2) (n3 : bv + b2 + b4 ≤ 2) (n4 : bv + b3 + b0 ≤ 2)
    (w0v : bv + bw0 ≤ 1) (w04 : b4 + bw0 ≤ 1) (w01 : b1 + bw0 ≤ 1)
    (w2v : bv + bw2 ≤ 1) (w21 : b1 + bw2 ≤ 1) (w23 : b3 + bw2 ≤ 1)
    (z0v : bv + bz0 ≤ 1) (z00 : b0 + bz0 ≤ 1)
    (z2v : bv + bz2 ≤ 1) (z22 : b2 + bz2 ≤ 1) :
    2 * b0 + (b1 + (2 * b2 + (b3 + (b4 + (4 * bv + (bw0 + (bw2 + (2 * bz0 + 2 * bz2)))))))) ≤ 6 := by
  have hbv' : bv = 0 ∨ bv = 1 := by omega
  rcases hbv' with rfl | rfl
  · rcases c5_indep_cases hb0 hb1 hb2 hb3 hb4 e01 e12 e23 e34 e40 with
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> linarith
  · omega

lemma cap_case4 {b0 b1 b2 b3 b4 bv bw0 bw1 bw2 : ℕ}
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hbv : bv ≤ 1)
    (e01 : b0 + b1 ≤ 1) (e12 : b1 + b2 ≤ 1) (e23 : b2 + b3 ≤ 1) (e34 : b3 + b4 ≤ 1) (e40 : b4 + b0 ≤ 1)
    (n3 : bv + b2 + b4 ≤ 2) (n4 : bv + b3 + b0 ≤ 2)
    (w0v : bv + bw0 ≤ 1) (w04 : b4 + bw0 ≤ 1) (w01 : b1 + bw0 ≤ 1)
    (w1v : bv + bw1 ≤ 1) (w10 : b0 + bw1 ≤ 1) (w12 : b2 + bw1 ≤ 1)
    (w2v : bv + bw2 ≤ 1) (w21 : b1 + bw2 ≤ 1) (w23 : b3 + bw2 ≤ 1) :
    2 * b0 + (b1 + (2 * b2 + (3 * b3 + (3 * b4 + (2 * bv + (bw0 + (2 * bw1 + bw2))))))) ≤ 6 := by
  have hbv' : bv = 0 ∨ bv = 1 := by omega
  rcases hbv' with rfl | rfl
  · rcases c5_indep_cases hb0 hb1 hb2 hb3 hb4 e01 e12 e23 e34 e40 with
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> linarith
  · omega

lemma cap_case5 {b0 b1 b2 b3 b4 bv bw0 bw1 bw3 bz3 : ℕ}
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hbv : bv ≤ 1)
    (e01 : b0 + b1 ≤ 1) (e12 : b1 + b2 ≤ 1) (e23 : b2 + b3 ≤ 1) (e34 : b3 + b4 ≤ 1) (e40 : b4 + b0 ≤ 1)
    (n2 : bv + b1 + b3 ≤ 2) (n4 : bv + b3 + b0 ≤ 2)
    (w0v : bv + bw0 ≤ 1) (w04 : b4 + bw0 ≤ 1) (w01 : b1 + bw0 ≤ 1)
    (w1v : bv + bw1 ≤ 1) (w10 : b0 + bw1 ≤ 1) (w12 : b2 + bw1 ≤ 1)
    (w3v : bv + bw3 ≤ 1) (w32 : b2 + bw3 ≤ 1) (w34 : b4 + bw3 ≤ 1)
    (z3v : bv + bz3 ≤ 1) (z33 : b3 + bz3 ≤ 1) :
    b0 + (b1 + (b2 + (2 * b3 + (b4 + (3 * bv + (bw0 + (bw1 + (bw3 + 2 * bz3)))))))) ≤ 5 := by
  have hbv' : bv = 0 ∨ bv = 1 := by omega
  rcases hbv' with rfl | rfl
  · rcases c5_indep_cases hb0 hb1 hb2 hb3 hb4 e01 e12 e23 e34 e40 with
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> linarith
  · omega

lemma cap_case6 {b0 b1 b2 b3 b4 bv bw0 bw1 bw2 bw3 : ℕ}
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hbv : bv ≤ 1)
    (e01 : b0 + b1 ≤ 1) (e12 : b1 + b2 ≤ 1) (e23 : b2 + b3 ≤ 1) (e34 : b3 + b4 ≤ 1) (e40 : b4 + b0 ≤ 1)
    (n4 : bv + b3 + b0 ≤ 2)
    (w0v : bv + bw0 ≤ 1) (w04 : b4 + bw0 ≤ 1) (w01 : b1 + bw0 ≤ 1)
    (w1v : bv + bw1 ≤ 1) (w10 : b0 + bw1 ≤ 1) (w12 : b2 + bw1 ≤ 1)
    (w2v : bv + bw2 ≤ 1) (w21 : b1 + bw2 ≤ 1) (w23 : b3 + bw2 ≤ 1)
    (w3v : bv + bw3 ≤ 1) (w32 : b2 + bw3 ≤ 1) (w34 : b4 + bw3 ≤ 1) :
    2 * b0 + (b1 + (b2 + (2 * b3 + (2 * b4 + (3 * bv + (bw0 + (2 * bw1 + (2 * bw2 + bw3)))))))) ≤ 6 := by
  have hbv' : bv = 0 ∨ bv = 1 := by omega
  rcases hbv' with rfl | rfl
  · rcases c5_indep_cases hb0 hb1 hb2 hb3 hb4 e01 e12 e23 e34 e40 with
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> linarith
  · omega

lemma cap_case7 {b0 b1 b2 b3 b4 bv bw0 bw1 bw2 bw3 bw4 : ℕ}
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hbv : bv ≤ 1)
    (e01 : b0 + b1 ≤ 1) (e12 : b1 + b2 ≤ 1) (e23 : b2 + b3 ≤ 1) (e34 : b3 + b4 ≤ 1) (e40 : b4 + b0 ≤ 1)
    (w0v : bv + bw0 ≤ 1) (w04 : b4 + bw0 ≤ 1) (w01 : b1 + bw0 ≤ 1)
    (w1v : bv + bw1 ≤ 1) (w10 : b0 + bw1 ≤ 1) (w12 : b2 + bw1 ≤ 1)
    (w2v : bv + bw2 ≤ 1) (w21 : b1 + bw2 ≤ 1) (w23 : b3 + bw2 ≤ 1)
    (w3v : bv + bw3 ≤ 1) (w32 : b2 + bw3 ≤ 1) (w34 : b4 + bw3 ≤ 1)
    (w4v : bv + bw4 ≤ 1) (w43 : b3 + bw4 ≤ 1) (w40 : b0 + bw4 ≤ 1) :
    3 * b0 + (3 * b1 + (3 * b2 + (3 * b3 + (3 * b4 + (4 * bv +
      (2 * bw0 + (2 * bw1 + (2 * bw2 + (2 * bw3 + 2 * bw4))))))))) ≤ 10 := by
  have hbv' : bv = 0 ∨ bv = 1 := by omega
  rcases hbv' with rfl | rfl
  · rcases c5_indep_cases hb0 hb1 hb2 hb3 hb4 e01 e12 e23 e34 e40 with
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> linarith
  · omega

/-- All 32 subsets of Z_5 are cyclic rotations of 8 canonical subsets (no reflection needed). -/
lemma bool5_orbit (p : Fin 5 → Bool) :
    ∃ r : Fin 5,
      (p (0 + r) = false ∧ p (1 + r) = false ∧ p (2 + r) = false ∧ p (3 + r) = false ∧ p (4 + r) = false) ∨
      (p (0 + r) = true  ∧ p (1 + r) = false ∧ p (2 + r) = false ∧ p (3 + r) = false ∧ p (4 + r) = false) ∨
      (p (0 + r) = true  ∧ p (1 + r) = true  ∧ p (2 + r) = false ∧ p (3 + r) = false ∧ p (4 + r) = false) ∨
      (p (0 + r) = true  ∧ p (1 + r) = false ∧ p (2 + r) = true  ∧ p (3 + r) = false ∧ p (4 + r) = false) ∨
      (p (0 + r) = true  ∧ p (1 + r) = true  ∧ p (2 + r) = true  ∧ p (3 + r) = false ∧ p (4 + r) = false) ∨
      (p (0 + r) = true  ∧ p (1 + r) = true  ∧ p (2 + r) = false ∧ p (3 + r) = true  ∧ p (4 + r) = false) ∨
      (p (0 + r) = true  ∧ p (1 + r) = true  ∧ p (2 + r) = true  ∧ p (3 + r) = true  ∧ p (4 + r) = false) ∨
      (p (0 + r) = true  ∧ p (1 + r) = true  ∧ p (2 + r) = true  ∧ p (3 + r) = true  ∧ p (4 + r) = true) := by
  have h : ∀ (b0 b1 b2 b3 b4 : Bool),
      let q : Fin 5 → Bool := fun i => match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4
      ∃ r : Fin 5,
        (q (0 + r) = false ∧ q (1 + r) = false ∧ q (2 + r) = false ∧ q (3 + r) = false ∧ q (4 + r) = false) ∨
        (q (0 + r) = true  ∧ q (1 + r) = false ∧ q (2 + r) = false ∧ q (3 + r) = false ∧ q (4 + r) = false) ∨
        (q (0 + r) = true  ∧ q (1 + r) = true  ∧ q (2 + r) = false ∧ q (3 + r) = false ∧ q (4 + r) = false) ∨
        (q (0 + r) = true  ∧ q (1 + r) = false ∧ q (2 + r) = true  ∧ q (3 + r) = false ∧ q (4 + r) = false) ∨
        (q (0 + r) = true  ∧ q (1 + r) = true  ∧ q (2 + r) = true  ∧ q (3 + r) = false ∧ q (4 + r) = false) ∨
        (q (0 + r) = true  ∧ q (1 + r) = true  ∧ q (2 + r) = false ∧ q (3 + r) = true  ∧ q (4 + r) = false) ∨
        (q (0 + r) = true  ∧ q (1 + r) = true  ∧ q (2 + r) = true  ∧ q (3 + r) = true  ∧ q (4 + r) = false) ∨
        (q (0 + r) = true  ∧ q (1 + r) = true  ∧ q (2 + r) = true  ∧ q (3 + r) = true  ∧ q (4 + r) = true) := by
    decide
  have heq : (fun i : Fin 5 => match i.val with | 0 => p 0 | 1 => p 1 | 2 => p 2 | 3 => p 3 | _ => p 4) = p := by
    funext i; fin_cases i <;> rfl
  have hinst := h (p 0) (p 1) (p 2) (p 3) (p 4)
  rwa [heq] at hinst

/-- Pure double-counting contradiction for a weighted vertex list `L : List (V × ℕ)`. -/
lemma weighted_list_contra {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h14d : ∀ x : V, 5 * 𝒩            V ≤ 14 * #(𝒞.filter           (G.Adj x)))
    (L : List (V × ℕ)) (S M : ℕ)
    (hS : (L.map Prod.snd).sum = S)
    (hpt : ∀ y : V, (L.map (fun p => p.2 * if G.Adj y p.1 then 1 else 0)).sum ≤ M)
    (hkill : (0 < 𝒩            V ∧ 14 * M < 5 * S) ∨
      (14 * M ≤ 5 * S ∧ ∃ y₀ : V, (L.map (fun p => p.2 * if G.Adj y₀ p.1 then 1 else 0)).sum < M)) :
    False := by
  set n := 𝒩            V
  have hswap : ∀ K : List (V × ℕ),
      ∑ y : V, (K.map (fun p => p.2 * if G.Adj y p.1 then 1 else 0)).sum =
      (K.map (fun p => p.2 * #(𝒞.filter           (G.Adj p.1)))).sum := by
    intro K; induction K with
    | nil => simp
    | cons p rest ih =>
      simp only [𝓊            , 𝓉            , 𝓅                     , ih]
      congr 1
      rw [← 𝒽             , ← 𝓀                 ]
      congr 2; ext y; simp [G.adj_comm]
  have hlo : ∀ K : List (V × ℕ),
      5 * n * (K.map Prod.snd).sum ≤ 14 * (K.map (fun p => p.2 * #(𝒞.filter           (G.Adj p.1)))).sum := by
    intro K; induction K with
    | nil => simp
    | cons p rest ih =>
      simp only [𝓊            , 𝓉            ]
      have hp := 𝔨                   p.2 (h14d p.1)
      have h1 : 5 * n * p.2 ≤ 14 * (p.2 * #(𝒞.filter           (G.Adj p.1))) := by linarith
      have h2 : 5 * n * (p.2 + (rest.map Prod.snd).sum) = 5 * n * p.2 + 5 * n * (rest.map Prod.snd).sum := by ring
      have h3 : 14 * (p.2 * #(𝒞.filter           (G.Adj p.1)) +
          (rest.map (fun p => p.2 * #(𝒞.filter           (G.Adj p.1)))).sum) =
          14 * (p.2 * #(𝒞.filter           (G.Adj p.1))) +
          14 * (rest.map (fun p => p.2 * #(𝒞.filter           (G.Adj p.1)))).sum := by ring
      omega
  have hloL : 5 * n * S ≤ 14 * (L.map (fun p => p.2 * #(𝒞.filter           (G.Adj p.1)))).sum := by
    rw [← hS]; exact hlo L
  rcases hkill with ⟨hn_pos, hstrict⟩ | ⟨hle, y₀, hy₀⟩
  · have hup : ∑ y : V, (L.map (fun p => p.2 * if G.Adj y p.1 then 1 else 0)).sum ≤ M * n := by
      calc _ ≤ ∑ _y : V, M := 𝒾                 (fun y _ => hpt y)
        _ = M * n := by rw [𝒲               , 𝒳               , smul_eq_mul, mul_comm]
    rw [hswap L] at hup
    have h1 : 5 * n * S ≤ 14 * M * n := by nlinarith only [hloL, hup]
    nlinarith only [h1, hstrict, hn_pos]
  · have hup : ∑ y : V, (L.map (fun p => p.2 * if G.Adj y p.1 then 1 else 0)).sum < M * n := by
      have hlt : ∑ y : V, (L.map (fun p => p.2 * if G.Adj y p.1 then 1 else 0)).sum < ∑ _y : V, M :=
        𝕄                 (fun y _ => hpt y) ⟨y₀, 𝒦               y₀, hy₀⟩
      rwa [𝒲               , 𝒳               , smul_eq_mul, mul_comm] at hlt
    rw [hswap L] at hup
    nlinarith only [hloL, hup, hle]

/-- Theorem I1 (Elementary All-Finite-n 3-Colorability for 14δ >= 5n):
    Every triangle-free graph `G` with `5 * n <= 14 * d(v)` for all `v` is 3-colorable. -/
theorem colorable_three_of_fourteen_fifths {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (h14d : ∀ v : V, 5 * 𝒩            V ≤ 14 * (G.neighborSet v).ncard) :
    G.Colorable 3 := by
  classical
  set n := 𝒩            V
  by_cases hn0 : n = 0
  · have hE : IsEmpty V := 𝔹.mp                        hn0
    exact ⟨SimpleGraph.Coloring.mk (fun x => (hE.false x).elim) (fun {a _} _ => (hE.false a).elim)⟩
  have hn_pos : 0 < n := by omega
  obtain ⟨M, hGM, hMTF, hMmax⟩ := R2.exists_maximal_triangleFree G hTF
  suffices hM3 : M.Colorable 3 by
    obtain ⟨c⟩ := hM3
    exact ⟨SimpleGraph.Coloring.mk (fun x => c x) (fun h => c.valid (hGM h))⟩
  by_contra hnot3
  have hdeg : ∀ x : V, 5 * n ≤ 14 * #(𝒞.filter           (M.Adj x)) := by
    intro x
    have h1 := h14d x
    rw [𝒶                          ] at h1
    have hsub : (G.neighborSet x).toFinset ⊆ 𝒞.filter           (M.Adj x) := fun y hy =>
      𝒜.mpr                 ⟨𝒦               _, hGM (𝓳.mp                hy)⟩
    have hle := 𝒯                   hsub
    omega
  have huniv_ne : (𝒞           : Finset V).Nonempty := 𝔊.mpr                        (𝔷.mp                    hn_pos)
  obtain ⟨v, _, hv_min⟩ := 𝕗                       𝒞           (fun x => #(𝒞.filter           (M.Adj x))) huniv_ne
  let I : Finset V := 𝒞.filter           (M.Adj v)
  have hdv_le : ∀ x : V, #I ≤ #(𝒞.filter           (M.Adj x)) := fun x => hv_min x (𝒦               x)
  have h3dv : n < 3 * #I := by have := hdeg v; change 5 * n ≤ 14 * #I at this; omega
  let S : Set V := {w : V | w ∉ I}
  let H : SimpleGraph S := M.induce S
  have hH_TF : H.CliqueFree 3 := by
    intro t ht
    apply hMTF (t.image Subtype.val)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := 𝒸.mp                (𝔪.mp              hx)
      obtain ⟨b, hb, rfl⟩ := 𝒸.mp                (𝔪.mp              hy)
      exact ht.1 ha hb (fun hab => hxy (congrArg Subtype.val hab))
    · rw [𝕡                              _ Subtype.val_injective, ht.2]
  have hH_not2 : ¬ H.Colorable 2 := by
    rintro ⟨c2⟩
    apply hnot3
    refine ⟨SimpleGraph.Coloring.mk (fun w =>
      if hw : w ∈ I then (2 : Fin 3) else ⟨(c2 ⟨w, hw⟩).val, by have := (c2 ⟨w, hw⟩).isLt; omega⟩) ?_⟩
    intro a b hab
    by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
    · exfalso; exact R2.not_adj_of_cliqueFree_three hMTF
        (𝒜.mp                 ha).2 hab (𝒜.mp                 hb).2
    · simp only [ha, hb, dite_true, dite_false]; intro heq
      have hval := congrArg Fin.val heq; have hlt := (c2 ⟨b, hb⟩).isLt; dsimp only at hval; omega
    · simp only [ha, hb, dite_true, dite_false]; intro heq
      have hval := congrArg Fin.val heq; have hlt := (c2 ⟨a, ha⟩).isLt; dsimp only at hval; omega
    · simp only [ha, hb, dite_false]; intro heq
      have hval := congrArg Fin.val heq; dsimp only at hval
      exact c2.valid (show H.Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) (Fin.ext hval)
  obtain ⟨L, hL_odd, hL5, hL_min, fH, hfH_loop, hfH_adj, _, _⟩ :=
    R2.exists_shortest_odd_walk_of_nonbip H hH_TF hH_not2
  let f : ℕ → V := fun i => (fH i).val
  have hf_loop : f L = f 0 := congrArg Subtype.val hfH_loop
  have hf_adj : ∀ i < L, M.Adj (f i) (f (i + 1)) := fun i hi => hfH_adj i hi
  have hf_notI : ∀ i : ℕ, f i ∉ I := fun i => (fH i).property
  -- Eliminate all L >= 7 using min-degree v: (L + 5) * #I <= 4 * n => 3 * #I <= n
  have hL_eq5 : L = 5 := by
    have hdeg_out : ∀ w : V, w ∉ I → #((𝒢            L).filter (fun i => M.Adj w (f i))) ≤ 2 := fun w hw =>
      R2.shortest_odd_walk_deg_le_two H hH_TF hL_odd hL5 hL_min hfH_loop hfH_adj ⟨w, hw⟩
    have hdeg_in : ∀ w : V, 2 * #((𝒢            L).filter (fun i => M.Adj w (f i))) ≤ L - 1 := by
      intro w
      set T := (𝒢            L).filter (fun i => M.Adj w (f i))
      have hinj : 𝔭         (fun i : ℕ => (i + 1) % L) (T : Set ℕ) := by
        intro a ha b hb heq; dsimp only at heq
        have haL := 𝒥.mp                (𝒜.mp                 ha).1
        have hbL := 𝒥.mp                (𝒜.mp                 hb).1
        by_cases ha1 : a + 1 < L <;> by_cases hb1 : b + 1 < L
        · rw [𝒪                ha1, 𝒪                hb1] at heq; omega
        · rw [𝒪                ha1, show b + 1 = L by omega, 𝔅           ] at heq; omega
        · rw [show a + 1 = L by omega, 𝔅           , 𝒪                hb1] at heq; omega
        · omega
      have hdisj : Disjoint T (T.image (fun i => (i + 1) % L)) := by
        rw [𝓁                   ]; intro j hjT hjIm
        obtain ⟨i, hiT, rfl⟩ := 𝒸.mp                hjIm
        have hiL := 𝒥.mp                (𝒜.mp                 hiT).1
        have hwi := (𝒜.mp                 hiT).2; have hwj := (𝒜.mp                 hjT).2
        by_cases hi1 : i + 1 < L
        · rw [𝒪                hi1] at hwj
          exact R2.not_adj_of_cliqueFree_three hMTF hwi (hf_adj i hiL) hwj
        · rw [show i + 1 = L by omega, 𝔅           ] at hwj
          have hadj := hf_adj i hiL; rw [show i + 1 = L by omega, hf_loop] at hadj
          exact R2.not_adj_of_cliqueFree_three hMTF hwi hadj hwj
      have hsub : T ∪ T.image (fun i => (i + 1) % L) ⊆ 𝒢            L := by
        refine 𝓻                   (𝒴                    _ _) ?_
        intro j hj; obtain ⟨i, _, rfl⟩ := 𝒸.mp                hj
        exact 𝒥.mpr                (𝓶          _ (by omega))
      have h2T : 2 * #T ≤ L := by
        have h1 := 𝒯                   hsub
        rw [𝒰                             hdisj, 𝓈                          hinj, 𝒻                ] at h1; omega
      obtain ⟨m, hm⟩ := hL_odd; omega
    have hsum_swap : ∑ i ∈ 𝒢            L, #(𝒞.filter           (M.Adj (f i))) =
        ∑ w : V, #((𝒢            L).filter (fun i => M.Adj w (f i))) := by
      simp_rw [𝓀                 ]; rw [𝓋              ]
      apply 𝒬                rfl; intro w _; apply 𝒬                rfl; intro i _; simp [M.adj_comm]
    have hsum_up : 2 * ∑ i ∈ 𝒢            L, #(𝒞.filter           (M.Adj (f i))) ≤ 4 * (n - #I) + (L - 1) * #I := by
      rw [hsum_swap]
      have hpart : ∑ w : V, #((𝒢            L).filter (fun i => M.Adj w (f i))) =
          ∑ w ∈ 𝒞           \ I, #((𝒢            L).filter (fun i => M.Adj w (f i))) +
          ∑ w ∈ I, #((𝒢            L).filter (fun i => M.Adj w (f i))) := by
        rw [← 𝔄                𝕐                    , 𝕏                            (𝓌                  I)]
      have h1 : ∑ w ∈ 𝒞           \ I, #((𝒢            L).filter (fun i => M.Adj w (f i))) ≤ 2 * (n - #I) := by
        calc _ ≤ ∑ _w ∈ 𝒞           \ I, 2 := 𝒾                 (fun w hw => hdeg_out w (𝓬.mp                hw).2)
          _ = #(𝒞           \ I) * 2 := by rw [𝒲               , smul_eq_mul]
          _ = 2 * (n - #I) := by rw [𝕝                           (𝓌                  I), 𝒳               , mul_comm]
      have h2 : 2 * ∑ w ∈ I, #((𝒢            L).filter (fun i => M.Adj w (f i))) ≤ (L - 1) * #I := by
        rw [𝒽             ]
        calc _ ≤ ∑ _w ∈ I, (L - 1) := 𝒾                 (fun w _ => hdeg_in w)
          _ = (L - 1) * #I := by rw [𝒲               , smul_eq_mul, mul_comm]
      omega
    have hsum_lo : L * #I ≤ ∑ i ∈ 𝒢            L, #(𝒞.filter           (M.Adj (f i))) := by
      calc L * #I = ∑ _i ∈ 𝒢            L, #I := by rw [𝒲               , 𝒻                , smul_eq_mul]
        _ ≤ ∑ i ∈ 𝒢            L, #(𝒞.filter           (M.Adj (f i))) := 𝒾                 (fun i _ => hdv_le (f i))
    have hI_le : #I ≤ n := (𝒯                   (𝓌                  I)).trans (by simp [n])
    have hlin : (L + 5) * #I ≤ 4 * n := by
      have h4n : 4 * (n - #I) + (L - 1) * #I = 4 * n + (L - 5) * #I := by
        zify [hI_le, hL5, show 1 ≤ L by omega]; ring
      rw [h4n] at hsum_up
      zify [hL5] at hsum_lo hsum_up ⊢; nlinarith only [hsum_lo, hsum_up]
    by_contra hne5
    obtain ⟨m, hm⟩ := hL_odd
    have hL7 : 7 ≤ L := by omega
    have h12 : 12 * #I ≤ (L + 5) * #I := Nat.mul_le_mul_right #I (by omega)
    omega
  -- Now L = 5: extract C_5 and rotate cyclically so J is canonical
  let a₀ : Fin 5 → V := fun i => f i.val
  have ha0_adj : ∀ i : Fin 5, M.Adj (a₀ i) (a₀ (i + 1)) := by
    intro i; fin_cases i
    · exact hf_adj 0 (by omega)
    · exact hf_adj 1 (by omega)
    · exact hf_adj 2 (by omega)
    · exact hf_adj 3 (by omega)
    · have h4 := hf_adj 4 (by omega); rw [show 4 + 1 = L by omega, hf_loop] at h4; exact h4
  have hv_a0 : ∀ i : Fin 5, ¬ M.Adj v (a₀ i) := fun i h =>
    hf_notI i.val (𝒜.mpr                 ⟨𝒦               _, h⟩)
  let P₀ : Fin 5 → Prop := fun i => ∃ w : V, M.Adj v w ∧ M.Adj w (a₀ (i + 4)) ∧ M.Adj w (a₀ (i + 1))
  obtain ⟨rot, horbit⟩ := bool5_orbit (fun i => decide (P₀ i))
  let a : Fin 5 → V := fun i => a₀ (i + rot)
  have ha_adj : ∀ i : Fin 5, M.Adj (a i) (a (i + 1)) := fun i => by
    dsimp only [a]; rw [fin5_shift_1]; exact ha0_adj (i + rot)
  have hv_a : ∀ i : Fin 5, ¬ M.Adj v (a i) := fun i => hv_a0 (i + rot)
  let J : Fin 5 → Prop := fun i => ∃ w : V, M.Adj v w ∧ M.Adj w (a (i + 4)) ∧ M.Adj w (a (i + 1))
  have hJ_iff : ∀ i : Fin 5, P₀ (i + rot) ↔ J i := fun i => by
    dsimp only [P₀, J, a]; rw [fin5_shift_4, ← fin5_shift_1]
  have hz_ex : ∀ k : Fin 5, ∃ z : V, M.Adj v z ∧ M.Adj z (a k) := fun k => by
    have hne : v ≠ a k := fun heq => hv_a (k + 1) (heq ▸ ha_adj k)
    obtain ⟨z, hvz, haz⟩ := hMmax v (a k) hne (hv_a k)
    exact ⟨z, hvz, haz.symm⟩
  have h_edge_le : ∀ (y x1 x2 : V), M.Adj x1 x2 →
      (if M.Adj y x1 then 1 else 0) + (if M.Adj y x2 then 1 else 0) ≤ 1 := fun y x1 x2 h12 => by
    by_cases h1 : M.Adj y x1 <;> by_cases h2 : M.Adj y x2
    · exact (R2.not_adj_of_cliqueFree_three hMTF h1 h12 h2).elim
    all_goals simp [h1, h2]
  have h_notJ_le : ∀ (i : Fin 5), ¬ J i → ∀ y : V,
      (if M.Adj y v then 1 else 0) + (if M.Adj y (a (i + 4)) then 1 else 0) +
      (if M.Adj y (a (i + 1)) then 1 else 0) ≤ 2 := fun i hni y => by
    by_cases hv' : M.Adj y v <;> by_cases h4 : M.Adj y (a (i + 4)) <;> by_cases h1 : M.Adj y (a (i + 1))
    · exact (hni ⟨y, hv'.symm, h4, h1⟩).elim
    all_goals simp [hv', h4, h1]
  have hJ_true : ∀ {i : Fin 5}, decide (P₀ (i + rot)) = true → J i := fun h => (hJ_iff _).mp (of_decide_eq_true h)
  have hJ_false : ∀ {i : Fin 5}, decide (P₀ (i + rot)) = false → ¬ J i := fun h hji =>
    of_decide_eq_false h ((hJ_iff _).mpr hji)
  have ha01 : M.Adj (a 0) (a 1) := ha_adj 0
  have ha12 : M.Adj (a 1) (a 2) := ha_adj 1
  have ha23 : M.Adj (a 2) (a 3) := ha_adj 2
  have ha34 : M.Adj (a 3) (a 4) := ha_adj 3
  have ha40 : M.Adj (a 4) (a 0) := ha_adj 4
  -- Dispatch the 8 canonical cyclic orbits of J via top-level cap lemmas
  rcases horbit with ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ |
    ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ |
    ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩
  · -- Case 1: J = ∅; S = 6, M = 2
    refine weighted_list_contra M hdeg [(a 0, 1), (a 1, 1), (a 2, 1), (a 3, 1), (a 4, 1), (v, 1)] 6 2
      rfl (fun y => ?_) (Or.inl ⟨hn_pos, by decide⟩)
    simp only [𝓊            , 𝓓           , 𝓉            , 𝓒           , add_zero, one_mul]
    exact cap_case0 (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _)
      (h_edge_le y _ _ ha01) (h_edge_le y _ _ ha12) (h_edge_le y _ _ ha23) (h_edge_le y _ _ ha34) (h_edge_le y _ _ ha40)
      (h_notJ_le 0 (hJ_false h0) y) (h_notJ_le 1 (hJ_false h1) y) (h_notJ_le 2 (hJ_false h2) y)
      (h_notJ_le 3 (hJ_false h3) y) (h_notJ_le 4 (hJ_false h4) y)
  · -- Case 2: J = {0}, K = {0, 2, 3}; S = 17, M = 6
    obtain ⟨w0, hw0v, hw04, hw01⟩ := hJ_true h0
    obtain ⟨z0, hz0v, hz0a⟩ := hz_ex 0
    obtain ⟨z2, hz2v, hz2a⟩ := hz_ex 2
    obtain ⟨z3, hz3v, hz3a⟩ := hz_ex 3
    refine weighted_list_contra M hdeg
      [(a 0, 2), (a 1, 1), (a 2, 2), (a 3, 2), (a 4, 1), (v, 4), (w0, 1), (z0, 2), (z2, 1), (z3, 1)] 17 6
      rfl (fun y => ?_) (Or.inl ⟨hn_pos, by decide⟩)
    simp only [𝓊            , 𝓓           , 𝓉            , 𝓒           , add_zero, one_mul]
    exact cap_case1 (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _)
      (h_edge_le y _ _ ha01) (h_edge_le y _ _ ha12) (h_edge_le y _ _ ha23) (h_edge_le y _ _ ha34) (h_edge_le y _ _ ha40)
      (h_notJ_le 1 (hJ_false h1) y) (h_notJ_le 2 (hJ_false h2) y) (h_notJ_le 3 (hJ_false h3) y) (h_notJ_le 4 (hJ_false h4) y)
      (h_edge_le y _ _ hw0v) (h_edge_le y _ _ hw04.symm) (h_edge_le y _ _ hw01.symm)
      (h_edge_le y _ _ hz0v) (h_edge_le y _ _ hz0a.symm)
      (h_edge_le y _ _ hz2v) (h_edge_le y _ _ hz2a.symm)
      (h_edge_le y _ _ hz3v) (h_edge_le y _ _ hz3a.symm)
  · -- Case 3: J = {0, 1}, K = {3}; S = 14, M = 5, SLACK at y = v
    obtain ⟨w0, hw0v, hw04, hw01⟩ := hJ_true h0
    obtain ⟨w1, hw1v, hw10, hw12⟩ := hJ_true h1
    obtain ⟨z3, hz3v, hz3a⟩ := hz_ex 3
    refine weighted_list_contra M hdeg
      [(a 0, 1), (a 1, 1), (a 2, 2), (a 3, 3), (a 4, 2), (v, 2), (w0, 1), (w1, 1), (z3, 1)] 14 5
      rfl (fun y => ?_) (Or.inr ⟨by decide, v, ?_⟩)
    · simp only [𝓊            , 𝓓           , 𝓉            , 𝓒           , add_zero, one_mul]
      exact cap_case2 (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _)
        (h_edge_le y _ _ ha01) (h_edge_le y _ _ ha12) (h_edge_le y _ _ ha23) (h_edge_le y _ _ ha34) (h_edge_le y _ _ ha40)
        (h_notJ_le 2 (hJ_false h2) y) (h_notJ_le 3 (hJ_false h3) y) (h_notJ_le 4 (hJ_false h4) y)
        (h_edge_le y _ _ hw0v) (h_edge_le y _ _ hw04.symm) (h_edge_le y _ _ hw01.symm)
        (h_edge_le y _ _ hw1v) (h_edge_le y _ _ hw10.symm) (h_edge_le y _ _ hw12.symm)
        (h_edge_le y _ _ hz3v) (h_edge_le y _ _ hz3a.symm)
    · simp only [𝓊            , 𝓓           , 𝓉            , 𝓒           , add_zero, one_mul,
        hv_a 0, hv_a 1, hv_a 2, hv_a 3, hv_a 4, M.loopless.irrefl v, hw0v, hw1v, hz3v, ite_false, ite_true]
      decide
  · -- Case 4: J = {0, 2}, K = {0, 2}; S = 17, M = 6
    obtain ⟨w0, hw0v, hw04, hw01⟩ := hJ_true h0
    obtain ⟨w2, hw2v, hw21, hw23⟩ := hJ_true h2
    obtain ⟨z0, hz0v, hz0a⟩ := hz_ex 0
    obtain ⟨z2, hz2v, hz2a⟩ := hz_ex 2
    refine weighted_list_contra M hdeg
      [(a 0, 2), (a 1, 1), (a 2, 2), (a 3, 1), (a 4, 1), (v, 4), (w0, 1), (w2, 1), (z0, 2), (z2, 2)] 17 6
      rfl (fun y => ?_) (Or.inl ⟨hn_pos, by decide⟩)
    simp only [𝓊            , 𝓓           , 𝓉            , 𝓒           , add_zero, one_mul]
    exact cap_case3 (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _)
      (h_edge_le y _ _ ha01) (h_edge_le y _ _ ha12) (h_edge_le y _ _ ha23) (h_edge_le y _ _ ha34) (h_edge_le y _ _ ha40)
      (h_notJ_le 1 (hJ_false h1) y) (h_notJ_le 3 (hJ_false h3) y) (h_notJ_le 4 (hJ_false h4) y)
      (h_edge_le y _ _ hw0v) (h_edge_le y _ _ hw04.symm) (h_edge_le y _ _ hw01.symm)
      (h_edge_le y _ _ hw2v) (h_edge_le y _ _ hw21.symm) (h_edge_le y _ _ hw23.symm)
      (h_edge_le y _ _ hz0v) (h_edge_le y _ _ hz0a.symm)
      (h_edge_le y _ _ hz2v) (h_edge_le y _ _ hz2a.symm)
  · -- Case 5: J = {0, 1, 2}, K = ∅; S = 17, M = 6
    obtain ⟨w0, hw0v, hw04, hw01⟩ := hJ_true h0
    obtain ⟨w1, hw1v, hw10, hw12⟩ := hJ_true h1
    obtain ⟨w2, hw2v, hw21, hw23⟩ := hJ_true h2
    refine weighted_list_contra M hdeg
      [(a 0, 2), (a 1, 1), (a 2, 2), (a 3, 3), (a 4, 3), (v, 2), (w0, 1), (w1, 2), (w2, 1)] 17 6
      rfl (fun y => ?_) (Or.inl ⟨hn_pos, by decide⟩)
    simp only [𝓊            , 𝓓           , 𝓉            , 𝓒           , add_zero, one_mul]
    exact cap_case4 (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _)
      (h_edge_le y _ _ ha01) (h_edge_le y _ _ ha12) (h_edge_le y _ _ ha23) (h_edge_le y _ _ ha34) (h_edge_le y _ _ ha40)
      (h_notJ_le 3 (hJ_false h3) y) (h_notJ_le 4 (hJ_false h4) y)
      (h_edge_le y _ _ hw0v) (h_edge_le y _ _ hw04.symm) (h_edge_le y _ _ hw01.symm)
      (h_edge_le y _ _ hw1v) (h_edge_le y _ _ hw10.symm) (h_edge_le y _ _ hw12.symm)
      (h_edge_le y _ _ hw2v) (h_edge_le y _ _ hw21.symm) (h_edge_le y _ _ hw23.symm)
  · -- Case 6: J = {0, 1, 3}, K = {3}; S = 14, M = 5, SLACK at y = a 0
    obtain ⟨w0, hw0v, hw04, hw01⟩ := hJ_true h0
    obtain ⟨w1, hw1v, hw10, hw12⟩ := hJ_true h1
    obtain ⟨w3, hw3v, hw32, hw34⟩ := hJ_true h3
    obtain ⟨z3, hz3v, hz3a⟩ := hz_ex 3
    refine weighted_list_contra M hdeg
      [(a 0, 1), (a 1, 1), (a 2, 1), (a 3, 2), (a 4, 1), (v, 3), (w0, 1), (w1, 1), (w3, 1), (z3, 2)] 14 5
      rfl (fun y => ?_) (Or.inr ⟨by decide, a 0, ?_⟩)
    · simp only [𝓊            , 𝓓           , 𝓉            , 𝓒           , add_zero, one_mul]
      exact cap_case5 (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _)
        (h_edge_le y _ _ ha01) (h_edge_le y _ _ ha12) (h_edge_le y _ _ ha23) (h_edge_le y _ _ ha34) (h_edge_le y _ _ ha40)
        (h_notJ_le 2 (hJ_false h2) y) (h_notJ_le 4 (hJ_false h4) y)
        (h_edge_le y _ _ hw0v) (h_edge_le y _ _ hw04.symm) (h_edge_le y _ _ hw01.symm)
        (h_edge_le y _ _ hw1v) (h_edge_le y _ _ hw10.symm) (h_edge_le y _ _ hw12.symm)
        (h_edge_le y _ _ hw3v) (h_edge_le y _ _ hw32.symm) (h_edge_le y _ _ hw34.symm)
        (h_edge_le y _ _ hz3v) (h_edge_le y _ _ hz3a.symm)
    · simp only [𝓊            , 𝓓           , 𝓉            , 𝓒           , add_zero, one_mul]
      have hna02 : ¬ M.Adj (a 0) (a 2) := fun h =>
        R2.not_adj_of_cliqueFree_three hMTF ha01 ha12 h
      have hna03 : ¬ M.Adj (a 0) (a 3) := fun h =>
        R2.not_adj_of_cliqueFree_three hMTF h ha34 ha40.symm
      have hna0v : ¬ M.Adj (a 0) v := fun h => hv_a 0 h.symm
      have hna0w0 : ¬ M.Adj (a 0) w0 := fun h =>
        R2.not_adj_of_cliqueFree_three hMTF ha01 hw01.symm h
      have hna0w3 : ¬ M.Adj (a 0) w3 := fun h =>
        R2.not_adj_of_cliqueFree_three hMTF ha40.symm hw34.symm h
      have hna0z3 : ¬ M.Adj (a 0) z3 := fun h => (hJ_false h4) ⟨z3, hz3v, hz3a, h.symm⟩
      have hw10' : M.Adj (a 0) w1 := hw10.symm
      simp only [M.loopless.irrefl (a 0), ha01, hna02, hna03, ha40.symm, hna0v, hna0w0,
        hw10', hna0w3, hna0z3, ite_false, ite_true]
      decide
  · -- Case 7: J = {0, 1, 2, 3}, K = ∅; S = 17, M = 6
    obtain ⟨w0, hw0v, hw04, hw01⟩ := hJ_true h0
    obtain ⟨w1, hw1v, hw10, hw12⟩ := hJ_true h1
    obtain ⟨w2, hw2v, hw21, hw23⟩ := hJ_true h2
    obtain ⟨w3, hw3v, hw32, hw34⟩ := hJ_true h3
    refine weighted_list_contra M hdeg
      [(a 0, 2), (a 1, 1), (a 2, 1), (a 3, 2), (a 4, 2), (v, 3), (w0, 1), (w1, 2), (w2, 2), (w3, 1)] 17 6
      rfl (fun y => ?_) (Or.inl ⟨hn_pos, by decide⟩)
    simp only [𝓊            , 𝓓           , 𝓉            , 𝓒           , add_zero, one_mul]
    exact cap_case6 (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _)
      (h_edge_le y _ _ ha01) (h_edge_le y _ _ ha12) (h_edge_le y _ _ ha23) (h_edge_le y _ _ ha34) (h_edge_le y _ _ ha40)
      (h_notJ_le 4 (hJ_false h4) y)
      (h_edge_le y _ _ hw0v) (h_edge_le y _ _ hw04.symm) (h_edge_le y _ _ hw01.symm)
      (h_edge_le y _ _ hw1v) (h_edge_le y _ _ hw10.symm) (h_edge_le y _ _ hw12.symm)
      (h_edge_le y _ _ hw2v) (h_edge_le y _ _ hw21.symm) (h_edge_le y _ _ hw23.symm)
      (h_edge_le y _ _ hw3v) (h_edge_le y _ _ hw32.symm) (h_edge_le y _ _ hw34.symm)
  · -- Case 8: J = {0, 1, 2, 3, 4} (Grötzsch); S = 29, M = 10
    obtain ⟨w0, hw0v, hw04, hw01⟩ := hJ_true h0
    obtain ⟨w1, hw1v, hw10, hw12⟩ := hJ_true h1
    obtain ⟨w2, hw2v, hw21, hw23⟩ := hJ_true h2
    obtain ⟨w3, hw3v, hw32, hw34⟩ := hJ_true h3
    obtain ⟨w4, hw4v, hw43, hw40⟩ := hJ_true h4
    refine weighted_list_contra M hdeg
      [(a 0, 3), (a 1, 3), (a 2, 3), (a 3, 3), (a 4, 3), (v, 4),
       (w0, 2), (w1, 2), (w2, 2), (w3, 2), (w4, 2)] 29 10
      rfl (fun y => ?_) (Or.inl ⟨hn_pos, by decide⟩)
    simp only [𝓊            , 𝓓           , 𝓉            , 𝓒           , add_zero]
    exact cap_case7 (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _)
      (h_edge_le y _ _ ha01) (h_edge_le y _ _ ha12) (h_edge_le y _ _ ha23) (h_edge_le y _ _ ha34) (h_edge_le y _ _ ha40)
      (h_edge_le y _ _ hw0v) (h_edge_le y _ _ hw04.symm) (h_edge_le y _ _ hw01.symm)
      (h_edge_le y _ _ hw1v) (h_edge_le y _ _ hw10.symm) (h_edge_le y _ _ hw12.symm)
      (h_edge_le y _ _ hw2v) (h_edge_le y _ _ hw21.symm) (h_edge_le y _ _ hw23.symm)
      (h_edge_le y _ _ hw3v) (h_edge_le y _ _ hw32.symm) (h_edge_le y _ _ hw34.symm)
      (h_edge_le y _ _ hw4v) (h_edge_le y _ _ hw43.symm) (h_edge_le y _ _ hw40.symm)

end Erdos128R2H1


theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.H1 := by
  intro V _ G hTF hn12 _ _ _ _ _ _ _ h14 _
  by_contra hH
  push Not at hH
  have h3col : G.Colorable 3 := Erdos128R2H1.colorable_three_of_fourteen_fifths G hTF h14
  have hgt3 : ∀ v : V, 𝒩            V < 3 * (G.neighborSet v).ncard := by
    intro v
    have hv := h14 v
    omega
  exact R2.not_colorable_three_of_gt_third G hTF hH hgt3 h3col
