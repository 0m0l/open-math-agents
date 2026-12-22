import OMAReductions.R_Erdos774_erdos_774_R1
import Mathlib
open Finset renaming mem_filter → 𝒜,sum_congr → 𝒞,mem_powerset → 𝒢,univ → 𝒥,mul_sum → 𝒦,inter_subset_right → 𝒩,disjoint_left → 𝒪,range → 𝒯,mem_univ → 𝒰,sum_le_sum → 𝒲,sdiff_subset → 𝒳,mem_biUnion → 𝒴,sum_const → 𝒵,union_subset → 𝒶,sum_filter → 𝒷,mem_coe → 𝒸,sum_le_sum_of_subset_of_nonneg → 𝒻,mem_range → 𝒽,filter_subset → 𝒾,sum_add_distrib → 𝒿,mem_image → 𝓀,union_sdiff_cancel_right → 𝓂,sum_union → 𝓃,mem_sdiff → 𝓅,disjoint_of_subset_left → 𝓆,card_union_of_disjoint → 𝓇,single_le_sum → 𝓈,mem_union → 𝓉,subset_union_right → 𝓋,card_le_card → 𝓍,sum_biUnion → 𝓎,not_nonempty_iff_eq_empty → 𝓑,mem_union_left → 𝓒,sum_comm → 𝓔,card_insert_of_notMem → 𝓖,sum_coe_sort → 𝓗,sum_le_sum_of_subset → 𝓘,disjoint_union_right → 𝓙,card_sdiff_of_subset → 𝓚,sum_image → 𝓠,mem_inter → 𝓢,mem_of_mem_erase → 𝓣,mem_image_of_mem → 𝓥,sum_sub_distrib → 𝓦,mem_union_right → 𝓧,sdiff_disjoint → 𝓩,sum_filter_add_sum_filter_not → 𝓫,sdiff_eq_empty_iff_subset → 𝓭,card_pos → 𝓱,sdiff_union_of_subset → 𝓲,card_le_card_of_injOn → 𝓳,singleton_subset_iff → 𝓶,disjoint_sdiff_inter → 𝓷,sum_bij → 𝓹,subset_union_left → 𝓺,sdiff_union_inter → 𝓻,inter_subset_left → 𝓼,insert_subset_iff → 𝓽,exists_max_image → 𝓾,disjoint_sdiff → 𝓿,card_powerset → 𝔁,add_sum_erase → 𝔂,subset_empty → 𝔄,erase_insert → 𝔅,card_biUnion → 𝔇,sum_subset → 𝔏,sum_insert → 𝔐,sum_empty → 𝔓,mem_erase → 𝔔,card_bij → 𝔗,mem_Icc → 𝔚,le_max' → 𝔛,Icc → 𝔤,union_subset_iff → 𝔮,union_eq_empty → 𝔯,sum_nonneg → 𝔰,sum_mul → 𝔱,sum_ite_eq → 𝔲,sum_eq_zero_iff → 𝔳,sum_div → 𝔴,sdiff_subset_sdiff → 𝔵,range_orderEmbOfFin → 𝔶,prod_le_prod → 𝔷,powerset_insert → 𝔸,orderEmbOfFin_mem → 𝔹,ne_of_mem_erase → 𝔾,min'_mem → 𝕀,min'_le → 𝕁,mem_singleton → 𝕂,mem_product → 𝕃,mem_powersetCard → 𝕄,mem_insert_self → 𝕆,mem_insert → 𝕊,max'_mem → 𝕌,inter_comm → 𝕍,induction_on → 𝕎,erase_eq_of_notMem → 𝕏,empty_subset → 𝕐,disjoint_union_left → 𝕒,disjoint_of_subset_right → 𝕓,card_range → 𝕔,card_powersetCard → 𝕕,card_pair → 𝕖,card_le_univ → 𝕗,card_image_of_injective → 𝕘,card_fin → 𝕙
open Fintype renaming mem_piFinset → 𝓓,piFinset → 𝓜,sum_equiv → 𝔉,card_piFinset → 𝔭
open Function renaming onFun → 𝓰
open Int renaming natAbs_eq_zero → 𝓮
open Nat renaming choose → 𝒹,pow_le_pow_right → 𝓁,mul_le_mul_right → 𝓊,cast_nonneg → 𝓏,pos_of_ne_zero → 𝓐,cast_pos → 𝓛,mul_le_mul_left → 𝓬,cast_sum → 𝓯,lt_succ_self → 𝓵,zero_le → 𝓸,eq_zero_of_le_zero → 𝔃,le_div_iff_mul_le → 𝔈,cast_le → 𝔊,not_even_iff_odd → 𝔎,div_mul_le_self → 𝔑,choose_symm_add → 𝔒,sub_pos_of_lt → 𝔘,add_sub_of_le → 𝔙,cast_ofNat → 𝔞,find_spec → 𝔣,find_min → 𝔥,cast_pow → 𝔦,odd_iff → 𝔨,add_mul → 𝔩,find → 𝔫
open Real renaming exp → 𝒬,sqrt → 𝒱,exp_nat_mul → 𝓌,exp_pos → 𝓨,exp_le_exp → 𝓪,exp_add → 𝔀,add_one_le_exp → 𝔍,sqrt_le_sqrt → 𝔖,sqrt_pos → 𝔜,sqrt_sq → 𝔟,sq_sqrt → 𝔡,exp_neg → 𝔢,one_le_exp → 𝕜,mul_self_sqrt → 𝕝,exp_sum → 𝕞,exp_one_lt_d9 → 𝕟,add_one_lt_exp → 𝕠
open Set renaming InjOn → 𝓴,range → 𝔪


/-!
# Weighted Dissociated-Set Extraction (Bourgain 1985)

This file proves `OMA.R_Erdos774_erdos_774_R1.H1`: if every subset `B` of a finite
set `F ⊆ ℕ` contains a dissociated subset of size at least `c * |B|`, then for every
nonnegative weight function `w` on `F`, there is a dissociated subset `S ⊆ F` capturing
at least `δ(c)` of the total weight.

The proof follows Jean Bourgain's direct combinatorial and probabilistic argument
(Ann. Inst. Fourier 35(1), 1985, pp. 137-148; see also J.-P. Kahane's exposition):
1. Kraft / sign-conflict bound for signed sums in a dissociated set.
2. Finite-product probability space on subsets with `p = 1/4` and second-moment
   Chebyshev lower tail.
3. Stars-and-bars count for `L^1`-bounded integer functions and exponential estimates
   for geometrically growing dissociated blocks.
4. Maximal balanced-relation deletion yielding a dissociated union capturing at least
   `1/10` of each block.
5. Dyadic weight discretization and geometric bucketing reducing arbitrary weights to
   geometrically growing dissociated blocks.
-/

-- Credit: @carterleffen

open scoped BigOperators

namespace Erdos774H1

private abbrev RConst : ℕ := 4000000
private abbrev SBase : ℕ := 2000

/- ## Section 1: Disjoint signed pairs and the Kraft / sign-conflict lemma -/

private def signedPairs (B : Finset ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  (B.powerset ×ˢ B.powerset).filter fun pm => Disjoint pm.1 pm.2

private def pairSum (pm : Finset ℕ × Finset ℕ) : ℤ :=
  (∑ x ∈ pm.1, (x : ℤ)) - ∑ x ∈ pm.2, (x : ℤ)

private def pairHeight (pm : Finset ℕ × Finset ℕ) : ℕ :=
  pm.1.card + pm.2.card

private def pairSupp (pm : Finset ℕ × Finset ℕ) : Finset ℕ :=
  pm.1 ∪ pm.2

private lemma mem_signedPairs {B : Finset ℕ} {pm : Finset ℕ × Finset ℕ} :
    pm ∈ signedPairs B ↔ pm.1 ⊆ B ∧ pm.2 ⊆ B ∧ Disjoint pm.1 pm.2 := by
  simp [signedPairs, 𝒜                , 𝕃                 , 𝒢                  , and_assoc]

private lemma pairSupp_card {pm : Finset ℕ × Finset ℕ} (h : Disjoint pm.1 pm.2) :
    (pairSupp pm).card = pairHeight pm :=
  𝓇                             h

private lemma pairHeight_le_card {B : Finset ℕ} {pm : Finset ℕ × Finset ℕ}
    (h : pm ∈ signedPairs B) : pairHeight pm ≤ B.card := by
  rcases mem_signedPairs.mp h with ⟨h1, h2, hd⟩
  rw [← pairSupp_card hd]
  exact 𝓍                   (𝒶                   h1 h2)

private lemma dissociated_sign_conflict {B : Finset ℕ} (hB : Set.IsDissociated (↑B : Set ℕ))
    {pm1 pm2 : Finset ℕ × Finset ℕ}
    (h1 : pm1 ∈ signedPairs B) (h2 : pm2 ∈ signedPairs B)
    (hsum : pairSum pm1 = pairSum pm2)
    (hd12 : Disjoint pm1.1 pm2.2) (hd21 : Disjoint pm1.2 pm2.1) :
    pm1 = pm2 := by
  rcases mem_signedPairs.mp h1 with ⟨h1p, h1m, hd1⟩
  rcases mem_signedPairs.mp h2 with ⟨h2p, h2m, hd2⟩
  have hsum_z : (∑ x ∈ pm1.1, (x : ℤ)) + (∑ x ∈ pm2.2, (x : ℤ)) =
      (∑ x ∈ pm2.1, (x : ℤ)) + (∑ x ∈ pm1.2, (x : ℤ)) := by
    unfold pairSum at hsum
    omega
  have hsum_n : (∑ x ∈ pm1.1, x) + (∑ x ∈ pm2.2, x) =
      (∑ x ∈ pm2.1, x) + (∑ x ∈ pm1.2, x) :=
    Int.ofNat.inj (by simpa [Nat.cast_add, 𝓯           ] using hsum_z)
  have hunion_eq : ∑ x ∈ pm1.1 ∪ pm2.2, x = ∑ x ∈ pm2.1 ∪ pm1.2, x := by
    rw [𝓃                hd12, 𝓃                hd21.symm]
    exact hsum_n
  have hsub1 : ((pm1.1 ∪ pm2.2 : Finset ℕ) : Set ℕ) ⊆ (B : Set ℕ) := by
    intro x hx
    exact 𝒸.mpr              (𝒶                   h1p h2m (𝒸.mp              hx))
  have hsub2 : ((pm2.1 ∪ pm1.2 : Finset ℕ) : Set ℕ) ⊆ (B : Set ℕ) := by
    intro x hx
    exact 𝒸.mpr              (𝒶                   h2p h1m (𝒸.mp              hx))
  have heq : pm1.1 ∪ pm2.2 = pm2.1 ∪ pm1.2 := hB hsub1 hsub2 hunion_eq
  ext x
  · constructor
    · intro hx
      have hmem : x ∈ pm2.1 ∪ pm1.2 := heq ▸ 𝓒                     pm2.2 hx
      rcases 𝓉.mp                hmem with hx2 | hx1m
      · exact hx2
      · exact (𝒪.mp                    hd1 hx hx1m).elim
    · intro hx
      have hmem : x ∈ pm1.1 ∪ pm2.2 := heq.symm ▸ 𝓒                     pm1.2 hx
      rcases 𝓉.mp                hmem with hx1 | hx2m
      · exact hx1
      · exact (𝒪.mp                    hd2 hx hx2m).elim
  · constructor
    · intro hx
      have hmem : x ∈ pm1.1 ∪ pm2.2 := heq.symm ▸ 𝓧                      pm2.1 hx
      rcases 𝓉.mp                hmem with hx1p | hx2
      · exact (𝒪.mp                    hd1 hx1p hx).elim
      · exact hx2
    · intro hx
      have hmem : x ∈ pm2.1 ∪ pm1.2 := heq ▸ 𝓧                      pm1.1 hx
      rcases 𝓉.mp                hmem with hx2p | hx1
      · exact (𝒪.mp                    hd2 hx2p hx).elim
      · exact hx1

private def cylinder (B : Finset ℕ) (pm : Finset ℕ × Finset ℕ) : Finset (Finset ℕ) :=
  B.powerset.filter fun S => pm.1 ⊆ S ∧ Disjoint pm.2 S

private lemma card_cylinder {B : Finset ℕ} {pm : Finset ℕ × Finset ℕ}
    (hpm : pm ∈ signedPairs B) :
    (cylinder B pm).card = 2 ^ (B.card - pairHeight pm) := by
  rcases mem_signedPairs.mp hpm with ⟨h1, h2, hd⟩
  have hbij : ((B \ pairSupp pm).powerset).card = (cylinder B pm).card := by
    refine 𝔗               (fun T _ => T ∪ pm.1) ?_ ?_ ?_
    · intro T hT
      have hTsub : T ⊆ B \ pairSupp pm := 𝒢.mp                   hT
      have hTB : T ⊆ B := hTsub.trans 𝒳                  
      have hdisj_m_T : Disjoint pm.2 T := by
        rw [𝒪                   ]
        intro x hxm hxT
        exact (𝓅.mp                (hTsub hxT)).2 (𝓧                      pm.1 hxm)
      simp only [cylinder, 𝒜                , 𝒢                  ]
      exact ⟨𝒶                   hTB h1, 𝓋                        ,
        𝓙.mpr                           ⟨hdisj_m_T, hd.symm⟩⟩
    · intro T1 hT1 T2 hT2 heq
      have hdisj1 : Disjoint T1 pm.1 := by
        rw [𝒪                   ]
        intro x hxT hxp
        exact (𝓅.mp                (𝒢.mp                   hT1 hxT)).2
          (𝓒                     pm.2 hxp)
      have hdisj2 : Disjoint T2 pm.1 := by
        rw [𝒪                   ]
        intro x hxT hxp
        exact (𝓅.mp                (𝒢.mp                   hT2 hxT)).2
          (𝓒                     pm.2 hxp)
      have h1' : (T1 ∪ pm.1) \ pm.1 = T1 := 𝓂                               hdisj1
      have h2' : (T2 ∪ pm.1) \ pm.1 = T2 := 𝓂                               hdisj2
      rw [← h1', ← h2', heq]
    · intro S hS
      simp only [cylinder, 𝒜                , 𝒢                  ] at hS
      rcases hS with ⟨hSB, h1S, h2S⟩
      refine ⟨S \ pm.1, ?_, 𝓲                            h1S⟩
      rw [𝒢                  ]
      intro x hx
      rcases 𝓅.mp                hx with ⟨hxS, hxp⟩
      refine 𝓅.mpr                ⟨hSB hxS, ?_⟩
      intro hxu
      rcases 𝓉.mp                hxu with hx1 | hx2
      · exact hxp hx1
      · exact 𝒪.mp                    h2S hx2 hxS
  have hsupp : pairSupp pm ⊆ B := 𝒶                   h1 h2
  rw [← hbij, 𝔁                   , 𝓚                           hsupp,
    pairSupp_card hd]

private lemma kraft_dissociated {B : Finset ℕ} (hB : Set.IsDissociated (↑B : Set ℕ)) (z : ℤ) :
    ∑ pm ∈ (signedPairs B).filter (fun pm => pairSum pm = z),
      ((2 : ℝ)⁻¹) ^ pairHeight pm ≤ 1 := by
  set Φ := (signedPairs B).filter (fun pm => pairSum pm = z)
  have hpw : (Φ : Set (Finset ℕ × Finset ℕ)).PairwiseDisjoint (cylinder B) := by
    intro pm1 hpm1 pm2 hpm2 hne
    rw [𝓰             , 𝒪                   ]
    intro S hS1 hS2
    simp only [cylinder, 𝒜                ] at hS1 hS2
    have h1 := 𝒜.mp                 (𝒸.mp              hpm1)
    have h2 := 𝒜.mp                 (𝒸.mp              hpm2)
    have hd12 : Disjoint pm1.1 pm2.2 :=
      𝓆                              hS1.2.1 hS2.2.2.symm
    have hd21 : Disjoint pm1.2 pm2.1 :=
      𝕓                               hS2.2.1 hS1.2.2
    exact hne (dissociated_sign_conflict hB h1.1 h2.1 (h1.2.trans h2.2.symm) hd12 hd21)
  have hcard_le : (∑ pm ∈ Φ, (cylinder B pm).card) ≤ 2 ^ B.card := by
    rw [← 𝔇                   hpw]
    have hsub : Φ.biUnion (cylinder B) ⊆ B.powerset := by
      intro S hS
      rcases 𝒴.mp                  hS with ⟨pm, _, hSpm⟩
      exact (𝒜.mp                 hSpm).1
    exact (𝓍                   hsub).trans (by rw [𝔁                   ])
  have hcast : (∑ pm ∈ Φ, ((2 : ℝ) ^ (B.card - pairHeight pm))) ≤ (2 : ℝ) ^ B.card := by
    have h1 : (∑ pm ∈ Φ, (cylinder B pm).card : ℝ) ≤ ((2 ^ B.card : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    rw [𝔦           , 𝔞             ] at h1
    refine le_trans (le_of_eq ?_) h1
    refine 𝒞                rfl fun pm hpm => ?_
    rw [card_cylinder (𝒜.mp                 hpm).1, 𝔦           , 𝔞             ]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ B.card := by positivity
  rw [← mul_le_mul_iff_right₀ hpos, mul_one, 𝒦             ]
  refine le_trans (le_of_eq ?_) hcast
  refine 𝒞                rfl fun pm hpm => ?_
  have hle : pairHeight pm ≤ B.card := pairHeight_le_card (𝒜.mp                 hpm).1
  have hsplit : (2 : ℝ) ^ B.card = (2 : ℝ) ^ (B.card - pairHeight pm) * (2 : ℝ) ^ pairHeight pm := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hsplit, mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), mul_one]

/- ## Section 2: Finite probability space on `B.powerset` with `p = 1/4` -/

private noncomputable def prob (B A : Finset ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ A.card * (3 / 4 : ℝ) ^ (B.card - A.card)

private lemma prob_nonneg (B A : Finset ℕ) : 0 ≤ prob B A := by
  unfold prob
  positivity

private lemma sum_prob_powerset (B : Finset ℕ) :
    ∑ A ∈ B.powerset, prob B A = 1 := by
  classical
  induction B using 𝕎                   with
  | empty => simp [prob]
  | @insert a s ha ih =>
    rw [𝔸                     , 𝓃               ]
    · have h1 : ∑ A ∈ s.powerset, prob (insert a s) A =
          (3 / 4 : ℝ) * ∑ A ∈ s.powerset, prob s A := by
        rw [𝒦             ]
        refine 𝒞                rfl fun A hA => ?_
        have hle : A.card ≤ s.card := 𝓍                   (𝒢.mp                   hA)
        unfold prob
        rw [𝓖                            ha, Nat.succ_sub hle, pow_succ]
        ring
      have h2 : ∑ A ∈ s.powerset.image (insert a), prob (insert a s) A =
          (1 / 4 : ℝ) * ∑ A ∈ s.powerset, prob s A := by
        rw [𝓠               , 𝒦             ]
        · refine 𝒞                rfl fun A hA => ?_
          have haA : a ∉ A := fun h => ha (𝒢.mp                   hA h)
          unfold prob
          rw [𝓖                            ha, 𝓖                            haA,
            Nat.succ_sub_succ, pow_succ]
          ring
        · intro A1 hA1 A2 hA2 heq
          have ha1 : a ∉ A1 := fun h => ha (𝒢.mp                   hA1 h)
          have ha2 : a ∉ A2 := fun h => ha (𝒢.mp                   hA2 h)
          have := congrArg (fun S => S.erase a) heq
          simpa [𝔅                   ha1, 𝔅                   ha2] using this
      rw [h1, h2, ih]
      ring
    · rw [𝒪                   ]
      intro A hAs hAim
      rcases 𝓀.mp                hAim with ⟨A', _, rfl⟩
      exact ha (𝒢.mp                   hAs (𝕆                      a A'))

private lemma sum_prob_supset {B T : Finset ℕ} (hTB : T ⊆ B) :
    ∑ A ∈ B.powerset.filter (fun A => T ⊆ A), prob B A = (1 / 4 : ℝ) ^ T.card := by
  classical
  have hsum : ∑ A ∈ B.powerset.filter (fun A => T ⊆ A), prob B A =
      ∑ U ∈ (B \ T).powerset, prob B (U ∪ T) := by
    symm
    refine 𝓹              (fun U _ => U ∪ T) ?_ ?_ ?_ ?_
    · intro U hU
      have hUsub : U ⊆ B \ T := 𝒢.mp                   hU
      simp only [𝒜                , 𝒢                  ]
      exact ⟨𝒶                   (hUsub.trans 𝒳                  ) hTB, 𝓋                        ⟩
    · intro U1 hU1 U2 hU2 heq
      have hd1 : Disjoint U1 T := 𝓆                              (𝒢.mp                   hU1)
        𝓩                    
      have hd2 : Disjoint U2 T := 𝓆                              (𝒢.mp                   hU2)
        𝓩                    
      have h1 : (U1 ∪ T) \ T = U1 := 𝓂                               hd1
      have h2 : (U2 ∪ T) \ T = U2 := 𝓂                               hd2
      rw [← h1, ← h2, heq]
    · intro A hA
      simp only [𝒜                , 𝒢                  ] at hA
      refine ⟨A \ T, 𝒢.mpr                   (𝔵                         hA.1 le_rfl),
        𝓲                            hA.2⟩
    · intro _ _
      rfl
  rw [hsum]
  have hfac : ∑ U ∈ (B \ T).powerset, prob B (U ∪ T) =
      (1 / 4 : ℝ) ^ T.card * ∑ U ∈ (B \ T).powerset, prob (B \ T) U := by
    rw [𝒦             ]
    refine 𝒞                rfl fun U hU => ?_
    have hd : Disjoint U T := 𝓆                              (𝒢.mp                   hU)
      𝓩                    
    unfold prob
    rw [𝓇                             hd, 𝓚                           hTB, pow_add]
    have hsub : B.card - (U.card + T.card) = B.card - T.card - U.card := by omega
    rw [hsub]
    ring
  rw [hfac, sum_prob_powerset, mul_one]

private lemma sum_prob_card (B : Finset ℕ) :
    ∑ A ∈ B.powerset, prob B A * (A.card : ℝ) = (1 / 4 : ℝ) * B.card := by
  classical
  have h1 : ∀ A ∈ B.powerset, (A.card : ℝ) = ∑ x ∈ B, if x ∈ A then (1 : ℝ) else 0 := by
    intro A hA
    rw [← 𝒷                , 𝒵               , nsmul_eq_mul, mul_one]
    congr 2
    ext x
    simp [𝒢.mp                   hA]
  calc
    ∑ A ∈ B.powerset, prob B A * (A.card : ℝ)
        = ∑ A ∈ B.powerset, ∑ x ∈ B, if x ∈ A then prob B A else 0 := by
          refine 𝒞                rfl fun A hA => ?_
          rw [h1 A hA, 𝒦             ]
          refine 𝒞                rfl fun x _ => by split_ifs <;> simp
    _ = ∑ x ∈ B, ∑ A ∈ B.powerset, if x ∈ A then prob B A else 0 := 𝓔              
    _ = ∑ x ∈ B, (1 / 4 : ℝ) := by
          refine 𝒞                rfl fun x hx => ?_
          rw [← 𝒷                ]
          have hfilt : B.powerset.filter (fun A => x ∈ A) =
              B.powerset.filter (fun A => ({x} : Finset ℕ) ⊆ A) := by
            ext A; simp
          rw [hfilt, sum_prob_supset (𝓶.mpr                           hx)]
          simp
    _ = (1 / 4 : ℝ) * B.card := by
          rw [𝒵               , nsmul_eq_mul, mul_comm]

private lemma sum_prob_card_sq (B : Finset ℕ) :
    ∑ A ∈ B.powerset, prob B A * ((A.card : ℝ) ^ 2) =
      (1 / 16 : ℝ) * (B.card : ℝ) ^ 2 + (3 / 16 : ℝ) * B.card := by
  classical
  have h1 : ∀ A ∈ B.powerset, ((A.card : ℝ) ^ 2) =
      ∑ x ∈ B, ∑ y ∈ B, if ({x, y} : Finset ℕ) ⊆ A then (1 : ℝ) else 0 := by
    intro A hA
    have hA' : (A.card : ℝ) = ∑ x ∈ B, if x ∈ A then (1 : ℝ) else 0 := by
      rw [← 𝒷                , 𝒵               , nsmul_eq_mul, mul_one]
      congr 2; ext x; simp [𝒢.mp                   hA]
    rw [sq, hA', 𝔱             ]
    refine 𝒞                rfl fun x _ => ?_
    rw [𝒦             ]
    refine 𝒞                rfl fun y _ => ?_
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [𝓽                       , hx, hy]
  calc
    ∑ A ∈ B.powerset, prob B A * ((A.card : ℝ) ^ 2)
        = ∑ A ∈ B.powerset, ∑ x ∈ B, ∑ y ∈ B,
            if ({x, y} : Finset ℕ) ⊆ A then prob B A else 0 := by
          refine 𝒞                rfl fun A hA => ?_
          rw [h1 A hA, 𝒦             ]
          refine 𝒞                rfl fun x _ => ?_
          rw [𝒦             ]
          refine 𝒞                rfl fun y _ => by split_ifs <;> simp
    _ = ∑ x ∈ B, ∑ y ∈ B, ∑ A ∈ B.powerset,
            if ({x, y} : Finset ℕ) ⊆ A then prob B A else 0 := by
          rw [𝓔              ]
          refine 𝒞                rfl fun x _ => 𝓔              
    _ = ∑ x ∈ B, ∑ y ∈ B, (if x = y then (1 / 4 : ℝ) else (1 / 16 : ℝ)) := by
          refine 𝒞                rfl fun x hx => 𝒞                rfl fun y hy => ?_
          rw [← 𝒷                ,
            sum_prob_supset (𝓽.mpr                        ⟨hx, 𝓶.mpr                           hy⟩)]
          by_cases hxy : x = y
          · subst hxy; simp
          · rw [if_neg hxy, 𝕖                hxy]; norm_num
    _ = ∑ x ∈ B, ((1 / 16 : ℝ) * B.card + (3 / 16 : ℝ)) := by
          refine 𝒞                rfl fun x hx => ?_
          have hsplit : ∑ y ∈ B, (if x = y then (1 / 4 : ℝ) else (1 / 16 : ℝ)) =
              ∑ y ∈ B, ((1 / 16 : ℝ) + if x = y then (3 / 16 : ℝ) else 0) := by
            refine 𝒞                rfl fun y _ => by split_ifs <;> norm_num
          rw [hsplit, 𝒿                     , 𝒵               , nsmul_eq_mul,
            𝔲                , if_pos hx]
          ring
    _ = (1 / 16 : ℝ) * (B.card : ℝ) ^ 2 + (3 / 16 : ℝ) * B.card := by
          rw [𝒵               , nsmul_eq_mul]
          ring

private lemma prob_small_card_le {B : Finset ℕ} (hB : 0 < B.card) :
    ∑ A ∈ B.powerset.filter (fun A => 5 * A.card ≤ B.card), prob B A ≤ 75 / (B.card : ℝ) := by
  have hvar : ∑ A ∈ B.powerset, prob B A * ((A.card : ℝ) - (B.card : ℝ) / 4) ^ 2 =
      (3 / 16 : ℝ) * B.card := by
    have hexp : ∑ A ∈ B.powerset, prob B A * ((A.card : ℝ) - (B.card : ℝ) / 4) ^ 2 =
        (∑ A ∈ B.powerset, prob B A * ((A.card : ℝ) ^ 2)) -
        ((B.card : ℝ) / 2) * (∑ A ∈ B.powerset, prob B A * (A.card : ℝ)) +
        ((B.card : ℝ) ^ 2 / 16) * (∑ A ∈ B.powerset, prob B A) := by
      rw [𝒦             , 𝒦             , ← 𝓦                     , ← 𝒿                     ]
      refine 𝒞                rfl fun A _ => by ring
    rw [hexp, sum_prob_card_sq, sum_prob_card, sum_prob_powerset]
    ring
  have hlow : ((B.card : ℝ) ^ 2 / 400) *
      (∑ A ∈ B.powerset.filter (fun A => 5 * A.card ≤ B.card), prob B A) ≤
      ∑ A ∈ B.powerset, prob B A * ((A.card : ℝ) - (B.card : ℝ) / 4) ^ 2 := by
    rw [𝒦             ]
    calc
      ∑ A ∈ B.powerset.filter (fun A => 5 * A.card ≤ B.card),
          ((B.card : ℝ) ^ 2 / 400) * prob B A
          ≤ ∑ A ∈ B.powerset.filter (fun A => 5 * A.card ≤ B.card),
              prob B A * ((A.card : ℝ) - (B.card : ℝ) / 4) ^ 2 := by
            refine 𝒲                 fun A hA => ?_
            have hle : (5 : ℝ) * A.card ≤ B.card := by
              exact_mod_cast (𝒜.mp                 hA).2
            have hdiff : (B.card : ℝ) / 20 ≤ (B.card : ℝ) / 4 - A.card := by linarith
            have hsq : (B.card : ℝ) ^ 2 / 400 ≤ ((A.card : ℝ) - (B.card : ℝ) / 4) ^ 2 := by
              have h1 : ((B.card : ℝ) / 20) ^ 2 ≤ ((B.card : ℝ) / 4 - A.card) ^ 2 :=
                sq_le_sq' (by linarith) hdiff
              linarith [show ((B.card : ℝ) / 20) ^ 2 = (B.card : ℝ) ^ 2 / 400 by ring,
                show ((B.card : ℝ) / 4 - A.card) ^ 2 = ((A.card : ℝ) - (B.card : ℝ) / 4) ^ 2 by ring]
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hsq (prob_nonneg B A)
      _ ≤ ∑ A ∈ B.powerset, prob B A * ((A.card : ℝ) - (B.card : ℝ) / 4) ^ 2 := by
            refine 𝒻                                     (𝒾                    _ _) ?_
            intro A _ _
            exact mul_nonneg (prob_nonneg B A) (sq_nonneg _)
  have hBpos : (0 : ℝ) < B.card := 𝓛.mpr            hB
  rw [hvar] at hlow
  rw [le_div_iff₀ hBpos]
  nlinarith

/- ## Section 3: Stars-and-bars `L^1`-ball count and exponential bounds -/

private lemma strictMono_eq_of_image_eq {q : ℕ} {f g : Fin q → ℕ}
    (hf : StrictMono f) (hg : StrictMono g)
    (himg : 𝒥.image           f = 𝒥.image           g) : f = g := by
  have aux : ∀ n : ℕ, ∀ h : n < q, f ⟨n, h⟩ = g ⟨n, h⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hf_mem : f ⟨n, hn⟩ ∈ 𝒥.image           g :=
        himg ▸ 𝓥                       f (𝒰               _)
      rcases 𝓀.mp                hf_mem with ⟨j, _, hj⟩
      have hge1 : n ≤ j.val := by
        by_contra hlt
        push Not at hlt
        have heq := ih j.val hlt j.isLt
        have hlt_f : f j < f ⟨n, hn⟩ := hf hlt
        rw [heq, hj] at hlt_f
        exact lt_irrefl _ hlt_f
      have hg_mem : g ⟨n, hn⟩ ∈ 𝒥.image           f :=
        himg.symm ▸ 𝓥                       g (𝒰               _)
      rcases 𝓀.mp                hg_mem with ⟨k, _, hk⟩
      have hge2 : n ≤ k.val := by
        by_contra hlt
        push Not at hlt
        have heq := ih k.val hlt k.isLt
        have hlt_g : g k < g ⟨n, hn⟩ := hg hlt
        rw [← heq, hk] at hlt_g
        exact lt_irrefl _ hlt_g
      have hle1 : g ⟨n, hn⟩ ≤ f ⟨n, hn⟩ := by
        rw [← hj]
        exact hg.monotone hge1
      have hle2 : f ⟨n, hn⟩ ≤ g ⟨n, hn⟩ := by
        rw [← hk]
        exact hf.monotone hge2
      exact le_antisymm hle2 hle1
  funext i
  exact aux i.val i.isLt

private def natBall (q d : ℕ) : Finset (Fin q → ℕ) :=
  (𝓜                fun _ : Fin q => 𝒯            (d + 1)).filter fun g => ∑ i, g i ≤ d

private lemma card_natBall_le (q d : ℕ) : (natBall q d).card ≤ 𝒹          (d + q) q := by
  classical
  let encode : (Fin q → ℕ) → Finset ℕ := fun g =>
    (𝒥           : Finset (Fin q)).image fun i =>
      i.val + ∑ j ∈ 𝒥.filter           (· ≤ i), g j
  have hmono : ∀ g : Fin q → ℕ, StrictMono (fun i : Fin q =>
      i.val + ∑ j ∈ 𝒥.filter           (· ≤ i), g j) := by
    intro g i1 i2 hlt
    have hsub : 𝒥.filter           (· ≤ i1) ⊆ 𝒥.filter           (· ≤ i2) := by
      intro j hj
      exact 𝒜.mpr                 ⟨𝒰               _,
        le_trans (𝒜.mp                 hj).2 (le_of_lt hlt)⟩
    have hsum : ∑ j ∈ 𝒥.filter           (· ≤ i1), g j ≤
        ∑ j ∈ 𝒥.filter           (· ≤ i2), g j :=
      𝓘                           hsub
    exact Nat.add_lt_add_of_lt_of_le hlt hsum
  have hcard : (natBall q d).card ≤ ((𝒯            (d + q)).powersetCard q).card := by
    refine 𝓳                            encode ?_ ?_
    · intro g hg
      have hgsum : ∑ j : Fin q, g j ≤ d := (𝒜.mp                 (𝒸.mp              hg)).2
      rw [𝒸             , 𝕄                      ]
      refine ⟨?_, ?_⟩
      · intro y hy
        rcases 𝓀.mp                hy with ⟨i, _, rfl⟩
        rw [𝒽               ]
        have hsum_le : ∑ j ∈ 𝒥.filter           (· ≤ i), g j ≤ d :=
          le_trans (𝓘                           (𝒾                    _ _)) hgsum
        have hi : i.val < q := i.isLt
        omega
      · rw [𝕘                              _ (hmono g).injective, 𝕙              ]
    · intro g1 _ g2 _ heq
      have hfun := strictMono_eq_of_image_eq (hmono g1) (hmono g2) heq
      have hprefix : ∀ i : Fin q, ∑ j ∈ 𝒥.filter           (· ≤ i), g1 j =
          ∑ j ∈ 𝒥.filter           (· ≤ i), g2 j := by
        intro i
        have := congrFun hfun i
        omega
      funext i
      rcases i with ⟨n, hn⟩
      cases n with
      | zero =>
        have h0 := hprefix ⟨0, hn⟩
        have hfilt : (𝒥.filter           (· ≤ (⟨0, hn⟩ : Fin q))) = {⟨0, hn⟩} := by
          ext j
          simp [Fin.le_iff_val_le_val, Fin.ext_iff]
        simpa [hfilt] using h0
      | succ k =>
        have hk : k < q := Nat.lt_of_succ_lt hn
        have h1 := hprefix ⟨k + 1, hn⟩
        have h2 := hprefix ⟨k, hk⟩
        have hsplit : (𝒥.filter           (· ≤ (⟨k + 1, hn⟩ : Fin q))) =
            insert ⟨k + 1, hn⟩ (𝒥.filter           (· ≤ (⟨k, hk⟩ : Fin q))) := by
          ext j
          simp only [𝒜                , 𝒰              , true_and, 𝕊                ,
            Fin.le_iff_val_le_val, Fin.ext_iff]
          omega
        have hnotmem : (⟨k + 1, hn⟩ : Fin q) ∉ 𝒥.filter           (· ≤ (⟨k, hk⟩ : Fin q)) := by
          simp [Fin.le_iff_val_le_val]
        rw [hsplit, 𝔐                 hnotmem, 𝔐                 hnotmem, h2] at h1
        omega
  simpa [𝕕                       , 𝕔                ] using hcard

private def intBall (B : Finset ℕ) (d : ℕ) : Finset (B → ℤ) :=
  (𝓜                fun _ : B => 𝔤          (-(d : ℤ)) (d : ℤ)).filter
    fun f => ∑ x : B, (f x).natAbs ≤ d

private lemma mem_intBall {B : Finset ℕ} {d : ℕ} {f : B → ℤ} :
    f ∈ intBall B d ↔ ∑ x : B, (f x).natAbs ≤ d := by
  simp only [intBall, 𝒜                , 𝓓                   , 𝔚             , and_iff_right_iff_imp]
  intro h x
  have hx : (f x).natAbs ≤ d :=
    le_trans (𝓈                    (f := fun y : B => (f y).natAbs)
      (fun _ _ => 𝓸           _) (𝒰               x)) h
  exact ⟨by omega, by omega⟩

private lemma card_intBall_zero (B : Finset ℕ) : (intBall B 0).card ≤ 1 := by
  have hsub : intBall B 0 ⊆ {fun _ => 0} := by
    intro f hf
    rw [𝕂                   ]
    have hsum : ∑ x : B, (f x).natAbs = 0 := 𝔃                      (mem_intBall.mp hf)
    funext x
    have hx : (f x).natAbs = 0 :=
      (𝔳.mp                      hsum) x (𝒰               x)
    exact 𝓮.mp                  hx
  exact (𝓍                   hsub).trans (by simp)

private lemma card_intBall_le (B : Finset ℕ) (d : ℕ) :
    (intBall B d).card ≤ 2 ^ (min d B.card) * 𝒹          (d + B.card) d := by
  classical
  let e : B ≃ Fin B.card := B.equivFin
  let toFin : (B → ℤ) → (Fin B.card → ℤ) := fun f i => f (e.symm i)
  let intBallFin : Finset (Fin B.card → ℤ) :=
    (𝓜                fun _ : Fin B.card => 𝔤          (-(d : ℤ)) (d : ℤ)).filter
      fun f => ∑ i : Fin B.card, (f i).natAbs ≤ d
  have hcard_eq : (intBall B d).card = intBallFin.card := by
    refine 𝔗               (fun f _ => toFin f) ?_ ?_ ?_
    · intro f hf
      have hsum : ∑ x : B, (f x).natAbs ≤ d := mem_intBall.mp hf
      have hsum' : ∑ i : Fin B.card, (toFin f i).natAbs ≤ d := by
        simpa [toFin] using (𝔉                 e.symm (fun i => (f (e.symm i)).natAbs)
          (fun x => (f x).natAbs) (fun _ => rfl)).trans_le hsum
      simp only [intBallFin, 𝒜                , 𝓓                   , 𝔚             ]
      refine ⟨fun i => ?_, hsum'⟩
      have hi : (toFin f i).natAbs ≤ d :=
        le_trans (𝓈                    (f := fun j : Fin B.card => (toFin f j).natAbs)
          (fun _ _ => 𝓸           _) (𝒰               i)) hsum'
      exact ⟨by omega, by omega⟩
    · intro f1 _ f2 _ heq
      funext x
      have := congrFun heq (e x)
      simpa [toFin] using this
    · intro g hg
      refine ⟨fun x => g (e x), ?_, ?_⟩
      · rw [mem_intBall]
        have hsum : ∑ i : Fin B.card, (g i).natAbs ≤ d := (𝒜.mp                 hg).2
        simpa using (𝔉                 e (fun x => (g (e x)).natAbs)
          (fun i => (g i).natAbs) (fun _ => rfl)).trans_le hsum
      · funext i
        simp [toFin]
  rw [hcard_eq]
  let absOf : (Fin B.card → ℤ) → (Fin B.card → ℕ) := fun f i => (f i).natAbs
  have hmaps : ∀ f ∈ intBallFin, absOf f ∈ natBall B.card d := by
    intro f hf
    have hsum : ∑ i : Fin B.card, (f i).natAbs ≤ d := (𝒜.mp                 hf).2
    simp only [natBall, 𝒜                , 𝓓                   , 𝒽               , absOf]
    refine ⟨fun i => ?_, hsum⟩
    have hi : (f i).natAbs ≤ d :=
      le_trans (𝓈                    (f := fun j : Fin B.card => (f j).natAbs)
        (fun _ _ => 𝓸           _) (𝒰               i)) hsum
    omega
  have hfiber : ∀ g ∈ natBall B.card d,
      (intBallFin.filter (fun f => absOf f = g)).card ≤ 2 ^ (min d B.card) := by
    intro g hg
    have hgsum : ∑ i : Fin B.card, g i ≤ d := (𝒜.mp                 hg).2
    let supp := (𝒥           : Finset (Fin B.card)).filter fun i => g i ≠ 0
    have hsupp_le_q : supp.card ≤ B.card := by
      simpa using 𝕗                   supp
    have hsupp_le_d : supp.card ≤ d := by
      calc
        supp.card = ∑ _i ∈ supp, 1 := by simp
        _ ≤ ∑ i ∈ supp, g i := by
          refine 𝒲                 fun i hi => ?_
          exact 𝓐                  (𝒜.mp                 hi).2
        _ ≤ ∑ i : Fin B.card, g i := 𝓘                           (𝒾                    _ _)
        _ ≤ d := hgsum
    have hsupp_le : supp.card ≤ min d B.card := le_min hsupp_le_d hsupp_le_q
    let signs : (Fin B.card → ℤ) → (supp → Bool) := fun f i => decide (f i.1 < 0)
    have hinj : 𝓴         signs (intBallFin.filter (fun f => absOf f = g)) := by
      intro f1 hf1 f2 hf2 heq
      have hg1 : absOf f1 = g := (𝒜.mp                 hf1).2
      have hg2 : absOf f2 = g := (𝒜.mp                 hf2).2
      funext i
      have hna : (f1 i).natAbs = (f2 i).natAbs := by
        change absOf f1 i = absOf f2 i; rw [hg1, hg2]
      by_cases h0 : g i = 0
      · have h1 : (f1 i).natAbs = 0 := by change absOf f1 i = 0; rw [hg1, h0]
        have h2 : (f2 i).natAbs = 0 := by change absOf f2 i = 0; rw [hg2, h0]
        rw [𝓮.mp                  h1, 𝓮.mp                  h2]
      · have hi : i ∈ supp := 𝒜.mpr                 ⟨𝒰               _, h0⟩
        have hs : decide (f1 i < 0) = decide (f2 i < 0) := congrFun heq ⟨i, hi⟩
        have hlt : f1 i < 0 ↔ f2 i < 0 := by simpa using hs
        rcases Int.natAbs_eq_natAbs_iff.mp hna with hpos | hneg
        · exact hpos
        · have hne : f1 i ≠ 0 := by
            intro hz
            have : g i = 0 := by rw [← hg1]; simp [absOf, hz]
            exact h0 this
          omega
    have hle1 : (intBallFin.filter (fun f => absOf f = g)).card ≤
        (𝒥           : Finset (supp → Bool)).card :=
      𝓳                            signs (fun _ _ => 𝒰               _) hinj
    have hcard_bool : (𝒥           : Finset (supp → Bool)).card = 2 ^ supp.card := by
      simp
    rw [hcard_bool] at hle1
    exact hle1.trans (𝓁                    (by norm_num) hsupp_le)
  calc
    intBallFin.card
        = ∑ g ∈ natBall B.card d, (intBallFin.filter (fun f => absOf f = g)).card := by
          rw [← 𝔇                  ]
          · congr 1
            ext f
            simp only [𝒴                 , 𝒜                ]
            exact ⟨fun hf => ⟨absOf f, hmaps f hf, hf, rfl⟩, fun ⟨_, _, hf, _⟩ => hf⟩
          · intro g1 _ g2 _ hne
            rw [𝓰             , 𝒪                   ]
            intro f hf1 hf2
            exact hne ((𝒜.mp                 hf1).2.symm.trans (𝒜.mp                 hf2).2)
    _ ≤ ∑ _g ∈ natBall B.card d, 2 ^ (min d B.card) := 𝒲                 hfiber
    _ = (natBall B.card d).card * 2 ^ (min d B.card) := by simp
    _ ≤ 𝒹          (d + B.card) B.card * 2 ^ (min d B.card) :=
          𝓊                    _ (card_natBall_le B.card d)
    _ = 2 ^ (min d B.card) * 𝒹          (d + B.card) d := by
          rw [mul_comm, 𝔒                  ]

private lemma exp_one_le_three : 𝒬        1 ≤ 3 := by
  linarith [𝕟                 ]

private lemma two_pow_mul_choose_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((2 ^ a * 𝒹          (a + b) a : ℕ) : ℝ) ≤ (12 * (b : ℝ) / (a : ℝ)) ^ a := by
  have ha_pos : (0 : ℝ) < a := 𝓛.mpr            ha
  have hb_pos : (0 : ℝ) < b := 𝓛.mpr            (lt_of_lt_of_le ha hab)
  have hab_r : (a : ℝ) ≤ b := 𝔊.mpr           hab
  let x : ℝ := (a : ℝ) / b
  have hx_pos : 0 < x := div_pos ha_pos hb_pos
  have hx_le : x ≤ 1 := (div_le_one hb_pos).mpr hab_r
  have hbinom : (𝒹          (a + b) a : ℝ) * x ^ a ≤ (1 + x) ^ (a + b) := by
    have hsum := add_pow x 1 (a + b)
    have hterm : x ^ a * 1 ^ (a + b - a) * (𝒹          (a + b) a : ℝ) ≤
        ∑ m ∈ 𝒯            (a + b + 1), x ^ m * 1 ^ (a + b - m) * (𝒹          (a + b) m : ℝ) := by
      refine 𝓈                   
        (f := fun m => x ^ m * 1 ^ (a + b - m) * (𝒹          (a + b) m : ℝ))
        (fun m _ => by positivity) ?_
      rw [𝒽               ]; omega
    rw [one_pow, mul_one, mul_comm] at hterm
    simpa [add_comm, hsum] using hterm
  have h1 : (1 + x) ^ a ≤ 2 ^ a :=
    pow_le_pow_left₀ (by positivity) (by linarith) a
  have h2 : (1 + x) ^ b ≤ 3 ^ a := by
    calc
      (1 + x) ^ b ≤ (𝒬        x) ^ b := by
        refine pow_le_pow_left₀ (by positivity) ?_ b
        linarith [𝔍                   x]
      _ = 𝒬        ((b : ℝ) * x) := by rw [← 𝓌               ]
      _ = 𝒬        (a : ℝ) := by
        congr 1; simp [x, mul_div_cancel₀ _ (ne_of_gt hb_pos)]
      _ = (𝒬        1) ^ a := by rw [← 𝓌               , mul_one]
      _ ≤ 3 ^ a := pow_le_pow_left₀ (𝓨            1).le exp_one_le_three a
  have h3 : (1 + x) ^ (a + b) ≤ 6 ^ a := by
    rw [pow_add]
    calc
      (1 + x) ^ a * (1 + x) ^ b ≤ 2 ^ a * 3 ^ a :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 6 ^ a := by rw [← mul_pow]; norm_num
  have hchoose : (𝒹          (a + b) a : ℝ) ≤ (6 * (b : ℝ) / (a : ℝ)) ^ a := by
    have hmul : (𝒹          (a + b) a : ℝ) * x ^ a ≤ 6 ^ a := hbinom.trans h3
    have hx_inv : x⁻¹ = (b : ℝ) / (a : ℝ) := inv_div (a : ℝ) (b : ℝ)
    calc
      (𝒹          (a + b) a : ℝ)
          = (𝒹          (a + b) a : ℝ) * x ^ a * (x⁻¹) ^ a := by
            rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hx_pos), one_pow, mul_one]
      _ ≤ 6 ^ a * (x⁻¹) ^ a := mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (6 * (b : ℝ) / (a : ℝ)) ^ a := by
            rw [hx_inv, ← mul_pow, mul_div_assoc]
  push_cast
  calc
    (2 : ℝ) ^ a * (𝒹          (a + b) a : ℝ)
        ≤ (2 : ℝ) ^ a * (6 * (b : ℝ) / (a : ℝ)) ^ a :=
          mul_le_mul_of_nonneg_left hchoose (by positivity)
    _ = (12 * (b : ℝ) / (a : ℝ)) ^ a := by
          rw [← mul_pow]; congr 1; ring

private lemma twenty_four_sq_le_exp {t : ℝ} (ht : 0 < t) :
    24 * t ^ 2 ≤ 𝒬        (12 * 𝒱         t) := by
  have hsq : 𝒱         t ^ 2 = t := 𝔡            ht.le
  have h1 : 3 * 𝒱         t ≤ 𝒬        (3 * 𝒱         t) := by
    linarith [𝔍                   (3 * 𝒱         t)]
  have h4 : (3 * 𝒱         t) ^ 4 ≤ (𝒬        (3 * 𝒱         t)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h1 4
  have hpow : (𝒬        (3 * 𝒱         t)) ^ 4 = 𝒬        (12 * 𝒱         t) := by
    rw [← 𝓌               ]; congr 1; push_cast; ring
  have hval : (3 * 𝒱         t) ^ 4 = 81 * t ^ 2 := by
    have : (𝒱         t) ^ 4 = t ^ 2 := by
      calc
        (𝒱         t) ^ 4 = ((𝒱         t) ^ 2) ^ 2 := by ring
        _ = t ^ 2 := by rw [hsq]
    calc
      (3 * 𝒱         t) ^ 4 = 81 * (𝒱         t) ^ 4 := by ring
      _ = 81 * t ^ 2 := by rw [this]
  rw [hval, hpow] at h4
  nlinarith [sq_nonneg t]

private lemma card_intBall_factor_gt {q_j q_k gap : ℕ}
    (hqj : RConst ≤ q_j) (hgap : 1 ≤ gap) (hratio : RConst ^ gap * q_j ≤ q_k)
    (N : ℕ)
    (hN : N ≤ 2 ^ (min (q_j ^ 2 / q_k) q_k) *
      𝒹          (q_j ^ 2 / q_k + q_k) (q_j ^ 2 / q_k))
    (hN0 : q_j ^ 2 / q_k = 0 → N ≤ 1) :
    (N : ℝ) ≤ 𝒬        (12 * (q_j : ℝ) / ((SBase : ℝ) ^ gap)) := by
  set d := q_j ^ 2 / q_k
  have hqj_pos : (0 : ℝ) < q_j := by positivity
  have hS_pos : (0 : ℝ) < (SBase : ℝ) ^ gap := by positivity
  by_cases hd0 : d = 0
  · have h1 : (N : ℝ) ≤ 1 := by exact_mod_cast hN0 hd0
    exact h1.trans (𝕜               (by positivity))
  · have hd_pos : 1 ≤ d := 𝓐                  hd0
    have hR_le : RConst ≤ RConst ^ gap :=
      le_trans (by simp) (𝓁                    (by norm_num) hgap)
    have hqk_gt_qj : q_j < q_k := by
      have : RConst * q_j ≤ q_k := le_trans (𝓊                    q_j hR_le) hratio
      dsimp only [RConst] at this hqj
      omega
    have hqk_pos : (0 : ℝ) < q_k := 𝓛.mpr            (by dsimp only [RConst] at hqj; omega)
    have hd_le_qk : d ≤ q_k := by
      have h1 : d ≤ q_j := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        nlinarith
      exact h1.trans (le_of_lt hqk_gt_qj)
    have hN_le : (N : ℝ) ≤ (12 * (q_k : ℝ) / (d : ℝ)) ^ d := by
      have h1 : N ≤ 2 ^ d * 𝒹          (d + q_k) d := by
        rwa [min_eq_left hd_le_qk] at hN
      have h1r : (N : ℝ) ≤ ((2 ^ d * 𝒹          (d + q_k) d : ℕ) : ℝ) := 𝔊.mpr           h1
      exact h1r.trans (two_pow_mul_choose_le hd_pos hd_le_qk)
    let t : ℝ := (q_k : ℝ) / (q_j : ℝ)
    have ht_pos : 0 < t := div_pos hqk_pos hqj_pos
    have h2d_gt : (q_j : ℝ) ^ 2 / (q_k : ℝ) ≤ 2 * (d : ℝ) := by
      have hlt : q_j ^ 2 < (d + 1) * q_k := by
        simpa [d, add_mul, one_mul] using Nat.lt_div_mul_add (a := q_j ^ 2) (b := q_k) (by omega)
      have hle2 : q_j ^ 2 ≤ 2 * d * q_k := by nlinarith
      rw [div_le_iff₀ hqk_pos]
      have hcast : ((q_j ^ 2 : ℕ) : ℝ) ≤ ((2 * d * q_k : ℕ) : ℝ) := 𝔊.mpr           hle2
      push_cast at hcast
      linarith
    have hbase : 12 * (q_k : ℝ) / (d : ℝ) ≤ 24 * t ^ 2 := by
      have hd_rpos : (0 : ℝ) < d := 𝓛.mpr            hd_pos
      rw [div_le_iff₀ hd_rpos]
      have hmul : (q_j : ℝ) ^ 2 / (q_k : ℝ) * (12 * t ^ 2) ≤ (2 * (d : ℝ)) * (12 * t ^ 2) :=
        mul_le_mul_of_nonneg_right h2d_gt (by positivity)
      have hsimp : (q_j : ℝ) ^ 2 / (q_k : ℝ) * (12 * t ^ 2) = 12 * (q_k : ℝ) := by
        dsimp [t]; field_simp
      linarith
    have hd_rle : (d : ℝ) ≤ (q_j : ℝ) / t := by
      have h1 : d * q_k ≤ q_j ^ 2 := 𝔑                   (q_j ^ 2) q_k
      have h1r : (d : ℝ) * q_k ≤ (q_j : ℝ) ^ 2 := by exact_mod_cast h1
      dsimp [t]
      rw [div_div_eq_mul_div, le_div_iff₀ hqk_pos]
      nlinarith
    have ht_ge : ((SBase : ℝ) ^ gap) ^ 2 ≤ t := by
      have hRS : (RConst : ℝ) = (SBase : ℝ) ^ 2 := by norm_num
      have hrat_r : (RConst : ℝ) ^ gap * q_j ≤ q_k := by exact_mod_cast hratio
      rw [hRS, ← pow_mul, mul_comm 2 gap, pow_mul] at hrat_r
      dsimp [t]
      rwa [le_div_iff₀ hqj_pos]
    have hsqrt_ge : (SBase : ℝ) ^ gap ≤ 𝒱         t := by
      have := 𝔖                 ht_ge
      rwa [𝔟            (by positivity)] at this
    calc
      (N : ℝ) ≤ (12 * (q_k : ℝ) / (d : ℝ)) ^ d := hN_le
      _ ≤ (24 * t ^ 2) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ ≤ (𝒬        (12 * 𝒱         t)) ^ d :=
            pow_le_pow_left₀ (by positivity) (twenty_four_sq_le_exp ht_pos) d
      _ = 𝒬        ((d : ℝ) * (12 * 𝒱         t)) := by rw [← 𝓌               ]
      _ ≤ 𝒬        (12 * (q_j : ℝ) / ((SBase : ℝ) ^ gap)) := by
            apply 𝓪.mpr              
            have hstep1 : (d : ℝ) * (12 * 𝒱         t) ≤ ((q_j : ℝ) / t) * (12 * 𝒱         t) :=
              mul_le_mul_of_nonneg_right hd_rle (by positivity)
            have hstep2 : ((q_j : ℝ) / t) * (12 * 𝒱         t) = 12 * (q_j : ℝ) / 𝒱         t := by
              have hsq : 𝒱         t * 𝒱         t = t := 𝕝                  ht_pos.le
              have hs_ne : 𝒱         t ≠ 0 := ne_of_gt (𝔜.mpr             ht_pos)
              field_simp
              nlinarith [hsq]
            have hstep3 : 12 * (q_j : ℝ) / 𝒱         t ≤ 12 * (q_j : ℝ) / ((SBase : ℝ) ^ gap) :=
              div_le_div_of_nonneg_left (by positivity) hS_pos hsqrt_ge
            linarith

private lemma card_intBall_factor_lt {q_j q_k gap : ℕ}
    (hqk : RConst ≤ q_k) (hgap : 1 ≤ gap) (hratio : RConst ^ gap * q_k ≤ q_j)
    (N : ℕ)
    (hN : N ≤ 2 ^ (min (q_j ^ 2 / q_k) q_k) *
      𝒹          (q_j ^ 2 / q_k + q_k) (q_j ^ 2 / q_k)) :
    (N : ℝ) ≤ 𝒬        (12 * (q_j : ℝ) / ((SBase : ℝ) ^ gap)) := by
  set d := q_j ^ 2 / q_k
  have hqk_pos : (0 : ℝ) < q_k := by positivity
  have hS_pos : (0 : ℝ) < (SBase : ℝ) ^ gap := by positivity
  have hR_le : RConst ≤ RConst ^ gap :=
    le_trans (by simp) (𝓁                    (by norm_num) hgap)
  have hqj_ge : RConst * q_k ≤ q_j := le_trans (𝓊                    q_k hR_le) hratio
  have hqj_pos : (0 : ℝ) < q_j := by
    have : 0 < q_j := by dsimp only [RConst] at hqk hqj_ge; omega
    exact 𝓛.mpr            this
  have hqk_le_d : q_k ≤ d := by
    rw [𝔈                     (by dsimp only [RConst] at hqk; omega)]
    nlinarith
  have hN_le : (N : ℝ) ≤ (12 * (d : ℝ) / (q_k : ℝ)) ^ q_k := by
    have h1 : (N : ℝ) ≤ ((2 ^ q_k * 𝒹          (q_k + d) q_k : ℕ) : ℝ) := by
      have hmin : min d q_k = q_k := min_eq_right hqk_le_d
      rw [hmin, 𝔒                  , add_comm d q_k] at hN
      exact_mod_cast hN
    exact h1.trans (two_pow_mul_choose_le (by dsimp only [RConst] at hqk; omega) hqk_le_d)
  let t : ℝ := (q_j : ℝ) / (q_k : ℝ)
  have ht_pos : 0 < t := div_pos hqj_pos hqk_pos
  have hd_rle : (d : ℝ) ≤ (q_j : ℝ) ^ 2 / (q_k : ℝ) := by
    have h1 : d * q_k ≤ q_j ^ 2 := 𝔑                   (q_j ^ 2) q_k
    have h1r : (d : ℝ) * q_k ≤ (q_j : ℝ) ^ 2 := by exact_mod_cast h1
    rwa [le_div_iff₀ hqk_pos]
  have hbase : 12 * (d : ℝ) / (q_k : ℝ) ≤ 24 * t ^ 2 := by
    have h1 : 12 * (d : ℝ) / (q_k : ℝ) ≤ 12 * ((q_j : ℝ) ^ 2 / (q_k : ℝ)) / (q_k : ℝ) := by
      gcongr
    have h2 : 12 * ((q_j : ℝ) ^ 2 / (q_k : ℝ)) / (q_k : ℝ) = 12 * t ^ 2 := by
      dsimp [t]; field_simp
    nlinarith [sq_nonneg t]
  have ht_ge : ((SBase : ℝ) ^ gap) ^ 2 ≤ t := by
    have hRS : (RConst : ℝ) = (SBase : ℝ) ^ 2 := by norm_num
    have hrat_r : (RConst : ℝ) ^ gap * q_k ≤ q_j := by exact_mod_cast hratio
    rw [hRS, ← pow_mul, mul_comm 2 gap, pow_mul] at hrat_r
    dsimp [t]
    rwa [le_div_iff₀ hqk_pos]
  have hsqrt_ge : (SBase : ℝ) ^ gap ≤ 𝒱         t := by
    have := 𝔖                 ht_ge
    rwa [𝔟            (by positivity)] at this
  calc
    (N : ℝ) ≤ (12 * (d : ℝ) / (q_k : ℝ)) ^ q_k := hN_le
    _ ≤ (24 * t ^ 2) ^ q_k := pow_le_pow_left₀ (by positivity) hbase q_k
    _ ≤ (𝒬        (12 * 𝒱         t)) ^ q_k :=
          pow_le_pow_left₀ (by positivity) (twenty_four_sq_le_exp ht_pos) q_k
    _ = 𝒬        ((q_k : ℝ) * (12 * 𝒱         t)) := by rw [← 𝓌               ]
    _ ≤ 𝒬        (12 * (q_j : ℝ) / ((SBase : ℝ) ^ gap)) := by
          apply 𝓪.mpr              
          have hstep1 : (q_k : ℝ) * (12 * 𝒱         t) = 12 * (q_j : ℝ) / 𝒱         t := by
            have hsq : 𝒱         t ^ 2 = t := 𝔡            ht_pos.le
            have hs_ne : 𝒱         t ≠ 0 := ne_of_gt (𝔜.mpr             ht_pos)
            dsimp [t] at hsq ⊢
            field_simp
            rw [hsq]
            field_simp
          rw [hstep1]
          exact div_le_div_of_nonneg_left (by positivity) hS_pos hsqrt_ge

private lemma geom_tail_le (n : ℕ) :
    ∑ r ∈ 𝒯            n, ((SBase : ℝ) ^ (r + 1))⁻¹ ≤ (1 / 1000 : ℝ) := by
  have h1 : ∑ r ∈ 𝒯            n, ((SBase : ℝ) ^ (r + 1))⁻¹ =
      (SBase : ℝ)⁻¹ * ∑ r ∈ 𝒯            n, ((SBase : ℝ)⁻¹) ^ r := by
    rw [𝒦             ]
    refine 𝒞                rfl fun r _ => ?_
    rw [pow_succ', mul_inv, inv_pow]
  rw [h1, geom_sum_eq (by norm_num)]
  have hpow : (0 : ℝ) ≤ ((SBase : ℝ)⁻¹) ^ n := by positivity
  have hden : (SBase : ℝ)⁻¹ - 1 = -(1999 / 2000 : ℝ) := by norm_num
  have hbound : (((SBase : ℝ)⁻¹) ^ n - 1) / ((SBase : ℝ)⁻¹ - 1) ≤ (2000 / 1999 : ℝ) := by
    rw [hden, div_neg, neg_le_iff_add_nonneg]
    have : (((SBase : ℝ)⁻¹) ^ n - 1) / (1999 / 2000 : ℝ) + (2000 / 1999 : ℝ) =
        (((SBase : ℝ)⁻¹) ^ n) / (1999 / 2000 : ℝ) := by ring
    linarith [div_nonneg hpow (by norm_num : (0 : ℝ) ≤ 1999 / 2000)]
  calc
    (SBase : ℝ)⁻¹ * ((((SBase : ℝ)⁻¹) ^ n - 1) / ((SBase : ℝ)⁻¹ - 1))
        ≤ (SBase : ℝ)⁻¹ * (2000 / 1999 : ℝ) :=
          mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ ≤ (1 / 1000 : ℝ) := by norm_num

private lemma prod_card_intBall_le {m : ℕ} (Λ : Fin m → Finset ℕ)
    (hcard : ∀ i, RConst ≤ (Λ i).card)
    (hratio : ∀ i k : Fin m, i < k → RConst ^ (k.val - i.val) * (Λ i).card ≤ (Λ k).card)
    (j : Fin m) :
    (∏ k : {k : Fin m // k ≠ j},
        ((intBall (Λ k.1) ((Λ j).card ^ 2 / (Λ k.1).card)).card : ℝ)) ≤
      𝒬        (((Λ j).card : ℝ) / 40) := by
  classical
  let f : {k : Fin m // k ≠ j} → ℝ := fun k =>
    if j < k.1 then 12 * ((Λ j).card : ℝ) / ((SBase : ℝ) ^ (k.1.val - j.val))
    else 12 * ((Λ j).card : ℝ) / ((SBase : ℝ) ^ (j.val - k.1.val))
  have hfac : ∀ k : {k : Fin m // k ≠ j},
      ((intBall (Λ k.1) ((Λ j).card ^ 2 / (Λ k.1).card)).card : ℝ) ≤ 𝒬        (f k) := by
    intro k
    by_cases hjk : j < k.1
    · simp only [f, if_pos hjk]
      exact card_intBall_factor_gt (hcard j) (𝔘                 hjk) (hratio j k.1 hjk)
        (intBall (Λ k.1) ((Λ j).card ^ 2 / (Λ k.1).card)).card
        (card_intBall_le (Λ k.1) _)
        (fun hd0 => by rw [hd0]; exact card_intBall_zero (Λ k.1))
    · have hkj : k.1 < j := lt_of_le_of_ne (le_of_not_gt hjk) k.2
      simp only [f, if_neg hjk]
      exact card_intBall_factor_lt (hcard k.1) (𝔘                 hkj) (hratio k.1 j hkj)
        (intBall (Λ k.1) ((Λ j).card ^ 2 / (Λ k.1).card)).card
        (card_intBall_le (Λ k.1) _)
  calc
    ∏ k : {k : Fin m // k ≠ j},
        ((intBall (Λ k.1) ((Λ j).card ^ 2 / (Λ k.1).card)).card : ℝ)
        ≤ ∏ k : {k : Fin m // k ≠ j}, 𝒬        (f k) :=
          𝔷                   (fun _ _ => 𝓏               _) (fun k _ => hfac k)
    _ = 𝒬        (∑ k : {k : Fin m // k ≠ j}, f k) := by rw [𝕞           ]
    _ ≤ 𝒬        (((Λ j).card : ℝ) / 40) := by
          apply 𝓪.mpr              
          let hiSet := (𝒥           : Finset {k : Fin m // k ≠ j}).filter fun k => j < k.1
          let loSet := (𝒥           : Finset {k : Fin m // k ≠ j}).filter fun k => ¬ j < k.1
          have hsum_split : ∑ k : {k : Fin m // k ≠ j}, f k =
              (12 * ((Λ j).card : ℝ)) *
                ((∑ k ∈ hiSet, ((SBase : ℝ) ^ (k.1.val - j.val))⁻¹) +
                 (∑ k ∈ loSet, ((SBase : ℝ) ^ (j.val - k.1.val))⁻¹)) := by
            rw [← 𝓫                                    𝒥          
              (fun k : {k : Fin m // k ≠ j} => j < k.1), mul_add, 𝒦             , 𝒦             ]
            congr 1
            · refine 𝒞                rfl fun k hk => by
                simp only [f, if_pos (𝒜.mp                 hk).2, div_eq_mul_inv]
            · refine 𝒞                rfl fun k hk => by
                simp only [f, if_neg (𝒜.mp                 hk).2, div_eq_mul_inv]
          have hhi : ∑ k ∈ hiSet, ((SBase : ℝ) ^ (k.1.val - j.val))⁻¹ ≤ (1 / 1000 : ℝ) := by
            let g : {k : Fin m // k ≠ j} → ℕ := fun k => k.1.val - j.val - 1
            have hinj : 𝓴         g hiSet := by
              intro k1 hk1 k2 hk2 heq
              have h1 : j.val < k1.1.val := (𝒜.mp                 hk1).2
              have h2 : j.val < k2.1.val := (𝒜.mp                 hk2).2
              have hv : k1.1.val = k2.1.val := by dsimp [g] at heq; omega
              exact Subtype.ext (Fin.ext hv)
            have hsub : hiSet.image g ⊆ 𝒯            m := by
              intro r hr
              rcases 𝓀.mp                hr with ⟨k, hk, rfl⟩
              have hlt : k.1.val < m := k.1.isLt
              rw [𝒽               ]; dsimp [g]; omega
            calc
              ∑ k ∈ hiSet, ((SBase : ℝ) ^ (k.1.val - j.val))⁻¹
                  = ∑ k ∈ hiSet, ((SBase : ℝ) ^ (g k + 1))⁻¹ := by
                    refine 𝒞                rfl fun k hk => ?_
                    have hlt : j.val < k.1.val := (𝒜.mp                 hk).2
                    have heq : g k + 1 = k.1.val - j.val := by dsimp [g]; omega
                    rw [heq]
              _ = ∑ r ∈ hiSet.image g, ((SBase : ℝ) ^ (r + 1))⁻¹ :=
                    (𝓠                (f := fun r => ((SBase : ℝ) ^ (r + 1))⁻¹) hinj).symm
              _ ≤ ∑ r ∈ 𝒯            m, ((SBase : ℝ) ^ (r + 1))⁻¹ :=
                    𝒻                                     hsub (fun _ _ _ => by positivity)
              _ ≤ (1 / 1000 : ℝ) := geom_tail_le m
          have hlo : ∑ k ∈ loSet, ((SBase : ℝ) ^ (j.val - k.1.val))⁻¹ ≤ (1 / 1000 : ℝ) := by
            let g : {k : Fin m // k ≠ j} → ℕ := fun k => j.val - k.1.val - 1
            have hlt_lo : ∀ k ∈ loSet, k.1.val < j.val := by
              intro k hk
              have hnot : ¬ j < k.1 := (𝒜.mp                 hk).2
              exact lt_of_le_of_ne (le_of_not_gt hnot) (Fin.val_ne_of_ne k.2)
            have hinj : 𝓴         g loSet := by
              intro k1 hk1 k2 hk2 heq
              have h1 := hlt_lo k1 hk1
              have h2 := hlt_lo k2 hk2
              have hv : k1.1.val = k2.1.val := by dsimp [g] at heq; omega
              exact Subtype.ext (Fin.ext hv)
            have hsub : loSet.image g ⊆ 𝒯            m := by
              intro r hr
              rcases 𝓀.mp                hr with ⟨k, hk, rfl⟩
              have hlt : j.val < m := j.isLt
              rw [𝒽               ]; dsimp [g]; omega
            calc
              ∑ k ∈ loSet, ((SBase : ℝ) ^ (j.val - k.1.val))⁻¹
                  = ∑ k ∈ loSet, ((SBase : ℝ) ^ (g k + 1))⁻¹ := by
                    refine 𝒞                rfl fun k hk => ?_
                    have hlt := hlt_lo k hk
                    have heq : g k + 1 = j.val - k.1.val := by dsimp [g]; omega
                    rw [heq]
              _ = ∑ r ∈ loSet.image g, ((SBase : ℝ) ^ (r + 1))⁻¹ :=
                    (𝓠                (f := fun r => ((SBase : ℝ) ^ (r + 1))⁻¹) hinj).symm
              _ ≤ ∑ r ∈ 𝒯            m, ((SBase : ℝ) ^ (r + 1))⁻¹ :=
                    𝒻                                     hsub (fun _ _ _ => by positivity)
              _ ≤ (1 / 1000 : ℝ) := geom_tail_le m
          rw [hsum_split]
          have hq_nonneg : (0 : ℝ) ≤ (Λ j).card := 𝓏               _
          nlinarith

/- ## Section 4: Probabilistic existence of good subsets `A_j ⊆ Λ_j` -/

private def rhoSpace {m : ℕ} (Λ : Fin m → Finset ℕ) (j : Fin m) :
    Finset ((k : {k : Fin m // k ≠ j}) → (Λ k.1 → ℤ)) :=
  𝓜                fun k => intBall (Λ k.1) ((Λ j).card ^ 2 / (Λ k.1).card)

private def rhoSum {m : ℕ} (Λ : Fin m → Finset ℕ) (j : Fin m)
    (ρ : (k : {k : Fin m // k ≠ j}) → (Λ k.1 → ℤ)) : ℤ :=
  ∑ k : {k : Fin m // k ≠ j}, ∑ x : Λ k.1, ρ k x * (x.1 : ℤ)

private def badPairs {m : ℕ} (Λ : Fin m → Finset ℕ) (j : Fin m) (A : Finset ℕ)
    (ρ : (k : {k : Fin m // k ≠ j}) → (Λ k.1 → ℤ)) : Finset (Finset ℕ × Finset ℕ) :=
  (signedPairs A).filter fun pm => (Λ j).card / 10 ≤ pairHeight pm ∧ pairSum pm + rhoSum Λ j ρ = 0

private def badCount {m : ℕ} (Λ : Fin m → Finset ℕ) (j : Fin m) (A : Finset ℕ) : ℕ :=
  ∑ ρ ∈ rhoSpace Λ j, (badPairs Λ j A ρ).card

private lemma inv_two_le_exp_neg_half : (2 : ℝ)⁻¹ ≤ 𝒬        (-(1 / 2 : ℝ)) := by
  have hsq : (𝒬        (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
    have he : (𝒬        (1 / 2 : ℝ)) ^ 2 = 𝒬        1 := by
      rw [sq, ← 𝔀           ]; norm_num
    rw [he]
    linarith [exp_one_le_three]
  have hle : 𝒬        (1 / 2 : ℝ) ≤ 2 := by nlinarith [𝓨            (1 / 2 : ℝ)]
  rw [𝔢           ]
  exact inv_anti₀ (𝓨            _) hle

private lemma exp_neg_two_lt_quarter : 𝒬        (-2 : ℝ) < (1 / 4 : ℝ) := by
  have h1 : (2 : ℝ) < 𝒬        1 := by
    have := 𝕠                   (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have h2 : (4 : ℝ) < 𝒬        2 := by
    have he : 𝒬        2 = 𝒬        1 * 𝒬        1 := by rw [← 𝔀           ]; norm_num
    rw [he]
    nlinarith
  rw [𝔢           , inv_lt_comm₀ (𝓨            2) (by norm_num)]
  linarith

private lemma exp_badCount_lt_quarter {m : ℕ} (Λ : Fin m → Finset ℕ)
    (hdiss : ∀ i, Set.IsDissociated (↑(Λ i) : Set ℕ))
    (hcard : ∀ i, RConst ≤ (Λ i).card)
    (hratio : ∀ i k : Fin m, i < k → RConst ^ (k.val - i.val) * (Λ i).card ≤ (Λ k).card)
    (j : Fin m) :
    ∑ A ∈ (Λ j).powerset, prob (Λ j) A * (badCount Λ j A : ℝ) < (1 / 4 : ℝ) := by
  classical
  have hterm : ∀ ρ ∈ rhoSpace Λ j,
      ∑ A ∈ (Λ j).powerset, prob (Λ j) A * ((badPairs Λ j A ρ).card : ℝ) ≤
        ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) := by
    intro ρ _
    set Φ := (signedPairs (Λ j)).filter fun pm =>
      (Λ j).card / 10 ≤ pairHeight pm ∧ pairSum pm + rhoSum Λ j ρ = 0
    have hcard_eq : ∀ A ∈ (Λ j).powerset,
        ((badPairs Λ j A ρ).card : ℝ) =
          ∑ pm ∈ Φ, if pairSupp pm ⊆ A then (1 : ℝ) else 0 := by
      intro A hA
      have hAsub : A ⊆ Λ j := 𝒢.mp                   hA
      rw [← 𝒷                , 𝒵               , nsmul_eq_mul, mul_one]
      congr 2
      ext pm
      simp only [badPairs, Φ, pairSupp, 𝒜                , mem_signedPairs, 𝔮                      ]
      constructor
      · rintro ⟨⟨h1, h2, hd⟩, hlen, hsum⟩
        exact ⟨⟨⟨h1.trans hAsub, h2.trans hAsub, hd⟩, hlen, hsum⟩, h1, h2⟩
      · rintro ⟨⟨⟨_, _, hd⟩, hlen, hsum⟩, h1, h2⟩
        exact ⟨⟨h1, h2, hd⟩, hlen, hsum⟩
    calc
      ∑ A ∈ (Λ j).powerset, prob (Λ j) A * ((badPairs Λ j A ρ).card : ℝ)
          = ∑ A ∈ (Λ j).powerset, ∑ pm ∈ Φ,
              if pairSupp pm ⊆ A then prob (Λ j) A else 0 := by
            refine 𝒞                rfl fun A hA => ?_
            rw [hcard_eq A hA, 𝒦             ]
            refine 𝒞                rfl fun pm _ => by split_ifs <;> simp
      _ = ∑ pm ∈ Φ, ∑ A ∈ (Λ j).powerset,
              if pairSupp pm ⊆ A then prob (Λ j) A else 0 := 𝓔              
      _ = ∑ pm ∈ Φ, (1 / 4 : ℝ) ^ pairHeight pm := by
            refine 𝒞                rfl fun pm hpm => ?_
            have hpm_mem := (𝒜.mp                 hpm).1
            rcases mem_signedPairs.mp hpm_mem with ⟨h1, h2, hd⟩
            rw [← 𝒷                , sum_prob_supset (T := pairSupp pm) (𝒶                   h1 h2),
              pairSupp_card hd]
      _ ≤ ∑ pm ∈ Φ, ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) * ((2 : ℝ)⁻¹) ^ pairHeight pm := by
            refine 𝒲                 fun pm hpm => ?_
            have hlen : (Λ j).card / 10 ≤ pairHeight pm := (𝒜.mp                 hpm).2.1
            have h4 : (1 / 4 : ℝ) ^ pairHeight pm =
                ((2 : ℝ)⁻¹) ^ pairHeight pm * ((2 : ℝ)⁻¹) ^ pairHeight pm := by
              rw [← mul_pow]; norm_num
            rw [h4]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen
      _ = ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) * ∑ pm ∈ Φ, ((2 : ℝ)⁻¹) ^ pairHeight pm := by
            rw [𝒦             ]
      _ ≤ ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) *
            ∑ pm ∈ (signedPairs (Λ j)).filter (fun pm => pairSum pm = -rhoSum Λ j ρ),
              ((2 : ℝ)⁻¹) ^ pairHeight pm := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine 𝒻                                     ?_ (fun _ _ _ => by positivity)
            intro pm hpm
            rcases 𝒜.mp                 hpm with ⟨h1, _, hsum⟩
            exact 𝒜.mpr                 ⟨h1, by omega⟩
      _ ≤ ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) * 1 :=
            mul_le_mul_of_nonneg_left (kraft_dissociated (hdiss j) (-rhoSum Λ j ρ)) (by positivity)
      _ = ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) := mul_one _
  have hsum_rho : ∑ A ∈ (Λ j).powerset, prob (Λ j) A * (badCount Λ j A : ℝ) ≤
      ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) * ((rhoSpace Λ j).card : ℝ) := by
    calc
      ∑ A ∈ (Λ j).powerset, prob (Λ j) A * (badCount Λ j A : ℝ)
          = ∑ A ∈ (Λ j).powerset, ∑ ρ ∈ rhoSpace Λ j,
              prob (Λ j) A * ((badPairs Λ j A ρ).card : ℝ) := by
            refine 𝒞                rfl fun A _ => ?_
            simp only [badCount, 𝓯           , 𝒦             ]
      _ = ∑ ρ ∈ rhoSpace Λ j, ∑ A ∈ (Λ j).powerset,
              prob (Λ j) A * ((badPairs Λ j A ρ).card : ℝ) := 𝓔              
      _ ≤ ∑ _ρ ∈ rhoSpace Λ j, ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) := 𝒲                 hterm
      _ = ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) * ((rhoSpace Λ j).card : ℝ) := by
            rw [𝒵               , nsmul_eq_mul, mul_comm]
  have hcard_rho : ((rhoSpace Λ j).card : ℝ) ≤ 𝒬        (((Λ j).card : ℝ) / 40) := by
    rw [rhoSpace, 𝔭                    , Nat.cast_prod]
    exact prod_card_intBall_le Λ hcard hratio j
  have hpow_le : ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) ≤
      𝒬        (-(((Λ j).card / 10 : ℕ) : ℝ) / 2) := by
    calc
      ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10)
          ≤ (𝒬        (-(1 / 2 : ℝ))) ^ ((Λ j).card / 10) :=
            pow_le_pow_left₀ (by norm_num) inv_two_le_exp_neg_half _
      _ = 𝒬        ((((Λ j).card / 10 : ℕ) : ℝ) * (-(1 / 2 : ℝ))) := by
            rw [← 𝓌               ]
      _ = 𝒬        (-(((Λ j).card / 10 : ℕ) : ℝ) / 2) := by congr 1; ring
  have hexp_le : -(((Λ j).card / 10 : ℕ) : ℝ) / 2 + ((Λ j).card : ℝ) / 40 ≤ -2 := by
    have hq : RConst ≤ (Λ j).card := hcard j
    have hdiv : (Λ j).card ≤ 10 * ((Λ j).card / 10) + 9 := by omega
    have hdiv_r : ((Λ j).card : ℝ) ≤ 10 * (((Λ j).card / 10 : ℕ) : ℝ) + 9 := by
      exact_mod_cast hdiv
    have hq_r : (4000000 : ℝ) ≤ ((Λ j).card : ℝ) := by exact_mod_cast hq
    linarith
  calc
    ∑ A ∈ (Λ j).powerset, prob (Λ j) A * (badCount Λ j A : ℝ)
        ≤ ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) * ((rhoSpace Λ j).card : ℝ) := hsum_rho
    _ ≤ 𝒬        (-(((Λ j).card / 10 : ℕ) : ℝ) / 2) * 𝒬        (((Λ j).card : ℝ) / 40) :=
          mul_le_mul hpow_le hcard_rho (𝓏               _) (𝓨            _).le
    _ = 𝒬        (-(((Λ j).card / 10 : ℕ) : ℝ) / 2 + ((Λ j).card : ℝ) / 40) := by
          rw [← 𝔀           ]
    _ ≤ 𝒬        (-2 : ℝ) := 𝓪.mpr               hexp_le
    _ < (1 / 4 : ℝ) := exp_neg_two_lt_quarter

private lemma exists_good_subset {m : ℕ} (Λ : Fin m → Finset ℕ)
    (hdiss : ∀ i, Set.IsDissociated (↑(Λ i) : Set ℕ))
    (hcard : ∀ i, RConst ≤ (Λ i).card)
    (hratio : ∀ i k : Fin m, i < k → RConst ^ (k.val - i.val) * (Λ i).card ≤ (Λ k).card)
    (j : Fin m) :
    ∃ A ⊆ Λ j, (Λ j).card < 5 * A.card ∧ badCount Λ j A = 0 := by
  by_contra hnone
  push Not at hnone
  have hpoint : ∀ A ∈ (Λ j).powerset,
      prob (Λ j) A ≤
        (if 5 * A.card ≤ (Λ j).card then prob (Λ j) A else 0) +
        prob (Λ j) A * (badCount Λ j A : ℝ) := by
    intro A hA
    have hAsub : A ⊆ Λ j := 𝒢.mp                   hA
    by_cases hsmall : 5 * A.card ≤ (Λ j).card
    · rw [if_pos hsmall]
      have hnn : 0 ≤ prob (Λ j) A * (badCount Λ j A : ℝ) :=
        mul_nonneg (prob_nonneg _ _) (𝓏               _)
      linarith
    · rw [if_neg hsmall, zero_add]
      have hlt : (Λ j).card < 5 * A.card := lt_of_not_ge hsmall
      have hbc : 1 ≤ badCount Λ j A := 𝓐                  (hnone A hAsub hlt)
      have hbc_r : (1 : ℝ) ≤ (badCount Λ j A : ℝ) := by exact_mod_cast hbc
      nlinarith [prob_nonneg (Λ j) A]
  have hsum : (1 : ℝ) ≤
      (∑ A ∈ (Λ j).powerset.filter (fun A => 5 * A.card ≤ (Λ j).card), prob (Λ j) A) +
      (∑ A ∈ (Λ j).powerset, prob (Λ j) A * (badCount Λ j A : ℝ)) := by
    calc
      (1 : ℝ) = ∑ A ∈ (Λ j).powerset, prob (Λ j) A := (sum_prob_powerset (Λ j)).symm
      _ ≤ ∑ A ∈ (Λ j).powerset,
            ((if 5 * A.card ≤ (Λ j).card then prob (Λ j) A else 0) +
              prob (Λ j) A * (badCount Λ j A : ℝ)) := 𝒲                 hpoint
      _ = (∑ A ∈ (Λ j).powerset.filter (fun A => 5 * A.card ≤ (Λ j).card), prob (Λ j) A) +
            (∑ A ∈ (Λ j).powerset, prob (Λ j) A * (badCount Λ j A : ℝ)) := by
            rw [𝒿                     , 𝒷                ]
  have hq : RConst ≤ (Λ j).card := hcard j
  have hsmall_lt : ∑ A ∈ (Λ j).powerset.filter (fun A => 5 * A.card ≤ (Λ j).card), prob (Λ j) A <
      (1 / 4 : ℝ) := by
    have h1 := prob_small_card_le (B := Λ j) (by dsimp only [RConst] at hq; omega)
    have h2 : (75 : ℝ) / ((Λ j).card : ℝ) < (1 / 4 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      have hqr : (4000000 : ℝ) ≤ ((Λ j).card : ℝ) := by exact_mod_cast hq
      linarith
    exact lt_of_le_of_lt h1 h2
  have hbad_lt := exp_badCount_lt_quarter Λ hdiss hcard hratio j
  linarith

/- ## Section 5: Stage 3 (Maximal permitted systems and Bourgain's Lemma 2) -/

private def Permitted {m : ℕ} (Λ A : Fin m → Finset ℕ) (j : Fin m)
    (pm : Finset ℕ × Finset ℕ) (ρ : (k : {k : Fin m // k ≠ j}) → (Λ k.1 → ℤ)) : Prop :=
  pm ∈ signedPairs (A j) ∧
  (∀ k : {k : Fin m // k ≠ j},
    (∑ x : Λ k.1, (ρ k x).natAbs) * (Λ k.1).card ≤ pairHeight pm * (Λ j).card) ∧
  pairSum pm + rhoSum Λ j ρ = 0

private lemma permitted_height_lt {m : ℕ} {Λ A : Fin m → Finset ℕ} {j : Fin m}
    (hAsub : A j ⊆ Λ j) (hcard : ∀ i, RConst ≤ (Λ i).card) (hbad : badCount Λ j (A j) = 0)
    {pm : Finset ℕ × Finset ℕ} {ρ : (k : {k : Fin m // k ≠ j}) → (Λ k.1 → ℤ)}
    (hperm : Permitted Λ A j pm ρ) :
    pairHeight pm < (Λ j).card / 10 := by
  rcases hperm with ⟨hpm, hbal, hsum⟩
  have hρ_mem : ρ ∈ rhoSpace Λ j := by
    rw [rhoSpace, 𝓓                   ]
    intro k
    rw [mem_intBall]
    have hqk_pos : 0 < (Λ k.1).card := lt_of_lt_of_le (by norm_num) (hcard k.1)
    rw [𝔈                     hqk_pos]
    have hht : pairHeight pm ≤ (Λ j).card :=
      (pairHeight_le_card hpm).trans (𝓍                   hAsub)
    calc
      (∑ x : Λ k.1, (ρ k x).natAbs) * (Λ k.1).card
          ≤ pairHeight pm * (Λ j).card := hbal k
      _ ≤ (Λ j).card * (Λ j).card := 𝓊                    _ hht
      _ = (Λ j).card ^ 2 := (sq _).symm
  have hzero : (badPairs Λ j (A j) ρ).card = 0 := by
    have hle := 𝓈                    (f := fun r => (badPairs Λ j (A j) r).card)
      (fun _ _ => 𝓸           _) hρ_mem
    have : (badPairs Λ j (A j) ρ).card ≤ 0 := hbad ▸ hle
    exact 𝔃                      this
  by_contra hge
  push Not at hge
  have hmem : pm ∈ badPairs Λ j (A j) ρ :=
    𝒜.mpr                 ⟨hpm, hge, hsum⟩
  have hpos : 0 < (badPairs Λ j (A j) ρ).card := 𝓱.mpr               ⟨pm, hmem⟩
  omega

private theorem bourgain_lemma2 {m : ℕ} (Λ : Fin m → Finset ℕ)
    (hdisj : Pairwise fun i k => Disjoint (Λ i) (Λ k))
    (hdiss : ∀ i, Set.IsDissociated (↑(Λ i) : Set ℕ))
    (hcard : ∀ i, RConst ≤ (Λ i).card)
    (hratio : ∀ i k : Fin m, i < k → RConst ^ (k.val - i.val) * (Λ i).card ≤ (Λ k).card) :
    ∃ Λ' : Fin m → Finset ℕ,
      (∀ i, Λ' i ⊆ Λ i) ∧
      (∀ i, (Λ i).card ≤ 10 * (Λ' i).card) ∧
      Set.IsDissociated (↑(𝒥.biUnion           Λ') : Set ℕ) := by
  classical
  have hgood : ∀ j : Fin m, ∃ A ⊆ Λ j, (Λ j).card < 5 * A.card ∧ badCount Λ j A = 0 :=
    fun j => exists_good_subset Λ hdiss hcard hratio j
  choose A hAsub hAcard hAbad using hgood
  have hmax_ex : ∀ j : Fin m,
      ∃ pm : Finset ℕ × Finset ℕ, ∃ ρ : (k : {k : Fin m // k ≠ j}) → (Λ k.1 → ℤ),
        Permitted Λ A j pm ρ ∧
        ∀ pm' ρ', Permitted Λ A j pm' ρ' → pairHeight pm' ≤ pairHeight pm := by
    intro j
    let heights : Finset ℕ := (𝒯            ((Λ j).card / 10)).filter fun h =>
      ∃ pm ρ, Permitted Λ A j pm ρ ∧ pairHeight pm = h
    have h0_mem : 0 ∈ heights := by
      rw [𝒜                , 𝒽               ]
      refine ⟨?_, (∅, ∅), fun _ _ => 0, ?_, by simp [pairHeight]⟩
      · have := hcard j; dsimp only [RConst] at this; omega
      · refine ⟨by simp [signedPairs], fun k => by simp [pairHeight], ?_⟩
        simp [pairSum, rhoSum]
    have hne : heights.Nonempty := ⟨0, h0_mem⟩
    let hmax := heights.max' hne
    have hmax_mem : hmax ∈ heights := 𝕌               heights hne
    rcases (𝒜.mp                 hmax_mem).2 with ⟨pm, ρ, hperm, hht⟩
    refine ⟨pm, ρ, hperm, fun pm' ρ' hperm' => ?_⟩
    have hlt := permitted_height_lt (hAsub j) hcard (hAbad j) hperm'
    have hmem' : pairHeight pm' ∈ heights :=
      𝒜.mpr                 ⟨𝒽.mpr                hlt, pm', ρ', hperm', rfl⟩
    rw [hht]
    exact 𝔛              heights _ hmem'
  choose pmMax ρMax hMaxPerm hMaxLe using hmax_ex
  let Λ' : Fin m → Finset ℕ := fun j => A j \ pairSupp (pmMax j)
  refine ⟨Λ', ?_, ?_, ?_⟩
  · intro i
    exact 𝒳.trans                   (hAsub i)
  · intro i
    have hpm_mem := (hMaxPerm i).1
    rcases mem_signedPairs.mp hpm_mem with ⟨h1, h2, hd⟩
    have hsupp_sub : pairSupp (pmMax i) ⊆ A i := 𝒶                   h1 h2
    have hlt := permitted_height_lt (hAsub i) hcard (hAbad i) (hMaxPerm i)
    have hcard_sdiff : (Λ' i).card = (A i).card - pairHeight (pmMax i) := by
      dsimp [Λ']
      rw [𝓚                           hsupp_sub, pairSupp_card hd]
    have hAc := hAcard i
    omega
  · intro X hX Y hY hsumXY
    by_contra hne
    let S := 𝒥.biUnion           Λ'
    have hXS : X ⊆ S := fun x hx => 𝒸.mp              (hX hx)
    have hYS : Y ⊆ S := fun y hy => 𝒸.mp              (hY hy)
    let Pall := X \ Y
    let Mall := Y \ X
    have hPM_disj : Disjoint Pall Mall :=
      𝒪.mpr                    fun x h1 h2 => (𝓅.mp                h1).2 (𝓅.mp                h2).1
    have hPsub : Pall ⊆ S := 𝒳.trans                   hXS
    have hMsub : Mall ⊆ S := 𝒳.trans                   hYS
    have hPM_sum : pairSum (Pall, Mall) = 0 := by
      have hXY_z : (∑ x ∈ X, (x : ℤ)) = ∑ y ∈ Y, (y : ℤ) := by
        rw [← 𝓯           , ← 𝓯           ]
        exact congrArg Nat.cast hsumXY
      have hX_split : (∑ x ∈ X, (x : ℤ)) =
          (∑ x ∈ X \ Y, (x : ℤ)) + (∑ x ∈ X ∩ Y, (x : ℤ)) := by
        rw [← 𝓃                (𝓷                           X Y), 𝓻                       ]
      have hY_split : (∑ y ∈ Y, (y : ℤ)) =
          (∑ y ∈ Y \ X, (y : ℤ)) + (∑ y ∈ X ∩ Y, (y : ℤ)) := by
        rw [𝕍                 X Y, ← 𝓃                (𝓷                           Y X),
          𝓻                       ]
      unfold pairSum
      dsimp [Pall, Mall]
      omega
    have hPM_ne : (Pall ∪ Mall).Nonempty := by
      by_contra hempty
      rw [𝓑                               , 𝔯                    ] at hempty
      have h1 : X ⊆ Y := 𝓭.mp                                hempty.1
      have h2 : Y ⊆ X := 𝓭.mp                                hempty.2
      exact hne (Finset.Subset.antisymm h1 h2)
    let Pi : Fin m → Finset ℕ := fun i => Pall ∩ Λ' i
    let Mi : Fin m → Finset ℕ := fun i => Mall ∩ Λ' i
    have hΛ'_disj : Pairwise fun i k => Disjoint (Λ' i) (Λ' k) := by
      intro i k hik
      exact Disjoint.mono (𝒳.trans                   (hAsub i))
        (𝒳.trans                   (hAsub k)) (hdisj hik)
    have hPall_eq : Pall = 𝒥.biUnion           Pi := by
      ext x
      simp only [Pi, 𝒴                 , 𝒰              , true_and, 𝓢               ]
      constructor
      · intro hx
        rcases 𝒴.mp                  (hPsub hx) with ⟨i, _, hi⟩
        exact ⟨i, hx, hi⟩
      · rintro ⟨_, hx, _⟩; exact hx
    have hMall_eq : Mall = 𝒥.biUnion           Mi := by
      ext x
      simp only [Mi, 𝒴                 , 𝒰              , true_and, 𝓢               ]
      constructor
      · intro hx
        rcases 𝒴.mp                  (hMsub hx) with ⟨i, _, hi⟩
        exact ⟨i, hx, hi⟩
      · rintro ⟨_, hx, _⟩; exact hx
    have hPi_pw : (↑(𝒥           : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint Pi := by
      intro i _ k _ hik
      exact Disjoint.mono 𝒩                         𝒩                         (hΛ'_disj hik)
    have hMi_pw : (↑(𝒥           : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint Mi := by
      intro i _ k _ hik
      exact Disjoint.mono 𝒩                         𝒩                         (hΛ'_disj hik)
    have hsum_all : ∑ i : Fin m, pairSum (Pi i, Mi i) = 0 := by
      have h1 : ∑ x ∈ Pall, (x : ℤ) = ∑ i : Fin m, ∑ x ∈ Pi i, (x : ℤ) := by
        conv_lhs => rw [hPall_eq]
        exact 𝓎                  hPi_pw
      have h2 : ∑ x ∈ Mall, (x : ℤ) = ∑ i : Fin m, ∑ x ∈ Mi i, (x : ℤ) := by
        conv_lhs => rw [hMall_eq]
        exact 𝓎                  hMi_pw
      simp only [pairSum, 𝓦                     ]
      rw [← h1, ← h2]
      exact hPM_sum
    have hex_pos : ∃ i0 : Fin m, 0 < pairHeight (Pi i0, Mi i0) := by
      rcases hPM_ne with ⟨x, hx⟩
      rcases 𝓉.mp                hx with hxp | hxm
      · rcases 𝒴.mp                  (hPsub hxp) with ⟨i0, _, hi0⟩
        refine ⟨i0, ?_⟩
        have : 0 < (Pi i0).card := 𝓱.mpr               ⟨x, 𝓢.mpr                ⟨hxp, hi0⟩⟩
        dsimp [pairHeight]; omega
      · rcases 𝒴.mp                  (hMsub hxm) with ⟨i0, _, hi0⟩
        refine ⟨i0, ?_⟩
        have : 0 < (Mi i0).card := 𝓱.mpr               ⟨x, 𝓢.mpr                ⟨hxm, hi0⟩⟩
        dsimp [pairHeight]; omega
    rcases hex_pos with ⟨i0, hi0_pos⟩
    have huniv_ne : (𝒥           : Finset (Fin m)).Nonempty := ⟨i0, 𝒰               _⟩
    obtain ⟨j, _, hj_max⟩ := 𝓾                       𝒥          
      (fun i : Fin m => pairHeight (Pi i, Mi i) * (Λ i).card) huniv_ne
    have hj_pos : 0 < pairHeight (Pi j, Mi j) := by
      have hle := hj_max i0 (𝒰               i0)
      have hqi0 : 0 < (Λ i0).card := lt_of_lt_of_le (by norm_num) (hcard i0)
      have hprod_pos : 0 < pairHeight (Pi j, Mi j) * (Λ j).card :=
        lt_of_lt_of_le (Nat.mul_pos hi0_pos hqi0) hle
      exact Nat.pos_of_mul_pos_right hprod_pos
    let pm' : Finset ℕ × Finset ℕ := ((pmMax j).1 ∪ Pi j, (pmMax j).2 ∪ Mi j)
    let δk : ∀ k : {k : Fin m // k ≠ j}, (Λ k.1 → ℤ) := fun k x =>
      (if x.1 ∈ Pi k.1 then (1 : ℤ) else 0) - (if x.1 ∈ Mi k.1 then (1 : ℤ) else 0)
    let ρ' : ∀ k : {k : Fin m // k ≠ j}, (Λ k.1 → ℤ) := fun k x => ρMax j k x + δk k x
    have hdisj_pm_Pi : Disjoint (pairSupp (pmMax j)) (Pi j) :=
      Disjoint.mono_right (𝒩                        ) 𝓿                    
    have hdisj_pm_Mi : Disjoint (pairSupp (pmMax j)) (Mi j) :=
      Disjoint.mono_right (𝒩                        ) 𝓿                    
    have hdisj_p1_Pi : Disjoint (pmMax j).1 (Pi j) :=
      Disjoint.mono_left 𝓺                        hdisj_pm_Pi
    have hdisj_p2_Pi : Disjoint (pmMax j).2 (Pi j) :=
      Disjoint.mono_left 𝓋                         hdisj_pm_Pi
    have hdisj_p1_Mi : Disjoint (pmMax j).1 (Mi j) :=
      Disjoint.mono_left 𝓺                        hdisj_pm_Mi
    have hdisj_p2_Mi : Disjoint (pmMax j).2 (Mi j) :=
      Disjoint.mono_left 𝓋                         hdisj_pm_Mi
    have hdisj_Pi_Mi : ∀ i : Fin m, Disjoint (Pi i) (Mi i) := fun i =>
      Disjoint.mono 𝓼                        𝓼                        hPM_disj
    have hpm'_mem : pm' ∈ signedPairs (A j) := by
      rcases mem_signedPairs.mp (hMaxPerm j).1 with ⟨h1, h2, hd⟩
      rw [mem_signedPairs]
      refine ⟨𝒶                   h1 (𝒩.trans                         𝒳                  ),
        𝒶                   h2 (𝒩.trans                         𝒳                  ), ?_⟩
      rw [𝕒                         , 𝓙                          , 𝓙                          ]
      exact ⟨⟨hd, hdisj_p1_Mi⟩, ⟨hdisj_p2_Pi.symm, hdisj_Pi_Mi j⟩⟩
    have hpm'_ht : pairHeight pm' = pairHeight (pmMax j) + pairHeight (Pi j, Mi j) := by
      dsimp [pm', pairHeight]
      rw [𝓇                             hdisj_p1_Pi, 𝓇                             hdisj_p2_Mi]
      omega
    have hδ_natAbs : ∀ k : {k : Fin m // k ≠ j},
        ∑ x : Λ k.1, (δk k x).natAbs = pairHeight (Pi k.1, Mi k.1) := by
      intro k
      have hPi_sub : Pi k.1 ⊆ Λ k.1 :=
        𝒩.trans                         (𝒳.trans                   (hAsub k.1))
      have hMi_sub : Mi k.1 ⊆ Λ k.1 :=
        𝒩.trans                         (𝒳.trans                   (hAsub k.1))
      have hterm : ∀ x : Λ k.1, (δk k x).natAbs =
          (if x.1 ∈ Pi k.1 then 1 else 0) + (if x.1 ∈ Mi k.1 then 1 else 0) := by
        intro x
        by_cases hp : x.1 ∈ Pi k.1
        · have hm : x.1 ∉ Mi k.1 := 𝒪.mp                    (hdisj_Pi_Mi k.1) hp
          simp [δk, hp, hm]
        · by_cases hm : x.1 ∈ Mi k.1
          · simp [δk, hp, hm]
          · simp [δk, hp, hm]
      simp_rw [hterm, 𝒿                     ]
      have hPcard : ∑ x : Λ k.1, (if x.1 ∈ Pi k.1 then 1 else 0) = (Pi k.1).card := by
        rw [𝓗                   (Λ k.1) (fun x => if x ∈ Pi k.1 then 1 else 0),
          ← 𝒷                , 𝒵               , smul_eq_mul, mul_one]
        congr 1; ext x; simp [hPi_sub]
      have hMcard : ∑ x : Λ k.1, (if x.1 ∈ Mi k.1 then 1 else 0) = (Mi k.1).card := by
        rw [𝓗                   (Λ k.1) (fun x => if x ∈ Mi k.1 then 1 else 0),
          ← 𝒷                , 𝒵               , smul_eq_mul, mul_one]
        congr 1; ext x; simp [hMi_sub]
      rw [hPcard, hMcard]
      rfl
    have hδ_sum : ∀ k : {k : Fin m // k ≠ j},
        ∑ x : Λ k.1, δk k x * (x.1 : ℤ) = pairSum (Pi k.1, Mi k.1) := by
      intro k
      have hPi_sub : Pi k.1 ⊆ Λ k.1 :=
        𝒩.trans                         (𝒳.trans                   (hAsub k.1))
      have hMi_sub : Mi k.1 ⊆ Λ k.1 :=
        𝒩.trans                         (𝒳.trans                   (hAsub k.1))
      have hrew : ∑ x : Λ k.1, δk k x * (x.1 : ℤ) =
          (∑ x : Λ k.1, if x.1 ∈ Pi k.1 then (x.1 : ℤ) else 0) -
          (∑ x : Λ k.1, if x.1 ∈ Mi k.1 then (x.1 : ℤ) else 0) := by
        rw [← 𝓦                     ]
        refine 𝒞                rfl fun x _ => by dsimp [δk]; split_ifs <;> ring
      rw [hrew]
      have hP : ∑ x : Λ k.1, (if x.1 ∈ Pi k.1 then (x.1 : ℤ) else 0) = ∑ x ∈ Pi k.1, (x : ℤ) := by
        rw [𝓗                   (Λ k.1) (fun x => if x ∈ Pi k.1 then (x : ℤ) else 0),
          ← 𝒷                ]
        congr 1; ext x; simp [hPi_sub]
      have hM : ∑ x : Λ k.1, (if x.1 ∈ Mi k.1 then (x.1 : ℤ) else 0) = ∑ x ∈ Mi k.1, (x : ℤ) := by
        rw [𝓗                   (Λ k.1) (fun x => if x ∈ Mi k.1 then (x : ℤ) else 0),
          ← 𝒷                ]
        congr 1; ext x; simp [hMi_sub]
      rw [hP, hM]
      rfl
    have hperm' : Permitted Λ A j pm' ρ' := by
      refine ⟨hpm'_mem, ?_, ?_⟩
      · intro k
        have htri : ∑ x : Λ k.1, (ρ' k x).natAbs ≤
            (∑ x : Λ k.1, (ρMax j k x).natAbs) + (∑ x : Λ k.1, (δk k x).natAbs) := by
          rw [← 𝒿                     ]
          exact 𝒲                 fun x _ => Int.natAbs_add_le _ _
        rw [hδ_natAbs k] at htri
        have h1 := (hMaxPerm j).2.1 k
        have h2 := hj_max k.1 (𝒰               k.1)
        calc
          (∑ x : Λ k.1, (ρ' k x).natAbs) * (Λ k.1).card
              ≤ ((∑ x : Λ k.1, (ρMax j k x).natAbs) + pairHeight (Pi k.1, Mi k.1)) * (Λ k.1).card :=
                𝓊                    _ htri
          _ = (∑ x : Λ k.1, (ρMax j k x).natAbs) * (Λ k.1).card +
                pairHeight (Pi k.1, Mi k.1) * (Λ k.1).card := 𝔩           _ _ _
          _ ≤ pairHeight (pmMax j) * (Λ j).card + pairHeight (Pi j, Mi j) * (Λ j).card :=
                Nat.add_le_add h1 h2
          _ = (pairHeight (pmMax j) + pairHeight (Pi j, Mi j)) * (Λ j).card := (𝔩           _ _ _).symm
          _ = pairHeight pm' * (Λ j).card := by rw [hpm'_ht]
      · have hpm'_sum : pairSum pm' = pairSum (pmMax j) + pairSum (Pi j, Mi j) := by
          dsimp [pm', pairSum]
          rw [𝓃                hdisj_p1_Pi, 𝓃                hdisj_p2_Mi]
          ring
        have hρ'_sum : rhoSum Λ j ρ' =
            rhoSum Λ j (ρMax j) + ∑ k : {k : Fin m // k ≠ j}, pairSum (Pi k.1, Mi k.1) := by
          unfold rhoSum
          have h1 : ∀ k : {k : Fin m // k ≠ j},
              ∑ x : Λ k.1, ρ' k x * (x.1 : ℤ) =
                (∑ x : Λ k.1, ρMax j k x * (x.1 : ℤ)) + pairSum (Pi k.1, Mi k.1) := by
            intro k
            rw [← hδ_sum k, ← 𝒿                     ]
            refine 𝒞                rfl fun x _ => by dsimp [ρ']; ring
          rw [← 𝒿                     ]
          exact 𝒞                rfl fun k _ => h1 k
        have hsum_split : pairSum (Pi j, Mi j) +
            ∑ k : {k : Fin m // k ≠ j}, pairSum (Pi k.1, Mi k.1) =
            ∑ i : Fin m, pairSum (Pi i, Mi i) := by
          rw [← 𝔂                    𝒥           (fun i => pairSum (Pi i, Mi i)) (𝒰               j)]
          congr 1
          refine 𝓹              (fun k _ => k.1) ?_ ?_ ?_ ?_
          · intro k _; exact 𝔔.mpr                ⟨k.2, 𝒰               _⟩
          · intro k1 _ k2 _ heq; exact Subtype.ext heq
          · intro i hi; exact ⟨⟨i, (𝔔.mp                hi).1⟩, 𝒰               _, rfl⟩
          · intro _ _; rfl
        rw [hpm'_sum, hρ'_sum]
        have hbase := (hMaxPerm j).2.2
        linarith
    have hle := hMaxLe j pm' ρ' hperm'
    omega

/- ## Section 6: Stage 1 (Dyadic discretization, geometric bucketing, and main theorem) -/

private lemma exists_dyadic_level {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∃ k : ℕ, ((2 : ℝ)⁻¹) ^ k ≤ x ∧ x < 2 * ((2 : ℝ)⁻¹) ^ k := by
  have hex : ∃ k : ℕ, ((2 : ℝ)⁻¹) ^ k ≤ x := by
    have htend : Filter.Tendsto (fun k : ℕ => ((2 : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rcases (htend.eventually (gt_mem_nhds hx0)).exists with ⟨k, hk⟩
    exact ⟨k, le_of_lt hk⟩
  classical
  let k := 𝔫        hex
  have hk : ((2 : ℝ)⁻¹) ^ k ≤ x := 𝔣             hex
  refine ⟨k, hk, ?_⟩
  cases hk_eq : k with
  | zero => simp; linarith
  | succ m =>
    have hmin : ¬ ((2 : ℝ)⁻¹) ^ m ≤ x :=
      𝔥            hex (show m < k by rw [hk_eq]; exact 𝓵                m)
    push Not at hmin
    have hpow : 2 * ((2 : ℝ)⁻¹) ^ (m + 1) = ((2 : ℝ)⁻¹) ^ m := by
      rw [pow_succ]; ring
    linarith

private lemma sum_inv_two_pow_lt_two (n : ℕ) :
    ∑ m ∈ 𝒯            n, ((2 : ℝ)⁻¹) ^ m ≤ 2 := by
  rw [geom_sum_eq (by norm_num)]
  have hpow : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ n := by positivity
  have hrew : (((2 : ℝ)⁻¹) ^ n - 1) / ((2 : ℝ)⁻¹ - 1) = 2 - 2 * ((2 : ℝ)⁻¹) ^ n := by ring
  linarith

private lemma exists_bucket {n : ℕ} (hn : 1 ≤ n) :
    ∃ j : ℕ, RConst ^ j ≤ n ∧ n < RConst ^ (j + 1) := by
  have hex : ∃ j : ℕ, n < RConst ^ (j + 1) := by
    refine ⟨n, ?_⟩
    calc
      n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ RConst ^ n := Nat.pow_le_pow_left (by norm_num) n
      _ ≤ RConst ^ (n + 1) := 𝓁                    (by norm_num) (Nat.le_succ n)
  classical
  let j := 𝔫        hex
  have hj : n < RConst ^ (j + 1) := 𝔣             hex
  refine ⟨j, ?_, hj⟩
  cases hj_eq : j with
  | zero => simpa using hn
  | succ m =>
    have hmin : ¬ n < RConst ^ (m + 1) :=
      𝔥            hex (show m < j by rw [hj_eq]; exact 𝓵                m)
    exact le_of_not_gt hmin

private theorem weighted_extraction_of_prop : OMA.R_Erdos774_erdos_774_R1.H1 := by
  classical
  intro c hc
  refine ⟨c / (160 * (RConst : ℝ)), by positivity, ?_⟩
  intro F hCP w hw
  by_cases hsum0 : ∑ n ∈ F, w n = 0
  · refine ⟨∅, 𝕐                   F, ?_, ?_⟩
    · intro X hX Y hY _
      have hXe : X = ∅ :=
        𝔄.mp                   fun x hx => 𝒸.mp              (hX hx)
      have hYe : Y = ∅ :=
        𝔄.mp                   fun y hy => 𝒸.mp              (hY hy)
      rw [hXe, hYe]
    · simp [hsum0]
  · have hsum_nonneg : 0 ≤ ∑ n ∈ F, w n := 𝔰                 hw
    have hsum_pos : 0 < ∑ n ∈ F, w n := lt_of_le_of_ne hsum_nonneg (Ne.symm hsum0)
    let Fp := F.filter fun n => 0 < w n
    have hFp_sub : Fp ⊆ F := 𝒾                    _ _
    have hFp_sum : ∑ n ∈ Fp, w n = ∑ n ∈ F, w n := by
      refine 𝔏                 hFp_sub ?_
      intro n hn hnot
      have hle : w n ≤ 0 := le_of_not_gt fun hpos => hnot (𝒜.mpr                 ⟨hn, hpos⟩)
      exact le_antisymm hle (hw n hn)
    have hFp_ne : Fp.Nonempty := by
      by_contra hempty
      rw [𝓑                               ] at hempty
      rw [hempty, 𝔓               ] at hFp_sum
      linarith
    obtain ⟨nmax, hnmax, hmax⟩ := 𝓾                       Fp w hFp_ne
    let M : ℝ := w nmax
    have hM_pos : 0 < M := (𝒜.mp                 hnmax).2
    let w' : ℕ → ℝ := fun n => w n / M
    have hw'_bounds : ∀ n ∈ Fp, 0 < w' n ∧ w' n ≤ 1 := by
      intro n hn
      exact ⟨div_pos (𝒜.mp                 hn).2 hM_pos,
        (div_le_one hM_pos).mpr (hmax n hn)⟩
    have hW'_eq : ∑ n ∈ Fp, w' n = (∑ n ∈ F, w n) / M := by
      simp only [w', ← 𝔴             , hFp_sum]
    have hW'_pos : 0 < ∑ n ∈ Fp, w' n := by
      rw [hW'_eq]; exact div_pos hsum_pos hM_pos
    -- Step 1.1: Dyadic discretization of w' on Fp
    let lvl : ℕ → ℕ := fun n =>
      if hn : n ∈ Fp then (exists_dyadic_level (hw'_bounds n hn).1 (hw'_bounds n hn).2).choose
      else 0
    have hlvl : ∀ n ∈ Fp, ((2 : ℝ)⁻¹) ^ (lvl n) ≤ w' n ∧ w' n < 2 * ((2 : ℝ)⁻¹) ^ (lvl n) := by
      intro n hn
      simp only [lvl, dif_pos hn]
      exact (exists_dyadic_level (hw'_bounds n hn).1 (hw'_bounds n hn).2).choose_spec
    let Kmax : ℕ := (Fp.image lvl).max' (hFp_ne.image lvl)
    let A : ℕ → Finset ℕ := fun k => Fp.filter fun n => lvl n = k
    have hA_sub : ∀ k, A k ⊆ Fp := fun k => 𝒾                    _ _
    have hA_disj : Pairwise fun k1 k2 => Disjoint (A k1) (A k2) := by
      intro k1 k2 hne
      rw [𝒪                   ]
      intro n h1 h2
      exact hne ((𝒜.mp                 h1).2.symm.trans (𝒜.mp                 h2).2)
    have hFp_eq_biUnion : Fp = (𝒯            (Kmax + 1)).biUnion A := by
      ext n
      simp only [A, 𝒴                 , 𝒽               , 𝒜                ]
      constructor
      · intro hn
        have hle : lvl n ≤ Kmax := 𝔛              _ _ (𝓥                       lvl hn)
        exact ⟨lvl n, Nat.lt_succ_of_le hle, hn, rfl⟩
      · rintro ⟨_, _, hn, _⟩; exact hn
    have hstep1 : (1 / 2 : ℝ) * (∑ n ∈ Fp, w' n) ≤
        ∑ k ∈ 𝒯            (Kmax + 1), ((2 : ℝ)⁻¹) ^ k * ((A k).card : ℝ) := by
      have hpw : (𝒯            (Kmax + 1) : Set ℕ).PairwiseDisjoint A :=
        fun k1 _ k2 _ hne => hA_disj hne
      have hsum_split : ∑ n ∈ Fp, w' n =
          ∑ k ∈ 𝒯            (Kmax + 1), ∑ n ∈ A k, w' n := by
        conv_lhs => rw [hFp_eq_biUnion]
        exact 𝓎                  hpw
      have hupper : ∑ n ∈ Fp, w' n ≤
          2 * ∑ k ∈ 𝒯            (Kmax + 1), ((2 : ℝ)⁻¹) ^ k * ((A k).card : ℝ) := by
        rw [hsum_split, 𝒦             ]
        refine 𝒲                 fun k _ => ?_
        calc
          ∑ n ∈ A k, w' n ≤ ∑ _n ∈ A k, (2 * ((2 : ℝ)⁻¹) ^ k) := by
            refine 𝒲                 fun n hn => ?_
            rcases 𝒜.mp                 hn with ⟨hnFp, hlk⟩
            rw [← hlk]
            exact le_of_lt (hlvl n hnFp).2
          _ = 2 * (((2 : ℝ)⁻¹) ^ k * ((A k).card : ℝ)) := by
            rw [𝒵               , nsmul_eq_mul]; ring
      linarith
    -- Step 1.2: Apply (CP) to each A k
    have hB_ex : ∀ k : ℕ, ∃ B ⊆ A k, ((B.card : ℝ) ≥ c * (A k).card) ∧
        Set.IsDissociated (↑B : Set ℕ) :=
      fun k => hCP (A k) ((hA_sub k).trans hFp_sub)
    choose B hB_sub hB_card hB_diss using hB_ex
    have hB_disj : Pairwise fun k1 k2 => Disjoint (B k1) (B k2) :=
      fun k1 k2 hne => Disjoint.mono (hB_sub k1) (hB_sub k2) (hA_disj hne)
    have hB_w' : ∀ k, ∀ n ∈ B k, ((2 : ℝ)⁻¹) ^ k ≤ w' n := by
      intro k n hn
      have hnA := 𝒜.mp                 (hB_sub k hn)
      rw [← hnA.2]
      exact (hlvl n hnA.1).1
    have hstep2 : (c / 2) * (∑ n ∈ Fp, w' n) ≤
        ∑ k ∈ 𝒯            (Kmax + 1), ((2 : ℝ)⁻¹) ^ k * ((B k).card : ℝ) := by
      calc
        (c / 2) * (∑ n ∈ Fp, w' n) = c * ((1 / 2 : ℝ) * (∑ n ∈ Fp, w' n)) := by ring
        _ ≤ c * ∑ k ∈ 𝒯            (Kmax + 1), ((2 : ℝ)⁻¹) ^ k * ((A k).card : ℝ) :=
              mul_le_mul_of_nonneg_left hstep1 hc.le
        _ = ∑ k ∈ 𝒯            (Kmax + 1), ((2 : ℝ)⁻¹) ^ k * (c * ((A k).card : ℝ)) := by
              rw [𝒦             ]
              refine 𝒞                rfl fun k _ => by ring
        _ ≤ ∑ k ∈ 𝒯            (Kmax + 1), ((2 : ℝ)⁻¹) ^ k * ((B k).card : ℝ) := by
              refine 𝒲                 fun k _ =>
                mul_le_mul_of_nonneg_left (hB_card k) (by positivity)
    -- Step 1.3: Bucket nonempty B k by RConst^j ≤ (B k).card < RConst^(j + 1)
    let Kpos := (𝒯            (Kmax + 1)).filter fun k => 1 ≤ (B k).card
    have hKpos_sum : ∑ k ∈ Kpos, ((2 : ℝ)⁻¹) ^ k * ((B k).card : ℝ) =
        ∑ k ∈ 𝒯            (Kmax + 1), ((2 : ℝ)⁻¹) ^ k * ((B k).card : ℝ) := by
      refine 𝔏                 (𝒾                    _ _) ?_
      intro k hk hnot
      have h0 : (B k).card = 0 := by
        by_contra hne
        exact hnot (𝒜.mpr                 ⟨hk, 𝓐                  hne⟩)
      simp [h0]
    have hKpos_ne : Kpos.Nonempty := by
      by_contra hempty
      rw [𝓑                               ] at hempty
      rw [hempty, 𝔓               ] at hKpos_sum
      have hpos : 0 < (c / 2) * (∑ n ∈ Fp, w' n) := mul_pos (by positivity) hW'_pos
      linarith
    let buck : ℕ → ℕ := fun k =>
      if hk : k ∈ Kpos then (exists_bucket (𝒜.mp                 hk).2).choose else 0
    have hbuck : ∀ k ∈ Kpos, RConst ^ (buck k) ≤ (B k).card ∧ (B k).card < RConst ^ (buck k + 1) := by
      intro k hk
      simp only [buck, dif_pos hk]
      exact (exists_bucket (𝒜.mp                 hk).2).choose_spec
    let Jact : Finset ℕ := Kpos.image buck
    let K_buck : ℕ → Finset ℕ := fun j => Kpos.filter fun k => buck k = j
    have hK_buck_ne : ∀ j ∈ Jact, (K_buck j).Nonempty := by
      intro j hj
      rcases 𝓀.mp                hj with ⟨k, hk, rfl⟩
      exact ⟨k, 𝒜.mpr                 ⟨hk, rfl⟩⟩
    let kmin : ℕ → ℕ := fun j =>
      if hj : j ∈ Jact then (K_buck j).min' (hK_buck_ne j hj) else 0
    have hkmin_mem : ∀ j ∈ Jact, kmin j ∈ K_buck j := by
      intro j hj
      simp only [kmin, dif_pos hj]
      exact 𝕀               _ _
    have hkmin_le : ∀ j ∈ Jact, ∀ k ∈ K_buck j, kmin j ≤ k := by
      intro j hj k hk
      simp only [kmin, dif_pos hj]
      exact 𝕁              _ k hk
    have hkmin_inj : 𝓴         kmin Jact := by
      intro j1 hj1 j2 hj2 heq
      have h1 := (𝒜.mp                 (hkmin_mem j1 hj1)).2
      have h2 := (𝒜.mp                 (hkmin_mem j2 hj2)).2
      rw [← h1, ← h2, heq]
    have hKpos_part : Kpos = Jact.biUnion K_buck := by
      ext k
      simp only [K_buck, Jact, 𝒴                 , 𝓀               , 𝒜                ]
      constructor
      · intro hk; exact ⟨buck k, ⟨k, hk, rfl⟩, hk, rfl⟩
      · rintro ⟨_, _, hk, _⟩; exact hk
    have hstep3 : (c / (4 * (RConst : ℝ))) * (∑ n ∈ Fp, w' n) ≤
        ∑ j ∈ Jact, ((2 : ℝ)⁻¹) ^ (kmin j) * ((B (kmin j)).card : ℝ) := by
      have hpw : (Jact : Set ℕ).PairwiseDisjoint K_buck := by
        intro j1 _ j2 _ hne
        rw [𝓰             , 𝒪                   ]
        intro k h1 h2
        exact hne ((𝒜.mp                 h1).2.symm.trans (𝒜.mp                 h2).2)
      have hbuck_bound : ∀ j ∈ Jact,
          ∑ k ∈ K_buck j, ((2 : ℝ)⁻¹) ^ k * ((B k).card : ℝ) ≤
            (2 * (RConst : ℝ)) * (((2 : ℝ)⁻¹) ^ (kmin j) * ((B (kmin j)).card : ℝ)) := by
        intro j hj
        have hkm_Kpos : kmin j ∈ Kpos := (𝒜.mp                 (hkmin_mem j hj)).1
        have hkm_buck : buck (kmin j) = j := (𝒜.mp                 (hkmin_mem j hj)).2
        have hkm_low : RConst ^ j ≤ (B (kmin j)).card := by
          simpa [hkm_buck] using (hbuck (kmin j) hkm_Kpos).1
        have hterm_le : ∀ k ∈ K_buck j,
            ((2 : ℝ)⁻¹) ^ k * ((B k).card : ℝ) ≤
              ((RConst : ℝ) * (((2 : ℝ)⁻¹) ^ (kmin j) * ((B (kmin j)).card : ℝ))) *
                ((2 : ℝ)⁻¹) ^ (k - kmin j) := by
          intro k hk
          have hk_Kpos : k ∈ Kpos := (𝒜.mp                 hk).1
          have hk_buck : buck k = j := (𝒜.mp                 hk).2
          have hk_hi : (B k).card < RConst ^ (j + 1) := by
            simpa [hk_buck] using (hbuck k hk_Kpos).2
          have hcard_le : ((B k).card : ℝ) ≤ (RConst : ℝ) * ((B (kmin j)).card : ℝ) := by
            have : (B k).card ≤ RConst * (B (kmin j)).card := by
              have h1 : (B k).card ≤ RConst ^ (j + 1) := le_of_lt hk_hi
              rw [pow_succ'] at h1
              exact h1.trans (𝓬                   RConst hkm_low)
            exact_mod_cast this
          have hkle : kmin j ≤ k := hkmin_le j hj k hk
          have hpow_split : ((2 : ℝ)⁻¹) ^ k = ((2 : ℝ)⁻¹) ^ (kmin j) * ((2 : ℝ)⁻¹) ^ (k - kmin j) := by
            rw [← pow_add, 𝔙                 hkle]
          rw [hpow_split]
          have hmul := mul_le_mul_of_nonneg_left hcard_le
            (show (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (kmin j) * ((2 : ℝ)⁻¹) ^ (k - kmin j) by positivity)
          linarith
        have hsum_geo : ∑ k ∈ K_buck j, ((2 : ℝ)⁻¹) ^ (k - kmin j) ≤ 2 := by
          let shift : ℕ → ℕ := fun k => k - kmin j
          have hinj : 𝓴         shift (K_buck j) := by
            intro k1 hk1 k2 hk2 heq
            have h1 := hkmin_le j hj k1 hk1
            have h2 := hkmin_le j hj k2 hk2
            dsimp [shift] at heq; omega
          have hsub : (K_buck j).image shift ⊆ 𝒯            (Kmax + 1) := by
            intro r hr
            rcases 𝓀.mp                hr with ⟨k, hk, rfl⟩
            have hk_lt : k < Kmax + 1 :=
              𝒽.mp                (𝒜.mp                 (𝒜.mp                 hk).1).1
            rw [𝒽               ]; dsimp [shift]; omega
          calc
            ∑ k ∈ K_buck j, ((2 : ℝ)⁻¹) ^ (k - kmin j)
                = ∑ r ∈ (K_buck j).image shift, ((2 : ℝ)⁻¹) ^ r := (𝓠                hinj).symm
            _ ≤ ∑ r ∈ 𝒯            (Kmax + 1), ((2 : ℝ)⁻¹) ^ r :=
                  𝒻                                     hsub (fun _ _ _ => by positivity)
            _ ≤ 2 := sum_inv_two_pow_lt_two (Kmax + 1)
        calc
          ∑ k ∈ K_buck j, ((2 : ℝ)⁻¹) ^ k * ((B k).card : ℝ)
              ≤ ∑ k ∈ K_buck j,
                  ((RConst : ℝ) * (((2 : ℝ)⁻¹) ^ (kmin j) * ((B (kmin j)).card : ℝ))) *
                    ((2 : ℝ)⁻¹) ^ (k - kmin j) := 𝒲                 hterm_le
          _ = ((RConst : ℝ) * (((2 : ℝ)⁻¹) ^ (kmin j) * ((B (kmin j)).card : ℝ))) *
                ∑ k ∈ K_buck j, ((2 : ℝ)⁻¹) ^ (k - kmin j) := by rw [← 𝒦             ]
          _ ≤ ((RConst : ℝ) * (((2 : ℝ)⁻¹) ^ (kmin j) * ((B (kmin j)).card : ℝ))) * 2 :=
                mul_le_mul_of_nonneg_left hsum_geo
                  (mul_nonneg (𝓏               _)
                    (mul_nonneg (pow_nonneg (by norm_num) _) (𝓏               _)))
          _ = (2 * (RConst : ℝ)) * (((2 : ℝ)⁻¹) ^ (kmin j) * ((B (kmin j)).card : ℝ)) := by ring
      have htot : ∑ k ∈ Kpos, ((2 : ℝ)⁻¹) ^ k * ((B k).card : ℝ) ≤
          (2 * (RConst : ℝ)) *
            ∑ j ∈ Jact, ((2 : ℝ)⁻¹) ^ (kmin j) * ((B (kmin j)).card : ℝ) := by
        conv_lhs => rw [hKpos_part]
        rw [𝓎                  hpw, 𝒦             ]
        exact 𝒲                 hbuck_bound
      rw [hKpos_sum] at htot
      have hRpos : (0 : ℝ) < 2 * (RConst : ℝ) := by positivity
      have hcomb := hstep2.trans htot
      have : (c / (4 * (RConst : ℝ))) * (∑ n ∈ Fp, w' n) =
          ((c / 2) * (∑ n ∈ Fp, w' n)) / (2 * (RConst : ℝ)) := by ring
      rw [this, div_le_iff₀ hRpos]
      linarith
    -- Step 1.4: Keep heavier parity (even or odd j)
    let term : ℕ → ℝ := fun j => ((2 : ℝ)⁻¹) ^ (kmin j) * ((B (kmin j)).card : ℝ)
    have hstep3' : (c / (4 * (RConst : ℝ))) * (∑ n ∈ Fp, w' n) ≤ ∑ j ∈ Jact, term j := hstep3
    let Jeven := Jact.filter Even
    let Jodd := Jact.filter (fun j => ¬ Even j)
    have hpar_split : ∑ j ∈ Jact, term j = (∑ j ∈ Jeven, term j) + (∑ j ∈ Jodd, term j) :=
      (𝓫                                    Jact Even term).symm
    have hhalf_ex : ∃ Jhalf ⊆ Jact,
        (∀ j1 ∈ Jhalf, ∀ j2 ∈ Jhalf, j1 < j2 → j1 + 2 ≤ j2) ∧
        (c / (8 * (RConst : ℝ))) * (∑ n ∈ Fp, w' n) ≤ ∑ j ∈ Jhalf, term j := by
      by_cases hcmp : ∑ j ∈ Jodd, term j ≤ ∑ j ∈ Jeven, term j
      · refine ⟨Jeven, 𝒾                    _ _, ?_, ?_⟩
        · intro j1 h1 j2 h2 hlt
          rcases (𝒜.mp                 h1).2 with ⟨a, ha⟩
          rcases (𝒜.mp                 h2).2 with ⟨b, hb⟩
          omega
        · linarith
      · refine ⟨Jodd, 𝒾                    _ _, ?_, ?_⟩
        · intro j1 h1 j2 h2 hlt
          have h1o : j1 % 2 = 1 := 𝔨.mp           (𝔎.mp                    (𝒜.mp                 h1).2)
          have h2o : j2 % 2 = 1 := 𝔨.mp           (𝔎.mp                    (𝒜.mp                 h2).2)
          omega
        · linarith
    rcases hhalf_ex with ⟨Jhalf, hJhalf_sub, hJhalf_gap, hstep4⟩
    -- Step 1.5: Handle j = 0 separately so all remaining blocks have card ≥ RConst
    let Jbig := Jhalf.erase 0
    have hsplit0 : ∑ j ∈ Jhalf, term j =
        (if 0 ∈ Jhalf then term 0 else 0) + ∑ j ∈ Jbig, term j := by
      by_cases h0 : 0 ∈ Jhalf
      · rw [if_pos h0, ← 𝔂                    Jhalf term h0]
      · dsimp only [Jbig]
        rw [if_neg h0, zero_add, 𝕏                         h0]
    by_cases h0heavy : 0 ∈ Jhalf ∧ (c / (16 * (RConst : ℝ))) * (∑ n ∈ Fp, w' n) ≤ term 0
    · -- Single dissociated block B (kmin 0) already suffices!
      refine ⟨B (kmin 0), (hB_sub _).trans ((hA_sub _).trans hFp_sub), hB_diss _, ?_⟩
      have hsum_w' : term 0 ≤ ∑ n ∈ B (kmin 0), w' n := by
        dsimp [term]
        calc
          ((2 : ℝ)⁻¹) ^ (kmin 0) * ((B (kmin 0)).card : ℝ)
              = ∑ _n ∈ B (kmin 0), ((2 : ℝ)⁻¹) ^ (kmin 0) := by
                rw [𝒵               , nsmul_eq_mul, mul_comm]
          _ ≤ ∑ n ∈ B (kmin 0), w' n := 𝒲                 (hB_w' (kmin 0))
      have hscale : ∑ n ∈ B (kmin 0), w n = M * ∑ n ∈ B (kmin 0), w' n := by
        rw [𝒦             ]
        refine 𝒞                rfl fun n _ => by dsimp [w']; field_simp
      have h1 : (c / (160 * (RConst : ℝ))) * (∑ n ∈ Fp, w' n) ≤ ∑ n ∈ B (kmin 0), w' n := by
        have hpos1 : 0 ≤ c / (RConst : ℝ) * (∑ n ∈ Fp, w' n) := by positivity
        nlinarith [h0heavy.2, hsum_w']
      rw [hscale, ← hFp_sum]
      have hW_eq : ∑ n ∈ Fp, w n = M * ∑ n ∈ Fp, w' n := by
        rw [𝒦             ]
        refine 𝒞                rfl fun n _ => by dsimp [w']; field_simp
      rw [hW_eq]
      nlinarith
    · -- Remaining blocks Jbig carry ≥ (c / (16 * RConst)) * ∑ w' and all have j ≥ 1
      have hJbig_sum : (c / (16 * (RConst : ℝ))) * (∑ n ∈ Fp, w' n) ≤ ∑ j ∈ Jbig, term j := by
        by_cases h0 : 0 ∈ Jhalf
        · have hnot : term 0 < (c / (16 * (RConst : ℝ))) * (∑ n ∈ Fp, w' n) := by
            by_contra hge
            exact h0heavy ⟨h0, le_of_not_gt hge⟩
          rw [hsplit0, if_pos h0] at hstep4
          linarith
        · rw [hsplit0, if_neg h0, zero_add] at hstep4
          have hnn : 0 ≤ (c / (16 * (RConst : ℝ))) * (∑ n ∈ Fp, w' n) := by positivity
          linarith
      -- Enumerate Jbig in strictly increasing order via orderEmbOfFin
      let m := Jbig.card
      let emb : Fin m ↪o ℕ := Jbig.orderEmbOfFin rfl
      let Λ : Fin m → Finset ℕ := fun i => B (kmin (emb i))
      have hemb_mem_Jbig : ∀ i : Fin m, emb i ∈ Jbig := fun i =>
        𝔹                        Jbig rfl i
      have hemb_mem_Jact : ∀ i : Fin m, emb i ∈ Jact := fun i =>
        hJhalf_sub (𝓣                       (hemb_mem_Jbig i))
      have hemb_pos : ∀ i : Fin m, 1 ≤ emb i := fun i =>
        𝓐                  (𝔾                      (hemb_mem_Jbig i))
      have hΛ_disj : Pairwise fun i k => Disjoint (Λ i) (Λ k) := by
        intro i k hik
        refine hB_disj fun heq => hik ?_
        exact emb.injective (hkmin_inj (hemb_mem_Jact i) (hemb_mem_Jact k) heq)
      have hΛ_diss : ∀ i : Fin m, Set.IsDissociated (↑(Λ i) : Set ℕ) :=
        fun i => hB_diss (kmin (emb i))
      have hΛ_card : ∀ i : Fin m, RConst ≤ (Λ i).card := by
        intro i
        have hmem := hkmin_mem (emb i) (hemb_mem_Jact i)
        have hlow : RConst ^ (emb i) ≤ (Λ i).card := by
          have := (hbuck (kmin (emb i)) (𝒜.mp                 hmem).1).1
          rwa [(𝒜.mp                 hmem).2] at this
        exact le_trans (by simpa using 𝓁                    (show 1 ≤ RConst by norm_num) (hemb_pos i)) hlow
      have hΛ_step : ∀ i : Fin m, ∀ hi : i.val + 1 < m,
          RConst * (Λ i).card ≤ (Λ ⟨i.val + 1, hi⟩).card := by
        intro i hi
        let i' : Fin m := ⟨i.val + 1, hi⟩
        have hlt : emb i < emb i' := emb.strictMono (show i < i' from 𝓵                i.val)
        have hgap : emb i + 2 ≤ emb i' :=
          hJhalf_gap (emb i) (𝓣                       (hemb_mem_Jbig i))
            (emb i') (𝓣                       (hemb_mem_Jbig i')) hlt
        have hmem1 := hkmin_mem (emb i) (hemb_mem_Jact i)
        have hmem2 := hkmin_mem (emb i') (hemb_mem_Jact i')
        have hhi1 : (Λ i).card < RConst ^ (emb i + 1) := by
          have := (hbuck (kmin (emb i)) (𝒜.mp                 hmem1).1).2
          rwa [(𝒜.mp                 hmem1).2] at this
        have hlow2 : RConst ^ (emb i') ≤ (Λ i').card := by
          have := (hbuck (kmin (emb i')) (𝒜.mp                 hmem2).1).1
          rwa [(𝒜.mp                 hmem2).2] at this
        calc
          RConst * (Λ i).card ≤ RConst * RConst ^ (emb i + 1) :=
            𝓬                   RConst (le_of_lt hhi1)
          _ = RConst ^ (emb i + 2) := by rw [← pow_succ']
          _ ≤ RConst ^ (emb i') := 𝓁                    (by norm_num) hgap
          _ ≤ (Λ i').card := hlow2
      have hΛ_ratio : ∀ i k : Fin m, i < k →
          RConst ^ (k.val - i.val) * (Λ i).card ≤ (Λ k).card := by
        intro i k hik
        have aux : ∀ d : ℕ, ∀ h : i.val + d < m,
            RConst ^ d * (Λ i).card ≤ (Λ ⟨i.val + d, h⟩).card := by
          intro d
          induction d with
          | zero => intro _; simp
          | succ d ih =>
            intro h
            have hd : i.val + d < m := by omega
            calc
              RConst ^ (d + 1) * (Λ i).card
                  = RConst * (RConst ^ d * (Λ i).card) := by rw [pow_succ', mul_assoc]
              _ ≤ RConst * (Λ ⟨i.val + d, hd⟩).card := 𝓬                   RConst (ih hd)
              _ ≤ (Λ ⟨i.val + d + 1, h⟩).card := hΛ_step ⟨i.val + d, hd⟩ h
        have hidx : i.val + (k.val - i.val) = k.val := 𝔙                 (le_of_lt hik)
        have h := aux (k.val - i.val) (by omega)
        have hfin : (⟨i.val + (k.val - i.val), by omega⟩ : Fin m) = k := Fin.ext hidx
        rwa [hfin] at h
      -- Apply Bourgain's Lemma 2!
      obtain ⟨Λ', hΛ'_sub, hΛ'_card, hΛ'_diss⟩ :=
        bourgain_lemma2 Λ hΛ_disj hΛ_diss hΛ_card hΛ_ratio
      let S := 𝒥.biUnion           Λ'
      refine ⟨S, ?_, hΛ'_diss, ?_⟩
      · intro x hx
        rcases 𝒴.mp                  hx with ⟨i, _, hxi⟩
        exact hFp_sub (hA_sub _ (hB_sub _ (hΛ'_sub i hxi)))
      · have hpw' : (↑(𝒥           : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint Λ' := by
          intro i _ k _ hik
          exact Disjoint.mono (hΛ'_sub i) (hΛ'_sub k) (hΛ_disj hik)
        have hS_w' : ∑ n ∈ S, w' n = ∑ i : Fin m, ∑ n ∈ Λ' i, w' n :=
          𝓎                  hpw'
        have hS_lower : (1 / 10 : ℝ) * ∑ j ∈ Jbig, term j ≤ ∑ n ∈ S, w' n := by
          have hsum_emb : ∑ j ∈ Jbig, term j = ∑ i : Fin m, term (emb i) := by
            symm
            refine 𝓹              (fun i _ => emb i) ?_ ?_ ?_ ?_
            · intro i _; exact hemb_mem_Jbig i
            · intro i1 _ i2 _ heq; exact emb.injective heq
            · intro j hj
              have hrange : 𝔪         emb = (Jbig : Set ℕ) :=
                𝔶                          Jbig rfl
              have hj' : j ∈ 𝔪         emb := hrange.symm ▸ 𝒸.mpr              hj
              rcases hj' with ⟨i, rfl⟩
              exact ⟨i, 𝒰               _, rfl⟩
            · intro _ _; rfl
          rw [hsum_emb, hS_w', 𝒦             ]
          refine 𝒲                 fun i _ => ?_
          have hcard_r : (1 / 10 : ℝ) * ((Λ i).card : ℝ) ≤ ((Λ' i).card : ℝ) := by
            have h := hΛ'_card i
            have hr : ((Λ i).card : ℝ) ≤ 10 * ((Λ' i).card : ℝ) := by exact_mod_cast h
            linarith
          calc
            (1 / 10 : ℝ) * term (emb i)
                = ((2 : ℝ)⁻¹) ^ (kmin (emb i)) * ((1 / 10 : ℝ) * ((Λ i).card : ℝ)) := by
                  dsimp [term, Λ]; ring
            _ ≤ ((2 : ℝ)⁻¹) ^ (kmin (emb i)) * ((Λ' i).card : ℝ) :=
                  mul_le_mul_of_nonneg_left hcard_r (by positivity)
            _ = ∑ _n ∈ Λ' i, ((2 : ℝ)⁻¹) ^ (kmin (emb i)) := by
                  rw [𝒵               , nsmul_eq_mul, mul_comm]
            _ ≤ ∑ n ∈ Λ' i, w' n := by
                  refine 𝒲                 fun n hn => hB_w' (kmin (emb i)) n (hΛ'_sub i hn)
        have hS_w : ∑ n ∈ S, w n = M * ∑ n ∈ S, w' n := by
          rw [𝒦             ]
          refine 𝒞                rfl fun n _ => by dsimp [w']; field_simp
        have hF_w : ∑ n ∈ F, w n = M * ∑ n ∈ Fp, w' n := by
          rw [← hFp_sum, 𝒦             ]
          refine 𝒞                rfl fun n _ => by dsimp [w']; field_simp
        rw [hS_w, hF_w]
        nlinarith

end Erdos774H1

theorem OMA.solution : OMA.R_Erdos774_erdos_774_R1.H1 :=
  Erdos774H1.weighted_extraction_of_prop
