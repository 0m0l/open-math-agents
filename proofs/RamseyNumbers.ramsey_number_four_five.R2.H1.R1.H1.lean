import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1
open Bool renaming and_eq_true → 𝒞,noConfusion → 𝒯,not_eq_true' → 𝓆,not_eq_false → 𝓇,or_eq_false_iff → 𝓓,not_eq_true → 𝓠,or_eq_true → 𝓧,false_or → 𝓱,and_true → 𝓲,true_bne → 𝔑,or_eq_true_iff → 𝔒,false_ne_true → 𝔓,false_and → 𝔔,bne_true → 𝔖
open Finite renaming injective_iff_bijective → 𝒳
open Finset renaming mem_filter → 𝒜,univ → 𝒢,mem_univ → 𝒩,mem_image → 𝒬,card_image_of_injective → 𝒱,exists_subset_card_eq → 𝒴,card_insert_of_notMem → 𝒵,mem_map → 𝒷,card_le_card → 𝒻,disjoint_left → 𝒾,mem_union → 𝓀,card_bij → 𝓂,mem_insert → 𝓅,coe_insert → 𝓊,mem_union_left → 𝓋,mem_sdiff → 𝓍,card_univ → 𝓎,sum_add_distrib → 𝓏,mem_union_right → 𝓐,card_union_le → 𝓒,mem_erase → 𝓘,card_union_of_disjoint → 𝓛,card_map → 𝓜,sum_const → 𝓮,card_pos → 𝓯,sum_bij → 𝓰,sum_union → 𝓻,sum_insert → 𝓼,sum_congr → 𝓽,sum_comm → 𝓾,sdiff_subset → 𝓿,mem_singleton → 𝔀,mem_insert_of_mem → 𝔁,erase_subset → 𝔂,eq_of_subset_of_card_le → 𝔃,card_singleton → 𝔄,card_sdiff_add_card_eq_card → 𝔅,card_nsmul_le_sum → 𝔇,card_filter → 𝔈,card_erase_of_mem → 𝔉
open Fintype renaming equivFinOfCardEq → 𝒹,card_fin → 𝒿,card → 𝓁,card_coe → 𝓖,sum_equiv → 𝓶,card_pos_iff → 𝓷
open Function renaming Injective → 𝒪
open Function.Embedding renaming subtype → 𝒸
open List renaming all_eq_true → 𝒽,mem_toFinset → 𝓗,mem_filter → 𝓦,toFinset_card_of_nodup → 𝔊,mem_cons_self → 𝔍,mem_cons_of_mem → 𝔎,length_pos_of_mem → 𝔏,foldl → 𝔐
open Nat renaming or_lt_two_pow → 𝒥,testBit_and → 𝒦,min_le_left → 𝒰,testBit_lt_two_pow → 𝒲,testBit_or → 𝒶,ne_of_lt → 𝓃,eq_of_testBit_eq → 𝓈,testBit_xor → 𝓉,lt_of_lt_of_le → 𝓌,testBit_shiftRight → 𝓑,pow_lt_pow_right → 𝓔,lt_trans → 𝓙,succ_le_of_lt → 𝓚,shiftLeft_eq → 𝓢,max_eq_right → 𝓣,zero_le → 𝓥,min_eq_left → 𝓨,max_lt → 𝓩,testBit_mod_two_pow → 𝓪,min_comm → 𝓫,max_comm → 𝓬,shiftRight_zero → 𝓭,zero_add → 𝓳,mod_lt → 𝓴


-- Step RamseyNumbers.ramsey_number_four_five.R2.H1.R1.H1: hypothesis H1 of reduction RamseyNumbers.ramsey_number_four_five.R2.H1.R1
-- Credit: @illya-naumov

/-!
# Minimum edge count of Ramsey (4, 4)-graphs of order 14

Proves that every `(4, 4)`-free simple graph `G` on `14` vertices has at least `41` edges.
Assuming at most `40` edges, `G` has a vertex `v0` of degree `5`. Its `5`-vertex
neighborhood `A` is `(3, 4)`-free and its `8`-vertex non-neighborhood `H` has a `(3, 4)`-free
complement `F`. We classify `A` into `9` templates and `F` into `3` templates, then rule
out all `27` pairs of cross-neighborhood configurations using symmetry breaking and a
kernel-verified forward-checking search.
-/

namespace OMA.R44Fourteen

open SimpleGraph Finset

section Structural

private lemma cliqueFree_of_comap {U W : Type*} [DecidableEq U] {G : SimpleGraph U} {H : SimpleGraph W}
    (f : W → U) (hf : 𝒪                  f) (hadj : ∀ i j, H.Adj i j → G.Adj (f i) (f j))
    {k : ℕ} (hG : G.CliqueFree k) : H.CliqueFree k := by
  intro t ht
  refine hG (t.image f) ⟨?_, by rw [𝒱                              t hf, ht.card_eq]⟩
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := 𝒬.mp                hx
  obtain ⟨j, hj, rfl⟩ := 𝒬.mp                hy
  exact hadj i j (ht.isClique hi hj fun h => hxy (congrArg f h))

private lemma isNClique_of_fn {V : Type*} [DecidableEq V] (G : SimpleGraph V) {n : ℕ} (f : Fin n → V)
    (hinj : 𝒪                  f) (hadj : ∀ i j : Fin n, i ≠ j → G.Adj (f i) (f j)) :
    G.IsNClique n (𝒢.image           f) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := 𝒬.mp                hx
    obtain ⟨j, _, rfl⟩ := 𝒬.mp                hy
    exact hadj i j fun h => hxy (congrArg f h)
  · rw [𝒱                              𝒢           hinj, 𝓎               , 𝒿               ]

private lemma isNClique_3_tuple {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {v0 v1 v2 : V}
    (a01 : G.Adj v0 v1) (a02 : G.Adj v0 v2) (a12 : G.Adj v1 v2) :
    ¬ G.CliqueFree 3 := by
  intro hcf
  have h01 := G.ne_of_adj a01; have h02 := G.ne_of_adj a02; have h12 := G.ne_of_adj a12
  let f : Fin 3 → V := fun i => match i.val with | 0 => v0 | 1 => v1 | _ => v2
  have hinj : 𝒪                  f := by
    intro i j hij
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;> dsimp [f] at hij <;>
      first | rfl | exact absurd hij h01 | exact absurd hij.symm h01 |
        exact absurd hij h02 | exact absurd hij.symm h02 |
        exact absurd hij h12 | exact absurd hij.symm h12
  refine hcf _ (isNClique_of_fn G f hinj ?_)
  intro i j hij
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;> dsimp [f] <;>
    first | exact absurd rfl hij | exact a01 | exact a01.symm |
      exact a02 | exact a02.symm | exact a12 | exact a12.symm

private lemma isNClique_4_tuple {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {v0 v1 v2 v3 : V}
    (a01 : G.Adj v0 v1) (a02 : G.Adj v0 v2) (a03 : G.Adj v0 v3)
    (a12 : G.Adj v1 v2) (a13 : G.Adj v1 v3) (a23 : G.Adj v2 v3) :
    ¬ G.CliqueFree 4 := by
  intro hcf
  have h01 := G.ne_of_adj a01; have h02 := G.ne_of_adj a02; have h03 := G.ne_of_adj a03
  have h12 := G.ne_of_adj a12; have h13 := G.ne_of_adj a13; have h23 := G.ne_of_adj a23
  let f : Fin 4 → V := fun i => match i.val with | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3
  have hinj : 𝒪                  f := by
    intro i j hij
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;> dsimp [f] at hij <;>
      first | rfl | exact absurd hij h01 | exact absurd hij.symm h01 |
        exact absurd hij h02 | exact absurd hij.symm h02 |
        exact absurd hij h03 | exact absurd hij.symm h03 |
        exact absurd hij h12 | exact absurd hij.symm h12 |
        exact absurd hij h13 | exact absurd hij.symm h13 |
        exact absurd hij h23 | exact absurd hij.symm h23
  refine hcf _ (isNClique_of_fn G f hinj ?_)
  intro i j hij
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;> dsimp [f] <;>
    first | exact absurd rfl hij | exact a01 | exact a01.symm |
      exact a02 | exact a02.symm | exact a03 | exact a03.symm |
      exact a12 | exact a12.symm | exact a13 | exact a13.symm |
      exact a23 | exact a23.symm

private lemma ramsey_3_3_le_6 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hW : 𝓁            W = 6) (h3 : H.CliqueFree 3) (hc3 : Hᶜ.CliqueFree 3) : False := by
  have hpos : 0 < 𝓁            W := by omega
  obtain ⟨v⟩ := 𝓷.mp                    hpos
  have hcompl := H.degree_compl v
  rw [hW] at hcompl
  by_cases h1 : 3 ≤ H.degree v
  · obtain ⟨t, htSub, htCard⟩ := 𝒴                            (s := H.neighborFinset v)
      (by rw [H.card_neighborFinset_eq_degree]; exact h1 : 3 ≤ (H.neighborFinset v).card)
    refine hc3 t ⟨?_, htCard⟩
    intro a ha b hb hab
    refine (H.compl_adj a b).mpr ⟨hab, fun hadj => ?_⟩
    have haN : H.Adj v a := (H.mem_neighborFinset v a).mp (htSub ha)
    have hbN : H.Adj v b := (H.mem_neighborFinset v b).mp (htSub hb)
    have hinj : 𝒪                  ![v, a, b] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [H.ne_of_adj haN, H.ne_of_adj hbN,
        (H.ne_of_adj haN).symm, (H.ne_of_adj hbN).symm, hab.symm]
    refine h3 _ (isNClique_of_fn H ![v, a, b] hinj ?_)
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [H.adj_comm]
  · have h2 : 3 ≤ Hᶜ.degree v := by omega
    obtain ⟨t, htSub, htCard⟩ := 𝒴                            (s := Hᶜ.neighborFinset v)
      (by rw [Hᶜ.card_neighborFinset_eq_degree]; exact h2 : 3 ≤ (Hᶜ.neighborFinset v).card)
    refine h3 t ⟨?_, htCard⟩
    intro a ha b hb hab
    by_contra hadj
    have haN : Hᶜ.Adj v a := (Hᶜ.mem_neighborFinset v a).mp (htSub ha)
    have hbN : Hᶜ.Adj v b := (Hᶜ.mem_neighborFinset v b).mp (htSub hb)
    have hinj : 𝒪                  ![v, a, b] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Hᶜ.ne_of_adj haN, Hᶜ.ne_of_adj hbN,
        (Hᶜ.ne_of_adj haN).symm, (Hᶜ.ne_of_adj hbN).symm, hab.symm]
    refine hc3 _ (isNClique_of_fn Hᶜ ![v, a, b] hinj ?_)
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Hᶜ.adj_comm, SimpleGraph.compl_adj]

private lemma ramsey_3_3_ge_6 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hW : 6 ≤ 𝓁            W) (h3 : H.CliqueFree 3) (hc3 : Hᶜ.CliqueFree 3) : False := by
  obtain ⟨s, _, hs⟩ := 𝒴                            (s := (𝒢           : Finset W)) (by simpa using hW)
  let e : Fin 6 ≃ s := (𝒹                        (by simp [hs])).symm
  let H' : SimpleGraph (Fin 6) := H.comap (fun i => (e i).1)
  have hinj : 𝒪                  (fun i : Fin 6 => (e i).1) :=
    Subtype.val_injective.comp e.injective
  refine ramsey_3_3_le_6 H' (𝒿                6)
    (cliqueFree_of_comap _ hinj (fun _ _ h => h) h3)
    (cliqueFree_of_comap _ hinj ?_ hc3)
  intro i j hij
  exact (H.compl_adj _ _).mpr ⟨hinj.ne hij.1, hij.2⟩

private lemma ramsey_3_4_le_9 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hW : 𝓁            W = 9) (h3 : H.CliqueFree 3) (hc4 : Hᶜ.CliqueFree 4) : False := by
  have hdeg : ∀ v : W, H.degree v = 3 := by
    intro v
    have hhi : H.degree v ≤ 3 := by
      by_contra! hlt
      obtain ⟨t, htSub, htCard⟩ := 𝒴                            (s := H.neighborFinset v)
        (by rw [H.card_neighborFinset_eq_degree]; omega : 4 ≤ (H.neighborFinset v).card)
      refine hc4 t ⟨?_, htCard⟩
      intro a ha b hb hab
      refine (H.compl_adj a b).mpr ⟨hab, fun hadj => ?_⟩
      have haN : H.Adj v a := (H.mem_neighborFinset v a).mp (htSub ha)
      have hbN : H.Adj v b := (H.mem_neighborFinset v b).mp (htSub hb)
      have hinj : 𝒪                  ![v, a, b] := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [H.ne_of_adj haN, H.ne_of_adj hbN,
          (H.ne_of_adj haN).symm, (H.ne_of_adj hbN).symm, hab.symm]
      refine h3 _ (isNClique_of_fn H ![v, a, b] hinj ?_)
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [H.adj_comm]
    have hhc : Hᶜ.degree v ≤ 5 := by
      by_contra! hlt
      let S := Hᶜ.neighborFinset v
      have hScard : 6 ≤ 𝓁            S := by
        rw [𝓖               , Hᶜ.card_neighborFinset_eq_degree]
        exact 𝓚                 hlt
      let H' : SimpleGraph S := H.comap Subtype.val
      refine ramsey_3_3_ge_6 H' hScard
        (cliqueFree_of_comap Subtype.val Subtype.val_injective (fun _ _ h => h) h3) ?_
      intro t ht
      refine hc4 (insert v (t.map (𝒸                          _))) ⟨?_, ?_⟩
      · rw [𝓊                , SimpleGraph.isClique_insert]
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          obtain ⟨x, hx, rfl⟩ := 𝒷.mp              ha
          obtain ⟨y, hy, rfl⟩ := 𝒷.mp              hb
          have hxy := ht.isClique hx hy fun h => hab (congrArg Subtype.val h)
          exact (H.compl_adj _ _).mpr ⟨hab, hxy.2⟩
        · intro a ha _
          obtain ⟨x, _, rfl⟩ := 𝒷.mp              ha
          exact (Hᶜ.mem_neighborFinset v x.1).mp x.2
      · have hvnot : v ∉ t.map (𝒸                          _) := by
          intro hv
          obtain ⟨x, _, hx⟩ := 𝒷.mp              hv
          exact Hᶜ.ne_of_adj ((Hᶜ.mem_neighborFinset v x.1).mp x.2) hx.symm
        rw [𝒵                            hvnot, 𝓜              , ht.card_eq]
    have hcompl := H.degree_compl v
    rw [hW] at hcompl
    omega
  have hsum := H.sum_degrees_eq_twice_card_edges
  simp only [hdeg, 𝓮               , 𝓎               , hW, smul_eq_mul] at hsum
  omega

private lemma ramsey_3_4_ge_9 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hW : 9 ≤ 𝓁            W) (h3 : H.CliqueFree 3) (hc4 : Hᶜ.CliqueFree 4) : False := by
  obtain ⟨s, _, hs⟩ := 𝒴                            (s := (𝒢           : Finset W)) (by simpa using hW)
  let e : Fin 9 ≃ s := (𝒹                        (by simp [hs])).symm
  let H' : SimpleGraph (Fin 9) := H.comap (fun i => (e i).1)
  have hinj : 𝒪                  (fun i : Fin 9 => (e i).1) :=
    Subtype.val_injective.comp e.injective
  refine ramsey_3_4_le_9 H' (𝒿                9)
    (cliqueFree_of_comap _ hinj (fun _ _ h => h) h3)
    (cliqueFree_of_comap _ hinj ?_ hc4)
  intro i j hij
  exact (H.compl_adj _ _).mpr ⟨hinj.ne hij.1, hij.2⟩

private lemma degree_bounds_14 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 𝓁            V = 14) (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (v : V) :
    5 ≤ G.degree v ∧ G.degree v ≤ 8 := by
  have upper_for (K : SimpleGraph V) [DecidableRel K.Adj]
      (hK : K.CliqueFree 4) (hKc : Kᶜ.CliqueFree 4) (u : V) : K.degree u ≤ 8 := by
    by_contra! hlt
    let S := K.neighborFinset u
    have hScard : 9 ≤ 𝓁            S := by
      rw [𝓖               , K.card_neighborFinset_eq_degree]
      exact 𝓚                 hlt
    let K' : SimpleGraph S := K.comap Subtype.val
    refine ramsey_3_4_ge_9 K' hScard ?_ ?_
    · intro t ht
      refine hK (insert u (t.map (𝒸                          _))) ⟨?_, ?_⟩
      · rw [𝓊                , SimpleGraph.isClique_insert]
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          obtain ⟨x, hx, rfl⟩ := 𝒷.mp              ha
          obtain ⟨y, hy, rfl⟩ := 𝒷.mp              hb
          exact ht.isClique hx hy fun h => hab (congrArg Subtype.val h)
        · intro a ha _
          obtain ⟨x, _, rfl⟩ := 𝒷.mp              ha
          exact (K.mem_neighborFinset u x.1).mp x.2
      · have hunot : u ∉ t.map (𝒸                          _) := by
          intro hu
          obtain ⟨x, _, hx⟩ := 𝒷.mp              hu
          exact K.ne_of_adj ((K.mem_neighborFinset u x.1).mp x.2) hx.symm
        rw [𝒵                            hunot, 𝓜              , ht.card_eq]
    · refine cliqueFree_of_comap Subtype.val Subtype.val_injective ?_ hKc
      intro a b hab
      exact (K.compl_adj _ _).mpr ⟨Subtype.val_injective.ne hab.1, hab.2⟩
  have h1 := upper_for G hG hGc v
  have h2 := upper_for Gᶜ hGc (by simpa using hG : (Gᶜ)ᶜ.CliqueFree 4) v
  have hcompl := G.degree_compl v
  rw [hV] at hcompl
  omega

end Structural

section BitmaskAndTables

private def hcompRow : Nat → Nat → Nat
  | 0, 0 => 6
  | 0, 1 => 129
  | 0, 2 => 97
  | 0, 3 => 80
  | 0, 4 => 40
  | 0, 5 => 148
  | 0, 6 => 140
  | 0, 7 => 98
  | 1, 0 => 6
  | 1, 1 => 193
  | 1, 2 => 49
  | 1, 3 => 160
  | 1, 4 => 196
  | 1, 5 => 76
  | 1, 6 => 50
  | 1, 7 => 26
  | 2, 0 => 14
  | 2, 1 => 193
  | 2, 2 => 161
  | 2, 3 => 81
  | 2, 4 => 168
  | 2, 5 => 84
  | 2, 6 => 42
  | 2, 7 => 22
  | _, _ => 0

private def ghRow : Nat → Nat → Nat
  | 0, 0 => 248
  | 0, 1 => 124
  | 0, 2 => 154
  | 0, 3 => 167
  | 0, 4 => 199
  | 0, 5 => 75
  | 0, 6 => 51
  | 0, 7 => 29
  | 1, 0 => 248
  | 1, 1 => 60
  | 1, 2 => 202
  | 1, 3 => 87
  | 1, 4 => 43
  | 1, 5 => 147
  | 1, 6 => 141
  | 1, 7 => 101
  | 2, 0 => 240
  | 2, 1 => 60
  | 2, 2 => 90
  | 2, 3 => 166
  | 2, 4 => 71
  | 2, 5 => 139
  | 2, 6 => 149
  | 2, 7 => 105
  | _, _ => 0

private def hEdges : Nat → Nat
  | 0 => 18
  | 1 => 17
  | 2 => 16
  | _ => 0

private def hNeed : Nat → Nat
  | 0 => 228
  | 1 => 246
  | 2 => 255
  | _ => 0

private def pop8 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1) +
  ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1) + ((m >>> 6) &&& 1) + ((m >>> 7) &&& 1)

private def hasTriGH (hi m : Nat) : Bool :=
  match hi with
  | 0 => (m &&& 41) == 41 || (m &&& 137) == 137 || (m &&& 81) == 81 || (m &&& 145) == 145 || (m &&& 97) == 97 || (m &&& 14) == 14 || (m &&& 22) == 22 || (m &&& 42) == 42 || (m &&& 82) == 82 || (m &&& 98) == 98 || (m &&& 140) == 140 || (m &&& 148) == 148
  | 1 => (m &&& 25) == 25 || (m &&& 73) == 73 || (m &&& 49) == 49 || (m &&& 161) == 161 || (m &&& 193) == 193 || (m &&& 14) == 14 || (m &&& 26) == 26 || (m &&& 50) == 50 || (m &&& 76) == 76 || (m &&& 196) == 196
  | 2 => (m &&& 81) == 81 || (m &&& 161) == 161 || (m &&& 193) == 193 || (m &&& 14) == 14 || (m &&& 22) == 22 || (m &&& 42) == 42 || (m &&& 84) == 84 || (m &&& 168) == 168
  | _ => false

private def applyPerm8 (p : Nat → Nat) (m : Nat) : Nat :=
  (if (m &&& 1) != 0 then 1 <<< p 0 else 0) |||
  (if (m &&& 2) != 0 then 1 <<< p 1 else 0) |||
  (if (m &&& 4) != 0 then 1 <<< p 2 else 0) |||
  (if (m &&& 8) != 0 then 1 <<< p 3 else 0) |||
  (if (m &&& 16) != 0 then 1 <<< p 4 else 0) |||
  (if (m &&& 32) != 0 then 1 <<< p 5 else 0) |||
  (if (m &&& 64) != 0 then 1 <<< p 6 else 0) |||
  (if (m &&& 128) != 0 then 1 <<< p 7 else 0)

private def autsH (hi : Nat) : List (Nat → Nat) :=
  match hi with
  | 0 => [
    (fun i => match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | _ => 0),
    (fun i => match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 6 | 6 => 5 | 7 => 7 | _ => 0),
    (fun i => match i with | 0 => 1 | 1 => 0 | 2 => 7 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 2 | _ => 0),
    (fun i => match i with | 0 => 1 | 1 => 0 | 2 => 7 | 3 => 4 | 4 => 3 | 5 => 6 | 6 => 5 | 7 => 2 | _ => 0),
    (fun i => match i with | 0 => 3 | 1 => 4 | 2 => 6 | 3 => 0 | 4 => 1 | 5 => 7 | 6 => 2 | 7 => 5 | _ => 0),
    (fun i => match i with | 0 => 3 | 1 => 4 | 2 => 6 | 3 => 1 | 4 => 0 | 5 => 2 | 6 => 7 | 7 => 5 | _ => 0),
    (fun i => match i with | 0 => 4 | 1 => 3 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 7 | 6 => 2 | 7 => 6 | _ => 0),
    (fun i => match i with | 0 => 4 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 0 | 5 => 2 | 6 => 7 | 7 => 6 | _ => 0)
  ]
  | 1 => [
    (fun i => match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | _ => 0),
    (fun i => match i with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 7 | 6 => 4 | 7 => 5 | _ => 0),
    (fun i => match i with | 0 => 3 | 1 => 5 | 2 => 7 | 3 => 0 | 4 => 4 | 5 => 1 | 6 => 6 | 7 => 2 | _ => 0),
    (fun i => match i with | 0 => 3 | 1 => 7 | 2 => 5 | 3 => 0 | 4 => 6 | 5 => 2 | 6 => 4 | 7 => 1 | _ => 0)
  ]
  | 2 => [
    (fun i => match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | _ => 0),
    (fun i => match i with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6 | _ => 0),
    (fun i => match i with | 0 => 1 | 1 => 0 | 2 => 6 | 3 => 7 | 4 => 4 | 5 => 5 | 6 => 2 | 7 => 3 | _ => 0),
    (fun i => match i with | 0 => 1 | 1 => 0 | 2 => 7 | 3 => 6 | 4 => 5 | 5 => 4 | 6 => 3 | 7 => 2 | _ => 0),
    (fun i => match i with | 0 => 2 | 1 => 7 | 2 => 0 | 3 => 5 | 4 => 6 | 5 => 3 | 6 => 4 | 7 => 1 | _ => 0),
    (fun i => match i with | 0 => 2 | 1 => 7 | 2 => 5 | 3 => 0 | 4 => 3 | 5 => 6 | 6 => 1 | 7 => 4 | _ => 0),
    (fun i => match i with | 0 => 3 | 1 => 6 | 2 => 0 | 3 => 4 | 4 => 7 | 5 => 2 | 6 => 5 | 7 => 1 | _ => 0),
    (fun i => match i with | 0 => 3 | 1 => 6 | 2 => 4 | 3 => 0 | 4 => 2 | 5 => 7 | 6 => 1 | 7 => 5 | _ => 0),
    (fun i => match i with | 0 => 4 | 1 => 5 | 2 => 3 | 3 => 7 | 4 => 1 | 5 => 0 | 6 => 2 | 7 => 6 | _ => 0),
    (fun i => match i with | 0 => 4 | 1 => 5 | 2 => 7 | 3 => 3 | 4 => 0 | 5 => 1 | 6 => 6 | 7 => 2 | _ => 0),
    (fun i => match i with | 0 => 5 | 1 => 4 | 2 => 2 | 3 => 6 | 4 => 1 | 5 => 0 | 6 => 3 | 7 => 7 | _ => 0),
    (fun i => match i with | 0 => 5 | 1 => 4 | 2 => 6 | 3 => 2 | 4 => 0 | 5 => 1 | 6 => 7 | 7 => 3 | _ => 0),
    (fun i => match i with | 0 => 6 | 1 => 3 | 2 => 1 | 3 => 5 | 4 => 2 | 5 => 7 | 6 => 4 | 7 => 0 | _ => 0),
    (fun i => match i with | 0 => 6 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 7 | 5 => 2 | 6 => 0 | 7 => 4 | _ => 0),
    (fun i => match i with | 0 => 7 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 6 | 6 => 5 | 7 => 0 | _ => 0),
    (fun i => match i with | 0 => 7 | 1 => 2 | 2 => 4 | 3 => 1 | 4 => 6 | 5 => 3 | 6 => 0 | 7 => 5 | _ => 0)
  ]
  | _ => []

private def allValid : Nat → List (Nat × Nat)
  | 0 => [(0,0), (1,1), (2,1), (3,2), (4,1), (5,2), (6,2), (7,3), (8,1), (9,2), (10,2), (11,3), (12,2), (13,3), (16,1), (17,2), (18,2), (19,3), (20,2), (21,3), (24,2), (25,3), (26,3), (27,4), (28,3), (29,4), (32,1), (33,2), (34,2), (35,3), (36,2), (37,3), (38,3), (39,4), (40,2), (44,3), (48,2), (49,3), (50,3), (51,4), (52,3), (53,4), (56,3), (60,4), (64,1), (65,2), (66,2), (67,3), (68,2), (69,3), (70,3), (71,4), (72,2), (73,3), (74,3), (75,4), (76,3), (77,4), (80,2), (84,3), (88,3), (92,4), (96,2), (100,3), (104,3), (108,4), (112,3), (116,4), (120,4), (124,5), (128,1), (129,2), (130,2), (131,3), (132,2), (133,3), (134,3), (135,4), (136,2), (138,3), (144,2), (146,3), (152,3), (154,4), (160,2), (161,3), (162,3), (163,4), (164,3), (165,4), (166,4), (167,5), (168,3), (176,3), (178,4), (184,4), (192,2), (193,3), (194,3), (195,4), (196,3), (197,4), (198,4), (199,5), (200,3), (202,4), (208,3), (216,4), (224,3), (228,4), (232,4), (240,4), (248,5)]
  | 1 => [(0,0), (1,1), (2,1), (3,2), (4,1), (5,2), (6,2), (7,3), (8,1), (9,2), (10,2), (11,3), (12,2), (13,3), (16,1), (17,2), (18,2), (19,3), (20,2), (21,3), (22,3), (23,4), (24,2), (28,3), (32,1), (33,2), (34,2), (35,3), (36,2), (37,3), (38,3), (39,4), (40,2), (41,3), (42,3), (43,4), (44,3), (45,4), (48,2), (52,3), (56,3), (60,4), (64,1), (65,2), (66,2), (67,3), (68,2), (69,3), (70,3), (71,4), (72,2), (74,3), (80,2), (81,3), (82,3), (83,4), (84,3), (85,4), (86,4), (87,5), (88,3), (96,2), (97,3), (98,3), (99,4), (100,3), (101,4), (102,4), (103,5), (104,3), (106,4), (112,3), (116,4), (120,4), (128,1), (129,2), (130,2), (131,3), (132,2), (133,3), (134,3), (135,4), (136,2), (137,3), (138,3), (139,4), (140,3), (141,4), (144,2), (145,3), (146,3), (147,4), (148,3), (149,4), (150,4), (151,5), (152,3), (156,4), (160,2), (162,3), (164,3), (166,4), (168,3), (170,4), (172,4), (176,3), (180,4), (184,4), (188,5), (192,2), (194,3), (200,3), (202,4), (208,3), (210,4), (216,4), (224,3), (226,4), (232,4), (234,5), (240,4), (248,5)]
  | 2 => [(0,0), (1,1), (2,1), (3,2), (4,1), (5,2), (6,2), (7,3), (8,1), (9,2), (10,2), (11,3), (12,2), (13,3), (16,1), (17,2), (18,2), (19,3), (20,2), (21,3), (24,2), (25,3), (26,3), (27,4), (28,3), (29,4), (32,1), (33,2), (34,2), (35,3), (36,2), (37,3), (38,3), (39,4), (40,2), (41,3), (44,3), (45,4), (48,2), (49,3), (50,3), (51,4), (52,3), (53,4), (56,3), (57,4), (60,4), (61,5), (64,1), (65,2), (66,2), (67,3), (68,2), (69,3), (70,3), (71,4), (72,2), (73,3), (74,3), (75,4), (76,3), (77,4), (80,2), (82,3), (88,3), (90,4), (96,2), (97,3), (98,3), (99,4), (100,3), (101,4), (102,4), (103,5), (104,3), (105,4), (108,4), (109,5), (112,3), (114,4), (120,4), (128,1), (129,2), (130,2), (131,3), (132,2), (133,3), (134,3), (135,4), (136,2), (137,3), (138,3), (139,4), (140,3), (141,4), (144,2), (145,3), (146,3), (147,4), (148,3), (149,4), (152,3), (153,4), (154,4), (155,5), (156,4), (157,5), (160,2), (162,3), (164,3), (166,4), (176,3), (178,4), (180,4), (192,2), (194,3), (196,3), (198,4), (200,3), (202,4), (204,4), (208,3), (210,4), (216,4), (218,5), (224,3), (226,4), (228,4), (230,5), (240,4), (242,5)]
  | _ => []

private def allReps : Nat → List (Nat × Nat)
  | 0 => [(0,0), (1,1), (3,2), (4,1), (5,2), (6,2), (7,3), (9,2), (11,3), (12,2), (13,3), (27,4), (28,3), (29,4), (36,2), (37,3), (38,3), (39,4), (53,4), (96,2), (100,3), (104,3), (108,4), (120,4), (124,5), (228,4)]
  | 1 => [(0,0), (1,1), (2,1), (3,2), (6,2), (7,3), (9,2), (10,2), (11,3), (16,1), (17,2), (18,2), (19,3), (20,2), (21,3), (22,3), (23,4), (28,3), (34,2), (35,3), (36,2), (37,3), (38,3), (39,4), (43,4), (45,4), (52,3), (60,4), (80,2), (81,3), (82,3), (83,4), (86,4), (87,5), (98,3), (99,4), (102,4), (103,5), (116,4), (166,4)]
  | 2 => [(0,0), (1,1), (3,2), (5,2), (6,2), (7,3), (12,2), (13,3), (19,3), (21,3), (27,4), (29,4), (51,4), (60,4), (61,5), (75,4)]
  | _ => []

private def normHWit : Nat → Nat → Nat → Nat → Nat
  | 0, 1, 6, 10 => 45463684
  | 0, 2, 5, 9 => 37075108
  | 0, 4, 9, 10 => 62204100
  | 0, 5, 6, 8 => 52635884
  | 0, 5, 6, 9 => 27015829
  | 0, 5, 6, 10 => 28064177
  | 0, 5, 9, 10 => 27798009
  | 0, 6, 9, 10 => 20587001
  | 1, 2, 5, 9 => 28130565
  | 1, 4, 9, 10 => 20702725
  | 1, 5, 9, 10 => 41769282
  | _, _, _, _ => 0

private def normHClass (bi m1 m2 m3 : Nat) : Nat := (normHWit bi m1 m2 m3) &&& 3
private def normHPerm (bi m1 m2 m3 a : Nat) : Nat := ((normHWit bi m1 m2 m3) >>> (2 + 3 * a)) &&& 7

private def modelAAdj : Nat → Nat → Nat → Bool
  | 0, 0, 4 => true
  | 0, 1, 3 => true
  | 0, 3, 1 => true
  | 0, 4, 0 => true
  | 1, 0, 3 => true
  | 1, 0, 4 => true
  | 1, 1, 4 => true
  | 1, 3, 0 => true
  | 1, 4, 0 => true
  | 1, 4, 1 => true
  | 2, 0, 4 => true
  | 2, 1, 3 => true
  | 2, 2, 4 => true
  | 2, 3, 1 => true
  | 2, 4, 0 => true
  | 2, 4, 2 => true
  | 3, 0, 3 => true
  | 3, 0, 4 => true
  | 3, 1, 3 => true
  | 3, 1, 4 => true
  | 3, 3, 0 => true
  | 3, 3, 1 => true
  | 3, 4, 0 => true
  | 3, 4, 1 => true
  | 4, 0, 4 => true
  | 4, 1, 3 => true
  | 4, 1, 4 => true
  | 4, 2, 4 => true
  | 4, 3, 1 => true
  | 4, 4, 0 => true
  | 4, 4, 1 => true
  | 4, 4, 2 => true
  | 5, 0, 4 => true
  | 5, 1, 3 => true
  | 5, 1, 4 => true
  | 5, 2, 3 => true
  | 5, 3, 1 => true
  | 5, 3, 2 => true
  | 5, 4, 0 => true
  | 5, 4, 1 => true
  | 6, 0, 3 => true
  | 6, 0, 4 => true
  | 6, 1, 2 => true
  | 6, 1, 4 => true
  | 6, 2, 1 => true
  | 6, 2, 3 => true
  | 6, 3, 0 => true
  | 6, 3, 2 => true
  | 6, 4, 0 => true
  | 6, 4, 1 => true
  | 7, 0, 3 => true
  | 7, 0, 4 => true
  | 7, 1, 4 => true
  | 7, 2, 3 => true
  | 7, 2, 4 => true
  | 7, 3, 0 => true
  | 7, 3, 2 => true
  | 7, 4, 0 => true
  | 7, 4, 1 => true
  | 7, 4, 2 => true
  | 8, 0, 3 => true
  | 8, 0, 4 => true
  | 8, 1, 3 => true
  | 8, 1, 4 => true
  | 8, 2, 3 => true
  | 8, 2, 4 => true
  | 8, 3, 0 => true
  | 8, 3, 1 => true
  | 8, 3, 2 => true
  | 8, 4, 0 => true
  | 8, 4, 1 => true
  | 8, 4, 2 => true
  | _, _, _ => false

private def aEdges : Nat → Nat
  | 0 => 2
  | 1 => 3
  | 2 => 3
  | 3 => 4
  | 4 => 4
  | 5 => 4
  | 6 => 5
  | 7 => 5
  | 8 => 6
  | _ => 0

private def aDeg : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, 1 => 1
  | 0, 2 => 0
  | 0, 3 => 1
  | 0, 4 => 1
  | 1, 0 => 2
  | 1, 1 => 1
  | 1, 2 => 0
  | 1, 3 => 1
  | 1, 4 => 2
  | 2, 0 => 1
  | 2, 1 => 1
  | 2, 2 => 1
  | 2, 3 => 1
  | 2, 4 => 2
  | 3, 0 => 2
  | 3, 1 => 2
  | 3, 2 => 0
  | 3, 3 => 2
  | 3, 4 => 2
  | 4, 0 => 1
  | 4, 1 => 2
  | 4, 2 => 1
  | 4, 3 => 1
  | 4, 4 => 3
  | 5, 0 => 1
  | 5, 1 => 2
  | 5, 2 => 1
  | 5, 3 => 2
  | 5, 4 => 2
  | 6, 0 => 2
  | 6, 1 => 2
  | 6, 2 => 2
  | 6, 3 => 2
  | 6, 4 => 2
  | 7, 0 => 2
  | 7, 1 => 1
  | 7, 2 => 2
  | 7, 3 => 2
  | 7, 4 => 3
  | 8, 0 => 2
  | 8, 1 => 2
  | 8, 2 => 2
  | 8, 3 => 3
  | 8, 4 => 3
  | _, _ => 0

private def aInd3 (ai : Nat) : List (Nat × Nat × Nat) :=
  match ai with
  | 0 => [(0,1,2), (0,2,3), (1,2,4), (2,3,4)]
  | 1 => [(0,1,2), (1,2,3), (2,3,4)]
  | 2 => [(0,1,2), (0,2,3)]
  | 3 => [(0,1,2), (2,3,4)]
  | 4 => [(0,1,2), (0,2,3)]
  | 5 => [(0,1,2)]
  | 6 => []
  | 7 => [(0,1,2)]
  | 8 => [(0,1,2)]
  | _ => []

private def aOrb0 (ai : Nat) : List Nat :=
  match ai with
  | 0 => [0,1,3,4]
  | 1 => [0,4]
  | 2 => [0,2]
  | 3 => [0,1,3,4]
  | 4 => [0,2]
  | 5 => [0,2]
  | 6 => [0,1,2,3,4]
  | 7 => [0,2]
  | 8 => [0,1,2]
  | _ => []

private def aAutTo0 : Nat → Nat → Nat → Nat
  | 0, 0, 0 => 0
  | 0, 0, 1 => 1
  | 0, 0, 2 => 2
  | 0, 0, 3 => 3
  | 0, 0, 4 => 4
  | 0, 1, 0 => 1
  | 0, 1, 1 => 0
  | 0, 1, 2 => 2
  | 0, 1, 3 => 4
  | 0, 1, 4 => 3
  | 0, 3, 0 => 3
  | 0, 3, 1 => 0
  | 0, 3, 2 => 2
  | 0, 3, 3 => 4
  | 0, 3, 4 => 1
  | 0, 4, 0 => 4
  | 0, 4, 1 => 1
  | 0, 4, 2 => 2
  | 0, 4, 3 => 3
  | 0, 4, 4 => 0
  | 1, 0, 0 => 0
  | 1, 0, 1 => 1
  | 1, 0, 2 => 2
  | 1, 0, 3 => 3
  | 1, 0, 4 => 4
  | 1, 4, 0 => 4
  | 1, 4, 1 => 3
  | 1, 4, 2 => 2
  | 1, 4, 3 => 1
  | 1, 4, 4 => 0
  | 2, 0, 0 => 0
  | 2, 0, 1 => 1
  | 2, 0, 2 => 2
  | 2, 0, 3 => 3
  | 2, 0, 4 => 4
  | 2, 2, 0 => 2
  | 2, 2, 1 => 1
  | 2, 2, 2 => 0
  | 2, 2, 3 => 3
  | 2, 2, 4 => 4
  | 3, 0, 0 => 0
  | 3, 0, 1 => 1
  | 3, 0, 2 => 2
  | 3, 0, 3 => 3
  | 3, 0, 4 => 4
  | 3, 1, 0 => 1
  | 3, 1, 1 => 0
  | 3, 1, 2 => 2
  | 3, 1, 3 => 3
  | 3, 1, 4 => 4
  | 3, 3, 0 => 3
  | 3, 3, 1 => 4
  | 3, 3, 2 => 2
  | 3, 3, 3 => 0
  | 3, 3, 4 => 1
  | 3, 4, 0 => 4
  | 3, 4, 1 => 3
  | 3, 4, 2 => 2
  | 3, 4, 3 => 0
  | 3, 4, 4 => 1
  | 4, 0, 0 => 0
  | 4, 0, 1 => 1
  | 4, 0, 2 => 2
  | 4, 0, 3 => 3
  | 4, 0, 4 => 4
  | 4, 2, 0 => 2
  | 4, 2, 1 => 1
  | 4, 2, 2 => 0
  | 4, 2, 3 => 3
  | 4, 2, 4 => 4
  | 5, 0, 0 => 0
  | 5, 0, 1 => 1
  | 5, 0, 2 => 2
  | 5, 0, 3 => 3
  | 5, 0, 4 => 4
  | 5, 2, 0 => 2
  | 5, 2, 1 => 1
  | 5, 2, 2 => 0
  | 5, 2, 3 => 4
  | 5, 2, 4 => 3
  | 6, 0, 0 => 0
  | 6, 0, 1 => 1
  | 6, 0, 2 => 2
  | 6, 0, 3 => 3
  | 6, 0, 4 => 4
  | 6, 1, 0 => 1
  | 6, 1, 1 => 0
  | 6, 1, 2 => 3
  | 6, 1, 3 => 2
  | 6, 1, 4 => 4
  | 6, 2, 0 => 2
  | 6, 2, 1 => 0
  | 6, 2, 2 => 4
  | 6, 2, 3 => 1
  | 6, 2, 4 => 3
  | 6, 3, 0 => 3
  | 6, 3, 1 => 1
  | 6, 3, 2 => 4
  | 6, 3, 3 => 0
  | 6, 3, 4 => 2
  | 6, 4, 0 => 4
  | 6, 4, 1 => 2
  | 6, 4, 2 => 3
  | 6, 4, 3 => 0
  | 6, 4, 4 => 1
  | 7, 0, 0 => 0
  | 7, 0, 1 => 1
  | 7, 0, 2 => 2
  | 7, 0, 3 => 3
  | 7, 0, 4 => 4
  | 7, 2, 0 => 2
  | 7, 2, 1 => 1
  | 7, 2, 2 => 0
  | 7, 2, 3 => 3
  | 7, 2, 4 => 4
  | 8, 0, 0 => 0
  | 8, 0, 1 => 1
  | 8, 0, 2 => 2
  | 8, 0, 3 => 3
  | 8, 0, 4 => 4
  | 8, 1, 0 => 1
  | 8, 1, 1 => 0
  | 8, 1, 2 => 2
  | 8, 1, 3 => 3
  | 8, 1, 4 => 4
  | 8, 2, 0 => 2
  | 8, 2, 1 => 0
  | 8, 2, 2 => 1
  | 8, 2, 3 => 3
  | 8, 2, 4 => 4
  | _, _, i => i

private def aWitPackedAll : Nat := 0x81a310329e068bc09948132f0345206520000000000000000000000000000000002168442c2700000d4220000035017000009c05cc613b4213000000000000000000000000000021683c298400000d421c0000346042a30c99814c4c2c21310000000000000000000000000000214c3c2d04000009c21cb883346050000099810c682c21a1000000000000000000000000000021612000001194ed180c44cac053111a2b016861611000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000113220000044c17000000000198843302700000a305cb813c41930000000000000000000000011321c00004458400000000019883b2a044630ca1614b502c40b10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062230c429d888bb0a1400000000000000000006142ec4451885200000000000000000000000000000a321cc6834458500000000019503b310400000a1610b882b222100000000000000000000e14f1160c350ac443100000000019812000000e22ac1885981100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011161c000044c84000009c218b883b2a0500000a3214b502441910000000000000000000000011305000000000011a2f026559501c08b11194b1304a04c880000000000000000000000000000a3218c683c298500000d181c000035084000009c214c4c23421100000000000000000000e22ec285614c1c283100000d40500000000000e14ad4049850880000000000000000000000000000a3054c612c4c82000009c054b812b508200000a1608c4c12819000000000000000000000d4291160614c08000011328d180595008000011324a1600c4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004688800000000000000468170000000000000038817463108c0dca81bc611300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046887000000000000004650400000000019883385054630e8b810a702c60a1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000388870000000002168346505000000000000003850445c0e8c610a8c2b80a1000000000108cc210b7000000000108cba0e140000000001070ba11940000000001085a000000000000000285bc65030000000000270ac6421000000000028cab8421460680000118190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046507000000000000004688400000d42180000388852a30e8b814a702461110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004681400000000000000000001132f034560652c681245c070328606888000000000000000000388860000000000c4c3c2d05000009981c000035085000009c210c68226211000000000000003881500000000021612c688200000d40540000385022a06a9c208c68138110000000000028cba0e1500000000021681c2c21000009c050285aa701200000000010708800000000000000270a46501000000000216808000011a289980446893850045c0200000c68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000385070000113218000046885000000000000003888429c0e8c614a8c238111000000000000004688600000a161c000044c850000000000b503b310500000a3210b882281910000000000000046815000011305400004650200000000019812b88824606aa3208b88146110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000388140d42ec44558852b8812000000000000000000046306c42858888800000000000000270ba119500000a3051085aa8c1200000000019881b3021000000000108c880000000000000028ca385010e228a160438894650000000000019880800004630200000b8800000000000446a0000011137000004469c000010e24000004389c0000111a400000444d0000000000000000c4dc000046883000000b894000046811000000c6940000388112a068540c8000000000000000c69c000010e25000011320c000044c11000000c4d4b8121702200000a3044000000000000000b89000004688100001132040000000001194823288b500b888029c02a3200000000000000000b89c0000111a500000444d4c61218c2200000d420c000035011000009c044000000000000000c6900000388810e1481c288c4c0c688000000d42040000000002a3029c200000000000000000c4d0285a050b200000a3204c680c4c80000009c204b880b508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def aWitPacked (mask : Nat) : Nat := (aWitPackedAll >>> (19 * mask)) &&& 0x7ffff
private def aWitClass (mask : Nat) : Nat := (aWitPacked mask) &&& 15
private def aWitPerm (mask i : Nat) : Nat := ((aWitPacked mask) >>> (4 + 3 * i)) &&& 7

private def req2Fn (ai m0 m1 : Nat) : Nat :=
  match ai with
  | 0 => ((m0 ||| m1) ^^^ 255)
  | 1 => ((m0 ||| m1) ^^^ 255)
  | 2 => ((m0 ||| m1) ^^^ 255)
  | 3 => ((m0 ||| m1) ^^^ 255)
  | 4 => ((m0 ||| m1) ^^^ 255)
  | 5 => ((m0 ||| m1) ^^^ 255)
  | 6 => 0
  | 7 => ((m0 ||| m1) ^^^ 255)
  | 8 => ((m0 ||| m1) ^^^ 255)
  | _ => 0

private def req3Fn (ai m0 m1 m2 : Nat) : Nat :=
  match ai with
  | 0 => ((m0 ||| m2) ^^^ 255)
  | 1 => ((m1 ||| m2) ^^^ 255)
  | 2 => ((m0 ||| m2) ^^^ 255)
  | 3 => 0
  | 4 => ((m0 ||| m2) ^^^ 255)
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | _ => 0

private def req4Ind3Fn (ai _m0 m1 m2 m3 : Nat) : Nat :=
  match ai with
  | 0 => ((m1 ||| m2) ^^^ 255) ||| ((m2 ||| m3) ^^^ 255)
  | 1 => ((m2 ||| m3) ^^^ 255)
  | 2 => 0
  | 3 => ((m2 ||| m3) ^^^ 255)
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | _ => 0

private def valLen : Nat → Nat
  | 0 => 113
  | 1 => 122
  | 2 => 131
  | _ => 0
private def validAllMask (hi : Nat) : Nat := (1 <<< valLen hi) - 1
private def valMaskPacked : Nat → Nat
  | 0 => 0xf8f0e8e4e0d8d0cac8c7c6c5c4c3c2c1c0b8b2b0a8a7a6a5a4a3a2a1a09a9892908a8887868584838281807c7874706c6864605c5854504d4c4b4a494847464544434241403c383534333231302c2827262524232221201d1c1b1a19181514131211100d0c0b0a09080706050403020100
  | 1 => 0xf8f0eae8e2e0d8d2d0cac8c2c0bcb8b4b0acaaa8a6a4a2a09c9897969594939291908d8c8b8a898887868584838281807874706a6867666564636261605857565554535251504a4847464544434241403c3834302d2c2b2a292827262524232221201c1817161514131211100d0c0b0a09080706050403020100
  | 2 => 0xf2f0e6e4e2e0dad8d2d0cccac8c6c4c2c0b4b2b0a6a4a2a09d9c9b9a99989594939291908d8c8b8a898887868584838281807872706d6c696867666564636261605a5852504d4c4b4a494847464544434241403d3c39383534333231302d2c292827262524232221201d1c1b1a19181514131211100d0c0b0a09080706050403020100
  | _ => 0
private def valMask (hi k : Nat) : Nat := (valMaskPacked hi >>> (8 * k)) &&& 255
private def valPopPacked : Nat → Nat
  | 0 => 0x59238e3b238da91bb238da8da6a369a46c8e36a36a38da8da6918e38da6a369a4638da69a45a691691448
  | 1 => 0x2cb2391c6d591c8e36a3b238da8e36a369a46471d91c6d3b238da6a369a4636a38da8da6916a369a45a691691448
  | 2 => 0x16591d91c8e36a471b56591c71b51c6d46d348c8ec8ec8e36a36a38da8da691b238e36a36a369a4638da69a45a691691448
  | _ => 0
private def valPop (hi k : Nat) : Nat := (valPopPacked hi >>> (3 * k)) &&& 7
private def valIdxPacked : Nat → Nat
  | 0 => 0x70000000000000006f000000000000006e0000006d0000006c000000000000006b000000000000006a00000000006900686766656463626160000000000000005f00000000005e005d000000000000005c5b5a5958575655540000000000530052000000000051005000000000004f004e4d4c4b4a494847460000004500000044000000430000004200000041000000400000003f0000003e0000003d0000003c0000003b0000003a0000393837363534333231302f2e2d2c0000002b0000002a0000292827262524000000230000002221201f1e1d1c1b1a00001918171615140000131211100f0e00000d0c0b0a09080706050403020100
  | 1 => 0x7900000000000000780000000000770076000000000075007400000000000000730000000000720071000000000070006f00000000006e006d0000006c0000006b0000006a000000690000006800670066006500640063006200000061000000605f5e5d5c5b5a5958000057565554535251504f4e4d4c4b4a00000000000000490000004800000047000000000046004544434241403f3e3d000000000000003c3b3a393837363534000000000033003231302f2e2d2c2b2a0000002900000028000000270000002600002524232221201f1e1d1c1b1a191800000017000000161514131211100f0e00000d0c0b0a09080706050403020100
  | 2 => 0x82008100000000000000000080007f007e007d00000000007c007b00000000007a0079000000780077007600750074007300720000000000000000000000710070006f0000000000000000006e006d006c006b00006a6968676665000064636261605f00005e5d5c5b5a595857565554535251000000000000005000000000004f004e00004d4c00004b4a4948474645444342000000000041004000000000003f003e00003d3c3b3a3938373635343332313000002f2e00002d2c00002b2a29282726000025240000232221201f1e1d1c1b1a00001918171615140000131211100f0e00000d0c0b0a09080706050403020100
  | _ => 0
private def valIdx (hi m : Nat) : Nat := (valIdxPacked hi >>> (8 * m)) &&& 255
private def repIdxs : Nat → List Nat
  | 0 => [0, 1, 3, 4, 5, 6, 7, 9, 11, 12, 13, 23, 24, 25, 30, 31, 32, 33, 41, 62, 63, 64, 65, 68, 69, 109]
  | 1 => [0, 1, 2, 3, 6, 7, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 23, 26, 27, 28, 29, 30, 31, 35, 37, 39, 41, 52, 53, 54, 55, 58, 59, 63, 64, 67, 68, 72, 101]
  | 2 => [0, 1, 3, 5, 6, 7, 12, 13, 17, 19, 23, 25, 41, 46, 47, 59]
  | _ => []
private def sizeGeMask : Nat → Nat → Nat
  | 0, 0 => 0x1ffffffffffffffffffffffffffff
  | 0, 1 => 0x1fffffffffffffffffffffffffffe
  | 0, 2 => 0x1ffffffffffbfffffeffffbffbee8
  | 0, 3 => 0x1fffeffeeba3fbbee8feba3ea2880
  | 0, 4 => 0x1eae8ce88203a22880a8202800000
  | 0, 5 => 0x10080080000200000000000000000
  | 1, 0 => 0x3ffffffffffffffffffffffffffffff
  | 1, 1 => 0x3fffffffffffffffffffffffffffffe
  | 1, 2 => 0x3fffffffffffbfffffffbfffeffbee8
  | 1, 3 => 0x3ffdffbfefba3ffdfeba3bee8ba2880
  | 1, 4 => 0x3ed1da2e8a2035d0e82022880200000
  | 1, 5 => 0x2801000800000100800000000000000
  | 2, 0 => 0x7ffffffffffffffffffffffffffffffff
  | 2, 1 => 0x7fffffffffffffffffffffffffffffffe
  | 2, 2 => 0x7fffffffffffdfffffffefffffbffbee8
  | 2, 3 => 0x7fffbf7ff7dd1fffbbee8ffbba3ea2880
  | 2, 4 => 0x7dda347d45101bba22880ea2202800000
  | 2, 5 => 0x510000500000022000000800000000000
  | _, _ => 0
private def sizeLeMask : Nat → Nat → Nat
  | 0, 0 => 0x1
  | 0, 1 => 0x400000100004004117
  | 0, 2 => 0x1001145c0441170145c15d77f
  | 0, 3 => 0x15173177dfc5dd77f57dfd7fffff
  | 0, 4 => 0xff7ff7ffffdfffffffffffffffff
  | 0, 5 => 0x1ffffffffffffffffffffffffffff
  | 1, 0 => 0x1
  | 1, 1 => 0x4000000040001004117
  | 1, 2 => 0x200401045c0020145c411745d77f
  | 1, 3 => 0x12e25d175dfca2f17dfdd77fdfffff
  | 1, 4 => 0x17fefff7fffffeff7ffffffffffffff
  | 1, 5 => 0x3ffffffffffffffffffffffffffffff
  | 2, 0 => 0x1
  | 2, 1 => 0x200000001000004004117
  | 2, 2 => 0x40800822e0004411700445c15d77f
  | 2, 3 => 0x225cb82baefe445dd77f15ddfd7fffff
  | 2, 4 => 0x2effffaffffffddffffff7fffffffffff
  | 2, 5 => 0x7ffffffffffffffffffffffffffffffff
  | _, _ => 0
private def bitHasMask : Nat → Nat → Nat
  | 0, 0 => 0xaa0aa02a8002aaa2a2aaaaaaaa
  | 0, 1 => 0x2cc4ccab30000ccc0c330c30ccc
  | 0, 2 => 0x20f00f003c2aab0f0b0bc30c30f0
  | 0, 3 => 0x14b00900cc03333f00c0c03f03f00
  | 0, 4 => 0x18c00e00f003c3c000ff003ffc000
  | 0, 5 => 0x1f000fff0003fc0000ffffc000000
  | 0, 6 => 0x1ffff0000003ffffff00000000000
  | 0, 7 => 0x1ffffffffffc00000000000000000
  | 1, 0 => 0xaaaaa8154aa2a82aaa2aaaaa
  | 1, 1 => 0xa540a8cc3330598ccb300ccc330ccc
  | 1, 2 => 0x1532f0c3c11e0f03c2b0f0bc30f0
  | 1, 3 => 0x2c999c300fc0260100c033f00c03f00
  | 1, 4 => 0x30e1e03ff0003801ff003c000ffc000
  | 1, 5 => 0x3f01ffc000003ffe00003ffff000000
  | 1, 6 => 0x3ffe000000003fffffffc0000000000
  | 1, 7 => 0x3fffffffffffc000000000000000000
  | 2, 0 => 0x55555542aa82aaaaaaaaaaaaaaa
  | 2, 1 => 0x554a95186199883328ccc030330c30ccc
  | 2, 2 => 0x18132661861e033c030f0cc33c30c30f0
  | 2, 3 => 0x19c007e07e013c033f00f03c03f03f00
  | 2, 4 => 0x61e0387ff8001c003c000ffc003ffc000
  | 2, 5 => 0x7e003f8000001fffc0000fffffc000000
  | 2, 6 => 0x7fffc00000001ffffffff000000000000
  | 2, 7 => 0x7fffffffffffe00000000000000000000
  | _, _ => 0
private def ghEdges : Nat → List (Nat × Nat)
  | 0 => [(0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (3, 5), (3, 7), (4, 6), (4, 7), (5, 6)]
  | 1 => [(0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 6), (2, 7), (3, 4), (3, 6), (4, 5), (5, 7), (6, 7)]
  | 2 => [(0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 6), (3, 5), (3, 7), (4, 6), (5, 7), (6, 7)]
  | _ => []
private def hcompEdges : Nat → List (Nat × Nat)
  | 0 => [(0, 1), (0, 2), (1, 7), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (5, 7), (6, 7)]
  | 1 => [(0, 1), (0, 2), (1, 6), (1, 7), (2, 4), (2, 5), (3, 5), (3, 7), (4, 6), (4, 7), (5, 6)]
  | 2 => [(0, 1), (0, 2), (0, 3), (1, 6), (1, 7), (2, 5), (2, 7), (3, 4), (3, 6), (4, 5), (4, 7), (5, 6)]
  | _ => []
private def compatEdgeAll : Nat → Nat
  | 0 => 0xff0ff03fc003fff3f3ffffffff00000003ff1ff0ffc003ffffffffffffff00000004ff6ff33fc03ffff3f3ffffffff0000000f0ff0ffc3c03fffffffffffffff0000000fffffffffc03fffffffffffffff00000030ff0ff03fc3c3ffffffffffffff00000073ff1ff0ffc3c3ffffffffffffff000000b4336ff33fffff333fffff3ff3ff000000b4ff6ff33fffffffffffffffffff000001dd01f05fc17ffd111ffcffffff3f000001dd03f0ffc3ffff333ffcffffff3f000001df05f05fc17ffd555fffffffffff000001df0ff0ffc3ffffffffffffffffff000001fd11f55fd57ffd111fffffffffff000001fd33ffffffffff333fffffffffff000001ff55f55fd57ffd555fffffffffff000001ffffffffffffffffffffffffffff00000030ff0ff03fccfffff3f3ffffffff00000073ff1330ffffffffff3ccf3cffff00000073ff1ff0ffffffffffffffffffff000000b4ff6ff33fccfffff3f3ffffffff000001df05b01fc17ffff3fd1c47ffff3f000001df0fb03fc3fffff3ff3ccfffff3f000001df05f05fc17ffffffd5d57ffffff000001df0ff0ffc3ffffffffffffffffff000001ff55b11fd57ffffffd1c47ffffff000001ffffb33fffffffffff3ccfffffff000001ff55f55fd57ffffffd5d57ffffff000001ffffffffffffffffffffffffffff00000030ff0ff03fffff3fff3fff3cf3ff00000030ff0ff03fffffffffffffffffff00000073ff1ff0ffffffffff3fff3cffff00000073ff1ff0ffffffffffffffffffff000000b4ff6ff33fffff3fffffff3ff3ff000000b4ff6ff33fffffffffffffffffff000001df05f05fc17ffff3fffcffffff3f000001df0ff0ffc3fffff3fffcffffff3f000001df05f05fc17fffffffffffffffff000001df0ff0ffc3ffffffffffffffffff000001ff55f55fd57fffffffffffffffff000001ffffffffffffffffffffffffffff000001ff55f55fd57fffffffffffffffff000001ffffffffffffffffffffffffffff00000003ff6fffffc000fff0f3fcf3cfff00000003ff6fffffc003fff3f3ffffffff00000003ffffffffc003fff4fffcf3ffff00000003ffffffffc003ffffffffffffff0000000fff6fffffc01cfff3f3fcffcfff0000000fff6fffffc03ffff3f3ffffffff0000000fffffffffc03fffffffffffffff0000000fffffffffc03fffffffffffffff00000073ffffffffc1c0fff4f7fcf3cfff00000073ffffffffc3c3ffffffffffffff00000073ffffffffc3c3fff4fffcf3ffff00000073ffffffffc3c3ffffffffffffff000001ff55ffffffdddc5557f7fc5fc5ff000001ffffffffffdddcfff7f7fcffcfff000001fd11fff77ffffd111ffffd1fd1ff000001fd33fff77fffff333fffff3ff3ff000001ff55fffffffffd555ffffd5fd5ff000001ffffffffffffffffffffffffffff000001fd11f3ffcffffd111ffcffffff3f000001fd33f3ffcfffff333ffcffffff3f000001ff55fffffffffd555fffffffffff000001ffffffffffffffffffffffffffff000001fd11fffffffffd111fffffffffff000001fd33ffffffffff333fffffffffff000001ff55fffffffffd555fffffffffff000001ffffffffffffffffffffffffffff000000bfff6fffffc4d4fff0f3fcf3cfff000000bfff6fffffccfffff3f3ffffffff000001fffff55fffd7d7fff45d54517fff000001ffffffffffd7d7fff4fffcf3ffff000001ffffb115fffffffffd1c45147fff000001ffffb335ffffffffff3ccf3cffff000001fffff55ffffffffffd5d55557fff000001ffffffffffffffffffffffffffff000000bfff6fffffccdcfff3f3fcffcfff000000bfff6fffffccfffff3f3ffffffff000001ff3fb11fcffffff3fd1c47ffff3f000001ff3fb33fcffffff3ff3ccfffff3f000001fffff55ffffffffffd5d57ffffff000001ffffffffffffffffffffffffffff000001ffffb11ffffffffffd1c47ffffff000001ffffb33fffffffffff3ccfffffff000001fffff55ffffffffffd5d57ffffff000001ffffffffffffffffffffffffffff000001ffffffffffd5d45ff457fc5145ff000001ffffffffffd5d4fff4f7fcf3cfff000001fdffbff57ffffd1ffd1ffd1451ff000001fdffbff57fffff3fff3fff3cf3ff000001fffffffffffffd5ffd5ffd5555ff000001ffffffffffffffffffffffffffff000001ffffffffffd7d7fff45ffc517fff000001ffffffffffd7d7fff4fffcf3ffff000001ffffbff5fffffffffd1ffd147fff000001ffffbff5ffffffffff3fff3cffff000001fffffffffffffffffd5ffd557fff000001ffffffffffffffffffffffffffff000001ffffffffffdddc5ff7f7fc5fc5ff000001ffffffffffdddcfff7f7fcffcfff000001fdfffff77ffffd1ffffffd1fd1ff000001fdfffff77fffff3fffffff3ff3ff000001fffffffffffffd5ffffffd5fd5ff000001ffffffffffffffffffffffffffff000001ff3ff3ffcffffff3fffcffffff3f000001ff3ff3ffcffffff3fffcffffff3f000001ffffffffffffffffffffffffffff000001ffffffffffffffffffffffffffff000001ffffffffffffffffffffffffffff000001ffffffffffffffffffffffffffff000001ffffffffffffffffffffffffffff000001ffffffffffffffffffffffffffff
  | 1 => 0xfffffc1feff3fc3fff3fffff0000000003fffffc7ffffffc3fffffffff0000000003ffcffd866ff3fff333fff3ff0000000003fffffd9feff3ffffffffffff0000000003ffffffa67ffffff333ffffff0000000003ffffffffffffffffffffffff00000007fcfffffd9feff3fcffff3fffff0000001fff33fffffff33fffffffccffff0000001fffffffffffffffffffffffffff0000001f7fffcffd9feff3fff3fffff3ff0000001ffffffffd9feff3ffffffffffff0000001fffffffffffffffffffffffffff0000001fffffffffffffffffffffffffff000007e0000f3c3c7feffffc0fff3fcfff000007e000fffffc7feffffc3fff3fffff00000fe0010f3c3c7ffffffc3fffffffff00000fe003fffffc7ffffffc3fffffffff00000fe0010f3c3ffffffffdcfff7fcfff00000ee003ffcfffa67ff7fff333fff3ff00000fe003ffffffffffffffffffffffff00000fe0010f3c3fa673fcfff333cfff3f00000fe0010f3c3fffffffffffffffffff00000fe003ffffffa67ffffff333ffffff00000fe003ffffffffffffffffffffffff0001f7e2cc0f3c3dffeffffccfff3fcfff0001f7e7fcfffffdffeffffcffff3fffff0003fbeacd011417e7f11cffff3fc47f3f0003fbeacd033c3fe7f33cffff3fccff3f0003ffeacd051417fff55fffffffd57fff0003ffeacd0f3c3fffffffffffffffffff0003fbffff115557fff11fffffffc47fff0003fbffff33fffffff33fffffffccffff0003ffffff555557fff55fffffffd57fff0003ffffffffffffffffffffffffffffff0003ffeacd051417fffffffdc5ff7fc5ff0003ffeacd0f3c3ffffffffdcfff7fcfff00037eff7f554557bffff7ffd1ffffd1ff00037eff7fffcfffbffff7fff3fffff3ff0003ffffff555557ffffffffd5ffffd5ff0003ffffffffffffffffffffffffffffff0003ffeacd051417e7f3fcffff3fcfff3f0003ffeacd0f3c3fe7f3fcffff3fcfff3f0003ffeacd051417ffffffffffffffffff0003ffeacd0f3c3fffffffffffffffffff0003ffffff555557ffffffffffffffffff0003ffffffffffffffffffffffffffffff0003ffffff555557ffffffffffffffffff0003ffffffffffffffffffffffffffffff00003661fcfffffc1feff3fc3fff3fffff0000ffe1fffffffc61f0fc3c3fffffffff0000ffe1fffffffc7ffffffc3fffffffff0001167f57ffcffd866ff3fff333fff3ff0001367ffffffffd9feff3ffffffffffff00035fff573ffcfea0305c17d111cfff3f00035fff573ffcfea070fc3ff333cfff3f0003fffffffffffee0b05c17d555ffffff0003fffffffffffee1f0fc3fffffffffff00035fff57ffffffa2355d57d111ffffff00035fff57ffffffa67ffffff333ffffff0003ffffffffffffeab55d57d555ffffff0003ffffffffffffffffffffffffffffff00013667fcfffffd9feff3fcffff3fffff0003fbffdf11fcfee0b01c17ff3fc47f3f0003fbffdf33fcfee1f03c3fff3fccff3f0003ffffff55fffee0b05c17ffffd57fff0003fffffffffffee1f0fc3fffffffffff0003fbffff11ffffeab11d57ffffc47fff0003fbffff33fffffff33fffffffccffff0003ffffff55ffffeab55d57ffffd57fff0003ffffffffffffffffffffffffffffff0001367f7fffcffd9feff3fff3fffff3ff0001367ffffffffd9feff3ffffffffffff0003ffffdf3ffcfee0b05c17ff3fcfff3f0003ffffdf3ffcfee1f0fc3fff3fcfff3f0003fffffffffffee0b05c17ffffffffff0003fffffffffffee1f0fc3fffffffffff0003ffffffffffffeab55d57ffffffffff0003ffffffffffffffffffffffffffffff0003ffffffffffffeab55d57ffffffffff0003ffffffffffffffffffffffffffffff0000f7e0fcff3ffc7feffffc0fff3fcfff0000f7e1fcfffffc7feffffc3fff3fffff0000ffe1fffffffc7ffffffc3fffffffff0000ffe1fffffffc7ffffffc3fffffffff0003ffeefdff17ffeabffffdc5557fc5ff0003ffeefdff3ffffffffffdcfff7fcfff00035eff57ff47ffa23ff7ffd111ffd1ff00035eff57ffcfffa67ff7fff333fff3ff0003ffffffff57ffeabfffffd555ffd5ff0003ffffffffffffffffffffffffffffff00035fff573ffcffa233fcffd111cfff3f00035fff573ffcffa673fcfff333cfff3f0003ffffffffffffeabfffffd555ffffff0003ffffffffffffffffffffffffffffff00035fff57ffffffa23fffffd111ffffff00035fff57ffffffa67ffffff333ffffff0003ffffffffffffeabfffffd555ffffff0003ffffffffffffffffffffffffffffff0001f7e6fcff3ffdffeffffccfff3fcfff0001f7e7fcfffffdffeffffcffff3fffff0003fbffdf11fcffe7f11cffff3fc47f3f0003fbffdf33fcffe7f33cffff3fccff3f0003ffffff55fffffff55fffffffd57fff0003ffffffffffffffffffffffffffffff0003fbffff11fffffff11fffffffc47fff0003fbffff33fffffff33fffffffccffff0003ffffff55fffffff55fffffffd57fff0003ffffffffffffffffffffffffffffff0003ffeefdff17fffffffffdc5ff7fc5ff0003ffeefdff3ffffffffffdcfff7fcfff00037eff7fff47ffbffff7ffd1ffffd1ff00037eff7fffcfffbffff7fff3fffff3ff0003ffffffff57ffffffffffd5ffffd5ff0003ffffffffffffffffffffffffffffff0003ffffdf3ffcffe7f3fcffff3fcfff3f0003ffffdf3ffcffe7f3fcffff3fcfff3f0003ffffffffffffffffffffffffffffff0003ffffffffffffffffffffffffffffff0003ffffffffffffffffffffffffffffff0003ffffffffffffffffffffffffffffff0003ffffffffffffffffffffffffffffff0003ffffffffffffffffffffffffffffff
  | 2 => 0x679fffe3ccc3ffffcfccf3cffff00000007fffffe3ffc3fffffffffffffff00000007fffe7f4c0fcf0ffcfccfffff3f00000007ffffffcc3fcf0fffffffffffff00000007ffffff7ccffffffcfccfffffff00000007ffffffffffffffffffffffffff000002f81981fe3ffc33fffcffff3cf3ff000003f81f81fe3ffc3fffffffffffffff000002fe79fffe3ffc3ffffcffff3cffff000003fffffffe3ffc3fffffffffffffff000003f81f81ffcc3fcf0f3fcffcffcfff000003f81f81fffffdf3ffffffff3ff3ff000003f81f81ffffffffffffffffffffff000003bffffe7fcc3fcf0ffffcffffff3f000003ffffffffcc3fcf0fffffffffffff000003ffffffffffffffffffffffffffff000003ffffffffffffffffffffffffffff001ffc01e7ffffffffffff33fffcf3ffff000bfc0679ffff7ccd7ffffcfccf3cffff001ffc07ffffffffffffffffffffffffff001fdc07fffe7f7ccfff3ffcfccfffff3f001ffc07ffffffffffffffffffffffffff001ffc07ffffff7ccffffffcfccfffffff001ffc07ffffffffffffffffffffffffff07e63df80280abcfffcfff114ffc514fff07e63df80781ffcfffcfff33cffcf3cfff03e23ef80880ab7ffd73ff547ffd1473ff03e23ef81981ff7ffd73fffcffff3cf3ff07e63ff80a80abffffffff557ffd557fff07e63ff81f81ffffffffffffffffffffff07fffdf8a2aaabffffffff117ffc517fff07fffdf9e7ffffffffffff33fffcf3ffff03ebfefa28aaab7ffd7fff547ffd147fff03ebfefe79ffff7ffd7ffffcffff3cffff07fffffaaaaaabffffffff557ffd557fff07ffffffffffffffffffffffffffffffff07e63ff80a80abcfffcfff3fcffcffcfff07e63ff81f81ffcfffcfff3fcffcffcfff07e63ff80a80abfffdf3ffffffff3ff3ff07e63ff81f81fffffdf3ffffffff3ff3ff07e63ff80a80abffffffffffffffffffff07e63ff81f81ffffffffffffffffffffff06ffdfbaaaaa2bfcffff3ffffcffffff3f06ffdfbffffe7ffcffff3ffffcffffff3f07fffffaaaaaabffffffffffffffffffff07ffffffffffffffffffffffffffffffff07fffffaaaaaabffffffffffffffffffff07ffffffffffffffffffffffffffffffff07fffffaaaaaabffffffffffffffffffff07ffffffffffffffffffffffffffffffff01e1fffffffffe03fc3fff0fc3ffffffff00a1feae79fffe3ccc3ffffcfccf3cffff01e1fffffffffe3ffc3fffffffffffffff067ecff9ff9ffec017c505054154ffcfff067ecff9ff9ffec03fcf0f0fc3fcffcfff07fffffffffffec157d555054157ffffff07fffffffffffec3ffffff0fc3ffffffff023eceaffffe7f4407c505545447ffff3f023eceaffffe7f4c0fcf0ffcfccfffff3f067ecfffffffffc417c505555557ffffff067ecfffffffffcc3fcf0fffffffffffff02bffeafffffff5447d555545447ffffff02bffeafffffff7ccffffffcfccfffffff07ffffffffffffd557d555555557ffffff07ffffffffffffffffffffffffffffffff01e17efe79e7fe3ffc33fffcffff3cf3ff01e1fffffffffe3ffc3fffffffffffffff01e1fefe79fffe3ffc3ffffcffff3cffff01e1fffffffffe3ffc3fffffffffffffff067ecff9ff9fffc417c5053fcffcffcfff067ecff9ff9fffcc3fcf0f3fcffcffcfff07ef7ffe7fe7ffd555d155ffffff3ff3ff07ef7ffe7fe7fffffdf3ffffffff3ff3ff07ffffffffffffd557d555ffffffffffff07ffffffffffffffffffffffffffffffff067ecfbffffe7fc417c505fffcffffff3f067ecfbffffe7fcc3fcf0ffffcffffff3f067ecfffffffffc417c505ffffffffffff067ecfffffffffcc3fcf0fffffffffffff07ffffffffffffd557d555ffffffffffff07ffffffffffffffffffffffffffffffff07ffffffffffffd557d555ffffffffffff07ffffffffffffffffffffffffffffffff07fefdf8a29ffec157cfff014154514fff07fefdf9e79ffec3ffcfff03c3fcf3cfff07fffffaaafffec157ffff054155557fff07fffffffffffec3ffffff0fc3ffffffff07fffdf8a2ffffd557ffff115554517fff07fffdf9e7ffffffffffff33fffcf3ffff02abfeaa28ffff54457fff545445147fff02abfeae79ffff7ccd7ffffcfccf3cffff07fffffaaaffffd557ffff555555557fff07ffffffffffffffffffffffffffffffff07fefff9ff9ffec157cfff054154ffcfff07fefff9ff9ffec3ffcfff0fc3fcffcfff07fffffffffffec157ffff054157ffffff07fffffffffffec3ffffff0fc3ffffffff02bfdeaffffe7f5447ff3f545447ffff3f02bfdeaffffe7f7ccfff3ffcfccfffff3f07ffffffffffffd557ffff555557ffffff07ffffffffffffffffffffffffffffffff02bffeafffffff5447ffff545447ffffff02bffeafffffff7ccffffffcfccfffffff07ffffffffffffd557ffff555557ffffff07ffffffffffffffffffffffffffffffff07fefdf8a29fffcfffcfff114ffc514fff07fefdf9e79fffcfffcfff33cffcf3cfff03eb7efa28e7ff7ffd73ff547ffd1473ff03eb7efe79e7ff7ffd73fffcffff3cf3ff07fffffaaaffffffffffff557ffd557fff07ffffffffffffffffffffffffffffffff07fffdf8a2ffffffffffff117ffc517fff07fffdf9e7ffffffffffff33fffcf3ffff03ebfefa28ffff7ffd7fff547ffd147fff03ebfefe79ffff7ffd7ffffcffff3cffff07fffffaaaffffffffffff557ffd557fff07ffffffffffffffffffffffffffffffff07fefff9ff9fffcfffcfff3fcffcffcfff07fefff9ff9fffcfffcfff3fcffcffcfff07ef7ffe7fe7fffffdf3ffffffff3ff3ff07ef7ffe7fe7fffffdf3ffffffff3ff3ff07ffffffffffffffffffffffffffffffff07ffffffffffffffffffffffffffffffff06ffdfbffffe7ffcffff3ffffcffffff3f06ffdfbffffe7ffcffff3ffffcffffff3f07ffffffffffffffffffffffffffffffff07ffffffffffffffffffffffffffffffff07ffffffffffffffffffffffffffffffff07ffffffffffffffffffffffffffffffff07ffffffffffffffffffffffffffffffff07ffffffffffffffffffffffffffffffff
  | _ => 0
private def compatNonEdgeAll : Nat → Nat
  | 0 => 0xea0ea03a8002aea2a3aaaaaaea00000000ea0ea03a8002aea2a3aaaaaaea00000000ea0ea03a8002aea2a3aaaaaaea0000000200400a800002e002e002ebae0000000000000000000002a002a002aaaa0000000000e00ea03800020e02a3aa0820e000000000e00ea03800020e02a3aa0820e000000020000fa0002aa8000babeb0c000000000000000ea00000000002a3aa080000000001cc00f00f003f3c000ffc03ffc000000001cc00f00f003f3c000ffc03ffc000000001cc00f00f003f3c000ffc03ffc0000000000000400a0000000002e002eb8000000001c000f000003f28000ffc030c000000000000000000002a28000ba8030c0000000001c000f000003f28000ffc030c0000000000000000000000000002a00208000000000000ea0e00380002aea203820820e000000020fa0000002aabafa8080300300000000000ea0000000002aea0000200200000000000ea0e00380002aea203820820e0000001cf00900cc03f3ff00c0c03f03f00000001cf00900cc03f3ff00c0c03f03f00000001cf00900cc03f3ff00c0c03f03f0000000002000008800002e0000002e02e00000001cf000000003f3ff008080300300000000000000000002a2ba0080803003000000001cf000000003f3ff008080300300000000000000000000002a000000200200000000020f00f003c2aab0f0b0bc30c30f000000000e00e003800020e0203820820e000000020f00000002aab0f08080300300000000000e000000000020e00000200200000000020000f00002aa8000b0bc30c000000000000000e0000000000020382080000000001cc00900c003f3c000c0c03f00000000001cc00900c003f3c000c0c03f00000000001cc00900c003f3c000c0c03f000000000000000000800000000000002e00000000001c0000000003f280008080300000000000000000000002a2800080803000000000001c0000000003f2800080803000000000000000000000000000000000200000000000002ee4eeabb8000ccc0c330c30ccc00000000ea0ea03a80008c8083208208c800000002ee4eeabb8000ccc0c330c30ccc00000000ea0ea03a80008c8083208208c800000002ee4eeabb8000ccc0c330c30ccc00000000ea0ea03a80008c8083208208c80000000200400a800000c000c000c30c00000000000000000000008000800082080000000002ee4eeabb80000000c33000000000000000e00ea03800000000832000000000000002ee4eeabb80000000c33000000000000000e00ea038000000008320000000000001fc00ffff0000000000c33000000000000000004eea0000000000c330000000000001f000fff0003fc0000ffffc00000000000020000fa0002a80000babe8000000000001f000fff00000000000c33000000000000000000ea000000000008320000000000001cc00f00f003f00000ffc00000000000001cc00f00f003f00000ffc00000000000001cc00f00f0000000000c0000000000000000000400a0000000000c000000000000001c000f000003f00000ffc0000000000000000000000002a00000ba800000000000001c000f0000000000000c000000000000000000000000000000000800000000000000002ee4eeabb8000ccc0000000000000000000ea0e003800008c800000000000000001ffff900cc00000ccc0000000000000000002ee0008800000ccc00000000000000001ffff0000003ffffff0000000000000000020fa0000002aabafa00000000000000001ffff0000000000ccc0000000000000000000ea00000000008c80000000000000000002ee4eeabb8000ccc0000000000000000000ea0e003800008c800000000000000001cf00900cc03f3ff0000000000000000001cf00900cc03f3ff0000000000000000001cf00900cc00000c000000000000000000002000008800000c0000000000000000001cf000000003f3ff000000000000000000000000000002a2ba0000000000000000001cf000000000000c00000000000000000000000000000000080000000000000000001ffffffffffc0000000000000000000000002ee4eeabb800000000000000000000001f0f00f003c3fc00000000000000000000020f00f003c2a8000000000000000000001f0f00f003c00000000000000000000000000e00e0038000000000000000000000001ffff900cc000000000000000000000000002ee000880000000000000000000000001f0f00000003fc00000000000000000000020f00000002a8000000000000000000001f0f000000000000000000000000000000000e0000000000000000000000000000001fc00ffff0000000000000000000000000000004eea00000000000000000000000001f0000f00003fc00000000000000000000020000f00002a8000000000000000000001f0000f000000000000000000000000000000000e0000000000000000000000000001cc00900c003f0000000000000000000001cc00900c003f0000000000000000000001cc00900c000000000000000000000000000000000800000000000000000000000001c0000000003f000000000000000000000000000000002a0000000000000000000001c0000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x20eaaba81d4ea3a82aea3aaaea0000000020eaaba81d4ea3a82aea3aaaea0000001532fac3c11e0fa3c2b0f0beb0f00000000020ea83801c0ea38020e03aa0e00000001532fac3c11e0fa3c2b0f0beb0f00000000020ea83801c0ea38020e03aa0e00000000020e083801d4e03802aea3820e0000000153200c0011f400002bafa80300000000000200080001d4000002aea0020000000001532f0c3c11e0f03c2b0f0bc30f00000000020e083801c0e038020e03820e0000000153200c0011e000002b0f080300000000000200080001c00000020e00020000000a540a8cc33305dceebb80ccc330ccc0000000020c823201d4ea3a808c83208c80000a540a8cc33305dceebb80ccc330ccc0000000020c823201d4ea3a808c83208c80000a54000cc00005dceebb800003300000000001402fa00011e0fa3c28000be80000000000000c800001c0ea38000003200000003fffe03ff0003ffffffffc000ffc0000000a54000cc00005dceebb800003300000000001402fa00011e0fa3c28000be80000000000000c800001c0ea38000003200000000a540a80000005dceebb80ccc00000000000000200000001d4e038008c80000000003f99ffc000003fff00c03ffff0000000003f99ffc000003fff00c03ffff0000000003f980a8000003fff00c000ccc0000000000a100a80000005dc008000ccc0000000003f01ffc000003ffe00003ffff00000000000015300000011f400002bafa0000000003f000a8000003ffe000000ccc00000000000000200000001d40000008c80000000003ffe000000003fffffffc00000000000000a540000000005dceebb800000000000003001e000000039e0f03c3c00000000000000014000000011e0f03c2800000000000030000000000039e0f03c0000000000000000000000000001c0e038000000000000003f99e00000003fff00c03c0000000000003f99e00000003fff00c03c0000000000003f98000000003fff00c0000000000000000a100000000005dc0080000000000000003001e000000039e000003c00000000000000014000000011e000002800000000000030000000000039e000000000000000000000000000000001c00000000000000000000000020eaaba8190c832008c83208c80000a540a8eebbb8400008000c00000c000000000020eaaba80000000008000008000000001532fac3c1000fa0028000be80000000000020ea8380000c800000003200000003fffffffffffe001000030000c000000003fffffffffffe001000030000c000000003fffffffffffc0000000000000000000000a540a8eebbb800000000000000000000030e1f33ffc3c2001000030000c000000000001532fac3c000000002000080000000030e1f33ffc3c00000000000000000000000000020ea83800000000000000000000000000020e08380190c030008c83000c00003f99fff00fc0260100c033f00c03f000003f99fff00fc0260100c033f00c03f000003f99fff00fc00400008000c00000c000000a100a800b800400008000c00000c000003f01ffe00c002600000033f00803000000000153200c000000000023a008030000003f01ffe00c000400000000c0000000000000000200080000000000008000000000000001532f0c3c1000f00028000bc00000000000020e08380000c000000003000000003f99fff00fc02001000030000c000000003f99fff00fc02001000030000c000000003f99fff00fc000000000000000000000000a100a800b8000000000000000000000003001f3200c002000000030000800000000000153200c0000000000200008000000003001f3200c00000000000000000000000000000200080000000000000000000000000a540a8cc3330598ccb300ccc330ccc0000000020c82320190c832008c83208c80000a540a8cc3330400008000c00000c000000000020c823200000000008000008000003ffe000cc0000000cc00000003300000000a54000cc0000000cc000000033000000030e1e03ff0003801ff003c000ffc0000000001402fa0001000fa0028000be800000030e0000cc0000000cc00000003300000000000000c80000000c800000003200000003fffe03ff0002001000030000c000000003fffe03ff0002001000030000c000000003ffe000cc00000000000000000000000000a54000cc000000000000000000000000030e1e03ff0002001000030000c000000000001402fa000000000002000080000000030e0000cc00000000000000000000000000000000c800000000000000000000000000a540a8000000598ccb300ccc0000000000000020000000190c030008c80000000003f99ffc00000260100c033f000000000003f99ffc00000260100c033f000000000003f980a8000000400008000c000000000000a100a8000000400008000c000000000003f01ffc000002600000033f000000000000001530000000000000023a000000000003f000a8000000400000000c0000000000000000200000000000000008000000000003ffe000000000000cc00000000000000000a54000000000000cc00000000000000003001e00000003800f0003c0000000000000001400000001000f000280000000000003000000000000000c000000000000000000000000000000000c000000000000000003f99e000000020010000300000000000003f99e000000020010000300000000000003f980000000000000000000000000000000a100000000000000000000000000000003001e00000002000000030000000000000000140000000000000002000000000000030000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x100075575543aa83aaaeabaabaabaaa000000055555542aa82aaaaaaaaaaaaaaa0019c007f57e013c033f00fabc03fabf0000108005d55c0028022e00aaa802eaae000001000755740038003a00eab803aaba000000000555540028002a00aaa802aaaa00018132661861e03be830f0eebbeb0c30f0010020441041c02ba820e0aaabaa0820e0000100061061403aa830a0eabaab0830a0000000041041402aa820a0aaaaaa0820a005540155d70000abba8000ababbaeb8000018002661800003be80000eebbeb0c0000010000441000002ba80000aaabaa08000000180007f500013c030000fabc03fa800000100005d5000028020000aaa802ea80000000000610000038000000eab8030800000000000410000028000000aaa802080000001080018018002aaa2eaa000000c00c00000100074074003aa83aaae03803a03a00000000010010002aa82aaa0000008008000019c007e07e013c033f00f03c03f03f000010800180180028022e00000000c00c000001000740740038003a00e03803a03a000000000100100028002a0000000080080007fffd50000001ffffffff0303300000000554a950000000abbaaeee03033000000007e133f8000001fffc30f0fffffc000000018132600000003be830f0eebbe800000007e13150000001fffc30f0030330000000010020400000002ba820e002032000000007fffc00000001ffffffff000000000000001080000000002aaa2eaa00000000000007e13000000001fffc30f0f03c00000000000100000000003aa830a0e0380000000007e13000000001fffc30f0000000000000000000000000002aa820a000000000000007fe0150000001ffffc00003033000000005540150000000abba800003033000000007e003f8000001fffc0000fffffc000000018002600000003be80000eebbe800000007e00150000001fffc0000030330000000010000400000002ba80000020320000000061e0000000001fc03c000f03c00000000001800000000013c030000f03c00000000061e0000000001fc03c000000000000000001000000000002802000000000000000006000000000001fc000000f03c000000000000000000000038000000e0380000000006000000000001fc0000000000000000000000000000000028000000000000000000010020455555d4030000c00003000000c000010007557554328030a0c832830830a0000000055555540200008000020000008007fffffffffffe80028000030000c300000554a955d75ddc80028000030000c3000007fffffffffffe00000000000000000000010020455555d400000000000000000000061fc387fffe01c003c000ffc003ffc0000019c007f57e0100030000fa8003fa8000061fc387fffe0080028000030000c3000000108005d55c0000020000020000c20000061fc387fffe0000000000cc00030c00000001000755740000000000c80003080000061fc387fffe00000000000000000000000000000555540000000000000000000000018132661861e033c030f0cc33c30c30f0010020441041c0030000c00003000000c000010006106140328030a0c832830830a0000000041041400200008000020000008007fe03ffff800080028000030000c3000005540155d7000080028000030000c3000007e003fe18000000000000cc00030c00000180026618000000000000cc00030c000007e003fe180000000000000000000000000100004410000000000000000000000000061e0387ff8001c003c000ffc003ffc00000180007f5000100030000fa8003fa8000061e0387ff800080028000030000c3000000100005d5000000020000020000c200000600038618000000000000cc00030c00000000000610000000000000c800030800000600038618000000000000000000000000000000041000000000000000000000000007fffd5186199883328ccc030330c30ccc0554a95186199883328ccc030330c30ccc07fffd51861998030000c00003000000c001002041041190030000c00003000000c007fffc0180180083328ccc000000c00c000010800180180002220c88000000c00c0007fffc07e07e0033c030f0c0300300300000010007407400328030a0c0300300300007fffc01801800030000c0000000000000000000010010000200008000000000000007fffd5186199880028000030000c300000554a95186199880028000030000c3000007fffd51861998000000000000000000000100204104119000000000000000000000061fc007e07e01c003c000f00003f000000019c007e07e0100030000f00003f00000061fc00180180080028000000000c000000010800180180000020000000000c00000061fc007e07e0000000000c000030000000001000740740000000000c00003000000061fc00180180000000000000000000000000000010010000000000000000000000007fffd5000000083328ccc0303300000000554a95000000083328ccc03033000000007e133f800000033c030f0cc33c00000000181326000000033c030f0cc33c000000007e13150000000030000c000030000000001002040000000030000c000030000000007fffc0000000083328ccc0000000000000010800000000002220c8800000000000007e1300000000033c030f0c0300000000000010000000000328030a0c0300000000007e13000000000030000c0000000000000000000000000000200008000000000000007fe015000000080028000030000000000055401500000008002800003000000000007e003f800000000000000cc00000000000180026000000000000000cc000000000007e00150000000000000000000000000000100004000000000000000000000000000061e0000000001c003c000f000000000000018000000000100030000f00000000000061e00000000008002800000000000000000100000000000000200000000000000000600000000000000000000c000000000000000000000000000000000c0000000000006000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def compatEdgeMask (hi i : Nat) : Nat := (compatEdgeAll hi >>> (136 * i)) &&& validAllMask hi
private def compatNonEdgeMask (hi i : Nat) : Nat := (compatNonEdgeAll hi >>> (136 * i)) &&& validAllMask hi
private def compatPairMask (hi ai u prev kPrev : Nat) : Nat :=
  if modelAAdj ai prev u then compatEdgeMask hi kPrev else compatNonEdgeMask hi kPrev

private def badEdgeMask (hi m : Nat) : Nat :=
  (ghEdges hi).foldl (fun acc e =>
    if m.testBit e.1 && m.testBit e.2 then acc ||| (bitHasMask hi e.1 &&& bitHasMask hi e.2) else acc) 0

private def badNonEdgeMask (hi m : Nat) : Nat :=
  (hcompEdges hi).foldl (fun acc e =>
    if !m.testBit e.1 && !m.testBit e.2 then
      acc ||| ((validAllMask hi ^^^ bitHasMask hi e.1) &&& (validAllMask hi ^^^ bitHasMask hi e.2))
    else acc) 0

private def supersetMask (hi req : Nat) : Nat :=
  if req == 0 then validAllMask hi else
  (if req.testBit 0 then bitHasMask hi 0 else validAllMask hi) &&&
  (if req.testBit 1 then bitHasMask hi 1 else validAllMask hi) &&&
  (if req.testBit 2 then bitHasMask hi 2 else validAllMask hi) &&&
  (if req.testBit 3 then bitHasMask hi 3 else validAllMask hi) &&&
  (if req.testBit 4 then bitHasMask hi 4 else validAllMask hi) &&&
  (if req.testBit 5 then bitHasMask hi 5 else validAllMask hi) &&&
  (if req.testBit 6 then bitHasMask hi 6 else validAllMask hi) &&&
  (if req.testBit 7 then bitHasMask hi 7 else validAllMask hi)

private def allBitsByte (off byte : Nat) (f : Nat → Bool) : Bool :=
  if byte == 0 then true else
  (if byte &&& 15 == 0 then true else
    (if byte &&& 1 != 0 then f off else true) &&
    (if byte &&& 2 != 0 then f (off + 1) else true) &&
    (if byte &&& 4 != 0 then f (off + 2) else true) &&
    (if byte &&& 8 != 0 then f (off + 3) else true)) &&
  (if byte &&& 240 == 0 then true else
    (if byte &&& 16 != 0 then f (off + 4) else true) &&
    (if byte &&& 32 != 0 then f (off + 5) else true) &&
    (if byte &&& 64 != 0 then f (off + 6) else true) &&
    (if byte &&& 128 != 0 then f (off + 7) else true))

private def allBits32 (off word : Nat) (f : Nat → Bool) : Bool :=
  if word == 0 then true else
  allBitsByte off (word &&& 255) f &&
  allBitsByte (off + 8) ((word >>> 8) &&& 255) f &&
  allBitsByte (off + 16) ((word >>> 16) &&& 255) f &&
  allBitsByte (off + 24) ((word >>> 24) &&& 255) f

private def allBitsMask (mask : Nat) (f : Nat → Bool) : Bool :=
  if mask == 0 then true else
  allBits32 0 (mask &&& 0xffffffff) f &&
  allBits32 32 ((mask >>> 32) &&& 0xffffffff) f &&
  allBits32 64 ((mask >>> 64) &&& 0xffffffff) f &&
  allBits32 96 ((mask >>> 96) &&& 0xffffffff) f &&
  allBitsByte 128 (mask >>> 128) f

private def checkLv3 (hi ai maxSum need max4 m0 m1 m2 sum2 cov2 c42 k3 : Nat) : Bool :=
  let sz3 := valPop hi k3; let m3 := valMask hi k3
  let sum3 := sum2 + sz3; let cov3 := cov2 ||| m3
  if pop8 (need &&& (cov3 ^^^ 255)) ≤ maxSum - sum3 then
    let req4 := (need &&& (cov3 ^^^ 255)) ||| req4Ind3Fn ai m0 m1 m2 m3
    let hi4 := Nat.min max4 (maxSum - sum3)
    if pop8 req4 ≤ hi4 then
      (c42 &&& sizeLeMask hi hi4 &&& supersetMask hi req4 &&& compatPairMask hi ai 4 3 k3) == 0
    else true
  else true

private def checkLv2 (hi ai maxSum need min3 min4 max3 max4 m0 m1 sum1 cov1 c31 c41 k2 : Nat) : Bool :=
  let sz2 := valPop hi k2; let m2 := valMask hi k2
  let sum2 := sum1 + sz2; let cov2 := cov1 ||| m2
  if pop8 (need &&& (cov2 ^^^ 255)) ≤ maxSum - sum2 then
    let req3 := req3Fn ai m0 m1 m2
    let hi3 := Nat.min max3 (maxSum - sum2 - min4)
    if pop8 req3 ≤ hi3 then
      let c3 := c31 &&& sizeLeMask hi hi3 &&& supersetMask hi req3 &&& compatPairMask hi ai 3 2 k2
      if c3 == 0 then true else
      let c42 := c41 &&& sizeLeMask hi (Nat.min max4 (maxSum - sum2 - min3)) &&& compatPairMask hi ai 4 2 k2
      if c42 == 0 then true else
      allBitsMask c3 (checkLv3 hi ai maxSum need max4 m0 m1 m2 sum2 cov2 c42)
    else true
  else true

private def checkLv1 (hi ai maxSum need min2 min3 min4 max2 max3 max4 suf3 m0 sz0 c20 c30 c40 k1 : Nat) : Bool :=
  let sz1 := valPop hi k1; let m1 := valMask hi k1
  let sum1 := sz0 + sz1; let cov1 := m0 ||| m1
  if pop8 (need &&& (cov1 ^^^ 255)) ≤ maxSum - sum1 then
    let req2 := req2Fn ai m0 m1
    let hi2 := Nat.min max2 (maxSum - sum1 - suf3)
    if pop8 req2 ≤ hi2 then
      let c2 := c20 &&& sizeLeMask hi hi2 &&& supersetMask hi req2 &&& compatPairMask hi ai 2 1 k1
      if c2 == 0 then true else
      let c31 := c30 &&& sizeLeMask hi (Nat.min max3 (maxSum - sum1 - min2 - min4)) &&& compatPairMask hi ai 3 1 k1
      if c31 == 0 then true else
      let c41 := c40 &&& sizeLeMask hi (Nat.min max4 (maxSum - sum1 - min2 - min3)) &&& compatPairMask hi ai 4 1 k1
      if c41 == 0 then true else
      allBitsMask c2 (checkLv2 hi ai maxSum need min3 min4 max3 max4 m0 m1 sum1 cov1 c31 c41)
    else true
  else true

private def checkPair (hi ai : Nat) : Bool :=
  let maxSum := 35 - aEdges ai - hEdges hi
  let need := hNeed hi
  let min0 := 4 - aDeg ai 0; let min1 := 4 - aDeg ai 1; let min2 := 4 - aDeg ai 2; let min3 := 4 - aDeg ai 3; let min4 := 4 - aDeg ai 4
  let max0 := Nat.min 5 (7 - aDeg ai 0); let max1 := Nat.min 5 (7 - aDeg ai 1); let max2 := Nat.min 5 (7 - aDeg ai 2); let max3 := Nat.min 5 (7 - aDeg ai 3); let max4 := Nat.min 5 (7 - aDeg ai 4)
  let suf1 := min1 + min2 + min3 + min4; let suf2 := min2 + min3 + min4; let suf3 := min3 + min4
  let orb := aOrb0 ai
  let hi0 := Nat.min max0 (Nat.min (maxSum - suf1) ((maxSum - (if 1 ∈ orb then 0 else min1) - (if 2 ∈ orb then 0 else min2) - (if 3 ∈ orb then 0 else min3) - (if 4 ∈ orb then 0 else min4)) / orb.length))
  (repIdxs hi).all fun k0 =>
    let sz0 := valPop hi k0
    if min0 ≤ sz0 && sz0 ≤ hi0 then
      let m0 := valMask hi k0
      let c1 := sizeGeMask hi (Nat.max min1 (if 1 ∈ orb then sz0 else 0)) &&& sizeLeMask hi (Nat.min max1 (maxSum - sz0 - suf2)) &&& compatPairMask hi ai 1 0 k0
      if c1 == 0 then true else
      let c20 := sizeGeMask hi (Nat.max min2 (if 2 ∈ orb then sz0 else 0)) &&& sizeLeMask hi (Nat.min max2 (maxSum - sz0 - min1 - suf3)) &&& compatPairMask hi ai 2 0 k0
      if c20 == 0 then true else
      let c30 := sizeGeMask hi (Nat.max min3 (if 3 ∈ orb then sz0 else 0)) &&& sizeLeMask hi (Nat.min max3 (maxSum - sz0 - min1 - min2 - min4)) &&& compatPairMask hi ai 3 0 k0
      if c30 == 0 then true else
      let c40 := sizeGeMask hi (Nat.max min4 (if 4 ∈ orb then sz0 else 0)) &&& sizeLeMask hi (Nat.min max4 (maxSum - sz0 - min1 - min2 - min3)) &&& compatPairMask hi ai 4 0 k0
      if c40 == 0 then true else
      allBitsMask c1 (checkLv1 hi ai maxSum need min2 min3 min4 max2 max3 max4 suf3 m0 sz0 c20 c30 c40)
    else true

private theorem check_h0_a0 : checkPair 0 0 = true := by decide +kernel
private theorem check_h0_a1 : checkPair 0 1 = true := by decide +kernel
private theorem check_h0_a2 : checkPair 0 2 = true := by decide +kernel
private theorem check_h0_a3 : checkPair 0 3 = true := by decide +kernel
private theorem check_h0_a4 : checkPair 0 4 = true := by decide +kernel
private theorem check_h0_a5 : checkPair 0 5 = true := by decide +kernel
private theorem check_h0_a6 : checkPair 0 6 = true := by decide +kernel
private theorem check_h0_a7 : checkPair 0 7 = true := by decide +kernel
private theorem check_h0_a8 : checkPair 0 8 = true := by decide +kernel
private theorem check_h1_a0 : checkPair 1 0 = true := by decide +kernel
private theorem check_h1_a1 : checkPair 1 1 = true := by decide +kernel
private theorem check_h1_a2 : checkPair 1 2 = true := by decide +kernel
private theorem check_h1_a3 : checkPair 1 3 = true := by decide +kernel
private theorem check_h1_a4 : checkPair 1 4 = true := by decide +kernel
private theorem check_h1_a5 : checkPair 1 5 = true := by decide +kernel
private theorem check_h1_a6 : checkPair 1 6 = true := by decide +kernel
private theorem check_h1_a7 : checkPair 1 7 = true := by decide +kernel
private theorem check_h1_a8 : checkPair 1 8 = true := by decide +kernel
private theorem check_h2_a0 : checkPair 2 0 = true := by decide +kernel
private theorem check_h2_a1 : checkPair 2 1 = true := by decide +kernel
private theorem check_h2_a2 : checkPair 2 2 = true := by decide +kernel
private theorem check_h2_a3 : checkPair 2 3 = true := by decide +kernel
private theorem check_h2_a4 : checkPair 2 4 = true := by decide +kernel
private theorem check_h2_a5 : checkPair 2 5 = true := by decide +kernel
private theorem check_h2_a6 : checkPair 2 6 = true := by decide +kernel
private theorem check_h2_a7 : checkPair 2 7 = true := by decide +kernel
private theorem check_h2_a8 : checkPair 2 8 = true := by decide +kernel

private def mask8 (p : Fin 8 → Bool) : Nat :=
  (if p 0 then 1 else 0) |||
  (if p 1 then 2 else 0) |||
  (if p 2 then 4 else 0) |||
  (if p 3 then 8 else 0) |||
  (if p 4 then 16 else 0) |||
  (if p 5 then 32 else 0) |||
  (if p 6 then 64 else 0) |||
  (if p 7 then 128 else 0)

private lemma mask8_lt (p : Fin 8 → Bool) : mask8 p < 256 := by
  have h : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      ((if b0 then 1 else 0) ||| (if b1 then 2 else 0) ||| (if b2 then 4 else 0) |||
       (if b3 then 8 else 0) ||| (if b4 then 16 else 0) ||| (if b5 then 32 else 0) |||
       (if b6 then 64 else 0) ||| (if b7 then 128 else 0)) < 256 := by decide +kernel
  exact h (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)

private lemma testBit_mask8 (p : Fin 8 → Bool) (a : Fin 8) :
    (mask8 p).testBit a.val = p a := by
  have h : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (i : Fin 8),
      (((if b0 then 1 else 0) ||| (if b1 then 2 else 0) ||| (if b2 then 4 else 0) |||
        (if b3 then 8 else 0) ||| (if b4 then 16 else 0) ||| (if b5 then 32 else 0) |||
        (if b6 then 64 else 0) ||| (if b7 then 128 else 0)).testBit i.val =
        ![b0, b1, b2, b3, b4, b5, b6, b7] i) := by decide +kernel
  have hpi : p a = ![p 0, p 1, p 2, p 3, p 4, p 5, p 6, p 7] a := by
    fin_cases a <;> rfl
  unfold mask8
  rw [hpi]
  exact h (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) a

private lemma pop8_eq_card_testBit (m : Fin 256) :
    pop8 m.val = (𝒢.filter           fun a : Fin 8 => m.val.testBit a.val = true).card := by
  revert m
  decide +kernel

private lemma pop8_eq_card_testBit_nat {m : Nat} (hm : m < 256) :
    pop8 m = (𝒢.filter           fun a : Fin 8 => m.testBit a.val = true).card :=
  pop8_eq_card_testBit ⟨m, hm⟩

private lemma pop8_mask8 (p : Fin 8 → Bool) :
    pop8 (mask8 p) = (𝒢.filter           fun a : Fin 8 => p a = true).card := by
  rw [pop8_eq_card_testBit ⟨mask8 p, mask8_lt p⟩]
  congr 1
  ext a
  simp [testBit_mask8]

private lemma lt_two_pow_of_lt_256 {x k : Nat} (hx : x < 256) (hk : ¬ k < 8) : x < 2 ^ k := by
  have hk8 : 8 ≤ k := Nat.le_of_not_lt hk
  have hp : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk8
  have h256 : (256 : Nat) = 2 ^ 8 := by decide
  omega

private lemma mask8_and (p q : Fin 8 → Bool) :
    mask8 (fun a => p a && q a) = mask8 p &&& mask8 q := by
  apply 𝓈                   
  intro k
  by_cases hk : k < 8
  · have h1 := testBit_mask8 (fun a => p a && q a) ⟨k, hk⟩
    have h2 := testBit_mask8 p ⟨k, hk⟩
    have h3 := testBit_mask8 q ⟨k, hk⟩
    simp only [𝒦              ]
    exact h1.trans (by rw [h2, h3])
  · have hlt1 : mask8 (fun a => p a && q a) < 2 ^ k := lt_two_pow_of_lt_256 (mask8_lt _) hk
    have hlt2 : mask8 p < 2 ^ k := lt_two_pow_of_lt_256 (mask8_lt _) hk
    simp only [𝒦              , 𝒲                      hlt1, 𝒲                      hlt2, 𝔔             ]

private lemma mask8_or (p q : Fin 8 → Bool) :
    mask8 (fun a => p a || q a) = mask8 p ||| mask8 q := by
  apply 𝓈                   
  intro k
  by_cases hk : k < 8
  · have h1 := testBit_mask8 (fun a => p a || q a) ⟨k, hk⟩
    have h2 := testBit_mask8 p ⟨k, hk⟩
    have h3 := testBit_mask8 q ⟨k, hk⟩
    simp only [𝒶             ]
    exact h1.trans (by rw [h2, h3])
  · have hlt1 : mask8 (fun a => p a || q a) < 2 ^ k := lt_two_pow_of_lt_256 (mask8_lt _) hk
    have hlt2 : mask8 p < 2 ^ k := lt_two_pow_of_lt_256 (mask8_lt _) hk
    have hlt3 : mask8 q < 2 ^ k := lt_two_pow_of_lt_256 (mask8_lt _) hk
    simp only [𝒶             , 𝒲                      hlt1, 𝒲                      hlt2,
      𝒲                      hlt3, 𝓱            ]

private lemma mask8_xor_255 (p : Fin 8 → Bool) :
    mask8 (fun a => !p a) = mask8 p ^^^ 255 := by
  apply 𝓈                   
  intro k
  by_cases hk : k < 8
  · have h1 := testBit_mask8 (fun a => !p a) ⟨k, hk⟩
    have h2 := testBit_mask8 p ⟨k, hk⟩
    have h255 : (255 : Nat).testBit k = true := by
      have : ∀ j : Fin 8, (255 : Nat).testBit j.val = true := by decide
      exact this ⟨k, hk⟩
    simp only [𝓉              , h255, 𝔖            ]
    exact h1.trans (by rw [h2])
  · have hlt1 : mask8 (fun a => !p a) < 2 ^ k := lt_two_pow_of_lt_256 (mask8_lt _) hk
    have hlt2 : mask8 p < 2 ^ k := lt_two_pow_of_lt_256 (mask8_lt _) hk
    have hlt255 : (255 : Nat) < 2 ^ k := lt_two_pow_of_lt_256 (by decide : 255 < 256) hk
    simp only [𝓉              , 𝒲                      hlt1, 𝒲                      hlt2,
      𝒲                      hlt255]
    rfl

private lemma testBit_applyPerm8 (f : Fin 8 → Fin 8) (hf : 𝒪                  f)
    (q : Fin 8 → Bool) (a : Fin 8) :
    (applyPerm8 (fun x => if h : x < 8 then (f ⟨x, h⟩).val else 0) (mask8 q)).testBit (f a).val = q a := by
  unfold applyPerm8
  have hand : ∀ (m : Fin 256) (i : Fin 8),
      ((m.val &&& (1 <<< i.val)) != 0) = m.val.testBit i.val := by decide +kernel
  have hbit : ∀ i : Fin 8,
      ((mask8 q &&& (1 <<< i.val)) != 0) = q i := fun i => by
    rw [hand ⟨mask8 q, mask8_lt q⟩ i, testBit_mask8]
  have hb0 : (mask8 q &&& 1 != 0) = q 0 := by simpa using hbit 0
  have hb1 : (mask8 q &&& 2 != 0) = q 1 := by simpa using hbit 1
  have hb2 : (mask8 q &&& 4 != 0) = q 2 := by simpa using hbit 2
  have hb3 : (mask8 q &&& 8 != 0) = q 3 := by simpa using hbit 3
  have hb4 : (mask8 q &&& 16 != 0) = q 4 := by simpa using hbit 4
  have hb5 : (mask8 q &&& 32 != 0) = q 5 := by simpa using hbit 5
  have hb6 : (mask8 q &&& 64 != 0) = q 6 := by simpa using hbit 6
  have hb7 : (mask8 q &&& 128 != 0) = q 7 := by simpa using hbit 7
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  simp only [𝒶             , 𝓢               , one_mul]
  have hterm : ∀ i : Fin 8,
      (if q i = true then 2 ^ (f i).val else 0).testBit (f a).val =
      (q i && decide (i = a)) := by
    intro i
    by_cases hia : i = a
    · subst hia
      cases hqi : q i <;> simp [Nat.testBit_two_pow_self]
    · have hne : (f i).val ≠ (f a).val := fun h => hia (hf (Fin.ext h))
      cases hqi : q i
      · simp [hia]
      · simp [hia, hne]
  have hfn : ∀ (k : Nat) (hk : k < 8),
      (if h : k < 8 then (f ⟨k, h⟩).val else 0) = (f ⟨k, hk⟩).val := fun _ hk => dif_pos hk
  rw [hfn 0 (by omega), hfn 1 (by omega), hfn 2 (by omega), hfn 3 (by omega),
      hfn 4 (by omega), hfn 5 (by omega), hfn 6 (by omega), hfn 7 (by omega)]
  change ((((((((if q 0 = true then 2 ^ (f 0).val else 0).testBit (f a).val ||
      (if q 1 = true then 2 ^ (f 1).val else 0).testBit (f a).val) ||
      (if q 2 = true then 2 ^ (f 2).val else 0).testBit (f a).val) ||
      (if q 3 = true then 2 ^ (f 3).val else 0).testBit (f a).val) ||
      (if q 4 = true then 2 ^ (f 4).val else 0).testBit (f a).val) ||
      (if q 5 = true then 2 ^ (f 5).val else 0).testBit (f a).val) ||
      (if q 6 = true then 2 ^ (f 6).val else 0).testBit (f a).val) ||
      (if q 7 = true then 2 ^ (f 7).val else 0).testBit (f a).val) = q a
  rw [hterm 0, hterm 1, hterm 2, hterm 3, hterm 4, hterm 5, hterm 6, hterm 7]
  rcases a with ⟨a, ha⟩
  interval_cases a <;> simp

private lemma applyPerm8_lt (f : Nat → Nat) (hf : ∀ x < 8, f x < 8) (m : Nat) :
    applyPerm8 f m < 256 := by
  unfold applyPerm8
  have hlt : ∀ x, x < 8 → 1 <<< f x < 2 ^ 8 := by
    intro x hx
    rw [𝓢               , one_mul]
    exact 𝓔                    (by decide) (hf x hx)
  have h0 : (if (m &&& 1) != 0 then 1 <<< f 0 else 0) < 2 ^ 8 := by split_ifs <;> [exact hlt 0 (by omega); decide]
  have h1 : (if (m &&& 2) != 0 then 1 <<< f 1 else 0) < 2 ^ 8 := by split_ifs <;> [exact hlt 1 (by omega); decide]
  have h2 : (if (m &&& 4) != 0 then 1 <<< f 2 else 0) < 2 ^ 8 := by split_ifs <;> [exact hlt 2 (by omega); decide]
  have h3 : (if (m &&& 8) != 0 then 1 <<< f 3 else 0) < 2 ^ 8 := by split_ifs <;> [exact hlt 3 (by omega); decide]
  have h4 : (if (m &&& 16) != 0 then 1 <<< f 4 else 0) < 2 ^ 8 := by split_ifs <;> [exact hlt 4 (by omega); decide]
  have h5 : (if (m &&& 32) != 0 then 1 <<< f 5 else 0) < 2 ^ 8 := by split_ifs <;> [exact hlt 5 (by omega); decide]
  have h6 : (if (m &&& 64) != 0 then 1 <<< f 6 else 0) < 2 ^ 8 := by split_ifs <;> [exact hlt 6 (by omega); decide]
  have h7 : (if (m &&& 128) != 0 then 1 <<< f 7 else 0) < 2 ^ 8 := by split_ifs <;> [exact hlt 7 (by omega); decide]
  have hpow : (((((((if (m &&& 1) != 0 then 1 <<< f 0 else 0) |||
      (if (m &&& 2) != 0 then 1 <<< f 1 else 0)) |||
      (if (m &&& 4) != 0 then 1 <<< f 2 else 0)) |||
      (if (m &&& 8) != 0 then 1 <<< f 3 else 0)) |||
      (if (m &&& 16) != 0 then 1 <<< f 4 else 0)) |||
      (if (m &&& 32) != 0 then 1 <<< f 5 else 0)) |||
      (if (m &&& 64) != 0 then 1 <<< f 6 else 0)) |||
      (if (m &&& 128) != 0 then 1 <<< f 7 else 0) < 2 ^ 8 :=
    𝒥                 (𝒥                 (𝒥                 (𝒥                
      (𝒥                 (𝒥                 (𝒥                 h0 h1) h2) h3) h4) h5) h6) h7
  exact hpow

private lemma applyPerm8_eq_mask8 (f : Fin 8 ≃ Fin 8) (q : Fin 8 → Bool) :
    applyPerm8 (fun x => if h : x < 8 then (f ⟨x, h⟩).val else 0) (mask8 q) =
      mask8 (fun b => q (f.symm b)) := by
  apply 𝓈                   
  intro k
  by_cases hk : k < 8
  · let b : Fin 8 := ⟨k, hk⟩
    have hb : f (f.symm b) = b := f.apply_symm_apply b
    have h1 := testBit_applyPerm8 f f.injective q (f.symm b)
    rw [hb] at h1
    exact h1.trans (testBit_mask8 (fun b => q (f.symm b)) b).symm
  · have hlt1 : applyPerm8 (fun x => if h : x < 8 then (f ⟨x, h⟩).val else 0) (mask8 q) < 2 ^ k := by
      refine lt_two_pow_of_lt_256 (applyPerm8_lt _ (fun x hx => by simp [hx]) _) hk
    have hlt2 : mask8 (fun b => q (f.symm b)) < 2 ^ k := lt_two_pow_of_lt_256 (mask8_lt _) hk
    rw [𝒲                      hlt1, 𝒲                      hlt2]

private lemma hasTriGH_sound (hi : Fin 3) (m : Fin 256)
    (h : hasTriGH hi.val m.val = true) :
    ∃ a b c : Fin 8, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      m.val.testBit a.val = true ∧ m.val.testBit b.val = true ∧ m.val.testBit c.val = true ∧
      (ghRow hi.val a.val).testBit b.val = true ∧
      (ghRow hi.val a.val).testBit c.val = true ∧
      (ghRow hi.val b.val).testBit c.val = true := by
  revert h hi m
  decide +kernel

private lemma valLen_le (hi : Fin 3) : valLen hi.val ≤ 136 := by
  revert hi
  decide

private lemma validAllMask_testBit (hi : Fin 3) (k : Fin 136) (hk : k.val < valLen hi.val) :
    (validAllMask hi.val).testBit k.val = true := by
  revert hi k hk
  decide +kernel

private lemma valIdx_spec (hi : Fin 3) (m : Fin 256) (h : hasTriGH hi.val m.val = false) :
    valIdx hi.val m.val < valLen hi.val ∧
    valMask hi.val (valIdx hi.val m.val) = m.val ∧
    valPop hi.val (valIdx hi.val m.val) = pop8 m.val ∧
    valPop hi.val (valIdx hi.val m.val) ≤ 5 := by
  revert hi m h
  decide +kernel

private lemma repIdxs_spec (hi : Fin 3) (m : Fin 256) (h : (m.val, pop8 m.val) ∈ allReps hi.val) :
    valIdx hi.val m.val ∈ repIdxs hi.val := by
  revert hi m h
  decide +kernel

private lemma sizeGeMask_spec (hi : Fin 3) (lo : Fin 6) (k : Fin 136) (hk : k.val < valLen hi.val) :
    (sizeGeMask hi.val lo.val).testBit k.val = decide (lo.val ≤ valPop hi.val k.val) := by
  revert hi lo k hk
  decide +kernel

private lemma sizeLeMask_spec (hi : Fin 3) (hiB : Fin 6) (k : Fin 136) (hk : k.val < valLen hi.val) :
    (sizeLeMask hi.val hiB.val).testBit k.val = decide (valPop hi.val k.val ≤ hiB.val) := by
  revert hi hiB k hk
  decide +kernel

private lemma bitHasMask_spec (hi : Fin 3) (b : Fin 8) (k : Fin 136) (hk : k.val < valLen hi.val) :
    (bitHasMask hi.val b.val).testBit k.val = (valMask hi.val k.val).testBit b.val := by
  revert hi b k hk
  decide +kernel

private lemma ghEdges_spec (hi : Fin 3) :
    ∀ e ∈ ghEdges hi.val, e.1 < 8 ∧ e.2 < 8 ∧ (ghRow hi.val e.1).testBit e.2 = true := by
  revert hi
  decide +kernel

private lemma hcompEdges_spec (hi : Fin 3) :
    ∀ e ∈ hcompEdges hi.val, e.1 < 8 ∧ e.2 < 8 ∧ (hcompRow hi.val e.1).testBit e.2 = true := by
  revert hi
  decide +kernel

private lemma compatEdgeMask_eq (hi : Fin 3) (i : Fin 136) (hi_lt : i.val < valLen hi.val) :
    compatEdgeMask hi.val i.val = validAllMask hi.val ^^^ badEdgeMask hi.val (valMask hi.val i.val) := by
  revert hi i hi_lt
  decide +kernel

private lemma compatNonEdgeMask_eq (hi : Fin 3) (i : Fin 136) (hi_lt : i.val < valLen hi.val) :
    compatNonEdgeMask hi.val i.val = validAllMask hi.val ^^^ badNonEdgeMask hi.val (valMask hi.val i.val) := by
  revert hi i hi_lt
  decide +kernel

private lemma mask_ne_zero_of_testBit {m k : Nat} (h : m.testBit k = true) : (m == 0) = false := by
  cases heq : (m == 0)
  · rfl
  · have hz : m = 0 := beq_iff_eq.mp heq
    subst hz
    simp at h

private lemma testBit_and_pow_ne_zero (x : Nat) (i : Fin 8) :
    (x &&& (1 <<< i.val) != 0) = x.testBit i.val := by
  have hlt : x % 256 < 256 := 𝓴          x (by decide)
  have hdec : ∀ (y : Fin 256) (j : Fin 8), (y.val &&& (1 <<< j.val) != 0) = y.val.testBit j.val := by
    decide +kernel
  have h1 := hdec ⟨x % 256, hlt⟩ i
  have hmod_test : (x % 256).testBit i.val = x.testBit i.val := by
    have : 256 = 2 ^ 8 := by decide
    rw [this, 𝓪                      ]
    simp [i.isLt]
  have hmod_and : (x % 256 &&& (1 <<< i.val)) = (x &&& (1 <<< i.val)) := by
    apply 𝓈                   ; intro t
    by_cases ht : t < 8
    · have h256 : 256 = 2 ^ 8 := by decide
      rw [𝒦              , 𝒦              , h256, 𝓪                      ]
      simp [ht]
    · have hlt2 : 1 <<< i.val < 2 ^ t := by
        rw [𝓢               , one_mul]
        exact 𝓔                    (by decide) (by omega)
      simp [𝒦              , 𝒲                      hlt2]
  rw [← hmod_and, h1, hmod_test]

private lemma testBit_slice255 (m s q : Nat) (hq : q < 8) :
    ((m >>> s) &&& 255).testBit q = m.testBit (s + q) := by
  have h255 : (255 : Nat).testBit q = true := by
    interval_cases q <;> decide
  rw [𝒦              , 𝓑                     , h255, 𝓲            ]

private lemma testBit_slice32 (m s q : Nat) (hq : q < 32) :
    ((m >>> s) &&& 0xffffffff).testBit q = m.testBit (s + q) := by
  have hmask : ∀ j : Fin 32, (0xffffffff : Nat).testBit j.val = true := by decide
  rw [𝒦              , 𝓑                     , hmask ⟨q, hq⟩, 𝓲            ]

private lemma allBitsByte_sound {off byte : Nat} {f : Nat → Bool}
    (h : allBitsByte off byte f = true) {r : Nat} (hr : r < 8)
    (hb : byte.testBit r = true) : f (off + r) = true := by
  unfold allBitsByte at h
  have hne0 : (byte == 0) = false := mask_ne_zero_of_testBit hb
  rw [if_neg (by simp [hne0])] at h
  simp only [𝒞               ] at h
  rcases h with ⟨hlo, hhi⟩
  interval_cases r
  · have hne15 : (byte &&& 15 == 0) = false :=
      mask_ne_zero_of_testBit (by rw [𝒦              , hb]; rfl)
    rw [if_neg (by simp [hne15])] at hlo
    have hb1 : (byte &&& 1 != 0) = true := by
      simpa using (testBit_and_pow_ne_zero byte 0).trans hb
    simp only [𝒞               ] at hlo
    rw [if_pos hb1] at hlo
    exact hlo.1.1.1
  · have hne15 : (byte &&& 15 == 0) = false :=
      mask_ne_zero_of_testBit (by rw [𝒦              , hb]; rfl)
    rw [if_neg (by simp [hne15])] at hlo
    have hb2 : (byte &&& 2 != 0) = true := by
      simpa using (testBit_and_pow_ne_zero byte 1).trans hb
    simp only [𝒞               ] at hlo
    rw [if_pos hb2] at hlo
    exact hlo.1.1.2
  · have hne15 : (byte &&& 15 == 0) = false :=
      mask_ne_zero_of_testBit (by rw [𝒦              , hb]; rfl)
    rw [if_neg (by simp [hne15])] at hlo
    have hb4 : (byte &&& 4 != 0) = true := by
      simpa using (testBit_and_pow_ne_zero byte 2).trans hb
    simp only [𝒞               ] at hlo
    rw [if_pos hb4] at hlo
    exact hlo.1.2
  · have hne15 : (byte &&& 15 == 0) = false :=
      mask_ne_zero_of_testBit (by rw [𝒦              , hb]; rfl)
    rw [if_neg (by simp [hne15])] at hlo
    have hb8 : (byte &&& 8 != 0) = true := by
      simpa using (testBit_and_pow_ne_zero byte 3).trans hb
    simp only [𝒞               ] at hlo
    rw [if_pos hb8] at hlo
    exact hlo.2
  · have hne240 : (byte &&& 240 == 0) = false :=
      mask_ne_zero_of_testBit (by rw [𝒦              , hb]; rfl)
    rw [if_neg (by simp [hne240])] at hhi
    have hb16 : (byte &&& 16 != 0) = true := by
      simpa using (testBit_and_pow_ne_zero byte 4).trans hb
    simp only [𝒞               ] at hhi
    rw [if_pos hb16] at hhi
    exact hhi.1.1.1
  · have hne240 : (byte &&& 240 == 0) = false :=
      mask_ne_zero_of_testBit (by rw [𝒦              , hb]; rfl)
    rw [if_neg (by simp [hne240])] at hhi
    have hb32 : (byte &&& 32 != 0) = true := by
      simpa using (testBit_and_pow_ne_zero byte 5).trans hb
    simp only [𝒞               ] at hhi
    rw [if_pos hb32] at hhi
    exact hhi.1.1.2
  · have hne240 : (byte &&& 240 == 0) = false :=
      mask_ne_zero_of_testBit (by rw [𝒦              , hb]; rfl)
    rw [if_neg (by simp [hne240])] at hhi
    have hb64 : (byte &&& 64 != 0) = true := by
      simpa using (testBit_and_pow_ne_zero byte 6).trans hb
    simp only [𝒞               ] at hhi
    rw [if_pos hb64] at hhi
    exact hhi.1.2
  · have hne240 : (byte &&& 240 == 0) = false :=
      mask_ne_zero_of_testBit (by rw [𝒦              , hb]; rfl)
    rw [if_neg (by simp [hne240])] at hhi
    have hb128 : (byte &&& 128 != 0) = true := by
      simpa using (testBit_and_pow_ne_zero byte 7).trans hb
    simp only [𝒞               ] at hhi
    rw [if_pos hb128] at hhi
    exact hhi.2

private lemma allBits32_sound {off word : Nat} {f : Nat → Bool}
    (h : allBits32 off word f = true) {r : Nat} (hr : r < 32)
    (hw : word.testBit r = true) : f (off + r) = true := by
  unfold allBits32 at h
  split_ifs at h with hz
  · have hz0 : word = 0 := beq_iff_eq.mp hz
    subst hz0
    simp at hw
  · simp only [𝒞               ] at h
    have hq : r / 8 = 0 ∨ r / 8 = 1 ∨ r / 8 = 2 ∨ r / 8 = 3 := by omega
    rcases hq with hq | hq | hq | hq
    · have hr8 : r < 8 := by omega
      have hb : (word &&& 255).testBit r = true := by
        have ht := testBit_slice255 word 0 r hr8
        simp only [𝓭                  , 𝓳           ] at ht
        exact ht.trans hw
      exact allBitsByte_sound h.1.1.1 hr8 hb
    · have hr8 : r - 8 < 8 := by omega
      have hb : ((word >>> 8) &&& 255).testBit (r - 8) = true := by
        rw [testBit_slice255 word 8 (r - 8) hr8, show 8 + (r - 8) = r by omega]
        exact hw
      have hres := allBitsByte_sound h.1.1.2 hr8 hb
      rwa [show off + 8 + (r - 8) = off + r by omega] at hres
    · have hr8 : r - 16 < 8 := by omega
      have hb : ((word >>> 16) &&& 255).testBit (r - 16) = true := by
        rw [testBit_slice255 word 16 (r - 16) hr8, show 16 + (r - 16) = r by omega]
        exact hw
      have hres := allBitsByte_sound h.1.2 hr8 hb
      rwa [show off + 16 + (r - 16) = off + r by omega] at hres
    · have hr8 : r - 24 < 8 := by omega
      have hb : ((word >>> 24) &&& 255).testBit (r - 24) = true := by
        rw [testBit_slice255 word 24 (r - 24) hr8, show 24 + (r - 24) = r by omega]
        exact hw
      have hres := allBitsByte_sound h.2 hr8 hb
      rwa [show off + 24 + (r - 24) = off + r by omega] at hres

private lemma allBitsMask_sound {mask : Nat} {f : Nat → Bool}
    (h : allBitsMask mask f = true) {k : Nat} (hk : k < 136)
    (hm : mask.testBit k = true) : f k = true := by
  unfold allBitsMask at h
  split_ifs at h with hz
  · have hz0 : mask = 0 := beq_iff_eq.mp hz
    subst hz0
    simp at hm
  · simp only [𝒞               ] at h
    have hq : k / 32 = 0 ∨ k / 32 = 1 ∨ k / 32 = 2 ∨ k / 32 = 3 ∨ k / 32 = 4 := by omega
    rcases hq with hq | hq | hq | hq | hq
    · have hk32 : k < 32 := by omega
      have hw : (mask &&& 0xffffffff).testBit k = true := by
        have ht := testBit_slice32 mask 0 k hk32
        simp only [𝓭                  , 𝓳           ] at ht
        exact ht.trans hm
      simpa using allBits32_sound h.1.1.1.1 hk32 hw
    · have hk32 : k - 32 < 32 := by omega
      have hw : ((mask >>> 32) &&& 0xffffffff).testBit (k - 32) = true := by
        rw [testBit_slice32 mask 32 (k - 32) hk32, show 32 + (k - 32) = k by omega]
        exact hm
      have hres := allBits32_sound h.1.1.1.2 hk32 hw
      rwa [show 32 + (k - 32) = k by omega] at hres
    · have hk32 : k - 64 < 32 := by omega
      have hw : ((mask >>> 64) &&& 0xffffffff).testBit (k - 64) = true := by
        rw [testBit_slice32 mask 64 (k - 64) hk32, show 64 + (k - 64) = k by omega]
        exact hm
      have hres := allBits32_sound h.1.1.2 hk32 hw
      rwa [show 64 + (k - 64) = k by omega] at hres
    · have hk32 : k - 96 < 32 := by omega
      have hw : ((mask >>> 96) &&& 0xffffffff).testBit (k - 96) = true := by
        rw [testBit_slice32 mask 96 (k - 96) hk32, show 96 + (k - 96) = k by omega]
        exact hm
      have hres := allBits32_sound h.1.2 hk32 hw
      rwa [show 96 + (k - 96) = k by omega] at hres
    · have hk8 : k - 128 < 8 := by omega
      have hb : (mask >>> 128).testBit (k - 128) = true := by
        rw [𝓑                     , show 128 + (k - 128) = k by omega]
        exact hm
      have hres := allBitsByte_sound h.2 hk8 hb
      rwa [show 128 + (k - 128) = k by omega] at hres

private lemma supersetMask_testBit (hi : Fin 3) (req : Nat) (k : Fin 136) (hk : k.val < valLen hi.val)
    (hsub : ∀ b : Fin 8, req.testBit b.val = true → (valMask hi.val k.val).testBit b.val = true) :
    (supersetMask hi.val req).testBit k.val = true := by
  unfold supersetMask
  by_cases hz : (req == 0) = true
  · rw [if_pos hz]
    exact validAllMask_testBit hi k hk
  · rw [if_neg hz]
    have hbit : ∀ b : Fin 8,
        (if req.testBit b.val = true then bitHasMask hi.val b.val else validAllMask hi.val).testBit k.val = true := by
      intro b
      split_ifs with hb
      · rw [bitHasMask_spec hi b k hk]; exact hsub b hb
      · exact validAllMask_testBit hi k hk
    simp only [𝒦              , 𝒞               ]
    exact ⟨⟨⟨⟨⟨⟨⟨hbit 0, hbit 1⟩, hbit 2⟩, hbit 3⟩, hbit 4⟩, hbit 5⟩, hbit 6⟩, hbit 7⟩

private lemma foldl_ite_or_testBit_false {α : Type*} (l : List α) (cond : α → Bool) (mask : α → Nat)
    (acc k : Nat) (hacc : acc.testBit k = false)
    (hall : ∀ e ∈ l, cond e = true → (mask e).testBit k = false) :
    (l.foldl (fun a e => if cond e then a ||| mask e else a) acc).testBit k = false := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons e es ih =>
    dsimp only [𝔐         ]
    apply ih
    · split_ifs with hc
      · rw [𝒶             , hacc, hall e 𝔍                  hc, 𝓱            ]
      · exact hacc
    · intro e' he' hce'
      exact hall e' (𝔎                    e he') hce'

private lemma autH_rep_exists (hi : Fin 3) (m : Fin 256)
    (h : hasTriGH hi.val m.val = false) :
    ∃ p ∈ autsH hi.val, (applyPerm8 p m.val, pop8 (applyPerm8 p m.val)) ∈ allReps hi.val := by
  revert h hi m
  decide +kernel

private lemma autH_sound (hi : Fin 3) :
    ∀ p ∈ autsH hi.val,
      (∀ a : Fin 8, p a.val < 8) ∧
      (∀ a b : Fin 8, p a.val = p b.val → a = b) ∧
      (∀ a b : Fin 8, (hcompRow hi.val (p a.val)).testBit (p b.val) = (hcompRow hi.val a.val).testBit b.val) := by
  revert hi
  decide +kernel

private lemma ghRow_iff_hcompRow (hi : Fin 3) (a b : Fin 8) :
    (ghRow hi.val a.val).testBit b.val = (a != b && !(hcompRow hi.val a.val).testBit b.val) := by
  revert hi a b
  decide +kernel

private lemma ghRow_pop_eq (hi : Fin 3) (a : Fin 8) :
    pop8 (ghRow hi.val a.val) = (𝒢.filter           fun b : Fin 8 => (ghRow hi.val a.val).testBit b.val = true).card := by
  revert hi a
  decide +kernel

private lemma hNeed_spec (hi : Fin 3) (a : Fin 8) :
    (hNeed hi.val).testBit a.val = decide (pop8 (ghRow hi.val a.val) < 5) := by
  revert hi a
  decide +kernel

private lemma hNeed_lt (hi : Fin 3) : hNeed hi.val < 256 := by
  revert hi
  decide +kernel

private lemma ghRow_symm (hi : Fin 3) (a b : Fin 8) :
    (ghRow hi.val a.val).testBit b.val = (ghRow hi.val b.val).testBit a.val := by
  revert hi a b
  decide +kernel

private lemma aOrb0_spec (ai : Fin 9) :
    (0 ∈ aOrb0 ai.val) ∧
    (aOrb0 ai.val).Nodup ∧
    (∀ j ∈ aOrb0 ai.val, j < 5) ∧
    (aOrb0 ai.val).length = 1 +
      (if 1 ∈ aOrb0 ai.val then 1 else 0) +
      (if 2 ∈ aOrb0 ai.val then 1 else 0) +
      (if 3 ∈ aOrb0 ai.val then 1 else 0) +
      (if 4 ∈ aOrb0 ai.val then 1 else 0) := by
  revert ai
  decide +kernel

private lemma aAutTo0_spec (ai : Fin 9) (j : Fin 5) (hj : j.val ∈ aOrb0 ai.val) :
    (∀ i : Fin 5, aAutTo0 ai.val j.val i.val < 5) ∧
    aAutTo0 ai.val j.val 0 = j.val ∧
    (∀ i₁ i₂ : Fin 5, aAutTo0 ai.val j.val i₁.val = aAutTo0 ai.val j.val i₂.val → i₁ = i₂) ∧
    (∀ x y : Fin 5, modelAAdj ai.val (aAutTo0 ai.val j.val x.val) (aAutTo0 ai.val j.val y.val) =
      modelAAdj ai.val x.val y.val) := by
  revert hj ai j
  decide +kernel

private lemma aAutTo0_preserves_orb0 (ai : Fin 9) (j₀ j : Fin 5)
    (hj₀ : j₀.val ∈ aOrb0 ai.val) (hj : j.val ∈ aOrb0 ai.val) :
    aAutTo0 ai.val j₀.val j.val ∈ aOrb0 ai.val := by
  revert hj₀ hj ai j₀ j
  decide +kernel

private lemma applyPerm8_congr {f g : Nat → Nat} (h : ∀ x < 8, f x = g x) (m : Nat) :
    applyPerm8 f m = applyPerm8 g m := by
  unfold applyPerm8
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
      h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

private lemma aEdges_spec (ai : Fin 9) :
    2 * aEdges ai.val = ∑ i : Fin 5, (𝒢.filter           fun j : Fin 5 => modelAAdj ai.val i.val j.val = true).card := by
  revert ai
  decide +kernel

private lemma aDeg_spec (ai : Fin 9) (i : Fin 5) :
    aDeg ai.val i.val = (𝒢.filter           fun j : Fin 5 => modelAAdj ai.val i.val j.val = true).card := by
  revert ai i
  decide +kernel

private lemma aDeg_le_three (ai : Fin 9) (i : Fin 5) : aDeg ai.val i.val ≤ 3 := by
  revert ai i
  decide +kernel

private lemma hEdges_spec (hi : Fin 3) :
    2 * hEdges hi.val = ∑ a : Fin 8, pop8 (ghRow hi.val a.val) := by
  revert hi
  decide +kernel

private lemma maxSum_spec (hi : Fin 3) (ai : Fin 9) :
    aEdges ai.val + hEdges hi.val ≤ 35 := by
  revert hi ai
  decide +kernel

private lemma modelAAdj_irrefl (ai : Fin 9) (i : Fin 5) : modelAAdj ai.val i.val i.val = false := by
  revert ai i
  decide +kernel

private lemma modelAAdj_symm (ai : Fin 9) (i j : Fin 5) :
    modelAAdj ai.val i.val j.val = modelAAdj ai.val j.val i.val := by
  revert ai i j
  decide +kernel

private lemma testBit_255 (a : Fin 8) : (255 : Nat).testBit a.val = true := by
  revert a
  decide +kernel

private lemma testBit_or_xor_255 {x y : Nat} {a : Fin 8}
    (h : ((x ||| y) ^^^ 255).testBit a.val = true) :
    x.testBit a.val = false ∧ y.testBit a.val = false := by
  rw [𝓉              , 𝒶             , testBit_255 a] at h
  cases hx : x.testBit a.val <;> cases hy : y.testBit a.val <;> simp_all

private lemma xor_255_lt {x : Nat} (hx : x < 256) : x ^^^ 255 < 256 :=
  Nat.xor_lt_two_pow (show x < 2 ^ 8 from hx) (by decide : 255 < 2 ^ 8)

private lemma req2Fn_spec (ai : Fin 9) (m0 m1 : Fin 256) (a : Fin 8) :
    (req2Fn ai.val m0.val m1.val).testBit a.val = true →
    (modelAAdj ai.val 0 1 = false ∧ modelAAdj ai.val 0 2 = false ∧ modelAAdj ai.val 1 2 = false) ∧
    m0.val.testBit a.val = false ∧ m1.val.testBit a.val = false := by
  intro h
  rcases ai with ⟨ai, hai⟩
  interval_cases ai <;> dsimp [req2Fn] at h <;> dsimp only
  · exact ⟨by decide, testBit_or_xor_255 h⟩
  · exact ⟨by decide, testBit_or_xor_255 h⟩
  · exact ⟨by decide, testBit_or_xor_255 h⟩
  · exact ⟨by decide, testBit_or_xor_255 h⟩
  · exact ⟨by decide, testBit_or_xor_255 h⟩
  · exact ⟨by decide, testBit_or_xor_255 h⟩
  · simp at h
  · exact ⟨by decide, testBit_or_xor_255 h⟩
  · exact ⟨by decide, testBit_or_xor_255 h⟩

private lemma req3Fn_spec (ai : Fin 9) (m0 m1 m2 : Fin 256) (a : Fin 8) :
    (req3Fn ai.val m0.val m1.val m2.val).testBit a.val = true →
    ∃ i j : Fin 3, i.val < j.val ∧
      modelAAdj ai.val i.val j.val = false ∧
      modelAAdj ai.val i.val 3 = false ∧
      modelAAdj ai.val j.val 3 = false ∧
      (if i.val = 0 then m0.val else if i.val = 1 then m1.val else m2.val).testBit a.val = false ∧
      (if j.val = 0 then m0.val else if j.val = 1 then m1.val else m2.val).testBit a.val = false := by
  intro h
  rcases ai with ⟨ai, hai⟩
  interval_cases ai <;> dsimp [req3Fn] at h <;> dsimp only
  · obtain ⟨hm0, hm2⟩ := testBit_or_xor_255 h
    exact ⟨0, 2, by decide, by decide, by decide, by decide, hm0, hm2⟩
  · obtain ⟨hm1, hm2⟩ := testBit_or_xor_255 h
    exact ⟨1, 2, by decide, by decide, by decide, by decide, hm1, hm2⟩
  · obtain ⟨hm0, hm2⟩ := testBit_or_xor_255 h
    exact ⟨0, 2, by decide, by decide, by decide, by decide, hm0, hm2⟩
  · simp at h
  · obtain ⟨hm0, hm2⟩ := testBit_or_xor_255 h
    exact ⟨0, 2, by decide, by decide, by decide, by decide, hm0, hm2⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h

private lemma req4Ind3Fn_spec (ai : Fin 9) (m0 m1 m2 m3 : Fin 256) (a : Fin 8) :
    (req4Ind3Fn ai.val m0.val m1.val m2.val m3.val).testBit a.val = true →
    ∃ i j : Fin 4, i.val < j.val ∧
      modelAAdj ai.val i.val j.val = false ∧
      modelAAdj ai.val i.val 4 = false ∧
      modelAAdj ai.val j.val 4 = false ∧
      (if i.val = 0 then m0.val else if i.val = 1 then m1.val else if i.val = 2 then m2.val else m3.val).testBit a.val = false ∧
      (if j.val = 0 then m0.val else if j.val = 1 then m1.val else if j.val = 2 then m2.val else m3.val).testBit a.val = false := by
  intro h
  rcases ai with ⟨ai, hai⟩
  interval_cases ai <;> dsimp only
  · rw [show req4Ind3Fn 0 m0.val m1.val m2.val m3.val = ((m1.val ||| m2.val) ^^^ 255) ||| ((m2.val ||| m3.val) ^^^ 255) from rfl] at h
    rw [𝒶             ] at h
    rcases 𝔒.mp                   h with h12 | h23
    · obtain ⟨hm1, hm2⟩ := testBit_or_xor_255 h12
      exact ⟨1, 2, by decide, by decide, by decide, by decide, hm1, hm2⟩
    · obtain ⟨hm2, hm3⟩ := testBit_or_xor_255 h23
      exact ⟨2, 3, by decide, by decide, by decide, by decide, hm2, hm3⟩
  · rw [show req4Ind3Fn 1 m0.val m1.val m2.val m3.val = ((m2.val ||| m3.val) ^^^ 255) from rfl] at h
    obtain ⟨hm2, hm3⟩ := testBit_or_xor_255 h
    exact ⟨2, 3, by decide, by decide, by decide, by decide, hm2, hm3⟩
  · rw [show req4Ind3Fn 2 m0.val m1.val m2.val m3.val = 0 from rfl] at h; simp at h
  · rw [show req4Ind3Fn 3 m0.val m1.val m2.val m3.val = ((m2.val ||| m3.val) ^^^ 255) from rfl] at h
    obtain ⟨hm2, hm3⟩ := testBit_or_xor_255 h
    exact ⟨2, 3, by decide, by decide, by decide, by decide, hm2, hm3⟩
  · rw [show req4Ind3Fn 4 m0.val m1.val m2.val m3.val = 0 from rfl] at h; simp at h
  · rw [show req4Ind3Fn 5 m0.val m1.val m2.val m3.val = 0 from rfl] at h; simp at h
  · rw [show req4Ind3Fn 6 m0.val m1.val m2.val m3.val = 0 from rfl] at h; simp at h
  · rw [show req4Ind3Fn 7 m0.val m1.val m2.val m3.val = 0 from rfl] at h; simp at h
  · rw [show req4Ind3Fn 8 m0.val m1.val m2.val m3.val = 0 from rfl] at h; simp at h

private lemma req2Fn_lt (ai : Fin 9) (m0 m1 : Fin 256) : req2Fn ai.val m0.val m1.val < 256 := by
  rcases ai with ⟨ai, hai⟩
  interval_cases ai <;> dsimp only <;>
    first | exact xor_255_lt (𝒥                 (show m0.val < 2 ^ 8 from m0.isLt) (show m1.val < 2 ^ 8 from m1.isLt)) | exact (by decide : 0 < 256)

private lemma req3Fn_lt (ai : Fin 9) (m0 m1 m2 : Fin 256) : req3Fn ai.val m0.val m1.val m2.val < 256 := by
  rcases ai with ⟨ai, hai⟩
  interval_cases ai <;> dsimp only <;>
    first
    | exact xor_255_lt (𝒥                 (show m0.val < 2 ^ 8 from m0.isLt) (show m2.val < 2 ^ 8 from m2.isLt))
    | exact xor_255_lt (𝒥                 (show m1.val < 2 ^ 8 from m1.isLt) (show m2.val < 2 ^ 8 from m2.isLt))
    | exact (by decide : 0 < 256)

private lemma req4Ind3Fn_lt (ai : Fin 9) (m0 m1 m2 m3 : Fin 256) : req4Ind3Fn ai.val m0.val m1.val m2.val m3.val < 256 := by
  rcases ai with ⟨ai, hai⟩
  interval_cases ai <;> dsimp only <;>
    first
    | exact 𝒥                
        (show ((m1.val ||| m2.val) ^^^ 255) < 2 ^ 8 from xor_255_lt (𝒥                 (show m1.val < 2 ^ 8 from m1.isLt) (show m2.val < 2 ^ 8 from m2.isLt)))
        (show ((m2.val ||| m3.val) ^^^ 255) < 2 ^ 8 from xor_255_lt (𝒥                 (show m2.val < 2 ^ 8 from m2.isLt) (show m3.val < 2 ^ 8 from m3.isLt)))
    | exact xor_255_lt (𝒥                 (show m2.val < 2 ^ 8 from m2.isLt) (show m3.val < 2 ^ 8 from m3.isLt))
    | exact (by decide : 0 < 256)

private lemma and_lt_256_left {x y : Nat} (hx : x < 256) : x &&& y < 256 := by
  rw [Nat.and_comm]
  exact Nat.and_lt_two_pow y (show x < 2 ^ 8 from hx)

private lemma testBit_eq_of_and_eq {x r : Nat} (h : (x &&& r) = r) {k : Nat} (hr : r.testBit k = true) :
    x.testBit k = true := by
  have h1 : (x &&& r).testBit k = r.testBit k := congrArg (fun n => n.testBit k) h
  rw [𝒦              , hr] at h1
  simpa using h1

end BitmaskAndTables

section Classification

-- Classify (3,4)-free F : SimpleGraph (Fin 8) into hcompRow hi
private def pop4 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1)

private lemma pop4_eq_card_testBit (x : Fin 16) :
    pop4 x.val = (𝒢.filter           fun a : Fin 4 => x.val.testBit a.val = true).card := by
  revert x
  decide +kernel

private def base4Adj : Nat → Nat → Nat → Bool
  | 0, a, b => (a == 0 && b == 1) || (a == 1 && b == 0) || (a == 2 && b == 3) || (a == 3 && b == 2)
  | 1, a, b => (a == 0 && b == 1) || (a == 1 && b == 0) || (a == 2 && b == 3) || (a == 3 && b == 2) ||
               (a == 1 && b == 2) || (a == 2 && b == 1)
  | _, a, b => (a == 0 && b == 1) || (a == 1 && b == 0) || (a == 2 && b == 3) || (a == 3 && b == 2) ||
               (a == 0 && b == 2) || (a == 2 && b == 0) || (a == 1 && b == 3) || (a == 3 && b == 1)

private def g4Adj (c a b : Nat) : Bool :=
  if a == b then false
  else
    let lo := Nat.min a b; let hi := Nat.max a b
    let bit := match lo, hi with
      | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 1, 2 => 3 | 1, 3 => 4 | _, _ => 5
    c.testBit bit

private def is33Free4 (c : Nat) : Bool :=
  ([0,1,2,3] : List Nat).all fun a =>
  ([0,1,2,3] : List Nat).all fun b =>
  ([0,1,2,3] : List Nat).all fun d =>
  if a < b && b < d then
    let ab := g4Adj c a b; let ad := g4Adj c a d; let bd := g4Adj c b d
    !(ab && ad && bd) && (ab || ad || bd)
  else true

private def perms4 : List (Nat → Nat) :=
  let xs : List (Nat × Nat × Nat × Nat) :=
    [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
     (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
     (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
     (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]
  xs.map fun (a,b,c,d) => fun i => match i with | 0 => a | 1 => b | 2 => c | _ => d

private def isIso4 (c bi : Nat) (p : Nat → Nat) : Bool :=
  ([0,1,2,3] : List Nat).all fun a =>
  ([0,1,2,3] : List Nat).all fun b =>
  g4Adj c (p a) (p b) == base4Adj bi a b

private lemma base4_classify (c : Fin 64) (hc : is33Free4 c.val = true) :
    ∃ bi : Fin 3, ∃ p ∈ perms4, isIso4 c.val bi.val p = true := by
  revert hc c
  decide +kernel

private lemma perms4_inj : ∀ p ∈ perms4, (∀ i : Fin 4, p i.val < 4) ∧ (∀ i j : Fin 4, p i.val = p j.val → i = j) := by
  decide +kernel

private def norm8Adj (bi m1 m2 m3 a b : Nat) : Bool :=
  if a == b then false
  else
    let lo := Nat.min a b; let hi := Nat.max a b
    if lo == 0 then hi == 1 || hi == 2 || hi == 3
    else if hi ≤ 3 then false
    else if lo ≤ 3 then
      let m := match lo with | 1 => m1 | 2 => m2 | _ => m3
      m.testBit (hi - 4)
    else base4Adj bi (lo - 4) (hi - 4)

private def isValidOpt4 (bi m : Nat) : Bool :=
  let sz := pop4 m
  (sz == 1 || sz == 2) &&
  ([0,1,2,3] : List Nat).all fun a =>
  ([0,1,2,3] : List Nat).all fun b =>
  if m.testBit a && m.testBit b then !base4Adj bi a b else true

private def quads8 : List (Nat × Nat × Nat × Nat) :=
  [(0,1,2,3), (0,1,2,4), (0,1,2,5), (0,1,2,6), (0,1,2,7), (0,1,3,4), (0,1,3,5), (0,1,3,6), (0,1,3,7), (0,1,4,5), (0,1,4,6), (0,1,4,7), (0,1,5,6), (0,1,5,7), (0,1,6,7), (0,2,3,4), (0,2,3,5), (0,2,3,6), (0,2,3,7), (0,2,4,5), (0,2,4,6), (0,2,4,7), (0,2,5,6), (0,2,5,7), (0,2,6,7), (0,3,4,5), (0,3,4,6), (0,3,4,7), (0,3,5,6), (0,3,5,7), (0,3,6,7), (0,4,5,6), (0,4,5,7), (0,4,6,7), (0,5,6,7), (1,2,3,4), (1,2,3,5), (1,2,3,6), (1,2,3,7), (1,2,4,5), (1,2,4,6), (1,2,4,7), (1,2,5,6), (1,2,5,7), (1,2,6,7), (1,3,4,5), (1,3,4,6), (1,3,4,7), (1,3,5,6), (1,3,5,7), (1,3,6,7), (1,4,5,6), (1,4,5,7), (1,4,6,7), (1,5,6,7), (2,3,4,5), (2,3,4,6), (2,3,4,7), (2,3,5,6), (2,3,5,7), (2,3,6,7), (2,4,5,6), (2,4,5,7), (2,4,6,7), (2,5,6,7), (3,4,5,6), (3,4,5,7), (3,4,6,7), (3,5,6,7), (4,5,6,7)]

private lemma quads8_spec : ∀ q ∈ quads8, q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.2.2.2 < 8 := by
  decide +kernel

private def validOpts4 : Nat → List Nat
  | 0 => [1, 2, 4, 5, 6, 8, 9, 10]
  | 1 => [1, 2, 4, 5, 8, 9, 10]
  | _ => [1, 2, 4, 6, 8, 9]

private lemma isValidOpt4_mem (bi : Fin 3) (m : Fin 16) :
    isValidOpt4 bi.val m.val = true → m.val ∈ validOpts4 bi.val := by
  revert bi m
  decide +kernel

private def isValidNorm8 (bi m1 m2 m3 : Nat) : Bool :=
  m1 ≤ m2 && m2 ≤ m3 &&
  isValidOpt4 bi m1 && isValidOpt4 bi m2 && isValidOpt4 bi m3 &&
  ([4,5,6,7] : List Nat).all (fun a =>
    let d := ([0,1,2,3,4,5,6,7].filter fun b => norm8Adj bi m1 m2 m3 a b).length
    2 ≤ d && d ≤ 3) &&
  quads8.all fun (a, b, c, d) =>
    norm8Adj bi m1 m2 m3 a b || norm8Adj bi m1 m2 m3 a c || norm8Adj bi m1 m2 m3 a d ||
    norm8Adj bi m1 m2 m3 b c || norm8Adj bi m1 m2 m3 b d || norm8Adj bi m1 m2 m3 c d

private lemma norm8_classify_b0 :
    ∀ m1 ∈ validOpts4 0, ∀ m2 ∈ validOpts4 0, ∀ m3 ∈ validOpts4 0,
    isValidNorm8 0 m1 m2 m3 = true →
    normHClass 0 m1 m2 m3 < 3 ∧
    (∀ a : Fin 8, normHPerm 0 m1 m2 m3 a.val < 8) ∧
    (∀ a b : Fin 8, normHPerm 0 m1 m2 m3 a.val = normHPerm 0 m1 m2 m3 b.val → a = b) ∧
    (∀ a b : Fin 8, norm8Adj 0 m1 m2 m3 (normHPerm 0 m1 m2 m3 a.val) (normHPerm 0 m1 m2 m3 b.val) =
      (hcompRow (normHClass 0 m1 m2 m3) a.val).testBit b.val) := by
  decide +kernel

private lemma norm8_classify_b1 :
    ∀ m1 ∈ validOpts4 1, ∀ m2 ∈ validOpts4 1, ∀ m3 ∈ validOpts4 1,
    isValidNorm8 1 m1 m2 m3 = true →
    normHClass 1 m1 m2 m3 < 3 ∧
    (∀ a : Fin 8, normHPerm 1 m1 m2 m3 a.val < 8) ∧
    (∀ a b : Fin 8, normHPerm 1 m1 m2 m3 a.val = normHPerm 1 m1 m2 m3 b.val → a = b) ∧
    (∀ a b : Fin 8, norm8Adj 1 m1 m2 m3 (normHPerm 1 m1 m2 m3 a.val) (normHPerm 1 m1 m2 m3 b.val) =
      (hcompRow (normHClass 1 m1 m2 m3) a.val).testBit b.val) := by
  decide +kernel

private lemma norm8_classify_b2 :
    ∀ m1 ∈ validOpts4 2, ∀ m2 ∈ validOpts4 2, ∀ m3 ∈ validOpts4 2,
    isValidNorm8 2 m1 m2 m3 = true →
    normHClass 2 m1 m2 m3 < 3 ∧
    (∀ a : Fin 8, normHPerm 2 m1 m2 m3 a.val < 8) ∧
    (∀ a b : Fin 8, normHPerm 2 m1 m2 m3 a.val = normHPerm 2 m1 m2 m3 b.val → a = b) ∧
    (∀ a b : Fin 8, norm8Adj 2 m1 m2 m3 (normHPerm 2 m1 m2 m3 a.val) (normHPerm 2 m1 m2 m3 b.val) =
      (hcompRow (normHClass 2 m1 m2 m3) a.val).testBit b.val) := by
  decide +kernel

private lemma norm8_classify (bi : Fin 3) (m1 m2 m3 : Fin 16)
    (h : isValidNorm8 bi.val m1.val m2.val m3.val = true) :
    normHClass bi.val m1.val m2.val m3.val < 3 ∧
    (∀ a : Fin 8, normHPerm bi.val m1.val m2.val m3.val a.val < 8) ∧
    (∀ a b : Fin 8, normHPerm bi.val m1.val m2.val m3.val a.val = normHPerm bi.val m1.val m2.val m3.val b.val → a = b) ∧
    (∀ a b : Fin 8, norm8Adj bi.val m1.val m2.val m3.val (normHPerm bi.val m1.val m2.val m3.val a.val) (normHPerm bi.val m1.val m2.val m3.val b.val) =
      (hcompRow (normHClass bi.val m1.val m2.val m3.val) a.val).testBit b.val) := by
  have h' := h
  simp only [isValidNorm8, 𝒞               ] at h'
  have hm1 := isValidOpt4_mem bi m1 h'.1.1.1.1.2
  have hm2 := isValidOpt4_mem bi m2 h'.1.1.1.2
  have hm3 := isValidOpt4_mem bi m3 h'.1.1.2
  rcases bi with ⟨bi, hbi⟩
  interval_cases bi <;> dsimp only at hm1 hm2 hm3 h ⊢
  · exact norm8_classify_b0 m1.val hm1 m2.val hm2 m3.val hm3 h
  · exact norm8_classify_b1 m1.val hm1 m2.val hm2 m3.val hm3 h
  · exact norm8_classify_b2 m1.val hm1 m2.val hm2 m3.val hm3 h

-- Classify (3,4)-free GA : SimpleGraph (Fin 5) into modelAAdj ai
private def g5Adj (c i j : Nat) : Bool :=
  if i == j then false
  else
    let lo := Nat.min i j; let hi := Nat.max i j
    let bit := match lo, hi with
      | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3
      | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 6
      | 2, 3 => 7 | 2, 4 => 8 | _, _ => 9
    c.testBit bit

private def tris5 : List (Nat × Nat × Nat) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),(1,2,3),(1,2,4),(1,3,4),(2,3,4)]

private def quads5 : List (Nat × Nat × Nat × Nat) :=
  [(0,1,2,3),(0,1,2,4),(0,1,3,4),(0,2,3,4),(1,2,3,4)]

private lemma tris5_spec : ∀ t ∈ tris5, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 5 := by
  decide +kernel

private lemma quads5_spec : ∀ q ∈ quads5, q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.2.2.2 < 5 := by
  decide +kernel

private def is34Free5 (c : Nat) : Bool :=
  tris5.all (fun (i, j, k) => !(g5Adj c i j && g5Adj c i k && g5Adj c j k)) &&
  quads5.all fun (i, j, k, l) =>
    g5Adj c i j || g5Adj c i k || g5Adj c i l || g5Adj c j k || g5Adj c j l || g5Adj c k l

private lemma aWit_classify_0 (r : Fin 256) (hc : is34Free5 r.val = true) :
    aWitClass r.val < 9 ∧
    (∀ i : Fin 5, aWitPerm r.val i.val < 5) ∧
    (∀ i j : Fin 5, aWitPerm r.val i.val = aWitPerm r.val j.val → i = j) ∧
    (∀ i j : Fin 5, g5Adj r.val (aWitPerm r.val i.val) (aWitPerm r.val j.val) =
      modelAAdj (aWitClass r.val) i.val j.val) := by
  revert hc r
  decide +kernel

private lemma aWit_classify_1 (r : Fin 256) (hc : is34Free5 (256 + r.val) = true) :
    aWitClass (256 + r.val) < 9 ∧
    (∀ i : Fin 5, aWitPerm (256 + r.val) i.val < 5) ∧
    (∀ i j : Fin 5, aWitPerm (256 + r.val) i.val = aWitPerm (256 + r.val) j.val → i = j) ∧
    (∀ i j : Fin 5, g5Adj (256 + r.val) (aWitPerm (256 + r.val) i.val) (aWitPerm (256 + r.val) j.val) =
      modelAAdj (aWitClass (256 + r.val)) i.val j.val) := by
  revert hc r
  decide +kernel

private lemma aWit_classify_2 (r : Fin 256) (hc : is34Free5 (512 + r.val) = true) :
    aWitClass (512 + r.val) < 9 ∧
    (∀ i : Fin 5, aWitPerm (512 + r.val) i.val < 5) ∧
    (∀ i j : Fin 5, aWitPerm (512 + r.val) i.val = aWitPerm (512 + r.val) j.val → i = j) ∧
    (∀ i j : Fin 5, g5Adj (512 + r.val) (aWitPerm (512 + r.val) i.val) (aWitPerm (512 + r.val) j.val) =
      modelAAdj (aWitClass (512 + r.val)) i.val j.val) := by
  revert hc r
  decide +kernel

private lemma aWit_classify_3 (r : Fin 256) (hc : is34Free5 (768 + r.val) = true) :
    aWitClass (768 + r.val) < 9 ∧
    (∀ i : Fin 5, aWitPerm (768 + r.val) i.val < 5) ∧
    (∀ i j : Fin 5, aWitPerm (768 + r.val) i.val = aWitPerm (768 + r.val) j.val → i = j) ∧
    (∀ i j : Fin 5, g5Adj (768 + r.val) (aWitPerm (768 + r.val) i.val) (aWitPerm (768 + r.val) j.val) =
      modelAAdj (aWitClass (768 + r.val)) i.val j.val) := by
  revert hc r
  decide +kernel

private lemma aWit_classify (c : Fin 1024) (hc : is34Free5 c.val = true) :
    aWitClass c.val < 9 ∧
    (∀ i : Fin 5, aWitPerm c.val i.val < 5) ∧
    (∀ i j : Fin 5, aWitPerm c.val i.val = aWitPerm c.val j.val → i = j) ∧
    (∀ i j : Fin 5, g5Adj c.val (aWitPerm c.val i.val) (aWitPerm c.val j.val) =
      modelAAdj (aWitClass c.val) i.val j.val) := by
  let r : Fin 256 := ⟨c.val % 256, 𝓴          _ (by decide)⟩
  have hq : c.val / 256 = 0 ∨ c.val / 256 = 1 ∨ c.val / 256 = 2 ∨ c.val / 256 = 3 := by omega
  rcases hq with h | h | h | h
  · have heq : c.val = r.val := by dsimp [r]; omega
    rw [heq] at hc ⊢; exact aWit_classify_0 r hc
  · have heq : c.val = 256 + r.val := by dsimp [r]; omega
    rw [heq] at hc ⊢; exact aWit_classify_1 r hc
  · have heq : c.val = 512 + r.val := by dsimp [r]; omega
    rw [heq] at hc ⊢; exact aWit_classify_2 r hc
  · have heq : c.val = 768 + r.val := by dsimp [r]; omega
    rw [heq] at hc ⊢; exact aWit_classify_3 r hc

private lemma F_deg_bounds (F : SimpleGraph (Fin 8)) [DecidableRel F.Adj]
    (hF3 : F.CliqueFree 3) (hFc4 : Fᶜ.CliqueFree 4) (x : Fin 8) :
    2 ≤ F.degree x ∧ F.degree x ≤ 3 := by
  have hhi : F.degree x ≤ 3 := by
    by_contra! hlt
    obtain ⟨t, htSub, htCard⟩ := 𝒴                            (s := F.neighborFinset x)
      (by rw [F.card_neighborFinset_eq_degree]; omega : 4 ≤ (F.neighborFinset x).card)
    refine hFc4 t ⟨?_, htCard⟩
    intro a ha b hb hab
    refine (F.compl_adj a b).mpr ⟨hab, fun hadj => ?_⟩
    have haN : F.Adj x a := (F.mem_neighborFinset x a).mp (htSub ha)
    have hbN : F.Adj x b := (F.mem_neighborFinset x b).mp (htSub hb)
    exact isNClique_3_tuple F haN hbN hadj hF3
  have hhc : Fᶜ.degree x ≤ 5 := by
    by_contra! hlt
    let S := Fᶜ.neighborFinset x
    have hScard : 6 ≤ 𝓁            S := by
      rw [𝓖               , Fᶜ.card_neighborFinset_eq_degree]
      exact 𝓚                 hlt
    let F' : SimpleGraph S := F.comap Subtype.val
    refine ramsey_3_3_ge_6 F' hScard
      (cliqueFree_of_comap Subtype.val Subtype.val_injective (fun _ _ h => h) hF3) ?_
    intro t ht
    refine hFc4 (insert x (t.map (𝒸                          _))) ⟨?_, ?_⟩
    · rw [𝓊                , SimpleGraph.isClique_insert]
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        obtain ⟨u, hu, rfl⟩ := 𝒷.mp              ha
        obtain ⟨v, hv, rfl⟩ := 𝒷.mp              hb
        have huv := ht.isClique hu hv fun h => hab (congrArg Subtype.val h)
        exact (F.compl_adj _ _).mpr ⟨hab, huv.2⟩
      · intro a ha _
        obtain ⟨u, _, rfl⟩ := 𝒷.mp              ha
        exact (Fᶜ.mem_neighborFinset x u.1).mp u.2
    · have hxnot : x ∉ t.map (𝒸                          _) := by
        intro hx
        obtain ⟨u, _, hu⟩ := 𝒷.mp              hx
        exact Fᶜ.ne_of_adj ((Fᶜ.mem_neighborFinset x u.1).mp u.2) hu.symm
      rw [𝒵                            hxnot, 𝓜              , ht.card_eq]
  have hcompl := F.degree_compl x
  rw [𝒿               ] at hcompl
  omega

private lemma F_exists_deg_three (F : SimpleGraph (Fin 8)) [DecidableRel F.Adj]
    (hF3 : F.CliqueFree 3) (hFc4 : Fᶜ.CliqueFree 4) :
    ∃ x : Fin 8, F.degree x = 3 := by
  by_contra! hno
  have hdeg2 : ∀ x : Fin 8, F.degree x = 2 := by
    intro x
    have := F_deg_bounds F hF3 hFc4 x
    have := hno x
    omega
  let S := Fᶜ.neighborFinset 0
  have hScard : S.card = 5 := by
    have hcompl := F.degree_compl 0
    have h0 := hdeg2 0
    have hSc : S.card = Fᶜ.degree 0 := Fᶜ.card_neighborFinset_eq_degree 0
    rw [𝒿               ] at hcompl
    omega
  have hS_nbr : ∀ u ∈ S, 2 ≤ (S.filter (F.Adj u)).card := by
    intro u hu
    let T := S.erase u \ S.filter (F.Adj u)
    have hTsub : T ⊆ S := (𝓿                  ).trans (𝔂                   u S)
    have hT_noF : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → F.Adj a b := by
      intro a ha b hb hab
      by_contra hnoF
      have haS := hTsub ha
      have hbS := hTsub hb
      have h0a : Fᶜ.Adj 0 a := (Fᶜ.mem_neighborFinset 0 a).mp haS
      have h0b : Fᶜ.Adj 0 b := (Fᶜ.mem_neighborFinset 0 b).mp hbS
      have h0u : Fᶜ.Adj 0 u := (Fᶜ.mem_neighborFinset 0 u).mp hu
      have hua : Fᶜ.Adj u a := by
        have h1 := (𝓍.mp                ha).1
        have h2 := (𝓍.mp                ha).2
        refine (F.compl_adj u a).mpr ⟨(𝓘.mp                h1).1.symm, fun hadj => ?_⟩
        exact h2 (𝒜.mpr                 ⟨haS, hadj⟩)
      have hub : Fᶜ.Adj u b := by
        have h1 := (𝓍.mp                hb).1
        have h2 := (𝓍.mp                hb).2
        refine (F.compl_adj u b).mpr ⟨(𝓘.mp                h1).1.symm, fun hadj => ?_⟩
        exact h2 (𝒜.mpr                 ⟨hbS, hadj⟩)
      have habc : Fᶜ.Adj a b := (F.compl_adj a b).mpr ⟨hab, hnoF⟩
      exact isNClique_4_tuple Fᶜ h0u h0a h0b hua hub habc hFc4
    have hT_le2 : T.card ≤ 2 := by
      by_contra! hT3
      obtain ⟨t, htSub, htCard⟩ := 𝒴                            (s := T) hT3
      exact hF3 t ⟨fun a ha b hb hab => hT_noF a (htSub ha) b (htSub hb) hab, htCard⟩
    have hsub : S.filter (F.Adj u) ⊆ S.erase u := by
      intro x hx
      obtain ⟨hxS, hux⟩ := 𝒜.mp                 hx
      exact 𝓘.mpr                ⟨(F.ne_of_adj hux).symm, hxS⟩
    have hsdiff := 𝔅                                  hsub
    rw [𝔉                        hu, hScard] at hsdiff
    change T.card + (S.filter (F.Adj u)).card = 4 at hsdiff
    omega
  have hS_sub : ∀ u ∈ S, F.neighborFinset u ⊆ S := by
    intro u hu x hx
    have hx' : x ∈ F.neighborFinset u := hx
    have hsub2 : S.filter (F.Adj u) ⊆ F.neighborFinset u := fun y hy =>
      (F.mem_neighborFinset u y).mpr (𝒜.mp                 hy).2
    have hcardEq := 𝔃                              hsub2 (by
      rw [F.card_neighborFinset_eq_degree, hdeg2 u]
      exact hS_nbr u hu)
    rw [← hcardEq] at hx'
    exact (𝒜.mp                 hx').1
  have h0_pos : 0 < (F.neighborFinset 0).card := by
    rw [F.card_neighborFinset_eq_degree, hdeg2 0]; omega
  obtain ⟨w, hw⟩ := 𝓯.mp               h0_pos
  have hw0 : F.Adj 0 w := (F.mem_neighborFinset 0 w).mp hw
  have hw_notS : w ∉ S := by
    intro hwS
    exact ((F.compl_adj 0 w).mp ((Fᶜ.mem_neighborFinset 0 w).mp hwS)).2 hw0
  have hN0_sub : F.neighborFinset w ⊆ insert 0 (F.neighborFinset 0) := by
    intro y hy
    have hwy : F.Adj w y := (F.mem_neighborFinset w y).mp hy
    by_cases hy0 : y = 0
    · simp [hy0]
    · apply 𝔁                       
      rw [F.mem_neighborFinset]
      by_contra hno0
      have hyS : y ∈ S := (Fᶜ.mem_neighborFinset 0 y).mpr ((F.compl_adj 0 y).mpr ⟨Ne.symm hy0, hno0⟩)
      have hwInS : w ∈ F.neighborFinset y := (F.mem_neighborFinset y w).mpr hwy.symm
      exact hw_notS (hS_sub y hyS hwInS)
  have hno_other : ∀ y ∈ F.neighborFinset w, y = 0 := by
    intro y hy
    rcases 𝓅.mp                 (hN0_sub hy) with rfl | hyN0
    · rfl
    · have h0y : F.Adj 0 y := (F.mem_neighborFinset 0 y).mp hyN0
      have hwy : F.Adj w y := (F.mem_neighborFinset w y).mp hy
      exact absurd hF3 (isNClique_3_tuple F hw0 h0y hwy)
  have hNw_sub0 : F.neighborFinset w ⊆ {0} := fun y hy => 𝔀.mpr                    (hno_other y hy)
  have hw_le1 := (𝒻                   hNw_sub0).trans_eq (𝔄                     0)
  rw [F.card_neighborFinset_eq_degree, hdeg2 w] at hw_le1
  omega

private lemma testBit_ite_pow (b : Bool) (m k : Nat) :
    (if b = true then 2 ^ m else 0).testBit k = (b && decide (m = k)) := by
  cases b <;> simp [Nat.testBit_two_pow]

private lemma ite_pow_lt (b : Bool) {k n : Nat} (hk : k < n) :
    (if b = true then 2 ^ k else 0) < 2 ^ n := by
  cases b <;> [exact Nat.two_pow_pos n; exact 𝓔                    (by decide) hk]

private lemma isValidNorm8_of_graph (F₃ : SimpleGraph (Fin 8)) [DecidableRel F₃.Adj]
    (bi : Fin 3) (m1 m2 m3 : Fin 16)
    (hF₃3 : F₃.CliqueFree 3) (hF₃c4 : F₃ᶜ.CliqueFree 4)
    (hm12 : m1.val ≤ m2.val) (hm23 : m2.val ≤ m3.val)
    (hF₃_0_123 : ∀ i : Fin 3, F₃.Adj 0 ⟨i.val + 1, by omega⟩)
    (hF₃_0_4567 : ∀ a : Fin 4, ¬ F₃.Adj 0 ⟨a.val + 4, by omega⟩)
    (hF₃_ind123 : ∀ i j : Fin 3, ¬ F₃.Adj ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩)
    (hF₃_cross : ∀ i : Fin 3, ∀ a : Fin 4,
      F₃.Adj ⟨i.val + 1, by omega⟩ ⟨a.val + 4, by omega⟩ ↔
      (match i with | 0 => m1.val | 1 => m2.val | 2 => m3.val).testBit a.val = true)
    (hF₂_base : ∀ a b : Fin 4,
      F₃.Adj ⟨a.val + 4, by omega⟩ ⟨b.val + 4, by omega⟩ ↔ base4Adj bi.val a.val b.val = true) :
    (∀ a b : Fin 8, F₃.Adj a b ↔ norm8Adj bi.val m1.val m2.val m3.val a.val b.val = true) ∧
    isValidNorm8 bi.val m1.val m2.val m3.val = true := by
  have hF₃_deg : ∀ x : Fin 8, 2 ≤ F₃.degree x ∧ F₃.degree x ≤ 3 :=
    fun x => F_deg_bounds F₃ hF₃3 hF₃c4 x
  have hF₃_adj_iff : ∀ a b : Fin 8, F₃.Adj a b ↔ norm8Adj bi.val m1.val m2.val m3.val a.val b.val = true := by
    intro a b
    have hpair : ∀ x y : Fin 8, x.val < y.val → (F₃.Adj x y ↔ norm8Adj bi.val m1.val m2.val m3.val x.val y.val = true) := by
      intro x y hxy
      rcases (show x.val = 0 ∨ (x.val ≤ 3 ∧ x.val ≠ 0) ∨ 4 ≤ x.val by omega) with hx0 | ⟨hx3, hx0⟩ | hx4
      · have hx : x = 0 := Fin.ext hx0
        subst hx
        rcases (show y.val ≤ 3 ∨ 4 ≤ y.val by omega) with hy3 | hy4
        · have hy : y = ⟨(y.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have h1 := hF₃_0_123 ⟨y.val - 1, by omega⟩
          rw [← hy] at h1
          simp [norm8Adj, h1]
          omega
        · have hy : y = ⟨(y.val - 4) + 4, by omega⟩ := Fin.ext (by dsimp only; omega)
          have h1 := hF₃_0_4567 ⟨y.val - 4, by omega⟩
          rw [← hy] at h1
          simp [norm8Adj, h1]
          omega
      · rcases (show y.val ≤ 3 ∨ 4 ≤ y.val by omega) with hy3 | hy4
        · have hx : x = ⟨(x.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hy : y = ⟨(y.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have h1 := hF₃_ind123 ⟨x.val - 1, by omega⟩ ⟨y.val - 1, by omega⟩
          rw [← hx, ← hy] at h1
          simp only [norm8Adj, 𝓃            hxy, beq_iff_eq, ↓reduceIte,
            𝓨               hxy.le, 𝓣                hxy.le,
            show x.val ≠ 0 by omega, hy3]
          exact iff_of_false h1 𝔓                 
        · have hx : x = ⟨(x.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hy : y = ⟨(y.val - 4) + 4, by omega⟩ := Fin.ext (by dsimp only; omega)
          have h1 := hF₃_cross ⟨x.val - 1, by omega⟩ ⟨y.val - 4, by omega⟩
          rw [← hx, ← hy] at h1
          simp only [norm8Adj, 𝓃            hxy, beq_iff_eq, ↓reduceIte,
            𝓨               hxy.le, 𝓣                hxy.le,
            show x.val ≠ 0 by omega, show ¬ y.val ≤ 3 by omega, show x.val ≤ 3 by omega]
          rw [h1]
          rcases (show x.val = 1 ∨ x.val = 2 ∨ x.val = 3 by omega) with h | h | h <;> simp [h]
      · have hx : x = ⟨(x.val - 4) + 4, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hy : y = ⟨(y.val - 4) + 4, by omega⟩ := Fin.ext (by dsimp only; omega)
        have h1 := hF₂_base ⟨x.val - 4, by omega⟩ ⟨y.val - 4, by omega⟩
        rw [← hx, ← hy] at h1
        simp only [norm8Adj, 𝓃            hxy, beq_iff_eq, ↓reduceIte,
          𝓨               hxy.le, 𝓣                hxy.le,
          show x.val ≠ 0 by omega, show ¬ y.val ≤ 3 by omega, show ¬ x.val ≤ 3 by omega]
        exact h1
    by_cases hab : a = b
    · subst hab; simp [norm8Adj]
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · exact hpair a b h
      · have hsym : norm8Adj bi.val m1.val m2.val m3.val a.val b.val =
            norm8Adj bi.val m1.val m2.val m3.val b.val a.val := by
          simp only [norm8Adj, beq_iff_eq, show ¬ a.val = b.val by omega,
            show ¬ b.val = a.val by omega, ↓reduceIte, 𝓫           , 𝓬           ]
        rw [F₃.adj_comm, hsym]
        exact hpair b a h
  have hopt_one : ∀ (v : Fin 8) (m : Fin 16),
      F₃.Adj v 0 →
      (∀ j : Fin 3, ¬ F₃.Adj v ⟨j.val + 1, by omega⟩) →
      (∀ a : Fin 4, F₃.Adj v ⟨a.val + 4, by omega⟩ ↔ m.val.testBit a.val = true) →
      isValidOpt4 bi.val m.val = true := by
    intro v m hv0 hv_ind hv_cross
    have hdeg := hF₃_deg v
    have hdeg_split : F₃.degree v = 1 + pop4 m.val := by
      rw [pop4_eq_card_testBit m, ← F₃.card_neighborFinset_eq_degree]
      have hnbr_eq : F₃.neighborFinset v =
          insert 0 ((𝒢.filter           fun a : Fin 4 => m.val.testBit a.val = true).image
            (fun a : Fin 4 => (⟨a.val + 4, by omega⟩ : Fin 8))) := by
        ext x
        rw [F₃.mem_neighborFinset, 𝓅                , 𝒬               ]
        constructor
        · intro hx
          rcases (show x.val = 0 ∨ (x.val ≤ 3 ∧ x.val ≠ 0) ∨ 4 ≤ x.val by omega) with h0 | ⟨h3, h0⟩ | h4
          · exact Or.inl (Fin.ext h0)
          · exfalso
            have hx' : x = ⟨(x.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hx'] at hx
            exact hv_ind ⟨x.val - 1, by omega⟩ hx
          · right
            refine ⟨⟨x.val - 4, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
            rw [𝒜                ]
            refine ⟨𝒩               _, ?_⟩
            have hx' : x = ⟨(x.val - 4) + 4, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hx'] at hx
            exact (hv_cross ⟨x.val - 4, by omega⟩).mp hx
        · rintro (rfl | ⟨a, ha, rfl⟩)
          · exact hv0
          · exact (hv_cross a).mpr (𝒜.mp                 ha).2
      rw [hnbr_eq, 𝒵                           , 𝒱                             ]
      · omega
      · intro a b hab; have := congrArg Fin.val hab; dsimp only at this; exact Fin.ext (by omega)
      · intro hmem; obtain ⟨a, _, ha⟩ := 𝒬.mp                hmem; have := congrArg Fin.val ha; dsimp only at this; omega
    have hsz : pop4 m.val = 1 ∨ pop4 m.val = 2 := by omega
    have hnoAdj : ([0,1,2,3] : List Nat).all (fun a => ([0,1,2,3] : List Nat).all fun b =>
        if m.val.testBit a && m.val.testBit b then !base4Adj bi.val a b else true) = true := by
      simp only [𝒽               ]
      intro a ha b hb
      by_cases htest : m.val.testBit a && m.val.testBit b
      · simp only [htest, ↓reduceIte, 𝓆                ]
        have ha4 : a < 4 := by simp at ha; omega
        have hb4 : b < 4 := by simp at hb; omega
        have hma : m.val.testBit a = true := (𝒞                _ _ ▸ htest).1
        have hmb : m.val.testBit b = true := (𝒞                _ _ ▸ htest).2
        have hva : F₃.Adj v ⟨a + 4, by omega⟩ := (hv_cross ⟨a, ha4⟩).mpr hma
        have hvb : F₃.Adj v ⟨b + 4, by omega⟩ := (hv_cross ⟨b, hb4⟩).mpr hmb
        by_contra hadj
        simp only [𝓇                ] at hadj
        have hab_adj : F₃.Adj ⟨a + 4, by omega⟩ ⟨b + 4, by omega⟩ :=
          (hF₂_base ⟨a, ha4⟩ ⟨b, hb4⟩).mpr hadj
        exact isNClique_3_tuple F₃ hva hvb hab_adj hF₃3
      · simp [htest]
    simp only [isValidOpt4]
    exact (𝒞                _ _).mpr ⟨by rcases hsz with h | h <;> simp [h], hnoAdj⟩
  have hopt0 : isValidOpt4 bi.val m1.val = true :=
    hopt_one 1 m1 ((F₃.adj_comm 0 1).mp (hF₃_0_123 0)) (hF₃_ind123 0) (fun a => hF₃_cross 0 a)
  have hopt1 : isValidOpt4 bi.val m2.val = true :=
    hopt_one 2 m2 ((F₃.adj_comm 0 2).mp (hF₃_0_123 1)) (hF₃_ind123 1) (fun a => hF₃_cross 1 a)
  have hopt2 : isValidOpt4 bi.val m3.val = true :=
    hopt_one 3 m3 ((F₃.adj_comm 0 3).mp (hF₃_0_123 2)) (hF₃_ind123 2) (fun a => hF₃_cross 2 a)
  have hdeg47 : ([4,5,6,7] : List Nat).all (fun a =>
      let d := ([0,1,2,3,4,5,6,7].filter fun b => norm8Adj bi.val m1.val m2.val m3.val a b).length
      2 ≤ d && d ≤ 3) = true := by
    simp only [𝒽               , decide_eq_true_eq, 𝒞               ]
    intro a ha
    have ha8 : a < 8 := by simp at ha; omega
    let va : Fin 8 := ⟨a, ha8⟩
    have hlen : ([0,1,2,3,4,5,6,7].filter fun b => norm8Adj bi.val m1.val m2.val m3.val a b).length =
        F₃.degree va := by
      rw [← F₃.card_neighborFinset_eq_degree]
      have hnodup : ([0,1,2,3,4,5,6,7].filter fun b => norm8Adj bi.val m1.val m2.val m3.val a b).Nodup :=
        List.Nodup.filter _ (by decide)
      rw [← 𝔊                           hnodup]
      apply 𝓂               (fun b _ => ⟨b, by
        have : b ∈ [0,1,2,3,4,5,6,7] := (𝓦.mp               (𝓗.mp                 ‹_›)).1
        simp at this; omega⟩)
      · intro b hb
        rw [F₃.mem_neighborFinset, hF₃_adj_iff]
        exact (𝓦.mp               (𝓗.mp                 hb)).2
      · intro b₁ _ b₂ _ h; exact congrArg Fin.val h
      · intro b hb
        rw [F₃.mem_neighborFinset, hF₃_adj_iff] at hb
        refine ⟨b.val, 𝓗.mpr                 (𝓦.mpr               ⟨by rcases b with ⟨b, hb8⟩; interval_cases b <;> dsimp only <;> decide, hb⟩), Fin.ext rfl⟩
    rw [hlen]
    exact hF₃_deg va
  have hno4ind : (quads8.all fun (a, b, c, d) =>
      norm8Adj bi.val m1.val m2.val m3.val a b || norm8Adj bi.val m1.val m2.val m3.val a c ||
      norm8Adj bi.val m1.val m2.val m3.val a d || norm8Adj bi.val m1.val m2.val m3.val b c ||
      norm8Adj bi.val m1.val m2.val m3.val b d || norm8Adj bi.val m1.val m2.val m3.val c d) = true := by
    rw [𝒽               ]
    intro q hq
    rcases q with ⟨a, b, c, d⟩
    have ⟨hab, hbc, hcd, hd8⟩ := quads8_spec (a, b, c, d) hq
    dsimp only at hab hbc hcd hd8
    have ha8 : a < 8 := by omega
    have hb8 : b < 8 := by omega
    have hc8 : c < 8 := by omega
    let v0 : Fin 8 := ⟨a, ha8⟩; let v1 : Fin 8 := ⟨b, hb8⟩
    let v2 : Fin 8 := ⟨c, hc8⟩; let v3 : Fin 8 := ⟨d, hd8⟩
    by_contra hno
    simp only [𝓧              , not_or, 𝓠               ] at hno
    rcases hno with ⟨⟨⟨⟨⟨h01f, h02f⟩, h03f⟩, h12f⟩, h13f⟩, h23f⟩
    have h01 : F₃ᶜ.Adj v0 v1 := (F₃.compl_adj _ _).mpr ⟨Fin.ne_of_val_ne (by dsimp only [v0, v1]; omega), fun h => 𝒯                (((hF₃_adj_iff v0 v1).mp h).symm.trans h01f)⟩
    have h02 : F₃ᶜ.Adj v0 v2 := (F₃.compl_adj _ _).mpr ⟨Fin.ne_of_val_ne (by dsimp only [v0, v2]; omega), fun h => 𝒯                (((hF₃_adj_iff v0 v2).mp h).symm.trans h02f)⟩
    have h03 : F₃ᶜ.Adj v0 v3 := (F₃.compl_adj _ _).mpr ⟨Fin.ne_of_val_ne (by dsimp only [v0, v3]; omega), fun h => 𝒯                (((hF₃_adj_iff v0 v3).mp h).symm.trans h03f)⟩
    have h12 : F₃ᶜ.Adj v1 v2 := (F₃.compl_adj _ _).mpr ⟨Fin.ne_of_val_ne (by dsimp only [v1, v2]; omega), fun h => 𝒯                (((hF₃_adj_iff v1 v2).mp h).symm.trans h12f)⟩
    have h13 : F₃ᶜ.Adj v1 v3 := (F₃.compl_adj _ _).mpr ⟨Fin.ne_of_val_ne (by dsimp only [v1, v3]; omega), fun h => 𝒯                (((hF₃_adj_iff v1 v3).mp h).symm.trans h13f)⟩
    have h23 : F₃ᶜ.Adj v2 v3 := (F₃.compl_adj _ _).mpr ⟨Fin.ne_of_val_ne (by dsimp only [v2, v3]; omega), fun h => 𝒯                (((hF₃_adj_iff v2 v3).mp h).symm.trans h23f)⟩
    exact isNClique_4_tuple F₃ᶜ h01 h02 h03 h12 h13 h23 hF₃c4
  refine ⟨hF₃_adj_iff, ?_⟩
  simp only [isValidNorm8, 𝒞               , decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨hm12, hm23⟩, hopt0⟩, hopt1⟩, hopt2⟩, hdeg47⟩, hno4ind⟩

private lemma normF_to_hcomp (F : SimpleGraph (Fin 8)) [DecidableRel F.Adj]
    (hF3 : F.CliqueFree 3) (hFc4 : Fᶜ.CliqueFree 4) :
    ∃ hi : Fin 3, ∃ σ : Fin 8 ≃ Fin 8,
      ∀ a b : Fin 8, F.Adj (σ a) (σ b) ↔ (hcompRow hi.val a.val).testBit b.val = true := by
  obtain ⟨x₀, hx₀⟩ := F_exists_deg_three F hF3 hFc4
  let N := F.neighborFinset x₀
  let Nc := Fᶜ.neighborFinset x₀
  have hNcard : N.card = 3 := by rwa [F.card_neighborFinset_eq_degree]
  have hNccard : Nc.card = 4 := by
    have hc := F.degree_compl x₀
    rw [𝒿               , hx₀] at hc
    rwa [← Fᶜ.card_neighborFinset_eq_degree] at hc
  let eN : Fin 3 ≃ N := (𝒹                        (by simp [hNcard])).symm
  let eNc : Fin 4 ≃ Nc := (𝒹                        (by simp [hNccard])).symm
  let p₁ : Fin 8 → Fin 8 := fun i =>
    if i.val = 0 then x₀
    else if h1 : i.val ≤ 3 then (eN ⟨i.val - 1, by omega⟩).1
    else (eNc ⟨i.val - 4, by omega⟩).1
  have hp₁ : 𝒪                  p₁ := by
    intro i j hij
    have hx₀N : x₀ ∉ N := fun h => F.loopless.irrefl x₀ ((F.mem_neighborFinset x₀ x₀).mp h)
    have hx₀Nc : x₀ ∉ Nc := fun h => Fᶜ.loopless.irrefl x₀ ((Fᶜ.mem_neighborFinset x₀ x₀).mp h)
    have hdisj : Disjoint N Nc := by
      rw [𝒾                   ]
      intro y hy1 hy2
      exact ((F.compl_adj x₀ y).mp ((Fᶜ.mem_neighborFinset x₀ y).mp hy2)).2
        ((F.mem_neighborFinset x₀ y).mp hy1)
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (by omega)
    · exfalso
      simp only [p₁, if_pos hi0, if_neg hj0] at hij
      split_ifs at hij with hj3
      · exact hx₀N (hij ▸ (eN _).2)
      · exact hx₀Nc (hij ▸ (eNc _).2)
    · exfalso
      simp only [p₁, if_neg hi0, if_pos hj0] at hij
      split_ifs at hij with hi3
      · exact hx₀N (hij.symm ▸ (eN _).2)
      · exact hx₀Nc (hij.symm ▸ (eNc _).2)
    · simp only [p₁, if_neg hi0, if_neg hj0] at hij
      by_cases hi3 : i.val ≤ 3 <;> by_cases hj3 : j.val ≤ 3
      · simp only [dif_pos hi3, dif_pos hj3] at hij
        have heq := eN.injective (Subtype.ext hij)
        have hv := congrArg Fin.val heq
        exact Fin.ext (by simp at hv; omega)
      · exfalso
        simp only [dif_pos hi3, dif_neg hj3] at hij
        exact 𝒾.mp                    hdisj (eN _).2 (hij ▸ (eNc _).2)
      · exfalso
        simp only [dif_neg hi3, dif_pos hj3] at hij
        exact 𝒾.mp                    hdisj (hij.symm ▸ (eN _).2) (eNc _).2
      · simp only [dif_neg hi3, dif_neg hj3] at hij
        have heq := eNc.injective (Subtype.ext hij)
        have hv := congrArg Fin.val heq
        exact Fin.ext (by simp at hv; omega)
  let σ₁ : Fin 8 ≃ Fin 8 := Equiv.ofBijective p₁ ((𝒳                             ).mp hp₁)
  let F₁ : SimpleGraph (Fin 8) := F.comap σ₁
  have hF₁3 : F₁.CliqueFree 3 := cliqueFree_of_comap σ₁ σ₁.injective (fun _ _ h => h) hF3
  have hF₁c4 : F₁ᶜ.CliqueFree 4 := cliqueFree_of_comap (H := F₁ᶜ) σ₁ σ₁.injective
    (fun _ _ h => (F.compl_adj _ _).mpr ⟨σ₁.injective.ne h.1, h.2⟩) hFc4
  have h0_N : ∀ i : Fin 3, F₁.Adj 0 ⟨i.val + 1, by omega⟩ := by
    intro i
    change F.Adj (p₁ 0) (p₁ ⟨i.val + 1, by omega⟩)
    simp only [p₁, Fin.val_zero, ↓reduceIte, show i.val + 1 ≠ 0 by omega,
      show i.val + 1 ≤ 3 by omega, ↓reduceDIte]
    exact (F.mem_neighborFinset x₀ _).mp (eN ⟨i.val, i.isLt⟩).2
  have h0_Nc : ∀ a : Fin 4, ¬ F₁.Adj 0 ⟨a.val + 4, by omega⟩ := by
    intro a
    change ¬ F.Adj (p₁ 0) (p₁ ⟨a.val + 4, by omega⟩)
    simp only [p₁, Fin.val_zero, ↓reduceIte, show a.val + 4 ≠ 0 by omega,
      show ¬ a.val + 4 ≤ 3 by omega, ↓reduceDIte]
    exact ((F.compl_adj x₀ _).mp ((Fᶜ.mem_neighborFinset x₀ _).mp (eNc ⟨a.val, a.isLt⟩).2)).2
  let H4 : SimpleGraph (Fin 4) := F₁.comap (fun a : Fin 4 => ⟨a.val + 4, by omega⟩)
  let c4val : Nat :=
    (if decide (H4.Adj 0 1) then 2 ^ 0 else 0) |||
    (if decide (H4.Adj 0 2) then 2 ^ 1 else 0) |||
    (if decide (H4.Adj 0 3) then 2 ^ 2 else 0) |||
    (if decide (H4.Adj 1 2) then 2 ^ 3 else 0) |||
    (if decide (H4.Adj 1 3) then 2 ^ 4 else 0) |||
    (if decide (H4.Adj 2 3) then 2 ^ 5 else 0)
  have hc4lt : c4val < 64 :=
    𝒥                 (𝒥                 (𝒥                 (𝒥                
      (𝒥                 (ite_pow_lt _ (by decide : 0 < 6)) (ite_pow_lt _ (by decide : 1 < 6)))
      (ite_pow_lt _ (by decide : 2 < 6))) (ite_pow_lt _ (by decide : 3 < 6)))
      (ite_pow_lt _ (by decide : 4 < 6))) (ite_pow_lt _ (by decide : 5 < 6))
  let c4 : Fin 64 := ⟨c4val, hc4lt⟩
  have hg4_iff : ∀ a b : Fin 4, g4Adj c4.val a.val b.val = true ↔ H4.Adj a b := by
    intro a b
    have hlo : ∀ i j : Fin 4, i.val < j.val →
        (g4Adj c4.val i.val j.val = true ↔ H4.Adj i j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | (dsimp [g4Adj, c4]; simp only [c4val, 𝒶             , testBit_ite_pow]; simp)
    by_cases heq : a = b
    · subst heq; simp [g4Adj]
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne heq) with h | h
      · exact hlo a b h
      · have hg_sym : g4Adj c4.val a.val b.val = g4Adj c4.val b.val a.val := by
          simp only [g4Adj, beq_iff_eq, show ¬ a.val = b.val by omega, show ¬ b.val = a.val by omega,
            ↓reduceIte, 𝓫           , 𝓬           ]
        rw [hg_sym, H4.adj_comm]
        exact hlo b a h
  have hc4_33 : is33Free4 c4.val = true := by
    simp only [is33Free4, 𝒽               ]
    intro a ha b hb d hd
    by_cases hlt : a < b && b < d
    · rw [if_pos hlt]
      have ha4 : a < 4 := by simp at ha; omega
      have hb4 : b < 4 := by simp at hb; omega
      have hd4 : d < 4 := by simp at hd; omega
      have hlt' : a < b ∧ b < d := by simpa using hlt
      let fa : Fin 4 := ⟨a, ha4⟩; let fb : Fin 4 := ⟨b, hb4⟩; let fd : Fin 4 := ⟨d, hd4⟩
      have hne_ab : fa ≠ fb := Fin.ne_of_val_ne (by dsimp [fa, fb]; omega)
      have hne_ad : fa ≠ fd := Fin.ne_of_val_ne (by dsimp [fa, fd]; omega)
      have hne_bd : fb ≠ fd := Fin.ne_of_val_ne (by dsimp [fb, fd]; omega)
      let u1 : Fin 8 := ⟨fa.val + 4, by omega⟩
      let u2 : Fin 8 := ⟨fb.val + 4, by omega⟩
      let u3 : Fin 8 := ⟨fd.val + 4, by omega⟩
      have hnot3 : ¬ (H4.Adj fa fb ∧ H4.Adj fa fd ∧ H4.Adj fb fd) := by
        rintro ⟨hab, had, hbd⟩
        exact isNClique_3_tuple F₁ hab had hbd hF₁3
      have hor3 : H4.Adj fa fb ∨ H4.Adj fa fd ∨ H4.Adj fb fd := by
        by_contra hno
        push Not at hno
        have h01 : F₁ᶜ.Adj 0 u1 := (F₁.compl_adj 0 u1).mpr ⟨Fin.ne_of_val_ne (by dsimp [u1]; omega), h0_Nc fa⟩
        have h02 : F₁ᶜ.Adj 0 u2 := (F₁.compl_adj 0 u2).mpr ⟨Fin.ne_of_val_ne (by dsimp [u2]; omega), h0_Nc fb⟩
        have h03 : F₁ᶜ.Adj 0 u3 := (F₁.compl_adj 0 u3).mpr ⟨Fin.ne_of_val_ne (by dsimp [u3]; omega), h0_Nc fd⟩
        have h12 : F₁ᶜ.Adj u1 u2 := (F₁.compl_adj u1 u2).mpr ⟨Fin.ne_of_val_ne (by change fa.val + 4 ≠ fb.val + 4; dsimp [fa, fb]; omega), hno.1⟩
        have h13 : F₁ᶜ.Adj u1 u3 := (F₁.compl_adj u1 u3).mpr ⟨Fin.ne_of_val_ne (by change fa.val + 4 ≠ fd.val + 4; dsimp [fa, fd]; omega), hno.2.1⟩
        have h23 : F₁ᶜ.Adj u2 u3 := (F₁.compl_adj u2 u3).mpr ⟨Fin.ne_of_val_ne (by change fb.val + 4 ≠ fd.val + 4; dsimp [fb, fd]; omega), hno.2.2⟩
        exact isNClique_4_tuple F₁ᶜ h01 h02 h03 h12 h13 h23 hF₁c4
      have h1 : g4Adj c4.val a b = true ↔ H4.Adj fa fb := hg4_iff fa fb
      have h2 : g4Adj c4.val a d = true ↔ H4.Adj fa fd := hg4_iff fa fd
      have h3 : g4Adj c4.val b d = true ↔ H4.Adj fb fd := hg4_iff fb fd
      cases hab_b : g4Adj c4.val a b <;> cases had_b : g4Adj c4.val a d <;> cases hbd_b : g4Adj c4.val b d <;>
        simp_all
    · simp [hlt]
  obtain ⟨bi, q4, hq4mem, hq4iso⟩ := base4_classify c4 hc4_33
  have ⟨hq4_lt, hq4_inj⟩ := perms4_inj q4 hq4mem
  let p₂ : Fin 8 → Fin 8 := fun a =>
    if ha : a.val ≤ 3 then a
    else ⟨q4 (a.val - 4) + 4, by have hq := hq4_lt ⟨a.val - 4, by omega⟩; dsimp only at hq; omega⟩
  have hp₂ : 𝒪                  p₂ := by
    intro a b hab
    by_cases ha : a.val ≤ 3 <;> by_cases hb : b.val ≤ 3
    · simp only [p₂, dif_pos ha, dif_pos hb] at hab; exact hab
    · simp only [p₂, dif_pos ha, dif_neg hb] at hab; exfalso; have := congrArg Fin.val hab; dsimp only at this; omega
    · simp only [p₂, dif_neg ha, dif_pos hb] at hab; exfalso; have := congrArg Fin.val hab; dsimp only at this; omega
    · simp only [p₂, dif_neg ha, dif_neg hb] at hab
      have hq := hq4_inj ⟨a.val - 4, by omega⟩ ⟨b.val - 4, by omega⟩ (by
        have := congrArg Fin.val hab; dsimp only at this
        change q4 (a.val - 4) = q4 (b.val - 4)
        omega)
      have := congrArg Fin.val hq
      exact Fin.ext (by dsimp only at this; omega)
  let σ₂ : Fin 8 ≃ Fin 8 := Equiv.ofBijective p₂ ((𝒳                             ).mp hp₂)
  let F₂ : SimpleGraph (Fin 8) := F₁.comap σ₂
  -- Now sort {1, 2, 3} by their 4-bit neighborhoods in {4, 5, 6, 7}
  let nbr4 (i : Fin 3) : Nat :=
    (if decide (F₂.Adj ⟨i.val + 1, by omega⟩ 4) then 2 ^ 0 else 0) |||
    (if decide (F₂.Adj ⟨i.val + 1, by omega⟩ 5) then 2 ^ 1 else 0) |||
    (if decide (F₂.Adj ⟨i.val + 1, by omega⟩ 6) then 2 ^ 2 else 0) |||
    (if decide (F₂.Adj ⟨i.val + 1, by omega⟩ 7) then 2 ^ 3 else 0)
  have hnbr4_lt : ∀ i : Fin 3, nbr4 i < 16 := fun _ =>
    𝒥                 (𝒥                 (𝒥                
      (ite_pow_lt _ (by decide : 0 < 4)) (ite_pow_lt _ (by decide : 1 < 4)))
      (ite_pow_lt _ (by decide : 2 < 4))) (ite_pow_lt _ (by decide : 3 < 4))
  -- Explicit 3-element sorting permutation on Fin 3
  let r3 : Fin 3 → Fin 3 :=
    if nbr4 0 ≤ nbr4 1 then
      if nbr4 1 ≤ nbr4 2 then ![0, 1, 2]
      else if nbr4 0 ≤ nbr4 2 then ![0, 2, 1]
      else ![2, 0, 1]
    else
      if nbr4 0 ≤ nbr4 2 then ![1, 0, 2]
      else if nbr4 1 ≤ nbr4 2 then ![1, 2, 0]
      else ![2, 1, 0]
  have hr3_inj : 𝒪                  r3 := by
    dsimp [r3]
    split_ifs <;> intro i j hij <;> fin_cases i <;> fin_cases j <;> simp_all
  have hr3_mono : nbr4 (r3 0) ≤ nbr4 (r3 1) ∧ nbr4 (r3 1) ≤ nbr4 (r3 2) := by
    dsimp [r3]
    split_ifs <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      exact ⟨by omega, by omega⟩
  let p₃ : Fin 8 → Fin 8 := fun a =>
    if ha0 : a.val = 0 then 0
    else if ha3 : a.val ≤ 3 then ⟨(r3 ⟨a.val - 1, by omega⟩).val + 1, by omega⟩
    else a
  have hp₃ : 𝒪                  p₃ := by
    intro a b hab
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [p₃, dif_pos ha0, dif_neg hb0] at hab
      exfalso; split_ifs at hab
      · have := congrArg Fin.val hab; simp at this
      · have := congrArg Fin.val hab; simp at this; omega
    · simp only [p₃, dif_neg ha0, dif_pos hb0] at hab
      exfalso; split_ifs at hab
      · have := congrArg Fin.val hab; simp at this
      · have := congrArg Fin.val hab; simp at this; omega
    · simp only [p₃, dif_neg ha0, dif_neg hb0] at hab
      by_cases ha3 : a.val ≤ 3 <;> by_cases hb3 : b.val ≤ 3
      · simp only [dif_pos ha3, dif_pos hb3] at hab
        have h1 := hr3_inj (Fin.ext (by have := congrArg Fin.val hab; simp at this; omega))
        have h2 := congrArg Fin.val h1
        exact Fin.ext (by simp at h2; omega)
      · simp only [dif_pos ha3, dif_neg hb3] at hab
        exfalso; have := congrArg Fin.val hab; simp at this; omega
      · simp only [dif_neg ha3, dif_pos hb3] at hab
        exfalso; have := congrArg Fin.val hab; simp at this; omega
      · simp only [dif_neg ha3, dif_neg hb3] at hab; exact hab
  let σ₃ : Fin 8 ≃ Fin 8 := Equiv.ofBijective p₃ ((𝒳                             ).mp hp₃)
  let σpre : Fin 8 ≃ Fin 8 := σ₃.trans (σ₂.trans σ₁)
  let F₃ : SimpleGraph (Fin 8) := F.comap σpre
  have hF₃_iso : F₃ ≃g F :=
    { toEquiv := σpre, map_rel_iff' := Iff.rfl }
  have hF₃3 : F₃.CliqueFree 3 := cliqueFree_of_comap σpre σpre.injective (fun _ _ h => h) hF3
  have hF₃c4 : F₃ᶜ.CliqueFree 4 := cliqueFree_of_comap (H := F₃ᶜ) σpre σpre.injective
    (fun _ _ h => (F.compl_adj _ _).mpr ⟨σpre.injective.ne h.1, h.2⟩) hFc4
  let m1 : Fin 16 := ⟨nbr4 (r3 0), hnbr4_lt _⟩
  let m2 : Fin 16 := ⟨nbr4 (r3 1), hnbr4_lt _⟩
  let m3 : Fin 16 := ⟨nbr4 (r3 2), hnbr4_lt _⟩
  have hF₂_base : ∀ a b : Fin 4, F₃.Adj ⟨a.val + 4, by omega⟩ ⟨b.val + 4, by omega⟩ ↔ base4Adj bi.val a.val b.val = true := by
    intro a b
    have hσ3a : p₃ ⟨a.val + 4, by omega⟩ = ⟨a.val + 4, by omega⟩ := by simp [p₃]
    have hσ3b : p₃ ⟨b.val + 4, by omega⟩ = ⟨b.val + 4, by omega⟩ := by simp [p₃]
    have hσ2a : p₂ ⟨a.val + 4, by omega⟩ = ⟨q4 a.val + 4, by have := hq4_lt a; omega⟩ := by simp [p₂]
    have hσ2b : p₂ ⟨b.val + 4, by omega⟩ = ⟨q4 b.val + 4, by have := hq4_lt b; omega⟩ := by simp [p₂]
    change F₁.Adj (p₂ (p₃ ⟨a.val + 4, by omega⟩)) (p₂ (p₃ ⟨b.val + 4, by omega⟩)) ↔ _
    rw [hσ3a, hσ3b, hσ2a, hσ2b]
    have heq : H4.Adj ⟨q4 a.val, hq4_lt a⟩ ⟨q4 b.val, hq4_lt b⟩ ↔ base4Adj bi.val a.val b.val = true := by
      rw [← hg4_iff ⟨q4 a.val, hq4_lt a⟩ ⟨q4 b.val, hq4_lt b⟩]
      have hiso := (𝒽.mp                ((𝒽.mp                hq4iso) a.val (by fin_cases a <;> simp)) b.val (by fin_cases b <;> simp))
      simp only [beq_iff_eq] at hiso
      simp only [hiso]
    exact heq
  have hF₃_0_123 : ∀ i : Fin 3, F₃.Adj 0 ⟨i.val + 1, by omega⟩ := by
    intro i
    change F₁.Adj (p₂ (p₃ 0)) (p₂ (p₃ ⟨i.val + 1, by omega⟩))
    have h0 : p₂ (p₃ 0) = 0 := by simp [p₃, p₂]
    have hi : p₂ (p₃ ⟨i.val + 1, by omega⟩) = ⟨(r3 i).val + 1, by omega⟩ := by
      simp [p₃, p₂]
    rw [h0, hi]
    exact h0_N (r3 i)
  have hF₃_0_4567 : ∀ a : Fin 4, ¬ F₃.Adj 0 ⟨a.val + 4, by omega⟩ := by
    intro a
    change ¬ F₁.Adj (p₂ (p₃ 0)) (p₂ (p₃ ⟨a.val + 4, by omega⟩))
    have h0 : p₂ (p₃ 0) = 0 := by simp [p₃, p₂]
    have ha : p₂ (p₃ ⟨a.val + 4, by omega⟩) = ⟨q4 a.val + 4, by have := hq4_lt a; omega⟩ := by
      simp [p₃, p₂]
    rw [h0, ha]
    exact h0_Nc ⟨q4 a.val, hq4_lt a⟩
  have hF₃_ind123 : ∀ i j : Fin 3, ¬ F₃.Adj ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ :=
    fun i j hij => isNClique_3_tuple F₃ (hF₃_0_123 i) (hF₃_0_123 j) hij hF₃3
  have hF₃_cross : ∀ i : Fin 3, ∀ a : Fin 4,
      F₃.Adj ⟨i.val + 1, by omega⟩ ⟨a.val + 4, by omega⟩ ↔
      (match i with | 0 => m1.val | 1 => m2.val | 2 => m3.val).testBit a.val = true := by
    intro i a
    have hp3i : p₃ ⟨i.val + 1, by omega⟩ = ⟨(r3 i).val + 1, by omega⟩ := by simp [p₃]
    have hp3a : p₃ ⟨a.val + 4, by omega⟩ = ⟨a.val + 4, by omega⟩ := by simp [p₃]
    have hadj : F₃.Adj ⟨i.val + 1, by omega⟩ ⟨a.val + 4, by omega⟩ ↔
        F₂.Adj ⟨(r3 i).val + 1, by omega⟩ ⟨a.val + 4, by omega⟩ := by
      change F₁.Adj (p₂ (p₃ ⟨i.val + 1, by omega⟩)) (p₂ (p₃ ⟨a.val + 4, by omega⟩)) ↔ _
      rw [hp3i, hp3a]; rfl
    rw [hadj]
    have htb : ∀ j : Fin 3, (nbr4 j).testBit a.val = true ↔ F₂.Adj ⟨j.val + 1, by omega⟩ ⟨a.val + 4, by omega⟩ := by
      intro j
      rcases a with ⟨a, ha⟩
      interval_cases a <;> dsimp only [nbr4] <;> simp only [𝒶             , testBit_ite_pow] <;> simp
    rcases i with ⟨i, hi⟩
    interval_cases i
    · exact (htb (r3 0)).symm
    · exact (htb (r3 1)).symm
    · exact (htb (r3 2)).symm
  obtain ⟨hF₃_adj_iff, hvalid⟩ := isValidNorm8_of_graph F₃ bi m1 m2 m3 hF₃3 hF₃c4
    hr3_mono.1 hr3_mono.2 hF₃_0_123 hF₃_0_4567 hF₃_ind123 hF₃_cross hF₂_base
  rcases norm8_classify bi m1 m2 m3 hvalid with ⟨hhi, hp_lt, hp_inj, hp_iso⟩
  let qFin : Fin 8 → Fin 8 := fun a => ⟨normHPerm bi.val m1.val m2.val m3.val a.val, hp_lt a⟩
  have hqFin : 𝒪                  qFin := fun a b hab => hp_inj a b (congrArg Fin.val hab)
  let σ₄ : Fin 8 ≃ Fin 8 := Equiv.ofBijective qFin ((𝒳                             ).mp hqFin)
  refine ⟨⟨normHClass bi.val m1.val m2.val m3.val, hhi⟩, σ₄.trans σpre, ?_⟩
  intro a b
  change F₃.Adj (qFin a) (qFin b) ↔ _
  rw [hF₃_adj_iff, hp_iso a b]

private lemma classify_GA (GA : SimpleGraph (Fin 5)) [DecidableRel GA.Adj]
    (hGA3 : GA.CliqueFree 3) (hGAc4 : GAᶜ.CliqueFree 4) :
    ∃ ai : Fin 9, ∃ σ : Fin 5 ≃ Fin 5,
      ∀ i j : Fin 5, GA.Adj (σ i) (σ j) ↔ modelAAdj ai.val i.val j.val = true := by
  let c5val : Nat :=
    (if decide (GA.Adj 0 1) then 2 ^ 0 else 0) |||
    (if decide (GA.Adj 0 2) then 2 ^ 1 else 0) |||
    (if decide (GA.Adj 0 3) then 2 ^ 2 else 0) |||
    (if decide (GA.Adj 0 4) then 2 ^ 3 else 0) |||
    (if decide (GA.Adj 1 2) then 2 ^ 4 else 0) |||
    (if decide (GA.Adj 1 3) then 2 ^ 5 else 0) |||
    (if decide (GA.Adj 1 4) then 2 ^ 6 else 0) |||
    (if decide (GA.Adj 2 3) then 2 ^ 7 else 0) |||
    (if decide (GA.Adj 2 4) then 2 ^ 8 else 0) |||
    (if decide (GA.Adj 3 4) then 2 ^ 9 else 0)
  have hc5lt : c5val < 1024 :=
    𝒥                 (𝒥                 (𝒥                 (𝒥                
      (𝒥                 (𝒥                 (𝒥                 (𝒥                
      (𝒥                 (ite_pow_lt _ (by decide : 0 < 10)) (ite_pow_lt _ (by decide : 1 < 10)))
      (ite_pow_lt _ (by decide : 2 < 10))) (ite_pow_lt _ (by decide : 3 < 10)))
      (ite_pow_lt _ (by decide : 4 < 10))) (ite_pow_lt _ (by decide : 5 < 10)))
      (ite_pow_lt _ (by decide : 6 < 10))) (ite_pow_lt _ (by decide : 7 < 10)))
      (ite_pow_lt _ (by decide : 8 < 10))) (ite_pow_lt _ (by decide : 9 < 10))
  let c5 : Fin 1024 := ⟨c5val, hc5lt⟩
  have hg5_iff : ∀ i j : Fin 5, g5Adj c5.val i.val j.val = true ↔ GA.Adj i j := by
    intro i j
    have hlo : ∀ u v : Fin 5, u.val < v.val → (g5Adj c5.val u.val v.val = true ↔ GA.Adj u v) := by
      intro u v huv
      fin_cases u <;> fin_cases v <;>
        first
        | exact absurd huv (by decide)
        | (dsimp [g5Adj, c5]; simp only [c5val, 𝒶             , testBit_ite_pow]; simp)
    by_cases heq : i = j
    · subst heq; simp [g5Adj]
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne heq) with h | h
      · exact hlo i j h
      · have hsym : g5Adj c5.val i.val j.val = g5Adj c5.val j.val i.val := by
          simp only [g5Adj, beq_iff_eq, show ¬ i.val = j.val by omega,
            show ¬ j.val = i.val by omega, ↓reduceIte, 𝓫           , 𝓬           ]
        rw [hsym, GA.adj_comm]
        exact hlo j i h
  have hc5_34 : is34Free5 c5.val = true := by
    simp only [is34Free5, 𝒞               , 𝒽               ]
    constructor
    · intro t ht
      rcases t with ⟨i, j, k⟩
      have ⟨hij, hjk, hk5⟩ := tris5_spec (i, j, k) ht
      dsimp only at hij hjk hk5
      have hi5 : i < 5 := by omega
      have hj5 : j < 5 := by omega
      simp only [𝓆                ]
      by_contra htri
      simp only [𝓇                , 𝒞               ] at htri
      have hij_a : GA.Adj ⟨i, hi5⟩ ⟨j, hj5⟩ := (hg5_iff _ _).mp htri.1.1
      have hik_a : GA.Adj ⟨i, hi5⟩ ⟨k, hk5⟩ := (hg5_iff _ _).mp htri.1.2
      have hjk_a : GA.Adj ⟨j, hj5⟩ ⟨k, hk5⟩ := (hg5_iff _ _).mp htri.2
      exact isNClique_3_tuple GA hij_a hik_a hjk_a hGA3
    · intro q hq
      rcases q with ⟨i, j, k, l⟩
      have ⟨hij, hjk, hkl, hl5⟩ := quads5_spec (i, j, k, l) hq
      dsimp only at hij hjk hkl hl5
      have hi5 : i < 5 := by omega
      have hj5 : j < 5 := by omega
      have hk5 : k < 5 := by omega
      let v0 : Fin 5 := ⟨i, hi5⟩; let v1 : Fin 5 := ⟨j, hj5⟩
      let v2 : Fin 5 := ⟨k, hk5⟩; let v3 : Fin 5 := ⟨l, hl5⟩
      by_contra hind
      simp only [𝓧              , not_or, 𝓠               ] at hind
      rcases hind with ⟨⟨⟨⟨⟨h01f, h02f⟩, h03f⟩, h12f⟩, h13f⟩, h23f⟩
      have h01 : GAᶜ.Adj v0 v1 := (GA.compl_adj _ _).mpr ⟨Fin.ne_of_val_ne (by dsimp [v0, v1]; omega), fun h => by rw [← hg5_iff] at h; exact 𝒯                (h01f.symm.trans h)⟩
      have h02 : GAᶜ.Adj v0 v2 := (GA.compl_adj _ _).mpr ⟨Fin.ne_of_val_ne (by dsimp [v0, v2]; omega), fun h => by rw [← hg5_iff] at h; exact 𝒯                (h02f.symm.trans h)⟩
      have h03 : GAᶜ.Adj v0 v3 := (GA.compl_adj _ _).mpr ⟨Fin.ne_of_val_ne (by dsimp [v0, v3]; omega), fun h => by rw [← hg5_iff] at h; exact 𝒯                (h03f.symm.trans h)⟩
      have h12 : GAᶜ.Adj v1 v2 := (GA.compl_adj _ _).mpr ⟨Fin.ne_of_val_ne (by dsimp [v1, v2]; omega), fun h => by rw [← hg5_iff] at h; exact 𝒯                (h12f.symm.trans h)⟩
      have h13 : GAᶜ.Adj v1 v3 := (GA.compl_adj _ _).mpr ⟨Fin.ne_of_val_ne (by dsimp [v1, v3]; omega), fun h => by rw [← hg5_iff] at h; exact 𝒯                (h13f.symm.trans h)⟩
      have h23 : GAᶜ.Adj v2 v3 := (GA.compl_adj _ _).mpr ⟨Fin.ne_of_val_ne (by dsimp [v2, v3]; omega), fun h => by rw [← hg5_iff] at h; exact 𝒯                (h23f.symm.trans h)⟩
      exact isNClique_4_tuple GAᶜ h01 h02 h03 h12 h13 h23 hGAc4
  rcases aWit_classify c5 hc5_34 with ⟨hai, hp_lt, hp_inj, hp_iso⟩
  let pFin : Fin 5 → Fin 5 := fun i => ⟨aWitPerm c5.val i.val, hp_lt i⟩
  have hpFin : 𝒪                  pFin := fun i j hij => hp_inj i j (congrArg Fin.val hij)
  let σ : Fin 5 ≃ Fin 5 := Equiv.ofBijective pFin ((𝒳                             ).mp hpFin)
  refine ⟨⟨aWitClass c5.val, hai⟩, σ, ?_⟩
  intro i j
  rw [← hg5_iff (σ i) (σ j)]
  exact (hp_iso i j).symm ▸ Iff.rfl

end Classification

section CheckSoundness

private def ValidConfig (hi : Fin 3) (ai : Fin 9) (S : Fin 5 → Fin 8 → Bool) : Prop :=
  (aEdges ai.val + hEdges hi.val +
      ∑ i : Fin 5, (𝒢.filter           fun a : Fin 8 => S i a = true).card ≤ 35) ∧
  (∀ i : Fin 5, 4 ≤ aDeg ai.val i.val + (𝒢.filter           fun a : Fin 8 => S i a = true).card ∧
    aDeg ai.val i.val + (𝒢.filter           fun a : Fin 8 => S i a = true).card ≤ 7) ∧
  (∀ a : Fin 8, 5 ≤ pop8 (ghRow hi.val a.val) + (𝒢.filter           fun i : Fin 5 => S i a = true).card) ∧
  (∀ i : Fin 5, ∀ a b c : Fin 8, a ≠ b → a ≠ c → b ≠ c →
    S i a = true → S i b = true → S i c = true →
    (ghRow hi.val a.val).testBit b.val = true →
    (ghRow hi.val a.val).testBit c.val = true →
    (ghRow hi.val b.val).testBit c.val = true → False) ∧
  (∀ i j : Fin 5, modelAAdj ai.val i.val j.val = true →
    ∀ a b : Fin 8, S i a = true → S j a = true → S i b = true → S j b = true →
      (ghRow hi.val a.val).testBit b.val = true → False) ∧
  (∀ i j : Fin 5, i ≠ j → modelAAdj ai.val i.val j.val = false →
    ∀ a b : Fin 8, S i a = false → S j a = false → S i b = false → S j b = false →
      (hcompRow hi.val a.val).testBit b.val = true → False) ∧
  (∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
    modelAAdj ai.val i.val j.val = false →
    modelAAdj ai.val i.val k.val = false →
    modelAAdj ai.val j.val k.val = false →
    ∀ a : Fin 8, S i a = true ∨ S j a = true ∨ S k a = true)

private lemma validConfig_hasTri_false {hi : Fin 3} {ai : Fin 9} {S : Fin 5 → Fin 8 → Bool}
    (hV : ValidConfig hi ai S) (u : Fin 5) :
    hasTriGH hi.val (mask8 (S u)) = false := by
  by_contra htrue
  simp only [𝓇                ] at htrue
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc, g1, g2, g3⟩ :=
    hasTriGH_sound hi ⟨mask8 (S u), mask8_lt _⟩ htrue
  rw [testBit_mask8] at ha hb hc
  exact hV.2.2.2.1 u a b c hab hac hbc ha hb hc g1 g2 g3

private lemma validConfig_compatEdgeMask {hi : Fin 3} {ai : Fin 9} {S : Fin 5 → Fin 8 → Bool}
    (hV : ValidConfig hi ai S) {u prev : Fin 5} (hadj : modelAAdj ai.val prev.val u.val = true) :
    (compatEdgeMask hi.val (valIdx hi.val (mask8 (S prev)))).testBit (valIdx hi.val (mask8 (S u))) = true := by
  obtain ⟨hp_lt, hp_mask, _, _⟩ := valIdx_spec hi ⟨mask8 (S prev), mask8_lt _⟩ (validConfig_hasTri_false hV prev)
  obtain ⟨hu_lt, hu_mask, _, _⟩ := valIdx_spec hi ⟨mask8 (S u), mask8_lt _⟩ (validConfig_hasTri_false hV u)
  dsimp only at hp_lt hp_mask hu_lt hu_mask
  have hlen : valLen hi.val ≤ 136 := valLen_le hi
  let kp : Fin 136 := ⟨valIdx hi.val (mask8 (S prev)), by omega⟩
  let ku : Fin 136 := ⟨valIdx hi.val (mask8 (S u)), by omega⟩
  rw [compatEdgeMask_eq hi kp hp_lt, 𝓉              , validAllMask_testBit hi ku hu_lt]
  have hbad : (badEdgeMask hi.val (valMask hi.val kp.val)).testBit ku.val = false := by
    unfold badEdgeMask
    refine foldl_ite_or_testBit_false _ _ _ 0 ku.val (by simp) ?_
    intro e he hcond
    have ⟨ha8, hb8, hrow⟩ := ghEdges_spec hi e he
    let a : Fin 8 := ⟨e.1, ha8⟩
    let b : Fin 8 := ⟨e.2, hb8⟩
    simp only [𝒞               ] at hcond
    have hma : (valMask hi.val kp.val).testBit a.val = true := hcond.1
    have hmb : (valMask hi.val kp.val).testBit b.val = true := hcond.2
    rw [show valMask hi.val kp.val = mask8 (S prev) from hp_mask, testBit_mask8] at hma hmb
    by_contra htrue
    simp only [𝓇                , 𝒦              , 𝒞               ] at htrue
    have hua : (bitHasMask hi.val e.1).testBit ku.val = true := htrue.1
    have hub : (bitHasMask hi.val e.2).testBit ku.val = true := htrue.2
    rw [bitHasMask_spec hi a ku hu_lt, show valMask hi.val ku.val = mask8 (S u) from hu_mask, testBit_mask8] at hua
    rw [bitHasMask_spec hi b ku hu_lt, show valMask hi.val ku.val = mask8 (S u) from hu_mask, testBit_mask8] at hub
    exact hV.2.2.2.2.1 prev u hadj a b hma hua hmb hub hrow
  rw [hbad]
  rfl

private lemma validConfig_compatNonEdgeMask {hi : Fin 3} {ai : Fin 9} {S : Fin 5 → Fin 8 → Bool}
    (hV : ValidConfig hi ai S) {u prev : Fin 5} (hne : prev ≠ u)
    (hnadj : modelAAdj ai.val prev.val u.val = false) :
    (compatNonEdgeMask hi.val (valIdx hi.val (mask8 (S prev)))).testBit (valIdx hi.val (mask8 (S u))) = true := by
  obtain ⟨hp_lt, hp_mask, _, _⟩ := valIdx_spec hi ⟨mask8 (S prev), mask8_lt _⟩ (validConfig_hasTri_false hV prev)
  obtain ⟨hu_lt, hu_mask, _, _⟩ := valIdx_spec hi ⟨mask8 (S u), mask8_lt _⟩ (validConfig_hasTri_false hV u)
  dsimp only at hp_lt hp_mask hu_lt hu_mask
  have hlen : valLen hi.val ≤ 136 := valLen_le hi
  let kp : Fin 136 := ⟨valIdx hi.val (mask8 (S prev)), by omega⟩
  let ku : Fin 136 := ⟨valIdx hi.val (mask8 (S u)), by omega⟩
  rw [compatNonEdgeMask_eq hi kp hp_lt, 𝓉              , validAllMask_testBit hi ku hu_lt]
  have hbad : (badNonEdgeMask hi.val (valMask hi.val kp.val)).testBit ku.val = false := by
    unfold badNonEdgeMask
    refine foldl_ite_or_testBit_false _ _ _ 0 ku.val (by simp) ?_
    intro e he hcond
    have ⟨ha8, hb8, hrow⟩ := hcompEdges_spec hi e he
    let a : Fin 8 := ⟨e.1, ha8⟩
    let b : Fin 8 := ⟨e.2, hb8⟩
    simp only [𝒞               , 𝓆                ] at hcond
    have hma : (valMask hi.val kp.val).testBit a.val = false := hcond.1
    have hmb : (valMask hi.val kp.val).testBit b.val = false := hcond.2
    rw [show valMask hi.val kp.val = mask8 (S prev) from hp_mask, testBit_mask8] at hma hmb
    by_contra htrue
    simp only [𝓇                , 𝒦              , 𝓉              ,
      validAllMask_testBit hi ku hu_lt, 𝔑            , 𝒞               , 𝓆                ] at htrue
    have hua : (bitHasMask hi.val e.1).testBit ku.val = false := htrue.1
    have hub : (bitHasMask hi.val e.2).testBit ku.val = false := htrue.2
    rw [bitHasMask_spec hi a ku hu_lt, show valMask hi.val ku.val = mask8 (S u) from hu_mask, testBit_mask8] at hua
    rw [bitHasMask_spec hi b ku hu_lt, show valMask hi.val ku.val = mask8 (S u) from hu_mask, testBit_mask8] at hub
    exact hV.2.2.2.2.2.1 prev u hne hnadj a b hma hua hmb hub hrow
  rw [hbad]
  rfl

private lemma validConfig_compatPairMask {hi : Fin 3} {ai : Fin 9} {S : Fin 5 → Fin 8 → Bool}
    (hV : ValidConfig hi ai S) (u prev : Fin 5) (hne : prev ≠ u) :
    (compatPairMask hi.val ai.val u.val prev.val (valIdx hi.val (mask8 (S prev)))).testBit (valIdx hi.val (mask8 (S u))) = true := by
  unfold compatPairMask
  cases hadj : modelAAdj ai.val prev.val u.val
  · exact validConfig_compatNonEdgeMask hV hne hadj
  · exact validConfig_compatEdgeMask hV hadj

private lemma validConfig_need_subset {hi : Fin 3} {ai : Fin 9} {S : Fin 5 → Fin 8 → Bool}
    (hV : ValidConfig hi ai S) (a : Fin 8)
    (ha : (hNeed hi.val).testBit a.val = true) :
    S 0 a = true ∨ S 1 a = true ∨ S 2 a = true ∨ S 3 a = true ∨ S 4 a = true := by
  rw [hNeed_spec, decide_eq_true_eq] at ha
  have h5 := hV.2.2.1 a
  have hpos : 0 < (𝒢.filter           fun i : Fin 5 => S i a = true).card := by omega
  obtain ⟨i, hi_mem⟩ := 𝓯.mp               hpos
  have his := (𝒜.mp                 hi_mem).2
  fin_cases i <;>
    [exact Or.inl his; exact Or.inr (Or.inl his); exact Or.inr (Or.inr (Or.inl his));
     exact Or.inr (Or.inr (Or.inr (Or.inl his))); exact Or.inr (Or.inr (Or.inr (Or.inr his)))]

private lemma validConfig_all_pairs_check (hi : Fin 3) (ai : Fin 9) (S : Fin 5 → Fin 8 → Bool)
    (hV : ValidConfig hi ai S)
    (horb : ∀ j, ∀ hj : j ∈ aOrb0 ai.val, pop8 (mask8 (S 0)) ≤ pop8 (mask8 (S ⟨j, (aOrb0_spec ai).2.2.1 j hj⟩)))
    (hrep : (mask8 (S 0), pop8 (mask8 (S 0))) ∈ allReps hi.val)
    (hchk : checkPair hi.val ai.val = true) : False := by
  let m0 := mask8 (S 0); let sz0 := pop8 m0; let k0 := valIdx hi.val m0
  let m1 := mask8 (S 1); let sz1 := pop8 m1; let k1 := valIdx hi.val m1
  let m2 := mask8 (S 2); let sz2 := pop8 m2; let k2 := valIdx hi.val m2
  let m3 := mask8 (S 3); let sz3 := pop8 m3; let k3 := valIdx hi.val m3
  let m4 := mask8 (S 4); let sz4 := pop8 m4; let k4 := valIdx hi.val m4
  obtain ⟨hk0_lt, hm0_eq, hsz0_eq, hsz0_le5⟩ := valIdx_spec hi ⟨m0, mask8_lt _⟩ (validConfig_hasTri_false hV 0)
  obtain ⟨hk1_lt, hm1_eq, hsz1_eq, hsz1_le5⟩ := valIdx_spec hi ⟨m1, mask8_lt _⟩ (validConfig_hasTri_false hV 1)
  obtain ⟨hk2_lt, hm2_eq, hsz2_eq, hsz2_le5⟩ := valIdx_spec hi ⟨m2, mask8_lt _⟩ (validConfig_hasTri_false hV 2)
  obtain ⟨hk3_lt, hm3_eq, hsz3_eq, hsz3_le5⟩ := valIdx_spec hi ⟨m3, mask8_lt _⟩ (validConfig_hasTri_false hV 3)
  obtain ⟨hk4_lt, hm4_eq, hsz4_eq, hsz4_le5⟩ := valIdx_spec hi ⟨m4, mask8_lt _⟩ (validConfig_hasTri_false hV 4)
  change k0 < valLen hi.val at hk0_lt; change valMask hi.val k0 = m0 at hm0_eq; change valPop hi.val k0 = sz0 at hsz0_eq; change valPop hi.val k0 ≤ 5 at hsz0_le5
  change k1 < valLen hi.val at hk1_lt; change valMask hi.val k1 = m1 at hm1_eq; change valPop hi.val k1 = sz1 at hsz1_eq; change valPop hi.val k1 ≤ 5 at hsz1_le5
  change k2 < valLen hi.val at hk2_lt; change valMask hi.val k2 = m2 at hm2_eq; change valPop hi.val k2 = sz2 at hsz2_eq; change valPop hi.val k2 ≤ 5 at hsz2_le5
  change k3 < valLen hi.val at hk3_lt; change valMask hi.val k3 = m3 at hm3_eq; change valPop hi.val k3 = sz3 at hsz3_eq; change valPop hi.val k3 ≤ 5 at hsz3_le5
  change k4 < valLen hi.val at hk4_lt; change valMask hi.val k4 = m4 at hm4_eq; change valPop hi.val k4 = sz4 at hsz4_eq; change valPop hi.val k4 ≤ 5 at hsz4_le5
  have hlen_le := valLen_le hi
  have hk1_136 : k1 < 136 := 𝓌                  hk1_lt hlen_le
  have hk2_136 : k2 < 136 := 𝓌                  hk2_lt hlen_le
  have hk3_136 : k3 < 136 := 𝓌                  hk3_lt hlen_le
  have hk4_136 : k4 < 136 := 𝓌                  hk4_lt hlen_le
  have hk0_rep : k0 ∈ repIdxs hi.val := repIdxs_spec hi ⟨m0, mask8_lt _⟩ hrep
  have hsz_le5 : sz0 ≤ 5 ∧ sz1 ≤ 5 ∧ sz2 ≤ 5 ∧ sz3 ≤ 5 ∧ sz4 ≤ 5 :=
    ⟨by rw [← hsz0_eq]; exact hsz0_le5, by rw [← hsz1_eq]; exact hsz1_le5,
     by rw [← hsz2_eq]; exact hsz2_le5, by rw [← hsz3_eq]; exact hsz3_le5,
     by rw [← hsz4_eq]; exact hsz4_le5⟩
  have hdeg := hV.2.1
  have hcard_eq : ∀ u : Fin 5, (𝒢.filter           fun a : Fin 8 => S u a = true).card = pop8 (mask8 (S u)) :=
    fun u => (pop8_mask8 (S u)).symm
  have hsz_bounds : ∀ u : Fin 5, 4 - aDeg ai.val u.val ≤ pop8 (mask8 (S u)) ∧
      pop8 (mask8 (S u)) ≤ Nat.min 5 (7 - aDeg ai.val u.val) := by
    intro u
    have hdu := hdeg u
    rw [hcard_eq u] at hdu
    have hle5 : pop8 (mask8 (S u)) ≤ 5 := by
      rcases u with ⟨u, hu⟩
      interval_cases u
      · exact hsz_le5.1
      · exact hsz_le5.2.1
      · exact hsz_le5.2.2.1
      · exact hsz_le5.2.2.2.1
      · exact hsz_le5.2.2.2.2
    exact ⟨by omega, le_min hle5 (by omega)⟩
  have hb0 : 4 - aDeg ai.val 0 ≤ sz0 ∧ sz0 ≤ Nat.min 5 (7 - aDeg ai.val 0) := hsz_bounds 0
  have hb1 : 4 - aDeg ai.val 1 ≤ sz1 ∧ sz1 ≤ Nat.min 5 (7 - aDeg ai.val 1) := hsz_bounds 1
  have hb2 : 4 - aDeg ai.val 2 ≤ sz2 ∧ sz2 ≤ Nat.min 5 (7 - aDeg ai.val 2) := hsz_bounds 2
  have hb3 : 4 - aDeg ai.val 3 ≤ sz3 ∧ sz3 ≤ Nat.min 5 (7 - aDeg ai.val 3) := hsz_bounds 3
  have hb4 : 4 - aDeg ai.val 4 ≤ sz4 ∧ sz4 ≤ Nat.min 5 (7 - aDeg ai.val 4) := hsz_bounds 4
  have hsum_tot : sz0 + sz1 + sz2 + sz3 + sz4 ≤ 35 - aEdges ai.val - hEdges hi.val := by
    have h1 := hV.1
    rw [Fin.sum_univ_five, hcard_eq 0, hcard_eq 1, hcard_eq 2, hcard_eq 3, hcard_eq 4] at h1
    change aEdges ai.val + hEdges hi.val + (sz0 + sz1 + sz2 + sz3 + sz4) ≤ 35 at h1
    omega
  have hsz0_lo : 4 - aDeg ai.val 0 ≤ sz0 := hb0.1
  have horbSpec := aOrb0_spec ai
  have horb_sum : sz0 * (aOrb0 ai.val).length +
      (if 1 ∈ aOrb0 ai.val then 0 else 4 - aDeg ai.val 1) +
      (if 2 ∈ aOrb0 ai.val then 0 else 4 - aDeg ai.val 2) +
      (if 3 ∈ aOrb0 ai.val then 0 else 4 - aDeg ai.val 3) +
      (if 4 ∈ aOrb0 ai.val then 0 else 4 - aDeg ai.val 4) ≤ sz0 + sz1 + sz2 + sz3 + sz4 := by
    rw [horbSpec.2.2.2]
    have h1 : (if 1 ∈ aOrb0 ai.val then sz0 else 4 - aDeg ai.val 1) ≤ sz1 := by
      split_ifs with h; exact horb 1 h; exact hb1.1
    have h2 : (if 2 ∈ aOrb0 ai.val then sz0 else 4 - aDeg ai.val 2) ≤ sz2 := by
      split_ifs with h; exact horb 2 h; exact hb2.1
    have h3 : (if 3 ∈ aOrb0 ai.val then sz0 else 4 - aDeg ai.val 3) ≤ sz3 := by
      split_ifs with h; exact horb 3 h; exact hb3.1
    have h4 : (if 4 ∈ aOrb0 ai.val then sz0 else 4 - aDeg ai.val 4) ≤ sz4 := by
      split_ifs with h; exact horb 4 h; exact hb4.1
    have hmul : sz0 * (1 + (if 1 ∈ aOrb0 ai.val then 1 else 0) + (if 2 ∈ aOrb0 ai.val then 1 else 0) +
        (if 3 ∈ aOrb0 ai.val then 1 else 0) + (if 4 ∈ aOrb0 ai.val then 1 else 0)) =
        sz0 + (if 1 ∈ aOrb0 ai.val then sz0 else 0) + (if 2 ∈ aOrb0 ai.val then sz0 else 0) +
        (if 3 ∈ aOrb0 ai.val then sz0 else 0) + (if 4 ∈ aOrb0 ai.val then sz0 else 0) := by
      split_ifs <;> ring
    rw [hmul]
    have hx1 : (if 1 ∈ aOrb0 ai.val then sz0 else 0) + (if 1 ∈ aOrb0 ai.val then 0 else 4 - aDeg ai.val 1) =
        if 1 ∈ aOrb0 ai.val then sz0 else 4 - aDeg ai.val 1 := by split_ifs <;> omega
    have hx2 : (if 2 ∈ aOrb0 ai.val then sz0 else 0) + (if 2 ∈ aOrb0 ai.val then 0 else 4 - aDeg ai.val 2) =
        if 2 ∈ aOrb0 ai.val then sz0 else 4 - aDeg ai.val 2 := by split_ifs <;> omega
    have hx3 : (if 3 ∈ aOrb0 ai.val then sz0 else 0) + (if 3 ∈ aOrb0 ai.val then 0 else 4 - aDeg ai.val 3) =
        if 3 ∈ aOrb0 ai.val then sz0 else 4 - aDeg ai.val 3 := by split_ifs <;> omega
    have hx4 : (if 4 ∈ aOrb0 ai.val then sz0 else 0) + (if 4 ∈ aOrb0 ai.val then 0 else 4 - aDeg ai.val 4) =
        if 4 ∈ aOrb0 ai.val then sz0 else 4 - aDeg ai.val 4 := by split_ifs <;> omega
    omega
  have horb_len_pos : 0 < (aOrb0 ai.val).length := 𝔏                      horbSpec.1
  have hsz0_orb_div : sz0 ≤ (35 - aEdges ai.val - hEdges hi.val -
      (if 1 ∈ aOrb0 ai.val then 0 else 4 - aDeg ai.val 1) -
      (if 2 ∈ aOrb0 ai.val then 0 else 4 - aDeg ai.val 2) -
      (if 3 ∈ aOrb0 ai.val then 0 else 4 - aDeg ai.val 3) -
      (if 4 ∈ aOrb0 ai.val then 0 else 4 - aDeg ai.val 4)) / (aOrb0 ai.val).length := by
    rw [Nat.le_div_iff_mul_le horb_len_pos]
    omega
  have hsz0_hi : sz0 ≤ Nat.min (Nat.min 5 (7 - aDeg ai.val 0))
      (Nat.min (35 - aEdges ai.val - hEdges hi.val -
        ((4 - aDeg ai.val 1) + (4 - aDeg ai.val 2) + (4 - aDeg ai.val 3) + (4 - aDeg ai.val 4)))
        ((35 - aEdges ai.val - hEdges hi.val -
          (if 1 ∈ aOrb0 ai.val then 0 else 4 - aDeg ai.val 1) -
          (if 2 ∈ aOrb0 ai.val then 0 else 4 - aDeg ai.val 2) -
          (if 3 ∈ aOrb0 ai.val then 0 else 4 - aDeg ai.val 3) -
          (if 4 ∈ aOrb0 ai.val then 0 else 4 - aDeg ai.val 4)) / (aOrb0 ai.val).length)) :=
    le_min hb0.2 (le_min (by omega) hsz0_orb_div)
  have hlo1_lt : Nat.max (4 - aDeg ai.val 1) (if 1 ∈ aOrb0 ai.val then sz0 else 0) < 6 :=
    𝓩.mpr          ⟨by omega, by split_ifs <;> omega⟩
  have hlo2_lt : Nat.max (4 - aDeg ai.val 2) (if 2 ∈ aOrb0 ai.val then sz0 else 0) < 6 :=
    𝓩.mpr          ⟨by omega, by split_ifs <;> omega⟩
  have hlo3_lt : Nat.max (4 - aDeg ai.val 3) (if 3 ∈ aOrb0 ai.val then sz0 else 0) < 6 :=
    𝓩.mpr          ⟨by omega, by split_ifs <;> omega⟩
  have hlo4_lt : Nat.max (4 - aDeg ai.val 4) (if 4 ∈ aOrb0 ai.val then sz0 else 0) < 6 :=
    𝓩.mpr          ⟨by omega, by split_ifs <;> omega⟩
  have hge1 : Nat.max (4 - aDeg ai.val 1) (if 1 ∈ aOrb0 ai.val then sz0 else 0) ≤ sz1 := by
    apply max_le hb1.1; split_ifs with h; exact horb 1 h; exact 𝓥           _
  have hge2 : Nat.max (4 - aDeg ai.val 2) (if 2 ∈ aOrb0 ai.val then sz0 else 0) ≤ sz2 := by
    apply max_le hb2.1; split_ifs with h; exact horb 2 h; exact 𝓥           _
  have hge3 : Nat.max (4 - aDeg ai.val 3) (if 3 ∈ aOrb0 ai.val then sz0 else 0) ≤ sz3 := by
    apply max_le hb3.1; split_ifs with h; exact horb 3 h; exact 𝓥           _
  have hge4 : Nat.max (4 - aDeg ai.val 4) (if 4 ∈ aOrb0 ai.val then sz0 else 0) ≤ sz4 := by
    apply max_le hb4.1; split_ifs with h; exact horb 4 h; exact 𝓥           _
  have hle1_0 : sz1 ≤ Nat.min (Nat.min 5 (7 - aDeg ai.val 1)) (35 - aEdges ai.val - hEdges hi.val - sz0 -
      ((4 - aDeg ai.val 2) + (4 - aDeg ai.val 3) + (4 - aDeg ai.val 4))) := le_min hb1.2 (by omega)
  have hle2_0 : sz2 ≤ Nat.min (Nat.min 5 (7 - aDeg ai.val 2)) (35 - aEdges ai.val - hEdges hi.val - sz0 -
      (4 - aDeg ai.val 1) - ((4 - aDeg ai.val 3) + (4 - aDeg ai.val 4))) := le_min hb2.2 (by omega)
  have hle3_0 : sz3 ≤ Nat.min (Nat.min 5 (7 - aDeg ai.val 3)) (35 - aEdges ai.val - hEdges hi.val - sz0 -
      (4 - aDeg ai.val 1) - (4 - aDeg ai.val 2) - (4 - aDeg ai.val 4)) := le_min hb3.2 (by omega)
  have hle4_0 : sz4 ≤ Nat.min (Nat.min 5 (7 - aDeg ai.val 4)) (35 - aEdges ai.val - hEdges hi.val - sz0 -
      (4 - aDeg ai.val 1) - (4 - aDeg ai.val 2) - (4 - aDeg ai.val 3)) := le_min hb4.2 (by omega)
  have hrem_234 : sz2 + sz3 + sz4 ≤ 35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1) := by omega
  have hle2_1_rem : sz2 ≤ 35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1) -
      ((4 - aDeg ai.val 3) + (4 - aDeg ai.val 4)) := by omega
  have hle2_1 : sz2 ≤ Nat.min (Nat.min 5 (7 - aDeg ai.val 2))
      (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1) - ((4 - aDeg ai.val 3) + (4 - aDeg ai.val 4))) :=
    le_min hb2.2 hle2_1_rem
  have hle3_1 : sz3 ≤ Nat.min (Nat.min 5 (7 - aDeg ai.val 3))
      (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1) - (4 - aDeg ai.val 2) - (4 - aDeg ai.val 4)) :=
    le_min hb3.2 (by omega)
  have hle4_1 : sz4 ≤ Nat.min (Nat.min 5 (7 - aDeg ai.val 4))
      (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1) - (4 - aDeg ai.val 2) - (4 - aDeg ai.val 3)) :=
    le_min hb4.2 (by omega)
  have hrem_34 : sz3 + sz4 ≤ 35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1 + sz2) := by omega
  have hle3_2_rem : sz3 ≤ 35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1 + sz2) - (4 - aDeg ai.val 4) := by omega
  have hle3_2 : sz3 ≤ Nat.min (Nat.min 5 (7 - aDeg ai.val 3))
      (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1 + sz2) - (4 - aDeg ai.val 4)) :=
    le_min hb3.2 hle3_2_rem
  have hle4_2 : sz4 ≤ Nat.min (Nat.min 5 (7 - aDeg ai.val 4))
      (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1 + sz2) - (4 - aDeg ai.val 3)) :=
    le_min hb4.2 (by omega)
  have hrem_4 : sz4 ≤ 35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1 + sz2 + sz3) := by omega
  have hle4_3 : sz4 ≤ Nat.min (Nat.min 5 (7 - aDeg ai.val 4))
      (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1 + sz2 + sz3)) :=
    le_min hb4.2 hrem_4
  have hneed_cov1 : pop8 (hNeed hi.val &&& ((m0 ||| m1) ^^^ 255)) ≤
      35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1) := by
    have hlt : hNeed hi.val &&& ((m0 ||| m1) ^^^ 255) < 256 := and_lt_256_left (hNeed_lt hi)
    rw [pop8_eq_card_testBit_nat hlt]
    have hsub : (𝒢.filter           fun a : Fin 8 => (hNeed hi.val &&& ((m0 ||| m1) ^^^ 255)).testBit a.val = true) ⊆
        (𝒢.filter           fun a : Fin 8 => S 2 a = true) ∪
        (𝒢.filter           fun a : Fin 8 => S 3 a = true) ∪
        (𝒢.filter           fun a : Fin 8 => S 4 a = true) := by
      intro a ha
      have ht := (𝒜.mp                 ha).2
      rw [𝒦              , 𝒞               ] at ht
      have ⟨hs0, hs1⟩ := testBit_or_xor_255 ht.2
      rw [testBit_mask8] at hs0 hs1
      rcases validConfig_need_subset hV a ht.1 with h | h | h | h | h
      · exact absurd h (by simp [hs0])
      · exact absurd h (by simp [hs1])
      · exact 𝓋                     _ (𝓋                     _ (𝒜.mpr                 ⟨𝒩               _, h⟩))
      · exact 𝓋                     _ (𝓐                      _ (𝒜.mpr                 ⟨𝒩               _, h⟩))
      · exact 𝓐                      _ (𝒜.mpr                 ⟨𝒩               _, h⟩)
    have hcard := (𝒻                   hsub).trans ((𝓒                    _ _).trans
      (Nat.add_le_add_right (𝓒                    _ _) _))
    rw [hcard_eq 2, hcard_eq 3, hcard_eq 4] at hcard
    exact hcard.trans hrem_234
  have hreq2_sub : ∀ a : Fin 8, (req2Fn ai.val m0 m1).testBit a.val = true → S 2 a = true := by
    intro a ha
    obtain ⟨⟨h01, h02, h12⟩, hs0, hs1⟩ := req2Fn_spec ai ⟨m0, mask8_lt _⟩ ⟨m1, mask8_lt _⟩ a ha
    rw [testBit_mask8] at hs0 hs1
    rcases hV.2.2.2.2.2.2 0 1 2 (by decide) (by decide) (by decide) h01 h02 h12 a with h | h | h
    · exact absurd h (by simp [hs0])
    · exact absurd h (by simp [hs1])
    · exact h
  have hreq2_pop : pop8 (req2Fn ai.val m0 m1) ≤ Nat.min (Nat.min 5 (7 - aDeg ai.val 2))
      (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1) - ((4 - aDeg ai.val 3) + (4 - aDeg ai.val 4))) := by
    have hlt : req2Fn ai.val m0 m1 < 256 := req2Fn_lt ai ⟨m0, mask8_lt _⟩ ⟨m1, mask8_lt _⟩
    rw [pop8_eq_card_testBit_nat hlt]
    have hle2 : (𝒢.filter           fun a : Fin 8 => (req2Fn ai.val m0 m1).testBit a.val = true).card ≤ sz2 := by
      change _ ≤ pop8 (mask8 (S 2))
      rw [← hcard_eq 2]
      exact 𝒻                   fun a ha => 𝒜.mpr                 ⟨𝒩               _, hreq2_sub a (𝒜.mp                 ha).2⟩
    exact le_min (hle2.trans hb2.2) (hle2.trans hle2_1_rem)
  have hneed_cov2 : pop8 (hNeed hi.val &&& ((m0 ||| m1 ||| m2) ^^^ 255)) ≤
      35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1 + sz2) := by
    have hlt : hNeed hi.val &&& ((m0 ||| m1 ||| m2) ^^^ 255) < 256 := and_lt_256_left (hNeed_lt hi)
    rw [pop8_eq_card_testBit_nat hlt]
    have hsub : (𝒢.filter           fun a : Fin 8 => (hNeed hi.val &&& ((m0 ||| m1 ||| m2) ^^^ 255)).testBit a.val = true) ⊆
        (𝒢.filter           fun a : Fin 8 => S 3 a = true) ∪
        (𝒢.filter           fun a : Fin 8 => S 4 a = true) := by
      intro a ha
      have ht := (𝒜.mp                 ha).2
      rw [𝒦              , 𝒞               ] at ht
      have ⟨hm01, hm2⟩ := testBit_or_xor_255 ht.2
      rw [𝒶             , 𝓓                   , testBit_mask8, testBit_mask8] at hm01
      rw [testBit_mask8] at hm2
      rcases validConfig_need_subset hV a ht.1 with h | h | h | h | h
      · exact absurd h (by simp [hm01.1])
      · exact absurd h (by simp [hm01.2])
      · exact absurd h (by simp [hm2])
      · exact 𝓋                     _ (𝒜.mpr                 ⟨𝒩               _, h⟩)
      · exact 𝓐                      _ (𝒜.mpr                 ⟨𝒩               _, h⟩)
    have hcard := (𝒻                   hsub).trans (𝓒                    _ _)
    rw [hcard_eq 3, hcard_eq 4] at hcard
    exact hcard.trans hrem_34
  have hreq3_sub : ∀ a : Fin 8, (req3Fn ai.val m0 m1 m2).testBit a.val = true → S 3 a = true := by
    intro a ha
    obtain ⟨i, j, hij, hnij, hni3, hnj3, hsi, hsj⟩ :=
      req3Fn_spec ai ⟨m0, mask8_lt _⟩ ⟨m1, mask8_lt _⟩ ⟨m2, mask8_lt _⟩ a ha
    let fi : Fin 5 := ⟨i.val, 𝓙            i.isLt (by decide)⟩
    let fj : Fin 5 := ⟨j.val, 𝓙            j.isLt (by decide)⟩
    have hne_ij : fi ≠ fj := Fin.ne_of_val_ne (𝓃            hij)
    have hne_i3 : fi ≠ 3 := Fin.ne_of_val_ne (𝓃            i.isLt)
    have hne_j3 : fj ≠ 3 := Fin.ne_of_val_ne (𝓃            j.isLt)
    have hsfi : S fi a = false := by
      rcases i with ⟨i, hi_lt⟩
      interval_cases i
      · dsimp only [fi] at *; exact (testBit_mask8 (S 0) a).symm.trans hsi
      · dsimp only [fi] at *; exact (testBit_mask8 (S 1) a).symm.trans hsi
      · dsimp only [fi] at *; exact (testBit_mask8 (S 2) a).symm.trans hsi
    have hsfj : S fj a = false := by
      rcases j with ⟨j, hj_lt⟩
      interval_cases j
      · dsimp only [fj] at *; exact (testBit_mask8 (S 0) a).symm.trans hsj
      · dsimp only [fj] at *; exact (testBit_mask8 (S 1) a).symm.trans hsj
      · dsimp only [fj] at *; exact (testBit_mask8 (S 2) a).symm.trans hsj
    rcases hV.2.2.2.2.2.2 fi fj 3 hne_ij hne_i3 hne_j3 hnij hni3 hnj3 a with h | h | h
    · exact absurd h (by simp [hsfi])
    · exact absurd h (by simp [hsfj])
    · exact h
  have hreq3_pop : pop8 (req3Fn ai.val m0 m1 m2) ≤ Nat.min (Nat.min 5 (7 - aDeg ai.val 3))
      (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1 + sz2) - (4 - aDeg ai.val 4)) := by
    have hlt : req3Fn ai.val m0 m1 m2 < 256 := req3Fn_lt ai ⟨m0, mask8_lt _⟩ ⟨m1, mask8_lt _⟩ ⟨m2, mask8_lt _⟩
    rw [pop8_eq_card_testBit_nat hlt]
    have hle3 : (𝒢.filter           fun a : Fin 8 => (req3Fn ai.val m0 m1 m2).testBit a.val = true).card ≤ sz3 := by
      change _ ≤ pop8 (mask8 (S 3))
      rw [← hcard_eq 3]
      exact 𝒻                   fun a ha => 𝒜.mpr                 ⟨𝒩               _, hreq3_sub a (𝒜.mp                 ha).2⟩
    exact le_min (hle3.trans hb3.2) (hle3.trans hle3_2_rem)
  have hneed_cov3 : pop8 (hNeed hi.val &&& ((m0 ||| m1 ||| m2 ||| m3) ^^^ 255)) ≤
      35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1 + sz2 + sz3) := by
    have hlt : hNeed hi.val &&& ((m0 ||| m1 ||| m2 ||| m3) ^^^ 255) < 256 := and_lt_256_left (hNeed_lt hi)
    rw [pop8_eq_card_testBit_nat hlt]
    have hsub : (𝒢.filter           fun a : Fin 8 => (hNeed hi.val &&& ((m0 ||| m1 ||| m2 ||| m3) ^^^ 255)).testBit a.val = true) ⊆
        𝒢.filter           fun a : Fin 8 => S 4 a = true := by
      intro a ha
      have ht := (𝒜.mp                 ha).2
      rw [𝒦              , 𝒞               ] at ht
      have ⟨hm012, hm3⟩ := testBit_or_xor_255 ht.2
      simp only [𝒶             , 𝓓                   , m0, m1, m2, m3, testBit_mask8] at hm012 hm3
      rcases validConfig_need_subset hV a ht.1 with h | h | h | h | h
      · exact absurd h (by simp [hm012.1.1])
      · exact absurd h (by simp [hm012.1.2])
      · exact absurd h (by simp [hm012.2])
      · exact absurd h (by simp [hm3])
      · exact 𝒜.mpr                 ⟨𝒩               _, h⟩
    have hcard := 𝒻                   hsub
    rw [hcard_eq 4] at hcard
    exact hcard.trans hrem_4
  have hreq4_sub : ∀ a : Fin 8,
      ((hNeed hi.val &&& ((m0 ||| m1 ||| m2 ||| m3) ^^^ 255)) ||| req4Ind3Fn ai.val m0 m1 m2 m3).testBit a.val = true →
      S 4 a = true := by
    intro a ha
    rw [𝒶             , 𝓧              ] at ha
    rcases ha with h1 | h2
    · rw [𝒦              , 𝒞               ] at h1
      have ⟨hm012, hm3⟩ := testBit_or_xor_255 h1.2
      simp only [𝒶             , 𝓓                   , m0, m1, m2, m3, testBit_mask8] at hm012 hm3
      rcases validConfig_need_subset hV a h1.1 with h | h | h | h | h
      · exact absurd h (by simp [hm012.1.1])
      · exact absurd h (by simp [hm012.1.2])
      · exact absurd h (by simp [hm012.2])
      · exact absurd h (by simp [hm3])
      · exact h
    · obtain ⟨i, j, hij, hnij, hni4, hnj4, hsi, hsj⟩ :=
        req4Ind3Fn_spec ai ⟨m0, mask8_lt _⟩ ⟨m1, mask8_lt _⟩ ⟨m2, mask8_lt _⟩ ⟨m3, mask8_lt _⟩ a h2
      let fi : Fin 5 := ⟨i.val, 𝓙            i.isLt (by decide)⟩
      let fj : Fin 5 := ⟨j.val, 𝓙            j.isLt (by decide)⟩
      have hne_ij : fi ≠ fj := Fin.ne_of_val_ne (𝓃            hij)
      have hne_i4 : fi ≠ 4 := Fin.ne_of_val_ne (𝓃            i.isLt)
      have hne_j4 : fj ≠ 4 := Fin.ne_of_val_ne (𝓃            j.isLt)
      have hsfi : S fi a = false := by
        rcases i with ⟨i, hi_lt⟩
        interval_cases i
        · dsimp only [fi] at *; exact (testBit_mask8 (S 0) a).symm.trans hsi
        · dsimp only [fi] at *; exact (testBit_mask8 (S 1) a).symm.trans hsi
        · dsimp only [fi] at *; exact (testBit_mask8 (S 2) a).symm.trans hsi
        · dsimp only [fi] at *; exact (testBit_mask8 (S 3) a).symm.trans hsi
      have hsfj : S fj a = false := by
        rcases j with ⟨j, hj_lt⟩
        interval_cases j
        · dsimp only [fj] at *; exact (testBit_mask8 (S 0) a).symm.trans hsj
        · dsimp only [fj] at *; exact (testBit_mask8 (S 1) a).symm.trans hsj
        · dsimp only [fj] at *; exact (testBit_mask8 (S 2) a).symm.trans hsj
        · dsimp only [fj] at *; exact (testBit_mask8 (S 3) a).symm.trans hsj
      rcases hV.2.2.2.2.2.2 fi fj 4 hne_ij hne_i4 hne_j4 hnij hni4 hnj4 a with h | h | h
      · exact absurd h (by simp [hsfi])
      · exact absurd h (by simp [hsfj])
      · exact h
  have hreq4_lt : (hNeed hi.val &&& ((m0 ||| m1 ||| m2 ||| m3) ^^^ 255)) |||
      req4Ind3Fn ai.val m0 m1 m2 m3 < 256 :=
    𝒥                 (and_lt_256_left (hNeed_lt hi))
      (show req4Ind3Fn ai.val m0 m1 m2 m3 < 2 ^ 8 from req4Ind3Fn_lt ai ⟨m0, mask8_lt _⟩ ⟨m1, mask8_lt _⟩ ⟨m2, mask8_lt _⟩ ⟨m3, mask8_lt _⟩)
  have hreq4_pop : pop8 ((hNeed hi.val &&& ((m0 ||| m1 ||| m2 ||| m3) ^^^ 255)) |||
      req4Ind3Fn ai.val m0 m1 m2 m3) ≤ Nat.min (Nat.min 5 (7 - aDeg ai.val 4))
      (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1 + sz2 + sz3)) := by
    rw [pop8_eq_card_testBit_nat hreq4_lt]
    have hle4 : (𝒢.filter           fun a : Fin 8 =>
        ((hNeed hi.val &&& ((m0 ||| m1 ||| m2 ||| m3) ^^^ 255)) |||
        req4Ind3Fn ai.val m0 m1 m2 m3).testBit a.val = true).card ≤ sz4 := by
      change _ ≤ pop8 (mask8 (S 4))
      rw [← hcard_eq 4]
      exact 𝒻                   fun a ha => 𝒜.mpr                 ⟨𝒩               _, hreq4_sub a (𝒜.mp                 ha).2⟩
    exact le_min (hle4.trans hb4.2) (hle4.trans hrem_4)
  -- Level 0
  dsimp only [checkPair] at hchk
  have h0_mem := 𝒽.mp                hchk k0 hk0_rep
  clear hchk
  rw [hsz0_eq, hm0_eq] at h0_mem
  rw [if_pos (by simp only [𝒞               , decide_eq_true_eq]; exact ⟨hsz0_lo, hsz0_hi⟩)] at h0_mem
  let c1 := (sizeGeMask hi.val (Nat.max (4 - aDeg ai.val 1) (if 1 ∈ aOrb0 ai.val then sz0 else 0)) &&&
      sizeLeMask hi.val (Nat.min (Nat.min 5 (7 - aDeg ai.val 1)) (35 - aEdges ai.val - hEdges hi.val - sz0 -
        ((4 - aDeg ai.val 2) + (4 - aDeg ai.val 3) + (4 - aDeg ai.val 4)))) &&&
      compatPairMask hi.val ai.val 1 0 k0)
  have hc1 : c1.testBit k1 = true := by
    have hhi1_lt : Nat.min (Nat.min 5 (7 - aDeg ai.val 1)) (35 - aEdges ai.val - hEdges hi.val - sz0 -
        ((4 - aDeg ai.val 2) + (4 - aDeg ai.val 3) + (4 - aDeg ai.val 4))) < 6 :=
      lt_of_le_of_lt ((𝒰               _ _).trans (𝒰               _ _)) (by decide)
    simp only [c1, 𝒦              , 𝒞               ]
    refine ⟨⟨?_, ?_⟩, validConfig_compatPairMask hV 1 0 (by decide)⟩
    · rw [sizeGeMask_spec hi ⟨_, hlo1_lt⟩ ⟨k1, hk1_136⟩ hk1_lt, decide_eq_true_eq, hsz1_eq]; exact hge1
    · rw [sizeLeMask_spec hi ⟨_, hhi1_lt⟩ ⟨k1, hk1_136⟩ hk1_lt, decide_eq_true_eq, hsz1_eq]; exact hle1_0
  let c20 := (sizeGeMask hi.val (Nat.max (4 - aDeg ai.val 2) (if 2 ∈ aOrb0 ai.val then sz0 else 0)) &&&
      sizeLeMask hi.val (Nat.min (Nat.min 5 (7 - aDeg ai.val 2)) (35 - aEdges ai.val - hEdges hi.val - sz0 -
        (4 - aDeg ai.val 1) - ((4 - aDeg ai.val 3) + (4 - aDeg ai.val 4)))) &&&
      compatPairMask hi.val ai.val 2 0 k0)
  have hc20 : c20.testBit k2 = true := by
    have hhi2_lt : Nat.min (Nat.min 5 (7 - aDeg ai.val 2)) (35 - aEdges ai.val - hEdges hi.val - sz0 -
        (4 - aDeg ai.val 1) - ((4 - aDeg ai.val 3) + (4 - aDeg ai.val 4))) < 6 :=
      lt_of_le_of_lt ((𝒰               _ _).trans (𝒰               _ _)) (by decide)
    simp only [c20, 𝒦              , 𝒞               ]
    refine ⟨⟨?_, ?_⟩, validConfig_compatPairMask hV 2 0 (by decide)⟩
    · rw [sizeGeMask_spec hi ⟨_, hlo2_lt⟩ ⟨k2, hk2_136⟩ hk2_lt, decide_eq_true_eq, hsz2_eq]; exact hge2
    · rw [sizeLeMask_spec hi ⟨_, hhi2_lt⟩ ⟨k2, hk2_136⟩ hk2_lt, decide_eq_true_eq, hsz2_eq]; exact hle2_0
  let c30 := (sizeGeMask hi.val (Nat.max (4 - aDeg ai.val 3) (if 3 ∈ aOrb0 ai.val then sz0 else 0)) &&&
      sizeLeMask hi.val (Nat.min (Nat.min 5 (7 - aDeg ai.val 3)) (35 - aEdges ai.val - hEdges hi.val - sz0 -
        (4 - aDeg ai.val 1) - (4 - aDeg ai.val 2) - (4 - aDeg ai.val 4))) &&&
      compatPairMask hi.val ai.val 3 0 k0)
  have hc30 : c30.testBit k3 = true := by
    have hhi3_lt : Nat.min (Nat.min 5 (7 - aDeg ai.val 3)) (35 - aEdges ai.val - hEdges hi.val - sz0 -
        (4 - aDeg ai.val 1) - (4 - aDeg ai.val 2) - (4 - aDeg ai.val 4)) < 6 :=
      lt_of_le_of_lt ((𝒰               _ _).trans (𝒰               _ _)) (by decide)
    simp only [c30, 𝒦              , 𝒞               ]
    refine ⟨⟨?_, ?_⟩, validConfig_compatPairMask hV 3 0 (by decide)⟩
    · rw [sizeGeMask_spec hi ⟨_, hlo3_lt⟩ ⟨k3, hk3_136⟩ hk3_lt, decide_eq_true_eq, hsz3_eq]; exact hge3
    · rw [sizeLeMask_spec hi ⟨_, hhi3_lt⟩ ⟨k3, hk3_136⟩ hk3_lt, decide_eq_true_eq, hsz3_eq]; exact hle3_0
  let c40 := (sizeGeMask hi.val (Nat.max (4 - aDeg ai.val 4) (if 4 ∈ aOrb0 ai.val then sz0 else 0)) &&&
      sizeLeMask hi.val (Nat.min (Nat.min 5 (7 - aDeg ai.val 4)) (35 - aEdges ai.val - hEdges hi.val - sz0 -
        (4 - aDeg ai.val 1) - (4 - aDeg ai.val 2) - (4 - aDeg ai.val 3))) &&&
      compatPairMask hi.val ai.val 4 0 k0)
  have hc40 : c40.testBit k4 = true := by
    have hhi4_lt : Nat.min (Nat.min 5 (7 - aDeg ai.val 4)) (35 - aEdges ai.val - hEdges hi.val - sz0 -
        (4 - aDeg ai.val 1) - (4 - aDeg ai.val 2) - (4 - aDeg ai.val 3)) < 6 :=
      lt_of_le_of_lt ((𝒰               _ _).trans (𝒰               _ _)) (by decide)
    simp only [c40, 𝒦              , 𝒞               ]
    refine ⟨⟨?_, ?_⟩, validConfig_compatPairMask hV 4 0 (by decide)⟩
    · rw [sizeGeMask_spec hi ⟨_, hlo4_lt⟩ ⟨k4, hk4_136⟩ hk4_lt, decide_eq_true_eq, hsz4_eq]; exact hge4
    · rw [sizeLeMask_spec hi ⟨_, hhi4_lt⟩ ⟨k4, hk4_136⟩ hk4_lt, decide_eq_true_eq, hsz4_eq]; exact hle4_0
  rw [if_neg (by change ¬ (c1 == 0) = true; simp [mask_ne_zero_of_testBit hc1])] at h0_mem
  rw [if_neg (by change ¬ (c20 == 0) = true; simp [mask_ne_zero_of_testBit hc20])] at h0_mem
  rw [if_neg (by change ¬ (c30 == 0) = true; simp [mask_ne_zero_of_testBit hc30])] at h0_mem
  rw [if_neg (by change ¬ (c40 == 0) = true; simp [mask_ne_zero_of_testBit hc40])] at h0_mem
  have h1_mem := allBitsMask_sound h0_mem hk1_136 hc1
  clear h0_mem hc1 c1
  -- Level 1
  dsimp only [checkLv1] at h1_mem
  rw [hsz1_eq, hm1_eq] at h1_mem
  rw [if_pos hneed_cov1] at h1_mem
  rw [if_pos hreq2_pop] at h1_mem
  let c2 := (c20 &&& sizeLeMask hi.val (Nat.min (Nat.min 5 (7 - aDeg ai.val 2))
        (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1) - ((4 - aDeg ai.val 3) + (4 - aDeg ai.val 4)))) &&&
      supersetMask hi.val (req2Fn ai.val m0 m1) &&& compatPairMask hi.val ai.val 2 1 k1)
  have hc2 : c2.testBit k2 = true := by
    have hhi2_lt : Nat.min (Nat.min 5 (7 - aDeg ai.val 2))
        (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1) - ((4 - aDeg ai.val 3) + (4 - aDeg ai.val 4))) < 6 :=
      lt_of_le_of_lt ((𝒰               _ _).trans (𝒰               _ _)) (by decide)
    simp only [c2, 𝒦              , 𝒞               ]
    refine ⟨⟨⟨hc20, ?_⟩, ?_⟩, validConfig_compatPairMask hV 2 1 (by decide)⟩
    · rw [sizeLeMask_spec hi ⟨_, hhi2_lt⟩ ⟨k2, hk2_136⟩ hk2_lt, decide_eq_true_eq, hsz2_eq]; exact hle2_1
    · exact supersetMask_testBit hi (req2Fn ai.val m0 m1) ⟨k2, hk2_136⟩ hk2_lt fun b hb => by
        rw [hm2_eq]; exact (testBit_mask8 (S 2) b).trans (hreq2_sub b hb)
  let c31 := (c30 &&& sizeLeMask hi.val (Nat.min (Nat.min 5 (7 - aDeg ai.val 3))
        (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1) - (4 - aDeg ai.val 2) - (4 - aDeg ai.val 4))) &&&
      compatPairMask hi.val ai.val 3 1 k1)
  have hc31 : c31.testBit k3 = true := by
    have hhi3_lt : Nat.min (Nat.min 5 (7 - aDeg ai.val 3))
        (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1) - (4 - aDeg ai.val 2) - (4 - aDeg ai.val 4)) < 6 :=
      lt_of_le_of_lt ((𝒰               _ _).trans (𝒰               _ _)) (by decide)
    simp only [c31, 𝒦              , 𝒞               ]
    refine ⟨⟨hc30, ?_⟩, validConfig_compatPairMask hV 3 1 (by decide)⟩
    rw [sizeLeMask_spec hi ⟨_, hhi3_lt⟩ ⟨k3, hk3_136⟩ hk3_lt, decide_eq_true_eq, hsz3_eq]; exact hle3_1
  let c41 := (c40 &&& sizeLeMask hi.val (Nat.min (Nat.min 5 (7 - aDeg ai.val 4))
        (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1) - (4 - aDeg ai.val 2) - (4 - aDeg ai.val 3))) &&&
      compatPairMask hi.val ai.val 4 1 k1)
  have hc41 : c41.testBit k4 = true := by
    have hhi4_lt : Nat.min (Nat.min 5 (7 - aDeg ai.val 4))
        (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1) - (4 - aDeg ai.val 2) - (4 - aDeg ai.val 3)) < 6 :=
      lt_of_le_of_lt ((𝒰               _ _).trans (𝒰               _ _)) (by decide)
    simp only [c41, 𝒦              , 𝒞               ]
    refine ⟨⟨hc40, ?_⟩, validConfig_compatPairMask hV 4 1 (by decide)⟩
    rw [sizeLeMask_spec hi ⟨_, hhi4_lt⟩ ⟨k4, hk4_136⟩ hk4_lt, decide_eq_true_eq, hsz4_eq]; exact hle4_1
  rw [if_neg (by change ¬ (c2 == 0) = true; simp [mask_ne_zero_of_testBit hc2])] at h1_mem
  rw [if_neg (by change ¬ (c31 == 0) = true; simp [mask_ne_zero_of_testBit hc31])] at h1_mem
  rw [if_neg (by change ¬ (c41 == 0) = true; simp [mask_ne_zero_of_testBit hc41])] at h1_mem
  have h2_mem := allBitsMask_sound h1_mem hk2_136 hc2
  clear h1_mem hc2 c2 hc20 c20 hc30 hc40
  -- Level 2
  dsimp only [checkLv2] at h2_mem
  rw [hsz2_eq, hm2_eq] at h2_mem
  rw [if_pos hneed_cov2] at h2_mem
  rw [if_pos hreq3_pop] at h2_mem
  let c3 := (c31 &&& sizeLeMask hi.val (Nat.min (Nat.min 5 (7 - aDeg ai.val 3))
        (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1 + sz2) - (4 - aDeg ai.val 4))) &&&
      supersetMask hi.val (req3Fn ai.val m0 m1 m2) &&& compatPairMask hi.val ai.val 3 2 k2)
  have hc3 : c3.testBit k3 = true := by
    have hhi3_lt : Nat.min (Nat.min 5 (7 - aDeg ai.val 3))
        (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1 + sz2) - (4 - aDeg ai.val 4)) < 6 :=
      lt_of_le_of_lt ((𝒰               _ _).trans (𝒰               _ _)) (by decide)
    simp only [c3, 𝒦              , 𝒞               ]
    refine ⟨⟨⟨hc31, ?_⟩, ?_⟩, validConfig_compatPairMask hV 3 2 (by decide)⟩
    · rw [sizeLeMask_spec hi ⟨_, hhi3_lt⟩ ⟨k3, hk3_136⟩ hk3_lt, decide_eq_true_eq, hsz3_eq]; exact hle3_2
    · exact supersetMask_testBit hi (req3Fn ai.val m0 m1 m2) ⟨k3, hk3_136⟩ hk3_lt fun b hb => by
        rw [hm3_eq]; exact (testBit_mask8 (S 3) b).trans (hreq3_sub b hb)
  let c42 := (c41 &&& sizeLeMask hi.val (Nat.min (Nat.min 5 (7 - aDeg ai.val 4))
        (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1 + sz2) - (4 - aDeg ai.val 3))) &&&
      compatPairMask hi.val ai.val 4 2 k2)
  have hc42 : c42.testBit k4 = true := by
    have hhi4_lt : Nat.min (Nat.min 5 (7 - aDeg ai.val 4))
        (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1 + sz2) - (4 - aDeg ai.val 3)) < 6 :=
      lt_of_le_of_lt ((𝒰               _ _).trans (𝒰               _ _)) (by decide)
    simp only [c42, 𝒦              , 𝒞               ]
    refine ⟨⟨hc41, ?_⟩, validConfig_compatPairMask hV 4 2 (by decide)⟩
    rw [sizeLeMask_spec hi ⟨_, hhi4_lt⟩ ⟨k4, hk4_136⟩ hk4_lt, decide_eq_true_eq, hsz4_eq]; exact hle4_2
  rw [if_neg (by change ¬ (c3 == 0) = true; simp [mask_ne_zero_of_testBit hc3])] at h2_mem
  rw [if_neg (by change ¬ (c42 == 0) = true; simp [mask_ne_zero_of_testBit hc42])] at h2_mem
  have h3_mem := allBitsMask_sound h2_mem hk3_136 hc3
  clear h2_mem hc3 c3 hc31 c31 c30 hc41
  -- Level 3
  dsimp only [checkLv3] at h3_mem
  rw [hsz3_eq, hm3_eq] at h3_mem
  rw [if_pos hneed_cov3] at h3_mem
  rw [if_pos hreq4_pop] at h3_mem
  let c4 := (c42 &&& sizeLeMask hi.val (Nat.min (Nat.min 5 (7 - aDeg ai.val 4))
        (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1 + sz2 + sz3))) &&&
      supersetMask hi.val ((hNeed hi.val &&& ((m0 ||| m1 ||| m2 ||| m3) ^^^ 255)) |||
        req4Ind3Fn ai.val m0 m1 m2 m3) &&& compatPairMask hi.val ai.val 4 3 k3)
  have hc4 : c4.testBit k4 = true := by
    have hhi4_lt : Nat.min (Nat.min 5 (7 - aDeg ai.val 4))
        (35 - aEdges ai.val - hEdges hi.val - (sz0 + sz1 + sz2 + sz3)) < 6 :=
      lt_of_le_of_lt ((𝒰               _ _).trans (𝒰               _ _)) (by decide)
    simp only [c4, 𝒦              , 𝒞               ]
    refine ⟨⟨⟨hc42, ?_⟩, ?_⟩, validConfig_compatPairMask hV 4 3 (by decide)⟩
    · rw [sizeLeMask_spec hi ⟨_, hhi4_lt⟩ ⟨k4, hk4_136⟩ hk4_lt, decide_eq_true_eq, hsz4_eq]; exact hle4_3
    · exact supersetMask_testBit hi _ ⟨k4, hk4_136⟩ hk4_lt fun b hb => by
        rw [hm4_eq]; exact (testBit_mask8 (S 4) b).trans (hreq4_sub b hb)
  exact 𝒯                (h3_mem.symm.trans (mask_ne_zero_of_testBit hc4))

private lemma checkPair_all (hi : Fin 3) (ai : Fin 9) : checkPair hi.val ai.val = true := by
  fin_cases hi <;> fin_cases ai
  · exact check_h0_a0
  · exact check_h0_a1
  · exact check_h0_a2
  · exact check_h0_a3
  · exact check_h0_a4
  · exact check_h0_a5
  · exact check_h0_a6
  · exact check_h0_a7
  · exact check_h0_a8
  · exact check_h1_a0
  · exact check_h1_a1
  · exact check_h1_a2
  · exact check_h1_a3
  · exact check_h1_a4
  · exact check_h1_a5
  · exact check_h1_a6
  · exact check_h1_a7
  · exact check_h1_a8
  · exact check_h2_a0
  · exact check_h2_a1
  · exact check_h2_a2
  · exact check_h2_a3
  · exact check_h2_a4
  · exact check_h2_a5
  · exact check_h2_a6
  · exact check_h2_a7
  · exact check_h2_a8

private lemma validConfig_false (hi : Fin 3) (ai : Fin 9) (S : Fin 5 → Fin 8 → Bool)
    (hV : ValidConfig hi ai S) : False := by
  -- Step 1: Normalize vertex 0 of A via aOrb0
  have horbSpec := aOrb0_spec ai
  let orbFin : Finset (Fin 5) := 𝒢.filter           fun j : Fin 5 => j.val ∈ aOrb0 ai.val
  have horbNe : orbFin.Nonempty := ⟨0, 𝒜.mpr                 ⟨𝒩               _, horbSpec.1⟩⟩
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := orbFin.exists_min_image (fun j => pop8 (mask8 (S j))) horbNe
  have hj₀_orb : j₀.val ∈ aOrb0 ai.val := (𝒜.mp                 hj₀_mem).2
  obtain ⟨hpA_lt, hpA_0, hpA_inj, hpA_iso⟩ := aAutTo0_spec ai j₀ hj₀_orb
  let qAFin : Fin 5 → Fin 5 := fun i => ⟨aAutTo0 ai.val j₀.val i.val, hpA_lt i⟩
  have hqA_inj : 𝒪                  qAFin := fun i j hij => hpA_inj i j (congrArg Fin.val hij)
  let σA : Fin 5 ≃ Fin 5 := Equiv.ofBijective qAFin ((𝒳                             ).mp hqA_inj)
  let S₁ : Fin 5 → Fin 8 → Bool := fun i a => S (σA i) a
  have hV₁ : ValidConfig hi ai S₁ := by
    have hsum_eq : ∑ i : Fin 5, (𝒢.filter           fun a : Fin 8 => S₁ i a = true).card =
        ∑ i : Fin 5, (𝒢.filter           fun a : Fin 8 => S i a = true).card :=
      𝓶                 σA _ _ fun _ => rfl
    have hcnt_a : ∀ a : Fin 8, (𝒢.filter           fun i : Fin 5 => S₁ i a = true).card =
        (𝒢.filter           fun i : Fin 5 => S i a = true).card := by
      intro a
      refine 𝓂               (fun i _ => σA i) ?_ ?_ ?_
      · intro i hi; rw [𝒜                ] at hi ⊢; exact ⟨𝒩               _, hi.2⟩
      · intro i₁ _ i₂ _ h; exact σA.injective h
      · intro i hi; rw [𝒜                ] at hi
        exact ⟨σA.symm i, 𝒜.mpr                 ⟨𝒩               _, by simpa [S₁] using hi.2⟩, σA.apply_symm_apply i⟩
    have hadj_iff : ∀ i j : Fin 5, modelAAdj ai.val (σA i).val (σA j).val = modelAAdj ai.val i.val j.val :=
      fun i j => hpA_iso i j
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsum_eq]; exact hV.1
    · intro i
      have hd := hV.2.1 (σA i)
      have hdeg_eq : aDeg ai.val (σA i).val = aDeg ai.val i.val := by
        rw [aDeg_spec, aDeg_spec]
        refine 𝓂               (fun j _ => σA.symm j) ?_ ?_ ?_
        · intro j hj; rw [𝒜                ] at hj ⊢
          refine ⟨𝒩               _, ?_⟩
          have h1 := hpA_iso i (σA.symm j)
          have hσA_val : ∀ x : Fin 5, (σA x).val = aAutTo0 ai.val j₀.val x.val := fun _ => rfl
          rw [← hσA_val i, ← hσA_val (σA.symm j), σA.apply_symm_apply] at h1
          exact h1 ▸ hj.2
        · intro j₁ _ j₂ _ h; exact σA.symm.injective h
        · intro j hj; rw [𝒜                ] at hj
          refine ⟨σA j, 𝒜.mpr                 ⟨𝒩               _, (hpA_iso i j).trans hj.2⟩, σA.symm_apply_apply j⟩
      rwa [← hdeg_eq]
    · intro a; rw [hcnt_a a]; exact hV.2.2.1 a
    · intro i a b c hab hac hbc ha hb hc g1 g2 g3
      exact hV.2.2.2.1 (σA i) a b c hab hac hbc ha hb hc g1 g2 g3
    · intro i j hij a b ha hb hc hd he
      exact hV.2.2.2.2.1 (σA i) (σA j) ((hadj_iff i j).trans hij) a b ha hb hc hd he
    · intro i j hij hnij a b ha hb hc hd he
      exact hV.2.2.2.2.2.1 (σA i) (σA j) (σA.injective.ne hij) ((hadj_iff i j).trans hnij) a b ha hb hc hd he
    · intro i j k hij hik hjk hnij hnik hnjk a
      exact hV.2.2.2.2.2.2 (σA i) (σA j) (σA k) (σA.injective.ne hij) (σA.injective.ne hik)
        (σA.injective.ne hjk) ((hadj_iff i j).trans hnij) ((hadj_iff i k).trans hnik)
        ((hadj_iff j k).trans hnjk) a
  -- Step 2: Normalize S₁ 0 using Aut(H_hi)
  have htri0 := validConfig_hasTri_false hV₁ 0
  obtain ⟨p, hp_mem, hp_rep⟩ := autH_rep_exists hi ⟨mask8 (S₁ 0), mask8_lt _⟩ htri0
  obtain ⟨hp_lt, hp_inj, hp_iso⟩ := autH_sound hi p hp_mem
  let qHFin : Fin 8 → Fin 8 := fun a => ⟨p a.val, hp_lt a⟩
  have hqH_inj : 𝒪                  qHFin := fun a b hab => hp_inj a b (congrArg Fin.val hab)
  let σH : Fin 8 ≃ Fin 8 := Equiv.ofBijective qHFin ((𝒳                             ).mp hqH_inj)
  let S₂ : Fin 5 → Fin 8 → Bool := fun i a => S₁ i (σH.symm a)
  have hp_mask0 : applyPerm8 p (mask8 (S₁ 0)) = mask8 (S₂ 0) := by
    rw [← applyPerm8_eq_mask8 σH (S₁ 0)]
    symm
    exact applyPerm8_congr (fun x hx => by simp [σH, qHFin, hx]) (mask8 (S₁ 0))
  have hrep₂ : (mask8 (S₂ 0), pop8 (mask8 (S₂ 0))) ∈ allReps hi.val := by
    rw [← hp_mask0]; exact hp_rep
  have hpop_eq : ∀ i : Fin 5, pop8 (mask8 (S₂ i)) = pop8 (mask8 (S₁ i)) := by
    intro i
    rw [pop8_mask8, pop8_mask8]
    refine 𝓂               (fun a _ => σH.symm a) ?_ ?_ ?_
    · intro a ha; rw [𝒜                ] at ha ⊢; exact ⟨𝒩               _, ha.2⟩
    · intro a₁ _ a₂ _ h; exact σH.symm.injective h
    · intro b hb; rw [𝒜                ] at hb
      exact ⟨σH b, 𝒜.mpr                 ⟨𝒩               _, by simpa [S₂] using hb.2⟩, σH.symm_apply_apply b⟩
  have horb₂ : ∀ j, ∀ hj : j ∈ aOrb0 ai.val,
      pop8 (mask8 (S₂ 0)) ≤ pop8 (mask8 (S₂ ⟨j, horbSpec.2.2.1 j hj⟩)) := by
    intro j hj
    rw [hpop_eq 0, hpop_eq ⟨j, horbSpec.2.2.1 j hj⟩]
    have h0_eq : S₁ 0 = S j₀ := by
      funext a; change S (qAFin 0) a = S j₀ a; congr 1; exact Fin.ext hpA_0
    rw [h0_eq]
    have hmem_orb : σA ⟨j, horbSpec.2.2.1 j hj⟩ ∈ orbFin := by
      rw [𝒜                ]
      refine ⟨𝒩               _, ?_⟩
      exact aAutTo0_preserves_orb0 ai j₀ ⟨j, horbSpec.2.2.1 j hj⟩ hj₀_orb hj
    exact hj₀_min _ hmem_orb
  have hV₂ : ValidConfig hi ai S₂ := by
    have hgh_iso : ∀ a b : Fin 8, (ghRow hi.val (σH a).val).testBit (σH b).val = (ghRow hi.val a.val).testBit b.val := by
      intro a b
      have hσH_val : ∀ x : Fin 8, (σH x).val = p x.val := fun _ => rfl
      rw [ghRow_iff_hcompRow, ghRow_iff_hcompRow, hσH_val a, hσH_val b, hp_iso a b]
      have hne : ((σH a : Fin 8) != σH b) = (a != b) := by
        by_cases hab : a = b
        · subst hab; simp
        · have h1 : (σH a != σH b) = true := bne_iff_ne.mpr (σH.injective.ne hab)
          have h2 : (a != b) = true := bne_iff_ne.mpr hab
          rw [h1, h2]
      rw [hne]
    have hgh_pop : ∀ a : Fin 8, pop8 (ghRow hi.val (σH a).val) = pop8 (ghRow hi.val a.val) := by
      intro a
      rw [ghRow_pop_eq hi (σH a), ghRow_pop_eq hi a]
      refine 𝓂               (fun b _ => σH.symm b) ?_ ?_ ?_
      · intro b hb; rw [𝒜                ] at hb ⊢
        refine ⟨𝒩               _, ?_⟩
        have h1 := hgh_iso a (σH.symm b)
        simp only [σH.apply_symm_apply] at h1
        exact h1 ▸ hb.2
      · intro b₁ _ b₂ _ h; exact σH.symm.injective h
      · intro b hb; rw [𝒜                ] at hb
        exact ⟨σH b, 𝒜.mpr                 ⟨𝒩               _, (hgh_iso a b).trans hb.2⟩, σH.symm_apply_apply b⟩
    have hrow_card : ∀ i : Fin 5,
        (𝒢.filter           fun a : Fin 8 => S₂ i a = true).card =
        (𝒢.filter           fun a : Fin 8 => S₁ i a = true).card := by
      intro i
      have := hpop_eq i
      rwa [pop8_mask8, pop8_mask8] at this
    have hcol_card : ∀ a : Fin 8,
        (𝒢.filter           fun i : Fin 5 => S₂ i a = true).card =
        (𝒢.filter           fun i : Fin 5 => S₁ i (σH.symm a) = true).card := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp_rw [hrow_card]; exact hV₁.1
    · intro i; rw [hrow_card i]; exact hV₁.2.1 i
    · intro a
      have h1 := hV₁.2.2.1 (σH.symm a)
      have h2 := hgh_pop (σH.symm a)
      simp only [σH.apply_symm_apply] at h2
      rw [hcol_card a, h2]
      exact h1
    · intro i a b c hab hac hbc ha hb hc g1 g2 g3
      have g1' := (hgh_iso (σH.symm a) (σH.symm b)).symm.trans (by simpa [σH.apply_symm_apply] using g1)
      have g2' := (hgh_iso (σH.symm a) (σH.symm c)).symm.trans (by simpa [σH.apply_symm_apply] using g2)
      have g3' := (hgh_iso (σH.symm b) (σH.symm c)).symm.trans (by simpa [σH.apply_symm_apply] using g3)
      exact hV₁.2.2.2.1 i (σH.symm a) (σH.symm b) (σH.symm c)
        (σH.symm.injective.ne hab) (σH.symm.injective.ne hac) (σH.symm.injective.ne hbc)
        ha hb hc g1' g2' g3'
    · intro i j hij a b ha hb hc hd he
      have he' := (hgh_iso (σH.symm a) (σH.symm b)).symm.trans (by simpa [σH.apply_symm_apply] using he)
      exact hV₁.2.2.2.2.1 i j hij (σH.symm a) (σH.symm b) ha hb hc hd he'
    · intro i j hij hnij a b ha hb hc hd he
      have he' : (hcompRow hi.val (σH.symm a).val).testBit (σH.symm b).val = true := by
        have := hp_iso (σH.symm a) (σH.symm b)
        have hσH_val : ∀ x : Fin 8, (σH x).val = p x.val := fun _ => rfl
        rw [← hσH_val, ← hσH_val, σH.apply_symm_apply, σH.apply_symm_apply] at this
        exact this.symm.trans he
      exact hV₁.2.2.2.2.2.1 i j hij hnij (σH.symm a) (σH.symm b) ha hb hc hd he'
    · intro i j k hij hik hjk hnij hnik hnjk a
      exact hV₁.2.2.2.2.2.2 i j k hij hik hjk hnij hnik hnjk (σH.symm a)
  exact validConfig_all_pairs_check hi ai S₂ hV₂ horb₂ hrep₂ (checkPair_all hi ai)

end CheckSoundness

end OMA.R44Fourteen

open SimpleGraph Finset

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1.H1 := by
  intro V _ _ G _ hV hG hGc
  by_contra! hle
  have hle40 : (G.cliqueFinset 2).card ≤ 40 := by omega
  have hdeg_bounds := OMA.R44Fourteen.degree_bounds_14 G hV hG hGc
  have hex5 : ∃ v₀ : V, G.degree v₀ = 5 := by
    by_contra! hall
    have h6 : ∀ v : V, 6 ≤ G.degree v := fun v => by have := (hdeg_bounds v).1; have := hall v; omega
    have hsum := OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1.Counting.sum_degrees_eq G
    have hlo := 𝔇                        (𝒢           : Finset V) (fun v => G.degree v) 6 (fun v _ => h6 v)
    simp only [𝓎               , hV, smul_eq_mul] at hlo
    omega
  obtain ⟨v₀, hv₀⟩ := hex5
  let A := G.neighborFinset v₀
  let H := Gᶜ.neighborFinset v₀
  have hAcard : A.card = 5 := by rwa [G.card_neighborFinset_eq_degree]
  have hHcard : H.card = 8 := by
    have hc := G.degree_compl v₀
    rw [hV, hv₀] at hc
    rwa [← Gᶜ.card_neighborFinset_eq_degree] at hc
  let eA : Fin 5 ≃ A := (𝒹                        (by simp [hAcard])).symm
  let eH : Fin 8 ≃ H := (𝒹                        (by simp [hHcard])).symm
  let aPt : Fin 5 → V := fun i => (eA i).1
  let hPt : Fin 8 → V := fun a => (eH a).1
  have haPt_inj : 𝒪                  aPt := Subtype.val_injective.comp eA.injective
  have hhPt_inj : 𝒪                  hPt := Subtype.val_injective.comp eH.injective
  have haPt_mem : ∀ i : Fin 5, G.Adj v₀ (aPt i) := fun i => (G.mem_neighborFinset v₀ _).mp (eA i).2
  have hhPt_mem : ∀ a : Fin 8, Gᶜ.Adj v₀ (hPt a) := fun a => (Gᶜ.mem_neighborFinset v₀ _).mp (eH a).2
  have ah_disj : ∀ i : Fin 5, ∀ a : Fin 8, aPt i ≠ hPt a := by
    intro i a h
    exact ((G.compl_adj v₀ (hPt a)).mp (hhPt_mem a)).2 (h ▸ haPt_mem i)
  have hv₀_notA : v₀ ∉ A := fun h => G.loopless.irrefl v₀ ((G.mem_neighborFinset v₀ v₀).mp h)
  have hv₀_notH : v₀ ∉ H := fun h => Gᶜ.loopless.irrefl v₀ ((Gᶜ.mem_neighborFinset v₀ v₀).mp h)
  have hAH_disj : Disjoint A H := by
    rw [𝒾                   ]
    intro x hxA hxH
    exact ((G.compl_adj v₀ x).mp ((Gᶜ.mem_neighborFinset v₀ x).mp hxH)).2 ((G.mem_neighborFinset v₀ x).mp hxA)
  have huniv_part : (𝒢           : Finset V) = insert v₀ (A ∪ H) := by
    ext x
    simp only [𝒩              , 𝓅                , 𝓀               , true_iff]
    by_cases hx : x = v₀
    · exact Or.inl hx
    · right
      by_cases hadj : G.Adj v₀ x
      · exact Or.inl ((G.mem_neighborFinset v₀ x).mpr hadj)
      · exact Or.inr ((Gᶜ.mem_neighborFinset v₀ x).mpr ((G.compl_adj v₀ x).mpr ⟨Ne.symm hx, hadj⟩))
  let GA : SimpleGraph (Fin 5) := G.comap aPt
  let GH : SimpleGraph (Fin 8) := G.comap hPt
  let F : SimpleGraph (Fin 8) := GHᶜ
  have hGA3 : GA.CliqueFree 3 := by
    intro t ht
    let t' := insert v₀ (t.image aPt)
    refine hG t' ⟨?_, ?_⟩
    · rw [𝓊                , SimpleGraph.isClique_insert]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨i, hi, rfl⟩ := 𝒬.mp                hx
        obtain ⟨j, hj, rfl⟩ := 𝒬.mp                hy
        exact ht.isClique hi hj fun h => hxy (congrArg aPt h)
      · intro x hx _
        obtain ⟨i, _, rfl⟩ := 𝒬.mp                hx
        exact haPt_mem i
    · have hv0 : v₀ ∉ t.image aPt := by
        intro h; obtain ⟨i, _, hi⟩ := 𝒬.mp                h; exact G.ne_of_adj (haPt_mem i) hi.symm
      rw [𝒵                            hv0, 𝒱                              t haPt_inj, ht.card_eq]
  have hGAc4 : GAᶜ.CliqueFree 4 := by
    refine OMA.R44Fourteen.cliqueFree_of_comap aPt haPt_inj ?_ hGc
    intro i j hij
    exact (G.compl_adj _ _).mpr ⟨haPt_inj.ne hij.1, hij.2⟩
  have hF3 : F.CliqueFree 3 := by
    intro t ht
    let t' := insert v₀ (t.image hPt)
    refine hGc t' ⟨?_, ?_⟩
    · rw [𝓊                , SimpleGraph.isClique_insert]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := 𝒬.mp                hx
        obtain ⟨b, hb, rfl⟩ := 𝒬.mp                hy
        have hab := ht.isClique ha hb fun h => hxy (congrArg hPt h)
        exact (G.compl_adj _ _).mpr ⟨hxy, hab.2⟩
      · intro x hx _
        obtain ⟨a, _, rfl⟩ := 𝒬.mp                hx
        exact hhPt_mem a
    · have hv0 : v₀ ∉ t.image hPt := by
        intro h; obtain ⟨a, _, ha⟩ := 𝒬.mp                h; exact Gᶜ.ne_of_adj (hhPt_mem a) ha.symm
      rw [𝒵                            hv0, 𝒱                              t hhPt_inj, ht.card_eq]
  have hFc4 : Fᶜ.CliqueFree 4 := by
    refine OMA.R44Fourteen.cliqueFree_of_comap hPt hhPt_inj ?_ hG
    intro a b hab
    have h1 := (F.compl_adj a b).mp hab
    by_contra hno
    exact h1.2 ((GH.compl_adj a b).mpr ⟨h1.1, hno⟩)
  obtain ⟨ai, σA, hσA⟩ := OMA.R44Fourteen.classify_GA GA hGA3 hGAc4
  obtain ⟨hi, σH, hσH⟩ := OMA.R44Fourteen.normF_to_hcomp F hF3 hFc4
  let S : Fin 5 → Fin 8 → Bool := fun i a => decide (G.Adj (aPt (σA i)) (hPt (σH a)))
  have hS_sum : ∑ i : Fin 5, (𝒢.filter           fun a : Fin 8 => S i a = true).card =
      ∑ a : Fin 8, (𝒢.filter           fun i : Fin 5 => S i a = true).card := by
    simp only [𝔈                 ]
    exact 𝓾              
  have hGA_deg : ∀ i : Fin 5, GA.degree (σA i) = OMA.R44Fourteen.aDeg ai.val i.val := by
    intro i
    rw [← GA.card_neighborFinset_eq_degree, OMA.R44Fourteen.aDeg_spec]
    refine 𝓂               (fun j _ => σA.symm j) ?_ ?_ ?_
    · intro j hj
      rw [GA.mem_neighborFinset] at hj
      rw [𝒜                ]
      refine ⟨𝒩               _, ?_⟩
      exact (hσA i (σA.symm j)).mp (by simpa using hj)
    · intro j₁ _ j₂ _ h; exact σA.symm.injective h
    · intro j hj
      rw [𝒜                ] at hj
      exact ⟨σA j, (GA.mem_neighborFinset _ _).mpr ((hσA i j).mpr hj.2), σA.symm_apply_apply j⟩
  have hGH_deg : ∀ a : Fin 8, GH.degree (σH a) = OMA.R44Fourteen.pop8 (OMA.R44Fourteen.ghRow hi.val a.val) := by
    intro a
    rw [← GH.card_neighborFinset_eq_degree, OMA.R44Fourteen.ghRow_pop_eq]
    refine 𝓂               (fun b _ => σH.symm b) ?_ ?_ ?_
    · intro b hb
      rw [GH.mem_neighborFinset] at hb
      rw [𝒜                ]
      refine ⟨𝒩               _, ?_⟩
      have hne : a ≠ σH.symm b := fun h => by
        have := congrArg σH h
        simp only [σH.apply_symm_apply] at this
        exact GH.ne_of_adj hb this
      have hnF : ¬ F.Adj (σH a) (σH (σH.symm b)) := by
        simp only [σH.apply_symm_apply, F, SimpleGraph.compl_adj, not_and, not_not]
        intro _; exact hb
      have hc : (OMA.R44Fourteen.hcompRow hi.val a.val).testBit (σH.symm b).val = false := by
        by_contra hbt
        simp only [𝓇                ] at hbt
        exact hnF ((hσH a (σH.symm b)).mpr hbt)
      rw [OMA.R44Fourteen.ghRow_iff_hcompRow hi a (σH.symm b)]
      simp [hne, hc]
    · intro b₁ _ b₂ _ h; exact σH.symm.injective h
    · intro b hb
      rw [𝒜                , OMA.R44Fourteen.ghRow_iff_hcompRow] at hb
      have hb2 := hb.2
      simp only [𝒞               , bne_iff_ne, 𝓆                ] at hb2
      refine ⟨σH b, (GH.mem_neighborFinset _ _).mpr ?_, σH.symm_apply_apply b⟩
      by_contra hnot
      have hF : F.Adj (σH a) (σH b) := (GH.compl_adj _ _).mpr ⟨σH.injective.ne hb2.1, hnot⟩
      have hc := (hσH a b).mp hF
      simp_all
  have hdeg_aPt : ∀ i : Fin 5,
      G.degree (aPt (σA i)) = 1 + OMA.R44Fourteen.aDeg ai.val i.val +
        (𝒢.filter           fun a : Fin 8 => S i a = true).card := by
    intro i
    rw [← G.card_neighborFinset_eq_degree, ← hGA_deg i, ← GA.card_neighborFinset_eq_degree]
    have hsplit : G.neighborFinset (aPt (σA i)) =
        insert v₀ ((GA.neighborFinset (σA i)).image aPt ∪
          (𝒢.filter           fun a : Fin 8 => S i a = true).image (fun a => hPt (σH a))) := by
      ext x
      rw [G.mem_neighborFinset, 𝓅                , 𝓀               , 𝒬               , 𝒬               ]
      constructor
      · intro hx
        have hxU : x ∈ insert v₀ (A ∪ H) := by rw [← huniv_part]; exact 𝒩               x
        rcases 𝓅.mp                 hxU with rfl | hxAH
        · exact Or.inl rfl
        · right
          rcases 𝓀.mp                hxAH with hxA | hxH
          · left
            refine ⟨eA.symm ⟨x, hxA⟩, ?_, by simp [aPt]⟩
            rw [GA.mem_neighborFinset]
            simpa [GA, aPt] using hx
          · right
            refine ⟨σH.symm (eH.symm ⟨x, hxH⟩), ?_, by simp [hPt]⟩
            rw [𝒜                ]
            refine ⟨𝒩               _, ?_⟩
            simpa [S, hPt] using hx
      · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact (haPt_mem (σA i)).symm
        · exact (GA.mem_neighborFinset _ _).mp hj
        · exact of_decide_eq_true (𝒜.mp                 ha).2
    have hinj_h : 𝒪                  (fun a => hPt (σH a)) := hhPt_inj.comp σH.injective
    rw [hsplit, 𝒵                           , 𝓛                            ,
        𝒱                              _ haPt_inj,
        𝒱                              _ hinj_h]
    · ring
    · rw [𝒾                   ]
      intro x hx1 hx2
      obtain ⟨j, _, rfl⟩ := 𝒬.mp                hx1
      obtain ⟨a, _, ha⟩ := 𝒬.mp                hx2
      exact ah_disj j (σH a) ha.symm
    · intro hmem
      rcases 𝓀.mp                hmem with h1 | h2
      · obtain ⟨j, _, hj⟩ := 𝒬.mp                h1; exact hv₀_notA (hj ▸ (eA j).2)
      · obtain ⟨a, _, ha⟩ := 𝒬.mp                h2; exact hv₀_notH (ha ▸ (eH (σH a)).2)
  have hdeg_hPt : ∀ a : Fin 8,
      G.degree (hPt (σH a)) = OMA.R44Fourteen.pop8 (OMA.R44Fourteen.ghRow hi.val a.val) +
        (𝒢.filter           fun i : Fin 5 => S i a = true).card := by
    intro a
    rw [← G.card_neighborFinset_eq_degree, ← hGH_deg a, ← GH.card_neighborFinset_eq_degree]
    have hsplit : G.neighborFinset (hPt (σH a)) =
        (GH.neighborFinset (σH a)).image hPt ∪
          (𝒢.filter           fun i : Fin 5 => S i a = true).image (fun i => aPt (σA i)) := by
      ext x
      rw [G.mem_neighborFinset, 𝓀               , 𝒬               , 𝒬               ]
      constructor
      · intro hx
        have hxU : x ∈ insert v₀ (A ∪ H) := by rw [← huniv_part]; exact 𝒩               x
        rcases 𝓅.mp                 hxU with hx_eq | hxAH
        · rw [hx_eq] at hx
          exact absurd hx.symm ((G.compl_adj v₀ (hPt (σH a))).mp (hhPt_mem (σH a))).2
        · rcases 𝓀.mp                hxAH with hxA | hxH
          · right
            refine ⟨σA.symm (eA.symm ⟨x, hxA⟩), 𝒜.mpr                 ⟨𝒩               _, ?_⟩, by simp [aPt]⟩
            simpa [S, aPt] using hx.symm
          · left
            refine ⟨eH.symm ⟨x, hxH⟩, ?_, by simp [hPt]⟩
            rw [GH.mem_neighborFinset]
            simpa [GH, hPt] using hx
      · rintro (⟨b, hb, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact (GH.mem_neighborFinset _ _).mp hb
        · exact (of_decide_eq_true (𝒜.mp                 hi).2).symm
    have hinj_a : 𝒪                  (fun i => aPt (σA i)) := haPt_inj.comp σA.injective
    rw [hsplit, 𝓛                            ,
        𝒱                              _ hhPt_inj,
        𝒱                              _ hinj_a]
    rw [𝒾                   ]
    intro x hx1 hx2
    obtain ⟨b, _, rfl⟩ := 𝒬.mp                hx1
    obtain ⟨i, _, hi⟩ := 𝒬.mp                hx2
    exact ah_disj (σA i) b hi
  have hsum_V : ∑ v : V, G.degree v =
      5 + (5 + 2 * OMA.R44Fourteen.aEdges ai.val +
        ∑ i : Fin 5, (𝒢.filter           fun a : Fin 8 => S i a = true).card) +
      (2 * OMA.R44Fourteen.hEdges hi.val +
        ∑ i : Fin 5, (𝒢.filter           fun a : Fin 8 => S i a = true).card) := by
    have hsplit_sum : ∑ v : V, G.degree v =
        G.degree v₀ + (∑ v ∈ A, G.degree v) + (∑ v ∈ H, G.degree v) := by
      have hu : (𝒢           : Finset V) = insert v₀ (A ∪ H) := huniv_part
      rw [hu, 𝓼                , 𝓻                hAH_disj]
      · ring
      · intro hm
        rcases 𝓀.mp                hm with h1 | h2
        · exact hv₀_notA h1
        · exact hv₀_notH h2
    rw [hsplit_sum, hv₀]
    have hsumA : ∑ v ∈ A, G.degree v =
        5 + 2 * OMA.R44Fourteen.aEdges ai.val +
          ∑ i : Fin 5, (𝒢.filter           fun a : Fin 8 => S i a = true).card := by
      have hbij : ∑ v ∈ A, G.degree v = ∑ i : Fin 5, G.degree (aPt (σA i)) := by
        symm
        refine 𝓰              (fun i _ => aPt (σA i)) (fun i _ => (eA (σA i)).2) ?_ ?_ (fun _ _ => rfl)
        · intro i₁ _ i₂ _ h; exact σA.injective (haPt_inj h)
        · intro v hv; exact ⟨σA.symm (eA.symm ⟨v, hv⟩), 𝒩               _, by simp [aPt]⟩
      rw [hbij]
      simp_rw [hdeg_aPt]
      rw [𝓏                     , 𝓏                     , 𝓮               , 𝓎               , 𝒿               ]
      have hae := OMA.R44Fourteen.aEdges_spec ai
      have had : ∑ i : Fin 5, OMA.R44Fourteen.aDeg ai.val i.val = 2 * OMA.R44Fourteen.aEdges ai.val := by
        rw [hae]
        exact 𝓽                rfl fun i _ => OMA.R44Fourteen.aDeg_spec ai i
      rw [had]
      ring
    have hsumH : ∑ v ∈ H, G.degree v =
        2 * OMA.R44Fourteen.hEdges hi.val +
          ∑ i : Fin 5, (𝒢.filter           fun a : Fin 8 => S i a = true).card := by
      have hbij : ∑ v ∈ H, G.degree v = ∑ a : Fin 8, G.degree (hPt (σH a)) := by
        symm
        refine 𝓰              (fun a _ => hPt (σH a)) (fun a _ => (eH (σH a)).2) ?_ ?_ (fun _ _ => rfl)
        · intro a₁ _ a₂ _ h; exact σH.injective (hhPt_inj h)
        · intro v hv; exact ⟨σH.symm (eH.symm ⟨v, hv⟩), 𝒩               _, by simp [hPt]⟩
      rw [hbij]
      simp_rw [hdeg_hPt]
      rw [𝓏                     , ← OMA.R44Fourteen.hEdges_spec hi, ← hS_sum]
    rw [hsumA, hsumH]
  have hsum_edges : OMA.R44Fourteen.aEdges ai.val + OMA.R44Fourteen.hEdges hi.val +
      ∑ i : Fin 5, (𝒢.filter           fun a : Fin 8 => S i a = true).card ≤ 35 := by
    have hs := OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1.Counting.sum_degrees_eq G
    rw [hsum_V] at hs
    omega
  have hGH_adj_of_ghRow : ∀ a b : Fin 8,
      (OMA.R44Fourteen.ghRow hi.val a.val).testBit b.val = true → G.Adj (hPt (σH a)) (hPt (σH b)) := by
    intro a b hab
    rw [OMA.R44Fourteen.ghRow_iff_hcompRow, 𝒞               , bne_iff_ne, 𝓆                ] at hab
    by_contra hno
    have hF : F.Adj (σH a) (σH b) := (GH.compl_adj _ _).mpr ⟨σH.injective.ne hab.1, hno⟩
    have hc := (hσH a b).mp hF
    simp_all
  have hF_adj_of_hcompRow : ∀ a b : Fin 8,
      (OMA.R44Fourteen.hcompRow hi.val a.val).testBit b.val = true → Gᶜ.Adj (hPt (σH a)) (hPt (σH b)) := by
    intro a b hab
    have hF : F.Adj (σH a) (σH b) := (hσH a b).mpr hab
    have hc := (GH.compl_adj (σH a) (σH b)).mp hF
    exact (G.compl_adj _ _).mpr ⟨hhPt_inj.ne hc.1, hc.2⟩
  have hValid : OMA.R44Fourteen.ValidConfig hi ai S := by
    refine ⟨hsum_edges, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have h1 := hdeg_bounds (aPt (σA i))
      rw [hdeg_aPt i] at h1
      omega
    · intro a
      have h1 := (hdeg_bounds (hPt (σH a))).1
      rw [hdeg_hPt a] at h1
      exact h1
    · intro i a b c hab hac hbc ha hb hc gab gac gbc
      exact OMA.R44Fourteen.isNClique_4_tuple G
        (of_decide_eq_true ha) (of_decide_eq_true hb) (of_decide_eq_true hc)
        (hGH_adj_of_ghRow a b gab) (hGH_adj_of_ghRow a c gac) (hGH_adj_of_ghRow b c gbc) hG
    · intro i j hij a b ha hb hc hd he
      exact OMA.R44Fourteen.isNClique_4_tuple G
        ((hσA i j).mpr hij) (of_decide_eq_true ha) (of_decide_eq_true hc)
        (of_decide_eq_true hb) (of_decide_eq_true hd) (hGH_adj_of_ghRow a b he) hG
    · intro i j hij hnij a b ha hb hc hd he
      have hijAc : Gᶜ.Adj (aPt (σA i)) (aPt (σA j)) :=
        (G.compl_adj _ _).mpr ⟨haPt_inj.ne (σA.injective.ne hij), fun hadj =>
          𝒯                (hnij.symm.trans ((hσA i j).mp hadj))⟩
      have hia : Gᶜ.Adj (aPt (σA i)) (hPt (σH a)) := (G.compl_adj _ _).mpr
        ⟨ah_disj (σA i) (σH a), fun hadj => 𝒯                (ha.symm.trans (decide_eq_true hadj))⟩
      have hib : Gᶜ.Adj (aPt (σA i)) (hPt (σH b)) := (G.compl_adj _ _).mpr
        ⟨ah_disj (σA i) (σH b), fun hadj => 𝒯                (hc.symm.trans (decide_eq_true hadj))⟩
      have hja : Gᶜ.Adj (aPt (σA j)) (hPt (σH a)) := (G.compl_adj _ _).mpr
        ⟨ah_disj (σA j) (σH a), fun hadj => 𝒯                (hb.symm.trans (decide_eq_true hadj))⟩
      have hjb : Gᶜ.Adj (aPt (σA j)) (hPt (σH b)) := (G.compl_adj _ _).mpr
        ⟨ah_disj (σA j) (σH b), fun hadj => 𝒯                (hd.symm.trans (decide_eq_true hadj))⟩
      exact OMA.R44Fourteen.isNClique_4_tuple Gᶜ
        hijAc hia hib hja hjb (hF_adj_of_hcompRow a b he) hGc
    · intro i j k hij hik hjk hnij hnik hnjk a
      by_contra hno
      simp only [not_or, 𝓠               ] at hno
      have hijc : Gᶜ.Adj (aPt (σA i)) (aPt (σA j)) := (G.compl_adj _ _).mpr
        ⟨haPt_inj.ne (σA.injective.ne hij), fun hadj =>
          𝒯                (hnij.symm.trans ((hσA i j).mp hadj))⟩
      have hikc : Gᶜ.Adj (aPt (σA i)) (aPt (σA k)) := (G.compl_adj _ _).mpr
        ⟨haPt_inj.ne (σA.injective.ne hik), fun hadj =>
          𝒯                (hnik.symm.trans ((hσA i k).mp hadj))⟩
      have hjkc : Gᶜ.Adj (aPt (σA j)) (aPt (σA k)) := (G.compl_adj _ _).mpr
        ⟨haPt_inj.ne (σA.injective.ne hjk), fun hadj =>
          𝒯                (hnjk.symm.trans ((hσA j k).mp hadj))⟩
      have hiac : Gᶜ.Adj (aPt (σA i)) (hPt (σH a)) := (G.compl_adj _ _).mpr
        ⟨ah_disj (σA i) (σH a), fun hadj => 𝒯                (hno.1.symm.trans (decide_eq_true hadj))⟩
      have hjac : Gᶜ.Adj (aPt (σA j)) (hPt (σH a)) := (G.compl_adj _ _).mpr
        ⟨ah_disj (σA j) (σH a), fun hadj => 𝒯                (hno.2.1.symm.trans (decide_eq_true hadj))⟩
      have hkac : Gᶜ.Adj (aPt (σA k)) (hPt (σH a)) := (G.compl_adj _ _).mpr
        ⟨ah_disj (σA k) (σH a), fun hadj => 𝒯                (hno.2.2.symm.trans (decide_eq_true hadj))⟩
      exact OMA.R44Fourteen.isNClique_4_tuple Gᶜ
        hijc hikc hiac hjkc hjac hkac hGc
  exact OMA.R44Fourteen.validConfig_false hi ai S hValid
