import FormalConjectures.ErdosProblems.«1010»
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-! Rademacher's bound via triangle-relative edge and triangle counting. -/

open Finset SimpleGraph
open scoped Classical

private theorem mantel {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.CliqueFree 3) : G.edgeFinset.card ≤ Fintype.card V ^ 2 / 4 := by
  have hmod : Fintype.card V % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb := h.card_edgeFinset_le (r := 2)
  norm_num [Nat.choose_eq_zero_of_lt hmod] at hb
  exact hb.trans (Nat.div_le_div_right (Nat.sub_le _ _))

private theorem edges_le_mantel_tri {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ Fintype.card V ^ 2 / 4 + (G.cliqueFinset 3).card := by
  have hc (T : {T // T ∈ G.cliqueFinset 3}) : ∃ a b : V, a ∈ T.1 ∧ b ∈ T.1 ∧ a ≠ b :=
    one_lt_card_iff.1 (by rw [(mem_cliqueFinset_iff.1 T.2).card_eq]; decide)
  choose a b ha hb hab using hc
  let R := (G.cliqueFinset 3).attach.image fun T => s(a T, b T)
  have hf : (G.deleteEdges (R : Set (Sym2 V))).CliqueFree 3 := fun T hT => by
    let T' : {T // T ∈ G.cliqueFinset 3} := ⟨T, mem_cliqueFinset_iff.2 (hT.mono (deleteEdges_le _))⟩
    exact (deleteEdges_adj.1 (hT.isClique (ha T') (hb T') (hab T'))).2
      (mem_image.2 ⟨T', mem_attach _ _, rfl⟩)
  have hH := mantel _ hf
  rw [edgeFinset_deleteEdges] at hH
  have : G.edgeFinset.card ≤ (G.edgeFinset \ R).card + R.card := card_le_card_sdiff_add_card
  have : R.card ≤ (G.cliqueFinset 3).card := card_image_le.trans_eq card_attach
  omega

theorem OMA.solution : type_of% @Erdos1010.erdos_1010.variants.rademacher := by
  intro n G he
  obtain ⟨S, hS⟩ : ∃ S, G.IsNClique 3 S := by by_contra! h; have := mantel G h; simp at this; omega
  let O := univ \ S
  have hSc : S.card = 3 := hS.card_eq
  have hn : 3 ≤ n := by simpa [hSc] using card_le_univ S
  have hOc : O.card = n - 3 := by simp [O, card_sdiff_of_subset (subset_univ S), hSc]
  let D (v : Fin n) := S.filter (G.Adj v)
  let ew (A : Finset (Fin n)) := G.edgeFinset.filter fun e => e.toFinset ⊆ A
  let ea (v : Fin n) := (D v).image (s(v, ·))
  let H := G.induce (O : Set (Fin n))
  have hIn : (ew S).card ≤ 3 := by
    change (G.edgeFinset.filter fun e => e.toFinset ⊆ S).card ≤ 3
    rw [card_filter_edgeFinset_toFinset_subset]
    simpa [hSc] using card_edgeFinset_le_card_choose_two (G := G.induce (S : Set (Fin n)))
  have hOut : (ew O).card = H.edgeFinset.card := card_filter_edgeFinset_toFinset_subset O
  have hEvery : G.edgeFinset ⊆ ew S ∪ (ew O ∪ O.biUnion ea) := Sym2.ind fun u v huv => by
    have ha : G.Adj u v := by simpa using huv
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact mem_union_left _ (mem_filter.2 ⟨huv, by simp [Sym2.toFinset_mk_eq, insert_subset_iff, hu, hv]⟩)
    · exact mem_union_right _ (mem_union_right _ (mem_biUnion.2
        ⟨v, mem_sdiff.2 ⟨mem_univ _, hv⟩, mem_image.2 ⟨u, mem_filter.2 ⟨hu, ha.symm⟩, Sym2.eq_swap⟩⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_biUnion.2
        ⟨u, mem_sdiff.2 ⟨mem_univ _, hu⟩, mem_image.2 ⟨v, mem_filter.2 ⟨hv, ha⟩, rfl⟩⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2
        ⟨huv, by simp [O, Sym2.toFinset_mk_eq, insert_subset_iff, hu, hv]⟩))
  have hAc : (O.biUnion ea).card ≤ ∑ v ∈ O, (D v).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have hE1 := card_le_card hEvery
  have hE2 := card_union_le (ew S) (ew O ∪ O.biUnion ea)
  have hE3 := card_union_le (ew O) (O.biUnion ea)
  let cAt (v : Fin n) := ((D v).powersetCard 2).image (insert v)
  let cross := O.biUnion cAt
  have hcAt {v T} (hT : T ∈ cAt v) : ∃ P ⊆ D v, P.card = 2 ∧ insert v P = T := by
    simpa [cAt, and_assoc] using hT
  have hDisj : (O : Set (Fin n)).PairwiseDisjoint cAt := fun u hu v hv huv =>
    disjoint_left.2 fun T hTu hTv => by
      obtain ⟨_, _, _, rfl⟩ := hcAt hTu
      obtain ⟨Q, hQ, _, hQT⟩ := hcAt hTv
      have huT : u ∈ insert v Q := hQT ▸ mem_insert_self _ _
      exact (mem_sdiff.1 hu).2 (filter_subset _ _ (hQ ((mem_insert.1 huT).resolve_left huv)))
  have hcCard v (hv : v ∈ O) : (cAt v).card = (D v).card.choose 2 := by
    rw [card_image_of_injOn, card_powersetCard]
    intro P hP Q hQ heq
    have hnv {X} (hX : X ∈ (D v).powersetCard 2) : v ∉ X :=
      fun h => (mem_sdiff.1 hv).2 (filter_subset _ _ ((mem_powersetCard.1 hX).1 h))
    simpa [erase_insert, hnv hP, hnv hQ] using congrArg (fun R : Finset (Fin n) => R.erase v) heq
  have hCrossC : (∑ v ∈ O, (D v).card) ≤ O.card + cross.card := by
    rw [card_biUnion hDisj]
    calc _ ≤ ∑ v ∈ O, (1 + (cAt v).card) := sum_le_sum fun v hv => by
            rw [hcCard v hv]
            have : (D v).card ≤ 3 := (card_le_card (filter_subset _ _)).trans_eq hSc
            interval_cases (D v).card <;> decide
      _ = _ := by simp [sum_add_distrib]
  have hCI {T} (hT : T ∈ cross) : G.IsNClique 3 T ∧ (∃ v ∈ T, v ∉ S) ∧ ∃ v ∈ T, v ∈ S := by
    obtain ⟨v, hv, hTv⟩ := mem_biUnion.1 hT
    obtain ⟨P, hP, hc, rfl⟩ := hcAt hTv
    obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < P.card)
    have hPS := hP.trans (filter_subset _ _)
    exact ⟨IsNClique.insert ⟨hS.isClique.subset hPS, hc⟩ fun _ h => (mem_filter.1 (hP h)).2,
      ⟨v, mem_insert_self _ _, (mem_sdiff.1 hv).2⟩, ⟨u, mem_insert_of_mem hu, hPS hu⟩⟩
  let fEmb : Finset (O : Set (Fin n)) ↪ Finset (Fin n) :=
    ⟨map (Function.Embedding.subtype _), map_injective _⟩
  let outTri := (H.cliqueFinset 3).map fEmb
  have hOI {T} (hT : T ∈ outTri) : G.IsNClique 3 T ∧ T ⊆ O := by
    obtain ⟨P, hP, rfl⟩ := mem_map.1 hT
    exact ⟨(isNClique_induce_iff _ _ _).1 (mem_cliqueFinset_iff.1 hP),
      fun v hv => let ⟨w, _, e⟩ := mem_map.1 hv; e ▸ w.2⟩
  have hOC : Disjoint outTri cross := disjoint_left.2 fun T ho hc =>
    let ⟨v, hv, hvS⟩ := (hCI hc).2.2; (mem_sdiff.1 ((hOI ho).2 hv)).2 hvS
  have hSn : S ∉ outTri ∪ cross := fun h => by
    rcases mem_union.1 h with ho | hc
    · obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < S.card)
      exact (mem_sdiff.1 ((hOI ho).2 hv)).2 hv
    · obtain ⟨v, hv, hvS⟩ := (hCI hc).2.1; exact hvS hv
  have hTri : (H.cliqueFinset 3).card + cross.card + 1 ≤ (G.cliqueFinset 3).card := by
    have hsub : insert S (outTri ∪ cross) ⊆ G.cliqueFinset 3 := fun T hT => mem_cliqueFinset_iff.2 (by
      rcases mem_insert.1 hT with rfl | hT; exact hS
      rcases mem_union.1 hT with ho | hc; exacts [(hOI ho).1, (hCI hc).1])
    have := card_le_card hsub
    rw [card_insert_of_notMem hSn, card_union_of_disjoint hOC] at this
    simpa [outTri] using this
  have hH := edges_le_mantel_tri H
  have hOType : Fintype.card (↑O : Set (Fin n)) = n - 3 := (Fintype.card_coe O).trans hOc
  rw [hOType] at hH
  let m := (n - 3) / 2
  have hsh : n ^ 2 / 4 + 2 = (n - 3) ^ 2 / 4 + n + n / 2 := by
    rcases show n = 2 * m + 3 ∨ n = 2 * m + 4 by dsimp [m]; omega with h | h
    · have h1 : n ^ 2 = 4 * (m ^ 2 + 3 * m + 2) + 1 := by rw [h]; ring
      have h2 : (n - 3) ^ 2 = 4 * m ^ 2 := by rw [show n - 3 = 2 * m by omega]; ring
      rw [h1, h2]; omega
    · have h1 : n ^ 2 = 4 * (m ^ 2 + 4 * m + 4) := by rw [h]; ring
      have h2 : (n - 3) ^ 2 = 4 * (m ^ 2 + m) + 1 := by rw [show n - 3 = 2 * m + 1 by omega]; ring
      rw [h1, h2]; omega
  omega
