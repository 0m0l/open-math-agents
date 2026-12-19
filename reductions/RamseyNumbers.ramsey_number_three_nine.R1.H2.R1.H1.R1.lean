import OMAReductions.R_RamseyNumbers_ramsey_number_three_nine_R1_H2_R1

/-! Saturate a prospective 28-vertex Ramsey graph and minimize, over its degree-seven
vertices, the number of other vertices sharing exactly one neighbor with the root. -/

namespace OMA.R_RamseyNumbers_ramsey_number_three_nine_R1_H2_R1_H1_R1

open SimpleGraph

lemma common_of_maximal {V : Type*} {G : SimpleGraph V}
    (h : Maximal (fun J : SimpleGraph V => J.CliqueFree 3) G)
    {x y : V} (hne : x ≠ y) (hn : ¬ G.Adj x y) :
    ∃ z, G.Adj x z ∧ G.Adj y z := by
  classical
  obtain ⟨s, hx, hy, cx, cy⟩ := exists_of_maximal_cliqueFree_not_adj (n := 2) h hne hn
  have hs := cx.2
  rw [Finset.card_insert_of_notMem hx] at hs
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  exact ⟨z, cx.1 (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hz)
              (fun e => hx (e ▸ hz)),
            cy.1 (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hz)
              (fun e => hy (e ▸ hz))⟩

lemma saturate {V : Type*} [Finite V] {G : SimpleGraph V}
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) :
    ∃ J : SimpleGraph V, Maximal (fun K : SimpleGraph V => K.CliqueFree 3) J ∧
      Jᶜ.CliqueFree 8 := by
  classical
  obtain ⟨J, he, hm⟩ := Finite.exists_le_maximal (p := fun K : SimpleGraph V => K.CliqueFree 3) ht
  exact ⟨J, hm, hi.anti (compl_le_compl he)⟩

theorem exists_degree_seven_of_vertex_deletions (G : SimpleGraph (Fin 28))
    [DecidableRel G.Adj] (htri : G.CliqueFree 3) (hind : G.IndepSetFree 8)
    (hdel : ∀ v : Fin 28, 79 ≤ (G.induce {w | w ≠ v}).edgeFinset.card) :
    ∃ v, G.degree v = 7 := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hupper : G.degree v ≤ 7 := by
    by_contra! h
    have hcard : 8 ≤ (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]
      omega
    obtain ⟨s, hs, hs_card⟩ := Finset.exists_subset_card_eq hcard
    refine hind s ⟨?_, hs_card⟩
    exact (G.isIndepSet_neighborSet_of_triangleFree htri v).mono (by
      intro w hw
      simpa using (hs hw : w ∈ G.neighborFinset v))
  have hsum : (∑ w, G.degree w) ≤ 28 * G.degree v := by
    calc
      _ ≤ ∑ _w : Fin 28, G.degree v := by
        apply Finset.sum_le_sum
        intro w _
        exact (G.degree_le_maxDegree w).trans_eq hv
      _ = _ := by simp
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  have hlocal := hdel v
  change 79 ≤ (G.induce ({v} : Set (Fin 28))ᶜ).edgeFinset.card at hlocal
  rw [G.card_edgeFinset_induce_compl_singleton,
    G.card_edgeFinset_deleteIncidenceSet] at hlocal
  exact ⟨v, by omega⟩

-- The order-27 edge estimate needed to force a degree-seven vertex.
def H1 : Prop :=
  ∀ (K : SimpleGraph (Fin 27)) [DecidableRel K.Adj],
    K.CliqueFree 3 → Kᶜ.CliqueFree 8 → 79 ≤ K.edgeFinset.card

-- Only the 27-vertex deletion is required to avoid an independent eight-set.
-- The root and its neighbors specify a one-vertex extension of that graph.
def H2 : Prop :=
  ∀ (J : SimpleGraph (Fin 28)) [DecidableRel J.Adj] (v : Fin 28),
    J.CliqueFree 3 → (J.induce {w | w ≠ v})ᶜ.CliqueFree 8 →
    (∀ x y, x ≠ y → ¬ J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z) →
    (∀ w, J.degree w ≤ 7) → J.degree v = 7 →
    let score := fun x : Fin 28 => (Finset.univ.filter (fun y : Fin 28 =>
      y ≠ x ∧ (Finset.univ.filter (fun z : Fin 28 => J.Adj y z ∧ J.Adj x z)).card = 1)).card
    ∃ u, J.degree u = 7 ∧ score u < score v

lemma deletion_cliqueFree (J : SimpleGraph (Fin 28)) (v : Fin 28)
    (h : Jᶜ.CliqueFree 8) : (J.induce {w | w ≠ v})ᶜ.CliqueFree 8 := by
  let e := SimpleGraph.Embedding.induce (G := J) {w | w ≠ v}
  exact SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.complEquiv e).isContained h

lemma deletion_lower (hb : H1) (J : SimpleGraph (Fin 28))
    [DecidableRel J.Adj] (ht : J.CliqueFree 3) (hi : Jᶜ.CliqueFree 8) (v : Fin 28) :
    79 ≤ (J.induce {w | w ≠ v}).edgeFinset.card := by
  classical
  let V := {w : Fin 28 // w ≠ v}
  let K := J.induce {w | w ≠ v}
  have hn : Fintype.card V = 27 := by
    change Fintype.card {w : Fin 28 // ¬w = v} = 27
    rw [Fintype.card_subtype_compl]
    simp
  let e := (Fintype.equivFinOfCardEq hn).symm
  let f := SimpleGraph.Iso.comap e K
  have hK : K.CliqueFree 3 := (J.cliqueFree_induce_iff _ _).2 ht.cliqueFreeOn
  have hI : Kᶜ.CliqueFree 8 := deletion_cliqueFree J v hi
  have hd := hb (K.comap e) (SimpleGraph.CliqueFree.comap f.toEmbedding.isContained hK)
    (SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.complEquiv f.toEmbedding).isContained hI)
  exact hd.trans_eq f.card_edgeFinset_eq

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_three_nine_R1_H2_R1.H1 := by
  classical
  intro bound descend G bad
  obtain ⟨J, hm, hi⟩ := saturate bad.1 bad.2
  have ht := hm.prop
  have hmax (w : Fin 28) : J.degree w ≤ 7 := by
    have h := OMA.R_RamseyNumbers_ramsey_number_three_nine_R1_H2_R1.degree_lt J ht hi w
    omega
  obtain ⟨z, hz⟩ := exists_degree_seven_of_vertex_deletions J ht
    (by simpa using hi) (deletion_lower bound J ht hi)
  let T := Finset.univ.filter (fun w : Fin 28 => J.degree w = 7)
  let score := fun x : Fin 28 => (Finset.univ.filter (fun y : Fin 28 =>
    y ≠ x ∧ (Finset.univ.filter (fun z : Fin 28 => J.Adj y z ∧ J.Adj x z)).card = 1)).card
  obtain ⟨v, hv, least⟩ := T.exists_min_image score ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  obtain ⟨u, hu, hlt⟩ := descend J v ht (deletion_cliqueFree J v hi)
    (fun _ _ => common_of_maximal hm) hmax (Finset.mem_filter.mp hv).2
  exact (not_lt_of_ge (least u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩))) hlt

end OMA.R_RamseyNumbers_ramsey_number_three_nine_R1_H2_R1_H1_R1
