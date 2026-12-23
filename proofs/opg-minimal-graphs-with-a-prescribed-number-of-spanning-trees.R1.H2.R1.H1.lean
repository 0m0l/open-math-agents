import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1_H2_R1

/-!
Proof of `opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1.H2.R1.H1`
(proverW44, for YevhenDiachenko0): the triangle `K₃` has exactly `3 = 3 ^ (3 - 2)` spanning
trees, namely its three two-edge paths.
-/

namespace OMA.ProverW44.OpgK3

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees SimpleGraph

lemma star_isTree (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hall : ∀ v : Fin 3, v = a ∨ v = b ∨ v = c) :
    (fromEdgeSet ({s(a, b), s(a, c)} : Set (Sym2 (Fin 3)))).IsTree := by
  rw [isTree_iff_connected_and_card]
  constructor
  · have hb : (fromEdgeSet ({s(a, b), s(a, c)} : Set (Sym2 (Fin 3)))).Adj a b := by
      rw [fromEdgeSet_adj]
      exact ⟨by simp, hab⟩
    have hc : (fromEdgeSet ({s(a, b), s(a, c)} : Set (Sym2 (Fin 3)))).Adj a c := by
      rw [fromEdgeSet_adj]
      exact ⟨by simp, hac⟩
    have hr : ∀ v, (fromEdgeSet ({s(a, b), s(a, c)} : Set (Sym2 (Fin 3)))).Reachable a v := by
      intro v
      rcases hall v with h | h | h
      · rw [h]
      · rw [h]
        exact hb.reachable
      · rw [h]
        exact hc.reachable
    exact ⟨fun u v => (hr u).symm.trans (hr v)⟩
  · rw [edgeSet_fromEdgeSet, Nat.card_coe_set_eq]
    have hset : ({s(a, b), s(a, c)} : Set (Sym2 (Fin 3))) \ Sym2.diagSet = {s(a, b), s(a, c)} := by
      ext e
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.mem_diagSet]
      constructor
      · exact fun h => h.1
      · rintro (h | h)
        · exact ⟨Or.inl h, by rw [h, Sym2.mk_isDiag_iff]; exact hab⟩
        · exact ⟨Or.inr h, by rw [h, Sym2.mk_isDiag_iff]; exact hac⟩
    have hne : s(a, b) ≠ s(a, c) := by
      intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact hbc h
      · exact hac h1
    rw [hset, Set.ncard_pair hne]
    simp

lemma top_edge_mem (e : Sym2 (Fin 3)) (he : ¬ e.IsDiag) :
    e ∈ ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))) := by
  revert e
  decide

lemma pairs_eq : ∀ x ∈ ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))),
    ∀ y ∈ ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))), x ≠ y →
      ({x, y} : Finset (Sym2 (Fin 3))) = {s(0, 1), s(0, 2)} ∨
      ({x, y} : Finset (Sym2 (Fin 3))) = {s(1, 0), s(1, 2)} ∨
      ({x, y} : Finset (Sym2 (Fin 3))) = {s(2, 0), s(2, 1)} := by
  decide

lemma coe_ne (X Y : Finset (Sym2 (Fin 3))) (h : X ≠ Y) : (X : Set (Sym2 (Fin 3))) ≠ Y :=
  fun h' => h (Finset.coe_injective h')

theorem k3_spanning :
    numSpanningTrees (⊤ : SimpleGraph (Fin 3)) = 3 := by
  unfold numSpanningTrees
  have hA := star_isTree 0 1 2 (by decide) (by decide) (by decide) (by decide)
  have hB := star_isTree 1 0 2 (by decide) (by decide) (by decide) (by decide)
  have hC := star_isTree 2 0 1 (by decide) (by decide) (by decide) (by decide)
  have hsub : ∀ x y : Fin 3, x ≠ y → s(x, y) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := by
    intro x y h
    simpa using h
  have hS : {T : Set (Sym2 (Fin 3)) | T ⊆ (⊤ : SimpleGraph (Fin 3)).edgeSet ∧
      (fromEdgeSet T).IsTree} =
      {({s(0, 1), s(0, 2)} : Set (Sym2 (Fin 3))), {s(1, 0), s(1, 2)}, {s(2, 0), s(2, 1)}} := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hT, htree⟩
      have hcard := (isTree_iff_connected_and_card.1 htree).2
      rw [edgeSet_fromEdgeSet, Nat.card_coe_set_eq] at hcard
      have hnd : T \ Sym2.diagSet = T := by
        ext e
        simp only [Set.mem_sdiff, Sym2.mem_diagSet]
        constructor
        · exact fun h => h.1
        · intro h
          refine ⟨h, ?_⟩
          have := hT h
          simpa using this
      rw [hnd] at hcard
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
      have h2 : T.ncard = 2 := by omega
      obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.1 h2
      have hx : x ∈ ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))) :=
        top_edge_mem x (by simpa using hT (Set.mem_insert x {y}))
      have hy : y ∈ ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))) :=
        top_edge_mem y (by simpa using hT (Set.mem_insert_of_mem x rfl))
      have hcoe : ({x, y} : Set (Sym2 (Fin 3))) = ↑({x, y} : Finset (Sym2 (Fin 3))) := by
        simp
      rcases pairs_eq x hx y hy hxy with h | h | h
      · left
        rw [hcoe, h]
        simp
      · right; left
        rw [hcoe, h]
        simp
      · right; right
        rw [hcoe, h]
        simp
    · rintro (rfl | rfl | rfl)
      · refine ⟨?_, hA⟩
        rintro e (rfl | rfl) <;> exact hsub _ _ (by decide)
      · refine ⟨?_, hB⟩
        rintro e (rfl | rfl) <;> exact hsub _ _ (by decide)
      · refine ⟨?_, hC⟩
        rintro e (rfl | rfl) <;> exact hsub _ _ (by decide)
  rw [hS]
  have e1 : ({s(0, 1), s(0, 2)} : Set (Sym2 (Fin 3))) =
      ↑({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))) := by simp
  have e2 : ({s(1, 0), s(1, 2)} : Set (Sym2 (Fin 3))) =
      ↑({s(1, 0), s(1, 2)} : Finset (Sym2 (Fin 3))) := by simp
  have e3 : ({s(2, 0), s(2, 1)} : Set (Sym2 (Fin 3))) =
      ↑({s(2, 0), s(2, 1)} : Finset (Sym2 (Fin 3))) := by simp
  rw [e1, e2, e3]
  exact Set.ncard_eq_three.2 ⟨_, _, _, coe_ne _ _ (by decide), coe_ne _ _ (by decide),
    coe_ne _ _ (by decide), rfl⟩

theorem main_H1 :
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1_H2_R1.H1 := by
  intro k _ hk
  subst hk
  exact k3_spanning

end OMA.ProverW44.OpgK3

theorem OMA.solution :
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1_H2_R1.H1 :=
  OMA.ProverW44.OpgK3.main_H1
