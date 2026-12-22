import OMAReductions.R_arxiv_2311_15334_R1

/-!
# Realizing generated pairs as rooted-tree independent-set counts

A singleton realizes the pair `(1, 1)`. Join two disjoint rooted trees by an
edge between their roots and keep the first root. If that root is excluded,
the second root is unrestricted. If it is included, the second root must
be excluded. Explicit equivalences on finite sets give the two products;
a graph isomorphism then relabels the sum type by `Fin (n + m)`.
-/

namespace OMA.LinekRealization

open SimpleGraph

private abbrev Independent {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

private abbrev Indep {V : Type} (G : SimpleGraph V) :=
  {S : Finset V // Independent G S}

private abbrev Out {V : Type} (G : SimpleGraph V) (r : V) :=
  {S : Finset V // Independent G S ∧ r ∉ S}

private abbrev In {V : Type} (G : SimpleGraph V) (r : V) :=
  {S : Finset V // Independent G S ∧ r ∈ S}

private def bridge {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (s : W) : SimpleGraph (V ⊕ W) :=
  G.sum H ⊔ SimpleGraph.edge (.inl r) (.inr s)

/-- One edge between the roots connects the sum and brings its edge count to
one less than the number of vertices. -/
private theorem bridge_isTree {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (s : W)
    (hG : G.IsTree) (hH : H.IsTree) :
    (bridge G H r s).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hG.connected.sum_sup_edge hH.connected, ?_⟩
  have he : Nat.card (bridge G H r s).edgeSet = Nat.card (G.sum H).edgeSet + 1 := by
    simp only [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, bridge]
    exact (G.sum H).card_edgeFinset_sup_edge (not_adj_sum_inl_inr r s) (by simp)
  have hc : Nat.card (G.sum H).edgeSet = Nat.card G.edgeSet + Nat.card H.edgeSet := by
    rw [Nat.card_congr (edgeSetSumEquiv (G := G) (H := H)), Nat.card_sum]
  have hg := (isTree_iff_connected_and_card.mp hG).2
  have hh := (isTree_iff_connected_and_card.mp hH).2
  rw [he, hc, Nat.card_sum]
  omega

/-- Only the pair of roots imposes a condition between the two independent
sets. -/
private theorem independent_disjSum {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {r : V} {s : W} {A : Finset V} {B : Finset W} :
    Independent (bridge G H r s) (A.disjSum B) ↔
      Independent G A ∧ Independent H B ∧ ¬ (r ∈ A ∧ s ∈ B) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro u hu v hv hadj
      apply h (.inl u) (by simpa) (.inl v) (by simpa)
      exact Or.inl (sum_adj_inl.mpr hadj)
    · intro u hu v hv hadj
      apply h (.inr u) (by simpa) (.inr v) (by simpa)
      exact Or.inl (sum_adj_inr.mpr hadj)
    · rintro ⟨hr, hs⟩
      apply h (.inl r) (by simpa) (.inr s) (by simpa)
      exact Or.inr (by simp [SimpleGraph.edge_adj])
  · rintro ⟨hA, hB, h⟩ (u | u) hu (v | v) hv <;>
      simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hu hv <;>
      simp [bridge, SimpleGraph.edge_adj] <;> aesop

private theorem independent_bridge {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {r : V} {s : W} (S : Finset (V ⊕ W)) :
    Independent (bridge G H r s) S ↔
      Independent G S.toLeft ∧ Independent H S.toRight ∧
        ¬ (Sum.inl r ∈ S ∧ Sum.inr s ∈ S) := by
  simpa only [Finset.toLeft_disjSum_toRight, Finset.mem_toLeft, Finset.mem_toRight]
    using (independent_disjSum (G := G) (H := H) (r := r) (s := s)
      (A := S.toLeft) (B := S.toRight))

private def outBridgeEquiv {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (s : W) : Out (bridge G H r s) (Sum.inl r) ≃ Out G r × Indep H where
  toFun S :=
    let h := (independent_bridge S.val).mp S.prop.1
    (⟨S.val.toLeft, h.1, by simpa using S.prop.2⟩, ⟨S.val.toRight, h.2.1⟩)
  invFun A := ⟨A.1.val.disjSum A.2.val,
    independent_disjSum.mpr ⟨A.1.prop.1, A.2.prop, fun h => A.1.prop.2 h.1⟩,
    by simpa using A.1.prop.2⟩
  left_inv S := Subtype.ext (Finset.toLeft_disjSum_toRight)
  right_inv A := Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))

private def inBridgeEquiv {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (s : W) : In (bridge G H r s) (Sum.inl r) ≃ In G r × Out H s where
  toFun S :=
    let h := (independent_bridge S.val).mp S.prop.1
    (⟨S.val.toLeft, h.1, by simpa using S.prop.2⟩,
      ⟨S.val.toRight, h.2.1, fun hs => h.2.2 ⟨S.prop.2, by simpa using hs⟩⟩)
  invFun A := ⟨A.1.val.disjSum A.2.val,
    independent_disjSum.mpr ⟨A.1.prop.1, A.2.prop.1, fun h => A.2.prop.2 h.2⟩,
    by simpa using A.1.prop.2⟩
  left_inv S := Subtype.ext (Finset.toLeft_disjSum_toRight)
  right_inv A := Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))

private theorem card_indep {V : Type} [Finite V] (G : SimpleGraph V) (r : V) :
    Nat.card (Indep G) = Nat.card (Out G r) + Nat.card (In G r) :=
  OMA.R_arxiv_2311_15334_R1.card_independent_sets G r

private theorem card_out_bridge {V W : Type} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (s : W) :
    Nat.card (Out (bridge G H r s) (.inl r)) =
      Nat.card (Out G r) * (Nat.card (Out H s) + Nat.card (In H s)) := by
  rw [Nat.card_congr (outBridgeEquiv G H r s), Nat.card_prod, card_indep H s]

private theorem card_in_bridge {V W : Type} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (s : W) :
    Nat.card (In (bridge G H r s) (.inl r)) = Nat.card (In G r) * Nat.card (Out H s) := by
  rw [Nat.card_congr (inBridgeEquiv G H r s), Nat.card_prod]

private theorem mem_iso_finset {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Finset V) (v : V) :
    e v ∈ e.toEquiv.finsetCongr S ↔ v ∈ S := by
  simp [Equiv.finsetCongr]
  exact (congrArg (fun x : V => x ∈ S) (e.toEquiv.symm_apply_apply v)).to_iff

private theorem independent_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Finset V) :
    Independent G S ↔ Independent H (e.toEquiv.finsetCongr S) := by
  constructor
  · intro h u hu v hv
    obtain ⟨x, rfl⟩ := e.toEquiv.surjective u
    obtain ⟨y, rfl⟩ := e.toEquiv.surjective v
    exact fun hadj => h x ((mem_iso_finset e S x).mp hu) y ((mem_iso_finset e S y).mp hv)
      (e.map_adj_iff.mp hadj)
  · intro h u hu v hv hadj
    exact h (e u) ((mem_iso_finset e S u).mpr hu) (e v) ((mem_iso_finset e S v).mpr hv)
      (e.map_adj_iff.mpr hadj)

private theorem card_out_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : V) : Nat.card (Out G r) = Nat.card (Out H (e r)) :=
  Nat.card_congr (e.toEquiv.finsetCongr.subtypeEquiv fun S =>
    and_congr (independent_iso e S) (not_congr (mem_iso_finset e S r).symm))

private theorem card_in_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : V) : Nat.card (In G r) = Nat.card (In H (e r)) :=
  Nat.card_congr (e.toEquiv.finsetCongr.subtypeEquiv fun S =>
    and_congr (independent_iso e S) (mem_iso_finset e S r).symm)

private theorem one_tree : (⊥ : SimpleGraph (Fin 1)).IsTree := by
  refine ⟨⟨?_⟩, ?_⟩
  · intro u v
    rw [Subsingleton.elim u v]
  · simp

private theorem card_out_one : Nat.card (Out (⊥ : SimpleGraph (Fin 1)) 0) = 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  refine ⟨⟨∅, by simp [Independent]⟩, fun S => Subtype.ext ?_⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u
  simpa only [Subsingleton.elim u 0] using S.prop.2

private theorem card_in_one : Nat.card (In (⊥ : SimpleGraph (Fin 1)) 0) = 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  refine ⟨⟨{0}, by simp [Independent]⟩, fun S => Subtype.ext ?_⟩
  ext u
  rw [Subsingleton.elim u 0]
  simp [S.prop.2]

end OMA.LinekRealization

open OMA.LinekRealization in
theorem OMA.solution : OMA.R_arxiv_2311_15334_R1.H1 := by
  intro a b hab
  induction hab with
  | singleton =>
    exact ⟨1, ⊥, 0, OMA.LinekRealization.one_tree,
      OMA.LinekRealization.card_out_one, OMA.LinekRealization.card_in_one⟩
  | @join a b c d _ _ ihG ihH =>
    obtain ⟨n, G, r, hG, ha, hb⟩ := ihG
    obtain ⟨m, H, s, hH, hc, hd⟩ := ihH
    let J := OMA.LinekRealization.bridge G H r s
    let e := SimpleGraph.Iso.map finSumFinEquiv J
    refine ⟨n + m, J.map finSumFinEquiv, e (.inl r), e.isTree_iff.mp ?_, ?_, ?_⟩
    · exact OMA.LinekRealization.bridge_isTree G H r s hG hH
    · change Nat.card (Out _ (e (.inl r))) = _
      change Nat.card (Out G r) = a at ha
      change Nat.card (Out H s) = c at hc
      change Nat.card (In H s) = d at hd
      rw [← card_out_iso e (.inl r)]
      dsimp only [J]
      rw [card_out_bridge, ha, hc, hd]
    · change Nat.card (In _ (e (.inl r))) = _
      change Nat.card (In G r) = b at hb
      change Nat.card (Out H s) = c at hc
      rw [← card_in_iso e (.inl r)]
      dsimp only [J]
      rw [card_in_bridge, hb, hc]
