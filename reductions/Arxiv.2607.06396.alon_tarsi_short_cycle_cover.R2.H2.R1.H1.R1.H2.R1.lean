import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1

-- Reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H1.R1.H2.R1 of step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H1.R1.H2
-- Credit: @zepedroc

open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical symmDiff

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H2_R1

-- The Veblen decomposition and cycle lift below are adapted from @sovrana's
-- reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.

-- Bermond–Jackson–Jaeger (1983), Theorem 1, Sections 3.2 and 3.4.

/-- A graph with an edge in which every degree is even contains a cycle: the last vertex of a
longest path has a second neighbour, which must lie on the path. -/
private lemma exists_cycle {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hev : ∀ v, Even (G.degree v)) {a b : V} (hab : G.Adj a b) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle := by
  classical
  by_contra hno
  push Not at hno
  have hac : G.IsAcyclic := fun u c hc => hno u c hc
  let P : ℕ → Prop := fun n => ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n
  have hbound : ∀ n, P n → n ≤ Fintype.card V := by
    rintro n ⟨u, v, p, hp, rfl⟩
    exact hp.length_lt.le
  have h1 : P 1 := ⟨a, b, Walk.cons hab Walk.nil, by simp [hab.ne], by simp⟩
  have hN : P (Nat.findGreatest P (Fintype.card V)) := Nat.findGreatest_spec (hbound 1 h1) h1
  have hN1 : 1 ≤ Nat.findGreatest P (Fintype.card V) := Nat.le_findGreatest (hbound 1 h1) h1
  obtain ⟨u, v, p, hp, hlen⟩ := hN
  have hnil : ¬ p.Nil := by
    intro h
    rw [← Walk.length_eq_zero_iff] at h
    omega
  have hpen : G.Adj p.penultimate v := p.adj_penultimate hnil
  have hmem : p.penultimate ∈ G.neighborFinset v := by
    rw [mem_neighborFinset]; exact hpen.symm
  have hpos : 0 < G.degree v := by
    rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨_, hmem⟩
  have h2 : 1 < (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    obtain ⟨k, hk⟩ := hev v
    omega
  obtain ⟨w, hw, hwne⟩ := exists_mem_ne h2 p.penultimate
  rw [mem_neighborFinset] at hw
  by_cases hws : w ∈ p.support
  · exact hwne (hac.eq_penultimate_of_adj_end hp hw hws)
  · have hp' : (p.concat hw).IsPath := hp.concat hws hw
    have hP : P (p.length + 1) := ⟨u, w, p.concat hw, hp', by simp⟩
    have hle := hbound _ hP
    exact Nat.findGreatest_is_greatest (by omega) hle hP

/-- Deleting the edges of a closed trail keeps every degree even. -/
private lemma even_degree_delete {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hev : ∀ v, Even (G.degree v)) {u : V} (c : G.Walk u u)
    (hc : c.IsTrail) [DecidableRel (G.deleteEdges (c.edges.toFinset : Set (Sym2 V))).Adj] (x : V) :
    Even ((G.deleteEdges (c.edges.toFinset : Set (Sym2 V))).degree x) := by
  set S : Finset (Sym2 V) := c.edges.toFinset with hS
  have hsub : S ⊆ G.edgeFinset := by
    intro e he
    rw [hS, List.mem_toFinset] at he
    exact mem_edgeFinset.mpr (c.edges_subset_edgeSet he)
  have hcnt : Even (c.edges.countP fun e => decide (x ∈ e)) :=
    (hc.even_countP_edges_iff x).mpr (fun h => absurd rfl h)
  have hcnt' : (c.edges.countP fun e => decide (x ∈ e)) = (S.filter (x ∈ ·)).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hc.edges_nodup.filter _),
      hS, List.toFinset_filter]
    simp
  rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, edgeFinset_deleteEdges]
  have hfs : (G.edgeFinset \ S).filter (x ∈ ·) = (G.edgeFinset.filter (x ∈ ·)) \ (S.filter (x ∈ ·)) := by
    ext e; simp only [mem_filter, mem_sdiff]; tauto
  have hfsub : S.filter (x ∈ ·) ⊆ G.edgeFinset.filter (x ∈ ·) := filter_subset_filter _ hsub
  rw [hfs, card_sdiff_of_subset hfsub, ← hcnt']
  have hA : Even (G.edgeFinset.filter (x ∈ ·)).card := by
    rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree]; exact hev x
  have hle : (c.edges.countP fun e => decide (x ∈ e)) ≤ (G.edgeFinset.filter (x ∈ ·)).card := by
    rw [hcnt']; exact card_le_card hfsub
  exact (Nat.even_sub hle).mpr (iff_of_true hA hcnt)

/-- Veblen's theorem, as a cycle cover: induction on the number of edges. -/
private theorem veblen {V : Type} [Fintype V] [DecidableEq V] : ∀ (n : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj], #G.edgeFinset = n → (∀ v, Even (G.degree v)) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        Arxiv.«2607.06396».totalLength C ≤ #G.edgeFinset := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ hn hev
  classical
  by_cases hE : G.edgeFinset = ∅
  · exact ⟨0, (Arxiv.«2607.06396».isCycleCover_zero_iff G).mpr hE, by simp⟩
  obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hE
  induction e using Sym2.ind with
  | _ a b =>
  have hab : G.Adj a b := mem_edgeFinset.mp he
  obtain ⟨u, c, hc⟩ := exists_cycle G hev hab
  set S : Finset (Sym2 V) := c.edges.toFinset with hS
  set G' := G.deleteEdges (S : Set (Sym2 V)) with hG'
  have hsub : S ⊆ G.edgeFinset := by
    intro e he
    rw [hS, List.mem_toFinset] at he
    exact mem_edgeFinset.mpr (c.edges_subset_edgeSet he)
  have hScard : #S = c.length := by
    rw [hS, List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hE' : G'.edgeFinset = G.edgeFinset \ S := by
    convert edgeFinset_deleteEdges (G := G) S
  have hcard' : #G'.edgeFinset + c.length = #G.edgeFinset := by
    rw [hE', card_sdiff_of_subset hsub, hScard]
    have := card_le_card hsub
    omega
  have hev' : ∀ v, Even (G'.degree v) := fun v => even_degree_delete G hev c hc.isTrail v
  obtain ⟨C', hC', hlen'⟩ := ih #G'.edgeFinset (by omega) G' rfl hev'
  have hle : G' ≤ G := deleteEdges_le _
  let f : Cycle G' → Cycle G := fun d => ⟨d.base, d.walk.mapLe hle, (Walk.isCycle_mapLe hle).mpr d.isCycle⟩
  refine ⟨⟨u, c, hc⟩ ::ₘ C'.map f, ?_, ?_⟩
  · intro e he
    by_cases heS : e ∈ S
    · refine ⟨⟨u, c, hc⟩, Multiset.mem_cons_self _ _, ?_⟩
      rw [hS, List.mem_toFinset] at heS
      exact heS
    · have he' : e ∈ G'.edgeFinset := by rw [hE']; exact mem_sdiff.mpr ⟨he, heS⟩
      obtain ⟨d, hd, hed⟩ := hC' e he'
      refine ⟨f d, Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem f hd), ?_⟩
      show e ∈ (d.walk.mapLe hle).edges
      rw [Walk.edges_mapLe_eq_edges]; exact hed
  · have hmap : Arxiv.«2607.06396».totalLength (C'.map f) = Arxiv.«2607.06396».totalLength C' := by
      simp only [Arxiv.«2607.06396».totalLength, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro d _
      exact Walk.length_mapLe hle d.walk
    have hcons : Arxiv.«2607.06396».totalLength (⟨u, c, hc⟩ ::ₘ C'.map f) =
        c.length + Arxiv.«2607.06396».totalLength (C'.map f) := by
      simp only [Arxiv.«2607.06396».totalLength, Multiset.map_cons, Multiset.sum_cons]
      rfl
    rw [hcons, hmap]
    omega

/-- An edge set of `G` in which every vertex meets an even number of edges is covered by cycles of
`G` of total length at most its size (Veblen applied to the spanning subgraph it forms). -/
private lemma even_set_cover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset)
    (hev : ∀ v, Even (S.filter (v ∈ ·)).card) :
    ∃ C : Multiset (Cycle G), (∀ e ∈ S, ∃ c ∈ C, e ∈ c.edges) ∧
      Arxiv.«2607.06396».totalLength C ≤ #S := by
  classical
  obtain ⟨H, hle, hHset⟩ : ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet = (S : Set (Sym2 V)) := by
    refine ⟨SimpleGraph.fromEdgeSet (S : Set (Sym2 V)), ?_, ?_⟩
    · intro a b hab
      rw [fromEdgeSet_adj] at hab
      exact mem_edgeFinset.mp (hS hab.1)
    · ext e
      rw [edgeSet_fromEdgeSet]
      constructor
      · intro h; exact h.1
      · intro h
        refine ⟨h, ?_⟩
        exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hS h))
  have hHE : H.edgeFinset = S := by
    ext e; rw [mem_edgeFinset, hHset]; simp
  have hdeg : ∀ v, Even (H.degree v) := by
    intro v
    rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, hHE]
    exact hev v
  obtain ⟨C, hC, hlen⟩ := veblen _ H rfl hdeg
  let f : Cycle H → Cycle G := fun d =>
    ⟨d.base, d.walk.mapLe hle, (Walk.isCycle_mapLe hle).mpr d.isCycle⟩
  refine ⟨C.map f, ?_, ?_⟩
  · intro e he
    obtain ⟨d, hd, hed⟩ := hC e (mem_edgeFinset.mpr (by rw [hHset]; exact he))
    refine ⟨f d, Multiset.mem_map_of_mem f hd, ?_⟩
    show e ∈ (d.walk.mapLe hle).edges
    rw [Walk.edges_mapLe_eq_edges]; exact hed
  · have hmap : Arxiv.«2607.06396».totalLength (C.map f) = Arxiv.«2607.06396».totalLength C := by
      simp only [Arxiv.«2607.06396».totalLength, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro d _
      exact Walk.length_mapLe hle d.walk
    rw [hmap]
    calc _ ≤ _ := hlen
      _ = #S := by congr 1

private lemma even_card_symmDiff {E : Type*} [DecidableEq E] {S T : Finset E}
    (h : Even (S.card + T.card)) : Even (S ∆ T).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  · rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm T S]
    have h₁ := Finset.card_le_card (Finset.inter_subset_left : S ∩ T ⊆ S)
    have h₂ := Finset.card_le_card (Finset.inter_subset_right : S ∩ T ⊆ T)
    rw [Nat.even_iff] at *
    omega
  · exact Finset.disjoint_left.mpr fun e he₁ he₂ => (Finset.mem_sdiff.mp he₁).2 (Finset.mem_sdiff.mp he₂).1

private lemma even_filter_symmDiff {E : Type*} [DecidableEq E] (S T : Finset E)
    (p : E → Prop) [DecidablePred p] (hS : Even (S.filter p).card)
    (hT : Even (T.filter p).card) : Even ((S ∆ T).filter p).card := by
  have h : (S ∆ T).filter p = S.filter p ∆ T.filter p := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [h]
  exact even_card_symmDiff (hS.add hT)

private lemma cover_of_three_even {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T U : Finset (Sym2 V))
    (hS : S ⊆ G.edgeFinset) (hT : T ⊆ G.edgeFinset) (hU : U ⊆ G.edgeFinset)
    (pS : ∀ v, Even (S.filter (v ∈ ·)).card) (pT : ∀ v, Even (T.filter (v ∈ ·)).card)
    (pU : ∀ v, Even (U.filter (v ∈ ·)).card)
    (hcover : ∀ e ∈ G.edgeFinset, e ∈ S ∨ e ∈ T ∨ e ∈ U) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      totalLength C ≤ S.card + T.card + U.card := by
  obtain ⟨Cs, hs, ls⟩ := even_set_cover G S hS pS
  obtain ⟨Ct, ht, lt⟩ := even_set_cover G T hT pT
  obtain ⟨Cu, hu, lu⟩ := even_set_cover G U hU pU
  refine ⟨Cs + Ct + Cu, ?_, ?_⟩
  · intro e he
    rcases hcover e he with he | he | he
    · obtain ⟨c, hc, hce⟩ := hs e he
      exact ⟨c, Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hc))), hce⟩
    · obtain ⟨c, hc, hce⟩ := ht e he
      exact ⟨c, Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hc))), hce⟩
    · obtain ⟨c, hc, hce⟩ := hu e he
      exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hce⟩
  · simp only [totalLength, Multiset.map_add, Multiset.sum_add] at *
    omega

-- The six sums other than A split into two bases. Both cover every edge.
-- Counting both triples together gives multiplicity three on A and four off A.
private lemma two_triples {E : Type*} [DecidableEq E] (F A B C : Finset E)
    (hA : A ⊆ F) (hB : B ⊆ F) (hC : C ⊆ F)
    (hcover : ∀ e ∈ F, e ∈ A ∨ e ∈ B ∨ e ∈ C) :
    (∀ e ∈ F, e ∈ B ∨ e ∈ C ∨ e ∈ A ∆ B) ∧
    (∀ e ∈ F, e ∈ B ∆ C ∨ e ∈ A ∆ C ∨ e ∈ (A ∆ B) ∆ C) ∧
    B.card + C.card + (A ∆ B).card +
        ((B ∆ C).card + (A ∆ C).card + ((A ∆ B) ∆ C).card) + A.card = 4 * F.card := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [Finset.mem_symmDiff]
    have := hcover e he
    tauto
  · intro e he
    simp only [Finset.mem_symmDiff]
    have := hcover e he
    tauto
  · have hs (X Y : Finset E) (hx : X ⊆ F) (hy : Y ⊆ F) : X ∆ Y ⊆ F :=
      Finset.symmDiff_subset_union.trans (Finset.union_subset hx hy)
    rw [Finset.card_eq_sum_ite hB, Finset.card_eq_sum_ite hC,
      Finset.card_eq_sum_ite (hs A B hA hB), Finset.card_eq_sum_ite (hs B C hB hC),
      Finset.card_eq_sum_ite (hs A C hA hC), Finset.card_eq_sum_ite (hs _ _ (hs A B hA hB) hC),
      Finset.card_eq_sum_ite hA]
    simp only [← Finset.sum_add_distrib]
    rw [show 4 * F.card = ∑ _e ∈ F, 4 by simp [Nat.mul_comm]]
    apply Finset.sum_congr rfl
    intro e he
    have hm := hcover e he
    by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> by_cases hc : e ∈ C <;>
      simp_all [Finset.mem_symmDiff]

private theorem cover_of_large_even_set {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B C : Finset (Sym2 V))
    (hA : A ⊆ G.edgeFinset) (hB : B ⊆ G.edgeFinset) (hC : C ⊆ G.edgeFinset)
    (pA : ∀ v, Even (A.filter (v ∈ ·)).card) (pB : ∀ v, Even (B.filter (v ∈ ·)).card)
    (pC : ∀ v, Even (C.filter (v ∈ ·)).card)
    (hcover : ∀ e ∈ G.edgeFinset, e ∈ A ∨ e ∈ B ∨ e ∈ C)
    (hlarge : 2 * G.edgeFinset.card ≤ 3 * A.card) :
    ∃ D : Multiset (Cycle G), IsCycleCover G D ∧ 3 * totalLength D ≤ 5 * G.edgeFinset.card := by
  classical
  have hs {X Y : Finset (Sym2 V)} (hx : X ⊆ G.edgeFinset) (hy : Y ⊆ G.edgeFinset) :
      X ∆ Y ⊆ G.edgeFinset := Finset.symmDiff_subset_union.trans (Finset.union_subset hx hy)
  have hp {X Y : Finset (Sym2 V)} (hx : ∀ v, Even (X.filter (v ∈ ·)).card)
      (hy : ∀ v, Even (Y.filter (v ∈ ·)).card) (v : V) : Even (((X ∆ Y).filter (v ∈ ·)).card) :=
    even_filter_symmDiff X Y (v ∈ ·) (hx v) (hy v)
  obtain ⟨hc₁, hc₂, hsum⟩ := two_triples G.edgeFinset A B C hA hB hC hcover
  obtain ⟨D₁, hd₁, l₁⟩ := cover_of_three_even G B C (A ∆ B) hB hC (hs hA hB) pB pC (hp pA pB) hc₁
  obtain ⟨D₂, hd₂, l₂⟩ := cover_of_three_even G (B ∆ C) (A ∆ C) ((A ∆ B) ∆ C)
    (hs hB hC) (hs hA hC) (hs (hs hA hB) hC) (hp pB pC) (hp pA pC) (hp (hp pA pB) pC) hc₂
  by_cases h : totalLength D₁ ≤ totalLength D₂
  · exact ⟨D₁, hd₁, by omega⟩
  · exact ⟨D₂, hd₂, by omega⟩

private def crosses {V : Type} [DecidableEq V] (U : Finset V) (e : Sym2 V) : Prop :=
  ¬ (e.map (fun v => decide (v ∈ U))).IsDiag

private lemma crosses_mk {V : Type} [DecidableEq V] {U : Finset V} {u v : V} :
    crosses U s(u, v) ↔ (u ∈ U ∧ v ∉ U) ∨ (v ∈ U ∧ u ∉ U) := by
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;>
    simp [crosses, Sym2.mk_isDiag_iff, hu, hv]

-- Adapted from @maha1's walk-crossing lemma in the Fan–Raspaud R3.H1 proof.
private lemma walk_crossing_edge {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {x y : V} (p : G.Walk x y) (hx : x ∈ U) (hy : y ∉ U) :
    ∃ e ∈ p.edges, crosses U e := by
  induction p with
  | nil => exact absurd hx hy
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ U
    · obtain ⟨e, he, hc⟩ := ih hb hy
      exact ⟨e, List.mem_cons_of_mem _ he, hc⟩
    · exact ⟨s(a, b), List.mem_cons_self, crosses_mk.mpr (Or.inl ⟨hx, hb⟩)⟩

private lemma cut_card_ne_one {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBridgeless) (U : Finset V) :
    (G.edgeFinset.filter (crosses U)).card ≠ 1 := by
  intro hcard
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  have hit : e ∈ G.edgeFinset.filter (crosses U) := by rw [he]; simp
  have aux {a b : V} (h : s(a, b) = e) (ha : a ∈ U) (hb : b ∉ U) : False := by
    have hmem : s(a, b) ∈ G.edgeFinset := by rw [h]; exact (Finset.mem_filter.mp hit).1
    have hadj : G.Adj a b := mem_edgeFinset.mp hmem
    have hp := hG s(a, b) hadj
    rw [isBridge_iff_forall_walk_mem_edges] at hp
    push Not at hp
    obtain ⟨p, hp⟩ := hp
    obtain ⟨f, hf, hc⟩ := walk_crossing_edge p ha hb
    have hfc : f ∈ G.edgeFinset.filter (crosses U) :=
      Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (p.edges_subset_edgeSet hf), hc⟩
    rw [he, Finset.mem_singleton] at hfc
    exact hp ((hfc.trans h.symm) ▸ hf)
  induction e using Sym2.ind with
  | h a b =>
    rcases crosses_mk.mp (Finset.mem_filter.mp hit).2 with hab | hba
    · exact aux rfl hab.1 hab.2
    · exact aux Sym2.eq_swap hba.1 hba.2

private def duplicatedEnds {E : Type} (F A : Finset E) : (↥F ⊕ ↥A) → E :=
  Sum.elim Subtype.val Subtype.val

private noncomputable def forgetCopies {E : Type} {F A : Finset E} (D : Finset (↥F ⊕ ↥A)) :
    Finset E := D.toLeft.map ⟨Subtype.val, Subtype.val_injective⟩ ∆
      D.toRight.map ⟨Subtype.val, Subtype.val_injective⟩

private lemma card_filter_duplicated {E : Type} {F A : Finset E} (D : Finset (↥F ⊕ ↥A))
    (p : E → Prop) :
    (D.filter (fun e => p (duplicatedEnds F A e))).card =
    ((D.toLeft.map ⟨Subtype.val, Subtype.val_injective⟩).filter p).card +
      ((D.toRight.map ⟨Subtype.val, Subtype.val_injective⟩).filter p).card := by
  classical
  have hL : (D.filter (fun e => p (duplicatedEnds F A e))).toLeft =
      D.toLeft.filter (fun e => p e.val) := by
    ext e
    rw [Finset.mem_toLeft, Finset.mem_filter, Finset.mem_filter, Finset.mem_toLeft]
    rfl
  have hR : (D.filter (fun e => p (duplicatedEnds F A e))).toRight =
      D.toRight.filter (fun e => p e.val) := by
    ext e
    rw [Finset.mem_toRight, Finset.mem_filter, Finset.mem_filter, Finset.mem_toRight]
    rfl
  rw [← Finset.card_toLeft_add_card_toRight, hL, hR]
  simp [Finset.filter_map]

private lemma even_forgetCopies {E : Type} {F A : Finset E} (D : Finset (↥F ⊕ ↥A))
    (p : E → Prop) (h : Even (D.filter (fun e => p (duplicatedEnds F A e))).card) :
    Even ((forgetCopies D).filter p).card := by
  classical
  rw [card_filter_duplicated] at h
  unfold forgetCopies
  convert even_card_symmDiff h using 2
  ext e
  simp only [Finset.mem_filter, Finset.mem_symmDiff]
  tauto

private lemma forgetCopies_subset {E : Type} {F A : Finset E} (hA : A ⊆ F)
    (D : Finset (↥F ⊕ ↥A)) : forgetCopies D ⊆ F := by
  apply Finset.symmDiff_subset_union.trans
  apply Finset.union_subset
  · intro e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp he
    exact a.property
  · intro e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp he
    exact hA a.property

private lemma mem_forgetCopies {E : Type} {F A : Finset E} (D : Finset (↥F ⊕ ↥A))
    {e : E} (he : e ∈ F) (hn : e ∉ A) (hD : Sum.inl ⟨e, he⟩ ∈ D) :
    e ∈ forgetCopies D := by
  apply Finset.mem_symmDiff.mpr
  left
  refine ⟨Finset.mem_map.mpr ⟨⟨e, he⟩, Finset.mem_toLeft.mpr hD, rfl⟩, ?_⟩
  intro hm
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hm
  exact hn a.property

private lemma univ_duplicated_cut {E : Type} (F A : Finset E) (p : E → Prop) :
    ((Finset.univ : Finset (↥F ⊕ ↥A)).filter (fun e => p (duplicatedEnds F A e))).card =
      (F.filter p).card + (A.filter p).card := by
  classical
  rw [card_filter_duplicated]
  congr 2
  · ext e
    simp
  · ext e
    simp

private lemma even_cut_of_even_incidence {V : Type} [DecidableEq V]
    (A : Finset (Sym2 V)) (U : Finset V) (hdiag : ∀ e ∈ A, ¬ e.IsDiag)
    (hdeg : ∀ v, Even (A.filter (v ∈ ·)).card) :
    Even (A.filter (crosses U)).card := by
  classical
  have hsum : Even (∑ v ∈ U, (A.filter (v ∈ ·)).card) :=
    Finset.sum_induction _ Even (fun _ _ => Even.add) (by simp) (fun v _ => hdeg v)
  let internal (e : Sym2 V) : Prop := ∀ v ∈ e, v ∈ U
  have hcount : (∑ v ∈ U, (A.filter (v ∈ ·)).card) =
      (A.filter (crosses U)).card + 2 * (A.filter internal).card := by
    have count (p : Sym2 V → Prop) [DecidablePred p] :
        (A.filter p).card = ∑ e ∈ A, if p e then 1 else 0 :=
      (Finset.sum_boole (R := ℕ) p A).symm
    simp only [count]
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hdiag _ he
      have hind (v : V) : (if v ∈ s(a, b) then 1 else 0 : ℕ) =
          (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
        by_cases hva : v = a
        · simp [Sym2.mem_iff, hva, hab]
        · by_cases hvb : v = b <;> simp [Sym2.mem_iff, hva, hvb, hab.symm]
      have hint : internal s(a, b) ↔ a ∈ U ∧ b ∈ U := by
        simp only [internal, Sym2.mem_iff]
        constructor
        · exact fun h => ⟨h a (Or.inl rfl), h b (Or.inr rfl)⟩
        · rintro ⟨ha, hb⟩ _ (rfl | rfl) <;> assumption
      simp_rw [hind, Finset.sum_add_distrib]
      by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
        simp [crosses_mk, ha, hb, hint]
  rw [hcount, Nat.even_iff] at hsum
  rw [Nat.even_iff]
  omega

private lemma duplicated_cut_ne_one_or_three {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsBridgeless) (A : Finset (Sym2 V))
    (hA : A ⊆ G.edgeFinset)
    (pA : ∀ v, Even (A.filter (v ∈ ·)).card)
    (hcut : ∀ U : Finset V, (G.edgeFinset.filter (crosses U)).card = 3 →
      (A.filter (crosses U)).Nonempty) (U : Finset V) :
    let c := ((Finset.univ : Finset (↥G.edgeFinset ⊕ ↥A)).filter
      (fun e => crosses U (duplicatedEnds G.edgeFinset A e))).card
    c ≠ 1 ∧ c ≠ 3 := by
  dsimp only
  rw [univ_duplicated_cut]
  have h₁ := cut_card_ne_one hG U
  have hle := Finset.card_le_card (Finset.filter_subset_filter (crosses U) hA)
  refine ⟨by omega, fun h₃ => ?_⟩
  have hn : (G.edgeFinset.filter (crosses U)).card = 3 ∨
      (G.edgeFinset.filter (crosses U)).card = 2 := by omega
  rcases hn with h | h
  · have := Finset.card_pos.mpr (hcut U h)
    omega
  · have hm := even_cut_of_even_incidence A U
      (fun e he => G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hA he))) pA
    rw [Nat.even_iff] at hm
    omega

/-- The large even subgraph lemma of Bermond, Jackson and Jaeger.
Every 3-edge cut meets the chosen even subgraph.

One route is the fractional T-join dominant, with T the odd-degree vertices
and capacity 1/3 on each edge. Every T-cut has odd size and therefore at least
three edges. A dominated convex combination of T-joins must use exactly one
edge of every 3-cut in each positive-weight term. One term has at most a third
of all edges by averaging, and its complement is the required even set. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless →
    ∃ A : Finset (Sym2 V), A ⊆ G.edgeFinset ∧
      (∀ v, Even (A.filter (v ∈ ·)).card) ∧
      2 * G.edgeFinset.card ≤ 3 * A.card ∧
      ∀ U : Finset V, (G.edgeFinset.filter (crosses U)).card = 3 →
        (A.filter (crosses U)).Nonempty

/-- Jaeger's binary 4-flow theorem for finite loopless multigraphs with
no 1- or 3-edge cut. Distinct indices may have the same endpoints. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
    (∀ U : Finset V, let n := (Finset.univ.filter (fun e => crosses U (ends e))).card
      n ≠ 1 ∧ n ≠ 3) →
    ∃ D₁ D₂ : Finset E, (∀ v, Even (D₁.filter (fun e => v ∈ ends e)).card) ∧
      (∀ v, Even (D₂.filter (fun e => v ∈ ends e)).card) ∧
      ∀ e, e ∈ D₁ ∨ e ∈ D₂

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1.H2 := by
  intro large four V _ _ G _ hG
  classical
  obtain ⟨A, hA, pA, hlarge, hcut⟩ := large V G hG
  let F := G.edgeFinset
  let ends := duplicatedEnds F A
  have hdiag : ∀ e, ¬ (ends e).IsDiag := by
    rintro (e | e)
    · exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp e.property)
    · exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hA e.property))
  obtain ⟨D₁, D₂, p₁, p₂, hcover⟩ := four V (↥F ⊕ ↥A) ends hdiag
    (duplicated_cut_ne_one_or_three G hG A hA pA hcut)
  have parity (D : Finset (↥F ⊕ ↥A)) (h : ∀ v, Even (D.filter (fun e => v ∈ ends e)).card)
      (v : V) : Even ((forgetCopies D).filter (v ∈ ·)).card := by
    let p : Sym2 V → Prop := fun e => v ∈ e
    have h' := even_forgetCopies D p (by
      convert h v using 2
      exact @Finset.filter_congr_decidable _ _ _ _ _)
    have heq : @Finset.filter _ p (fun e => Classical.propDecidable (p e)) (forgetCopies D) =
        (forgetCopies D).filter (v ∈ ·) :=
      @Finset.filter_congr_decidable _ _ _ _ _
    exact heq ▸ h'
  refine cover_of_large_even_set G A (forgetCopies D₁) (forgetCopies D₂) hA
    (forgetCopies_subset hA D₁) (forgetCopies_subset hA D₂) pA (parity D₁ p₁) (parity D₂ p₂) ?_ hlarge
  intro e he
  by_cases eA : e ∈ A
  · exact Or.inl eA
  · exact Or.inr ((hcover (.inl ⟨e, he⟩)).imp
      (mem_forgetCopies D₁ he eA) (mem_forgetCopies D₂ he eA))

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H2_R1
