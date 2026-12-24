import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2

-- Credit: @bravehon8690
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.lean
-- Veblen and even_set_cover by @sovrana. The symmetric difference argument below
-- adapts the same author's cover_of_two_even to an incomplete union.
open Finset SimpleGraph Arxiv.«2607.06396»
-- Credit: @bravehon8690
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.lean
-- Veblen and even_set_cover by @sovrana. The symmetric difference argument below
-- adapts the same author's cover_of_two_even to an incomplete union.
open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical
namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H3_R2

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsBridgeless →
    (¬ ∃ A B : SimpleGraph V,
      A ≤ G ∧ B ≤ G ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
      A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
      Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = G.edgeFinset) →
    (∃ S : Finset V, (G.edgeFinset.filter fun e => ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v)).card = 3) →
    2 * #G.edgeFinset < 5 * ((Finset.univ.filter fun v => G.degree v ≠ 0).card - 1) →
    (¬ ∃ S T F D : Finset (Sym2 V),
      S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ F ⊆ G.edgeFinset ∧ D ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ v, Even (F.filter (v ∈ ·)).card) ∧ (∀ v, Even (D.filter (v ∈ ·)).card) ∧
      ((S ∪ T) ∪ F) ∪ D = G.edgeFinset ∧
      5 * (#(D ∩ ((S ∪ T) ∪ F)) + #(F ∩ (S ∪ T)) + min #(S ∩ T) (min #(S \ T) #(T \ S))) ≤ 2 * #G.edgeFinset) →
    ((∃ W : Finset V,
      (G.edgeFinset.filter fun e => ∃ u ∈ W, ∃ v, v ∉ W ∧ e = s(u, v)).card = 3 ∧
      (∃ u ∈ W, ∃ v ∈ W, G.Adj u v) ∧ (∃ u ∉ W, ∃ v ∉ W, G.Adj u v))) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * #G.edgeFinset

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsBridgeless →
    (¬ ∃ A B : SimpleGraph V,
      A ≤ G ∧ B ≤ G ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
      A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
      Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = G.edgeFinset) →
    (∃ S : Finset V, (G.edgeFinset.filter fun e => ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v)).card = 3) →
    2 * #G.edgeFinset < 5 * ((Finset.univ.filter fun v => G.degree v ≠ 0).card - 1) →
    (¬ ∃ S T F D : Finset (Sym2 V),
      S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ F ⊆ G.edgeFinset ∧ D ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ v, Even (F.filter (v ∈ ·)).card) ∧ (∀ v, Even (D.filter (v ∈ ·)).card) ∧
      ((S ∪ T) ∪ F) ∪ D = G.edgeFinset ∧
      5 * (#(D ∩ ((S ∪ T) ∪ F)) + #(F ∩ (S ∪ T)) + min #(S ∩ T) (min #(S \ T) #(T \ S))) ≤ 2 * #G.edgeFinset) →
    (¬ (∃ W : Finset V,
      (G.edgeFinset.filter fun e => ∃ u ∈ W, ∃ v, v ∉ W ∧ e = s(u, v)).card = 3 ∧
      (∃ u ∈ W, ∃ v ∈ W, G.Adj u v) ∧ (∃ u ∉ W, ∃ v ∉ W, G.Adj u v))) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * #G.edgeFinset

/-- A graph with an edge in which every degree is even contains a cycle: the last vertex of a
longest path has a second neighbour, which must lie on the path. -/
lemma exists_cycle {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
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
lemma even_degree_delete {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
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
theorem veblen {V : Type} [Fintype V] [DecidableEq V] : ∀ (n : ℕ) (G : SimpleGraph V)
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
lemma even_set_cover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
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

/-- Repair a partial binary flow by even sets F and D. Only their overlaps
and the least frequent nonzero label have to be paid for twice. -/
theorem repair {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T F D : Finset (Sym2 V))
    (hS : S ⊆ G.edgeFinset) (hT : T ⊆ G.edgeFinset) (hF : F ⊆ G.edgeFinset) (hD : D ⊆ G.edgeFinset)
    (hSe : ∀ v, Even (S.filter (v ∈ ·)).card) (hTe : ∀ v, Even (T.filter (v ∈ ·)).card)
    (hFe : ∀ v, Even (F.filter (v ∈ ·)).card) (hDe : ∀ v, Even (D.filter (v ∈ ·)).card)
    (hu : ((S ∪ T) ∪ F) ∪ D = G.edgeFinset)
    (hb : 5 * (#(D ∩ ((S ∪ T) ∪ F)) + #(F ∩ (S ∪ T)) + min #(S ∩ T) (min #(S \ T) #(T \ S))) ≤ 2 * #G.edgeFinset) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * #G.edgeFinset := by
  classical
  set Z := (S \ T) ∪ (T \ S) with hZdef
  have hZ : Z ⊆ G.edgeFinset := by
    intro e he
    rcases mem_union.mp he with h | h
    · exact hS (mem_sdiff.mp h).1
    · exact hT (mem_sdiff.mp h).1
  have hZe : ∀ v, Even (Z.filter (v ∈ ·)).card := by
    intro v
    have h1 : (Z.filter (v ∈ ·)).card + 2 * ((S ∩ T).filter (v ∈ ·)).card =
        (S.filter (v ∈ ·)).card + (T.filter (v ∈ ·)).card := by
      have a1 : (S.filter (v ∈ ·)).card = ((S \ T).filter (v ∈ ·)).card + ((S ∩ T).filter (v ∈ ·)).card := by
        rw [← card_union_of_disjoint]
        · congr 1; ext e; simp only [mem_filter, mem_union, mem_sdiff, mem_inter]; tauto
        · rw [Finset.disjoint_left]; intro e h1 h2
          simp only [mem_filter, mem_sdiff, mem_inter] at h1 h2; tauto
      have a2 : (T.filter (v ∈ ·)).card = ((T \ S).filter (v ∈ ·)).card + ((S ∩ T).filter (v ∈ ·)).card := by
        rw [← card_union_of_disjoint]
        · congr 1; ext e; simp only [mem_filter, mem_union, mem_sdiff, mem_inter]; tauto
        · rw [Finset.disjoint_left]; intro e h1 h2
          simp only [mem_filter, mem_sdiff, mem_inter] at h1 h2; tauto
      have a3 : (Z.filter (v ∈ ·)).card = ((S \ T).filter (v ∈ ·)).card + ((T \ S).filter (v ∈ ·)).card := by
        rw [hZdef, filter_union, card_union_of_disjoint]
        rw [Finset.disjoint_left]; intro e h1 h2
        simp only [mem_filter, mem_sdiff] at h1 h2; tauto
      omega
    have hs := hSe v
    have ht := hTe v
    rcases hs with ⟨a, ha⟩
    rcases ht with ⟨b, hb⟩
    exact ⟨a + b - ((S ∩ T).filter (v ∈ ·)).card, by omega⟩
  have a := card_union_add_card_inter S T
  have b := card_sdiff_add_card_inter S T
  have c := card_sdiff_add_card_inter T S
  rw [inter_comm] at c
  have d := card_union_add_card_inter (S ∪ T) F
  rw [inter_comm (S ∪ T)] at d
  have dd := card_union_add_card_inter ((S ∪ T) ∪ F) D
  rw [hu, inter_comm ((S ∪ T) ∪ F)] at dd
  obtain ⟨W,hW,lW⟩ := even_set_cover G D hD hDe
  have z : #Z = #(S \ T) + #(T \ S) := by
    rw [hZdef, card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro e h k
    exact (mem_sdiff.mp h).2 (mem_sdiff.mp k).1
  obtain ⟨R,hR,lR⟩ := even_set_cover G F hF hFe
  have pair (X Y : Finset (Sym2 V)) (hX : X ⊆ G.edgeFinset) (hY : Y ⊆ G.edgeFinset)
      (hXe : ∀ v, Even (X.filter (v ∈ ·)).card) (hYe : ∀ v, Even (Y.filter (v ∈ ·)).card)
      (hXY : ∀ e ∈ S ∪ T, e ∈ X ∨ e ∈ Y)
      (hsz : 5 * (#X + #Y + #F + #D) ≤ 7 * #G.edgeFinset) :
      ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * #G.edgeFinset := by
    obtain ⟨C1,h1,l1⟩ := even_set_cover G X hX hXe
    obtain ⟨C2,h2,l2⟩ := even_set_cover G Y hY hYe
    refine ⟨C1 + C2 + R + W, ?_, ?_⟩
    · intro e he
      rw [← hu, mem_union, mem_union] at he
      simp only [Multiset.mem_add]
      rcases he with (h|h)|h
      · rcases hXY e h with k|k
        · obtain ⟨x,hx,he⟩ := h1 e k
          exact ⟨x,Or.inl (Or.inl (Or.inl hx)),he⟩
        · obtain ⟨x,hx,he⟩ := h2 e k
          exact ⟨x,Or.inl (Or.inl (Or.inr hx)),he⟩
      · obtain ⟨x,hx,he⟩ := hR e h
        exact ⟨x,Or.inl (Or.inr hx),he⟩
      · obtain ⟨x,hx,he⟩ := hW e h
        exact ⟨x,Or.inr hx,he⟩
    · rw [totalLength_add,totalLength_add,totalLength_add]
      omega
  by_cases c1 : 5 * (#S + #T + #F + #D) ≤ 7 * #G.edgeFinset
  · exact pair S T hS hT hSe hTe (fun _ h => mem_union.mp h) c1
  by_cases c2 : 5 * (#S + #Z + #F + #D) ≤ 7 * #G.edgeFinset
  · refine pair S Z hS hZ hSe hZe ?_ c2
    intro e h
    simp only [hZdef, mem_union, mem_sdiff] at h ⊢
    tauto
  · refine pair T Z hT hZ hTe hZe ?_ (by omega)
    intro e h
    simp only [hZdef, mem_union, mem_sdiff] at h ⊢
    tauto

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2.H3 := by
  classical
  intro h1 h2 V _ _ G _ br ind cut sparse
  by_cases h : ∃ S T F D : Finset (Sym2 V),
      S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ F ⊆ G.edgeFinset ∧ D ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ v, Even (F.filter (v ∈ ·)).card) ∧ (∀ v, Even (D.filter (v ∈ ·)).card) ∧
      ((S ∪ T) ∪ F) ∪ D = G.edgeFinset ∧
      5 * (#(D ∩ ((S ∪ T) ∪ F)) + #(F ∩ (S ∪ T)) + min #(S ∩ T) (min #(S \ T) #(T \ S))) ≤ 2 * #G.edgeFinset
  · obtain ⟨S,T,F,D,s,t,f,d,se,te,fe,de,u,b⟩ := h
    exact repair G S T F D s t f d se te fe de u b
  by_cases k : ∃ W : Finset V,
      (G.edgeFinset.filter fun e => ∃ u ∈ W, ∃ v, v ∉ W ∧ e = s(u, v)).card = 3 ∧
      (∃ u ∈ W, ∃ v ∈ W, G.Adj u v) ∧ (∃ u ∉ W, ∃ v ∉ W, G.Adj u v)
  · exact h1 V G br ind cut sparse h k
  · exact h2 V G br ind cut sparse h k

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H3_R2
