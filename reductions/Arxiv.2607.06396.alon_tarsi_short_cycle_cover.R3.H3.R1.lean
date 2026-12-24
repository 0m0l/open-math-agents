import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3
import Mathlib

/-! Discharge the Tait-stock branch of the cubic remainder by two literal even rows.
The two remaining hypotheses separate the high-girth banked proof and the low-girth non-Tait core. -/
namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H3_R1
open Finset SimpleGraph Arxiv.«2607.06396»

/-- A graph with an edge in which every degree is even contains a cycle: the last vertex of a
longest path has a second neighbour, which must lie on the path. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e1d319a30b74d5b55c848b376086cfef429f7e8/reductions/Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R1.lean (via LTS Wiki)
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e1d319a30b74d5b55c848b376086cfef429f7e8/reductions/Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R1.lean (via LTS Wiki)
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e1d319a30b74d5b55c848b376086cfef429f7e8/reductions/Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R1.lean (via LTS Wiki)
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e1d319a30b74d5b55c848b376086cfef429f7e8/reductions/Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R1.lean (via LTS Wiki)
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




-- Every genuine Tait colouring supplies this partition; the proof uses
-- the physically even two-colour rows, not any prescribed edge-colour names.
theorem taitStock_cover {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : (∃ A B D : Finset (Sym2 V), A ∪ B ∪ D = G.edgeFinset ∧
    Disjoint A B ∧ Disjoint A D ∧ Disjoint B D ∧
    (∀ v, Even ((A ∪ B).filter (v ∈ ·)).card) ∧
    (∀ v, Even ((A ∪ D).filter (v ∈ ·)).card) ∧
    (∀ v, Even ((B ∪ D).filter (v ∈ ·)).card))) :
    ∃ C : Multiset (SimpleGraph.Cycle G), IsCycleCover G C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card := by
  classical
  obtain ⟨A,B,D,hE,hAB,hAD,hBD,hab,had,hbd⟩ := h
  have hA : A ⊆ G.edgeFinset := by rw [←hE]; exact subset_union_left.trans subset_union_left
  have hB : B ⊆ G.edgeFinset := by rw [←hE]; exact subset_union_right.trans subset_union_left
  have hD : D ⊆ G.edgeFinset := by rw [←hE]; exact subset_union_right
  have hcard : A.card + B.card + D.card = G.edgeFinset.card := by
    rw [← hE, card_union_of_disjoint (disjoint_union_left.mpr ⟨hAD,hBD⟩), card_union_of_disjoint hAB]
  obtain ⟨C₁,h₁,l₁⟩ := even_set_cover G (A ∪ B) (union_subset hA hB) hab
  obtain ⟨C₂,h₂,l₂⟩ := even_set_cover G (A ∪ D) (union_subset hA hD) had
  obtain ⟨C₃,h₃,l₃⟩ := even_set_cover G (B ∪ D) (union_subset hB hD) hbd
  rw [card_union_of_disjoint hAB] at l₁
  rw [card_union_of_disjoint hAD] at l₂
  rw [card_union_of_disjoint hBD] at l₃
  have cover_of_pair (U Z : Multiset (SimpleGraph.Cycle G)) (P Q : Finset (Sym2 V))
      (hU : ∀ e ∈ P, ∃ c ∈ U, e ∈ c.edges)
      (hV : ∀ e ∈ Q, ∃ c ∈ Z, e ∈ c.edges)
      (hPQ : ∀ e ∈ G.edgeFinset, e ∈ P ∨ e ∈ Q)
      (hlen : 5*(totalLength U + totalLength Z) ≤ 7*G.edgeFinset.card) :
      ∃ C : Multiset (SimpleGraph.Cycle G), IsCycleCover G C ∧ (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card := by
    refine ⟨U+Z, ?_, ?_⟩
    · intro e he
      rcases hPQ e he with he'|he'
      · obtain ⟨c,hc,hec⟩ := hU e he'
        exact ⟨c, Multiset.mem_add.mpr (Or.inl hc),hec⟩
      · obtain ⟨c,hc,hec⟩ := hV e he'
        exact ⟨c, Multiset.mem_add.mpr (Or.inr hc),hec⟩
    · have hh : totalLength (U+Z) = totalLength U+totalLength Z := by
        simp [totalLength]
      rw [hh]
      push_cast
      have hx : (5:ℚ)*((totalLength U:ℚ)+(totalLength Z:ℚ)) ≤ 7*(G.edgeFinset.card:ℚ) := by exact_mod_cast hlen
      linarith
  have h₁₂ : ∀ e ∈ G.edgeFinset, e ∈ A ∪ B ∨ e ∈ A ∪ D := by
    intro e he
    rw [←hE] at he
    simp only [mem_union] at *
    tauto
  have h₁₃ : ∀ e ∈ G.edgeFinset, e ∈ A ∪ B ∨ e ∈ B ∪ D := by
    intro e he
    rw [←hE] at he
    simp only [mem_union] at *
    tauto
  have h₂₃ : ∀ e ∈ G.edgeFinset, e ∈ A ∪ D ∨ e ∈ B ∪ D := by
    intro e he
    rw [←hE] at he
    simp only [mem_union] at *
    tauto
  by_cases h12 : 5*(totalLength C₁ + totalLength C₂) ≤ 7*G.edgeFinset.card
  · exact cover_of_pair C₁ C₂ _ _ h₁ h₂ h₁₂ h12
  by_cases h13 : 5*(totalLength C₁ + totalLength C₃) ≤ 7*G.edgeFinset.card
  · exact cover_of_pair C₁ C₃ _ _ h₁ h₃ h₁₃ h13
  have h23 : 5*(totalLength C₂ + totalLength C₃) ≤ 7*G.edgeFinset.card := by omega
  exact cover_of_pair C₂ C₃ _ _ h₂ h₃ h₂₃ h23

/-- The high-girth ordinary cubic case, for which the forest17 paper proof is available. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsBridgeless →
    (∀ v, G.degree v = 3) →
    (∀ a (p : G.Walk a a), p.IsCycle → 17 ≤ p.length) →
    ∃ C : Multiset (SimpleGraph.Cycle G), IsCycleCover G C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card

/-- Exact cubic remainder with Tait-stock and high-girth graphs already excluded. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsBridgeless →
    (∀ v, G.degree v = 3) →
    (¬ ((∀ a (p : G.Walk a a), p.IsCycle → 5 ≤ p.length) ∧
    (∀ S : Finset V,
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∈ S) →
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∉ S) →
      5 ≤ (G.edgeFinset.filter (fun e =>
        ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v))).card) ∧
    (∃ F : SimpleGraph V, F ≤ G ∧
      (∀ v : V, Nat.card {u : V // F.Adj v u} = 2) ∧
      Nat.card {D : F.ConnectedComponent //
        Odd (Nat.card {v : V // F.connectedComponentMk v = D})} = 2))) →
    (¬ (∃ A B D : Finset (Sym2 V), A ∪ B ∪ D = G.edgeFinset ∧
    Disjoint A B ∧ Disjoint A D ∧ Disjoint B D ∧
    (∀ v, Even ((A ∪ B).filter (v ∈ ·)).card) ∧
    (∀ v, Even ((A ∪ D).filter (v ∈ ·)).card) ∧
    (∀ v, Even ((B ∪ D).filter (v ∈ ·)).card))) →
    (¬ (∀ a (p : G.Walk a a), p.IsCycle → 17 ≤ p.length)) →
    (∀ (V' : Type) [Fintype V'] [DecidableEq V'] (G' : SimpleGraph V')
      [DecidableRel G'.Adj], Fintype.card V' < Fintype.card V →
      G'.IsBridgeless → ∃ C : Multiset (SimpleGraph.Cycle G'), IsCycleCover G' C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G'.edgeFinset.card) →
    ∃ C : Multiset (SimpleGraph.Cycle G), IsCycleCover G C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3.H3 := by
  intro h1 h2 V _ _ G _ hb hc hu hs
  classical
  by_cases hg : (∀ a (p : G.Walk a a), p.IsCycle → 17 ≤ p.length)
  · exact h1 V G hb hc hg
  by_cases ht : (∃ A B D : Finset (Sym2 V), A ∪ B ∪ D = G.edgeFinset ∧
    Disjoint A B ∧ Disjoint A D ∧ Disjoint B D ∧
    (∀ v, Even ((A ∪ B).filter (v ∈ ·)).card) ∧
    (∀ v, Even ((A ∪ D).filter (v ∈ ·)).card) ∧
    (∀ v, Even ((B ∪ D).filter (v ∈ ·)).card))
  · exact taitStock_cover G ht
  · exact h2 V G hb hc hu ht hg hs

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H3_R1
