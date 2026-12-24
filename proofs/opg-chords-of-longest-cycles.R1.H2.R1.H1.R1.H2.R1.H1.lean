import OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1

-- Step opg-chords-of-longest-cycles.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction opg-chords-of-longest-cycles.R1.H2.R1.H1.R1.H2.R1
-- Credit: @drdedge

-- Disjoint sets of feet force each rim vertex to have a unique neighbour off
-- the rim. Apply the cycle-extension argument for R4.H2.R2.H1 below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6542ddc8d1c44a9bcea36ae8ae2258db60517103/proofs/opg-chords-of-longest-cycles.R4.H2.R2.H1.lean (via LTS Wiki)


-- Step opg-chords-of-longest-cycles.R4.H2.R2.H1
-- Credit: @granaria
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-chords-of-longest-cycles.R1.H1.lean (via LTS Wiki)

-- Original credits and provenance for the proof adapted below.
-- Step opg-chords-of-longest-cycles.R1.H1: hypothesis H1 of reduction opg-chords-of-longest-cycles.R1
-- Credit: @zepedroc
-- H1 := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsKConnected G 3 →     (∀ v : V, (G.neighborSet v).ncard = 3) →     ∀ (u : V) (c : G.Walk u u), IsLongestCycle c → HasChord c

/-!
# Thomassen's theorem: every longest cycle of a 3-connected cubic graph has a chord

Suppose a longest cycle `c` has no chord. Every vertex has degree three and exactly two of its
neighbours along `c`, so its third neighbour lies off the cycle. Partition the cycle vertices by
the components obtained after removing all edges internal to the cycle's vertex set.
Three-connectivity gives each class at least three vertices. An independent transversal supplies
centers for the stars in the auxiliary graph. The cycle-parity lemma gives an alternative spanning
cycle, and an overlap argument gives one that uses both kinds of edge at a center. Replacing the
added edges by paths in the attachment components gives a longer cycle, a contradiction.

The graph argument is from C. Thomassen, *Chords of Longest Cycles in Cubic Graphs*,
J. Combin. Theory Ser. B 71 (1997), 211–214, https://doi.org/10.1006/jctb.1997.1776.
The transversal theorem is the single-cycle case of Aharoni, Holzman, Howard and Sprüssel,
*Cooperative Colorings and Independent Systems of Representatives*, Theorem 5.1. It follows
from the cycle-plus-triangles theorem of Fleischner and Stiebitz; it is proved here with
augmented chains over `ZMod 2` on the independence complex of the cycle. The path-rotation
formulation of the parity lemma uses the cut-edge count as in Li and Liu, *Bound vertices of
longest paths between two vertices in cubic graphs*, Lemmas 2.2, 2.4 and 2.5,
https://arxiv.org/abs/2406.07942.

Provenance. The three parts below are my own earlier work for the sibling reduction tree of this
problem: the namespace `OMA.ChordsThomassen` is my merged reduction
opg-chords-of-longest-cycles.R2.H2.R1.H1.R1, the namespaces `OMA.ChordsCubic` and `OMA.ChordsCut`
are my merged proof of its hypothesis H2 (the parity lemma), and the namespace
`OMA.ChordsTransversal` is my own proof of its hypothesis H1 (the independent transversal),
written independently of the proof of that step merged by longvvy. They are put together here,
with the short degree count in `off_cycle_neighbor`, to settle the cubic case as stated in
reduction R1. Inside
`OMA.ChordsCubic`, the path-state and port-rotation lemmas are adapted from the merged reduction
opg-chords-of-longest-cycles.R5 (submitted by Air-crypto).
-/

-- Here only the vertices on the rim have degree three. The deletion
-- hypothesis applies to active endpoints, so unused vertices may be isolated.
namespace OMA.ChordsThomassen

open SimpleGraph Finset OMA.S_opg_chords_of_longest_cycles

/-- A partition of the vertices of a cycle into classes of size at least three has an
independent transversal. The class function is only used on the cycle's support. -/
private def TransversalStmt : Prop :=
  ∀ (V ι : Type) [DecidableEq V] [DecidableEq ι] (G : SimpleGraph V)
    (u : V) (c : G.Walk u u) (cls : V → ι), c.IsCycle →
    (∀ x ∈ c.support, 3 ≤ (c.support.toFinset.filter fun y => cls y = cls x).card) →
    ∃ A : Finset V, (∀ a ∈ A, a ∈ c.support) ∧
      (∀ x ∈ c.support, ∃! a, a ∈ A ∧ cls a = cls x) ∧
      (∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A)

/-- The spanning-cycle path-rotation lemma. If every edge of the graph is on the cycle
or touches the independent set, and every vertex outside that set adjacent to it has odd
degree, then a prescribed cycle edge starting in the set lies on a second spanning cycle. -/
private def ParityStmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (c : G.Walk a a), c.IsCycle → ∀ B : Finset V, a ∈ B →
    (∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) →
    (∀ ⦃x y : V⦄, G.Adj x y → x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset) →
    (∀ ⦃x y : V⦄, G.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y) →
    (∀ x ∉ B, (∃ y ∈ B, G.Adj x y) → Odd (G.degree x)) →
    ∃ d : G.Walk a a, d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      d.toSubgraph.Adj a c.snd ∧ d.toSubgraph ≠ c.toSubgraph

section EdgeCount

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

private theorem offSet_pair (B : Finset V) (x y : V) :
    Disjoint B s(x, y).toFinset ↔ x ∉ B ∧ y ∉ B := by
  rw [Finset.disjoint_left]
  constructor
  · intro h
    exact ⟨fun hx => h hx (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)),
      fun hy => h hy (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))⟩
  · rintro ⟨hx, hy⟩ v hv he
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp he) with rfl | rfl
    · exact hx hv
    · exact hy hv

private theorem filtered_card {α : Type} [DecidableEq α] (l : List α) (h : l.Nodup)
    (p : α → Prop) [DecidablePred p] :
    (l.toFinset.filter p).card = (l.filter p).length := by
  rw [List.filter_toFinset, List.toFinset_card_of_nodup (h.filter _)]

/-- Every visit to an independent set uses two incident edges, except at an endpoint. -/
private theorem count_edges {a b : V} (w : G.Walk a b) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) :
    (w.edges.filter (fun e => Disjoint B e.toFinset)).length + 2 * (w.support.filter (· ∈ B)).length =
      w.length + (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) := by
  induction w with
  | @nil x => by_cases h : x ∈ B <;> simp [h]
  | @cons x y z hxy p ih =>
    have hs : Disjoint B s(x, y).toFinset ↔ x ∉ B ∧ y ∉ B := offSet_pair B x y
    by_cases hx : x ∈ B
    · have hy := hi hxy hx
      simp [Walk.edges_cons, Walk.support_cons, hs, hx, hy] at ih ⊢
      omega
    · by_cases hy : y ∈ B <;>
        simp [Walk.edges_cons, Walk.support_cons, hs, hx, hy] at ih ⊢ <;> omega

private theorem count_path {a b : V} {w : G.Walk a b} (hw : w.IsPath) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) :
    ((w.edges.toFinset.filter fun e => Disjoint B e.toFinset)).card + 2 * (w.support.toFinset ∩ B).card =
      w.length + (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) := by
  have he : w.support.toFinset ∩ B = w.support.toFinset.filter (· ∈ B) := by ext; simp
  rw [filtered_card _ hw.isTrail.edges_nodup, he,
    filtered_card _ hw.support_nodup]
  exact count_edges w B hi

private theorem count_cycle {a : V} {w : G.Walk a a} (hw : w.IsCycle) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) :
    ((w.edges.toFinset.filter fun e => Disjoint B e.toFinset)).card + 2 * (w.support.toFinset ∩ B).card = w.length := by
  have he : w.support.toFinset = w.support.tail.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    rw [← w.cons_tail_support, List.mem_cons]
    exact ⟨fun h => h.elim (fun h => h ▸ w.end_mem_tail_support hw.not_nil) id, Or.inr⟩
  have he' : w.support.tail.toFinset ∩ B = w.support.tail.toFinset.filter (· ∈ B) := by
    ext
    simp
  have h := count_edges w B hi
  rw [← w.cons_tail_support] at h
  rw [filtered_card _ hw.isTrail.edges_nodup, he, he',
    filtered_card _ hw.support_nodup]
  by_cases ha : a ∈ B
  · simp only [List.filter_cons, ha, decide_true, if_pos rfl, if_true,
      List.length_cons] at h
    omega
  · simp only [List.filter_cons, ha, decide_false, Bool.false_eq_true, if_false] at h
    omega

private theorem spanning_path_keeps_edges {a b v : V} {w : G.Walk a b} {c : G.Walk v v}
    (hw : w.IsPath) (hc : c.IsCycle) (B : Finset V) (ha : a ∈ B)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B)
    (hs : w.support.toFinset = c.support.toFinset) (hl : w.length + 1 = c.length)
    (he : (w.edges.toFinset.filter fun e => Disjoint B e.toFinset) ⊆ (c.edges.toFinset.filter fun e => Disjoint B e.toFinset)) :
    b ∉ B ∧ (w.edges.toFinset.filter fun e => Disjoint B e.toFinset) = (c.edges.toFinset.filter fun e => Disjoint B e.toFinset) := by
  have hp := count_path hw B hi
  have hc' := count_cycle hc B hi
  have hle := card_le_card he
  rw [hs, if_pos ha] at hp
  have hb : b ∉ B := by
    intro hb
    rw [if_pos hb] at hp
    omega
  rw [if_neg hb] at hp
  exact ⟨hb, eq_of_subset_of_card_le he (by omega)⟩

private theorem spanning_cycle_keeps_edges {a v : V} {w : G.Walk a a} {c : G.Walk v v}
    (hw : w.IsCycle) (hc : c.IsCycle) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B)
    (hs : w.support.toFinset = c.support.toFinset) (hl : w.length = c.length)
    (he : (w.edges.toFinset.filter fun e => Disjoint B e.toFinset) ⊆ (c.edges.toFinset.filter fun e => Disjoint B e.toFinset)) : (w.edges.toFinset.filter fun e => Disjoint B e.toFinset) = (c.edges.toFinset.filter fun e => Disjoint B e.toFinset) := by
  have hp := count_cycle hw B hi
  have hc' := count_cycle hc B hi
  rw [hs, hl] at hp
  exact eq_of_subset_of_card_le he (by omega)

private theorem keptEdges_sub (B : Finset V) {a b u : V}
    (w : G.Walk a b) (c : G.Walk u u)
    (hbase : ∀ ⦃x y : V⦄, G.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y) :
    (w.edges.toFinset.filter fun e => Disjoint B e.toFinset) ⊆ (c.edges.toFinset.filter fun e => Disjoint B e.toFinset) := by
  intro e
  induction e using Sym2.ind with
  | h x y =>
    simp only [mem_filter, List.mem_toFinset, offSet_pair,
      ← Walk.adj_toSubgraph_iff_mem_edges]
    rintro ⟨hw, hx, hy⟩
    exact ⟨hbase (w.toSubgraph.adj_sub hw) hx hy, hx, hy⟩

end EdgeCount

section Attachments

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem rim_degree {G : SimpleGraph V} {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    {x : V} (hx : x ∈ c.support) [DecidableRel (c.toSubgraph.spanningCoe).Adj] : (c.toSubgraph.spanningCoe).degree x = 2 := by
  rw [← (c.toSubgraph.spanningCoe).card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact hc.ncard_neighborSet_toSubgraph_eq_two hx

private theorem rim_card {G : SimpleGraph V} {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    c.support.toFinset.card = c.length := by
  have he : c.support.tail.toFinset = c.support.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    rw [← c.cons_tail_support, List.mem_cons]
    exact ⟨Or.inr, fun h => h.elim (fun h => h ▸ c.end_mem_tail_support hc.not_nil) id⟩
  rw [← he, List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support]
  omega

private theorem attachment_degree {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : c.IsCycle) (hreg : ∀ x ∈ c.support, G.degree x = 3)
    {x : V} (hx : x ∈ c.support) [DecidableRel K.Adj] :
    K.degree x ≤ 1 := by
  classical
  let D := c.toSubgraph.spanningCoe
  let A := K
  have hd : D ≤ G := c.toSubgraph.spanningCoe_le
  have ha : A ≤ G := fun _ _ h => (hK.mp h).1
  have hdis : Disjoint (D.neighborFinset x) (A.neighborFinset x) := by
    refine Finset.disjoint_left.mpr fun y hy hz => ?_
    have hy' : c.toSubgraph.Adj x y := (D.mem_neighborFinset x y).mp hy
    exact (hK.mp ((A.mem_neighborFinset x y).mp hz)).2
      ⟨List.mem_toFinset.mpr hx, List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph hy'.symm)⟩
  have hsub : D.neighborFinset x ∪ A.neighborFinset x ⊆ G.neighborFinset x := by
    intro y hy
    simp only [Finset.mem_union, mem_neighborFinset] at hy ⊢
    exact hy.elim (fun h => hd h) (fun h => ha h)
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdis, D.card_neighborFinset_eq_degree,
    A.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree,
    rim_degree hc hx, hreg x hx] at hcard
  change A.degree x ≤ 1
  omega

private def RimReach {G : SimpleGraph V} {u : V} (c : G.Walk u u) : Prop :=
  ∀ S : Finset V, (∀ x ∈ S, x ∈ c.support) → S.card < 3 →
    ∀ a b : ↥((S : Set V)ᶜ : Set V), (∃ x, G.Adj a.val x) → (∃ y, G.Adj b.val y) →
      (G.induce (S : Set V)ᶜ).Reachable a b

/-- An active exterior vertex has at least three attachments in its component. -/
private theorem three_attachments {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hk : RimReach c) (hactive : ∀ z ∈ c.support, ∃ w, G.Adj z w)
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : c.IsCycle) {x : V} (hx : x ∉ c.support) (hxactive : ∃ w, G.Adj x w)
    [DecidablePred fun v => K.Reachable x v] :
    3 ≤ (c.support.toFinset.filter fun v => K.Reachable x v).card := by
  classical
  let R := c.support.toFinset
  let A := K
  let T := R.filter fun v => A.Reachable x v
  change 3 ≤ T.card
  by_contra! hT
  have hR : 3 ≤ R.card := (rim_card hc).symm ▸ hc.three_le_length
  obtain ⟨z, hzR, hzT⟩ : ∃ z ∈ R, z ∉ T := by
    by_contra! hall
    have hle : R.card ≤ T.card := card_le_card hall
    omega
  have hxT : x ∉ T := fun h => hx (List.mem_toFinset.mp (mem_filter.mp h).1)
  let U := (↑T : Set V)ᶜ
  obtain ⟨p⟩ := hk T (fun _ ht => List.mem_toFinset.mp (mem_filter.mp ht).1) hT
    (⟨x, hxT⟩ : U) (⟨z, hzT⟩ : U) hxactive (hactive z (List.mem_toFinset.mp hzR))
  have hstay {v w : U} (q : (G.induce U).Walk v w)
      (hv : A.Reachable x v.1) : A.Reachable x w.1 := by
    induction q with
    | nil => exact hv
    | @cons v y w hvy _ ih =>
      have hvR : v.1 ∉ R := fun h => v.2 (mem_filter.mpr ⟨h, hv⟩)
      exact ih (hv.trans (show A.Adj v.1 y.1 from hK.mpr ⟨hvy, fun h => hvR h.1⟩).reachable)
  exact hzT (mem_filter.mpr ⟨hzR, hstay p .rfl⟩)

private theorem outside_path {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : c.IsCycle) (hreg : ∀ x ∈ c.support, G.degree x = 3)
    {a b : V} (ha : a ∈ c.support) (hb : b ∈ c.support) (hab : a ≠ b)
    (hreach : K.Reachable a b) :
    ∃ p : G.Walk a b, p.IsPath ∧ 1 < p.length ∧
      (∀ x ∈ p.support, x ∈ c.support → x = a ∨ x = b) ∧
      ∀ x ∈ p.support, K.Reachable a x := by
  classical
  let A := K
  obtain ⟨w⟩ := hreach
  let q : A.Walk a b := w.toPath
  have hq : q.IsPath := w.toPath.property
  let f := Hom.ofLE (show K ≤ G from fun _ _ h => (hK.mp h).1)
  let p := q.map f
  have hs : p.support = q.support := by simp [p, f, Walk.support_map]
  refine ⟨p, hq.map Function.injective_id, ?_, ?_, ?_⟩
  · have hnot : ¬ q.Nil := fun hn => hab hn.eq
    have hne : ¬ A.Adj a b := fun h => (hK.mp h).2 ⟨List.mem_toFinset.mpr ha, List.mem_toFinset.mpr hb⟩
    have hpos : 0 < q.length := Walk.not_nil_iff_lt_length.mp hnot
    change 1 < (q.map f).length
    rw [Walk.length_map]
    by_contra! hlen
    exact hne (Walk.exists_length_eq_one_iff.mp ⟨q, by omega⟩)
  · intro x hx hxR
    rw [hs, Walk.mem_support_iff_exists_getVert] at hx
    obtain ⟨i, rfl, hi⟩ := hx
    by_cases h0 : i = 0
    · subst i
      exact Or.inl (q.getVert_zero)
    by_cases hend : i = q.length
    · subst i
      exact Or.inr q.getVert_length
    have hd := hq.ncard_neighborSet_toSubgraph_internal_eq_two h0 (by omega : i < q.length)
    have hsub : q.toSubgraph.neighborSet (q.getVert i) ⊆ A.neighborSet (q.getVert i) :=
      fun _ hh => q.toSubgraph.adj_sub hh
    have hle := Set.ncard_le_ncard hsub
    rw [hd] at hle
    change 2 ≤ Nat.card (A.neighborSet (q.getVert i)) at hle
    rw [Nat.card_eq_fintype_card, A.card_neighborSet_eq_degree] at hle
    have hdeg := attachment_degree hK hc hreg hxR
    change A.degree (q.getVert i) ≤ 1 at hdeg
    omega
  · intro x hx
    rw [hs] at hx
    exact ⟨q.takeUntil x hx⟩

/-- Two attachments in the same component cannot be consecutive on a longest cycle. -/
private theorem consecutive_attachments {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : IsLongestCycle c) (hreg : ∀ x ∈ c.support, G.degree x = 3)
    {a b : V} (hab : c.toSubgraph.Adj a b) :
    ¬ K.Reachable a b := by
  intro hreach
  have ha := Walk.mem_support_of_adj_toSubgraph hab
  have hb := Walk.mem_support_of_adj_toSubgraph hab.symm
  have hne := (c.toSubgraph.adj_sub hab).ne
  obtain ⟨q, hq, hql, hqR, _⟩ := outside_path hK hc.1 hreg ha hb hne hreach
  let d := c.rotate a ha
  have hd : d.IsCycle := hc.1.rotate ha
  have hdt : d.toSubgraph = c.toSubgraph := c.toSubgraph_rotate ha
  obtain ⟨e, he, heb, het⟩ := hd.exists_isCycle_snd_verts_eq
    (show d.toSubgraph.Adj a b from hdt.symm ▸ hab)
  have hec : e.support.toFinset = c.support.toFinset := by
    ext v
    simp only [List.mem_toFinset, ← Walk.mem_verts_toSubgraph]
    rw [het, hdt]
  have hel : e.length = c.length := by rw [← rim_card he, hec, rim_card hc.1]
  cases e with
  | nil => exact (he.ne_nil rfl).elim
  | @cons _ z _ haz p =>
    have hzb : z = b := by simpa using heb
    subst z
    have hp : p.IsPath := ((Walk.cons_isCycle_iff p haz).mp he).1
    have hpR : ∀ x ∈ p.support, x ∈ c.support :=
      fun x hx => List.mem_toFinset.mp (hec ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ hx))
    have hdj : q.support.tail.Disjoint p.support.tail := by
      intro x hx hy
      rcases hqR x (List.mem_of_mem_tail hx) (hpR x (List.mem_of_mem_tail hy)) with rfl | rfl
      · exact (List.nodup_cons.mp (q.cons_tail_support ▸ hq.support_nodup)).1 hx
      · exact (List.nodup_cons.mp (p.cons_tail_support ▸ hp.support_nodup)).1 hy
    have hcyc := hq.isCycle_append hp hdj (Or.inl hql)
    have hlen := hc.2 a (q.append p) hcyc
    rw [Walk.length_append] at hlen
    simp only [Walk.length_cons] at hel
    omega

/-- Every class occurring on the cycle contains three cycle vertices. -/
private theorem three_in_class {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hk : RimReach c)
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : c.IsCycle)
    (hout : ∀ x ∈ c.support, ∃ y, G.Adj x y ∧ y ∉ c.support)
    (x : V) (hx : x ∈ c.support)
    [DecidablePred fun v => K.connectedComponentMk v =
      K.connectedComponentMk x] :
    3 ≤ (c.support.toFinset.filter fun v => K.connectedComponentMk v =
      K.connectedComponentMk x).card := by
  classical
  let R := c.support.toFinset
  let A := K
  obtain ⟨y, hxy, hy⟩ := hout x hx
  have hr : A.Reachable y x := (show A.Adj y x from
    hK.mpr ⟨hxy.symm, fun h => hy (List.mem_toFinset.mp h.1)⟩).reachable
  have hcard := three_attachments hk (fun z hz => (hout z hz).imp fun _ h => h.1)
    hK hc hy ⟨x, hxy.symm⟩
  have he : (R.filter fun v => A.Reachable y v) =
      (R.filter fun v => K.connectedComponentMk v = K.connectedComponentMk x) := by
    ext v
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    exact ⟨fun h => ConnectedComponent.sound (h.symm.trans hr),
      fun h => hr.trans (ConnectedComponent.exact h).symm⟩
  rw [← he]
  exact hcard

/-- Chosen paths in different attachment classes have disjoint support. -/
private theorem stars_not_rim {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : IsLongestCycle c) (hreg : ∀ x ∈ c.support, G.degree x = 3)
    {A : Finset V} {r : V → V}
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    (hreach : ∀ x ∈ c.support.toFinset, K.Reachable x (r x))
    {x y : V} (hs : S.Adj x y) :
    ¬ (c.toSubgraph.spanningCoe).Adj x y := by
  intro hd
  have hd' : c.toSubgraph.Adj x y := hd
  have hs := hS.mp hs
  rcases hs.2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
  · exact consecutive_attachments hK hc hreg hd' (hreach _ hs.1)
  · exact consecutive_attachments hK hc hreg hd'.symm (hreach _ hs.2.1)

/-- Every vertex outside the representatives has one star edge and its two cycle edges. -/
private theorem degree_rim_with_stars {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : IsLongestCycle c) (hreg : ∀ x ∈ c.support, G.degree x = 3)
    (A : Finset V) (r : V → V)
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    (hr : ∀ x ∈ c.support.toFinset, r x ∈ c.support.toFinset ∧ r x ∈ A ∧
      K.Reachable x (r x))
    {x : V} (hx : x ∈ c.support.toFinset) (hxA : x ∉ A)
    [DecidableRel (c.toSubgraph.spanningCoe ⊔ S).Adj] :
    (c.toSubgraph.spanningCoe ⊔ S).degree x = 3 := by
  classical
  let D := c.toSubgraph.spanningCoe
  let H := D ⊔ S
  have hn : H.neighborFinset x = insert (r x) (D.neighborFinset x) := by
    ext y
    simp only [mem_neighborFinset, mem_insert, H, SimpleGraph.sup_adj]
    have hs : S.Adj x y ↔ y = r x := by
      rw [hS]
      change x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
        ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)) ↔ y = r x
      obtain ⟨hRx, hAx, _⟩ := hr x hx
      constructor
      · rintro ⟨_, _, h | h⟩
        · exact h.2.1
        · exact (hxA h.2.2).elim
      · rintro rfl
        exact ⟨hx, hRx, Or.inl ⟨hxA, rfl, hAx⟩⟩
    rw [hs, or_comm]
  have hn' : r x ∉ D.neighborFinset x := by
    intro h
    exact stars_not_rim hK hc hreg hS (fun v hv => (hr v hv).2.2)
      (show S.Adj x (r x) from hS.mpr ⟨hx, (hr x hx).1, Or.inl ⟨hxA, rfl, (hr x hx).2.1⟩⟩)
      ((D.mem_neighborFinset _ _).mp h)
  change H.degree x = 3
  rw [← H.card_neighborFinset_eq_degree, hn, card_insert_of_notMem hn',
    D.card_neighborFinset_eq_degree, rim_degree hc.1 (List.mem_toFinset.mp hx)]

private theorem first_alternative_cycle (parity : ParityStmt) {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : IsLongestCycle c) (hreg : ∀ x ∈ c.support, G.degree x = 3)
    (A : Finset V) (r : V → V)
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A))) (a : V) (ha : a ∈ A) (haR : a ∈ c.support)
    (hA : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A)
    (hr : ∀ x ∈ c.support.toFinset, r x ∈ c.support.toFinset ∧ r x ∈ A ∧
      K.Reachable x (r x)) :
    let c₀ := c.rotate a haR
    let H := c.toSubgraph.spanningCoe ⊔ S
    ∃ d : H.Walk a a, d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      d.toSubgraph.Adj a c₀.snd ∧ ∃ x y, d.toSubgraph.Adj x y ∧
        ¬c.toSubgraph.Adj x y := by
  classical
  dsimp only
  let c₀ := c.rotate a haR
  let R := c.support.toFinset
  let H := c.toSubgraph.spanningCoe ⊔ S
  have hrim : c₀.toSubgraph = c.toSubgraph := c.toSubgraph_rotate haR
  have hE : ∀ e ∈ c₀.edges, e ∈ H.edgeSet := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      apply H.mem_edgeSet.mpr
      have h := Walk.adj_toSubgraph_iff_mem_edges.mpr he
      rw [hrim] at h
      exact Or.inl h
  let d₀ := c₀.transfer H hE
  have hd₀ := (hc.1.rotate haR).transfer hE
  have hd₀Adj (x y : V) : d₀.toSubgraph.Adj x y ↔ c.toSubgraph.Adj x y := by
    rw [Walk.adj_toSubgraph_iff_mem_edges, Walk.edges_transfer,
      ← Walk.adj_toSubgraph_iff_mem_edges, hrim]
  have hd₀s : d₀.support.toFinset = R := by
    rw [Walk.support_transfer]
    ext v
    simp only [R, List.mem_toFinset, ← Walk.mem_verts_toSubgraph]
    rw [hrim]
  have hB : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ A → y ∉ A := by
    rintro x y (hd | hs) hx
    · exact hA hd hx
    · exact (hS.mp hs).2.2.elim (fun h => (h.1 hx).elim) (fun h => h.1)
  have hG : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ d₀.support.toFinset ∧ y ∈ d₀.support.toFinset := by
    rintro x y (hd | hs)
    · have h : c.toSubgraph.Adj x y := hd
      rw [hd₀s]
      exact ⟨List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph h),
        List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph h.symm)⟩
    · rw [hd₀s]
      exact ⟨(hS.mp hs).1, (hS.mp hs).2.1⟩
  have hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ A → y ∉ A → d₀.toSubgraph.Adj x y := by
    rintro x y (hd | hs) hx hy
    · exact (hd₀Adj _ _).mpr hd
    · exact (hS.mp hs).2.2.elim (fun h => (hy h.2.2).elim) (fun h => (hx h.2.2).elim)
  have hodd x (hx : x ∉ A) (h : ∃ y ∈ A, H.Adj x y) : Odd (H.degree x) := by
    obtain ⟨y, _, hxy⟩ := h
    have hxr := (hG hxy).1
    rw [hd₀s] at hxr
    rw [show H.degree x = 3 from degree_rim_with_stars hK hc hreg A r hS hr hxr hx]
    decide
  obtain ⟨d, hd, hds, hda, hne⟩ := parity V H a d₀ hd₀ A ha hB hG hbase hodd
  have hdsnd : d₀.snd = c₀.snd := by
    have h₀ : 1 ≤ c₀.length := le_trans (by decide) (hc.1.rotate haR).three_le_length
    have h₁ : 1 ≤ d₀.length := by simpa only [d₀, Walk.length_transfer] using h₀
    apply Option.some.inj
    change some (d₀.getVert 1) = some (c₀.getVert 1)
    rw [d₀.getVert_eq_support_getElem? h₁, c₀.getVert_eq_support_getElem? h₀,
      Walk.support_transfer]
  refine ⟨d, hd, hds.trans hd₀s, hdsnd ▸ hda, ?_⟩
  by_contra! h
  have hle : d.toSubgraph ≤ d₀.toSubgraph := by
    refine (Walk.toSubgraph_le_iff hd.not_nil).mpr ?_
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      exact d₀.mem_edges_toSubgraph.mpr ((Walk.adj_toSubgraph_iff_mem_edges).mp
        ((hd₀Adj x y).mpr (h x y (Walk.adj_toSubgraph_iff_mem_edges.mpr he))))
  have hcount (w : H.Walk a a) (hw : w.IsCycle) :
      w.edges.toFinset.card = w.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup hw.isTrail.edges_nodup, Walk.length_edges, rim_card hw]
  have he : d.edges.toFinset = d₀.edges.toFinset := by
    refine eq_of_subset_of_card_le ?_ (by rw [hcount d hd, hcount d₀ hd₀, hds])
    intro e he
    exact List.mem_toFinset.mpr (d₀.mem_edges_toSubgraph.mp
      (Subgraph.edgeSet_mono hle (d.mem_edges_toSubgraph.mpr (List.mem_toFinset.mp he))))
  apply hne
  apply le_antisymm hle
  apply (Walk.toSubgraph_le_iff hd₀.not_nil).mpr
  intro e he'
  exact d.mem_edges_toSubgraph.mpr (List.mem_toFinset.mp
    (he.symm ▸ List.mem_toFinset.mpr he'))

end Attachments

section Overlap

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}

private theorem orient_through_edge {u a b : V} {c : H.Walk u u} (hc : c.IsCycle)
    (he : c.toSubgraph.Adj a b) :
    ∃ d : H.Walk a a, d.IsCycle ∧ d.snd = b ∧ d.toSubgraph = c.toSubgraph := by
  have ha := Walk.mem_support_of_adj_toSubgraph he
  let w := c.rotate a ha
  have hw := hc.rotate ha
  have hsub := c.toSubgraph_rotate ha
  have hb : b ∈ w.toSubgraph.neighborSet a := hsub.symm ▸ he
  rw [hw.neighborSet_toSubgraph_endpoint] at hb
  rcases Set.mem_insert_iff.mp hb with hs | hp
  · exact ⟨w, hw, hs.symm, hsub⟩
  · refine ⟨w.reverse, hw.reverse, ?_, (Walk.toSubgraph_reverse w).trans hsub⟩
    rw [Set.mem_singleton_iff] at hp
    rw [hp, Walk.snd, Walk.penultimate, Walk.getVert_reverse]

private theorem degree_union_three {D E H : SimpleGraph V}
    [DecidableRel D.Adj] [DecidableRel E.Adj] [DecidableRel H.Adj]
    [DecidableRel (D ⊔ E).Adj] (hDH : D ≤ H) (hEH : E ≤ H)
    {x : V} (hd : D.degree x = 2) (he : E.degree x = 2) (hH : H.degree x ≤ 3)
    (hne : D.neighborFinset x ≠ E.neighborFinset x) :
    (D ⊔ E).degree x = 3 := by
  classical
  let J := D ⊔ E
  have hle : J.degree x ≤ H.degree x := degree_le_of_le (sup_le hDH hEH)
  have hDle : D.degree x ≤ J.degree x := degree_le_of_le (show D ≤ J from le_sup_left)
  have hne' : J.degree x ≠ 2 := by
    intro h2
    have hsD : D.neighborFinset x ⊆ J.neighborFinset x := by
      intro y
      simp only [mem_neighborFinset]
      exact fun h => Or.inl h
    have hsE : E.neighborFinset x ⊆ J.neighborFinset x := by
      intro y
      simp only [mem_neighborFinset]
      exact fun h => Or.inr h
    have hD : D.neighborFinset x = J.neighborFinset x :=
      eq_of_subset_of_card_le hsD (by rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hd, h2])
    have hE : E.neighborFinset x = J.neighborFinset x :=
      eq_of_subset_of_card_le hsE (by rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, he, h2])
    exact hne (hD.trans hE.symm)
  change J.degree x = 3
  omega

private theorem spanning_off_set_adj {u v : V} {c : H.Walk u u} {d : H.Walk v v}
    (hc : c.IsCycle) (hd : d.IsCycle) (A : Finset V)
    (hB : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ A → y ∉ A)
    (hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ A → y ∉ A → c.toSubgraph.Adj x y)
    (hs : d.support.toFinset = c.support.toFinset) {x y : V} (hx : x ∉ A) (hy : y ∉ A) :
    d.toSubgraph.Adj x y ↔ c.toSubgraph.Adj x y := by
  have hl : d.length = c.length := by rw [← rim_card hd, ← rim_card hc, hs]
  have he := spanning_cycle_keeps_edges hd hc A hB hs hl (keptEdges_sub A d c hbase)
  have hpair := (offSet_pair A x y).mpr ⟨hx,hy⟩
  simpa only [mem_filter, List.mem_toFinset, hpair, and_true,
    ← Walk.adj_toSubgraph_iff_mem_edges] using
    (show s(x, y) ∈ (d.edges.toFinset.filter fun e => Disjoint A e.toFinset) ↔ s(x, y) ∈ (c.edges.toFinset.filter fun e => Disjoint A e.toFinset) from he ▸ Iff.rfl)

private theorem compare_cycle_edges {u v : V} {c : H.Walk u u} {d : H.Walk v v}
    (hc : c.IsCycle) (hd : d.IsCycle) (hs : d.support.toFinset = c.support.toFinset)
    (hle : d.edges.toFinset ⊆ c.edges.toFinset) : d.toSubgraph = c.toSubgraph := by
  have hcount {a : V} (w : H.Walk a a) (hw : w.IsCycle) :
      w.edges.toFinset.card = w.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup hw.isTrail.edges_nodup, Walk.length_edges, rim_card hw]
  have he := eq_of_subset_of_card_le hle (by rw [hcount d hd, hcount c hc, hs])
  apply le_antisymm
  · apply (Walk.toSubgraph_le_iff hd.not_nil).mpr
    intro e hem
    exact c.mem_edges_toSubgraph.mpr (List.mem_toFinset.mp (he ▸ List.mem_toFinset.mpr hem))
  · apply (Walk.toSubgraph_le_iff hc.not_nil).mpr
    intro e hem
    exact d.mem_edges_toSubgraph.mpr (List.mem_toFinset.mp (he.symm ▸ List.mem_toFinset.mpr hem))

private theorem second_cycle_through (parity : ParityStmt) [DecidableRel H.Adj] {u a b : V} {c : H.Walk u u}
    (hc : c.IsCycle) (hab : c.toSubgraph.Adj a b) (B : Finset V) (ha : a ∈ B)
    (hB : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ B → y ∉ B)
    (hG : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset)
    (hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y)
    (hodd : ∀ x ∉ B, (∃ y ∈ B, H.Adj x y) → Odd (H.degree x)) :
    ∃ d : H.Walk a a, d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      d.toSubgraph.Adj a b ∧ d.toSubgraph ≠ c.toSubgraph := by
  obtain ⟨e, he, hes, het⟩ := orient_through_edge hc hab
  have hR : e.support.toFinset = c.support.toFinset := by
    ext x
    simp only [List.mem_toFinset, ← Walk.mem_verts_toSubgraph, het]
  have hG' : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ e.support.toFinset ∧ y ∈ e.support.toFinset := by
    simpa only [hR] using hG
  have hbase' : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ B → y ∉ B → e.toSubgraph.Adj x y := by
    simpa only [het] using hbase
  obtain ⟨d,hd,hds,hda,hne⟩ := parity V H a e he B ha hB hG' hbase' hodd
  exact ⟨d, hd, hds.trans hR, hes ▸ hda, fun h => hne (h.trans het.symm)⟩

/-- In the union graph, a new cycle through an added edge improves the original-edge overlap. -/
private theorem increase_overlap (parity : ParityStmt) [DecidableRel H.Adj] {u v a b : V}
    {c : H.Walk u u} {d : H.Walk v v}
    (hd : d.IsCycle) (B : Finset V) (ha : a ∈ B)
    (hab : d.toSubgraph.Adj a b)
    (hB : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ B → y ∉ B)
    (hG : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ d.support.toFinset ∧ y ∈ d.support.toFinset)
    (hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ B → y ∉ B → d.toSubgraph.Adj x y)
    (hodd : ∀ x ∉ B, (∃ y ∈ B, H.Adj x y) → Odd (H.degree x))
    (hcover : ∀ ⦃x y : V⦄, H.Adj x y → c.toSubgraph.Adj x y ∨ d.toSubgraph.Adj x y)
    (hshared : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → d.toSubgraph.Adj x y → x ∉ B ∧ y ∉ B) :
    ∃ e : H.Walk a a, e.IsCycle ∧ e.support.toFinset = d.support.toFinset ∧
      e.toSubgraph.Adj a b ∧
      c.edges.toFinset ∩ d.edges.toFinset ⊂ c.edges.toFinset ∩ e.edges.toFinset := by
  obtain ⟨e, he, hes, hab', hne⟩ := second_cycle_through parity hd hab B ha hB hG hbase hodd
  have hg (x y : V) (hc' : c.toSubgraph.Adj x y) (hd' : d.toSubgraph.Adj x y) :
      e.toSubgraph.Adj x y := by
    obtain ⟨hx, hy⟩ := hshared hc' hd'
    exact (spanning_off_set_adj hd he B hB hbase hes hx hy).mpr hd'
  have hgain : ∃ x y, e.toSubgraph.Adj x y ∧ ¬d.toSubgraph.Adj x y := by
    by_contra! h
    apply hne
    apply compare_cycle_edges hd he hes
    intro f
    induction f using Sym2.ind with
    | h x y =>
      simp only [List.mem_toFinset, ← Walk.adj_toSubgraph_iff_mem_edges]
      exact h x y
  obtain ⟨x, y, hexy, hdxy⟩ := hgain
  have hcxy := (hcover (e.toSubgraph.adj_sub hexy)).resolve_right hdxy
  refine ⟨e, he, hes, hab', ssubset_of_subset_of_ne ?_ ?_⟩
  · intro f
    induction f using Sym2.ind with
    | h x y =>
      simp only [mem_inter, List.mem_toFinset, ← Walk.adj_toSubgraph_iff_mem_edges]
      exact fun ⟨hc', hd'⟩ => ⟨hc', hg x y hc' hd'⟩
  · intro heq
    have hmem : s(x, y) ∈ c.edges.toFinset ∩ e.edges.toFinset := by
      simp only [mem_inter, List.mem_toFinset, ← Walk.adj_toSubgraph_iff_mem_edges]
      exact ⟨hcxy, hexy⟩
    rw [← heq] at hmem
    exact hdxy (Walk.adj_toSubgraph_iff_mem_edges.mpr (List.mem_toFinset.mp (mem_inter.mp hmem).2))

/-- Every common edge avoids the changed representatives when none is mixed. -/
private theorem common_edges_avoid_changed {u v : V} {c : H.Walk u u} {d : H.Walk v v}
    {A : Finset V}
    (hmon : ∀ x ∈ A, (∀ y, d.toSubgraph.Adj x y → c.toSubgraph.Adj x y) ∨
      ∀ y, d.toSubgraph.Adj x y → ¬c.toSubgraph.Adj x y)
    {x y : V} (hc : c.toSubgraph.Adj x y) (hd : d.toSubgraph.Adj x y) :
    x ∉ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y) ∧ y ∉ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y) := by
  classical
  have h {p q : V} (hp : c.toSubgraph.Adj p q) (hq : d.toSubgraph.Adj p q) :
      p ∉ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y) := by
    intro hb
    obtain ⟨hpA, t, ht, hnt⟩ := mem_filter.mp hb
    exact (hmon p hpA).elim (fun h => hnt (h t ht)) (fun h => h q hq hp)
  exact ⟨h hc hd, h hc.symm hd.symm⟩

/-- Outside the changed representatives, each rim edge is retained by the second cycle. -/
private theorem rim_edges_away_from_changed {u v : V} {c : H.Walk u u} {d : H.Walk v v}
    (hc : c.IsCycle) (hd : d.IsCycle) (A : Finset V)
    (hA : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ A → y ∉ A)
    (hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ A → y ∉ A → c.toSubgraph.Adj x y)
    (hs : d.support.toFinset = c.support.toFinset)
    {x y : V} (hcx : c.toSubgraph.Adj x y)
    (hx : x ∉ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y)) (hy : y ∉ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y)) :
    d.toSubgraph.Adj x y := by
  classical
  have hkeep {p q : V} (h : c.toSubgraph.Adj p q) (hp : p ∈ A)
      (hpB : p ∉ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y)) : d.toSubgraph.Adj p q := by
    let C := c.toSubgraph.spanningCoe
    let D := d.toSubgraph.spanningCoe
    have hsub : D.neighborFinset p ⊆ C.neighborFinset p := by
      intro t ht
      by_contra ht'
      exact hpB (mem_filter.mpr ⟨hp, t, (D.mem_neighborFinset p t).mp ht,
        fun h => ht' ((C.mem_neighborFinset p t).mpr h)⟩)
    have hpc := Walk.mem_support_of_adj_toSubgraph h
    have hpd : p ∈ d.support :=
      List.mem_toFinset.mp (hs.symm ▸ List.mem_toFinset.mpr hpc)
    have he : D.neighborFinset p = C.neighborFinset p := by
      refine eq_of_subset_of_card_le hsub ?_
      rw [C.card_neighborFinset_eq_degree, D.card_neighborFinset_eq_degree,
        rim_degree hc hpc, rim_degree hd hpd]
    exact (D.mem_neighborFinset p q).mp (he.symm ▸ (C.mem_neighborFinset p q).mpr h)
  by_cases hxA : x ∈ A
  · exact hkeep hcx hxA hx
  by_cases hyA : y ∈ A
  · exact (hkeep hcx.symm hyA hy).symm
  exact (spanning_off_set_adj hc hd A hA hbase hs hxA hyA).mpr hcx

/-- In the union, a vertex adjacent to a changed representative has degree three. -/
private theorem union_degree_near_changed [DecidableRel H.Adj] {u v : V}
    {c : H.Walk u u} {d : H.Walk v v} (hc : c.IsCycle) (hd : d.IsCycle)
    (A : Finset V)
    (hA : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ A → y ∉ A)
    (hdeg : ∀ x ∈ c.support, x ∉ A → H.degree x ≤ 3)
    (hmon : ∀ x ∈ A, (∀ y, d.toSubgraph.Adj x y → c.toSubgraph.Adj x y) ∨
      ∀ y, d.toSubgraph.Adj x y → ¬c.toSubgraph.Adj x y)
    (hs : d.support.toFinset = c.support.toFinset)
    {x y : V} (hy : y ∈ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y))
    (hxy : (c.toSubgraph.spanningCoe ⊔ d.toSubgraph.spanningCoe).Adj x y) [DecidableRel (c.toSubgraph.spanningCoe ⊔ d.toSubgraph.spanningCoe).Adj] :
    (c.toSubgraph.spanningCoe ⊔ d.toSubgraph.spanningCoe).degree x = 3 := by
  classical
  let C := c.toSubgraph.spanningCoe
  let D := d.toSubgraph.spanningCoe
  have hyA : y ∈ A := (mem_filter.mp hy).1
  have hcle : C ≤ H := c.toSubgraph.spanningCoe_le
  have hdle : D ≤ H := d.toSubgraph.spanningCoe_le
  have hxA := hA ((sup_le hcle hdle) hxy).symm hyA
  have hxc : x ∈ c.support := by
    rcases hxy with h | h
    · exact Walk.mem_support_of_adj_toSubgraph h
    · exact List.mem_toFinset.mp (hs ▸ List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph h))
  have hxd : x ∈ d.support := List.mem_toFinset.mp (hs.symm ▸ List.mem_toFinset.mpr hxc)
  have hne : C.neighborFinset x ≠ D.neighborFinset x := by
    intro he
    apply (common_edges_avoid_changed hmon (x := x) (y := y) ?_ ?_).2 hy
    · rcases hxy with h | h
      · exact h
      · exact (C.mem_neighborFinset x y).mp (he.symm ▸ (D.mem_neighborFinset x y).mpr h)
    · rcases hxy with h | h
      · exact (D.mem_neighborFinset x y).mp (he ▸ (C.mem_neighborFinset x y).mpr h)
      · exact h
  exact degree_union_three hcle hdle (rim_degree hc hxc) (rim_degree hd hxd)
    (hdeg x hxc hxA) hne

private theorem mixed_cycle_of_second (parity : ParityStmt) [DecidableRel H.Adj] {u a b : V} {c : H.Walk u u}
    (hc : c.IsCycle) (A : Finset V)
    (hA : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ A → y ∉ A)
    (hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ A → y ∉ A → c.toSubgraph.Adj x y)
    (hdeg : ∀ x ∈ c.support, x ∉ A → H.degree x ≤ 3)
    (hab : c.toSubgraph.Adj a b)
    (hinit : ∃ (v : V) (d : H.Walk v v), d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      d.toSubgraph.Adj a b ∧ ∃ x y, d.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x y) :
    ∃ (v : V) (d : H.Walk v v), d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      ∃ x ∈ A, ∃ y z, d.toSubgraph.Adj x y ∧ d.toSubgraph.Adj x z ∧
        c.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x z := by
  classical
  let valid := fun dE : Finset (Sym2 V) => ∃ (v : V) (d : H.Walk v v),
    d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
    d.toSubgraph.Adj a b ∧ (∃ x y, d.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x y) ∧
    dE = d.edges.toFinset
  let opts : Finset (Finset (Sym2 V)) := univ.filter valid
  have hopts : opts.Nonempty := by
    obtain ⟨v, d, hd, hs, hf, he⟩ := hinit
    exact ⟨d.edges.toFinset, mem_filter.mpr ⟨mem_univ _, v, d, hd, hs, hf, he, rfl⟩⟩
  let score := fun dE : Finset (Sym2 V) => (c.edges.toFinset ∩ dE).card
  obtain ⟨m, hm, hmax⟩ := exists_max_image opts score hopts
  obtain ⟨v, d, hd, hs, hfix, he, hmE⟩ := (mem_filter.mp hm).2
  by_cases hmixed : ∃ x ∈ A, ∃ y z, d.toSubgraph.Adj x y ∧ d.toSubgraph.Adj x z ∧
      c.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x z
  · exact ⟨v, d, hd, hs, hmixed⟩
  have hmon x (hx : x ∈ A) :
      (∀ y, d.toSubgraph.Adj x y → c.toSubgraph.Adj x y) ∨
        ∀ y, d.toSubgraph.Adj x y → ¬c.toSubgraph.Adj x y := by
    by_cases h : ∃ z, d.toSubgraph.Adj x z ∧ ¬c.toSubgraph.Adj x z
    · obtain ⟨z, hdz, hcz⟩ := h
      exact Or.inr fun y hdy hcy => hmixed ⟨x, hx, y, z, hdy, hdz, hcy, hcz⟩
    · exact Or.inl (by push Not at h; exact h)
  let B := (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y)
  have hBA : B ⊆ A := fun _ h => (mem_filter.mp h).1
  obtain ⟨x, y, hdxy, hcxy⟩ := he
  have hxyA : x ∈ A ∨ y ∈ A := by
    by_contra! h
    exact hcxy (hbase (d.toSubgraph.adj_sub hdxy) h.1 h.2)
  obtain ⟨p, q, hp, hpq, hcpq⟩ :
      ∃ p q, p ∈ B ∧ d.toSubgraph.Adj p q ∧ ¬c.toSubgraph.Adj p q := by
    rcases hxyA with hx | hy
    · exact ⟨x, y, mem_filter.mpr ⟨hx, y, hdxy, hcxy⟩, hdxy, hcxy⟩
    · exact ⟨y, x, mem_filter.mpr ⟨hy, x, hdxy.symm, fun h => hcxy h.symm⟩,
        hdxy.symm, fun h => hcxy h.symm⟩
  let J := c.toSubgraph.spanningCoe ⊔ d.toSubgraph.spanningCoe
  have hcJ : ∀ f ∈ c.edges, f ∈ J.edgeSet := by
    intro f
    induction f using Sym2.ind with
    | h x y => exact fun h => J.mem_edgeSet.mpr (Or.inl (Walk.adj_toSubgraph_iff_mem_edges.mpr h))
  have hdJ : ∀ f ∈ d.edges, f ∈ J.edgeSet := by
    intro f
    induction f using Sym2.ind with
    | h x y => exact fun h => J.mem_edgeSet.mpr (Or.inr (Walk.adj_toSubgraph_iff_mem_edges.mpr h))
  let cJ := c.transfer J hcJ
  let dJ := d.transfer J hdJ
  have hJ : J ≤ H := sup_le c.toSubgraph.spanningCoe_le d.toSubgraph.spanningCoe_le
  have hcJa (x y : V) : cJ.toSubgraph.Adj x y ↔ c.toSubgraph.Adj x y := by
    simp only [Walk.adj_toSubgraph_iff_mem_edges, cJ, Walk.edges_transfer]
  have hdJa (x y : V) : dJ.toSubgraph.Adj x y ↔ d.toSubgraph.Adj x y := by
    simp only [Walk.adj_toSubgraph_iff_mem_edges, dJ, Walk.edges_transfer]
  have hB : ∀ ⦃x y : V⦄, J.Adj x y → x ∈ B → y ∉ B :=
    fun _ _ h hx hy => hA (hJ h) (hBA hx) (hBA hy)
  have hG : ∀ ⦃x y : V⦄, J.Adj x y → x ∈ dJ.support.toFinset ∧ y ∈ dJ.support.toFinset := by
    intro x y he
    simp only [dJ, Walk.support_transfer]
    rcases he with he | he
    · have h : c.toSubgraph.Adj x y := he
      rw [hs]
      exact ⟨List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph h),
        List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph h.symm)⟩
    · have h : d.toSubgraph.Adj x y := he
      exact ⟨List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph h),
        List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph h.symm)⟩
  have hbaseJ : ∀ ⦃x y : V⦄, J.Adj x y → x ∉ B → y ∉ B → dJ.toSubgraph.Adj x y := by
    rintro x y (he | he) hx hy
    · exact (hdJa _ _).mpr (rim_edges_away_from_changed hc hd A hA hbase hs he hx hy)
    · exact (hdJa _ _).mpr he
  have hodd x (_ : x ∉ B) : (∃ y ∈ B, J.Adj x y) → Odd (J.degree x) := by
    rintro ⟨y, hy, hxy⟩
    rw [show J.degree x = 3 from union_degree_near_changed hc hd A hA hdeg hmon hs hy hxy]
    decide
  have hcover : ∀ ⦃x y : V⦄, J.Adj x y → cJ.toSubgraph.Adj x y ∨ dJ.toSubgraph.Adj x y :=
    fun x y h => h.imp (hcJa x y).mpr (hdJa x y).mpr
  have hshared : ∀ ⦃x y : V⦄, cJ.toSubgraph.Adj x y → dJ.toSubgraph.Adj x y → x ∉ B ∧ y ∉ B :=
    fun x y h k => common_edges_avoid_changed hmon ((hcJa x y).mp h) ((hdJa x y).mp k)
  obtain ⟨e, he, hes, hepq, hbetter⟩ := increase_overlap parity (hd.transfer hdJ) B hp
    ((hdJa p q).mpr hpq) hB hG hbaseJ hodd hcover hshared
  let eH := e.mapLe hJ
  have heH : eH.IsCycle := he.map Function.injective_id
  have hesH : eH.support.toFinset = c.support.toFinset := by
    rw [Walk.support_mapLe_eq_support, hes, Walk.support_transfer, hs]
  have hea (x y : V) : eH.toSubgraph.Adj x y ↔ e.toSubgraph.Adj x y := by
    simp only [Walk.adj_toSubgraph_iff_mem_edges, eH, Walk.edges_mapLe_eq_edges]
  have hbetter' :
      c.edges.toFinset ∩ d.edges.toFinset ⊂ c.edges.toFinset ∩ eH.edges.toFinset := by
    simpa only [cJ, dJ, eH, Walk.edges_transfer, Walk.edges_mapLe_eq_edges] using hbetter
  have hfixe : eH.toSubgraph.Adj a b := by
    have hmem : s(a, b) ∈ c.edges.toFinset ∩ d.edges.toFinset := by
      simp only [mem_inter, List.mem_toFinset, ← Walk.adj_toSubgraph_iff_mem_edges]
      exact ⟨hab, hfix⟩
    exact Walk.adj_toSubgraph_iff_mem_edges.mpr
      (List.mem_toFinset.mp (mem_inter.mp (hbetter'.1 hmem)).2)
  have hmE' : eH.edges.toFinset ∈ opts :=
    mem_filter.mpr ⟨mem_univ _, p, eH, heH, hesH, hfixe, ⟨p, q, (hea p q).mpr hepq, hcpq⟩, rfl⟩
  have hle := hmax _ hmE'
  exact ((not_lt_of_ge hle) (hmE.symm ▸ card_lt_card hbetter')).elim

end Overlap

section Lifting

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem mixed_auxiliary_cycle (parity : ParityStmt) {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : OMA.S_opg_chords_of_longest_cycles.IsLongestCycle c)
    (hreg : ∀ x ∈ c.support, G.degree x = 3)
    (A : Finset V) (r : V → V)
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A))) (a : V) (ha : a ∈ A) (haR : a ∈ c.support)
    (hA : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A)
    (hr : ∀ x ∈ c.support.toFinset, r x ∈ c.support.toFinset ∧ r x ∈ A ∧
      K.Reachable x (r x)) :
    let J := c.toSubgraph.spanningCoe ⊔ S
    ∃ (v : V) (d : J.Walk v v), d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      ∃ x ∈ A, ∃ y z, d.toSubgraph.Adj x y ∧ d.toSubgraph.Adj x z ∧
        c.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x z := by
  classical
  dsimp only
  let R := c.support.toFinset
  let J := c.toSubgraph.spanningCoe ⊔ S
  have hE : ∀ e ∈ c.edges, e ∈ J.edgeSet := by
    intro e
    induction e using Sym2.ind with
    | h x y => exact fun h => J.mem_edgeSet.mpr (Or.inl (Walk.adj_toSubgraph_iff_mem_edges.mpr h))
  let w := c.transfer J hE
  have hw := hc.1.transfer hE
  have hwa (x y : V) : w.toSubgraph.Adj x y ↔ c.toSubgraph.Adj x y := by
    simp only [Walk.adj_toSubgraph_iff_mem_edges, w, Walk.edges_transfer]
  have hB : ∀ ⦃x y : V⦄, J.Adj x y → x ∈ A → y ∉ A := by
    rintro x y (hd | hs) hx
    · exact hA hd hx
    · exact (hS.mp hs).2.2.elim (fun h => (h.1 hx).elim) (fun h => h.1)
  have hbase : ∀ ⦃x y : V⦄, J.Adj x y → x ∉ A → y ∉ A → w.toSubgraph.Adj x y := by
    rintro x y (hd | hs) hx hy
    · exact (hwa _ _).mpr hd
    · exact (hS.mp hs).2.2.elim (fun h => (hy h.2.2).elim) (fun h => (hx h.2.2).elim)
  have hdeg x (hx : x ∈ w.support) (hn : x ∉ A) : J.degree x ≤ 3 := by
    have hs : w.support = c.support := Walk.support_transfer _ _
    exact (degree_rim_with_stars hK hc hreg A r hS hr (List.mem_toFinset.mpr (hs ▸ hx)) hn).le
  let c₀ := c.rotate a haR
  have hfix := c₀.toSubgraph_adj_snd (hc.1.rotate haR).not_nil
  rw [show c₀.toSubgraph = c.toSubgraph from c.toSubgraph_rotate haR] at hfix
  obtain ⟨q, hq, hqs, hqa, x, y, hxy, hnxy⟩ :=
    first_alternative_cycle parity hK hc hreg A r hS a ha haR hA hr
  have hinit : ∃ (v : V) (d : J.Walk v v), d.IsCycle ∧ d.support.toFinset = w.support.toFinset ∧
      d.toSubgraph.Adj a c₀.snd ∧ ∃ x y, d.toSubgraph.Adj x y ∧ ¬w.toSubgraph.Adj x y := by
    refine ⟨a, q, hq, ?_, hqa, x, y, hxy, fun h => hnxy ((hwa _ _).mp h)⟩
    simpa only [w, Walk.support_transfer] using hqs
  obtain ⟨v, d, hd, hds, x, hx, y, z, hxy, hxz, hwy, hwz⟩ :=
    mixed_cycle_of_second parity hw A hB hbase hdeg ((hwa _ _).mpr hfix) hinit
  exact ⟨v, d, hd, by simpa only [w, Walk.support_transfer] using hds, x, hx, y, z,
    hxy, hxz, (hwa _ _).mp hwy, fun h => hwz ((hwa _ _).mpr h)⟩

private theorem dropLast_append_walk {G : SimpleGraph V} {a b d : V}
    (p : G.Walk a b) (q : G.Walk b d) :
    (p.append q).support.dropLast = p.support.dropLast ++ q.support.dropLast := by
  rw [Walk.support_append_eq_support_dropLast_append, List.dropLast_append_of_ne_nil
    q.support_ne_nil]

private theorem dropLast_cons_walk {G : SimpleGraph V} {a b d : V}
    (h : G.Adj a b) (p : G.Walk b d) :
    (Walk.cons h p).support.dropLast = a :: p.support.dropLast := by
  simpa using dropLast_append_walk h.toWalk p

private theorem path_dropLast_avoids_end {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) : b ∉ p.support.dropLast := by
  have hn := hp.support_nodup
  rw [← p.dropLast_support_concat, List.nodup_append'] at hn
  exact fun h => hn.2.2 h (by simp)

-- In a replacement, a rim vertex comes from the original segment. An outside
-- vertex belongs to the attachment component of a representative in that segment.
private theorem append_tracked {G J K : SimpleGraph V} (R A : Finset V)
    (hsep : ∀ ⦃x y⦄, x ∈ A → y ∈ A → K.Reachable x y → x = y)
    {a b d : V} (p : J.Walk a b) (q : J.Walk b d) (p' : G.Walk a b) (q' : G.Walk b d)
    (h : (p.append q).support.dropLast.Nodup)
    (hp : p'.support.dropLast.Nodup) (hq : q'.support.dropLast.Nodup)
    (htp : (∀ vertex ∈ p'.support.dropLast, (vertex ∈ R → vertex ∈ p.support.dropLast) ∧
        (vertex ∉ R → ∃ center ∈ p.support.dropLast, center ∈ A ∧ K.Reachable center vertex)))
    (htq : (∀ vertex ∈ q'.support.dropLast, (vertex ∈ R → vertex ∈ q.support.dropLast) ∧
        (vertex ∉ R → ∃ center ∈ q.support.dropLast, center ∈ A ∧ K.Reachable center vertex))) :
    (p'.append q').support.dropLast.Nodup ∧
      (∀ vertex ∈ (p'.append q').support.dropLast, (vertex ∈ R → vertex ∈ (p.append q).support.dropLast) ∧
        (vertex ∉ R → ∃ center ∈ (p.append q).support.dropLast, center ∈ A ∧ K.Reachable center vertex)) := by
  simp only [dropLast_append_walk, List.nodup_append'] at h ⊢
  refine ⟨⟨hp, hq, ?_⟩, ?_⟩
  · intro x hx hy
    by_cases hxR : x ∈ R
    · exact h.2.2 ((htp x hx).1 hxR) ((htq x hy).1 hxR)
    · obtain ⟨s, hs, hsA, hsx⟩ := (htp x hx).2 hxR
      obtain ⟨t, ht, htA, htx⟩ := (htq x hy).2 hxR
      obtain rfl := hsep hsA htA (hsx.trans htx.symm)
      exact h.2.2 hs ht
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨fun hR => List.mem_append_left _ ((htp x hx).1 hR), fun hR => by
        obtain ⟨t, ht, htA, htx⟩ := (htp x hx).2 hR
        exact ⟨t, List.mem_append_left _ ht, htA, htx⟩⟩
    · exact ⟨fun hR => List.mem_append_right _ ((htq x hx).1 hR), fun hR => by
        obtain ⟨t, ht, htA, htx⟩ := (htq x hx).2 hR
        exact ⟨t, List.mem_append_right _ ht, htA, htx⟩⟩

private theorem auxiliary_independent {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    {A : Finset V} {r : V → V}
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    (hA : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A) :
    ∀ ⦃x y : V⦄, (c.toSubgraph.spanningCoe ⊔ S).Adj x y → x ∈ A → y ∉ A := by
  rintro x y (hd | hs) hx
  · exact hA hd hx
  · exact (hS.mp hs).2.2.elim (fun h => (h.1 hx).elim) (fun h => h.1)

private theorem star_reachable {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    {A : Finset V} {r : V → V}
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    {K : SimpleGraph V} (hr : ∀ x ∈ c.support.toFinset, K.Reachable x (r x))
    {x y : V} (h : S.Adj x y) :
    K.Reachable x y := by
  have h := hS.mp h
  rcases h.2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
  · exact hr _ h.1
  · exact (hr _ h.2.1).symm

private theorem lift_two_edges {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : c.IsCycle) (hreg : ∀ x ∈ c.support, G.degree x = 3)
    {a x b : V} (ha : a ∈ c.support) (hx : x ∈ c.support) (hb : b ∈ c.support)
    (hax : a ≠ x) (hxb : x ≠ b) (hab : a ≠ b)
    (h₁ : G.Adj a x ∨ K.Reachable a x)
    (h₂ : G.Adj x b ∨ K.Reachable x b) :
    ∃ p : G.Walk a b, p.IsPath ∧ 2 ≤ p.length ∧
      ((¬ G.Adj a x ∨ ¬ G.Adj x b) → (G.Adj a x ∨ G.Adj x b) → 2 < p.length) ∧
      (∀ v ∈ p.support, (v ∈ c.support → v = a ∨ v = x ∨ v = b) ∧
        (v ∉ c.support → K.Reachable x v)) := by
  classical
  by_cases haxG : G.Adj a x
  · by_cases hxbG : G.Adj x b
    · refine ⟨.cons haxG hxbG.toWalk, ?_, by simp, ?_, ?_⟩
      · simp [Walk.isPath_def, Adj.toWalk, hax, hxb, hab]
      · rintro (hn | hn) <;> contradiction
      · intro v hv
        have hm : v = a ∨ v = x ∨ v = b := by simpa [Adj.toWalk] using hv
        exact ⟨fun _ => hm, fun hn => False.elim (hm.elim (fun e => hn (e ▸ ha))
          (fun h => h.elim (fun e => hn (e ▸ hx)) (fun e => hn (e ▸ hb))))⟩
    · obtain ⟨p, hp, hl, hinside, hr⟩ := outside_path hK hc hreg hx hb hxb
        (h₂.resolve_left hxbG)
      refine ⟨.cons haxG p, ?_, by simp; omega, by simp; omega, ?_⟩
      · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨fun hm => (hinside a hm ha).elim hax hab, hp.support_nodup⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨fun _ => Or.inl rfl, fun hn => (hn ha).elim⟩
        · exact ⟨fun h => Or.inr (hinside _ hv h), fun _ => hr _ hv⟩
  · by_cases hxbG : G.Adj x b
    · have hreach := h₁.resolve_left haxG
      obtain ⟨p, hp, hl, hinside, hr⟩ := outside_path hK hc hreg hx ha hax.symm hreach.symm
      refine ⟨(Walk.cons hxbG.symm p).reverse, ?_, by simp; omega, by simp; omega, ?_⟩
      · apply Walk.IsPath.reverse
        rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨fun hm => (hinside b hm hb).elim hxb.symm hab.symm, hp.support_nodup⟩
      · intro v hv
        rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact ⟨fun _ => Or.inr (Or.inr rfl), fun hn => (hn hb).elim⟩
        · exact ⟨fun h => (hinside _ hv h).elim (fun e => Or.inr (Or.inl e)) Or.inl,
            fun _ => hr _ hv⟩
    · have hreach := h₁.resolve_left haxG
      obtain ⟨p, hp, hl, hinside, hr⟩ := outside_path hK hc hreg ha hb hab
        (hreach.trans (h₂.resolve_left hxbG))
      refine ⟨p, hp, by omega, ?_, fun v hv => ⟨?_, fun _ => hreach.symm.trans (hr _ hv)⟩⟩
      · rintro _ (h | h) <;> contradiction
      · exact fun h => (hinside v hv h).imp_right Or.inr

private theorem lift_through_representative {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : c.IsCycle) (hreg : ∀ x ∈ c.support, G.degree x = 3)
    {A : Finset V} {r : V → V}
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    (hr : ∀ x ∈ c.support.toFinset, K.Reachable x (r x))
    {a x b : V} (ha : a ∈ c.support) (hx : x ∈ c.support) (hb : b ∈ c.support)
    (hxA : x ∈ A) (hab : a ≠ b)
    (h₁ : (c.toSubgraph.spanningCoe ⊔ S).Adj a x)
    (h₂ : (c.toSubgraph.spanningCoe ⊔ S).Adj x b) :
    ∃ p : G.Walk a b, p.IsPath ∧ 2 ≤ p.length ∧
      ((¬ G.Adj a x ∨ ¬ G.Adj x b) → (G.Adj a x ∨ G.Adj x b) → 2 < p.length) ∧
      (∀ vertex ∈ p.support.dropLast, (vertex ∈ c.support.toFinset → vertex ∈ [a, x]) ∧
        (vertex ∉ c.support.toFinset → ∃ center ∈ [a, x], center ∈ A ∧ K.Reachable center vertex)) := by
  have liftEdge (y z : V) (h : (c.toSubgraph.spanningCoe ⊔ S).Adj y z) :
      G.Adj y z ∨ K.Reachable y z :=
    h.elim (fun hd => Or.inl (c.toSubgraph.adj_sub hd)) (fun hs => Or.inr (star_reachable hS hr hs))
  obtain ⟨p, hp, hl, hs, ht⟩ := lift_two_edges hK hc hreg ha hx hb h₁.ne h₂.ne hab
    (liftEdge _ _ h₁) (liftEdge _ _ h₂)
  refine ⟨p, hp, hl, hs, fun v hv => ⟨?_, ?_⟩⟩
  · intro hvR
    rcases (ht v (List.mem_of_mem_dropLast hv)).1 (List.mem_toFinset.mp hvR) with e | e | e
    · simp [e]
    · simp [e]
    · exact False.elim (path_dropLast_avoids_end hp (e ▸ hv))
  · exact fun hn => ⟨x, by simp, hxA,
      (ht v (List.mem_of_mem_dropLast hv)).2 (fun h => hn (List.mem_toFinset.mpr h))⟩

private theorem lift_auxiliary_walk {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : c.IsCycle) (hreg : ∀ x ∈ c.support, G.degree x = 3)
    {A : Finset V} {r : V → V}
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    (hA : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A)
    (hr : ∀ x ∈ c.support.toFinset, K.Reachable x (r x))
    (hsep : ∀ ⦃x y⦄, x ∈ A → y ∈ A →
      K.Reachable x y → x = y)
    {a b : V} (q : (c.toSubgraph.spanningCoe ⊔ S).Walk a b)
    (ha : a ∉ A) (hb : b ∉ A) (hR : q.support ⊆ c.support) (ht : q.IsTrail)
    (hn : q.support.dropLast.Nodup) :
    ∃ p : G.Walk a b, q.length ≤ p.length ∧ p.support.dropLast.Nodup ∧
      (∀ vertex ∈ p.support.dropLast, (vertex ∈ c.support.toFinset → vertex ∈ q.support.dropLast) ∧
        (vertex ∉ c.support.toFinset → ∃ center ∈ q.support.dropLast, center ∈ A ∧ K.Reachable center vertex)) := by
  classical
  generalize hlength : q.length = n
  induction n using Nat.strong_induction_on generalizing a b
  rename_i n ih
  cases q with
  | nil => exact ⟨.nil, by rw [← hlength]; simp, by simp, by simp⟩
  | @cons a x b h₁ q =>
    by_cases hxA : x ∈ A
    · cases q with
      | nil => exact (hb hxA).elim
      | @cons _ y _ h₂ q =>
        have hR' : q.support ⊆ c.support := fun _ h =>
          hR (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        have hay : a ≠ y := by
          rintro rfl
          have hne := (List.nodup_cons.mp ht.edges_nodup).1
          exact hne (List.mem_cons.mpr (Or.inl (Sym2.eq_swap)))
        obtain ⟨s, hs, hlen, _, htrack⟩ := lift_through_representative hK hc hreg hS hr
          (hR (by simp)) (hR (by simp)) (hR' q.start_mem_support) hxA hay h₁ h₂
        let t := Walk.cons h₁ h₂.toWalk
        have htq : (t.append q).support.dropLast.Nodup := hn
        have hyA := auxiliary_independent hS hA h₂ hxA
        have hqN := (List.nodup_append'.mp ((dropLast_append_walk t q) ▸ htq)).2.1
        have hlt : q.length < n := by
          simp only [Walk.length_cons] at hlength
          omega
        obtain ⟨p, hp, hpN, hpT⟩ := ih q.length hlt q hyA hb hR'
          ht.of_cons.of_cons hqN rfl
        have hsT : (∀ vertex ∈ s.support.dropLast, (vertex ∈ c.support.toFinset → vertex ∈ t.support.dropLast) ∧
        (vertex ∉ c.support.toFinset → ∃ center ∈ t.support.dropLast, center ∈ A ∧ K.Reachable center vertex)) := by simpa [t, Adj.toWalk] using htrack
        refine ⟨s.append p, ?_, append_tracked _ _ hsep t q s p htq
          (hs.support_nodup.sublist (List.dropLast_sublist _)) hpN hsT hpT⟩
        rw [← hlength]
        simp only [Walk.length_append, Walk.length_cons]
        omega
    · have h₁G : G.Adj a x := by
        rcases h₁ with hd | hs
        · exact c.toSubgraph.adj_sub hd
        · exact (hS.mp hs).2.2.elim (fun h => (hxA h.2.2).elim) (fun h => (ha h.2.2).elim)
      have hR' : q.support ⊆ c.support := fun _ h => hR (List.mem_cons_of_mem _ h)
      rw [dropLast_cons_walk] at hn
      have hlt : q.length < n := by
        simp only [Walk.length_cons] at hlength
        omega
      obtain ⟨p, hp, hpN, hpT⟩ := ih q.length hlt q hxA hb hR'
        ht.of_cons (List.nodup_cons.mp hn).2 rfl
      have hsT : (∀ vertex ∈ h₁G.toWalk.support.dropLast, (vertex ∈ c.support.toFinset → vertex ∈ h₁.toWalk.support.dropLast) ∧
        (vertex ∉ c.support.toFinset → ∃ center ∈ h₁.toWalk.support.dropLast, center ∈ A ∧ K.Reachable center vertex)) := by
        simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.dropLast_cons_cons,
          List.dropLast_singleton, List.mem_singleton]
        rintro _ rfl
        exact ⟨fun _ => rfl, fun hn => False.elim (hn (List.mem_toFinset.mpr (hR (by simp))))⟩
      have htq : (h₁.toWalk.append q).support.dropLast.Nodup := by
        change (Walk.cons h₁ q).support.dropLast.Nodup
        exact dropLast_cons_walk h₁ q ▸ hn
      refine ⟨h₁G.toWalk.append p, ?_, append_tracked _ _ hsep h₁.toWalk q h₁G.toWalk p htq
        (by simp [Adj.toWalk]) hpN hsT hpT⟩
      rw [← hlength]
      simp only [Walk.length_append, Adj.toWalk, Walk.length_cons, Walk.length_nil, Nat.zero_add]
      omega

private theorem longer_cycle_of_mixed {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : IsLongestCycle c) (hreg : ∀ x ∈ c.support, G.degree x = 3)
    (hchord : ¬ HasChord c) {A : Finset V} {r : V → V}
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    (hA : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A)
    (hr : ∀ x ∈ c.support.toFinset, K.Reachable x (r x))
    (hsep : ∀ ⦃x y⦄, x ∈ A → y ∈ A →
      K.Reachable x y → x = y)
    {v : V} {d : (c.toSubgraph.spanningCoe ⊔ S).Walk v v}
    (hd : d.IsCycle) (hds : d.support.toFinset = c.support.toFinset)
    {x y z : V} (hx : x ∈ A) (hxy : d.toSubgraph.Adj x y) (hxz : d.toSubgraph.Adj x z)
    (hry : c.toSubgraph.Adj x y) (hrz : ¬c.toSubgraph.Adj x z) :
    ∃ p : G.Walk y y, p.IsCycle ∧ c.length < p.length := by
  classical
  obtain ⟨w, hw, hws, hwe⟩ := orient_through_edge hd hxy.symm
  have hwR : w.support.toFinset = c.support.toFinset := by
    refine Eq.trans ?_ hds
    ext t
    simp only [List.mem_toFinset, ← Walk.mem_verts_toSubgraph, hwe]
  have hl : w.length = c.length := by rw [← rim_card hw, ← rim_card hc.1, hwR]
  have hwL := hw.three_le_length
  have hz : w.getVert 2 = z := by
    have hn : z ∈ w.toSubgraph.neighborSet (w.getVert 1) := by
      change w.toSubgraph.Adj w.snd z
      rw [hws, hwe]
      exact hxz
    rw [hw.neighborSet_toSubgraph_internal (i := 1) (by decide) (by omega)] at hn
    have hzy : z ≠ y := fun e => hrz (e ▸ hry)
    exact (by simpa [hzy] using hn : z = w.getVert 2).symm
  cases w with
  | nil => simp at hwL
  | @cons _ a _ h₁ q =>
    simp only [Walk.snd_cons] at hws
    subst a
    cases q with
    | nil => simp at hwL
    | @cons _ b _ h₂ q =>
      simp at hz
      subst b
      have hR : (Walk.cons h₁ (Walk.cons h₂ q)).support ⊆ c.support := fun _ ht =>
        List.mem_toFinset.mp (hwR ▸ List.mem_toFinset.mpr ht)
      have hqR : q.support ⊆ c.support := fun _ ht =>
        hR (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      have hyA := auxiliary_independent hS hA h₁.symm hx
      have hzA := auxiliary_independent hS hA h₂ hx
      have hyz : y ≠ z := fun e => hrz (e ▸ hry)
      have hzG : ¬ G.Adj x z := fun h => hchord ⟨x, z, h, hR (by simp),
        hqR q.start_mem_support, fun he => hrz (Walk.adj_toSubgraph_iff_mem_edges.mpr he)⟩
      obtain ⟨s, hs, _, hsl, hsT⟩ := lift_through_representative hK hc.1 hreg hS hr
        (hR (by simp)) (hR (by simp)) (hqR q.start_mem_support) hx hyz h₁ h₂
      let t := Walk.cons h₁ h₂.toWalk
      have hn : (t.append q).support.dropLast.Nodup := hw.nodup_dropLast_support
      have hqN := (List.nodup_append'.mp ((dropLast_append_walk t q) ▸ hn)).2.1
      obtain ⟨p, hp, hpN, hpT⟩ := lift_auxiliary_walk hK hc.1 hreg hS hA hr hsep q hzA hyA hqR
        hw.isTrail.of_cons.of_cons hqN
      have hsT' : (∀ vertex ∈ s.support.dropLast, (vertex ∈ c.support.toFinset → vertex ∈ t.support.dropLast) ∧
        (vertex ∉ c.support.toFinset → ∃ center ∈ t.support.dropLast, center ∈ A ∧ K.Reachable center vertex)) := by simpa [t, Adj.toWalk] using hsT
      have hnodup := (append_tracked _ _ hsep t q s p hn
        (hs.support_nodup.sublist (List.dropLast_sublist _)) hpN hsT' hpT).1
      have hgain := hsl (Or.inr hzG) (Or.inl (c.toSubgraph.adj_sub hry.symm))
      have hlen : c.length < (s.append p).length := by
        rw [Walk.length_append, ← hl]
        simp only [Walk.length_cons]
        omega
      refine ⟨s.append p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by omega⟩, hlen⟩
      have hnonempty : ¬ (s.append p).Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
      have htail := (s.append p).tail_support_perm_dropLast_support.nodup_iff.mpr hnodup
      rw [← Walk.cons_support_tail hnonempty] at htail
      exact Walk.IsPath.mk' htail

end Lifting

private theorem cubic_dominated : TransversalStmt → ParityStmt →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (u : V) (c : G.Walk u u), RimReach c → (∀ x ∈ c.support, G.degree x = 3) →
      IsLongestCycle c →
      (∀ x ∈ c.support, ∃ y : V, G.Adj x y ∧ y ∉ c.support) →
      HasChord c := by
  intro transversal parity V _ _ G _ u c hk hreg hc hout
  classical
  by_contra hchord
  let R := c.support.toFinset
  let K : SimpleGraph V := {
    Adj x y := G.Adj x y ∧ ¬ (x ∈ R ∧ y ∈ R)
    symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hK : ∀ ⦃x y : V⦄, K.Adj x y ↔ G.Adj x y ∧ ¬ (x ∈ R ∧ y ∈ R) :=
    fun _ _ => Iff.rfl
  obtain ⟨A, hAR, hunique, hA⟩ := transversal V K.ConnectedComponent G u c
    K.connectedComponentMk hc.1 (fun x hx => three_in_class hk hK hc.1 hout x hx)
  let r (x : V) := if hx : x ∈ c.support then (hunique x hx).choose else x
  have hr (x : V) (hx : x ∈ R) : r x ∈ R ∧ r x ∈ A ∧ K.Reachable x (r x) := by
    have h := List.mem_toFinset.mp hx
    have hspec := (hunique x h).choose_spec.1
    rw [show r x = (hunique x h).choose from dif_pos h]
    exact ⟨List.mem_toFinset.mpr (hAR _ hspec.1), hspec.1,
      ConnectedComponent.exact hspec.2.symm⟩
  have hsep : ∀ ⦃x y : V⦄, x ∈ A → y ∈ A → K.Reachable x y → x = y := by
    intro x y hx hy hxy
    have hun := (hunique x (hAR x hx)).choose_spec.2
    exact (hun x ⟨hx, rfl⟩).trans (hun y ⟨hy, ConnectedComponent.sound hxy.symm⟩).symm
  obtain ⟨a, ha, _⟩ := (hunique u c.start_mem_support).exists
  let S : SimpleGraph V := {
    Adj x y := x ∈ R ∧ y ∈ R ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A))
    symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
    loopless := ⟨fun _ h => h.2.2.elim (fun h => h.1 h.2.2) (fun h => h.1 h.2.2)⟩ }
  have hS : ∀ ⦃x y : V⦄, S.Adj x y ↔ x ∈ R ∧ y ∈ R ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)) := fun _ _ => Iff.rfl
  obtain ⟨v, d, hd, hds, x, hx, y, z, hxy, hxz, hry, hrz⟩ :=
    mixed_auxiliary_cycle parity hK hc hreg A r hS a ha (hAR _ ha) hA hr
  obtain ⟨p, hp, hlen⟩ := longer_cycle_of_mixed hK hc hreg hchord hS hA
    (fun x hx => (hr x hx).2.2) hsep hd hds hx hxy hxz hry hrz
  exact (not_lt_of_ge (hc.2 y p hp)) hlen

end OMA.ChordsThomassen

namespace OMA.ChordsTransversal

open scoped BigOperators
open Finset SimpleGraph

private abbrev Chain (V : Type) := Finset V → ZMod 2

section Chains

variable {V : Type} [DecidableEq V]

private def link (v : V) (z : Chain V) : Chain V :=
  fun s => if v ∈ s then 0 else z (insert v s)

private def cone (v : V) (z : Chain V) : Chain V :=
  fun s => if v ∈ s then z (s.erase v) else 0

private def boundary (U : Finset V) (z : Chain V) : Chain V :=
  fun s => ∑ v ∈ U, link v z s

private theorem eq_add_self_zero (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem sum_cancel_pairs {α : Type} [DecidableEq α] (s : Finset α)
    (f : α → α → ZMod 2) (hd : ∀ a ∈ s, f a a = 0)
    (hs : ∀ a ∈ s, ∀ b ∈ s, f a b = f b a) :
    ∑ a ∈ s, ∑ b ∈ s, f a b = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, hd a (mem_insert_self _ _), zero_add]
    simp_rw [sum_insert ha]
    rw [sum_add_distrib, ih (fun b hb => hd b (mem_insert_of_mem hb))
      (fun b hb c hc => hs b (mem_insert_of_mem hb) c (mem_insert_of_mem hc)), add_zero]
    have he : ∑ b ∈ s, f b a = ∑ b ∈ s, f a b :=
      sum_congr rfl fun b hb => hs b (mem_insert_of_mem hb) a (mem_insert_self _ _)
    rw [he, eq_add_self_zero]

private theorem link_comm (v w : V) (z : Chain V) :
    link v (link w z) = link w (link v z) := by
  funext s
  by_cases hv : v ∈ s <;> by_cases hw : w ∈ s <;>
    simp [link, hv, hw, mem_insert, eq_comm (a := v), insert_comm v w]

private theorem link_boundary (U : Finset V) (v : V) (z : Chain V) :
    link v (boundary U z) = boundary U (link v z) := by
  funext s
  change link v (boundary U z) s = ∑ w ∈ U, link w (link v z) s
  trans ∑ w ∈ U, link v (link w z) s
  · by_cases hv : v ∈ s <;> simp [link, boundary, hv]
  · exact sum_congr rfl fun w _ => congrFun (link_comm v w z) s

private theorem boundary_boundary (U : Finset V) (z : Chain V) :
    boundary U (boundary U z) = 0 := by
  funext s
  simp only [boundary, link_boundary]
  change (∑ v ∈ U, ∑ w ∈ U, link w (link v z) s) = 0
  apply sum_cancel_pairs
  · intro v _
    by_cases hv : v ∈ s <;> simp [link, hv]
  · intro v _ w _
    rw [link_comm]

private theorem boundary_add (U : Finset V) (z w : Chain V) :
    boundary U (z + w) = boundary U z + boundary U w := by
  funext s
  simp [boundary, link, Pi.add_apply, ← sum_add_distrib, apply_ite₂]

private theorem boundary_cone (U : Finset V) {v : V} (hv : v ∈ U) (z : Chain V) :
    boundary U (cone v z) = z + cone v (boundary U z) := by
  funext s
  by_cases hvs : v ∈ s
  · simp only [Pi.add_apply, boundary, cone, hvs, if_true]
    rw [← sum_erase_add _ _ hv, ← sum_erase_add (f := fun w => link w z (s.erase v)) _ hv]
    simp only [link, hvs, if_true, notMem_erase, if_false, insert_erase hvs, add_zero]
    rw [add_left_comm, eq_add_self_zero, add_zero]
    apply sum_congr rfl
    intro w hw
    have e := (mem_erase.mp hw).1
    have hwi : w ∈ s.erase v ↔ w ∈ s := by simp [mem_erase, e]
    simp only [hwi]
    by_cases hws : w ∈ s
    · simp [hws]
    · have hvi : v ∈ insert w s := mem_insert_of_mem hvs
      simp only [hws, if_false, cone, hvi, if_true]
      exact congrArg z (erase_insert_of_ne e)
  · simp only [Pi.add_apply, cone, hvs, if_false, add_zero, boundary]
    refine (sum_eq_single_of_mem v hv (fun w _ hw => ?_)).trans ?_
    · simp [link, cone, hvs, Ne.symm hw]
    · simp [link, cone, hvs]

private def Supported (G : SimpleGraph V) (W : Finset V) (k : ℕ) (z : Chain V) : Prop :=
  ∀ s, z s ≠ 0 → s ⊆ W ∧ s.card = k ∧ G.IsIndepSet (s : Set V)

omit [DecidableEq V] in
private theorem Supported.mono {G : SimpleGraph V} {W T : Finset V} {k : ℕ} {z : Chain V}
    (h : Supported G W k z) (hWT : W ⊆ T) : Supported G T k z := by
  intro s hs
  obtain ⟨hsub, hcard, hi⟩ := h s hs
  exact ⟨hsub.trans hWT, hcard, hi⟩

omit [DecidableEq V] in
private theorem Supported.add {G : SimpleGraph V} {W : Finset V} {k : ℕ} {z w : Chain V}
    (hz : Supported G W k z) (hw : Supported G W k w) : Supported G W k (z + w) := by
  intro s hs
  by_cases h : z s = 0
  · exact hw s (by simpa [h] using hs)
  · exact hz s h

private theorem Supported.boundaryFaces {G : SimpleGraph V} {W U : Finset V} {k : ℕ} {z : Chain V}
    (hz : Supported G W (k + 1) z) : Supported G W k (boundary U z) := by
  intro s hs
  obtain ⟨v, _, hv⟩ : ∃ v ∈ U, link v z s ≠ 0 := by
    by_contra! h
    exact hs (sum_eq_zero h)
  have hvs : v ∉ s := fun h => hv (by simp [link, h])
  obtain ⟨hsub, hk, hi⟩ := hz (insert v s) (by simpa [link, hvs] using hv)
  rw [card_insert_of_notMem hvs] at hk
  exact ⟨(subset_insert _ _).trans hsub, Nat.succ.inj hk,
    hi.mono (by simp)⟩

private def away (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (v : V) :=
  W.filter fun w => w ≠ v ∧ ¬ G.Adj v w

private theorem Supported.linkFaces {G : SimpleGraph V} [DecidableRel G.Adj] {W : Finset V}
    {k : ℕ} {z : Chain V} (hz : Supported G W (k + 1) z) (v : V) :
    Supported G (away G W v) k (link v z) := by
  intro s hs
  have hvs : v ∉ s := fun h => hs (by simp [link, h])
  obtain ⟨hsub, hk, hi⟩ := hz (insert v s) (by simpa [link, hvs] using hs)
  rw [card_insert_of_notMem hvs] at hk
  refine ⟨?_, Nat.succ.inj hk, hi.mono (by simp)⟩
  intro w hw
  have hne : w ≠ v := fun e => hvs (e ▸ hw)
  exact mem_filter.mpr ⟨hsub (mem_insert_of_mem hw), hne,
    hi (mem_insert_self _ _) (mem_insert_of_mem hw) hne.symm⟩

private theorem Supported.coneFaces {G : SimpleGraph V} [DecidableRel G.Adj] {W : Finset V}
    {k : ℕ} {z : Chain V} {v : V} (hv : v ∈ W) (hz : Supported G W k z)
    (hcompat : ∀ s, z s ≠ 0 → ∀ w ∈ s, ¬ G.Adj v w) :
    Supported G W (k + 1) (cone v z) := by
  intro s hs
  have hvs : v ∈ s := by by_contra h; exact hs (by simp [cone, h])
  have hzs : z (s.erase v) ≠ 0 := by simpa [cone, hvs] using hs
  obtain ⟨hsub, hk, hi⟩ := hz (s.erase v) hzs
  have hrew : insert v (s.erase v) = s := insert_erase hvs
  refine ⟨?_, by rw [← hrew, card_insert_of_notMem (notMem_erase _ _), hk], ?_⟩
  · rw [← hrew, insert_subset_iff]
    exact ⟨hv, hsub⟩
  · intro x hx y hy hxy hadj
    have splitMem : ∀ {w}, w ∈ s → w = v ∨ w ∈ s.erase v := by
      intro w hw
      by_cases h : w = v
      · exact Or.inl h
      · exact Or.inr (mem_erase.mpr ⟨h, hw⟩)
    rcases splitMem hx with rfl | hx'
    · rcases splitMem hy with rfl | hy'
      · exact hxy rfl
      · exact hcompat _ hzs _ hy' hadj
    · rcases splitMem hy with rfl | hy'
      · exact hcompat _ hzs _ hx' hadj.symm
      · exact hi hx' hy' hxy hadj

private theorem Supported.coneAway {G : SimpleGraph V} [DecidableRel G.Adj] {W : Finset V}
    {k : ℕ} {z : Chain V} {v : V} (hv : v ∈ W) (hz : Supported G (away G W v) k z) :
    Supported G W (k + 1) (cone v z) :=
  Supported.coneFaces hv (hz.mono (filter_subset _ _))
    (fun s hs _ hw => (mem_filter.mp ((hz s hs).1 hw)).2.2)

omit [DecidableEq V] in
private theorem Supported.avoids {G : SimpleGraph V} {W : Finset V} {k : ℕ} {z : Chain V}
    (hz : Supported G W k z) {v : V} (hv : v ∉ W) :
    ∀ s, v ∈ s → z s = 0 := by
  intro s hs
  by_contra h
  exact hv ((hz s h).1 hs)

private theorem Supported.eraseFaces {G : SimpleGraph V} {W : Finset V} {k : ℕ} {z : Chain V}
    (hz : Supported G W k z) (v : V) (h : link v z = 0) :
    Supported G (W.erase v) k z := by
  intro s hs
  have hn : v ∉ s := by
    intro hm
    have := congrFun h (s.erase v)
    exact hs (by simpa [link, insert_erase hm] using this)
  obtain ⟨hsub, hk, hi⟩ := hz s hs
  exact ⟨fun w hw => mem_erase.mpr ⟨fun e => hn (e ▸ hw), hsub hw⟩, hk, hi⟩

private theorem link_cone {v : V} (z : Chain V) (hz : ∀ s, v ∈ s → z s = 0) :
    link v (cone v z) = z := by
  funext s
  by_cases h : v ∈ s <;> simp [link, cone, h, hz]

private theorem link_add (v : V) (z w : Chain V) :
    link v (z + w) = link v z + link v w := by
  funext s
  by_cases h : v ∈ s <;> simp [link, h]

end Chains

section Filling

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {U W : Finset V}

private theorem away_subset (v : V) : away G W v ⊆ W := filter_subset _ _

private theorem notMem_away (v : V) : v ∉ away G W v := by simp [away]

private theorem cone_fills {v : V} (hv : v ∈ U) {z : Chain V}
    (hcycle : boundary U z = 0) :
    boundary U (cone v z) = z := by
  rw [boundary_cone U hv z, hcycle]
  have h : cone v (0 : Chain V) = 0 := by funext s; simp [cone]
  rw [h, add_zero]

omit [DecidableEq V] in
private theorem chain_add_self (z : Chain V) : z + z = 0 := by
  funext s
  exact eq_add_self_zero (z s)

/-- Fill the link at a vertex and subtract the boundary of its cone.
The resulting cycle is supported with that vertex deleted. -/
private theorem remove_vertex {k : ℕ} {v : V} (hv : v ∈ W)
    {z y : Chain V} (hz : Supported G W (k + 1) z) (hc : boundary U z = 0)
    (hy : Supported G (away G W v) (k + 1) y) (hb : boundary U y = link v z) :
    ∃ p w : Chain V, Supported G W (k + 2) p ∧
      Supported G (W.erase v) (k + 1) w ∧ boundary U w = 0 ∧ boundary U p + w = z := by
  let p := cone v y
  let w := z + boundary U p
  have hp : Supported G W (k + 2) p := Supported.coneAway hv hy
  have hc' : link v (boundary U p) = link v z := by
    rw [link_boundary, show link v p = y from link_cone y (hy.avoids (notMem_away v)), hb]
  have hlink : link v w = 0 := by
    rw [show w = z + boundary U p from rfl, link_add, hc', chain_add_self]
  refine ⟨p, w, hp, (hz.add hp.boundaryFaces).eraseFaces v hlink, ?_, ?_⟩
  · rw [show w = z + boundary U p from rfl, boundary_add, hc, boundary_boundary, add_zero]
  · rw [show w = z + boundary U p from rfl, add_comm z, ← add_assoc, chain_add_self, zero_add]

private theorem away_card (hWU : W ⊆ U) {v : V}
    (hdegree : (U.filter (G.Adj v)).card ≤ 2) :
    W.card ≤ (away G W v).card + 3 := by
  let B := insert v (U.filter (G.Adj v))
  have hB : B.card ≤ 3 := (card_insert_le _ _).trans (by omega)
  have he : W \ B = away G W v := by
    ext x
    by_cases hw : x ∈ W
    · simp [B, away, hw, hWU hw, not_or]
    · simp [away, hw]
  rw [← he]
  exact (card_le_card_sdiff_add_card (s := W) (t := B)).trans (Nat.add_le_add_left hB _)

private theorem fill_empty_faces {z : Chain V} (hWU : W ⊆ U) (hne : W.Nonempty)
    (hz : Supported G W 0 z) (hc : boundary U z = 0) :
    ∃ p, Supported G W 1 p ∧ boundary U p = z := by
  obtain ⟨a, ha⟩ := hne
  have hs : Supported G (away G W a) 0 z := by
    intro s hn
    obtain ⟨_, hk, hi⟩ := hz s hn
    rw [card_eq_zero.mp hk]
    exact ⟨empty_subset _, rfl, by simp⟩
  exact ⟨cone a z, Supported.coneAway ha hs,
    cone_fills (hWU ha) hc⟩

/-- On each nonempty proper subset of the cycle one can choose a vertex
with at most one neighbor in the subset. -/
private theorem fill_proper
    (hdegree : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ 2)
    (hleaf : ∀ W ⊂ U, W.Nonempty → ∃ a ∈ W, ∃ b ∈ W, ∀ x ∈ W, G.Adj a x → x = b) :
    ∀ (k : ℕ) (W : Finset V), W ⊂ U → 3 * k + 1 ≤ W.card →
      ∀ z, Supported G W k z → boundary U z = 0 →
      ∃ p, Supported G W (k + 1) p ∧ boundary U p = z := by
  intro k
  induction k with
  | zero =>
    intro W hW hn z hz hc
    exact fill_empty_faces hW.le (card_pos.mp (by omega)) hz hc
  | succ k ih =>
    intro W hW hn z hz hc
    obtain ⟨a, ha, b, hb, hnear⟩ := hleaf W hW (card_pos.mp (by omega))
    have hw := away_card (G := G) hW.le (hdegree b (hW.le hb))
    obtain ⟨y, hy, hby⟩ := ih (away G W b) (Finset.ssubset_of_subset_of_ssubset (away_subset b) hW)
      (by omega) (link b z) (hz.linkFaces b) (by rw [← link_boundary, hc]; funext s; simp [link])
    obtain ⟨p, w, hp, hws, hwc, he⟩ := remove_vertex hb hz hc hy hby
    have hq : Supported G W (k + 2) (cone a w) :=
      Supported.coneFaces ha (hws.mono (erase_subset _ _)) fun s hs x hx hax =>
        (mem_erase.mp ((hws s hs).1 hx)).1 (hnear x (erase_subset _ _ ((hws s hs).1 hx)) hax)
    exact ⟨p + cone a w, hp.add hq, by rw [boundary_add, cone_fills (hW.le ha) hwc, he]⟩

private theorem fill_cycle
    (hdegree : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ 2)
    (hleaf : ∀ W ⊂ U, W.Nonempty → ∃ a ∈ W, ∃ b ∈ W, ∀ x ∈ W, G.Adj a x → x = b)
    {k : ℕ} (hWU : W ⊆ U) (hn : 3 * k + 2 ≤ W.card)
    {z : Chain V} (hz : Supported G W k z) (hc : boundary U z = 0) :
    ∃ p, Supported G W (k + 1) p ∧ boundary U p = z := by
  have fill := fill_proper hdegree hleaf
  by_cases he : W = U
  · subst W
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < U.card by omega)
    cases k with
    | zero => exact fill_empty_faces (Subset.refl _) ⟨a, ha⟩ hz hc
    | succ k =>
      have hw := away_card (G := G) (Subset.refl U) (hdegree a ha)
      have herase : U.erase a ⊂ U := erase_ssubset ha
      have haway : away G U a ⊆ U.erase a :=
        fun x hx => mem_erase.mpr ⟨(mem_filter.mp hx).2.1, (mem_filter.mp hx).1⟩
      obtain ⟨y, hy, hby⟩ := fill k (away G U a) (Finset.ssubset_of_subset_of_ssubset haway herase)
        (by omega) (link a z) (hz.linkFaces a) (by rw [← link_boundary, hc]; funext s; simp [link])
      obtain ⟨p, w, hp, hws, hwc, he'⟩ := remove_vertex ha hz hc hy hby
      obtain ⟨q, hq, hq'⟩ := fill (k + 1) (U.erase a) herase
        (by have := card_erase_add_one ha; omega) w hws hwc
      exact ⟨p + q, hp.add (hq.mono (erase_subset _ _)), by rw [boundary_add, hq', he']⟩
  · exact fill k W (ssubset_of_subset_of_ne hWU he) (by omega) z hz hc

end Filling

section ColorChains

variable {V ι : Type} [DecidableEq V] [DecidableEq ι]
variable {G : SimpleGraph V} {U : Finset V}

private def classVertices (U : Finset V) (cls : V → ι) (J : Finset ι) : Finset V :=
  U.filter fun x => cls x ∈ J

omit [DecidableEq V] in
private theorem classVertices_mono (cls : V → ι) {I J : Finset ι} (h : I ⊆ J) :
    classVertices U cls I ⊆ classVertices U cls J :=
  fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, h (mem_filter.mp hx).2⟩

private theorem classVertices_card (cls : V → ι) (J : Finset ι)
    (hsize : ∀ j ∈ J, 3 ≤ (U.filter fun x => cls x = j).card) :
    3 * J.card ≤ (classVertices U cls J).card := by
  classical
  have he : J.biUnion (fun j => U.filter fun x => cls x = j) = classVertices U cls J := by
    ext x
    simp [classVertices, and_comm]
  rw [← he, card_biUnion]
  · simpa [Nat.mul_comm] using
      (sum_le_sum hsize : (∑ j ∈ J, 3) ≤ ∑ j ∈ J, (U.filter fun x => cls x = j).card)
  · intro j _ l _ hjl
    exact disjoint_left.mpr fun x hx hy => hjl ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

private def unitChain : Chain V := fun s => if s = ∅ then 1 else 0

private theorem unitChain_supported (W : Finset V) : Supported G W 0 unitChain := by
  intro s hs
  have he : s = ∅ := by by_contra h; exact hs (by simp [unitChain, h])
  subst s
  exact ⟨empty_subset _, rfl, by simp⟩

private theorem boundary_unitChain : boundary U (unitChain : Chain V) = 0 := by
  funext s
  simp [boundary, link, unitChain]

private theorem boundary_sum {α : Type} (S : Finset α) (F : α → Chain V) :
    boundary U (∑ i ∈ S, F i) = ∑ i ∈ S, boundary U (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => funext s; simp [boundary, link]
  | @insert a S ha ih => simp [sum_insert ha, boundary_add, ih]

private theorem Supported.sumFaces {α : Type} {W : Finset V} {k : ℕ}
    (S : Finset α) (F : α → Chain V) (hF : ∀ i ∈ S, Supported G W k (F i)) :
    Supported G W k (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Supported]
  | @insert a S ha ih =>
    rw [sum_insert ha]
    exact (hF a (mem_insert_self _ _)).add (ih fun i hi => hF i (mem_insert_of_mem hi))

private def faces (F : Finset ι → Chain V) (J : Finset ι) : Chain V :=
  ∑ j ∈ J, F (J.erase j)

omit [DecidableEq V] in
private theorem faces_faces (F : Finset ι → Chain V) (J : Finset ι) :
    faces (faces F) J = 0 := by
  funext s
  simp only [faces, Finset.sum_apply, Pi.zero_apply]
  trans ∑ j ∈ J, ∑ l ∈ J, if j = l then 0 else F ((J.erase j).erase l) s
  · apply sum_congr rfl
    intro j hj
    rw [← sum_erase_add (f := fun l => if j = l then 0 else F ((J.erase j).erase l) s) _ hj]
    simp only [if_true, add_zero]
    apply sum_congr rfl
    intro l hl
    simp [Ne.symm (mem_erase.mp hl).1]
  · apply sum_cancel_pairs
    · simp
    · intro a _ b _
      by_cases h : a = b
      · simp [h]
      · simp only [h, Ne.symm h, if_false]
        congr 1
        ext x
        simp only [mem_erase]
        tauto

private structure Assembly (G : SimpleGraph V) (U : Finset V) (cls : V → ι)
    (K : Finset ι) (n : ℕ) (F : Finset ι → Chain V) : Prop where
  empty : F ∅ = unitChain
  supported : ∀ J ⊆ K, J.card ≤ n → Supported G (classVertices U cls J) J.card (F J)
  boundary_eq : ∀ J ⊆ K, J.card ≤ n → boundary U (F J) = faces F J

/-- Fill the boundary prescribed by the already constructed chains for proper faces. -/
private theorem assemble (cls : V → ι) (K : Finset ι)
    (hsize : ∀ j ∈ K, 3 ≤ (U.filter fun x => cls x = j).card)
    (fill : ∀ (k : ℕ) (W : Finset V), W ⊆ U → 3 * k + 2 ≤ W.card →
      ∀ z, Supported G W k z → boundary U z = 0 →
      ∃ p, Supported G W (k + 1) p ∧ boundary U p = z) :
    ∀ n, ∃ F, Assembly G U cls K n F := by
  classical
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ => unitChain, rfl, ?_, ?_⟩
    · intro J _ hJ
      have he : J = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hJ)
      subst J
      exact unitChain_supported _
    · intro J _ hJ
      have he : J = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hJ)
      simp [he, faces, boundary_unitChain]
  | succ n ih =>
    obtain ⟨F, hF⟩ := ih
    have extend (J : Finset ι) (hJ : J ⊆ K ∧ J.card = n + 1) :
        ∃ p, Supported G (classVertices U cls J) J.card p ∧ boundary U p = faces F J := by
      obtain ⟨hsub, hcard⟩ := hJ
      have hl := classVertices_card (U := U) cls J fun j hj => hsize j (hsub hj)
      have hd : ∀ j ∈ J, (J.erase j).card = n := by
        intro j hj
        have := card_erase_add_one hj
        omega
      have hs : Supported G (classVertices U cls J) n (faces F J) := by
        apply Supported.sumFaces
        intro j hj
        have h := hF.supported (J.erase j) ((erase_subset _ _).trans hsub) (hd j hj).le
        rw [hd j hj] at h
        exact h.mono (classVertices_mono cls (erase_subset _ _))
      have hc : boundary U (faces F J) = 0 := by
        unfold faces
        rw [boundary_sum, ← faces_faces F J]
        unfold faces
        exact sum_congr rfl fun j hj =>
          hF.boundary_eq (J.erase j) ((erase_subset _ _).trans hsub) (hd j hj).le
      rw [hcard]
      exact fill n (classVertices U cls J) (filter_subset _ _) (by omega) _ hs hc
    let F' : Finset ι → Chain V := fun J =>
      if h : J ⊆ K ∧ J.card = n + 1 then (extend J h).choose else F J
    have hold (J : Finset ι) (h : J.card ≤ n) : F' J = F J := by
      exact dif_neg (fun H => by omega)
    have hfaces (J : Finset ι) (h : J.card ≤ n + 1) : faces F' J = faces F J := by
      apply sum_congr rfl
      intro j hj
      apply hold
      have := card_erase_add_one hj
      omega
    refine ⟨F', (hold ∅ (by simp)).trans hF.empty, ?_, ?_⟩
    · intro J hsub hcard
      by_cases h : J.card ≤ n
      · rw [hold J h]
        exact hF.supported J hsub h
      · have he : J ⊆ K ∧ J.card = n + 1 := ⟨hsub, by omega⟩
        simpa [F', dif_pos he] using (extend J he).choose_spec.1
    · intro J hsub hcard
      rw [hfaces J hcard]
      by_cases h : J.card ≤ n
      · rw [hold J h]
        exact hF.boundary_eq J hsub h
      · have he : J ⊆ K ∧ J.card = n + 1 := ⟨hsub, by omega⟩
        simpa [F', dif_pos he] using (extend J he).choose_spec.2

end ColorChains

section ColorEvaluation

variable {V ι : Type} [DecidableEq V] [DecidableEq ι]
variable {G : SimpleGraph V} {U : Finset V}

/-- Evaluate on the faces containing each color of J exactly once. -/
private def colorEval (U : Finset V) (cls : V → ι) (J : Finset ι) (z : Chain V) : ZMod 2 :=
  ∑ s ∈ U.powerset with s.card = J.card ∧ s.image cls = J, z s

omit [DecidableEq V] in
private theorem colorEval_sum (cls : V → ι) (J : Finset ι) {α : Type}
    (S : Finset α) (F : α → Chain V) :
    colorEval U cls J (∑ i ∈ S, F i) = ∑ i ∈ S, colorEval U cls J (F i) := by
  simp only [colorEval, Finset.sum_apply]
  rw [sum_comm]

omit [DecidableEq V] in
private theorem colorEval_other (cls : V → ι) {I J : Finset ι} {z : Chain V} {k : ℕ}
    (hz : Supported G (classVertices U cls I) k z) (h : ¬ J ⊆ I) :
    colorEval U cls J z = 0 := by
  apply sum_eq_zero
  intro s hs
  by_contra hn
  have he := (mem_filter.mp hs).2.2
  apply h
  rw [← he]
  intro j hj
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
  exact (mem_filter.mp ((hz s hn).1 hx)).2

/-- Deleting a vertex from a face with distinct colors preserves all the other
colors. For a face with one repeated color, the two deletions cancel. -/
private theorem deletion_sum (cls : V → ι) {J : Finset ι} {j : ι} (hj : j ∈ J)
    {t : Finset V} (ht : t.card = J.card) (hsub : t.image cls ⊆ J) (a : ZMod 2) :
    (∑ v ∈ t with (t.erase v).image cls = J.erase j, a) =
      if t.image cls = J then a else 0 := by
  classical
  by_cases he : t.image cls = J
  · have hinj : Set.InjOn cls (↑t : Set V) := card_image_iff.mp (by rw [he, ht])
    obtain ⟨v, hvt, hv⟩ := mem_image.mp (he.symm ▸ hj)
    have hfilter : t.filter (fun v => (t.erase v).image cls = J.erase j) = {v} := by
      ext w
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hwt, hwe⟩
        by_contra hne
        have hmem : cls v ∈ (t.erase w).image cls :=
          mem_image_of_mem _ (mem_erase.mpr ⟨Ne.symm hne, hvt⟩)
        rw [hwe, hv] at hmem
        exact notMem_erase _ _ hmem
      · rintro rfl
        refine ⟨hvt, ?_⟩
        ext l
        simp only [mem_image, mem_erase]
        constructor
        · rintro ⟨x, ⟨hxv, hxt⟩, rfl⟩
          refine ⟨fun h => hxv (hinj hxt hvt (h.trans hv.symm)), hsub (mem_image_of_mem _ hxt)⟩
        · rintro ⟨hlj, hlJ⟩
          obtain ⟨x, hxt, hx⟩ := mem_image.mp (he.symm ▸ hlJ)
          exact ⟨x, ⟨fun h => hlj (hx.symm.trans (h ▸ hv)), hxt⟩, hx⟩
    rw [hfilter, sum_singleton, if_pos he]
  · rw [if_neg he]
    classical
    let B := t.filter (fun v => (t.erase v).image cls = J.erase j)
    change ∑ _v ∈ B, a = 0
    by_cases hB : B.Nonempty
    · obtain ⟨v, hv⟩ := hB
      obtain ⟨hvt, hve⟩ := mem_filter.mp hv
      have hinj : Set.InjOn cls (↑(t.erase v) : Set V) := by
        apply card_image_iff.mp
        rw [hve, card_erase_of_mem hj, card_erase_of_mem hvt, ht]
      have hcv : cls v ∈ (t.erase v).image cls := by
        have hJ : cls v ∈ J := hsub (mem_image_of_mem _ hvt)
        rw [hve]
        apply mem_erase.mpr
        refine ⟨?_, hJ⟩
        intro h
        apply he
        rw [← insert_erase hvt, image_insert, hve, h, insert_erase hj]
      obtain ⟨w, hw, hwv⟩ := mem_image.mp hcv
      have hwne := (mem_erase.mp hw).1
      have hwt := (mem_erase.mp hw).2
      have hpair : B = {v, w} := by
        ext x
        simp only [B, mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hxt, hxe⟩
          by_cases hxv : x = v
          · exact Or.inl hxv
          · right
            have hxs : x ∈ t.erase v := mem_erase.mpr ⟨hxv, hxt⟩
            have hcx : cls x ∈ (t.erase x).image cls := by
              rw [hxe, ← hve]
              exact mem_image_of_mem _ hxs
            obtain ⟨y, hy, hyx⟩ := mem_image.mp hcx
            by_cases hyv : y = v
            · exact hinj hxs hw (hyx.symm.trans (hyv ▸ hwv.symm))
            · exact ((mem_erase.mp hy).1 (hinj
                (mem_erase.mpr ⟨hyv, (mem_erase.mp hy).2⟩) hxs hyx)).elim
        · rintro (e | e)
          · subst x
            exact ⟨hvt, hve⟩
          · subst x
            refine ⟨hwt, ?_⟩
            rw [← hve]
            have swap (x y : V) (hx : x ∈ t) (hy : y ∈ t) (hxy : x ≠ y)
                (hcol : cls x = cls y) : (t.erase x).image cls ⊆ (t.erase y).image cls := by
              intro l hl
              obtain ⟨u, hu, rfl⟩ := mem_image.mp hl
              by_cases e : u = y
              · subst u
                exact mem_image.mpr ⟨x, mem_erase.mpr ⟨hxy, hx⟩, hcol⟩
              · exact mem_image_of_mem _ (mem_erase.mpr ⟨e, (mem_erase.mp hu).2⟩)
            exact Subset.antisymm (swap w v hwt hvt hwne hwv)
              (swap v w hvt hwt (Ne.symm hwne) hwv.symm)
      rw [hpair, sum_insert (by simpa using Ne.symm hwne), sum_singleton, eq_add_self_zero]
    · simp [not_nonempty_iff_eq_empty.mp hB]

private theorem colorEval_boundary (cls : V → ι) {J : Finset ι} {j : ι} (hj : j ∈ J)
    {z : Chain V} (hz : Supported G (classVertices U cls J) J.card z) :
    colorEval U cls (J.erase j) (boundary U z) = colorEval U cls J z := by
  classical
  let S := U.powerset.filter fun s => s.card = (J.erase j).card ∧ s.image cls = J.erase j
  let T := U.powerset.filter fun t => t.card = J.card
  change (∑ s ∈ S, ∑ v ∈ U, link v z s) = _
  have reindex :
      (∑ s ∈ S, ∑ v ∈ U, link v z s) =
        ∑ t ∈ T, ∑ v ∈ t with (t.erase v).image cls = J.erase j, z t := by
    have hsum (s : Finset V) : (∑ v ∈ U, link v z s) =
        ∑ v ∈ U with v ∉ s, z (insert v s) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro v _
      by_cases hv : v ∈ s <;> simp [hv, link]
    simp_rw [hsum]
    simp only [sum_sigma']
    refine sum_bij' (fun a _ => ⟨insert a.2 a.1, a.2⟩)
      (fun a _ => ⟨a.1.erase a.2, a.2⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨s, v⟩ h
      simp only [mem_sigma, S, mem_filter, mem_powerset] at h
      obtain ⟨⟨hsU, hsc, hsi⟩, hvU, hvs⟩ := h
      simp only [mem_sigma, T, mem_filter, mem_powerset]
      refine ⟨⟨insert_subset hvU hsU, ?_⟩, mem_insert_self _ _, by simpa [hvs] using hsi⟩
      rw [card_insert_of_notMem hvs, hsc, card_erase_add_one hj]
    · rintro ⟨t, v⟩ h
      simp only [mem_sigma, T, mem_filter, mem_powerset] at h
      obtain ⟨⟨htU, htc⟩, hvt, hvi⟩ := h
      simp only [mem_sigma, S, mem_filter, mem_powerset]
      refine ⟨⟨(erase_subset _ _).trans htU, ?_, hvi⟩, htU hvt, notMem_erase _ _⟩
      rw [card_erase_of_mem hvt, card_erase_of_mem hj, htc]
    · rintro ⟨s, v⟩ h
      have hv : v ∉ s := (mem_filter.mp (mem_sigma.mp h).2).2
      simp [hv]
    · rintro ⟨t, v⟩ h
      have hv : v ∈ t := (mem_filter.mp (mem_sigma.mp h).2).1
      simp [insert_erase hv]
  rw [reindex]
  unfold colorEval
  rw [show (U.powerset.filter (fun s => s.card = J.card ∧ s.image cls = J)) =
      T.filter (fun s => s.image cls = J) from by ext t; simp [T, and_assoc]]
  conv_rhs => rw [Finset.sum_filter]
  apply sum_congr rfl
  intro t ht
  by_cases h : z t = 0
  · simp [h]
  · refine deletion_sum cls hj (hz t h).2.1 ?_ (z t)
    intro l hl
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hl
    exact (mem_filter.mp ((hz t h).1 hx)).2

private theorem Assembly.eval_eq_one {cls : V → ι} {K : Finset ι} {n : ℕ}
    {F : Finset ι → Chain V} (hF : Assembly G U cls K n F)
    (J : Finset ι) (hJ : J ⊆ K) (hn : J.card ≤ n) :
    colorEval U cls J (F J) = 1 := by
  induction J using Finset.strongInduction with
  | H J ih =>
    by_cases he : J = ∅
    · subst J
      rw [hF.empty]
      simp [colorEval, unitChain]
    · obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr he
      have hb := colorEval_boundary cls hj (hF.supported J hJ hn)
      rw [hF.boundary_eq J hJ hn, faces, colorEval_sum] at hb
      rw [← hb]
      rw [sum_eq_single_of_mem j hj]
      · exact ih (J.erase j) (erase_ssubset hj) ((erase_subset _ _).trans hJ)
          ((card_le_card (erase_subset _ _)).trans hn)
      · intro l hl hne
        apply colorEval_other cls (hF.supported (J.erase l) ((erase_subset _ _).trans hJ)
          ((card_le_card (erase_subset _ _)).trans hn))
        exact fun h => notMem_erase _ _ (h (mem_erase.mpr ⟨hne, hl⟩))

end ColorEvaluation

section Cycle

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {u : V}

private theorem cycle_degree (c : G.Walk u u) (hc : c.IsCycle)
    [DecidableRel c.toSubgraph.spanningCoe.Adj] {v : V} (hv : v ∈ c.support.toFinset) :
    (c.support.toFinset.filter (c.toSubgraph.spanningCoe.Adj v)).card ≤ 2 := by
  have he :
      (↑(c.support.toFinset.filter (c.toSubgraph.spanningCoe.Adj v)) : Set V) =
        c.toSubgraph.neighborSet v := by
    ext x
    change x ∈ c.support.toFinset.filter (c.toSubgraph.spanningCoe.Adj v) ↔ c.toSubgraph.Adj v x
    rw [mem_filter]
    constructor
    · exact And.right
    · intro h
      exact ⟨List.mem_toFinset.mpr (c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert h.symm)), h⟩
  have hcard := hc.ncard_neighborSet_toSubgraph_eq_two (List.mem_toFinset.mp hv)
  rw [← he, Set.ncard_coe_finset] at hcard
  exact hcard.le

private theorem adjacent_across (c : G.Walk u u) {W : Finset V}
    (hW : W ⊂ c.support.toFinset) (hne : W.Nonempty) :
    ∃ a ∈ W, ∃ d ∈ c.support.toFinset, d ∉ W ∧ c.toSubgraph.Adj a d := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨d, hd, hdW⟩ : ∃ d ∈ c.support.toFinset, d ∉ W := by
    by_contra! h
    exact hW.not_ge h
  by_contra! h
  let H := c.toSubgraph
  have closed : ∀ {x y : H.verts}, H.coe.Adj x y → x.val ∈ W → y.val ∈ W := by
    intro x y hxy hx
    by_contra hy
    exact h x hx y (List.mem_toFinset.mpr (c.mem_verts_toSubgraph.mp y.property)) hy hxy
  have along : ∀ {x y : H.verts}, H.coe.Walk x y → x.val ∈ W → y.val ∈ W := by
    intro x y w
    induction w with
    | nil => exact id
    | cons hxy _ ih => exact fun hx => ih (closed hxy hx)
  let a' : H.verts := ⟨a, c.mem_verts_toSubgraph.mpr (List.mem_toFinset.mp (hW.le ha))⟩
  let d' : H.verts := ⟨d, c.mem_verts_toSubgraph.mpr (List.mem_toFinset.mp hd)⟩
  obtain ⟨w⟩ := c.toSubgraph_connected.preconnected a' d'
  exact hdW (along w ha)

private theorem cycle_leaf (c : G.Walk u u) (hc : c.IsCycle)
    [DecidableRel c.toSubgraph.spanningCoe.Adj] (W : Finset V)
    (hW : W ⊂ c.support.toFinset) (hne : W.Nonempty) :
    ∃ a ∈ W, ∃ b ∈ W, ∀ x ∈ W, c.toSubgraph.spanningCoe.Adj a x → x = b := by
  obtain ⟨a, ha, d, hd, hdW, had⟩ := adjacent_across c hW hne
  let B := W.filter (c.toSubgraph.spanningCoe.Adj a)
  have hB : B ⊂ c.support.toFinset.filter (c.toSubgraph.spanningCoe.Adj a) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset_filter _ hW.le, ?_⟩
    intro he
    have hm : d ∈ B := by rw [he]; exact mem_filter.mpr ⟨hd, had⟩
    exact hdW (mem_filter.mp hm).1
  have hcard := (card_lt_card hB).trans_le (cycle_degree c hc (hW.le ha))
  by_cases hn : B.Nonempty
  · obtain ⟨b, hb⟩ := hn
    refine ⟨a, ha, b, (mem_filter.mp hb).1, ?_⟩
    exact fun x hx hax => card_le_one.mp (by omega : B.card ≤ 1) x (mem_filter.mpr ⟨hx, hax⟩) b hb
  · refine ⟨a, ha, a, ha, ?_⟩
    exact fun x hx hax => (hn ⟨x, mem_filter.mpr ⟨hx, hax⟩⟩).elim

end Cycle

private theorem cycle_transversal :
    OMA.ChordsThomassen.TransversalStmt := by
  classical
  intro V ι _ _ G u c cls hc hsize
  let U := c.support.toFinset
  let K := U.image cls
  let H := c.toSubgraph.spanningCoe
  have hclasses : ∀ j ∈ K, 3 ≤ (U.filter fun x => cls x = j).card := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
    exact hsize x (List.mem_toFinset.mp hx)
  have hfill (k : ℕ) (W : Finset V) (hWU : W ⊆ U) (hn : 3 * k + 2 ≤ W.card)
      (z : Chain V) (hz : Supported H W k z) (hb : boundary U z = 0) :
      ∃ p, Supported H W (k + 1) p ∧ boundary U p = z :=
    fill_cycle (fun v hv => cycle_degree c hc hv) (cycle_leaf c hc) hWU hn hz hb
  obtain ⟨F, hF⟩ := assemble cls K hclasses hfill K.card
  have hval := hF.eval_eq_one K (Subset.refl _) le_rfl
  obtain ⟨A, hA, hn⟩ : ∃ A ∈ U.powerset.filter
      (fun s => s.card = K.card ∧ s.image cls = K), F K A ≠ 0 := by
    by_contra! h
    exact one_ne_zero (hval.symm.trans (sum_eq_zero h))
  have hs := hF.supported K (Subset.refl _) le_rfl A hn
  obtain ⟨_hAU, hcard, himage⟩ := mem_filter.mp hA
  have hinj : Set.InjOn cls (↑A : Set V) := card_image_iff.mp (by rw [himage, hcard])
  refine ⟨A, fun x hx => List.mem_toFinset.mp ((mem_filter.mp (hs.1 hx)).1), ?_, ?_⟩
  · intro x hx
    have hj : cls x ∈ K := mem_image_of_mem _ (List.mem_toFinset.mpr hx)
    rw [← himage] at hj
    obtain ⟨y, hy, hcls⟩ := mem_image.mp hj
    exact ⟨y, ⟨hy, hcls⟩, fun z hz => hinj hz.1 hy (hz.2.trans hcls.symm)⟩
  · intro x y hxy hx hy
    exact hs.2.2 hx hy hxy.ne hxy

end OMA.ChordsTransversal

namespace OMA.ChordsCubic

-- The path-state and port-rotation lemmas are adapted from the R5 reduction.
open OMA.S_opg_chords_of_longest_cycles
open Finset

/-- A finite set with a fixed-point-free involution has even cardinality. -/
private theorem even_card_of_pairing {α : Type} [Fintype α] (f : α → α)
    (hinv : Function.Involutive f) (hfixed : ∀ a, f a ≠ a) : Even (Fintype.card α) := by
  classical
  let G : SimpleGraph α := {
    Adj := fun x y => f x = y
    symm := ⟨fun {x y} h => by simpa [← h] using hinv x⟩
    loopless := ⟨hfixed⟩
  }
  have hneigh (a : α) : G.neighborFinset a = {f a} := by
    ext b
    simp [G, eq_comm]
  have hodd : (univ.filter (fun v => Odd (G.degree v))) = univ := by
    apply filter_true_of_mem
    intro a _
    rw [← G.card_neighborFinset_eq_degree, hneigh, card_singleton]
    decide
  simpa [hodd] using G.even_card_odd_degree_vertices

/-- In a finite set partitioned into states with an even number of ports, the unpaired
ports have even cardinality when all remaining ports are paired. -/
private theorem even_unpaired_ports {S : Type} [Fintype S] (P : S → Type)
    [∀ s, Fintype (P s)] (localEven : ∀ s, Even (Fintype.card (P s)))
    (exit : (Σ s, P s) → Prop) [DecidablePred exit]
    (pair : {p : (Σ s, P s) // ¬exit p} → {p : (Σ s, P s) // ¬exit p})
    (hinv : Function.Involutive pair) (hfree : ∀ p, pair p ≠ p) :
    Even (Fintype.card {p : (Σ s, P s) // exit p}) := by
  classical
  have hTotal : Even (Fintype.card (Σ s, P s)) := by
    rw [Fintype.card_sigma]
    exact Finset.even_sum (fun s => Fintype.card (P s)) (fun s _ => localEven s)
  have hPair := even_card_of_pairing pair hinv hfree
  have hSplit :
      Fintype.card {p : (Σ s, P s) // exit p} +
      Fintype.card {p : (Σ s, P s) // ¬exit p} = Fintype.card (Σ s, P s) := by
    simpa using Fintype.card_congr (Equiv.sumCompl exit)
  rw [← hSplit] at hTotal
  exact (Nat.even_add.mp hTotal).mpr hPair

/-- Reversing the initial segment of an end-to-start path is a legal rotation
when the current endpoint is adjacent to the pivot and the pivot is not the start. -/
private theorem rotate_path {V : Type} (G : SimpleGraph V) (front tail : List V) (u z : V)
    (hmem : front.head? = some u) (hadj : G.Adj u z)
    (hpath : List.IsChain G.Adj (front ++ z :: tail))
    (hnodup : (front ++ z :: tail).Nodup) :
    List.IsChain G.Adj (front.reverse ++ z :: tail) ∧
      (front.reverse ++ z :: tail).Nodup ∧
      (front.reverse ++ z :: tail).Perm (front ++ z :: tail) := by
  have he := (List.reverse_perm front).append_right (z :: tail)
  refine ⟨List.isChain_split.mpr ⟨?_, (List.isChain_split.mp hpath).2⟩,
    he.nodup_iff.mpr hnodup, he⟩
  cases front with
  | nil => simp at hmem
  | cons x xs =>
    have hx : x = u := by simpa using hmem
    subst x
    have hf : List.IsChain G.Adj (u :: xs) :=
      ((List.isChain_split.mp hpath).1).left_of_append
    have hr : List.IsChain G.Adj (u :: xs).reverse :=
      List.isChain_reverse.mpr (hf.imp (fun _ _ h => h.symm))
    rw [List.reverse_cons, List.append_assoc]
    change List.IsChain G.Adj (xs.reverse ++ u :: [z])
    exact List.isChain_split.mpr ⟨by simpa using hr, List.isChain_pair.mpr hadj⟩

/-- Choosing the first occurrence of a pivot by its index makes the reverse move
computationally deterministic. -/
private theorem rotation_involutive_at_split {V : Type} [DecidableEq V]
    (u : List V) (z : V) (v : List V) (hz : z ∉ u) :
    let f := fun l : List V => (l.take (l.idxOf z)).reverse ++ l.drop (l.idxOf z)
    f (f (u ++ z :: v)) = u ++ z :: v := by
  dsimp
  have hi : (u ++ z :: v).idxOf z = u.length := by
    rw [List.idxOf_append_of_notMem hz, List.idxOf_cons_self, Nat.add_zero]
  have hr : z ∉ u.reverse := by simpa using hz
  have hj : (u.reverse ++ z :: v).idxOf z = u.reverse.length := by
    rw [List.idxOf_append_of_notMem hr, List.idxOf_cons_self, Nat.add_zero]
  simp [hi, hj]

open Finset

variable {V : Type} [DecidableEq V]

/-- A rooted path is stored backwards, with the first two chosen vertices at
the end, and contains every vertex of the designated set. -/
private def IsState (G : SimpleGraph V) (a b : V) (R : Finset V) (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain G.Adj ∧ (∃ q : List V, p = q ++ [b,a]) ∧
    3 ≤ p.length ∧ ∀ v ∈ R, v ∈ p

private def State (G : SimpleGraph V) (a b : V) (R : Finset V) :=
  {p : List V // IsState G a b R p}

variable {G : SimpleGraph V} {a b : V} {R : Finset V}

private instance [Finite V] : Finite (State G a b R) := by
  classical
  let := Fintype.ofFinite V
  exact Finite.of_injective (fun p : State G a b R => (⟨p.val, p.property.1⟩ : {l : List V // l.Nodup}))
    (fun _ _ h => Subtype.ext (congrArg (fun p : {l : List V // l.Nodup} => p.val) h))

private noncomputable instance [Fintype V] : Fintype (State G a b R) := by
  classical
  exact Fintype.ofFinite (State G a b R)

private theorem two_head_vertices (p : State G a b R) : ∃ u v w q, p.val = u :: v :: w :: q := by
  rcases p with ⟨p, hp⟩
  have hl : 3 ≤ p.length := hp.2.2.2.1
  rcases p with _ | ⟨u, _ | ⟨v, _ | ⟨w,q⟩⟩⟩ <;> simp_all

private def head (p : State G a b R) : V :=
  p.val.head (by have h := p.property.2.2.2.1; intro hn; simp [hn] at h)

private def pred (p : State G a b R) : V :=
  p.val.tail.head (by obtain ⟨u,v,w,q,h⟩ := two_head_vertices p; simp [h])

private theorem head_adj_pred (p : State G a b R) : G.Adj (head p) (pred p) := by
  obtain ⟨u,v,w,q,h⟩ := two_head_vertices p
  have hc := p.property.2.1
  rw [h, List.isChain_cons_cons] at hc
  simpa [head, pred, h] using hc.1

private theorem anchor_not_pred (p : State G a b R) : pred p ≠ a := by
  obtain ⟨u,v,w,q,h⟩ := two_head_vertices p
  obtain ⟨s, hs⟩ := p.property.2.2.1
  have ht : p.val.getLast? = some a := by simp [hs]
  suffices hne : v ≠ a by simpa [pred,h] using hne
  have hn := p.property.1
  rw [h] at ht hn
  simp only [List.getLast?_cons_cons] at ht
  have hm : a ∈ w :: q := List.mem_of_mem_getLast? (by rw [ht]; simp)
  have hv : v ∉ w :: q := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
  intro e
  exact hv (e.symm ▸ hm)

private theorem heads_not_anchor (p : State G a b R) : head p ≠ a ∧ head p ≠ b := by
  obtain ⟨s, hs⟩ := p.property.2.2.1
  have hn := p.property.1
  have hl := p.property.2.2.2.1
  rw [hs] at hn hl
  have hsne : s ≠ [] := by intro h; simp [h] at hl
  rcases s with _ | ⟨u, us⟩
  · cases hsne rfl
  have hnot : u ∉ us ++ [b,a] := (List.nodup_cons.mp hn).1
  constructor
  · intro h
    apply hnot
    have e : head p = u := by simp [head, hs]
    rw [e] at h
    simp [h]
  · intro h
    apply hnot
    have e : head p = u := by simp [head, hs]
    rw [e] at h
    simp [h]

/-- Ordinary ports choose an incident forward edge different from the predecessor.
There is also a single deletion port if the endpoint is not required. -/
private def Port (p : State G a b R) :=
  { w : V // G.Adj (head p) w ∧ w ≠ pred p } ⊕ { u : Unit // head p ∉ R }

private instance [Fintype V] [DecidableRel G.Adj] (p : State G a b R) : Fintype (Port p) := by
  unfold Port
  infer_instance

private theorem port_card_even [Fintype V] [DecidableRel G.Adj]
    (parity : ∀ p : State G a b R, (Odd (G.degree (head p)) ↔ head p ∈ R))
    (p : State G a b R) : Even (Fintype.card (Port p)) := by
  have hpred := head_adj_pred p
  have hpar := parity p
  let S := (G.neighborFinset (head p)).erase (pred p)
  let e : { w : V // G.Adj (head p) w ∧ w ≠ pred p } ≃ ↥S :=
    Equiv.subtypeEquivRight fun w => by simp [S, and_comm]
  have h1 : Fintype.card { w : V // G.Adj (head p) w ∧ w ≠ pred p } =
      G.degree (head p) - 1 := by
    rw [Fintype.card_congr e, Fintype.card_coe, card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hpred),
      G.card_neighborFinset_eq_degree]
  have hpos : 1 ≤ G.degree (head p) := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨pred p, (G.mem_neighborFinset _ _).mpr hpred⟩
  unfold Port
  rw [Fintype.card_sum, h1]
  by_cases hr : head p ∈ R
  · have h0 : Fintype.card { u : Unit // head p ∉ R } = 0 := by
      letI : IsEmpty { u : Unit // head p ∉ R } := ⟨fun x => x.property hr⟩
      exact Fintype.card_eq_zero
    rw [h0, Nat.add_zero]
    obtain ⟨k,hk⟩ := hpar.mpr hr
    exact ⟨k, by omega⟩
  · have hU : Fintype.card { u : Unit // head p ∉ R } = 1 := by
      let E : { u : Unit // head p ∉ R } ≃ Unit :=
        ⟨Subtype.val, fun _ => ⟨(),hr⟩, fun _ => Subtype.ext (Subsingleton.elim _ _),
          fun _ => Subsingleton.elim _ _⟩
      simp [Fintype.card_congr E]
    rw [hU, Nat.sub_add_cancel hpos]
    exact Nat.not_odd_iff_even.mp (fun h => hr (hpar.mp h))

private theorem head_eq_of_cons (p : State G a b R) {x : V} {xs : List V}
    (h : p.val = x :: xs) : head p = x := by simp [head, h]

private theorem pred_eq_of_cons_cons (p : State G a b R) {x y : V} {xs : List V}
    (h : p.val = x :: y :: xs) : pred p = y := by simp [pred, h]

private theorem head_not_mem_tail (p : State G a b R) :
    head p ∉ p.val.tail := by
  obtain ⟨u,v,w,q,h⟩ := two_head_vertices p
  rw [head_eq_of_cons p h, h]
  have hn := p.property.1
  rw [h] at hn
  exact (List.nodup_cons.mp hn).1

private theorem anchor_in_state (p : State G a b R) : a ∈ p.val := by
  obtain ⟨q,hq⟩ := p.property.2.2.1
  simp [hq]

private theorem extend_state (p : State G a b R) (v : V)
    (hv : v ∉ p.val) (ha : G.Adj (head p) v) : IsState G a b R (v :: p.val) := by
  obtain ⟨u,w,x,l,he⟩ := two_head_vertices p
  obtain ⟨q,hq⟩ := p.property.2.2.1
  refine ⟨List.nodup_cons.mpr ⟨hv,p.property.1⟩, ?_,
    ⟨v :: q, by simp [hq]⟩, ?_, fun z hz => List.mem_cons_of_mem _ (p.property.2.2.2.2 _ hz)⟩
  · have hc := p.property.2.1
    have hp : G.Adj v u := by simpa [head,he] using ha.symm
    simpa [he, List.isChain_cons_cons] using And.intro hp (show (u :: w :: x :: l).IsChain G.Adj by rwa [he] at hc)
  · have h := p.property.2.2.2.1
    simp only [List.length_cons]
    omega

private theorem delete_state (hR : 3 ≤ R.card) (p : State G a b R)
    (hr : head p ∉ R) : IsState G a b R p.val.tail := by
  classical
  obtain ⟨u,v,w,q,h⟩ := two_head_vertices p
  obtain ⟨s,hs⟩ := p.property.2.2.1
  have hsn : s ≠ [] := by
    intro hnil
    have hl := p.property.2.2.2.1
    simp [hs, hnil] at hl
  have hRmem : ∀ x ∈ R, x ∈ p.val.tail := by
    intro x hx
    have hm := p.property.2.2.2.2 x hx
    rw [h] at hm ⊢
    rcases List.mem_cons.mp hm with he | he
    · exact (hr ((head_eq_of_cons p h).trans he.symm ▸ hx)).elim
    · exact he
  have hlen : 3 ≤ p.val.tail.length := hR.trans
    ((card_le_card (show R ⊆ p.val.tail.toFinset from
       fun x hx => List.mem_toFinset.mpr (hRmem x hx))).trans (List.toFinset_card_le _))
  refine ⟨p.property.1.tail, p.property.2.1.tail, ?_, hlen, hRmem⟩
  cases s with
  | nil => contradiction
  | cons x xs => exact ⟨xs, by simp [hs]⟩

/-- A rotation at a pivot other than the first prescribed vertex preserves the root edge. -/
private theorem rotate_state_of_split (p : State G a b R) (front back : List V) (z : V)
    (hsplit : p.val = front ++ z :: back) (hne : front ≠ [])
    (hza : z ≠ a) (hAdj : G.Adj (head p) z) :
    IsState G a b R (front.reverse ++ z :: back) := by
  have hfront : front.head? = some (head p) := by
    cases front with
    | nil => contradiction
    | cons u us => simp [head,hsplit]
  obtain ⟨hchain, hn, he⟩ := rotate_path G front back (head p) z hfront hAdj
    (hsplit ▸ p.property.2.1) (hsplit ▸ p.property.1)
  have hstate : (front.reverse ++ z :: back).length = p.val.length :=
    he.length_eq.trans (congrArg List.length hsplit).symm
  have hRmem (x : V) (hx : x ∈ R) : x ∈ front.reverse ++ z :: back :=
    he.mem_iff.mpr (hsplit ▸ p.property.2.2.2.2 _ hx)
  refine ⟨hn, hchain, ?_, hstate.symm ▸ p.property.2.2.2.1, hRmem⟩
  obtain ⟨q,hq⟩ := p.property.2.2.1
  have hpivot : z ∈ q ++ [b,a] := by rw [← hq, hsplit]; simp
  rcases List.mem_append.mp hpivot with hqz | hab
  · obtain ⟨l₁,l₂,hq'⟩ := List.mem_iff_append.mp hqz
    have hfront' : z ∉ front := by
      intro h
      have hn' := p.property.1
      rw [hsplit] at hn'
      exact (hn'.disjoint h (by simp) : False)
    have h₁ : p.val.idxOf z = front.length := by
      rw [hsplit, List.idxOf_append_of_notMem hfront', List.idxOf_cons_self, Nat.add_zero]
    have hl : z ∉ l₁ := by
      intro h
      have hn' := p.property.1
      rw [hq,hq',List.append_assoc] at hn'
      exact (hn'.disjoint h (by simp) : False)
    have h₂ : p.val.idxOf z = l₁.length := by
      rw [hq,hq',List.append_assoc, List.idxOf_append_of_notMem hl]
      simp
    have heq : front.length = l₁.length := h₁.symm.trans h₂
    have htail : z :: back = (z :: l₂) ++ [b,a] := by
      have h₃ := congrArg (fun t : List V => t.drop front.length) (hsplit.symm.trans hq)
      rw [hq', List.append_assoc, heq] at h₃
      simpa [heq] using h₃
    exact ⟨front.reverse ++ z :: l₂, by rw [htail,← List.append_assoc]⟩
  · have hb : z = b := by simpa [hza] using hab
    subst z
    have hz : b ∉ front := by
      intro h
      have hnp := p.property.1
      rw [hsplit] at hnp
      exact (hnp.disjoint h (by simp) : False)
    have hzq : b ∉ q := by
      intro h
      exact ((hq ▸ p.property.1).disjoint h (by simp) : False)
    have hlen : front.length = q.length := by
      have h₁ : p.val.idxOf b = front.length := by
        rw [hsplit,List.idxOf_append_of_notMem hz,List.idxOf_cons_self,Nat.add_zero]
      have h₂ : p.val.idxOf b = q.length := by
        rw [hq,List.idxOf_append_of_notMem hzq,List.idxOf_cons_self,Nat.add_zero]
      exact h₁.symm.trans h₂
    have ht := congrArg (fun t : List V => t.drop front.length) (hsplit.symm.trans hq)
    have hbck : b :: back = [b,a] := by simpa [hlen] using ht
    exact ⟨front.reverse, congrArg (fun l => front.reverse ++ l) hbck⟩

private def rotating (z : V) (l : List V) : List V :=
  (l.take (l.idxOf z)).reverse ++ l.drop (l.idxOf z)

private theorem rotate_partner (p : State G a b R) (z : V)
    (hz : z ∈ p.val) (hza : z ≠ a) (hzp : z ≠ pred p) (ha : G.Adj (head p) z) :
    ∃ q : State G a b R, q.val = rotating z p.val ∧ G.Adj (head q) z ∧
      z ≠ pred q ∧ z ∈ q.val ∧ q ≠ p ∧ rotating z q.val = p.val := by
  obtain ⟨f,s,hs⟩ := List.mem_iff_append.mp hz
  have hf : 2 ≤ f.length := by
    rcases f with _ | ⟨u, _ | ⟨v,fs⟩⟩
    · have hhead : head p = z := by simp [head,hs]
      exact False.elim (G.loopless.irrefl z (hhead ▸ ha))
    · have hpred : pred p = z := by simp [pred,hs]
      exact False.elim (hzp hpred.symm)
    · simp
  have hzmem : z ∉ f := by
    intro h
    exact ((hs ▸ p.property.1).disjoint h (by simp) : False)
  have hrot : rotating z p.val = f.reverse ++ z :: s := by
    rw [rotating,hs,List.idxOf_append_of_notMem hzmem,List.idxOf_cons_self,Nat.add_zero]
    simp
  let q : State G a b R := ⟨_, rotate_state_of_split p f s z hs (by intro hn; simp [hn] at hf) hza ha⟩
  have hq : q.val = f.reverse ++ z :: s := rfl
  have hzmem' : z ∉ f.reverse := by simpa using hzmem
  have hrl : 2 ≤ f.reverse.length := by simpa using hf
  obtain ⟨y,v,tl,hrev⟩ : ∃ y v tl, f.reverse = y :: v :: tl := by
    generalize he : f.reverse = l at hrl
    rcases l with _ | ⟨y, _ | ⟨v,tl⟩⟩ <;> simp_all
  have hq' : q.val = y :: v :: (tl ++ z :: s) := by simp [hq,hrev]
  have hqhand : G.Adj (head q) z := by
    have hp := p.property.2.1
    rw [hs] at hp
    have hchain : (f ++ [z]).reverse.IsChain G.Adj :=
      List.isChain_reverse.mpr ((List.isChain_split.mp hp).1.imp (fun _ _ h => h.symm))
    rw [List.reverse_append,hrev] at hchain
    have hr : G.Adj z y := (List.isChain_cons_cons.mp hchain).1
    rw [head_eq_of_cons q hq']
    exact hr.symm
  have hqpred : z ≠ pred q := by
    rw [pred_eq_of_cons_cons q hq']
    intro he
    exact hzmem' (by simp [hrev, he])
  have hneq : q ≠ p := by
    intro he
    have len := hf
    rcases f with _ | ⟨u,us⟩
    · simp at len
    have hphead : head p = u := by simp [head,hs]
    have hqhead : head q = u := he ▸ hphead
    have htail := head_not_mem_tail q
    rw [hqhead] at htail
    apply htail
    have hspos : 0 < us.reverse.length := by simp at len ⊢; omega
    have hrev' : q.val = us.reverse ++ u :: z :: s := by simp [hq,List.reverse_cons]
    rw [hrev']
    generalize h' : us.reverse = t at hspos ⊢
    cases t with
    | nil => simp at hspos
    | cons k ks => simp
  refine ⟨q,hrot.symm,hqhand,hqpred,by simp [hq],hneq,?_⟩
  have hi : rotating z (rotating z (f ++ z :: s)) = f ++ z :: s := rotation_involutive_at_split f z s hzmem
  have hfirst : rotating z (f ++ z :: s) = q.val := by rw [← hs]; exact hrot.trans hq.symm
  exact (congrArg (rotating z) hfirst.symm).trans (hi.trans hs.symm)

private def Port.key {p : State G a b R} (k : Port p) : Option V :=
  Sum.elim (fun w => some w.val) (fun _ => none) k

private theorem Port.key_injective {p : State G a b R} : Function.Injective (Port.key (p := p)) := by
  intro u v h
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      exact congrArg Sum.inl (Subtype.ext (Option.some.inj h))
    | inr v => cases h
  | inr u =>
    cases v with
    | inl v => cases h
    | inr v => exact congrArg Sum.inr (Subtype.ext (Subsingleton.elim _ _))

private abbrev TotalPort (G : SimpleGraph V) (a b : V) (R : Finset V) :=
  Σ p : State G a b R, Port p

private def IsExit (q : TotalPort G a b R) : Prop := q.2.key = some a

private abbrev FreePort (G : SimpleGraph V) (a b : V) (R : Finset V) :=
  {q : TotalPort G a b R // ¬IsExit q}

private def state (p : FreePort G a b R) : State G a b R := p.val.1
private def key (p : FreePort G a b R) : Option V := p.val.2.key

private theorem totalPort_ext {u v : TotalPort G a b R} (h : u.1 = v.1)
    (hk : u.2.key = v.2.key) : u = v := by
  rcases u with ⟨p,k⟩
  rcases v with ⟨q,l⟩
  dsimp at h
  subst q
  exact congrArg (Sigma.mk p) (Port.key_injective hk)

private theorem freePort_ext {u v : FreePort G a b R} (h : (state u).val = (state v).val)
    (hk : key u = key v) : u = v :=
  Subtype.ext (totalPort_ext (Subtype.ext h) hk)

private def endpointPort (p : State G a b R) (v : V) (ha : G.Adj (head p) v)
    (hp : v ≠ pred p) (hroot : v ≠ a) : FreePort G a b R :=
  ⟨⟨p, .inl ⟨v,ha,hp⟩⟩, fun h => hroot (Option.some.inj h)⟩

private def deletionPort (p : State G a b R) (hr : head p ∉ R) : FreePort G a b R :=
  ⟨⟨p, .inr ⟨(),hr⟩⟩, fun h => by change (none : Option V) = some a at h; cases h⟩

/-- The ports for a deletion and the reverse extension are paired. -/
private def DeletePair (u v : FreePort G a b R) : Prop :=
  key u = none ∧ key v = some (head (state u)) ∧
    (state u).val = head (state u) :: (state v).val

/-- The ports for the two orientations of the same path rotation are paired. -/
private def RotationPair (u v : FreePort G a b R) : Prop :=
  ∃ z : V, key u = some z ∧ key v = some z ∧ z ∈ (state u).val ∧ z ∈ (state v).val ∧
    (state v).val = rotating z (state u).val ∧ (state u).val = rotating z (state v).val ∧
    state u ≠ state v

private def PortPair (u v : FreePort G a b R) : Prop :=
  DeletePair u v ∨ DeletePair v u ∨ RotationPair u v

private theorem portPair_symm {u v : FreePort G a b R} (h : PortPair u v) : PortPair v u := by
  rcases h with h | h | ⟨z,hk,hl,hm,hn,hr,hs,hd⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨z,hl,hk,hn,hm,hs,hr,hd.symm⟩)

private theorem portPair_ne {u v : FreePort G a b R} (h : PortPair u v) : u ≠ v := by
  intro eq
  subst v
  rcases h with ⟨hk,hl,_⟩ | ⟨hk,hl,_⟩ | ⟨_,_,_,_,_,_,_,hn⟩
  · rw [hk] at hl
    cases hl
  · rw [hk] at hl
    cases hl
  · exact hn rfl

private theorem delete_pair_key_absent {u v : FreePort G a b R} {z : V}
    (h : DeletePair v u) (hz : key u = some z) : z ∉ (state u).val := by
  have he := Option.some.inj (h.2.1.symm.trans hz)
  have hn := (state v).property.1
  rw [h.2.2,he] at hn
  exact (List.nodup_cons.mp hn).1

private theorem portPair_unique {u v w : FreePort G a b R} (hv : PortPair u v)
    (hw : PortPair u w) : v = w := by
  rcases hv with dv | ev | ⟨z,hzu,hzv,hzm,_,hv,_,_⟩
  · rcases hw with dw | ew | ⟨t,ht,_,_,_,_,_,_⟩
    · exact freePort_ext (List.cons.inj (dv.2.2.symm.trans dw.2.2)).2
        (dv.2.1.trans dw.2.1.symm)
    · cases dv.1.symm.trans ew.2.1
    · cases dv.1.symm.trans ht
  · rcases hw with dw | ew | ⟨t,ht,_,htm,_,_,_,_⟩
    · cases dw.1.symm.trans ev.2.1
    · have he := Option.some.inj (ev.2.1.symm.trans ew.2.1)
      exact freePort_ext (ev.2.2.trans (by rw [he]; exact ew.2.2.symm)) (ev.1.trans ew.1.symm)
    · exact (delete_pair_key_absent ev ht htm).elim
  · rcases hw with dw | ew | ⟨t,ht,htw,_,_,hw,_,_⟩
    · cases dw.1.symm.trans hzu
    · exact (delete_pair_key_absent ew hzu hzm).elim
    · have he := Option.some.inj (hzu.symm.trans ht)
      exact freePort_ext (hv.trans (by rw [he]; exact hw.symm)) (hzv.trans (by rw [he]; exact htw.symm))

private theorem pred_mem_state (p : State G a b R) : pred p ∈ p.val := by
  obtain ⟨u,v,w,q,h⟩ := two_head_vertices p
  rw [pred_eq_of_cons_cons p h, h]
  simp

private theorem portPair_exists (hR : 3 ≤ R.card) (u : FreePort G a b R) :
    ∃ v, PortPair u v := by
  rcases u with ⟨⟨p, pport⟩, hport⟩
  cases pport with
  | inr deletion =>
    let q : State G a b R := ⟨_,delete_state hR p deletion.property⟩
    obtain ⟨x,y,z,l,hp⟩ := two_head_vertices p
    have hq : q.val = y :: z :: l := by simp [q,hp]
    have hpx := head_eq_of_cons p hp
    have hpy := pred_eq_of_cons_cons p hp
    have hadj : G.Adj (head q) (head p) := by
      rw [head_eq_of_cons q hq, hpx]
      simpa [hpx,hpy] using (head_adj_pred p).symm
    have hnp : head p ∉ q.val := head_not_mem_tail p
    have hpred : head p ≠ pred q := fun h => hnp (h.symm ▸ pred_mem_state q)
    let v := endpointPort q (head p) hadj hpred (heads_not_anchor p).1
    exact ⟨v,Or.inl ⟨rfl,rfl,by change p.val = head p :: q.val; rw [hp,hpx,hq]⟩⟩
  | inl slot =>
    have hz := slot.property
    have hza : slot.val ≠ a := fun h => hport (congrArg some h)
    by_cases hm : slot.val ∈ p.val
    · obtain ⟨q,hq,hadj,hp,hmq,hne,hi⟩ :=
        rotate_partner p slot.val hm hza hz.2 hz.1
      let v := endpointPort q slot.val hadj hp hza
      exact ⟨v,Or.inr (Or.inr ⟨slot.val,rfl,rfl,hm,hmq,hq,hi.symm,hne.symm⟩)⟩
    · let q : State G a b R := ⟨_,extend_state p slot.val hm hz.1⟩
      have hq : q.val = slot.val :: p.val := rfl
      have hqr : head q ∉ R := by
        rw [head_eq_of_cons q hq]
        exact fun h => hm (p.property.2.2.2.2 _ h)
      let v := deletionPort q hqr
      exact ⟨v,Or.inr (Or.inl ⟨rfl,by change some slot.val = some (head q); rw [head_eq_of_cons q hq],
        by change q.val = head q :: p.val; rw [hq,head_eq_of_cons q hq]⟩)⟩

/-- If all non-anchor vertices have odd degree precisely when required, any
closing rooted path through the required set has a different closing partner. -/
private theorem exists_second_closure [Fintype V] [DecidableRel G.Adj]
    (hR : 3 ≤ R.card)
    (parity : ∀ p : State G a b R, (Odd (G.degree (head p)) ↔ head p ∈ R))
    (p : State G a b R) (hclose : G.Adj (head p) a) :
    ∃ q : State G a b R, q ≠ p ∧ G.Adj (head q) a := by
  classical
  let pair : FreePort G a b R → FreePort G a b R := fun u =>
    Classical.choose (portPair_exists hR u)
  have hpair (u : FreePort G a b R) : PortPair u (pair u) :=
    Classical.choose_spec (portPair_exists hR u)
  have hi : Function.Involutive pair := fun u =>
    portPair_unique (hpair (pair u)) (portPair_symm (hpair u))
  have hf (u : FreePort G a b R) : pair u ≠ u := (portPair_ne (hpair u)).symm
  have hEven : Even (Fintype.card {u : TotalPort G a b R // IsExit u}) :=
    even_unpaired_ports Port (port_card_even parity) IsExit pair hi hf
  by_contra! h
  let first : {u : TotalPort G a b R // IsExit u} :=
    ⟨⟨p, .inl ⟨a,hclose,(anchor_not_pred p).symm⟩⟩,rfl⟩
  have heq (u : {u : TotalPort G a b R // IsExit u}) : u = first := by
    have he : u.val.2.key = some a := u.property
    have ha : G.Adj (head u.val.1) a := by
      rcases u with ⟨⟨t,k⟩, hk⟩
      cases k with
      | inl c =>
        have eq : c.val = a := Option.some.inj hk
        simpa only [eq] using c.property.1
      | inr c => cases hk
    have hstate : u.val.1 = p := Classical.byContradiction fun hn => h u.val.1 hn ha
    exact Subtype.ext (totalPort_ext hstate he)
  let e : {u : TotalPort G a b R // IsExit u} ≃ Unit :=
    ⟨fun _ => (), fun _ => first, fun u => (heq u).symm, fun _ => Subsingleton.elim _ _⟩
  rw [Fintype.card_congr e] at hEven
  simp at hEven

/-- At most two neighbors in the selected vertex set force a path with prescribed
first edge and length to have a unique vertex sequence. -/
private theorem anchored_chains_unique
    (deg : ∀ c ∈ R, ∀ x y z : V, x ∈ R → y ∈ R → z ∈ R →
      G.Adj c x → G.Adj c y → G.Adj c z → x ≠ y → x ≠ z → y = z)
    (x y : V) (xs ys : List V)
    (hxs : (x :: y :: xs).IsChain G.Adj) (hys : (x :: y :: ys).IsChain G.Adj)
    (hnx : (x :: y :: xs).Nodup) (hny : (x :: y :: ys).Nodup)
    (hrx : ∀ v ∈ x :: y :: xs, v ∈ R) (hry : ∀ v ∈ x :: y :: ys, v ∈ R)
    (hlen : xs.length = ys.length) : xs = ys := by
  induction xs generalizing x y ys with
  | nil => simpa using (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons u us ih =>
    cases ys with
    | nil => simp at hlen
    | cons v vs =>
      have hxy : G.Adj y x := hxs.rel.symm
      have hyu : G.Adj y u := hxs.of_cons.rel
      have hyv : G.Adj y v := hys.of_cons.rel
      have hxu : x ≠ u := fun h => (List.nodup_cons.mp hnx).1 (by rw [h]; simp)
      have hxv : x ≠ v := fun h => (List.nodup_cons.mp hny).1 (by rw [h]; simp)
      obtain rfl : u = v := deg y (hrx _ (by simp)) x u v (hrx _ (by simp)) (hrx _ (by simp))
        (hry _ (by simp)) hxy hyu hyv hxu hxv
      congr 1
      exact ih y u vs hxs.of_cons hys.of_cons hnx.tail hny.tail
        (fun w hw => hrx w (List.mem_cons_of_mem _ hw))
        (fun w hw => hry w (List.mem_cons_of_mem _ hw))
        (Nat.succ.inj hlen)

private theorem state_unique_on_support
    (deg : ∀ c ∈ R, ∀ x y z : V, x ∈ R → y ∈ R → z ∈ R →
      G.Adj c x → G.Adj c y → G.Adj c z → x ≠ y → x ≠ z → y = z)
    (p q : State G a b R)
    (hp : ∀ v ∈ p.val, v ∈ R) (hq : ∀ v ∈ q.val, v ∈ R) : q = p := by
  have hsize (t : State G a b R) (ht : ∀ v ∈ t.val, v ∈ R) :
      t.val.length = R.card := by
    have he : t.val.toFinset = R := by
      ext x
      exact ⟨fun hm => ht x (List.mem_toFinset.mp hm),
        fun hm => List.mem_toFinset.mpr (t.property.2.2.2.2 x hm)⟩
    exact (List.toFinset_card_of_nodup t.property.1).symm.trans (congrArg Finset.card he)
  obtain ⟨sp,hsp⟩ := p.property.2.2.1
  obtain ⟨sq,hsq⟩ := q.property.2.2.1
  have hlen : sp.reverse.length = sq.reverse.length := by
    have he := (hsize p hp).trans (hsize q hq).symm
    rw [hsp,hsq] at he
    simp at he ⊢
    exact he
  have hrev (t : State G a b R) (s : List V) (ht : t.val = s ++ [b,a]) :
      t.val.reverse = a :: b :: s.reverse := by simp [ht]
  have hn (t : State G a b R) : t.val.reverse.Nodup := List.nodup_reverse.mpr t.property.1
  have hc (t : State G a b R) : t.val.reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (t.property.2.1.imp (fun _ _ h => h.symm))
  have hr (t : State G a b R) (ht : ∀ v ∈ t.val, v ∈ R) : ∀ v ∈ t.val.reverse, v ∈ R :=
    fun v hv => ht v (List.mem_reverse.mp hv)
  have he := anchored_chains_unique deg a b sp.reverse sq.reverse
    (hrev p sp hsp ▸ hc p) (hrev q sq hsq ▸ hc q)
    (hrev p sp hsp ▸ hn p) (hrev q sq hsq ▸ hn q)
    (hrev p sp hsp ▸ hr p hp) (hrev q sq hsq ▸ hr q hq) hlen
  apply Subtype.ext
  apply List.reverse_injective
  rw [hrev p sp hsp, hrev q sq hsq, he]

/-- A closed anchored state gives a graph cycle whose length is its path-list size. -/
private theorem cycle_of_closure (p : State G a b R) (hclose : G.Adj (head p) a) :
    ∃ c : G.Walk a a, c.IsCycle ∧ c.length = p.val.length ∧ c.support = a :: p.val := by
  obtain ⟨u,v,w,l,hp⟩ := two_head_vertices p
  obtain ⟨q,hq⟩ := p.property.2.2.1
  let L := a :: p.val
  have hL : L.IsChain G.Adj := by
    change (a :: p.val).IsChain G.Adj
    rw [hp, List.isChain_cons_cons]
    exact ⟨by simpa [head,hp] using hclose.symm, hp ▸ p.property.2.1⟩
  let hne : L ≠ [] := by exact List.cons_ne_nil _ _
  let c := SimpleGraph.Walk.ofSupport L hne hL
  have hend : L.getLast hne = a := by simp [L,hq]
  let c' : G.Walk a a := c.copy rfl hend
  have hcL : c'.support = L := (c.support_copy rfl hend).trans
    (SimpleGraph.Walk.support_ofSupport hne hL)
  have hlen : c'.length = p.val.length := by
    rw [show c'.length = c.length from c.length_copy rfl hend]
    simpa [L] using (SimpleGraph.Walk.length_ofSupport hne hL)
  refine ⟨c',?_,hlen,hcL⟩
  apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_,by simpa only [hlen] using p.property.2.2.2.1⟩
  have hnotnil : ¬c'.Nil := by
    intro h
    have h0 := h.length_eq_zero
    have h3 := p.property.2.2.2.1
    omega
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil c' hnotnil, hcL]
  exact p.property.1

open SimpleGraph

private theorem state_from_cycle {V : Type} [DecidableEq V] {G : SimpleGraph V} (a : V)
    (w : G.Walk a a) (hw : w.IsCycle) :
    ∃ p : State G a w.snd w.support.toFinset,
      G.Adj (head p) a ∧ (∀ v ∈ p.val, v ∈ w.support.toFinset) ∧
      w.support.toFinset.card = w.length ∧ p.val = w.reverse.support.tail := by
  have hn : ¬w.Nil := by
    intro h
    have hz := h.length_eq_zero
    have h3 := hw.three_le_length
    omega
  let t := w.reverse.support.tail
  have hwR : w.reverse.IsCycle := Walk.isCycle_reverse.mpr hw
  have htN : t.Nodup := hwR.support_nodup
  have htC : t.IsChain G.Adj := w.reverse.isChain_adj_support.tail
  have hlen : t.length = w.length := by
    simp [t,Walk.length_support]
  have hset : t.toFinset = w.support.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    have hmem : x ∈ w.reverse.support ↔ x ∈ w.support := by simp
    rw [← hmem, ← w.reverse.cons_tail_support]
    constructor
    · exact List.mem_cons_of_mem _
    · intro hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact w.reverse.end_mem_tail_support (by simpa using hn)
      · exact hm
  have hs : ∃ s : List V, w.support = a :: w.snd :: s := by
    cases w with
    | nil => exact False.elim (hn (by simp))
    | cons h p =>
      refine ⟨p.support.tail,?_⟩
      rw [Walk.support_cons, Walk.snd_cons]
      exact congrArg (List.cons a) p.cons_tail_support.symm
  obtain ⟨s,hs⟩ := hs
  have hsuf : ∃ q : List V, t = q ++ [w.snd,a] := by
    have hrev : w.reverse.support = s.reverse ++ [w.snd,a] := by simp [Walk.support_reverse,hs]
    have he : a :: t = s.reverse ++ [w.snd,a] := w.reverse.cons_tail_support.trans hrev
    have hsn : s.reverse ≠ [] := by
      intro hn'
      have h1 := congrArg List.length he
      simp [hn'] at h1
      have h3 := hw.three_le_length
      omega
    cases hspec : s.reverse with
    | nil => exact False.elim (hsn hspec)
    | cons x xs =>
      refine ⟨xs,?_⟩
      rw [hspec] at he
      exact (List.cons.inj he).2
  let p : State G a w.snd w.support.toFinset :=
    ⟨t,htN,htC,hsuf,hlen.symm ▸ hw.three_le_length,fun v hv =>
      List.mem_toFinset.mp (hset.symm ▸ hv)⟩
  have hc : G.Adj (head p) a := by
    have he : w.reverse.support = a :: t := w.reverse.cons_tail_support.symm
    have hh := w.reverse.isChain_adj_support
    obtain ⟨u,v,z,l,h⟩ := two_head_vertices p
    have ht : t = u :: v :: z :: l := h
    rw [he,ht,List.isChain_cons_cons] at hh
    rw [head_eq_of_cons p h]
    exact hh.1.symm
  have hcard : w.support.toFinset.card = w.length := by
    exact (congrArg Finset.card hset).symm.trans ((List.toFinset_card_of_nodup htN).trans hlen)
  exact ⟨p,hc,fun v hv => hset ▸ List.mem_toFinset.mpr hv,hcard,rfl⟩

private theorem walk_of_state (p : State G a b R) :
    ∃ w : G.Walk a (head p), w.IsPath ∧ w.support = p.val.reverse ∧
      w.length + 1 = p.val.length := by
  obtain ⟨xs, hxs⟩ := p.property.2.2.1
  have hn : p.val ≠ [] := by simp [hxs]
  let w := Walk.ofSupport p.val hn p.property.2.1
  have he : p.val.getLast hn = a := by
    rw [List.getLast_eq_iff_getLast?_eq_some]
    simp [hxs]
  let w' : G.Walk (head p) a := w.copy rfl he
  have hs : w'.support = p.val :=
    (w.support_copy rfl he).trans (Walk.support_ofSupport hn p.property.2.1)
  have hp : w'.IsPath := by simpa [Walk.isPath_def, hs] using p.property.1
  refine ⟨w'.reverse, hp.reverse, by simp [Walk.support_reverse, hs], ?_⟩
  simpa [Walk.support_reverse, hs] using (Walk.length_support w'.reverse).symm

private theorem state_head_mem (p : State G a b R) : head p ∈ p.val :=
  List.head_mem (by intro h; have hl := p.property.2.2.2.1; simp [h] at hl)

private theorem state_support_as_finset (p : State G a b R)
    (hG : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ R ∧ y ∈ R) :
    p.val.toFinset = R := by
  ext x
  refine ⟨fun hx => ?_, fun hx => List.mem_toFinset.mpr (p.property.2.2.2.2 x hx)⟩
  obtain ⟨w, _, hs, hl⟩ := walk_of_state p
  have hW : 0 < w.length := by
    have h := p.property.2.2.2.1
    omega
  have hm : x ∈ w.support := by simp [hs, List.mem_toFinset.mp hx]
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hm
  by_cases hlt : i < w.length
  · exact (hG (w.toSubgraph.adj_sub (w.toSubgraph_adj_getVert hlt))).1
  · have he : i - 1 + 1 = i := by omega
    have hh := w.toSubgraph_adj_getVert (show i - 1 < w.length by omega)
    rw [he] at hh
    exact (hG (w.toSubgraph.adj_sub hh)).2

open Finset SimpleGraph

end OMA.ChordsCubic

namespace OMA.ChordsCut

open SimpleGraph Finset

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

private def offSet (B : Finset V) (e : Sym2 V) : Prop := Disjoint B e.toFinset

private instance (B : Finset V) : DecidablePred (offSet B) := fun _ => inferInstanceAs (Decidable (Disjoint _ _))

private theorem offSet_pair (B : Finset V) (x y : V) :
    offSet B s(x, y) ↔ x ∉ B ∧ y ∉ B := by
  unfold offSet
  rw [Finset.disjoint_left]
  constructor
  · intro h
    exact ⟨fun hx => h hx (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)),
      fun hy => h hy (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))⟩
  · rintro ⟨hx, hy⟩ v hv he
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp he) with rfl | rfl
    · exact hx hv
    · exact hy hv

private def keepEdges (B : Finset V) {a b : V} (w : G.Walk a b) : Finset (Sym2 V) :=
  w.edges.toFinset.filter (offSet B)

private theorem filtered_card {α : Type} [DecidableEq α] (l : List α) (h : l.Nodup)
    (p : α → Prop) [DecidablePred p] :
    (l.toFinset.filter p).card = (l.filter p).length := by
  rw [List.filter_toFinset, List.toFinset_card_of_nodup (h.filter _)]

/-- Every visit to an independent set uses two incident edges, except at an endpoint. -/
private theorem count_edges {a b : V} (w : G.Walk a b) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) :
    (w.edges.filter (offSet B)).length + 2 * (w.support.filter (· ∈ B)).length =
      w.length + (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) := by
  induction w with
  | @nil x => by_cases h : x ∈ B <;> simp [h]
  | @cons x y z hxy p ih =>
    have hs : offSet B s(x, y) ↔ x ∉ B ∧ y ∉ B := offSet_pair B x y
    by_cases hx : x ∈ B
    · have hy := hi hxy hx
      simp [Walk.edges_cons, Walk.support_cons, hs, hx, hy] at ih ⊢
      omega
    · by_cases hy : y ∈ B <;>
        simp [Walk.edges_cons, Walk.support_cons, hs, hx, hy] at ih ⊢ <;> omega

private theorem count_path {a b : V} {w : G.Walk a b} (hw : w.IsPath) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) :
    (keepEdges B w).card + 2 * (w.support.toFinset ∩ B).card =
      w.length + (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) := by
  have he : w.support.toFinset ∩ B = w.support.toFinset.filter (· ∈ B) := by ext; simp
  rw [keepEdges, filtered_card _ hw.isTrail.edges_nodup, he,
    filtered_card _ hw.support_nodup]
  exact count_edges w B hi

private theorem count_cycle {a : V} {w : G.Walk a a} (hw : w.IsCycle) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) :
    (keepEdges B w).card + 2 * (w.support.toFinset ∩ B).card = w.length := by
  have he : w.support.toFinset = w.support.tail.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    rw [← w.cons_tail_support, List.mem_cons]
    exact ⟨fun h => h.elim (fun h => h ▸ w.end_mem_tail_support hw.not_nil) id, Or.inr⟩
  have he' : w.support.tail.toFinset ∩ B = w.support.tail.toFinset.filter (· ∈ B) := by
    ext
    simp
  have h := count_edges w B hi
  rw [← w.cons_tail_support] at h
  rw [keepEdges, filtered_card _ hw.isTrail.edges_nodup, he, he',
    filtered_card _ hw.support_nodup]
  by_cases ha : a ∈ B
  · simp only [List.filter_cons, ha, decide_true, if_pos rfl, if_true,
      List.length_cons] at h
    omega
  · simp only [List.filter_cons, ha, decide_false, Bool.false_eq_true, if_false] at h
    omega

private theorem spanning_path_keeps_edges {a b v : V} {w : G.Walk a b} {c : G.Walk v v}
    (hw : w.IsPath) (hc : c.IsCycle) (B : Finset V) (ha : a ∈ B)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B)
    (hs : w.support.toFinset = c.support.toFinset) (hl : w.length + 1 = c.length)
    (he : keepEdges B w ⊆ keepEdges B c) :
    b ∉ B ∧ keepEdges B w = keepEdges B c := by
  have hp := count_path hw B hi
  have hc' := count_cycle hc B hi
  have hle := card_le_card he
  rw [hs, if_pos ha] at hp
  have hb : b ∉ B := by
    intro hb
    rw [if_pos hb] at hp
    omega
  rw [if_neg hb] at hp
  exact ⟨hb, eq_of_subset_of_card_le he (by omega)⟩

private theorem spanning_cycle_keeps_edges {a v : V} {w : G.Walk a a} {c : G.Walk v v}
    (hw : w.IsCycle) (hc : c.IsCycle) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B)
    (hs : w.support.toFinset = c.support.toFinset) (hl : w.length = c.length)
    (he : keepEdges B w ⊆ keepEdges B c) : keepEdges B w = keepEdges B c := by
  have hp := count_cycle hw B hi
  have hc' := count_cycle hc B hi
  rw [hs, hl] at hp
  exact eq_of_subset_of_card_le he (by omega)

end OMA.ChordsCut

namespace OMA.ChordsCubic

open SimpleGraph Finset
open OMA.ChordsCut

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

private theorem keptEdges_sub (B : Finset V) {a b u : V}
    (w : G.Walk a b) (c : G.Walk u u)
    (hbase : ∀ ⦃x y : V⦄, G.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y) :
    keepEdges B w ⊆ keepEdges B c := by
  intro e
  induction e using Sym2.ind with
  | h x y =>
    simp only [keepEdges, mem_filter, List.mem_toFinset, offSet_pair,
      ← Walk.adj_toSubgraph_iff_mem_edges]
    rintro ⟨hw, hx, hy⟩
    exact ⟨hbase (w.toSubgraph.adj_sub hw) hx hy, hx, hy⟩

private theorem odd_state_endpoint [DecidableRel G.Adj] {a b : V} {c : G.Walk a a}
    (hc : c.IsCycle) (B : Finset V) (ha : a ∈ B)
    (hB : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B)
    (hG : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset)
    (hbase : ∀ ⦃x y : V⦄, G.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y)
    (hodd : ∀ x ∉ B, (∃ y ∈ B, G.Adj x y) → Odd (G.degree x))
    (p : State G a b c.support.toFinset) :
    Odd (G.degree (head p)) ↔ head p ∈ c.support.toFinset := by
  have hr := state_support_as_finset p hG
  have hpr : head p ∈ c.support.toFinset :=
    (congrArg (fun s : Finset V => head p ∈ s) hr).mp
      (List.mem_toFinset.mpr (state_head_mem p))
  refine ⟨fun _ => hpr, fun _ => ?_⟩
  obtain ⟨w, hw, hs, hl⟩ := walk_of_state p
  have hs' : w.support.toFinset = c.support.toFinset := by
    rw [hs, List.toFinset_reverse, hr]
  have he := (state_from_cycle a c hc).choose_spec.2.2.1
  have hcard := List.toFinset_card_of_nodup p.property.1
  rw [hr, he] at hcard
  obtain ⟨hz, hk⟩ := spanning_path_keeps_edges hw hc B ha hB hs' (hl.trans hcard.symm)
    (keptEdges_sub B w c hbase)
  apply hodd _ hz
  by_contra! hnone
  have hnot : ¬w.Nil := by
    have hlen := p.property.2.2.2.1
    exact Walk.not_nil_iff_lt_length.mpr (by omega)
  have hsub : c.toSubgraph.neighborSet (head p) ⊆ w.toSubgraph.neighborSet (head p) := by
    intro y hy
    change c.toSubgraph.Adj (head p) y at hy
    have hyB : y ∉ B := fun hyB => hnone y hyB (c.toSubgraph.adj_sub hy)
    have he' : s(head p, y) ∈ keepEdges B c :=
      mem_filter.mpr ⟨List.mem_toFinset.mpr (Walk.adj_toSubgraph_iff_mem_edges.mp hy),
        (offSet_pair B _ _).mpr ⟨hz, hyB⟩⟩
    rw [← hk] at he'
    exact Walk.adj_toSubgraph_iff_mem_edges.mpr (List.mem_toFinset.mp (mem_filter.mp he').1)
  have hle := Set.ncard_le_ncard hsub
  rw [hc.ncard_neighborSet_toSubgraph_eq_two (List.mem_toFinset.mp hpr),
    hw.neighborSet_toSubgraph_endpoint hnot, Set.ncard_singleton] at hle
  omega

private theorem chain_in_cycle {a : V} (c : G.Walk a a) :
    c.support.IsChain c.toSubgraph.spanningCoe.Adj := by
  let D := c.toSubgraph.spanningCoe
  have hE : ∀ e ∈ c.edges, e ∈ D.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      exact D.mem_edgeSet.mpr (Walk.adj_toSubgraph_iff_mem_edges.mpr he)
  let w := c.transfer D (fun e he => hE e he)
  have hs : w.support = c.support := Walk.support_transfer _ _
  exact hs ▸ w.isChain_adj_support

private theorem rim_at_most_two {a : V} {c : G.Walk a a} (hc : c.IsCycle)
    {x y z v : V} (hv : v ∈ c.support)
    (hx : c.toSubgraph.Adj v x) (hy : c.toSubgraph.Adj v y) (hz : c.toSubgraph.Adj v z)
    (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  classical
  let D := c.toSubgraph.spanningCoe
  by_contra hyz
  have hsub : ({x,y,z} : Finset V) ⊆ D.neighborFinset v := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact D.mem_neighborFinset _ _ |>.mpr hx
    · exact D.mem_neighborFinset _ _ |>.mpr hy
    · exact D.mem_neighborFinset _ _ |>.mpr hz
  have hn := card_le_card hsub
  have hcard : D.degree v = 2 := by
    rw [← D.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact hc.ncard_neighborSet_toSubgraph_eq_two hv
  rw [D.card_neighborFinset_eq_degree, hcard] at hn
  simpa [hxy, hxz, hyz] using hn

private theorem snd_from_support {a u v : V} {w : G.Walk a a} {xs : List V}
    (h : w.support = u :: v :: xs) : w.snd = v := by
  cases w with
  | nil => simp at h
  | @cons _ y _ hadj p =>
    rw [Walk.support_cons, ← p.cons_tail_support] at h
    simpa [Walk.snd_cons] using (List.cons.inj (List.cons.inj h).2).1

/-- In the spanning case, the two distinct closing states give distinct cycles through the fixed edge. -/
private theorem second_cycle [DecidableRel G.Adj] {a : V} {c : G.Walk a a}
    (hc : c.IsCycle) (B : Finset V) (ha : a ∈ B)
    (hB : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B)
    (hG : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset)
    (hbase : ∀ ⦃x y : V⦄, G.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y)
    (hodd : ∀ x ∉ B, (∃ y ∈ B, G.Adj x y) → Odd (G.degree x)) :
    ∃ d : G.Walk a a, d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      d.toSubgraph.Adj a c.snd ∧ d.toSubgraph ≠ c.toSubgraph := by
  classical
  let R := c.support.toFinset
  obtain ⟨p, hp, hpR, hcard, hpVal⟩ := state_from_cycle a c hc
  have hr : 3 ≤ R.card := hcard.symm ▸ hc.three_le_length
  obtain ⟨q, hqp, hq⟩ := exists_second_closure hr
    (odd_state_endpoint hc B ha hB hG hbase hodd) p hp
  obtain ⟨d, hd, _, hdS⟩ := cycle_of_closure q hq
  have hqR := state_support_as_finset q hG
  have hds : d.support.toFinset = R := by
    rw [hdS, List.toFinset_cons, hqR, insert_eq_of_mem]
    exact hqR ▸ List.mem_toFinset.mpr (anchor_in_state q)
  obtain ⟨xs, hxs⟩ := q.property.2.2.1
  have hrev : d.reverse.support = a :: c.snd :: (xs.reverse ++ [a]) := by
    simp [Walk.support_reverse, hdS, hxs]
  have hfix := d.reverse.toSubgraph_adj_snd hd.reverse.not_nil
  rw [snd_from_support hrev, Walk.toSubgraph_reverse] at hfix
  refine ⟨d, hd, hds, hfix, ?_⟩
  intro heq
  let D := c.toSubgraph.spanningCoe
  have hpC : p.val.IsChain D.Adj := by
    rw [hpVal]
    simpa only [D, Walk.toSubgraph_reverse] using (chain_in_cycle c.reverse).tail
  have hqC : q.val.IsChain D.Adj := by
    have h := chain_in_cycle d
    rw [heq, hdS] at h
    exact h.tail
  let P : State D a c.snd R := ⟨p.val,p.property.1,hpC,p.property.2.2⟩
  let Q : State D a c.snd R := ⟨q.val,q.property.1,hqC,q.property.2.2⟩
  have hdeg v (hv : v ∈ R) x y z (_ : x ∈ R) (_ : y ∈ R) (_ : z ∈ R)
      (hx : D.Adj v x) (hy : D.Adj v y) (hz : D.Adj v z) (hxy : x ≠ y) (hxz : x ≠ z) :
      y = z := rim_at_most_two hc (List.mem_toFinset.mp hv) hx hy hz hxy hxz
  have hPQ : Q = P := state_unique_on_support hdeg P Q hpR
    (fun v hv => hqR ▸ List.mem_toFinset.mpr hv)
  exact hqp (Subtype.ext (congrArg (fun t : State D a c.snd R => t.val) hPQ))

end OMA.ChordsCubic

namespace OMA.ChordsThomassen

open SimpleGraph OMA.S_opg_chords_of_longest_cycles

/-- The parity lemma, in the form used by the reduction. -/
private theorem parity_stmt : ParityStmt := by
  intro V _ _ G _ a c hc B ha hB hG hbase hodd
  exact OMA.ChordsCubic.second_cycle hc B ha hB hG hbase hodd

/-- The two rim neighbours and the unique spoke exhaust the neighbourhood. -/
private theorem degree_on_rim {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hrim : ∀ x ∈ c.support, ∀ y ∈ c.support, G.Adj x y → s(x,y) ∈ c.edges)
    (hout : ∀ x ∈ c.support, ∃ y, y ∉ c.support ∧ G.Adj x y)
    (huniq : ∀ x ∈ c.support, ∀ y z, y ∉ c.support → z ∉ c.support →
      G.Adj x y → G.Adj x z → y = z) (x : V) (hx : x ∈ c.support) :
    G.degree x = 3 := by
  classical
  obtain ⟨y, hy, hxy⟩ := hout x hx
  let D := c.toSubgraph.spanningCoe
  have hn : y ∉ D.neighborFinset x := by
    intro h
    have e : c.toSubgraph.Adj x y := (D.mem_neighborFinset x y).mp h
    exact hy (Walk.mem_support_of_adj_toSubgraph e.symm)
  have he : G.neighborFinset x = insert y (D.neighborFinset x) := by
    ext z
    rw [Finset.mem_insert, G.mem_neighborFinset, D.mem_neighborFinset]
    constructor
    · intro hxz
      by_cases hz : z ∈ c.support
      · exact Or.inr (Walk.adj_toSubgraph_iff_mem_edges.mpr (hrim x hx z hz hxz))
      · exact Or.inl (huniq x hx z y hz hy hxz hxy)
    · rintro (rfl | h)
      · exact hxy
      · exact c.toSubgraph.spanningCoe_le h
  rw [← G.card_neighborFinset_eq_degree, he, Finset.card_insert_of_notMem hn,
    D.card_neighborFinset_eq_degree, rim_degree hc hx]

end OMA.ChordsThomassen


open private OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.RimSystem
  OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Packed
  OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs
  OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.feet from
  OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1

open OMA.S_opg_chords_of_longest_cycles OMA.ChordsThomassen in
theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro V _ Q u d packed _ _ _ disj
  obtain ⟨hcyc, _, hrim, hout, hreach⟩ := packed.1
  have onTail (x : V) : x ∈ d.support ↔ x ∈ d.support.tail := by
    rw [← d.cons_tail_support, List.mem_cons]
    exact ⟨fun h => h.elim (fun h => h ▸ d.end_mem_tail_support hcyc.not_nil) id, Or.inr⟩
  have huniq : ∀ x ∈ d.support, ∀ y z, y ∉ d.support → z ∉ d.support →
      Q.Adj x y → Q.Adj x z → y = z := by
    intro x hx y z hy hz hxy hxz
    by_contra hne
    let H := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs Q d.support.tail
    have my : y ∈ H := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun h => hy ((onTail y).mpr h), x, hxy.symm⟩
    have mz : z ∈ H := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun h => hz ((onTail z).mpr h), x, hxz.symm⟩
    have mx := List.mem_toFinset.mpr ((onTail x).mp hx)
    exact Finset.disjoint_left.mp (disj my mz hne)
      (Finset.mem_filter.mpr ⟨mx, hxy.symm⟩) (Finset.mem_filter.mpr ⟨mx, hxz.symm⟩)
  by_contra hno
  have hlong : IsLongestCycle d := by
    refine ⟨hcyc, fun v p hp => le_of_not_gt ?_⟩
    exact fun h => hno ⟨v, p, hp, h⟩
  have hdeg : ∀ x ∈ d.support, Q.degree x = 3 :=
    degree_on_rim hcyc hrim hout huniq
  have hchord := cubic_dominated OMA.ChordsTransversal.cycle_transversal parity_stmt
    V Q u d hreach hdeg hlong (fun x hx => (hout x hx).imp fun _ h => h.symm)
  obtain ⟨x, y, hxy, hx, hy, he⟩ := hchord
  exact he (hrim x hx y hy hxy)
