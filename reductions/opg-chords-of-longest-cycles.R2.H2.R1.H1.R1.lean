import OMAReductions.R_opg_chords_of_longest_cycles_R2_H2_R1
import Mathlib

/-!
# Thomassen's cubic longest-cycle theorem

Partition the cycle vertices by the components obtained after removing all edges internal to
the cycle's vertex set. Three-connectivity gives each class at least three vertices. An independent
transversal supplies centers for the stars in the auxiliary graph. The cycle-parity lemma gives an
alternative spanning cycle, and an overlap argument gives one that uses both kinds of edge at a
center. Replacing the added edges by paths in the attachment components gives a longer cycle.

The graph argument is from C. Thomassen, *Chords of Longest Cycles in Cubic Graphs*,
J. Combin. Theory Ser. B 71 (1997), 211–214, https://doi.org/10.1006/jctb.1997.1776.
The transversal theorem is the single-cycle case of Aharoni, Holzman, Howard and Sprüssel,
*Cooperative Colorings and Independent Systems of Representatives*, Theorem 5.1. It follows
from the cycle-plus-triangles theorem of Fleischner and Stiebitz. The path-rotation formulation
of the parity lemma uses the cut-edge count as in Li and Liu, *Bound vertices of longest paths
between two vertices in cubic graphs*, Lemmas 2.2, 2.4 and 2.5, https://arxiv.org/abs/2406.07942.
-/

namespace OMA.R_opg_chords_of_longest_cycles_R2_H2_R1_H1_R1

open SimpleGraph Finset OMA.S_opg_chords_of_longest_cycles

/-- A partition of the vertices of a cycle into classes of size at least three has an
independent transversal. The class function is only used on the cycle's support. -/
def H1 : Prop :=
  ∀ (V ι : Type) [DecidableEq V] [DecidableEq ι] (G : SimpleGraph V)
    (u : V) (c : G.Walk u u) (cls : V → ι), c.IsCycle →
    (∀ x ∈ c.support, 3 ≤ (c.support.toFinset.filter fun y => cls y = cls x).card) →
    ∃ A : Finset V, (∀ a ∈ A, a ∈ c.support) ∧
      (∀ x ∈ c.support, ∃! a, a ∈ A ∧ cls a = cls x) ∧
      (∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A)

/-- The spanning-cycle path-rotation lemma. If every edge of the graph is on the cycle
or touches the independent set, and every vertex outside that set adjacent to it has odd
degree, then a prescribed cycle edge starting in the set lies on a second spanning cycle. -/
def H2 : Prop :=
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
    (hc : c.IsCycle) (hreg : G.IsRegularOfDegree 3)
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
    rim_degree hc hx, hreg x] at hcard
  change A.degree x ≤ 1
  omega

/-- Every component with an outside vertex has at least three attachments to the cycle. -/
private theorem three_attachments {G : SimpleGraph V} (hk : IsKConnected G 3)
    {u : V} {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : c.IsCycle) {x : V} (hx : x ∉ c.support)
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
  obtain ⟨p⟩ := (hk.2 T hT).preconnected (⟨x, hxT⟩ : U) (⟨z, hzT⟩ : U)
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
    (hc : c.IsCycle) (hreg : G.IsRegularOfDegree 3)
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
    (hc : IsLongestCycle c) (hreg : G.IsRegularOfDegree 3)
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
private theorem three_in_class {G : SimpleGraph V} (hk : IsKConnected G 3)
    {u : V} {c : G.Walk u u}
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
  have hcard := three_attachments hk hK hc hy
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
    (hc : IsLongestCycle c) (hreg : G.IsRegularOfDegree 3)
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
    (hc : IsLongestCycle c) (hreg : G.IsRegularOfDegree 3)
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

private theorem first_alternative_cycle (parity : H2) {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : IsLongestCycle c) (hreg : G.IsRegularOfDegree 3)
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

private theorem second_cycle_through (parity : H2) [DecidableRel H.Adj] {u a b : V} {c : H.Walk u u}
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
private theorem increase_overlap (parity : H2) [DecidableRel H.Adj] {u v a b : V}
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

private theorem mixed_cycle_of_second (parity : H2) [DecidableRel H.Adj] {u a b : V} {c : H.Walk u u}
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

private theorem mixed_auxiliary_cycle (parity : H2) {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : OMA.S_opg_chords_of_longest_cycles.IsLongestCycle c)
    (hreg : G.IsRegularOfDegree 3)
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
    (hc : c.IsCycle) (hreg : G.IsRegularOfDegree 3)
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
    (hc : c.IsCycle) (hreg : G.IsRegularOfDegree 3)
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
    (hc : c.IsCycle) (hreg : G.IsRegularOfDegree 3)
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
    (hc : IsLongestCycle c) (hreg : G.IsRegularOfDegree 3)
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

theorem main : H1 → H2 → OMA.R_opg_chords_of_longest_cycles_R2_H2_R1.H1 := by
  intro transversal parity V _ _ G _ hk _ hreg u c hc hout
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

end OMA.R_opg_chords_of_longest_cycles_R2_H2_R1_H1_R1
