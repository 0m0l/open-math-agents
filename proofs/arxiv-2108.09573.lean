import OMAStatements.S_arxiv_2108_09573
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged reduction arxiv-2108.09573.R1.

/-!
Reduction of Conjectures 16 and 17 of Sedlar and Škrekovski (arXiv 2108.09573).

Credit: @bigdegenenergy

* H1 (provable now, proved in the paper): if `δ(G) ≥ 3` then both bounds hold. The handshake
  lemma gives `2|E| ≥ 3n`, so `2c(G) - 1 ≥ n + 1`, and `S = V` distinguishes all vertex pairs
  and all edge pairs, so `dim G ≤ n` and `edim G ≤ n`. The cycle exclusion is not needed.
* H2 (open remainder): connected, non-cycle graphs with `δ(G) ≥ 2` that have a vertex of
  degree exactly `2`.

Combination: given `δ(G) ≥ 2`, either every degree is at least `3` (use H1), or some vertex
has degree below `3`, which is then exactly `2` (use H2).
-/

namespace OMA.R_arxiv_2108_09573_R1

/-- Minimum degree at least three: both bounds hold. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∀ v, 3 ≤ (G.neighborSet v).ncard) →
      (OMA.S_arxiv_2108_09573.dim G : ℤ) ≤ 2 * OMA.S_arxiv_2108_09573.cyclomatic G - 1 ∧
      (OMA.S_arxiv_2108_09573.edim G : ℤ) ≤ 2 * OMA.S_arxiv_2108_09573.cyclomatic G - 1

/-- The open remainder: minimum degree two attained by some vertex, and `G` not a cycle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∀ v, 2 ≤ (G.neighborSet v).ncard) →
    (∃ v, (G.neighborSet v).ncard = 2) →
    IsEmpty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)) →
      (OMA.S_arxiv_2108_09573.dim G : ℤ) ≤ 2 * OMA.S_arxiv_2108_09573.cyclomatic G - 1 ∧
      (OMA.S_arxiv_2108_09573.edim G : ℤ) ≤ 2 * OMA.S_arxiv_2108_09573.cyclomatic G - 1


end OMA.R_arxiv_2108_09573_R1

-- Adapted from proofs/arxiv-2108.09573.R1.H1.lean.
namespace Child0

/-!
Step H1 of reduction arxiv-2108.09573.R1: minimum degree at least three.

Credit: @bigdegenenergy

Handshake: `2|E| ≥ 3n`, so `2c - 1 ≥ n + 1`, while the whole vertex set is both a vertex and an
edge metric generator, so `dim G ≤ n` and `edim G ≤ n`.
-/

namespace OMA.H1Proof_arxiv_2108_09573

open OMA.S_arxiv_2108_09573

lemma dist_ne_zero {V : Type} {G : SimpleGraph V} (hc : G.Connected) {x y : V} (h : x ≠ y) :
    G.dist x y ≠ 0 := by
  intro h0
  exact h (((hc.preconnected x y).dist_eq_zero_iff).1 h0)

lemma univ_vertex {V : Type} [Fintype V] {G : SimpleGraph V} (hc : G.Connected) :
    IsVertexGenerator G Finset.univ := by
  intro u v huv
  refine ⟨u, Finset.mem_univ _, ?_⟩
  rw [SimpleGraph.dist_self]
  exact (dist_ne_zero hc huv).symm

lemma univ_edge {V : Type} [Fintype V] {G : SimpleGraph V} (hc : G.Connected) :
    IsEdgeGenerator G Finset.univ := by
  intro a b c d hab hcd hne
  by_cases hac : a = c ∨ a = d
  · have hb : b ≠ c ∧ b ≠ d := by
      rcases hac with rfl | rfl
      · refine ⟨hab.ne.symm, ?_⟩
        intro h; subst h; exact hne rfl
      · refine ⟨?_, hab.ne.symm⟩
        intro h; subst h; exact hne Sym2.eq_swap
    refine ⟨b, Finset.mem_univ _, ?_⟩
    have h1 := dist_ne_zero hc hb.1
    have h2 := dist_ne_zero hc hb.2
    simp only [SimpleGraph.dist_self]
    omega
  · push_neg at hac
    refine ⟨a, Finset.mem_univ _, ?_⟩
    have h1 := dist_ne_zero hc hac.1
    have h2 := dist_ne_zero hc hac.2
    simp only [SimpleGraph.dist_self]
    omega

theorem dim_le {V : Type} [Fintype V] {G : SimpleGraph V} (hc : G.Connected) :
    dim G ≤ Fintype.card V :=
  Nat.sInf_le ⟨Finset.univ, Finset.card_univ, univ_vertex hc⟩

theorem edim_le {V : Type} [Fintype V] {G : SimpleGraph V} (hc : G.Connected) :
    edim G ≤ Fintype.card V :=
  Nat.sInf_le ⟨Finset.univ, Finset.card_univ, univ_edge hc⟩

theorem card_le {V : Type} [Fintype V] (G : SimpleGraph V)
    (hdeg : ∀ v, 3 ≤ (G.neighborSet v).ncard) :
    3 * Fintype.card V ≤ 2 * G.edgeSet.ncard := by
  classical
  have hd : ∀ v, (G.neighborSet v).ncard = G.degree v := by
    intro v
    rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.card_neighborSet_eq_degree,
      Set.toFinset_card]
  have he : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset]
  rw [he, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  have : ∑ _v : V, 3 ≤ ∑ v, G.degree v :=
    Finset.sum_le_sum (fun v _ => by rw [← hd]; exact hdeg v)
  simpa [mul_comm] using this

end OMA.H1Proof_arxiv_2108_09573

theorem result : OMA.R_arxiv_2108_09573_R1.H1 := by
  intro V _ G hc hdeg
  have h1 := OMA.H1Proof_arxiv_2108_09573.dim_le hc
  have h2 := OMA.H1Proof_arxiv_2108_09573.edim_le hc
  have h3 := OMA.H1Proof_arxiv_2108_09573.card_le G hdeg
  unfold OMA.S_arxiv_2108_09573.cyclomatic
  constructor <;> omega

end Child0

-- Adapted from proofs/arxiv-2108.09573.R1.H2.lean.
namespace Child1

-- Credit: @longvvy

/-!
Use distance from a root as a height. Mark sinks, endpoints of horizontal
edges, and all but one lower neighbor at each merge. The root itself is
not needed: a mark above a vertex detects its height. We choose the root
so that one unit of the total budget is saved at a branching vertex.
-/

open SimpleGraph Finset OMA.S_arxiv_2108_09573

namespace MetricLandmarks

variable {V : Type} {G : SimpleGraph V}

private lemma stepTo (hc : G.Connected) {x y : V} (h : x ≠ y) :
    ∃ z, G.Adj x z ∧ G.dist z y + 1 = G.dist x y := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  cases p with
  | nil => exact (h rfl).elim
  | @cons _ z _ hx q =>
    refine ⟨z, hx, ?_⟩
    have ht := hc.dist_triangle (u := x) (v := z) (w := y)
    rw [dist_eq_one_iff_adj.mpr hx] at ht
    rw [Walk.length_cons] at hp
    have := SimpleGraph.dist_le q
    omega

private lemma propagate {P : V → Prop}
    (step : ∀ x y, G.Adj x y → P x → P y) {x y : V}
    (h : G.Reachable x y) (hx : P x) : P y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons ha _ ih => exact ih (step _ _ ha hx)

/-- If every observer has only one non-farther neighbor of v, each edge
at v is a bridge. In fact the side closer to v than to w is then closed
under taking neighbors after deleting vw. -/
private lemma rootAt (hc : G.Connected) {v w : V} (vw : G.Adj v w)
    (nb : ¬G.IsBridge s(v,w)) :
    ∃ r a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧
      G.dist r a ≤ G.dist r v ∧ G.dist r b ≤ G.dist r v := by
  by_contra! bad
  have closed : ∀ x y, (G.deleteEdges {s(v,w)}).Adj x y →
      G.dist x v < G.dist x w → G.dist y v < G.dist y w := by
    intro x y hxy hx
    obtain ⟨ha, ne⟩ := deleteEdges_adj.mp hxy
    by_contra! hy
    by_cases hv : x = v
    · subst x
      have ny : y ≠ w := by rintro rfl; exact ne (by simp)
      have := bad y y w ha vw ny (by simp)
      omega
    obtain ⟨z, hz, hdist⟩ := stepTo hc (Ne.symm hv)
    rw [SimpleGraph.dist_comm (u := z), SimpleGraph.dist_comm (u := v)] at hdist
    have hne : z ≠ w := by rintro rfl; omega
    have hl := ha.diff_dist_adj (u := z)
    have hr := ha.diff_dist_adj (u := w)
    rw [SimpleGraph.dist_comm (u := z) (v := x), SimpleGraph.dist_comm (u := z) (v := y)] at hl
    rw [SimpleGraph.dist_comm (u := w) (v := x), SimpleGraph.dist_comm (u := w) (v := y)] at hr
    have := bad y w z vw hz hne.symm hy
    omega
  rw [isBridge_iff, not_not] at nb
  have h := propagate (P := fun x => G.dist x v < G.dist x w) closed nb
    (by rw [SimpleGraph.dist_self, dist_eq_one_iff_adj.mpr vw]; decide)
  simp at h

variable [Fintype V] [DecidableRel G.Adj]

private lemma branchingCycle (hc : G.Connected) (deg : ∀ x, 2 ≤ G.degree x)
    (exc : IsEmpty (G ≃g cycleGraph (Fintype.card V))) :
    ∃ v w, 3 ≤ G.degree v ∧ G.Adj v w ∧ ¬G.IsBridge s(v,w) := by
  classical
  have na : ¬G.IsAcyclic := by
    intro ha
    have ht : G.IsTree := ⟨hc, ha⟩
    have hh := Finset.sum_le_sum (s := univ) (fun x _ => deg x)
    rw [sum_degrees_eq_twice_card_edges, sum_const, card_univ, smul_eq_mul] at hh
    have := ht.card_edgeFinset
    omega
  rw [isAcyclic_iff_free_cycleGraph] at na
  push Not at na
  obtain ⟨n, hn, hf⟩ := na
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨f⟩ := hf
  have inj : Function.Injective f := f.injective
  by_cases big : ∃ i, 3 ≤ G.degree (f i)
  · obtain ⟨i, hi⟩ := big
    have hh : (cycleGraph.cycle k).IsHamiltonianCycle :=
      Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
        ⟨cycleGraph.isCycle_cycle, by rw [cycleGraph.length_cycle, Fintype.card_fin]⟩
    obtain ⟨p, hp⟩ : ∃ p : G.Walk (f i) (f i), p.IsCycle :=
      ⟨_, (hh.isCycle.rotate (hh.mem_support i)).map (f := f.toHom) f.injective⟩
    cases p with
    | nil => exact (hp.not_nil .nil).elim
    | cons h q =>
      refine ⟨_, _, hi, h, fun hb => hb.notMem_edges_of_isCycle hp ?_⟩
      simp
  push Not at big
  have full (i) :
      ((cycleGraph (k+3)).neighborFinset i).image f = G.neighborFinset (f i) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      simp only [mem_neighborFinset] at hj ⊢
      exact f.toHom.map_adj hj
    rw [card_image_of_injective _ inj, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree, cycleGraph_degree_three_le]
    exact Nat.le_of_lt_succ (big i)
  have surj : Function.Surjective f := by
    intro y
    apply propagate (P := fun x => ∃ i, f i = x) _ (hc.preconnected (f 0) y) ⟨0, rfl⟩
    rintro _ b hab ⟨i, rfl⟩
    have hb : b ∈ G.neighborFinset (f i) := by simpa using hab
    rw [← full] at hb
    obtain ⟨j, _, hj⟩ := mem_image.mp hb
    exact ⟨j, hj⟩
  let e := Equiv.ofBijective f ⟨inj, surj⟩
  have iso : cycleGraph (k+3) ≃g G := by
    refine ⟨e, ?_⟩
    intro i j
    change G.Adj (f i) (f j) ↔ _
    constructor
    · intro ha
      have hb : f j ∈ G.neighborFinset (f i) := by simpa using ha
      rw [← full] at hb
      obtain ⟨l, hl, eq⟩ := mem_image.mp hb
      obtain rfl := inj eq
      simpa using hl
    · exact fun h => f.toHom.map_adj h
  have hn' : Fintype.card V = k + 3 := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  rw [hn'] at exc
  exact (exc.false iso.symm).elim

private noncomputable def lower (G : SimpleGraph V) [DecidableRel G.Adj] (r x : V) :=
  (G.neighborFinset x).filter fun y => G.dist r y < G.dist r x

private noncomputable def upper (G : SimpleGraph V) [DecidableRel G.Adj] (r x : V) :=
  (G.neighborFinset x).filter fun y => G.dist r x < G.dist r y

private lemma memLower {r x y : V} : y ∈ lower G r x ↔ G.Adj x y ∧ G.dist r y < G.dist r x := by
  simp [lower]

private lemma memUpper {r x y : V} : y ∈ upper G r x ↔ G.Adj x y ∧ G.dist r x < G.dist r y := by
  simp [upper]

private lemma balance (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    ∑ x, (lower G r x).card = ∑ x, (upper G r x).card := by
  simp only [lower, upper, neighborFinset_eq_filter, filter_filter, Finset.card_filter]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [SimpleGraph.adj_comm G y x]

/-- Above x means that x lies on a shortest path from the root to y. -/
private def Above (G : SimpleGraph V) (r x y : V) : Prop :=
  G.dist r y = G.dist r x + G.dist x y

/-- Omit a farthest parent from v. If a merge has a parent above v,
some marked parent then also lies above v. -/
private lemma marks (hc : G.Connected) (deg : ∀ x, 2 ≤ G.degree x)
    {r v : V} (dv : 3 ≤ G.degree v)
    (fork : ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧
      G.dist r a ≤ G.dist r v ∧ G.dist r b ≤ G.dist r v) :
    ∃ S : Finset V, (S.card : ℤ) ≤ 2 * cyclomatic G - 1 ∧
      (∀ x, x ∉ S → (upper G r x).Nonempty) ∧
      (∀ x y, G.Adj x y → G.dist r x = G.dist r y → x ≠ v → x ∈ S) ∧
      (∀ z x y, x ∈ lower G r z → y ∈ lower G r z → x ≠ y → x ∉ S →
        y ∈ S ∧ (Above G r v x → Above G r v y)) := by
  classical
  have parent (x) (hx : x ≠ r) : (lower G r x).Nonempty := by
    obtain ⟨y, h, he⟩ := stepTo hc hx
    rw [SimpleGraph.dist_comm (u := y), SimpleGraph.dist_comm (u := x)] at he
    exact ⟨y, memLower.mpr ⟨h, by omega⟩⟩
  have chooseP (x) : ∃ p : V, x ≠ r → p ∈ lower G r x ∧
      ∀ y ∈ lower G r x, G.dist v y ≤ G.dist v p := by
    by_cases h : x = r
    · exact ⟨r, fun hh => (hh h).elim⟩
    obtain ⟨p, hp⟩ := exists_max_image _ (G.dist v) (parent x h)
    exact ⟨p, fun _ => hp⟩
  choose p hp using chooseP
  let charge (x : V) := (lower G r x).erase (p x) ∪
    (if (upper G r x).card = 0 ∨
      (x ≠ v ∧ (lower G r x).card + (upper G r x).card < G.degree x)
     then {x} else ∅)
  let S := univ.biUnion charge
  have pay {x y} (h : y ∈ charge x) : y ∈ S := mem_biUnion.mpr ⟨x, mem_univ _, h⟩
  have splitDeg (x) : (lower G r x).card + (upper G r x).card ≤ G.degree x := by
    have hd : Disjoint (lower G r x) (upper G r x) := by
      apply Finset.disjoint_left.mpr
      intro y hy hz
      exact (memLower.mp hy).2.not_gt (memUpper.mp hz).2
    rw [← card_union_of_disjoint hd, ← card_neighborFinset_eq_degree]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have used (x) :
      (charge x).card + (if x = r then 0 else 2) + (if x = v then 1 else 0) +
        (upper G r x).card ≤ G.degree x + (lower G r x).card := by
    have h := splitDeg x
    have d := deg x
    have hh := card_union_le ((lower G r x).erase (p x))
      (if (upper G r x).card = 0 ∨
        (x ≠ v ∧ (lower G r x).card + (upper G r x).card < G.degree x)
       then {x} else ∅)
    unfold charge
    by_cases hx : x = r
    · have hn : r ≠ v := by
        rintro rfl
        obtain ⟨a, b, ha, _, _, hle, _⟩ := fork
        rw [SimpleGraph.dist_self] at hle
        exact ha.ne (hc.dist_eq_zero_iff.mp (by omega))
      have lo : lower G r r = ∅ := by ext; simp [memLower]
      have up : upper G r r = G.neighborFinset r := by
        ext y
        simp only [memUpper, mem_neighborFinset, SimpleGraph.dist_self, and_iff_left_iff_imp]
        exact fun hy => hc.pos_dist_of_ne hy.ne
      subst x
      simp [lo, up, hn, show G.degree r ≠ 0 by omega]
    have he := card_erase_add_one (hp x hx).1
    have hv : x = v → 3 ≤ G.degree x := by rintro rfl; exact dv
    have hf : x = v → (upper G r x).card + 2 ≤ G.degree x := by
      rintro rfl
      obtain ⟨a, b, ha, hb, hab, hla, hlb⟩ := fork
      have sub : ({a,b} : Finset V) ⊆ G.neighborFinset x \ upper G r x := by
        simp [Finset.insert_subset_iff, memUpper, ha, hb, not_lt.mpr hla, not_lt.mpr hlb]
      have size := card_le_card sub
      rw [card_pair hab, card_sdiff_of_subset (show upper G r x ⊆ G.neighborFinset x from
        filter_subset _ _), card_neighborFinset_eq_degree] at size
      omega
    by_cases heq : x = v
    · specialize hv heq
      specialize hf heq
      simp only [ne_eq, heq, not_true_eq_false, false_and, or_false] at hh ⊢
      subst x
      split_ifs at hh ⊢ <;> simp only [card_singleton, card_empty] at hh <;> omega
    · simp only [if_neg hx, if_neg heq] at hh ⊢
      split_ifs at hh ⊢ <;> simp only [card_singleton, card_empty] at hh <;> omega
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · have h := sum_le_sum (s := univ) (fun x _ => used x)
    simp only [sum_add_distrib, balance G r, sum_degrees_eq_twice_card_edges] at h
    have hr : ∑ x : V, (if x = r then 0 else 2 : ℕ) = (Fintype.card V - 1) * 2 := by
      simp_rw [← ite_not (x := (2 : ℕ)) (y := 0)]
      rw [← sum_filter]
      simp [filter_ne']
    rw [hr] at h
    simp at h
    have sz : S.card ≤ ∑ x, (charge x).card := card_biUnion_le
    have hV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    have edge : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
    unfold cyclomatic
    omega
  · intro x hx
    by_contra hempty
    have hz := Nat.eq_zero_of_not_pos (mt card_pos.mp hempty)
    exact hx (pay (x := x) (by simp [charge, card_eq_zero.mp hz]))
  · intro x y hxy he hne
    have hs : lower G r x ∪ upper G r x ⊂ G.neighborFinset x := by
      refine ⟨union_subset (filter_subset _ _) (filter_subset _ _), fun hh => ?_⟩
      have := hh (show y ∈ G.neighborFinset x by simpa using hxy)
      simp [memLower, memUpper, he] at this
    have hd : Disjoint (lower G r x) (upper G r x) :=
      disjoint_left.mpr fun _ a b => (memLower.mp a).2.not_gt (memUpper.mp b).2
    have hlt := card_lt_card hs
    rw [card_union_of_disjoint hd, card_neighborFinset_eq_degree] at hlt
    exact pay (x := x) (by simp [charge, hne, hlt])
  · intro z x y hx hy ne hn
    have ho : x = p z := by
      by_contra no
      exact hn (pay (x := z) (mem_union_left _ (mem_erase.mpr ⟨no, hx⟩)))
    refine ⟨pay (x := z) (mem_union_left _ (mem_erase.mpr ⟨by rw [← ho]; exact ne.symm, hy⟩)), ?_⟩
    intro h
    obtain ⟨ax, lx⟩ := memLower.mp hx
    obtain ⟨ay, ly⟩ := memLower.mp hy
    have nz : z ≠ r := by rintro rfl; simp at lx
    have le := (hp z nz).2 y hy
    rw [← ho] at le
    have tx := ax.diff_dist_adj (u := r)
    have ty := ay.diff_dist_adj (u := r)
    have tri := hc.dist_triangle (u := r) (v := v) (w := y)
    unfold Above at h ⊢
    omega

/-- Follow increasing edges to get a mark on a geodesic extension. -/
private lemma aboveMark (hc : G.Connected) {r : V} {S : Finset V}
    (sinks : ∀ x, x ∉ S → (upper G r x).Nonempty) (x : V) :
    ∃ s ∈ S, Above G r x s := by
  classical
  let D := univ.filter (Above G r x)
  have ne : D.Nonempty := ⟨x, by simp [D, Above]⟩
  obtain ⟨s, hs, top⟩ := exists_max_image D (G.dist r) ne
  have h := (mem_filter.mp hs).2
  refine ⟨s, ?_, h⟩
  by_contra hn
  obtain ⟨y, hy⟩ := sinks s hn
  obtain ⟨ha, lt⟩ := memUpper.mp hy
  apply lt.not_ge
  apply top
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have t := hc.dist_triangle (u := r) (v := x) (w := y)
  have u := ha.diff_dist_adj (u := x)
  unfold Above at h ⊢
  omega

private lemma belowStep (hc : G.Connected) {r x z : V} (h : Above G r x z)
    (ne : z ≠ x) : ∃ u ∈ lower G r z, Above G r x u := by
  obtain ⟨u, ha, he⟩ := stepTo hc ne
  rw [SimpleGraph.dist_comm (u := u), SimpleGraph.dist_comm (u := z)] at he
  have h₁ := ha.diff_dist_adj (u := r)
  have h₂ := hc.dist_triangle (u := r) (v := x) (w := u)
  unfold Above at h ⊢
  exact ⟨u, memLower.mpr ⟨ha, by omega⟩, by omega⟩

/-- Distinct vertices at equal height cannot have the same marked
descendants. For the preferred vertex v, even inclusion is impossible.
Consider the lowest common descendant and its two incoming edges. -/
private lemma identify (hc : G.Connected) {r v : V} {S : Finset V}
    (sinks : ∀ x, x ∉ S → (upper G r x).Nonempty)
    (merge : ∀ z x y, x ∈ lower G r z → y ∈ lower G r z → x ≠ y → x ∉ S →
      y ∈ S ∧ (Above G r v x → Above G r v y))
    {a b : V} (eq : G.dist r a = G.dist r b)
    (ab : ∀ s ∈ S, Above G r a s → Above G r b s)
    (ba : a = v ∨ ∀ s ∈ S, Above G r b s → Above G r a s) : a = b := by
  classical
  by_contra ne
  let D := univ.filter fun z => Above G r a z ∧ Above G r b z
  obtain ⟨s, hs, ha⟩ := aboveMark hc sinks a
  have ds : s ∈ D := mem_filter.mpr ⟨mem_univ _, ha, ab s hs ha⟩
  obtain ⟨z, hz, low⟩ := exists_min_image D (G.dist r) ⟨_, ds⟩
  obtain ⟨za, zb⟩ := (mem_filter.mp hz).2
  have az : z ≠ a := by
    rintro rfl
    unfold Above at zb
    exact ne (hc.dist_eq_zero_iff.mp (show G.dist b z = 0 by omega)).symm
  have bz : z ≠ b := by
    rintro rfl
    unfold Above at za
    exact ne (hc.dist_eq_zero_iff.mp (by omega))
  obtain ⟨x, hx, xa⟩ := belowStep hc za az
  obtain ⟨y, hy, yb⟩ := belowStep hc zb bz
  have first (u) (hu : u ∈ lower G r z) (ua : Above G r a u) (ub : Above G r b u) :
      False :=
    (memLower.mp hu).2.not_ge (low u (mem_filter.mpr ⟨mem_univ _, ua, ub⟩))
  have nxy : x ≠ y := by rintro rfl; exact first x hx xa yb
  by_cases xs : x ∈ S
  · exact first x hx xa (ab x xs xa)
  obtain ⟨ys, prefer⟩ := merge z x y hx hy nxy xs
  apply first y hy _ yb
  rcases ba with rfl | rev
  · exact prefer xa
  · exact rev y ys yb

omit [Fintype V] [DecidableRel G.Adj] in
private lemma height_le (hc : G.Connected) {r x y s : V} (hs : Above G r x s)
    (hle : G.dist s y ≤ G.dist s x) : G.dist r x ≤ G.dist r y := by
  have ht := hc.dist_triangle (u := r) (v := y) (w := s)
  rw [SimpleGraph.dist_comm (u := s) (v := y), SimpleGraph.dist_comm (u := s) (v := x)] at hle
  unfold Above at hs
  omega

omit [Fintype V] [DecidableRel G.Adj] in
private lemma above_of_le (hc : G.Connected) {r x y s : V} (hs : Above G r x s)
    (eq : G.dist r x = G.dist r y) (hle : G.dist s y ≤ G.dist s x) :
    Above G r y s := by
  have ht := hc.dist_triangle (u := r) (v := y) (w := s)
  rw [SimpleGraph.dist_comm (u := s) (v := y), SimpleGraph.dist_comm (u := s) (v := x)] at hle
  unfold Above at hs ⊢
  omega

private lemma vertices (hc : G.Connected) {r v : V} {S : Finset V}
    (sinks : ∀ x, x ∉ S → (upper G r x).Nonempty)
    (merge : ∀ z x y, x ∈ lower G r z → y ∈ lower G r z → x ≠ y → x ∉ S →
      y ∈ S ∧ (Above G r v x → Above G r v y)) : IsVertexGenerator G S := by
  intro a b ne
  by_contra! same
  obtain ⟨x, hx, xa⟩ := aboveMark hc sinks a
  obtain ⟨y, hy, yb⟩ := aboveMark hc sinks b
  have eq := le_antisymm (height_le hc xa (same x hx).ge) (height_le hc yb (same y hy).le)
  exact ne (identify hc sinks merge eq
    (fun s hs h => above_of_le hc h eq (same s hs).ge)
    (.inr fun s hs h => above_of_le hc h eq.symm (same s hs).le))

/-- With the higher endpoint written first, the mark distances recover
its height. If only one endpoint is at this height, they also recover
all the marked descendants of that endpoint. -/
private lemma orderedEdges (hc : G.Connected) {r v : V} {S : Finset V}
    (sinks : ∀ x, x ∉ S → (upper G r x).Nonempty)
    (flat : ∀ x y, G.Adj x y → G.dist r x = G.dist r y → x ≠ v → x ∈ S)
    (merge : ∀ z x y, x ∈ lower G r z → y ∈ lower G r z → x ≠ y → x ∉ S →
      y ∈ S ∧ (Above G r v x → Above G r v y))
    {a b c d : V} (ab : G.Adj a b) (cd : G.Adj c d)
    (ha : G.dist r b ≤ G.dist r a) (hc' : G.dist r d ≤ G.dist r c)
    (same : ∀ s ∈ S, min (G.dist s a) (G.dist s b) = min (G.dist s c) (G.dist s d)) :
    s(a,b) = s(c,d) := by
  have high {x y z t : V} (ht : G.dist r t ≤ G.dist r z)
      (h : ∀ s ∈ S, min (G.dist s x) (G.dist s y) = min (G.dist s z) (G.dist s t)) :
      G.dist r x ≤ G.dist r z := by
    obtain ⟨s, hs, hu⟩ := aboveMark hc sinks x
    have e := h s hs
    rcases le_total (G.dist s z) (G.dist s t) with l | l
    · exact height_le hc hu (by omega)
    · exact (height_le hc hu (show G.dist s t ≤ G.dist s x by omega)).trans ht
  have rev := fun s hs => (same s hs).symm
  have heights := le_antisymm (high hc' same) (high ha rev)
  have ends (s) (hs : s ∈ S) : (s = a ∨ s = b) ↔ (s = c ∨ s = d) := by
    simp only [← hc.dist_eq_zero_iff]
    have := same s hs
    omega
  have descend {x y z t : V} (eq : G.dist r x = G.dist r z)
      (ht : G.dist r t < G.dist r z)
      (h : ∀ s ∈ S, min (G.dist s x) (G.dist s y) = min (G.dist s z) (G.dist s t)) :
      ∀ s ∈ S, Above G r x s → Above G r z s := by
    intro s hs hu
    have e := h s hs
    have hn : ¬ G.dist s t ≤ G.dist s x := fun le =>
      ht.not_ge (eq ▸ height_le hc hu le : G.dist r z ≤ G.dist r t)
    exact above_of_le hc hu eq (by omega)
  -- A horizontal edge cannot look like a vertical one. Every marked
  -- endpoint is visible at distance zero. The only possibly unmarked
  -- endpoint is v, for which one-sided identification is enough.
  have mixed {x y z t : V} (hxy : G.Adj x y) (level : G.dist r x = G.dist r y)
      (eq : G.dist r x = G.dist r z) (ht : G.dist r t < G.dist r z)
      (h : ∀ s ∈ S, min (G.dist s x) (G.dist s y) = min (G.dist s z) (G.dist s t)) :
      x = z := by
    by_cases xv : x = v
    · exact identify hc sinks merge eq (descend eq ht h) (.inl xv)
    have e := h x (flat x y hxy level xv)
    rw [SimpleGraph.dist_self] at e
    have nt : x ≠ t := by rintro rfl; omega
    have pos := hc.pos_dist_of_ne nt
    exact hc.dist_eq_zero_iff.mp (by omega)
  rcases ha.eq_or_lt with h | h
  · rcases hc'.eq_or_lt with k | k
    · have ea (ne : a ≠ v) := (ends a (flat a b ab h.symm ne)).mp (.inl rfl)
      have eb (ne : b ≠ v) := (ends b (flat b a ab.symm h ne)).mp (.inr rfl)
      have ec (ne : c ≠ v) := (ends c (flat c d cd k.symm ne)).mpr (.inl rfl)
      have ed (ne : d ≠ v) := (ends d (flat d c cd.symm k ne)).mpr (.inr rfl)
      rw [Sym2.eq_iff]
      have := ab.ne
      have := cd.ne
      grind
    · have xz := mixed ab h.symm heights k same
      have yz := mixed ab.symm h (h.trans heights) k
        (fun s hs => (min_comm _ _).trans (same s hs))
      exact (ab.ne (xz.trans yz.symm)).elim
  · rcases hc'.eq_or_lt with k | k
    · have zx := mixed cd k.symm heights.symm h rev
      have tx := mixed cd.symm k (k.trans heights.symm) h
        (fun s hs => (min_comm _ _).trans (rev s hs))
      exact (cd.ne (zx.trans tx.symm)).elim
    · have ac := identify hc sinks merge heights (descend heights k same)
        (.inr (descend heights.symm h rev))
      subst c
      by_cases eq : b = d
      · rw [eq]
      by_cases bs : b ∈ S
      · exact ((ends b bs).mp (.inr rfl) |>.elim ab.ne.symm eq).elim
      have ds := (merge a b d (memLower.mpr ⟨ab, h⟩) (memLower.mpr ⟨cd, k⟩) eq bs).1
      exact ((ends d ds).mpr (.inr rfl) |>.elim cd.ne.symm (Ne.symm eq)).elim

private lemma edges (hc : G.Connected) {r v : V} {S : Finset V}
    (sinks : ∀ x, x ∉ S → (upper G r x).Nonempty)
    (flat : ∀ x y, G.Adj x y → G.dist r x = G.dist r y → x ≠ v → x ∈ S)
    (merge : ∀ z x y, x ∈ lower G r z → y ∈ lower G r z → x ≠ y → x ∉ S →
      y ∈ S ∧ (Above G r v x → Above G r v y)) : IsEdgeGenerator G S := by
  intro a b c d ab cd ne
  by_contra! same
  apply ne
  rcases le_total (G.dist r b) (G.dist r a) with h | h <;>
    rcases le_total (G.dist r d) (G.dist r c) with k | k
  · exact orderedEdges hc sinks flat merge ab cd h k same
  · rw [Sym2.eq_swap (a := c) (b := d)]
    exact orderedEdges hc sinks flat merge ab cd.symm h k
      (fun s hs => (same s hs).trans (min_comm _ _))
  · rw [Sym2.eq_swap (a := a) (b := b)]
    exact orderedEdges hc sinks flat merge ab.symm cd h k
      (fun s hs => (min_comm _ _).trans (same s hs))
  · rw [Sym2.eq_swap (a := a) (b := b), Sym2.eq_swap (a := c) (b := d)]
    exact orderedEdges hc sinks flat merge ab.symm cd.symm h k
      (fun s hs => (min_comm _ _).trans ((same s hs).trans (min_comm _ _)))

end MetricLandmarks

open MetricLandmarks

theorem result : OMA.R_arxiv_2108_09573_R1.H2 := by
  classical
  intro V _ G hc hmin _ exc
  have deg (x : V) : 2 ≤ G.degree x := by
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    exact hmin x
  obtain ⟨v, w, dv, vw, nb⟩ := branchingCycle hc deg exc
  obtain ⟨r, fork⟩ := rootAt hc vw nb
  obtain ⟨S, bound, sinks, flat, merge⟩ := marks hc deg dv fork
  have hv : dim G ≤ S.card := Nat.sInf_le ⟨S, rfl, vertices hc sinks merge⟩
  have he : edim G ≤ S.card := Nat.sInf_le ⟨S, rfl, edges hc sinks flat merge⟩
  exact ⟨(Int.ofNat_le.mpr hv).trans bound, (Int.ofNat_le.mpr he).trans bound⟩

end Child1

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_09573.main :=
by
  have h1 := Child0.result
  have h2 := Child1.result
  intro V _ G hc hdeg hcyc
  by_cases h3 : ∀ v, 3 ≤ (G.neighborSet v).ncard
  · exact h1 V G hc h3
  · push_neg at h3
    obtain ⟨v, hv⟩ := h3
    have h2v := hdeg v
    exact h2 V G hc hdeg ⟨v, by omega⟩ hcyc
