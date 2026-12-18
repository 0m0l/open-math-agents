import OMAReductions.R_opg_decomposing_an_eulerian_graph_into_cycles_R1
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #188847 by irreg.

-- Step opg-decomposing-an-eulerian-graph-into-cycles.R1.H1: Hajos' conjecture for maximum degree <= 4

/-!
Hajos' cycle decomposition bound for Eulerian graphs of maximum degree at most four
(a theorem of Granville and Moisiadis; the argument below is a self-contained local one).

We prove a connectivity-free version for edge sets `E` (loopless, every degree 0, 2 or 4):
there is a decomposition into at most `(n - 1)/2` cycles, `n` = number of non-isolated vertices.
Induction on the number of edges.  Reductions:
* suppress a degree-2 vertex whose neighbours are not adjacent (`claim_R1`);
* Granville-Moisiadis swap at a degree-4 vertex `u` with neighbours `x1 x2 x3 x4`,
  `x1x2` an edge and `x3x4` not: replace `ux3, ux4` by `x3x4` (`claim_R2`);
* remove a cycle and then win two vertices by isolating or suppressing (`claim_cyc0/1/2`);
* split along a cut vertex (`claim_cut`), or split off a closed K5 / octahedron component.
After the swap is excluded, the neighbourhood of a degree-4 vertex is empty, a perfect matching,
a 4-cycle (forces an octahedron component) or complete (forces K5); in the first two cases a
cycle through `u` and a neighbour `a` built from a reachability path gives two suppressions,
unless a cut vertex appears.  Cycles are walks in the complete graph on `V`, transferred to `G`
at the end.
-/


open Finset

namespace HajosJ

variable {V : Type} [DecidableEq V]

/-- cycle edge sets, walks taken in the complete graph -/
def IsCyc (S : Finset (Sym2 V)) : Prop :=
  ∃ (v : V) (c : (⊤ : SimpleGraph V).Walk v v), c.IsCycle ∧ c.edges.toFinset = S

/-- open a cycle at one of its edges -/
lemma cyc_open {S : Finset (Sym2 V)} (hS : IsCyc S) {x y : V} (hxy : s(x, y) ∈ S) :
    ∃ p : (⊤ : SimpleGraph V).Walk y x, p.IsPath ∧ s(x, y) ∉ p.edges ∧
      p.edges.toFinset = S.erase s(x, y) := by
  obtain ⟨v, c, hc, rfl⟩ := hS
  have hxe : s(x, y) ∈ c.edges := by simpa using hxy
  have hx : x ∈ c.support := c.fst_mem_support_of_mem_edges hxe
  set c1 := c.rotate x hx with hc1
  have hc1c : c1.IsCycle := hc.rotate hx
  have he1 : c1.edges.toFinset = c.edges.toFinset := by
    ext e; simp only [List.mem_toFinset]
    exact (c.rotate_edges x hx).mem_iff
  have hxe1 : s(x, y) ∈ c1.edges := by
    rw [← List.mem_toFinset, he1, List.mem_toFinset]; exact hxe
  -- get a cycle at x whose second vertex is y with the same edges
  obtain ⟨c2, hc2, hsnd, he2⟩ : ∃ c2 : (⊤ : SimpleGraph V).Walk x x, c2.IsCycle ∧ c2.snd = y ∧
      c2.edges.toFinset = c1.edges.toFinset := by
    have hadj : c1.toSubgraph.Adj x y := by
      rw [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]; exact hxe1
    have : y ∈ c1.toSubgraph.neighborSet x := hadj
    rw [hc1c.neighborSet_toSubgraph_endpoint] at this
    rcases this with hl | hr
    · exact ⟨c1, hc1c, hl.symm, rfl⟩
    · refine ⟨c1.reverse, hc1c.reverse, ?_, ?_⟩
      · rw [Set.mem_singleton_iff] at hr
        rw [hr, SimpleGraph.Walk.penultimate, ← SimpleGraph.Walk.getVert_reverse]
      · ext e; simp
  cases c2 with
  | nil => exact absurd hc2 SimpleGraph.Walk.not_isCycle_nil
  | cons h p =>
    rename_i z
    have hz : z = y := by simpa using hsnd
    subst hz
    rw [SimpleGraph.Walk.cons_isCycle_iff] at hc2
    refine ⟨p, hc2.1, hc2.2, ?_⟩
    rw [← he1, ← he2]
    simp only [SimpleGraph.Walk.edges_cons, List.toFinset_cons]
    rw [Finset.erase_insert (by simpa using hc2.2)]


lemma top_ne_of_mem_edges {u v x y : V} {p : (⊤ : SimpleGraph V).Walk u v}
    (h : s(x, y) ∈ p.edges) : x ≠ y := by
  have := p.edges_subset_edgeSet h
  simpa using this

/-- close a path into a cycle -/
lemma cyc_close {x y : V} (p : (⊤ : SimpleGraph V).Walk y x) (hp : p.IsPath)
    (hne : x ≠ y) (hxy : s(x, y) ∉ p.edges) :
    IsCyc (insert s(x, y) p.edges.toFinset) := by
  have hadj : (⊤ : SimpleGraph V).Adj x y := by simpa using hne
  refine ⟨x, SimpleGraph.Walk.cons hadj p, ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]; exact ⟨hp, hxy⟩
  · simp

lemma cyc_ne_of_mem {S : Finset (Sym2 V)} (hS : IsCyc S) {x y : V} (h : s(x, y) ∈ S) : x ≠ y := by
  obtain ⟨v, c, _, rfl⟩ := hS
  exact top_ne_of_mem_edges (by simpa using h)

/-- subdivide the edge xy of a cycle by a vertex w not on the cycle -/
lemma cyc_subdivide {S : Finset (Sym2 V)} (hS : IsCyc S) {x y w : V} (hxy : s(x, y) ∈ S)
    (hw : ∀ e ∈ S, w ∉ e) :
    IsCyc (insert s(x, w) (insert s(w, y) (S.erase s(x, y)))) := by
  obtain ⟨p, hp, hxyp, hpe⟩ := cyc_open hS hxy
  have hxy' : x ≠ y := cyc_ne_of_mem hS hxy
  have hwx : w ≠ x := fun h => hw _ hxy (by simp [h])
  have hwy : w ≠ y := fun h => hw _ hxy (by simp [h])
  have hwp : w ∉ p.support := by
    intro hmem
    have hnil : ¬ p.Nil := by
      intro hn; exact hxy' (hn.eq).symm
    rw [SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hnil] at hmem
    obtain ⟨e, he, hwe⟩ := hmem
    have : e ∈ S.erase s(x, y) := by rw [← hpe]; simpa using he
    exact hw e (Finset.mem_of_mem_erase this) hwe
  have hadj : (⊤ : SimpleGraph V).Adj w y := by simpa using hwy
  set q := SimpleGraph.Walk.cons hadj p with hq
  have hqp : q.IsPath := by rw [hq, SimpleGraph.Walk.cons_isPath_iff]; exact ⟨hp, hwp⟩
  have hxwq : s(x, w) ∉ q.edges := by
    rw [hq, SimpleGraph.Walk.edges_cons, List.mem_cons]
    rintro (h | h)
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hwx h1.symm
      · exact hxy' h1
    · exact hwp (p.snd_mem_support_of_mem_edges h)
  have := cyc_close q hqp hwx.symm hxwq
  convert this using 1
  rw [hq, SimpleGraph.Walk.edges_cons, List.toFinset_cons, ← hpe]


/-- contract the path x-w-y of a cycle to an edge xy -/
lemma cyc_contract {S : Finset (Sym2 V)} (hS : IsCyc S) {x y w : V} (hxw : s(x, w) ∈ S)
    (hwy : s(w, y) ∈ S) (hxy : x ≠ y) (hxyS : s(x, y) ∉ S) :
    IsCyc (insert s(x, y) ((S.erase s(x, w)).erase s(w, y))) ∧
      ∀ e ∈ insert s(x, y) ((S.erase s(x, w)).erase s(w, y)), w ∉ e := by
  obtain ⟨p, hp, hxwp, hpe⟩ := cyc_open hS hxw
  have hwx : w ≠ x := (cyc_ne_of_mem hS hxw).symm
  have hwy' : w ≠ y := cyc_ne_of_mem hS hwy
  have hne : s(w, y) ≠ s(x, w) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hwx h1
    · exact hxy h2.symm
  have hwyp : s(w, y) ∈ p.edges := by
    rw [← List.mem_toFinset, hpe]; exact Finset.mem_erase.mpr ⟨hne, hwy⟩
  cases p with
  | nil => exact absurd rfl hwx
  | cons h q =>
    rename_i z
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    have hz : y = z := by
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hwyp
      rcases hwyp with h1 | h1
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨_, h2⟩ | ⟨_, h3⟩
        · exact h2
        · exact (hwy' h3.symm).elim
      · exact (hp.2 (q.fst_mem_support_of_mem_edges h1)).elim
    subst hz
    have hqS : ∀ e ∈ q.edges, e ∈ S := by
      intro e he
      have : e ∈ S.erase s(x, w) := by rw [← hpe]; simp [he]
      exact Finset.mem_of_mem_erase this
    have hxyq : s(x, y) ∉ q.edges := fun h => hxyS (hqS _ h)
    have hqe : q.edges.toFinset = (S.erase s(x, w)).erase s(w, y) := by
      rw [← hpe, SimpleGraph.Walk.edges_cons, List.toFinset_cons, Finset.erase_insert]
      intro h; exact hp.2 (q.fst_mem_support_of_mem_edges (by simpa using h))
    refine ⟨?_, ?_⟩
    · rw [← hqe]; exact cyc_close q hp.1 hxy hxyq
    · intro e he hwe
      rw [← hqe, Finset.mem_insert] at he
      rcases he with rfl | he
      · rw [Sym2.mem_iff] at hwe
        rcases hwe with h1 | h1
        · exact hwx h1
        · exact hwy' h1
      · have hnil : ¬ q.Nil := by intro hn; exact hxy hn.eq.symm
        exact hp.2 ((SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hnil).mpr
          ⟨e, by simpa using he, hwe⟩)

variable [Fintype V]

/-- neighbours of v in an edge set -/
def nbrs (E : Finset (Sym2 V)) (v : V) : Finset V := univ.filter (fun w => s(v, w) ∈ E)

@[simp] lemma mem_nbrs {E : Finset (Sym2 V)} {v w : V} : w ∈ nbrs E v ↔ s(v, w) ∈ E := by
  simp [nbrs]

lemma cyc_deg {S : Finset (Sym2 V)} (hS : IsCyc S) (v : V) :
    (nbrs S v).card = 0 ∨ (nbrs S v).card = 2 := by
  obtain ⟨u, c, hc, rfl⟩ := hS
  by_cases hv : v ∈ c.support
  · right
    have h2 := hc.ncard_neighborSet_toSubgraph_eq_two hv
    have hset : (c.toSubgraph.neighborSet v) = ((nbrs c.edges.toFinset v : Finset V) : Set V) := by
      ext w
      simp [SimpleGraph.Subgraph.mem_neighborSet, SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]
    rw [hset, Set.ncard_coe_finset] at h2
    exact h2
  · left
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_nbrs, List.mem_toFinset] at hw
    exact hv (c.fst_mem_support_of_mem_edges hw)


lemma cyc_nonempty {S : Finset (Sym2 V)} (hS : IsCyc S) : S.Nonempty := by
  obtain ⟨u, c, hc, rfl⟩ := hS
  cases c with
  | nil => exact absurd hc SimpleGraph.Walk.not_isCycle_nil
  | cons h p => simp

/-- D is a decomposition of E into cycles -/
def IsDecomp (D : Finset (Finset (Sym2 V))) (E : Finset (Sym2 V)) : Prop :=
  (∀ S ∈ D, IsCyc S) ∧ (∀ S ∈ D, ∀ T ∈ D, S ≠ T → Disjoint S T) ∧ D.sup id = E

lemma decomp_mem {D : Finset (Finset (Sym2 V))} {E : Finset (Sym2 V)} (hD : IsDecomp D E)
    {e : Sym2 V} : e ∈ E ↔ ∃ S ∈ D, e ∈ S := by
  rw [← hD.2.2, Finset.mem_sup]; simp

lemma decomp_subset {D : Finset (Finset (Sym2 V))} {E : Finset (Sym2 V)} (hD : IsDecomp D E)
    {S : Finset (Sym2 V)} (hS : S ∈ D) : S ⊆ E := by
  intro e he; exact (decomp_mem hD).mpr ⟨S, hS, he⟩

lemma decomp_empty : IsDecomp (∅ : Finset (Finset (Sym2 V))) ∅ := by
  refine ⟨by simp, by simp, by simp⟩

lemma decomp_single {S : Finset (Sym2 V)} (hS : IsCyc S) : IsDecomp {S} S := by
  refine ⟨by simpa using hS, by simp, by simp⟩

lemma decomp_union {D1 D2 : Finset (Finset (Sym2 V))} {E1 E2 : Finset (Sym2 V)}
    (h1 : IsDecomp D1 E1) (h2 : IsDecomp D2 E2) (hE : Disjoint E1 E2) :
    IsDecomp (D1 ∪ D2) (E1 ∪ E2) ∧ (D1 ∪ D2).card = D1.card + D2.card := by
  have hDD : Disjoint D1 D2 := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    obtain ⟨e, he⟩ := cyc_nonempty (h1.1 S hS1)
    exact Finset.disjoint_left.mp hE (decomp_subset h1 hS1 he) (decomp_subset h2 hS2 he)
  refine ⟨⟨?_, ?_, ?_⟩, Finset.card_union_of_disjoint hDD⟩
  · intro S hS
    rcases Finset.mem_union.mp hS with h | h
    · exact h1.1 S h
    · exact h2.1 S h
  · intro S hS T hT hST
    rcases Finset.mem_union.mp hS with hS' | hS' <;> rcases Finset.mem_union.mp hT with hT' | hT'
    · exact h1.2.1 S hS' T hT' hST
    · exact hE.mono (decomp_subset h1 hS') (decomp_subset h2 hT')
    · exact hE.symm.mono (decomp_subset h2 hS') (decomp_subset h1 hT')
    · exact h2.2.1 S hS' T hT' hST
  · rw [Finset.sup_union, h1.2.2, h2.2.2]; rfl

/-- remove a subfamily -/
lemma decomp_sdiff {D : Finset (Finset (Sym2 V))} {E : Finset (Sym2 V)} (hD : IsDecomp D E)
    (A : Finset (Finset (Sym2 V))) (hA : A ⊆ D) :
    IsDecomp (D \ A) (E \ A.sup id) := by
  refine ⟨fun S hS => hD.1 S (Finset.mem_sdiff.mp hS).1,
    fun S hS T hT hST => hD.2.1 S (Finset.mem_sdiff.mp hS).1 T (Finset.mem_sdiff.mp hT).1 hST, ?_⟩
  ext e
  simp only [Finset.mem_sup, Finset.mem_sdiff, id]
  constructor
  · rintro ⟨S, ⟨hSD, hSA⟩, heS⟩
    refine ⟨(decomp_mem hD).mpr ⟨S, hSD, heS⟩, ?_⟩
    rintro ⟨T, hTA, heT⟩
    have hST : S ≠ T := fun h => hSA (h ▸ hTA)
    exact Finset.disjoint_left.mp (hD.2.1 S hSD T (hA hTA) hST) heS heT
  · rintro ⟨heE, hnot⟩
    obtain ⟨S, hSD, heS⟩ := (decomp_mem hD).mp heE
    refine ⟨S, ⟨hSD, fun hSA => hnot ⟨S, hSA, heS⟩⟩, heS⟩

/-- replace a subfamily A of D by a decomposition B of a set disjoint from the rest -/
lemma decomp_replace {D : Finset (Finset (Sym2 V))} {E : Finset (Sym2 V)} (hD : IsDecomp D E)
    (A : Finset (Finset (Sym2 V))) (hA : A ⊆ D) (B : Finset (Finset (Sym2 V))) (F : Finset (Sym2 V))
    (hB : IsDecomp B F) (hF : Disjoint (E \ A.sup id) F) :
    IsDecomp ((D \ A) ∪ B) ((E \ A.sup id) ∪ F) ∧
      ((D \ A) ∪ B).card = D.card - A.card + B.card := by
  obtain ⟨h1, h2⟩ := decomp_union (decomp_sdiff hD A hA) hB hF
  refine ⟨h1, ?_⟩
  rw [h2, Finset.card_sdiff_of_subset hA]

lemma decomp_exists_mem {D : Finset (Finset (Sym2 V))} {E : Finset (Sym2 V)} (hD : IsDecomp D E)
    {e : Sym2 V} (he : e ∈ E) : ∃ S ∈ D, e ∈ S := (decomp_mem hD).mp he

lemma decomp_unique {D : Finset (Finset (Sym2 V))} {E : Finset (Sym2 V)} (hD : IsDecomp D E)
    {e : Sym2 V} {S T : Finset (Sym2 V)} (hS : S ∈ D) (hT : T ∈ D) (heS : e ∈ S) (heT : e ∈ T) :
    S = T := by
  by_contra h
  exact Finset.disjoint_left.mp (hD.2.1 S hS T hT h) heS heT


/-- a cycle containing a triangle is that triangle -/
lemma cyc_triangle {S : Finset (Sym2 V)} (hS : IsCyc S) {a b c : V} (hab : s(a, b) ∈ S)
    (hbc : s(b, c) ∈ S) (hca : s(c, a) ∈ S) {e : Sym2 V} (he : e ∈ S) :
    e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, a) := by
  have hab' : a ≠ b := cyc_ne_of_mem hS hab
  have hbc' : b ≠ c := cyc_ne_of_mem hS hbc
  have hca' : c ≠ a := cyc_ne_of_mem hS hca
  obtain ⟨p, hp, habp, hpe⟩ := cyc_open hS hab
  have hmem : ∀ f, f ∈ S → f ≠ s(a, b) → f ∈ p.edges := by
    intro f hf hne
    rw [← List.mem_toFinset, hpe]; exact Finset.mem_erase.mpr ⟨hne, hf⟩
  have hbcp := hmem _ hbc (by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hab' h1.symm
    · exact hca' h2)
  have hcap := hmem _ hca (by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hca' h1
    · exact hbc' h1.symm)
  cases p with
  | nil => exact absurd rfl hab'
  | cons h q =>
    rename_i z
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    have hz : c = z := by
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hbcp
      rcases hbcp with h1 | h1
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨_, h2⟩ | ⟨_, h3⟩
        · exact h2
        · exact (hbc' h3.symm).elim
      · exact (hp.2 (q.fst_mem_support_of_mem_edges h1)).elim
    subst hz
    have hcaq : s(c, a) ∈ q.edges := by
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hcap
      rcases hcap with h1 | h1
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨h2, _⟩ | ⟨_, h2⟩
        · exact (hbc' h2.symm).elim
        · exact (hab' h2).elim
      · exact h1
    have hq := hp.1
    cases q with
    | nil => exact absurd rfl hca'
    | cons h' r =>
      rename_i z'
      rw [SimpleGraph.Walk.cons_isPath_iff] at hq
      have hz' : a = z' := by
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hcaq
        rcases hcaq with h1 | h1
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨_, h2⟩ | ⟨_, h3⟩
          · exact h2
          · exact (hca' h3.symm).elim
        · exact (hq.2 (r.fst_mem_support_of_mem_edges h1)).elim
      subst hz'
      have hr : r = SimpleGraph.Walk.nil := SimpleGraph.Walk.isPath_iff_eq_nil.mp hq.1
      subst hr
      by_cases h0 : e = s(a, b)
      · exact Or.inl h0
      · have : e ∈ S.erase s(a, b) := Finset.mem_erase.mpr ⟨h0, he⟩
        rw [← hpe] at this
        simp at this
        rcases this with h1 | h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)


/-- split off the pair vx, vy at v, replacing it by xy -/
def SO (E : Finset (Sym2 V)) (v x y : V) : Finset (Sym2 V) :=
  insert s(x, y) ((E.erase s(v, x)).erase s(v, y))

lemma mem_SO {E : Finset (Sym2 V)} {v x y : V} {e : Sym2 V} :
    e ∈ SO E v x y ↔ e = s(x, y) ∨ (e ≠ s(v, y) ∧ e ≠ s(v, x) ∧ e ∈ E) := by
  simp [SO]

/-- lift through the split-off when v carries no edge of the smaller set -/
lemma lift_SO_iso {E : Finset (Sym2 V)} {v x y : V} (hvx : s(v, x) ∈ E) (hvy : s(v, y) ∈ E)
    (hxyE : s(x, y) ∉ E) (hvxne : v ≠ x) (hvyne : v ≠ y)
    (hiso : ∀ e ∈ SO E v x y, v ∉ e)
    {D' : Finset (Finset (Sym2 V))} (hD' : IsDecomp D' (SO E v x y)) :
    ∃ D, IsDecomp D E ∧ D.card = D'.card := by
  have hxyE' : s(x, y) ∈ SO E v x y := by simp [SO]
  obtain ⟨S0, hS0, hxyS0⟩ := decomp_exists_mem hD' hxyE'
  have hS0E := decomp_subset hD' hS0
  have hvS0 : ∀ e ∈ S0, v ∉ e := fun e he => hiso e (hS0E he)
  have hS0' := cyc_subdivide (hD'.1 S0 hS0) hxyS0 hvS0
  set T := insert s(x, v) (insert s(v, y) (S0.erase s(x, y))) with hT
  have hxv : s(x, v) = s(v, x) := Sym2.eq_swap
  have hdisj : Disjoint (SO E v x y \ ({S0} : Finset (Finset (Sym2 V))).sup id) T := by
    rw [Finset.disjoint_left]
    intro e he heT
    simp only [Finset.sup_singleton, id, Finset.mem_sdiff] at he
    rw [hT, Finset.mem_insert, Finset.mem_insert, Finset.mem_erase] at heT
    rcases heT with rfl | rfl | ⟨_, h⟩
    · exact hiso _ he.1 (by simp)
    · exact hiso _ he.1 (by simp)
    · exact he.2 h
  obtain ⟨h1, h2⟩ := decomp_replace hD' {S0} (by simpa using hS0) {T} T (decomp_single hS0') hdisj
  refine ⟨D' \ {S0} ∪ {T}, ?_, ?_⟩
  · convert h1 using 1
    ext e
    simp only [Finset.sup_singleton, id, Finset.mem_union, Finset.mem_sdiff, hT,
      Finset.mem_insert, Finset.mem_erase, mem_SO]
    constructor
    · intro he
      by_cases h1 : e = s(v, x)
      · right; left; rw [h1, hxv]
      by_cases h2 : e = s(v, y)
      · right; right; left; exact h2
      by_cases h3 : e ∈ S0
      · right; right; right; exact ⟨fun h => hxyE (h ▸ he), h3⟩
      · left; exact ⟨Or.inr ⟨h2, h1, he⟩, h3⟩
    · rintro (⟨h | ⟨_, _, h⟩, hn⟩ | h | h | ⟨hne, h⟩)
      · exact absurd (h ▸ hxyS0) hn
      · exact h
      · rw [h, hxv]; exact hvx
      · rw [h]; exact hvy
      · rcases (mem_SO.mp (hS0E h)) with h' | ⟨_, _, h'⟩
        · exact absurd h' hne
        · exact h'
  · have := Finset.card_pos.mpr ⟨S0, hS0⟩
    rw [h2]; simp; omega


lemma decomp_pair {A B : Finset (Sym2 V)} (hA : IsCyc A) (hB : IsCyc B) (hAB : Disjoint A B) :
    IsDecomp {A, B} (A ∪ B) ∧ ({A, B} : Finset (Finset (Sym2 V))).card = 2 := by
  have hne : A ≠ B := by
    intro h; subst h
    obtain ⟨e, he⟩ := cyc_nonempty hA
    exact Finset.disjoint_left.mp hAB he he
  obtain ⟨h1, h2⟩ := decomp_union (decomp_single hA) (decomp_single hB) hAB
  have : ({A} : Finset (Finset (Sym2 V))) ∪ {B} = {A, B} := by ext; simp
  rw [this] at h1 h2
  exact ⟨h1, by simpa using h2⟩

/-- lift through the split-off, Granville-Moisiadis swap case -/
lemma lift_SO_swap {E : Finset (Sym2 V)} {v x y x1 x2 : V} (hvx : s(v, x) ∈ E)
    (hvy : s(v, y) ∈ E) (hxyE : s(x, y) ∉ E) (hvxne : v ≠ x) (hvyne : v ≠ y)
    (hx1 : v ≠ x1) (hx2 : v ≠ x2) (hx12 : x1 ≠ x2) (hx12E : s(x1, x2) ∈ E)
    (hxx1 : x ≠ x1) (hxx2 : x ≠ x2) (hyx1 : y ≠ x1) (hyx2 : y ≠ x2)
    (hv1 : s(v, x1) ∈ E) (hv2 : s(v, x2) ∈ E)
    (hvE : ∀ e ∈ SO E v x y, v ∈ e → e = s(v, x1) ∨ e = s(v, x2))
    {D' : Finset (Finset (Sym2 V))} (hD' : IsDecomp D' (SO E v x y)) :
    ∃ D, IsDecomp D E ∧ D.card = D'.card := by
  have hxyE' : s(x, y) ∈ SO E v x y := by simp [SO]
  have hne_vx1 : s(v, x1) ≠ s(v, x) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hxx1 h.symm
    · exact hvxne h
  have hne_vx2 : s(v, x2) ≠ s(v, x) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hxx2 h.symm
    · exact hvxne h
  have hne_vy1 : s(v, x1) ≠ s(v, y) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hyx1 h.symm
    · exact hvyne h
  have hne_vy2 : s(v, x2) ≠ s(v, y) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hyx2 h.symm
    · exact hvyne h
  have hv1' : s(v, x1) ∈ SO E v x y := mem_SO.mpr (Or.inr ⟨hne_vy1, hne_vx1, hv1⟩)
  have hv2' : s(v, x2) ∈ SO E v x y := mem_SO.mpr (Or.inr ⟨hne_vy2, hne_vx2, hv2⟩)
  have hx12ne_xy : s(x1, x2) ≠ s(x, y) := fun h => hxyE (h ▸ hx12E)
  have hx12' : s(x1, x2) ∈ SO E v x y := by
    refine mem_SO.mpr (Or.inr ⟨?_, ?_, hx12E⟩)
    · intro h; have : v ∈ s(x1, x2) := h ▸ Sym2.mem_mk_left v y
      rw [Sym2.mem_iff] at this; rcases this with h | h
      · exact hx1 h
      · exact hx2 h
    · intro h; have : v ∈ s(x1, x2) := h ▸ Sym2.mem_mk_left v x
      rw [Sym2.mem_iff] at this; rcases this with h | h
      · exact hx1 h
      · exact hx2 h
  obtain ⟨S0, hS0, hxyS0⟩ := decomp_exists_mem hD' hxyE'
  have hS0E := decomp_subset hD' hS0
  have hS0c := hD'.1 S0 hS0
  by_cases hvS0 : ∀ e ∈ S0, v ∉ e
  · -- same as the isolated case
    have hS0' := cyc_subdivide hS0c hxyS0 hvS0
    set T := insert s(x, v) (insert s(v, y) (S0.erase s(x, y))) with hT
    have hxv : s(x, v) = s(v, x) := Sym2.eq_swap
    have hxvSO : s(x, v) ∉ SO E v x y := by
      rw [hxv]; intro h; rcases hvE _ h (Sym2.mem_mk_left _ _) with h' | h'
      · exact hne_vx1 h'.symm
      · exact hne_vx2 h'.symm
    have hvySO : s(v, y) ∉ SO E v x y := by
      intro h; rcases hvE _ h (Sym2.mem_mk_left _ _) with h' | h'
      · exact hne_vy1 h'.symm
      · exact hne_vy2 h'.symm
    have hdisj : Disjoint (SO E v x y \ ({S0} : Finset (Finset (Sym2 V))).sup id) T := by
      rw [Finset.disjoint_left]
      intro e he heT
      simp only [Finset.sup_singleton, id, Finset.mem_sdiff] at he
      rw [hT, Finset.mem_insert, Finset.mem_insert, Finset.mem_erase] at heT
      rcases heT with rfl | rfl | ⟨_, h⟩
      · exact hxvSO he.1
      · exact hvySO he.1
      · exact he.2 h
    obtain ⟨h1, h2⟩ := decomp_replace hD' {S0} (by simpa using hS0) {T} T (decomp_single hS0') hdisj
    refine ⟨D' \ {S0} ∪ {T}, ?_, ?_⟩
    · convert h1 using 1
      ext e
      simp only [Finset.sup_singleton, id, Finset.mem_union, Finset.mem_sdiff, hT,
        Finset.mem_insert, Finset.mem_erase, mem_SO]
      constructor
      · intro he
        by_cases h1 : e = s(v, x)
        · right; left; rw [h1, hxv]
        by_cases h2 : e = s(v, y)
        · right; right; left; exact h2
        by_cases h3 : e ∈ S0
        · right; right; right; exact ⟨fun h => hxyE (h ▸ he), h3⟩
        · left; exact ⟨Or.inr ⟨h2, h1, he⟩, h3⟩
      · rintro (⟨h | ⟨_, _, h⟩, hn⟩ | h | h | ⟨hne, h⟩)
        · exact absurd (h ▸ hxyS0) hn
        · exact h
        · rw [h, hxv]; exact hvx
        · rw [h]; exact hvy
        · rcases (mem_SO.mp (hS0E h)) with h' | ⟨_, _, h'⟩
          · exact absurd h' hne
          · exact h'
    · have := Finset.card_pos.mpr ⟨S0, hS0⟩
      rw [h2]; simp; omega
  · push Not at hvS0
    obtain ⟨e0, he0S0, hve0⟩ := hvS0
    -- v has both SO-edges in S0
    have hsub : nbrs S0 v ⊆ {x1, x2} := by
      intro w hw
      rw [mem_nbrs] at hw
      rcases hvE _ (hS0E hw) (Sym2.mem_mk_left _ _) with h | h
      · rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
        · simp [h]
        · exact absurd h hx1
      · rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
        · simp [h]
        · exact absurd h hx2
    have hnz : (nbrs S0 v).Nonempty := by
      rcases hvE _ (hS0E he0S0) hve0 with h | h
      · exact ⟨x1, by rw [mem_nbrs]; exact h ▸ he0S0⟩
      · exact ⟨x2, by rw [mem_nbrs]; exact h ▸ he0S0⟩
    have hcard : (nbrs S0 v).card = 2 := by
      rcases cyc_deg hS0c v with h | h
      · exact absurd (Finset.card_pos.mpr hnz) (by omega)
      · exact h
    have heq : nbrs S0 v = {x1, x2} := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [hcard, Finset.card_pair hx12]
    have hv1S0 : s(v, x1) ∈ S0 := by
      have : x1 ∈ nbrs S0 v := by rw [heq]; simp
      simpa using this
    have hv2S0 : s(v, x2) ∈ S0 := by
      have : x2 ∈ nbrs S0 v := by rw [heq]; simp
      simpa using this
    have hv1S0' : s(x1, v) ∈ S0 := by rw [Sym2.eq_swap]; exact hv1S0
    obtain ⟨C2, hC2, hx12C2⟩ := decomp_exists_mem hD' hx12'
    have hC2E := decomp_subset hD' hC2
    have hC2c := hD'.1 C2 hC2
    have hC2ne : C2 ≠ S0 := by
      intro h
      rw [h] at hx12C2
      rcases cyc_triangle hS0c hv1S0 hx12C2 (by rw [Sym2.eq_swap]; exact hv2S0) hxyS0 with
        h' | h' | h'
      · have : v ∈ s(x, y) := h' ▸ Sym2.mem_mk_left v x1
        rw [Sym2.mem_iff] at this; rcases this with h'' | h''
        · exact hvxne h''
        · exact hvyne h''
      · exact hx12ne_xy h'.symm
      · have : v ∈ s(x, y) := h' ▸ Sym2.mem_mk_right x2 v
        rw [Sym2.mem_iff] at this; rcases this with h'' | h''
        · exact hvxne h''
        · exact hvyne h''
    have hdisj02 : Disjoint S0 C2 := hD'.2.1 S0 hS0 C2 hC2 hC2ne.symm
    have hx12S0 : s(x1, x2) ∉ S0 := fun h => Finset.disjoint_left.mp hdisj02 h hx12C2
    -- contract S0 at x1 - v - x2
    obtain ⟨hK, hvK⟩ := cyc_contract hS0c (x := x1) (w := v) (y := x2)
      (by rw [Sym2.eq_swap]; exact hv1S0) hv2S0 hx12 hx12S0
    set K := insert s(x1, x2) ((S0.erase s(x1, v)).erase s(v, x2)) with hKdef
    have hxyK : s(x, y) ∈ K := by
      rw [hKdef, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase]
      right
      refine ⟨?_, ?_, hxyS0⟩
      · intro h; have : v ∈ s(x, y) := h ▸ Sym2.mem_mk_left v x2
        rw [Sym2.mem_iff] at this; rcases this with h'' | h''
        · exact hvxne h''
        · exact hvyne h''
      · intro h; have : v ∈ s(x, y) := h ▸ Sym2.mem_mk_right x1 v
        rw [Sym2.mem_iff] at this; rcases this with h'' | h''
        · exact hvxne h''
        · exact hvyne h''
    have hK' := cyc_subdivide hK hxyK hvK
    set K' := insert s(x, v) (insert s(v, y) (K.erase s(x, y))) with hK'def
    have hvC2 : ∀ e ∈ C2, v ∉ e := by
      intro e he hve
      rcases hvE _ (hC2E he) hve with h | h
      · exact Finset.disjoint_left.mp hdisj02 hv1S0 (h ▸ he)
      · exact Finset.disjoint_left.mp hdisj02 hv2S0 (h ▸ he)
    have hC3 := cyc_subdivide hC2c hx12C2 hvC2
    set C3 := insert s(x1, v) (insert s(v, x2) (C2.erase s(x1, x2))) with hC3def
    have hxv : s(x, v) = s(v, x) := Sym2.eq_swap
    have hx1v : s(x1, v) = s(v, x1) := Sym2.eq_swap
    have hxvSO : s(x, v) ∉ SO E v x y := by
      rw [hxv]; intro h; rcases hvE _ h (Sym2.mem_mk_left _ _) with h' | h'
      · exact hne_vx1 h'.symm
      · exact hne_vx2 h'.symm
    have hvySO : s(v, y) ∉ SO E v x y := by
      intro h; rcases hvE _ h (Sym2.mem_mk_left _ _) with h' | h'
      · exact hne_vy1 h'.symm
      · exact hne_vy2 h'.symm
    have hxv_ne1 : s(x, v) ≠ s(x1, v) := by
      rw [hxv, hx1v]; exact hne_vx1.symm
    have hxv_ne2 : s(x, v) ≠ s(v, x2) := by
      rw [hxv]; exact hne_vx2.symm
    have hvy_ne1 : s(v, y) ≠ s(x1, v) := by
      rw [hx1v]; exact hne_vy1.symm
    have hvy_ne2 : s(v, y) ≠ s(v, x2) := hne_vy2.symm
    have hdKC : Disjoint K' C3 := by
      rw [Finset.disjoint_left]
      intro e heK heC
      rw [hK'def, hKdef] at heK
      rw [hC3def] at heC
      simp only [Finset.mem_insert, Finset.mem_erase] at heK heC
      rcases heC with rfl | rfl | ⟨hne3, he3⟩
      · rcases heK with h | h | ⟨_, h | ⟨_, h1, _⟩⟩
        · exact hxv_ne1 h.symm
        · exact hvy_ne1 h.symm
        · have h' : v = x2 ∨ (x1 = x2 ∧ v = x1) := by simpa using h
          rcases h' with h' | ⟨_, h'⟩
          · exact hx2 h'
          · exact hx1 h'
        · exact h1 rfl
      · rcases heK with h | h | ⟨_, h | ⟨h1, _, _⟩⟩
        · exact hxv_ne2 h.symm
        · exact hvy_ne2 h.symm
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h4, _⟩ | ⟨h4, _⟩
          · exact hx1 h4
          · exact hx2 h4
        · exact h1 rfl
      · rcases heK with rfl | rfl | ⟨_, h | ⟨_, _, h⟩⟩
        · exact hxvSO (hC2E he3)
        · exact hvySO (hC2E he3)
        · exact hne3 h
        · exact Finset.disjoint_left.mp hdisj02 h he3
    obtain ⟨hB, hBc⟩ := decomp_pair hK' hC3 hdKC
    have hA : ({S0, C2} : Finset (Finset (Sym2 V))) ⊆ D' := by
      intro T hT; simp at hT; rcases hT with rfl | rfl
      · exact hS0
      · exact hC2
    have hAc : ({S0, C2} : Finset (Finset (Sym2 V))).card = 2 := Finset.card_pair hC2ne.symm
    have hsupA : ({S0, C2} : Finset (Finset (Sym2 V))).sup id = S0 ∪ C2 := by simp
    have hdisj : Disjoint (SO E v x y \ ({S0, C2} : Finset (Finset (Sym2 V))).sup id) (K' ∪ C3) := by
      rw [hsupA, Finset.disjoint_left]
      intro e he heF
      rw [Finset.mem_sdiff, Finset.mem_union, not_or] at he
      rw [Finset.mem_union, hK'def, hKdef, hC3def] at heF
      simp only [Finset.mem_insert, Finset.mem_erase] at heF
      rcases heF with (rfl | rfl | ⟨_, rfl | ⟨_, _, h⟩⟩) | (rfl | rfl | ⟨_, h⟩)
      · exact hxvSO he.1
      · exact hvySO he.1
      · exact he.2.2 hx12C2
      · exact he.2.1 h
      · exact he.2.1 hv1S0' |>.elim
      · exact he.2.1 hv2S0
      · exact he.2.2 h
    obtain ⟨h1, h2⟩ := decomp_replace hD' {S0, C2} hA {K', C3} (K' ∪ C3) hB hdisj
    refine ⟨D' \ {S0, C2} ∪ {K', C3}, ?_, ?_⟩
    · convert h1 using 1
      rw [hsupA]
      ext e
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_union, Finset.mem_union, hK'def, hKdef, hC3def]
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro he
        by_cases ha : e = s(v, x)
        · right; left; left; rw [ha, hxv]
        by_cases hb : e = s(v, y)
        · right; left; right; left; exact hb
        have heSO : e ∈ SO E v x y := mem_SO.mpr (Or.inr ⟨hb, ha, he⟩)
        have hexy : e ≠ s(x, y) := fun h => hxyE (h ▸ he)
        by_cases hc : e ∈ S0
        · by_cases hd : e = s(x1, v)
          · right; right; left; exact hd
          by_cases hf : e = s(v, x2)
          · right; right; right; left; exact hf
          · right; left; right; right; exact ⟨hexy, Or.inr ⟨hf, hd, hc⟩⟩
        by_cases hg : e ∈ C2
        · by_cases hh : e = s(x1, x2)
          · right; left; right; right; exact ⟨hexy, Or.inl hh⟩
          · right; right; right; right; exact ⟨hh, hg⟩
        · left; exact ⟨heSO, fun h => h.elim hc hg⟩
      · have hSOE : ∀ f, f ∈ SO E v x y → f ≠ s(x, y) → f ∈ E := by
          intro f hf hne
          rcases mem_SO.mp hf with h | ⟨_, _, h⟩
          · exact absurd h hne
          · exact h
        have hxyC2 : s(x, y) ∉ C2 := fun h => Finset.disjoint_left.mp hdisj02 hxyS0 h
        rintro (⟨heSO, hn⟩ | (h | h | ⟨hne, h | ⟨_, _, h⟩⟩) | (h | h | ⟨_, h⟩))
        · exact hSOE e heSO (fun h => hn (Or.inl (h ▸ hxyS0)))
        · rw [h, hxv]; exact hvx
        · rw [h]; exact hvy
        · rw [h]; exact hx12E
        · exact hSOE e (hS0E h) hne
        · rw [h, hx1v]; exact hv1
        · rw [h]; exact hv2
        · exact hSOE e (hC2E h) (fun h' => hxyC2 (h' ▸ h))
    · rw [h2, hAc, hBc]
      have : 2 ≤ D'.card := hAc ▸ Finset.card_le_card hA
      omega


/-! ## degrees, support, goodness -/

lemma nbrs_SO_other {E : Finset (Sym2 V)} {v x y w : V} (hwv : w ≠ v) (hwx : w ≠ x) (hwy : w ≠ y) :
    nbrs (SO E v x y) w = nbrs E w := by
  ext t; simp only [mem_nbrs, mem_SO]; grind

lemma nbrs_SO_left {E : Finset (Sym2 V)} {v x y : V} (hxv : x ≠ v) (hxy : x ≠ y) :
    nbrs (SO E v x y) x = insert y ((nbrs E x).erase v) := by
  ext t; simp only [mem_nbrs, mem_SO, Finset.mem_insert, Finset.mem_erase]; grind

lemma nbrs_SO_right {E : Finset (Sym2 V)} {v x y : V} (hyv : y ≠ v) (hxy : x ≠ y) :
    nbrs (SO E v x y) y = insert x ((nbrs E y).erase v) := by
  ext t; simp only [mem_nbrs, mem_SO, Finset.mem_insert, Finset.mem_erase]; grind

lemma nbrs_SO_self {E : Finset (Sym2 V)} {v x y : V} (hxv : x ≠ v) (hyv : y ≠ v) :
    nbrs (SO E v x y) v = ((nbrs E v).erase x).erase y := by
  ext t; simp only [mem_nbrs, mem_SO, Finset.mem_erase]; grind

lemma nbrs_sdiff {E C : Finset (Sym2 V)} (w : V) : nbrs (E \ C) w = nbrs E w \ nbrs C w := by
  ext t; simp

lemma nbrs_mono {E C : Finset (Sym2 V)} (h : C ⊆ E) (w : V) : nbrs C w ⊆ nbrs E w := by
  intro t; simp only [mem_nbrs]; exact fun ht => h ht

def Good (E : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ E, ¬ e.IsDiag) ∧
    ∀ v, (nbrs E v).card = 0 ∨ (nbrs E v).card = 2 ∨ (nbrs E v).card = 4

def supp (E : Finset (Sym2 V)) : Finset V := univ.filter (fun v => (nbrs E v).Nonempty)

@[simp] lemma mem_supp {E : Finset (Sym2 V)} {v : V} : v ∈ supp E ↔ (nbrs E v).Nonempty := by
  simp [supp]

def nv (E : Finset (Sym2 V)) : ℕ := (supp E).card

def Claim (E : Finset (Sym2 V)) : Prop := ∃ D, IsDecomp D E ∧ 2 * D.card + 1 ≤ nv E

def IHfor (E : Finset (Sym2 V)) : Prop :=
  ∀ E' : Finset (Sym2 V), E'.card < E.card → Good E' → E'.Nonempty → Claim E'

lemma not_mem_nbrs_self {E : Finset (Sym2 V)} (hE : Good E) (v : V) : v ∉ nbrs E v := by
  intro h; rw [mem_nbrs] at h; exact hE.1 _ h (Sym2.mk_isDiag_iff.mpr rfl)

lemma good_SO {E : Finset (Sym2 V)} (hE : Good E) {v x y : V} (hvx : s(v, x) ∈ E)
    (hvy : s(v, y) ∈ E) (hxy : x ≠ y) (hxyE : s(x, y) ∉ E) :
    Good (SO E v x y) ∧ (SO E v x y).card + 1 = E.card ∧ supp (SO E v x y) ⊆ supp E := by
  have hxv : x ≠ v := fun h => hE.1 _ hvx (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hyv : y ≠ v := fun h => hE.1 _ hvy (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hvxE : v ∈ nbrs E x := by rw [mem_nbrs, Sym2.eq_swap]; exact hvx
  have hvyE : v ∈ nbrs E y := by rw [mem_nbrs, Sym2.eq_swap]; exact hvy
  have hyx : y ∉ nbrs E x := by rw [mem_nbrs]; exact hxyE
  have hxy' : x ∉ nbrs E y := by rw [mem_nbrs, Sym2.eq_swap]; exact hxyE
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro e he
    rcases mem_SO.mp he with rfl | ⟨_, _, h⟩
    · simpa using hxy
    · exact hE.1 e h
  · intro w
    by_cases hwv : w = v
    · subst hwv
      rw [nbrs_SO_self hxv hyv]
      have hx : x ∈ nbrs E w := by simpa using hvx
      have hy : y ∈ (nbrs E w).erase x := by simp [hxy.symm, hvy]
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]
      have h2 : 2 ≤ (nbrs E w).card := by
        have : ({x, y} : Finset V) ⊆ nbrs E w := by
          intro t ht; simp at ht; rcases ht with rfl | rfl
          · exact hx
          · simpa using hvy
        simpa [Finset.card_pair hxy] using Finset.card_le_card this
      rcases hE.2 w with h | h | h <;> omega
    by_cases hwx : w = x
    · subst hwx
      rw [nbrs_SO_left hxv hxy, Finset.card_insert_of_notMem (by simp [hyx]),
        Finset.card_erase_of_mem hvxE]
      have := Finset.card_pos.mpr ⟨v, hvxE⟩
      rcases hE.2 w with h | h | h <;> omega
    by_cases hwy : w = y
    · subst hwy
      rw [nbrs_SO_right hyv hxy, Finset.card_insert_of_notMem (by simp [hxy']),
        Finset.card_erase_of_mem hvyE]
      have := Finset.card_pos.mpr ⟨v, hvyE⟩
      rcases hE.2 w with h | h | h <;> omega
    rw [nbrs_SO_other hwv hwx hwy]; exact hE.2 w
  · have hne : s(v, y) ≠ s(v, x) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact hxy h.symm
      · exact hxv h.symm |>.elim
    have h1 : s(v, y) ∈ E.erase s(v, x) := Finset.mem_erase.mpr ⟨hne, hvy⟩
    have h2 : s(x, y) ∉ (E.erase s(v, x)).erase s(v, y) := by
      intro h; exact hxyE (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    rw [SO, Finset.card_insert_of_notMem h2, Finset.card_erase_of_mem h1,
      Finset.card_erase_of_mem hvx]
    have : 2 ≤ E.card := by
      have : ({s(v, x), s(v, y)} : Finset (Sym2 V)) ⊆ E := by
        intro t ht; simp at ht; rcases ht with rfl | rfl
        · exact hvx
        · exact hvy
      have := Finset.card_le_card this
      rwa [Finset.card_pair hne.symm] at this
    omega
  · intro w hw
    rw [mem_supp] at hw ⊢
    by_cases hwv : w = v
    · subst hwv; rw [nbrs_SO_self hxv hyv] at hw
      obtain ⟨t, ht⟩ := hw; exact ⟨t, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)⟩
    by_cases hwx : w = x
    · subst hwx; exact ⟨v, hvxE⟩
    by_cases hwy : w = y
    · subst hwy; exact ⟨v, hvyE⟩
    rwa [nbrs_SO_other hwv hwx hwy] at hw

lemma good_sdiff {E C : Finset (Sym2 V)} (hE : Good E) (hCE : C ⊆ E) (hC : IsCyc C) :
    Good (E \ C) ∧ supp (E \ C) ⊆ supp E := by
  refine ⟨⟨fun e he => hE.1 e (Finset.mem_sdiff.mp he).1, ?_⟩, ?_⟩
  · intro w
    rw [nbrs_sdiff, Finset.card_sdiff_of_subset (nbrs_mono hCE w)]
    have hle := Finset.card_le_card (nbrs_mono hCE w)
    rcases hE.2 w with h | h | h <;> rcases cyc_deg hC w with h' | h' <;> omega
  · intro w hw
    rw [mem_supp] at hw ⊢
    obtain ⟨t, ht⟩ := hw
    rw [nbrs_sdiff] at ht
    exact ⟨t, (Finset.mem_sdiff.mp ht).1⟩

lemma isolated_iff {E : Finset (Sym2 V)} {v : V} : nbrs E v = ∅ ↔ ∀ e ∈ E, v ∉ e := by
  constructor
  · intro h e he hve
    obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp hve
    have : t ∈ nbrs E v := by simpa using he
    rw [h] at this; simp at this
  · intro h
    ext t; simp only [mem_nbrs, Finset.notMem_empty, iff_false]
    intro ht; exact h _ ht (Sym2.mem_mk_left _ _)


lemma card_add_two_le {S T : Finset V} {a b : V} (hST : S ⊆ T) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b)
    (haT : a ∈ T) (hbT : b ∈ T) : S.card + 2 ≤ T.card := by
  have h1 : S ⊆ (T.erase a).erase b := by
    intro t ht
    refine Finset.mem_erase.mpr ⟨fun h => hb (h ▸ ht), Finset.mem_erase.mpr ⟨fun h => ha (h ▸ ht), hST ht⟩⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbT⟩), Finset.card_erase_of_mem haT] at h2
  have : 2 ≤ T.card := by
    have : ({a, b} : Finset V) ⊆ T := by
      intro t ht; simp at ht; rcases ht with rfl | rfl
      · exact haT
      · exact hbT
    simpa [Finset.card_pair hab] using Finset.card_le_card this
  omega

lemma decomp_add_cycle {E C : Finset (Sym2 V)} {D0 : Finset (Finset (Sym2 V))}
    (hD0 : IsDecomp D0 (E \ C)) (hCE : C ⊆ E) (hC : IsCyc C) :
    IsDecomp (D0 ∪ {C}) E ∧ (D0 ∪ {C}).card = D0.card + 1 := by
  obtain ⟨h1, h2⟩ := decomp_union hD0 (decomp_single hC) Finset.sdiff_disjoint
  rw [Finset.sdiff_union_of_subset hCE] at h1
  exact ⟨h1, by simpa using h2⟩

lemma claim_R1 {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {v x y : V}
    (hv : nbrs E v = {x, y}) (hxy : x ≠ y) (hxyE : s(x, y) ∉ E) : Claim E := by
  have hvx : s(v, x) ∈ E := by rw [← mem_nbrs, hv]; simp
  have hvy : s(v, y) ∈ E := by rw [← mem_nbrs, hv]; simp
  have hvv := not_mem_nbrs_self hE v
  rw [hv] at hvv
  have hvxne : v ≠ x := fun h => hvv (by simp [h])
  have hvyne : v ≠ y := fun h => hvv (by simp [h])
  obtain ⟨hG', hcard, hsupp⟩ := good_SO hE hvx hvy hxy hxyE
  obtain ⟨D', hD', hb⟩ := IH _ (by omega) hG' ⟨s(x, y), by simp [SO]⟩
  have hiso : ∀ e ∈ SO E v x y, v ∉ e := by
    rw [← isolated_iff, nbrs_SO_self (Ne.symm hvxne) (Ne.symm hvyne), hv]
    ext t; simp; grind
  obtain ⟨D, hD, hc⟩ := lift_SO_iso hvx hvy hxyE hvxne hvyne hiso hD'
  refine ⟨D, hD, ?_⟩
  have := Finset.card_le_card hsupp
  unfold nv at hb ⊢
  omega

lemma claim_R2 {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {u x1 x2 x3 x4 : V}
    (hu : nbrs E u = {x1, x2, x3, x4}) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (he12 : s(x1, x2) ∈ E) (he34 : s(x3, x4) ∉ E) : Claim E := by
  have hmem : ∀ t, t ∈ ({x1, x2, x3, x4} : Finset V) → s(u, t) ∈ E := by
    intro t ht; rw [← mem_nbrs, hu]; exact ht
  have hu1 := hmem x1 (by simp)
  have hu2 := hmem x2 (by simp)
  have hu3 := hmem x3 (by simp)
  have hu4 := hmem x4 (by simp)
  have huu := not_mem_nbrs_self hE u
  rw [hu] at huu
  have hux1 : u ≠ x1 := fun h => huu (by simp [h])
  have hux2 : u ≠ x2 := fun h => huu (by simp [h])
  have hux3 : u ≠ x3 := fun h => huu (by simp [h])
  have hux4 : u ≠ x4 := fun h => huu (by simp [h])
  obtain ⟨hG', hcard, hsupp⟩ := good_SO hE hu3 hu4 h34 he34
  obtain ⟨D', hD', hb⟩ := IH _ (by omega) hG' ⟨s(x3, x4), by simp [SO]⟩
  have hvE : ∀ e ∈ SO E u x3 x4, u ∈ e → e = s(u, x1) ∨ e = s(u, x2) := by
    intro e he hue
    obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp hue
    have ht : t ∈ nbrs (SO E u x3 x4) u := by simpa using he
    rw [nbrs_SO_self (Ne.symm hux3) (Ne.symm hux4), hu] at ht
    simp at ht
    rcases ht with ⟨_, _, h⟩
    rcases h with rfl | rfl | rfl | rfl
    · left; rfl
    · right; rfl
    · grind
    · grind
  obtain ⟨D, hD, hc⟩ := lift_SO_swap hu3 hu4 he34 hux3 hux4 hux1 hux2 h12 he12
    (Ne.symm h13) (Ne.symm h23) (Ne.symm h14) (Ne.symm h24) hu1 hu2 hvE hD'
  refine ⟨D, hD, ?_⟩
  have := Finset.card_le_card hsupp
  unfold nv at hb ⊢
  omega

/-- remove a cycle that leaves two vertices isolated -/
lemma claim_cyc0 {E C : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) (hCE : C ⊆ E) (hC : IsCyc C)
    {w1 w2 : V} (hw : w1 ≠ w2) (hw1 : w1 ∈ supp E) (hw2 : w2 ∈ supp E)
    (hi1 : nbrs (E \ C) w1 = ∅) (hi2 : nbrs (E \ C) w2 = ∅)
    (hempty : E \ C = ∅ → 3 ≤ nv E) : Claim E := by
  by_cases h0 : E \ C = ∅
  · have hEC : E = C := by
      apply le_antisymm _ hCE
      intro e he; by_contra h; have : e ∈ E \ C := Finset.mem_sdiff.mpr ⟨he, h⟩
      rw [h0] at this; simp at this
    refine ⟨{C}, by rw [hEC]; exact decomp_single hC, ?_⟩
    have := hempty h0; simp; omega
  · obtain ⟨hG0, hs0⟩ := good_sdiff hE hCE hC
    have hlt : (E \ C).card < E.card := by
      obtain ⟨e, he⟩ := cyc_nonempty hC
      exact Finset.card_lt_card (Finset.sdiff_ssubset hCE ⟨e, he⟩)
    obtain ⟨D0, hD0, hb⟩ := IH _ hlt hG0 (Finset.nonempty_iff_ne_empty.mpr h0)
    obtain ⟨hD, hc⟩ := decomp_add_cycle hD0 hCE hC
    refine ⟨_, hD, ?_⟩
    have : nv (E \ C) + 2 ≤ nv E := by
      apply card_add_two_le hs0 _ _ hw hw1 hw2
      · rw [mem_supp, hi1]; simp
      · rw [mem_supp, hi2]; simp
    omega


/-- one suppression step, packaged -/
lemma suppress {E : Finset (Sym2 V)} (hE : Good E) {v x y : V}
    (hv : nbrs E v = {x, y}) (hxy : x ≠ y) (hxyE : s(x, y) ∉ E) :
    Good (SO E v x y) ∧ (SO E v x y).card + 1 = E.card ∧ supp (SO E v x y) ⊆ supp E ∧
      v ∉ supp (SO E v x y) ∧ v ∈ supp E ∧ (SO E v x y).Nonempty ∧
      ∀ D', IsDecomp D' (SO E v x y) → ∃ D, IsDecomp D E ∧ D.card = D'.card := by
  have hvx : s(v, x) ∈ E := by rw [← mem_nbrs, hv]; simp
  have hvy : s(v, y) ∈ E := by rw [← mem_nbrs, hv]; simp
  have hvv := not_mem_nbrs_self hE v
  rw [hv] at hvv
  have hvxne : v ≠ x := fun h => hvv (by simp [h])
  have hvyne : v ≠ y := fun h => hvv (by simp [h])
  obtain ⟨hG', hcard, hsupp⟩ := good_SO hE hvx hvy hxy hxyE
  have hiso0 : nbrs (SO E v x y) v = ∅ := by
    rw [nbrs_SO_self (Ne.symm hvxne) (Ne.symm hvyne), hv]
    ext t; simp; grind
  have hiso : ∀ e ∈ SO E v x y, v ∉ e := isolated_iff.mp hiso0
  refine ⟨hG', hcard, hsupp, ?_, ?_, ⟨s(x, y), by simp [SO]⟩, ?_⟩
  · rw [mem_supp, hiso0]; simp
  · rw [mem_supp, hv]; simp
  · intro D' hD'
    exact lift_SO_iso hvx hvy hxyE hvxne hvyne hiso hD'

/-- remove a cycle, then suppress two vertices -/
lemma claim_cyc2 {E C : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) (hCE : C ⊆ E) (hC : IsCyc C)
    {u y z a r t : V}
    (hu : nbrs (E \ C) u = {y, z}) (hyz : y ≠ z) (hyzE : s(y, z) ∉ E \ C)
    (ha : nbrs (SO (E \ C) u y z) a = {r, t}) (hrt : r ≠ t) (hrtE : s(r, t) ∉ SO (E \ C) u y z)
    (hua : u ≠ a) : Claim E := by
  obtain ⟨hG0, hs0⟩ := good_sdiff hE hCE hC
  obtain ⟨hG1, hc1, hs1, hu1, hu0, _, hl1⟩ := suppress hG0 hu hyz hyzE
  obtain ⟨hG2, hc2, hs2, ha2, ha1, hne2, hl2⟩ := suppress hG1 ha hrt hrtE
  have hc0 : (E \ C).card < E.card := by
    obtain ⟨e, he⟩ := cyc_nonempty hC
    exact Finset.card_lt_card (Finset.sdiff_ssubset hCE ⟨e, he⟩)
  obtain ⟨D2, hD2, hb⟩ := IH _ (by omega) hG2 hne2
  obtain ⟨D1, hD1, hd1⟩ := hl2 D2 hD2
  obtain ⟨D0, hD0, hd0⟩ := hl1 D1 hD1
  obtain ⟨hD, hc⟩ := decomp_add_cycle hD0 hCE hC
  refine ⟨_, hD, ?_⟩
  have : nv (SO (SO (E \ C) u y z) a r t) + 2 ≤ nv E := by
    apply card_add_two_le (hs2.trans (hs1.trans hs0)) (fun h => hu1 (hs2 h)) ha2 hua
      (hs0 hu0) (hs0 (hs1 ha1))
  omega

/-- remove a cycle that isolates one vertex, then suppress one vertex -/
lemma claim_cyc1 {E C : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) (hCE : C ⊆ E) (hC : IsCyc C)
    {u y z w : V}
    (hu : nbrs (E \ C) u = {y, z}) (hyz : y ≠ z) (hyzE : s(y, z) ∉ E \ C)
    (hw : nbrs (E \ C) w = ∅) (hwE : w ∈ supp E) (huw : u ≠ w) : Claim E := by
  obtain ⟨hG0, hs0⟩ := good_sdiff hE hCE hC
  obtain ⟨hG1, hc1, hs1, hu1, hu0, hne1, hl1⟩ := suppress hG0 hu hyz hyzE
  have hc0 : (E \ C).card < E.card := by
    obtain ⟨e, he⟩ := cyc_nonempty hC
    exact Finset.card_lt_card (Finset.sdiff_ssubset hCE ⟨e, he⟩)
  obtain ⟨D1, hD1, hb⟩ := IH _ (by omega) hG1 hne1
  obtain ⟨D0, hD0, hd0⟩ := hl1 D1 hD1
  obtain ⟨hD, hc⟩ := decomp_add_cycle hD0 hCE hC
  refine ⟨_, hD, ?_⟩
  have : nv (SO (E \ C) u y z) + 2 ≤ nv E := by
    apply card_add_two_le (hs1.trans hs0) hu1 (fun h => by
      have := hs1 h; rw [mem_supp, hw] at this; simp at this) huw (hs0 hu0) hwE
  omega

/-- split into two edge-disjoint parts sharing at most one vertex -/
lemma claim_split {E E1 E2 : Finset (Sym2 V)} (IH : IHfor E) (hE : E = E1 ∪ E2)
    (hdisj : Disjoint E1 E2) (hG1 : Good E1) (hG2 : Good E2) (hn1 : E1.Nonempty) (hn2 : E2.Nonempty)
    (hcount : nv E1 + nv E2 ≤ nv E + 1) : Claim E := by
  have hc1 : E1.card < E.card := by
    rw [hE, Finset.card_union_of_disjoint hdisj]; have := Finset.card_pos.mpr hn2; omega
  have hc2 : E2.card < E.card := by
    rw [hE, Finset.card_union_of_disjoint hdisj]; have := Finset.card_pos.mpr hn1; omega
  obtain ⟨D1, hD1, hb1⟩ := IH _ hc1 hG1 hn1
  obtain ⟨D2, hD2, hb2⟩ := IH _ hc2 hG2 hn2
  obtain ⟨hD, hc⟩ := decomp_union hD1 hD2 hdisj
  refine ⟨_, hE ▸ hD, ?_⟩
  omega


/-- handshake inside a vertex set -/
lemma even_inner {E : Finset (Sym2 V)} (hE : Good E) (L : Finset V) :
    Even (∑ x ∈ L, ((nbrs E x).filter (· ∈ L)).card) := by
  classical
  let H : SimpleGraph V := SimpleGraph.fromRel (fun x t => x ∈ L ∧ t ∈ L ∧ s(x, t) ∈ E)
  have hdeg : ∀ x, H.degree x = if x ∈ L then ((nbrs E x).filter (· ∈ L)).card else 0 := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with hx
    · congr 1
      ext t
      simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.fromRel_adj, Finset.mem_filter,
        mem_nbrs]
      constructor
      · rintro ⟨_, ⟨_, ht, h⟩ | ⟨ht, _, h⟩⟩
        · exact ⟨h, ht⟩
        · exact ⟨by rw [Sym2.eq_swap]; exact h, ht⟩
      · rintro ⟨h, ht⟩
        refine ⟨?_, Or.inl ⟨hx, ht, h⟩⟩
        rintro rfl; exact hE.1 _ h (Sym2.mk_isDiag_iff.mpr rfl)
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro t ht
      simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.fromRel_adj] at ht
      rcases ht with ⟨_, ⟨h, _⟩ | ⟨_, h, _⟩⟩ <;> exact hx h
  have hsum := H.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg] at hsum
  rw [Finset.sum_ite_mem, Finset.univ_inter] at hsum
  rw [hsum]; exact even_two_mul _

lemma even_card_nbrs {E : Finset (Sym2 V)} (hE : Good E) (v : V) : Even (nbrs E v).card := by
  rcases hE.2 v with h | h | h <;> rw [h] <;> decide

/-- cut along a vertex set closed except for one boundary vertex -/
lemma claim_cut {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) (L : Finset V) (s : V)
    (hsL : s ∉ L) (hcl : ∀ x ∈ L, ∀ w, s(x, w) ∈ E → w ∈ L ∨ w = s)
    (hin : ∃ x ∈ L, (nbrs E x).Nonempty) (hout : ∃ e ∈ E, ∀ x ∈ L, x ∉ e) : Claim E := by
  classical
  set E1 := E.filter (fun e => ∃ x ∈ L, x ∈ e) with hE1
  set E2 := E.filter (fun e => ¬ ∃ x ∈ L, x ∈ e) with hE2
  have hU : E = E1 ∪ E2 := (Finset.filter_union_filter_not_eq _ E).symm
  have hD : Disjoint E1 E2 := Finset.disjoint_filter_filter_not _ _ _
  -- edge at w with other end in L forces w in L or w = s
  have hfar : ∀ w t, s(w, t) ∈ E → t ∈ L → w ∈ L ∨ w = s := by
    intro w t h ht; exact hcl t ht w (by rw [Sym2.eq_swap]; exact h)
  have n1L : ∀ w ∈ L, nbrs E1 w = nbrs E w := by
    intro w hw; ext t; simp only [mem_nbrs, hE1, Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, w, hw, Sym2.mem_mk_left _ _⟩⟩
  have n2L : ∀ w ∈ L, nbrs E2 w = ∅ := by
    intro w hw; ext t; simp only [mem_nbrs, hE2, Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun h => h.2 ⟨w, hw, Sym2.mem_mk_left _ _⟩
  have n1o : ∀ w, w ∉ L → w ≠ s → nbrs E1 w = ∅ := by
    intro w hw hws; ext t; simp only [mem_nbrs, hE1, Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨h, x, hx, hxe⟩
    rw [Sym2.mem_iff] at hxe
    rcases hxe with rfl | rfl
    · exact hw hx
    · rcases hfar w x h hx with h' | h'
      · exact hw h'
      · exact hws h'
  have n2o : ∀ w, w ∉ L → w ≠ s → nbrs E2 w = nbrs E w := by
    intro w hw hws; ext t; simp only [mem_nbrs, hE2, Finset.mem_filter]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rintro ⟨x, hx, hxe⟩
    rw [Sym2.mem_iff] at hxe
    rcases hxe with rfl | rfl
    · exact hw hx
    · rcases hfar w x h hx with h' | h'
      · exact hw h'
      · exact hws h'
  have n1s : nbrs E1 s = (nbrs E s).filter (· ∈ L) := by
    ext t; simp only [mem_nbrs, hE1, Finset.mem_filter]
    constructor
    · rintro ⟨h, x, hx, hxe⟩
      refine ⟨h, ?_⟩
      rw [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact absurd hx hsL
      · exact hx
    · rintro ⟨h, ht⟩; exact ⟨h, t, ht, Sym2.mem_mk_right _ _⟩
  have n2s : nbrs E2 s = (nbrs E s).filter (· ∉ L) := by
    ext t; simp only [mem_nbrs, hE2, Finset.mem_filter]
    constructor
    · rintro ⟨h, hn⟩
      exact ⟨h, fun ht => hn ⟨t, ht, Sym2.mem_mk_right _ _⟩⟩
    · rintro ⟨h, ht⟩
      refine ⟨h, ?_⟩
      rintro ⟨x, hx, hxe⟩
      rw [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact hsL hx
      · exact ht hx
  -- parity of the number of edges from s into L
  have hpar : Even ((nbrs E s).filter (· ∈ L)).card := by
    have h1 : ∀ x ∈ L, (nbrs E x).card = ((nbrs E x).filter (· ∈ L)).card +
        (if x ∈ nbrs E s then 1 else 0) := by
      intro x hx
      rw [← Finset.card_filter_add_card_filter_not (p := (· ∈ L))]
      congr 1
      split_ifs with hxs
      · rw [Finset.card_eq_one]; refine ⟨s, ?_⟩
        ext t; simp only [Finset.mem_filter, mem_nbrs, Finset.mem_singleton]
        constructor
        · rintro ⟨h, ht⟩
          rcases hcl x hx t h with h' | h'
          · exact absurd h' ht
          · exact h'
        · rintro rfl; exact ⟨by rw [Sym2.eq_swap]; simpa using hxs, hsL⟩
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro t ht
        simp only [Finset.mem_filter, mem_nbrs] at ht
        rcases hcl x hx t ht.1 with h' | rfl
        · exact ht.2 h'
        · exact hxs (by rw [mem_nbrs, Sym2.eq_swap]; exact ht.1)
    have h2 : ∑ x ∈ L, (nbrs E x).card = ∑ x ∈ L, ((nbrs E x).filter (· ∈ L)).card +
        ∑ x ∈ L, (if x ∈ nbrs E s then 1 else 0) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl h1
    have h3 : ∑ x ∈ L, (if x ∈ nbrs E s then 1 else 0) = ((nbrs E s).filter (· ∈ L)).card := by
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext t; simp [and_comm]
    have h4 : Even (∑ x ∈ L, (nbrs E x).card) :=
      Finset.even_sum _ (fun x _ => even_card_nbrs hE x)
    rw [h2, h3] at h4
    exact (Nat.even_add.mp h4).mp (even_inner hE L)
  have hs4 : (nbrs E s).card ≤ 4 := by rcases hE.2 s with h | h | h <;> omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := nbrs E s) (p := (· ∈ L))
  have hparE := even_card_nbrs hE s
  have hG1 : Good E1 := by
    refine ⟨fun e he => hE.1 e (Finset.mem_filter.mp he).1, fun w => ?_⟩
    by_cases hw : w ∈ L
    · rw [n1L w hw]; exact hE.2 w
    by_cases hws : w = s
    · subst hws; rw [n1s]
      obtain ⟨k, hk⟩ := hpar
      omega
    · rw [n1o w hw hws]; simp
  have hG2 : Good E2 := by
    refine ⟨fun e he => hE.1 e (Finset.mem_filter.mp he).1, fun w => ?_⟩
    by_cases hw : w ∈ L
    · rw [n2L w hw]; simp
    by_cases hws : w = s
    · subst hws; rw [n2s]
      obtain ⟨k, hk⟩ := hpar
      obtain ⟨m, hm⟩ := hparE
      omega
    · rw [n2o w hw hws]; exact hE.2 w
  have hn1 : E1.Nonempty := by
    obtain ⟨x, hx, t, ht⟩ := hin
    exact ⟨s(x, t), Finset.mem_filter.mpr ⟨by simpa using ht, x, hx, Sym2.mem_mk_left _ _⟩⟩
  have hn2 : E2.Nonempty := by
    obtain ⟨e, he, hn⟩ := hout
    exact ⟨e, Finset.mem_filter.mpr ⟨he, fun ⟨x, hx, hxe⟩ => hn x hx hxe⟩⟩
  refine claim_split IH hU hD hG1 hG2 hn1 hn2 ?_
  -- counting
  have hs1 : supp E1 ⊆ supp E := by
    intro w hw; rw [mem_supp] at hw ⊢; obtain ⟨t, ht⟩ := hw
    exact ⟨t, by simp only [mem_nbrs] at ht ⊢; exact (Finset.mem_filter.mp ht).1⟩
  have hs2 : supp E2 ⊆ supp E := by
    intro w hw; rw [mem_supp] at hw ⊢; obtain ⟨t, ht⟩ := hw
    exact ⟨t, by simp only [mem_nbrs] at ht ⊢; exact (Finset.mem_filter.mp ht).1⟩
  have hinter : supp E1 ∩ supp E2 ⊆ {s} := by
    intro w hw
    rw [Finset.mem_inter, mem_supp, mem_supp] at hw
    by_cases hwL : w ∈ L
    · rw [n2L w hwL] at hw; simp at hw
    by_cases hws : w = s
    · simp [hws]
    · rw [n1o w hwL hws] at hw; simp at hw
  have := Finset.card_union_add_card_inter (supp E1) (supp E2)
  have h5 := Finset.card_le_card (Finset.union_subset hs1 hs2)
  have h6 := Finset.card_le_card hinter
  simp at h6
  unfold nv
  omega


/-! ## reachability avoiding a set, and cycles through a path -/

open Classical in
/-- vertices reachable from p by E-walks avoiding X -/
noncomputable def reach (E : Finset (Sym2 V)) (X : Finset V) (p : V) : Finset V :=
  univ.filter (fun q => ∃ W : (⊤ : SimpleGraph V).Walk p q,
    (∀ e ∈ W.edges, e ∈ E) ∧ ∀ z ∈ W.support, z ∉ X)

lemma mem_reach_self {E : Finset (Sym2 V)} {X : Finset V} {p : V} (hp : p ∉ X) :
    p ∈ reach E X p := by
  simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨SimpleGraph.Walk.nil, by simp, by simpa using hp⟩

lemma reach_not_mem {E : Finset (Sym2 V)} {X : Finset V} {p q : V} (hq : q ∈ reach E X p) :
    q ∉ X := by
  simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  obtain ⟨W, _, hW⟩ := hq
  exact hW q W.end_mem_support

lemma reach_closed {E : Finset (Sym2 V)} (hE : Good E) {X : Finset V} {p q w : V}
    (hq : q ∈ reach E X p) (hqw : s(q, w) ∈ E) (hw : w ∉ X) : w ∈ reach E X p := by
  simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  obtain ⟨W, hWE, hWX⟩ := hq
  have hne : q ≠ w := by
    rintro rfl; exact hE.1 _ hqw (Sym2.mk_isDiag_iff.mpr rfl)
  have hadj : (⊤ : SimpleGraph V).Adj q w := by simpa using hne
  refine ⟨W.concat hadj, ?_, ?_⟩
  · intro e he
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at he
    rcases he with he | rfl
    · exact hWE e he
    · exact hqw
  · intro z hz
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact hWX z hz
    · exact hw

lemma reach_path {E : Finset (Sym2 V)} {X : Finset V} {p q : V} (hq : q ∈ reach E X p) :
    ∃ P : (⊤ : SimpleGraph V).Walk p q, P.IsPath ∧ (∀ e ∈ P.edges, e ∈ E) ∧
      ∀ z ∈ P.support, z ∉ X := by
  simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  obtain ⟨W, hWE, hWX⟩ := hq
  refine ⟨W.bypass, W.bypass_isPath, fun e he => hWE e (W.edges_bypass_subset_edges he),
    fun z hz => hWX z (W.support_bypass_subset_support hz)⟩

/-- the cycle a → b → c ⇝ d → a -/
lemma cyc_of_path {a b c d : V} (P : (⊤ : SimpleGraph V).Walk c d) (hP : P.IsPath)
    (ha : a ∉ P.support) (hb : b ∉ P.support) (hab : a ≠ b) :
    IsCyc (insert s(a, b) (insert s(b, c) (insert s(d, a) P.edges.toFinset))) := by
  have hbc : b ≠ c := fun h => hb (h ▸ P.start_mem_support)
  have hda : d ≠ a := fun h => ha (h ▸ P.end_mem_support)
  have hadj1 : (⊤ : SimpleGraph V).Adj b c := by simpa using hbc
  have hadj2 : (⊤ : SimpleGraph V).Adj d a := by simpa using hda
  set Q := SimpleGraph.Walk.cons hadj1 P with hQ
  have hQp : Q.IsPath := by rw [hQ, SimpleGraph.Walk.cons_isPath_iff]; exact ⟨hP, hb⟩
  set R := Q.concat hadj2 with hR
  have haQ : a ∉ Q.support := by
    rw [hQ, SimpleGraph.Walk.support_cons, List.mem_cons]
    rintro (h | h)
    · exact hab h
    · exact ha h
  have hRp : R.IsPath := hQp.concat haQ hadj2
  have habR : s(a, b) ∉ R.edges := by
    rw [hR, SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton, hQ, SimpleGraph.Walk.edges_cons, List.mem_cons]
    rintro ((h | h) | h)
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab h1
      · exact ha (by rw [h1]; exact P.start_mem_support)
    · exact ha (P.fst_mem_support_of_mem_edges h)
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h1⟩ | ⟨_, h1⟩
      · exact hab h1.symm
      · exact hb (by rw [h1]; exact P.end_mem_support)
  have := cyc_close R hRp hab habR
  convert this using 1
  ext e
  simp [hR, hQ, SimpleGraph.Walk.edges_concat]


lemma nbrs_two {E : Finset (Sym2 V)} (hE : Good E) {v x y : V} (hx : s(v, x) ∈ E) (hy : s(v, y) ∈ E)
    (hxy : x ≠ y) (h2 : (nbrs E v).card = 2) : nbrs E v = {x, y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro t ht; simp at ht; rcases ht with rfl | rfl <;> simpa
  · rw [h2, Finset.card_pair hxy]

/-- the four neighbours of a degree-4 vertex, two of them prescribed -/
lemma nbrs_four {E : Finset (Sym2 V)} {v x y : V} (hx : s(v, x) ∈ E) (hy : s(v, y) ∈ E)
    (hxy : x ≠ y) (h4 : (nbrs E v).card = 4) :
    ∃ x3 x4, x3 ≠ x4 ∧ x3 ≠ x ∧ x3 ≠ y ∧ x4 ≠ x ∧ x4 ≠ y ∧ nbrs E v = {x, y, x3, x4} := by
  have hxm : x ∈ nbrs E v := by simpa using hx
  have hym : y ∈ (nbrs E v).erase x := by simp [hxy.symm, hy]
  have hc : (((nbrs E v).erase x).erase y).card = 2 := by
    rw [Finset.card_erase_of_mem hym, Finset.card_erase_of_mem hxm, h4]
  obtain ⟨x3, x4, h34, heq⟩ := Finset.card_eq_two.mp hc
  have h3 : x3 ∈ ((nbrs E v).erase x).erase y := by rw [heq]; simp
  have h4' : x4 ∈ ((nbrs E v).erase x).erase y := by rw [heq]; simp
  simp only [Finset.mem_erase] at h3 h4'
  refine ⟨x3, x4, h34, h3.2.1, h3.1, h4'.2.1, h4'.1, ?_⟩
  ext t
  constructor
  · intro ht
    by_cases htx : t = x
    · simp [htx]
    by_cases hty : t = y
    · simp [hty]
    have : t ∈ ((nbrs E v).erase x).erase y := by simp [htx, hty, ht]
    rw [heq] at this; simp at this; simp; tauto
  · intro ht; simp at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hxm
    · simpa using hy
    · exact h3.2.2
    · exact h4'.2.2

lemma mem_cyc_of_path {a b c d : V} {P : (⊤ : SimpleGraph V).Walk c d} {e : Sym2 V} :
    e ∈ (insert s(a, b) (insert s(b, c) (insert s(d, a) P.edges.toFinset))) ↔
      e = s(a, b) ∨ e = s(b, c) ∨ e = s(d, a) ∨ e ∈ P.edges := by
  simp

lemma not_mem_edge_of_not_support {c d z : V} {P : (⊤ : SimpleGraph V).Walk c d}
    (hz : z ∉ P.support) : ∀ e ∈ P.edges, z ∉ e := by
  intro e he hze
  exact hz ((SimpleGraph.Walk.mem_support_iff_exists_mem_edges).mpr (Or.inr ⟨e, he, hze⟩))

/-! ## the case of a degree-2 vertex -/

lemma claim_deg2 {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {v x y : V}
    (hv : nbrs E v = {x, y}) (hxy : x ≠ y) : Claim E := by
  by_cases hxyE : s(x, y) ∈ E
  swap
  · exact claim_R1 IH hE hv hxy hxyE
  have hvx : s(v, x) ∈ E := by rw [← mem_nbrs, hv]; simp
  have hvy : s(v, y) ∈ E := by rw [← mem_nbrs, hv]; simp
  have hvv := not_mem_nbrs_self hE v
  rw [hv] at hvv
  have hvxne : v ≠ x := fun h => hvv (by simp [h])
  have hvyne : v ≠ y := fun h => hvv (by simp [h])
  have hxv : s(x, v) ∈ E := by rw [Sym2.eq_swap]; exact hvx
  have hyv : s(y, v) ∈ E := by rw [Sym2.eq_swap]; exact hvy
  have hvs : v ∈ supp E := by rw [mem_supp, hv]; simp
  have hxs : x ∈ supp E := by rw [mem_supp]; exact ⟨v, by simpa using hxv⟩
  have hys : y ∈ supp E := by rw [mem_supp]; exact ⟨v, by simpa using hyv⟩
  by_cases hx2 : (nbrs E x).card = 2
  · -- triangle with two degree-2 vertices
    have hnx : nbrs E x = {v, y} := nbrs_two hE hxv hxyE hvyne hx2
    have hT := cyc_of_path (SimpleGraph.Walk.nil : (⊤ : SimpleGraph V).Walk y y)
      SimpleGraph.Walk.IsPath.nil (a := v) (b := x) (by simpa using hvyne) (by simpa using hxy) hvxne
    set T := insert s(v, x) (insert s(x, y) (insert s(y, v)
      (SimpleGraph.Walk.nil : (⊤ : SimpleGraph V).Walk y y).edges.toFinset)) with hTdef
    have hTE : T ⊆ E := by
      intro e he; rw [hTdef, mem_cyc_of_path] at he
      rcases he with rfl | rfl | rfl | he
      · exact hvx
      · exact hxyE
      · exact hyv
      · simp at he
    refine claim_cyc0 IH hE hTE hT hvxne hvs hxs ?_ ?_ ?_
    · rw [nbrs_sdiff, Finset.sdiff_eq_empty_iff_subset, hv]
      intro t ht; simp at ht; rcases ht with rfl | rfl <;> simp [hTdef, Sym2.eq_swap]
    · rw [nbrs_sdiff, Finset.sdiff_eq_empty_iff_subset, hnx]
      intro t ht; simp at ht; rcases ht with rfl | rfl <;> simp [hTdef, Sym2.eq_swap]
    · intro _
      have : ({v, x, y} : Finset V) ⊆ supp E := by
        intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> assumption
      have h3 := Finset.card_le_card this
      rw [Finset.card_insert_of_notMem (by simp [hvxne, hvyne]), Finset.card_pair hxy] at h3
      exact h3
  -- x has degree 4
  have hx4 : (nbrs E x).card = 4 := by
    rcases hE.2 x with h | h | h
    · exact absurd h (Finset.card_ne_zero.mpr ⟨v, by simpa using hxv⟩)
    · exact absurd h hx2
    · exact h
  obtain ⟨x3, x4, h34, h3v, h3y, h4v, h4y, hnx⟩ := nbrs_four hxv hxyE hvyne hx4
  have hxx := not_mem_nbrs_self hE x
  rw [hnx] at hxx
  have h3x : x3 ≠ x := fun h => hxx (by simp [h])
  have h4x : x4 ≠ x := fun h => hxx (by simp [h])
  have hx3 : s(x, x3) ∈ E := by rw [← mem_nbrs, hnx]; simp
  have hx4' : s(x, x4) ∈ E := by rw [← mem_nbrs, hnx]; simp
  have hv3 : s(v, x3) ∉ E := by
    rw [← mem_nbrs, hv]; simp [h3x, h3y]
  by_cases hy4 : s(y, x4) ∈ E
  · -- Granville-Moisiadis swap at x with pairing (y x4 | v x3)
    exact claim_R2 IH hE (x1 := y) (x2 := x4) (x3 := v) (x4 := x3)
      (by rw [hnx]; ext t; simp; tauto) h4y.symm hvyne.symm h3y.symm h4v h34.symm h3v.symm hy4 hv3
  set X : Finset V := {v, x} with hX
  have h3X : x3 ∉ X := by simp [hX, h3v, h3x]
  have hvX : v ∈ X := by simp [hX]
  have hxX : x ∈ X := by simp [hX]
  set K := reach E X x3 with hK
  by_cases hyK : y ∈ K
  · obtain ⟨P, hP, hPE, hPX⟩ := reach_path hyK
    have hvP : v ∉ P.support := fun h => hPX v h hvX
    have hxP : x ∉ P.support := fun h => hPX x h hxX
    have hC := cyc_of_path P hP hvP hxP hvxne
    set C := insert s(v, x) (insert s(x, x3) (insert s(y, v) P.edges.toFinset)) with hCdef
    have hCE : C ⊆ E := by
      intro e he; rw [hCdef, mem_cyc_of_path] at he
      rcases he with rfl | rfl | rfl | he
      · exact hvx
      · exact hx3
      · exact hyv
      · exact hPE e he
    have hxPe := not_mem_edge_of_not_support hxP
    refine claim_cyc1 IH hE hCE hC (u := x) (y := y) (z := x4) (w := v) ?_ h4y.symm
      (fun h => hy4 (Finset.mem_sdiff.mp h).1) ?_ hvs hvxne.symm
    · ext t
      have key : s(x, t) ∉ P.edges := fun h => hxPe _ h (Sym2.mem_mk_left _ _)
      have ht : t ∈ nbrs E x ↔ t = v ∨ t = y ∨ t = x3 ∨ t = x4 := by rw [hnx]; simp
      rw [nbrs_sdiff, Finset.mem_sdiff, ht, mem_nbrs, hCdef, mem_cyc_of_path]
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      grind
    · rw [nbrs_sdiff, Finset.sdiff_eq_empty_iff_subset, hv]
      intro t ht; simp at ht
      rw [mem_nbrs, hCdef, mem_cyc_of_path]
      rcases ht with rfl | rfl
      · left; rfl
      · right; right; left; exact Sym2.eq_swap
  · have hxK : x ∉ K := fun h => reach_not_mem h hxX
    refine claim_cut IH hE K x hxK ?_ ⟨x3, mem_reach_self h3X, x, by
      rw [mem_nbrs, Sym2.eq_swap]; exact hx3⟩ ⟨s(v, x), hvx, ?_⟩
    · intro z hz w hzw
      by_cases hwX : w ∈ X
      · rw [hX] at hwX; simp at hwX
        rcases hwX with rfl | rfl
        · exfalso
          have : z ∈ nbrs E w := by rw [mem_nbrs, Sym2.eq_swap]; exact hzw
          rw [hv] at this; simp at this
          rcases this with rfl | rfl
          · exact reach_not_mem hz hxX
          · exact hyK hz
        · right; rfl
      · left; exact reach_closed hE hz hzw hwX
    · intro z hz hze
      rw [Sym2.mem_iff] at hze
      rcases hze with rfl | rfl
      · exact reach_not_mem hz hvX
      · exact reach_not_mem hz hxX


/-! ## the degree-4 cases -/

/-- cycle u → a → a1 ⇝ t → u, then suppress u (other neighbours p q) and a (others r1 r2) -/
lemma claim_ua {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {u a a1 t p q r1 r2 : V}
    (P : (⊤ : SimpleGraph V).Walk a1 t) (hP : P.IsPath) (hPE : ∀ e ∈ P.edges, e ∈ E)
    (huP : u ∉ P.support) (haP : a ∉ P.support)
    (hnu : nbrs E u = {a, t, p, q}) (hna : nbrs E a = {u, a1, r1, r2})
    (hua : u ≠ a) (hat : a ≠ t) (hap : a ≠ p) (haq : a ≠ q) (htp : t ≠ p) (htq : t ≠ q)
    (hpq : p ≠ q) (hr12 : r1 ≠ r2) (hr1u : r1 ≠ u) (hr1a : r1 ≠ a1) (hr2u : r2 ≠ u) (hr2a : r2 ≠ a1)
    (hpqE : s(p, q) ∉ E) (hrE : s(r1, r2) ∉ E) (hrpq : s(r1, r2) ≠ s(p, q)) : Claim E := by
  have hua1 : u ≠ a1 := fun h => huP (h ▸ P.start_mem_support)
  have hut : u ≠ t := fun h => huP (h ▸ P.end_mem_support)
  have haa1 : a ≠ a1 := fun h => haP (h ▸ P.start_mem_support)
  have hC := cyc_of_path P hP huP haP hua
  set C := insert s(u, a) (insert s(a, a1) (insert s(t, u) P.edges.toFinset)) with hCdef
  have hCE : C ⊆ E := by
    intro e he; rw [hCdef, mem_cyc_of_path] at he
    rcases he with rfl | rfl | rfl | he
    · rw [← mem_nbrs, hnu]; simp
    · rw [← mem_nbrs, hna]; simp
    · rw [Sym2.eq_swap, ← mem_nbrs, hnu]; simp
    · exact hPE e he
  have huPe := not_mem_edge_of_not_support huP
  have haPe := not_mem_edge_of_not_support haP
  have hnu' : nbrs (E \ C) u = {p, q} := by
    ext w
    have key : s(u, w) ∉ P.edges := fun h => huPe _ h (Sym2.mem_mk_left _ _)
    have hw : w ∈ nbrs E u ↔ w = a ∨ w = t ∨ w = p ∨ w = q := by rw [hnu]; simp
    rw [nbrs_sdiff, Finset.mem_sdiff, hw, mem_nbrs, hCdef, mem_cyc_of_path]
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    grind
  have hna' : nbrs (SO (E \ C) u p q) a = {r1, r2} := by
    rw [nbrs_SO_other hua.symm hap haq]
    ext w
    have key : s(a, w) ∉ P.edges := fun h => haPe _ h (Sym2.mem_mk_left _ _)
    have hw : w ∈ nbrs E a ↔ w = u ∨ w = a1 ∨ w = r1 ∨ w = r2 := by rw [hna]; simp
    rw [nbrs_sdiff, Finset.mem_sdiff, hw, mem_nbrs, hCdef, mem_cyc_of_path]
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    grind
  refine claim_cyc2 IH hE hCE hC hnu' hpq (fun h => hpqE (Finset.mem_sdiff.mp h).1) hna' hr12 ?_ hua
  intro h
  rcases mem_SO.mp h with h | ⟨_, _, h⟩
  · exact hrpq h
  · exact hrE (Finset.mem_sdiff.mp h).1


lemma deg_four {E : Finset (Sym2 V)} (hE : Good E) (hno2 : ∀ w, (nbrs E w).card ≠ 2) {w t : V}
    (h : s(w, t) ∈ E) : (nbrs E w).card = 4 := by
  rcases hE.2 w with h' | h' | h'
  · exact absurd h' (Finset.card_ne_zero.mpr ⟨t, by simpa using h⟩)
  · exact absurd h' (hno2 w)
  · exact h'

/-- u's neighbourhood is a perfect matching ab, cd -/
lemma claim_PM {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E)
    (hno2 : ∀ w, (nbrs E w).card ≠ 2) {u a b c d : V} (hu : nbrs E u = {a, b, c, d})
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hbc' : b ≠ c) (hbd' : b ≠ d) (hcd' : c ≠ d)
    (hab : s(a, b) ∈ E) (hcd : s(c, d) ∈ E) (hac : s(a, c) ∉ E) (had : s(a, d) ∉ E)
    (hbc : s(b, c) ∉ E) (hbd : s(b, d) ∉ E) : Claim E := by
  have huu := not_mem_nbrs_self hE u
  rw [hu] at huu
  have hua : u ≠ a := fun h => huu (by simp [h])
  have hub : u ≠ b := fun h => huu (by simp [h])
  have huc : u ≠ c := fun h => huu (by simp [h])
  have hud : u ≠ d := fun h => huu (by simp [h])
  have hmu : ∀ t, s(u, t) ∈ E ↔ t = a ∨ t = b ∨ t = c ∨ t = d := by
    intro t; rw [← mem_nbrs, hu]; simp
  have hau : s(a, u) ∈ E := by rw [Sym2.eq_swap, hmu]; simp
  have ha4 := deg_four hE hno2 hau
  obtain ⟨a1, a2, h12, h1u, h1b, h2u, h2b, hna⟩ := nbrs_four hau hab hub ha4
  have hma : ∀ t, s(a, t) ∈ E ↔ t = u ∨ t = b ∨ t = a1 ∨ t = a2 := by
    intro t; rw [← mem_nbrs, hna]; simp
  have haa := not_mem_nbrs_self hE a
  rw [hna] at haa
  have h1a : a1 ≠ a := fun h => haa (by simp [h])
  have h2a : a2 ≠ a := fun h => haa (by simp [h])
  have h1c : a1 ≠ c := fun h => hac (by rw [hma]; simp [h])
  have h1d : a1 ≠ d := fun h => had (by rw [hma]; simp [h])
  have h2c : a2 ≠ c := fun h => hac (by rw [hma]; simp [h])
  have h2d : a2 ≠ d := fun h => had (by rw [hma]; simp [h])
  have hua1 : s(u, a1) ∉ E := by rw [hmu]; simp [h1a, h1b, h1c, h1d]
  by_cases hba2 : s(b, a2) ∈ E
  · have e0 : nbrs E a = {b, a2, u, a1} := by
      rw [hna]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
    exact claim_R2 IH hE e0 h2b.symm hub.symm h1b.symm h2u (Ne.symm h12)
      (fun h => h1u h.symm) hba2 hua1
  have hub' : s(u, b) ∈ E := by rw [hmu]; simp
  by_cases ha12 : s(a1, a2) ∉ E
  · exact claim_R2 IH hE (x1 := u) (x2 := b) (x3 := a1) (x4 := a2)
      (by rw [hna]) hub (fun h => h1u h.symm) (fun h => h2u h.symm) (fun h => h1b h.symm)
      (fun h => h2b h.symm) h12 hub' ha12
  push Not at ha12
  set X : Finset V := {u, a} with hX
  have h1X : a1 ∉ X := by simp [hX, h1u, h1a]
  have huX : u ∈ X := by simp [hX]
  have haX : a ∈ X := by simp [hX]
  set K := reach E X a1 with hK
  have hcutK : ∀ z ∈ K, ∀ w, s(z, w) ∈ E → w ∈ K ∨ w = u ∨ w = a := by
    intro z hz w hzw
    by_cases hwX : w ∈ X
    · rw [hX] at hwX; simp at hwX; right; exact hwX
    · left; exact reach_closed hE hz hzw hwX
  by_cases hcK : c ∈ K
  · obtain ⟨P, hP, hPE, hPX⟩ := reach_path hcK
    have e1 : nbrs E u = {a, c, b, d} := by rw [hu, Finset.insert_comm b c]
    have e2 : nbrs E a = {u, a1, b, a2} := by rw [hna, Finset.insert_comm b a1]
    have e3 : s(b, a2) ≠ s(b, d) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact h2d h
      · exact hbd' h
    exact claim_ua IH hE P hP hPE (fun h => hPX u h huX) (fun h => hPX a h haX) e1 e2
      hua hac' hab' had' hbc'.symm hcd' hbd' h2b.symm hub.symm h1b.symm h2u (Ne.symm h12)
      hbd hba2 e3
  by_cases hdK : d ∈ K
  · obtain ⟨P, hP, hPE, hPX⟩ := reach_path hdK
    have e1 : nbrs E u = {a, d, b, c} := by
      rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
    have e2 : nbrs E a = {u, a1, b, a2} := by rw [hna, Finset.insert_comm b a1]
    have e3 : s(b, a2) ≠ s(b, c) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact h2c h
      · exact hbc' h
    exact claim_ua IH hE P hP hPE (fun h => hPX u h huX) (fun h => hPX a h haX) e1 e2
      hua had' hab' hac' hbd'.symm hcd'.symm hbc' h2b.symm hub.symm h1b.symm h2u (Ne.symm h12)
      hbc hba2 e3
  have hnotK : ∀ z ∈ K, z ≠ u ∧ z ≠ a := by
    intro z hz; exact ⟨fun h => reach_not_mem hz (h ▸ huX), fun h => reach_not_mem hz (h ▸ haX)⟩
  have h1K : a1 ∈ K := mem_reach_self h1X
  have hout : ∃ e ∈ E, ∀ x ∈ K, x ∉ e := ⟨s(u, c), by rw [hmu]; simp, by
    intro z hz hze; rw [Sym2.mem_iff] at hze
    rcases hze with rfl | rfl
    · exact (hnotK _ hz).1 rfl
    · exact hcK hz⟩
  by_cases hbK : b ∈ K
  · -- cut at u, with L = K ∪ {a}
    have h2K : a2 ∈ K := reach_closed hE h1K ha12 (by simp [hX, h2u, h2a])
    have huK : u ∉ K := fun h => (hnotK u h).1 rfl
    refine claim_cut IH hE (insert a K) u (by simp [hua, huK]) ?_
      ⟨a, by simp, u, by rw [mem_nbrs]; exact hau⟩ ?_
    · intro z hz w hzw
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · rw [hma] at hzw
        rcases hzw with rfl | rfl | rfl | rfl
        · right; rfl
        · left; simp [hbK]
        · left; simp [h1K]
        · left; simp [h2K]
      · rcases hcutK z hz w hzw with h | h | h
        · left; simp [h]
        · right; exact h
        · left; simp [h]
    · obtain ⟨e, he, hK'⟩ := hout
      refine ⟨s(u, c), by rw [hmu]; simp, ?_⟩
      intro z hz hze
      rw [Finset.mem_insert] at hz
      rw [Sym2.mem_iff] at hze
      rcases hz with rfl | hz <;> rcases hze with rfl | rfl
      · exact hua rfl
      · exact hac' rfl
      · exact (hnotK _ hz).1 rfl
      · exact hcK hz
  · -- cut at a
    refine claim_cut IH hE K a (fun h => (hnotK a h).2 rfl) ?_
      ⟨a1, h1K, a, by rw [mem_nbrs, Sym2.eq_swap, hma]; simp⟩ hout
    intro z hz w hzw
    rcases hcutK z hz w hzw with h | rfl | h
    · left; exact h
    · exfalso
      have : z ∈ nbrs E w := by rw [mem_nbrs, Sym2.eq_swap]; exact hzw
      rw [hu] at this; simp at this
      rcases this with rfl | rfl | rfl | rfl
      · exact (hnotK _ hz).2 rfl
      · exact hbK hz
      · exact hcK hz
      · exact hdK hz
    · right; exact h


/-- u's neighbourhood is independent -/
lemma claim_EMPTY {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E)
    (hno2 : ∀ w, (nbrs E w).card ≠ 2) {u a b c d : V} (hu : nbrs E u = {a, b, c, d})
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hbc' : b ≠ c) (hbd' : b ≠ d) (hcd' : c ≠ d)
    (hab : s(a, b) ∉ E) (hcd : s(c, d) ∉ E) (hac : s(a, c) ∉ E) (had : s(a, d) ∉ E)
    (hbc : s(b, c) ∉ E) (hbd : s(b, d) ∉ E) : Claim E := by
  have huu := not_mem_nbrs_self hE u
  rw [hu] at huu
  have hua : u ≠ a := fun h => huu (by simp [h])
  have hmu : ∀ t, s(u, t) ∈ E ↔ t = a ∨ t = b ∨ t = c ∨ t = d := by
    intro t; rw [← mem_nbrs, hu]; simp
  have hau : s(a, u) ∈ E := by rw [Sym2.eq_swap, hmu]; simp
  have ha4 := deg_four hE hno2 hau
  have hum : u ∈ nbrs E a := by simpa using hau
  have h3 : ((nbrs E a).erase u).card = 3 := by rw [Finset.card_erase_of_mem hum, ha4]
  obtain ⟨a1, a2, a3, h12, h13, h23, heq⟩ := Finset.card_eq_three.mp h3
  have hna : nbrs E a = {u, a1, a2, a3} := by
    rw [← heq, Finset.insert_erase hum]
  have hm1 : a1 ∈ (nbrs E a).erase u := by rw [heq]; simp
  have hm2 : a2 ∈ (nbrs E a).erase u := by rw [heq]; simp
  have hm3 : a3 ∈ (nbrs E a).erase u := by rw [heq]; simp
  simp only [Finset.mem_erase, mem_nbrs] at hm1 hm2 hm3
  have haa := not_mem_nbrs_self hE a
  rw [hna] at haa
  have h1a : a1 ≠ a := fun h => haa (by simp [h])
  have h2a : a2 ≠ a := fun h => haa (by simp [h])
  have h3a : a3 ≠ a := fun h => haa (by simp [h])
  have hfar : ∀ t, s(a, t) ∈ E → t ≠ b ∧ t ≠ c ∧ t ≠ d := by
    intro t ht
    refine ⟨fun h => hab (h ▸ ht), fun h => hac (h ▸ ht), fun h => had (h ▸ ht)⟩
  obtain ⟨h1b, h1c, h1d⟩ := hfar a1 hm1.2
  obtain ⟨h2b, h2c, h2d⟩ := hfar a2 hm2.2
  obtain ⟨h3b, h3c, h3d⟩ := hfar a3 hm3.2
  have hua1 : s(u, a1) ∉ E := by rw [hmu]; simp [h1a, h1b, h1c, h1d]
  by_cases h23E : s(a2, a3) ∈ E
  · have e0 : nbrs E a = {a2, a3, u, a1} := by
      rw [hna]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
    exact claim_R2 IH hE e0 h23 hm2.1 (Ne.symm h12) hm3.1 (Ne.symm h13) (Ne.symm hm1.1)
      h23E hua1
  set X : Finset V := {u, a} with hX
  have h1X : a1 ∉ X := by simp [hX, hm1.1, h1a]
  have huX : u ∈ X := by simp [hX]
  have haX : a ∈ X := by simp [hX]
  set K := reach E X a1 with hK
  have hnotK : ∀ z ∈ K, z ≠ u ∧ z ≠ a := by
    intro z hz; exact ⟨fun h => reach_not_mem hz (h ▸ huX), fun h => reach_not_mem hz (h ▸ haX)⟩
  have hrpq : ∀ p q, p ≠ a2 → q ≠ a2 → s(a2, a3) ≠ s(p, q) := by
    intro p q hp hq h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact hp h.symm
    · exact hq h.symm
  by_cases hbK : b ∈ K
  · obtain ⟨P, hP, hPE, hPX⟩ := reach_path hbK
    exact claim_ua IH hE P hP hPE (fun h => hPX u h huX) (fun h => hPX a h haX) hu hna
      hua hab' hac' had' hbc' hbd' hcd' h23 hm2.1 (Ne.symm h12) hm3.1 (Ne.symm h13)
      hcd h23E (hrpq c d (Ne.symm h2c) (Ne.symm h2d))
  by_cases hcK : c ∈ K
  · obtain ⟨P, hP, hPE, hPX⟩ := reach_path hcK
    have e1 : nbrs E u = {a, c, b, d} := by rw [hu, Finset.insert_comm b c]
    exact claim_ua IH hE P hP hPE (fun h => hPX u h huX) (fun h => hPX a h haX) e1 hna
      hua hac' hab' had' hbc'.symm hcd' hbd' h23 hm2.1 (Ne.symm h12) hm3.1 (Ne.symm h13)
      hbd h23E (hrpq b d (Ne.symm h2b) (Ne.symm h2d))
  by_cases hdK : d ∈ K
  · obtain ⟨P, hP, hPE, hPX⟩ := reach_path hdK
    have e1 : nbrs E u = {a, d, b, c} := by
      rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
    exact claim_ua IH hE P hP hPE (fun h => hPX u h huX) (fun h => hPX a h haX) e1 hna
      hua had' hab' hac' hbd'.symm hcd'.symm hbc' h23 hm2.1 (Ne.symm h12) hm3.1 (Ne.symm h13)
      hbc h23E (hrpq b c (Ne.symm h2b) (Ne.symm h2c))
  have h1K : a1 ∈ K := mem_reach_self h1X
  refine claim_cut IH hE K a (fun h => (hnotK a h).2 rfl) ?_
    ⟨a1, h1K, a, by rw [mem_nbrs, Sym2.eq_swap]; exact hm1.2⟩ ⟨s(u, b), by rw [hmu]; simp, ?_⟩
  · intro z hz w hzw
    by_cases hwX : w ∈ X
    · rw [hX] at hwX; simp at hwX
      rcases hwX with rfl | rfl
      · exfalso
        have : z ∈ nbrs E w := by rw [mem_nbrs, Sym2.eq_swap]; exact hzw
        rw [hu] at this; simp at this
        rcases this with rfl | rfl | rfl | rfl
        · exact (hnotK _ hz).2 rfl
        · exact hbK hz
        · exact hcK hz
        · exact hdK hz
      · right; rfl
    · left; exact reach_closed hE hz hzw hwX
  · intro z hz hze; rw [Sym2.mem_iff] at hze
    rcases hze with rfl | rfl
    · exact (hnotK _ hz).1 rfl
    · exact hbK hz


/-! ## closed components -/

lemma claim_closed {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) (S : Finset V)
    (hS : S ⊆ supp E) (hcl : ∀ x ∈ S, ∀ w, s(x, w) ∈ E → w ∈ S)
    {D : Finset (Finset (Sym2 V))} (hD : IsDecomp D (E.filter (fun e => ∃ x ∈ S, x ∈ e)))
    (hb : 2 * D.card + 1 ≤ S.card) : Claim E := by
  classical
  set F := E.filter (fun e => ∃ x ∈ S, x ∈ e) with hF
  have hFE : F ⊆ E := Finset.filter_subset _ _
  have hnvS : S.card ≤ nv E := Finset.card_le_card hS
  by_cases h0 : E \ F = ∅
  · have : E = F := le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp h0) hFE
    refine ⟨D, this ▸ hD, by omega⟩
  -- the rest
  have hfar : ∀ x t, s(x, t) ∈ E → t ∈ S → x ∈ S := by
    intro x t h ht; exact hcl t ht x (by rw [Sym2.eq_swap]; exact h)
  have hnS : ∀ x ∈ S, nbrs (E \ F) x = ∅ := by
    intro x hx; ext t
    simp only [mem_nbrs, Finset.mem_sdiff, hF, Finset.mem_filter, Finset.notMem_empty, iff_false,
      not_and]
    intro h h'; exact h' h ⟨x, hx, Sym2.mem_mk_left _ _⟩
  have hnO : ∀ x, x ∉ S → nbrs (E \ F) x = nbrs E x := by
    intro x hx; ext t
    simp only [mem_nbrs, Finset.mem_sdiff, hF, Finset.mem_filter, not_and]
    refine ⟨fun h => h.1, fun h => ⟨h, fun _ => ?_⟩⟩
    rintro ⟨z, hz, hze⟩
    rw [Sym2.mem_iff] at hze
    rcases hze with rfl | rfl
    · exact hx hz
    · exact hx (hfar x z h hz)
  have hG : Good (E \ F) := by
    refine ⟨fun e he => hE.1 e (Finset.mem_sdiff.mp he).1, fun x => ?_⟩
    by_cases hx : x ∈ S
    · rw [hnS x hx]; simp
    · rw [hnO x hx]; exact hE.2 x
  have hlt : (E \ F).card < E.card := by
    have : F.Nonempty := by
      obtain ⟨x, hx⟩ : S.Nonempty := by
        rw [← Finset.card_pos]; omega
      obtain ⟨t, ht⟩ := (mem_supp.mp (hS hx))
      exact ⟨s(x, t), Finset.mem_filter.mpr ⟨by simpa using ht, x, hx, Sym2.mem_mk_left _ _⟩⟩
    obtain ⟨e, he⟩ := this
    exact Finset.card_lt_card (Finset.sdiff_ssubset hFE ⟨e, he⟩)
  obtain ⟨D2, hD2, hb2⟩ := IH _ hlt hG (Finset.nonempty_iff_ne_empty.mpr h0)
  obtain ⟨hU, hc⟩ := decomp_union hD hD2 Finset.disjoint_sdiff
  rw [Finset.union_sdiff_of_subset hFE] at hU
  refine ⟨_, hU, ?_⟩
  have hs : supp (E \ F) ⊆ supp E \ S := by
    intro x hx
    rw [mem_supp] at hx
    rw [Finset.mem_sdiff, mem_supp]
    by_cases hxS : x ∈ S
    · rw [hnS x hxS] at hx; simp at hx
    · rw [hnO x hxS] at hx; exact ⟨hx, hxS⟩
  have h1 := Finset.card_le_card hs
  rw [Finset.card_sdiff_of_subset hS] at h1
  unfold nv at hb2 hnvS ⊢
  omega


lemma path3_isPath {p q r : V} (h1 : p ≠ q) (h2 : q ≠ r) (h3 : p ≠ r) :
    (SimpleGraph.Walk.cons (by simpa using h1 : (⊤ : SimpleGraph V).Adj p q)
      (SimpleGraph.Walk.cons (by simpa using h2 : (⊤ : SimpleGraph V).Adj q r)
        SimpleGraph.Walk.nil)).IsPath := by
  simp [SimpleGraph.Walk.cons_isPath_iff, h1, h2, h3]

lemma path4_isPath {p q r w : V} (h1 : p ≠ q) (h2 : q ≠ r) (h3 : r ≠ w) (h4 : p ≠ r) (h5 : p ≠ w)
    (h6 : q ≠ w) :
    (SimpleGraph.Walk.cons (by simpa using h1 : (⊤ : SimpleGraph V).Adj p q)
      (SimpleGraph.Walk.cons (by simpa using h2 : (⊤ : SimpleGraph V).Adj q r)
        (SimpleGraph.Walk.cons (by simpa using h3 : (⊤ : SimpleGraph V).Adj r w)
        SimpleGraph.Walk.nil))).IsPath := by
  simp [SimpleGraph.Walk.cons_isPath_iff, h1, h2, h3, h4, h5, h6]

/-- K5 component -/
lemma claim_K5 {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {u a b c d : V}
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hnu : nbrs E u = {a, b, c, d}) (hna : nbrs E a = {u, b, c, d}) (hnb : nbrs E b = {u, a, c, d})
    (hnc : nbrs E c = {u, a, b, d}) (hnd : nbrs E d = {u, a, b, c}) : Claim E := by
  classical
  have hm : ∀ x t, s(x, t) ∈ E ↔ t ∈ nbrs E x := fun x t => by simp
  set S : Finset V := {u, a, b, c, d} with hSdef
  have hcl : ∀ x ∈ S, ∀ w, s(x, w) ∈ E → w ∈ S := by
    intro x hx w hw
    rw [hm] at hw
    rw [hSdef] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [hnu] at hw; simp at hw; simp [hSdef]; tauto
    · rw [hna] at hw; simp at hw; simp [hSdef]; tauto
    · rw [hnb] at hw; simp at hw; simp [hSdef]; tauto
    · rw [hnc] at hw; simp at hw; simp [hSdef]; tauto
    · rw [hnd] at hw; simp at hw; simp [hSdef]; tauto
  have hS : S ⊆ supp E := by
    intro x hx
    rw [hSdef] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_supp]
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [hnu]; simp
    · rw [hna]; simp
    · rw [hnb]; simp
    · rw [hnc]; simp
    · rw [hnd]; simp
  have hP1 := path3_isPath hbc hcd hbd
  have hC1 := cyc_of_path _ hP1 (a := u) (b := a) (by simp [hub, huc, hud]) (by simp [hab, hac, had]) hua
  have hP2 := path3_isPath had.symm hac hcd.symm
  have hC2 := cyc_of_path _ hP2 (a := u) (b := b) (by simp [hua, huc, hud]) (by simp [hab.symm, hbc, hbd]) hub
  set C1 := insert s(u, a) (insert s(a, b) (insert s(d, u)
    (SimpleGraph.Walk.cons (by simpa using hbc : (⊤ : SimpleGraph V).Adj b c)
      (SimpleGraph.Walk.cons (by simpa using hcd : (⊤ : SimpleGraph V).Adj c d)
        SimpleGraph.Walk.nil)).edges.toFinset)) with hC1def
  set C2 := insert s(u, b) (insert s(b, d) (insert s(c, u)
    (SimpleGraph.Walk.cons (by simpa using had.symm : (⊤ : SimpleGraph V).Adj d a)
      (SimpleGraph.Walk.cons (by simpa using hac : (⊤ : SimpleGraph V).Adj a c)
        SimpleGraph.Walk.nil)).edges.toFinset)) with hC2def
  have hdisj : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [hC1def, hC2def, Finset.mem_insert, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Sym2.eq_iff] at h2 <;> grind
  obtain ⟨hD, hc⟩ := decomp_pair hC1 hC2 hdisj
  refine claim_closed IH hE S hS hcl (D := {C1, C2}) ?_ (by rw [hc]; simp [hSdef, hua, hub, huc,
    hud, hab, hac, had, hbc, hbd, hcd])
  convert hD using 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_union, hC1def, hC2def, Finset.mem_insert,
    SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.toFinset_cons,
    List.toFinset_nil, Finset.mem_singleton, Finset.notMem_empty, or_false]
  constructor
  · rintro ⟨he, x, hx, hxe⟩
    obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    rw [hm] at he
    rw [hSdef] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [hnu] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hna] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnb] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnc] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnd] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
  · intro h
    have hmem : e ∈ E := by
      rcases h with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
      all_goals first
        | (rw [hm, hnu]; simp) | (rw [hm, hna]; simp) | (rw [hm, hnb]; simp)
        | (rw [hm, hnc]; simp) | (rw [hm, hnd]; simp)
    refine ⟨hmem, ?_⟩
    rcases h with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
    all_goals first
      | exact ⟨_, by simp [hSdef], Sym2.mem_mk_left _ _⟩


/-- octahedron component -/
lemma claim_OCT {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {u a b c d w : V}
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (huw : u ≠ w) (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (haw : a ≠ w) (hbc : b ≠ c) (hbd : b ≠ d) (hbw : b ≠ w)
    (hcd : c ≠ d) (hcw : c ≠ w) (hdw : d ≠ w)
    (hnu : nbrs E u = {a, b, c, d}) (hna : nbrs E a = {u, b, d, w}) (hnb : nbrs E b = {u, a, c, w})
    (hnc : nbrs E c = {u, b, d, w}) (hnd : nbrs E d = {u, a, c, w})
    (hnw : nbrs E w = {a, b, c, d}) : Claim E := by
  classical
  have hm : ∀ x t, s(x, t) ∈ E ↔ t ∈ nbrs E x := fun x t => by simp
  set S : Finset V := {u, a, b, c, d, w} with hSdef
  have hcl : ∀ x ∈ S, ∀ y, s(x, y) ∈ E → y ∈ S := by
    intro x hx y hy
    rw [hm] at hy
    rw [hSdef] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hnu] at hy; simp at hy; simp [hSdef]; tauto
    · rw [hna] at hy; simp at hy; simp [hSdef]; tauto
    · rw [hnb] at hy; simp at hy; simp [hSdef]; tauto
    · rw [hnc] at hy; simp at hy; simp [hSdef]; tauto
    · rw [hnd] at hy; simp at hy; simp [hSdef]; tauto
    · rw [hnw] at hy; simp at hy; simp [hSdef]; tauto
  have hS : S ⊆ supp E := by
    intro x hx
    rw [hSdef] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_supp]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hnu]; simp
    · rw [hna]; simp
    · rw [hnb]; simp
    · rw [hnc]; simp
    · rw [hnd]; simp
    · rw [hnw]; simp
  have hP1 := path4_isPath hbc hcw hdw.symm hbw hbd hcd
  have hC1 := cyc_of_path _ hP1 (a := u) (b := a) (by simp [hub, huc, hud, huw])
    (by simp [hab, hac, had, haw]) hua
  have hP2 := path4_isPath haw.symm had hcd.symm hdw.symm hcw.symm hac
  have hC2 := cyc_of_path _ hP2 (a := u) (b := b) (by simp [hua, huc, hud, huw])
    (by simp [hab.symm, hbc, hbd, hbw]) hub
  set C1 := insert s(u, a) (insert s(a, b) (insert s(d, u)
    (SimpleGraph.Walk.cons (by simpa using hbc : (⊤ : SimpleGraph V).Adj b c)
      (SimpleGraph.Walk.cons (by simpa using hcw : (⊤ : SimpleGraph V).Adj c w)
        (SimpleGraph.Walk.cons (by simpa using hdw.symm : (⊤ : SimpleGraph V).Adj w d)
        SimpleGraph.Walk.nil))).edges.toFinset)) with hC1def
  set C2 := insert s(u, b) (insert s(b, w) (insert s(c, u)
    (SimpleGraph.Walk.cons (by simpa using haw.symm : (⊤ : SimpleGraph V).Adj w a)
      (SimpleGraph.Walk.cons (by simpa using had : (⊤ : SimpleGraph V).Adj a d)
        (SimpleGraph.Walk.cons (by simpa using hcd.symm : (⊤ : SimpleGraph V).Adj d c)
        SimpleGraph.Walk.nil))).edges.toFinset)) with hC2def
  have hdisj : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [hC1def, hC2def, Finset.mem_insert, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Sym2.eq_iff] at h2 <;> grind
  obtain ⟨hD, hc⟩ := decomp_pair hC1 hC2 hdisj
  refine claim_closed IH hE S hS hcl (D := {C1, C2}) ?_ (by rw [hc]; simp [hSdef, hua, hub, huc,
    hud, huw, hab, hac, had, haw, hbc, hbd, hbw, hcd, hcw, hdw])
  convert hD using 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_union, hC1def, hC2def, Finset.mem_insert,
    SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.toFinset_cons,
    List.toFinset_nil, Finset.mem_singleton, Finset.notMem_empty, or_false]
  constructor
  · rintro ⟨he, x, hx, hxe⟩
    obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    rw [hm] at he
    rw [hSdef] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hnu] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hna] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnb] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnc] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnd] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnw] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
  · intro h
    have hmem : e ∈ E := by
      rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals first
        | (rw [hm, hnu]; simp) | (rw [hm, hna]; simp) | (rw [hm, hnb]; simp)
        | (rw [hm, hnc]; simp) | (rw [hm, hnd]; simp) | (rw [hm, hnw]; simp)
    refine ⟨hmem, ?_⟩
    rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals first
      | exact ⟨_, by simp [hSdef], Sym2.mem_mk_left _ _⟩


lemma nbrs_eq_four {E : Finset (Sym2 V)} (hE : Good E) {x p q r t : V}
    (hp : s(x, p) ∈ E) (hq : s(x, q) ∈ E) (hr : s(x, r) ∈ E) (ht : s(x, t) ∈ E)
    (hpq : p ≠ q) (hpr : p ≠ r) (hpt : p ≠ t) (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t) :
    nbrs E x = {p, q, r, t} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simpa
  · have : ({p, q, r, t} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hpq, hpr, hpt]),
        Finset.card_insert_of_notMem (by simp [hqr, hqt]), Finset.card_pair hrt]
    rw [this]
    rcases hE.2 x with h | h | h <;> omega

lemma claim_K4 {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {u a b c d : V}
    (hu : nbrs E u = {a, b, c, d})
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hbc' : b ≠ c) (hbd' : b ≠ d) (hcd' : c ≠ d)
    (hab : s(a, b) ∈ E) (hac : s(a, c) ∈ E) (had : s(a, d) ∈ E) (hbc : s(b, c) ∈ E)
    (hbd : s(b, d) ∈ E) (hcd : s(c, d) ∈ E) : Claim E := by
  have huu := not_mem_nbrs_self hE u
  rw [hu] at huu
  have hua : u ≠ a := fun h => huu (by simp [h])
  have hub : u ≠ b := fun h => huu (by simp [h])
  have huc : u ≠ c := fun h => huu (by simp [h])
  have hud : u ≠ d := fun h => huu (by simp [h])
  have hmu : ∀ t, s(u, t) ∈ E ↔ t = a ∨ t = b ∨ t = c ∨ t = d := by
    intro t; rw [← mem_nbrs, hu]; simp
  have hau : s(a, u) ∈ E := by rw [Sym2.eq_swap, hmu]; simp
  have hbu : s(b, u) ∈ E := by rw [Sym2.eq_swap, hmu]; simp
  have hcu : s(c, u) ∈ E := by rw [Sym2.eq_swap, hmu]; simp
  have hdu : s(d, u) ∈ E := by rw [Sym2.eq_swap, hmu]; simp
  have sw : ∀ x y, s(x, y) ∈ E → s(y, x) ∈ E := fun x y h => by rw [Sym2.eq_swap]; exact h
  exact claim_K5 IH hE hua hub huc hud hab' hac' had' hbc' hbd' hcd' hu
    (nbrs_eq_four hE hau hab hac had hub huc hud hbc' hbd' hcd')
    (nbrs_eq_four hE hbu (sw _ _ hab) hbc hbd hua huc hud hac' had' hcd')
    (nbrs_eq_four hE hcu (sw _ _ hac) (sw _ _ hbc) hcd hua hub hud hab' had' hbd')
    (nbrs_eq_four hE hdu (sw _ _ had) (sw _ _ hbd) (sw _ _ hcd) hua hub huc hab' hac' hbc')

lemma claim_C4 {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E)
    (hno2 : ∀ w, (nbrs E w).card ≠ 2) {u a b c d : V} (hu : nbrs E u = {a, b, c, d})
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hbc' : b ≠ c) (hbd' : b ≠ d) (hcd' : c ≠ d)
    (hab : s(a, b) ∈ E) (hbc : s(b, c) ∈ E) (hcd : s(c, d) ∈ E) (hda : s(d, a) ∈ E)
    (hac : s(a, c) ∉ E) (hbd : s(b, d) ∉ E) : Claim E := by
  have sw : ∀ x y, s(x, y) ∈ E → s(y, x) ∈ E := fun x y h => by rw [Sym2.eq_swap]; exact h
  have huu := not_mem_nbrs_self hE u
  rw [hu] at huu
  have hua : u ≠ a := fun h => huu (by simp [h])
  have hub : u ≠ b := fun h => huu (by simp [h])
  have huc : u ≠ c := fun h => huu (by simp [h])
  have hud : u ≠ d := fun h => huu (by simp [h])
  have hmu : ∀ t, s(u, t) ∈ E ↔ t = a ∨ t = b ∨ t = c ∨ t = d := by
    intro t; rw [← mem_nbrs, hu]; simp
  have hua' : s(u, a) ∈ E := by rw [hmu]; simp
  have hub' : s(u, b) ∈ E := by rw [hmu]; simp
  have huc' : s(u, c) ∈ E := by rw [hmu]; simp
  have hud' : s(u, d) ∈ E := by rw [hmu]; simp
  -- the fourth neighbour w of a
  have ha4 := deg_four hE hno2 (sw _ _ hua')
  obtain ⟨x3, x4, h34, h3u, h3b, h4u, h4b, hna0⟩ := nbrs_four (sw _ _ hua') hab hub ha4
  have hdm : d ∈ nbrs E a := by simpa using sw _ _ hda
  rw [hna0] at hdm; simp only [Finset.mem_insert, Finset.mem_singleton] at hdm
  obtain ⟨w, hna, hwu, hwb, hwd⟩ : ∃ w, nbrs E a = {u, b, d, w} ∧ w ≠ u ∧ w ≠ b ∧ w ≠ d := by
    rcases hdm with h | h | h | h
    · exact absurd h hud.symm
    · exact absurd h hbd'.symm
    · subst h; exact ⟨x4, by rw [hna0], h4u, h4b, h34.symm⟩
    · subst h; refine ⟨x3, by rw [hna0, Finset.pair_comm], h3u, h3b, h34⟩
  have hma : ∀ t, s(a, t) ∈ E ↔ t = u ∨ t = b ∨ t = d ∨ t = w := by
    intro t; rw [← mem_nbrs, hna]; simp
  have haw : s(a, w) ∈ E := by rw [hma]; simp
  have haa := not_mem_nbrs_self hE a
  rw [hna] at haa
  have hwa : w ≠ a := fun h => haa (by simp [h])
  have hwc : w ≠ c := fun h => hac (by rw [hma]; simp [h])
  by_cases hdw : s(d, w) ∉ E
  · exact claim_R2 IH hE hna hub hud (Ne.symm hwu) hbd' (Ne.symm hwb) (Ne.symm hwd) hub' hdw
  push Not at hdw
  by_cases hbw : s(b, w) ∉ E
  · have e0 : nbrs E a = {u, d, b, w} := by rw [hna, Finset.insert_comm b d]
    exact claim_R2 IH hE e0 hud hub (Ne.symm hwu) hbd'.symm (Ne.symm hwd) (Ne.symm hwb) hud' hbw
  push Not at hbw
  have hnb := nbrs_eq_four hE (sw _ _ hub') (sw _ _ hab) hbc hbw hua huc (Ne.symm hwu) hac'
    (Ne.symm hwa) (Ne.symm hwc)
  have hnd := nbrs_eq_four hE (sw _ _ hud') hda (sw _ _ hcd) hdw hua huc (Ne.symm hwu) hac'
    (Ne.symm hwa) (Ne.symm hwc)
  -- the fourth neighbour z of w
  have hw4 := deg_four hE hno2 (sw _ _ haw)
  obtain ⟨y3, y4, h34', h3a, h3b', h4a, h4b', hnw0⟩ := nbrs_four (sw _ _ haw) (sw _ _ hbw) hab' hw4
  have hdm' : d ∈ nbrs E w := by simpa using sw _ _ hdw
  rw [hnw0] at hdm'; simp only [Finset.mem_insert, Finset.mem_singleton] at hdm'
  obtain ⟨z, hnw, hza, hzb, hzd⟩ : ∃ z, nbrs E w = {a, b, d, z} ∧ z ≠ a ∧ z ≠ b ∧ z ≠ d := by
    rcases hdm' with h | h | h | h
    · exact absurd h had'.symm
    · exact absurd h hbd'.symm
    · subst h; exact ⟨y4, by rw [hnw0], h4a, h4b', h34'.symm⟩
    · subst h; refine ⟨y3, by rw [hnw0, Finset.pair_comm], h3a, h3b', h34'⟩
  by_cases hdz : s(d, z) ∉ E
  · exact claim_R2 IH hE hnw hab' had' (Ne.symm hza) hbd' (Ne.symm hzb) (Ne.symm hzd) hab hdz
  push Not at hdz
  have hz : z = c := by
    have : z ∈ nbrs E d := by simpa using hdz
    rw [hnd] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h | h
    · exfalso
      have : w ∈ nbrs E u := by
        rw [mem_nbrs, Sym2.eq_swap, ← mem_nbrs, hnw, h]; simp
      rw [hu] at this; simp at this
      rcases this with h' | h' | h' | h'
      · exact hwa h'
      · exact hwb h'
      · exact hwc h'
      · exact hwd h'
    · exact absurd h hza
    · exact h
    · exfalso
      have := not_mem_nbrs_self hE w
      rw [hnw, h] at this; simp at this
  subst hz
  have hwz : s(w, z) ∈ E := by rw [← mem_nbrs, hnw]; simp
  have hnc := nbrs_eq_four hE (sw _ _ huc') (sw _ _ hbc) hcd (sw _ _ hwz) hub hud hwu.symm hbd'
    hwb.symm hwd.symm
  exact claim_OCT IH hE hua hub huc hud hwu.symm hab' hac' had' hwa.symm hbc' hbd' hwb.symm hcd'
    hwc.symm hwd.symm hu hna hnb hnc hnd (by rw [hnw, Finset.pair_comm])


/-! ## dispatch and induction -/

lemma claim_reg {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E)
    (hno2 : ∀ w, (nbrs E w).card ≠ 2) {u a b c d : V} (hu : nbrs E u = {a, b, c, d})
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hbc' : b ≠ c) (hbd' : b ≠ d) (hcd' : c ≠ d) :
    Claim E := by
  have e_acbd : nbrs E u = {a, c, b, d} := by rw [hu, Finset.insert_comm b c]
  have e_adbc : nbrs E u = {a, d, b, c} := by
    rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
  have e_cdab : nbrs E u = {c, d, a, b} := by
    rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
  have e_bdac : nbrs E u = {b, d, a, c} := by
    rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
  have e_bcad : nbrs E u = {b, c, a, d} := by
    rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
  have e_abdc : nbrs E u = {a, b, d, c} := by rw [hu, Finset.pair_comm]
  have e_acdb : nbrs E u = {a, c, d, b} := by
    rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
  have sw : ∀ x y, s(x, y) ∈ E → s(y, x) ∈ E := fun x y h => by rw [Sym2.eq_swap]; exact h
  have swn : ∀ x y, s(x, y) ∉ E → s(y, x) ∉ E := fun x y h => by rw [Sym2.eq_swap]; exact h
  -- pairing ab | cd
  by_cases h1 : s(a, b) ∈ E ∧ s(c, d) ∉ E
  · exact claim_R2 IH hE hu hab' hac' had' hbc' hbd' hcd' h1.1 h1.2
  by_cases h1' : s(c, d) ∈ E ∧ s(a, b) ∉ E
  · exact claim_R2 IH hE e_cdab hcd' hac'.symm hbc'.symm had'.symm hbd'.symm hab' h1'.1 h1'.2
  -- pairing ac | bd
  by_cases h2 : s(a, c) ∈ E ∧ s(b, d) ∉ E
  · exact claim_R2 IH hE e_acbd hac' hab' had' hbc'.symm hcd' hbd' h2.1 h2.2
  by_cases h2' : s(b, d) ∈ E ∧ s(a, c) ∉ E
  · exact claim_R2 IH hE e_bdac hbd' hab'.symm hbc' had'.symm hcd'.symm hac' h2'.1 h2'.2
  -- pairing ad | bc
  by_cases h3 : s(a, d) ∈ E ∧ s(b, c) ∉ E
  · exact claim_R2 IH hE e_adbc had' hab' hac' hbd'.symm hcd'.symm hbc' h3.1 h3.2
  by_cases h3' : s(b, c) ∈ E ∧ s(a, d) ∉ E
  · exact claim_R2 IH hE e_bcad hbc' hab'.symm hbd' hac'.symm hcd' had' h3'.1 h3'.2
  have q1 : s(a, b) ∈ E ↔ s(c, d) ∈ E := by clear * - h1 h1'; tauto
  have q2 : s(a, c) ∈ E ↔ s(b, d) ∈ E := by clear * - h2 h2'; tauto
  have q3 : s(a, d) ∈ E ↔ s(b, c) ∈ E := by clear * - h3 h3'; tauto
  by_cases hab : s(a, b) ∈ E <;> by_cases hac : s(a, c) ∈ E <;> by_cases had : s(a, d) ∈ E
  · exact claim_K4 IH hE hu hab' hac' had' hbc' hbd' hcd' hab hac had (q3.mp had) (q2.mp hac)
      (q1.mp hab)
  · -- ab, cd, ac, bd edges; ad, bc not: C4 a-b-d-c
    exact claim_C4 IH hE hno2 e_abdc hab' had' hac' hbd' hbc' hcd'.symm hab (q2.mp hac)
      (sw _ _ (q1.mp hab)) (sw _ _ hac) had (fun h => had (q3.mpr h))
  · -- ab, cd, ad, bc edges; ac, bd not: C4 a-b-c-d
    exact claim_C4 IH hE hno2 hu hab' hac' had' hbc' hbd' hcd' hab (q3.mp had) (q1.mp hab)
      (sw _ _ had) hac (fun h => hac (q2.mpr h))
  · -- PM ab | cd
    exact claim_PM IH hE hno2 hu hab' hac' had' hbc' hbd' hcd' hab (q1.mp hab) hac had
      (fun h => had (q3.mpr h)) (fun h => hac (q2.mpr h))
  · -- ac, bd, ad, bc edges; ab, cd not: C4 a-c-b-d
    exact claim_C4 IH hE hno2 e_acbd hac' hab' had' hbc'.symm hcd' hbd' hac (sw _ _ (q3.mp had))
      (q2.mp hac) (sw _ _ had) hab (fun h => hab (q1.mpr h))
  · -- PM ac | bd
    exact claim_PM IH hE hno2 e_acbd hac' hab' had' hbc'.symm hcd' hbd' hac (q2.mp hac) hab had
      (fun h => had (q3.mpr (sw _ _ h))) (fun h => hab (q1.mpr h))
  · -- PM ad | bc
    exact claim_PM IH hE hno2 e_adbc had' hab' hac' hbd'.symm hcd'.symm hbc' had
      (q3.mp had) hab hac (fun h => hac (q2.mpr (sw _ _ h)))
      (fun h => hab (q1.mpr (sw _ _ h)))
  · exact claim_EMPTY IH hE hno2 hu hab' hac' had' hbc' hbd' hcd' hab (fun h => hab (q1.mpr h))
      hac had (fun h => had (q3.mpr h)) (fun h => hac (q2.mpr h))

lemma claim_step {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) (hne : E.Nonempty) :
    Claim E := by
  by_cases h2 : ∃ v, (nbrs E v).card = 2
  · obtain ⟨v, hv⟩ := h2
    obtain ⟨x, y, hxy, hxy'⟩ := Finset.card_eq_two.mp hv
    exact claim_deg2 IH hE hxy' hxy
  push Not at h2
  obtain ⟨e, he⟩ := hne
  obtain ⟨p, q⟩ := e
  have hpq : s(p, q) ∈ E := he
  have h4 := deg_four hE h2 hpq
  have hpm : q ∈ nbrs E p := by simpa using hpq
  have h3 : ((nbrs E p).erase q).card = 3 := by rw [Finset.card_erase_of_mem hpm, h4]
  obtain ⟨b, c, d, hbc, hbd, hcd, heq⟩ := Finset.card_eq_three.mp h3
  have hnp : nbrs E p = {q, b, c, d} := by rw [← heq, Finset.insert_erase hpm]
  have hb : b ∈ (nbrs E p).erase q := by rw [heq]; simp
  have hc : c ∈ (nbrs E p).erase q := by rw [heq]; simp
  have hd : d ∈ (nbrs E p).erase q := by rw [heq]; simp
  simp only [Finset.mem_erase] at hb hc hd
  exact claim_reg IH hE h2 hnp (Ne.symm hb.1) (Ne.symm hc.1) (Ne.symm hd.1) hbc hbd hcd

theorem claim_all : ∀ (n : ℕ) (E : Finset (Sym2 V)), E.card = n → Good E → E.Nonempty →
    Claim E := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hn hE hne
    refine claim_step ?_ hE hne
    intro E' hlt hG' hne'
    exact ih _ (hn ▸ hlt) E' rfl hG' hne'

end HajosJ

theorem OMA.solution : OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1.H1 := by
  intro V _ _ G _ _ heven h1 h4
  set E := G.edgeFinset with hEdef
  have hnb : ∀ v, HajosJ.nbrs E v = G.neighborFinset v := by
    intro v; ext t; simp [HajosJ.mem_nbrs, hEdef]
  have hG : HajosJ.Good E := by
    refine ⟨fun e he => ?_, fun v => ?_⟩
    · rw [hEdef, SimpleGraph.mem_edgeFinset] at he
      exact G.not_isDiag_of_mem_edgeSet he
    · rw [hnb, SimpleGraph.card_neighborFinset_eq_degree]
      have hle : G.degree v ≤ 4 := (G.degree_le_maxDegree v).trans h4
      obtain ⟨k, hk⟩ := heven v
      omega
  have hne : E.Nonempty := by
    have : Nonempty V := by
      by_contra hV
      rw [not_nonempty_iff] at hV
      have : G.maxDegree = 0 := by
        rw [SimpleGraph.maxDegree]
        simp
      omega
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have : 0 < G.degree v := by omega
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp this
    exact ⟨s(v, w), by rw [hEdef, SimpleGraph.mem_edgeFinset]; exact hw⟩
  obtain ⟨D, hD, hb⟩ := HajosJ.claim_all _ E rfl hG hne
  refine ⟨D, ?_, ?_, hD.2.2, ?_⟩
  · intro S hS
    obtain ⟨v, c, hc, hcS⟩ := hD.1 S hS
    have hsub : ∀ e ∈ c.edges, e ∈ G.edgeSet := by
      intro e he
      have : e ∈ S := by rw [← hcS]; simpa using he
      have := HajosJ.decomp_subset hD hS this
      rw [hEdef, SimpleGraph.mem_edgeFinset] at this
      exact this
    refine ⟨v, c.transfer G hsub, hc.transfer hsub, ?_⟩
    rw [SimpleGraph.Walk.edges_transfer]; exact hcS
  · intro S hS T hT hST
    exact hD.2.1 S hS T hT hST
  · have : HajosJ.nv E ≤ Fintype.card V := Finset.card_le_univ _
    omega
