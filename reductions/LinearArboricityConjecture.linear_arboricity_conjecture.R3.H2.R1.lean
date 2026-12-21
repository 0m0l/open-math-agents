import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3

/-!
# Removing light edges and bridges in the linear arboricity conjecture

Work with a fixed palette while deleting edges. A light edge leaves fewer than two
incidences per color on average across its two ends. At a bridge, the two components
can independently permute their palettes. Thus only cyclic graphs with no bridge,
large degree sum on every edge, and decompositions on every proper subgraph remain.
-/

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1

open SimpleGraph LinearArboricityConjecture

/-- Extend a decomposition across an edge of endpoint degree sum at most `2k + 1`. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (u v : V), G.Adj u v →
    (G.neighborSet u).ncard + (G.neighborSet v).ncard ≤ 2 * k + 1 →
    HasLinearForestDecomposition (G.deleteEdges {s(u, v)}) k → HasLinearForestDecomposition G k

/-- Glue across a bridge, allowing separate choices of color at its two endpoints. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (u v : V), G.Adj u v →
    G.IsBridge s(u, v) → (G.neighborSet u).ncard ≤ 2 * k →
    (G.neighborSet v).ncard ≤ 2 * k →
    HasLinearForestDecomposition (G.deleteEdges {s(u, v)}) k → HasLinearForestDecomposition G k

/-- Every edge is heavy and lies on a cycle. Every proper spanning subgraph already
admits the required decomposition. Isolated vertices are harmless. -/
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ),
    ¬ G.IsAcyclic → (∀ x, (G.neighborSet x).ncard < 2 * k) →
    (∀ u v, G.Adj u v → 2 * k + 2 ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard) →
    (∀ u v, G.Adj u v → ¬ G.IsBridge s(u, v)) →
    (∀ F : SimpleGraph V, F < G → HasLinearForestDecomposition F k) →
    HasLinearForestDecomposition G k

section Extension

variable {V : Type} [Fintype V] {k : ℕ} {G : SimpleGraph V} {u v : V}

/-- Counting a partition of the incident edges at a vertex. -/
theorem sum_at (D : Fin k → SimpleGraph V) (sub : ∀ i, D i ≤ G)
    (cover : ∀ a b, G.Adj a b ↔ ∃! i, (D i).Adj a b) (x : V) :
    ∑ i, ((D i).neighborSet x).ncard = (G.neighborSet x).ncard := by
  classical
  have parts : G.neighborSet x = ⋃ i, (D i).neighborSet x := by
    ext y
    simp only [Set.mem_iUnion, mem_neighborSet]
    exact ⟨fun h => ((cover x y).mp h).exists, fun ⟨i, h⟩ => sub i h⟩
  have apart : Pairwise (fun i j => Disjoint ((D i).neighborSet x) ((D j).neighborSet x)) := by
    intro i j ne
    refine Set.disjoint_left.mpr fun y hi hj => ne ?_
    exact ((cover x y).mp (sub i hi)).unique hi hj
  rw [parts, Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) apart]
  rw [finsum_eq_sum_of_fintype]

theorem scarce (a : Fin k → ℕ) (total : ∑ i, a i < 2 * k) : ∃ i, a i ≤ 1 := by
  by_contra! full
  have h : ∑ _ : Fin k, 2 ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => full i
  simpa [Nat.mul_comm] using h.trans_lt total

private theorem deleted_endpoint (adj : G.Adj u v) :
    ((G.deleteEdges {s(u, v)}).neighborSet u).ncard + 1 = (G.neighborSet u).ncard := by
  have eq : (G.deleteEdges {s(u, v)}).neighborSet u = G.neighborSet u \ {v} := by
    ext w
    simp [mem_neighborSet, adj.ne]
  rw [eq, Set.ncard_sdiff_singleton_of_mem (show v ∈ G.neighborSet u from adj)]
  have pos := Set.ncard_pos (s := G.neighborSet u) |>.mpr ⟨v, adj⟩
  omega

theorem deleted_endpoints (adj : G.Adj u v) :
    let F := G.deleteEdges {s(u, v)}
    (F.neighborSet u).ncard + 1 = (G.neighborSet u).ncard ∧
      (F.neighborSet v).ncard + 1 = (G.neighborSet v).ncard := by
  exact ⟨deleted_endpoint adj, by
    rw [show s(u, v) = s(v, u) from Sym2.eq_swap]
    exact deleted_endpoint adj.symm⟩

omit [Fintype V] in
theorem restore (adj : G.Adj u v) : G.deleteEdges {s(u, v)} ⊔ edge u v = G := by
  apply edgeSet_injective
  rw [edgeSet_sup, edgeSet_deleteEdges, edgeSet_edge_of_ne adj.ne]
  exact Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr adj)

omit [Fintype V] in
theorem linear_insert {F : SimpleGraph V} (forest : IsLinearForest F) (ne : u ≠ v)
    (apart : ¬ F.Reachable u v) (du : (F.neighborSet u).ncard ≤ 1)
    (dv : (F.neighborSet v).ncard ≤ 1) : IsLinearForest (F ⊔ edge u v) := by
  refine ⟨forest.1.sup_edge_of_not_reachable apart, fun x => ?_⟩
  have at_end (a b : V) (hab : a ≠ b) (small : (F.neighborSet a).ncard ≤ 1) :
      ((F ⊔ edge a b).neighborSet a).ncard ≤ 2 := by
    have eq : (F ⊔ edge a b).neighborSet a = insert b (F.neighborSet a) := by
      ext w
      simp only [mem_neighborSet, sup_adj, edge_adj, Set.mem_insert_iff]
      grind
    rw [eq]
    exact (Set.ncard_insert_le _ _).trans (by omega)
  by_cases xu : x = u
  · exact xu ▸ at_end u v ne du
  by_cases xv : x = v
  · rw [xv, edge_comm u v]
    exact at_end v u ne.symm dv
  have eq : (F ⊔ edge u v).neighborSet x = F.neighborSet x := by
    ext w
    simp [mem_neighborSet, edge_adj, xu, xv]
  rw [eq]
  exact forest.2 x

omit [Fintype V] in
/-- Put a new edge in one specified available color while preserving every old edge color. -/
theorem insert_color (D : Fin k → SimpleGraph V) (good : ∀ i, IsLinearForest (D i) ∧ D i ≤ G)
    (cover : ∀ a b, G.Adj a b ↔ ∃! i, (D i).Adj a b) (i : Fin k) (ne : u ≠ v)
    (missing : ¬ G.Adj u v) (apart : ¬ (D i).Reachable u v)
    (du : ((D i).neighborSet u).ncard ≤ 1) (dv : ((D i).neighborSet v).ncard ≤ 1) :
    HasLinearForestDecomposition (G ⊔ edge u v) k := by
  classical
  let D' (j : Fin k) := if j = i then D j ⊔ edge u v else D j
  have spec (j : Fin k) (a b : V) :
      (D' j).Adj a b ↔ (D j).Adj a b ∨ j = i ∧ (edge u v).Adj a b := by
    by_cases h : j = i <;> simp [D', h]
  refine ⟨D', ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      simpa [D'] using And.intro (linear_insert (good i).1 ne apart du dv)
        (sup_le_sup_right (good i).2 (edge u v))
    · simpa [D', h] using And.intro (good j).1 ((good j).2.trans (le_sup_left : G ≤ G ⊔ edge u v))
  · intro a b
    by_cases newEdge : (edge u v).Adj a b
    · have oldAbsent : ¬ G.Adj a b := by
        rcases (edge_adj ..).mp newEdge with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        · exact missing
        · exact fun h => missing h.symm
      exact iff_of_true (Or.inr newEdge) ⟨i, (spec i a b).mpr (Or.inr ⟨rfl, newEdge⟩),
        fun j hj => ((spec j a b).mp hj).elim (fun h => (oldAbsent ((good j).2 h)).elim) And.left⟩
    · simpa only [sup_adj, spec, newEdge, and_false, or_false] using cover a b

end Extension

theorem empty_decomposition {V : Type} (k : ℕ) :
    HasLinearForestDecomposition (⊥ : SimpleGraph V) k :=
  ⟨fun _ => ⊥, fun _ => ⟨isLinearForest_bot, le_rfl⟩,
    fun _ _ => iff_of_false id (fun ⟨_, h, _⟩ => h)⟩

theorem delete_lt {V : Type} {G : SimpleGraph V} {u v : V} (adj : G.Adj u v) :
    G.deleteEdges {s(u, v)} < G :=
  (deleteEdges_le _).lt_of_ne fun eq => by
    have h : (G.deleteEdges {s(u, v)}).Adj u v := by rw [eq]; exact adj
    simp at h

theorem decompose (light : H1) (bridge : H2) (core : H3) {V : Type} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (bound : ∀ x, (G.neighborSet x).ncard < 2 * k) :
    HasLinearForestDecomposition G k := by
  classical
  induction G using (measure (fun F : SimpleGraph V => F.edgeSet.ncard)).wf.induction with
  | h G ih =>
    have proper (F : SimpleGraph V) (hlt : F < G) : HasLinearForestDecomposition F k :=
      ih F (Set.ncard_lt_ncard (edgeSet_strict_mono hlt)) fun x =>
        (Set.ncard_le_ncard (fun _ h => hlt.le h : F.neighborSet x ⊆ G.neighborSet x)).trans_lt
          (bound x)
    by_cases low : ∃ u v, G.Adj u v ∧
        (G.neighborSet u).ncard + (G.neighborSet v).ncard ≤ 2 * k + 1
    · obtain ⟨u, v, adj, small⟩ := low
      exact light G k u v adj small (proper _ (delete_lt adj))
    by_cases cut : ∃ u v, G.Adj u v ∧ G.IsBridge s(u, v)
    · obtain ⟨u, v, adj, cut⟩ := cut
      exact bridge G k u v adj cut (bound u).le (bound v).le (proper _ (delete_lt adj))
    by_cases tree : G.IsAcyclic
    · have empty : G = ⊥ := by
        apply le_antisymm _ bot_le
        intro u v adj
        exact cut ⟨u, v, adj, isAcyclic_iff_forall_adj_isBridge.mp tree adj⟩
      exact empty ▸ empty_decomposition k
    · exact core G k tree bound
        (fun u v adj => by
          by_contra! h
          exact low ⟨u, v, adj, by omega⟩)
        (fun u v adj cutEdge => cut ⟨u, v, adj, cutEdge⟩) proper

theorem main : H1 → H2 → H3 → OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3.H2 := by
  intro light bridge core V _ G _ _
  apply Nat.sInf_le (s := {k | HasLinearForestDecomposition G k})
  apply decompose light bridge core
  intro x
  have h : (G.neighborSet x).ncard ≤ G.maxDegree := by
    rw [Set.ncard_eq_toFinset_card']
    exact G.degree_le_maxDegree x
  omega

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1
