import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R2

/-! A Hamiltonian decomposition gives a linear forest decomposition by selecting
one edge from each cycle for an extra forest. -/

open SimpleGraph LinearArboricityConjecture
open scoped BigOperators Classical

namespace OMA.HamiltonianLinearForests

open OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2 (ncard_eq_degree)

variable {W : Type} [Fintype W]

/-- In a spanning 2-regular graph, each vertex occurs twice as the first endpoint
of a dart and twice as the second endpoint. Thus the average endpoint degree sum
in a graph with fewer than half as many edges as vertices is less than two. -/
private theorem exists_light_edge (C F : SimpleGraph W)
    (regular : ∀ v, C.degree v = 2) (few : 2 * F.edgeFinset.card < Fintype.card W) :
    ∃ u v, C.Adj u v ∧ F.degree u + F.degree v < 2 := by
  classical
  let weight : W → ℕ := fun v => F.degree v
  have first : (∑ d : C.Dart, weight d.fst) = 2 * ∑ v : W, weight v := by
    rw [← Finset.sum_fiberwise' Finset.univ (fun d : C.Dart => d.fst) weight]
    simp only [Finset.sum_const, Nat.nsmul_eq_mul, C.dart_fst_fiber_card_eq_degree, regular,
      Finset.mul_sum]
  have second : (∑ d : C.Dart, weight d.snd) = ∑ d : C.Dart, weight d.fst := by
    let reverse : C.Dart ≃ C.Dart := ⟨Dart.symm, Dart.symm, Dart.symm_symm, Dart.symm_symm⟩
    exact Fintype.sum_equiv reverse _ _ (fun _ => rfl)
  have count : Fintype.card C.Dart = 2 * Fintype.card W := by
    rw [C.dart_card_eq_sum_degrees]
    simp [regular, Nat.mul_comm]
  by_contra! heavy
  have total : (∑ _d : C.Dart, (2 : ℕ)) ≤ ∑ d : C.Dart, (weight d.fst + weight d.snd) :=
    Finset.sum_le_sum (fun (d : C.Dart) _ => heavy d.fst d.snd d.adj)
  rw [Finset.sum_add_distrib, second, first] at total
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, count] at total
  dsimp only [weight] at total
  rw [F.sum_degrees_eq_twice_card_edges] at total
  omega

/-- An edge of endpoint degree sum less than two joins an isolated vertex to a
vertex of degree at most one. Its addition preserves linearity. -/
private theorem extend_forest (F : SimpleGraph W) (forest : IsLinearForest F) {u v : W}
    (distinct : u ≠ v) (light : F.degree u + F.degree v < 2) :
    IsLinearForest (F ⊔ edge u v) ∧ ¬F.Adj u v := by
  classical
  have unreachable : ¬F.Reachable u v := by
    by_cases isolated : F.degree u = 0
    · exact not_reachable_of_left_degree_zero distinct isolated
    · exact not_reachable_of_right_degree_zero distinct (by omega)
  refine ⟨⟨forest.1.sup_edge_of_not_reachable unreachable, ?_⟩,
    fun adjacent => unreachable adjacent.reachable⟩
  intro x
  rw [neighborSet_sup]
  have atMostOne : ((edge u v).neighborSet x).ncard ≤ 1 := by
    by_cases atU : x = u
    · subst x
      have neighbors : (edge u v).neighborSet u ⊆ {v} := by
        intro y adjacent
        exact ((edge_adj ..).mp adjacent).1.elim And.right (fun h => (distinct h.1).elim)
      simpa using Set.ncard_le_ncard neighbors (Set.finite_singleton v)
    · have neighbors : (edge u v).neighborSet x ⊆ {u} := by
        intro y adjacent
        exact ((edge_adj ..).mp adjacent).1.resolve_left (fun h => atU h.1) |>.2
      simpa using Set.ncard_le_ncard neighbors (Set.finite_singleton u)
  by_cases endpoint : x = u ∨ x = v
  · have small : (F.neighborSet x).ncard ≤ 1 := by
      rw [ncard_eq_degree]
      rcases endpoint with rfl | rfl <;> omega
    exact (Set.ncard_union_le _ _).trans (by omega)
  · have empty : (edge u v).neighborSet x = ∅ := by
      push Not at endpoint
      ext y
      simp [mem_neighborSet, edge_adj, endpoint.1, endpoint.2]
    simpa [empty] using forest.2 x

/-- Select an edge of each 2-regular graph while keeping the growing graph a
linear forest with one edge per processed graph. -/
private theorem select_edges (G : SimpleGraph W) (k : ℕ) (C : Fin k → SimpleGraph W)
    (regular : ∀ i v, (C i).degree v = 2) (within : ∀ i, C i ≤ G)
    (enough : 2 * k ≤ Fintype.card W) :
    ∃ F : SimpleGraph W, IsLinearForest F ∧ F ≤ G ∧ F.edgeFinset.card = k ∧
      ∀ i, ∃ u v, (C i).Adj u v ∧ F.Adj u v := by
  classical
  induction k with
  | zero =>
    refine ⟨⊥, isLinearForest_bot, bot_le, ?_, fun i => i.elim0⟩
    simp
  | succ k ih =>
    obtain ⟨F, forest, subgraph, count, covered⟩ := ih (fun i => C i.succ)
      (fun i => regular i.succ) (fun i => within i.succ) (by omega)
    obtain ⟨u, v, adjacent, light⟩ := exists_light_edge (C 0) F (regular 0) (by omega)
    obtain ⟨extended, fresh⟩ := extend_forest F forest adjacent.ne light
    refine ⟨F ⊔ edge u v, extended, sup_le subgraph ((edge_le_iff G).mpr (Or.inr (within 0 adjacent))),
      ?_, ?_⟩
    · convert (F.card_edgeFinset_sup_edge fresh adjacent.ne).trans
        (congrArg (· + 1) count) using 2
      ext e
      simp
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨u, v, adjacent, (sup_adj ..).mpr (Or.inr ((edge_adj ..).mpr
          ⟨Or.inl ⟨rfl, rfl⟩, adjacent.ne⟩))⟩
      · obtain ⟨a, b, onCycle, selected⟩ := covered j
        exact ⟨a, b, onCycle, (sup_adj ..).mpr (Or.inl selected)⟩

/-- A cycle in a subgraph of a connected 2-regular graph uses both neighbours
of each visited vertex. Connectivity then forces it to contain every edge. -/
private theorem acyclic_of_missing_edge {C H : SimpleGraph W} (within : H ≤ C)
    (connected : C.Connected) (regular : ∀ v, C.degree v = 2) {u v : W}
    (edgeInC : C.Adj u v) (missing : ¬H.Adj u v) : H.IsAcyclic := by
  classical
  intro start cycle isCycle
  have allNeighbors {a b : W} (visited : a ∈ cycle.support) (adjacent : C.Adj a b) :
      cycle.toSubgraph.Adj a b := by
    have subset : cycle.toSubgraph.neighborSet a ⊆ C.neighborSet a :=
      fun _ h => within (cycle.toSubgraph.adj_sub h)
    have same : cycle.toSubgraph.neighborSet a = C.neighborSet a :=
      Set.eq_of_subset_of_ncard_le subset (by
        rw [isCycle.ncard_neighborSet_toSubgraph_eq_two visited, ncard_eq_degree, regular])
        (Set.toFinite _)
    show b ∈ cycle.toSubgraph.neighborSet a
    rw [same]
    exact adjacent
  have stays {a b : W} (walk : C.Walk a b) : a ∈ cycle.support → b ∈ cycle.support := by
    induction walk with
    | nil => exact id
    | cons adjacent rest ih =>
      intro visited
      exact ih (cycle.mem_verts_toSubgraph.mp
        (cycle.toSubgraph.edge_vert (allNeighbors visited adjacent).symm))
  obtain ⟨walk⟩ := connected start u
  exact missing (cycle.toSubgraph.adj_sub (allNeighbors (stays walk cycle.start_mem_support) edgeInC))

end OMA.HamiltonianLinearForests

open OMA.HamiltonianLinearForests

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R2.H1 := by
  classical
  intro W _ G _ k size ⟨C, properties, partition⟩
  obtain ⟨F, forest, forestWithin, _, covered⟩ := select_edges G k C
    (fun i => (properties i).2.1) (fun i => (properties i).2.2) size.le
  let pieces : Fin (k + 1) → SimpleGraph W := Fin.cons F (fun i => C i \ F)
  refine ⟨pieces, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [pieces] using And.intro forest forestWithin
    · simp only [pieces, Fin.cons_succ]
      obtain ⟨u, v, edgeInC, inF⟩ := covered j
      have within : C j \ F ≤ C j := sdiff_le
      refine ⟨⟨acyclic_of_missing_edge within (properties j).1 (properties j).2.1 edgeInC
        (fun h => ((sdiff_adj ..).mp h).2 inF), ?_⟩, within.trans (properties j).2.2⟩
      intro x
      calc
        ((C j \ F).neighborSet x).ncard ≤ ((C j).neighborSet x).ncard :=
          Set.ncard_le_ncard (fun _ h => within h) (Set.toFinite _)
        _ = 2 := by
          rw [OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2.ncard_eq_degree]
          exact (properties j).2.1 x
  · intro u v
    constructor
    · intro adjacent
      by_cases inF : F.Adj u v
      · refine ⟨0, by simpa [pieces] using inF, ?_⟩
        intro i
        refine Fin.cases (fun _ => rfl) (fun j h => ?_) i
        have retained : (C j \ F).Adj u v := by simpa [pieces] using h
        exact (((sdiff_adj ..).mp retained).2 inF).elim
      · obtain ⟨j, onCycle, uniqueColor⟩ := (partition u v).mp adjacent
        refine ⟨j.succ, ?_, ?_⟩
        · simpa only [pieces, Fin.cons_succ, sdiff_adj] using And.intro onCycle inF
        · intro i
          refine Fin.cases (fun h => ?_) (fun l h => ?_) i
          · exact (inF (by simpa [pieces] using h)).elim
          · have retained : (C l \ F).Adj u v := by simpa [pieces] using h
            exact congrArg Fin.succ (uniqueColor l ((sdiff_adj ..).mp retained).1)
    · rintro ⟨i, inPiece, _⟩
      refine Fin.cases (fun h => forestWithin ?_) (fun j h => (properties j).2.2 ?_) i inPiece
      · simpa [pieces] using h
      · have retained : (C j \ F).Adj u v := by simpa [pieces] using h
        exact ((sdiff_adj ..).mp retained).1
