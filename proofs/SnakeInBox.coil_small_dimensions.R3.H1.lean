import OMAReductions.R_SnakeInBox_coil_small_dimensions_R3

-- Step H1 of reductions/SnakeInBox.coil_small_dimensions.R3.lean (reduction PR #302147 by @bigdegenenergy).

/-! Proof of `H1` (own argument, proverW46): `LongestCoilInTheBox 3 = 6`.
* Lower bound: the walk `∅, {0}, {0,1}, {0,1,2}, {1,2}, {2}, ∅` is a cycle whose subgraph is
  induced (checked by `decide`).
* Upper bound: the cube is bipartite by the parity of `card`, so a closed walk has even length;
  a cycle has at most `8` vertices; a coil through all `8` vertices would be induced on the whole
  cube, so `∅` would have the three neighbours `{0}, {1}, {2}` in it, while a vertex of a cycle has
  exactly two (`Walk.IsCycle.ncard_neighborSet_toSubgraph_eq_two`). -/

namespace OMA.W46Coil

open SnakeInBox SimpleGraph symmDiff

theorem adj_iff (a b : Finset (Fin 3)) :
    (Hypercube 3).Adj a b ↔ a ≠ b ∧ ((a ∆ b).card = 1 ∨ (b ∆ a).card = 1) := by
  simp only [Hypercube, fromRel_adj]

theorem adj_parity (a b : Finset (Fin 3)) (h : (Hypercube 3).Adj a b) :
    (a.card + b.card) % 2 = 1 := by
  have key : ∀ a b : Finset (Fin 3), (a ∆ b).card = 1 → (a.card + b.card) % 2 = 1 := by
    decide +kernel
  rcases ((adj_iff a b).1 h).2 with h | h
  · exact key a b h
  · have := key b a h
    omega

theorem walk_parity {u v : Finset (Fin 3)} (p : (Hypercube 3).Walk u v) :
    (u.card + p.length) % 2 = v.card % 2 := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := adj_parity _ _ h
    simp only [Walk.length_cons]
    omega

theorem mkAdj (a b : Finset (Fin 3)) (h : a ≠ b ∧ ((a ∆ b).card = 1 ∨ (b ∆ a).card = 1)) :
    (Hypercube 3).Adj a b := (adj_iff a b).2 h

/-- The six-cycle `∅, {0}, {0,1}, {0,1,2}, {1,2}, {2}, ∅`. -/
def C6 : (Hypercube 3).Walk ∅ ∅ :=
  .cons (mkAdj ∅ {0} (by decide)) <|
  .cons (mkAdj {0} {0, 1} (by decide)) <|
  .cons (mkAdj {0, 1} {0, 1, 2} (by decide)) <|
  .cons (mkAdj {0, 1, 2} {1, 2} (by decide)) <|
  .cons (mkAdj {1, 2} {2} (by decide)) <|
  .cons (mkAdj {2} ∅ (by decide)) .nil

theorem C6_cycle : C6.IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨by decide +kernel, by simp [C6], by decide +kernel⟩

theorem C6_induced : C6.toSubgraph.IsInduced := by
  intro v hv w hw hadj
  rw [Walk.verts_toSubgraph, Set.mem_ofPred_eq] at hv hw
  rw [Walk.adj_toSubgraph_iff_mem_edges]
  rw [adj_iff] at hadj
  revert v w
  decide +kernel

theorem mem6 : 6 ∈ {k | ∃ S : (Hypercube 3).Subgraph, IsCoilInGraphOfLength (Hypercube 3) S k} :=
  ⟨C6.toSubgraph, C6_induced, ∅, C6, C6_cycle, rfl, rfl⟩

theorem coil_le (k : ℕ)
    (hk : k ∈ {k | ∃ S : (Hypercube 3).Subgraph, IsCoilInGraphOfLength (Hypercube 3) S k}) :
    k ≤ 6 := by
  obtain ⟨S, hInd, u, P, hC, rfl, rfl⟩ := hk
  have hev := walk_parity P
  have hnd : P.support.tail.Nodup := hC.support_nodup
  have htl : P.support.tail.length = P.length := by
    rw [List.length_tail, Walk.length_support]
    rfl
  have hcard : P.support.tail.toFinset.card = P.length := by
    rw [List.toFinset_card_of_nodup hnd, htl]
  have h8 : P.length ≤ 8 := by
    have := Finset.card_le_univ P.support.tail.toFinset
    rw [hcard] at this
    simpa [Fintype.card_finset] using this
  by_contra hgt
  have hL : P.length = 8 := by omega
  have huniv : P.support.tail.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hcard, hL]
    simp [Fintype.card_finset]
  have hsupp : ∀ w, w ∈ P.support := by
    intro w
    have : w ∈ P.support.tail.toFinset := by rw [huniv]; exact Finset.mem_univ w
    exact List.mem_of_mem_tail (List.mem_toFinset.1 this)
  have hall : ∀ w, w ∈ P.toSubgraph.verts := by
    intro w
    rw [Walk.verts_toSubgraph, Set.mem_ofPred_eq]
    exact hsupp w
  have h2 := hC.ncard_neighborSet_toSubgraph_eq_two (v := ∅) (hsupp ∅)
  have hsub : (({{0}, {1}, {2}} : Finset (Finset (Fin 3))) : Set (Finset (Fin 3))) ⊆
      P.toSubgraph.neighborSet ∅ := by
    intro w hw
    rw [Subgraph.mem_neighborSet]
    apply hInd (hall ∅) (hall w)
    rw [adj_iff]
    revert w
    decide +kernel
  have h3 := Set.ncard_le_ncard hsub (Walk.finite_neighborSet_toSubgraph P)
  rw [Set.ncard_coe_finset, h2] at h3
  exact absurd h3 (by decide)

end OMA.W46Coil

theorem OMA.solution : OMA.R_SnakeInBox_coil_small_dimensions_R3.H1 := by
  show SnakeInBox.LongestCoilInTheBox 3 = 6
  unfold SnakeInBox.LongestCoilInTheBox SnakeInBox.LongestCoilInGraph
  exact IsGreatest.csSup_eq ⟨OMA.W46Coil.mem6, fun k hk => OMA.W46Coil.coil_le k hk⟩
