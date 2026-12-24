import FormalConjectures.Wikipedia.SnakeInTheBox

/-! # Small-dimensional snake-in-the-box reduction

Explicit walks and finite checks settle dimensions zero through three. The reduction leaves
only the five larger dimensions to be supplied.
-/

namespace OMA.R_SnakeInBox_snake_small_dimensions_R3

open SnakeInBox SimpleGraph symmDiff

-- Credit: @bigdegenenergy.
/-- The small cubes, including the three-dimensional cube. Lengths are measured in edges. -/
def H1 : Prop :=
  LongestSnakeInTheBox 0 = 0 ∧ LongestSnakeInTheBox 1 = 1 ∧
  LongestSnakeInTheBox 2 = 2 ∧ LongestSnakeInTheBox 3 = 4

/-- The remaining dimensions, with no assumptions on the smaller cubes. -/
def H2 : Prop :=
  LongestSnakeInTheBox 4 = 7 ∧ LongestSnakeInTheBox 5 = 13 ∧
  LongestSnakeInTheBox 6 = 26 ∧ LongestSnakeInTheBox 7 = 50 ∧
  LongestSnakeInTheBox 8 = 98

theorem main : H1 → H2 → type_of% @SnakeInBox.snake_small_dimensions := by
  rintro ⟨h0, h1, h2, h3⟩ ⟨h4, h5, h6, h7, h8⟩
  have hr : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
  change List.map LongestSnakeInTheBox (List.range 9) = [0, 1, 2, 4, 7, 13, 26, 50, 98]
  rw [hr]
  simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8]

private lemma cube_adj {n : ℕ} (a b : Finset (Fin n)) :
    (Hypercube n).Adj a b ↔ (a ∆ b).card = 1 := by
  rw [Hypercube, SimpleGraph.fromRel_adj, symmDiff_comm b a, or_self]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  simp at h

/-- Distinct positions in an induced path cannot be joined by a chord. -/
private lemma no_chord {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hi : p.toSubgraph.IsInduced)
    {i j : ℕ} (hij : i + 1 < j) (hj : j ≤ p.length) :
    ¬ G.Adj (p.getVert i) (p.getVert j) := by
  intro h
  have e := hi (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support i))
    (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support j)) h
  obtain ⟨k, hk, hkl⟩ := p.toSubgraph_adj_iff.mp e
  have inj {a b : ℕ} (ha : a ≤ p.length) (hb : b ≤ p.length)
      (hab : p.getVert a = p.getVert b) : a = b := hp.getVert_injOn ha hb hab
  rcases Sym2.eq_iff.mp hk with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have := inj (by omega) (by omega) ha
    have := inj (by omega) hj hb
    omega
  · have := inj (by omega) hj ha
    have := inj (by omega) (by omega) hb
    omega

-- Enumerate initial segments of four or six vertices, pruning by necessary path conditions.
private lemma no_four_vertices :
    ∀ a b : Finset (Fin 2), (a ∆ b).card = 1 →
    ∀ c, (b ∆ c).card = 1 → a ≠ c →
    ∀ d, (c ∆ d).card = 1 → b ≠ d → (a ∆ d).card = 1 := by
  -- A three-edge walk with no repeated vertices closes up to a square.
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 500000 in
private lemma no_six_vertices :
    ∀ a b : Finset (Fin 3), (a ∆ b).card = 1 →
    ∀ c, (b ∆ c).card = 1 → a ≠ c →
    ∀ d, (c ∆ d).card = 1 → b ≠ d → (a ∆ d).card ≠ 1 →
    ∀ e, (d ∆ e).card = 1 → c ≠ e → a ≠ e → (b ∆ e).card ≠ 1 →
    ∀ f, (e ∆ f).card = 1 → d ≠ f → b ≠ f →
      (a ∆ f).card ≠ 1 → (c ∆ f).card ≠ 1 → False := by
  decide

private lemma upper_two {u v : Finset (Fin 2)} {p : (Hypercube 2).Walk u v}
    (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) : p.length ≤ 2 := by
  by_contra! h
  have step (i : ℕ) (h' : i < p.length) : (p.getVert i ∆ p.getVert (i+1)).card = 1 :=
    (cube_adj _ _).mp (p.adj_getVert_succ h')
  have distinct (i j : ℕ) (hij : i < j) (hj : j ≤ p.length) :
      p.getVert i ≠ p.getVert j := fun e =>
    (Nat.ne_of_lt hij) (hp.getVert_injOn (show i ≤ p.length by omega) hj e)
  have close := no_four_vertices (p.getVert 0) (p.getVert 1) (step 0 (by omega))
    (p.getVert 2) (step 1 (by omega)) (distinct 0 2 (by decide) (by omega))
    (p.getVert 3) (step 2 (by omega)) (distinct 1 3 (by decide) (by omega))
  exact no_chord hp hi (i := 0) (j := 3) (by decide) (by omega) ((cube_adj _ _).mpr close)

private lemma upper_three {u v : Finset (Fin 3)} {p : (Hypercube 3).Walk u v}
    (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) : p.length ≤ 4 := by
  by_contra! h
  have step (i : ℕ) (h' : i < p.length) : (p.getVert i ∆ p.getVert (i+1)).card = 1 :=
    (cube_adj _ _).mp (p.adj_getVert_succ h')
  have distinct (i j : ℕ) (hij : i < j) (hj : j ≤ p.length) :
      p.getVert i ≠ p.getVert j := fun e =>
    (Nat.ne_of_lt hij) (hp.getVert_injOn (show i ≤ p.length by omega) hj e)
  have chordless (i j : ℕ) (hij : i + 1 < j) (hj : j ≤ p.length) :
      (p.getVert i ∆ p.getVert j).card ≠ 1 :=
    fun e => no_chord hp hi hij hj ((cube_adj _ _).mpr e)
  exact no_six_vertices (p.getVert 0) (p.getVert 1) (step 0 (by omega))
      (p.getVert 2) (step 1 (by omega)) (distinct 0 2 (by decide) (by omega))
      (p.getVert 3) (step 2 (by omega)) (distinct 1 3 (by decide) (by omega))
      (chordless 0 3 (by decide) (by omega))
      (p.getVert 4) (step 3 (by omega)) (distinct 2 4 (by decide) (by omega))
      (distinct 0 4 (by decide) (by omega)) (chordless 1 4 (by decide) (by omega))
      (p.getVert 5) (step 4 (by omega)) (distinct 3 5 (by decide) (by omega))
      (distinct 1 5 (by decide) (by omega)) (chordless 0 5 (by decide) (by omega))
      (chordless 2 5 (by decide) (by omega))

private lemma longest_eq_of_walk {n k : ℕ} {u v : Finset (Fin n)}
    (p : (Hypercube n).Walk u v) (hp : p.IsPath) (hi : p.toSubgraph.IsInduced)
    (hk : p.length = k)
    (bound : ∀ {a b} (q : (Hypercube n).Walk a b),
      q.IsPath → q.toSubgraph.IsInduced → q.length ≤ k) :
    LongestSnakeInTheBox n = k := by
  let S : Set ℕ := {j | ∃ T, IsSnakeInGraphOfLength (Hypercube n) T j}
  have mem : k ∈ S := ⟨p.toSubgraph, hi, u, v, p, hp, rfl, hk⟩
  have ub : ∀ j ∈ S, j ≤ k := by
    rintro j ⟨T, hT, a, b, q, hq, rfl, rfl⟩
    exact bound q hq hT
  change sSup S = k
  exact le_antisymm (csSup_le ⟨k, mem⟩ ub) (le_csSup ⟨k, ub⟩ mem)

private lemma induced_of_support_test {n : ℕ} {u v : Finset (Fin n)}
    (p : (Hypercube n).Walk u v)
    (h : ∀ a b, a ∈ p.support → b ∈ p.support → (a ∆ b).card = 1 → p.toSubgraph.Adj a b) :
    p.toSubgraph.IsInduced := by
  intro a ha b hb hab
  exact h a b (p.mem_verts_toSubgraph.mp ha) (p.mem_verts_toSubgraph.mp hb) ((cube_adj _ _).mp hab)

private lemma longest_one : LongestSnakeInTheBox 1 = 1 := by
  let p : (Hypercube 1).Walk ∅ {0} :=
    .cons ((cube_adj _ _).mpr (by decide)) .nil
  refine longest_eq_of_walk p ?_ ?_ rfl ?_
  · rw [Walk.isPath_def]
    decide +revert
  · apply induced_of_support_test
    simp only [p, Walk.support_cons, Walk.support_nil, Walk.toSubgraph,
      Subgraph.sup_adj, subgraphOfAdj_adj, singletonSubgraph_adj, Pi.bot_apply,
      Prop.bot_eq_false, or_false, Sym2.eq_iff]
    decide
  · intro a b q hq _
    have h := hq.length_lt
    rw [Fintype.card_finset, Fintype.card_fin] at h
    omega

private lemma longest_two : LongestSnakeInTheBox 2 = 2 := by
  let p : (Hypercube 2).Walk ∅ {0, 1} :=
    .cons (v := {0}) ((cube_adj _ _).mpr (by decide))
      (.cons ((cube_adj _ _).mpr (by decide)) .nil)
  refine longest_eq_of_walk p ?_ ?_ rfl (fun _ hq hi => upper_two hq hi)
  · rw [Walk.isPath_def]
    decide +revert
  · apply induced_of_support_test
    simp only [p, Walk.support_cons, Walk.support_nil, Walk.toSubgraph,
      Subgraph.sup_adj, subgraphOfAdj_adj, singletonSubgraph_adj, Pi.bot_apply,
      Prop.bot_eq_false, or_false, Sym2.eq_iff]
    decide

private lemma longest_three : LongestSnakeInTheBox 3 = 4 := by
  let p : (Hypercube 3).Walk ∅ {1, 2} :=
    .cons (v := {0}) ((cube_adj _ _).mpr (by decide))
      (.cons (v := {0, 1}) ((cube_adj _ _).mpr (by decide))
        (.cons (v := {0, 1, 2}) ((cube_adj _ _).mpr (by decide))
          (.cons ((cube_adj _ _).mpr (by decide)) .nil)))
  refine longest_eq_of_walk p ?_ ?_ rfl (fun _ hq hi => upper_three hq hi)
  · rw [Walk.isPath_def]
    decide +revert
  · apply induced_of_support_test
    intro a b ha hb
    simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at ha hb
    simp only [p, Walk.toSubgraph, Subgraph.sup_adj, subgraphOfAdj_adj, singletonSubgraph_adj,
      Pi.bot_apply, Prop.bot_eq_false, or_false, Sym2.eq_iff]
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The low-dimensional hypothesis is proved without using the remaining cases. -/
theorem small_dimensions_verified : H1 :=
  ⟨snake_zero_zero, longest_one, longest_two, longest_three⟩

end OMA.R_SnakeInBox_snake_small_dimensions_R3
