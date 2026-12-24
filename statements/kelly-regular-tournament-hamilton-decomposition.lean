import Mathlib

/-!
# Kelly's conjecture: every regular tournament has a Hamilton decomposition

Source: https://arxiv.org/abs/1202.6219 (Kühn and Osthus, Hamilton decompositions of regular
expanders: a proof of Kelly's conjecture for large tournaments, v2: Kelly's conjecture as stated in
the abstract and in Section 1.1; the paper gives it no number)

The source: a long-standing conjecture of Kelly (1968) states that every regular tournament on n
vertices can be decomposed into (n-1)/2 edge-disjoint Hamilton cycles. In the words of Section 1.1:
a graph or digraph G has a Hamilton decomposition if it contains a set of edge-disjoint Hamilton
cycles which together cover all the edges of G, and Kelly's conjecture states that every regular
tournament has a Hamilton decomposition. Here a tournament is an orientation of a complete
(undirected) graph, and it is regular if the indegree of every vertex equals its outdegree. The
paper proves the conjecture for all sufficiently large n (its Theorem 1.1); `main` is the
conjecture itself, for every n.

Conventions:
- Vertices: a finite type `V` (`Fintype V`) with n = `Fintype.card V`; no lower bound on n is
  imposed, as in the source.
- A tournament is a Mathlib `Digraph V` (`T.Adj u v` is the arc u → v) that is asymmetric (never
  both u → v and v → u, so in particular no loops) and total on distinct vertices (for u ≠ v,
  u → v or v → u). This is exactly an orientation of the complete graph on `V`.
- Regular is the source's definition: for every vertex v, the number of out-neighbours
  `{w | T.Adj v w}.ncard` equals the number of in-neighbours `{w | T.Adj w v}.ncard` (`Set.ncard`
  is the true size, `V` being finite). In a tournament this is equivalent to every outdegree being
  (n-1)/2, and it forces n to be odd (or 0).
- A directed Hamilton cycle is encoded by its successor permutation σ of `V`: σ is a single cycle
  (`Equiv.Perm.IsCycle`) moving every vertex, and every step x → σ x is an arc of the tournament.
  The arcs of the cycle are the pairs (x, σ x). Each directed Hamilton cycle, read as a cyclic
  sequence of all vertices, has exactly one such σ, and each such σ is one.
- The decomposition is a family `C` of (n-1)/2 such permutations, indexed by
  `Fin ((Fintype.card V - 1) / 2)`, such that every arc u → v of the tournament is the step
  `C i u = v` of exactly one index i. As every step of every `C i` is an arc, this says that the
  cycles are pairwise arc-disjoint and together cover all arcs. In a tournament two cycles share an
  arc exactly when they share an underlying edge, so arc-disjoint is the source's edge-disjoint.
  A Hamilton decomposition in the sense of Section 1.1 always has exactly (n-1)/2 cycles
  (there are n(n-1)/2 arcs and every Hamilton cycle has n of them), so this is the same as having a
  Hamilton decomposition; the natural-number expression (n - 1) / 2 is exact because n is odd.
- Degenerate orders: for n = 0 and n = 1 there are no arcs and the empty family ((n - 1) / 2 = 0)
  is a decomposition, so these cases hold trivially; every regular tournament with an arc has
  n ≥ 3.

Credit: @cenyejinxi
-/

namespace OMA.S_kelly_regular_tournament_hamilton_decomposition

/-- `T` is a tournament: an orientation of the complete graph on `V`. No two arcs join the same
two vertices in opposite directions (so there are no loops), and any two distinct vertices are
joined by an arc. -/
def IsTournament {V : Type*} (T : Digraph V) : Prop :=
  (∀ u v, T.Adj u v → ¬ T.Adj v u) ∧ ∀ u v, u ≠ v → T.Adj u v ∨ T.Adj v u

/-- `T` is a regular tournament: a tournament in which the indegree of every vertex equals its
outdegree. -/
def IsRegularTournament {V : Type*} (T : Digraph V) : Prop :=
  IsTournament T ∧ ∀ v, {w | T.Adj v w}.ncard = {w | T.Adj w v}.ncard

/-- `σ` is (the successor map of) a directed Hamilton cycle of `T`: a single cycle through all the
vertices, every step `x → σ x` of which is an arc of `T`. -/
def IsHamiltonCycle {V : Type*} (T : Digraph V) (σ : Equiv.Perm V) : Prop :=
  σ.IsCycle ∧ (∀ x, σ x ≠ x) ∧ ∀ x, T.Adj x (σ x)

/-- **Kelly's conjecture.** Every regular tournament on n vertices can be decomposed into
(n-1)/2 arc-disjoint directed Hamilton cycles: there are (n-1)/2 Hamilton cycles `C i` such that
every arc of the tournament lies on exactly one of them. -/
theorem main : ∀ (V : Type) [Fintype V] (T : Digraph V), IsRegularTournament T →
    ∃ C : Fin ((Fintype.card V - 1) / 2) → Equiv.Perm V,
      (∀ i, IsHamiltonCycle T (C i)) ∧ ∀ u v, T.Adj u v → ∃! i, C i u = v := by
  sorry

end OMA.S_kelly_regular_tournament_hamilton_decomposition
