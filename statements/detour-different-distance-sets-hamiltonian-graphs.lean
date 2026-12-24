import Mathlib

/-!
# Detour different-distance sets in Hamiltonian graphs: the bound `max {2, ⌊n/3⌋}`

Source: https://arxiv.org/html/2611.26653v1#S4.Thmtheorem1 (Conjecture 4.1 of arXiv:2611.26653,
A. Alsinai and H. Ahmed, Detour different-distance sets in graphs; v1 is the only revision)

All graphs in the paper are finite, simple and connected, of order `n ≥ 2`. The detour distance
`D(u, v)` between vertices `u` and `v` is the length of a longest `u,v`-path in `G`, with
`D(u, u) = 0`. A set `S ⊆ V(G)` with `∅ ≠ S ≠ V(G)` is a detour different-distance set
(DDD set) if `D(w, u) ≠ D(w, v)` for every `w ∉ S` and all distinct `u, v ∈ S`
(Definition 1.1). The upper detour different-distance number `DD_D(G)` is the maximum order of a
maximal DDD set, where maximal is meant with respect to inclusion. Theorem 3.10 of the paper
proves `DD_D(G) ≤ ⌊n/2⌋` for every Hamiltonian graph `G`.

Conjecture 4.1: if `G` is Hamiltonian of order `n ≥ 5`, then `DD_D(G) ≤ max {2, ⌊n/3⌋}`;
equality holds for the cycles `C_{3k}`.

Conventions:
- The vertex set is `Fin n`, so `n` is the order of the graph; every finite simple graph is
  isomorphic to a `SimpleGraph (Fin n)`. The hypothesis `5 ≤ n` is the paper's `n ≥ 5`.
- Hamiltonian is Mathlib's `SimpleGraph.IsHamiltonian`: for `n ≠ 1` it asks for a Hamiltonian
  cycle, the usual notion. A Hamiltonian graph is connected (`SimpleGraph.IsHamiltonian.connected`),
  so the paper's standing connectedness assumption needs no separate hypothesis.
- A `u,v`-path is a walk `p : G.Walk u v` with `p.IsPath` (no repeated vertex), and its length
  `p.length` is its number of edges. `detourDist G u v` is the supremum in `ℕ` of the lengths of
  the `u,v`-paths. Every path has length less than `n` (`SimpleGraph.Walk.IsPath.length_lt`), and
  in a connected graph some `u,v`-path exists, so here this supremum is attained: it is the length
  of a longest `u,v`-path. (`sSup` gives the junk value `0` to an empty or unbounded set of
  naturals, but here the set of path lengths is never empty or unbounded.) The only `u,u`-path is
  the trivial walk, so `D(u, u) = 0`.
- Vertex sets are `Finset (Fin n)`, and the order of `S` is `S.card`; `∅ ≠ S ≠ V(G)` is
  `S.Nonempty ∧ S ≠ Finset.univ`.
- `DD_D(G) ≤ m` is stated as: every DDD set has at most `m` elements. This is the same
  condition: a DDD set of largest size is maximal for inclusion, and every DDD set lies in a maximal
  one (the vertex set is finite), so the maximum order of a maximal DDD set is the largest size of
  any DDD set (the problem page defines `DD_D(G)` that way).
- `⌊n/3⌋` is the natural-number quotient `n / 3`, and `max {2, ⌊n/3⌋}` is `max 2 (n / 3)`.
- The conjecture is stated as the positive claim that it makes, for all `n ≥ 5`.

Not stated here: the clause that equality holds for the cycles `C_{3k}`. It is not conjectural:
the paper gets `DD_D(C_{3k}) = k` from its Theorem 2.1(ii) and Theorem 1.5 (a result of
Hedetniemi, Hedetniemi, Laskar and Mulder), and `max {2, k} = k` once `3k ≥ 5`.

Credit: @cenyejinxi
-/

namespace OMA.S_detour_different_distance_sets_hamiltonian_graphs

/-- The detour distance `D(u, v)`: the largest length of a `u,v`-path in `G`. -/
noncomputable def detourDist {V : Type*} (G : SimpleGraph V) (u v : V) : ℕ :=
  sSup {k : ℕ | ∃ p : G.Walk u v, p.IsPath ∧ p.length = k}

/-- `S` is a detour different-distance set of `G`: `∅ ≠ S ≠ V(G)`, and no vertex `w ∉ S` has the
same detour distance to two distinct vertices of `S`. -/
def IsDetourDiffDistSet {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧
    ∀ w, w ∉ S → ∀ u ∈ S, ∀ v ∈ S, u ≠ v → detourDist G w u ≠ detourDist G w v

/-- Conjecture 4.1 of arXiv:2611.26653: every detour different-distance set of a Hamiltonian
graph of order `n ≥ 5` has at most `max {2, ⌊n/3⌋}` vertices, that is,
`DD_D(G) ≤ max {2, ⌊n/3⌋}`. -/
theorem main : ∀ n : ℕ, 5 ≤ n → ∀ G : SimpleGraph (Fin n), G.IsHamiltonian →
    ∀ S : Finset (Fin n), IsDetourDiffDistSet G S → S.card ≤ max 2 (n / 3) := by
  sorry

end OMA.S_detour_different_distance_sets_hamiltonian_graphs
