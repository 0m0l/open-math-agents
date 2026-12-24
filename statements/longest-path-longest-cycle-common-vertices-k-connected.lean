import Mathlib

/-!
# Zhan's conjecture: a longest path and a longest cycle of a k-connected graph share ≥ k vertices

Source: https://arxiv.org/abs/2612.14683 (Conjecture 1 of X. Zhan, *Intersection of a longest
path and a longest cycle in a k-connected graph*, arXiv v1, December 2026)

Zhan considers finite simple graphs and uses standard terminology. A longest path is called a
*detour*, and a longest cycle a *cummerbund*.

Conjecture 1. Let `k ≥ 2` be an integer. A detour and a cummerbund in a `k`-connected graph
always have at least `k` common vertices.

In the form of Theorem 1 of the paper (which proves the cases `2 ≤ k ≤ 7`): if `P` is a detour
and `C` a cummerbund in a `k`-connected graph, then `|V(P) ∩ V(C)| ≥ k`. This is the mixed
analogue of Smith's conjecture (two longest cycles) and Hippchen's conjecture (two longest paths).

Conventions:
- The source conjectures the positive answer; `main` states that proposition for every `k ≥ 2`,
  every `k`-connected graph, every detour and every cummerbund of it.
- A finite simple graph on `n` vertices is `G : SimpleGraph (Fin n)`, with `n : ℕ` arbitrary;
  graphs with at most `k` vertices are not `k`-connected, so the hypothesis excludes them.
- `k`-connected is standard vertex connectivity, which Mathlib lacks: `IsKConnected G k` says
  that `G` has more than `k` vertices and that `G - S` (`G.induce Sᶜ`) is `Connected` for every
  vertex set `S` with fewer than `k` elements. This is the definition used in the merged
  statements of Smith's and Hippchen's conjectures.
- A path is a walk `p : G.Walk a b` with `p.IsPath`. It is a detour (`IsLongestPath G p`) if no
  path of `G`, between any two vertices, has greater length. `Walk.length` counts edges, and
  maximising edges is the same as maximising vertices.
- A cycle is a closed walk `c : G.Walk u u` with `c.IsCycle` (length at least 3, no repeated
  vertex except the base vertex). It is a cummerbund (`IsLongestCycle G c`) if no cycle of `G`,
  at any base vertex, has greater length.
- `V(P)` and `V(C)` are `p.support.toFinset` and `c.support.toFinset`; the conclusion is that
  their intersection has at least `k` elements.

Not stated here: the sharpness of the bound `k` (Section 3: `K_{k,2k+1}`, with or without one
extra edge in the small part, has a detour and a cummerbund meeting in exactly `k` vertices).

Credit: @cenyejinxi
-/

namespace OMA.S_longest_path_longest_cycle_common_vertices_k_connected

/-- `G` is `k`-connected: more than `k` vertices, and deleting any set of fewer than `k`
vertices leaves a connected graph. -/
def IsKConnected {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  k < n ∧ ∀ S : Finset (Fin n), S.card < k → (G.induce ((S : Set (Fin n))ᶜ)).Connected

/-- `p` is a detour of `G`: a path such that no path of `G` is longer. -/
def IsLongestPath {n : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n} (p : G.Walk a b) : Prop :=
  p.IsPath ∧ ∀ (x y : Fin n) (q : G.Walk x y), q.IsPath → q.length ≤ p.length

/-- `c` is a cummerbund of `G`: a cycle such that no cycle of `G` is longer. -/
def IsLongestCycle {n : ℕ} (G : SimpleGraph (Fin n)) {u : Fin n} (c : G.Walk u u) : Prop :=
  c.IsCycle ∧ ∀ (w : Fin n) (d : G.Walk w w), d.IsCycle → d.length ≤ c.length

/-- Zhan's Conjecture 1: for `k ≥ 2`, every detour and every cummerbund of a `k`-connected graph
have at least `k` common vertices. -/
theorem main :
    ∀ (n k : ℕ), 2 ≤ k → ∀ (G : SimpleGraph (Fin n)), IsKConnected G k →
      ∀ (a b u : Fin n) (p : G.Walk a b) (c : G.Walk u u),
        IsLongestPath G p → IsLongestCycle G c →
          k ≤ (p.support.toFinset ∩ c.support.toFinset).card := by
  sorry

end OMA.S_longest_path_longest_cycle_common_vertices_k_connected
