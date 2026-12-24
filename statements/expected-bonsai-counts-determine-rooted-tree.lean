import Mathlib

/-!
# Do the expected numbers of bonsai trees of each order determine a rooted tree?

Source: https://arxiv.org/abs/2612.18870 (Conjecture 6.9, arXiv v1: A. Lillo and M. Rosas, Record partitions
determine rooted forests: a Hopf-algebraic approach)

Definitions of the paper (Section 2). A rooted tree is a tree with a distinguished vertex, its root; its order is
its number of vertices. The ancestors of a vertex `v` are the other vertices on the path from `v` to the root, and
the parent of `v` is its adjacent ancestor. A labeling of a rooted tree `T` of order `n` is a bijection
`L : V(T) → [n]`. A vertex `v` is a record when `L(v) > L(u)` for every ancestor `u` of `v`; in particular the root
is a record. If we delete each edge joining a record to its parent, the resulting connected components are the
bonsai trees of `(T, L)`. An isomorphism of rooted trees is a bijection between their vertex sets that preserves
the parent relation, and hence the roots.

Conjecture 6.9: the sequence whose `m`-th term is the expected number of bonsai trees of order `m` in a uniformly
random labeling is a complete invariant of rooted trees. As the problem page puts it: if `T` and `T'` are rooted
trees with `n` vertices and `b_m(T) = b_m(T')` for all `1 ≤ m ≤ n`, where `b_m` is the expected number of bonsai
trees with exactly `m` vertices, must `T ≅ T'`? The authors checked it for all rooted trees with at most 26
vertices; the analogue for forests is false (Remark 6.10).

Conventions:
- Polarity: the paper conjectures that the answer is yes, and `main` states that.
- A rooted tree with `n` vertices is a graph `G : SimpleGraph (Fin n)` with `G.IsTree` (Mathlib: connected and
  acyclic) and a root `r : Fin n`; every rooted tree with `n` vertices is isomorphic to one on `Fin n`. The empty
  case `n = 0` cannot occur, as in the source: `Fin 0` has no root.
- `IsAncestor G r u v`: `u ≠ v` and `u` lies on a path from `v` to `r` (in a tree this path is unique).
  `IsParent G r w v`: `w` is adjacent to `v` and is an ancestor of `v`.
- A labeling is `L : Equiv.Perm (Fin n)`, with labels `0, …, n - 1` in place of `1, …, n`; records only compare
  labels, so the shift changes nothing. `IsRecord` asks for the strict inequality `L u < L v` for every ancestor `u`.
- `bonsaiGraph G r L` is `G` with the edges `s(v, w)` deleted (Mathlib `SimpleGraph.deleteEdges`) for which `v` is
  a non-root record and `w` is its parent. The bonsai trees are its connected components
  (`SimpleGraph.ConnectedComponent`), the order of one is the number of vertices in its support, and
  `bonsaiCount G r L m` is the number of bonsai trees with exactly `m` vertices.
- `expectedBonsaiCount G r m` is `b_m`, the expectation for a uniformly random labeling: the sum of
  `bonsaiCount G r L m` over all `n!` labelings `L`, divided by `n!`, computed in `ℚ`.
- `T ≅ T'` is a graph isomorphism `e : G ≃g G'` with `e r = r'`. For rooted trees this is the same as a bijection
  that preserves the parent relation: such an `e` maps the path from `v` to `r` onto the path from `e v` to `r'`,
  hence parents to parents; conversely the edges are exactly the pairs of a vertex and its parent, and the root is
  the only vertex without a parent.
- Both trees have the same order `n` and `m` ranges over `1 ≤ m ≤ n`, as on the problem page. Nothing of the
  complete-invariant form is lost: every vertex lies in exactly one bonsai tree, so the sum of `m * b_m` is `n`
  and the sequence determines the order.

Not stated here: the converse (isomorphic rooted trees have the same expected counts), which holds because
isomorphisms preserve records; the related Conjectures 6.8 and 6.13 of the paper.

Credit: @cenyejinxi
-/

namespace OMA.S_expected_bonsai_counts_determine_rooted_tree

/-- `u` is an ancestor of `v` in the tree `G` rooted at `r`: a vertex other than `v` on the path from `v`
to `r`. -/
def IsAncestor {n : ℕ} (G : SimpleGraph (Fin n)) (r u v : Fin n) : Prop :=
  u ≠ v ∧ ∃ p : G.Walk v r, p.IsPath ∧ u ∈ p.support

/-- `w` is the parent of `v`: the ancestor of `v` that is adjacent to `v`. -/
def IsParent {n : ℕ} (G : SimpleGraph (Fin n)) (r w v : Fin n) : Prop :=
  G.Adj v w ∧ IsAncestor G r w v

/-- `v` is a record of the labeling `L`: its label is larger than the label of each of its ancestors. -/
def IsRecord {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (L : Equiv.Perm (Fin n)) (v : Fin n) : Prop :=
  ∀ u, IsAncestor G r u v → L u < L v

/-- The graph left after deleting the edge joining each non-root record to its parent; its connected
components are the bonsai trees of the labeled tree. -/
def bonsaiGraph {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (L : Equiv.Perm (Fin n)) :
    SimpleGraph (Fin n) :=
  G.deleteEdges {e | ∃ v w, e = s(v, w) ∧ v ≠ r ∧ IsRecord G r L v ∧ IsParent G r w v}

/-- The number of bonsai trees of the labeled tree with exactly `m` vertices. -/
noncomputable def bonsaiCount {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (L : Equiv.Perm (Fin n))
    (m : ℕ) : ℕ :=
  Nat.card {c : (bonsaiGraph G r L).ConnectedComponent // Nat.card c.supp = m}

/-- `b_m`: the expected number of bonsai trees with exactly `m` vertices for a uniformly random labeling,
that is, the average of `bonsaiCount G r L m` over all `n!` labelings `L`. -/
noncomputable def expectedBonsaiCount {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (m : ℕ) : ℚ :=
  (∑ L : Equiv.Perm (Fin n), (bonsaiCount G r L m : ℚ)) / (Nat.factorial n : ℚ)

theorem main :
    ∀ (n : ℕ) (G G' : SimpleGraph (Fin n)) (r r' : Fin n), G.IsTree → G'.IsTree →
      (∀ m : ℕ, 1 ≤ m → m ≤ n → expectedBonsaiCount G r m = expectedBonsaiCount G' r' m) →
        ∃ e : G ≃g G', e r = r' := by
  sorry

end OMA.S_expected_bonsai_counts_determine_rooted_tree
