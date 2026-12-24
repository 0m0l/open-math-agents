import Mathlib

/-!
# Does the law of random spanning-subtree lengths determine a tree with edge lengths?

Source: https://arxiv.org/abs/2612.02091 (Question 1.2, which is Question 1.1 of
S. N. Evans and D. Lanoue, Adv. in Appl. Math. 96 (2018))

All trees are finite. A leaf is a vertex of degree one. A weighted tree is reduced when it has
no vertex of degree two. Let `T` be a reduced tree with positive real edge lengths and
`n ≥ 2` leaves. For a set `A` of leaves, `w_T(A)` is the total length of the smallest subtree
of `T` containing `A`. Choose a uniformly random order `Y_1, …, Y_n` of the leaves and set
`W_k = w_T({Y_1, …, Y_k})` for `2 ≤ k ≤ n`; `L_T` is the joint probability distribution of
the complete length sequence `(W_2, …, W_n)`. Trees are identified up to isomorphisms that
preserve edge lengths.

Question 1.2 asks: does `L_T` determine every reduced tree with positive edge lengths up to
isomorphism? That is, if `T` and `T'` are two such trees with `L_T = L_T'`, must `T` and `T'`
be isomorphic by an isomorphism preserving edge lengths? The paper reports that the general
question remains open, and that its computer searches for a counterexample found none.

Conventions:
- A tree is a `SimpleGraph` `G` on a finite vertex type `V : Type` with `G.IsTree`. Every
  finite tree has a copy on such a type (for example on `Fin m`), so nothing is lost. The
  instance arguments `Fintype`, `DecidableEq` and `DecidableRel` carry no information (any
  two instances are equal); they only make `G.degree` and the finite set of orders available.
- Edge lengths are a function `ℓ : Sym2 V → ℝ` that is positive on every edge of `G`; its
  values on non-edges never enter the statement.
- Leaves are the vertices with `G.degree v = 1` (the type `Leaf G`); reduced means
  `G.degree v ≠ 2` for every vertex `v`. Both trees are required to have at least two leaves,
  as in the source's setting `n ≥ 2` (the only tree with fewer is the one-vertex tree).
- The smallest subtree containing a vertex set `A` is the infimum, in the lattice
  `G.Subgraph`, of all connected subgraphs whose vertex set contains `A`. In a tree and for
  nonempty `A` this is the union of the paths between points of `A`, so its edges are exactly
  the edges `e` such that `A` meets both components of `T - e`, as in Section 2.1 of the paper.
  Its total length `spanLength` is the sum (`finsum`, over a finite set) of `ℓ` over its edges.
- A uniformly random order of the `n` leaves is a uniformly random bijection
  `σ : Fin n ≃ Leaf G`, with `Y_(i+1) = σ i` (indices from `0`). For such `σ`, `record` is the
  list `[W_2, …, W_n]`, where `W_k` is the span length of `{σ 0, …, σ (k - 1)}`. The law
  `lengthLaw G ℓ : PMF (List ℝ)` is the push-forward of the uniform distribution on these
  bijections under `record`; equal laws of two trees means equal `PMF`s, that is, every list
  has the same probability. Trees with different numbers of leaves never have equal laws (an
  `n`-leaf record is a list of length `n - 1`), just as in the source `L_T` lives on `ℝ^(n-1)`.
- Determined up to isomorphism preserving edge lengths: there is a graph isomorphism
  `φ : G ≃g G'` with `ℓ' (Sym2.map φ e) = ℓ e` for every edge `e` of `G`.
- The question is yes/no. `main` states the affirmative answer, which the paper treats as
  the conjecture to be tested; a disproof of `main` answers the question negatively.

Not stated here: the paper's equivalent fixed-core form (Conjecture 4.4, equivalent to
Question 1.2 by Theorem 4.2) and its results on means, marginal laws, initial segments
`(W_2, …, W_r)` and random trees.

Credit: @cenyejinxi
-/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths

variable {V : Type*}

/-- The leaves of `G`: its vertices of degree one. -/
abbrev Leaf [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Type _ :=
  {v : V // G.degree v = 1}

/-- `G` with edge lengths `ℓ` is a finite tree with at least two leaves, positive edge lengths
and no vertex of degree two. -/
def IsReducedTree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ) :
    Prop :=
  G.IsTree ∧ 2 ≤ Fintype.card (Leaf G) ∧ (∀ v, G.degree v ≠ 2) ∧ ∀ e ∈ G.edgeSet, 0 < ℓ e

/-- The smallest subtree of `G` containing `A`: the infimum of all connected subgraphs of `G`
whose vertex set contains `A`. -/
def smallestSubtree (G : SimpleGraph V) (A : Set V) : G.Subgraph :=
  sInf {H : G.Subgraph | A ⊆ H.verts ∧ H.Connected}

/-- The total length of the smallest subtree of `G` containing `A`. -/
noncomputable def spanLength (G : SimpleGraph V) (ℓ : Sym2 V → ℝ) (A : Set V) : ℝ :=
  ∑ᶠ e ∈ (smallestSubtree G A).edgeSet, ℓ e

/-- The record `[W_2, …, W_n]` of the order `σ 0, …, σ (n - 1)` of the `n` leaves, where
`W_k` is the total length of the smallest subtree containing the first `k` leaves. -/
noncomputable def record [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ)
    (σ : Fin (Fintype.card (Leaf G)) ≃ Leaf G) : List ℝ :=
  (List.range' 2 (Fintype.card (Leaf G) - 1)).map fun k =>
    spanLength G ℓ ((fun i => (σ i : V)) '' {i | (i : ℕ) < k})

/-- The joint law `L_T` of `(W_2, …, W_n)` when the leaves are listed in a uniformly random
order. -/
noncomputable def lengthLaw [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : Sym2 V → ℝ) : PMF (List ℝ) :=
  haveI : Nonempty (Fin (Fintype.card (Leaf G)) ≃ Leaf G) :=
    ⟨(Fintype.equivFin (Leaf G)).symm⟩
  (PMF.uniformOfFintype (Fin (Fintype.card (Leaf G)) ≃ Leaf G)).map (record G ℓ)

/-- Evans and Lanoue, Question 1.1 (Question 1.2 of arXiv:2612.02091), affirmative form:
two reduced trees with positive edge lengths and the same joint law of `(W_2, …, W_n)` are
isomorphic by an isomorphism preserving edge lengths. -/
theorem main :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (ℓ : Sym2 V → ℝ) {V' : Type} [Fintype V'] [DecidableEq V'] (G' : SimpleGraph V')
      [DecidableRel G'.Adj] (ℓ' : Sym2 V' → ℝ),
      IsReducedTree G ℓ → IsReducedTree G' ℓ' → lengthLaw G ℓ = lengthLaw G' ℓ' →
        ∃ φ : G ≃g G', ∀ e ∈ G.edgeSet, ℓ' (Sym2.map φ e) = ℓ e := by
  sorry

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths
