import Mathlib

/-!
# A degree-four sum-of-squares bound for Paley cliques

Source: https://randomstrasse101.math.ethz.ch/posts/PaleyGraph/ (Conjecture 28; also Entry 12 of
arXiv:2603.29571, Randomstrasse101: Open Problems of 2025)

For a prime `p ≡ 1 (mod 4)` the Paley graph `G_p` on `p` nodes is the graph in which nodes `i` and
`j` are connected if `i - j` is a quadratic residue modulo `p`. The Lovász theta function of the
complement, which can be viewed as the degree 2 Sum-of-Squares relaxation of the clique number,
gives the bound `ω(G_p) ≤ √p`.
Conjecture 28 (Sum-of-Squares bound for Paley clique number, A. S. Bandeira): there exists
`ε > 0` such that the Sum-of-Squares relaxation of degree 4 for the clique number of the Paley graph
gives a bound of `O(p^(1/2 - ε))`.

For the precise construction of the relaxation the source points to Kunisky and Yu, A degree 4
sum-of-squares lower bound for the clique number of the Paley graph (CCC 2023, arXiv:2211.02713,
Section 2.2.1, programs (10) and (13)); the Left to Solve statement spells it out the same way:
`s₄(p)` is the maximum of `∑_{v ∈ 𝔽_p} y_{{v}}` over real moments `y_U` indexed by vertex sets `U`
of size at most four, subject to `y_∅ = 1`, `y_U = 0` when `U` contains a nonedge (is not a clique),
and positive semidefiniteness of the moment matrix `M_{S,T} = y_{S ∪ T}` indexed by all vertex sets
`S, T` of size at most two. The question: do constants `ε, C > 0` exist with
`s₄(p) ≤ C p^(1/2 - ε)` for all sufficiently large primes `p ≡ 1 (mod 4)`?

Conventions:
- The source conjectures the positive answer; `main` states it.
- `𝔽_p` is `ZMod p`; `p` ranges over `ℕ` with `[Fact p.Prime]` and `p % 4 = 1`. For all
  sufficiently large primes is encoded as `∃ N, ∀ p, N ≤ p → ...`, the usual reading of `O(·)`
  as `p → ∞` (the relaxation value is nonnegative, so no absolute value is needed).
- `paleyGraph p` is `SimpleGraph.fromRel` of the relation `IsSquare (u - v)`, so `u, v` are
  adjacent iff `u ≠ v` (equivalently `u - v ≠ 0`) and `u - v` or `v - u` is a square. For
  `p ≡ 1 (mod 4)`, `-1` is a square in `ZMod p` (`ZMod.exists_sq_eq_neg_one_iff`), so this is
  exactly: the difference is a nonzero square (quadratic residue).
- The moments are a function `y : Finset V → ℝ` on all vertex sets. Only sets of size at most four
  enter (every `S ∪ T` with `|S|, |T| ≤ 2` has at most four elements, and the objective uses
  singletons); values on larger sets are not used. `U` contains a nonedge is
  `¬ G.IsClique (U : Set V)`, imposed for every `U` with `U.card ≤ 4`.
- The moment matrix is indexed by the subtype `{S : Finset V // S.card ≤ 2}` (the empty set
  included) with entries `y (S ∪ T)`; positive semidefinite is Mathlib's `Matrix.PosSemidef`
  (symmetric and `xᵀ M x ≥ 0` for all real `x`).
- `sos4 G` is the `sSup` of the objective values `∑ v, y {v}` over feasible `y`. This set is
  nonempty (for any clique `K`, `y U = 1` if `U ⊆ K` and `0` otherwise is feasible, so `sos4 G` is
  at least the clique number) and bounded above by the number of vertices (the principal `2 × 2`
  minor on `∅, {v}` gives `0 ≤ y {v} ≤ 1`), so `sSup` is the supremum (in fact the maximum)
  `s₄(p)` of the source and no junk value arises.
- `p ^ (1/2 - ε)` is the real power `Real.rpow` with positive base `(p : ℝ)`.

Not stated here: Conjectures 25, 26, 27 and 29 of the same post.

Credit: @cenyejinxi
-/

namespace OMA.S_randomstrasse28_degree_four_sos_paley_clique

/-- The Paley graph on `ZMod p`: distinct `u, v` are adjacent when `u - v` is a square
(`fromRel` also adds the reverse relation, which changes nothing when `p ≡ 1 (mod 4)`). -/
def paleyGraph (p : ℕ) : SimpleGraph (ZMod p) :=
  SimpleGraph.fromRel fun u v => IsSquare (u - v)

/-- Feasibility for the degree-four sum-of-squares relaxation of the clique number of `G`, in
moment form: `y ∅ = 1`, `y U = 0` for every non-clique `U` with at most four elements, and the
moment matrix `(S, T) ↦ y (S ∪ T)` on vertex sets of size at most two is positive semidefinite. -/
def IsDegFourMoment {V : Type*} [DecidableEq V] (G : SimpleGraph V) (y : Finset V → ℝ) : Prop :=
  y ∅ = 1 ∧
  (∀ U : Finset V, U.card ≤ 4 → ¬ G.IsClique (U : Set V) → y U = 0) ∧
  (Matrix.of fun S T : {S : Finset V // S.card ≤ 2} => y (S.1 ∪ T.1)).PosSemidef

/-- The value `SOS₄(G)` of the degree-four sum-of-squares relaxation of the clique number of `G`:
the supremum of `∑ v, y {v}` over feasible moments `y`. -/
noncomputable def sos4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℝ :=
  sSup {t : ℝ | ∃ y : Finset V → ℝ, IsDegFourMoment G y ∧ ∑ v : V, y {v} = t}

theorem main :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
      sos4 (paleyGraph p) ≤ C * (p : ℝ) ^ ((1 : ℝ) / 2 - ε) := by
  sorry

end OMA.S_randomstrasse28_degree_four_sos_paley_clique
