import Mathlib

/-!
# A two-thirds bound for Lovász theta on Paley common neighborhoods

Source: https://randomstrasse101.math.ethz.ch/posts/PaleyGraph/ (Conjecture 27)

Conjecture 27 (2-Localization of the Paley Graph), posed by Afonso S. Bandeira on the
Randomstrasse 101 blog. For a prime p ≡ 1 (mod 4), the Paley graph G_p on p nodes is the graph
where nodes i and j are connected if i - j is a quadratic residue modulo p. The 2-localization
G_{p,2} is the induced subgraph of G_p on the vertices adjacent to 0 and 1. The Lovász theta
function is defined in Post 9 of the same blog
(https://randomstrasse101.math.ethz.ch/posts/lovasz-circulant/): for a graph G on n vertices,
  ϑ(G) = max { ∑_{i,j} X_ij : X ∈ ℝ^{n×n}, X ⪰ 0, Tr X = 1, X_ij = 0 for all (i,j) ∈ E(G) },
and an overline denotes the complement graph.

Conjecture 27: for p ≡ 1 (mod 4) prime and large enough, ϑ(complement of G_{p,2}) ≤ (2/3) √p.

Conventions:
- The vertices of G_p are the elements of ZMod p (the field F_p). The Paley graph is
  SimpleGraph.fromRel applied to IsSquare (i - j), so i, j are adjacent iff i ≠ j and i - j or
  j - i is a square. For p ≡ 1 (mod 4) prime, -1 is a square, so this says exactly that i - j is
  a nonzero square, i.e. a quadratic residue modulo p.
- The vertices adjacent to 0 and 1 are Mathlib's commonNeighbors 0 1 of the Paley graph, and
  G_{p,2} is SimpleGraph.induce on that set (its vertex type is the subtype). The complement is
  Mathlib's graph complement: its edges are the pairs of distinct nonadjacent vertices of G_{p,2}.
- X ⪰ 0 for a real matrix is Matrix.PosSemidef (symmetric and positive semidefinite), Tr is
  Matrix.trace, and the objective ∑_{i,j} X_ij is the double sum over all ordered pairs (u, v).
  The finite vertex type gets its Fintype instance from Fintype.ofFinite (all such instances agree).
- The bound ϑ(complement of G_{p,2}) ≤ (2/3) √p is stated as: every feasible X of the SDP above
  has objective at most (2/3) √p. This is equivalent, since ϑ is the maximum of the objective
  over the feasible set.
- Large enough is ∃ P, ∀ p ≥ P (for primes p with p % 4 = 1); √p is Real.sqrt of p cast to ℝ,
  and 2 / 3 is real division.

Credit: @cenyejinxi
-/

namespace OMA.S_randomstrasse27_paley_common_neighborhood_theta

/-- The Paley graph `G_p` on `ZMod p`: distinct `i`, `j` are adjacent when `i - j` or `j - i`
is a square (for `p ≡ 1 (mod 4)` prime the two conditions agree, as `-1` is a square). -/
def paley (p : ℕ) : SimpleGraph (ZMod p) :=
  SimpleGraph.fromRel fun i j => IsSquare (i - j)

/-- The vertex set of the 2-localization: the vertices of `G_p` adjacent to both `0` and `1`. -/
def localVertices (p : ℕ) : Set (ZMod p) :=
  (paley p).commonNeighbors 0 1

/-- The 2-localization `G_{p,2}`: the subgraph of `G_p` induced on `localVertices p`. -/
def localization (p : ℕ) : SimpleGraph (localVertices p) :=
  (paley p).induce (localVertices p)

/-- `X` is a feasible point of the semidefinite program defining the Lovász theta function
`ϑ(G)`: `X ⪰ 0`, `Tr X = 1`, and `X i j = 0` for every edge `(i, j)` of `G`. -/
def IsThetaFeasible {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Matrix V V ℝ) : Prop :=
  X.PosSemidef ∧ X.trace = 1 ∧ ∀ i j, G.Adj i j → X i j = 0

/-- Bandeira, Conjecture 27: for all large primes `p ≡ 1 (mod 4)`, every feasible point `X` of
the SDP defining `ϑ` of the complement of `G_{p,2}` has objective `∑ u, ∑ v, X u v` at most
`(2/3) √p`; that is, `ϑ(complement of G_{p,2}) ≤ (2/3) √p`. -/
theorem main :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → ∀ hp : p.Prime, p % 4 = 1 →
      letI : NeZero p := ⟨hp.ne_zero⟩
      letI : Fintype (localVertices p) := Fintype.ofFinite _
      ∀ X : Matrix (localVertices p) (localVertices p) ℝ,
        IsThetaFeasible (localization p)ᶜ X →
          ∑ u, ∑ v, X u v ≤ (2 / 3 : ℝ) * Real.sqrt p := by
  sorry

end OMA.S_randomstrasse27_paley_common_neighborhood_theta
