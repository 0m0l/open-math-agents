import Mathlib

/-!
# Flag spheres, h-polynomials and log-concavity
Source: https://mathoverflow.net/questions/496440

QUESTION (in your own words): Gal's conjecture says that the `h`-polynomial of a flag simplicial
sphere is `γ`-positive; Gal also showed that it need not be real-rooted. Real-rootedness implies
log-concavity of the coefficients. The asker (Luis Ferroni) asks: is there an example of a flag
sphere whose `h`-polynomial does NOT have log-concave coefficients?

ANSWER: Yes. The Lean statement asserts the existence of a flag simplicial complex (the clique
complex of a finite graph `G`) of dimension `d - 1` whose geometric realization is homeomorphic to
the round sphere `S^{d-1}`, and whose `h`-polynomial `h_0 + h_1 x + ... + h_d x^d` violates
`h_{i-1} h_{i+1} ≤ h_i ^ 2` for some `1 ≤ i ≤ d - 1`.
The proof constructs an explicit flag triangulation of `S^5` with 1044 vertices and computes
`h_1 = 1038`, `h_2 = 8513`, `h_3 = 69824`; since `8513^2 = 72471169 < 72477312 = 1038 * 69824`,
log-concavity fails at `i = 2`. (A separate computer enumeration of all its cliques gives the full
`h`-vector `(1, 1038, 8513, 69824, 8513, 1038, 1)`; the proof does not need it.)
The example is obtained from the boundary of the 6-dimensional cross-polytope (a join of three
4-cycles) by
edge subdivisions: first the cycles are subdivided into 42-cycles, then one edge between two cycles is
subdivided, and then an edge whose link is the octahedral 3-sphere is subdivided 917 times in a row.

HOW THE LEAN STATEMENT ENCODES IT:
* A flag complex is the same thing as the clique complex of its 1-skeleton, so the complex is given
  by a simple graph `G` on the vertex set `Fin n`; its faces are the cliques of `G`.
* "Triangulates a sphere": the standard geometric realization of the complex (the points of the
  simplex `{x ∈ ℝ^n : x ≥ 0, ∑ x_i = 1}` whose support is a face, with the topology induced from
  `ℝ^n`) is homeomorphic to the unit sphere of `ℝ^d`, i.e. to `S^{d-1}`.
* The complex has dimension exactly `d - 1` (every clique has at most `d` vertices and some clique
  has exactly `d`), so the `h`-polynomial is the usual one of a `(d-1)`-dimensional complex:
  `h(x) = ∑_{j=0}^{d} f_{j-1} x^j (1 - x)^{d-j}`, where `f_{j-1}` is the number of faces with `j`
  vertices (`f_{-1} = 1` for the empty face). This is the `h`-polynomial `h_0 + h_1 x + ... + h_d x^d`
  of the question.
* Log-concavity of the coefficient sequence `h_0, ..., h_d` means `h_{i-1} h_{i+1} ≤ h_i^2` for
  `1 ≤ i ≤ d - 1`; the statement asserts that this fails (under any of the usual conventions for
  log-concavity, a failure of this inequality means the sequence is not log-concave).

LITERATURE: The answer is known. The asker answered the question on the page, pointing to
T. Faustini, L. Ferroni, L. Piazza, "Stellahedral geometry of partially ordered sets",
arXiv:2609.22078, Remark 7.5: a flag PL 7-sphere (the boundary of a flag simplicial 8-polytope),
obtained from a join of four 40-cycles by Murai–Nevo unzippings (edge subdivisions), whose
`h`-polynomial has `(h_1, h_2, h_3) = (590, 11728, 233426)` and so is not log-concave; Theorem 7.4
there gives another example (a barycentric subdivision). The example used in the proof here is a
different, smaller one (a flag 5-sphere) built by the same kind of edge-subdivision construction.
The statement does not address Gal's conjecture itself, nor polytopality of the example.
-/

namespace OMA.S_mo_496440

open Polynomial

/-- The geometric realization of the clique complex (flag complex) of a finite simple graph `G`
on the vertex set `Fin n`: the points `x` of the standard simplex in `ℝ^n` whose support
`{i | 0 < x i}` is a face, i.e. a clique of `G`. It carries the subspace topology of `Fin n → ℝ`. -/
def Realization {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ G.IsClique {i | 0 < x i}}

/-- The `h`-polynomial of the clique complex of `G`, viewed as a `(d-1)`-dimensional complex:
`h(x) = ∑_{j=0}^{d} f_{j-1} x^j (1 - x)^{d-j}`, where `f_{j-1}` is the number of faces with `j`
vertices, i.e. the number of `j`-cliques of `G` (the empty face is counted once, as `f_{-1} = 1`). -/
noncomputable def hPoly {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : ℤ[X] := by
  classical
  exact ∑ j ∈ Finset.range (d + 1), C ((G.cliqueFinset j).card : ℤ) * X ^ j * (1 - X) ^ (d - j)

/-- There is a flag simplicial complex (the clique complex of a graph `G`) of dimension `d - 1`
that triangulates the sphere `S^{d-1}` and whose `h`-polynomial does not have log-concave
coefficients. -/
theorem main :
    ∃ (d n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ s : Finset (Fin n), G.IsClique (s : Set (Fin n)) → s.card ≤ d) ∧
      (∃ s : Finset (Fin n), G.IsClique (s : Set (Fin n)) ∧ s.card = d) ∧
      Nonempty (Realization G ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
      ¬ ∀ i : ℕ, 1 ≤ i → i < d →
          (hPoly G d).coeff (i - 1) * (hPoly G d).coeff (i + 1) ≤ (hPoly G d).coeff i ^ 2 := by
  sorry

end OMA.S_mo_496440
