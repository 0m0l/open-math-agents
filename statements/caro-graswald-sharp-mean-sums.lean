import Mathlib

/-!
# Sharp Caro–Graswald sum of the largest means

Source: https://arxiv.org/abs/2009.06666 (Conjecture 4.19 in v3, for the setting) and the community
proposal https://lefttosolve.com/p/caro-graswald-sharp-mean-sums (the question and its sharp value,
recorded as a numerical candidate in https://github.com/the-omega-institute/trureturing/issues/22748)

Caro and Graswald, Conjecture 4.19: let `p ∈ ℝ^d_{≥ 0}` with `∑_{i=1}^d p_i = 1`. Define the
matrices `a, g ∈ ℝ^{d × d}` by `a_{ij} = (p_i + p_j) / 2` and `g_{ij} = √(p_i p_j)`. Denote by
`a_k^↓` and `g_k^↓` the `k`-th largest entry of `a` and of `g`, and put
`A = ∑_{k=1}^{h(d)} a_k^↓` and `G = ∑_{k=1}^{h(d)} g_k^↓`. The paper conjectures that the maximal
integer `h(d)` such that `A + G ≤ d` holds for every probability vector `p` is `h(d) = 2d - 5`.

The proposal asks for the exact maximum at that index: let `d ≥ 5`, let `p` range over the
probability vectors of length `d`, put `h = 2d - 5`, and let `A_h(p)` and `G_h(p)` be the sums of
the `h` largest entries of `a` and of `g`, with ordered positions counted and the two selections
made independently. Is the maximum of `A_h(p) + G_h(p)` over `p` equal to `(d + √(d^2 - 8)) / 2`?
(The follow-up to Conjecture 4.19 proves the weaker bound `A_h(p) + G_h(p) ≤ d` at this index.)

Conventions:
- The yes/no question is stated in the positive (the value the proposal puts forward as the exact
  maximum), for every natural number `d ≥ 5`.
- Probability vectors of length `d` are the points of `stdSimplex ℝ (Fin d)`: functions
  `p : Fin d → ℝ` with `0 ≤ p i` for every `i` and `∑ i, p i = 1`. Zero coordinates are allowed,
  as in the source. Indices run over `Fin d` (from `0`), which changes nothing.
- `a` and `g` are `arithMeanMatrix p` and `geomMeanMatrix p`, real `d × d` matrices. The square
  root is `Real.sqrt` of `p i * p j ≥ 0`, so no junk value occurs.
- `topSum h M` is the sum of the `h` largest entries of `M` counted with multiplicity over all
  `d ^ 2` ordered positions `(i, j)`: the diagonal is included, `(i, j)` and `(j, i)` are separate
  positions, and equal values at distinct positions are all kept. It is written as the largest
  value of `∑ q ∈ S, M q.1 q.2` over sets `S` of exactly `h` positions, which equals the sum of the
  first `h` terms of the non-increasing list of the `d ^ 2` entries. It is the supremum of a finite
  set, nonempty because `h = 2d - 5 ≤ d ^ 2`, so it is a maximum.
- `A_h(p)` and `G_h(p)` are `topSum` of the two matrices taken separately, so the two selections
  of positions are independent.
- `h = 2 * d - 5` is natural subtraction, which does not truncate since `d ≥ 5`.
- The maximum over `p` is expressed by `IsGreatest`: the value is attained by some probability
  vector and bounds `A_h(p) + G_h(p)` for every probability vector (a maximum exists by
  compactness). The value is computed in `ℝ`, where `d ^ 2 - 8 > 0`.

Not stated here: Conjecture 4.19 itself (that `2d - 5` is the largest index with `A + G ≤ d` for
every `p`), dimensions `d < 5`, the extremal vectors, and the determinant criterion for Markovian
divisibility that motivates the conjecture.

Credit: @cenyejinxi
-/

namespace OMA.S_caro_graswald_sharp_mean_sums

/-- The matrix of arithmetic means of `p`: its entry at `(i, j)` is `(p i + p j) / 2`. -/
noncomputable def arithMeanMatrix {d : ℕ} (p : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (p i + p j) / 2

/-- The matrix of geometric means of `p`: its entry at `(i, j)` is `√(p i * p j)`. -/
noncomputable def geomMeanMatrix {d : ℕ} (p : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => Real.sqrt (p i * p j)

/-- The sum of the `h` largest entries of `M`, counted with multiplicity over the `d ^ 2` ordered
positions: the largest value of `∑ q ∈ S, M q.1 q.2` over the sets `S` of exactly `h` positions
(a maximum over a finite family, which is nonempty when `h ≤ d ^ 2`). -/
noncomputable def topSum {d : ℕ} (h : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup {x : ℝ | ∃ S : Finset (Fin d × Fin d), S.card = h ∧ x = ∑ q ∈ S, M q.1 q.2}

theorem main :
    ∀ d : ℕ, 5 ≤ d →
      IsGreatest
        {x : ℝ | ∃ p ∈ stdSimplex ℝ (Fin d),
          x = topSum (2 * d - 5) (arithMeanMatrix p) + topSum (2 * d - 5) (geomMeanMatrix p)}
        (((d : ℝ) + Real.sqrt ((d : ℝ) ^ 2 - 8)) / 2) := by
  sorry

end OMA.S_caro_graswald_sharp_mean_sums
