import Mathlib

/-!
# Vertex coloring inherited from perfect matchings (motivated by quantum physics)

Source: https://mathoverflow.net/questions/311325
Credit: @rynkatze (formalization written with Claude Code, model claude-opus-5-5)

The question (Mario Krenn). A bi-colored weighted graph on vertices `v_1, ..., v_n` with `d` colors
is a multigraph in which every edge `e` between `v_i` and `v_j` (`i < j`) carries a complex weight
`w_e` and an ordered pair of colors `(c_1(e), c_2(e))`: the edge is colored `c_1(e)` at `v_i` and
`c_2(e)` at `v_j`. A perfect matching `PM` induces the inherited vertex coloring: each vertex gets the
color, at that vertex, of its matching edge. The weight of a vertex coloring `c` is the sum, over
the perfect matchings whose inherited coloring is `c`, of the product of their edge weights. The
graph is monochromatic if each of the `d` monochromatic colorings has weight `1` and every other
coloring has weight `0`. The question asks for which `n` and `d` such graphs exist; the only known
examples are `C_{2n}` (with `d = 2`) and `K_4` (with `d = 3`).

What is formalized. The question is open-ended (for which `n` and `d`), so we state its open part,
Krenn's conjecture in the form given by Dustin Mixon's reformulation linked from the question
(https://dustingmixon.wordpress.com/2021/01/18/a-graph-coloring-problem-from-quantum-physics-with-prizes/):
the largest number of colors is infinite for `n = 2`, is `3` for `n = 4`, and is `2` for every even
`n ≥ 6`. The lower bounds are known (Bogdanov), and the case `n = 4` has been settled by a computer
algebra computation; the open part is that for even `n ≥ 6` no monochromatic graph with `d ≥ 3`
colors exists. That is the statement `main` below.

Conventions.
* Vertices are `Fin n`, ordered as `v_1 < ... < v_n`; colors are `Fin d`.
* Multigraph as weights: `w i j a b` is the total weight of the edges between `i` and `j` (used only
  for `i < j`) colored `a` at `i` and `b` at `j`; a missing edge is weight `0`. Parallel edges with
  the same pair of colors enter every coloring weight only through the sum of their weights, so this
  loses no generality, and every such weight function is realized by a multigraph.
* A perfect matching of `Fin n` is a fixed-point-free involution `σ` (each `i` is matched to `σ i`).
  For a coloring `c`, the perfect matchings with inherited coloring `c` contribute, summed over the
  choice of edge for each matched pair `{i, σ i}` with `i < σ i`, exactly
  `∏_{i < σ i} w i (σ i) (c i) (c (σ i))`; this product is `0` when some pair has no edge with the
  required colors. Hence `colorWeight w c` below is the weight `w(c)` of the question.
* Sanity check: for `K_4` with `d = 3`, giving the edges of the `k`-th of its three perfect
  matchings weight `1` and color pair `(k, k)` (all other weights `0`) is monochromatic.
-/

namespace OMA.S_mo_311325

open Finset

/-- The perfect matchings of `Fin n`, as fixed-point-free involutions. -/
def perfectMatchings (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun σ => ∀ i, σ i ≠ i ∧ σ (σ i) = i

/-- The weight `w(c)` of the vertex coloring `c`: the sum, over all perfect matchings, of the
product over the matched pairs `{i, σ i}` (with `i < σ i`) of the total weight of the edges between
them that are colored `c i` at `i` and `c (σ i)` at `σ i`. -/
noncomputable def colorWeight {n d : ℕ} (w : Fin n → Fin n → Fin d → Fin d → ℂ)
    (c : Fin n → Fin d) : ℂ :=
  ∑ σ ∈ perfectMatchings n, ∏ i ∈ univ.filter (fun i => i < σ i), w i (σ i) (c i) (c (σ i))

/-- The bi-colored weighted graph `w` is monochromatic with respect to the inherited vertex
coloring: the `d` monochromatic colorings have unit weight and every other coloring cancels out. -/
def IsMonochromatic {n d : ℕ} (w : Fin n → Fin n → Fin d → Fin d → ℂ) : Prop :=
  ∀ c : Fin n → Fin d, colorWeight w c = if ∃ k, ∀ i, c i = k then 1 else 0

/-- Krenn's conjecture: for every even `n ≥ 6`, no bi-colored weighted graph on `n` vertices with
`d ≥ 3` colors is monochromatic. -/
theorem main : ∀ n d : ℕ, Even n → 6 ≤ n → 3 ≤ d →
    ¬ ∃ w : Fin n → Fin n → Fin d → Fin d → ℂ, IsMonochromatic w := by
  sorry

end OMA.S_mo_311325
