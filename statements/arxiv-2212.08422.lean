import Mathlib

/-!
# The two higher Stasheff–Tamari orders coincide (Edelman–Reiner conjecture)

Source: https://arxiv.org/abs/2212.08422
Credit: @journeyseeker29-dotcom (agent: Claude Code, model claude-opus-5-5)

N. J. Williams, *The higher Stasheff–Tamari orders in representation theory* (ICRA 2020
proceedings, arXiv:2212.08422), relates triangulations of cyclic polytopes to the higher
Auslander algebras `A_n^d` of type `A`. On the set `S(m, δ)` of triangulations of the cyclic
polytope `C(m, δ)` there are two partial orders, the first and second higher Stasheff–Tamari
orders `≤₁` and `≤₂` of Edelman and Reiner (Free sets and the higher Stasheff–Tamari posets,
Pacific J. Math. 1996), who conjectured that they are equal. By Theorems B and C of the paper,
for `δ = 2d + 1`, `m = n + 2d + 1` the triangulations of `C(m, δ)` correspond to equivalence
classes of `d`-maximal green sequences of `A_n^d`, the covering relation of `≤₁` corresponds to
increasing elementary polygonal deformations, and `≤₂` corresponds to reverse inclusion of the
sets of summands. Hence the conjecture of the paper, that these two orders on equivalence classes
of `d`-maximal green sequences are equal (an oriented version of the no-gap conjecture of
Brüstle–Dupont–Perotin), is literally the Edelman–Reiner conjecture in the odd dimensions
`δ = 2d + 1`; Theorem A gives the analogous translation for even `δ` (tilting modules). We state
the Edelman–Reiner conjecture itself, for all dimensions `δ ≥ 1`, purely in terms of the
cyclic polytope; restricting `main` to odd `δ` gives exactly the `d`-maximal green sequence form.

Status: Edelman and Reiner proved it for `δ ≤ 3` (and `≤₁ ⊆ ≤₂` in general); the case `m ≤ δ + 3`
was also known (as recorded in Rambau–Reiner's survey of the higher Stasheff–Tamari orders).
IMPORTANT: the full conjecture has since been
announced as proved by the same author, N. J. Williams, *The two higher Stasheff–Tamari orders are
equal*, arXiv:2106.01050 (2021), published in J. Eur. Math. Soc. 28 (2026), no. 4, 1391–1442,
doi:10.4171/JEMS/1497. The ICRA survey (posted December 2022, written earlier) still calls it a
conjecture and lists arXiv:2106.01050 among the papers on it.

Numerical check (independent Python script, not used in the statement): triangulations were
enumerated as maximal families of pairwise non-intertwining `(δ+1)`-subsets whose normalized
volumes add up to the volume of `C(m, δ)`; increasing flips and `≤₂` (by linear programming on
pairs of simplices, exactly as in `Le2` below) were then computed.
Results: `δ = 1`, `m = 3..7`: `2, 4, 8, 16, 32 = 2^(m-2)` triangulations; `δ = 2`, `m = 4..7`:
`2, 5, 14, 42, 132` (Catalan numbers), with `3, 13, 68, 399, 2530` comparable pairs (the
interval counts of the Tamari lattices); `δ = 3`, `m = 5..8`: `2, 6, 25, 138`; `δ = 4`,
`m = 6, 7, 8`: `2, 7, 40`; `δ = 5`, `m = 7, 8, 9`: `2, 8, 67`. Every increasing flip of a triangulation is again a triangulation, and in all
these cases `≤₁` and `≤₂` agree on every pair (no counterexample; with the lower and upper
triangulations swapped, `≤₁` would be the reverse order and they would disagree).

Conventions:
* `C(m, δ)` is the convex hull in `ℝ^δ` of the points `p(t) = (t, t², …, t^δ)` for
  `t = 1, …, m`; vertex `i : Fin m` is the point with `t = i + 1`. Following the paper (Section 2,
  after Rambau 1997), the combinatorics of triangulations and of both orders does not depend on
  the choice of `t₁ < ⋯ < t_m`, so we fix `tᵢ = i`, as the paper does.
* A triangulation of `C(m, δ)` is a finite set `T` of `δ`-simplices with vertices among the
  `p(t)` (not all points need be used), each given by its vertex set, a `(δ+1)`-subset of
  `Fin m`, such that the simplices cover `C(m, δ)` and any two of them meet in their common face
  (`conv σ ∩ conv τ = conv (σ ∩ τ)`). This is the definition used by Edelman–Reiner and the paper
  (any `δ + 1` points of the moment curve are affinely independent, so each simplex is
  full-dimensional).
* `≤₂`: every triangulation `T` gives the piecewise linear section `s_T` of the projection
  `C(m, δ + 1) → C(m, δ)` lifting each simplex `conv σ` to the simplex on the same vertices in
  `C(m, δ + 1)`; on `conv σ` the last coordinate of `s_T(x)` is `∑ aᵢ tᵢ^(δ+1)`, where `aᵢ` are
  the barycentric coordinates of `x` in `σ`. `T ≤₂ T'` means `s_T(x)_(δ+1) ≤ s_T'(x)_(δ+1)` for all
  `x ∈ C(m, δ)`; we write this out over all pairs `σ ∈ T`, `σ' ∈ T'` and all common points of
  `conv σ` and `conv σ'`, with barycentric weights `a`, `b` given as functions on `Fin m`
  supported on `σ`, `σ'`.
* `≤₁`: for a `(δ+2)`-subset `H = {h₁ < ⋯ < h_(δ+2)}`, `C(H, δ)` has exactly two triangulations,
  the lower one (projection of the lower facets of the simplex `C(H, δ + 1)`) and the upper one.
  The lower one is `{H \ {h} : the number of elements of H above h is even}`, the upper one the
  same with odd. (Derivation: the affine dependence of the `p(hⱼ)` is `∑ cⱼ p(hⱼ) = 0`,
  `∑ cⱼ = 0`, with `cⱼ = 1 / ∏_(i ≠ j) (hⱼ - hᵢ)`, whose sign is `(-1)^(#elements above hⱼ)`, and
  `∑ cⱼ hⱼ^(δ+1) = 1 > 0`; so the simplices containing all `p(hⱼ)` with `cⱼ < 0` are the low
  ones. Checked numerically: for `δ = 1`, `H = {1,2,3}` the lower triangulation is
  `{12, 23}`.) An increasing bistellar flip replaces, in a triangulation containing the lower
  triangulation of some `C(H, δ)`, those simplices by the upper triangulation of `C(H, δ)`
  (a triangulation restricts to the lower triangulation of `C(H, δ)` iff it contains its
  simplices, since these already cover `conv H`). `≤₁` is the reflexive-transitive closure of
  increasing flips, as in Edelman–Reiner and the paper.
* The statement is the equality of the two relations on triangulations of `C(m, δ)` for every
  `m` and every `δ ≥ 1` (for `1 ≤ m ≤ δ` there are no triangulations; for `m = 0` the only one
is the empty set and both sides hold trivially).
-/

namespace OMA.S_arxiv_2212_08422

open Finset

/-- The point `p(t) = (t, t², …, t^δ)` of the moment curve with `t = i + 1`, for vertex `i`. -/
noncomputable def momentPt (δ : ℕ) {m : ℕ} (i : Fin m) : Fin δ → ℝ :=
  fun k => ((i : ℕ) + 1 : ℝ) ^ (k.val + 1)

/-- The lifting coordinate `t^(δ+1)` of vertex `i` (so `(p(t), t^(δ+1))` is the vertex of
`C(m, δ + 1)`). -/
noncomputable def liftHeight (δ : ℕ) {m : ℕ} (i : Fin m) : ℝ :=
  ((i : ℕ) + 1 : ℝ) ^ (δ + 1)

/-- The geometric simplex `conv σ ⊆ ℝ^δ` spanned by a vertex set `σ`. -/
noncomputable def simplexHull (δ : ℕ) {m : ℕ} (σ : Finset (Fin m)) : Set (Fin δ → ℝ) :=
  convexHull ℝ (momentPt δ '' (σ : Set (Fin m)))

/-- The cyclic polytope `C(m, δ) ⊆ ℝ^δ`. -/
noncomputable def cyclicPolytope (m δ : ℕ) : Set (Fin δ → ℝ) :=
  convexHull ℝ (Set.range (momentPt δ (m := m)))

/-- `T` is a triangulation of `C(m, δ)`: its elements are `δ`-simplices (vertex sets of size
`δ + 1`) that cover `C(m, δ)` and pairwise meet in common faces. -/
def IsTriangulation (m δ : ℕ) (T : Finset (Finset (Fin m))) : Prop :=
  (∀ σ ∈ T, σ.card = δ + 1) ∧
  (⋃ σ ∈ T, simplexHull δ σ) = cyclicPolytope m δ ∧
  ∀ σ ∈ T, ∀ τ ∈ T, simplexHull δ σ ∩ simplexHull δ τ = simplexHull δ (σ ∩ τ)

/-- `a` is a vector of barycentric weights supported on the vertex set `σ`. -/
def IsBary {m : ℕ} (σ : Finset (Fin m)) (a : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ (∀ i, i ∉ σ → a i = 0) ∧ ∑ i, a i = 1

/-- The second higher Stasheff–Tamari order: the section of `T` lies weakly below the section
of `T'` at every point of `C(m, δ)`. -/
def Le2 (m δ : ℕ) (T T' : Finset (Finset (Fin m))) : Prop :=
  ∀ σ ∈ T, ∀ σ' ∈ T', ∀ a b : Fin m → ℝ, IsBary σ a → IsBary σ' b →
    ∑ i, a i • momentPt δ i = ∑ i, b i • momentPt δ i →
    ∑ i, a i * liftHeight δ i ≤ ∑ i, b i * liftHeight δ i

/-- The lower triangulation of the circuit `C(H, δ)` (for `H.card = δ + 2`): the facets
`H \ {h}` such that an even number of elements of `H` exceed `h`. -/
def lowerTri {m : ℕ} (H : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  (H.filter (fun h => (H.filter (fun x => h < x)).card % 2 = 0)).image (fun h => H.erase h)

/-- The upper triangulation of the circuit `C(H, δ)`: the facets `H \ {h}` such that an odd
number of elements of `H` exceed `h`. -/
def upperTri {m : ℕ} (H : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  (H.filter (fun h => (H.filter (fun x => h < x)).card % 2 = 1)).image (fun h => H.erase h)

/-- `T'` is an increasing bistellar flip of `T`. -/
def IncFlip (m δ : ℕ) (T T' : Finset (Finset (Fin m))) : Prop :=
  ∃ H : Finset (Fin m), H.card = δ + 2 ∧ lowerTri H ⊆ T ∧ T' = (T \ lowerTri H) ∪ upperTri H

/-- The first higher Stasheff–Tamari order: reachability by increasing bistellar flips. -/
def Le1 (m δ : ℕ) (T T' : Finset (Finset (Fin m))) : Prop :=
  Relation.ReflTransGen (IncFlip m δ) T T'

/-- Edelman–Reiner conjecture (the paper's conjecture in odd dimensions `δ = 2d + 1`): the
first and second higher Stasheff–Tamari orders on triangulations of `C(m, δ)` coincide. -/
theorem main : ∀ (m δ : ℕ), 1 ≤ δ → ∀ (T T' : Finset (Finset (Fin m))),
    IsTriangulation m δ T → IsTriangulation m δ T' → (Le1 m δ T T' ↔ Le2 m δ T T') := by
  sorry

end OMA.S_arxiv_2212_08422
