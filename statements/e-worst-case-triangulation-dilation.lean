import Mathlib

/-!
# Worst-case dilation of minimum-dilation triangulations (1.44116 vs 1.5949)

Source: S. P. Fekete, P. Keldenich and M. Perk, Exact algorithms for minimum dilation
triangulation, SoCG 2025, https://arxiv.org/abs/2502.18189 (conjecture in the conclusion and
Appendix C); upper bound 1.5949 from the stretch of Delaunay triangulations, arXiv 2609.07979.
Problem: https://lefttosolve.com/cs/p/e-worst-case-triangulation-dilation
Credit: @nlhoahiep

Question, as the source states it: "For a finite planar point set P let δ(P) be the least dilation
(max over pairs of shortest-path length / Euclidean distance) of a triangulation of P. Determine
δ* = sup_P δ(P). [...] Conjecture (Fekete–Keldenich–Perk): δ* equals the regular-n-gon limit, in
[1.44116, 1.4482]." The paper's own words: "we conjecture that the asymptotic dilation for regular
n-gons corresponds to the worst-case dilation for general point sets".

Conventions:
* Points live in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`; a point set is a finite set `P`.
* A plane straight-line graph on `P` is a set `E` of ordered pairs of distinct points of `P` (an
  edge and its reverse are the same segment) such that no point of `P` lies on an edge other than
  its endpoints, and two edges that are not the same segment meet at most in a common endpoint.
  A triangulation is a maximal one ("a maximal crossing-free graph on P", as in the paper): every
  segment between two points of `P` that can be added keeping the graph plane is already an edge.
* The length of a path is the sum of the Euclidean lengths of its edges; `pathLength E u v` is the
  least length of a walk from `u` to `v` along edges (walks have finitely many shortest
  representatives, so the infimum is attained). The dilation of a triangulation is the largest
  ratio `pathLength E u v / ‖u - v‖` over pairs of distinct points of `P`, and `δ(P)` (`mdt P`) is
  the least dilation of a triangulation of `P`. (For `|P| ≤ 1` there is no pair, and the value `0`
  given to the empty supremum affects nothing below.)
* The regular `n`-gon is the set of points `(cos (2πk/n), sin (2πk/n))`, `k < n`; dilation is scale
  and rotation invariant, so its size and position do not matter.
* The conjecture says that the regular `n`-gon values converge and that their limit `c` is
  `δ* = sup_P δ(P)`. As every regular `n`-gon is itself a point set, `δ* ≥ c` holds once the limit
  exists, so the conjecture is equivalent to: the limit `c` exists and `δ(P) ≤ c` for every finite
  `P`. This is how `main` states it (no supremum, hence no junk value of `sSup`).

`main` states the conjecture, the answer the source proposes for `δ*`. Its negation (the limit does
not exist, or some point set beats it) disproves it.
-/

namespace OMA.S_e_worst_case_triangulation_dilation

open Filter Topology

/-- Points of the Euclidean plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- `E` is a plane straight-line graph on `P`: edges join distinct points of `P`, no point of `P`
lies inside an edge, and two edges that are not the same segment share at most an endpoint. -/
def IsPlaneGraph (P : Set Pt) (E : Set (Pt × Pt)) : Prop :=
  (∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P ∧ e.1 ≠ e.2) ∧
  (∀ e ∈ E, ∀ w ∈ P, w ≠ e.1 → w ≠ e.2 → w ∉ segment ℝ e.1 e.2) ∧
  (∀ e ∈ E, ∀ f ∈ E, s(e.1, e.2) ≠ s(f.1, f.2) →
    ∀ p ∈ segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2, (p = e.1 ∨ p = e.2) ∧ (p = f.1 ∨ p = f.2))

/-- `E` is a triangulation of `P`: a maximal plane straight-line graph on `P`. -/
def IsTriangulation (P : Set Pt) (E : Set (Pt × Pt)) : Prop :=
  IsPlaneGraph P E ∧
    ∀ u ∈ P, ∀ v ∈ P, u ≠ v → IsPlaneGraph P (insert (u, v) E) → (u, v) ∈ E ∨ (v, u) ∈ E

/-- The least length of a walk from `u` to `v` along the edges of `E`. -/
noncomputable def pathLength (E : Set (Pt × Pt)) (u v : Pt) : ℝ :=
  sInf {L | ∃ l : List Pt, l.head? = some u ∧ l.getLast? = some v ∧
    List.IsChain (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) l ∧
    L = ((l.zip l.tail).map (fun q => dist q.1 q.2)).sum}

/-- The dilation of the graph `E` on `P`: the largest ratio of path length to distance over pairs
of distinct points. -/
noncomputable def dilation (P : Set Pt) (E : Set (Pt × Pt)) : ℝ :=
  sSup {r | ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ r = pathLength E u v / dist u v}

/-- `δ(P)`: the least dilation of a triangulation of `P`. -/
noncomputable def mdt (P : Set Pt) : ℝ :=
  sInf {r | ∃ E, IsTriangulation P E ∧ r = dilation P E}

/-- The vertices of the regular `n`-gon inscribed in the unit circle. -/
def regularPolygon (n : ℕ) : Set Pt :=
  {p | ∃ k < n, p = !₂[Real.cos (2 * Real.pi * k / n), Real.sin (2 * Real.pi * k / n)]}

/-- Fekete–Keldenich–Perk: the minimum dilation of the regular `n`-gon converges, and its limit
bounds the minimum dilation of every finite point set (so it is the worst case `δ*`). -/
theorem main :
    ∃ c : ℝ, Tendsto (fun n => mdt (regularPolygon n)) atTop (𝓝 c) ∧
      ∀ P : Set Pt, P.Finite → mdt P ≤ c := by
  sorry

end OMA.S_e_worst_case_triangulation_dilation
