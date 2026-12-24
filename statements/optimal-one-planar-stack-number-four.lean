import Mathlib

/-!
# The four-stack conjecture for optimal 1-planar graphs

Source: S. Pupyrev, Open Problems in Linear Graph Layouts,
https://spupyrev.github.io/layoutproblems.html#stack-number-of-optimal-1-planar-graphs;
M. A. Bekos, M. Kaufmann and C. Zielke, The book embedding problem from a SAT-solving perspective,
GD 2015 (Hypothesis 7)
Problem: https://lefttosolve.com/p/optimal-one-planar-stack-number-four
Credit: @nlhoahiep

Question, as the source states it: "Prove or disprove: every optimal 1-planar graph has stack
number (book thickness) at most 4. A finite simple graph G on n≥8 vertices is optimal 1-planar if
it has exactly 4n−8 edges and a drawing in the plane in which each edge has at most one crossing.
G has a k-stack layout if there is a total order of its vertices and a partition of its edges into
at most k sets such that no set contains two edges ac and bd with a<b<c<d in the order."

Conventions:
* The graph is `G : SimpleGraph (Fin n)`; its number of edges is `G.edgeSet.ncard`.
* A drawing places the vertices at distinct points `pos v` of the plane `ℝ²` and draws each edge
  `{u, v}` (listed once, with `u < v`) as a simple arc: a map `γ u v : ℝ → ℝ²`, continuous and
  injective on `[0, 1]`, from `pos u` to `pos v`, whose interior `γ u v '' (0, 1)` passes through
  no vertex. The crossings of an edge are the points its interior shares with the interiors of
  the other edges, counted per other edge (`Set.encard`, so infinitely many shared points count as
  infinitely many crossings); "at most one crossing" bounds their total by `1`. (Arcs with a common
  endpoint meet there, but endpoints are not interior points, so they are not crossings.)
* A `k`-stack layout: an injective ranking `π : Fin n → ℕ` (the total order) and a colouring of the
  edges with `k` colours (a symmetric function of the endpoints), such that two edges `ac` and `bd`
  with `π a < π b < π c < π d` never get the same colour.

`main` states the conjecture. A counterexample (an optimal 1-planar graph with no 4-stack layout)
proves its negation.
-/

namespace OMA.S_optimal_one_planar_stack_number_four

/-- The plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- The edges of `G`, each listed once as `(u, v)` with `u < v`. -/
def edgePairs {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Fin n × Fin n) :=
  {e | e.1 < e.2 ∧ G.Adj e.1 e.2}

/-- A drawing of `G` in which each edge has at most one crossing. -/
def IsOnePlanarDrawing {n : ℕ} (G : SimpleGraph (Fin n)) (pos : Fin n → Pt)
    (γ : Fin n → Fin n → ℝ → Pt) : Prop :=
  Function.Injective pos ∧
  (∀ e ∈ edgePairs G,
    ContinuousOn (γ e.1 e.2) (Set.Icc 0 1) ∧ Set.InjOn (γ e.1 e.2) (Set.Icc 0 1) ∧
    γ e.1 e.2 0 = pos e.1 ∧ γ e.1 e.2 1 = pos e.2 ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, γ e.1 e.2 t ≠ pos w) ∧
  ∀ e ∈ edgePairs G, ∀ F : Finset (Fin n × Fin n), (↑F : Set (Fin n × Fin n)) ⊆ edgePairs G →
    e ∉ F →
      ∑ f ∈ F, (γ e.1 e.2 '' Set.Ioo 0 1 ∩ γ f.1 f.2 '' Set.Ioo 0 1).encard ≤ 1

/-- `G` is 1-planar: it has a drawing in which each edge has at most one crossing. -/
def IsOnePlanar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (pos : Fin n → Pt) (γ : Fin n → Fin n → ℝ → Pt), IsOnePlanarDrawing G pos γ

/-- `G` has a `k`-stack layout. -/
def HasStackLayout {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ (π : Fin n → ℕ) (col : Fin n → Fin n → Fin k), Function.Injective π ∧
    (∀ u v, col u v = col v u) ∧
    ∀ a b c d, G.Adj a c → G.Adj b d → π a < π b → π b < π c → π c < π d →
      col a c ≠ col b d

/-- Every optimal 1-planar graph has stack number at most `4`. -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 8 ≤ n → G.edgeSet.ncard = 4 * n - 8 → IsOnePlanar G →
      HasStackLayout G 4 := by
  sorry

end OMA.S_optimal_one_planar_stack_number_four
