import Mathlib

/-!
# MathOverflow 269913: volume entropy and Hausdoff dimension

Source: https://mathoverflow.net/questions/269913
Credit: @YevhenDiachenko0

The asker takes a metric space `Z`, a hyperbolic approximation `X = hyp_{r₀}(Z)` and a vertex
`x₀ ∈ X`, notices `lim_{r → ∞} (1/r) log_{1/r₀} vol(B_r(x₀)) = dim_H(Z)` and asks whether this is
generally true. Hyperbolic approximation as in Buyalo–Schroeder (Elements of Asymptotic Geometry,
Sect. 6.1): fix `0 < r₀ ≤ 1/6`; for every `k : ℤ` choose a maximal `r₀^k`-separated set `V k ⊆ Z`;
the vertices are the pairs `(k, v)` with `v ∈ V k` (disjoint union of the levels), the vertex
`(k, v)` carries the ball `B(v, 2 r₀^k)`; two distinct vertices are joined by an edge iff they lie on
the same level and their closed balls of radius `2 r₀^k` meet, or they lie on neighbouring levels
`k, k+1` and the (open) ball of the upper level `k+1` is contained in the ball of the lower level `k`.
`B_r(x₀)` is the set of vertices reachable from `x₀` within combinatorial graph distance `≤ r`,
`vol` is its number of vertices (`Set.ncard`), `r → ∞` through the reals, and the equality is read
in `ℝ≥0∞` (the real quantity is mapped by `ENNReal.ofReal`; `dimH` is Mathlib's Hausdorff
dimension of `Z`). The statement asserts the equality for every metric space, every admissible
choice of the levels and every base vertex.
-/

namespace OMA.S_mo_269913

open Filter Topology

/-- `V` is a maximal `ρ`-separated subset of `Z`. -/
def IsMaxSep {Z : Type} [MetricSpace Z] (ρ : ℝ) (V : Set Z) : Prop :=
  (∀ x ∈ V, ∀ y ∈ V, x ≠ y → ρ ≤ dist x y) ∧
    ∀ W : Set Z, V ⊆ W → (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ρ ≤ dist x y) → W = V

/-- Vertices of the hyperbolic approximation: a level `k` and a point of `V k`. -/
abbrev Vert {Z : Type} (V : ℤ → Set Z) : Type := Σ k : ℤ, V k

/-- Edge relation before symmetrisation: horizontal edges, and vertical edges from a vertex of
level `k` to a vertex of level `k + 1` whose ball is contained in its ball. -/
def edgeRel {Z : Type} [MetricSpace Z] (r₀ : ℝ) (V : ℤ → Set Z) (p q : Vert V) : Prop :=
  (p.1 = q.1 ∧ (Metric.closedBall (p.2 : Z) (2 * r₀ ^ p.1) ∩
      Metric.closedBall (q.2 : Z) (2 * r₀ ^ q.1)).Nonempty) ∨
  (q.1 = p.1 + 1 ∧ Metric.ball (q.2 : Z) (2 * r₀ ^ q.1) ⊆ Metric.ball (p.2 : Z) (2 * r₀ ^ p.1))

/-- The hyperbolic approximation graph. -/
def hypGraph {Z : Type} [MetricSpace Z] (r₀ : ℝ) (V : ℤ → Set Z) : SimpleGraph (Vert V) :=
  SimpleGraph.fromRel (edgeRel r₀ V)

/-- `vol (B_R(x₀))`: the number of vertices reachable from `x₀` at graph distance at most `R`. -/
noncomputable def vol {Z : Type} [MetricSpace Z] (r₀ : ℝ) (V : ℤ → Set Z) (x₀ : Vert V)
    (R : ℝ) : ℝ :=
  ({p : Vert V | (hypGraph r₀ V).Reachable x₀ p ∧ ((hypGraph r₀ V).dist x₀ p : ℝ) ≤ R}.ncard : ℝ)

theorem main :
    ∀ (Z : Type) [MetricSpace Z] (r₀ : ℝ), 0 < r₀ → r₀ ≤ 1 / 6 →
      ∀ (V : ℤ → Set Z), (∀ k : ℤ, IsMaxSep (r₀ ^ k) (V k)) → ∀ x₀ : Vert V,
        Tendsto (fun R : ℝ => ENNReal.ofReal ((1 / R) * Real.logb (1 / r₀) (vol r₀ V x₀ R)))
          atTop (𝓝 (dimH (Set.univ : Set Z))) := by
  sorry

end OMA.S_mo_269913
