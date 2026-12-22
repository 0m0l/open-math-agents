import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Are random polytopes expanders?

Source: https://mathoverflow.net/questions/503252 (Brayden)

Let `P(X) = {x ∈ ℝⁿ : x · Xᵢ ≤ 1 for all i < N}` be the random polyhedron formed by
intersecting `N` independent standard Gaussian halfspaces `X₀, ..., X_{N-1} ~ N(0, Iₙ)`
in `ℝⁿ`, and let `G(P(X))` be the 1-skeleton graph on the extreme points (vertices) of
`P(X)` with edges given by the 1-dimensional faces of `P(X)`. Following the high-dimensional
superlinear formulation (`n → ∞`, `N / n → ∞`) discussed on the question page, `main` asks
whether there exist absolute expansion parameters `ε ∈ (0, 1 / 2]` and `c > 0` such that
along every sequence `(n_k, N_k)` with `n_k ≥ 2`, `n_k → ∞`, and `N_k / n_k → ∞`, the
1-skeleton `G(P(X))` is infinitely often a finite nontrivial `(ε, c)`-vertex expander with
probability at least `1 / 2`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace OMA.S_mo_503252

/-- Standard Euclidean inner product on `Fin n → ℝ`. -/
def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, x k * y k

/-- Halfspace polyhedron `P(X) = {x ∈ ℝⁿ : x · Xᵢ ≤ 1 for all i < N}`. -/
def halfspacePolytope {n N : ℕ} (X : Fin N → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin N, dot x (X i) ≤ 1}

/-- Extreme point (vertex) of a polyhedron `P`. -/
def IsVertex {n : ℕ} (P : Set (Fin n → ℝ)) (v : Fin n → ℝ) : Prop :=
  v ∈ P ∧ ∀ x ∈ P, ∀ y ∈ P, ∀ t : ℝ, 0 < t → t < 1 →
    t • x + (1 - t) • y = v → x = v ∧ y = v

/-- Edge (1-dimensional face) of a polyhedron `P`. -/
def IsEdge {n : ℕ} (P : Set (Fin n → ℝ)) (u v : Fin n → ℝ) : Prop :=
  IsVertex P u ∧ IsVertex P v ∧ u ≠ v ∧
    ∀ x ∈ P, ∀ y ∈ P, ∀ t : ℝ, 0 < t → t < 1 →
      t • x + (1 - t) • y ∈ segment ℝ u v → x ∈ segment ℝ u v ∧ y ∈ segment ℝ u v

/-- The vertex set `V(P)` of `P`. -/
def vertexSet {n : ℕ} (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {v | IsVertex P v}

/-- The 1-skeleton simple graph `G(P)` on `vertexSet P`. -/
def skeletonGraph {n : ℕ} (P : Set (Fin n → ℝ)) : SimpleGraph (vertexSet P) where
  Adj u v := IsEdge P u.1 v.1
  symm := ⟨fun u v h =>
    ⟨h.2.1, h.1, h.2.2.1.symm, fun x hx y hy t ht0 ht1 hm =>
      ⟨segment_symm ℝ u.1 v.1 ▸ (h.2.2.2 x hx y hy t ht0 ht1 (segment_symm ℝ v.1 u.1 ▸ hm)).1,
       segment_symm ℝ u.1 v.1 ▸ (h.2.2.2 x hx y hy t ht0 ht1 (segment_symm ℝ v.1 u.1 ▸ hm)).2⟩⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

/-- Outer vertex boundary of `S` in a finite simple graph `G`. -/
noncomputable def vertexBoundary {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : Finset V :=
  (Set.toFinite {w : V | w ∉ S ∧ ∃ u ∈ S, G.Adj u w}).toFinset

/-- `(ε, c)`-vertex expansion of a finite simple graph `G`. -/
def IsVertexExpander {V : Type*} [Fintype V] (G : SimpleGraph V) (ε c : ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → (S.card : ℝ) ≤ ε * (Fintype.card V : ℝ) →
    c * (S.card : ℝ) ≤ ((vertexBoundary G S).card : ℝ)

/-- Polyhedron `P` has a finite nontrivial vertex set and `(ε, c)`-vertex-expanding skeleton. -/
def IsPolytopeExpander {n : ℕ} (P : Set (Fin n → ℝ)) (ε c : ℝ) : Prop :=
  ∃ hfin : (vertexSet P).Finite,
    (1 : ℝ) ≤ ε * (@Fintype.card (vertexSet P) hfin.fintype : ℝ) ∧
      @IsVertexExpander (vertexSet P) hfin.fintype (skeletonGraph P) ε c

/-- Joint law of `N` independent standard Gaussian vectors `N(0, Iₙ)` in `ℝⁿ`. -/
noncomputable def gaussianMeasure (n N : ℕ) : Measure (Fin N → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin n => gaussianReal 0 1))

/-- Uniform high-dimensional superlinear vertex expansion for the 1-skeleton graphs of
Gaussian random halfspace polytopes (MathOverflow 503252). -/
theorem main :
    ∃ ε c : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < c ∧
      ∀ nSeq NSeq : ℕ → ℕ,
        (∀ k, 2 ≤ nSeq k) →
        Tendsto nSeq atTop atTop →
        Tendsto (fun k => (NSeq k : ℝ) / (nSeq k : ℝ)) atTop atTop →
        ∃ᶠ k in atTop,
          (1 / 2 : ℝ≥0∞) ≤ gaussianMeasure (nSeq k) (NSeq k)
            {X | IsPolytopeExpander (halfspacePolytope X) ε c} := by
  sorry

end OMA.S_mo_503252
