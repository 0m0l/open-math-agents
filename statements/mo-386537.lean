import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Stability of minimizing geodesics does not imply geodesic convexity

Source: https://mathoverflow.net/questions/386537
Reference: https://arxiv.org/abs/2105.08998
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The smooth surface of Example 4.1 satisfies the minimal limit
geodesic segment property without being geodesically convex.
Theorem 2.8 gives the reverse implication on smooth Riemannian
manifolds. All segments are affinely parametrized on [0,1].
-/

namespace OMA.S_mo_386537

open Filter Bundle Manifold
open scoped Manifold ContDiff Topology

abbrev Interval := Set.Icc (0 : ℝ) 1
abbrev Coord (d : ℕ) := EuclideanSpace ℝ (Fin d)

def leftEnd : Interval := ⟨0, by norm_num⟩
def rightEnd : Interval := ⟨1, by norm_num⟩

def minimizing {M : Type*} [MetricSpace M] (p q : M) (γ : Interval → M) : Prop :=
  γ leftEnd = p ∧ γ rightEnd = q ∧
    ∀ s t : Interval, dist (γ s) (γ t) = dist (s : ℝ) (t : ℝ) * dist p q

def geodesicallyConvex (M : Type*) [MetricSpace M] : Prop :=
  ∀ p q : M, ∃ γ : Interval → M, minimizing p q γ

def minimalLimitProperty (M : Type*) [MetricSpace M] : Prop :=
  ∀ (γ : ℕ → Interval → M) (p q : M),
    (∀ n, minimizing (γ n leftEnd) (γ n rightEnd) (γ n)) →
    Tendsto (fun n => γ n leftEnd) atTop (𝓝 p) →
    Tendsto (fun n => γ n rightEnd) atTop (𝓝 q) →
    ∃ (indices : ℕ → ℕ) (limit : Interval → M), StrictMono indices ∧
      minimizing p q limit ∧ TendstoUniformly (γ ∘ indices) limit atTop

def hasSmoothRiemannianStructure (d : ℕ) (M : Type*) [MetricSpace M] : Prop :=
  ∃ charts : ChartedSpace (Coord d) M,
    letI := charts
    ∃ smooth : IsManifold 𝓘(ℝ, Coord d) ∞ M,
      letI := smooth
      ∃ g : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Coord d) x),
        letI := g
        IsContMDiffRiemannianBundle 𝓘(ℝ, Coord d) ∞ (Coord d)
          (fun x : M => TangentSpace 𝓘(ℝ, Coord d) x) ∧
        IsRiemannianManifold 𝓘(ℝ, Coord d) M

theorem main :
    (∃ (M : Type) (metric : MetricSpace M),
      letI := metric
      ConnectedSpace M ∧ SecondCountableTopology M ∧
        hasSmoothRiemannianStructure 2 M ∧ minimalLimitProperty M ∧
        ¬ geodesicallyConvex M) ∧
    (∀ (d : ℕ) (M : Type) [MetricSpace M] [ConnectedSpace M]
      [SecondCountableTopology M], hasSmoothRiemannianStructure d M →
        geodesicallyConvex M → minimalLimitProperty M) := by
  sorry

end OMA.S_mo_386537
