import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Connectedness of the space of negatively curved metrics on a closed 3-manifold

Graham Smith, MathOverflow 483679
https://mathoverflow.net/questions/483679

The question concerns smooth metrics on the fixed manifold, with the smooth topology.
The local midpoint comparison in curvature `-a²` expresses a sectional-curvature
upper bound. Compactness makes strict negativity equivalent to some such bound with
`a > 0`. The comparison is applied in small balls for the Riemannian distance.

Negative metrics on a compact manifold form an open subset of the topological vector
space of smooth symmetric two-tensors. Its components are exactly the sets of metrics
reachable by finite chains of linear segments in that open subset. This gives the
connectedness question whenever the space is nonempty.

Formalized by Codex for Alienchisel.
-/

open Bundle
open scoped Bundle ContDiff Manifold

namespace OMA.S_mo_483679

universe u

abbrev E := EuclideanSpace ℝ (Fin 3)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]

abbrev SmoothMetric :=
  ContMDiffRiemannianMetric (𝓡 3) ∞ E (fun x : M ↦ TangentSpace (𝓡 3) x)

noncomputable def riemannianDistance (g : SmoothMetric (M := M)) (x y : M) : ℝ :=
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (𝓡 3) p) := ⟨g.toRiemannianMetric⟩
  (Manifold.riemannianEDist (𝓡 3) x y).toReal

/-- The hyperbolic median formula tests the upper curvature bound locally. -/
def NegativeSectionalCurvature (g : SmoothMetric (M := M)) : Prop :=
  let d := riemannianDistance g
  ∃ a : ℝ, 0 < a ∧ ∀ p : M, ∃ r : ℝ, 0 < r ∧
    ∀ x y : M, d p x < r → d p y < r →
      ∃ m : M, d x m = d x y / 2 ∧ d y m = d x y / 2 ∧
        ∀ z : M, d p z < r →
          2 * Real.cosh (a * (d x y / 2)) * Real.cosh (a * d z m) ≤
            Real.cosh (a * d z x) + Real.cosh (a * d z y)

abbrev NegativeMetric := {g : SmoothMetric (M := M) // NegativeSectionalCurvature g}

/-- The entire linear segment between the two tensors consists of negative metrics. -/
def negativeSegment (g h : NegativeMetric (M := M)) : Prop :=
  ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → ∃ k : NegativeMetric (M := M),
    ∀ (x : M) (v w : TangentSpace (𝓡 3) x),
      k.val.inner x v w = (1 - t) * g.val.inner x v w + t * h.val.inner x v w

theorem main : ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
    (g h : NegativeMetric (M := M)), Relation.ReflTransGen negativeSegment g h := by
  sorry

end OMA.S_mo_483679
