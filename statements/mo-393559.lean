import Mathlib

/-!
# Closed geodesics on aspherical manifolds

Source: https://mathoverflow.net/questions/393559
Question by YHBKJ (MathOverflow), CC BY-SA.
Credit: @EHRobinson

The metric is chosen on the given smooth manifold. A nonconstant closed
geodesic may be parametrized with period one and some positive constant
speed. On a smooth Riemannian manifold such curves are exactly the periodic
curves that realize distance locally at that speed, including across the seam.
-/

namespace OMA.S_mo_393559

open Bundle Manifold
open scoped ContDiff ENNReal Topology Bundle

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold 𝓘(ℝ, Model n) ∞ M]

abbrev SmoothMetric := ContMDiffRiemannianMetric 𝓘(ℝ, Model n) ∞ (Model n)
  (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)

noncomputable def metricDistance (g : SmoothMetric n M) (x y : M) : ℝ≥0∞ :=
  letI : RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Model n) p) :=
    ⟨g.toRiemannianMetric⟩
  Manifold.riemannianEDist 𝓘(ℝ, Model n) x y

def ClosedGeodesic (g : SmoothMetric n M) (γ : ℝ → M) : Prop :=
  Continuous γ ∧ Function.Periodic γ 1 ∧
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ a ∈ Set.Ioo (t - δ) (t + δ), ∀ b ∈ Set.Ioo (t - δ) (t + δ),
        metricDistance n M g (γ a) (γ b) = ENNReal.ofReal (c * |a - b|)

/-- A free contraction through closed loops, applied to one period. -/
def Contracts {X : Type*} [TopologicalSpace X] (γ : ℝ → X) : Prop :=
  ∃ (H : unitInterval × unitInterval → X) (p : X), Continuous H ∧
    (∀ t, H (0, t) = γ (t : ℝ)) ∧ (∀ t, H (1, t) = p) ∧
    ∀ s, H (s, 0) = H (s, 1)

theorem main :
    ∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [PathConnectedSpace M] [ChartedSpace (Model n) M]
      [IsManifold 𝓘(ℝ, Model n) ∞ M],
      (∀ (x : M) (k : ℕ), 2 ≤ k → Subsingleton (HomotopyGroup.Pi k M x)) →
      ∃ g : SmoothMetric n M, ∀ γ : ℝ → M, ClosedGeodesic n M g γ → ¬ Contracts γ := by
  sorry

end OMA.S_mo_393559
