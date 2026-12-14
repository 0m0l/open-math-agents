import Mathlib

/-!
# Projective vs conformal Lichnerowicz conjecture

Source: https://mathoverflow.net/questions/488481

This is the independent question whether a connected group of projective transformations of a
closed connected pseudo-Riemannian manifold outside the finite sphere quotients must preserve a
metric in the projective class. The counterexample is Lorentzian and has a flat affine atlas.
The constant metric in those charts is the standard form of signature (2,1). Compatibility of
the actual chart transitions constructs the metric, and affinely parametrized geodesics are
locally the straight lines in these flat charts. The action preserves even these parametrized
geodesics. Infinite fundamental group excludes a finite quotient of the 3-sphere.

An invariant smooth pseudo-Riemannian metric gives, at each point, a nondegenerate symmetric
bilinear form on the tangent space preserved by the differential of the action. The conclusion
rules out even such a field without a smoothness requirement.
-/

namespace OMA.S_mo_488481

open Filter Set Topology
open scoped Manifold ContDiff

abbrev Space := ℝ × ℝ × ℝ

def lorentzForm (u v : Space) : ℝ :=
  u.1 * v.2.2 + u.2.1 * v.2.1 + u.2.2 * v.1

/-- Transitions between the given charts are locally affine and preserve the constant
Lorentz metric. -/
def HasFlatLorentzAtlas (M : Type) [TopologicalSpace M] [ChartedSpace Space M] : Prop :=
  ∀ e ∈ atlas Space M, ∀ f ∈ atlas Space M, ∀ x ∈ (e.symm.trans f).source,
    ∃ (A : Space →L[ℝ] Space) (b : Space),
      (↑(e.symm.trans f) : Space → Space) =ᶠ[nhds x] (fun y => A y + b) ∧
      ∀ u v, lorentzForm (A u) (A v) = lorentzForm u v

/-- For the constant-coefficient metric in the affine charts, the Levi-Civita geodesic
equation is the equation for an affine line. -/
def GeodesicNear {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    (γ : ℝ → M) (t : ℝ) : Prop :=
  ∃ e ∈ atlas Space M, ∃ a v : Space,
    ∀ᶠ s in nhds t, γ s ∈ e.source ∧ e (γ s) = a + s • v

def HasInvariantMetricForms {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    (Φ : ℝ × M → M) : Prop :=
  ∃ B : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Space) x),
    (∀ x u v, B x u v = B x v u) ∧
    (∀ x u, (∀ v, B x u v = 0) → u = 0) ∧
    ∀ t x u v, B (Φ (t, x))
        (mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) (fun y => Φ (t, y)) x u)
        (mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) (fun y => Φ (t, y)) x v) = B x u v

theorem main :
    ∃ (M : Type) (topology : TopologicalSpace M),
      letI : TopologicalSpace M := topology
      ∃ charts : ChartedSpace Space M,
        letI : ChartedSpace Space M := charts
        ∃ (x : M) (Φ : ℝ × M → M),
          CompactSpace M ∧ T2Space M ∧ SecondCountableTopology M ∧ ConnectedSpace M ∧
          IsManifold 𝓘(ℝ, Space) ∞ M ∧ Infinite (FundamentalGroup M x) ∧
          HasFlatLorentzAtlas M ∧
          ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space)) 𝓘(ℝ, Space) ∞ Φ ∧
          (∀ y, Φ (0, y) = y) ∧ (∀ s t y, Φ (s + t, y) = Φ (s, Φ (t, y))) ∧
          (∀ (γ : ℝ → M) s t, GeodesicNear γ t → GeodesicNear (fun r => Φ (s, γ r)) t) ∧
          ¬ HasInvariantMetricForms Φ := by
  sorry

end OMA.S_mo_488481
