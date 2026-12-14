import Mathlib

/-!
# Normality under the universal covering projection

Source: https://mathoverflow.net/questions/87082

Let U be an open subset of the complex plane, and let π : 𝔻 → X be the
holomorphic universal covering projection of a hyperbolic Riemann surface.
If F is a normal family of holomorphic maps U → 𝔻, then the family of maps
π ∘ f for f in F is a normal family of holomorphic maps U → X.

This is the projection question at the end of the post. Normality here means that
each sequence in the family has a subsequence converging uniformly on every compact
subset of U to a holomorphic map with values in the given target. The metric on X
induces its manifold topology. The source of the cover is the open unit disk.
-/

namespace OMA.S_mo_87082

open Filter TopologicalSpace
open scoped Manifold ContDiff

def unitDisk : Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

def NormalFamily (U : Opens ℂ) {Y : Type} [MetricSpace Y] [ChartedSpace ℂ Y]
    (F : Set (U → Y)) : Prop :=
  (∀ f ∈ F, MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f) ∧
    ∀ u : ℕ → U → Y, (∀ n, u n ∈ F) →
      ∃ (s : ℕ → ℕ) (f : U → Y), StrictMono s ∧
        MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f ∧
        ∀ K : Set U, IsCompact K → TendstoUniformlyOn (u ∘ s) f atTop K

theorem main :
    ∀ (U : Opens ℂ) {X : Type} [MetricSpace X] [ChartedSpace ℂ X]
      [ConnectedSpace X] [IsManifold 𝓘(ℂ, ℂ) ω X]
      (π : unitDisk → X), IsCoveringMap π →
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) π →
      ∀ F : Set (U → unitDisk), NormalFamily U F →
        NormalFamily U ((fun f : U → unitDisk => π ∘ f) '' F) := by
  sorry

end OMA.S_mo_87082
