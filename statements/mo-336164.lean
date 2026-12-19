import Mathlib

/-!
# Uniqueness of a maximum-volume isometric embedding of a Riemannian sphere

Source: https://mathoverflow.net/questions/336164
Credit: @shingokmg

An isometric embedding preserves intrinsic curve lengths. The enclosed volume is
the Lebesgue volume of the bounded component of the complement. The question asks
about uniqueness when a maximum is attained. Congruence refers to the embedded
surfaces as subsets of Euclidean space, including rigid motions that reverse orientation.
-/

namespace OMA.S_mo_336164

open MeasureTheory Topology Bundle
open scoped Manifold Bundle ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Ambient := EuclideanSpace ℝ (Fin 3)

/-- An embedding that preserves the length of every continuous curve. -/
def IsLengthPreservingEmbedding {M : Type*} [EMetricSpace M] (f : M → Ambient) : Prop :=
  IsEmbedding f ∧
    ∀ γ : ℝ → M, ContinuousOn γ (Set.Icc 0 1) →
      eVariationOn (f ∘ γ) (Set.Icc 0 1) = eVariationOn γ (Set.Icc 0 1)

/-- For an embedded sphere, the bounded components give exactly the enclosed region. -/
noncomputable def enclosedVolume (S : Set Ambient) : ℝ≥0∞ :=
  volume {x ∈ Sᶜ | Bornology.IsBounded (connectedComponentIn Sᶜ x)}

theorem main :
    ∀ (M : Type) [EMetricSpace M] [ChartedSpace Plane M]
      [IsManifold (𝓘(ℝ, Plane)) ⊤ M]
      [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, Plane)) x)]
      [IsContMDiffRiemannianBundle (𝓘(ℝ, Plane)) ⊤ Plane
        (fun x : M => TangentSpace (𝓘(ℝ, Plane)) x)]
      [IsRiemannianManifold (𝓘(ℝ, Plane)) M],
      Nonempty (M ≃ₜ Metric.sphere (0 : Ambient) 1) →
      ∀ f g : M → Ambient,
        IsLengthPreservingEmbedding f → IsLengthPreservingEmbedding g →
        (∀ h : M → Ambient, IsLengthPreservingEmbedding h →
          enclosedVolume (Set.range h) ≤ enclosedVolume (Set.range f) ∧
          enclosedVolume (Set.range h) ≤ enclosedVolume (Set.range g)) →
        ∃ e : Ambient ≃ᵢ Ambient, e '' Set.range f = Set.range g := by
  sorry

end OMA.S_mo_336164
