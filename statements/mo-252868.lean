import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.Constructions

/-!
# Well-definedness of the connected sum of orientable surfaces

user380206, MathOverflow 252868
https://mathoverflow.net/questions/252868

The surfaces are connected, as clarified in the discussion. A complex atlas records
orientability without requiring compactness. The disks and the resulting homeomorphism
are topological. A small disk is the image of the closed unit disk in a chart that
extends across its boundary. We delete the open disk and glue the remaining boundary
circles by an arbitrary homeomorphism.

Formalized by Codex for Alienchisel.
-/

open scoped ContDiff Manifold

namespace OMA.S_mo_252868

universe u v

abbrev UnitCircle := ↥(Metric.sphere (0 : ℂ) 1)

structure DiskChart (X : Type*) [TopologicalSpace X] where
  embedding : ℂ → X
  isOpenEmbedding : Topology.IsOpenEmbedding embedding

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

abbrev Punctured (d : DiskChart X) :=
  ↥((d.embedding '' Metric.ball (0 : ℂ) 1)ᶜ)

def boundaryPoint (d : DiskChart X) (z : UnitCircle) : Punctured d := by
  refine ⟨d.embedding z, ?_⟩
  rintro ⟨w, hw, heq⟩
  have hwz : w = (z : ℂ) := d.isOpenEmbedding.injective heq
  subst w
  have hz : dist (z : ℂ) 0 = 1 := z.property
  exact (not_lt_of_ge (le_of_eq hz.symm)) hw

/-- The quotient of the two punctured surfaces that identifies the seam pointwise. -/
abbrev ConnectedSum (d : DiskChart X) (e : DiskChart Y) (f : UnitCircle ≃ₜ UnitCircle) :=
  Quot (fun (p q : Punctured d ⊕ Punctured e) =>
    ∃ z : UnitCircle, p = Sum.inl (boundaryPoint d z) ∧
      q = Sum.inr (boundaryPoint e (f z)))

theorem main : ∀ (X : Type u) (Y : Type v)
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [ChartedSpace ℂ X] [IsManifold (𝓘(ℂ, ℂ)) ∞ X]
    [ChartedSpace ℂ Y] [IsManifold (𝓘(ℂ, ℂ)) ∞ Y]
    (d₁ d₂ : DiskChart X) (e₁ e₂ : DiskChart Y) (f₁ f₂ : UnitCircle ≃ₜ UnitCircle),
    Nonempty (ConnectedSum d₁ e₁ f₁ ≃ₜ ConnectedSum d₂ e₂ f₂) := by
  sorry

end OMA.S_mo_252868
