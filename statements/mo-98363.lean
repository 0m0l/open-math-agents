import Mathlib

/-!
# Embedding a universal exotic four-space in a product

Source: cccmjj, https://mathoverflow.net/questions/98363
Credit: @alan008

Universality means that every smooth manifold homeomorphic to real
four-space embeds smoothly in R, as in the Freedman–Taylor example.
See also Arunima Ray, Slice knots and knot concordance, section 2.
-/

namespace OMA.S_mo_98363

open TopologicalSpace
open scoped Manifold ContDiff

abbrev E3 := Fin 3 → ℝ
abbrev E4 := E3 × ℝ

/-- In equal dimensions a smooth embedding is a diffeomorphism onto
an open subset. No properness or surjectivity is required. -/
def Embeds (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace E4 X] [ChartedSpace E4 Y] : Prop :=
  ∃ e : OpenPartialHomeomorph X Y, e.source = Set.univ ∧
    ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ e ∧
    ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ e.symm e.target

/-- A smoothing of topological four-space. The homeomorphism already
ensures the separation and countability conditions. -/
def FourSpace (X : Type) [TopologicalSpace X] [ChartedSpace E4 X] : Prop :=
  IsManifold 𝓘(ℝ, E4) ∞ X ∧ Nonempty (X ≃ₜ E4)

/-- Exoticity rules out a global diffeomorphism with standard four-space.
The universal property quantifies over all smoothings, including the standard one. -/
def UniversalExotic (R : Type) [TopologicalSpace R] [ChartedSpace E4 R] : Prop :=
  FourSpace R ∧
  (¬ ∃ e : R ≃ₜ E4, ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ e ∧
    ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ e.symm) ∧
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace E4 X], FourSpace X → Embeds X R

/-- We choose the atlas of M existentially, so orientability can be
expressed by requiring the chosen atlas to be oriented. Test the
transition from e to f at every coordinate point in its open domain. -/
def OrientedAtlas (M : Type) [TopologicalSpace M] [ChartedSpace E3 M] : Prop :=
  ∀ e ∈ atlas E3 M, ∀ f ∈ atlas E3 M, ∀ u ∈ e.target, e.symm u ∈ f.source →
    0 < LinearMap.det (fderiv ℝ (fun v => f (e.symm v)) u).toLinearMap

/-- Open means noncompact and without boundary. The product carries
the atlas of product charts with the standard smooth real line. -/
theorem main : ∀ (R : Type) [TopologicalSpace R] [ChartedSpace E4 R],
    UniversalExotic R →
    ∃ (M : Type) (_top : TopologicalSpace M) (_charts : ChartedSpace E3 M),
      letI : ChartedSpace E4 (M × ℝ) := prodChartedSpace E3 M ℝ ℝ
      T2Space M ∧ SecondCountableTopology M ∧ ConnectedSpace M ∧
      ¬ CompactSpace M ∧ IsManifold 𝓘(ℝ, E3) ∞ M ∧ OrientedAtlas M ∧
      Embeds R (M × ℝ) := by
  sorry

end OMA.S_mo_98363
