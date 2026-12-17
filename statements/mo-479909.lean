import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Flat immersed surfaces spanning smooth space curves

MathOverflow question 479909
https://mathoverflow.net/questions/479909
Credit: @deepqntm
-/

namespace OMA.S_mo_479909

open scoped Manifold

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- In the extended chart at each point, the first derivative has rank two.
For every normal vector, the second fundamental form has zero determinant,
which gives zero Gaussian curvature for the induced metric. -/
private def IsFlatImmersion {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] (f : S → E 3) : Prop :=
  ContMDiff (𝓡∂ 2) (𝓘(ℝ, E 3)) ⊤ f ∧
    ∀ p : S,
      let chart := extChartAt (𝓡∂ 2) p
      let h : E 2 → E 3 := f ∘ chart.symm
      let U := Set.range (𝓡∂ 2)
      let D := fderivWithin ℝ h U
      let L := D (chart p)
      let H := fderivWithin ℝ D U (chart p)
      Function.Injective L ∧
        ∀ ν : E 3, (∀ v : E 2, inner ℝ ν (L v) = 0) →
          let u := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
          let v := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
          inner ℝ ν (H u u) * inner ℝ ν (H v v) =
            inner ℝ ν (H u v) * inner ℝ ν (H v u)

/-- Does each smooth embedded closed space curve bound a flat immersed surface?
The surface may be noncompact. Its entire boundary maps homeomorphically to the
given curve, whose parametrization has period one. -/
theorem main :
    ∀ γ : ℝ → E 3, ContDiff ℝ ⊤ γ → Function.Periodic γ 1 →
      Set.InjOn γ (Set.Ico 0 1) → (∀ t, deriv γ t ≠ 0) →
      ∃ (S : Type) (topology : TopologicalSpace S),
        letI : TopologicalSpace S := topology
        ∃ charts : ChartedSpace (EuclideanHalfSpace 2) S,
          letI : ChartedSpace (EuclideanHalfSpace 2) S := charts
          T2Space S ∧ SecondCountableTopology S ∧ ConnectedSpace S ∧
            IsManifold (𝓡∂ 2) ⊤ S ∧
            ∃ f : S → E 3, IsFlatImmersion f ∧
              ∃ e : ((𝓡∂ 2).boundary S) ≃ₜ Set.range γ,
                ∀ x : ((𝓡∂ 2).boundary S), f (x : S) = (e x : E 3) := by
  sorry

end OMA.S_mo_479909
