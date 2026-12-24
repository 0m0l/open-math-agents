import Mathlib

/-!
# Holomorphic vector fields with zeros on compact complex manifolds

Source: https://mathoverflow.net/questions/230655 (Joey, 2016-02-09; CC BY-SA).
Credit: @Toolbloxindex

The question asks, “Is it possible for $M$ to admit a non-zero holomorphic vector field with zeroes?”
The proposition asks for a compact complex manifold $M$ with holomorphically trivial canonical
bundle and a holomorphic tangent field that vanishes at some point and is nonzero at some point.

Conventions: The manifold is connected, as in the question's Kähler discussion, and is Hausdorff
and second countable. Its complex dimension is an unrestricted natural number $n$. The model
space is `Fin n → ℂ` with its standard ordered coordinate basis. `IsManifold` at regularity
`ω` gives the complex analytic atlas. Holomorphic triviality of the canonical bundle means
that a global nowhere-vanishing holomorphic top form exists. Its scalar coefficients in the
chosen charts are complex analytic and obey the determinant transition law on chart overlaps.
A vector field is a section of Mathlib's `TangentBundle` that is complex analytic
(`ContMDiff` at regularity `ω`). Both pointwise conditions refer to zero in the tangent fiber.

Not stated here: The equivalent formulation via contraction with a holomorphic volume form, the
Kähler case discussed in the question, and the comment's dimension-two result and speculation in
higher dimensions.
-/

namespace OMA.S_mo_230655

open scoped Manifold ContDiff

/-- A nowhere-vanishing holomorphic top form, expressed by its coefficients in the chosen charts. -/
def HasHolomorphicVolumeForm (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] : Prop :=
  let coord (x : M) := chartAt (Fin n → ℂ) x
  ∃ a : M → (Fin n → ℂ) → ℂ,
    (∀ x, AnalyticOnNhd ℂ (a x) (coord x).target) ∧
    (∀ x p, (p ∈ (coord x).source → a x (coord x p) ≠ 0)) ∧
    (∀ x y p,
      (p ∈ (coord x).source ∧ p ∈ (coord y).source →
        a x (coord x p) =
          a y (coord y p) *
            LinearMap.det
              (fderiv ℂ (fun z => coord y ((coord x).symm z)) (coord x p)).toLinearMap))

theorem main :
    ∃ (M : Type) (n : ℕ) (topology : TopologicalSpace M),
      letI := topology
      ∃ charts : ChartedSpace (Fin n → ℂ) M,
        letI := charts
        let I := 𝓘(ℂ, Fin n → ℂ)
        ∃ atlas : IsManifold I ω M,
          letI := atlas
          T2Space M ∧ SecondCountableTopology M ∧ ConnectedSpace M ∧ CompactSpace M ∧
            HasHolomorphicVolumeForm n M ∧
            ∃ v : (x : M) → TangentSpace I x,
              ContMDiff I (I.prod I) ω (fun x => (⟨x, v x⟩ : TangentBundle I M)) ∧
                (∃ x, v x ≠ 0) ∧ (∃ y, v y = 0) := by
  sorry

end OMA.S_mo_230655
