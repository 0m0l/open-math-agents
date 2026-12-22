import Mathlib

/-!
# Unique continuation for integral operator

Source: https://mathoverflow.net/questions/370046
Credit: @bufoproover

Let Ω be a nonempty open convex domain in the Euclidean plane, with no
boundedness assumption. The motivating example is the boundary potential
with kernel ∇ᵧ G(|x − y|) · n(y). Here G is understood to be log r up to an
additive constant: the displayed improper integral for G diverges, and only
its gradient is intended. The source uses harmonicity to motivate weak unique
continuation in this example.

The concrete question is whether weak unique continuation still holds when
G is replaced by H(r) = −∫ᵣ^∞ exp(−ρ)/ρ dρ for r > 0. Use one-dimensional
Hausdorff measure restricted to the boundary as arclength measure σ. The
almost-everywhere outward unit normal is represented by a σ-almost-everywhere
measurable field n satisfying ‖n(y)‖ = 1 and (z − y) · n(y) ≤ 0 for every z ∈ Ω,
for σ-almost every y. Take any real boundary density f for which
∇ᵧ H(|x − y|) · n(y) f(y) is absolutely integrable with respect to σ at each
x ∈ Ω, and let u(x) be its boundary integral. Only boundary values of f and
interior values of u matter.

The affirmative assertion is that if u vanishes pointwise on any nonempty
open subset of Ω, then u vanishes pointwise throughout Ω.
-/

namespace OMA.S_mo_370046

open Set MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def boundaryMeasure (Ω : Set Plane) : Measure Plane :=
  (Measure.hausdorffMeasure (X := Plane) 1).restrict (frontier Ω)

noncomputable def H (r : ℝ) : ℝ :=
  -(∫ ρ in Ioi r, Real.exp (-ρ) / ρ)

noncomputable def hIntegrand (n : Plane → Plane) (f : Plane → ℝ) (x y : Plane) : ℝ :=
  inner ℝ (gradient (fun z : Plane => H (dist x z)) y) (n y) * f y

theorem main :
    ∀ (Ω : Set Plane), IsOpen Ω → Convex ℝ Ω → Ω.Nonempty →
      ∀ (n : Plane → Plane), AEMeasurable n (boundaryMeasure Ω) →
        (∀ᵐ y ∂(boundaryMeasure Ω),
          ‖n y‖ = 1 ∧ ∀ z ∈ Ω, inner ℝ (z - y) (n y) ≤ 0) →
        ∀ (f u : Plane → ℝ),
          (∀ x ∈ Ω, Integrable (hIntegrand n f x) (boundaryMeasure Ω)) →
          (∀ x ∈ Ω, u x = ∫ y, hIntegrand n f x y ∂(boundaryMeasure Ω)) →
          ∀ (V : Set Plane), IsOpen V → V.Nonempty → V ⊆ Ω →
            (∀ x ∈ V, u x = 0) → ∀ x ∈ Ω, u x = 0 := by
  sorry

end OMA.S_mo_370046
