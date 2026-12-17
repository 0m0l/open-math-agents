import Mathlib

/-!
# Viscosity comparison with an oblique derivative on a half-space

Source: https://mathoverflow.net/questions/480636

This states the bounded comparison conjecture in the post. The closed domain
is x₁ ≤ y in real three-space, and the coefficients b and L are globally
Lipschitz functions of (x₁, x₂). The second derivatives and drift in the
interior equation act only in these two coordinates.

The interior residual uses the degenerate elliptic sign, with the value of
the solution in the zeroth-order term and derivatives taken on C² test
functions. The inward direction at x₁ = y is the positive y coordinate
direction. The boundary residual is therefore −∂ᵧφ − 1, corresponding to
the prescribed inward derivative −1. The viscosity condition uses contact
relative to the closed domain. At the boundary it uses the usual relaxed
oblique condition, the minimum of the two residuals for tests from above
and the maximum for tests from below. Subsolutions are upper semicontinuous
and supersolutions lower semicontinuous, including at the boundary.
-/

namespace OMA.S_mo_480636

abbrev Point := Fin 3 → ℝ
abbrev HorizontalPoint := Fin 2 → ℝ

def closedDomain : Set Point := {z | z 0 ≤ z 2}

def horizontal (z : Point) : HorizontalPoint := fun i => z (Fin.castSucc i)

noncomputable def coordinateDerivative (i : Fin 3) (φ : Point → ℝ) (z : Point) : ℝ :=
  fderiv ℝ φ z (Pi.single i 1)

noncomputable def interiorResidual (b : HorizontalPoint → HorizontalPoint)
    (L : HorizontalPoint → ℝ) (r : ℝ) (φ : Point → ℝ) (z : Point) : ℝ :=
  r - (1 / 2 : ℝ) *
      (∑ i : Fin 2, coordinateDerivative (Fin.castSucc i)
        (coordinateDerivative (Fin.castSucc i) φ) z) -
    (∑ i : Fin 2, b (horizontal z) i * coordinateDerivative (Fin.castSucc i) φ z) -
    L (horizontal z)

noncomputable def boundaryResidual (φ : Point → ℝ) (z : Point) : ℝ :=
  -coordinateDerivative 2 φ z - 1

def IsSubsolution (b : HorizontalPoint → HorizontalPoint)
    (L : HorizontalPoint → ℝ) (u : Point → ℝ) : Prop :=
  UpperSemicontinuousOn u closedDomain ∧
    ∀ z ∈ closedDomain, ∀ φ : Point → ℝ,
      ContDiffAt ℝ 2 φ z →
      IsLocalMaxOn (fun w => u w - φ w) closedDomain z →
      if z 0 < z 2 then interiorResidual b L (u z) φ z ≤ 0
      else min (interiorResidual b L (u z) φ z) (boundaryResidual φ z) ≤ 0

def IsSupersolution (b : HorizontalPoint → HorizontalPoint)
    (L : HorizontalPoint → ℝ) (v : Point → ℝ) : Prop :=
  LowerSemicontinuousOn v closedDomain ∧
    ∀ z ∈ closedDomain, ∀ φ : Point → ℝ,
      ContDiffAt ℝ 2 φ z →
      IsLocalMinOn (fun w => v w - φ w) closedDomain z →
      if z 0 < z 2 then 0 ≤ interiorResidual b L (v z) φ z
      else 0 ≤ max (interiorResidual b L (v z) φ z) (boundaryResidual φ z)

theorem main :
    ∀ (b : HorizontalPoint → HorizontalPoint) (L : HorizontalPoint → ℝ)
      (u v : Point → ℝ),
      (∃ K, LipschitzWith K b) → (∃ K, LipschitzWith K L) →
      (∃ C : ℝ, ∀ z ∈ closedDomain, |u z| ≤ C ∧ |v z| ≤ C) →
      IsSubsolution b L u → IsSupersolution b L v →
      ∀ z ∈ closedDomain, u z ≤ v z := by
  sorry

end OMA.S_mo_480636
