import Mathlib

/-!
# The conormal Pohozaev identity with nonnegative terms

Source: https://mathoverflow.net/questions/437410/pohozaev-identity-for-linear-equations

On the unit ball, the stated multiplier gives a flux whose boundary term
is the tangential Schur-complement energy minus the squared conormal
derivative. The two versions of the integral identity give the exact
unshifted formula and its nonnegative rearrangement. The shift depends on
the coefficient field and its ellipticity bound, uniformly in solutions.

The gradient and Fréchet derivatives are the Mathlib operators. Divergence
is the contraction of the derivative in an orthonormal basis. The normal to
the unit sphere is its position vector, and the surface measure is the
unnormalised sphere measure associated with the ambient Haar measure.
-/

namespace OMA.S_mo_437410

noncomputable section

open scoped InnerProductSpace BigOperators
open MeasureTheory Metric

section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

def divergence (basis : OrthonormalBasis ι ℝ E) (F : E → E) (x : E) : ℝ :=
  ∑ i, ⟪fderiv ℝ F x (basis i), basis i⟫_ℝ

def flux (A : E → E →L[ℝ] E) (p : E → E) (x : E) : E :=
  ⟪p x, A x (p x)⟫_ℝ • A x x - (2 * ⟪A x x, p x⟫_ℝ) • A x (p x)

def bulk (basis : OrthonormalBasis ι ℝ E) (A : E → E →L[ℝ] E) (p : E → E)
    (x : E) : ℝ :=
  divergence basis (fun z => A z z) x * ⟪p x, A x (p x)⟫_ℝ +
    ⟪p x, fderiv ℝ A x (A x x) (p x)⟫_ℝ -
    2 * ⟪fderiv ℝ (fun z => A z z) x (A x (p x)), p x⟫_ℝ

def tangent (ν p : E) : E := p - (⟪ν, p⟫_ℝ : ℝ) • ν

def tangentialEnergy (A : E →L[ℝ] E) (ν v : E) : ℝ :=
  ⟪ν, A ν⟫_ℝ * ⟪v, A v⟫_ℝ - ⟪ν, A v⟫_ℝ ^ 2

end

theorem main :
    ∀ {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Nontrivial E] [CompleteSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (basis : OrthonormalBasis ι ℝ E) (A : E → E →L[ℝ] E)
    (hA : ContDiff ℝ 1 A) (lower upper : ℝ) (hlower : 0 < lower)
    (hAs : ∀ x ∈ closedBall (0 : E) 1, ∀ v w, ⟪A x v, w⟫_ℝ = ⟪v, A x w⟫_ℝ)
    (hEll : ∀ x ∈ closedBall (0 : E) 1, ∀ v : E,
      lower * ‖v‖ ^ 2 ≤ ⟪v, A x v⟫_ℝ ∧ ⟪v, A x v⟫_ℝ ≤ upper * ‖v‖ ^ 2),
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ closedBall (0 : E) 1, divergence basis (fun z => A z (gradient u z)) x = 0) →
      let p := gradient u
      let B := closedBall (0 : E) 1
      let S := sphere (0 : E) 1
      let e : E → ℝ := fun x => ⟪p x, A x (p x)⟫_ℝ
      let b : S → ℝ := fun θ => ⟪(θ : E), A θ (p θ)⟫_ℝ
      let T : S → ℝ := fun θ => tangentialEnergy (A θ) θ (tangent (θ : E) (p θ))
      let q := bulk basis A p
      (∀ x ∈ B, flux A p x = e x • A x x - (2 * ⟪x, A x (p x)⟫_ℝ) • A x (p x) ∧
        divergence basis (flux A p) x = q x) ∧
      (∀ θ : S, lower ^ 2 * ‖tangent (θ : E) (p θ)‖ ^ 2 ≤ T θ ∧
        T θ ≤ upper ^ 2 * ‖tangent (θ : E) (p θ)‖ ^ 2) ∧
      (∀ x ∈ B, 0 ≤ e x ∧ 0 ≤ q x + K * e x) ∧
      ((∫ θ, T θ ∂μ.toSphere) = (∫ θ, b θ ^ 2 ∂μ.toSphere) + ∫ x in B, q x ∂μ) ∧
      ((∫ θ, T θ ∂μ.toSphere) + K * (∫ x in B, e x ∂μ) =
        (∫ θ, b θ ^ 2 ∂μ.toSphere) + ∫ x in B, (q x + K * e x) ∂μ) := by
  sorry

end

end OMA.S_mo_437410
