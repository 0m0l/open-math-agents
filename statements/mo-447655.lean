import Mathlib

/-!
# Regularity of a weak solution to an elliptic PDE with mixed boundary condition

Source: https://mathoverflow.net/questions/447655

The question asks for a C¹ representative on the closure of the original domain.
The answer is negative. The witness uses dimension one, where both the displayed
variational form and the stated Laplacian interpretation agree. Take
D = (0,2), x = 0, r = 3/2, and U = (-1,1).
Both D and U ∩ D are bounded smooth intervals, and the two ball inclusions are
strict. The admissible forcing is supported in U ∩ closure D = [0,1).

The mixed space is expressed in derivative coordinates. Every original smooth
test vanishes on [1,2] and hence, by the fundamental theorem of calculus, is the
primitive of its derivative taken from 1 on [0,1]. Under Sobolev convergence the
derivatives converge in L², hence in L¹ on the finite interval. Their primitives
converge uniformly because the difference at any point is bounded by the L¹
distance of the derivatives. Thus every test in the original closure is
represented by the primitive of its square-integrable derivative.

The witness is explicitly approximated by smooth functions vanishing on [1,2],
uniformly in value and in L² in derivative. Its zero extension has the specified
weak derivative. The variational equality combines the zeroth order and forcing
terms. Failure of differentiability occurs at the interior point 1 of D.
-/

namespace OMA.S_mo_447655

open MeasureTheory Set
open scoped ContDiff

noncomputable abbrev localMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

/-- The absolutely continuous primitive with zero trace at 1, extended by zero on the right. -/
noncomputable def profile (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 then -(∫ y in Ioi x, g y ∂localMeasure) else 0

/-- Square-integrable derivative coordinates, with integrability made explicit. -/
def DerivativeData (g : ℝ → ℝ) : Prop :=
  Integrable g localMeasure ∧ Integrable (fun x => (g x) ^ 2) localMeasure

/-- Strong Sobolev approximation with uniform control of the function values.
The derivative error is measured on the left interval, since both extensions
have zero derivative almost everywhere on the right. -/
def HasMixedApproximation (u g : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧
    (∀ x : ℝ, 1 ≤ x → v x = 0) ∧
    (∀ x ∈ Icc (0 : ℝ) 2, |v x - u x| < ε) ∧
    (∫ x, (deriv v x - g x) ^ 2 ∂localMeasure) < ε

/-- The distributional derivative on D of a function and derivative both
extended by zero to the right of 1. Both domain integrals reduce to (0,1]. -/
def HasMixedWeakDerivative (u g : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ x ∉ Ioo (0 : ℝ) 2, φ x = 0) →
    (∫ x, u x * deriv φ x ∂localMeasure) = -(∫ x, g x * φ x ∂localMeasure)

theorem main :
    ∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ x ∉ Ico (0 : ℝ) 1, f x = 0) ∧
      DerivativeData g ∧ ContinuousOn (profile g) (Icc 0 2) ∧
      HasMixedWeakDerivative (profile g) g ∧ HasMixedApproximation (profile g) g ∧
      (∀ h, DerivativeData h →
        (∫ x, g x * h x ∂localMeasure) +
          (∫ x, (profile g x - f x) * profile h x ∂localMeasure) = 0) ∧
      ¬ ∃ v : ℝ → ℝ, ContDiffOn ℝ 1 v (Ioo 0 2) ∧
        v =ᵐ[volume.restrict (Ioo 0 2)] profile g := by
  sorry

end OMA.S_mo_447655
