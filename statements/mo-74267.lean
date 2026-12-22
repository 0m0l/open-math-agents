import Mathlib

/-!
# Boundary regularity for the Beltrami equation on the disk

Source: https://mathoverflow.net/questions/74267

Question 2 asks whether, for a real-analytic coefficient `μ : D → D` in
`W^{1,p}(D)` with `p > 2`, every solution of `∂̄f = μ ∂f` is a real
`C¹` diffeomorphism of the open unit disk `D` and is `C¹` up to its
boundary. Here `∂̄f` denotes the derivative with respect to conjugate `z`.
The question about compact support on the whole plane is separate.

The equation below uses pointwise classical solutions. These suffice to
test the universal claim, since smooth classical solutions also solve the
equation weakly. The coefficient takes values in the open disk pointwise,
and the Sobolev hypothesis uses both real coordinate weak derivatives and
planar Lebesgue measure. Being `C¹` up to the boundary means agreeing on
the open disk with a function `C¹` on the closed disk. No normalization
or prior bijectivity is imposed on the solutions in Question 2.
-/

namespace OMA.S_mo_74267

open MeasureTheory
open scoped ContDiff

def disk : Set ℂ := Metric.ball 0 1

def closedDisk : Set ℂ := Metric.closedBall 0 1

/-- The weak derivative of a complex-valued coefficient in real direction `v`. -/
def WeakDerivative (μ g : ℂ → ℂ) (v : ℂ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ disk →
    (∫ z, (fderiv ℝ φ z v) • μ z ∂(volume.restrict disk)) =
      -(∫ z, (φ z) • g z ∂(volume.restrict disk))

/-- Inhomogeneous first-order Sobolev membership on the open disk. -/
def Sobolev (p : ℝ) (μ : ℂ → ℂ) : Prop :=
  MemLp μ (ENNReal.ofReal p) (volume.restrict disk) ∧
    ∃ gx gy : ℂ → ℂ,
      MemLp gx (ENNReal.ofReal p) (volume.restrict disk) ∧
      MemLp gy (ENNReal.ofReal p) (volume.restrict disk) ∧
      WeakDerivative μ gx 1 ∧ WeakDerivative μ gy Complex.I

/-- The Wirtinger equation with the common factor of one half canceled. -/
def SolvesBeltrami (μ f : ℂ → ℂ) : Prop :=
  ∀ z ∈ disk, DifferentiableAt ℝ f z ∧
    fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I =
      μ z * (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I)

/-- A real `C¹` diffeomorphism from the open disk to itself. -/
def DiskDiffeomorphism (f : ℂ → ℂ) : Prop :=
  Set.MapsTo f disk disk ∧ ContDiffOn ℝ 1 f disk ∧
    ∃ g : ℂ → ℂ, Set.MapsTo g disk disk ∧ Set.InvOn g f disk disk ∧ ContDiffOn ℝ 1 g disk

theorem main :
    ∀ (p : ℝ), 2 < p → ∀ (μ : ℂ → ℂ), Set.MapsTo μ disk disk →
      Sobolev p μ → AnalyticOnNhd ℝ μ disk → ∀ (f : ℂ → ℂ), SolvesBeltrami μ f →
      DiskDiffeomorphism f ∧
        ∃ F : ℂ → ℂ, Set.EqOn F f disk ∧ ContDiffOn ℝ 1 F closedDisk := by
  sorry

end OMA.S_mo_74267
