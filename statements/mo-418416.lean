import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Complex
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-!
Source: https://mathoverflow.net/questions/418416/continuity-of-parameter-integral

For a bounded separately continuous complex-valued function on the product
of two compact Hausdorff spaces, integration in the second variable against
any finite complex Borel measure gives a continuous function of the first
variable. The integral uses the four finite positive measures in the Jordan
splittings of the real and imaginary parts of the complex measure.
-/

open MeasureTheory

namespace OMA.S_mo_418416

/-- The complex-valued integral against a signed measure, via its Jordan decomposition. -/
noncomputable def signedIntegral {L : Type*} [MeasurableSpace L]
    (s : SignedMeasure L) (g : L → ℂ) : ℂ :=
  (∫ y, g y ∂s.toJordanDecomposition.posPart) -
    (∫ y, g y ∂s.toJordanDecomposition.negPart)

/-- Integration against a complex measure by its real and imaginary signed parts. -/
noncomputable def complexIntegral {L : Type*} [MeasurableSpace L]
    (μ : ComplexMeasure L) (g : L → ℂ) : ℂ :=
  signedIntegral μ.re g + Complex.I * signedIntegral μ.im g

theorem main :
    ∀ {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]
      [CompactSpace K] [CompactSpace L] [T2Space K] [T2Space L]
      [MeasurableSpace L] [BorelSpace L]
      (f : K → L → ℂ) (μ : ComplexMeasure L) (C : ℝ),
      (∀ x y, ‖f x y‖ ≤ C) →
      (∀ y, Continuous fun x => f x y) → (∀ x, Continuous (f x)) →
      Continuous fun x => complexIntegral μ (f x) := by sorry

end OMA.S_mo_418416
