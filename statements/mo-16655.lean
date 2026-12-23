import Mathlib

namespace OMA.S_mo_16655

open scoped Matrix
open MeasureTheory

/-- The Euclidean volume of the parallelepiped whose edge matrix is `A`. -/
noncomputable def gramVolume {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : ℝ :=
  Real.sqrt (Matrix.det (A.transpose * A))

/--
Title: Jacobians - intuitive proof required for change of variable in integration
Source: https://mathoverflow.net/questions/16655

In every finite dimension, the local linear volume factor is the absolute
Jacobian determinant, and the corresponding nonlinear change-of-variables
identity holds for an injective differentiable map on a measurable region.
-/
theorem main :
    (∀ (n : Type) [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ),
      gramVolume (A * B) = |Matrix.det A| * gramVolume B) ∧
    (∀ (n : Type) [Fintype n] [DecidableEq n]
      (s : Set (EuclideanSpace ℝ n))
      (f : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
      (f' : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)
      (g : EuclideanSpace ℝ n → ℝ),
      MeasurableSet s →
      (∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) →
      Set.InjOn f s →
      (∫ y in f '' s, g y) =
        (∫ x in s, |(f' x).det| • g (f x))) := by
  sorry

end OMA.S_mo_16655
