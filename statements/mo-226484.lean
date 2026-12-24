import Mathlib

/-!
# A spectral gap can disappear under extension to L¹

Source: https://mathoverflow.net/questions/226484

The positive real operator is represented by its complexification, so both
spectra are taken over the complex numbers. Positivity is tested on pointwise
nonnegative real-valued functions inside the complex continuous functions.
The leading eigenvalue is normalized to one. In the counterexample it remains
an eigenvalue on L¹, but the spectrum there also contains every real number
strictly between zero and one.
-/

open MeasureTheory Set

namespace OMA.S_mo_226484

/-- A continuous function takes only nonnegative real values. -/
def Nonnegative {X : Type*} [TopologicalSpace X] (f : C(X, ℂ)) : Prop :=
  ∀ x, 0 ≤ (f x).re ∧ (f x).im = 0

/-- A Borel probability space and a positive operator witnessing the loss of the gap. -/
theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : TopologicalSpace.MetrizableSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (T : C(X, ℂ) →L[ℂ] C(X, ℂ))
      (S : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ) (e : C(X, ℂ)),
      (∀ f, Nonnegative f → Nonnegative (T f)) ∧
      Nonnegative e ∧ T e = e ∧ ContinuousMap.toLp 1 μ ℂ e ≠ 0 ∧
      (∀ f, T f = f → ∃ c : ℂ, f = c • e) ∧
      (∀ z ∈ spectrum ℂ T, z ≠ 1 → ‖z‖ ≤ 1 / 2) ∧
      (∀ f, ‖ContinuousMap.toLp 1 μ ℂ (T f)‖ ≤ ‖ContinuousMap.toLp 1 μ ℂ f‖) ∧
      (∀ f, S (ContinuousMap.toLp 1 μ ℂ f) = ContinuousMap.toLp 1 μ ℂ (T f)) ∧
      (∀ r : ℝ, 0 < r → r < 1 → (r : ℂ) ∈ spectrum ℂ S) := by
  sorry

end OMA.S_mo_226484
