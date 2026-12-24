import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Bayesian inversion in prior coordinates

Source: https://mathoverflow.net/questions/448933 (Jarwin)
Credit: @samuelkahessay

The question assumes a well-defined PDE solution and Bayes' formula.
Here Z is the prior parameter space (e.g. the countable cube), T the KL
synthesis map, and A the coefficient space. This includes spatially
constant random coefficients by taking T to have constant functions as
values. No inverse of T or independence under the posterior is required.

For point observations, u (T z) is the solution field and its restriction
to the sensor list is the forward map. Fix the data and let w be the
likelihood on predicted observations, e.g. the Gaussian density evaluated
at the data minus the prediction. The quantity of interest F can be any
measurable output, including the coefficient itself.

We ask for the normalized posterior in these coordinates, its induced law
on coefficients and outputs, and invariance under changes to the solution
away from sensors. The last assertion concerns evaluation of the likelihood,
not the degrees of freedom needed to solve the PDE.
-/

namespace OMA.S_mo_448933

open MeasureTheory
open scoped ENNReal

noncomputable def posterior {X : Type} [MeasurableSpace X] (μ : Measure X)
    (L : X → ℝ≥0∞) : Measure X :=
  (∫⁻ x, L x ∂μ)⁻¹ • μ.withDensity L

def observe {A D : Type} {m : ℕ} (u : A → D → ℝ) (t : Fin m → D) (a : A) :
    Fin m → ℝ := fun j => u a (t j)

theorem main :
    ∀ (Z A D : Type) [MeasurableSpace Z] [MeasurableSpace A]
      (μ : Measure Z) [IsProbabilityMeasure μ] (T : Z → A), Measurable T →
    ∀ (m : ℕ) (t : Fin m → D) (u : A → D → ℝ) (w : (Fin m → ℝ) → ℝ≥0∞),
      let L := w ∘ observe u t
      Measurable L → (∫⁻ z, L (T z) ∂μ) ≠ 0 → (∫⁻ z, L (T z) ∂μ) ≠ ∞ →
      let ν := posterior μ (L ∘ T)
      ν Set.univ = 1 ∧
      ν.map T = posterior (μ.map T) L ∧
      (∀ (Y : Type) [MeasurableSpace Y] (F : A → Y), Measurable F →
        ν.map (F ∘ T) = (posterior (μ.map T) L).map F) ∧
      (∀ v : A → D → ℝ, (∀ z j, v (T z) (t j) = u (T z) (t j)) →
        posterior μ (w ∘ observe v t ∘ T) = ν) := by
  sorry

end OMA.S_mo_448933
