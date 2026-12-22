import Mathlib

/-!
# MathOverflow 386874: Simplify Kantorovich-Rubinstein duality when distributions share a common marginal

Source: https://mathoverflow.net/questions/386874
Credit: @YevhenDiachenko0

For probability measures `μ`, `ν` on a product `X × Y` of metric spaces, Kantorovich-Rubinstein duality
writes the Wasserstein-1 distance as `W = sup (E_μ f - E_ν f)` over 1-Lipschitz `f` on `X × Y`.  The
question: if the marginals of `μ` and `ν` on `X` coincide, does the same formula hold with `f` ranging
over the larger class of functions that are continuous in `x` and 1-Lipschitz in `y`?

Conventions: `X`, `Y` are complete separable metric spaces with their Borel sigma-algebras, `μ`, `ν`
have finite first moments (the standard setting for `W`), and `X × Y` carries Mathlib's product (sup)
metric.  Every 1-Lipschitz function lies in the larger class, so the claim is that the supremum over
the larger class does not exceed the supremum over 1-Lipschitz functions.  It is stated without `sSup`:
for every `f` in the larger class (integrable for both measures) and every `ε > 0` some 1-Lipschitz `g`
has `E_μ f - E_ν f ≤ E_μ g - E_ν g + ε`.
-/

namespace OMA.S_mo_386874

open MeasureTheory

theorem main : ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (μ ν : Measure (X × Y)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (z₀ : X × Y),
    Integrable (fun z => dist z z₀) μ → Integrable (fun z => dist z z₀) ν →
    μ.map Prod.fst = ν.map Prod.fst →
    ∀ f : X × Y → ℝ, (∀ y, Continuous fun x => f (x, y)) →
      (∀ x, LipschitzWith 1 fun y => f (x, y)) →
      Integrable f μ → Integrable f ν →
      ∀ ε > 0, ∃ g : X × Y → ℝ, LipschitzWith 1 g ∧
        ∫ z, f z ∂μ - ∫ z, f z ∂ν ≤ ∫ z, g z ∂μ - ∫ z, g z ∂ν + ε := by
  sorry

end OMA.S_mo_386874
