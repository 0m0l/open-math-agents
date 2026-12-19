import Mathlib

/-!
# Roots of random polynomials outside a fixed circle

Source: https://mathoverflow.net/questions/473163 (Nilotpal Kanti Sinha)
Credit: @MattGaiser

The coefficients are independent uniform random variables on (-1,1). As described by
its sampling procedure, P(n,x) is the expected fraction of all n complex roots, counted
with multiplicity, whose norm is at least x. Thus the integral below is n P(n,x).
Coefficients are indexed in reverse order, which has the same independent uniform law.
Polynomials of degree below n occur on a null set and do not affect the expectation.
The statement includes both displayed claims and all x > 1 from the source.
-/

namespace OMA.S_mo_473163

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

noncomputable def coefficientMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Ioo (-1 : ℝ) 1)

noncomputable def law (n : ℕ) : Measure (Fin (n + 1) → ℝ) :=
  Measure.pi (fun _ => coefficientMeasure)

noncomputable def randomPolynomial (n : ℕ) (a : Fin (n + 1) → ℝ) : Polynomial ℂ :=
  ∑ i : Fin (n + 1), Polynomial.C (a i : ℂ) * Polynomial.X ^ (n - i.val)

noncomputable def outsideCount (n : ℕ) (x : ℝ) (a : Fin (n + 1) → ℝ) : ℕ :=
  ((randomPolynomial n a).roots.filter (fun z => x ≤ ‖z‖)).card

noncomputable def expectedOutside (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ a, (outsideCount n x a : ℝ≥0∞) ∂(law n)

theorem main :
    (∀ n : ℕ, 0 < n → expectedOutside n 1 = (n : ℝ≥0∞) / 2) ∧
    (∀ x : ℝ, 1 < x → Tendsto (fun n => expectedOutside n x) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * x))))) := by
  sorry

end OMA.S_mo_473163
