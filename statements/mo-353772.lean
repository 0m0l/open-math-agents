import Mathlib

/-!
# Distribution function properties directly from the Cole–Hopf formula

Source: https://mathoverflow.net/questions/353772/properties-of-solution-to-burgers-equation-using-cole-hopf-transformation

The question asks for a derivation of spatial monotonicity and the limits zero at
negative infinity and one at positive infinity, using the displayed integral
quotient. The initial law may be any probability measure on the real line. We
use its cumulative distribution function at time zero and use the quotient at
positive times. Here `ν = σ² > 0`. The result for all nonnegative times covers
every interval `[0, T]` in the question.

The bounds below also give integrable Gaussian envelopes and a positive lower
bound on the denominator, uniformly in the spatial point and the initial law
for fixed positive time and diffusion coefficient.
-/

namespace OMA.S_mo_353772

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The integral of the initial cumulative distribution function from zero to `x`. -/
noncomputable def primitive (m : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, cdf m u

/-- The Cole–Hopf weight after translating the integration coordinate. -/
noncomputable def weight (m : Measure ℝ) (ν t x z : ℝ) : ℝ :=
  Real.exp (-(z ^ 2 / (2 * t) + (primitive m (x + z) - primitive m x)) / ν)

/-- The Cole–Hopf evolution in the coordinate `z = y - x`. -/
noncomputable def evolution (m : Measure ℝ) (ν t x : ℝ) : ℝ :=
  if t = 0 then cdf m x
  else (∫ z : ℝ, (-z / t) * weight m ν t x z) / (∫ z : ℝ, weight m ν t x z)

/-- The weight in the integration coordinate of the original formula. -/
noncomputable def sourceWeight (m : Measure ℝ) (ν t x y : ℝ) : ℝ :=
  Real.exp (-((x - y) ^ 2 / (2 * t) + (∫ u in x..y, cdf m u)) / ν)

/-- The initial cumulative distribution function at zero and the original quotient at positive times. -/
noncomputable def sourceEvolution (m : Measure ℝ) (ν t x : ℝ) : ℝ :=
  if t = 0 then cdf m x
  else (∫ y : ℝ, ((x - y) / t) * sourceWeight m ν t x y) /
    (∫ y : ℝ, sourceWeight m ν t x y)

/-- A lower bound for the weight in terms of the displacement `z = y - x`. -/
noncomputable def gaussianLower (ν t z : ℝ) : ℝ :=
  Real.exp (-(t / ν)) * Real.exp (-(3 / (4 * t * ν)) * z ^ 2)

/-- An upper bound for the weight in terms of the displacement `z = y - x`. -/
noncomputable def gaussianUpper (ν t z : ℝ) : ℝ :=
  Real.exp (t / ν) * Real.exp (-(1 / (4 * t * ν)) * z ^ 2)

theorem main :
    ∀ (m : Measure ℝ) [IsProbabilityMeasure m] (ν t : ℝ), 0 < ν → 0 ≤ t →
      Monotone (sourceEvolution m ν t) ∧
      Tendsto (sourceEvolution m ν t) atBot (𝓝 0) ∧
      Tendsto (sourceEvolution m ν t) atTop (𝓝 1) ∧
      (∀ x : ℝ, ContinuousWithinAt (sourceEvolution m ν t) (Set.Ici x) x) ∧
      (0 < t → Continuous (sourceEvolution m ν t) ∧
        Integrable (gaussianLower ν t) ∧ Integrable (gaussianUpper ν t) ∧
        0 < (∫ z, gaussianLower ν t z) ∧
        ∀ x : ℝ,
          (∀ y : ℝ, gaussianLower ν t (y - x) ≤ sourceWeight m ν t x y ∧
            sourceWeight m ν t x y ≤ gaussianUpper ν t (y - x)) ∧
          Integrable (sourceWeight m ν t x) ∧
          Integrable (fun y : ℝ => ((x - y) / t) * sourceWeight m ν t x y) ∧
          (∫ z, gaussianLower ν t z) ≤ (∫ y, sourceWeight m ν t x y) ∧
          (∫ y, sourceWeight m ν t x y) ≤ (∫ z, gaussianUpper ν t z)) := by sorry

end OMA.S_mo_353772
