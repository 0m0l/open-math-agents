import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

-- Credit: @menelikbaye-digitalmethod

/-!
# Fisher information of Birkhoff sums for the doubling map

Source: https://mathoverflow.net/questions/327731

Take normalized Lebesgue measure on [0,1), the doubling map modulo one there,
and the smooth observable x ↦ x². Index n denotes a sum of n+1 observations.
The question asks whether smoothness and expansion ensure finite Fisher
information. Every one of these sums already has divergent Fisher information
on an interval where its distribution has a positive smooth density.
The density there is the derivative of the CDF, and the score is its
logarithmic derivative. Nonintegrability of the nonnegative Fisher integrand
on this interval suffices to rule out finite Fisher information.
-/

namespace OMA.S_mo_327731

open MeasureTheory Set

noncomputable def doubling (x : ℝ) : ℝ := if x < 1 / 2 then 2 * x else 2 * x - 1

noncomputable def birkhoff : ℕ → ℝ → ℝ
  | 0, x => x ^ 2
  | n + 1, x => x ^ 2 + birkhoff n (doubling x)

noncomputable def cdf (n : ℕ) (t : ℝ) : ℝ :=
  (volume (Ico (0 : ℝ) 1 ∩ {x | birkhoff n x ≤ t})).toReal

noncomputable def density (n : ℕ) := deriv (cdf n)

theorem main : ∀ n : ℕ, ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
    (∀ t ∈ Ioo 0 δ, cdf n t = c * Real.sqrt t ∧
      density n t = c / (2 * Real.sqrt t)) ∧
    ¬ IntegrableOn (fun t => (deriv (fun s => Real.log (density n s)) t) ^ 2 *
      density n t) (Ioo 0 δ) volume := by sorry

end OMA.S_mo_327731
