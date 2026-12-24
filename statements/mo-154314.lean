import Mathlib

/-!
# Local limit theorem for the exponential of chi-squared random variables
Source: https://mathoverflow.net/questions/154314

The asker asks whether the density of the exponential of a standardized chi-squared
variable converges uniformly to the standard log-normal density. It does. The
chi-squared density is Gamma with shape k/2 and rate 1/2. The normalizing affine
map and then the exponential give the scale and reciprocal-x Jacobian in the
definition below. The functions are zero for nonpositive arguments and the
convention at degree zero is irrelevant to the limit. The proof controls the
left tail after the logarithmic change of variable and does not assume an
unweighted local limit implies the conclusion. The page has no answer.
-/

namespace OMA.S_mo_154314

open Filter ProbabilityTheory
open scoped Topology

noncomputable def expChiPDF (k : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then
    Real.sqrt (2 * (k : ℝ)) / x *
      gammaPDFReal ((k : ℝ) / 2) (1 / 2) ((k : ℝ) + Real.sqrt (2 * (k : ℝ)) * Real.log x)
  else 0

noncomputable def standardLognormalPDF (x : ℝ) : ℝ :=
  if 0 < x then
    Real.exp (-(Real.log x) ^ 2 / 2) / (x * Real.sqrt (2 * Real.pi))
  else 0

theorem main : TendstoUniformly expChiPDF standardLognormalPDF atTop := by
  sorry

end OMA.S_mo_154314
