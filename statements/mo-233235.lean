import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Source: https://mathoverflow.net/questions/233235
Credit: @Kay0k1

Local comparison for the holomorphic blow-up of a point on a complex
surface in flat Kaehler coordinates. In the chart (u,v) mapping to
(u,uv), the differential sends (a,b) to (a,va+ub). Pull back the
standard symplectic form and add epsilon times the projective
Fubini-Study form in slope coordinate v. Compute the exact radical
of the uncorrected form on the divisor and characterize pointwise
nondegeneracy for all nonnegative epsilon. This is the local linear
algebra of the correction, not global gluing or the non-Kaehler case.
-/

namespace OMA.S_mo_233235

open Complex

noncomputable def area (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

noncomputable def form (u v : ℂ) (ε : ℝ) (x y : ℂ × ℂ) : ℝ :=
  area x.1 y.1 + area (v * x.1 + u * x.2) (v * y.1 + u * y.2) +
    ε / (1 + normSq v)^2 * area x.2 y.2

theorem main :
    (∀ (v : ℂ) (x : ℂ × ℂ), (∀ y, form 0 v 0 x y = 0) ↔ x.1 = 0) ∧
    (∀ (u v : ℂ) (ε : ℝ), 0 ≤ ε →
      ((∀ x, (∀ y, form u v ε x y = 0) → x = 0) ↔ u ≠ 0 ∨ 0 < ε)) := by
  sorry

end OMA.S_mo_233235
