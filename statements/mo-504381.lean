import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# What the shrinking barrier does geometrically
Source: https://mathoverflow.net/questions/504381

For the displayed corotational ansatz the scalar equation contains
sin(2v)/(2r²), not sin(v)/(2r²). Take b > π, reversing the angle for
b < −π. The profiles 2 arctan(μ r) are rescaled inverse stereographic
projections. At finite scale they never reach the south pole. The
boundary overshoot leaves room for a strictly positive correction B
away from the center. This matters even if B is arbitrarily small.

We interpret the collapsing comparison barrier of Chang–Ding–Ye,
Finite-time blow-up of the heat flow of harmonic maps from surfaces
(1992). Its lower bound along times increasing to the collapse time
is the input, with μ the inverse scale. We do not reprove the parabolic
comparison theorem. E is the usual Dirichlet energy inside radius r
with the factor 1/2, d is the radial derivative. For every fixed small
radius, eventually a FULL sphere is swept out inside it. The square
completion below shows that at least 4π energy concentrates there,
and gives a lower bound on the peak gradient. This explains the
singularity forced by the barrier. Covering the sphere at the initial
time alone would not give the finite-time conclusion.
-/

open Filter Real Set
open scoped Topology
namespace OMA.S_mo_504381

theorem main : ∀ (v d E : ℕ → ℝ → ℝ) (B : ℝ → ℝ) (scale : ℕ → ℝ),
    Tendsto scale atTop atTop →
    (∀ n, v n 0 = 0 ∧ E n 0 = 0 ∧ ContinuousOn (v n) (Icc 0 1) ∧
      ContinuousOn (E n) (Icc 0 1)) →
    (∀ n r, r ∈ Ioo (0:ℝ) 1 → HasDerivAt (v n) (d n r) r ∧
      HasDerivAt (E n) (π * (r * d n r ^ 2 + sin (v n r) ^ 2 / r)) r) →
    (∀ r ∈ Ioc (0:ℝ) 1, 0 < B r ∧ ∀ᶠ n in atTop,
      2 * arctan (scale n * r) + B r ≤ v n r) →
    ∀ r ∈ Ioc (0:ℝ) 1, ∀ᶠ n in atTop,
      (∃ s ∈ Ioc 0 r, v n s = π ∧ 4 * π ≤ E n s) ∧
      ∃ c ∈ Ioo 0 r, π / r ≤ d n c := by
  sorry

end OMA.S_mo_504381
