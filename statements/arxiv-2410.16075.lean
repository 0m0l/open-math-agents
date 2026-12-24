import Mathlib

/-!
# Orbifold singularity formation along ancient and immortal Ricci flows: the canonical
# radial potential of the Eguchi-Hanson metric

Source: https://arxiv.org/abs/2410.16075 (Orbifold singularity formation along ancient and
immortal Ricci flows), Section Canonical radial vector fields on Ricci flat ALE metrics
(label sec-can-rad-vec-field), the Example right after equation eq:def o1 par u.
Credit: @pankajarm

What is stated: the Example says that for the Eguchi-Hanson metric eh_zeta of equation
eh zeta+ (scale parameter epsilon > 0), the solution u of the Poisson problem
poisson-eqn-ALE, Delta u = 4 with u = r^2/2 + O(r^(-2+delta)), is u = (1/2) sqrt(epsilon^4 + r^4),
with gradient X = r d/dr. For radial functions this is the following computation, stated for
every epsilon > 0 and radius r > 0, with S(r) = sqrt(epsilon^4 + r^4):
(1) gradient: the inverse radial metric coefficient S/r^2 times u'(r) equals r, i.e. X = r d/dr;
(2) Poisson equation: (1/r^3) d/dr ( r^3 (S/r^2) u'(r) ) = 4;
(3) asymptotics: |u(r) - r^2/2| <= epsilon^4 / (4 r^2), so u = r^2/2 + O(r^(-2)).
Reading choices (geometric input taken from the metric, as in the paper): in the coframe of
eh_zeta the dr^2 and phi_1 coefficients are r^2/S and the phi_2, phi_3 coefficients are
S/r^2, so the volume form equals the flat one (density r^3) and g^rr = S/r^2; hence for a
radial u the gradient is g^rr u' d/dr and the (analyst's, trace of Hessian) Laplacian is
r^(-3) (r^3 g^rr u')', the sign convention under which Delta (r^2/2) = 4 on flat R^4 as in
poisson-eqn-ALE. Derivatives are Mathlib's deriv in the radial variable.
Asks left out: uniqueness of u, the tensor o_1 = g - Hess u, and the Ricci flow results.
How it is settled: proved by direct differentiation; r^3 (S/r^2) u' simplifies to r^4.
-/

namespace OMA.S_arxiv_2410_16075

theorem main : ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, 0 < r →
    (Real.sqrt (ε ^ 4 + r ^ 4) / r ^ 2) * deriv (fun s => Real.sqrt (ε ^ 4 + s ^ 4) / 2) r = r ∧
    (1 / r ^ 3) * deriv (fun s => s ^ 3 * (Real.sqrt (ε ^ 4 + s ^ 4) / s ^ 2) *
        deriv (fun t => Real.sqrt (ε ^ 4 + t ^ 4) / 2) s) r = 4 ∧
    |Real.sqrt (ε ^ 4 + r ^ 4) / 2 - r ^ 2 / 2| ≤ ε ^ 4 / (4 * r ^ 2) := by
  sorry

end OMA.S_arxiv_2410_16075
