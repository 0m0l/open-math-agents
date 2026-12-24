import Mathlib

/-!
# Fibers over infinity of Landau-Ginzburg models

Ivan Cheltsov and Victor Przyjalkowski, *Fibers over infinity of Landau-Ginzburg
models*, Section 1, the example labelled example:X66P1112233: the toric Landau-Ginzburg model of a
smooth intersection of two sextics in P(1,1,1,2,2,3,3).
https://arxiv.org/abs/2005.01534

Credit: @pankajarm

The Laurent polynomial p = (x+y+1)^6 (z+t+1)^6/(x^3 y z^3 t) under the change of
variables x = a^2 c/(b^3 d), y = a c/(b^2 d) - a^2 c/(b^3 d) - 1, z = c, t = d - c - 1
becomes d^4/((a b c - a^2 c - b^3 d)(d - c - 1)), so that the pencil p = lambda is
mapped to the pencil of quintics d^4 = lambda (a b c - a^2 c - b^3 d)(d - c - 1).
The paper prints a^3 c in place of a^2 c in the quintic; direct substitution gives
a^2 c (both terms then have degree three), and that corrected form is stated here.
The statement is over the complex numbers, at points where all the variables x, y, z,
t, a, b, c, d are nonzero (the open torus where the birational map is defined).
-/

namespace OMA.S_arxiv_2005_01534

/-- The toric Landau-Ginzburg model of the paper. -/
noncomputable def p (x y z t : ℂ) : ℂ := (x + y + 1) ^ 6 * (z + t + 1) ^ 6 / (x ^ 3 * y * z ^ 3 * t)

theorem main : ∀ a b c d lam : ℂ, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
    a * b * c - a ^ 2 * c - b ^ 3 * d ≠ 0 → d - c - 1 ≠ 0 →
    p (a ^ 2 * c / (b ^ 3 * d)) (a * c / (b ^ 2 * d) - a ^ 2 * c / (b ^ 3 * d) - 1) c (d - c - 1)
        = d ^ 4 / ((a * b * c - a ^ 2 * c - b ^ 3 * d) * (d - c - 1)) ∧
    (p (a ^ 2 * c / (b ^ 3 * d)) (a * c / (b ^ 2 * d) - a ^ 2 * c / (b ^ 3 * d) - 1) c (d - c - 1)
        = lam ↔ d ^ 4 = lam * (a * b * c - a ^ 2 * c - b ^ 3 * d) * (d - c - 1)) := by
  sorry

end OMA.S_arxiv_2005_01534
