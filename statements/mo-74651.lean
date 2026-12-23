import Mathlib

/-!
# Adjunction Formula (on surfaces)
Source: https://mathoverflow.net/questions/74651

Numerical consequence of adjunction for a smooth connected proper curve D.
We work in additive Picard notation on D: `A` and `N` are the restrictions
of the surface canonical class and of O_X(D), so their degrees are K_X.D
and D². `K` is the curve canonical class. The curve Riemann-Roch formula
is used in its Serre-dual form, with `h` the dimension of global sections
and `g` the genus. The structure sheaf has Euler characteristic 1-g.
-/
namespace OMA.S_mo_74651

theorem main : ∀ {P : Type*} [AddCommGroup P] (deg : P →+ ℤ) (h : P → ℕ)
    (g : ℕ) (A N K : P) (adj : K = A + N)
    (rr : ∀ L : P, (h L : ℤ) - h (K - L) = deg L + 1 - g),
    deg A + deg N + 2 * (1 - (g : ℤ)) = 0 ∧
    (deg A + deg N + (1 - (g : ℤ)) = 0 ↔ g = 1) := by
  sorry

end OMA.S_mo_74651
