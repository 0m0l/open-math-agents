import Mathlib

/-!
# Real part of a difference of Riemann zeta values and degree-2 algebraic curves

Source: https://mathoverflow.net/questions/196581

Let `f(s) = Re(zeta(s / 2) - zeta((1 - s) / 2))` for `s in C`.
The question observes that away from the vertical line `Re(s) = 1 / 2`, the zero locus
of `f` contains a closed curve closely approximated by a degree-2 algebraic curve passing
near the poles `s = 2` and `s = -1`, and asks why this occurs and whether `f` vanishes
identically on a degree-2 algebraic curve.

We state:
1. The exact symmetries `f(1 - s) = -f(s)` and `f(conj s) = f(s)`, and vanishing on
   the vertical line `Re(s) = 1 / 2`.
2. The polar-part decomposition `zeta(s / 2) - zeta((1 - s) / 2) = 2 / (s - 2) + 2 / (s + 1) + h(s)`
   with `h` entire, and the exact zero locus of the polar part:
   `Re(2 / (s - 2) + 2 / (s + 1)) = 0` iff `Re(s) = 1 / 2` or
   `(Re(s) - 1 / 2)^2 + Im(s)^2 = 9 / 4`.
3. Non-algebraicity of degree at most 2: for every real polynomial
   `Q(x, y) = A x^2 + B x y + C y^2 + D x + E y + F` whose zero locus contains infinitely
   many points outside `x = 1 / 2`, `f` does not vanish identically on
   `{x + i y | Q(x, y) = 0} \ {2, -1}`.
-/

namespace OMA.S_mo_196581

/-- The meromorphic function `g(s) = zeta(s / 2) - zeta((1 - s) / 2)`. -/
noncomputable def zetaDiff (s : ℂ) : ℂ :=
  riemannZeta (s / 2) - riemannZeta ((1 - s) / 2)

/-- The real-valued function `f(s) = Re(zeta(s / 2) - zeta((1 - s) / 2))`. -/
noncomputable def f (s : ℂ) : ℝ :=
  (zetaDiff s).re

/-- General real polynomial of degree at most 2 in `(x, y)`. -/
def quadPoly (A B C D E F : ℝ) (x y : ℝ) : ℝ :=
  A * x ^ 2 + B * x * y + C * y ^ 2 + D * x + E * y + F

theorem main :
    (∀ s : ℂ, f (1 - s) = -f s) ∧
    (∀ s : ℂ, f (starRingEnd ℂ s) = f s) ∧
    (∀ y : ℝ, f ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) = 0) ∧
    (∃ h : ℂ → ℂ, Differentiable ℂ h ∧
      ∀ s : ℂ, s ≠ 2 → s ≠ -1 →
        zetaDiff s = 2 / (s - 2) + 2 / (s + 1) + h s) ∧
    (∀ s : ℂ, s ≠ 2 → s ≠ -1 →
      ((2 / (s - 2) + 2 / (s + 1) : ℂ).re = 0 ↔
        s.re = 1 / 2 ∨ (s.re - 1 / 2) ^ 2 + s.im ^ 2 = 9 / 4)) ∧
    (∀ A B C D E F : ℝ,
      Set.Infinite {p : ℝ × ℝ | quadPoly A B C D E F p.1 p.2 = 0 ∧ p.1 ≠ 1 / 2} →
      ∃ p : ℝ × ℝ,
        quadPoly A B C D E F p.1 p.2 = 0 ∧
        (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ≠ 2 ∧
        (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ≠ -1 ∧
        f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ≠ 0) := by
  sorry

end OMA.S_mo_196581
