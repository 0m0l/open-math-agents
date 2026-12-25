import Mathlib

namespace OMA.S_mo_74895

/-!
# Beltrami coefficients and oriented linear conformal structures on R^2

Source: https://mathoverflow.net/q/74895 (question body EDIT identifies the space of oriented
linear conformal structures GL+(2, R) / CO+(2, R) on R^2 with the open unit disk D).

Formalized here are the exact algebraic and analytic properties of this identification via the
Beltrami coefficient mu = b / a of an orientation-preserving R-linear map f(z) = a z + b conj(z):
(1) if det_R(f) = |a|^2 - |b|^2 > 0, then a != 0, mu = b / a lies in the open unit disk (||mu|| < 1),
    and f obeys the sharp quasiconformal stretch bounds (||a|| - ||b||) ||z|| <= ||f(z)|| <=
    (||a|| + ||b||) ||z||;
(2) the quasiconformal dilatation K = (1 + ||mu||) / (1 - ||mu||) satisfies K >= 1, with K = 1
    if and only if mu = 0 if and only if b = 0 (f is C-linear / conformal);
(3) left multiplication by any c in C* (the conformal group CO+(2, R)) leaves the Beltrami
    coefficient invariant: (c b) / (c a) = b / a;
(4) the Möbius composition identity on D: for all mu1, mu2 in C with ||mu1|| < 1 and ||mu2|| < 1,
    |1 + conj(mu1) * mu2|^2 - |mu1 + mu2|^2 = (1 - |mu1|^2) * (1 - |mu2|^2) > 0, hence
    1 + conj(mu1) * mu2 != 0 and ||(mu1 + mu2) / (1 + conj(mu1) * mu2)|| < 1;
(5) conversely, every mu with ||mu|| < 1 arises from the orientation-preserving R-linear map
    z |-> z + mu * conj(z) with positive Jacobian 1 - |mu|^2 > 0 and Beltrami coefficient mu.

Not formalized: Earle-Eells contractibility of Diff_0(S^2) / SO(3) or global quotient topology
on C^infty(R^2, D) / Diff_0(R^2).

Credit: @yhay81
-/

theorem main : (∀ (a b : ℂ), 0 < Complex.normSq a - Complex.normSq b → a ≠ 0 ∧ ‖b / a‖ < 1 ∧ ∀ z : ℂ, (‖a‖ - ‖b‖) * ‖z‖ ≤ ‖a * z + b * star z‖ ∧ ‖a * z + b * star z‖ ≤ (‖a‖ + ‖b‖) * ‖z‖) ∧ (∀ (a b : ℂ), 0 < Complex.normSq a - Complex.normSq b → let μ := b / a; 1 ≤ (1 + ‖μ‖) / (1 - ‖μ‖) ∧ ((1 + ‖μ‖) / (1 - ‖μ‖) = 1 ↔ b = 0)) ∧ (∀ (c a b : ℂ), c ≠ 0 → a ≠ 0 → (c * b) / (c * a) = b / a) ∧ (∀ (μ1 μ2 : ℂ), ‖μ1‖ < 1 → ‖μ2‖ < 1 → Complex.normSq (1 + star μ1 * μ2) - Complex.normSq (μ1 + μ2) = (1 - Complex.normSq μ1) * (1 - Complex.normSq μ2) ∧ 1 + star μ1 * μ2 ≠ 0 ∧ ‖(μ1 + μ2) / (1 + star μ1 * μ2)‖ < 1) ∧ (∀ μ : ℂ, ‖μ‖ < 1 → 0 < Complex.normSq (1 : ℂ) - Complex.normSq μ ∧ μ / (1 : ℂ) = μ) := by sorry

end OMA.S_mo_74895
