import Mathlib

/-!
Question 1 (MathOverflow 362117). The proposed equality is false.
Work on the finite charts of the Riemann sphere, with z = w². This is
the quadratic Galois cover, with deck involution w ↦ -w. Infinity lies
over infinity. A finite value is branched iff some point over it has
zero complex derivative.

For any nonzero polynomial r choose the single generator g = r(z) w.
We check rational recovery of w, and minimality of the monic equation
T² - z r(z)² by ruling out every lower-degree relation after clearing
denominators. For its discriminant 0² - 4·1·(-z r(z)²), the spurious
finite zeros are exactly the nonzero zeros of r. With r = X - 1,
the two sheets have equal generator values at 1 but neither ramifies.
-/
namespace OMA.S_mo_362117
open Polynomial

noncomputable def cover (w : ℂ) := w ^ 2
noncomputable def gen (r : ℂ[X]) (w : ℂ) := r.eval (cover w) * w
noncomputable def constantTerm (r : ℂ[X]) (z : ℂ) := -(z * r.eval z ^ 2)
noncomputable def disc (r : ℂ[X]) (z : ℂ) := (0 : ℂ)^2 - 4 * 1 * constantTerm r z
def branch (z : ℂ) := ∃ w, cover w = z ∧ deriv cover w = 0

theorem main :
    (∀ w t : ℂ, cover t = cover w ↔ t = w ∨ t = -w) ∧
    (∀ z : ℂ, branch z ↔ z = 0) ∧
    (∀ r : ℂ[X], r ≠ 0 →
      (∀ w, r.eval (cover w) ≠ 0 → gen r w / r.eval (cover w) = w) ∧
      (∀ w, gen r w ^ 2 + constantTerm r (cover w) = 0) ∧
      (∀ A B : ℂ[X], (∀ w, A.eval (cover w) * gen r w + B.eval (cover w) = 0) →
        A = 0 ∧ B = 0) ∧
      (∀ z, disc r z = 0 ↔ branch z ∨ r.eval z = 0)) ∧
    ((X - 1 : ℂ[X]) ≠ 0 ∧ disc (X - 1) 1 = 0 ∧ ¬branch 1) := by
  sorry
end OMA.S_mo_362117
