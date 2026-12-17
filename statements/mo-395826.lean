import Mathlib

/-!
# Exponential decay of the infinite product of cosines cos z cos(z/3) cos(z/5) ...
Source: https://mathoverflow.net/questions/395826
The asker studies F(z) = cos(z) cos(z/3) cos(z/5) cos(z/7) ... and asks for its growth rates on the real
axis and, more generally, magnitude bounds on horizontal lines.
Claim proved: the product converges (Multipliable) for every complex z, and there is an absolute constant
c > 0 such that on every horizontal line Im z = y one has |F(x + i y)| <= C(y) exp(-c |x|) for all real x,
that is, F decays exponentially along every horizontal line (in particular on the real axis, y = 0).
-/

namespace OMA.S_mo_395826

/-- The infinite product `cos z * cos (z/3) * cos (z/5) * ...`. -/
noncomputable def F (z : ℂ) : ℂ := ∏' n : ℕ, Complex.cos (z / (2 * (n : ℂ) + 1))

theorem main :
    (∀ z : ℂ, Multipliable (fun n : ℕ => Complex.cos (z / (2 * (n : ℂ) + 1)))) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, ∃ C : ℝ, ∀ x : ℝ,
      ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (-c * |x|) := by
  sorry

end OMA.S_mo_395826
