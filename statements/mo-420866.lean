import Mathlib

/-!
# Positivity after reverting a quintic power series

Source: Vladimir Dotsenko, https://mathoverflow.net/questions/420866

The question asks for a direct combinatorial argument that the inverse of the formal
series `t - t² + t⁵ / 120` has property S. For that inverse `f`, property S means
coefficientwise nonnegativity of `g (f - X)`, where `g (z) = z - z² + z⁵ / 120`.
The first conjunct also gives existence and uniqueness of the inverse with zero constant term.
-/

namespace OMA.S_mo_420866

open PowerSeries
open scoped PowerSeries

/-- Evaluation of the quintic at a rational formal power series. -/
noncomputable def g (z : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  z - z ^ 2 + C (1 / 120 : ℚ) * z ^ 5

theorem main :
    (∃! f : ℚ⟦X⟧, constantCoeff f = 0 ∧ g f = X) ∧
      ∀ f : ℚ⟦X⟧, constantCoeff f = 0 → g f = X →
        ∀ n : ℕ, 0 ≤ coeff n (g (f - X)) := by
  sorry

end OMA.S_mo_420866
