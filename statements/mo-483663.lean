import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Basic

/-!
# Division-free quadratic equations for a Steiner conic over a division ring

Source: https://mathoverflow.net/questions/483663
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

Use the two tangent forms and the secant form as homogeneous coordinates.
The conic equation on the chart where the secant form is nonzero is
`x 1 = x 0 * (x 1)⁻¹ * x 2`, with the pencil parameter absorbed into
the choice of the first tangent form. We ask whether there is an
equivalent homogeneous quadratic equation. Coefficients in a term may
appear on either side of, or between, its two coordinate factors.
-/

namespace OMA.S_mo_483663

open scoped BigOperators

/-- A homogeneous quadratic expression with ordered factors over a division ring. -/
def quadraticValue {D : Type} [DivisionRing D] {n : ℕ}
    (i j : Fin n → Fin 3) (a b c : Fin n → D) (x : Fin 3 → D) : D :=
  ∑ t, a t * x (i t) * b t * x (j t) * c t

theorem main :
    ∀ (D : Type) [DivisionRing D],
      ∃ (n : ℕ) (i j : Fin n → Fin 3) (a b c : Fin n → D),
        ∀ x : Fin 3 → D, x 1 ≠ 0 →
          (quadraticValue i j a b c x = 0 ↔ x 1 = x 0 * (x 1)⁻¹ * x 2) := by
  sorry

end OMA.S_mo_483663
