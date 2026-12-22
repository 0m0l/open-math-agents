import Mathlib

/-!
# An algebraic differential equation for the series of cubes

Source: https://mathoverflow.net/questions/252570
Credit: @FahadSirafy

This states the question for the series with coefficients all equal to one at
cube exponents, as in the title. The differential equation is a nonzero
polynomial over `ℂ` in `X` and finitely many formal derivatives of the series,
including the series itself as the zeroth derivative.
-/

open scoped PowerSeries

namespace OMA.S_mo_252570

/-- The formal series `∑ n ≥ 0, X^(n^3)`. -/
noncomputable def cubeSeries : ℂ⟦X⟧ := by
  classical
  exact PowerSeries.mk (fun k => if ∃ n : ℕ, n ^ 3 = k then 1 else 0)

/-- The `none` variable represents `X`, and `some i` represents the `i`th derivative. -/
noncomputable def differentialVariable (r : ℕ) : Option (Fin (r + 1)) → ℂ⟦X⟧
  | none => PowerSeries.X
  | some i => (PowerSeries.derivative ℂ)^[i.val] cubeSeries

theorem main :
    ∃ (r : ℕ) (P : MvPolynomial (Option (Fin (r + 1))) ℂ),
      P ≠ 0 ∧ P.eval₂ PowerSeries.C (differentialVariable r) = 0 := by
  sorry

end OMA.S_mo_252570
