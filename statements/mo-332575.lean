import Mathlib

/-!
# The function `-ln|1 - x^2|` and Tamura's conditions for the Reeb foliation

Source: https://mathoverflow.net/questions/332575, question body, Remark 1.
Credit: @yhay81

To define the Reeb foliation one fixes an even function `f : (-1, 1) → ℝ`. The question quotes
Tamura's book (Topology of Foliations), which assumes, as `x → ±1` and for every `k = 0, 1, 2, ...`,
`f^(k)(x) → +∞` and `(1/f'(x))^(k) → 0`. In Remark 1 the asker notes that the Manifold Atlas page
on foliations takes `f(x) = -ln|1 - x^2|`, and that for this `f` one has `(1/f')'(±1) ≠ 0`, so
the second condition fails for `k = 1`.

That remark is stated here, for `f x = -Real.log |1 - x ^ 2|` (`Real.log` of the absolute value is
the natural logarithm `ln|·|`; only the values on `(-1, 1)` matter for the limits): `f` tends to
`+∞` as `x → 1⁻` and as `x → (-1)⁺` (the `k = 0` part of the first condition holds), while the
derivative of `1 / f'` tends to `-1`, not to `0`, at both ends. One-sided limits inside
`(-1, 1)` are written with `𝓝[<] 1` and `𝓝[>] (-1)`; derivatives are Mathlib's `deriv`.

Not stated here: Question 1 (why Tamura assumes the conditions), Remark 2 (holonomy) and
Question 2 (when different choices of `f` give equivalent foliations).
-/

open Filter Topology

namespace OMA.S_mo_332575

/-- The function `-ln|1 - x^2|` used for the Reeb foliation on the Manifold Atlas page. -/
noncomputable def reebF (x : ℝ) : ℝ := -Real.log |1 - x ^ 2|

/-- For `f = -ln|1 - x^2|`, `f → +∞` at both ends of `(-1, 1)`, but `(1/f')'` tends to `-1 ≠ 0`
at both ends, so Tamura's condition `(1/f')^(k) → 0` fails for `k = 1`. -/
theorem main :
    Tendsto reebF (𝓝[<] 1) atTop ∧ Tendsto reebF (𝓝[>] (-1)) atTop ∧
      Tendsto (deriv fun y => 1 / deriv reebF y) (𝓝[<] 1) (𝓝 (-1)) ∧
      Tendsto (deriv fun y => 1 / deriv reebF y) (𝓝[>] (-1)) (𝓝 (-1)) := by
  sorry

end OMA.S_mo_332575
