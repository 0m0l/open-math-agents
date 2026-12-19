import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Intersection of Sobolev space with the space of continuous functions

Source: https://mathoverflow.net/questions/303313, question body (Edit): to show that
`H = H^1(Ω) ∩ C(Ω)` with the `H^1` norm is not complete, the question gives "a classical
example": `x_m(t) = 0` on `[0, 1/2]`, `x_m(t) = 1` on `[a_m, 1]`, `a_m = 1/2 + 1/m`, and states
that `x_m` is Cauchy (but does not converge in `H`).
Credit: @yhay81

Conventions: `Ω = (0, 1)`. The question does not say how `x_m` goes from `0` to `1` on
`[1/2, a_m]`; the statement uses the linear interpolation, `x_m(t) = max 0 (min 1 (m (t - 1/2)))`,
for `m ≥ 2`. These functions are Lipschitz, so their weak derivative is the classical derivative
almost everywhere, which is Mathlib's `deriv`. The `H^1(0,1)` distance is
`‖f - g‖ = (∫_0^1 (f - g)^2 + ∫_0^1 (f' - g')^2)^{1/2}`. The statement is the claim that
`(x_m)_{m ≥ 2}` is Cauchy for this distance.

Not stated here: the question's main questions Q1 and Q2 about `H`, and whether `H` is complete
(the comments discuss this for general `Ω`).
-/

namespace OMA.S_mo_303313

open Real

/-- The question's `x_m`, interpolated linearly on `[1/2, 1/2 + 1/m]`. -/
noncomputable def x (m : ℕ) (t : ℝ) : ℝ := max 0 (min 1 ((m : ℝ) * (t - 1 / 2)))

/-- The `H^1(0,1)` distance. -/
noncomputable def dist1 (f g : ℝ → ℝ) : ℝ :=
  √((∫ t in (0 : ℝ)..1, (f t - g t) ^ 2) + ∫ t in (0 : ℝ)..1, (deriv f t - deriv g t) ^ 2)

/-- The question's claim: `(x_m)_{m ≥ 2}` is a Cauchy sequence in the `H^1(0,1)` norm. -/
theorem main :
    ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → 2 ≤ m → 2 ≤ n → dist1 (x m) (x n) < ε := by
  sorry

end OMA.S_mo_303313
