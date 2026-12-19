import Mathlib

/-!
# A local sup-versus-integral inequality fails for entire functions of exponential type
Source: https://mathoverflow.net/questions/121416

The asker wants to know whether an entire function `f` of exponential type satisfies
`|f(a)| ≤ C ∫_{a-1/2}^{a+1/2} |f(x)| dx` for every real `a`, with an absolute constant `C`,
or at the very least with a constant `C` depending on `f` only.

Claim (negative answer, even in the weakest form): there is an entire function `f` of exponential
type (`‖f z‖ ≤ A * exp (B * ‖z‖)` for all complex `z`) such that no constant `C` works, that is, for
every real `C` there is a real `a` with `C * ∫_{a-1/2}^{a+1/2} ‖f x‖ dx < ‖f a‖`.
-/

namespace OMA.S_mo_121416

theorem main : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∃ A B : ℝ, ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp (B * ‖z‖)) ∧
    ∀ C : ℝ, ∃ a : ℝ, C * ∫ x in (a - 1 / 2)..(a + 1 / 2), ‖f (x : ℂ)‖ < ‖f (a : ℂ)‖ := by
  sorry

end OMA.S_mo_121416
