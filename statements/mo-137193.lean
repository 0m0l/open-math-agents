import Mathlib

/-!
# A complex differentiable function is infinitely differentiable

Source: https://mathoverflow.net/questions/137193
Credit: @vince-gonzalez

The post calls a complex-valued local martingale analytic when `dX = X⁽¹⁾ dB` with `X⁽¹⁾` again such
a martingale, and so on at every order, and asks for an explicit description of these processes.

Formalized here is the deterministic fact that the name borrows from: a function on `ℂ` which is
complex differentiable is of class `Cⁿ` for every `n`. One complex derivative already forces all
the others, which is why requiring a process to be differentiable to every order in the post's
sense is the right stochastic analogue of being holomorphic.

NOT captured: filtrations, probability spaces, Brownian motion, local martingales, stochastic
differentials and iterated stochastic integrals, stopping times, and the explicit description of
these processes the post asks for.
-/

namespace OMA.S_mo_137193

theorem main : ∀ (f : ℂ → ℂ), Differentiable ℂ f → ∀ n : ℕ, ContDiff ℂ (n : WithTop ℕ∞) f := by
  sorry

end OMA.S_mo_137193
