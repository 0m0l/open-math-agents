import Mathlib

/-!
# positive solutions of `f' = f ∘ f`

Source: https://mathoverflow.net/questions/234984 (2016).
Credit: @yhay81

The question asks whether the functional differential equation `f'(x) = f(f(x))` has nonzero
solutions, and how to characterize them. A comment on the source page points to Problem B5 of
the 2010 Putnam competition and states that there are no solutions that are always positive
and defined on the entire real line. That precise claim is stated here: a differentiable
function `f : ℝ → ℝ` with `deriv f x = f (f x)` for every real `x` cannot be positive
everywhere.

Not stated here: the existence of nonzero solutions on smaller domains, and the analytic or
numerical methods the question asks for.
-/

namespace OMA.S_mo_234984

/-- A differentiable `f : ℝ → ℝ` with `f' = f ∘ f` is not positive everywhere. -/
theorem main :
    ∀ f : ℝ → ℝ, Differentiable ℝ f → (∀ x, deriv f x = f (f x)) → ¬ ∀ x, 0 < f x := by
  sorry

end OMA.S_mo_234984
