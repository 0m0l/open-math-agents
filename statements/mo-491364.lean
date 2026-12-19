import Mathlib

/-!
# MathOverflow 491364: Uniqueness of the Schwarzian Derivative

Source: https://mathoverflow.net/questions/491364
Credit: @YevhenDiachenko0

The Schwarzian derivative `s(f) = (f''/f')' - (1/2) (f''/f')^2` of an analytic function with `f' ≠ 0`
satisfies the composition rule `s(f ∘ λ) = (λ')^2 * (s(f) ∘ λ) + s(λ)`.  The question: if an operator
`S` on local analytic functions satisfies the same rule, is `S` necessarily a constant multiple of `s`?

Conventions: we work in a local coordinate, i.e. with open subsets of `ℂ`.  A local analytic function
is a map `ℂ → ℂ` that is analytic with nowhere vanishing derivative on an open set `U` (its values
outside `U` are irrelevant junk), and `S` sends functions to functions.  The rule is assumed at every
point of `U` whenever `λ` is such a function on `U`, `f` is such a function on an open `V`, and
`λ` maps `U` into `V`.  The conclusion asks for one constant `c` with `S f = c * s(f)` on `U` for every
such local function `f` on every open `U`.
-/

namespace OMA.S_mo_491364

/-- The Schwarzian derivative `s(f) = (f''/f')' - (1/2) (f''/f')^2`. -/
noncomputable def schwarzian (f : ℂ → ℂ) : ℂ → ℂ :=
  fun z => deriv (fun w => deriv (deriv f) w / deriv f w) z
    - (1 / 2) * (deriv (deriv f) z / deriv f z) ^ 2

theorem main : ∀ S : (ℂ → ℂ) → (ℂ → ℂ),
    (∀ (U V : Set ℂ) (f lam : ℂ → ℂ), IsOpen U → IsOpen V →
      AnalyticOnNhd ℂ lam U → AnalyticOnNhd ℂ f V → Set.MapsTo lam U V →
      (∀ z ∈ U, deriv lam z ≠ 0) → (∀ w ∈ V, deriv f w ≠ 0) →
      ∀ z ∈ U, S (f ∘ lam) z = (deriv lam z) ^ 2 * S f (lam z) + S lam z) →
    ∃ c : ℂ, ∀ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U → AnalyticOnNhd ℂ f U →
      (∀ z ∈ U, deriv f z ≠ 0) → ∀ z ∈ U, S f z = c * schwarzian f z := by
  sorry

end OMA.S_mo_491364
