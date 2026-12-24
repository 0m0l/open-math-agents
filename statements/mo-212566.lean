import Mathlib

/-!
# Is there a quotient of c₀ without the approximation property?

Source: https://mathoverflow.net/questions/212566 (user136256, CC BY-SA).
Credit: @jeremyfo

The source: the famous example of Enflo of a Banach space without the approximation property
is actually a subspace of `c₀`. Is there a quotient of `c₀` without the approximation
property?

`main` states that such a quotient exists, as the question is asked. A negative answer (every
quotient of `c₀` has the approximation property) is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* `c₀` is the Banach space of real sequences tending to zero with the sup norm, that is
  `C₀(ℕ, ℝ)` for the discrete topology of `ℕ`. The source does not name the scalar field. The
  real field is chosen here.
* A quotient of `c₀` is the quotient `c₀ ⧸ M` by a closed linear subspace `M`, with the
  quotient norm.
* The approximation property is Grothendieck's: for every compact set `K` and every `ε > 0`
  there is a bounded linear operator `T` of finite rank with `‖T x - x‖ < ε` for all `x ∈ K`.
  It is stated for seminormed spaces only so that it applies to `c₀ ⧸ M` before `M` is known
  to be closed. In `main` the subspace `M` is closed, so `c₀ ⧸ M` is a Banach space.
-/

namespace OMA.S_mo_212566

open scoped ZeroAtInfty

universe u

/-- The approximation property: the identity is approximated, uniformly on compact sets, by
bounded linear operators of finite rank. -/
def HasApproximationProperty (X : Type u) [SeminormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ T : X →L[ℝ] X, FiniteDimensional ℝ (LinearMap.range (T : X →ₗ[ℝ] X)) ∧
      ∀ x ∈ K, ‖T x - x‖ < ε

theorem main :
    ∃ M : Submodule ℝ C₀(ℕ, ℝ), IsClosed (M : Set C₀(ℕ, ℝ)) ∧
      ¬ HasApproximationProperty (C₀(ℕ, ℝ) ⧸ M) := by
  sorry

end OMA.S_mo_212566
