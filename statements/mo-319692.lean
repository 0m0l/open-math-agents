import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Attainment of minimal height and lower bound on the essential minimum

Source: https://mathoverflow.net/questions/319692 (question body: "there
exists ε > 0 such that the set {x ∈ C(K̄) : ĥ(x) < ε} is finite. It thus
follows that there exists an algebraic point on C of minimal height. ... let
S(C) be the set of real numbers r such that #{x ∈ C(K̄) : ĥ(x) ≤ r} = ∞ and
let h_min(C) = inf S(C)").

For any type `X`, function `h : X → ℝ`, and `ε : ℝ` such that the sublevel set
`{x : X | h x < ε}` is finite:
1. If `{x : X | h x < ε}` is nonempty, then `h` attains a global minimum on
   `X`: `∃ x₀ : X, ∀ x : X, h x₀ ≤ h x`.
2. If `S := {r : ℝ | {x : X | h x ≤ r}.Infinite}` is nonempty, then every
   `r ∈ S` satisfies `ε ≤ r`, and hence `ε ≤ sInf S`.

Credit: @yhay81

Not stated: Bogomolov's conjecture for curves of genus `g ≥ 2`, the
Néron-Tate height on Jacobians, or comparison of the essential minimum with
the Faltings height.
-/

namespace OMA.S_mo_319692

/-- Finite sublevel set `{x | h x < ε}` implies existence of a global minimizer
(when nonempty) and the lower bound `ε ≤ sInf {r | {x | h x ≤ r}.Infinite}`. -/
theorem main :
    ∀ (X : Type) (h : X → ℝ) (ε : ℝ),
      {x : X | h x < ε}.Finite →
      ({x : X | h x < ε}.Nonempty → ∃ x₀ : X, ∀ x : X, h x₀ ≤ h x) ∧
      ({r : ℝ | {x : X | h x ≤ r}.Infinite}.Nonempty →
        ε ≤ sInf {r : ℝ | {x : X | h x ≤ r}.Infinite}) := by
  sorry

end OMA.S_mo_319692
