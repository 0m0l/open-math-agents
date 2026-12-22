import Mathlib

/-!
# A trajectory of a differential inclusion need not be a solution of an ODE x' = F(x)
Source: https://mathoverflow.net/questions/218345
The asker wants conditions on a set-valued map `h` (not single-valued) guaranteeing that every trajectory `x`
of `x'(t) ∈ h(x(t))` solves `x' = F(x)` for some (continuous) function `F` with `F(x) ∈ h(x)`.
Claim: no such conclusion holds without a restriction on the trajectory, even for the best behaved
non-single-valued map, the constant map `h(x) = [-1, 1]` (convex, compact values, constant hence Lipschitz).
Namely the trajectory `x(t) = sin t` satisfies `x'(t) ∈ h(x(t))` for all `t`, but there is no function `F : ℝ → ℝ`
at all (continuous or not) with `x'(t) = F(x(t))` for all `t`, since the trajectory passes through `0`
with velocity `1` and with velocity `-1`.
-/

namespace OMA.S_mo_218345

theorem main :
    ∃ (h : ℝ → Set ℝ) (x : ℝ → ℝ),
      (∀ y, h y = Set.Icc (-1) 1) ∧
      (∀ t, HasDerivAt x (deriv x t) t ∧ deriv x t ∈ h (x t)) ∧
      ¬ ∃ F : ℝ → ℝ, ∀ t, F (x t) = deriv x t := by
  sorry

end OMA.S_mo_218345
