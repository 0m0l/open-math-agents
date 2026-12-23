import Mathlib

/-!
# Optimality condition for non-differentiable constrained convex optimization problem

Source: https://mathoverflow.net/questions/167745
Credit: @haraldschilly

For a convex function `f : ℝⁿ → ℝ` and a convex set `D ⊆ ℝⁿ`, a point `x ∈ D` minimizes `f`
over `D` if and only if some subgradient `v ∈ ∂f(x)` satisfies `vᵀ(y - x) ≥ 0` for all `y ∈ D`.
The question takes `f` convex and real valued on all of `ℝⁿ` (as in Boyd, Section 4.2.3, which it
generalizes), so `f` is stated on `EuclideanSpace ℝ (Fin n)` with `ConvexOn ℝ Set.univ f`.
Optimality of `x` is Mathlib's `IsMinOn f D x` (`f x ≤ f y` for all `y ∈ D`), with `x ∈ D` assumed.
Mathlib has no subdifferential, so it is written out: `v ∈ ∂f(x)` means `f x + ⟪v, y - x⟫ ≤ f y` for every `y`.
This is a known result: the case of finite `f` in Rockafellar, Convex Analysis (1970), Theorem 27.4.
The question was answered by its author in an edit, via the sum rule. A Lean proof is in
https://github.com/haraldschilly/math-nonsmooth-optimality (same Mathlib pin as the checker).
-/

namespace OMA.S_mo_167745

theorem main : ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n))),
    ConvexOn ℝ Set.univ f → Convex ℝ D → ∀ x ∈ D,
      (IsMinOn f D x ↔
        ∃ v : EuclideanSpace ℝ (Fin n),
          (∀ y, f x + inner ℝ v (y - x) ≤ f y) ∧ ∀ y ∈ D, 0 ≤ inner ℝ v (y - x)) := by
  sorry

end OMA.S_mo_167745
