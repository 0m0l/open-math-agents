import Mathlib

/-!
# recursively convex plane curves

Source: https://mathoverflow.net/questions/292598
Credit: @Aryan-Poonacha

Is the following proposition true? If for all $n\geq 0$ the function \det(u^{(n)}(t), u^{(n+1)}(t)) > 0 then $u(t)$ is an ellipse.
This is the explicitly displayed determinant proposition. The introductory conjecture about derivatives that are convex simple loops is omitted: positive angular derivative alone does not impose winding number one. The source had no accepted answer on 2026-11-29.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_292598

/-- A translated level ellipse of a positive definite binary quadratic form. -/
def IsEllipse (E : Set ℂ) : Prop :=
  ∃ c d A B C : ℝ, 0 < A ∧ 0 < A*C-B^2 ∧
    E = {z | A*(z.re-c)^2 + 2*B*(z.re-c)*(z.im-d) + C*(z.im-d)^2 = 1}

theorem main : ∀ u : ℝ → ℂ, (∀ n : ℕ, ContDiff ℝ n u) →
    Function.Periodic u (2 * Real.pi) → u 0 = 1 → (∀ t : ℝ, u (t + Real.pi) = -u t) →
    (∀ n : ℕ, ∀ t : ℝ, 0 < (iteratedDeriv n u t).re * (iteratedDeriv (n + 1) u t).im
        - (iteratedDeriv n u t).im * (iteratedDeriv (n + 1) u t).re) →
    IsEllipse (Set.range u) := by
  sorry

end OMA.S_mo_292598
