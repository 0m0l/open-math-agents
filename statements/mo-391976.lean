import Mathlib

/-!
# Gluing together holomorphic functions without Mergelyan theorem

Source: https://mathoverflow.net/questions/391976/gluing-together-holomorphic-functions-without-mergelyan-theorem

This covers the concrete disk and attached interval specified in the question.
The approximation is uniform on their entire union, hence also uniform on
each compact subset. Complex differentiability on the whole plane expresses
that the approximating function is entire.
-/

namespace OMA.S_mo_391976

theorem main :
  ∀ f : ℂ → ℂ, Continuous f →
    DifferentiableOn ℂ f (Metric.ball 0 4) →
    ∀ ε : ℝ, 0 < ε →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1 ∪ Complex.ofReal '' Set.Icc (1 : ℝ) 7,
          ‖g z - f z‖ < ε := by sorry

end OMA.S_mo_391976
