import Mathlib

namespace OMA.S_mo_372292

/-- Along a gradient flow `x'(t) = -∇g(x(t))` on a real inner product space `E`,
the function `g ∘ x` is non-increasing on `[0, T]`, and therefore its supremum
over `[0, T]` equals `g (x 0)`. -/
theorem main :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (g : E → ℝ) (gradG : E → E) (x : ℝ → E) (T : ℝ),
      0 ≤ T →
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasFDerivAt g (innerSL ℝ (gradG (x t))) (x t)) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt x (-gradG (x t)) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, g (x t) ≤ g (x 0)) ∧
        sSup ((g ∘ x) '' Set.Icc (0 : ℝ) T) = g (x 0) := by
  sorry

end OMA.S_mo_372292
