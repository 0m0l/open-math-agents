import Mathlib

namespace OMA.S_mo_271157

/-- Fundamental monotonicity formula for gradient flows: if `u : ℝ → E` follows the negative
gradient flow of a differentiable energy functional `F : E → ℝ`, i.e. `u'(t) = -∇F(u(t))`,
then `d/dt F(u(t)) = -‖∇F(u(t))‖²` and `t ↦ F(u(t))` is monotonically non-increasing. -/
theorem main :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (F : E → ℝ) (u g : ℝ → E),
      (∀ t : ℝ, HasGradientAt F (g t) (u t)) →
      (∀ t : ℝ, HasDerivAt u (-g t) t) →
      (∀ t : ℝ, HasDerivAt (F ∘ u) (-‖g t‖ ^ 2) t) ∧ Antitone (F ∘ u) := by
  sorry

end OMA.S_mo_271157
