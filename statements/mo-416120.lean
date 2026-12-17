import Mathlib

namespace OMA.S_mo_416120

theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (I : E →ₗ[ℝ] E), Function.Bijective I →
    (∀ x, ‖I x‖ = ‖x‖) →
    (∀ x y : E,
      (inner ℂ (I x) (I x) : ℂ).re * (inner ℂ (I y) (I y) : ℂ).re
        - ((inner ℂ (I x) (I y) : ℂ).re) ^ 2
        + 3 * ((inner ℂ (I x) ((Complex.I : ℂ) • I y) : ℂ).re) ^ 2
      =
      (inner ℂ x x : ℂ).re * (inner ℂ y y : ℂ).re
        - ((inner ℂ x y : ℂ).re) ^ 2
        + 3 * ((inner ℂ x ((Complex.I : ℂ) • y) : ℂ).re) ^ 2) →
    (∀ z : ℂ, ∀ x : E, I (z • x) = z • I x) ∨
    (∀ z : ℂ, ∀ x : E, I (z • x) = (starRingEnd ℂ) z • I x) := by
  sorry

end OMA.S_mo_416120
