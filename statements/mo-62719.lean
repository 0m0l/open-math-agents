import Mathlib

/-!
# regarding metric and symplectic forms

Source: https://mathoverflow.net/questions/62719
Credit: @marcusbuffett
-/

namespace OMA.S_mo_62719

open scoped BigOperators

open Matrix

/-- The perturbed form is positive definite exactly when adding the symplectic
displacement increases its length in the original metric, on every nonzero vector.
The comparison uses squared lengths. -/
theorem main :
    ∀ (n : ℕ) (g J : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ),
    g.PosDef → Jᵀ = -J → J * J = -1 → ∀ c : ℝ,
    (g + c • (g * J - J * g)).PosDef ↔
      ∀ v : Fin (2 * n) → ℝ, v ≠ 0 →
        ((c • J) *ᵥ v) ⬝ᵥ (g *ᵥ ((c • J) *ᵥ v)) <
          ((1 + c • J) *ᵥ v) ⬝ᵥ (g *ᵥ ((1 + c • J) *ᵥ v)) := by sorry

end OMA.S_mo_62719
