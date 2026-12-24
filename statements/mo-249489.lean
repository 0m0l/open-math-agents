import Mathlib

/-!
# Linearizing an operator

Source: https://mathoverflow.net/questions/249489
Credit: @marcusbuffett
-/

namespace OMA.S_mo_249489

open scoped BigOperators

open Filter

/-- Absolute summability of the errors in successive ratios is enough for
normalization of iterates. The observable can be evaluation at any fixed point
when the operator acts on functions. -/
theorem main : ∀ (X : Type) (E : X → X) (f : X → ℂ) (l : ℂ) (hl : l ≠ 0)
    (hf : ∀ x, f x ≠ 0)
    (hs : ∀ x, Summable (fun n : ℕ ↦ ‖f (E^[n + 1] x) / f (E^[n] x) - l‖)),
    ∃ ψ : X → ℂ,
      (∀ x, ψ x ≠ 0 ∧ Tendsto (fun n : ℕ ↦ f (E^[n] x) / l ^ n)
        atTop (nhds (ψ x))) ∧
      ∀ x, ψ (E x) = l * ψ x := by sorry

end OMA.S_mo_249489
