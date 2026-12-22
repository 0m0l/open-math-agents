import Mathlib

namespace OMA.S_mo_498813

/-- Sierpiński's negative partition relation `2^ℵ₀ ↛ (ℵ₁)²₂`:
there exists a symmetric 2-coloring of pairs of distinct elements of `ℕ → Bool`
such that every monochromatic subset is countable. -/
theorem main :
    ∃ c : (ℕ → Bool) → (ℕ → Bool) → Bool,
      (∀ x y, c x y = c y x) ∧
      ∀ (H : Set (ℕ → Bool)) (b : Bool),
        (∀ x ∈ H, ∀ y ∈ H, x ≠ y → c x y = b) → H.Countable := by
  sorry

end OMA.S_mo_498813
