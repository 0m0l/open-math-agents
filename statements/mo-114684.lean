import Mathlib
/- Source: https://mathoverflow.net/questions/114684
Credit: @Kay0k1
Abstract joint image criterion with arbitrary character twists. Given the determinant law and surjectivity on parameters, maximality is equivalent to containing the full joint kernel. No modular independence theorem.
-/

namespace OMA.S_mo_114684

theorem main :
  ∀ (G H T D : Type) [Group G] [Group H] [Group T] [Group D]
    (r : G →* H) (d : H →* D) (χ : G →* T) (w : T →* D),
    Function.Surjective χ → (∀ g, d (r g) = w (χ g)) →
    ((∀ h, (∃ g, r g = h) ↔ ∃ t, w t = d h) ↔
      ∀ h, d h = 1 → ∃ g, r g = h) := by
  sorry

end OMA.S_mo_114684
