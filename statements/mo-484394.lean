import Mathlib

/-!
Source: https://mathoverflow.net/questions/484394
Credit: @Kay0k1

Conditional vanishing for Sha modeled as the kernel of localization: an annihilator coprime to p suffices. No arithmetic construction of that annihilator.
-/

namespace OMA.S_mo_484394

theorem main :
  ∀ (G H : Type) [AddCommGroup G] [AddCommGroup H] (loc : G →+ H)
    (p m : ℤ), IsCoprime p m → (∀ x, loc x = 0 → m • x = 0) →
    ∀ x, loc x = 0 → p • x = 0 → x = 0 := by
  sorry

end OMA.S_mo_484394
