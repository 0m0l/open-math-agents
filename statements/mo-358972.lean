import Mathlib

/-!
Source: https://mathoverflow.net/questions/358972
Credit: @Kay0k1

Conditional wild conductor test: if a nonzero eigenvalue forces nontriviality at the last power of a principal unit of order dividing p^(r-1), then p^(r-1) divides the character order. Does not establish the newform input.
-/

namespace OMA.S_mo_358972

theorem main :
  ∀ (G : Type) [Group G] (p m : ℕ) (hp : Nat.Prime p) (u : G)
    (χ : G →* ℂˣ) (a : ℂ), u ^ (p ^ (m+1)) = 1 →
    (a ≠ 0 → χ (u ^ (p ^ m)) ≠ 1) →
    ¬ p ^ (m+1) ∣ orderOf χ → a = 0 := by
  sorry

end OMA.S_mo_358972
