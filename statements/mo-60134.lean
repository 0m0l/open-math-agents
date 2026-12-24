import Mathlib

/-!
Source: https://mathoverflow.net/questions/60134
Credit: @Kay0k1

Integral evaluation lattice criterion: if every element of the comparison lattice has a p-power multiple in the evaluation image, equality is equivalent to one-step p-saturation. Does not construct crystalline comparison or identify specific representations.
-/

namespace OMA.S_mo_60134

theorem main :
  ∀ (L : Type) [AddCommGroup L] (M : AddSubgroup L) (p : ℕ),
    (∀ x : L, ∃ n : ℕ, (p^n) • x ∈ M) →
    (M = ⊤ ↔ ∀ x : L, p • x ∈ M → x ∈ M) := by
  sorry

end OMA.S_mo_60134
