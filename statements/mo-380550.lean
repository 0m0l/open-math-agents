import Mathlib

/-!
Source: https://mathoverflow.net/questions/380550
Credit: @Kay0k1

Split extension criterion at the level of functorial Brauer groups: given restriction and retraction homomorphisms composing to identity, restriction is injective and its image complements the reverse kernel. No construction of a Henselization retraction.
-/

namespace OMA.S_mo_380550

theorem main :
  ∀ (B C : Type) [AddCommGroup B] [AddCommGroup C] (f : B →+ C) (g : C →+ B),
    (∀ x, g (f x) = x) → Function.Injective f ∧
    ∀ y : C, ∃! x : B, y - f x ∈ g.ker := by
  sorry

end OMA.S_mo_380550
