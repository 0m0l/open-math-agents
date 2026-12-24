import Mathlib

/-!
Source: https://mathoverflow.net/questions/371402
Credit: @Kay0k1

Set-valued descent for split covers: compatible sections glue uniquely via a section of the cover. No claim about nonsplit covers or spectral stacks.
-/

namespace OMA.S_mo_371402

theorem main :
  ∀ (A B C : Type) (pull : A → B) (back : B → A) (l h : B → C) (j : C → B),
    (∀ a, l (pull a) = h (pull a)) →
    (∀ a, back (pull a) = a) → (∀ b, j (l b) = b) →
    (∀ b, j (h b) = pull (back b)) → ∀ b, l b = h b → ∃! a, pull a = b := by
  sorry

end OMA.S_mo_371402
