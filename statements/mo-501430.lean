import Mathlib

/-!
Source: https://mathoverflow.net/questions/501430
Credit: @Kay0k1

Conditional finite retract criterion at the level of hom sets. If maps out of a finite model commute with a comparison map (for example the filtered colimit comparison), so do maps out of a retract via natural precomposition. No specific chromatic retract constructed.
-/

namespace OMA.S_mo_501430

theorem main :
  ∀ (A B C D : Type) (i : A → B) (r : B → A) (j : C → D) (s : D → C)
    (f : A → C) (g : B → D), Function.LeftInverse r i → Function.LeftInverse s j →
    (∀ a, g (i a) = j (f a)) → (∀ b, f (r b) = s (g b)) →
    Function.Bijective g → Function.Bijective f := by
  sorry

end OMA.S_mo_501430
