import Mathlib

/-!
# A binary relation is a preorder iff it satisfies the "left Yoneda lemma"

Source: https://mathoverflow.net/questions/344674 ("Are any formal systems based upon the idea
of iterated characterization pushing currently in existence?"), comments by the asker
(goblin) on the question, offered as a toy model: a set with a binary relation (X, ≲) is a
preordered set iff it satisfies the "left Yoneda lemma"
x ≲ y ⟺ (a ≲ x ⟹ a ≲ y), with a quantified over X. The asker sketches the proof in the
next comments: reflexivity from y := x, transitivity from the forward implication.

Stated here for every type `X` and relation `r : X → X → Prop` (`r a b` is a ≲ b), with
preordered meaning `Reflexive r ∧ Transitive r`, and the "left Yoneda lemma" read as
`∀ x y, r x y ↔ ∀ a, r a x → r a y`. The empty type is allowed (both sides then hold).

Credit: @yhay81

Not stated: the question itself (formal systems built by iterated characterization pushing),
and the remark in the same comments about associativity of composition in a category.
-/

namespace OMA.S_mo_344674

theorem main :
    ∀ (X : Type) (r : X → X → Prop),
      (Reflexive r ∧ Transitive r) ↔ ∀ x y, r x y ↔ ∀ a, r a x → r a y := by
  sorry

end OMA.S_mo_344674
