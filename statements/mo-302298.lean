import Mathlib

/-!
# Cantor's theorem: no map onto the power set

The question asks whether Feferman's program for an unlimited category theory is dead, after Ernst
showed its axioms inconsistent by proving a version of Cantor's theorem for the category of reflexive
graphs (a version of Cantor's paradox). Formalized here: the classical Cantor theorem that version is
modelled on: no map from a type `α` to its power set is surjective.

Source: https://mathoverflow.net/questions/302298
-/

namespace OMA.S_mo_302298

theorem main : ∀ (α : Type) (f : α → Set α), ¬ Function.Surjective f := by
  sorry

end OMA.S_mo_302298
