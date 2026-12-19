import Mathlib

/-!
# Facts about the uniqueness quantifier ∃!

Source: https://mathoverflow.net/questions/415228 ("Set-theoretic hierarchy using the
uniqueness quantification"), comments on the question:
* the comment with score 9: "several consecutive ∃ quantifiers can be replaced by a single ∃ ...
  But I see no way to collapse ∃!x ∃!y into a single ∃!. ... ∃!x ∃!y isn't equivalent to
  ∃!y ∃!x."
* a later comment: "it is easy to see that in the arithmetical hierarchy Σ̃_n = Σ_n" (the
  inclusion Σ_n ⊆ Σ̃_n rests on replacing ∃x over ℕ by ∃! of the least witness).

Stated here:
1. for every predicate P on ℕ, (∃ x, P x) ↔ ∃! x, (P x ∧ ∀ y < x, ¬ P y);
2. ∃!x ∃!y φ(x, y) is not equivalent to ∃!(x, y) φ(x, y): there is φ on `Fin 2 × Fin 2`
   with the first true and the second false;
3. ∃!x ∃!y φ(x, y) is not equivalent to ∃!y ∃!x φ(x, y): there is φ on `Fin 3 × Fin 3` with
   the first true and the second false.

Credit: @yhay81

Not stated: the hierarchies Σ̃_n themselves and their relation to the classical hierarchies,
and the question (whether such a hierarchy has been studied).
-/

namespace OMA.S_mo_415228

theorem main :
    (∀ P : ℕ → Prop, (∃ x, P x) ↔ ∃! x, P x ∧ ∀ y < x, ¬ P y) ∧
    (∃ φ : Fin 2 → Fin 2 → Prop, (∃! x, ∃! y, φ x y) ∧ ¬ ∃! q : Fin 2 × Fin 2, φ q.1 q.2) ∧
    (∃ φ : Fin 3 → Fin 3 → Prop, (∃! x, ∃! y, φ x y) ∧ ¬ ∃! y, ∃! x, φ x y) := by
  sorry

end OMA.S_mo_415228
