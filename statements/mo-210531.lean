import Mathlib

/-!
Source: https://mathoverflow.net/questions/210531
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)

Saturation transfer criterion for an extended ideal. Assume every new positive set contains an old positive set modulo the new ideal and smallness reflects on old sets. Then saturation transfers for any fixed index type for which old families remain saturated. This is a sufficient density criterion, not a proof of density or preservation for Cohen forcing.
-/

namespace OMA.S_mo_210531

theorem main :
  ∀ (X I : Type) (old small large : Set X → Prop),
    (∀ a b, a ⊆ b → large b → large a) →
    (∀ a b, large a → large b → large (a ∪ b)) →
    (∀ a b, old a → old b → large (a ∩ b) → small (a ∩ b)) →
    (∀ a, ¬ large a → ∃ b, old b ∧ ¬ small b ∧ large (b \ a)) →
    (∀ f : I → Set X, (∀ i, old (f i)) → (∀ i, ¬ small (f i)) →
      ∃ i j, i ≠ j ∧ ¬ small (f i ∩ f j)) →
    ∀ g : I → Set X, (∀ i, ¬ large (g i)) →
      ∃ i j, i ≠ j ∧ ¬ large (g i ∩ g j) := by
  sorry

end OMA.S_mo_210531
