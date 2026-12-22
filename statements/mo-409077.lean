import Mathlib

/-!
# The category of sets and relations is not a Markov category
Source: https://mathoverflow.net/questions/409077
The asker asks whether Rel (sets and relations, symmetric monoidal under the cartesian product of sets,
unit a one-point set) is a Markov category in the sense of Fritz: a symmetric monoidal category in which
every object X carries a comonoid structure (copy : X ⇝ X × X, del : X ⇝ 1) with the discard maps
natural (equivalently, the monoidal unit is terminal).
Claim proved: no. For every nonempty set X there is no choice of discard maps `del Y : Y ⇝ 1`
(for all sets Y) that is natural for relations, together with a copy relation `X ⇝ X × X`
satisfying the counit law.  Relations are written `α → β → Prop`, composition is relational composition.
-/

namespace OMA.S_mo_409077

/-- Relational composition: `comp r s a c` holds iff some `b` has `r a b` and `s b c`. -/
def comp {α β γ : Type} (r : α → β → Prop) (s : β → γ → Prop) : α → γ → Prop :=
  fun a c => ∃ b, r a b ∧ s b c

theorem main : ∀ (X : Type), Nonempty X →
    ¬ ∃ (del : ∀ Y : Type, Y → PUnit → Prop) (copy : X → X × X → Prop),
      (∀ (Y Z : Type) (f : Y → Z → Prop), comp f (del Z) = del Y) ∧
      (∀ x x' : X, (∃ p : X × X, copy x p ∧ del X p.1 PUnit.unit ∧ p.2 = x') ↔ x = x') := by
  sorry

end OMA.S_mo_409077
