import Mathlib.Data.Set.Basic

/-!
# Diagonalization produces a set without a Borel code

Source: https://mathoverflow.net/questions/111124 (comment 2 on the question).
In discussing models of ZF where all sets are Lebesgue measurable and the distinction between
Borel sets and sets with a Borel code, comment 2 notes that there is always a set without a
Borel code: the diagonal set of all Borel codes `b` which are not elements of the set coded by
`b`. We formalize this diagonalization principle in two forms:
(1) for any type `Code` and decoding map `decode : Code → Set Code`, the diagonal set
`{b : Code | b ∉ decode b}` is not in `Set.range decode`;
(2) more generally, for any ambient type `α`, injective embedding `ι : Code → α` (viewing codes
as elements of `α`), and decoding map `decode : Code → Set α`, the set
`{x : α | ∃ b : Code, ι b = x ∧ x ∉ decode b}` is not in `Set.range decode`.
Credit: @yhay81

Not stated here: the open set-theoretic question of whether ZF + "all sets are Lebesgue
measurable" + "there exists a non-Borel set" implies an inner model with an inaccessible
cardinal.
-/

namespace OMA.S_mo_111124

theorem main :
    (∀ (Code : Type) (decode : Code → Set Code),
      {b : Code | b ∉ decode b} ∉ Set.range decode) ∧
    (∀ (Code α : Type) (ι : Code → α),
      Function.Injective ι →
      ∀ decode : Code → Set α,
        {x : α | ∃ b : Code, ι b = x ∧ x ∉ decode b} ∉ Set.range decode) := by
  sorry

end OMA.S_mo_111124
