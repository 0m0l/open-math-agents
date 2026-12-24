import Mathlib

/-!
Source: https://mathoverflow.net/questions/500539
Credit: @Kay0k1

Obstruction to a strongest notion when ordinal-parameter tail refinements
are allowed. Represent possible forcing outcomes by nonempty admissibility
spectra. Suppose each outcome can be further extended to code any specified
ordinal, with the new real computing the old one, so the new spectrum is
contained in the old one and lies strictly above the coded ordinal.
Then every attainable predicate has a strictly stronger attainable tail
refinement, even within a tail-closed family. This is conditional on the
coding and spectrum hypotheses, and does not classify parameter-free
recursive largeness properties or formalize class forcing.
-/

namespace OMA.S_mo_500539

def attainable (S : Set (Set Ordinal.{0})) (X : Set Ordinal.{0}) : Prop :=
  ∃ A ∈ S, A ⊆ X

theorem main :
    ∀ (S P : Set (Set Ordinal.{0})),
      (∀ A ∈ S, A.Nonempty) →
      (∀ A ∈ S, ∀ a : Ordinal.{0}, ∃ B ∈ S, B ⊆ A ∧ ∀ b ∈ B, a < b) →
      (∀ X ∈ P, ∀ a, X ∩ Set.Ioi a ∈ P) →
      (∃ X ∈ P, attainable S X) →
      (∀ X ∈ P, attainable S X → ∀ t : Ordinal.{0},
        ∃ Y ∈ P, attainable S Y ∧ Y ⊂ X ∧ Y ⊆ Set.Ioi t) ∧
      ¬ attainable S {a | ∀ X ∈ P, attainable S X → a ∈ X} := by
  sorry

end OMA.S_mo_500539
