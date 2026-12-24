import Mathlib

/-!
# Equivalence of erasing pattern languages

Source: https://drops.dagstuhl.de/storage/00lipics/lipics-vol331-cpm2025/LIPIcs.CPM.2025.4/LIPIcs.CPM.2025.4.pdf
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_erasing_pattern_language_equivalence

/-- A pattern over the terminal alphabet `Fin k`: a word of terminals `Sum.inl a` and variables `Sum.inr x`. -/
abbrev Pattern (k : ℕ) := List (Fin k ⊕ ℕ)

/-- The word obtained by replacing every variable `x` by `σ x` (the same word at every occurrence,
the empty word allowed). -/
def subst {k : ℕ} (σ : ℕ → List (Fin k)) (p : Pattern k) : List (Fin k) :=
  p.flatMap fun s => Sum.elim (fun a => [a]) σ s

/-- The erasing language of a pattern. -/
def ELang {k : ℕ} (p : Pattern k) : Set (List (Fin k)) := Set.range fun σ => subst σ p

/-- For each finite alphabet with at least two letters, equality of erasing pattern languages is
decidable (the conjecture of Jiang, Kinber, Salomaa, Salomaa and Yu). -/
theorem main : ∀ k : ℕ, 2 ≤ k → ComputablePred fun p : Pattern k × Pattern k => ELang p.1 = ELang p.2 := by
  sorry

end OMA.S_erasing_pattern_language_equivalence
