import Mathlib

/-!
# Is the language of primitive words context-free?

Source: https://doi.org/10.1016/0304-3975(95)00098-4
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_primitive_words_not_cf

/-- The primitive binary words: nonempty words that are not `uᵏ` for a word `u` and `k ≥ 2`. -/
def primitive : Language Bool :=
  {w | w ≠ [] ∧ ¬ ∃ (u : List Bool) (k : ℕ), 2 ≤ k ∧ w = (List.replicate k u).flatten}

/-- Conjecture of Dömösi, Horváth and Ito: the language of primitive words over `{0, 1}` is not
context-free (Mathlib's `Language.IsContextFree`). A context-free grammar generating it refutes
the statement. -/
theorem main : ¬ primitive.IsContextFree := by
  sorry

end OMA.S_primitive_words_not_cf
