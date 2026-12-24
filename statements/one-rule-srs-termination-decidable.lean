import Mathlib

/-!
# Is termination of one-rule string rewriting decidable? (RTA 21b)

Source: https://dl.acm.org/doi/10.5555/647201.760101
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_one_rule_srs_termination_decidable

/-- One rewriting step with the rule `l → r` on words over the letters `ℕ`: `x l y` becomes `x r y`. -/
def Step (l r : List ℕ) (w w' : List ℕ) : Prop :=
  ∃ x y : List ℕ, w = x ++ l ++ y ∧ w' = x ++ r ++ y

/-- The system `{l → r}` terminates: there is no infinite sequence of rewrite steps from any word. -/
def Terminates (l r : List ℕ) : Prop :=
  ¬ ∃ f : ℕ → List ℕ, ∀ n, Step l r (f n) (f (n + 1))

/-- There is an algorithm that, given `(l, r)` (finite words, letters coded by natural numbers; letters
outside the rule never rewrite, so the alphabet does not matter), decides whether `l → r` terminates. -/
theorem main : ComputablePred fun p : List ℕ × List ℕ => Terminates p.1 p.2 := by
  sorry

end OMA.S_one_rule_srs_termination_decidable
