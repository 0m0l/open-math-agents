import Mathlib

/-!
# Is termination of two-rule string rewriting systems decidable?

Source: https://arxiv.org/abs/2608.19397
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_two_rule_termination

/-- One rewriting step with the rules `rs` on words over the letters `ℕ`: one occurrence of a left side
is replaced by its right side. -/
def Step (rs : List (List ℕ × List ℕ)) (w w' : List ℕ) : Prop :=
  ∃ x y : List ℕ, ∃ r ∈ rs, w = x ++ r.1 ++ y ∧ w' = x ++ r.2 ++ y

/-- The system terminates: every sequence of rewriting steps, from every word, is finite. -/
def Terminates (rs : List (List ℕ × List ℕ)) : Prop :=
  ¬ ∃ f : ℕ → List ℕ, ∀ n, Step rs (f n) (f (n + 1))

/-- There is an algorithm that decides, given two rules `u₁ → v₁` and `u₂ → v₂` (on a finite alphabet,
coded by natural numbers; extra letters never rewrite, so the alphabet does not matter), whether the
system terminates. -/
theorem main : ComputablePred fun R : (List ℕ × List ℕ) × (List ℕ × List ℕ) => Terminates [R.1, R.2] := by
  sorry

end OMA.S_two_rule_termination
