import Mathlib

/-!
# The word problem for one-relation monoids

Source: https://doi.org/10.1145/3779031.3779101
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_one_relation_monoid_word_problem

/-- One replacement in `⟨A | u = v⟩`: a factor `u` of `s` is replaced by `v`. -/
def Step {k : ℕ} (u v s t : List (Fin k)) : Prop :=
  ∃ x y : List (Fin k), s = x ++ u ++ y ∧ t = x ++ v ++ y

/-- `s` and `t` are equal in the monoid `⟨A | u = v⟩` (alphabet `A = Fin k`): `t` is reached from `s` by
finitely many replacements of a factor `u` by `v` or of `v` by `u`. -/
def MonEq {k : ℕ} (u v s t : List (Fin k)) : Prop := Relation.EqvGen (Step u v) s t

/-- For every finite alphabet and every pair `(u, v)`, the word problem of `⟨A | u = v⟩` is decidable. -/
theorem main : ∀ (k : ℕ) (u v : List (Fin k)),
    ComputablePred fun p : List (Fin k) × List (Fin k) => MonEq u v p.1 p.2 := by
  sorry

end OMA.S_one_relation_monoid_word_problem
