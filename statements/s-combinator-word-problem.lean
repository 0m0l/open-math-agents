import Mathlib

/-!
# Is convertibility of S-terms decidable? (RTA 97)

Source: https://doi.org/10.1006/inco.2000.2874
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_s_combinator_word_problem

/-- S-terms: binary trees whose leaves are all the constant `S`. -/
inductive STerm where
  | S : STerm
  | app : STerm → STerm → STerm

/-- One rewrite step: anywhere in the tree, `S x y z` becomes `x z (y z)`. -/
inductive Red : STerm → STerm → Prop where
  | base (x y z : STerm) :
      Red (.app (.app (.app .S x) y) z) (.app (.app x z) (.app y z))
  | left {a a' : STerm} (b : STerm) : Red a a' → Red (.app a b) (.app a' b)
  | right (a : STerm) {b b' : STerm} : Red b b' → Red (.app a b) (.app a b')

/-- Convertible: joined by a finite chain of steps taken forwards or backwards. -/
def Conv (t u : STerm) : Prop := Relation.EqvGen Red t u

/-- The Polish code of an S-term: `S` is `[false]`, and `a b` is `true` followed by the codes of `a`
and `b`. Every S-term has exactly one code, and a code determines its term. -/
inductive Code : STerm → List Bool → Prop where
  | S : Code .S [false]
  | app {a b : STerm} {la lb : List Bool} : Code a la → Code b lb → Code (.app a b) (true :: (la ++ lb))

/-- Convertibility of closed S-terms is decidable: some algorithm decides, given two codes, whether
they code two convertible S-terms (strings that code no term are answered no). -/
theorem main : ComputablePred fun p : List Bool × List Bool =>
    ∃ t u : STerm, Code t p.1 ∧ Code u p.2 ∧ Conv t u := by
  sorry

end OMA.S_s_combinator_word_problem
