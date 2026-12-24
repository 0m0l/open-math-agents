import Mathlib

/-!
# The Rise and Fall of Dictators & How it Depends on Our Choice

Source: https://mathoverflow.net/questions/302393
Credit: @pankajarm

What is stated: the question asks what is needed, without the axiom of choice, for Arrow's
impossibility theorem to hold for a set of voters of a given (infinite) size, i.e. for the axioms
(A1)-(A4) of the question to be inconsistent for that set of voters. The comments settle it: no
large cardinals are involved, because the technical content is exactly the existence of
non-principal ultrafilters. `main` is that mathematical content, for an arbitrary set `V` of voters
and an arbitrary set `O` of options with at least three elements (A1): there is a social welfare
function satisfying unanimity (A2), independence of irrelevant alternatives (A3) and
non-dictatorship (A4) if and only if there is a non-principal ultrafilter on `V`. So Arrow's
impossibility holds for `V` (the question's AI for the size of `V`) exactly when every ultrafilter
on `V` is principal.

Reading choices: definitions follow the question word for word. A preference order on `O`
(`IsPref`) is a binary relation that is asymmetric and negatively transitive (`a R b` implies
`a R c` or `c R b`); a situation is a map from voters to preference orders; a social welfare
function maps situations to preference orders. `Unanimity` is (A2), `IIA` is (A3) with the
question's relation of agreement on the pair `a, b` (`AgreeOn`), and `Dictator σ v` says that
whenever `v` prefers `a` to `b` so does society, so (A4) is `¬ ∃ v, Dictator σ v`. (A1) is the
hypothesis that `O` has three distinct elements. An ultrafilter `U` on `V` is non-principal when
it differs from every `pure v`. The set of voters may be empty or finite; then both sides fail
(this is Arrow's theorem, together with the trivial failure of unanimity for no voters).

Asks left out: the consistency-strength conclusion itself (that ZF plus Arrow's impossibility for all
cardinals, or for some uncountable cardinal, has the consistency strength of ZF, which follows
from the stated equivalence and the known consistency of ZF with no non-principal ultrafilters) is
a consistency statement and is not formalised; the equivalence is proved here in Lean's classical
logic, so it does not by itself record that the argument is choice-free. The measure-theoretic
non-oligarchy axiom (A5) recalled in the background is not treated.
-/

namespace OMA.S_mo_302393

/-- A preference order: an asymmetric, negatively transitive relation on the options. -/
def IsPref {O : Type} (R : O → O → Prop) : Prop :=
  (∀ a b, R a b → ¬ R b a) ∧ (∀ a b c, R a b → R a c ∨ R c b)

/-- The preference orders on `O`. -/
abbrev Pref (O : Type) : Type := {R : O → O → Prop // IsPref R}

/-- Two preference orders agree on the pair `a, b`. -/
def AgreeOn {O : Type} (a b : O) (R S : Pref O) : Prop :=
  (R.1 a b ↔ S.1 a b) ∧ (R.1 b a ↔ S.1 b a)

/-- (A2) Unanimity: if every voter prefers `a` to `b`, so does society. -/
def Unanimity {V O : Type} (σ : (V → Pref O) → Pref O) : Prop :=
  ∀ (a b : O) (f : V → Pref O), (∀ v, (f v).1 a b) → (σ f).1 a b

/-- (A3) Independence of irrelevant alternatives. -/
def IIA {V O : Type} (σ : (V → Pref O) → Pref O) : Prop :=
  ∀ (a b : O) (f g : V → Pref O), (∀ v, AgreeOn a b (f v) (g v)) → AgreeOn a b (σ f) (σ g)

/-- `v` is a dictator for `σ`: society prefers `a` to `b` whenever `v` does. -/
def Dictator {V O : Type} (σ : (V → Pref O) → Pref O) (v : V) : Prop :=
  ∀ (f : V → Pref O) (a b : O), (f v).1 a b → (σ f).1 a b

theorem main : ∀ (V O : Type), (∃ a b c : O, a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    ((∃ σ : (V → Pref O) → Pref O, Unanimity σ ∧ IIA σ ∧ ¬ ∃ v, Dictator σ v) ↔
      ∃ U : Ultrafilter V, ∀ v : V, U ≠ pure v) := by sorry

end OMA.S_mo_302393
