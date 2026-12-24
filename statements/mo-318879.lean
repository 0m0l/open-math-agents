import Mathlib

/-!
# A set model of Reflective Set Theory

Source: https://mathoverflow.net/questions/318879 by Zuhair Al-Johar.
Fedor Pakhomov points out in the comments the consistency obstruction
to interpreting ZFC. We give a direct model for the required premise.
The construction is in ordinary ZFC. Use hereditarily countable sets
as the outside universe M and a countable transitive elementary
substructure as the interpretation d of the distinguished constant.

The model existence result here gives a negative answer assuming
consistency of ZFC. If there were an interpretation, each finite
fragment of ZFC could be interpreted in this model. Choose a finite
fragment strong enough to formalize the construction, soundness for
set models and the second incompleteness theorem. It would prove its
own consistency. This last metamathematical inference is external.
No formalized incompleteness theorem is assumed in the model construction.

The membership language for reflection omits the distinguished
constant, exactly as in the question. Variables are de Bruijn indices
in a finite assignment. Out of bounds indices default to the empty set.
Use assignments long enough for the free variables of a given formula.
The class clause covers every external predicate, so in particular it
works with parameters and quantification over the entire model. The
first two clauses on M give extensionality and foundation. The last
clause of RfST is the witness form of the reflection scheme.
We additionally show a failure of Power Set even inside the distinguished
domain. Some w in d has subsets in d escaping every proposed bound in d.
This additional result concerns d itself. The general noninterpretability
argument applies to proposed interpretations via L as well.
-/

namespace OMA.S_mo_318879

abbrev U := ZFSet.{0}

inductive Form where
  | eq : ℕ → ℕ → Form
  | mem : ℕ → ℕ → Form
  | neg : Form → Form
  | and : Form → Form → Form
  | ex : Form → Form
  deriving Countable

def holds (M : U) : Form → List U → Prop
  | .eq i j, a => a.getD i ∅ = a.getD j ∅
  | .mem i j, a => a.getD i ∅ ∈ a.getD j ∅
  | .neg p, a => ¬ holds M p a
  | .and p q, a => holds M p a ∧ holds M q a
  | .ex p, a => ∃ x ∈ M, holds M p (x :: a)

def RfST (M d : U) : Prop :=
  (∀ a ∈ M, ∀ b ∈ M, (∀ x ∈ M, x ∈ a ↔ x ∈ b) → a = b) ∧
  (∀ a ∈ M, (∃ x ∈ M, x ∈ a) →
    ∃ y ∈ M, y ∈ a ∧ ∀ z ∈ M, z ∈ a → z ∉ y) ∧
  d ∈ M ∧ d.IsTransitive ∧
  (∀ P : U → Prop, ∃ c ∈ M, ∀ x, x ∈ c ↔ x ∈ d ∧ P x) ∧
  (∀ (p : Form) (a : List U), (∀ x ∈ a, x ∈ d) →
    (∃ y ∈ M, holds M p (y :: a)) → ∃ y ∈ d, holds M p (y :: a))

theorem main : ∃ M d : U, M.IsTransitive ∧ (∀ x ∈ M, Countable ↥x) ∧
    (∅ : U) ∈ d ∧ RfST M d ∧
    ∃ w ∈ d, ∀ b ∈ d, ∃ t ∈ d, t ⊆ w ∧ t ∉ b := by
  sorry

end OMA.S_mo_318879
