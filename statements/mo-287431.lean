import Mathlib

/-!
# Orders induced on classical Laver tables
Source: https://mathoverflow.net/questions/287431/obtaining-linear-orderings-on-the-classical-laver-tables-from-large-cardinals
Credit: @Cameron-Lyons

We use the comparison ultrafilters of a fixed rank-into-rank
embedding j. Correct the typographical omission in the displayed
restriction in the question: use j(x) ∩ V_δ, as in the definition
of the congruences. The input labels are enumerated in canonical
Laver order, and X is V_crit(j) with a starting order inducing
that order, whose existence is recalled in the question.

For each distinct pair of labels i,k take the two restriction
codes at their first disagreement, in that order. Write s for
this ordered pair and choose m with s in j^m(X × X). Define
D i k by S ∈ D i k iff s ∈ j^m(S). Increasing m does not change
the test. These are countably complete ultrafilters since the
critical point is uncountable. The reverse comparison swaps the
two coordinates. Values on the diagonal can be principal.

Induction of an order is exactly simultaneous membership of the
requested comparisons in those ultrafilters. The first result
characterizes ALL attainable orders using finite cyclic words
instead of quantifying over orders on X. The second constructs
orders by independently flipping comparison classes. One can
use the application period of the lower code before and at
the split, and a range test. The translation of the colours and
the resulting explicit counts are detailed in the proof file.
-/

namespace OMA.S_mo_287431

open Set Function Filter Relation
open scoped Classical

noncomputable section

abbrev Labels (n : ℕ) := Fin (2 ^ n)
abbrev DataSet (I X : Type) := I → I → Ultrafilter (X × X)
abbrev Edges (I X : Type) := I → I → Set (X × X)

variable {I X : Type}

def strict (r : I → I → Prop) : Prop :=
  (∀ x, ¬r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧
    ∀ x y, x ≠ y → r x y ∨ r y x

def completeData (D : DataSet I X) : Prop :=
  (∀ i j, CountableInterFilter (D i j : Filter (X × X))) ∧
    ∀ i j, i ≠ j → D j i = (D i j).map Prod.swap

def induced (D : DataSet I X) (r : I → I → Prop) : Prop :=
  ∃ A : X → X → Prop, strict A ∧
    ∀ i j, r i j → {p : X × X | A p.1 p.2} ∈ D i j

def walk (E : Edges I X) : List (I × I) → X → X → Prop
  | [], x, y => x = y
  | a :: w, x, y => ∃ z, (x,z) ∈ E a.1 a.2 ∧ walk E w z y

/-- One finite cyclic list of requested comparisons that cannot be
broken, even by shrinking each edge relation to a large subset. -/
def obstruction (D : DataSet I X) (r : I → I → Prop) : Prop :=
  ∃ w : List (I × I), w ≠ [] ∧ (∀ a ∈ w, r a.1 a.2) ∧
    ∀ E : Edges I X, (∀ i j, E i j ∈ D i j) → ∃ x, walk E w x x

def flipBy [LinearOrder I] (c : I → I → ℕ) (S : Set ℕ) (x y : I) : Prop :=
  (x < y ∧ c x y ∉ S) ∨ (y < x ∧ c y x ∈ S)

def colours [LinearOrder I] [LinearOrder X] (D : DataSet I X)
    (t : X → ℕ) (c : I → I → ℕ) : Prop :=
  (∀ i j k, i < j → j < k → c i k = c i j ∨ c i k = c j k) ∧
    ∀ i j, i < j → {p : X × X | p.1 < p.2 ∧ t p.1 = c i j} ∈ D i j

def used [LinearOrder I] (c : I → I → ℕ) : Set ℕ :=
  {v | ∃ i j, i < j ∧ c i j = v}

theorem main :
    ∀ (n : ℕ) (X : Type) [LinearOrder X] (D : DataSet (Labels n) X),
      completeData D →
        (∀ r, strict r → (induced D r ↔ ¬ obstruction D r)) ∧
        ∀ (t : X → ℕ) (c : Labels n → Labels n → ℕ), colours D t c →
          (∀ S : Set ℕ, strict (flipBy c S) ∧ induced D (flipBy c S)) ∧
          InjOn (flipBy c) {S | S ⊆ used c} := by
  sorry

end

end OMA.S_mo_287431
