import Mathlib

/-!
# Countable reflection for tuple Tarski–Vaught extensions

Source: https://mathoverflow.net/questions/102872

The first question asks for an analogue of Baldwin's Exercise 19.15 for
tuple Tarski–Vaught extensions. In the linked edition of
*Categoricity in Abstract Elementary Classes*, the relation is Definition 20.3
(p. 151). The question refers to it as Definition 20.1.

Let A and B be finite tuples of sets in a common structure in a countable
first-order language, with A Tarski–Vaught in B. Given a countable set of
designated elements, there is a countable set C containing them such that the
coordinatewise traces A' and B' on C are Tarski–Vaught in A and B respectively,
and A' is Tarski–Vaught in B'. In particular, one can keep any prescribed
finite tuples on either side. The claim holds for arbitrary sets in the common
structure, so applies to the atomic setting of Baldwin's definition.

The membership condition preserves every coordinate set containing each
witness entry. This includes entries that belong to several sets at once.

## Comparison of good systems

The secondary question compares Baldwin's Notation 20.2 with Shelah's
Definition 3.3(2) in Part B (https://shelah.logic.at/files/95542/87b.pdf).
Here is the comparison on finite diagrams that satisfy both authors' system
hypotheses, including atomicity of the union. This comparison is a mathematical
note. The Lean theorem is the countable reflection result above.

Use Baldwin's Lemma 20.15 to express goodness by Definition 20.12 for every
enumeration. At position i in an enumeration, the tuple Tarski–Vaught test is
from the components M_(s_i ∧ s_j) to M_(s_j), for j ≤ i. The other test is
goodness of the union of the proper predecessors of s_i. The union is contained
in the atomic model M_(s_i). Every satisfiable formula over that union has a
realization in M_(s_i), so the atomic types are dense in the full type space.
An isolated type over that union is atomic over each finite parameter set,
by adjoining an isolating formula for the finite parameters to its isolating
formula. Thus Baldwin's density of isolated types is the formula test of
Shelah's Definition 2.1 in Part A (https://shelah.logic.at/files/95520/87a.pdf).

For Shelah's same-type test, concatenate the finitely many input tuples.
Regard the entries required to stay fixed as parameters in M_(s_i).
Atomicity gives an isolating formula for the whole concatenation. Baldwin's
tuple Tarski–Vaught test applied to this formula gives the witnesses in the
meet components and preserves the complete type. Conversely, to apply Shelah's
test, put each parameter into the fixed tuple for s_i. Put a copy of every
witness entry into the tuple for each component to which that entry belongs.
The equality formulas in the complete type ensure that copies of one entry
have the same image. Therefore the common image lies in every required meet
component. The preserved type also preserves the formula being tested.

This identifies the two tests at each position. Shelah's Claim 3.4(4)
derives stable amalgamation from these tests, so the remaining clause of
Definition 3.3(2) follows.
-/

namespace OMA.S_mo_102872

open FirstOrder

/-- Baldwin's tuple Tarski–Vaught relation on families of subsets. -/
def TupleTV {L : Language} {M : Type*} [L.Structure M] {ι : Type*}
    (A B : ι → Set M) : Prop :=
  (∀ i, A i ⊆ B i) ∧
  ∀ (p q : ℕ) (φ : L.Formula (Fin p ⊕ Fin q))
    (a : Fin p → M) (b : Fin q → M),
    (∀ j, ∃ i, a j ∈ A i) →
    (∀ j, ∃ i, b j ∈ B i) →
    φ.Realize (Sum.elim a b) →
    ∃ b' : Fin q → M,
      φ.Realize (Sum.elim a b') ∧ ∀ j i, b j ∈ B i → b' j ∈ A i

/-- Restrict all coordinates to the same set. -/
def trace {M ι : Type*} (A : ι → Set M) (C : Set M) : ι → Set M :=
  fun i => A i ∩ C

theorem main : ∀ {L : Language} {M : Type*} [L.Structure M],
    Countable L.Symbols → ∀ (n : ℕ) (A B : Fin n → Set M),
    TupleTV (L := L) A B → ∀ D : Set M, D.Countable →
    ∃ C : Set M, D ⊆ C ∧ C.Countable ∧
      TupleTV (L := L) (trace A C) A ∧
      TupleTV (L := L) (trace B C) B ∧
      TupleTV (L := L) (trace A C) (trace B C) := by
  sorry

end OMA.S_mo_102872
