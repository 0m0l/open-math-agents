import OMAStatements.S_mo_235363

/-!
# The rank calculation and the two coding principles

H1 and H2 are the topological rank arguments, respectively using
splitting of clopens and clopen copies of descending paths.

For H3 use a standard effective enumeration of lists of first-order
sentences. The syntactic split test is decidable by parsing the output
list and checking consistency of the assignment at repeated inputs.
Failure of semantic consistency is enumerable by proof search and
first-order completeness.

For H4 put one Boolean variable on each finite path. Require the empty
path, closure under taking tails, comparability by the suffix relation
and the indicated edge constraints. This is a recursively enumerable
theory because failure of the edge relation is enumerable. By
accessibility, every valuation is the set of tails of one finite path.

Use the independent finite class size sentences of the theory of
equivalence relations of Janiczak as these variables. All sentences
are equivalent to finite Boolean combinations of the variables.
By the finite axiomatization theorem of Peretyatkin we can replace
this recursively enumerable theory by a finitely axiomatized one
with isomorphic Lindenbaum algebra. See Albert Visser, Essential
hereditary undecidability, Theorems 6 and 7. A finite signature
codes in a single binary relation using finitely many sorts and
tagged incidence vertices for relation tuples and coordinate slots.
This gives a clopen copy by Stone duality.
-/

namespace OMA.R_mo_235363_R1

open OMA.S_mo_235363 CantorBendixson

def H1 : Prop :=
  EffectiveSyntax → Perfect (iteratedDerivedSet (Set.univ : Set Space) CK)

def H2 : Prop :=
  Coding → ∀ a : Ordinal.{0}, Perfect (iteratedDerivedSet (Set.univ : Set Space) a) → CK ≤ a

def H3 : Prop := EffectiveSyntax

def H4 : Prop := Coding

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_235363.main := by
  intro hi lo e c
  exact ⟨hi e,fun a ha => lo c a ha⟩

end OMA.R_mo_235363_R1
