import Mathlib

/-!
# A form of Hadwiger's conjecture for hypergraphs

Source: https://mathoverflow.net/questions/413206
Credit: @petepp2

A hypergraph is `H = (V, E)` with `E ⊆ 𝒫(V)`. A colouring `c : V → κ` must be non-constant on every
edge with at least two vertices. The induced sub-hypergraph on `S` has edges `e ∩ S`; it is
connected if for every `∅ ≠ X ⊊ S` some edge meets both `X` and `S \ X`. Two disjoint sets are
connected to each other if some edge meets both.

Conjecture: if `V ≠ ∅ ≠ E` and there is no colouring `V → κ` (`κ ≠ ∅`), then there is a family of
`κ` nonempty, pairwise disjoint sets, each inducing a connected sub-hypergraph, any two of which
are connected to each other. For graphs this gives a complete minor of size `κ`; it is known for
graphs of infinite chromatic number and open for finite chromatic number.

We take `κ` to be the cardinality of a nonempty type `C`; the family is indexed by `C`.
-/

namespace OMA.S_mo_413206

/-- `c` is a proper colouring of the hypergraph `E` on `V`. -/
def IsColouring {V C : Type} (E : Set (Set V)) (c : V → C) : Prop :=
  ∀ e ∈ E, e.Nontrivial → ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

/-- The sub-hypergraph induced on `S` is connected. -/
def InducedConnected {V : Type} (E : Set (Set V)) (S : Set V) : Prop :=
  ∀ X ⊆ S, X.Nonempty → X ≠ S → ∃ e ∈ E, (e ∩ X).Nonempty ∧ (e ∩ (S \ X)).Nonempty

/-- MathOverflow 413206: the hypergraph form of Hadwiger's conjecture. -/
theorem main : ∀ (V C : Type) [Nonempty V] [Nonempty C] (E : Set (Set V)), E.Nonempty →
    (¬ ∃ c : V → C, IsColouring E c) →
    ∃ S : C → Set V, (∀ i, (S i).Nonempty) ∧ Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      (∀ i, InducedConnected E (S i)) ∧
      ∀ i j, i ≠ j → ∃ e ∈ E, (e ∩ S i).Nonempty ∧ (e ∩ S j).Nonempty := by
  sorry

end OMA.S_mo_413206
