import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# Shortest cocircuits in transversal matroids by minimum cuts

Source: https://mathoverflow.net/questions/97825

Use a positive-rank transversal presentation with one slot per unit of rank.
The items that can serve slot i form R(i). Before deletion, every slot can
be served by distinct items. A deletion hits every basis exactly when the
surviving slots have no system of distinct representatives.

For a nonempty slot set S, the smallest deletion causing a Hall deficit on S
has size |N(S)| - |S| + 1. To minimize it, make one directed network for each
forced slot p. The source has a unit arc to each slot, plus an arc of large
capacity to p. Each compatibility arc from a slot to an item has the same
large capacity, and each item has a unit arc to the sink. A cut of value below
the large capacity contains p and the entire neighborhood of its source-side
slots. Its minimum for a given S is r - |S| + |N(S)|. The theorem
equates the minimum deletion size, the minimum Hall slack plus one, and one
plus the least of the r minimum cut values minus r. This permits polynomial
time using a standard minimum cut algorithm.

The question's answer addresses circuit hardness. The theorem covers the
cocircuit part for transversal matroids. The underlying matching model is due to
Edmonds and Fulkerson (https://doi.org/10.6028/jres.069B.016). To obtain a
rank-sized presentation from a larger one, retain the slots matched by any
maximum matching. The symmetric difference with any other maximum matching has
only alternating paths of even length and cycles, so the desired item endpoints
and retained slot endpoints can be matched simultaneously.
-/

namespace OMA.S_mo_97825

open Finset
open scoped BigOperators

variable {Slot Item : Type*} [DecidableEq Item]

def neighbors (R : Slot → Finset Item) (S : Finset Slot) : Finset Item :=
  S.biUnion R

def survives (R : Slot → Finset Item) (D : Finset Item) : Prop :=
  ∃ f : Slot → Item, Function.Injective f ∧ ∀ i, f i ∈ R i \ D

def deletionSize (R : Slot → Finset Item) (S : Finset Slot) : ℕ :=
  (neighbors R S).card - S.card + 1

def largeCapacity [Fintype Slot] [Fintype Item] : ℕ :=
  Fintype.card Slot + Fintype.card Item + 1

def cutCost [DecidableEq Slot] [Fintype Slot] [Fintype Item]
    (R : Slot → Finset Item) (pivot : Slot) (S : Finset Slot) (T : Finset Item) : ℕ :=
  (Fintype.card Slot - S.card) + T.card +
    (if pivot ∈ S then 0 else largeCapacity (Slot := Slot) (Item := Item)) +
    ∑ i ∈ S, largeCapacity (Slot := Slot) (Item := Item) * (R i \ T).card

theorem main :
    ∀ {Slot Item : Type*} [DecidableEq Slot] [DecidableEq Item]
      [Fintype Slot] [Fintype Item] [Nonempty Slot]
      (R : Slot → Finset Item), survives R ∅ →
      (∀ S : Finset Slot, S.Nonempty →
        ∃ D : Finset Item, D ⊆ neighbors R S ∧ D.card = deletionSize R S ∧
          (neighbors R S \ D).card < S.card ∧ ¬survives R D) ∧
      (∀ D : Finset Item, ¬survives R D →
        ∃ S : Finset Slot, S.Nonempty ∧ (neighbors R S \ D).card < S.card ∧
          deletionSize R S ≤ D.card) ∧
      (∃ d : ℕ,
        IsLeast {k : ℕ | ∃ D : Finset Item, ¬survives R D ∧ D.card = k} d ∧
        IsLeast {k : ℕ | ∃ S : Finset Slot, S.Nonempty ∧ deletionSize R S = k} d ∧
        IsLeast {k : ℕ | ∃ (p : Slot) (S : Finset Slot) (T : Finset Item), cutCost R p S T = k}
          (Fintype.card Slot + d - 1)) := by
  sorry

end OMA.S_mo_97825
