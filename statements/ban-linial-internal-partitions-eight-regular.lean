import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The degree-eight case of Ban and Linial's internal-partition conjecture

Sources: Ban and Linial, *Internal Partitions of Regular Graphs*, Conjecture 4
(https://arxiv.org/abs/1307.5246); see also the degree-eight discussion in
Section 8 of *Regular Graphs without Internal Partitions or External
Bisections* (https://arxiv.org/html/2612.27709).

The two values of a Boolean function mark the two parts. Each part must be
nonempty, and every vertex must have at least as many neighbours in its own
part as across the partition. The statement does not assume connectedness.
-/

namespace OMA.S_ban_linial_internal_partitions_eight_regular

/-- Both classes are nonempty, and every vertex weakly prefers its class. -/
def IsInternal {V : Type} (G : SimpleGraph V) (part : V → Bool) : Prop :=
  (∃ v : V, part v = false) ∧ (∃ v : V, part v = true) ∧
  ∀ v : V,
    Nat.card {w : V // G.Adj v w ∧ part w ≠ part v} ≤
      Nat.card {w : V // G.Adj v w ∧ part w = part v}

theorem main : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    16 ≤ Nat.card V →
    (∀ v : V, Nat.card {w : V // G.Adj v w} = 8) →
    ∃ part : V → Bool, IsInternal G part := by
  sorry

end OMA.S_ban_linial_internal_partitions_eight_regular
