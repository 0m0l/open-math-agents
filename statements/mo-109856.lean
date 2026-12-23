import Mathlib

/-!
# Recovering a group from its number of symmetric embeddings?

MathOverflow 109856 asks whether a finite group is determined by the maximum
number of pairwise trivially intersecting copies that fit in each symmetric
group. It also asks whether a single value can distinguish a group. The answer
to both is no. The cyclic and quaternion groups of order eight are nonisomorphic
and have equal packing counts in every degree.

A packing of m copies is a family of m injective group homomorphisms into the
permutations of `Fin n`, with distinct images and pairwise intersection equal
to the trivial subgroup. Equality of the maximal sizes is expressed by the
existence of a packing of m copies being equivalent for every n and m.

The comments on the page discuss other small groups. I found no answer there
using this pair. See https://mathoverflow.net/questions/109856.
-/

namespace OMA.S_mo_109856

/-- A family of distinct copies of G in the symmetric group with trivial intersections. -/
def HasPacking (G : Type) [Group G] (n m : ℕ) : Prop :=
  ∃ embeddings : Fin m → G →* Equiv.Perm (Fin n),
    (∀ i, Function.Injective (embeddings i)) ∧
    Function.Injective (fun i => (embeddings i).range) ∧
    Pairwise (fun i j => (embeddings i).range ⊓ (embeddings j).range = ⊥)

theorem main :
    ¬ Nonempty (Multiplicative (ZMod 8) ≃* QuaternionGroup 2) ∧
    ∀ n m : ℕ, HasPacking (Multiplicative (ZMod 8)) n m ↔ HasPacking (QuaternionGroup 2) n m := by
  sorry

end OMA.S_mo_109856
