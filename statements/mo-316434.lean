import Mathlib

/-!
# Cyclic and prime factorizations of finite groups

Source: https://mathoverflow.net/questions/316434
Credit: @zarnab222-dev

The question calls a subset A of a group cyclic if A = {a^k : 0 <= k < |A|} for some a in A, and
asserts: It is easy to see that each cyclic set A can be written as the product A = A_1 ... A_n of
cyclic sets A_1, ..., A_n contained in A of prime cardinality with |A| = |A_1| ... |A_n|.
Stated here: that assertion, for finite subsets of an arbitrary group. Conventions: subsets are
Finsets with the pointwise product, the product of the list of factors is taken left to right,
and the empty list (product the set containing only 1) is allowed for A = {1}.
-/

namespace OMA.S_mo_316434

open Pointwise

/-- `A = {a^k : 0 ≤ k < |A|}` for some `a ∈ A`. -/
def IsCyclicSet {G : Type} [Group G] [DecidableEq G] (A : Finset G) : Prop :=
  ∃ a ∈ A, A = (Finset.range A.card).image (fun k => a ^ k)

theorem main : ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G), IsCyclicSet A →
    ∃ L : List (Finset G), (∀ B ∈ L, IsCyclicSet B ∧ B.card.Prime ∧ B ⊆ A) ∧
      L.prod = A ∧ A.card = (L.map Finset.card).prod := by
  sorry

end OMA.S_mo_316434
