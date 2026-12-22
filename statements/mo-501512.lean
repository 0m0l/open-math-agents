import Mathlib

/-!
# Are discrete topological modules (light) solid?

Source: https://mathoverflow.net/questions/501512
Credit: @marcusbuffett
-/

namespace OMA.S_mo_501512

open scoped BigOperators

open OnePoint

/-- Sections of the internal Hom out of the free module on a null sequence.
A test space is compact; the value at the point at infinity is zero. -/
def NullSection {S M : Type*} [TopologicalSpace S] [TopologicalSpace M] [Zero M]
    (f : ℕ → S → M) : Prop :=
  Continuous (fun p : S × OnePoint ℕ => p.2.elim 0 (fun n => f n p.1))

/-- Evaluated on each compact test space, the map induced by
`id - a • shift` is a bijection. The inverse is unique and commutes with
pullback of sections. The argument applies to any ring with discrete target
module, in particular to the discrete modules over adic rings in the question. -/
theorem main : ∀ (R M S : Type*) [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [DiscreteTopology M] [TopologicalSpace S] [CompactSpace S]
    (a : R) (x : ℕ → S → M), NullSection x →
      ∃! y : ℕ → S → M, NullSection y ∧
        ∀ n s, y n s - a • y (n+1) s = x n s := by
  sorry

end OMA.S_mo_501512
