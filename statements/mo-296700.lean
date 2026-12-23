import Mathlib

/-!
# One strong fixed-point property

Source: https://mathoverflow.net/questions/296700
Credit: @zarnab222-dev

The question asserts: each topological space A with fixed-point property is connected (all
clopen subsets are trivial); for a space in which each closed subspace has the
fixed-point property, every two closed subsets of A have a nonempty intersection; and if A is
moreover compact, all closed subsets of A have a nonempty intersection.
All three assertions are stated here. A space has the fixed-point property when every continuous
self-map has a fixed point (this forces the space to be nonempty). Since the empty subspace
never has the fixed-point property, the hypothesis of the second assertion is read for
nonempty closed subspaces, the closed subsets are taken nonempty, and in the compact case A
is assumed nonempty (otherwise there is no nonempty closed set at all). Spaces live in Type.
-/

namespace OMA.S_mo_296700

/-- Every continuous self-map has a fixed point. -/
def FixedPointProperty (X : Type) [TopologicalSpace X] : Prop :=
  ∀ f : X → X, Continuous f → ∃ x, f x = x

theorem main :
    (∀ (A : Type) [TopologicalSpace A], FixedPointProperty A → ConnectedSpace A) ∧
    (∀ (A : Type) [TopologicalSpace A],
      (∀ C : Set A, IsClosed C → C.Nonempty → FixedPointProperty C) →
      ∀ C D : Set A, IsClosed C → IsClosed D → C.Nonempty → D.Nonempty → (C ∩ D).Nonempty) ∧
    (∀ (A : Type) [TopologicalSpace A] [CompactSpace A] [Nonempty A],
      (∀ C : Set A, IsClosed C → C.Nonempty → FixedPointProperty C) →
      (⋂ C : {C : Set A // IsClosed C ∧ C.Nonempty}, (C : Set A)).Nonempty) := by
  sorry

end OMA.S_mo_296700
