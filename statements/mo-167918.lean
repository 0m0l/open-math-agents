import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.GroupTheory.Index

/-!
# Profinite groups, completions, and Schreier's formula

Source: https://mathoverflow.net/questions/167918 (Pablo), Question 2.b
Credit: @samuelkahessay

Can a topologically finitely generated profinite group that is both
Noetherian and just-infinite satisfy Schreier's formula itself?
We use additive notation without assuming commutativity. We take d(H)
to be the minimum size of a finite set topologically generating H.
The formula is an equality in the integers, including when d(H) = 0.
-/

namespace OMA.S_mo_167918

def HasRank {G : Type} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (H : AddSubgroup G) (d : ℕ) : Prop :=
  (∃ S : Finset G, S.card = d ∧ (AddSubgroup.closure (S : Set G)).topologicalClosure = H) ∧
    ∀ S : Finset G, (AddSubgroup.closure (S : Set G)).topologicalClosure = H → d ≤ S.card

theorem main :
    ∃ (G : Type) (_ : AddGroup G) (_ : TopologicalSpace G) (_ : IsTopologicalAddGroup G),
      CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧ Infinite G ∧
      (∀ H : ℕ → AddSubgroup G, Monotone H → (∀ i, IsClosed (H i : Set G)) →
        ∃ i, ∀ j, i ≤ j → H i = H j) ∧
      (∀ N : AddSubgroup G, N.Normal → IsClosed (N : Set G) → N ≠ ⊥ → IsOpen (N : Set G)) ∧
      ∃ d : ℕ, HasRank (⊤ : AddSubgroup G) d ∧
        ∀ H : AddSubgroup G, IsOpen (H : Set G) →
          ∃ e : ℕ, HasRank H e ∧ (e : ℤ) - 1 = ((d : ℤ) - 1) * H.index := by
  sorry

end OMA.S_mo_167918
