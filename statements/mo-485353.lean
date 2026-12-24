import Mathlib

namespace OMA.S_mo_485353
open Set Cardinal Order

-- Nonempty well-ordered chains of cardinality ≤ κ have precisely the
-- nonzero ordinal lengths below κ⁺.
structure GeneralizedClub {X : Type} (κ : Cardinal.{0}) (C : Set (Set X)) : Prop where
  size : ∀ x ∈ C, #x = κ
  unbounded : ∀ x : Set X, #x = κ → ∃ y ∈ C, x ⊆ y
  closed : ∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [Nonempty I],
    #I ≤ κ → ∀ f : I → Set X, Monotone f → (∀ i, f i ∈ C) → (⋃ i, f i) ∈ C

-- M is a well-ordered copy of the initial ordinal κ⁺.
theorem main : ∀ (κ : Cardinal.{0}), ℵ₀ ≤ κ → ∀ (X : Type), Order.succ κ < #X →
    ∀ (M : Type) [LinearOrder M] [WellFoundedLT M] [IsRegularCardinalOrder M],
    #M = Order.succ κ →
    ∀ A : Set (Set X), (∀ x ∈ A, #x = κ) →
    (∀ a : M → Set X, (∀ i, #(a i) = κ) → StrictMono a →
      (∀ i, (Iio i).Nonempty → (∀ j < i, ∃ k < i, j < k) →
        a i = ⋃ j : Iio i, a j.val) →
      ∃ U : Set M, IsClub U ∧ ∀ i ∈ U, a i ∈ A) →
    ∃ C : Set (Set X), C ⊆ A ∧ GeneralizedClub κ C := by sorry

end OMA.S_mo_485353
