import Mathlib

namespace OMA.S_mo_439440

theorem main : ∀ (X : Set ℝ) (I : Type) (F : I → Set X),
    (∀ s : Set X, IsNowhereDense s → s.Countable) →
    (∀ i : I, IsClosed (F i)) →
    (∀ i : I, ¬ (F i).Countable) →
    Pairwise (fun i j => Disjoint (F i) (F j)) →
    Countable I := by sorry

end OMA.S_mo_439440
