import Mathlib

/-! About Tarski number 7. Source: https://mathoverflow.net/questions/369917 -/
namespace OMA.S_mo_369917

open scoped Pointwise

/-- A paradoxical decomposition with two labeled families of pieces. -/
def P (G : Type*) [Group G] (m n : ℕ) : Prop :=
  ∃ (A : Fin m ⊕ Fin n → Set G) (x : Fin m → G) (y : Fin n → G),
    (∀ k, (A k).Nonempty) ∧ Set.univ.PairwiseDisjoint A ∧
    (⋃ k, A k) = Set.univ ∧
    (⋃ i, (x i) • A (Sum.inl i)) = Set.univ ∧
    (⋃ j, (y j) • A (Sum.inr j)) = Set.univ

/-- The minimum over all sizes of paradoxical decompositions is seven. -/
def HasTarskiNumberSeven (G : Type*) [Group G] : Prop :=
  (∃ m n : ℕ, m + n = 7 ∧ P G m n) ∧
    ∀ m n : ℕ, P G m n → 7 ≤ m + n

theorem main : ∀ (G : Type*) [Group G], HasTarskiNumberSeven G →
    P G 2 5 ∨ P G 3 4 := by sorry

end OMA.S_mo_369917
