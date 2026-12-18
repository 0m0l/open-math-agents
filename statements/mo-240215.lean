import Mathlib

open TopologicalSpace

namespace OMA.S_mo_240215

/-- Covering dimension at most n: every finite open cover has a finite open
refinement in which at most n+1 members contain any given point. -/
def CoveringDimensionLE (X : Type*) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, IsOpen (U i)) →
    (⋃ i, U i) = Set.univ →
    ∃ (m : ℕ) (V : Fin m → Set X),
      (∀ j, IsOpen (V j)) ∧ (⋃ j, V j) = Set.univ ∧
      (∀ j, ∃ i, V j ⊆ U i) ∧
      ∀ x : X, Nat.card {j : Fin m // x ∈ V j} ≤ n + 1

/-- MathOverflow 240215. Does a continuous bijection between separable
metrizable spaces preserve dimension if the image of every open set is a
G-delta? Equality of all finite upper bounds also includes infinite dimension. -/
theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X]
      [TopologicalSpace Y] [MetrizableSpace Y] [SeparableSpace Y]
      (f : X → Y), Continuous f → Function.Bijective f →
      (∀ U : Set X, IsOpen U → IsGδ (f '' U)) →
      ∀ n : ℕ, CoveringDimensionLE X n ↔ CoveringDimensionLE Y n := by
  sorry

end OMA.S_mo_240215
