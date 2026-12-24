import Mathlib

namespace OMA.S_mo_396842

/-- Equivalence relation on `M ⊕ M` gluing two copies of `M` along `B ⊆ M`. -/
def DoubleRel (M : Type) (B : Set M) : M ⊕ M → M ⊕ M → Prop
  | Sum.inl x, Sum.inl y => x = y
  | Sum.inr x, Sum.inr y => x = y
  | Sum.inl x, Sum.inr y => x = y ∧ x ∈ B
  | Sum.inr x, Sum.inl y => x = y ∧ x ∈ B

/-- The topological double of a space `M` along a subset `B ⊆ M`. -/
def Double (M : Type) (B : Set M) : Type :=
  Quot (DoubleRel M B)

instance (M : Type) [TopologicalSpace M] (B : Set M) : TopologicalSpace (Double M B) :=
  inferInstanceAs (TopologicalSpace (Quot (DoubleRel M B)))

/-- Inclusion of the first copy of `M` into its double along `B`. -/
def doubleInl {M : Type} {B : Set M} (x : M) : Double M B :=
  Quot.mk (DoubleRel M B) (Sum.inl x)

theorem main :
    ∀ (M : Type) [TopologicalSpace M] (B : Set M)
      (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      (E : M → Type)
      [∀ x, NormedAddCommGroup (E x)]
      [∀ x, InnerProductSpace ℂ (E x)]
      [TopologicalSpace (Bundle.TotalSpace F E)]
      [∀ x, TopologicalSpace (E x)]
      [FiberBundle F E] [VectorBundle ℂ F E],
      ∃ (E' : Double M B → Type)
        (_ : ∀ p, NormedAddCommGroup (E' p))
        (_ : ∀ p, InnerProductSpace ℂ (E' p))
        (_ : TopologicalSpace (Bundle.TotalSpace F E'))
        (_ : ∀ p, TopologicalSpace (E' p))
        (_ : FiberBundle F E')
        (_ : VectorBundle ℂ F E'),
        ∀ x : M, Nonempty (E x ≃ₗᵢ[ℂ] E' (doubleInl x)) := by
  sorry

end OMA.S_mo_396842
