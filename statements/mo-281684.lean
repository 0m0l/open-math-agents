import Mathlib

namespace OMA.S_mo_281684

universe u

def kappaCC (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] : Prop :=
  ∀ A : Set B, ⊥ ∉ A → A.Pairwise Disjoint → Cardinal.mk A < κ

-- Boolean values of f i = n for a name for an injection into ℕ.
def forcesCountable (B : Type u) [CompleteBooleanAlgebra B] (I : Type u) : Prop :=
  ∃ b : I → ℕ → B,
    (∀ i, (⨆ n, b i n) = ⊤) ∧
    (∀ i, Pairwise fun m n => Disjoint (b i m) (b i n)) ∧
    (∀ n, Pairwise fun i j => Disjoint (b i n) (b j n))

-- Names forced to be generic ultrafilters over the ground model
-- correspond to complete endomorphisms via Boolean values of membership.
-- The canonical generic corresponds to the identity.
def uniqueGeneric (B : Type u) [CompleteBooleanAlgebra B] : Prop :=
  ∀ h : CompleteLatticeHom B B, ∀ b : B, h b = b

-- For inaccessible κ, a κ-cc poset in V_κ has Boolean completion
-- of size at most κ, since each element is represented by an antichain
-- of size below κ. Conversely the nonzero elements can be relabelled
-- by ordinals below κ. The chain condition preserves κ.
theorem main : ∀ κ : Cardinal.{u}, κ.IsInaccessible →
    ∃ (B : Type u) (_ : CompleteBooleanAlgebra B), Nontrivial B ∧
      Cardinal.mk B ≤ κ ∧ kappaCC κ B ∧
      (∀ μ : Cardinal.{u}, μ < κ → forcesCountable B μ.out) ∧
      uniqueGeneric B := by sorry

end OMA.S_mo_281684
