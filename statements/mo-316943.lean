import Mathlib

namespace OMA.S_mo_316943

abbrev OmegaTwo : Type := (Ordinal.omega 2).ToType

-- The Boolean value f α n says that the name takes value n at α.
-- Each row partitions the condition p, allowing zero entries.
def IsFunctionName {B : Type} [CompleteBooleanAlgebra B]
    (p : B) (f : OmegaTwo → ℕ → B) : Prop :=
  ∀ α, (⨆ n, f α n) = p ∧ Pairwise (fun m n => Disjoint (f α m) (f α n))

-- Nonzero elements of an atomless complete Boolean algebra are forcing conditions.
theorem main :
    ∃ (B : Type) (_ : CompleteBooleanAlgebra B), Nontrivial B ∧
      (∀ p : B, ⊥ < p → ∃ q : B, ⊥ < q ∧ q < p) ∧
      ∀ p : B, ⊥ < p → ∀ f : OmegaTwo → ℕ → B, IsFunctionName p f →
        ∃ (F : OmegaTwo → Finset ℕ) (q : B), ⊥ < q ∧ q ≤ p ∧
          ∀ α, q ≤ ⨆ n ∈ F α, f α n := by sorry

end OMA.S_mo_316943
