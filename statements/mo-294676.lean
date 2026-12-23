import Mathlib

/-!
# Direct limits of σ-centered forcing notions

Source: https://mathoverflow.net/questions/294676

Let δ be a limit ordinal of uncountable cofinality below the successor of the continuum.
Suppose each Pα for α < δ is σ-centered, each inclusion Pα ⊆ Pβ for α < β < δ
is a complete subposet inclusion, and at every nonzero limit γ < δ the stage Pγ
is the union of the earlier stages. Is their union σ-centered? Does this hold
when δ is ω₁?

The order is inherited from the union, with smaller conditions stronger.
A complete inclusion preserves incompatibility and maximal antichains.
A centered family admits a common stronger condition for each finite subfamily.
-/

open Cardinal Ordinal
open scoped Cardinal Ordinal

namespace OMA.S_mo_294676

def CoincideBelow {P : Type} [PartialOrder P] (S : Set P) (p q : P) : Prop :=
  ∃ r ∈ S, r ≤ p ∧ r ≤ q

def CompleteSubposet {P : Type} [PartialOrder P] (S T : Set P) : Prop :=
  S ⊆ T ∧
    (∀ p ∈ S, ∀ q ∈ S, CoincideBelow T p q → CoincideBelow S p q) ∧
    ∀ A : Set P, A ⊆ S →
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ CoincideBelow S p q) →
      (∀ p ∈ S, ∃ q ∈ A, CoincideBelow S p q) →
      ∀ p ∈ T, ∃ q ∈ A, CoincideBelow T p q

def SigmaCentered {P : Type} [PartialOrder P] (S : Set P) : Prop :=
  ∃ C : ℕ → Set P, (∀ n, C n ⊆ S) ∧ S ⊆ ⋃ n, C n ∧
    ∀ n (F : Finset P), (↑F : Set P) ⊆ C n → ∃ q ∈ S, ∀ p ∈ F, q ≤ p

def PreservedAt (δ : Ordinal.{0}) : Prop :=
  ∀ (P : Type) [PartialOrder P] (S : Set.Iio δ → Set P),
    (∀ α, SigmaCentered (S α)) →
    (∀ α β, α < β → CompleteSubposet (S α) (S β)) →
    (∀ γ, Order.IsSuccLimit γ.val → S γ = ⋃ α : {α : Set.Iio δ // α < γ}, S α.val) →
    SigmaCentered (⋃ α, S α)

theorem main :
    (∀ δ : Ordinal.{0}, Order.IsSuccLimit δ → ℵ₀ < δ.cof →
      δ < (Order.succ (Cardinal.continuum : Cardinal.{0})).ord → PreservedAt δ) ∧
    PreservedAt ω₁ := by
  sorry

end OMA.S_mo_294676
