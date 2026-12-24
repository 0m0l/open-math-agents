import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Better scales from a covering hypothesis

Todd Eisworth, MathOverflow 392418
https://mathoverflow.net/questions/392418

This states the question of whether the covering hypothesis in the post implies a better
scale at every singular cardinal of countable cofinality. The hypothesis says that every
family of μ⁺ subsets, each of size less than μ, misses some countably infinite subset of μ
in the sense that no member of the family contains it.

The scale is increasing and cofinal modulo finite sets. At each index of uncountable
cofinality, the better-scale condition supplies a club of the specified order type. Each
point of the club eventually dominates all earlier club points with one common cutoff.

Formalized by Codex for Alienchisel.
-/

open Cardinal

namespace OMA.S_mo_392418

universe u

abbrev Carrier (μ : Cardinal.{u}) := μ.ord.ToType

def CoveringHypothesis (μ : Cardinal.{u}) : Prop :=
  ∀ P : Set (Set (Carrier μ)), Cardinal.mk ↥P = Order.succ μ →
    (∀ A ∈ P, Cardinal.mk ↥A < μ) →
      ∃ X : Set (Carrier μ), Cardinal.mk ↥X = ℵ₀ ∧ ∀ A ∈ P, ¬ X ⊆ A

def InProduct (κ : ℕ → Cardinal.{u}) (g : ℕ → Ordinal.{u}) : Prop :=
  ∀ n, g n < (κ n).ord

def EventuallyLT (g h : ℕ → Ordinal.{u}) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, g n < h n

def HasBetterScale (μ : Cardinal.{u}) : Prop :=
  ∃ (κ : ℕ → Cardinal.{u}) (f : Ordinal.{u} → ℕ → Ordinal.{u}),
    StrictMono κ ∧
    (∀ n, (κ n).IsRegular ∧ κ n < μ) ∧
    (∀ ν < μ, ∃ n, ν < κ n) ∧
    (∀ α < (Order.succ μ).ord, InProduct κ (f α)) ∧
    (∀ α β, α < β → β < (Order.succ μ).ord → EventuallyLT (f α) (f β)) ∧
    (∀ g, InProduct κ g → ∃ α < (Order.succ μ).ord, EventuallyLT g (f α)) ∧
    ∀ δ < (Order.succ μ).ord, ℵ₀ < δ.cof →
      ∃ C : Set (Set.Iio δ),
        IsClub C ∧ Nonempty (↥C ≃o δ.cof.ord.ToType) ∧
          ∀ α ∈ C, ∃ N : ℕ, ∀ n ≥ N, ∀ β ∈ C, β < α → f β.1 n < f α.1 n

theorem main : ∀ μ : Cardinal.{u},
    μ.IsSingular → μ.ord.cof = ℵ₀ → CoveringHypothesis μ → HasBetterScale μ := by
  sorry

end OMA.S_mo_392418
