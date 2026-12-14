import Mathlib

namespace OMA.S_mo_284838

open scoped Ordinal

abbrev OmegaOne := (ω₁ : Ordinal.{0}).ToType

-- C is cofinal strictly below the nonzero ordinal α.
def IsLimitPointOf (C : Set OmegaOne) (α : OmegaOne) : Prop :=
  (∃ β, β < α) ∧ ∀ β < α, ∃ γ ∈ C, β < γ ∧ γ < α

def IsClubInOmegaOne (C : Set OmegaOne) : Prop :=
  (∀ β, ∃ γ ∈ C, β < γ) ∧
  ∀ α, IsLimitPointOf C α → α ∈ C

def StationaryInOmegaOne (S : Set OmegaOne) : Prop :=
  ∀ C, IsClubInOmegaOne C → (S ∩ C).Nonempty

def DiamondOn (D : Set OmegaOne) : Prop :=
  ∃ A : OmegaOne → Set OmegaOne,
    (∀ α, A α ⊆ Set.Iio α) ∧
    ∀ X : Set OmegaOne,
      StationaryInOmegaOne {α | α ∈ D ∧ A α = X ∩ Set.Iio α}

variable {T : Type} [PartialOrder T]

def IsAronszajn (ht : T → OmegaOne) : Prop :=
  (∀ t, Nonempty (Set.Iio t ≃o Set.Iio (ht t))) ∧
  Function.Surjective ht ∧
  (∀ α, {t | ht t = α}.Countable) ∧
  ∀ C : Set T, IsChain (· ≤ ·) C → C.Countable

def IsSpecial (A : Set T) : Prop :=
  ∃ B : ℕ → Set T, (∀ n, IsAntichain (· ≤ ·) (B n)) ∧ A = ⋃ n, B n

def NonstationaryFor (ht : T → OmegaOne) (S : Set OmegaOne) : Prop :=
  ∃ f : (ht ⁻¹' S) → T,
    (∀ t, (∃ u : T, u < t.val) → f t < t.val) ∧
    ∀ u : T, IsSpecial (Subtype.val '' (f ⁻¹' {u}))

theorem main (S : Set OmegaOne) (hS : StationaryInOmegaOne S)
    (hlim : ∀ α ∈ S, IsLimitPointOf Set.univ α)
    (hdiamond : DiamondOn Sᶜ) :
    ∃ (T : Type) (_ : PartialOrder T) (ht : T → OmegaOne),
      IsAronszajn ht ∧ ¬ IsSpecial (Set.univ : Set T) ∧
      NonstationaryFor ht S := by sorry

end OMA.S_mo_284838
