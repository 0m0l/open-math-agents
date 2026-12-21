import Mathlib.Order.SuccPred.Limit
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Can Friedman's property fail at or above a supercompact cardinal?

Source: https://mathoverflow.net/questions/458298
Credit: @gawydion

For a regular cardinal `κ > ℵ₁`, Friedman's property `FP_κ` states that every
stationary subset `S ⊆ κ` consisting of ordinals of countable cofinality contains
a closed subset of order type `ω₁` (i.e. the range of a strictly increasing
continuous map from `ω₁` into `S`). We formalize supercompactness via the
combinatorial characterization in terms of `μ`-complete normal fine ultrafilters
on `P_μ(α)`. The MathOverflow question asks whether it is consistent with ZFC
that `FP_κ` fails at or above a supercompact cardinal; here we formalize the
existence of such a cardinal directly in Lean's ambient type theory.
-/

namespace OMA.S_mo_458298

/-- A subset `C` of ordinals below `θ` is closed and unbounded (club) in `θ`. -/
def IsClub (θ : Ordinal.{0}) (C : Set Ordinal.{0}) : Prop :=
  C ⊆ Set.Iio θ ∧
    (∀ α < θ, ∃ β ∈ C, α < β) ∧
    (∀ α < θ, Order.IsSuccLimit α → (∀ β < α, ∃ γ ∈ C, β < γ ∧ γ < α) → α ∈ C)

/-- A subset `S` of ordinals below `θ` is stationary in `θ` if it intersects
every club subset of `θ`. -/
def IsStationary (θ : Ordinal.{0}) (S : Set Ordinal.{0}) : Prop :=
  S ⊆ Set.Iio θ ∧ ∀ C : Set Ordinal.{0}, IsClub θ C → (S ∩ C).Nonempty

/-- Friedman's property `FP_κ`: every stationary subset `S ⊆ κ.ord` of ordinals
of countable cofinality contains a closed subset of order type `ω₁`. -/
def FriedmanProperty (κ : Cardinal.{0}) : Prop :=
  ∀ S : Set Ordinal.{0},
    IsStationary κ.ord S →
    (∀ α ∈ S, α.cof = Cardinal.aleph0) →
    ∃ f : Set.Iio (Cardinal.aleph.{0} 1).ord → Ordinal.{0},
      StrictMono f ∧
      (∀ α, f α ∈ S) ∧
      (∀ α : Set.Iio (Cardinal.aleph.{0} 1).ord, Order.IsSuccLimit α.1 →
        ∀ γ < f α, ∃ β : Set.Iio (Cardinal.aleph.{0} 1).ord, β.1 < α.1 ∧ γ < f β)

/-- A cardinal `μ` is supercompact (in `Type 0`) if `μ > ℵ₀` and for every type
`α` of cardinality at least `μ`, there is a `μ`-complete, fine, normal
ultrafilter on `{s : Set α // #s < μ}`. -/
def IsSupercompact (μ : Cardinal.{0}) : Prop :=
  Cardinal.aleph0 < μ ∧
    ∀ (α : Type 0), μ ≤ Cardinal.mk α →
      ∃ U : Set (Set {s : Set α // Cardinal.mk s < μ}),
        ∅ ∉ U ∧
        Set.univ ∈ U ∧
        (∀ A B, A ∈ U → A ⊆ B → B ∈ U) ∧
        (∀ A, A ∈ U ∨ Aᶜ ∈ U) ∧
        (∀ (ι : Type 0), Cardinal.mk ι < μ →
          ∀ g : ι → Set {s : Set α // Cardinal.mk s < μ},
            (∀ i, g i ∈ U) → (⋂ i, g i) ∈ U) ∧
        (∀ x : α, {s : {s : Set α // Cardinal.mk s < μ} | x ∈ s.1} ∈ U) ∧
        (∀ A ∈ U, ∀ f : {s : Set α // Cardinal.mk s < μ} → α,
          (∀ s ∈ A, f s ∈ s.1) → ∃ x : α, {s ∈ A | f s = x} ∈ U)

/-- Can Friedman's property `FP_κ` fail at or above a supercompact cardinal? -/
theorem main :
    ∃ κ : Cardinal.{0},
      Cardinal.aleph.{0} 1 < κ ∧ κ.IsRegular ∧
      (∃ μ : Cardinal.{0}, μ ≤ κ ∧ IsSupercompact μ) ∧
      ¬ FriedmanProperty κ := by
  sorry

end OMA.S_mo_458298
