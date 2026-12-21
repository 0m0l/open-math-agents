import Mathlib

/-!
# Almost disjoint sequences and stationary reflection

For a singular cardinal μ of countable cofinality, the question asks whether
ADS at μ implies failure of reflection on the countably infinite subsets of
μ⁺. Cardinals used as ordered index types carry their initial ordinal order.
The sets in the ADS sequence are cofinal in μ, as in the standard definition.
A cutoff removes the elements strictly below it in the initial ordinal order.

A club in the countably infinite subsets of W is cofinal under inclusion and
closed under unions of increasing sequences indexed by ℕ. Stationarity means
meeting every such club. The reflecting W has size ℵ₁ and contains every ordinal
below ω₁. The weakened reflection principle allows any cofinality of sup W.

Sources [MathOverflow 294582](https://mathoverflow.net/questions/294582) and
[Zhang, Definition 5.5](https://www.math.cmu.edu/~jingzhan/RC.pdf).
-/

namespace OMA.S_mo_294582

open scoped Cardinal

universe u

abbrev CardinalIndex (κ : Cardinal.{u}) := κ.ord.ToType

def HasADS (μ : Cardinal.{u}) : Prop :=
  ∃ A : CardinalIndex (Order.succ μ) → Set (CardinalIndex μ),
    (∀ i, IsCofinal (A i)) ∧
      ∀ β : CardinalIndex (Order.succ μ),
        ∃ cutoff : Set.Iio β → CardinalIndex μ,
          ∀ i j : Set.Iio β, i ≠ j →
            Disjoint (A i.val \ Set.Iio (cutoff i)) (A j.val \ Set.Iio (cutoff j))

def IsCountablyInfiniteSubset {α : Type u} (W s : Set α) : Prop :=
  s ⊆ W ∧ Cardinal.mk ↥s = ℵ₀

def IsClubOfCountableSubsets {α : Type u} (W : Set α) (C : Set (Set α)) : Prop :=
  (∀ s ∈ C, IsCountablyInfiniteSubset W s) ∧
    (∀ s : Set α, IsCountablyInfiniteSubset W s → ∃ t ∈ C, s ⊆ t) ∧
    ∀ chain : ℕ → Set α, Monotone chain → (∀ n, chain n ∈ C) → (⋃ n, chain n) ∈ C

def IsStationaryOn {α : Type u} (W : Set α) (S : Set (Set α)) : Prop :=
  (∀ s ∈ S, IsCountablyInfiniteSubset W s) ∧
    ∀ C : Set (Set α), IsClubOfCountableSubsets W C → (S ∩ C).Nonempty

def ReflectsStationary (κ : Cardinal.{u}) : Prop :=
  ∀ S : Set (Set (CardinalIndex κ)), IsStationaryOn Set.univ S →
    ∃ W : Set (CardinalIndex κ), Cardinal.mk ↥W = ℵ₁ ∧
      (∀ a : CardinalIndex κ,
        ((Ordinal.ToType.mk (o := κ.ord)).symm a).val < (ℵ₁ : Cardinal.{u}).ord → a ∈ W) ∧
      IsStationaryOn W {s ∈ S | s ⊆ W}

theorem main :
    ∀ μ : Cardinal.{u}, μ.IsSingular → μ.ord.cof = ℵ₀ →
      HasADS μ → ¬ ReflectsStationary (Order.succ μ) := by
  sorry

end OMA.S_mo_294582
