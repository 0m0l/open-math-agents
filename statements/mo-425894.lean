import Mathlib

/-!
# Greatly Erdős and Erdős cardinals

Source: https://mathoverflow.net/questions/425894

For a cardinal `κ` of uncountable cofinality, does 2-greatly Erdős imply
`β`-Erdős for every ordinal `β < κ`? We state the implication using the
regressive-coloring characterization. A coloring is constant on the finite
subsets of each fixed size in a homogeneous set. Regressivity is required
on nonempty finite subsets with positive minimum. The Erdős witness lies
inside the specified club.

The assumption that the second filter is proper says that
`t_g (t_f C)` is nonempty for all clubs `C` and regressive colorings
`f, g`. This is the result of unfolding the first two successor steps:
a member of the club filter contains a club and each trace is monotone.
A trace point is a nonzero limit below `κ` with a cofinal homogeneous
subset below that point.
-/

namespace OMA.S_mo_425894

universe u

open Ordinal Cardinal

abbrev Points (κ : Cardinal.{u}) := κ.ord.ToType

noncomputable def rank {α : Type u} [LinearOrder α] [WellFoundedLT α] (x : α) :
    Ordinal.{u} :=
  Ordinal.typein (α := α) (· < ·) x

def Regressive (κ : Cardinal.{u}) (f : Finset (Points κ) → Ordinal.{u}) : Prop :=
  (∀ s, f s < κ.ord) ∧
    (∀ s, (∀ y ∈ s, 0 < rank y) → ∀ x ∈ s, f s < rank x)

def Homogeneous {α : Type u} (f : Finset α → Ordinal.{u}) (I : Set α) : Prop :=
  ∀ s t : Finset α, (↑s : Set α) ⊆ I → (↑t : Set α) ⊆ I → s.card = t.card → f s = f t

def CofinalBelow {α : Type u} [LinearOrder α] (I : Set α) (a : α) : Prop :=
  I.Nonempty ∧ I ⊆ Set.Iio a ∧ ∀ x < a, ∃ y ∈ I, x < y

def Club {α : Type u} [LinearOrder α] (C : Set α) : Prop :=
  (∀ x, ∃ y ∈ C, x < y) ∧
    (∀ a (I : Set α), I ⊆ C → CofinalBelow I a → a ∈ C)

def trace {α : Type u} [LinearOrder α] (f : Finset α → Ordinal.{u}) (C : Set α) :
    Set α :=
  {a | ∃ I : Set α, I ⊆ C ∧ CofinalBelow I a ∧ Homogeneous f I}

def TwoWeaklyErdos (κ : Cardinal.{u}) : Prop :=
  ∀ (f g : Finset (Points κ) → Ordinal.{u}) (C : Set (Points κ)),
    Regressive κ f → Regressive κ g → Club C → (trace g (trace f C)).Nonempty

def IsErdos (κ : Cardinal.{u}) (β : Ordinal.{u}) : Prop :=
  ∀ (f : Finset (Points κ) → Ordinal.{u}) (C : Set (Points κ)),
    Regressive κ f → Club C →
      ∃ I : Set (Points κ), I ⊆ C ∧ Homogeneous f I ∧ typeLT I = β

theorem main :
    ∀ κ : Cardinal.{u}, ℵ₀ < κ.ord.cof → TwoWeaklyErdos κ →
      ∀ β : Ordinal.{u}, β < κ.ord → IsErdos κ β := by
  sorry

end OMA.S_mo_425894
