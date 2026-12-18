import Mathlib

/-!
Source: https://mathoverflow.net/questions/422901
Credit: @kent234535

Scope: the exact second-order theory written in the post under full semantics.
Every well-order can be represented by the initial segment below its order
type. Unary predicates are all subsets and the binary-relation test for
equinumerosity is exactly existence of a bijection of the two subtypes.
In particular the formula `lim` uses strict upper bounds. No condition of
being a limit ordinal or an infinite cardinal is added to `RegularPoint`.
-/

open Ordinal

namespace OMA.S_mo_422901

def Equicardinal {A : Type*} (X Y : Set A) : Prop := Nonempty (X ≃ Y)

def CofinalIn {A : Type*} [LinearOrder A] (Y X : Set A) : Prop :=
  Y ⊆ X ∧ ∀ x ∈ X, ∃ y ∈ Y, x ≤ y

def RegularSet {A : Type*} [LinearOrder A] (X : Set A) : Prop :=
  ∀ Y, CofinalIn Y X → Equicardinal X Y

def IsLimit {A : Type*} [LinearOrder A] (l : A) (X : Set A) : Prop :=
  ∀ m, (∀ x ∈ X, x < m) ↔ l ≤ m

def RegularPoint {A : Type*} [LinearOrder A] (x : A) : Prop :=
  ∃ Y : Set A, RegularSet Y ∧ IsLimit x Y

def ICC {A : Type*} [LinearOrder A] (X : Set A) : Prop :=
  (∃ a ∈ X, ∃ b ∈ X, a ≠ b) ∧ RegularSet X ∧ ∀ x ∈ X, RegularPoint x

def Accessibility (A : Type*) [LinearOrder A] : Prop :=
  ∀ X : Set A, (∃ l, IsLimit l X) ↔ ¬ ∃ Y, ICC Y ∧ Equicardinal X Y

theorem main :
    ∀ o : Ordinal, Accessibility (Set.Iio o) ↔ o = ω := by
  sorry

end OMA.S_mo_422901
