import Mathlib

/-!
# Mixed distributive laws for nonempty lists
Source: https://mathoverflow.net/questions/455373

This answers both existence questions. The nonempty list comonad distributes
over the nonempty list monad, and it does not distribute over the nonempty
set monad. A nonempty list is represented by its head and remaining list.
A nonempty set is a set equipped with a proof of nonemptiness. The two law
predicates are naturality and the four mixed distributive law axioms on
sets and functions, with list flattening or set union for multiplication
and nonempty suffixes for list comultiplication.
The post shows that certain candidates fail but has no answers to the two
existence questions.
-/

namespace OMA.S_mo_455373

abbrev L (α : Type) := α × List α
abbrev P (α : Type) := {s : Set α // s.Nonempty}

/-- Map a function over a nonempty list. -/
def lMap {α β : Type} (f : α → β) (x : L α) : L β := (f x.1, x.2.map f)

/-- The nonempty singleton list. -/
def lPure {α : Type} (x : α) : L α := (x, [])

/-- Convert a nonempty list to an ordinary list. -/
def toList {α : Type} (x : L α) : List α := x.1 :: x.2

/-- Concatenate the lists in a nonempty list of nonempty lists. -/
def lJoin {α : Type} (x : L (L α)) : L α :=
  (x.1.1, x.1.2 ++ x.2.flatMap toList)

/-- The nonempty suffixes of an ordinary list, including itself if nonempty. -/
def suffixes {α : Type} : List α → List (L α)
  | [] => []
  | a :: t => (a, t) :: suffixes t

/-- The suffix at the head followed by all proper nonempty suffixes. -/
def lDup {α : Type} (x : L α) : L (L α) := (x, suffixes x.2)

/-- Map a function over a nonempty set by taking its image. -/
def pMap {α β : Type} (f : α → β) (s : P α) : P β := ⟨f '' s.1, s.2.image f⟩

/-- The nonempty singleton set. -/
def pPure {α : Type} (x : α) : P α := ⟨{x}, Set.singleton_nonempty x⟩

/-- Union of a nonempty set of nonempty sets. -/
def pJoin {α : Type} (s : P (P α)) : P α :=
  ⟨{x | ∃ t ∈ s.1, x ∈ t.1}, by
    obtain ⟨t, ht⟩ := s.2
    obtain ⟨x, hx⟩ := t.2
    exact ⟨x, t, ht, hx⟩⟩

/-- Naturality and the mixed distributive law axioms for the two list functors. -/
def ListLaw (ξ : ∀ {α : Type}, L (L α) → L (L α)) : Prop :=
  (∀ {α β : Type} (f : α → β) (x : L (L α)),
    lMap (lMap f) (ξ x) = ξ (lMap (lMap f) x)) ∧
  (∀ {α : Type} (x : L α), ξ (lMap lPure x) = lPure x) ∧
  (∀ {α : Type} (x : L (L α)), lMap Prod.fst (ξ x) = x.1) ∧
  (∀ {α : Type} (x : L (L (L α))), ξ (lMap lJoin x) = lJoin (lMap ξ (ξ x))) ∧
  (∀ {α : Type} (x : L (L α)), lMap lDup (ξ x) = ξ (lMap ξ (lDup x)))

/-- Naturality and the mixed distributive law axioms for lists over sets. -/
def SetLaw (ξ : ∀ {α : Type}, L (P α) → P (L α)) : Prop :=
  (∀ {α β : Type} (f : α → β) (x : L (P α)),
    pMap (lMap f) (ξ x) = ξ (lMap (pMap f) x)) ∧
  (∀ {α : Type} (x : L α), ξ (lMap pPure x) = pPure x) ∧
  (∀ {α : Type} (x : L (P α)), pMap Prod.fst (ξ x) = x.1) ∧
  (∀ {α : Type} (x : L (P (P α))), ξ (lMap pJoin x) = pJoin (pMap ξ (ξ x))) ∧
  (∀ {α : Type} (x : L (P α)), pMap lDup (ξ x) = ξ (lMap ξ (lDup x)))

theorem main :
    (∃ ξ : (∀ {α : Type}, L (L α) → L (L α)), ListLaw ξ) ∧
    ¬ (∃ ξ : (∀ {α : Type}, L (P α) → P (L α)), SetLaw ξ) := by
  sorry

end OMA.S_mo_455373
