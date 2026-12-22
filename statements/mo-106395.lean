import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Data.List.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Countable
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.WellFounded
import Mathlib.Order.Extension.Well
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.SplitIfs

/-!
# Empty ground traces present a whole collapse algebra
Source: https://mathoverflow.net/questions/106395/infinity-borel-sets-in-zfc
Credit: @Cameron-Lyons

An application answering both of Trevor Wilson's questions. Reals are
binary relations on the naturals. A Code I is a well-founded infinity-Borel
expression using coordinate cylinders, complement and intersections of
finite, countable and I-indexed families. When I is countably infinite
these are exactly ordinary Borel operations.

Force with finite sequences from an uncountable well-order A, ordered by
end-extension. The real read from the generic enumeration g is the relation
g(i) < g(j). Define its forcing semantics directly by recursion on the code.
An event of the Boolean completion is a regular open predicate on conditions,
meaning it holds at p iff it is dense below p.

Every such event is read by a ground code of width at most |A| which is
false on EVERY ground real. Moreover if |A| is at least 2^|I| for infinite I,
some event has no I-width reading whatsoever, even allowing any ground trace.
This includes the separation from ordinary Borel codes by taking I = ℕ.
-/

namespace OMA.S_mo_106395

open Set Function Cardinal
open scoped Classical

noncomputable section

inductive Code (I : Type) where
  | empty
  | edge (i j : ℕ)
  | neg (c : Code I)
  | both (c d : Code I)
  | seq (f : ℕ → Code I)
  | cap (f : I → Code I)

variable {I A : Type}

def holds (x : ℕ → ℕ → Prop) : Code I → Prop
  | .empty => False
  | .edge i j => x i j
  | .neg c => ¬ holds x c
  | .both c d => holds x c ∧ holds x d
  | .seq f => ∀ n, holds x (f n)
  | .cap f => ∀ i, holds x (f i)

def forces [LinearOrder A] : Code I → List A → Prop
  | .empty, _ => False
  | .edge i j, p => ∃ a b, p[i]? = some a ∧ p[j]? = some b ∧ a < b
  | .neg c, p => ∀ q : List A, p <+: q → ¬ forces c q
  | .both c d, p => forces c p ∧ forces d p
  | .seq f, p => ∀ n, forces (f n) p
  | .cap f, p => ∀ i, forces (f i) p

def regular (E : List A → Prop) :=
  ∀ p, E p ↔ ∀ q : List A, p <+: q → ∃ r : List A, q <+: r ∧ E r

def reads [LinearOrder A] (c : Code I) (E : List A → Prop) :=
  ∀ p, forces c p ↔ E p

theorem main :
    ∀ (A : Type) [LinearOrder A] [WellFoundedLT A] [Uncountable A],
      (∀ E : List A → Prop, regular E → ∃ c : Code (A × List A),
        (∀ x, ¬ holds x c) ∧ reads c E) ∧
      (∀ (I : Type) [Infinite I], 2 ^ #I ≤ #A →
        ∃ E : List A → Prop, regular E ∧ ∀ c : Code I, ¬ reads c E) := by
  sorry

end

end OMA.S_mo_106395
