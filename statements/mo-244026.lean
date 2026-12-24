import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Order.WellFounded
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Contrapose
import Mathlib.SetTheory.ZFC.Cardinal
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Tactic.SplitIfs

/-!
# Compactness beyond extendibility
Source: https://mathoverflow.net/questions/244026/compactness-beyond-extendibility
Credit: @Cameron-Lyons

No large cardinal suffices for any larger order in full cumulative
type theory with arbitrary typed constants. In fact there is a
counterexample using just one constant. The problem does not specify
a transfinite type convention, so we make it explicit. Order α admits
types β < α, starting with type 0 for individuals. A predicate can
apply to terms of any strictly lower type. Successor stages retain old
objects and add every subset of the preceding stage. Limit stages
are unions. We code individuals and collections with distinct tags.

Here are two regular-cardinal theories, given by their complete truth conditions.
It suffices to formalize the fragments containing the counterexamples.

* Typed uses just the sentences ∀ x^i, C(x), i < κ, with C of type κ.
  These are available in every order α > κ, even with finitary syntax.
* Ordinary uses only individual constants. It uses full binary relation
  quantification over the limit sort, available at order κ+2. For each
  i < κ, the sentence asserts that the constants up through i are
  pairwise distinct and that every function from the limit sort to the
  individual domain has a fibre admitting an injection from the whole
  limit sort. This last clause is a single sentence independent of i.
  The initial distinctness conjunction has length less than κ.

The second counterexample thus does not depend on allowing nonlogical
symbols of high type. We also compute exactly what the partition
sentence expresses. Shrink simply presents the elements of a ZFC set as
a small type. The order arguments in the constructors check that the
respective types of the sentences are available.

At a singular cardinal we include the separate first-order obstruction.
SingSat keeps the fixed iterated disjunction of c = d(j) over i in t
and j ≤ i, along with c ≠ d(j) for j in s. Keeping the disjunction
even for the small fragments strengthens local satisfiability.
-/

namespace OMA.S_mo_244026

open Set Function Cardinal Order
open scoped Classical Cardinal ZFSet

noncomputable section

abbrev Z := ZFSet.{0}
abbrev O := Ordinal.{0}
abbrev Index (κ : Cardinal.{0}) := κ.ord.ToType

def pos {κ : Cardinal.{0}} (i : Index κ) : O := (Ordinal.ToType.mk.symm i).val

def atomTag : Z := ∅
def setTag : Z := {∅}

def level (D : Z) (o : O) : Z :=
  ZFSet.prod {atomTag} D ∪
    ⋃ i : Set.Iio o, ZFSet.prod {setTag} (ZFSet.powerset (level D i.val))
termination_by o
decreasing_by exact i.property

def applies (p x : Z) : Prop := ∃ S : Z, p = ZFSet.pair setTag S ∧ x ∈ S

def partitionSentence (κ : Cardinal.{0}) (D : Z) :=
  ∀ f : Shrink (level D κ.ord) → Shrink D,
    ∃ d : Shrink D, ∃ g : Shrink (level D κ.ord) → Shrink (level D κ.ord),
      Injective g ∧ ∀ z, f (g z) = d

inductive Theory (κ : Cardinal.{0}) (α : O)
  | typed (h : κ.ord < α)
  | ordinary (h : succ κ.ord < α)

variable {κ : Cardinal.{0}} {α : O}

def Sat (theory : Theory κ α) (s : Set (Index κ)) : Prop :=
  match theory with
  | .typed _ => ∃ D : Z, D ≠ ∅ ∧ ∃ p ∈ level D κ.ord,
      ∀ i ∈ s, ∀ x ∈ level D (pos i), applies p x
  | .ordinary _ => ∃ (D : Z) (c : Index κ → Shrink D), D ≠ ∅ ∧
      ∀ i ∈ s, InjOn c (Iic i) ∧ partitionSentence κ D

def Fails (theory : Theory κ α) :=
  (∀ s : Set (Index κ), #s < κ → Sat theory s) ∧ ¬ Sat theory univ

def SingSat (t s : Set (Index κ)) :=
  ∃ (X : Type) (c : X) (d : Index κ → X),
    (∃ i ∈ t, ∃ j ≤ i, c = d j) ∧ ∀ j ∈ s, c ≠ d j

def SingFails (κ : Cardinal.{0}) :=
  ∃ t : Set (Index κ), #t < κ ∧ (∀ i ∈ t, #(Iic i) < κ) ∧
    (∀ s : Set (Index κ), #s < κ → SingSat t s) ∧ ¬ SingSat t univ

theorem main : ∀ (κ : Cardinal.{0}),
    (κ.IsRegular →
      (∀ α : O, ∀ h : κ.ord < α, Fails (Theory.typed h)) ∧
      (∀ α : O, ∀ h : succ κ.ord < α, Fails (Theory.ordinary h)) ∧
      ∀ D : Z, partitionSentence κ D ↔ D.card < κ) ∧
    (κ.IsSingular → SingFails κ) := by
  sorry

end

end OMA.S_mo_244026
