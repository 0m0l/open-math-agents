import Mathlib

/-!
# Coloring Cartesian Products with Constraints
Source: https://mathoverflow.net/questions/16979

The proposed half-coverage condition for lax colorability is insufficient even for downward-closed
families. The counterexample has three rows, two columns, and makes just the sets of size at most one
tolerable. This also answers the final request for a sufficient condition by proving that a cover
by two tolerable sets on each side guarantees a lax coloring, with overlap allowed in these covers.

Finite subsets represent tolerable sets and the two color classes. The row and column fibers test
the first and second colors, respectively. Half-coverage uses twice the intersection cardinality.
The statement leaves the classification of all colorable families and the multicolor extension open.
The post proposes the necessary condition. Neither this counterexample nor the two-cover
construction is stated on the page. A comment there notes the necessary condition α + β ≥ 1 when
all tolerable sets have at most α|X| and β|Y| elements, and that condition already rules out this
example (α = 1/3, β = 1/2). The sufficient two-cover condition is one simple choice among many
possible answers to the open-ended last request.
-/

namespace OMA.S_mo_16979

def LaxColorable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (TX : Finset (Finset X)) (TY : Finset (Finset Y)) : Prop :=
  ∃ A B : Finset (X × Y),
    A ∪ B = Finset.univ ∧
    (∀ x : X, (Finset.univ.filter fun y : Y => (x, y) ∈ A) ∈ TY) ∧
    (∀ y : Y, (Finset.univ.filter fun x : X => (x, y) ∈ B) ∈ TX)

def HalfCoverage {X : Type} [DecidableEq X] (T : Finset (Finset X)) : Prop :=
  ∀ s : Finset X, ∃ t ∈ T, s.card ≤ 2 * (s ∩ t).card

def DownwardClosed {X : Type} (T : Finset (Finset X)) : Prop :=
  ∀ ⦃s t : Finset X⦄, s ⊆ t → t ∈ T → s ∈ T

def TwoCover {X : Type} [Fintype X] [DecidableEq X] (T : Finset (Finset X)) : Prop :=
  ∃ s ∈ T, ∃ t ∈ T, s ∪ t = Finset.univ

theorem main :
    (∃ (TX : Finset (Finset (Fin 3))) (TY : Finset (Finset (Fin 2))),
      DownwardClosed TX ∧ DownwardClosed TY ∧
      (HalfCoverage TX ∨ HalfCoverage TY) ∧ ¬ LaxColorable TX TY) ∧
    (∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (TX : Finset (Finset X)) (TY : Finset (Finset Y)),
      TwoCover TX → TwoCover TY → LaxColorable TX TY) := by
  sorry

end OMA.S_mo_16979
