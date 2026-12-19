import Mathlib

/-!
For https://mathoverflow.net/questions/262941, does product rectifiability with
every Borel rectifiable partner force exact countable rectifiability? The main
statement is the proposed converse with the fixed dimensions quantified.
A chart is a Lipschitz map on a bounded subset of coordinate space. Countable
rectifiability requires exact coverage; the measure version allows an exceptional
Hausdorff-null set and requires finite measure. Coordinate and product spaces use
the supremum metric, bi-Lipschitz equivalent to the Euclidean metric and giving
the same null sets, finiteness and Lipschitz charts. The counterexample has
k = l = 2 in two three-dimensional ambient spaces: a residual G-delta set
that is two-dimensionally null and whose products are four-dimensionally
null. It is not countably 2-rectifiable, since such sets are meagre in
three-space. This answers the question negatively for that one choice of
dimensions only. When k = m the converse holds trivially, because every
subset of m-space is countably m-rectifiable. Other dimension choices with
k < m are not treated here.
There was no posted answer on MathOverflow at the time of formalization.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_262941

open Set MeasureTheory
open scoped ENNReal NNReal MeasureTheory

abbrev Coord (d : ℕ) := Fin d → ℝ

def CountablyRect {X : Type} [MetricSpace X] (k : ℕ) (E : Set X) : Prop :=
  ∃ (s : ℕ → Set (Coord k)) (f : ℕ → Coord k → X) (c : ℕ → ℝ≥0),
    (∀ j, Bornology.IsBounded (s j) ∧ LipschitzOnWith (c j) (f j) (s j)) ∧
    E = ⋃ j, f j '' s j

def MeasureRect {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (k : ℕ) (E : Set X) : Prop :=
  μH[(k : ℝ)] E < ∞ ∧ ∃ K, CountablyRect k K ∧ μH[(k : ℝ)] (E \ K) = 0

theorem main : ∀ (k m l n : ℕ), 1 ≤ k → k ≤ m → 1 ≤ l → l ≤ n →
    ∀ E : Set (Coord m), MeasurableSet E → MeasureRect k E →
      (∀ F : Set (Coord n), MeasurableSet F → MeasureRect l F →
        MeasureRect (k+l) (E ×ˢ F)) → CountablyRect k E := by sorry

end OMA.S_mo_262941
