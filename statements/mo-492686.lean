import Mathlib

/-!
# What is known about realizability model of the real analysis?

Source: https://mathoverflow.net/questions/492686
Credit: @yhay81

The question asks about realizability models of classical real analysis with
the axiom of choice, and a comment specifies wanting classical real analysis
including a Vitali set, the Hahn–Banach theorem, and Tychonoff's theorem.

This statement formalizes the classical existence of a Vitali set — a subset
`E : Set ℝ` that is not Lebesgue measurable (in fact, not even
`MeasureTheory.NullMeasurableSet` with respect to Lebesgue measure
`MeasureTheory.volume` on `ℝ`, and hence also not Borel `MeasurableSet`).

Not stated here: realizability models, HOL + AC, the Hahn–Banach theorem, or
Tychonoff's theorem.
-/

namespace OMA.S_mo_492686

open MeasureTheory

theorem main :
    ∃ E : Set ℝ, ¬ NullMeasurableSet E (volume : Measure ℝ) ∧ ¬ MeasurableSet E := by
  sorry

end OMA.S_mo_492686
