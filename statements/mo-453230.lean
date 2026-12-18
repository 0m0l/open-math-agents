import Mathlib

/-!
# Which is the smallest $\sigma$-algebra that contains all analytic sets?

Source: https://mathoverflow.net/questions/453230 (Joris Wk, 22 August 2023)
Credit: @sobrien032

Let $X$ be a polish space. Is the smallest $\sigma$-Algebra containing all analytic sets of $X$
(i.e. all subsets $A \subset X$ which are the continuous image of a polish space) the
$\sigma$-algebra of the universally measurable sets (intersection of all completions w.r.t. a
finite measure)?

`main` states the proposed equality for every Polish space.

Conventions:
* `PolishSpace` uses the given topology. `AnalyticSet` includes the empty set and is equivalent
  to being a continuous image of a Polish space by
  `analyticSet_iff_exists_polishSpace_range`.
* `MeasurableSpace.generateFrom` is the smallest sigma-algebra containing those analytic sets.
* The measures are all finite nonnegative measures on the Borel sigma-algebra of the given
  topology, the standard meaning of universally measurable on a Polish space.
  `NullMeasurableSet s μ` means that `s` is measurable in the completion for `μ`.
  Requiring this for each finite Borel measure gives the intersection of the completions.
* The entire mathematical question is stated.
-/

namespace OMA.S_mo_453230

open MeasureTheory

/-- The intersection of the completions of the Borel sigma-algebra by all finite Borel measures. -/
abbrev universalCompletion (X : Type*) [TopologicalSpace X] : MeasurableSpace X :=
  letI : MeasurableSpace X := borel X
  { MeasurableSet' := fun s => ∀ μ : Measure X, IsFiniteMeasure μ → NullMeasurableSet s μ
    measurableSet_empty := fun _ _ => nullMeasurableSet_empty
    measurableSet_compl := fun _ h μ hμ => (h μ hμ).compl
    measurableSet_iUnion := fun _ h μ hμ => NullMeasurableSet.iUnion fun n => h n μ hμ }

theorem main : ∀ (X : Type*) [TopologicalSpace X] [PolishSpace X],
    MeasurableSpace.generateFrom {s : Set X | AnalyticSet s} = universalCompletion X := by
  sorry

end OMA.S_mo_453230
