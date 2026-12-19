import Mathlib

/- Source: https://mathoverflow.net/questions/252932
   Every compact connected smooth submanifold without boundary has a
   single smooth chart of full induced volume. Use n-dimensional
   Hausdorff measure in the ambient Euclidean space. The chart may
   be taken with a connected image in the model space. -/

namespace OMA.S_mo_252932

open scoped Manifold ContDiff
open MeasureTheory

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main :
    ∀ (n m : ℕ) (M : Set (E m)) [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M],
      Manifold.IsImmersion 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ (Subtype.val : M → E m) →
      ∃ e : OpenPartialHomeomorph M (E n),
        IsConnected e.target ∧
        ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ e e.source ∧
        ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ e.symm e.target ∧
        Measure.hausdorffMeasure (n : ℝ) ((Subtype.val : M → E m) '' e.sourceᶜ) = 0 := by
  sorry

end OMA.S_mo_252932
