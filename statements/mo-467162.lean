import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Connected.PathConnected

/-!
The question asks whether a compact connected subset of the Euclidean plane
must be arcwise connected if its boundary has finite one-dimensional Hausdorff measure.

Source: https://mathoverflow.net/questions/467162
Credit: @maxkrut

The question uses the topological boundary in the ambient plane. An arc is
represented by an injective path between distinct endpoints, with image in the set.
The cited discussion includes Alexandre Eremenko's mathematical argument.
-/

namespace OMA.S_mo_467162

theorem main :
    ∀ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact K → IsConnected K →
      MeasureTheory.Measure.hausdorffMeasure 1 (frontier K) < ⊤ →
      ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
        ∃ p : Path x y, Function.Injective p ∧ Set.range p ⊆ K := by
  sorry

end OMA.S_mo_467162
