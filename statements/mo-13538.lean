import Mathlib

/-!
# Hausdorff measure question

Source: https://mathoverflow.net/questions/13538

Given a compact metrizable topological space `X` and a finite Borel measure `μ` on `X`, when is `μ`
equal to the `s`-dimensional Hausdorff measure `μH[s]` associated to some metric `d` compatible with
the topology of `X`, and can a metric be uniquely recovered from `μ`?

Contrary to the expectation in the post that connectedness, manifold structure, or absolute
continuity with respect to a gauge metric might be needed, the characterization for finite Borel
measures on arbitrary compact metrizable spaces is completely topological and measure-theoretic:

1. For positive dimension `s > 0`, `μ` is the `s`-dimensional Hausdorff measure of some compatible
   metric on `X` if and only if `X` has finite topological dimension (`smallInductiveDimension X < ⊤`)
   and `μ` is atomless (`MeasureTheory.NullSingletonClass μ`).
2. Allowing dimension `s ≥ 0` adds only the `s = 0` counting measure `MeasureTheory.Measure.count`
   (which is finite precisely when `X` is finite).
3. Whenever `X` has at least two points, the realizing metric is never unique: any compatible metric
   `m` whose `s`-dimensional Hausdorff measure (`s ≥ 0`) equals `μ` admits a distinct compatible
   metric `m'` with the same `s`-dimensional Hausdorff measure `μ` (for instance, truncating the
   metric at a small positive threshold preserves small-scale diameters and hence Hausdorff measure).
-/

namespace OMA.S_mo_13538

universe u

/-- A Borel measure `μ` on a topological space `(X, t)` is realized as the `s`-dimensional
Hausdorff measure of a compatible metric `m` (`m.toUniformSpace.toTopologicalSpace = t`). -/
def IsCompatibleHausdorffMeasure {X : Type u} [t : TopologicalSpace X]
    [MeasurableSpace X] [hb : BorelSpace X]
    (s : ℝ) (μ : MeasureTheory.Measure X) : Prop :=
  ∃ (m : MetricSpace X) (hm : m.toUniformSpace.toTopologicalSpace = t),
    @MeasureTheory.Measure.hausdorffMeasure X m.toEMetricSpace _ (hm.symm ▸ hb) s = μ

theorem main :
    (∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
      [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X)
      [MeasureTheory.IsFiniteMeasure μ],
      (∃ s : ℝ, 0 < s ∧ IsCompatibleHausdorffMeasure s μ) ↔
        (smallInductiveDimension X < ⊤ ∧ MeasureTheory.NullSingletonClass μ)) ∧
    (∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
      [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X)
      [MeasureTheory.IsFiniteMeasure μ],
      (∃ s : ℝ, 0 ≤ s ∧ IsCompatibleHausdorffMeasure s μ) ↔
        ((smallInductiveDimension X < ⊤ ∧ MeasureTheory.NullSingletonClass μ) ∨
          μ = MeasureTheory.Measure.count)) ∧
    (∀ (X : Type u) [t : TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
      [Nontrivial X] [MeasurableSpace X] [hb : BorelSpace X]
      (s : ℝ) (μ : MeasureTheory.Measure X) (m : MetricSpace X)
      (hm : m.toUniformSpace.toTopologicalSpace = t),
      0 ≤ s →
      @MeasureTheory.Measure.hausdorffMeasure X m.toEMetricSpace _ (hm.symm ▸ hb) s = μ →
      ∃ (m' : MetricSpace X) (hm' : m'.toUniformSpace.toTopologicalSpace = t),
        (∃ x y : X, @dist X m.toDist x y ≠ @dist X m'.toDist x y) ∧
        @MeasureTheory.Measure.hausdorffMeasure X m'.toEMetricSpace _ (hm'.symm ▸ hb) s = μ) := by
  sorry

end OMA.S_mo_13538
