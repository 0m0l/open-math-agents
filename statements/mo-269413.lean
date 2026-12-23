import Mathlib

/-!
# Classification of separable Hilbert manifolds

This formalizes the warm-up and the Hilbert-space manifold question. The model
is the real Lebesgue space L² on ℝ, with functions identified almost everywhere.
The pseudo-interior of the Hilbert cube is the countable product of open unit
intervals with the product topology.

The manifolds are Polish spaces with Mathlib charts into open subsets of the
Hilbert model. The classification identifies their homeomorphism types with
their homotopy types. The statement allows disconnected manifolds and uses
topological charts and continuous homotopies.

Sources [MathOverflow 269413](https://mathoverflow.net/questions/269413) and
[Henderson and Schori](https://doi.org/10.1090/S0002-9904-1970-12392-8).
-/

namespace OMA.S_mo_269413

open MeasureTheory

universe u v

noncomputable abbrev HilbertModel := Lp ℝ 2 (volume : Measure ℝ)

theorem main :
    Nonempty (HilbertModel ≃ₜ (ℕ → ↥(Set.Ioo (0 : ℝ) 1))) ∧
      ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
        [PolishSpace X] [PolishSpace Y] [ChartedSpace HilbertModel X]
        [ChartedSpace HilbertModel Y],
        Nonempty (X ≃ₜ Y) ↔ Nonempty (ContinuousMap.HomotopyEquiv X Y) := by
  sorry

end OMA.S_mo_269413
