import Mathlib

/-!
# Example shows that entropy is not upper semi continuous

Source: https://mathoverflow.net/questions/337132 (Adam, 28 July 2019).
Credit: @Andyi955

For a continuous expansive map `T : X → X` of a compact metric space `X`, it is a classical
theorem (e.g. Walters, An Introduction to Ergodic Theory, Theorem 8.2) that the
Kolmogorov-Sinai entropy map `μ ↦ h_μ(T)` is upper semicontinuous on the space of
`T`-invariant Borel probability measures equipped with the weak topology.

The question asks whether one can give an example satisfying the same hypotheses except
that `X` is not compact, for which the entropy map `μ ↦ h_μ(T)` is not upper semicontinuous.

Here we formalize this as the existence of a non-compact complete separable metric space `X`
(equipped with its Borel σ-algebra) and an expansive homeomorphism `T : X ≃ₜ X` such that
`μ ↦ ksEntropy T μ` is not upper semicontinuous on the set of `T`-invariant Borel probability
measures in `ProbabilityMeasure X` (which carries the weak topology of probability measures).
-/

namespace OMA.S_mo_337132

/-- A homeomorphism `T : X ≃ₜ X` of a metric space is expansive if there exists `δ > 0`
such that any two points whose orbits stay within distance `δ` for all integer times
must coincide. -/
def IsExpansive {X : Type*} [MetricSpace X] (T : X ≃ₜ X) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, (∀ n : ℤ, dist ((T ^ n) x) ((T ^ n) y) ≤ δ) → x = y

/-- The static (Shannon) entropy `H_μ(P) = ∑ a, -μ(P⁻¹{a}) log μ(P⁻¹{a})` of a finite
partition represented by a map `P : X → α` into a finite type `α`. -/
noncomputable def partitionEntropy {X α : Type*} [MeasurableSpace X] [Fintype α]
    (μ : MeasureTheory.Measure X) (P : X → α) : ℝ :=
  ∑ a : α, Real.negMulLog (μ.real (P ⁻¹' {a}))

/-- The `n`-step dynamical join `⋁_{j=0}^{n-1} T^{-j} P` of a partition `P : X → α`,
represented by the itinerary map `x ↦ (j ↦ P (T^[j] x))`. -/
def joinPartition {X α : Type*} (T : X → X) (P : X → α) (n : ℕ) : X → (Fin n → α) :=
  fun x j => P (T^[j.val] x)

/-- The dynamical entropy rate `h_μ(T, P)` of a finite measurable partition `P : X → Fin m`,
defined in `ℝ≥0∞` as `limsup_{n → ∞} (1/n) H_μ(⋁_{j=0}^{n-1} T^{-j} P)`.
For any `T`-invariant probability measure `μ`, subadditivity implies this equals
`lim_{n → ∞} (1/n) H_μ(⋁_{j=0}^{n-1} T^{-j} P)`. -/
noncomputable def partitionEntropyRate {X : Type*} [MeasurableSpace X]
    (T : X → X) (μ : MeasureTheory.Measure X) {m : ℕ} (P : X → Fin m) : ENNReal :=
  Filter.limsup
    (fun n : ℕ => ENNReal.ofReal (partitionEntropy μ (joinPartition T P n) / (n : ℝ)))
    Filter.atTop

/-- The Kolmogorov-Sinai (measure-theoretic) entropy `h_μ(T)` of `T` with respect to `μ`,
defined as the supremum of `h_μ(T, P)` over all finite measurable partitions `P : X → Fin m`. -/
noncomputable def ksEntropy {X : Type*} [MeasurableSpace X]
    (T : X → X) (μ : MeasureTheory.Measure X) : ENNReal :=
  ⨆ (m : ℕ) (P : X → Fin m) (_ : Measurable P), partitionEntropyRate T μ P

/-- There exists a non-compact complete separable metric space `X` (with its Borel σ-algebra)
and an expansive homeomorphism `T : X ≃ₜ X` such that the Kolmogorov-Sinai entropy map
`μ ↦ h_μ(T)` is not upper semicontinuous on the space of `T`-invariant Borel probability
measures equipped with the weak topology. -/
theorem main :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (_ : TopologicalSpace.SeparableSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (T : X ≃ₜ X),
      ¬ CompactSpace X ∧
      IsExpansive T ∧
      ¬ UpperSemicontinuousOn
        (fun μ : MeasureTheory.ProbabilityMeasure X => ksEntropy T (μ : MeasureTheory.Measure X))
        {μ : MeasureTheory.ProbabilityMeasure X |
          MeasureTheory.MeasurePreserving T (μ : MeasureTheory.Measure X)
            (μ : MeasureTheory.Measure X)} := by
  sorry

end OMA.S_mo_337132
