import Mathlib

/-!
# MathOverflow 385568
Source: https://mathoverflow.net/questions/385568
Credit: @agi2029

The question asks how "chaos" in the sense of nonzero Kolmogorov–Sinai entropy fits with the
claim that chaotic regions are always mixing. The precise point formalized here: positive
entropy does not imply mixing, even for flows and even on any invariant region.

`main` gives a measure-preserving flow (a one-parameter group `T t`, `t` real, on a probability
space) such that
1. the time-one map has a two-cell measurable partition whose entropy rate
   `lim (1/n) H(P ∨ T⁻¹P ∨ ... ∨ T⁻⁽ⁿ⁻¹⁾P)` is `log 2 > 0`, so its Kolmogorov–Sinai entropy is
   at least `log 2`;
2. the flow is not mixing for any flow-invariant probability measure;
3. in particular, for every invariant set of positive measure, the normalized restriction of
   the measure is not mixing.
Not formalized: topological continuity of the flow (the example in the proof, the suspension
of the fair-coin shift, is continuous on its compact suspension space, a quotient of the
space used in the proof), and any Hamiltonian or smooth realization.
-/

namespace OMA.S_mo_385568
open MeasureTheory Filter Topology

/-- `T` is a measure-preserving flow for `μ`. -/
def IsMPFlow {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : ℝ → X → X) : Prop :=
  T 0 = id ∧ (∀ s t, T (s + t) = T s ∘ T t) ∧ ∀ t, MeasurePreserving (T t) μ μ

/-- Shannon entropy of the join `P ∨ S⁻¹P ∨ ... ∨ S⁻⁽ⁿ⁻¹⁾P`, where `P` is the finite partition
of `X` into the cells `p ⁻¹' {a}`. -/
noncomputable def joinEntropy {X α : Type*} [MeasurableSpace X] [Fintype α] (μ : Measure X)
    (S : X → X) (p : X → α) (n : ℕ) : ℝ :=
  ∑ w : Fin n → α, Real.negMulLog (μ.real {x | ∀ i : Fin n, p (S^[(i : ℕ)] x) = w i})

/-- The flow `T` is mixing for the measure `ν`. -/
def IsMixing {X : Type*} [MeasurableSpace X] (ν : Measure X) (T : ℝ → X → X) : Prop :=
  ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
    Tendsto (fun t => ν.real (A ∩ T t ⁻¹' B)) atTop (𝓝 (ν.real A * ν.real B))

theorem main : ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : ℝ → X → X),
    IsProbabilityMeasure μ ∧ IsMPFlow μ T ∧
    (∃ p : X → Bool, Measurable p ∧
      Tendsto (fun n : ℕ => joinEntropy μ (T 1) p n / n) atTop (𝓝 (Real.log 2))) ∧
    (∀ ν : Measure X, IsProbabilityMeasure ν → (∀ t, MeasurePreserving (T t) ν ν) →
      ¬ IsMixing ν T) ∧
    (∀ S : Set X, MeasurableSet S → (∀ t, T t ⁻¹' S = S) → μ S ≠ 0 →
      ¬ IsMixing ((μ S)⁻¹ • μ.restrict S) T) := by
  sorry

end OMA.S_mo_385568
