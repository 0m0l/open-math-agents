import Mathlib

/-!
# Kolmogorov–Sinai entropy for partitions of unity

Source: https://mathoverflow.net/questions/375916/the-entropy-of-a-partition-of-unity

We formalize the Kolmogorov–Sinai question with the pointwise-product join proposed in
the post. Let T preserve a probability measure μ. For a finite measurable partition
of unity f, let Hμ(f) be the post's static entropy: each label of mass p contributes
p times the integral of (fᵢ / p) * log (fᵢ / p), with zero contribution when p = 0.
At length k use the partition of unity with weights
x ↦ ∏ (t < k), f_{a(t)}(T^[t] x) indexed by words a of length k.
Then the supremum of the limsup normalized block entropies Hμ(block k) / k over all
finite partitions of unity equals the ordinary Kolmogorov–Sinai entropy of T.

The ordinary entropy uses Shannon entropy of the finite measurable observation words.
Finite observations may have unused labels, which have probability zero and contribute
zero entropy. A limsup is used for both rates.
-/

namespace OMA.S_mo_375916

open MeasureTheory
open scoped BigOperators

/-- A finite family of nonnegative measurable weights summing pointwise to one. -/
def IsPartitionOfUnity {α : Type} [MeasurableSpace α] {ι : Type} [Fintype ι]
    (f : ι → α → ℝ) : Prop :=
  (∀ i, Measurable (f i)) ∧ (∀ i x, 0 ≤ f i x) ∧ (∀ x, ∑ i, f i x = 1)

/-- A finite observation whose fibers are measurable. -/
def IsObservation {α ι : Type} [MeasurableSpace α] (P : α → ι) : Prop :=
  ∀ i, MeasurableSet (P ⁻¹' {i})

noncomputable def mass {α : Type} [MeasurableSpace α] (μ : Measure α)
    (g : α → ℝ) : ℝ :=
  ∫ x, g x ∂μ

/-- Static entropy from the post, with zero weight for an outcome of mass zero. -/
noncomputable def entropy {α : Type} [MeasurableSpace α] {ι : Type} [Fintype ι]
    (μ : Measure α) (f : ι → α → ℝ) : ℝ :=
  ∑ i, mass μ (f i) * ∫ x, (f i x / mass μ (f i)) *
    Real.log (f i x / mass μ (f i)) ∂μ

/-- The pointwise-product join of successive translates, indexed by words. -/
noncomputable def block {α ι : Type} (T : α → α) (f : ι → α → ℝ) (k : ℕ)
    (a : Fin k → ι) (x : α) : ℝ :=
  ∏ t : Fin k, f (a t) ((T^[t.val]) x)

/-- The word seen by a deterministic observation during the first k iterates. -/
def word {α ι : Type} (T : α → α) (P : α → ι) (k : ℕ)
    (x : α) (t : Fin k) : ι :=
  P ((T^[t.val]) x)

/-- Shannon entropy of a finite family of probabilities. -/
noncomputable def shannon {ι : Type} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i, -(p i * Real.log (p i))

/-- Shannon entropy of a finite observation. -/
noncomputable def observationEntropy {α ι : Type} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) (P : α → ι) : ℝ :=
  shannon (fun i ↦ μ.real (P ⁻¹' {i}))

noncomputable def noisyRate {α : Type} [MeasurableSpace α] {n : ℕ}
    (μ : Measure α) (T : α → α) (f : Fin n → α → ℝ) : EReal :=
  Filter.limsup (fun k : ℕ ↦ ((entropy μ (block T f (k + 1)) / (k + 1) : ℝ) : EReal))
    Filter.atTop

noncomputable def ordinaryRate {α : Type} [MeasurableSpace α] {n : ℕ}
    (μ : Measure α) (T : α → α) (P : α → Fin n) : EReal :=
  Filter.limsup (fun k : ℕ ↦
    ((observationEntropy μ (word T P (k + 1)) / (k + 1) : ℝ) : EReal)) Filter.atTop

noncomputable def noisyKS {α : Type} [MeasurableSpace α] (μ : Measure α)
    (T : α → α) : EReal :=
  ⨆ (n : ℕ) (f : Fin n → α → ℝ) (_ : IsPartitionOfUnity f), noisyRate μ T f

noncomputable def ordinaryKS {α : Type} [MeasurableSpace α] (μ : Measure α)
    (T : α → α) : EReal :=
  ⨆ (n : ℕ) (P : α → Fin n) (_ : IsObservation P), ordinaryRate μ T P

theorem main :
    ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (T : α → α), MeasurePreserving T μ μ → noisyKS μ T = ordinaryKS μ T := by
  sorry

end OMA.S_mo_375916
