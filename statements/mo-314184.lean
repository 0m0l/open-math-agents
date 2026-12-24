import Mathlib

/-!
# Conditional variance normalization for a martingale central limit theorem

Source: https://mathoverflow.net/questions/314184

The question starts from a central limit theorem with unconditional variance.
If the sum of the conditional variances divided by that unconditional variance
converges in probability to one, taking the square root of the sum gives the
same limit. This condition concerns the full sum of predictable variances.

The displayed alternative instead adds the square roots. For an increasing
number of two-observation slices, take one observation from each stream per
slice, with a fair random order. Thus each position is assigned to either
stream with conditional probability one half, and both means always exist.
The order has no effect on the statistic or on its conditional variance, so
the sample space records only the pair of draws from each slice. Both streams
have independent centered Gaussian observations of variance one half, and
their slice differences have variance one. With `n + 1` slices, the weight
of each slice is `1 / (n + 1)`. The unconditional and predictable-variance
normalizations have the standard normal limit, and the displayed
normalization has the point mass at zero as its limit.
-/

namespace OMA.S_mo_314184

open Filter MeasureTheory ProbabilityTheory
open scoped Topology MeasureTheory ProbabilityTheory NNReal

noncomputable section

def total {Ω : Type*} (k : ℕ → ℕ) (E : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (k n), E n i ω

def conditionalVariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : ℕ → ℕ → MeasurableSpace Ω) (E : ℕ → ℕ → Ω → ℝ) (n i : ℕ) : Ω → ℝ :=
  μ[(fun ω => E n i ω ^ 2) | F n i]

def quadraticVariation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : ℕ → ℕ → MeasurableSpace Ω) (k : ℕ → ℕ) (E : ℕ → ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (k n), conditionalVariance μ F E n i ω

def sumOfStandardDeviations {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : ℕ → ℕ → MeasurableSpace Ω) (k : ℕ → ℕ) (E : ℕ → ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (k n), Real.sqrt (conditionalVariance μ F E n i ω)

abbrev PairedSample := ℕ → ℝ × ℝ

def streamLaw : Measure ℝ := gaussianReal 0 (1 / 2)

instance : IsProbabilityMeasure streamLaw := by
  unfold streamLaw
  infer_instance

def pairedLaw : Measure PairedSample :=
  Measure.infinitePi (fun _ : ℕ => streamLaw.prod streamLaw)

instance : IsProbabilityMeasure pairedLaw := by
  unfold pairedLaw
  infer_instance

abbrev pairedPast (_n i : ℕ) : MeasurableSpace PairedSample :=
  MeasurableSpace.comap (fun ω (j : Finset.range i) => ω j) inferInstance

def pairedError (n i : ℕ) (ω : PairedSample) : ℝ :=
  ((ω i).1 - (ω i).2) / (n + 1 : ℕ)

def numberOfPairs (n : ℕ) : ℕ := n + 1

abbrev NormalLimit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) : Prop :=
  TendstoInDistribution X atTop (fun x : ℝ => x) (fun _ => μ) (gaussianReal 0 1)

theorem main :
    (∀ (Ω : Type*) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (k : ℕ → ℕ) (E : ℕ → ℕ → Ω → ℝ) (F : ℕ → ℕ → MeasurableSpace Ω),
      (∀ n i, F n i ≤ m) →
      (∀ n, 0 < Var[total k E n; μ]) →
      NormalLimit μ (fun n ω => total k E n ω / Real.sqrt (Var[total k E n; μ])) →
      TendstoInMeasure μ (fun n ω => quadraticVariation μ F k E n ω / Var[total k E n; μ])
        atTop (fun _ => (1 : ℝ)) →
      NormalLimit μ (fun n ω => total k E n ω / Real.sqrt (quadraticVariation μ F k E n ω))) ∧
    ((∀ n i, pairedLaw[pairedError n i | pairedPast n i] =ᵐ[pairedLaw] 0) ∧
     NormalLimit pairedLaw (fun n ω => total numberOfPairs pairedError n ω /
        Real.sqrt (Var[total numberOfPairs pairedError n; pairedLaw])) ∧
     NormalLimit pairedLaw (fun n ω => total numberOfPairs pairedError n ω /
        Real.sqrt (quadraticVariation pairedLaw pairedPast numberOfPairs pairedError n ω)) ∧
     TendstoInDistribution
       (fun n ω => total numberOfPairs pairedError n ω /
         sumOfStandardDeviations pairedLaw pairedPast numberOfPairs pairedError n ω)
       atTop (fun _ : ℝ => (0 : ℝ)) (fun _ => pairedLaw) (gaussianReal 0 1) ∧
     ¬ NormalLimit pairedLaw (fun n ω => total numberOfPairs pairedError n ω /
         sumOfStandardDeviations pairedLaw pairedPast numberOfPairs pairedError n ω)) := by
  sorry

end

end OMA.S_mo_314184
