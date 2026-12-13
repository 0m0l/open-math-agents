import Mathlib

open Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_392912

noncomputable section

instance : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩

instance : MeasurableSpace Real.Angle := inferInstanceAs (MeasurableSpace (AddCircle (2 * Real.pi)))
instance : BorelSpace Real.Angle := inferInstanceAs (BorelSpace (AddCircle (2 * Real.pi)))
instance : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
instance : SecondCountableTopology Real.Angle :=
  inferInstanceAs (SecondCountableTopology (AddCircle (2 * Real.pi)))

abbrev Sample := ℝ × Real.Angle

def uniform : Measure ℝ := volume.restrict (Ioc 0 1)

def phase : Measure Real.Angle := AddCircle.haarAddCircle

instance : Measure.IsAddHaarMeasure phase :=
  inferInstanceAs (Measure.IsAddHaarMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi)))

def probability : Measure Sample := uniform.prod phase

instance : IsProbabilityMeasure uniform :=
  ⟨by simp [uniform, Real.volume_Ioc]⟩

instance : IsProbabilityMeasure phase :=
  inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi)))

instance : IsProbabilityMeasure probability := by
  unfold probability
  infer_instance

/-- Squared pointwise modulus, with the supremum taken over all real parameter pairs. -/
def modulus (f : ℝ → Sample → ℝ) (δ : ℝ) (w : Sample) : ℝ≥0∞ :=
  ⨆ p : {p : ℝ × ℝ // |p.1 - p.2| ≤ δ}, ENNReal.ofReal ((f p.1.1 w - f p.1.2 w) ^ 2)

/-- The covering bound in MathOverflow 392912 does not follow from the stated
hypotheses on the unbounded parameter set. Here `d = 1`, `r = 2`, and `v = 2`.
The common observation law is the probability measure on the unit interval times
the angular circle, and all the random variables even have the same marginal law.
The covering number allows centers anywhere in `L²`. -/
theorem main :
    ∃ (f : ℝ → Sample → ℝ) (F : ℝ → Lp ℝ 2 probability),
      (∀ x, Continuous (f x)) ∧
      (∀ x w, |f x w| ≤ 1) ∧
      (∀ x, Measure.map (f x) probability = Measure.map (f 0) probability) ∧
      (∀ x, (F x : Sample → ℝ) =ᵐ[probability] f x) ∧
      (∀ δ ≥ 0, Measurable (modulus f δ) ∧
        (∫⁻ w, modulus f δ w ∂probability) ≤ ENNReal.ofReal (δ ^ 2)) ∧
      (∀ ε : ℝ≥0, ε ≤ 1 / 4 → Metric.externalCoveringNumber ε (range F) = ⊤) := by
  sorry

end

end OMA.S_mo_392912
