import Mathlib

open MeasureTheory FourierTransform Filter Set
open scoped ENNReal ComplexConjugate Topology
noncomputable section
namespace OMA.S_mo_263321

abbrev Signal := Lp ℂ 2 (volume : Measure ℝ)

def RealSignal (f : Signal) : Prop := ∀ᵐ t ∂(volume : Measure ℝ), (f t).im = 0

/-- Frequencies in cycles per unit time. Fourier inversion of the spectrum outside
[-w,w] is exactly the error of the symmetric Fourier integral in L². -/
def fourierError (f : Signal) (w : ℝ) : Signal :=
  𝓕⁻ (((Lp.memLp (𝓕 f : Signal)).indicator
    (show MeasurableSet {x : ℝ | w < |x|} from measurableSet_lt measurable_const
      measurable_id.abs)).toLp _)

/-- The multiplier of Id + i H is twice the positive-frequency projection a.e. -/
def analyticPart (g : Signal) : Signal :=
  (2 : ℂ) • 𝓕⁻ (((Lp.memLp (𝓕 g : Signal)).indicator
    (measurableSet_Ioi (a := (0 : ℝ)))).toLp _)

def lagProduct (z : Signal) (t s : ℝ) : ℂ :=
  z (t + s / 2) * conj (z (t - s / 2))

/-- Fourier transform in lag. Exceptional non-L² slices are discarded on a
null set of times. -/
def wigner (z : Signal) (t : ℝ) : Signal := by
  classical
  exact if h : MemLp (lagProduct z t) 2 volume then 𝓕 (h.toLp _) else 0

/-- Phase space Lᵖ norm computed by slices, independent of frequency representatives. -/
def phaseNorm (z : Signal) (p : ℕ) : ℝ≥0∞ :=
  (∫⁻ t : ℝ, ∫⁻ ξ : ℝ, ‖wigner z t ξ‖ₑ ^ p) ^ (1 / (p : ℝ))

def wvNorm (f : Signal) (w : ℝ) (p : ℕ) := phaseNorm (analyticPart (fourierError f w)) p

def RatioLimit (f : Signal) : Prop :=
  ∃ p q : ℕ, 0 < p ∧ 0 < q ∧
    (∀ᶠ w in atTop, wvNorm f w p < ∞ ∧ wvNorm f w q < ∞ ∧ wvNorm f w q ≠ 0) ∧
    Tendsto (fun w => (wvNorm f w p).toReal / (wvNorm f w q).toReal) atTop (𝓝 1)

def UnboundedSpectrum (f : Signal) : Prop :=
  ∀ R : ℝ, ¬ (∀ᵐ x ∂(volume : Measure ℝ), R < x → (𝓕 f : Signal) x = 0)

/-- The question allows p=q. The ratio criterion detects spectral extent,
whereas L² reconstruction holds independently of this criterion. -/
theorem main :
    (∀ f : Signal, RealSignal f →
      (RatioLimit f ↔ UnboundedSpectrum f) ∧ Tendsto (fourierError f) atTop (𝓝 0)) ∧
    (∃ f : Signal, RealSignal f ∧ RatioLimit f) ∧
    (∃ f : Signal, RealSignal f ∧ ¬ RatioLimit f) := by sorry

end OMA.S_mo_263321
