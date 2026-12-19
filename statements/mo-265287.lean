import Mathlib

/-!
# Exact global Fourier powers from time-averaged wavelet powers

Source: https://mathoverflow.net/questions/265287

This addresses the global Fourier spectrum question in MathOverflow 265287 for a
finite sampled time series, with the usual periodic convention of the discrete
Fourier transform. An analytic Shannon wavelet whose bandwidth is chosen from the
record length can be used without broadening any nonzero Fourier bin. Negative
scales here mean applying the reflected mother at the corresponding positive
scale. The coefficient normalization omits the known scale-dependent multiplier
of the continuous transform. The mean supplies the missing zero-frequency power.
The filter uses the canonical signed frequencies of the periodic interpolant.
In dimensionless harmonic units the scale for a signed harmonic k is 1/k.
A physical frequency expressed in cycles per sample is k/N.
-/

open scoped BigOperators ZMod ComplexConjugate MeasureTheory

namespace OMA.S_mo_265287

/-- The unit-amplitude frequency response of a Shannon mother wavelet. -/
noncomputable def motherResponse (N : ℕ) (frequency : ℝ) : ℝ :=
  if |frequency - 1| < (N : ℝ)⁻¹ then 1 else 0

/-- The dilated response on the signed Fourier frequencies of the cyclic record. -/
noncomputable def band {N : ℕ} (scale : ℝ) (k : ZMod N) : ℂ :=
  (motherResponse N (scale * (k.valMinAbs : ℝ)) : ℂ)

/-- Inverse DFT of the dilated response, the periodic wavelet filter. -/
noncomputable def waveletKernel {N : ℕ} [NeZero N] (scale : ℝ) : ZMod N → ℂ :=
  𝓕⁻ (band scale)

/-- Normalized periodic wavelet coefficients of a finite record. -/
noncomputable def waveletCoeff {N : ℕ} [NeZero N] (x : ZMod N → ℂ)
    (scale : ℝ) : ZMod N → ℂ :=
  𝓕⁻ (fun k => band scale k * (𝓕 x) k)

/-- The mean over time of the squared modulus of the wavelet coefficients. -/
noncomputable def averagePower {N : ℕ} [NeZero N] (x : ZMod N → ℂ)
    (scale : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ t, Complex.normSq (waveletCoeff x scale t)

/-- Raw DFT power at the specified bin. -/
noncomputable def fourierPower {N : ℕ} [NeZero N] (x : ZMod N → ℂ)
    (k : ZMod N) : ℝ :=
  Complex.normSq ((𝓕 x) k)

/-- The signed scale selected for a nonzero bin. -/
noncomputable def scaleFor {N : ℕ} (k : ZMod N) : ℝ :=
  (k.valMinAbs : ℝ)⁻¹

/-- The canonical finite Fourier-series kernel of period N, written in sample units. -/
noncomputable def waveletPeriodicKernel {N : ℕ} [NeZero N]
    (m : ZMod N → ℂ) (r : ℝ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ k : ZMod N,
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k.valMinAbs : ℂ) * (r : ℂ) / N) * m k

/-- The response is the Fourier transform of an L² mother with finite,
    strictly positive Calderón integral. -/
def AdmissibleMother (N : ℕ) : Prop :=
  (∃ ψ : MeasureTheory.Lp (α := ℝ) ℂ 2 MeasureTheory.volume,
    MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ =ᵐ[MeasureTheory.volume]
      (fun frequency : ℝ => (motherResponse N frequency : ℂ))) ∧
  MeasureTheory.Integrable (fun frequency : ℝ => (motherResponse N frequency)^2 / |frequency|) ∧
  0 < ∫ frequency : ℝ, (motherResponse N frequency)^2 / |frequency|

/-- Cyclic wavelet analysis recovers every nonzero Fourier power exactly from
    averaged wavelet powers. The zero-bin power is given by the mean and cannot
    be determined from those powers alone. -/
theorem main : ∀ (N : ℕ) [NeZero N], 2 ≤ N →
    AdmissibleMother N ∧
    (∀ scale : ℝ,
      Function.Periodic (waveletPeriodicKernel (band (N := N) scale)) (N : ℝ) ∧
      ∀ t : ℤ, waveletPeriodicKernel (band (N := N) scale) (t : ℝ) =
        waveletKernel scale (t : ZMod N)) ∧
    (∀ (x : ZMod N → ℂ) (scale : ℝ) (t : ZMod N),
      waveletCoeff x scale t = ∑ j, x j * conj (waveletKernel scale (j - t))) ∧
    (∀ (k : ZMod N), k ≠ 0 → ∀ q : ℤ,
      (motherResponse N (scaleFor k * (q : ℝ)) = if q = k.valMinAbs then 1 else 0) ∧
      |scaleFor k * (q : ℝ) - 1| ≠ (N : ℝ)⁻¹) ∧
    (∀ (x : ZMod N → ℂ) (k : ZMod N), k ≠ 0 →
      fourierPower x k = (N : ℝ)^2 * averagePower x (scaleFor k)) ∧
    (∀ x : ZMod N → ℂ,
      fourierPower x 0 = (N : ℝ)^2 * Complex.normSq ((N : ℂ)⁻¹ * ∑ t, x t)) ∧
    (∃ x y : ZMod N → ℂ, (∀ t, conj (x t) = x t ∧ conj (y t) = y t) ∧
      (∀ a : ℝ, averagePower x a = averagePower y a) ∧
      fourierPower x 0 ≠ fourierPower y 0) := by
  sorry

end OMA.S_mo_265287
