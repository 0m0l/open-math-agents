import Mathlib

/-!
# Discontinuity of Wick powers on the two-dimensional torus

Source: https://mathoverflow.net/questions/486599

The scalar test is the constant smooth function one. Its pairing with a
Fourier polynomial is the coefficient at the zero mode. The Wick cutoff
uses the probabilists' Hermite polynomial and the variance at that cutoff.
The variance may be any sequence, so the result includes either convention
for the constant Gaussian mode.

The probability-law hypothesis expresses nonsingularity under the particular
real smooth shifts used in the proof. For the torus GFF these shifts change
only finitely many nonzero cosine coordinates. Those coordinates have
nondegenerate Gaussian densities and are independent of the other real
Fourier coordinates. A subsequence of spectral cutoffs is permitted, so
convergence in probability of the paired Wick cutoffs supplies the
almost-everywhere convergence hypothesis.

The sequential continuity condition concerns smooth finite Fourier
perturbations. Testing a perturbation against all coefficient tests that
vanish at infinity includes testing against all smooth torus functions.
Consequently the obstruction applies in the distribution topology.
-/

namespace OMA.S_mo_486599

open Filter MeasureTheory
open scoped Topology

abbrev Mode := ℤ × ℤ
abbrev Spectrum := AddMonoidAlgebra ℂ Mode
abbrev Configuration := Mode → ℂ

def mode (n : ℕ) : Mode := ((n : ℤ) + 1, 0)

noncomputable def packet (n : ℕ) : AddMonoidAlgebra ℕ Mode :=
  (.single (mode n) 1 + .single (-mode n) 1) +
    (.single (2 • mode n) 1 + .single (-(2 • mode n)) 1)

noncomputable def wave (n : ℕ) : Spectrum :=
  AddMonoidAlgebra.mapRingHom Mode (Nat.castRingHom ℂ) (packet n)

def translate (h : Configuration) (u : Spectrum) : Configuration :=
  fun m => h m + u.coeff m

noncomputable def box (n : ℕ) : Finset Mode :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ)).product (Finset.Icc (-(n : ℤ)) (n : ℤ))

noncomputable def truncate (n : ℕ) (h : Configuration) : Spectrum :=
  AddMonoidAlgebra.ofCoeff
    (Finsupp.onFinset (box n) (fun m => if m ∈ box n then h m else 0)
      (by intro m hm; by_contra hmem; exact hm (if_neg hmem)))

noncomputable def wick (k : ℕ) (variance : ℝ) (p : Spectrum) : Spectrum :=
  p ^ k + ∑ j ∈ Finset.range k,
    AddMonoidAlgebra.single 0
      (((Polynomial.hermite k).coeff j : ℂ) * (Real.sqrt variance : ℂ) ^ (k - j)) *
      p ^ j

noncomputable def pairedCutoff (k : ℕ) (variance : ℝ) (n : ℕ) (h : Configuration) : ℂ :=
  (wick k variance (truncate n h)).coeff 0

noncomputable def testPair (z : Mode → ℂ) (u : Spectrum) : ℂ :=
  Finsupp.lsum ℂ (fun m => z m • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) u.coeff

def SequentialAt (F : Configuration → ℂ) (h : Configuration) : Prop :=
  ∀ u : ℕ → Spectrum,
    (∀ n m, (u n).coeff (-m) = star ((u n).coeff m)) →
    (∀ z : Mode → ℂ, Tendsto z cofinite (𝓝 0) →
      Tendsto (fun n => testPair z (u n)) atTop (𝓝 0)) →
    Tendsto (fun n => F (translate h (u n))) atTop (𝓝 (F h))

/-- Any almost-everywhere version of the paired Wick power fails sequential
continuity almost everywhere, in every nonlinear order. -/
theorem main :
    ∀ (k : ℕ) (hk : 2 ≤ k) (variance : ℕ → ℝ)
    (cutoff : ℕ → ℕ) (hcutoff : Tendsto cutoff atTop atTop)
    (μ : Measure Configuration) [IsProbabilityMeasure μ]
    (nonsingular : ∀ n j : ℕ, ∀ {s : Set Configuration},
      (∀ᵐ h ∂μ, h ∈ s) → ∀ᵐ h ∂μ, translate h (j • wave n) ∈ s)
    (F : Configuration → ℂ)
    (limit : ∀ᵐ h ∂μ, Tendsto (fun N => pairedCutoff k (variance N) (cutoff N) h)
      atTop (𝓝 (F h))),
    ∀ᵐ h ∂μ, ¬ SequentialAt F h := by sorry

end OMA.S_mo_486599
