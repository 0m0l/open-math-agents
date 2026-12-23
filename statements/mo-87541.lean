import Mathlib

/-!
# MathOverflow 87541: a spectral gap and infinitely many successive spacings

Source: https://mathoverflow.net/questions/87541
Can an infinite discrete set on the real line have finite positive density and
infinitely many distances between consecutive points, while its unit point masses
have a Fourier spectral gap? Local finiteness expresses discreteness and the
limit of the counts in symmetric intervals divided by their length is the density.
The counting measure is the sum of the Dirac measures of the points of the set.
It is required to be tempered. The Fourier transform annihilates every Schwartz
test function supported in an interval immediately to the right of zero, as
specified in the comments of the question. There was no posted MathOverflow answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_87541

open MeasureTheory Set Filter
open scoped SchwartzMap FourierTransform Topology

noncomputable def comb (Λ : Set ℝ) : Measure ℝ :=
  Measure.sum fun x : Λ => Measure.dirac (x : ℝ)

def spacings (Λ : Set ℝ) : Set ℝ :=
  {d | ∃ x ∈ Λ, ∃ y ∈ Λ, x < y ∧ y - x = d ∧ Disjoint Λ (Ioo x y)}

def Gap (T : 𝓢'(ℝ, ℂ)) : Prop :=
  ∃ a > (0 : ℝ), ∀ f : 𝓢(ℝ, ℂ),
    Function.support (f : ℝ → ℂ) ⊆ Ioo 0 a → 𝓕 T f = 0

theorem main :
    ∃ Λ : Set ℝ,
      Λ.Infinite ∧ (∀ R : ℝ, (Λ ∩ Icc (-R) R).Finite) ∧
      (∃ d > (0 : ℝ), Tendsto (fun R : ℝ => ((Λ ∩ Icc (-R) R).ncard : ℝ) / (2 * R))
        atTop (𝓝 d)) ∧
      (spacings Λ).Infinite ∧
      ∃ h : (comb Λ).HasTemperateGrowth, by
        letI := h
        exact Gap (comb Λ).toTemperedDistribution := by
  sorry

end OMA.S_mo_87541
