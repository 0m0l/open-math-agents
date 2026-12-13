import Mathlib

/-!
# The norm of a singular integral cut off by a half-plane

Source: https://mathoverflow.net/questions/263095
Credit: @mjkang-estrella

The question asks whether the bounded operator with principal-value kernel
1_{x+y>0}/(iπ(x-y)) has norm one on complex L² of the real line. We use its
half-line decomposition from the question. The positive-positive block is the
compression of the full Hilbert multiplier, which is minus the frequency sign
with the Fourier convention exp(-2πixξ) and denominator iπ(x-y). The two
off-diagonal blocks are ordinary integrals, and the negative-negative block is
zero. Values on the axes do not affect the operator. There is no posted
MathOverflow answer.
-/

namespace OMA.S_mo_263095

open MeasureTheory Set FourierTransform

noncomputable abbrev space := Lp ℂ 2 (volume : Measure ℝ)

noncomputable def positive (u : space) : space :=
  ((Lp.memLp u).indicator measurableSet_Ioi).toLp ((Ioi (0:ℝ)).indicator u)

noncomputable def full (u : space) : space :=
  𝓕⁻ (𝓕 u - (2:ℂ) • positive (𝓕 u))

noncomputable def factor : ℂ := (Complex.I * (Real.pi : ℂ))⁻¹

def represents (K : space →L[ℂ] space) : Prop :=
  ∀ u : space, ∀ᵐ x : ℝ ∂volume,
    (0 < x → K u x = full (positive u) x +
      factor * ∫ y in Ioc (-x) 0, u y / ((x-y : ℝ) : ℂ)) ∧
    (x < 0 → K u x = factor * ∫ y in Ioi (-x), u y / ((x-y : ℝ) : ℂ))

theorem main : ∃ K : space →L[ℂ] space, represents K ∧ ‖K‖ = 1 := by
  sorry

end OMA.S_mo_263095
