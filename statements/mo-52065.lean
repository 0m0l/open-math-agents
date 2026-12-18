import Mathlib

/-!
# Fredholmness and invertibility in an algebra of convolution-type operators
Source: https://mathoverflow.net/questions/52065

The question asks whether clipping all spatial and Fourier coefficients of an invertible
finite operator expression to their one-sided values at ±v preserves Fredholmness.

The answer is no, already for a continuous compactly supported symbol a and radius 1.
The finite expression is the identity minus multiplication by a, followed on its
right by inverse Fourier transform, multiplication by a, and Fourier transform.
The identity uses constant coefficients. These coefficients are all piecewise
continuous on the compactified real line, and thus in the algebra from the question.

The theorem uses Mathlib's complex L² Fourier transform, multiplication defined
by the L-infinity and L² Hölder map, and Mathlib's Fredholm predicate. Clipping is
composition with the clamp to [−1,1], which for continuous symbols is exactly
the prescribed clipping by one-sided limits. The original operator is a unit
in the bounded operator algebra and its clipped expression is non-Fredholm.
The comments specify slow oscillation and do not answer the implication.
-/

namespace OMA.S_mo_52065

open MeasureTheory
open scoped ENNReal

noncomputable abbrev H := Lp (α := ℝ) ℂ 2 volume

noncomputable def multiply (a : BoundedContinuousFunction ℝ ℂ) : H →L[ℂ] H :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2
    ((a.memLp_top (μ := volume)).toLp a)

noncomputable def clip (a : BoundedContinuousFunction ℝ ℂ) : BoundedContinuousFunction ℝ ℂ :=
  a.compContinuous
    ⟨fun x : ℝ ↦ max (-1) (min 1 x), continuous_const.max (continuous_const.min continuous_id)⟩

noncomputable def operator (a : BoundedContinuousFunction ℝ ℂ) : H →L[ℂ] H :=
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  1 - multiply a ∘L F.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    multiply a ∘L F.toContinuousLinearEquiv.toContinuousLinearMap

theorem main :
    ∃ a : BoundedContinuousFunction ℝ ℂ, HasCompactSupport a ∧ IsUnit (operator a) ∧
      ¬ (operator (clip a)).IsFredholm := by
  sorry

end OMA.S_mo_52065
