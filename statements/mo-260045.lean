import Mathlib

/-!
Source: https://mathoverflow.net/questions/260045

The question asks for a bound of order ρ⁻² for the squared convolution integral
over the exterior of the unit disk. We identify the Euclidean plane with ℂ
and use its Lebesgue area measure. The function besselOne is the Bessel
function J₁ on real arguments, defined by its Poisson disk integral
t/(2π) times the integral of exp(-it Re z) over the unit disk. We write the
latter integral as the Fourier transform of the disk indicator at t/(2π)
in Mathlib's frequency convention. Symmetry of the disk makes this value
real, so the squared complex norm is the ordinary square from the question.
The values of the quotients at individual points with zero denominator do
not affect the integrals. Both absolute convergence and the uniform bound
for large positive ρ are included.
There is no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_260045

open MeasureTheory Metric Set
open scoped FourierTransform

noncomputable def disk (r : ℝ) : ℂ → ℂ :=
  (ball (0 : ℂ) r).indicator (fun _ => 1)

noncomputable def besselOne (t : ℝ) : ℂ :=
  (t / (2 * Real.pi) : ℝ) * 𝓕 (disk 1) (t / (2 * Real.pi) : ℝ)

noncomputable def kernel (ρ : ℝ) (a : ℂ) : ℂ := besselOne (ρ * ‖a‖) / ‖a‖

def exterior : Set ℂ := {z | 1 ≤ ‖z‖}

noncomputable def conv (ρ : ℝ) (k : ℂ) : ℂ :=
  ∫ a in exterior, kernel ρ a * kernel ρ (k-a)

theorem main : ∃ C > (0 : ℝ), ∀ ρ : ℝ, 1 ≤ ρ →
    (∀ k : ℂ, IntegrableOn (fun a => kernel ρ a * kernel ρ (k-a)) exterior) ∧
    IntegrableOn (fun k => ‖conv ρ k‖^2) exterior ∧
    (∫ k in exterior, ‖conv ρ k‖^2) ≤ C / ρ^2 := by
  sorry

end OMA.S_mo_260045

