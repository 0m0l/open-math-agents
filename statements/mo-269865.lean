import Mathlib

/-!
https://mathoverflow.net/questions/269865 asks in particular whether the
Schrödinger quadratic operators on complex L² of the real line integrate to
a strongly continuous unitary representation of SL(2,R) itself. With momentum
minus i times differentiation, the diagonal, upper and lower Lie algebra
basis elements act by x d/dx + 1/2, i x²/2 and i (d/dx)²/2, respectively.
These span the three skew-symmetric generators in the question. We specify
the differential on polynomial multiples of the Gaussian, the finite
Hermite core. Vectors and derivatives are identified by almost-everywhere
equality of representatives, and the tangent at the identity is read off
from the four matrix entries. A norm-preserving representation by bounded
complex-linear operators of a group acts by unitaries. There is no posted
answer on the MathOverflow question.

The statement is false. The rotation generator acts on the Gaussian by
multiplication by i/2, so rotation by 2π, which is the identity of SL(2,R),
would have to act on it by -1. This is the classical fact that these
operators integrate to the metaplectic (oscillator) representation of the
double cover of SL(2,R), not to a representation of SL(2,R) itself.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_269865
open MeasureTheory Matrix
open scoped Matrix

noncomputable abbrev H := Lp ℂ 2 (volume : Measure ℝ)
abbrev G := Matrix.SpecialLinearGroup (Fin 2) ℝ

noncomputable def wave (P : Polynomial ℂ) (x : ℝ) : ℂ :=
  P.eval (x : ℂ) * (Real.exp (-(x^2)/2) : ℝ)

noncomputable def generator (a b c : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (a:ℂ) * ((x:ℂ)*deriv f x + f x/2) +
  Complex.I/2 * ((b:ℂ)*(x:ℂ)^2*f x + (c:ℂ)*deriv (deriv f) x)

theorem main : ∃ ρ : G →* (H →L[ℂ] H),
    (∀ g v, ‖ρ g v‖ = ‖v‖) ∧ (∀ v, Continuous (fun g => ρ g v)) ∧
    ∀ P : Polynomial ℂ, ∃ v : H, (↑v : ℝ → ℂ) =ᵐ[volume] wave P ∧
    ∀ a b c : ℝ, ∃ w : H, (↑w : ℝ → ℂ) =ᵐ[volume] generator a b c (wave P) ∧
    ∀ γ : ℝ → G, γ 0 = 1 →
      (∀ i j : Fin 2, HasDerivAt (fun t => (γ t).val i j) (!![a,b;c,-a] i j) 0) →
      HasDerivAt (fun t => ρ (γ t) v) w 0 := by
  sorry

end OMA.S_mo_269865
