import Mathlib

/-!
# Differentiating the entropy of a Langevin interpolation

Source: https://mathoverflow.net/questions/423221 (Iosif Lytras)
Credit: @asieke

In Lemma 16 of https://arxiv.org/abs/2005.13097 the iterate U has law P,
the frozen drift is b = ∇f and the interpolant at time t is
U − t b(U) + √(2t) Z with independent standard Gaussian Z. Taking V
equal to the negative log target density gives the relative entropy.

Here is a positive-time version of precisely the exchange in question.
Assumption 2 in the paper bounds the gradient by a constant times
1 + ‖u‖, so the potential has at most quadratic growth by integration
along segments. A finite third moment of the iterate then suffices for
the mixed moment below. One may for example use Proposition 2 with
s = 4 for the Gaussian initialization of the paper. The moment is made
explicit because spatial regularity of f alone says nothing about the
law at the start of a step.

The exchange uses no spatial smoothness of b. In particular one can
replace the global Hölder condition of Assumption 3 by local Lipschitz
continuity while keeping the growth and moment bounds. This addresses
the differentiation step only. At the initial endpoint one needs
separate hypotheses, since the initial law may even be singular.

There is also a limitation even for smooth quadratic f. A finite second
moment does not guarantee an absolutely integrable derivative at t=1.
We give an absolutely continuous example with finite entropy integrals
at every positive time. The iterate is a mixture of uniform laws on
short intervals centered at geometrically growing radii R, with weights
proportional to R⁻³. The time derivative receives contributions of one
sign across short intervals just left of the moving centers.
-/

namespace OMA.S_mo_423221

open MeasureTheory Real
open scoped RealInnerProductSpace

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

noncomputable def weight (b : E d → E d) (u : E d) :=
  (1 + ‖b u‖) * (1 + ‖u‖^2 + ‖b u‖^2)

noncomputable def kernel (b : E d → E d) (t : ℝ) (x u : E d) :=
  exp (-(d : ℝ)/2 * log (4*π*t) - ‖x-u+t • b u‖^2/(4*t))

noncomputable def speed (b : E d → E d) (t : ℝ) (x u : E d) :=
  let z := x-u+t • b u
  kernel b t x u * (-(d : ℝ)/(2*t) - ⟪z,b u⟫/(2*t) + ‖z‖^2/(4*t^2))

noncomputable def rho (P : Measure (E d)) (b : E d → E d) (t : ℝ) (x : E d) :=
  ∫ u, kernel b t x u ∂P

noncomputable def integrand (P : Measure (E d)) (b : E d → E d) (V : E d → ℝ)
    (t : ℝ) (x : E d) :=
  rho P b t x * (log (rho P b t x) + V x)

noncomputable def rate (P : Measure (E d)) (b : E d → E d) (V : E d → ℝ)
    (t : ℝ) (x : E d) :=
  (∫ u, speed b t x u ∂P) * (1 + log (rho P b t x) + V x)

noncomputable def linear (u : E 1) := (1/2 : ℝ) • u

noncomputable def quadratic (x : E 1) := ‖x‖^2/4 + log (4*π)/2

theorem main :
    (∀ (d : ℕ) (P : Measure (E d)) [IsProbabilityMeasure P]
      (b : E d → E d) (V : E d → ℝ),
      Measurable b → Measurable V → Integrable (weight b) P →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |V x| ≤ C * (1 + ‖x‖^2)) →
      ∀ t > 0, (∀ x, 0 < rho P b t x ∧ Integrable (speed b t x) P ∧
        HasDerivAt (fun s => rho P b s x) (∫ u, speed b t x u ∂P) t ∧
        HasDerivAt (fun s => integrand P b V s x) (rate P b V t x) t) ∧
      Integrable (integrand P b V t) ∧ Integrable (rate P b V t) ∧
      HasDerivAt (fun s => ∫ x, integrand P b V s x) (∫ x, rate P b V t x) t) ∧
    ∃ P : Measure (E 1), IsProbabilityMeasure P ∧ P ≪ volume ∧
      Integrable (fun u => ‖u‖^2) P ∧
      (∀ t > 0, Integrable (integrand P linear quadratic t)) ∧
      (∀ x, HasDerivAt (fun t => integrand P linear quadratic t x)
        (rate P linear quadratic 1 x) 1) ∧
      ¬ Integrable (rate P linear quadratic 1) := by
  sorry

end OMA.S_mo_423221
