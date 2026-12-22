import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# An analytic three-sphere with a uniform, sign-changing scalar curvature law
Source: https://mathoverflow.net/questions/406348
Ali Taghavi, higher-dimensional and analytic existence questions.
Credit: @PianothShaveck
See also accorneroluca, open-math-agents issue 267768, for the distinct
construction via prescribed positive Gaussian curvature and torus factors.

We give the metric in coordinates. Take the unit sphere |z|²+|w|² = 1
in ℂ², t = |z|², and restrict the analytic quadratic form
  a(t)|dz|² + b(t)|dw|² + c(t) dt².
For a tangent vector (u,v), put U=|u|², V=|v|², d=z·u=−w·v in real
coordinates. The positivity test below includes every such nonzero vector
by Cauchy-Schwarz, even on the two exceptional circles t=0 and t=1.

On the regular part put z=√t exp(iθ), w=√(1−t) exp(iφ).
The diagonal coefficients are E=a/(4t)+b/(4(1−t))+c, A=t a, B=(1−t)b.
F denotes the reciprocal radial coefficient. The scalar formula below
is the ordinary coordinate formula for dt²/F + A dθ² + B dφ².
Indeed with f=√A, h=√B and dot = √F d/dt, the three sectional
curvatures are −f̈/f, −ḧ/h, −ḟḣ/(fh). Expand twice their sum.
The volume density √(EAB) is constant 1/2, so the normalized law uses
Lebesgue measure on (0,1). The omitted circles have volume zero.

The conclusion includes the complete distribution function, together
with the analytic extension and positive definiteness certificates.
Taking a product with a flat torus gives the same law in higher dimensions.
-/

noncomputable section
namespace OMA.S_mo_406348
open MeasureTheory Set

def Positive (a b c : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ U V d : ℝ, 0 ≤ U → 0 ≤ V → 0 < U+V →
    d^2 ≤ t*U → d^2 ≤ (1-t)*V → 0 < a t*U + b t*V + c t*(2*d)^2

def scalar (F A B : ℝ → ℝ) (t : ℝ) :=
  -F t * (deriv (deriv A) t / A t + deriv (deriv B) t / B t) +
  F t / 2 * ((deriv A t / A t)^2 + (deriv B t / B t)^2 -
    (deriv A t / A t)*(deriv B t / B t)) -
  deriv F t / 2 * (deriv A t / A t + deriv B t / B t)

theorem main : ∃ a b c F : ℝ → ℝ,
    (∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℝ a t ∧ AnalyticAt ℝ b t ∧ AnalyticAt ℝ c t) ∧
    Positive a b c ∧
    let A := fun t => t * a t
    let B := fun t => (1-t) * b t
    (∀ t ∈ Ioo (0:ℝ) 1,
      let E := a t / (4*t) + b t / (4*(1-t)) + c t
      0 < A t ∧ 0 < B t ∧ E * F t = 1 ∧ E * A t * B t = 1/4 ∧
      scalar F A B t = 70*t - 25) ∧
    ∀ r : ℝ, volume.real {t ∈ Ioo (0:ℝ) 1 | scalar F A B t ≤ r} =
      max 0 (min 1 ((r + 25) / 70)) := by
  sorry

end OMA.S_mo_406348
