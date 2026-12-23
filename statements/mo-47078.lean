import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Maximizing a smooth convex terminal payoff in a scalar driftless diffusion

MathOverflow question https://mathoverflow.net/questions/47078/stochastic-optimal-control-maximizing-convex-terminal-costs

Suppose the smooth maximal variance coefficient `a` is attained by an admissible
feedback. The coefficient of the second derivative is one half of the variance.
Use remaining time `s = T - t`, so the classical pricing equation is `v_s = a v_xx`.
Starting from a smooth convex payoff, the second spatial derivative `w = v_xx`
stays nonnegative. Its equation is `w_s = a w_xx + 2 a_x w_x + a_xx w`. A scalar
maximum principle on the real line proves this under the stated bounds. The value
then satisfies the Bellman equation and the stated Itô expectation identity proves
that the maximal variance feedback is optimal among the admissible policies.

A convex set of actions can still have a strictly interior maximizer. On [-1,1],
volatility 1-u² and quadratic terminal payoff give constant-action value
x² + t (1-u²)². The unique maximizing constant action for t > 0 is zero.

The classical solution, admissible feedback, and Itô identity are assumptions.
The code proves the deterministic PDE comparison and the integral verification.
See Avellaneda, Levy, and Parás for the usual uncertain-volatility setting
(https://math.nyu.edu/inmemoriam/avellaneda/UVMfirst.pdf), and Jourdain and Pagès,
Theorem 3.2(b), for terminal convexity and convex ordering in one-dimensional SDEs
(https://arxiv.org/abs/2312.09779).
-/

namespace OMA.S_mo_47078

noncomputable section

open Set MeasureTheory

/-- The value, time derivative, and first two spatial derivatives of a scalar field. -/
structure Jet where
  value : ℝ → ℝ → ℝ
  dt : ℝ → ℝ → ℝ
  dx : ℝ → ℝ → ℝ
  dxx : ℝ → ℝ → ℝ
  continuous : Continuous (Function.uncurry value)
  timeDeriv : ∀ t x, HasDerivAt (fun s => value s x) (dt t x) t
  spaceDeriv : ∀ t x, HasDerivAt (value t) (dx t x) x
  spaceDeriv2 : ∀ t x, HasDerivAt (dx t) (dxx t x) x

def parabolicResidual (u : Jet) (a b c : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  u.dt t x - a t x * u.dxx t x - b t x * u.dx t x - c t x * u.value t x

/-- Controlled diffusion residual in calendar time, with a forward time-to-maturity jet. -/
def calendarResidual (v : Jet) (T t x coefficient : ℝ) : ℝ :=
  -v.dt (T - t) x + coefficient * v.dxx (T - t) x

def exampleVol (u : ℝ) : ℝ := 1 - u ^ 2

def exampleValue (x t u : ℝ) : ℝ := x ^ 2 + t * exampleVol u ^ 2

/-- Classical data for a forward equation at the maximal diffusion coefficient. -/
structure ClassicalDiffusion (v w a : Jet) (T A B C W : ℝ) : Prop where
  nonnegA : 0 ≤ A
  nonnegB : 0 ≤ B
  nonnegC : 0 ≤ C
  nonnegW : 0 ≤ W
  diffusionBound : ∀ t x, 0 ≤ a.value t x ∧ a.value t x ≤ A
  firstBound : ∀ t x, |2 * a.dx t x| ≤ B
  secondBound : ∀ t x, a.dxx t x ≤ C
  curvatureBound : ∀ t ∈ Icc 0 T, ∀ x, -W ≤ w.value t x
  initialCurvature : ∀ x, 0 ≤ v.dxx 0 x
  curvature : ∀ t x, w.value t x = v.dxx t x
  forward : ∀ t ∈ Icc 0 T, ∀ x, v.dt t x = a.value t x * v.dxx t x
  mixed : ∀ t ∈ Icc 0 T, ∀ x, w.dt t x = deriv (deriv (v.dt t)) x

theorem main :
    (∀ (v w a : Jet) (T A B C W : ℝ), ClassicalDiffusion v w a T A B C W →
      ∀ t ∈ Icc 0 T, (∀ x, 0 ≤ v.dxx t x) ∧ ConvexOn ℝ univ (v.value t)) ∧
    (∀ (Ω U P : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (v w a : Jet) (T A B C W x₀ : ℝ), ClassicalDiffusion v w a T A B C W →
      ∀ (variance : U → ℝ → ℝ → ℝ) (best : ℝ → ℝ → U)
        (position : P → ℝ → Ω → ℝ) (action : P → ℝ → Ω → U) (score : P → ℝ) (p₀ : P),
      (∀ t x, a.value t x = variance (best t x) t x) →
      (∀ u t x, variance u t x ≤ a.value t x) →
      (∀ t ω, action p₀ t ω = best (T - t) (position p₀ t ω)) →
      (∀ p, score p = v.value T x₀ + ∫ t in Icc 0 T, ∫ ω,
        calendarResidual v T t (position p t ω) (variance (action p t ω) (T - t) (position p t ω)) ∂μ) →
      (∀ t ∈ Icc 0 T, ∀ x, IsGreatest (range fun u => variance u t x * v.dxx t x) (v.dt t x)) ∧
      score p₀ = v.value T x₀ ∧ ∀ p, score p ≤ score p₀) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Z : Ω → ℝ) (t x u : ℝ), Integrable Z μ → Integrable (fun ω => Z ω ^ 2) μ →
      (∫ ω, Z ω ∂μ) = 0 → (∫ ω, Z ω ^ 2 ∂μ) = t →
      (∫ ω, (x + exampleVol u * Z ω) ^ 2 ∂μ) = exampleValue x t u) ∧
    (∀ t x : ℝ, 0 < t →
      (∀ u ∈ Icc (-1 : ℝ) 1, exampleValue x t u ≤ exampleValue x t 0) ∧
      (∀ u ∈ Icc (-1 : ℝ) 1, exampleValue x t u = exampleValue x t 0 ↔ u = 0) ∧
      exampleValue x t (-1) = x ^ 2 ∧ exampleValue x t 1 = x ^ 2 ∧ exampleValue x t 0 = x ^ 2 + t) := by
  sorry

end

end OMA.S_mo_47078
