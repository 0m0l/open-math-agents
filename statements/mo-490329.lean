import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# A class of non-local linear Cauchy problem

Source: https://mathoverflow.net/questions/490329

For positive constants `r, q, λ*, μ̄*, κ_v*, θ_v*, ρ, σ_v, σ_S*, μ_V*, μ_S*, ρ_J`
(with `ρ < 1` so the diffusion matrix on `v > 0` is strictly positive definite, as in the
SVJJ stochastic-volatility jump-diffusion model), define the jump density `p*(z^x, z^v)` on
`ℝ × (0, ∞)` and the partial integro-differential operator `ℬ^Q f(t, x, v)`. Given `T > 0`
and a bounded `C¹` terminal function `g` on `ℝ × (0, ∞)`, the question asks whether the
Cauchy problem `ℬ^Q f(t, x, v) = r f(t, x, v)` for `t < T`, `f(T, x, v) = g(x, v)` for
`(x, v) ∈ ℝ × (0, ∞)`, admits a unique (bounded) classical solution.
-/

namespace OMA.S_mo_490329

open MeasureTheory Set

/-- The twelve positive constant parameters of the SVJJ operator `ℬ^Q`. -/
structure Params where
  r : ℝ
  q : ℝ
  lamStar : ℝ
  muBarStar : ℝ
  kappaV : ℝ
  thetaV : ℝ
  rho : ℝ
  sigmaV : ℝ
  sigmaS : ℝ
  muV : ℝ
  muS : ℝ
  rhoJ : ℝ

/-- Positivity of all twelve parameters, together with `ρ < 1` ensuring positive definiteness
of the spatial diffusion matrix on `ℝ × (0, ∞)`. -/
def Params.IsValid (p : Params) : Prop :=
  0 < p.r ∧ 0 < p.q ∧ 0 < p.lamStar ∧ 0 < p.muBarStar ∧
  0 < p.kappaV ∧ 0 < p.thetaV ∧ 0 < p.rho ∧ p.rho < 1 ∧
  0 < p.sigmaV ∧ 0 < p.sigmaS ∧ 0 < p.muV ∧ 0 < p.muS ∧ 0 < p.rhoJ

/-- The open spatial half-plane `ℝ × ℝ_+ = {(x, v) ∈ ℝ² | 0 < v}`. -/
def spatialDomain : Set (ℝ × ℝ) := {z | 0 < z.2}

/-- The open space-time domain `{(t, x, v) ∈ ℝ³ | t < T ∧ 0 < v}`. -/
def openDomain (T : ℝ) : Set (ℝ × ℝ × ℝ) := {w | w.1 < T ∧ 0 < w.2.2}

/-- The space-time domain `{(t, x, v) ∈ ℝ³ | t ≤ T ∧ 0 < v}` including the terminal slice. -/
def closedDomain (T : ℝ) : Set (ℝ × ℝ × ℝ) := {w | w.1 ≤ T ∧ 0 < w.2.2}

/-- The SVJJ jump density `p*(z^x, z^v)` on `ℝ × (0, ∞)`. -/
noncomputable def jumpDensity (p : Params) (zx zv : ℝ) : ℝ :=
  1 / (Real.sqrt (2 * Real.pi) * p.sigmaS * p.muV) *
    Real.exp (-((zx - p.muS - p.rhoJ * zv) ^ 2 / (2 * p.sigmaS ^ 2)) - zv / p.muV)

/-- The non-local linear operator `ℬ^Q f(t, x, v)`. -/
noncomputable def opBQ (p : Params) (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) : ℝ :=
  deriv (fun s => f s x v) t +
    (p.r - p.q - p.lamStar * p.muBarStar - v / 2) * deriv (fun y => f t y v) x +
    p.kappaV * (p.thetaV - v) * deriv (fun w => f t x w) v +
    p.rho * p.sigmaV * v * deriv (fun y => deriv (fun w => f t y w) v) x +
    (1 / 2) * v * deriv (fun y => deriv (fun y' => f t y' v) y) x +
    (1 / 2) * p.sigmaV ^ 2 * v * deriv (fun w => deriv (fun w' => f t x w') w) v +
    p.lamStar * ∫ z : ℝ × ℝ in univ ×ˢ Ioi (0 : ℝ),
      (f t (x + z.1) (v + z.2) - f t x v) * jumpDensity p z.1 z.2

/-- A bounded `C¹` terminal function on `ℝ × (0, ∞)`. -/
def IsBoundedC1 (g : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 g spatialDomain ∧
    ∃ M : ℝ, ∀ x v : ℝ, 0 < v → |g (x, v)| ≤ M

/-- A bounded classical (`C^{1,2}` in the interior, continuous up to `t = T`) solution of
`ℬ^Q f = r f` on `(-∞, T) × ℝ × (0, ∞)` with terminal value `f(T, x, v) = g(x, v)`. -/
def IsClassicalSolution (p : Params) (T : ℝ) (g : ℝ × ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun w : ℝ × ℝ × ℝ => f w.1 w.2.1 w.2.2) (closedDomain T) ∧
  (∃ M : ℝ, ∀ t x v : ℝ, t ≤ T → 0 < v → |f t x v| ≤ M) ∧
  (∀ x v : ℝ, 0 < v → DifferentiableOn ℝ (fun s => f s x v) (Iio T)) ∧
  (∀ t : ℝ, t < T → ContDiffOn ℝ 2 (fun z : ℝ × ℝ => f t z.1 z.2) spatialDomain) ∧
  ContinuousOn (fun w : ℝ × ℝ × ℝ => deriv (fun s => f s w.2.1 w.2.2) w.1) (openDomain T) ∧
  ContinuousOn (fun w : ℝ × ℝ × ℝ => deriv (fun y => f w.1 y w.2.2) w.2.1) (openDomain T) ∧
  ContinuousOn (fun w : ℝ × ℝ × ℝ => deriv (fun u => f w.1 w.2.1 u) w.2.2) (openDomain T) ∧
  ContinuousOn (fun w : ℝ × ℝ × ℝ =>
    deriv (fun y => deriv (fun u => f w.1 y u) w.2.2) w.2.1) (openDomain T) ∧
  ContinuousOn (fun w : ℝ × ℝ × ℝ =>
    deriv (fun y => deriv (fun y' => f w.1 y' w.2.2) y) w.2.1) (openDomain T) ∧
  ContinuousOn (fun w : ℝ × ℝ × ℝ =>
    deriv (fun u => deriv (fun u' => f w.1 w.2.1 u') u) w.2.2) (openDomain T) ∧
  (∀ t x v : ℝ, t < T → 0 < v →
    IntegrableOn (fun z : ℝ × ℝ =>
      (f t (x + z.1) (v + z.2) - f t x v) * jumpDensity p z.1 z.2)
      (univ ×ˢ Ioi (0 : ℝ)) volume) ∧
  (∀ t x v : ℝ, t < T → 0 < v → opBQ p f t x v = p.r * f t x v) ∧
  (∀ x v : ℝ, 0 < v → f T x v = g (x, v))

theorem main :
    ∀ p : Params, p.IsValid →
    ∀ T : ℝ, 0 < T →
    ∀ g : ℝ × ℝ → ℝ, IsBoundedC1 g →
      (∃ f : ℝ → ℝ → ℝ → ℝ, IsClassicalSolution p T g f) ∧
      (∀ f₁ f₂ : ℝ → ℝ → ℝ → ℝ,
        IsClassicalSolution p T g f₁ →
        IsClassicalSolution p T g f₂ →
        ∀ t x v : ℝ, t < T → 0 < v → f₁ t x v = f₂ t x v) := by
  sorry

end OMA.S_mo_490329
