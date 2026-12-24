import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Martingale.Basic

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_366208

/-- One-coordinate jump operator of the stochastic barrier process:
`∫_0^x (g(u) - g(x)) du + ∫_0^∞ (g(x + s) - g(x)) e^{-s} ds`. -/
noncomputable def barrierJumpOp (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ u in Ioo (0 : ℝ) x, (g u - g x)) +
    (∫ s in Ioi (0 : ℝ), (g (x + s) - g x) * Real.exp (-s))

/-- Infinitesimal generator `A` of the two-sided stochastic barrier process `(L, R)` on
`[0, ∞)²` with jump rate `lam > 0`. -/
noncomputable def barrierGenerator (lam : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) *
      (deriv (fun x ↦ deriv (fun x' ↦ f (x', p.2)) x) p.1 -
        2 * deriv (fun x ↦ deriv (fun y ↦ f (x, y)) p.2) p.1 +
        deriv (fun y ↦ deriv (fun y' ↦ f (p.1, y')) y) p.2) +
    lam * barrierJumpOp (fun u ↦ f (u, p.2)) p.1 +
    lam * barrierJumpOp (fun u ↦ f (p.1, u)) p.2

/-- Bounded `C²` test functions on `ℝ²` with bounded first and second derivatives. -/
def IsBoundedC2 (f : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧
    (∃ M : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ M) ∧
    (∃ M₁ : ℝ, ∀ p : ℝ × ℝ, ‖fderiv ℝ f p‖ ≤ M₁) ∧
    (∃ M₂ : ℝ, ∀ p : ℝ × ℝ, ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ M₂)

/-- A real-valued stochastic process has right-continuous paths with left limits (cadlag)
on `[0, ∞)`. -/
def IsCadlagOnNonneg {Ω : Type*} (X : ℝ → Ω → ℝ) : Prop :=
  ∀ ω : Ω,
    (∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (fun s ↦ X s ω) (Ici t) t) ∧
      (∀ t : ℝ, 0 < t → ∃ a : ℝ, Tendsto (fun s ↦ X s ω) (𝓝[<] t) (𝓝 a))

/-- First exit time `τ = inf {t ≥ 0 : L_t R_t = 0}` valued in `[0, ∞]`. -/
noncomputable def exitTime {Ω : Type*} (L R : ℝ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  sInf {u : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ u = ENNReal.ofReal t ∧ L t ω * R t ω = 0}

/-- Time set `[0, τ(ω))` strictly prior to the first exit time `τ`. -/
def beforeExit {Ω : Type*} (L R : ℝ → Ω → ℝ) (ω : Ω) : Set ℝ :=
  {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < exitTime L R ω}

/-- Stopped generator martingale process
`f(L_{t ∧ τ}, R_{t ∧ τ}) - f(L_0, R_0) - ∫_0^{t ∧ τ} A f(L_s, R_s) ds`. -/
noncomputable def stoppedMartingaleProcess {Ω : Type*} (lam : ℝ)
    (L R : ℝ → Ω → ℝ) (f : ℝ × ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  let u := (min (exitTime L R ω) (t : ℝ≥0∞)).toReal
  f (L u ω, R u ω) - f (L 0 ω, R 0 ω) -
    ∫ s in Icc (0 : ℝ) (t : ℝ) ∩ beforeExit L R ω,
      barrierGenerator lam f (L s ω, R s ω)

/-- `(L, R)` is a `[0, ∞)²`-valued adapted cadlag process solving the stopped martingale
problem for the barrier generator `A` with rate `lam`. -/
structure IsBarrierProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} (lam : ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (L R : ℝ → Ω → ℝ) : Prop where
  nonneg_left : ∀ t : ℝ, 0 ≤ t → ∀ ω : Ω, 0 ≤ L t ω
  nonneg_right : ∀ t : ℝ, 0 ≤ t → ∀ ω : Ω, 0 ≤ R t ω
  adapted_left : Adapted ℱ (fun t : ℝ≥0 ↦ L (t : ℝ))
  adapted_right : Adapted ℱ (fun t : ℝ≥0 ↦ R (t : ℝ))
  cadlag_left : IsCadlagOnNonneg L
  cadlag_right : IsCadlagOnNonneg R
  stopped_martingale : ∀ f : ℝ × ℝ → ℝ, IsBoundedC2 f →
    Martingale (stoppedMartingaleProcess lam L R f) ℱ P

/-- Stationarity under the product unit-exponential distribution `φ(l, r) = e^{-(l + r)}`:
for every `t ≥ 0`, `L_t` and `R_t` are independent unit-mean exponential random variables. -/
def HasStationaryExpLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (L R : ℝ → Ω → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasLaw (fun ω ↦ (L t ω, R t ω)) ((expMeasure 1).prod (expMeasure 1)) P

/-- Drift integrand `-(1/2) l² r + r - (1/2) l r² + l` from `A(l r) = -1 + lam * ...`. -/
noncomputable def barrierDrift (l r : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * l ^ 2 * r + r - (1 / 2 : ℝ) * l * r ^ 2 + l

/-- MathOverflow 366208: For every `lam > 0` and every `[0, ∞)²`-valued barrier process `(L, R)`
with generator `A` that is stationary under the product unit-exponential density
`φ(l, r) = e^{-(l + r)}`, does the stopped drift expectation
`E_φ[∫_0^τ (-(1/2) L_s² R_s + R_s - (1/2) L_s R_s² + L_s) ds]` vanish? -/
theorem main :
    ∀ (lam : ℝ), 0 < lam →
      ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ)
        (P : Measure Ω) [IsProbabilityMeasure P] (L R : ℝ → Ω → ℝ),
        IsBarrierProcess lam ℱ P L R →
        HasStationaryExpLaw P L R →
        ∫ ω, (∫ s in beforeExit L R ω, barrierDrift (L s ω) (R s ω)) ∂P = 0 := by
  sorry

end OMA.S_mo_366208
