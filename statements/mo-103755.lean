import Mathlib

/-! # Is this process strictly positive?

Positivity at prescribed times versus positive-time returns for
dY=dt+σ(Y)dW. Source: https://mathoverflow.net/questions/103755
Credit: @seionwon -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Interval
noncomputable section
namespace OMA.S_mo_103755

abbrev Paths := C(ℝ≥0,ℝ)
instance pathMeasurable : MeasurableSpace Paths := borel Paths
instance : BorelSpace Paths := ⟨rfl⟩

def halfHolder (σ : ℝ → ℝ) : Prop := σ 0 = 0 ∧ ∀ R : ℝ, 0<R → ∃ K : ℝ, 0≤K ∧
    ∀ x ∈ Icc 0 R, ∀ z ∈ Icc 0 R, (σ x-σ z)^2 ≤ K*|x-z|

/-- First exit at the upper cutoff, capped at the deterministic terminal time. -/
def halt (T : ℝ≥0) (R : ℝ) (w : Paths) : ℝ≥0 :=
  sInf {s : ℝ≥0 | s = T ∨ s ≤ T ∧ R ≤ w s}

def generator (σ : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (s x : ℝ) :=
  deriv (fun u => F (u,x)) s + deriv (fun z => F (s,z)) x +
    σ x ^ 2 / 2 * deriv (fun h => deriv (fun z => F (s,z)) h) x

def terminal (T : ℝ≥0) (R : ℝ) (F : ℝ × ℝ → ℝ) (w : Paths) :=
  F ((halt T R w : ℝ),w (halt T R w))

def accumulated (σ : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (T : ℝ≥0) (R : ℝ) (w : Paths) :=
  ∫ s in (0:ℝ)..(halt T R w : ℝ), generator σ F s (w s.toNNReal)

abbrev past (s : ℝ≥0) : MeasurableSpace Paths :=
  ⨆ t : Set.Iic s, MeasurableSpace.comap (fun w : Paths => w t.val) inferInstance

/-- The localized space-time martingale problem for generator ∂_x+σ²∂_xx/2.
The signed measures agree on every event in the past. Tests are C² on a
neighborhood of each point of the stopped rectangle. -/
def solves (P : Measure Paths) (y : ℝ) (σ : ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ (∀ᵐ w ∂P, w 0 = y ∧ ∀ s : ℝ≥0, 0 ≤ w s) ∧
  ∀ (T : ℝ≥0) (R : ℝ), y<R → 0<R → ∀ (F : ℝ × ℝ → ℝ),
    (∀ s ∈ Icc (0:ℝ) T, ∀ x ∈ Icc 0 R, ContDiffAt ℝ 2 F (s,x)) →
    Integrable (terminal T R F) P ∧ Integrable (accumulated σ F T R) P ∧
    ∀ (s : ℝ≥0), s≤T → ∀ A : Set Paths, @MeasurableSet Paths (past s) A →
    (∫ w in A, terminal T R F w - accumulated σ F T R w ∂P) =
      ∫ w in A, terminal s R F w - accumulated σ F s R w ∂P

def returnsAtZero (w : Paths) := ∀ t : ℝ≥0, 0<t → ∃ s : ℝ≥0, 0<s ∧ s≤t ∧ w s=0

def boundedPaths (T : ℝ≥0) (R : ℝ) : Set Paths := {w | ∀ s ≤ T, w s<R}

def barrier (T a d : ℝ) (p : ℝ×ℝ) :=
  Real.exp ((Real.log d-Real.log (d+a*(T-p.1)))/a-p.2/(d+a*(T-p.1)))

/-- Canonical Wiener law and the image path used for the boundary counterexample. -/
def wiener (W : Measure Paths) := IsBrownianReal (fun t (w : Paths) => w t) W
def squarePath (w : Paths) : Paths := w*w
def squareCoef (x : ℝ) := 2*Real.sqrt x

/-- Q1 admits a counterexample started at zero. Q2 holds for every prescribed positive time. Solution laws use the canonical stopped martingale problem above. -/
theorem main :
    (∃ (σ : ℝ → ℝ) (P : Measure Paths), halfHolder σ ∧ solves P 0 σ ∧
      0 < P {w | returnsAtZero w}) ∧
    (∀ (y : ℝ) (σ : ℝ → ℝ) (P : Measure Paths), 0≤y → halfHolder σ → solves P y σ →
      ∀ T : ℝ≥0, 0<T → ∀ᵐ w ∂P, 0 < w T) := by
  sorry

end OMA.S_mo_103755
