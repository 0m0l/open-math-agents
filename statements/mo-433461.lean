import Mathlib

/-!
Source: https://mathoverflow.net/questions/433461

Given any terminal time `T > 0` and terminal datum `f ∈ L²(0,1)`, the question asks for
one `g ∈ L²(0,T)` such that for every start `(t,x) ∈ [0,T) × ℝ`,
`E[f(X_T) 1_{τ ≥ T} + g(T-τ) 1_{X_τ = 1}] = 0`.
Here `X` is standard Brownian motion started from `x` at time `t`, and `τ` is the
first time `u ≥ t` with `u > 0` and `X_u ∉ (0,1)`. The author's comment specifies
that the same `g` must work independently of `x`.

We state the negative answer for each positive `T`, on the continuous Brownian path space.
Use measurable representatives with zero extensions off their open intervals. This also
makes the terms meaningful when their arguments fall at or beyond an interval endpoint.
The exit clock uses elapsed time: we clip `τ-t` at `T-t`. This preserves the terminal
survival indicator, and the boundary term is zero whenever the unclipped exit is at or
after `T`.
-/
namespace OMA.S_mo_433461

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

abbrev Path := C(ℝ≥0, ℝ)

local instance : MeasurableSpace Path := borel Path
local instance : BorelSpace Path := ⟨rfl⟩

/-- The translated path in elapsed time, with initial position exactly `x`. -/
def trajectory (x : ℝ) (ω : Path) : Path :=
  ContinuousMap.const ℝ≥0 (x - ω 0) + ω

/-- The first exit in elapsed time, clipped at the elapsed terminal time. -/
noncomputable def exitBy (t T : ℝ≥0) (x : ℝ) (ω : Path) : ℝ≥0 :=
  hittingBtwn (fun s p ↦ (t + s, trajectory x p s))
    {z : ℝ≥0 × ℝ | 0 < z.1 ∧ z.2 ∉ Ioo (0 : ℝ) 1} 0 (T - t) ω

/-- The two stopped payoffs on one Brownian path. -/
noncomputable def payoff (t T : ℝ≥0) (x : ℝ) (f g : ℝ → ℝ) (ω : Path) : ℝ := by
  classical
  let d := T - t
  let r := exitBy t T x ω
  exact
    (if d ≤ r then (Ioo (0 : ℝ) 1).indicator f (trajectory x ω d) else 0) +
    (if trajectory x ω r = 1 then
      (Ioo (0 : ℝ) (T : ℝ)).indicator g ((d : ℝ) - (r : ℝ)) else 0)

/-- A single time-dependent square-integrable function must cancel all starts. -/
def CanCancel (μ : Measure Path) (T : ℝ≥0) (f : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Ioo (0 : ℝ) (T : ℝ))) ∧
    ∀ t : ℝ≥0, t < T → ∀ x : ℝ,
      Integrable (payoff t T x f g) μ ∧ (∫ ω, payoff t T x f g ω ∂μ) = 0

theorem main :
    ∀ (μ : Measure Path), IsProbabilityMeasure μ →
      IsBrownianReal (fun s ω ↦ ω s) μ → ∀ T : ℝ≥0, 0 < T →
        ¬ ∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) →
          CanCancel μ T f := by
  sorry

end OMA.S_mo_433461
