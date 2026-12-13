import Mathlib

/-!
# Does Novikov condition imply BMO martingale?

Source: https://mathoverflow.net/questions/297294
Credit: @Andyi955

The question asks whether, for a continuous local martingale `(X_t, F_t)` with `X_0 = 0` on a
complete probability space `(Ω, F, P)` equipped with a filtration `(F_t)_{t ≥ 0}`, Novikov's
condition implies the BMO condition of Kazamaki and Sekiguchi.

Definitions and interpretation choices:
* Complete probability space: `(Ω : Type)` with `(m : MeasurableSpace Ω)`, `(P : Measure Ω)`,
  `[IsProbabilityMeasure P]`, `[P.IsComplete]`, and a filtration `F : Filtration ℝ≥0 m`.
* Continuous uniformly integrable `L^2`-martingale starting at `0` with quadratic variation `Q`:
  we formalize the strong regular case where `X : ℝ≥0 → Ω → ℝ` is a continuous true martingale
  (`Martingale X F P`) with `X 0 ω = 0`, closed by an integrable terminal random variable
  `X_inf : Ω → ℝ` (`Tendsto (X · ω) atTop (𝓝 (X_inf ω))` and `condExp (F t) P X_inf =ᵐ[P] X t`),
  and `Q : ℝ≥0 → Ω → ℝ` is its continuous, nondecreasing, strongly adapted quadratic variation
  with `Q 0 ω = 0`, `Martingale (fun t ω => (X t ω) ^ 2 - Q t ω) F P`, and terminal limit `Q_inf`.
  Every such `X` is in particular a continuous local martingale starting at `0`.
* Global Novikov condition: `Integrable (fun ω => Real.exp ((1 / 2 : ℝ) * Q_inf ω)) P`. Since
  `0 ≤ Q t ω ≤ Q_inf ω`, this is stronger than the finite-time condition
  `∀ t, Integrable (fun ω => Real.exp ((1 / 2 : ℝ) * Q t ω)) P` and excludes degenerate examples
  such as unstopped Brownian motion where `X_∞` does not exist.
* BMO condition: there exists a finite constant `C : ℝ` such that for every finite stopping time
  `τ : Ω → ℝ≥0` (`IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))`),
  `∀ᵐ ω ∂P, condExp hτ.measurableSpace P (fun ω' => |X_inf ω' - X (τ ω') ω'|) ω ≤ C`.
-/

namespace OMA.S_mo_297294

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-- A continuous uniformly integrable `L^2`-martingale starting at `0`, together with its
terminal value `X_inf` and continuous quadratic variation `Q` with limit `Q_inf`. -/
structure ContinuousQuadVarMartingale {Ω : Type} {m : MeasurableSpace Ω}
    (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X Q : ℝ≥0 → Ω → ℝ) (X_inf Q_inf : Ω → ℝ) : Prop where
  martingale : Martingale X F P
  continuous_X : ∀ ω, Continuous (fun t => X t ω)
  zero_X : ∀ ω, X 0 ω = 0
  integrable_X_inf : Integrable X_inf P
  tendsto_X : ∀ ω, Tendsto (fun t => X t ω) atTop (𝓝 (X_inf ω))
  closed_X : ∀ t, condExp (F t) P X_inf =ᵐ[P] X t
  adapted_Q : StronglyAdapted F Q
  continuous_Q : ∀ ω, Continuous (fun t => Q t ω)
  monotone_Q : ∀ ω, Monotone (fun t => Q t ω)
  zero_Q : ∀ ω, Q 0 ω = 0
  tendsto_Q : ∀ ω, Tendsto (fun t => Q t ω) atTop (𝓝 (Q_inf ω))
  martingale_sq_sub_Q : Martingale (fun t ω => (X t ω) ^ 2 - Q t ω) F P

/-- The global Novikov condition `E[exp((1/2) * Q_∞)] < ∞`. -/
def SatisfiesNovikov {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Q_inf : Ω → ℝ) : Prop :=
  Integrable (fun ω => Real.exp ((1 / 2 : ℝ) * Q_inf ω)) P

/-- The `BMO_1` martingale condition: `sup_τ ‖E[|X_∞ - X_τ| | F_τ]‖_∞ < ∞` over all finite
stopping times `τ`. -/
def IsBMOMartingale {Ω : Type} {m : MeasurableSpace Ω} (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X : ℝ≥0 → Ω → ℝ) (X_inf : Ω → ℝ) : Prop :=
  ∃ C : ℝ, ∀ (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))),
    ∀ᵐ ω ∂P, condExp hτ.measurableSpace P (fun ω' => |X_inf ω' - X (τ ω') ω'|) ω ≤ C

/-- Does Novikov's condition imply the BMO martingale condition? -/
theorem main :
    ∀ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω)
      [IsProbabilityMeasure P] [P.IsComplete]
      (F : Filtration ℝ≥0 m)
      (X Q : ℝ≥0 → Ω → ℝ) (X_inf Q_inf : Ω → ℝ),
      ContinuousQuadVarMartingale P F X Q X_inf Q_inf →
      SatisfiesNovikov P Q_inf →
      IsBMOMartingale P F X X_inf := by
  sorry

end OMA.S_mo_297294
