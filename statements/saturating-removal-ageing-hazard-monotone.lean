import Mathlib

/-!
# Is the hazard rate of saturating damage removal nondecreasing?

Source: https://doi.org/10.1038/s41467-019-13192-4
Credit: @nlhoahiep

Question, as the problem states it: "Fix η, β, κ, ε, c > 0 and let X_t ∈ [0, c) solve
dX_t = (η t − β X_t / (κ + X_t)) dt + √(2ε) dW_t, X_0 = 0, with normal reflection at 0; let
τ = inf {t > 0 : X_t = c} and h(t) = −d/dt log P(τ > t) for t > 0. Is h nondecreasing on (0, ∞) for
every choice of η, β, κ, ε, c > 0?"

Conventions:
* `W` is a standard Brownian motion in Mathlib's sense (`ProbabilityTheory.IsBrownianReal`) on a
  probability space, and `X` is a process with continuous paths, indexed by time in `[0, ∞)`.
* The reflected equation is written in its Skorokhod form, which is what "normal reflection at `0`"
  means: `X t = ∫₀ᵗ (η s − β X s / (κ + X s)) ds + √(2ε) W t + L t`, where the reflection term `L`
  is continuous, starts at `0`, is nondecreasing, and grows only while `X` is at `0` — so it is
  constant on every interval on which `X` stays positive. `X` is nonnegative, as the reflection
  forces.
* `τ` is the first time after `0` at which `X` reaches the death threshold `c`
  (`hitTime`, an `sInf`; the paths of interest stay in `[0, c)` before it).
* `surv t = P(τ > t)` as a real number, and the hazard rate is any function `haz` with
  `−haz t` the derivative of `log (surv t)` at every `t > 0`, which is the problem's
  `h(t) = −d/dt log P(τ > t)`.

`main` states the positive answer (`haz` is nondecreasing on `(0, ∞)` for every choice of
parameters). Its negation — parameters and ages `s < t` with `h(s) > h(t)` — is the negative answer.
-/

namespace OMA.S_saturating_removal_ageing_hazard_monotone

open MeasureTheory ProbabilityTheory NNReal

/-- The first time after `0` at which the path reaches `c`. -/
noncomputable def hitTime {Ω : Type} (X : ℝ → Ω → ℝ) (c : ℝ) (ω : Ω) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ X t ω = c}

/-- The survival function `P(τ > t)` as a real number. -/
noncomputable def surv {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ → Ω → ℝ) (c t : ℝ) :
    ℝ :=
  (P {ω | t < hitTime X c ω}).toReal

/-- `X` solves the reflected equation with reflection term `L`, driven by `W`. -/
structure IsSolution {Ω : Type} (η β κ ε c : ℝ) (W : ℝ≥0 → Ω → ℝ) (X L : ℝ → Ω → ℝ) : Prop where
  /-- the paths of `X` are continuous -/
  cont : ∀ ω, Continuous fun t => X t ω
  /-- the paths of `L` are continuous -/
  contL : ∀ ω, Continuous fun t => L t ω
  /-- the process starts at `0` -/
  init : ∀ ω, X 0 ω = 0
  /-- the reflection term starts at `0` -/
  initL : ∀ ω, L 0 ω = 0
  /-- the reflection term is nondecreasing -/
  monoL : ∀ ω, MonotoneOn (fun t => L t ω) (Set.Ici 0)
  /-- the reflection acts only at `0` -/
  flatL : ∀ ω, ∀ s t, 0 ≤ s → s ≤ t → (∀ u ∈ Set.Icc s t, 0 < X u ω) → L s ω = L t ω
  /-- the process is nonnegative -/
  nonneg : ∀ t ω, 0 ≤ t → 0 ≤ X t ω
  /-- the process stays below the threshold before it is reached -/
  below : ∀ t ω, 0 ≤ t → t < hitTime X c ω → X t ω < c
  /-- the drift is integrable along every path -/
  integrable : ∀ ω t, IntervalIntegrable
    (fun s => η * s - β * X s ω / (κ + X s ω)) volume 0 t
  /-- the Skorokhod equation -/
  eq : ∀ t ω, 0 ≤ t →
    X t ω = (∫ s in (0:ℝ)..t, (η * s - β * X s ω / (κ + X s ω))) +
      Real.sqrt (2 * ε) * W t.toNNReal ω + L t ω

/-- The hazard rate of the hitting time is nondecreasing, for every choice of parameters. -/
theorem main : ∀ (η β κ ε c : ℝ), 0 < η → 0 < β → 0 < κ → 0 < ε → 0 < c →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
      ∀ (W : ℝ≥0 → Ω → ℝ) (X L : ℝ → Ω → ℝ), IsBrownianReal W P →
        IsSolution η β κ ε c W X L →
          ∀ haz : ℝ → ℝ,
            (∀ t > 0, HasDerivAt (fun u => Real.log (surv P X c u)) (-haz t) t) →
              MonotoneOn haz (Set.Ioi 0) := by
  sorry

end OMA.S_saturating_removal_ageing_hazard_monotone
