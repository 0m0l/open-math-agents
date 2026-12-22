import Mathlib

/-!
# Smoothness of expectation
Source: https://mathoverflow.net/questions/327223 (asked by avk255)

QUESTION. Let `B` be a standard Brownian motion, `C_s ≥ 0` a process measurable with respect to
the natural filtration of `B`, and `X` the strong solution of `dX_s = C_s dB_s` started from
`X_t = x ∈ (-1,1)` at time `t`. With `τ = inf {s ≥ t : X_s ∉ (-1,1)} ∧ T` and
`J(t,x) = E[∫_t^τ f(X_s, C_s) ds + h(τ, X_τ)]`, the asker asks: if `f(x,c)` is continuous in `x`
and upper semicontinuous in `c`, and `h(t,x)` is continuous in both arguments, is `J(t,x)`
continuous in `t` and upper semicontinuous in `x`? How about continuous in `x`?

ANSWER. No to all three. Take `T = 2`, `f = 0`, `h(s,y) = s` (both continuous), and the coefficient
`C_s = 1` for `s ≤ σ`, `C_s = 0` for `s > σ`, where `σ` is the first time `B` leaves `(-1,1)`,
capped at `2`. Then `J(t,x) = E[τ]`, the function `x ↦ J(0,x)` is not upper semicontinuous (so not
continuous) at `x = 0`, and `t ↦ J(t,0)` is not continuous (from the right) at `t = 0`.
Reason: the solution started from `(t,x)` is `x + B_{s∧σ} - B_{t∧σ}`, which freezes at time `σ`.
Started from `(0,0)` it leaves the interval exactly at time `σ`. If `B` leaves through `+1` by
time 1 (an event of positive probability; otherwise use `-B`), then for small `x < 0` the solution
from `(0,x)` freezes at `1 + x`, inside the interval, so its exit time jumps up to `T = 2`. The
same happens from `(t,0)` on the event `{B_t > 0, B_{t+·} - B_t leaves through +1 by time 1}`,
whose probability does not depend on `t` (weak Markov property). Pathwise, the exit times never
drop much below `σ` for small perturbations, so by dominated convergence `J` jumps up by a
definite amount.

The only posted answer (Thomas Kojar) argues continuity through the time change `X = x + B_{A_t}`,
`A_t = ∫_0^t C_s^2 ds`, using the inverse of `A`; that inverse does not exist when `C` vanishes on
an interval, which the question allows (`C ≥ 0`). This example is ours; we found it neither on the
page nor in the literature. Not settled here: the open-ended first request ("what can be said
about the smoothness of `J`"), for which no positive regularity statement is claimed; the theorem
answers the three yes/no questions of the post.

HOW THE LEAN STATEMENT ENCODES IT.
* The Brownian motion is Mathlib's `IsBrownianReal B P` on a probability space, taken in a version
  with each `B s` measurable, every path continuous and `B 0 = 0` (every Brownian motion has such a
  version). The theorem holds for every such `B` (Brownian motion exists, so this is not vacuous).
* `coeff B` is the coefficient `C`. The theorem proves it is adapted to Mathlib's natural
  filtration `Filtration.natural B` of the Brownian motion, with values in `[0,1]`.
* The reading of the post: `C` is one fixed process, and for every starting point `(t,x)` the
  solution is driven by the same `B` and `C`. `sol B t x s` is that solution `X_s`, given by the
  explicit formula `x + B_{s∧σ} - B_{t∧σ}`. Mathlib has no Itô integral, so the theorem proves the
  facts that identify `sol` as the strong solution: `X_t = x`; for `s ≥ t`, `X_s` is measurable
  for the natural filtration at time `s`; and `X_s - x` is the pathwise limit of the left-point
  Riemann sums `∑_k C_{r_k} (B_{r_{k+1}} - B_{r_k})` over the uniform partitions `r_k = grid t s n k`
  of `[t,s]`. For an adapted left-continuous bounded integrand such as `C`, these sums converge in
  probability to the Itô integral `∫_t^s C dB`, so `X_s = x + ∫_t^s C dB` almost surely.
* `J` is the asker's `J` verbatim, with `τ` given by Mathlib's `hittingBtwn` (the first time in
  `[t,T]` at which the path is outside `(-1,1)`, and `T` if there is none). The theorem also proves
  that every exit time `τ` is measurable, so each `J(t,x)` is a genuine expectation (of a
  `[0,2]`-valued random variable), not a junk value of the integral.
* The three conclusions are `¬ ContinuousAt (fun t => J(t,0)) 0` (time runs over `ℝ≥0`, so this is
  the failure of right-continuity at `t = 0`), `¬ UpperSemicontinuousAt (fun x => J(0,x)) 0` and
  `¬ ContinuousAt (fun x => J(0,x)) 0`.
-/

namespace OMA.S_mo_327223

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The asker's value function `J(t,x) = E[∫_t^τ f(X_s, C_s) ds + h(τ, X_τ)]`, where `X t x` is the
solution started from `x` at time `t` and `τ = inf {s ≥ t : X_s ∉ (-1,1)} ∧ T`. -/
noncomputable def J (P : Measure Ω) (X : ℝ≥0 → ℝ → ℝ≥0 → Ω → ℝ) (C : ℝ≥0 → Ω → ℝ)
    (f : ℝ → ℝ → ℝ) (h : ℝ≥0 → ℝ → ℝ) (T t : ℝ≥0) (x : ℝ) : ℝ :=
  ∫ ω, (let τ := hittingBtwn (X t x) (Set.Ioo (-1 : ℝ) 1)ᶜ t T ω
        (∫ s in (t : ℝ)..(τ : ℝ), f (X t x s.toNNReal ω) (C s.toNNReal ω)) + h τ (X t x τ ω)) ∂P

/-- `σ`: the first time the Brownian path leaves `(-1,1)`, capped at time `2`. -/
noncomputable def exitTime (B : ℝ≥0 → Ω → ℝ) : Ω → ℝ≥0 :=
  hittingBtwn B (Set.Ioo (-1 : ℝ) 1)ᶜ 0 2

/-- The coefficient of the counterexample: `C_s = 1` for `s ≤ σ` and `C_s = 0` for `s > σ`. -/
noncomputable def coeff (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  if s ≤ exitTime B ω then 1 else 0

/-- The solution of `dX = C dB` started from `x` at time `t`: `X_s = x + B_{s∧σ} - B_{t∧σ}`. -/
noncomputable def sol (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (x : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  x + (B (min s (exitTime B ω)) ω - B (min t (exitTime B ω)) ω)

/-- The point `t + (k/n)(s-t)` of the uniform partition of `[t,s]` into `n` pieces. -/
noncomputable def grid (t s : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  t + ((k : ℝ≥0) / n) * (s - t)

/-- Answer to https://mathoverflow.net/questions/327223: with `T = 2`, `f = 0`, `h(s,y) = s` and
the coefficient `C_s = 1_{s ≤ σ}` (adapted, with values in `[0,1]`), the value function `J` of the
strong solution of `dX = C dB` is neither continuous in `t` nor upper semicontinuous in `x`, nor
continuous in `x`. -/
theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ (hmeas : ∀ s, Measurable (B s)),
      (∀ ω, Continuous (fun s => B s ω)) → (∀ ω, B 0 ω = 0) →
    Adapted (Filtration.natural B fun s => (hmeas s).stronglyMeasurable) (coeff B) ∧
    (∀ s ω, 0 ≤ coeff B s ω ∧ coeff B s ω ≤ 1) ∧
    (∀ t x ω, sol B t x t ω = x) ∧
    (∀ t x s, t ≤ s →
      Measurable[Filtration.natural B (fun s => (hmeas s).stronglyMeasurable) s] (sol B t x s)) ∧
    (∀ t x s ω, t ≤ s → Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
        coeff B (grid t s n k) ω * (B (grid t s n (k + 1)) ω - B (grid t s n k) ω))
        atTop (𝓝 (sol B t x s ω - x))) ∧
    (∀ t x, Measurable (hittingBtwn (sol B t x) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2)) ∧
    ¬ ContinuousAt
        (fun t => J P (sol B) (coeff B) (fun _ _ => 0) (fun s _ => (s : ℝ)) 2 t 0) 0 ∧
    ¬ UpperSemicontinuousAt
        (fun x => J P (sol B) (coeff B) (fun _ _ => 0) (fun s _ => (s : ℝ)) 2 0 x) 0 ∧
    ¬ ContinuousAt
        (fun x => J P (sol B) (coeff B) (fun _ _ => 0) (fun s _ => (s : ℝ)) 2 0 x) 0 := by
  sorry

end OMA.S_mo_327223
