import Mathlib

/-!
# Trace of `{u | t^s u ∈ L²(0,∞;X), t^s u_t ∈ L²(0,∞;Y)}` for `s ∈ (-1/2, 1/2)`

Source: https://mathoverflow.net/questions/222534
Credit: @agi2029

The question: let `s ∈ (-1/2, 1/2)`, let `A` be a positive self-adjoint operator on a Hilbert
space `Y`, `Λ = A^{1/2}` and `X = D(Λ)`. Let
`W = {u | t^s u ∈ L²(0,∞;X), t^s u_t ∈ L²(0,∞;Y)}` with
`‖u‖_W² = ∫₀^∞ t^{2s} ‖u(t)‖_X² + t^{2s} ‖u_t(t)‖_Y² dt`.
Does the trace `u(0)` of every `u ∈ W` lie in `D(Λ^{1/2-s})`, with a bounded trace operator?

Answer: yes, with a bound that depends only on `s`, and every element of `D(Λ^{1/2-s})` is the
trace of some `u ∈ W`. The statement below says both.

How the objects are written down. Nothing is assumed about `A` beyond the question.
* Spectral theorem (multiplication form): every positive self-adjoint `A` is unitarily
  equivalent to multiplication by a measurable function `a ≥ 0` on some `L²(Ω, μ)`. For a
  separable `Y`, `μ` can be taken finite. Below, `μ` is any s-finite measure, and `Λ = A^{1/2}`
  is multiplication by `lam = a^{1/2} ≥ 0`.
* Norms: `‖f‖_X² = ∫ (1 + lam²) ‖f‖² dμ` is the graph norm of `Λ`, and `D(Λ^{1/2-s})`
  carries its graph norm `∫ (1 + lam^{1-2s}) ‖f‖² dμ` (`traceNormSq`).
* A function `u` with values in `Y = L²(Ω, μ)` is a jointly measurable `U : ℝ → Ω → ℂ`, with
  `u(t) = U t`, and `u_t` is `V`. That `u_t` is the weak derivative of `u` on `(0, ∞)` and `u(0)`
  its trace is written with the absolutely continuous representative (`IsACWithDeriv`): for
  almost every `ω`, `U b ω = U 0 ω + ∫₀^b V t ω dt` for every `b ≥ 0`. Then `U 0` is the trace.
  Every `u ∈ W` has such a representative (`s < 1/2` makes `V(·, ω)` integrable near `0`).
* All integrals are `lintegral`s of nonnegative functions (`energyW` is `‖u‖_W²`), so no
  non-integrable integral is read as `0`. A finite `‖u‖_W` forces a finite `traceNormSq`.
-/

namespace OMA.S_mo_222534

open MeasureTheory

/-- `V` is the derivative of `U` in `t` on `[0, ∞)`, in the absolutely continuous sense, for
almost every `ω`. -/
def IsACWithDeriv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (U V : ℝ → Ω → ℂ) : Prop :=
  ∀ᵐ ω ∂μ, ∀ b : ℝ, 0 ≤ b →
    IntervalIntegrable (fun t => V t ω) volume 0 b ∧
      U b ω = U 0 ω + ∫ t in (0 : ℝ)..b, V t ω

/-- `‖u‖_W² = ∫₀^∞ t^{2s} (‖u(t)‖_X² + ‖u_t(t)‖_Y²) dt` with `‖f‖_X² = ∫ (1 + lam²) ‖f‖² dμ`. -/
noncomputable def energyW {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (lam : Ω → ℝ)
    (s : ℝ) (U V : ℝ → Ω → ℂ) : ENNReal :=
  ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ ω,
    ENNReal.ofReal (t ^ (2 * s) * ((1 + lam ω ^ 2) * ‖U t ω‖ ^ 2 + ‖V t ω‖ ^ 2)) ∂μ

/-- The squared graph norm of `D(Λ^{1/2-s})`: `∫ (1 + lam^{1-2s}) ‖f‖² dμ`. -/
noncomputable def traceNormSq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (lam : Ω → ℝ)
    (s : ℝ) (f : Ω → ℂ) : ENNReal :=
  ∫⁻ ω, ENNReal.ofReal ((1 + lam ω ^ (1 - 2 * s)) * ‖f ω‖ ^ 2) ∂μ

theorem main :
    ∀ s : ℝ, -(1 / 2 : ℝ) < s → s < 1 / 2 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] (lam : Ω → ℝ),
          Measurable lam → (∀ ω, 0 ≤ lam ω) →
          (∀ U V : ℝ → Ω → ℂ,
            Measurable (Function.uncurry U) → Measurable (Function.uncurry V) →
            IsACWithDeriv μ U V →
            traceNormSq μ lam s (U 0) ≤ ENNReal.ofReal C * energyW μ lam s U V) ∧
          (∀ f : Ω → ℂ, Measurable f →
            ∃ U V : ℝ → Ω → ℂ,
              Measurable (Function.uncurry U) ∧ Measurable (Function.uncurry V) ∧
              IsACWithDeriv μ U V ∧ U 0 = f ∧
              energyW μ lam s U V ≤ ENNReal.ofReal C * traceNormSq μ lam s f) := by
  sorry

end OMA.S_mo_222534
