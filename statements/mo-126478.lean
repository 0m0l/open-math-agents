import Mathlib

/-!
A sufficient weighted-modulus criterion for reciprocal integrated volatility
Source: https://mathoverflow.net/questions/126478
Credit: @jaredwilder

READING CHOICES:
- The question explicitly asks for a sufficient, nontrivial condition rather than
  a minimal characterization and allows sigma to vanish away from x0.
- Model the time-integrated squared volatility along a diffusion X, but prove
  the condition for any real-valued stochastic process X; no SDE property is needed.
- Retain the initial positivity sigma(x0)>0, the convention X_0=x0,
  and a nonnegative coefficient sigma.
- The sufficient extra condition is a random weighted time modulus:
  |sigma(X_s)^2 - sigma(x0)^2| <= s^2*w_s for 0<=s<=t,
  with w_s nonnegative and its time integral having finite expectation.
- This is a genuinely pathwise condition, stronger than the question's
  marginal o(t^beta) moment hypothesis; it does not assume sigma bounded below.
- Include explicit time and sample integrability and measurability hypotheses
  so all Lebesgue integrals and the expectation are well-defined.
- The conclusion answers the reciprocal of bar-sigma-squared question by an
  explicit expectation upper bound, not just almost-sure convergence.
-/

open MeasureTheory
namespace OMA.S_mo_126478

noncomputable def timeEnergy {Ω : Type*} (σ : ℝ → ℝ) (X : ℝ → Ω → ℝ)
    (t : ℝ) (ω : Ω) : ℝ :=
  ∫ s in (0:ℝ)..t, (σ (X s ω)) ^ 2

noncomputable def timeWeight {Ω : Type*} (w : ℝ → Ω → ℝ)
    (t : ℝ) (ω : Ω) : ℝ :=
  ∫ s in (0:ℝ)..t, w s ω

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (σ : ℝ → ℝ) (X : ℝ → Ω → ℝ) (x0 t : ℝ) (w : ℝ → Ω → ℝ),
      0 < σ x0 → 0 < t →
      (∀ x, 0 ≤ σ x) →
      (∀ ω, X 0 ω = x0) →
      (∀ ω, IntervalIntegrable (fun s => (σ (X s ω))^2) volume 0 t) →
      (∀ ω, IntervalIntegrable (fun s => w s ω) volume 0 t) →
      (∀ ω s, s ∈ Set.Icc (0:ℝ) t → 0 ≤ w s ω) →
      (∀ ω s, s ∈ Set.Icc (0:ℝ) t →
        |(σ (X s ω))^2 - (σ x0)^2| ≤ s^2 * w s ω) →
      Measurable (timeEnergy σ X t) →
      Integrable (timeWeight w t) P →
      Integrable (fun ω => t / timeEnergy σ X t ω) P ∧
        (∫ ω, t / timeEnergy σ X t ω ∂P) ≤
          2 / (σ x0)^2 + (4*t/(σ x0)^4) * (∫ ω, timeWeight w t ω ∂P) := by
  sorry

end OMA.S_mo_126478
