import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Compactness of the cubic-drift diffusion semigroup on every weighted Lᵖ

Source: https://mathoverflow.net/questions/299043
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The generator ∂² − a x³ ∂ has speed density exp(−a x⁴/4) up to
normalization. Thus a=1 gives the displayed generator and a=2 gives the
density in the final paragraph of the source, with its corresponding
generator. Compactness holds for both and for all a>0.
-/

namespace OMA.S_mo_299043

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

def speedMeasure (a : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-a * x ^ 4 / 4)))

def applyKernel (μ : Measure ℝ) (K : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, K t x y * u y ∂μ

def IsDiffusionKernel (a : ℝ) (K : ℝ → ℝ → ℝ → ℝ) : Prop :=
  let μ := speedMeasure a
  (∀ t : ℝ, 0 < t →
    Continuous (fun xy : ℝ × ℝ => K t xy.1 xy.2) ∧
      (∀ x y, 0 ≤ K t x y ∧ K t x y = K t y x) ∧
      (∀ x, Integrable (K t x) μ ∧ (∫ y, K t x y ∂μ) = 1)) ∧
  (∀ s t : ℝ, 0 < s → 0 < t → ∀ x z,
    K (s + t) x z = ∫ y, K s x y * K t y z ∂μ) ∧
  (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Tendsto
      (fun t : ℝ => lpNorm
        (fun x => (applyKernel μ K t φ x - φ x) / t -
          (deriv (deriv φ) x - a * x ^ 3 * deriv φ x)) 2 μ)
      (𝓝[Ioi 0] (0 : ℝ)) (𝓝 0))

theorem main :
    ∀ a : ℝ, 0 < a →
      ∃ K : ℝ → ℝ → ℝ → ℝ, IsDiffusionKernel a K ∧
        let μ := speedMeasure a
        ∀ (t : ℝ), 0 < t →
          ∀ p : ℝ≥0∞, 1 ≤ p →
            (∀ u, MemLp u p μ → MemLp (applyKernel μ K t u) p μ) ∧
            ∀ f : ℕ → ℝ → ℝ, (∀ n, MemLp (f n) p μ) →
              (∃ B : ℝ, ∀ n, lpNorm (f n) p μ ≤ B) →
              ∃ σ : ℕ → ℕ, StrictMono σ ∧
                ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
                  lpNorm (applyKernel μ K t (f (σ i)) -
                    applyKernel μ K t (f (σ j))) p μ < ε := by
  sorry

end

end OMA.S_mo_299043
