import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# A sufficient density condition for weighted Sobolev compactness

Source: https://mathoverflow.net/questions/433042
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

One sufficient condition is a product of positive, smooth, even
coordinate densities whose negative logarithmic derivatives tend to
infinity on the positive half-line. This covers, for example, Gaussian
densities. The domain uses weak derivatives of exactly the given order.
Compactness is stated for bounded sequences using an Lᵖ-Cauchy subsequence.
-/

namespace OMA.S_mo_433042

open Filter MeasureTheory
open scoped BigOperators ContDiff ENNReal

noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def productDensity {d : ℕ} (ρ : Fin d → ℝ → ℝ) : Measure (Space d) :=
  volume.withDensity (fun x => ENNReal.ofReal (∏ i, ρ i (x i)))

/-- The lists of coordinate directions range over all multi-indices of order k. -/
def IsWeightedSobolev {d k : ℕ} (p : ℝ) (μ : Measure (Space d))
    (u : Space d → ℝ) (g : (Fin k → Fin d) → Space d → ℝ) : Prop :=
  MemLp u (ENNReal.ofReal p) μ ∧
    ∀ a : Fin k → Fin d, MemLp (g a) (ENNReal.ofReal p) μ ∧
      ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, u x * iteratedFDeriv ℝ k φ x (fun j => EuclideanSpace.single (a j) 1)) =
          (-1 : ℝ) ^ k * (∫ x, g a x * φ x)

theorem main :
    ∀ (d k : ℕ) (p : ℝ), 0 < d → 1 ≤ k → 1 ≤ p →
      ∀ ρ : Fin d → ℝ → ℝ,
        (∀ i, ContDiff ℝ ∞ (ρ i) ∧ (∀ t, 0 < ρ i t) ∧ Function.Even (ρ i) ∧
          Integrable (ρ i) ∧ (∫ t, ρ i t) = 1 ∧
          Tendsto (fun t => -deriv (Real.log ∘ ρ i) t) atTop atTop) →
        let μ := productDensity ρ
        ∀ (u : ℕ → Space d → ℝ) (g : ℕ → (Fin k → Fin d) → Space d → ℝ),
          (∀ j, IsWeightedSobolev p μ (u j) (g j)) →
          (∃ C : ℝ, ∀ j,
            lpNorm (u j) (ENNReal.ofReal p) μ ≤ C ∧
              ∀ a, lpNorm (g j a) (ENNReal.ofReal p) μ ≤ C) →
          ∃ σ : ℕ → ℕ, StrictMono σ ∧
            ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
              lpNorm (u (σ i) - u (σ j)) (ENNReal.ofReal p) μ < ε := by
  sorry

end

end OMA.S_mo_433042
