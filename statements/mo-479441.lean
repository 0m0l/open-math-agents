import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-!
# Gaussian law of the Fourier cutoff stochastic integral

Source: https://mathoverflow.net/questions/479441
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

We use finite projections in the real orthonormal Fourier basis.
Deterministic Itô integration is expressed by the limit of dyadic
Brownian increment sums. Each nonzero frequency has the cutoff
Gaussian free field law. With the literal cutoff from the paper
the constant mode of the stochastic integral is zero. The full
cutoff law includes that mode if it is selected.
-/

namespace OMA.S_mo_479441

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff NNReal

noncomputable section

def step (T : ℝ) (n : ℕ) : ℝ := T / ((2 ^ n : ℕ) : ℝ)

def increment {Ω : Type} {m : ℕ} (B : Fin m → ℝ → Ω → ℝ)
    (T : ℝ) (n : ℕ) (ij : Fin m × Fin (2 ^ n)) (outcome : Ω) : ℝ :=
  B ij.1 (((ij.2.val : ℝ) + 1) * step T n) outcome -
    B ij.1 ((ij.2.val : ℝ) * step T n) outcome

def cutoff (ρ : ℝ → ℝ) (r t : ℝ) : ℝ :=
  if t = 0 then (if r = 0 then ρ 0 else 0) else ρ (r / t)

def integratorWeight (ρ : ℝ → ℝ) (r t : ℝ) : ℝ :=
  Real.sqrt (deriv (fun u => cutoff ρ r u ^ 2) t) / Real.sqrt (1 + r ^ 2)

def integralSum {Ω : Type} {m : ℕ} (B : Fin m → ℝ → Ω → ℝ)
    (ρ : ℝ → ℝ) (r : Fin m → ℝ) (T : ℝ) (n : ℕ) (outcome : Ω) (i : Fin m) : ℝ :=
  ∑ j : Fin (2 ^ n),
    integratorWeight ρ (r i) ((j.val : ℝ) * step T n) * increment B T n (i, j) outcome

def cutoffLaw {m : ℕ} (ρ : ℝ → ℝ) (r : Fin m → ℝ) (T : ℝ) :
    Measure (Fin m → ℝ) :=
  Measure.map (fun x : Fin m → ℝ => fun i => cutoff ρ (r i) T * x i)
    (Measure.pi (fun i : Fin m => gaussianReal 0 (((1 + r i ^ 2)⁻¹ : ℝ).toNNReal)))

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (m : ℕ) (B : Fin m → ℝ → Ω → ℝ) (ρ : ℝ → ℝ) (r : Fin m → ℝ) (T : ℝ),
      0 < T → (∀ i, 0 ≤ r i) →
      ContDiff ℝ ∞ ρ → HasCompactSupport ρ → ρ 0 = 1 →
      (∀ x : ℝ, 0 ≤ x → 0 ≤ ρ x) → AntitoneOn ρ (Ici 0) →
      (∀ n : ℕ, iIndepFun (increment B T n) μ ∧
        ∀ ij, Measurable (increment B T n ij) ∧
          Measure.map (increment B T n ij) μ = gaussianReal 0 ((step T n).toNNReal)) →
      ∃ Y : Ω → Fin m → ℝ, AEMeasurable Y μ ∧
        TendstoInMeasure μ (integralSum B ρ r T) atTop Y ∧
        Measure.map Y μ = Measure.pi (fun i : Fin m => gaussianReal 0
          ((if r i = 0 then 0 else cutoff ρ (r i) T ^ 2 / (1 + r i ^ 2)).toNNReal)) ∧
        (Measure.map Y μ = cutoffLaw ρ r T ↔ ∀ i, 0 < r i) := by
  sorry

end

end OMA.S_mo_479441
