import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Optimal decay exponents for fractional Burgers rarefaction waves

Source: Tuoc Phan and Atanas G. Stefanov, https://arxiv.org/abs/2610.42125.
Remark 1.2 asks whether the logarithmic factor in the upper bounds of
Theorem 1.1, equation (1.5), is necessary.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_2610_42125

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

noncomputable section

/-- The profile in (1.2), with the Riemann step (1.4) at time zero. -/
def rarefaction (uMinus uPlus t x : ℝ) : ℝ :=
  if t = 0 then (if x < 0 then uMinus else uPlus)
  else if x ≤ uMinus * t then uMinus
  else if uPlus * t ≤ x then uPlus
  else x / t

/-- The distribution-function quasi-norm in (1.3). -/
def weakLorentzNorm (q : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ level : Ioi (0 : ℝ),
    ENNReal.ofReal (level : ℝ) * (volume {x | (level : ℝ) < |f x|}) ^ (1 / q)

/-- The symmetric difference representation (2.7). The denominator
normalizes the Fourier symbol to `|ξ| ^ α` in angular frequency. -/
def fractionalLaplacian (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y in Ioi (0 : ℝ), (2 * f x - f (x + y) - f (x - y)) / y ^ (1 + α)) /
    (∫ y in Ioi (0 : ℝ), 2 * (1 - Real.cos y) / y ^ (1 + α))

/-- The bounded classical solution of (1.1) with the initial trace and
positive-time regularity of Theorem 2.1. The local strong trace and
the uniform supremum bound also imply the weak-* trace. -/
def IsBurgersSolution (α : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (u 0 =ᵐ[volume] u₀) ∧
  ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ (univ : Set ℝ)) ∧
  (∀ t > 0, eLpNorm (u t) ⊤ volume ≤ eLpNorm u₀ ⊤ volume) ∧
  (∀ τ T : ℝ, 0 < τ → τ < T → ∀ n : ℕ,
    ∃ M : ℝ, ∀ z : ℝ × ℝ, z.1 ∈ Icc τ T →
      ‖iteratedFDeriv ℝ n (Function.uncurry u) z‖ ≤ M) ∧
  (∀ R : ℝ, 0 < R → ∀ r : ℝ≥0∞, 1 ≤ r → r < ⊤ →
    Tendsto (fun t => eLpNorm (fun x => u t x - u₀ x) r
      (volume.restrict (Icc (-R) R))) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
  (∀ t > 0, ∀ x : ℝ,
    deriv (fun s => u s x) t + fractionalLaplacian α (u t) x +
      u t x * deriv (u t) x = 0)

/-- The log-free estimate in the open question following (1.5). The
constant is uniform in time and in the initial datum at fixed parameters. -/
theorem main :
    ∀ (α uMinus uPlus : ℝ), α ∈ Ioo (1 : ℝ) 2 → uMinus < uPlus →
    ∀ p : ℝ≥0∞, ENNReal.ofReal (1 / (α - 1)) < p →
    ∃ C : ℝ, 0 < C ∧ ∀ (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      MemLp u₀ ⊤ volume →
      let v₀ := fun x => u₀ x - rarefaction uMinus uPlus 0 x
      let W := weakLorentzNorm (1 / (α - 1)) v₀
      let P := eLpNorm v₀ p volume
      MemLp v₀ p volume → W < ⊤ → IsBurgersSolution α u₀ u →
      let δ := (α - 1 - (p⁻¹).toReal) / α
      let D := fun t => eLpNorm (fun x => u t x - rarefaction uMinus uPlus t x) p volume
      (∀ t ≥ 0, D t ≤ ENNReal.ofReal (C * (1 + t) ^ (-δ)) * (1 + P + W)) ∧
      (∀ t ≥ 1, D t ≤ ENNReal.ofReal (C * (1 + t) ^ (-δ)) * (1 + W)) := by
  sorry

end

end OMA.S_arxiv_2610_42125
