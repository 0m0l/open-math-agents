import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The L¹ endpoint for zero-Dirichlet Poisson solutions on a ball

Source: https://mathoverflow.net/questions/369940
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The gradient has weak exponent d/(d-1), including weak L² in dimension
two. The solution has weak exponent d/(d-2) above dimension two and an
exponential integrability estimate in dimension two. A smooth
concentrating sequence shows the failure of a uniform strong gradient
estimate at the critical exponent.
-/

namespace OMA.S_mo_369940

open MeasureTheory Filter
open scoped ContDiff ENNReal Topology

noncomputable section

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

def unitBall (d : ℕ) : Set (Point d) := Metric.ball 0 1

def innerBall (d : ℕ) : Set (Point d) := Metric.ball 0 (1 / 2)

def testFunction {d : ℕ} (φ : Point d → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ IsCompact (tsupport φ) ∧ tsupport φ ⊆ unitBall d

def zeroTraceGradient {d : ℕ} (u : Point d → ℝ) (g : Point d → Point d) : Prop :=
  IntegrableOn u (unitBall d) ∧ IntegrableOn g (unitBall d) ∧
    ∃ v : ℕ → Point d → ℝ, (∀ n, testFunction (v n)) ∧
      Tendsto (fun n : ℕ =>
        ∫ x in unitBall d, |v n x - u x| + ‖gradient (v n) x - g x‖)
        atTop (𝓝 0)

def dirichletSolution {d : ℕ} (u f : Point d → ℝ) (g : Point d → Point d) : Prop :=
  zeroTraceGradient u g ∧ IntegrableOn f (unitBall d) ∧
    ∀ φ : Point d → ℝ, testFunction φ →
      (∫ x in unitBall d, f x * φ x) = -(∫ x in unitBall d, fderiv ℝ φ x (g x))

def weakLpBound {d : ℕ} (s : Set (Point d)) (v : Point d → ℝ) (p K : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    ENNReal.ofReal t * (volume {x : Point d | x ∈ s ∧ t < |v x|}) ^ p⁻¹
      ≤ ENNReal.ofReal K

def forcingNorm {d : ℕ} (f : Point d → ℝ) : ℝ :=
  ∫ x in unitBall d, |f x|

theorem main :
    (∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 0 < C ∧
      ∀ (u f : Point d → ℝ) (g : Point d → Point d), dirichletSolution u f g →
        (d = 1 → ∀ᵐ x ∂(volume.restrict (innerBall d)),
          |u x| + ‖g x‖ ≤ C * forcingNorm f) ∧
        (2 ≤ d →
          weakLpBound (innerBall d) (fun x => ‖g x‖) ((d : ℝ) / (d - 1 : ℝ))
            (C * forcingNorm f)) ∧
        (2 < d →
          weakLpBound (innerBall d) u ((d : ℝ) / (d - 2 : ℝ)) (C * forcingNorm f)) ∧
        (d = 2 → 0 < forcingNorm f →
          (∫⁻ x in innerBall d, ENNReal.ofReal
            (Real.exp (|u x| / (C * forcingNorm f)))) ≤ ENNReal.ofReal C)) ∧
    (∀ d : ℕ, 2 ≤ d → ∀ M : ℝ, 0 < M →
      ∃ (u f : Point d → ℝ) (g : Point d → Point d),
        testFunction u ∧ dirichletSolution u f g ∧
        ENNReal.ofReal (M * forcingNorm f) <
          eLpNorm g (ENNReal.ofReal ((d : ℝ) / (d - 1 : ℝ)))
            (volume.restrict (innerBall d))) := by
  sorry

end

end OMA.S_mo_369940
