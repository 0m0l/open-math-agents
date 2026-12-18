import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Pareto
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic

/-! A stable limit for the stochastic gradients in https://mathoverflow.net/questions/450707. -/

namespace OMA.S_mo_450707

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

abbrev rate : ℝ := 3 / 4

def pareto : Measure ℝ := paretoMeasure 1 rate

instance : IsProbabilityMeasure pareto :=
  isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num [rate])

def scale (n : ℕ) : ℝ := (n : ℝ) ^ (4 / 3 : ℝ)

def osc (t x : ℝ) : ℂ := Complex.exp ((↑(t * x) : ℂ) * Complex.I) - 1

def ker (t x : ℝ) : ℂ := x ^ (-(rate + 1)) • osc t x

def exponent (t : ℝ) : ℂ := rate • ∫ x in Ioi 0, ker t x

/-- The law of a fair sign. -/
def fair : Measure ℝ :=
  bernoulliMeasure 1 (-1) (⟨1 / 2, by constructor <;> norm_num⟩ : Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure fair := by unfold fair; infer_instance

def coordLaw (j : Fin 3) : Measure ℝ := if j = 0 then pareto else fair

instance (j : Fin 3) : IsProbabilityMeasure (coordLaw j) := by
  unfold coordLaw
  split <;> infer_instance

abbrev Sample := ℕ → Fin 3 → ℝ

def P : Measure Sample := Measure.infinitePi (fun _ : ℕ => Measure.infinitePi coordLaw)

instance : IsProbabilityMeasure P := by unfold P; infer_instance

def sign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

def X (k : ℕ) (ω : Sample) : ℝ := Real.sqrt (ω k 0) * sign (ω k 1)

def residual (k : ℕ) (ω : Sample) : ℝ := sign (ω k 2)

def gradient (k : ℕ) (ω : Sample) : ℝ := X k ω ^ 2 + X k ω * residual k ω

def normalized (f : ℕ → Sample → ℝ) (n : ℕ) (ω : Sample) : ℝ :=
  (scale n)⁻¹ * ∑ k ∈ Finset.range n, f k ω

/-- A nondegenerate strictly stable law of index three quarters. -/
def StrictStable (ν : Measure ℝ) : Prop :=
  (∀ x : ℝ, ν ≠ Measure.dirac x) ∧
    ∀ (a b t : ℝ), 0 < a → 0 < b →
      charFun ν (a * t) * charFun ν (b * t) =
        charFun ν ((a ^ rate + b ^ rate) ^ (4 / 3 : ℝ) * t)

/-- At slope error one, the normalized gradients converge to a strictly
three-quarter-stable law. The feature square has Pareto rate three quarters
and the residual has the centered, nonconstant fair-sign law. -/
def ParetoExample : Prop :=
    (∀ k, Integrable (X k) P ∧ (∫ ω, X k ω ∂P) = 0 ∧
      P.map (fun ω => X k ω ^ 2) = pareto ∧
      P.map (residual k) = fair ∧ (∫ ω, residual k ω ∂P) = 0) ∧
    iIndepFun (fun k ω => (X k ω, residual k ω)) P ∧
    (∀ k, P.map (fun ω => (X k ω, residual k ω)) =
      P.map (fun ω => (X 0 ω, residual 0 ω))) ∧
    ((fun ω k => X k ω) ⟂ᵢ[P] (fun ω k => residual k ω)) ∧
    ∃ ν : ProbabilityMeasure ℝ, StrictStable ν ∧
      (∀ t, charFun (ν : Measure ℝ) t = Complex.exp (exponent t)) ∧
      TendstoInDistribution (normalized gradient) atTop (fun x : ℝ => x)
        (fun _ => P) (ν : Measure ℝ)


/-- The characteristic function of a symmetric stable law of unit scale. -/
def UnitStable (α : ℝ) (μ : Measure ℝ) : Prop :=
  ∀ t : ℝ, charFun μ t = (Real.exp (- (|t| ^ α)) : ℝ)

/-- The Laplace transform of a probability law concentrated on the nonnegative reals. -/
def laplace (μ : Measure ℝ) (s : ℝ) : ℝ := ∫ x, Real.exp (-s * x) ∂μ

/-- The Gaussian moment in the Laplace exponent of the limit of the squared features. -/
def squareConstant (α : ℝ) : ℝ :=
  ∫ z : ℝ, (Real.sqrt 2 * |z|) ^ α ∂gaussianReal 0 1

/-- The reciprocal power normalization, applied to a sum of the first n observations. -/
def powerSum {Ω : Type*} (β : ℝ) (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ((n : ℝ) ^ (1 / β))⁻¹ * ∑ k ∈ Finset.range n, f k ω

/-- For fixed slope error, the quadratic term transfers its limit to the gradient
at any normalization that makes the product term negligible in probability.
For a scale-one symmetric stable feature, the limit at nonzero slope error is
a rescaled positive stable law of index α/2. At zero slope error, the fair-sign
residual gives the original symmetric stable law with index α. -/
theorem main : ParetoExample ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (p : Measure Ω) [IsProbabilityMeasure p]
      (X E : ℕ → Ω → ℝ) (a : ℕ → ℝ) (d : ℝ) (ν : ProbabilityMeasure ℝ),
      (∀ k, Measurable (X k)) → (∀ k, Measurable (E k)) →
      (∃ C : ℝ, ∀ k, Integrable (fun ω => X k ω * E k ω) p ∧
        (∫ ω, |X k ω * E k ω| ∂p) ≤ C) →
      Tendsto (fun n : ℕ => (n : ℝ) * |a n|) atTop (𝓝 0) →
      (TendstoInDistribution
        (fun n ω => a n * ∑ k ∈ Finset.range n, (d * X k ω ^ 2 + X k ω * E k ω))
        atTop id (fun _ => p) (ν : Measure ℝ) ↔
       TendstoInDistribution
        (fun n ω => a n * ∑ k ∈ Finset.range n, d * X k ω ^ 2)
        atTop id (fun _ => p) (ν : Measure ℝ))) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (p : Measure Ω) [IsProbabilityMeasure p]
      (X E : ℕ → Ω → ℝ) (α : ℝ) (μ η : ProbabilityMeasure ℝ),
      1 < α → α < 2 → UnitStable α μ →
      (∀ k, Measurable (X k)) → (∀ k, Measurable (E k)) →
      (∀ k, Integrable (X k) p) → (∀ k, Integrable (E k) p) →
      (∀ k, p.map (fun ω => (X k ω, E k ω)) = (μ : Measure ℝ).prod η) →
      iIndepFun (fun k ω => (X k ω, E k ω)) p →
      ∃ ν : ProbabilityMeasure ℝ,
        0 < squareConstant α ∧
        (∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x) ∧
        (∀ s : ℝ, 0 < s →
          laplace ν s = Real.exp (-(squareConstant α * s ^ (α / 2)))) ∧
        (∀ d : ℝ, d ≠ 0 →
          TendstoInDistribution
            (powerSum (α / 2) (fun k ω => d * X k ω ^ 2 + X k ω * E k ω))
            atTop (fun x : ℝ => d * x) (fun _ => p) (ν : Measure ℝ)) ∧
        ((η : Measure ℝ) = fair →
          TendstoInDistribution (powerSum α (fun k ω => X k ω * E k ω))
            atTop id (fun _ => p) (μ : Measure ℝ))) := by sorry

end
end OMA.S_mo_450707
