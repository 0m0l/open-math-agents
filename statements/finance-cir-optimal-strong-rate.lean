import Mathlib

/-!
LeftToSolve finance-cir-optimal-strong-rate
Source: https://arxiv.org/abs/1702.08761
Credit: @asieke
-/

namespace OMA.S_finance_cir_optimal_strong_rate

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

/-- `I` is the Ito integral of `H` against `W` over `[s, t]`: the limit in probability of the
left-point Riemann sums along the uniform partitions of `[s, t]` (for adapted integrands with
continuous paths this is the usual characterisation of the Ito integral). -/
def IsItoIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (H W : ℝ≥0 → Ω → ℝ)
    (s t : ℝ≥0) (I : Ω → ℝ) : Prop :=
  TendstoInMeasure P
    (fun (n : ℕ) ω => ∑ k ∈ Finset.range (n + 1),
      H (s + k * ((t - s) / (n + 1))) ω *
        (W (s + (k + 1) * ((t - s) / (n + 1))) ω - W (s + k * ((t - s) / (n + 1))) ω))
    atTop I

/-- `X` is a nonnegative strong solution, driven by `W`, of
`dX = (a - b X) dt + σ √X dW`, `X 0 = x`: it is nonnegative with continuous paths, every `X t`
is almost surely a Borel functional of the path of `W` up to time `t`, and the integral
equation holds between any two times. -/
structure IsCIRSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (a b σ x : ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop where
  measurable : ∀ t, Measurable (X t)
  nonneg : ∀ t ω, 0 ≤ X t ω
  continuous : ∀ ω, Continuous fun t => X t ω
  strong : ∀ t, ∃ g : (Set.Iic t → ℝ) → ℝ, Measurable g ∧
    X t =ᵐ[P] fun ω => g fun r => W r ω
  initial : ∀ᵐ ω ∂P, X 0 ω = x
  equation : ∀ s t, s ≤ t → ∃ I : Ω → ℝ,
    IsItoIntegral P (fun r ω => √(X r ω)) W s t I ∧
      ∀ᵐ ω ∂P, X t ω = X s ω + (∫ r in (s : ℝ)..t, (a - b * X r.toNNReal ω)) + σ * I ω

/-- The minimal `L¹` error `e(N)` for the approximation of `X T` by Borel functions of
`W (T/N), W (2T/N), …, W T`. -/
noncomputable def minimalError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N : ℕ) : ℝ≥0∞ :=
  ⨅ φ : {φ : (Fin N → ℝ) → ℝ // Measurable φ},
    ∫⁻ ω, ENNReal.ofReal |X T ω - φ.1 fun i => W (((i : ℕ) + 1) * T / N) ω| ∂P

/-- The remaining case of the Hefter-Jentzen conjecture, `ν = 2a/σ² ∈ (1/2, 2]`: the minimal
error is bounded by `C N ^ (-min ν 1 + ε)` for every `ε > 0`. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ) (hWm : ∀ t, Measurable (W t)) (hW : IsBrownianReal W P)
    (T : ℝ≥0) (a b σ x : ℝ) (hT : 0 < T) (ha : 0 < a) (hb : 0 ≤ b) (hσ : 0 < σ) (hx : 0 < x)
    (hν₁ : 1 / 2 < 2 * a / σ ^ 2) (hν₂ : 2 * a / σ ^ 2 ≤ 2)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsCIRSolution P W a b σ x X)
    (ε : ℝ) (hε : 0 < ε),
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      minimalError P W X T N ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-min (2 * a / σ ^ 2) 1 + ε)) := by
  sorry

end OMA.S_finance_cir_optimal_strong_rate
