import Mathlib

/-!
# Anticoncentration for a Gaussian random walk with state-dependent step sizes

Source: https://mathoverflow.net/questions/476168
Credit: Sudharsan Rajendiran

Let Y_1, Y_2, ... be independent standard Gaussian random variables and let σ : ℝ → [1,2].
Define X_0 = 0 and X_N = ∑_{j=1}^N σ(X_{j-1}) Y_j, i.e. X_{N+1} = X_N + σ(X_N) Y_{N+1}.
The asker notes N ≤ E X_N^2 ≤ 4N and asks whether one can show the anticoncentration bound
P(X_N ∈ [-1,1]) ≤ C N^(-1/2) with a constant C independent of σ. This file states that the
bound holds (the direction the question hopes for).

Conventions: the probability space is an arbitrary probability space; the Y_j are indexed by
all natural numbers (Y_0 is unused), mutually independent, each with law gaussianReal 0 1.
σ is assumed measurable (implicit in the source, so that X_N is a random variable).
C is a single real constant working for every probability space, every such Y, every σ and
every N ≥ 1. Probabilities are measures of events (in ENNReal), compared with ofReal.
-/

namespace OMA.S_mo_476168

/-- The walk X_0 = 0, X_{n+1} = X_n + σ(X_n) Y_{n+1}. -/
noncomputable def X {Ω : Type} (σ : ℝ → ℝ) (Y : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun ω => X σ Y n ω + σ (X σ Y n ω) * Y (n + 1) ω

theorem main :
    ∃ C : ℝ, ∀ (Ω : Type) [MeasureTheory.MeasureSpace Ω]
      [MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ω)]
      (Y : ℕ → Ω → ℝ),
      ProbabilityTheory.iIndepFun Y (MeasureTheory.volume : MeasureTheory.Measure Ω) →
      (∀ j, (MeasureTheory.volume : MeasureTheory.Measure Ω).map (Y j) =
        ProbabilityTheory.gaussianReal 0 1) →
      ∀ σ : ℝ → ℝ, Measurable σ → (∀ x, σ x ∈ Set.Icc (1 : ℝ) 2) →
      ∀ N : ℕ, 1 ≤ N →
        (MeasureTheory.volume : MeasureTheory.Measure Ω)
          {ω | X σ Y N ω ∈ Set.Icc (-1 : ℝ) 1} ≤ ENNReal.ofReal (C / Real.sqrt N) := by
  sorry

end OMA.S_mo_476168
