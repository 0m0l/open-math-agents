import OMAStatements.S_mo_328550
import Mathlib

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open OMA.S_mo_328550

namespace OMA.R_mo_328550_R1

/-!
# Reduction R1 for `mo-328550`

The statement asks for a polynomial rate of divergence, in probability, of the least
eigenvalue of the integrated Brownian Gram matrix.  This is the open question of
MathOverflow 328550 (no answer to date), so it is neither proved nor refuted here.

We factor `OMA.S_mo_328550.main` through two ingredients:

* `H1`: the general limit-packaging lemma.  If a probability sequence is bounded
  above by `1` and eventually exceeds `1 - delta` for every `delta > 0`, then it
  converges to `1`.  This is a purely order/topology statement, provable in Lean
  (see the staged file for `H1`).
* `H2`: the open analytic core, stated in the equivalent eventual form: there is an
  exponent `a > 0` such that the rescaled eigenvalue is eventually larger than
  `1 - delta` in probability, for every `delta > 0`.

`main` combines `H1` and `H2` by rewriting the eventual concentration into the
`Tendsto` demanded by the original statement.
-/

/-- Limit-packaging lemma: a probability sequence with eventual lower bounds
`1 - delta` and a global upper bound `1` converges to `1`. -/
def H1 : Prop :=
  ∀ (a : ℝ), 0 < a →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → ℝ≥0 → Ω → ℝ),
    (∀ i, IsBrownianReal (W i) P) →
    iIndepFun (fun i ω t => W i t ω) P →
    ∀ ε : ℝ, 0 < ε →
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      1 - δ < (P {ω | ε < ((n + 1 : ℕ) : ℝ) ^ a * leastGramEigenvalue n W ω}).toReal) →
    Tendsto (fun n : ℕ =>
      (P {ω | ε < ((n + 1 : ℕ) : ℝ) ^ a * leastGramEigenvalue n W ω}).toReal)
      atTop (𝓝 1)

/-- Open analytic core: for some exponent `a > 0`, the rescaled least eigenvalue
eventually exceeds `1 - delta` in probability, for every `delta > 0`. -/
def H2 : Prop :=
  ∃ a : ℝ, 0 < a ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℕ → ℝ≥0 → Ω → ℝ),
      (∀ i, IsBrownianReal (W i) P) →
      iIndepFun (fun i ω t => W i t ω) P →
      ∀ ε : ℝ, 0 < ε →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
        1 - δ < (P {ω | ε < ((n + 1 : ℕ) : ℝ) ^ a * leastGramEigenvalue n W ω}).toReal

theorem main : H1 → H2 → type_of% @OMA.S_mo_328550.main := by
  intro h1 h2
  obtain ⟨a, ha, h2'⟩ := h2
  refine ⟨a, ha, ?_⟩
  intro Ω hmΩ P hP W hB hI ε hε
  exact @h1 a ha Ω hmΩ P hP W hB hI ε hε
    (@h2' Ω hmΩ P hP W hB hI ε hε)

end OMA.R_mo_328550_R1
