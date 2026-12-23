import Mathlib

/-!
# Equivalence of two non-degenerate Gaussian measures on Banach space

Source: https://mathoverflow.net/questions/196500
Credit: @Aryan-Poonacha
The motivation of this question is to show that two probabilities on 
$C_{0}^{n}(0,1)$ (the space of continuous $\mathbb R^{n}$ valued process
on $[0,1]$ starting from zero) induced by two non-degenerate $n$ dimensional Brownian
motions $W_{1}$ and $W_{2}$ are equivalent to each other.
No. I read the question, including its edit, and the displayed comments on
2026-11-29 UTC. There was no accepted answer. Nate Eldredge and Martin Hairer
(2015-02-14) explained that different covariance can give mutually singular
laws because the covariance is recoverable from a path. The question itself
gives the quadratic-variation argument for the correlated pair. Only the Lean
formalization is this submission's own. The theorem refutes general equivalence;
it does not state the separate singularity assertion for every correlation.
The laws are on continuous paths from zero on [0,1] with their Borel sets.
A positive definite covariance per unit time is allowed, as in the source example.
-/

namespace OMA.S_mo_196500

open MeasureTheory
open scoped BigOperators

abbrev Time := ↥(Set.Icc (0 : ℝ) 1)

abbrev Paths (n : ℕ) :=
  {p : ContinuousMap Time (Fin n → ℝ) // p ⟨0, le_rfl, zero_le_one⟩ = 0}

noncomputable instance pathsMeasurableSpace (n : ℕ) : MeasurableSpace (Paths n) :=
  borel (Paths n)

def BrownianLaw {n : ℕ} (μ : Measure (Paths n)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef ∧
      ∀ (k : ℕ) (t : Fin k → Time) (a : Fin k → Fin n → ℝ),
        Measure.map (fun p : Paths n =>
          ∑ i : Fin k, ∑ j : Fin n, a i j * p.val (t i) j) μ =
        ProbabilityTheory.gaussianReal 0
          (Real.toNNReal (∑ i : Fin k, ∑ l : Fin k,
            min (t i : ℝ) (t l : ℝ) *
              (∑ j : Fin n, ∑ h : Fin n, a i j * Q j h * a l h)))

theorem main : ¬ (∀ (n : ℕ), 0 < n →
    ∀ μ ν : Measure (Paths n), BrownianLaw μ → BrownianLaw ν →
      ∀ E : Set (Paths n), MeasurableSet E → (μ E = 0 ↔ ν E = 0)) := by
  sorry

end OMA.S_mo_196500
