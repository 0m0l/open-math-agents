import Mathlib

/-!
# Weak Borel extension of the Fremlin–Talagrand Gaussian law

The question asks whether the Fremlin–Talagrand cylindrical Gaussian law on
real ℓ∞ extends to the Borel σ-algebra for the weak topology induced by its
full continuous dual. We specify the cylindrical law by all its linear
marginals. The coordinate variables have independent centered normal laws
with variance `1 / (2 * log (n + 2))`, as in Talagrand's example following
Proposition 18 of *Mesures gaussiennes sur un espace localement convexe*.
For a continuous linear functional, the variance is the sum of those
variances weighted by its squared values on the coordinate vectors. The
part of the functional annihilating c₀ makes zero contribution.

Source: https://mathoverflow.net/questions/507357
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_507357

open MeasureTheory ProbabilityTheory
open scoped NNReal

abbrev BoundedSequences := lp (fun _ : ℕ ↦ ℝ) ⊤

abbrev WeakSequences := WeakSpace ℝ BoundedSequences

noncomputable local instance : MeasurableSpace WeakSequences := borel WeakSequences

/-- The variance of the cylindrical law along a continuous linear functional. -/
noncomputable def marginalVariance (f : BoundedSequences →L[ℝ] ℝ) : ℝ≥0 :=
  Real.toNNReal (∑' n : ℕ, (f (lp.single ⊤ n 1)) ^ 2 / (2 * Real.log (n + 2)))

theorem main :
    ∃ μ : Measure WeakSequences, IsProbabilityMeasure μ ∧
      ∀ f : BoundedSequences →L[ℝ] ℝ,
        Measure.map (fun x ↦ f ((toWeakSpace ℝ BoundedSequences).symm x)) μ =
          gaussianReal 0 (marginalVariance f) := by
  sorry

end OMA.S_mo_507357
