import Mathlib

/-!
# Local dimension of measures

Source: https://mathoverflow.net/questions/406471
Asked by user119197. Formalization credit: @evnsnclr.

This is the first identity in the question. For a Borel probability measure on
Euclidean space, the essential infimum of the lower local dimension equals the
infimum of the Hausdorff dimensions of sets of positive mass.
Not stated here: the full-mass Hausdorff identity and both packing-dimension
identities are separate parts of the question.

The opening sentence specifies a Borel probability measure in ℝⁿ, represented
by a probability measure on `EuclideanSpace ℝ (Fin n)` with its Borel structure.
The local-dimension formula uses open metric balls for B(x,r) and takes r to zero
through positive radii. For 0 < r < 1 the quotient is nonnegative, so the lower
limit is taken in the extended nonnegative reals. A zero-mass ball gives +∞,
using log 0 = −∞ in that quotient. For μ-almost every center, all balls of
positive radius have positive mass.
The essential infimum is with respect to μ, the measure whose local dimension
is being computed. The first identity ranges over E with μ(E) > 0 without a
measurability qualifier, so μ(E) uses the outer measure on arbitrary sets.

Yuval Peres points to Billingsley's lemma for this identity.
https://mathoverflow.net/a/406994

Numerical controls in ℝ used radii 10⁻², 10⁻⁴, 10⁻⁸ and 10⁻¹⁶.
The quotient for a Dirac mass was zero at its atom and +∞ off its support
at the sampled point 1, with the atom at 0. The essential infimum and
the dimension of the positive-mass singleton are both zero.
For the uniform law on [0,1], the ratios at 1/2 increased from about 0.849 to
0.981, consistent with local dimension 1 throughout (0,1) and infimum 1
for the dimensions of positive-mass sets. With one quarter of the mass
moved to an atom at −1, the sampled ratios at the atom fell from about 0.301
to 0.038, consistent with essential infimum zero and a positive-mass singleton.
-/

namespace OMA.S_mo_406471

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable def lowerLocalDimension {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  (𝓝[>] (0 : ℝ)).liminf fun r =>
    let mass := μ (Metric.ball x r)
    if mass = 0 then ⊤ else ENNReal.ofReal (Real.log mass.toReal / Real.log r)

theorem main :
    ∀ (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ],
      essInf (lowerLocalDimension μ) μ =
        ⨅ (E : Set (EuclideanSpace ℝ (Fin n))) (_ : 0 < μ E), dimH E := by
  sorry

end OMA.S_mo_406471
