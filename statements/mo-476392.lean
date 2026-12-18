import Mathlib

/-!
# Attainment by a Lipschitz Kantorovich potential

Source [MathOverflow 476392](https://mathoverflow.net/questions/476392).

The question asks for settings where the dual optimum is attained by a
Lipschitz potential and for a bound on its Lipschitz constant. The setting
here is two Borel probability measures with finite first moments on
Euclidean space and a nonnegative Lipschitz cost on the product. The optimal
cost is the infimum of integrals over measures with the given marginals.
Finite first moments ensure that the cost is integrable for every coupling.

The potential is on the second marginal. Its c-transform at x is the
infimum of c(x,y) minus the potential at y over all y. Under this convention
the two marginal integrals are added in the dual objective, correcting the
sign in the displayed objective of the post. The lower bound condition
makes the transform a real-valued infimum at every x. Both potentials
are required to have Lipschitz constant at most that of the cost.
-/

namespace OMA.S_mo_476392

open MeasureTheory
open scoped NNReal

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def IsCoupling {d : ℕ} (μ ν : Measure (Space d)) (π : Measure (Space d × Space d)) : Prop :=
  Measure.map Prod.fst π = μ ∧ Measure.map Prod.snd π = ν

noncomputable def transportCost {d : ℕ} (c : Space d × Space d → ℝ)
    (μ ν : Measure (Space d)) : ℝ :=
  sInf {r : ℝ | ∃ π : Measure (Space d × Space d),
    IsCoupling μ ν π ∧ Integrable c π ∧ r = ∫ z, c z ∂π}

noncomputable def cTransform {d : ℕ} (c : Space d × Space d → ℝ)
    (φ : Space d → ℝ) (x : Space d) : ℝ :=
  sInf (Set.range fun y => c (x, y) - φ y)

theorem main :
    ∀ (d : ℕ) (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (c : Space d × Space d → ℝ) (L : ℝ≥0),
      Integrable (fun x : Space d => ‖x‖) μ →
      Integrable (fun x : Space d => ‖x‖) ν →
      (∀ z, 0 ≤ c z) → LipschitzWith L c →
      ∃ φ : Space d → ℝ,
        (∀ x, BddBelow (Set.range fun y => c (x, y) - φ y)) ∧
        LipschitzWith L φ ∧ LipschitzWith L (cTransform c φ) ∧
        Integrable φ ν ∧ Integrable (cTransform c φ) μ ∧
        (∫ y, φ y ∂ν) + (∫ x, cTransform c φ x ∂μ) = transportCost c μ ν := by
  sorry

end OMA.S_mo_476392
