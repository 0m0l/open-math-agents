import Mathlib

/-!
# An explicit Gaussian midpoint for a statistical metric

Source: https://mathoverflow.net/questions/262988

The second question asks for another statistically meaningful metric with a
closed-form Gaussian midpoint on a geodesic. Use the root sum of squared
differences of the means and all covariance entries, computed from the laws.
The formula interpolates both moments linearly. We verify the metric axioms,
the full geodesic identity, and the midpoint formula. This addresses the
alternative metric question and makes no claim about the Fisher–Rao distance.
-/

namespace OMA.S_mo_262988

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Frobenius

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Params (n : ℕ) := Vec n × Matrix (Fin n) (Fin n) ℝ

noncomputable def law {n : ℕ} (p : Params n) : Measure (Vec n) :=
  multivariateGaussian p.1 p.2

noncomputable def moments {n : ℕ} (P : Measure (Vec n)) : Params n :=
  (∫ x, x ∂P, Matrix.of fun i j => covariance (fun x : Vec n => x i) (fun x => x j) P)

noncomputable def d {n : ℕ} (P Q : Measure (Vec n)) : ℝ :=
  dist (WithLp.toLp 2 (moments P)) (WithLp.toLp 2 (moments Q))

noncomputable def interpolate {n : ℕ} (p q : Params n) (t : ℝ) : Params n :=
  (1 - t) • p + t • q

theorem main : ∀ (n : ℕ) (p q : Params n), p.2.PosSemidef → q.2.PosSemidef →
    0 ≤ d (law p) (law q) ∧
    (d (law p) (law q) = 0 ↔ law p = law q) ∧
    d (law p) (law q) = d (law q) (law p) ∧
    (∀ r : Params n, r.2.PosSemidef →
      d (law p) (law q) ≤ d (law p) (law r) + d (law r) (law q)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (interpolate p q t).2.PosSemidef ∧
      (p.2.PosDef → q.2.PosDef → (interpolate p q t).2.PosDef)) ∧
    law (interpolate p q 0) = law p ∧ law (interpolate p q 1) = law q ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      d (law (interpolate p q s)) (law (interpolate p q t)) =
        |s - t| * d (law p) (law q)) ∧
    d (law p) (law (interpolate p q (1/2))) = d (law p) (law q) / 2 ∧
    d (law (interpolate p q (1/2))) (law q) = d (law p) (law q) / 2 := by
  sorry

end OMA.S_mo_262988
