import Mathlib
/-! # Sharp worst-case tubular volume for polynomials on the torus
Source: https://mathoverflow.net/questions/45115

For every dimension k ≥ 1 and degree bound d ≥ 2, the sharp uniform
upper bound, at every positive radius, is the volume of the entire torus.
The first clause gives the bound for EVERY polynomial of degree at most d;
the second supplies a nonzero polynomial attaining it simultaneously at
all positive radii. Thus no uniformly decaying tubular-volume estimate is
possible under the hypotheses in the question. We state the result for any
measure on the ambient Euclidean space, including intrinsic torus volume
pushed forward along the embedding, rather than ambient Lebesgue volume.
-/
namespace OMA.S_mo_45115
abbrev Ambient (k : ℕ) := EuclideanSpace ℝ (Fin k × Fin 2)
def torus (k : ℕ) : Set (Ambient k) :=
  {x | ∀ i : Fin k, x (i, 0) ^ 2 + x (i, 1) ^ 2 = 1}
theorem main : ∀ k : ℕ, 0 < k → ∀ d : ℕ, 2 ≤ d →
  (∀ q : MvPolynomial (Fin k × Fin 2) ℝ, q.totalDegree ≤ d →
    ∀ ε : ℝ, 0 < ε → ∀ μ : MeasureTheory.Measure (Ambient k),
      μ (Metric.thickening ε {x : Ambient k | MvPolynomial.eval (fun j => x j) q = 0}
        ∩ torus k) ≤ μ (torus k)) ∧
  (∃ p : MvPolynomial (Fin k × Fin 2) ℝ,
    p ≠ 0 ∧ p.totalDegree ≤ d ∧
    ∀ ε : ℝ, 0 < ε →
      Metric.thickening ε {x : Ambient k | MvPolynomial.eval (fun j => x j) p = 0}
        ∩ torus k = torus k ∧
      ∀ μ : MeasureTheory.Measure (Ambient k),
        μ (Metric.thickening ε {x : Ambient k | MvPolynomial.eval (fun j => x j) p = 0}
          ∩ torus k) = μ (torus k)) := by sorry
end OMA.S_mo_45115
