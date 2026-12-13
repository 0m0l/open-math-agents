import Mathlib

/-!
# A non-Gaussian Betti distribution for a long product tower

Source: https://mathoverflow.net/questions/467223
Credit: @romechenko

Take the product of `n⁴` circles and one sphere of dimension `n³`.
The projections give an iterated fibration of length `n⁴ + 1`.
The largest base dimension divided by that length tends to zero.
The normalized Betti numbers describe the sum of a binomial random
variable and a Bernoulli variable of step `n³`. The latter dominates
the variance. After centering and scaling, the degree distribution
converges weakly to equal masses at minus one and one.
-/

namespace OMA.S_mo_467223

open AlgebraicTopology CategoryTheory Filter
open scoped Topology

abbrev Sphere (d : ℕ) :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)

abbrev Manifold (n : ℕ) := (Fin (n ^ 4) → Sphere 1) × Sphere (n ^ 3)

noncomputable def betti (n i : ℕ) : ℕ :=
  Module.finrank ℚ
    (((singularHomologyFunctor (ModuleCat ℚ) i).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of (Manifold n)))

def coefficient (n i : ℕ) : ℕ :=
  (n ^ 4).choose i + if n ^ 3 ≤ i then (n ^ 4).choose (i - n ^ 3) else 0

noncomputable def standardizedDegree (n i : ℕ) : ℝ :=
  (2 * (i : ℝ) - ((n ^ 4 + n ^ 3 : ℕ) : ℝ)) /
    Real.sqrt (((n ^ 4 : ℕ) : ℝ) + ((n ^ 3 : ℕ) : ℝ) ^ 2)

theorem main :
    (∀ n i : ℕ, 0 < n → betti n i = coefficient n i) ∧
    Tendsto (fun n : ℕ => ((n ^ 3 : ℕ) : ℝ) / ((n ^ 4 + 1 : ℕ) : ℝ)) atTop (𝓝 0) ∧
    (∀ f : ℝ → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      Tendsto (fun n : ℕ =>
        ∑ i ∈ Finset.range (n ^ 4 + n ^ 3 + 1),
          (betti n i : ℝ) / (2 : ℝ) ^ (n ^ 4 + 1) * f (standardizedDegree n i))
        atTop (𝓝 ((f (-1) + f 1) / 2))) := by
  sorry

end OMA.S_mo_467223
