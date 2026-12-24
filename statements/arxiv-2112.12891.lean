import Mathlib

/-!
# Relative periods of the rank 2 LG models in Example 1 as double power series

Charles F. Doran, Jordan Kostiuk and Fenglong You, *Degenerations, fibrations and higher
rank Landau-Ginzburg models*, Section 3 (Example 1: a complete intersection in P^4 × P^1),
Subsection 3.2 (Periods), the displayed computations of the relative periods of the rank 2
LG models of X̃_1 and X̃_2.
https://arxiv.org/abs/2112.12891
Credit: @pankajarm

The period of the mirror cubic family is f(λ) = Σ_d (3d)!/(d!)^3 λ^d. The paper pulls it back
along the functional invariants λ_1 = q_{1,1}/(x_0 (1 - q_{0,1}/y_1)^3) and
λ_2 = q_{1,2}/(x_0 (1 - q_{0,2}/y_2)) and computes, with a = q_{1,i}/x_0 and b = q_{0,i}/y_i,
  (1/(1-b)) f(a/(1-b)^3) = Σ_{d,e} (3d+e)! / ((d!)^3 e!) a^d b^e     (for X̃_1),
  (1/(1-b)) f(a/(1-b))   = Σ_{d,e} (3d)! (d+e)! / ((d!)^4 e!) a^d b^e (for X̃_2).

What is stated: both identities as identities of formal power series in a with coefficients
in ℚ[[b]] (the outer variable is a, the inner X is b). The left side is the formal sum
Σ_d (3d)!/(d!)^3 a^d (1-b)^(-(3d+1)), resp. Σ_d (3d)!/(d!)^3 a^d (1-b)^(-(d+1)), where
(1-b)^(-1) is the inverse of 1 - X in ℚ[[X]]; the right side has the coefficient of a^d b^e
displayed in the paper.
-/

namespace OMA.S_arxiv_2112_12891

open PowerSeries

theorem main :
    (PowerSeries.mk fun d : ℕ =>
        (((3 * d).factorial : ℚ) / (d.factorial : ℚ) ^ 3) • ((1 - X : ℚ⟦X⟧)⁻¹) ^ (3 * d + 1)) =
      (PowerSeries.mk fun d : ℕ => PowerSeries.mk fun e : ℕ =>
        ((3 * d + e).factorial : ℚ) / ((d.factorial : ℚ) ^ 3 * (e.factorial : ℚ))) ∧
    (PowerSeries.mk fun d : ℕ =>
        (((3 * d).factorial : ℚ) / (d.factorial : ℚ) ^ 3) • ((1 - X : ℚ⟦X⟧)⁻¹) ^ (d + 1)) =
      (PowerSeries.mk fun d : ℕ => PowerSeries.mk fun e : ℕ =>
        ((3 * d).factorial : ℚ) * ((d + e).factorial : ℚ) /
          ((d.factorial : ℚ) ^ 4 * (e.factorial : ℚ))) := by
  sorry

end OMA.S_arxiv_2112_12891
