import Mathlib

/-!
# When does an infinite product of random matrices have finite expected norm?

Source: https://mathoverflow.net/questions/369125
Credit: @zarnab222-dev

The source samples n matrices uniformly with replacement from a finite set A_i = I - a x_i x_i^T (a > 0),
sets f_n = ||A_1 A_2 ... A_n||^2 and asks when lim E[f_n] is finite; it states that for scalar x the
criterion recovers the standard stability result a <= 2 E[x^2] / E[x^4].
This states that scalar case: for finitely many reals x_0, ..., x_(m-1), not all zero, and a > 0, the
sequence E[f_n] converges to a finite limit iff a <= 2 E[x^2] / E[x^4]. Here the 1 x 1 matrices are the
scalars 1 - a x_i^2 with norm the absolute value, so f_n is the squared product, and E[f_n] is the average
over all m^n index tuples (uniform sampling with replacement); E[x^k] is the average of the x_i^k.
-/

namespace OMA.S_mo_369125

open Filter

/-- E[f_n]: the average over all index tuples t of (prod_j (1 - a x_(t j)^2))^2. -/
noncomputable def expectedF (m : ℕ) (x : Fin m → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  (∑ t : Fin n → Fin m, (∏ j, (1 - a * x (t j) ^ 2)) ^ 2) / (m : ℝ) ^ n

/-- The empirical moment E[x^k] of the uniform distribution on the x_i. -/
noncomputable def moment (m : ℕ) (x : Fin m → ℝ) (k : ℕ) : ℝ := (∑ i, x i ^ k) / m

theorem main : ∀ m : ℕ, ∀ x : Fin m → ℝ, (∃ i, x i ≠ 0) → ∀ a : ℝ, 0 < a →
    ((∃ L : ℝ, Tendsto (expectedF m x a) atTop (nhds L)) ↔
      a ≤ 2 * moment m x 2 / moment m x 4) := by
  sorry

end OMA.S_mo_369125
