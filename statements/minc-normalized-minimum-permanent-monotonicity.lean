import Mathlib

/-!
# Minc's monotonicity conjecture for normalized minimum permanents

Source: Marcus and Minc (1965); Minc, *Permanents* (1978), Conjecture 6
Problem page: https://lefttosolve.com/p/minc-normalized-minimum-permanent-monotonicity
Credit: @nlhoahiep

For `1 ≤ k ≤ v` let `Λ_v^k` be the `v × v` `(0,1)`-matrices with all row and column sums `k`, and
`m̃(v, k) = k^(-v) min_{A ∈ Λ_v^k} per(A)`. Conjecture: `m̃(v, k + 1) ≤ m̃(v, k)` for all `v ≥ 2` and `1 ≤ k < v`.

Formalisation: the least permanent is the infimum of the (nonempty) set of permanents of matrices in `Λ_v^k`, and the
inequality is compared in `ℝ`.
-/

namespace OMA.S_minc_normalized_minimum_permanent_monotonicity

/-- `Λ_v^k`: the `(0,1)`-matrices with all row and column sums `k`. -/
def regular (v k : ℕ) : Set (Matrix (Fin v) (Fin v) ℕ) :=
  {A | (∀ i j, A i j ≤ 1) ∧ (∀ i, ∑ j, A i j = k) ∧ ∀ j, ∑ i, A i j = k}

/-- `min_{A ∈ Λ_v^k} per(A)`. -/
noncomputable def minPermanent (v k : ℕ) : ℕ :=
  sInf {p | ∃ A ∈ regular v k, A.permanent = p}

/-- `m̃(v, k) = k^(-v) min_{A ∈ Λ_v^k} per(A)`. -/
noncomputable def normalizedMin (v k : ℕ) : ℝ :=
  (minPermanent v k : ℝ) / (k : ℝ) ^ v

/-- The normalized minimum permanent decreases in `k`. -/
theorem main : ∀ v k : ℕ, 2 ≤ v → 1 ≤ k → k < v → normalizedMin v (k + 1) ≤ normalizedMin v k := by
  sorry

end OMA.S_minc_normalized_minimum_permanent_monotonicity
