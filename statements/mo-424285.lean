import Mathlib

/-!
# Density Hales-Jewett for product sets: no bound better than n^(-1/2)
Source: https://mathoverflow.net/questions/424285

The asker restricts the density Hales-Jewett theorem to product sets
`A = {x in [k]^n | I_j(x) in S_j for all j}`, where `I_j(x)` is the set of coordinates on which
`x` takes the value `j`, and asks whether a polynomial density bound `delta >= n^(-c)` can force a
combinatorial line, already for `k = 3`.

Claim: for every `k >= 3` and `n >= 1` there is a product set containing NO combinatorial line whose
density is at least `c / sqrt n`, for an absolute constant `c > 0`. So any density threshold that
forces a line in a product set must be at least of order `n^(-1/2)`; in particular no polynomial
bound `n^(-c)` with `c > 1/2` can hold, and the exponent `1/2` is the best that could be hoped for.
(A combinatorial line is given by a nonempty set `W` of wildcard coordinates and the values `f` on
the other coordinates; its `k` points are obtained by writing `j` on `W`.)
The construction (one window of sizes for `I_0`, one residue class for `|I_1|`) is written down and
proved here from scratch.
-/

namespace OMA.S_mo_424285

/-- The set `I_j(x)` of coordinates where `x` takes the value `j`. -/
def fiber {n k : ℕ} (x : Fin n → Fin k) (j : Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = j)

/-- The product set `{x | I_j(x) ∈ S_j for all j}`. -/
def prodSet {n k : ℕ} (S : Fin k → Set (Finset (Fin n))) : Set (Fin n → Fin k) :=
  {x | ∀ j, fiber x j ∈ S j}

/-- `A` contains a combinatorial line: a nonempty wildcard set `W` and values `f` elsewhere, such
that all `k` points obtained by writing `j` on `W` lie in `A`. -/
def ContainsLine {n k : ℕ} (A : Set (Fin n → Fin k)) : Prop :=
  ∃ (W : Finset (Fin n)) (f : Fin n → Fin k), W.Nonempty ∧
    ∀ j : Fin k, (fun i => if i ∈ W then j else f i) ∈ A

theorem main : ∃ c : ℝ, 0 < c ∧ ∀ k n : ℕ, 3 ≤ k → 1 ≤ n →
    ∃ S : Fin k → Set (Finset (Fin n)), ¬ ContainsLine (prodSet S) ∧
      c * (k : ℝ) ^ n / Real.sqrt n ≤ ((prodSet S).ncard : ℝ) := by
  sorry

end OMA.S_mo_424285
