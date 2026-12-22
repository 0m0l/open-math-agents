import Mathlib

/-!
# Percolation threshold for a graded acyclic directed random graph
Source: https://mathoverflow.net/questions/313863

The graph has `n + 1` generations (the asker's `M = n + 1`) of `N` vertices each; the possible
edges go from generation `j` to generation `j + 1` (`n` layers of `N * N` possible edges), each
present independently with probability `p`.  Generations are numbered `0, ..., n`.
`connProb n N p x y` is the probability (an explicit finite sum of the product Bernoulli weights)
that there is a directed path from vertex `x` of the first generation to vertex `y` of the last one.
This holds for every pair `(x, y)`, hence for a uniformly random pair as well.

The asker conjectures the threshold `p0 = N^(-(M-2)/(M-1)) = N^(-(n-1)/n)`.  The theorem proves it:
* below the threshold: `P <= (p / p0)^n` (so `P <= delta^n` when `p <= delta * p0`);
* above the threshold: for each `eps > 0` there is `K` (depending only on `n` and `eps`) such that
  `p >= K * p0` forces `P >= 1 - eps`, for all `N >= 1`.
-/

namespace OMA.S_mo_313863

/-- Possible edges: layer `j` (from generation `j` to `j+1`), tail and head vertex. -/
abbrev Edge (n N : ℕ) := Fin n × Fin N × Fin N

/-- Probability weight of the configuration `ω` (edge present iff `ω e = true`), independent edges
with probability `p`. -/
noncomputable def weight {n N : ℕ} (p : ℝ) (ω : Edge n N → Bool) : ℝ :=
  ∏ e, if ω e = true then p else 1 - p

/-- There is a directed path from `x` in generation `0` to `y` in generation `n`. -/
def Connected (n N : ℕ) (x y : Fin N) (ω : Edge n N → Bool) : Prop :=
  ∃ f : Fin (n + 1) → Fin N, f 0 = x ∧ f (Fin.last n) = y ∧
    ∀ j : Fin n, ω (j, f j.castSucc, f j.succ) = true

open scoped Classical in
/-- The probability that `x` (first generation) is joined to `y` (last generation) by a path. -/
noncomputable def connProb (n N : ℕ) (p : ℝ) (x y : Fin N) : ℝ :=
  ∑ ω : Edge n N → Bool, if Connected n N x y ω then weight p ω else 0

/-- The conjectured threshold `p0 = N^(-(n-1)/n)`. -/
noncomputable def p0 (n N : ℕ) : ℝ := (N : ℝ) ^ (-(((n : ℝ) - 1) / n))

theorem main :
    (∀ (n N : ℕ) (p : ℝ), 1 ≤ n → 0 ≤ p → p ≤ 1 → ∀ x y : Fin N,
      connProb n N p x y ≤ (p / p0 n N) ^ n) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (N : ℕ) (p : ℝ), p ≤ 1 →
      K * p0 n N ≤ p → ∀ x y : Fin N, 1 - ε ≤ connProb n N p x y) := by
  sorry

end OMA.S_mo_313863
