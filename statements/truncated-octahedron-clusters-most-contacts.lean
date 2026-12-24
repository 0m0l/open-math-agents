import Mathlib

/-!
# Do truncated-octahedron clusters have the most contacts?

Source: Strachan; Bezdek and Reid, via https://lefttosolve.com/chem/p/truncated-octahedron-clusters-most-contacts
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_truncated_octahedron_clusters_most_contacts

/-- Squared Euclidean distance in `ℝ³` (points as `Fin 3 → ℝ`). -/
def sqDist (x y : Fin 3 → ℝ) : ℝ := ∑ i, (x i - y i) ^ 2

/-- Number of contacts (pairs `i < j` at distance exactly 1) of the points `x`. -/
noncomputable def contacts {n : ℕ} (x : Fin n → Fin 3 → ℝ) : ℕ :=
  Set.ncard {p : Fin n × Fin n | p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1}

/-- The points are centres of balls of diameter 1 with disjoint interiors: all distances at least 1. -/
def Packing {n : ℕ} (x : Fin n → Fin 3 → ℝ) : Prop := ∀ i j, i ≠ j → 1 ≤ sqDist (x i) (x j)

/-- `c(n)`: the largest number of contacts among `n` balls of diameter 1 with disjoint interiors. -/
noncomputable def c (n : ℕ) : ℕ := sSup {m | ∃ x : Fin n → Fin 3 → ℝ, Packing x ∧ contacts x = m}

/-- `n_k = 16k³ - 33k² + 24k - 6`, the number of fcc points in the truncated octahedron with `k` points
on each edge (positive for `k ≥ 2`). -/
def nk (k : ℕ) : ℕ := (16 * (k : ℤ) ^ 3 - 33 * k ^ 2 + 24 * k - 6).toNat

/-- There is `k₀` such that `c(n_k) = 6 n_k - 6(8k² - 11k + 4)` for every `k ≥ k₀` (with `k ≥ 2`). -/
theorem main : ∃ k₀ : ℕ, ∀ k ≥ k₀, 2 ≤ k →
    (c (nk k) : ℤ) = 6 * nk k - 6 * (8 * (k : ℤ) ^ 2 - 11 * k + 4) := by
  sorry

end OMA.S_truncated_octahedron_clusters_most_contacts
