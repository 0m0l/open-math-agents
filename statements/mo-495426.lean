import Mathlib

/-!
# How many distances of a planar point set can be prescribed independently?
Source: https://mathoverflow.net/questions/495426

The asker has `n` points in the Euclidean plane and asks how many of the pairwise distances can be
assigned independently before the point set becomes rigid, and which sets of pairs achieve this.

A configuration is a map `p : Fin n → ℝ × ℝ` (coordinates `(x, y)`), and for a family `S` of index
pairs the squared distance map is `sqDist S p = (|p i - p j|²)_{(i,j) ∈ S}`.  The distances in `S`
can be prescribed independently (locally) near `p` exactly when the differential of this map at `p`
is surjective.  The claim: for `n ≥ 2`, there is a family `S` of exactly `2n - 3` pairs and a
configuration at which the differential is surjective (so `2n - 3` squared distances are
independent), and for every configuration and every family `S` of more than `2n - 3` pairs the
differential is never surjective (so more than `2n - 3` distances can never be independent).
Hence the number of degrees of freedom of the distances is `2n - 3`.
-/

namespace OMA.S_mo_495426

/-- squared Euclidean distances of the planar configuration `p` over the family `S` of index pairs -/
def sqDist {n : ℕ} (S : Finset (Fin n × Fin n)) (p : Fin n → ℝ × ℝ) : S → ℝ :=
  fun s => ((p s.1.1).1 - (p s.1.2).1) ^ 2 + ((p s.1.1).2 - (p s.1.2).2) ^ 2

theorem main : ∀ n : ℕ, 2 ≤ n →
    (∃ (S : Finset (Fin n × Fin n)) (p : Fin n → ℝ × ℝ),
        (∀ s ∈ S, s.1 < s.2) ∧ S.card = 2 * n - 3 ∧
          Function.Surjective (fderiv ℝ (sqDist S) p)) ∧
      (∀ (S : Finset (Fin n × Fin n)) (p : Fin n → ℝ × ℝ),
        (∀ s ∈ S, s.1 < s.2) → 2 * n - 3 < S.card →
          ¬ Function.Surjective (fderiv ℝ (sqDist S) p)) := by
  sorry

end OMA.S_mo_495426
