import Mathlib

/-!
# Exact counts for uniform sampling of integer points of the cross-polytope
Source: https://mathoverflow.net/questions/229106

Let `C_{r,d} = {x ∈ ℤ^d : ‖x‖₁ ≤ r}`.  The asker wants a uniform sampler for `C_{r,d}` that is polynomial in
`d` and `log r`.  The key is that the number of points of every sub-problem has a closed form with `d + 1` terms,
so exact conditional probabilities can be computed with `O(d)` big-integer operations on numbers with
`O(d log r)` bits, after which the coordinates are sampled one after another.

Claim (both parts are for all `d`, `r`):
1. `|C_{r,d}| = ∑_{k=0}^{d} 2^k * C(d,k) * C(r,k)`;
2. the number of points of `C_{r,d+1}` whose first coordinate is `j` (with `|j| ≤ r`) is
   `|C_{r-|j|,d}|`, i.e. the closed form evaluated at `r - |j|`.
Hence `P(x_1 = j) = N(d, r-|j|) / N(d+1, r)` is an explicit ratio of closed forms, which is what a
coordinatewise exact sampler needs.
-/

namespace OMA.S_mo_229106

/-- The closed form `N d r = ∑_{k ≤ d} 2^k * C(d,k) * C(r,k)`. -/
def count (d r : ℕ) : ℕ := ∑ k ∈ Finset.range (d + 1), 2 ^ k * d.choose k * r.choose k

theorem main : ∀ d r : ℕ,
    Set.ncard {x : Fin d → ℤ | ∑ i, |x i| ≤ (r : ℤ)} = count d r ∧
    ∀ j : ℤ, |j| ≤ (r : ℤ) →
      Set.ncard {x : Fin (d + 1) → ℤ | ∑ i, |x i| ≤ (r : ℤ) ∧ x 0 = j} = count d (r - j.natAbs) := by
  sorry

end OMA.S_mo_229106
