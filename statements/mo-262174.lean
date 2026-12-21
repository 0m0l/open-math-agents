import Mathlib

/-!
# Statistics for Galois groups of polynomials of bounded height
Source: https://mathoverflow.net/questions/262174

The post asks whether the full-symmetric-group proportion still tends to one
when height is fixed and degree grows. It does not. For every fixed positive
height bound, the zero constant coefficient removes a fraction
`1 / (2*N+1)` of all choices in every degree at least two. Each such polynomial
has its Galois group acting faithfully on at most `m-1` remaining distinct
roots. The result answers the limit-to-one question, so its conditional
question about the error term for that limit does not arise. It leaves the
actual limiting value open.

The symmetric group is indexed by the degree `m`, interpreting the
unbound `n` in the post's definition accordingly. The Galois group is over
the rationals, and the coefficient bound includes zero as in the post.
There is no posted answer.
-/

namespace OMA.S_mo_262174

open Polynomial

/-- Monic integer polynomials of the given degree and bounded height with full Galois group. -/
def favorable (m N : ℕ) : Set (Polynomial ℤ) :=
  {f | f.Monic ∧ f.natDegree = m ∧ (∀ i : ℕ, |f.coeff i| ≤ (N : ℤ)) ∧
    Nonempty ((f.map (Int.castRingHom ℚ)).Gal ≃* Equiv.Perm (Fin m))}

open Filter Topology in
theorem main : ∀ N : ℕ, 0 < N →
    (∀ m : ℕ, 2 ≤ m → Nat.card (favorable m N) ≤ 2 * N * (2 * N + 1) ^ (m - 1)) ∧
    ¬ Tendsto (fun m : ℕ => (Nat.card (favorable m N) : ℝ) / (2 * (N : ℝ) + 1) ^ m)
      atTop (𝓝 1) := by
  sorry

end OMA.S_mo_262174
