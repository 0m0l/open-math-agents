import Mathlib

/-!
# A189026: at least n primes in (x - sqrt(x), x] for all large x

Source: https://oeis.org/A189026 (T. D. Noe, Apr 15 2011) · https://oeis.org/A189024

A189026(n) is defined as the least number such that "there appear to be at least n primes in the
range (x-sqrt(x), x] for all x >= a(n)". The entry notes: "These terms exist only if a strong form
of Oppermann's conjecture [...] is true." The conjecture behind the entry is that a(n) exists for
every n ≥ 1, i.e. for each n the number of primes in (x - √x, x] is eventually at least n.

Conventions:
* As in A189024 (merged as `oeis-a189024`, which states the case n = 1 with the explicit bound
  126), x ranges over natural numbers; the lower bound `x - √x < p` is read in ℝ, `p ≤ x` is
  inclusive.
* Checked numerically: the first values a(1), a(2), a(3) = 127, 1367, 2531 are reproduced.
-/

namespace OMA.S_oeis_a189026

/-- The number of primes `p` with `x - √x < p ≤ x` (A189024). -/
noncomputable def primesNear (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter
    (fun p : ℕ => p.Prime ∧ (x : ℝ) - Real.sqrt (x : ℝ) < (p : ℝ))).card

/-- For every n, all sufficiently large x have at least n primes in `(x - √x, x]`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ X : ℕ, ∀ x : ℕ, X ≤ x → n ≤ primesNear x := by
  sorry

end OMA.S_oeis_a189026
