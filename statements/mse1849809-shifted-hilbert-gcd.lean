import Mathlib

/-!
# The gcd of the entries of the inverse of a shifted Hilbert matrix

Source: https://math.stackexchange.com/questions/1849809 (the Conjecture in the question)

Let n be a positive integer and let A_n(x) = [1/(x+i+j-1)] for i, j ∈ {1, 2, ..., n}, a matrix over the
field ℚ(x) of rational functions in x. By an explicit formula for the entries of A_n(x)⁻¹ (formula (*) in the
question, from the accepted answer https://math.stackexchange.com/a/1851342), for every integer k with
k ∉ {-1, -2, ..., -2n+1} the entries of A_n(k)⁻¹ are integers.

Conjecture: the greatest common divisor γ_n(k) over ℤ of the entries of A_n(k)⁻¹, where k is an integer
not belonging to the set {-1, -2, ..., -2n+1}, is given by γ_n(k) = lcm(n, n+k).

For k = 0 (the Hilbert matrix, part (b) of the question) the answer https://math.stackexchange.com/a/1852241
proves γ_n(0) = n. The source notes that n+k divides γ_n(k) by (*) and asks for a proof in general.

Conventions:
- n : ℕ with 1 ≤ n, and k : ℤ with k ∉ Set.Icc (1 - 2n) (-1), which is the excluded set {-1, ..., -2n+1};
  these are exactly the k for which no denominator k+i+j-1 (1 ≤ i, j ≤ n) is zero.
- Rows and columns are indexed by Fin n = {0, ..., n-1}: the source's 1-based index i is i+1 here, so its
  entry 1/(k+i+j-1) is written 1/(k+i+j+1). Relabelling the indices does not change the entries of the
  inverse, only their positions.
- A_n(k) is the source's A_n(x) at x = k, as a matrix over ℚ, and its inverse is Mathlib's matrix inverse
  (Ring.inverse det • adjugate). A_n(k) is invertible for these k; a singular matrix would have inverse 0,
  hence gcd 0, which would make main false rather than vacuous.
- That the entries are integers, which the source derives from (*), is asserted as well: main provides an
  integer matrix B whose entries, cast to ℚ, are those of A_n(k)⁻¹ (such a B is unique).
- The gcd over ℤ of all n² entries is Finset.gcd over Fin n × Fin n, Mathlib's normalized (nonnegative) gcd.
- lcm(n, n+k) is Int.lcm n (n+k) = Nat.lcm n |n+k|, cast to ℤ. For k ≤ -2n the number n+k is negative, and
  the source's lcm is read as the nonnegative one, like the gcd (n+k = 0 cannot occur: k = -n is excluded).

Not stated here: parts (a) to (d) of the question (known, or settled by the answers on the page) and its
closing Question, which asks to describe and count the quotient module M_n/N_n over ℤ[x] and its ℤ-module
analogue, with no conjectured answer.

Credit: @cenyejinxi
-/

namespace OMA.S_mse1849809_shifted_hilbert_gcd

/-- The source's A_n(k) for an integer k, indexed by Fin n = {0, ..., n-1}: the entry in row i and column j
is 1/(k+i+j+1), which is the source's 1/(k+i+j-1) at its 1-based indices i+1 and j+1. -/
def A (n : ℕ) (k : ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => 1 / ((k : ℚ) + ((i : ℕ) : ℚ) + ((j : ℕ) : ℚ) + 1)

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ k : ℤ, k ∉ Set.Icc (1 - 2 * (n : ℤ)) (-1) →
    ∃ B : Matrix (Fin n) (Fin n) ℤ, (∀ i j, ((B i j : ℤ) : ℚ) = (A n k)⁻¹ i j) ∧
      Finset.univ.gcd (fun p : Fin n × Fin n => B p.1 p.2) = (Int.lcm n (n + k) : ℤ) := by
  sorry

end OMA.S_mse1849809_shifted_hilbert_gcd
