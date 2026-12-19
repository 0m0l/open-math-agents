import Mathlib

/-!
# A182138: Irregular triangle T, read by rows, in which row n lists the distances between n and the two primes whose sum makes 2n in decreasi

Source: https://oeis.org/A182138
Credit: @KJWho

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a182138

/-- The `n`-th row of A182138.  The source lists the distances
    `d = n - p = q - n` for prime pairs `p ≤ q` with `p + q = 2 * n`.
    Since `p ≤ q` is equivalent here to `p ≤ n`, range over `p ≤ n` and put
    `q = 2 * n - p`. -/
def row (n : ℕ) : Finset ℕ :=
  ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (2 * n - p))).image
    (fun p => n - p)

/-- The Goldbach conjecture, as stated in the source: for every even integer
    `2 * n ≥ 4` there are primes `p` and `q` with `p + q = 2 * n`.
    Equivalently, every row of A182138 is nonempty. -/
theorem main : ∀ n : ℕ, 2 ≤ n → (row n).Nonempty := by
  sorry

end OMA.S_oeis_a182138
