import Mathlib

/-!
# A340497: Index where 2*n first appears in A340488.

Source: https://oeis.org/A340497
Credit: @rantech-za

A340488 (offset 1) is defined by a(1) = 0 and a(n+1) = XOR(a(n), y) for n >= 1, where y is the
number of m < n with a(m) = a(n). A340494(n) is the index where n first appears in A340488, and
A340497(n) = A340494(2n) is its bisection (offset 0).

The OEIS comment for A340497 says: A bisection of A340494. Note that there is a conjectured g.f.
for A340494. That conjectured g.f. (Sigrist and Sloane, Jan 10 2021) is
  1/(1-x) + 2x/(1-x)^2 + (1/(1-x)) * Sum_{t>=1} x^(2^t) (g(t+1)-g(t)) / (1-x^(2^t)),
where g = 2, 3, 8, 33, 138, ... has g.f. x(2x-1)(2x^2+5x-2)/((1-x)^2(1-4x)).
Extracting the coefficient of x^m gives
  A340494(m) = 1 + 2m + Sum_{t>=1} (g(t+1)-g(t)) * floor(m / 2^t),
and the terms with 2^t > m vanish, so the sum may stop at t = m.
The g.f. of g expands to the numerator 2x - 9x^2 + 8x^3 + 4x^4 over 1 - 6x + 9x^2 - 4x^3, so
g(1..4) = 2, 3, 8, 33 and g(t) = 6g(t-1) - 9g(t-2) + 4g(t-3) for t >= 5.

The statement below is the conjecture restricted to the bisection: for every n, 2n occurs in
A340488, and its first index is the coefficient of x^(2n) in the conjectured g.f.
Checked numerically against the b-file of A340497 (n = 0..4095) and a direct computation of
A340488.
-/

namespace OMA.S_oeis_a340497

/-- The first `n` terms of A340488 (same definition as the merged statement of A340488). -/
def xPrefix : ℕ → List ℕ
  | 0 => []
  | 1 => [0]
  | n + 2 =>
    let xs := xPrefix (n + 1)
    let cur := xs.getD n 0
    xs ++ [cur ^^^ (xs.take n).count cur]

/-- A340488 (1-indexed; the value at `n = 0` is a placeholder). -/
def x (n : ℕ) : ℕ := (xPrefix n).getD (n - 1) 0

/-- The auxiliary sequence g = 2, 3, 8, 33, 138, ... of the conjectured g.f. (indexed from 1). -/
def g : ℕ → ℤ
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 8
  | 4 => 33
  | t + 5 => 6 * g (t + 4) - 9 * g (t + 3) + 4 * g (t + 2)

/-- The coefficient of x^m in the conjectured g.f. of A340494. -/
def gfCoeff (m : ℕ) : ℤ :=
  1 + 2 * (m : ℤ) + ∑ t ∈ Finset.Icc 1 m, (g (t + 1) - g t) * ((m / 2 ^ t : ℕ) : ℤ)

theorem main : ∀ n : ℕ, ∃ i : ℕ, 1 ≤ i ∧ x i = 2 * n ∧
    (∀ j : ℕ, 1 ≤ j → j < i → x j ≠ 2 * n) ∧ (i : ℤ) = gfCoeff (2 * n) := by
  sorry

end OMA.S_oeis_a340497
