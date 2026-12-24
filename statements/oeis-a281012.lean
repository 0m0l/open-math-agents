import Mathlib.Data.Nat.Nth
import Mathlib.NumberTheory.Divisors

/-!
# A281012: Zig-zag path that we can find descending by the main diagonal of the pyramid described in A245092.

Source: https://oeis.org/A281012
Credit: @agi2029

Conjecture: the odd-indexed terms give A281007, the positive terms in A067742.
Omar E. Pol, Feb 11 2017.

Conventions:
- Both OEIS offsets are 1. Index j below compares A281012(2*j+1) and A281007(j+1).
- A240542 is the diagonal coordinate, with value 0 at level 0. Positive first
  differences are the terrace widths, in order. Vertical drops are the even terms.
- A067742 counts divisors d of n with n ≤ 2*d^2 and d^2 < 2*n.
- Nat.nth indexes positive positions from zero. At level 0 both sequences are zero.
- Python computed the first twelve odd terms as 1, 1, 1, 2, 1, 1, 2, 2, 1, 1, 2, 2.
-/

namespace OMA.S_oeis_a281012

/-- A235791 in positive column k, extended by zero above its first entry. -/
def columnValue (n k : ℕ) : ℕ :=
  if k * (k + 1) / 2 ≤ n then (n - k * (k + 1) / 2) / k + 1 else 0

/-- A240542, the coordinate of the diagonal midpoint at level n. -/
def diagonal (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, (if k % 2 = 1 then (1 : ℤ) else -1) * (columnValue n k : ℤ)

/-- Horizontal width at level n. A zero difference gives no terrace. -/
def terraceWidth (n : ℕ) : ℕ :=
  (diagonal n - diagonal (n - 1)).toNat

/-- A067742, the number of middle divisors of n. -/
def middleDivisorCount (n : ℕ) : ℕ :=
  (n.divisors.filter (fun d => n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n)).card

/-- The j-th positive value of a sequence, starting at j = 0. -/
noncomputable def positiveTerm (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  f (Nat.nth (fun n => 0 < n ∧ 0 < f n) j)

/-- The odd terms of A281012 equal the positive terms of A067742 in order. -/
theorem main : ∀ j : ℕ, positiveTerm terraceWidth j = positiveTerm middleDivisorCount j := by
  sorry

end OMA.S_oeis_a281012
