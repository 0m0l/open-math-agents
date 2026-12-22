import OMAReductions.R_oeis_a144247_R1

-- Reduction oeis-a144247.R1.H1.R1 of step oeis-a144247.R1.H1
-- Credit: @josephabickel

/-!
# A finite range for palindromic primes of the form `11^k - 10`

The assigned step asks that for odd `k ≥ 3`, a prime `11^k - 10` with an odd
number of decimal digits is never a palindrome. This reduction settles every
odd exponent from 3 through 21 by expanding the decimal digits and comparing
them with their reverse. The complementary tail is split at 40.
-/

namespace OMA.R_oeis_a144247_R1_H1_R1

/-- Odd exponents with `21 < k ≤ 40`. -/
def H1 : Prop :=
  ∀ k : ℕ, 21 < k → k ≤ 40 → Odd k → (11 ^ k - 10).Prime →
    Odd (Nat.digits 10 (11 ^ k - 10)).length →
    (Nat.digits 10 (11 ^ k - 10)).reverse ≠ Nat.digits 10 (11 ^ k - 10)

/-- Odd exponents larger than 40. -/
def H2 : Prop :=
  ∀ k : ℕ, 40 < k → Odd k → (11 ^ k - 10).Prime →
    Odd (Nat.digits 10 (11 ^ k - 10)).length →
    (Nat.digits 10 (11 ^ k - 10)).reverse ≠ Nat.digits 10 (11 ^ k - 10)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma mid_range : ∀ k : ℕ, 3 ≤ k → k ≤ 21 → Odd k →
    (Nat.digits 10 (11 ^ k - 10)).reverse ≠ Nat.digits 10 (11 ^ k - 10) := by
  intro k hk0 hk1 hodd
  interval_cases k <;> first | cases hodd; omega | decide

theorem main : H1 → H2 → OMA.R_oeis_a144247_R1.H1 := by
  intro h1 h2 k hk hodd hp hlen
  rcases le_or_gt k 21 with hle | hgt
  · exact mid_range k hk hle hodd
  · rcases le_or_gt k 40 with hle40 | hgt40
    · exact h1 k hgt hle40 hodd hp hlen
    · exact h2 k hgt40 hodd hp hlen

end OMA.R_oeis_a144247_R1_H1_R1
