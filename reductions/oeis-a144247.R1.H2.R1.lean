import OMAReductions.R_oeis_a144247_R1

-- Reduction oeis-a144247.R1.H2.R1 of step oeis-a144247.R1.H2
-- Credit: @josephabickel

/-!
# A finite range for palindromic primes of the form `11^k + 10`

The assigned step asks that for `k ≥ 6` with `k ≡ 0` or `2 (mod 6)`, a prime
`11^k + 10` with an odd number of decimal digits is never a palindrome. This
reduction settles every such exponent from 6 through 20 by expanding the
decimal digits and comparing them with their reverse. The complementary tail
is split at 40.
-/

namespace OMA.R_oeis_a144247_R1_H2_R1

/-- Exponents `20 < k ≤ 40` in the classes `k ≡ 0` or `2 (mod 6)`. -/
def H1 : Prop :=
  ∀ k : ℕ, 20 < k → k ≤ 40 → (k % 6 = 0 ∨ k % 6 = 2) → (11 ^ k + 10).Prime →
    Odd (Nat.digits 10 (11 ^ k + 10)).length →
    (Nat.digits 10 (11 ^ k + 10)).reverse ≠ Nat.digits 10 (11 ^ k + 10)

/-- Exponents `k > 40` in the classes `k ≡ 0` or `2 (mod 6)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 40 < k → (k % 6 = 0 ∨ k % 6 = 2) → (11 ^ k + 10).Prime →
    Odd (Nat.digits 10 (11 ^ k + 10)).length →
    (Nat.digits 10 (11 ^ k + 10)).reverse ≠ Nat.digits 10 (11 ^ k + 10)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma mid_range : ∀ k : ℕ, 6 ≤ k → k ≤ 20 → (k % 6 = 0 ∨ k % 6 = 2) →
    (Nat.digits 10 (11 ^ k + 10)).reverse ≠ Nat.digits 10 (11 ^ k + 10) := by
  intro k hk0 hk1 hmod
  interval_cases k
  all_goals try (exfalso; revert hmod; decide)
  all_goals decide

theorem main : H1 → H2 → OMA.R_oeis_a144247_R1.H2 := by
  intro h1 h2 k hk hmod hp hlen
  rcases le_or_gt k 20 with hle | hgt
  · exact mid_range k hk hle hmod
  · rcases le_or_gt k 40 with hle40 | hgt40
    · exact h1 k hgt hle40 hmod hp hlen
    · exact h2 k hgt40 hmod hp hlen

end OMA.R_oeis_a144247_R1_H2_R1
