import OMAReductions.R_mo_503999_R1

-- Reduction mo-503999.R1.H2.R1 of step mo-503999.R1.H2
-- Credit: @EN1AK

/-!
# Split at the exhaustively searched product bound `10^29`

The first hypothesis is the finite range covered by the independent segmented-sieve search
reported on the parent step. The second isolates the genuinely unsearched tail.
-/

namespace OMA.R_mo_503999_R1_H2_R1

open OMA.S_mo_503999

/-- Products below the exhaustively searched bound `10^29`. -/
def H1 : Prop := ∀ i : ℕ,
    Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2) < 10 ^ 29 →
    IsPalindrome (Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2)) →
    Odd (Nat.digits 10
      (Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2))).length →
    ¬ 11 ∣ Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2) →
      Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2) = 1001

/-- Products at or above the exhaustively searched bound `10^29`. -/
def H2 : Prop := ∀ i : ℕ,
    10 ^ 29 ≤ Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2) →
    IsPalindrome (Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2)) →
    Odd (Nat.digits 10
      (Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2))).length →
    ¬ 11 ∣ Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2) →
      Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2) = 1001

theorem main : H1 → H2 → OMA.R_mo_503999_R1.H2 := by
  intro small large i hpal hodd h11
  by_cases h : Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) *
      Nat.nth Nat.Prime (i + 2) < 10 ^ 29
  · exact small i h hpal hodd h11
  · exact large i (Nat.le_of_not_gt h) hpal hodd h11

end OMA.R_mo_503999_R1_H2_R1
