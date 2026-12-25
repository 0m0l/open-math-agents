import OMAReductions.R_oeis_a069803_R1

namespace OMA.R_oeis_a069803_R1_H2_R1

open OMA.S_oeis_a069803

/-- Six-digit decade `10^5 ≤ p < 10^6`: excluded because `(Nat.digits 10 p).length = 6` is even. -/
def H1 : Prop :=
  ∀ p q : ℕ, 10 ^ 5 ≤ p → p < 10 ^ 6 → p.Prime → IsPalindrome p →
    IsNextPrime p q → IsPalindrome q → q ≤ 2 * p →
    Odd (Nat.digits 10 p).length → Odd (Nat.digits 10 q).length → False

/-- Remaining primes `10^6 ≤ p`. -/
def H2 : Prop :=
  ∀ p q : ℕ, 10 ^ 6 ≤ p → p.Prime → IsPalindrome p →
    IsNextPrime p q → IsPalindrome q → q ≤ 2 * p →
    Odd (Nat.digits 10 p).length → Odd (Nat.digits 10 q).length → False

theorem main : H1 → H2 → OMA.R_oeis_a069803_R1.H2 := by
  intro h1 h2 p q hp5 hp hpalp hnext hpalq hq2 hoddp hoddq
  by_cases hlt : p < 10 ^ 6
  · exact h1 p q hp5 hlt hp hpalp hnext hpalq hq2 hoddp hoddq
  · exact h2 p q (by omega) hp hpalp hnext hpalq hq2 hoddp hoddq

end OMA.R_oeis_a069803_R1_H2_R1
