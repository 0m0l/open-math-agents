import OMAReductions.R_oeis_a034878_R2
import Mathlib

/-!
Split the longer falling-factorial implication at the 19-smooth threshold of
Lehmer's table for Størmer's problem. Smooth tails are a finite classification;
a prime p > 19 in the product is a separate descent problem.
Credit: @josephabickel
-/

namespace OMA.R_oeis_a034878_R2_H2_R1

open OMA.S_oeis_a034878

/-- When the falling factorial is 19-smooth, a Jordan-Polya tail forces k itself
    to be a Jordan-Polya number. -/
def H1 : Prop :=
  ∀ k d : ℕ, 11 ≤ k → 3 ≤ d → 2 * d < k →
    (∀ q : ℕ, k - d < q → q ≤ k → ¬q.Prime) →
    (∀ p : ℕ, p.Prime → p ∣ k.descFactorial d → p ≤ 19) →
    IsJordanPolya (k.descFactorial d) → IsJordanPolya k

/-- When a prime p > 19 divides the falling factorial, the same implication. -/
def H2 : Prop :=
  ∀ k d : ℕ, 11 ≤ k → 3 ≤ d → 2 * d < k →
    (∀ q : ℕ, k - d < q → q ≤ k → ¬q.Prime) →
    (∃ p : ℕ, p.Prime ∧ p ∣ k.descFactorial d ∧ 19 < p) →
    IsJordanPolya (k.descFactorial d) → IsJordanPolya k

theorem main : H1 → H2 → OMA.R_oeis_a034878_R2.H2 := by
  intro hsmooth hlarge k d hk hd hhalf hgap hjp
  by_cases hs : ∀ p : ℕ, p.Prime → p ∣ k.descFactorial d → p ≤ 19
  · exact hsmooth k d hk hd hhalf hgap hs hjp
  · push_neg at hs
    exact hlarge k d hk hd hhalf hgap hs hjp

end OMA.R_oeis_a034878_R2_H2_R1
