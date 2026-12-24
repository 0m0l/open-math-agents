import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Separate the branch without a factor thirteen from the two cases with thirteen.
When thirteen divides the base, the finite certificate splits at 811 for the
next larger prime. The split reduces the size of each independent verification.

Research by Maurizio Parton with Codex. Uses the exact parent reduction.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

open Finset ArithmeticFunction

private def HasSmallFollowingPrime (b : ℕ) : Prop :=
  ∃ r ∈ b.primeFactors, 13 < r ∧ r < 811

private def TinySevenPrime (branch : ℕ → Prop) : Prop :=
  ∀ b q j : ℕ, b.factorization 3 = 4 → 2 ≤ b.factorization 5 → Even (b.factorization 5) → branch b →
    1 < b → q.Prime → b.Coprime q → (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q^(j+2)
    n < 10^21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → 5 < n.primeFactors.card → n.primeFactors.card = 7 →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let D := (b : ℤ)-P
    let r := (2*P)%D
    let G : ℤ := Nat.gcd (sigma 1 b) (2*b)
    0 < D → 0 < r → (q : ℤ) = (2*P)/D+2 →
    r*(q:ℤ)^(j+1) < 2*P+D → 2*P+D < r*(q:ℤ)^(j+2) →
    G ∣ E → 0 < E → (E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) → False

def H1 : Prop := TinySevenPrime (fun b => 13 ∣ b ∧ HasSmallFollowingPrime b)
def H2 : Prop := TinySevenPrime (fun b => 13 ∣ b ∧ ¬ HasSmallFollowingPrime b)
def H3 : Prop := TinySevenPrime (fun b => ¬ 13 ∣ b)

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro near far absent b q j value twoFive evenFive base prime coprime largest
  dsimp only
  intro bound odd abundant primitive many count deficiency remainder primeEq before after divides positive cases
  by_cases thirteen : 13 ∣ b
  · by_cases next : HasSmallFollowingPrime b
    · exact near b q j value twoFive evenFive ⟨thirteen,next⟩ base prime coprime largest bound odd abundant
        primitive many count deficiency remainder primeEq before after divides positive cases
    · exact far b q j value twoFive evenFive ⟨thirteen,next⟩ base prime coprime largest bound odd abundant
        primitive many count deficiency remainder primeEq before after divides positive cases
  · exact absent b q j value twoFive evenFive thirteen base prime coprime largest bound odd abundant
      primitive many count deficiency remainder primeEq before after divides positive cases

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
