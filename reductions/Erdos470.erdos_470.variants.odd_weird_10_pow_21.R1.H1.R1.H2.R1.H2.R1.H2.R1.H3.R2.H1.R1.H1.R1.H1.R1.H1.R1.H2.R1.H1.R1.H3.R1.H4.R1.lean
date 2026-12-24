import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1

/-!
Separate the nine-factor case from the cases with at least ten distinct
prime factors so each finite certificate can be checked independently.

Research by Maurizio Parton with Codex. Uses the exact parent reduction.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1

open Finset ArithmeticFunction

private def CountCase (allowed : ℕ → Prop) : Prop :=
  ∀ b q j : ℕ, b.factorization 3 = 10 → ¬ 5 ∣ b →
    1 < b → q.Prime → b.Coprime q → (∀ p∈b.primeFactors,p<q) →
    let n := b*q^(j+2)
    n < 10^21 → Odd n → 5 < n.primeFactors.card → allowed n.primeFactors.card →
    let P := ∑ d∈b.properDivisors,(d:ℤ)
    let D := (b:ℤ)-P
    let E := (sigma 1 n : ℤ)-2*(n:ℤ)
    0 < D → (q:ℤ) = 2*P/D+2 → 0 < E → E < 147 → False

def H1 : Prop := CountCase (fun n => n = 9)
def H2 : Prop := CountCase (fun n => 10 ≤ n)

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro nine more b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd count countMin deficiency primeEq positive small
  by_cases atNine : (b*q^(j+2)).primeFactors.card = 9
  · exact nine b q j value noFive base prime coprime largest bound odd count atNine
      deficiency primeEq positive small
  exact more b q j value noFive base prime coprime largest bound odd count (by omega)
    deficiency primeEq positive small

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
