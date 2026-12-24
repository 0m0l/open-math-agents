import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
At valuation 10, separate the independent finite searches by prime-factor count.

Research by Maurizio Parton with Codex. Uses the exact parent reduction.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1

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

def H1 : Prop := CountCase (fun n => n ≤ 6)
def H2 : Prop := CountCase (fun n => n = 7)
def H3 : Prop := CountCase (fun n => n = 8)
def H4 : Prop := CountCase (fun n => 9 ≤ n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro low seven eight high b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd count deficiency primeEq positive small
  by_cases atSix : (b*q^(j+2)).primeFactors.card ≤ 6
  · exact low b q j value noFive base prime coprime largest bound odd count atSix deficiency primeEq positive small
  by_cases atSeven : (b*q^(j+2)).primeFactors.card = 7
  · exact seven b q j value noFive base prime coprime largest bound odd count atSeven deficiency primeEq positive small
  by_cases atEight : (b*q^(j+2)).primeFactors.card = 8
  · exact eight b q j value noFive base prime coprime largest bound odd count atEight deficiency primeEq positive small
  exact high b q j value noFive base prime coprime largest bound odd count (by omega) deficiency primeEq positive small

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
