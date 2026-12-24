import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
The remaining no-five case has three possible valuations of three.
Separate them so each finite search can be checked independently.

Research by Maurizio Parton with Codex. Uses the exact parent reduction.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Finset ArithmeticFunction

private def Tiny (range : ℕ → Prop) : Prop :=
  ∀ b q j : ℕ, range (b.factorization 3) → ¬ 5 ∣ b →
    1 < b → q.Prime → b.Coprime q → (∀ p∈b.primeFactors,p<q) →
    let n := b*q^(j+2)
    n < 10^21 → Odd n → 5 < n.primeFactors.card →
    let P := ∑ d∈b.properDivisors,(d:ℤ)
    let D := (b:ℤ)-P
    let E := (sigma 1 n : ℤ)-2*(n:ℤ)
    0 < D → (q:ℤ) = 2*P/D+2 → 0 < E → E < 147 → False

def H1 : Prop := Tiny (fun v => v = 8)
def H2 : Prop := Tiny (fun v => v = 9)
def H3 : Prop := Tiny (fun v => v = 10)

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro eight nine ten b q j value
  change 8 ≤ b.factorization 3 ∧ b.factorization 3 ≤ 10 at value
  have cases : b.factorization 3 = 8 ∨ b.factorization 3 = 9 ∨ b.factorization 3 = 10 := by omega
  rcases cases with h | h | h
  · exact eight b q j h
  · exact nine b q j h
  · exact ten b q j h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
