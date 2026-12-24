import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
The small-excess cases with six, seven, and eight distinct prime factors
have independent finite certificates. This reduction allows each certificate
to be checked on its own.

Research by Maurizio Parton with Codex. Uses the exact parent reduction.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Finset ArithmeticFunction

private def TinySeven (allowed : ℕ → Prop) : Prop :=
  ∀ b q j : ℕ, b.factorization 3=7 → ¬5∣b → 1<b → q.Prime → b.Coprime q →
    (∀ p∈b.primeFactors,p<q) →
    let n := b*q^(j+2)
    n<10^21 → Odd n → 5<n.primeFactors.card → allowed n.primeFactors.card →
    let P := ∑ d∈b.properDivisors,(d:ℤ)
    let E := (sigma 1 n:ℤ)-2*(n:ℤ)
    0<(b:ℤ)-P → (q:ℤ)=2*P/((b:ℤ)-P)+2 → 0<E → E<147 →
    (¬ ∃ S⊆b.divisors,∑ d∈S,(d:ℤ)=E) → False

def H1 : Prop := TinySeven (fun count => count = 6)
def H2 : Prop := TinySeven (fun count => count = 7)
def H3 : Prop := TinySeven (fun count => count = 8)

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro six seven eight b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd count countMax deficiency primeEq positive small noSubset
  by_cases atSix : (b*q^(j+2)).primeFactors.card = 6
  · exact six b q j value noFive base prime coprime largest bound odd count atSix
      deficiency primeEq positive small noSubset
  by_cases atSeven : (b*q^(j+2)).primeFactors.card = 7
  · exact seven b q j value noFive base prime coprime largest bound odd count atSeven
      deficiency primeEq positive small noSubset
  exact eight b q j value noFive base prime coprime largest bound odd count (by omega)
    deficiency primeEq positive small noSubset

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
