import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → ¬ 5 ∣ n → 7 ∣ n → n.factorization 3 = 9 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → ¬ 5 ∣ n → 7 ∣ n → n.factorization 3 = 5 → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → 2 ≤ n.factorization 3 → n.factorization 3 < 9 → n.factorization 3 ≠ 5 → ¬ 5 ∣ n → 7 ∣ n → n.Pseudoperfect

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro hv9 hv5 hrest n hn ho ha hp h3 hc hlo hhi hn5 h7
  by_cases he9 : n.factorization 3 = 9
  · exact hv9 n hn ho ha hp h3 hc hn5 h7 he9
  by_cases he5 : n.factorization 3 = 5
  · exact hv5 n hn ho ha hp h3 hc hn5 h7 he5
  exact hrest n hn ho ha hp h3 hc hlo (by omega) he5 hn5 h7

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
