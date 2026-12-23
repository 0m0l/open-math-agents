import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1

/-!
# Separate the counts 209 and 221 from the remaining counts from 99 on

For r = 209 and r = 221, three does not divide r, so 2^r + 1 has a single factor
three, and exactly three of its prime factors are 2 modulo 3.  The cycle of
primes modulo three then puts one of them at position one and the other two at
a shared position, which leaves a very small position search.  H1 covers these
two counts; H2 is the parent hypothesis for the other counts.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1

/-- No squarefree fixed point with 209 or 221 prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n →
    (n.primeFactors.card = 209 ∨ n.primeFactors.card = 221) →
    OeisA245211.a n ≠ n

/-- The remaining counts from 99 on. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → 99 ≤ n.primeFactors.card →
    Odd n.primeFactors.card →
    (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) →
    (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) →
    n.primeFactors.card ≠ 115 → n.primeFactors.card ≠ 133 →
    n.primeFactors.card ≠ 161 → n.primeFactors.card ≠ 185 →
    n.primeFactors.card ≠ 187 → n.primeFactors.card ≠ 205 →
    n.primeFactors.card ≠ 209 → n.primeFactors.card ≠ 221 →
    n.primeFactors.card ≠ 295 →
    OeisA245211.a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 n hs h99 hodd hnp hex h115 h133 h161 h185 h187 h205 h295
  by_cases hc : n.primeFactors.card = 209 ∨ n.primeFactors.card = 221
  · exact h1 n hs hc
  · push_neg at hc
    exact h2 n hs h99 hodd hnp hex h115 h133 h161 h185 h187 h205 hc.1 hc.2 h295

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
