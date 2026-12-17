import OMAReductions.R_oeis_a260406_R2

-- Reduction oeis-a260406.R2.H1.R1 of step oeis-a260406.R2.H1
-- Credit: @EN1AK

/-!
The residual squarefree case is separated according to the upper factor
`m^2+1`.  In the prime case there is just one upper local order condition.
In the composite case squarefreeness instead permits a product of distinct
prime conditions.  These two cases need different order estimates.
-/

namespace OMA.R_oeis_a260406_R2_H1_R1

/-- The upper factor is prime, so its local condition concerns one prime. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → 4 ∣ m → (¬ ∃ e : ℕ, m = 2 ^ e) →
    m % 9 ≠ 1 → m % 9 ≠ 8 →
    (∀ p k c : ℕ, p.Prime → 0 < k → m - 1 = p ^ k * c → 7 < c) →
    Squarefree (m ^ 4 - 1) → (m ^ 2 + 1).Prime →
    ¬ (∀ p ∈ (m ^ 4 - 1).primeFactors,
      p ^ ((m ^ 4 - 1).factorization p) ∣ 2 ^ Nat.gcd m (p - 1) - 1)

/-- The upper factor is composite, giving the squarefree multi-prime case. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → 4 ∣ m → (¬ ∃ e : ℕ, m = 2 ^ e) →
    m % 9 ≠ 1 → m % 9 ≠ 8 →
    (∀ p k c : ℕ, p.Prime → 0 < k → m - 1 = p ^ k * c → 7 < c) →
    Squarefree (m ^ 4 - 1) → ¬ (m ^ 2 + 1).Prime →
    ¬ (∀ p ∈ (m ^ 4 - 1).primeFactors,
      p ^ ((m ^ 4 - 1).factorization p) ∣ 2 ^ Nat.gcd m (p - 1) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a260406_R2.H1 := by
  intro hprime hcomposite m hm hfour hpow hnine hnine' hpred hsq
  by_cases hupper : (m ^ 2 + 1).Prime
  · exact hprime m hm hfour hpow hnine hnine' hpred hsq hupper
  · exact hcomposite m hm hfour hpow hnine hnine' hpred hsq hupper

end OMA.R_oeis_a260406_R2_H1_R1
