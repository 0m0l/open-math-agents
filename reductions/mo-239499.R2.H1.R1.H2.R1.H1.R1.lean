import OMAReductions.R_mo_239499_R2_H1_R1_H2_R1

namespace OMA.R_mo_239499_R2_H1_R1_H2_R1_H1_R1

/-- Even case of `mo-239499.R2.H1.R1.H2.R1.H1`. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → 214 < k → k % 4 = 2 → ¬ 3 ∣ k →
  (∀ r ∈ k.primeFactors, r = 2 ∨ r%3 = 1) → ∀ p ∈ (2^k+1 : ℕ).primeFactors, ∀ q ∈ (2^k+1 : ℕ).primeFactors,
  73 < p → p ≤ q → Nat.gcd ((p-1)/2) ((q-1)/2) = k →
  ∀ n : ℕ, n % 2 = 1 → p*q ≠ 4+n^2

/-- Odd case of `mo-239499.R2.H1.R1.H2.R1.H1`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 214 < k → k % 4 = 2 → ¬ 3 ∣ k →
  (∀ r ∈ k.primeFactors, r = 2 ∨ r%3 = 1) → ∀ p ∈ (2^k+1 : ℕ).primeFactors, ∀ q ∈ (2^k+1 : ℕ).primeFactors,
  73 < p → p ≤ q → Nat.gcd ((p-1)/2) ((q-1)/2) = k →
  ∀ n : ℕ, n % 2 = 1 → p*q ≠ 4+n^2

theorem main : H1 → H2 → OMA.R_mo_239499_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 k
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he
  · exact h2 k ho

end OMA.R_mo_239499_R2_H1_R1_H2_R1_H1_R1
