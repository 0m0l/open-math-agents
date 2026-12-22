import OMAReductions.R_mo_443850_R1

namespace OMA.R_mo_443850_R1_H2_R1

open Finset

/-- Primes `524 ≤ p ≤ 550` (`p ∈ {541, 547}`): sieve excess `2 + ∑ x ∈ A, hits x < M.card`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 524 ≤ p → p ≤ 550 →
    let M := (range p).filter fun m => m.Prime ∧ m % 4 = 1 ∧ p < 4*m ∧ 2*m < p
    let A := (M ×ˢ range p).filter fun x =>
      x.2 ≤ 2*x.1 ∧ 5*x.1 ∣ p^2 + x.2^2
    let hits := fun x : ℕ × ℕ =>
      let b := (p^2 + x.2^2) / (5*x.1)
      (if 5 ∣ b then 1 else 0) + ((range (b.sqrt + 1)).filter fun q =>
        q.Prime ∧ q^2 ∣ b).card
    2 + ∑ x ∈ A, hits x < M.card

/-- Remaining primes `551 ≤ p`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 551 ≤ p →
    let M := (range p).filter fun m => m.Prime ∧ m % 4 = 1 ∧ p < 4*m ∧ 2*m < p
    let A := (M ×ˢ range p).filter fun x =>
      x.2 ≤ 2*x.1 ∧ 5*x.1 ∣ p^2 + x.2^2
    let hits := fun x : ℕ × ℕ =>
      let b := (p^2 + x.2^2) / (5*x.1)
      (if 5 ∣ b then 1 else 0) + ((range (b.sqrt + 1)).filter fun q =>
        q.Prime ∧ q^2 ∣ b).card
    2 + ∑ x ∈ A, hits x < M.card

theorem main : H1 → H2 → OMA.R_mo_443850_R1.H2 := by
  intro h1 h2 p hp h524
  by_cases hle : p ≤ 550
  · exact h1 p hp h524 hle
  · exact h2 p hp (by omega)

end OMA.R_mo_443850_R1_H2_R1
