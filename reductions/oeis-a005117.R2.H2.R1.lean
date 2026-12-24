import OMAReductions.R_oeis_a005117_R2

open OMA.S_oeis_a005117
open Polynomial hiding coeff
namespace OMA.R_oeis_a005117_R2_H2_R1

/-- Even case of `oeis-a005117.R2.H2`. -/
def H1 : Prop :=
  ∀ m : ℕ, Even m → 2 ≤ m →
    Irreducible (∑ i ∈ Finset.range (m+1), monomial i (coeff i : ℤ)) →
    (∀ p : ℕ, p.Prime → ∃ b : ℕ, ¬ p ∣ ∑ i ∈ Finset.range (m+1), coeff i * b^i) →
    {b : ℕ | (∑ i ∈ Finset.range (m+1), coeff i * b^i).Prime}.Infinite

/-- Odd case of `oeis-a005117.R2.H2`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 2 ≤ m →
    Irreducible (∑ i ∈ Finset.range (m+1), monomial i (coeff i : ℤ)) →
    (∀ p : ℕ, p.Prime → ∃ b : ℕ, ¬ p ∣ ∑ i ∈ Finset.range (m+1), coeff i * b^i) →
    {b : ℕ | (∑ i ∈ Finset.range (m+1), coeff i * b^i).Prime}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a005117_R2.H2 := by
  intro h1 h2 m
  rcases Nat.even_or_odd m with he | ho
  · exact h1 m he
  · exact h2 m ho

end OMA.R_oeis_a005117_R2_H2_R1
