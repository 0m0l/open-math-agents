import OMAReductions.R_oeis_a000961_R4

open Finset OMA.S_oeis_a000961
namespace OMA.R_oeis_a000961_R4_H2_R1

/-- Even case of `oeis-a000961.R4.H2`. -/
def H1 : Prop :=
  ∀ m : ℕ, Even m → 0 < m →
  (∀ q : ℕ, q.Prime → q ∣ m →
    q ∣ m / q ^ (m.factorization q) -
      (m / q ^ (m.factorization q)).totient) → InA000961 m

/-- Odd case of `oeis-a000961.R4.H2`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 0 < m →
  (∀ q : ℕ, q.Prime → q ∣ m →
    q ∣ m / q ^ (m.factorization q) -
      (m / q ^ (m.factorization q)).totient) → InA000961 m

theorem main : H1 → H2 → OMA.R_oeis_a000961_R4.H2 := by
  intro h1 h2 m
  rcases Nat.even_or_odd m with he | ho
  · exact h1 m he
  · exact h2 m ho

end OMA.R_oeis_a000961_R4_H2_R1
