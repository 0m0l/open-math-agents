import OMAReductions.R_oeis_a000720_R1_H1_R1

namespace OMA.R_oeis_a000720_R1_H1_R1_H1_R1

/-- Even case of `oeis-a000720.R1.H1.R1.H1`. -/
def H1 : Prop :=
  ∀ x : ℕ, Even x → 90000 ≤ x → Nat.Prime (2 * x + 1) →
    Nat.primeCounting (2 * x + 1) ≤ Nat.primeCounting x + Nat.primeCounting (x + 1)

/-- Odd case of `oeis-a000720.R1.H1.R1.H1`. -/
def H2 : Prop :=
  ∀ x : ℕ, Odd x → 90000 ≤ x → Nat.Prime (2 * x + 1) →
    Nat.primeCounting (2 * x + 1) ≤ Nat.primeCounting x + Nat.primeCounting (x + 1)

theorem main : H1 → H2 → OMA.R_oeis_a000720_R1_H1_R1.H1 := by
  intro h1 h2 x
  rcases Nat.even_or_odd x with he | ho
  · exact h1 x he
  · exact h2 x ho

end OMA.R_oeis_a000720_R1_H1_R1_H1_R1
