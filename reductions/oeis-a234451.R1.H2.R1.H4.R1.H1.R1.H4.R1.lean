import OMAReductions.R_oeis_a234451_R1_H2_R1_H4_R1_H1_R1

-- Credit: @The-Little-Bee
-- The last three primes have separate elliptic certificates. Keeping them
-- as individual steps lets each certificate fit the single-file budget.
namespace OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H1_R1_H4_R1

def H1 : Prop :=
  Nat.Prime (2 ^ 784 + 3) ∧
  Nat.Prime (2 ^ 1110 + 3) ∧
  Nat.Prime (2 ^ 2008 + 3) ∧
  Nat.Prime (2 ^ 1704 + 3) ∧
  Nat.Prime (2 ^ 2139 + 3) ∧
  Nat.Prime (2 ^ 2191 + 3) ∧
  Nat.Prime (2 ^ 2367 + 3) ∧
  Nat.Prime (2 ^ 2370 + 3)

def H2 : Prop := Nat.Prime (2 ^ 4002 + 3)

def H3 : Prop := Nat.Prime (2 ^ 4060 + 3)

def H4 : Prop := Nat.Prime (2 ^ 4062 + 3)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro small p4002 p4060 p4062
  obtain ⟨p784, p1110, p2008, p1704, p2139, p2191, p2367, p2370⟩ := small
  exact ⟨p784, p1110, p2008, p1704, p2139, p2191, p2367, p2370, p4002, p4060, p4062⟩

end OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H1_R1_H4_R1
