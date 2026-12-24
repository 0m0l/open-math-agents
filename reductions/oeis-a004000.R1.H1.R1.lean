import OMAReductions.R_oeis_a004000_R1

namespace OMA.R_oeis_a004000_R1_H1_R1

/-- Even case of `oeis-a004000.R1.H1`. -/
def H1 : Prop :=
  ∀ m : ℕ, Even m → 1 ≤ m →
    (∃ i j : ℕ, (OMA.S_oeis_a004000.rats)^[i] m = (OMA.S_oeis_a004000.rats)^[j] 1) ∨
      (∃ B : ℕ, ∀ i : ℕ, (OMA.S_oeis_a004000.rats)^[i] m ≤ B)

/-- Odd case of `oeis-a004000.R1.H1`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 1 ≤ m →
    (∃ i j : ℕ, (OMA.S_oeis_a004000.rats)^[i] m = (OMA.S_oeis_a004000.rats)^[j] 1) ∨
      (∃ B : ℕ, ∀ i : ℕ, (OMA.S_oeis_a004000.rats)^[i] m ≤ B)

theorem main : H1 → H2 → OMA.R_oeis_a004000_R1.H1 := by
  intro h1 h2 m
  rcases Nat.even_or_odd m with he | ho
  · exact h1 m he
  · exact h2 m ho

end OMA.R_oeis_a004000_R1_H1_R1
