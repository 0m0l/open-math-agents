import OMAReductions.R_oeis_a005479_R1_H2_R1_H1_R1

open OMA.S_oeis_a005479
namespace OMA.R_oeis_a005479_R1_H2_R1_H1_R1_H1_R1

/-- Even case of `oeis-a005479.R1.H2.R1.H1.R1.H1`. -/
def H1 : Prop :=
  ∀ t : ℕ, Even t → 12 ≤ t → t % 4 = 0 →
    lucas (2 ^ t) % 210 = 107 → lucas (2 ^ t) % 11 = 7 →
    2 ^ (t + 1) ∣ lucas (2 ^ t) + 1 → ¬ (lucas (2 ^ t)).Prime

/-- Odd case of `oeis-a005479.R1.H2.R1.H1.R1.H1`. -/
def H2 : Prop :=
  ∀ t : ℕ, Odd t → 12 ≤ t → t % 4 = 0 →
    lucas (2 ^ t) % 210 = 107 → lucas (2 ^ t) % 11 = 7 →
    2 ^ (t + 1) ∣ lucas (2 ^ t) + 1 → ¬ (lucas (2 ^ t)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a005479_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 t
  rcases Nat.even_or_odd t with he | ho
  · exact h1 t he
  · exact h2 t ho

end OMA.R_oeis_a005479_R1_H2_R1_H1_R1_H1_R1
