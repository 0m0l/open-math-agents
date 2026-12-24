import OMAReductions.R_oeis_a000043_R1_H2_R1_H1_R1

namespace OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H1_R1

/-- Case `r % 4 = 1` of `oeis-a000043.R1.H2.R1.H1.R1.H1`. -/
def H1 : Prop :=
  ∀ r : ℕ, r % 4 = 1 → 1 < r → r % 6 = 1 → ¬ r.Prime → r ∣ 2 ^ (2 * r - 1) - 1 →
    Nat.Coprime (2 * r - 1) (2 ^ (2 * r) - 1) →
    ¬ ((2 * r - 1) ^ (2 ^ (2 * r) - 2) ≡ 1 [MOD 2 ^ (2 * r) - 1])

/-- Case `r % 4 = 3` of `oeis-a000043.R1.H2.R1.H1.R1.H1`. -/
def H2 : Prop :=
  ∀ r : ℕ, r % 4 = 3 → 1 < r → r % 6 = 1 → ¬ r.Prime → r ∣ 2 ^ (2 * r - 1) - 1 →
    Nat.Coprime (2 * r - 1) (2 ^ (2 * r) - 1) →
    ¬ ((2 * r - 1) ^ (2 ^ (2 * r) - 2) ≡ 1 [MOD 2 ^ (2 * r) - 1])

/-- Even case of `oeis-a000043.R1.H2.R1.H1.R1.H1`. -/
def H3 : Prop :=
  ∀ r : ℕ, Even r → 1 < r → r % 6 = 1 → ¬ r.Prime → r ∣ 2 ^ (2 * r - 1) - 1 →
    Nat.Coprime (2 * r - 1) (2 ^ (2 * r) - 1) →
    ¬ ((2 * r - 1) ^ (2 ^ (2 * r) - 2) ≡ 1 [MOD 2 ^ (2 * r) - 1])

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000043_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 r
  have hmod : r % 4 = 1 ∨ r % 4 = 3 ∨ Even r := by
    rcases Nat.even_or_odd r with he | ho
    · exact Or.inr (Or.inr he)
    · rcases Nat.odd_iff.mp ho with h2
      have h4 : r % 4 = 1 ∨ r % 4 = 3 := by omega
      rcases h4 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  rcases hmod with h | h | h
  · exact h1 r h
  · exact h2 r h
  · exact h3 r h

end OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H1_R1
