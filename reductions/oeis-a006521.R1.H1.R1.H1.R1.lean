import OMAReductions.R_oeis_a006521_R1_H1_R1

namespace OMA.R_oeis_a006521_R1_H1_R1_H1_R1

/-- Case `p % 4 = 1` of `oeis-a006521.R1.H1.R1.H1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p % 4 = 1 → 50000 < p → p.Prime → (p % 8 = 1 ∨ p % 8 = 3) → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    orderOf (2 : ZMod p) % 4 = 2 →
    ∀ n : ℕ, 1 < n → Odd n → 3 ∣ n → p ∣ n → n ∣ 2 ^ n + 1 → ¬ p ∣ 2 ^ n + 1

/-- Case `p % 4 = 3` of `oeis-a006521.R1.H1.R1.H1`. -/
def H2 : Prop :=
  ∀ p : ℕ, p % 4 = 3 → 50000 < p → p.Prime → (p % 8 = 1 ∨ p % 8 = 3) → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    orderOf (2 : ZMod p) % 4 = 2 →
    ∀ n : ℕ, 1 < n → Odd n → 3 ∣ n → p ∣ n → n ∣ 2 ^ n + 1 → ¬ p ∣ 2 ^ n + 1

/-- Even case of `oeis-a006521.R1.H1.R1.H1`. -/
def H3 : Prop :=
  ∀ p : ℕ, Even p → 50000 < p → p.Prime → (p % 8 = 1 ∨ p % 8 = 3) → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    orderOf (2 : ZMod p) % 4 = 2 →
    ∀ n : ℕ, 1 < n → Odd n → 3 ∣ n → p ∣ n → n ∣ 2 ^ n + 1 → ¬ p ∣ 2 ^ n + 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a006521_R1_H1_R1.H1 := by
  intro h1 h2 h3 p
  have hmod : p % 4 = 1 ∨ p % 4 = 3 ∨ Even p := by
    rcases Nat.even_or_odd p with he | ho
    · exact Or.inr (Or.inr he)
    · rcases Nat.odd_iff.mp ho with h2
      have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases h4 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  rcases hmod with h | h | h
  · exact h1 p h
  · exact h2 p h
  · exact h3 p h

end OMA.R_oeis_a006521_R1_H1_R1_H1_R1
