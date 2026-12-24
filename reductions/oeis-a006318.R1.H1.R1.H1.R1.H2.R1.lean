import OMAReductions.R_oeis_a006318_R1_H1_R1_H1_R1

open Polynomial OMA.S_oeis_a006318
namespace OMA.R_oeis_a006318_R1_H1_R1_H1_R1_H2_R1

/-- Case `n % 4 = 1` of `oeis-a006318.R1.H1.R1.H1.R1.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 4 = 1 → 43 < n → n.Prime →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p < n * (n + 1) ∧
      schroderPoly p n ∣ (X ^ (p ^ n) - X : (ZMod p)[X])

/-- Case `n % 4 = 3` of `oeis-a006318.R1.H1.R1.H1.R1.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 4 = 3 → 43 < n → n.Prime →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p < n * (n + 1) ∧
      schroderPoly p n ∣ (X ^ (p ^ n) - X : (ZMod p)[X])

/-- Even case of `oeis-a006318.R1.H1.R1.H1.R1.H2`. -/
def H3 : Prop :=
  ∀ n : ℕ, Even n → 43 < n → n.Prime →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p < n * (n + 1) ∧
      schroderPoly p n ∣ (X ^ (p ^ n) - X : (ZMod p)[X])

theorem main : H1 → H2 → H3 → OMA.R_oeis_a006318_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 n
  have hmod : n % 4 = 1 ∨ n % 4 = 3 ∨ Even n := by
    rcases Nat.even_or_odd n with he | ho
    · exact Or.inr (Or.inr he)
    · rcases Nat.odd_iff.mp ho with h2
      have h4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
      rcases h4 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  rcases hmod with h | h | h
  · exact h1 n h
  · exact h2 n h
  · exact h3 n h

end OMA.R_oeis_a006318_R1_H1_R1_H1_R1_H2_R1
