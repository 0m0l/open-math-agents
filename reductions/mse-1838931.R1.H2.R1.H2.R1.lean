import OMAReductions.R_mse_1838931_R1_H2_R1

namespace OMA.R_mse_1838931_R1_H2_R1_H2_R1

/-- Case `p % 4 = 1` of `mse-1838931.R1.H2.R1.H2`. -/
def H1 : Prop :=
  ∀ p : ℕ, p % 4 = 1 → p.Prime → 5 < p →
  (∀ q : ℕ, q.Prime → 2 < q → ¬ p ∣ q.factorial + 1) →
  (¬ ∃ q : ℕ, q.Prime ∧ q < p ∧ (p ∣ 2*q+1 ∨ 6*q ≡ 1 [MOD p])) →
  ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p]

/-- Case `p % 4 = 3` of `mse-1838931.R1.H2.R1.H2`. -/
def H2 : Prop :=
  ∀ p : ℕ, p % 4 = 3 → p.Prime → 5 < p →
  (∀ q : ℕ, q.Prime → 2 < q → ¬ p ∣ q.factorial + 1) →
  (¬ ∃ q : ℕ, q.Prime ∧ q < p ∧ (p ∣ 2*q+1 ∨ 6*q ≡ 1 [MOD p])) →
  ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p]

/-- Even case of `mse-1838931.R1.H2.R1.H2`. -/
def H3 : Prop :=
  ∀ p : ℕ, Even p → p.Prime → 5 < p →
  (∀ q : ℕ, q.Prime → 2 < q → ¬ p ∣ q.factorial + 1) →
  (¬ ∃ q : ℕ, q.Prime ∧ q < p ∧ (p ∣ 2*q+1 ∨ 6*q ≡ 1 [MOD p])) →
  ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p]

theorem main : H1 → H2 → H3 → OMA.R_mse_1838931_R1_H2_R1.H2 := by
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

end OMA.R_mse_1838931_R1_H2_R1_H2_R1
