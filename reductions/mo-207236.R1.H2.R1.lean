import OMAReductions.R_mo_207236_R1

namespace OMA.R_mo_207236_R1_H2_R1

/-- Case `n % 4 = 1` of `mo-207236.R1.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 4 = 1 → (Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n) *
      (Nat.nth Nat.Prime (n + 2) - Nat.nth Nat.Prime (n + 1)) < 2 * Nat.nth Nat.Prime (n + 1)

/-- Case `n % 4 = 3` of `mo-207236.R1.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 4 = 3 → (Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n) *
      (Nat.nth Nat.Prime (n + 2) - Nat.nth Nat.Prime (n + 1)) < 2 * Nat.nth Nat.Prime (n + 1)

/-- Even case of `mo-207236.R1.H2`. -/
def H3 : Prop :=
  ∀ n : ℕ, Even n → (Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n) *
      (Nat.nth Nat.Prime (n + 2) - Nat.nth Nat.Prime (n + 1)) < 2 * Nat.nth Nat.Prime (n + 1)

theorem main : H1 → H2 → H3 → OMA.R_mo_207236_R1.H2 := by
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

end OMA.R_mo_207236_R1_H2_R1
