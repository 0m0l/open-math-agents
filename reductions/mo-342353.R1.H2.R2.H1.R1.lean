import OMAReductions.R_mo_342353_R1_H2_R2

namespace OMA.R_mo_342353_R1_H2_R2_H1_R1

/-- Case `p % 4 = 1` of `mo-342353.R1.H2.R2.H1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p % 4 = 1 → p.Prime → 8193 < p →
    ¬ ((p-1).choose ((p-1)/2) : ℤ) ≡ (-1)^((p-1)/2)*4^(p-1) [ZMOD (p:ℤ)^6]

/-- Case `p % 4 = 3` of `mo-342353.R1.H2.R2.H1`. -/
def H2 : Prop :=
  ∀ p : ℕ, p % 4 = 3 → p.Prime → 8193 < p →
    ¬ ((p-1).choose ((p-1)/2) : ℤ) ≡ (-1)^((p-1)/2)*4^(p-1) [ZMOD (p:ℤ)^6]

/-- Even case of `mo-342353.R1.H2.R2.H1`. -/
def H3 : Prop :=
  ∀ p : ℕ, Even p → p.Prime → 8193 < p →
    ¬ ((p-1).choose ((p-1)/2) : ℤ) ≡ (-1)^((p-1)/2)*4^(p-1) [ZMOD (p:ℤ)^6]

theorem main : H1 → H2 → H3 → OMA.R_mo_342353_R1_H2_R2.H1 := by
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

end OMA.R_mo_342353_R1_H2_R2_H1_R1
