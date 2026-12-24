import OMAReductions.R_mo_334650_R1

namespace OMA.R_mo_334650_R1_H2_R1

/-- Case `p % 4 = 1` of `mo-334650.R1.H2`. -/
def H1 : Prop :=
  ∀ p : ℕ, p % 4 = 1 → p.Prime → p ≠ 2 → ∀ F : Finset ℕ, ∃ P Q : Finset ℕ,
    Disjoint P Q ∧ Disjoint (P ∪ Q) F ∧ (∀ q ∈ P ∪ Q, q.Prime ∧ q ≠ 2) ∧
    (∏ q ∈ P, ((q : ℚ) - 1)) = ((p : ℚ) - 1) * ∏ q ∈ Q, ((q : ℚ) - 1)

/-- Case `p % 4 = 3` of `mo-334650.R1.H2`. -/
def H2 : Prop :=
  ∀ p : ℕ, p % 4 = 3 → p.Prime → p ≠ 2 → ∀ F : Finset ℕ, ∃ P Q : Finset ℕ,
    Disjoint P Q ∧ Disjoint (P ∪ Q) F ∧ (∀ q ∈ P ∪ Q, q.Prime ∧ q ≠ 2) ∧
    (∏ q ∈ P, ((q : ℚ) - 1)) = ((p : ℚ) - 1) * ∏ q ∈ Q, ((q : ℚ) - 1)

/-- Even case of `mo-334650.R1.H2`. -/
def H3 : Prop :=
  ∀ p : ℕ, Even p → p.Prime → p ≠ 2 → ∀ F : Finset ℕ, ∃ P Q : Finset ℕ,
    Disjoint P Q ∧ Disjoint (P ∪ Q) F ∧ (∀ q ∈ P ∪ Q, q.Prime ∧ q ≠ 2) ∧
    (∏ q ∈ P, ((q : ℚ) - 1)) = ((p : ℚ) - 1) * ∏ q ∈ Q, ((q : ℚ) - 1)

theorem main : H1 → H2 → H3 → OMA.R_mo_334650_R1.H2 := by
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

end OMA.R_mo_334650_R1_H2_R1
