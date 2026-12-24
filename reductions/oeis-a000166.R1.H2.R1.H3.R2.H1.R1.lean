import OMAReductions.R_oeis_a000166_R1_H2_R1_H3_R2

namespace OMA.R_oeis_a000166_R1_H2_R1_H3_R2_H1_R1

/-- Case `p % 4 = 1` of `oeis-a000166.R1.H2.R1.H3.R2.H1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p % 4 = 1 → p.Prime → p ≤ 2^40 →
  ((-1 : ℤ)^(p-1) * numDerangements (p-1)) ≡ 1 [ZMOD (p : ℤ)] → p = 3 ∨ p = 11

/-- Case `p % 4 = 3` of `oeis-a000166.R1.H2.R1.H3.R2.H1`. -/
def H2 : Prop :=
  ∀ p : ℕ, p % 4 = 3 → p.Prime → p ≤ 2^40 →
  ((-1 : ℤ)^(p-1) * numDerangements (p-1)) ≡ 1 [ZMOD (p : ℤ)] → p = 3 ∨ p = 11

/-- Even case of `oeis-a000166.R1.H2.R1.H3.R2.H1`. -/
def H3 : Prop :=
  ∀ p : ℕ, Even p → p.Prime → p ≤ 2^40 →
  ((-1 : ℤ)^(p-1) * numDerangements (p-1)) ≡ 1 [ZMOD (p : ℤ)] → p = 3 ∨ p = 11

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000166_R1_H2_R1_H3_R2.H1 := by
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

end OMA.R_oeis_a000166_R1_H2_R1_H3_R2_H1_R1
