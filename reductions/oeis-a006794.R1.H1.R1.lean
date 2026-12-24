import OMAReductions.R_oeis_a006794_R1

namespace OMA.R_oeis_a006794_R1_H1_R1

/-- Case `p % 4 = 1` of `oeis-a006794.R1.H1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p % 4 = 1 → 7 ≤ p → p.Prime → (primorial p - 1).Prime →
    ∃ k : ℕ, k.Prime ∧ p < k ∧ (k : ℝ) < Real.exp 1 * p ∧
      2 ≤ primorial p - k ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ p ^ 2 →
        (a : ZMod (primorial p - k)) ^ (primorial p - k - 1) = 1

/-- Case `p % 4 = 3` of `oeis-a006794.R1.H1`. -/
def H2 : Prop :=
  ∀ p : ℕ, p % 4 = 3 → 7 ≤ p → p.Prime → (primorial p - 1).Prime →
    ∃ k : ℕ, k.Prime ∧ p < k ∧ (k : ℝ) < Real.exp 1 * p ∧
      2 ≤ primorial p - k ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ p ^ 2 →
        (a : ZMod (primorial p - k)) ^ (primorial p - k - 1) = 1

/-- Even case of `oeis-a006794.R1.H1`. -/
def H3 : Prop :=
  ∀ p : ℕ, Even p → 7 ≤ p → p.Prime → (primorial p - 1).Prime →
    ∃ k : ℕ, k.Prime ∧ p < k ∧ (k : ℝ) < Real.exp 1 * p ∧
      2 ≤ primorial p - k ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ p ^ 2 →
        (a : ZMod (primorial p - k)) ^ (primorial p - k - 1) = 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a006794_R1.H1 := by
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

end OMA.R_oeis_a006794_R1_H1_R1
