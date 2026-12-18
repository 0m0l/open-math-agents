import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1

-- Reduction arxiv-2608.04760.R2.H2.R2.H4.R1.H2.R1.H3.R1 (stage two, base case; certificate steps)
-- Credit: @auto-network
-- Children: S8_a, S8_b, S9_K9L0111, S9_K9L1011 (tooling packing).

namespace OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1_H3_R1
open OMA.S_arxiv_2608_04760

def H1 : Prop :=
  ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 8) → a 0 = 0 → (Finset.range 8).gcd a = 1 → 14 ≤ a 7 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 5) ∧ ¬ (a 1 + a 4 = a 7)) ∨
      (¬ (a 1 + a 2 = a 3) ∧ a 1 + a 3 = a 5 ∧ ¬ (a 1 + a 4 = a 7)) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 5) ∧ a 1 + a 4 = a 7) ∨
      (a 1 + a 2 = a 3 ∧ a 1 + a 4 = a 7)) →
    17 ≤ (restrictedSumset ((Finset.range 8).image a)).card

def H2 : Prop :=
  ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 8) → a 0 = 0 → (Finset.range 8).gcd a = 1 → 14 ≤ a 7 →
    ((a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 5) ∧ ¬ (a 1 + a 4 = a 7)) ∨
      (a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 5 ∧ ¬ (a 1 + a 4 = a 7)) ∨
      (¬ (a 1 + a 2 = a 3) ∧ a 1 + a 3 = a 5 ∧ a 1 + a 4 = a 7) ∨
      (a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 5 ∧ a 1 + a 4 = a 7)) →
    17 ≤ (restrictedSumset ((Finset.range 8).image a)).card

def H3 : Prop :=
  ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ a 1 + a 3 = a 4 ∧ a 1 + a 4 = a 5 ∧ a 1 + a 6 = a 7)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card

def H4 : Prop :=
  ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 4) ∧ a 1 + a 4 = a 5 ∧ a 1 + a 6 = a 7)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_⟩
  · intro a hm h0 hg hl
    by_cases e1 : a 1 + a 2 = a 3
    · by_cases e7 : a 1 + a 3 = a 5
      · by_cases e12 : a 1 + a 4 = a 7
        · exact h2 a hm h0 hg hl (Or.inr (Or.inr (Or.inr (⟨e1, e7, e12⟩))))
        · exact h2 a hm h0 hg hl (Or.inr (Or.inl (⟨e1, e7, e12⟩)))
      · by_cases e12 : a 1 + a 4 = a 7
        · exact h1 a hm h0 hg hl (Or.inr (Or.inr (Or.inr (⟨e1, e12⟩))))
        · exact h2 a hm h0 hg hl (Or.inl (⟨e1, e7, e12⟩))
    · by_cases e7 : a 1 + a 3 = a 5
      · by_cases e12 : a 1 + a 4 = a 7
        · exact h2 a hm h0 hg hl (Or.inr (Or.inr (Or.inl (⟨e1, e7, e12⟩))))
        · exact h1 a hm h0 hg hl (Or.inr (Or.inl (⟨e1, e7, e12⟩)))
      · by_cases e12 : a 1 + a 4 = a 7
        · exact h1 a hm h0 hg hl (Or.inr (Or.inr (Or.inl (⟨e1, e7, e12⟩))))
        · exact h1 a hm h0 hg hl (Or.inl (⟨e1, e7, e12⟩))
  · intro a hm h0 hg hl hd
    rcases hd with h | h
    · exact h3 a hm h0 hg hl (h)
    · exact h4 a hm h0 hg hl (h)

end OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1_H3_R1
