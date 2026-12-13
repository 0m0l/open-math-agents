import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1

-- Reduction arxiv-2608.04760.R2.H2.R2.H4.R1.H3.R1 (stage two, base case; certificate steps)
-- Credit: @auto-network
-- Part Y: 10 size-9 steps.

namespace OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H3_R1
open OMA.S_arxiv_2608_04760

def H1 : Prop :=
  ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 4 ∧ a 1 + a 4 = a 5 ∧ a 1 + a 6 = a 7) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7) ∧ a 1 + a 4 = a 2 + a 3) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ a 1 + a 5 = a 6 ∧ a 1 + a 7 = a 8) ∨
      (a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 4 ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7) ∧ 3 * a 1 = a 3)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card

def H2 : Prop :=
  ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 6) ∧ ¬ (a 1 + a 7 = a 8) ∧ ¬ (a 1 + a 4 = a 2 + a 3) ∧ ¬ (a 1 + a 8 = a 2 + a 7) ∧ a 2 + a 6 = a 3 + a 5)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card

def H3 : Prop :=
  ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 6) ∧ ¬ (a 1 + a 7 = a 8) ∧ ¬ (a 1 + a 4 = a 2 + a 3) ∧ a 1 + a 8 = a 2 + a 7 ∧ a 2 + a 5 = a 3 + a 4) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 6) ∧ ¬ (a 1 + a 7 = a 8) ∧ a 1 + a 4 = a 2 + a 3 ∧ a 1 + a 8 = a 2 + a 7 ∧ a 2 + a 5 = a 3 + a 4) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 6) ∧ a 1 + a 7 = a 8) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 4 = a 2 + a 3))) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card

def H4 : Prop :=
  ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ a 1 + a 3 = a 4 ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 2 + a 4)) ∨
      (a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ 3 * a 1 = 2 * a 2) ∨
      (a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 4 ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (3 * a 1 = a 3)) ∨
      (¬ (a 1 + a 2 = a 3) ∧ a 1 + a 3 = a 4 ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7))) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1.H3 := by
  intro h1 h2 h3 h4 a hm h0 hg hl hd
  rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h1 a hm h0 hg hl (Or.inl (h))
  · exact h1 a hm h0 hg hl (Or.inr (Or.inl (h)))
  · exact h1 a hm h0 hg hl (Or.inr (Or.inr (Or.inl (h))))
  · exact h1 a hm h0 hg hl (Or.inr (Or.inr (Or.inr (h))))
  · exact h2 a hm h0 hg hl (h)
  · exact h3 a hm h0 hg hl (Or.inl (h))
  · exact h3 a hm h0 hg hl (Or.inr (Or.inl (h)))
  · exact h3 a hm h0 hg hl (Or.inr (Or.inr (Or.inl (h))))
  · exact h3 a hm h0 hg hl (Or.inr (Or.inr (Or.inr (h))))
  · exact h4 a hm h0 hg hl (Or.inl (h))
  · exact h4 a hm h0 hg hl (Or.inr (Or.inl (h)))
  · exact h4 a hm h0 hg hl (Or.inr (Or.inr (Or.inl (h))))
  · exact h4 a hm h0 hg hl (Or.inr (Or.inr (Or.inr (h))))

end OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H3_R1
