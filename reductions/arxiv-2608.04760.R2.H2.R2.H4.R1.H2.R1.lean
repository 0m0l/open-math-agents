import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1

-- Reduction arxiv-2608.04760.R2.H2.R2.H4.R1.H2.R1 (stage two, base case; certificate steps)
-- Credit: @auto-network
-- Part X: sizes 3 to 7, Theorem F, size 8 and seven size-9 steps.

namespace OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1
open OMA.S_arxiv_2608_04760

def H1 : Prop :=
  (∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → A.card ≤ 7 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
      A.gcd id = 1 → 2 * A.card ≤ l + 2 → 3 * A.card - 7 ≤ (restrictedSumset A).card ∨
        (A.card = 7 ∧ ∃ p q : ℕ, 0 < p ∧ p < q ∧ p.Coprime q ∧
          A = {0, p, q, p + q, 2 * p + q, p + 2 * q, 2 * p + 2 * q})) ∧
  (∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
      (∀ a ∈ A, a ≠ 0 → a ≠ l → a < 2 * (A.filter (· < a)).card) → 2 * A.card ≤ l + 2 →
      3 * A.card - 7 ≤ (restrictedSumset A).card ∧
      ((restrictedSumset A).card = 3 * A.card - 7 →
        (A.card % 3 = 0 ∧ A = (Finset.range (A.card - 2)).filter (· % 3 = 0) ∪
          (Finset.Icc 1 (2 * A.card - 2)).filter (· % 3 = 1)) ∨
        (A.card % 3 = 1 ∧ A = (Finset.range (2 * A.card - 1)).filter (· % 3 = 0) ∪
          (Finset.Icc 1 (A.card - 3)).filter (· % 3 = 1))))

def H2 : Prop :=
  ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 4 ∧ ¬ (a 1 + a 4 = a 5) ∧ a 1 + a 6 = a 7)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card

def H3 : Prop :=
  (∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 8) → a 0 = 0 → (Finset.range 8).gcd a = 1 → 14 ≤ a 7 →
    17 ≤ (restrictedSumset ((Finset.range 8).image a)).card) ∧
  (∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ a 1 + a 3 = a 4 ∧ a 1 + a 4 = a 5 ∧ a 1 + a 6 = a 7) ∨
      (a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 4) ∧ a 1 + a 4 = a 5 ∧ a 1 + a 6 = a 7)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card)

def H4 : Prop :=
  ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 4 ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7)) ∨
      (a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ a 1 + a 6 = a 7) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ a 1 + a 4 = a 5 ∧ a 1 + a 6 = a 7) ∨
      (¬ (a 1 + a 2 = a 3) ∧ a 1 + a 3 = a 4 ∧ ¬ (a 1 + a 4 = a 5) ∧ a 1 + a 6 = a 7)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1.H2 := by
  intro h1 h2 h3 h4
  refine ⟨h1.1, h1.2, h3.1, ?_⟩
  intro a hm h0 hg hl hd
  rcases hd with h | h | h | h | h | h | h
  · exact h2 a hm h0 hg hl (h)
  · exact h3.2 a hm h0 hg hl (Or.inl (h))
  · exact h3.2 a hm h0 hg hl (Or.inr (h))
  · exact h4 a hm h0 hg hl (Or.inl (h))
  · exact h4 a hm h0 hg hl (Or.inr (Or.inl (h)))
  · exact h4 a hm h0 hg hl (Or.inr (Or.inr (Or.inl (h))))
  · exact h4 a hm h0 hg hl (Or.inr (Or.inr (Or.inr (h))))

end OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1
