import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1

-- Case 3 splits at the second-largest entry minus the second positive entry.
-- The large region uses a separate locally dense restricted sumset bound.
-- Credit: @auto-network

namespace OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1_H3_R1
open OMA.S_arxiv_2608_04760

def H1 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 10 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a
  ≠ l ∧ 2 * A.card ≤ a + 4) → (∀ (B : Finset ℕ) (m : ℕ), 3 ≤ B.card → B.card < A.card → B.card ≠ 7 → 0 ∈ B → m ∈ B → (∀ b ∈
  B, b ≤ m) → B.gcd id = 1 → 2 * B.card ≤ m + 2 → 3 * B.card - 7 ≤ (restrictedSumset B).card) → (∀ (A : Finset ℕ) (l : ℕ), 7
  < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) → 3 * A.card - 7 ≤
  (restrictedSumset A).card) → (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 *
  A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) → 3 * A.card - 7 ≤ (restrictedSumset A).card) → (∀ (A : Finset ℕ) (l
  : ℕ), 3 ≤ A.card → A.card ≤ 9 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 2 → 3 * A.card - 7 ≤
  (restrictedSumset A).card ∨ (A.card = 7 ∧ ∃ p q : ℕ, 0 < p ∧ p < q ∧ p.Coprime q ∧ A = {0, p, q, p + q, 2 * p + q, p + 2 *
  q, 2 * p + 2 * q})) → (∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → (∀ a ∈ A, a
  ≠ 0 → a ≠ l → a < 2 * (A.filter (· < a)).card) → 2 * A.card ≤ l + 2 → 3 * A.card - 7 ≤ (restrictedSumset A).card ∧
  ((restrictedSumset A).card = 3 * A.card - 7 → (A.card % 3 = 0 ∧ A = (Finset.range (A.card - 2)).filter (· % 3 = 0) ∪
  (Finset.Icc 1 (2 * A.card - 2)).filter (· % 3 = 1)) ∨ (A.card % 3 = 1 ∧ A = (Finset.range (2 * A.card - 1)).filter (· % 3 =
  0) ∪ (Finset.Icc 1 (A.card - 3)).filter (· % 3 = 1)))) → ¬ (∀ a ∈ A, ∀ b ∈ A, a ≠ 0 → b ≠ l → b + 6 < 2 * A.card + a) → ¬
  (∀ x ∈ A, ∀ y ∈ A, 0 < x → x < y → l + 6 < 2 * A.card + y) → (∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, 0 < x ∧ x < y ∧ y < z ∧ 2 * A.card
  + z ≤ l + 8) → ¬ (∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, 0 < x ∧ x < y ∧ z ≠ l ∧ 2 * A.card + y ≤ z + 8) → 3 * A.card - 7 ≤
  (restrictedSumset A).card

def H2 : Prop :=
  (∀ (B : Finset ℕ) (m : ℕ), 7 ≤ B.card → 0 ∈ B → m ∈ B → (∀ x ∈ B, x ≤ m) → B.gcd id = 1 → (∀ x ∈ B, x ≠ 0 → x ≠ m → x < 2 *
  (B.filter (· < x)).card) → 2 * B.card ≤ m + 2 → B.filter (· ≤ 5) = {0,1,3,5} → B.filter (· ≤ 8) ≠ {0,1,3,5,6,8} → 3 *
  B.card - 5 ≤ (restrictedSumset B).card)

def H3 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 10 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a
  ≠ l ∧ 2 * A.card ≤ a + 4) → (∀ (B : Finset ℕ) (m : ℕ), 3 ≤ B.card → B.card < A.card → B.card ≠ 7 → 0 ∈ B → m ∈ B → (∀ b ∈
  B, b ≤ m) → B.gcd id = 1 → 2 * B.card ≤ m + 2 → 3 * B.card - 7 ≤ (restrictedSumset B).card) → (∀ (A : Finset ℕ) (l : ℕ), 7
  < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) → 3
  * A.card - 7 ≤ (restrictedSumset A).card) → (∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → A.card ≤ 9 → 0 ∈ A → l ∈ A → (∀ a ∈ A,
  a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 2 → 3 * A.card - 7 ≤ (restrictedSumset A).card ∨ (A.card = 7 ∧ ∃ p q : ℕ, 0 < p ∧
  p < q ∧ p.Coprime q ∧ A = {0, p, q, p + q, 2 * p + q, p + 2 * q, 2 * p + 2 * q})) → (∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card →
  0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → (∀ a ∈ A, a ≠ 0 → a ≠ l → a < 2 * (A.filter (· < a)).card) → 2 * A.card ≤
  l + 2 → 3 * A.card - 7 ≤ (restrictedSumset A).card ∧ ((restrictedSumset A).card = 3 * A.card - 7 → (A.card % 3 = 0 ∧ A =
  (Finset.range (A.card - 2)).filter (· % 3 = 0) ∪ (Finset.Icc 1 (2 * A.card - 2)).filter (· % 3 = 1)) ∨ (A.card % 3 = 1 ∧ A
  = (Finset.range (2 * A.card - 1)).filter (· % 3 = 0) ∪ (Finset.Icc 1 (A.card - 3)).filter (· % 3 = 1)))) → ¬ (∀ a ∈ A, ∀ b
  ∈ A, a ≠ 0 → b ≠ l → b + 6 < 2 * A.card + a) → ¬ (∀ x ∈ A, ∀ y ∈ A, 0 < x → x < y → l + 6 < 2 * A.card + y) → (∃ x ∈ A, ∃ y
  ∈ A, ∃ z ∈ A, 0 < x ∧ x < y ∧ y < z ∧ 2 * A.card + z ≤ l + 8) → (∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, 0 < x ∧ x < y ∧ z ≠ l ∧ 2 *
  A.card + y ≤ z + 8) → (∀ (B : Finset ℕ) (m : ℕ), 7 ≤ B.card → 0 ∈ B → m ∈ B → (∀ x ∈ B, x ≤ m) → B.gcd id = 1 → (∀ x ∈ B, x
  ≠ 0 → x ≠ m → x < 2 * (B.filter (· < x)).card) → 2 * B.card ≤ m + 2 → B.filter (· ≤ 5) = {0,1,3,5} → B.filter (· ≤ 8) ≠
  {0,1,3,5,6,8} → 3 * B.card - 5 ≤ (restrictedSumset B).card) → 3 * A.card - 7 ≤ (restrictedSumset A).card

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1.H3 := by
  intro hshort hp16 hlong A l hk h0 hl hu hg hd hs hBF hc hG hBC hF hn1 hn2 h3
  by_cases h : ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, 0 < x ∧ x < y ∧ z ≠ l ∧ 2 * A.card + y ≤ z + 8
  · exact hlong A l hk h0 hl hu hg hd hs hBF hG hBC hF hn1 hn2 h3 h hp16
  · exact hshort A l hk h0 hl hu hg hd hs hBF hc hG hBC hF hn1 hn2 h3 h

end OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1_H3_R1
