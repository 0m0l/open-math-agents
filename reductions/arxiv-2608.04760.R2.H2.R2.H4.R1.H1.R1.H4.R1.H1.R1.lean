import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1_H4_R1

-- Reduction arxiv-2608.04760.R2.H2.R2.H4.R1.H1.R1.H4.R1.H1.R1 (stage two, region split for packaging)
-- Credit: @auto-network
-- Split the short third-maximum region by whether 2k-8 and 2k-7 both lie in A.

namespace OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1_H4_R1_H1_R1
open OMA.S_arxiv_2608_04760

def H1 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 10 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) → (∀ (B : Finset ℕ) (m : ℕ), 3 ≤ B.card → B.card < A.card → B.card ≠ 7 → 0 ∈ B → m ∈ B → (∀ b ∈ B, b ≤ m) → B.gcd id = 1 → 2 * B.card ≤ m + 2 → 3 * B.card - 7 ≤ (restrictedSumset B).card) → (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) → 3 * A.card - 7 ≤ (restrictedSumset A).card) → (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) → 3 * A.card - 7 ≤ (restrictedSumset A).card) → (A.filter (fun x => 2 * A.card ≤ x + 6)).card ≤ 2 → (2 * A.card - 8 ∈ A ∧ 2 * A.card - 7 ∈ A) → 3 * A.card - 7 ≤ (restrictedSumset A).card

def H2 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 10 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) → (∀ (B : Finset ℕ) (m : ℕ), 3 ≤ B.card → B.card < A.card → B.card ≠ 7 → 0 ∈ B → m ∈ B → (∀ b ∈ B, b ≤ m) → B.gcd id = 1 → 2 * B.card ≤ m + 2 → 3 * B.card - 7 ≤ (restrictedSumset B).card) → (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) → 3 * A.card - 7 ≤ (restrictedSumset A).card) → (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) → 3 * A.card - 7 ≤ (restrictedSumset A).card) → (∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → A.card ≤ 9 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 2 → 3 * A.card - 7 ≤ (restrictedSumset A).card ∨ (A.card = 7 ∧ ∃ p q : ℕ, 0 < p ∧ p < q ∧ p.Coprime q ∧ A = {0, p, q, p + q, 2 * p + q, p + 2 * q, 2 * p + 2 * q})) → (∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → (∀ a ∈ A, a ≠ 0 → a ≠ l → a < 2 * (A.filter (· < a)).card) → 2 * A.card ≤ l + 2 → 3 * A.card - 7 ≤ (restrictedSumset A).card ∧ ((restrictedSumset A).card = 3 * A.card - 7 → (A.card % 3 = 0 ∧ A = (Finset.range (A.card - 2)).filter (· % 3 = 0) ∪ (Finset.Icc 1 (2 * A.card - 2)).filter (· % 3 = 1)) ∨ (A.card % 3 = 1 ∧ A = (Finset.range (2 * A.card - 1)).filter (· % 3 = 0) ∪ (Finset.Icc 1 (A.card - 3)).filter (· % 3 = 1)))) → ¬ (∀ a ∈ A, ∀ b ∈ A, a ≠ 0 → b ≠ l → b + 6 < 2 * A.card + a) → ¬ (∀ x ∈ A, ∀ y ∈ A, 0 < x → x < y → l + 6 < 2 * A.card + y) → ¬ (∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, 0 < x ∧ x < y ∧ y < z ∧ 2 * A.card + z ≤ l + 8) → (A.filter (fun x => 2 * A.card ≤ x + 6)).card ≤ 2 → ¬ (2 * A.card - 8 ∈ A ∧ 2 * A.card - 7 ∈ A) → 3 * A.card - 7 ≤ (restrictedSumset A).card

theorem main : H1 → H2 → OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 A l hk h0 hl hle hg hlarge hsec hBF hcrit hG hBC hF np1 nq2 nq3 hshort
  by_cases ht : (2 * A.card - 8 ∈ A ∧ 2 * A.card - 7 ∈ A)
  · exact h1 A l hk h0 hl hle hg hlarge hsec hBF hcrit hG hshort ht
  · exact h2 A l hk h0 hl hle hg hlarge hsec hBF hcrit hG hBC hF np1 nq2 nq3 hshort ht

end OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1_H4_R1_H1_R1
