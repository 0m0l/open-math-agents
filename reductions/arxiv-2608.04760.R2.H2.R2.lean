import OMAReductions.R_arxiv_2608_04760_R2

-- Reduction arxiv-2608.04760.R2.H2.R2 of step H2 of arxiv-2608.04760.R2 (l >= 2k-2, some a < l with a >= 2k-4;
-- Wang-Tang arXiv 2608.04760v2, Theorem 1.1). Credit: @auto-network
-- H1: the critical diameters l = 2k-4, 2k-3 for k > 7 (Wang-Tang, CDM Thm 1.5).
-- H2: the repaired critical bound at k <= 7 (two exceptions at k = 7) and the finite table of the inverse theorem at
--     l = 2k-3 for 7 <= k <= 12. H3: Theorem 1.1 of arXiv 2402.01471v3 (= v2 Theorem G) from those inputs and H1.
-- H4: the step itself, given H1 and Theorem G (its induction uses both).

namespace OMA.R_arxiv_2608_04760_R2_H2_R2
open OMA.S_arxiv_2608_04760 Finset

def H1 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) → 3 * A.card - 7 ≤ (restrictedSumset A).card

def H2 : Prop :=
  (∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → A.card ≤ 7 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
      (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) →
      3 * A.card - 7 ≤ (restrictedSumset A).card ∨ A = {0, 1, 4, 5, 6, 9, 10} ∨ A = {0, 2, 3, 5, 7, 8, 10}) ∧
  (∀ q ∈ Icc 7 12,
      let l := 2 * q - 3
      ∀ w₁ ∈ Ico 1 l, ∀ w₂ ∈ Ico (w₁ + 1) l,
        let d := w₂ - w₁
        let m := d.gcd l
        let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
        ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
          let A := insert l (((U.product (range (l / m))).image (fun p ↦ p.1 + p.2 * m)) ∪
            ((range ((l / m + 1) / 2)).image (fun i ↦ (v + i * d) % l)))
          A.card = q → 0 ∈ A →
          ((l - 1 ∈ A → l - 3 ∉ A → (restrictedSumset A).card = 3 * q - 7 →
            ∀ n ∈ Ico (l + 3) (2 * l), 3 * q - 4 ≤ (restrictedSumset (insert n A)).card) ∧
           (l - 3 ∈ A → l - 2 ∈ A → l - 1 ∉ A → (restrictedSumset A).card = 3 * q - 7 →
            l - 5 ∈ A ∧ l - 4 ∉ A)))

def H3 : Prop :=
  (∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → A.card ≤ 7 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
      (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) →
      3 * A.card - 7 ≤ (restrictedSumset A).card ∨ A = {0, 1, 4, 5, 6, 9, 10} ∨ A = {0, 2, 3, 5, 7, 8, 10}) →
  (∀ q ∈ Icc 7 12,
      let l := 2 * q - 3
      ∀ w₁ ∈ Ico 1 l, ∀ w₂ ∈ Ico (w₁ + 1) l,
        let d := w₂ - w₁
        let m := d.gcd l
        let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
        ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
          let A := insert l (((U.product (range (l / m))).image (fun p ↦ p.1 + p.2 * m)) ∪
            ((range ((l / m + 1) / 2)).image (fun i ↦ (v + i * d) % l)))
          A.card = q → 0 ∈ A →
          ((l - 1 ∈ A → l - 3 ∉ A → (restrictedSumset A).card = 3 * q - 7 →
            ∀ n ∈ Ico (l + 3) (2 * l), 3 * q - 4 ≤ (restrictedSumset (insert n A)).card) ∧
           (l - 3 ∈ A → l - 2 ∈ A → l - 1 ∉ A → (restrictedSumset A).card = 3 * q - 7 →
            l - 5 ∈ A ∧ l - 4 ∉ A))) →
  (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
      (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) → 3 * A.card - 7 ≤ (restrictedSumset A).card) →
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
      2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (restrictedSumset A).card

def H4 : Prop :=
  (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) → 3 * A.card - 7 ≤ (restrictedSumset A).card) →
  (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
    3 * A.card - 7 ≤ (restrictedSumset A).card) →
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
    3 * A.card - 7 ≤ (restrictedSumset A).card




theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2608_04760_R2.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 (h3 h2.1 h2.2 h1)

end OMA.R_arxiv_2608_04760_R2_H2_R2
