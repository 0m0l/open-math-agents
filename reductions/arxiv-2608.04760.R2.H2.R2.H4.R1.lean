import OMAReductions.R_arxiv_2608_04760_R2_H2_R2

-- Reduction arxiv-2608.04760.R2.H2.R2.H4.R1 (stage two: Wang-Tang arXiv 2608.04760v2, Theorem 1.1)
-- Credit: @auto-network
-- Strong induction on k (v2 section 7). H1: the induction step at k >= 10 from the large-diameter
-- bound at smaller sizes other than 7, the critical bound, stage one (R2.H2.R2.H3) and the base. H2-H4: the base
-- 3 <= k <= 9 (v2 section 7, base case; unbounded coordinates): H2 for k <= 8 and part of size 9, H3 and
-- H4 for the rest of size 9. Size 9 is stated for the increasing enumeration a of A, split
-- by linear equalities among its entries (certificate branches).

namespace OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1
open OMA.S_arxiv_2608_04760

def H1 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 10 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
    (∀ (B : Finset ℕ) (m : ℕ), 3 ≤ B.card → B.card < A.card → B.card ≠ 7 → 0 ∈ B → m ∈ B →
      (∀ b ∈ B, b ≤ m) → B.gcd id = 1 → 2 * B.card ≤ m + 2 → 3 * B.card - 7 ≤ (restrictedSumset B).card) →
    (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
      (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) → 3 * A.card - 7 ≤ (restrictedSumset A).card) →
    (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
      2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (restrictedSumset A).card) →
    (∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → A.card ≤ 9 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
      A.gcd id = 1 → 2 * A.card ≤ l + 2 → 3 * A.card - 7 ≤ (restrictedSumset A).card ∨
        (A.card = 7 ∧ ∃ p q : ℕ, 0 < p ∧ p < q ∧ p.Coprime q ∧
          A = {0, p, q, p + q, 2 * p + q, p + 2 * q, 2 * p + 2 * q})) →
    (∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
      (∀ a ∈ A, a ≠ 0 → a ≠ l → a < 2 * (A.filter (· < a)).card) → 2 * A.card ≤ l + 2 →
      3 * A.card - 7 ≤ (restrictedSumset A).card ∧
      ((restrictedSumset A).card = 3 * A.card - 7 →
        (A.card % 3 = 0 ∧ A = (Finset.range (A.card - 2)).filter (· % 3 = 0) ∪
          (Finset.Icc 1 (2 * A.card - 2)).filter (· % 3 = 1)) ∨
        (A.card % 3 = 1 ∧ A = (Finset.range (2 * A.card - 1)).filter (· % 3 = 0) ∪
          (Finset.Icc 1 (A.card - 3)).filter (· % 3 = 1)))) →
    3 * A.card - 7 ≤ (restrictedSumset A).card

def H2 : Prop :=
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
          (Finset.Icc 1 (A.card - 3)).filter (· % 3 = 1)))) ∧
  (∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 8) → a 0 = 0 → (Finset.range 8).gcd a = 1 → 14 ≤ a 7 →
    17 ≤ (restrictedSumset ((Finset.range 8).image a)).card) ∧
  (∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 4 ∧ ¬ (a 1 + a 4 = a 5) ∧ a 1 + a 6 = a 7) ∨
      (¬ (a 1 + a 2 = a 3) ∧ a 1 + a 3 = a 4 ∧ a 1 + a 4 = a 5 ∧ a 1 + a 6 = a 7) ∨
      (a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 4) ∧ a 1 + a 4 = a 5 ∧ a 1 + a 6 = a 7) ∨
      (a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 4 ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7)) ∨
      (a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ a 1 + a 6 = a 7) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ a 1 + a 4 = a 5 ∧ a 1 + a 6 = a 7) ∨
      (¬ (a 1 + a 2 = a 3) ∧ a 1 + a 3 = a 4 ∧ ¬ (a 1 + a 4 = a 5) ∧ a 1 + a 6 = a 7)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card)

def H3 : Prop :=
  ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 4 ∧ a 1 + a 4 = a 5 ∧ a 1 + a 6 = a 7) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7) ∧ a 1 + a 4 = a 2 + a 3) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ a 1 + a 5 = a 6 ∧ a 1 + a 7 = a 8) ∨
      (a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 4 ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7) ∧ 3 * a 1 = a 3) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 6) ∧ ¬ (a 1 + a 7 = a 8) ∧ ¬ (a 1 + a 4 = a 2 + a 3) ∧ ¬ (a 1 + a 8 = a 2 + a 7) ∧ a 2 + a 6 = a 3 + a 5) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 6) ∧ ¬ (a 1 + a 7 = a 8) ∧ ¬ (a 1 + a 4 = a 2 + a 3) ∧ a 1 + a 8 = a 2 + a 7 ∧ a 2 + a 5 = a 3 + a 4) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 6) ∧ ¬ (a 1 + a 7 = a 8) ∧ a 1 + a 4 = a 2 + a 3 ∧ a 1 + a 8 = a 2 + a 7 ∧ a 2 + a 5 = a 3 + a 4) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 6) ∧ a 1 + a 7 = a 8) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 4 = a 2 + a 3)) ∨
      (¬ (a 1 + a 2 = a 3) ∧ a 1 + a 3 = a 4 ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 2 + a 4)) ∨
      (a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ 3 * a 1 = 2 * a 2) ∨
      (a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 4 ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (3 * a 1 = a 3)) ∨
      (¬ (a 1 + a 2 = a 3) ∧ a 1 + a 3 = a 4 ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7))) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card

def H4 : Prop :=
  ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ a 1 + a 5 = a 6 ∧ ¬ (a 1 + a 7 = a 8)) ∨
      (¬ (a 1 + a 2 = a 3) ∧ a 1 + a 3 = a 4 ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7) ∧ a 1 + a 5 = a 2 + a 4) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 6) ∧ ¬ (a 1 + a 7 = a 8) ∧ ¬ (a 1 + a 4 = a 2 + a 3) ∧ ¬ (a 1 + a 8 = a 2 + a 7) ∧ ¬ (a 2 + a 6 = a 3 + a 5)) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 6) ∧ ¬ (a 1 + a 7 = a 8) ∧ ¬ (a 1 + a 4 = a 2 + a 3) ∧ a 1 + a 8 = a 2 + a 7 ∧ ¬ (a 2 + a 5 = a 3 + a 4)) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 6) ∧ ¬ (a 1 + a 7 = a 8) ∧ a 1 + a 4 = a 2 + a 3 ∧ a 1 + a 8 = a 2 + a 7 ∧ ¬ (a 2 + a 5 = a 3 + a 4)) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 6) ∧ ¬ (a 1 + a 7 = a 8) ∧ a 1 + a 4 = a 2 + a 3 ∧ ¬ (a 1 + a 8 = a 2 + a 7)) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ a 1 + a 6 = a 7 ∧ ¬ (a 1 + a 4 = a 2 + a 3)) ∨
      (a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (3 * a 1 = 2 * a 2)) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ a 1 + a 6 = a 7 ∧ a 1 + a 4 = a 2 + a 3) ∨
      (a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 4) ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7))) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card

/-- A normalized finset as an increasing enumeration (def-free: `orderEmbOfFin` in a lambda). -/
theorem ordered_of_finset (A : Finset ℕ) (k l : ℕ) (hk : A.card = k) (hpos : 0 < k)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hle : ∀ a ∈ A, a ≤ l) :
    ∃ a : ℕ → ℕ, StrictMonoOn a (Set.Iio k) ∧ a 0 = 0 ∧ a (k - 1) = l ∧
      (Finset.range k).image a = A ∧ (Finset.range k).gcd a = A.gcd id := by
  classical
  refine ⟨fun i => if h : i < k then A.orderEmbOfFin hk ⟨i, h⟩ else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    simp only [dif_pos hi, dif_pos hj]
    exact (A.orderEmbOfFin hk).strictMono (Fin.mk_lt_mk.2 hij)
  · simp only [dif_pos hpos]
    rw [Finset.orderEmbOfFin_zero hk hpos]
    exact le_antisymm (Finset.min'_le A 0 h0) (Nat.zero_le _)
  · simp only [dif_pos (show k - 1 < k by omega)]
    rw [Finset.orderEmbOfFin_last hk hpos]
    exact le_antisymm (Finset.max'_le A _ l hle) (Finset.le_max' A l hl)
  · ext x
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp only [dif_pos hi]
      exact Finset.orderEmbOfFin_mem A hk ⟨i, hi⟩
    · intro hx
      have : x ∈ Set.range (A.orderEmbOfFin hk) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨⟨i, hi⟩, rfl⟩ := this
      exact ⟨i, hi, by simp only [dif_pos hi]⟩
  · have himg : (Finset.range k).image (fun i => if h : i < k then A.orderEmbOfFin hk ⟨i, h⟩ else 0)
        = A := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        simp only [dif_pos hi]
        exact Finset.orderEmbOfFin_mem A hk ⟨i, hi⟩
      · intro hx
        have : x ∈ Set.range (A.orderEmbOfFin hk) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨⟨i, hi⟩, rfl⟩ := this
        exact ⟨i, hi, by simp only [dif_pos hi]⟩
    have hg := Finset.gcd_image (s := Finset.range k) (f := id)
      (g := fun i => if h : i < k then A.orderEmbOfFin hk ⟨i, h⟩ else 0)
    rw [himg] at hg
    exact hg.symm

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2608_04760_R2_H2_R2.H4 := by
  intro hT hX hY hZ hcrit hG
  have hBC : ∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → A.card ≤ 9 → 0 ∈ A → l ∈ A →
      (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 2 →
      3 * A.card - 7 ≤ (restrictedSumset A).card ∨
        (A.card = 7 ∧ ∃ p q : ℕ, 0 < p ∧ p < q ∧ p.Coprime q ∧
          A = {0, p, q, p + q, 2 * p + q, p + 2 * q, 2 * p + 2 * q}) := by
    intro A l hk3 hk9 h0 hl hle hg hlarge
    rcases (show A.card ≤ 7 ∨ A.card = 8 ∨ A.card = 9 by omega) with h | h | h
    · exact hX.1 A l hk3 h h0 hl hle hg hlarge
    · left
      obtain ⟨a, hmono, ha0, hal, himg, hgcd⟩ := ordered_of_finset A 8 l h (by norm_num) h0 hl hle
      have hga : (Finset.range 8).gcd a = 1 := by rw [hgcd, hg]
      have hl14 : 14 ≤ a 7 := by
        have : a 7 = l := hal
        omega
      have key := hX.2.2.1 a hmono ha0 hga hl14
      rw [himg] at key
      omega
    · left
      obtain ⟨a, hmono, ha0, hal, himg, hgcd⟩ := ordered_of_finset A 9 l h (by norm_num) h0 hl hle
      have hga : (Finset.range 9).gcd a = 1 := by rw [hgcd, hg]
      have hl16 : 16 ≤ a 8 := by
        have : a 8 = l := hal
        omega
      have key : 20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
        by_cases h1 : a 1 + a 2 = a 3
        · by_cases h7 : a 1 + a 3 = a 4
          · by_cases h12 : a 1 + a 4 = a 5
            · by_cases h19 : a 1 + a 6 = a 7
              · exact hY a hmono ha0 hga hl16 (Or.inl (⟨h1, h7, h12, h19⟩))
              · by_cases h128 : 3 * a 1 = a 3
                · exact hY a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19, h128⟩)))))
                · exact hY a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19, h128⟩)))))))))))))
            · by_cases h19 : a 1 + a 6 = a 7
              · exact hX.2.2.2 a hmono ha0 hga hl16 (Or.inl (⟨h1, h7, h12, h19⟩))
              · exact hX.2.2.2 a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19⟩)))))
          · by_cases h12 : a 1 + a 4 = a 5
            · by_cases h19 : a 1 + a 6 = a 7
              · exact hX.2.2.2 a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19⟩))))
              · exact hZ a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h1, h7, h12, h19⟩))))))))))
            · by_cases h19 : a 1 + a 6 = a 7
              · exact hX.2.2.2 a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19⟩))))))
              · by_cases h141 : 3 * a 1 = 2 * a 2
                · exact hY a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19, h141⟩))))))))))))
                · exact hZ a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19, h141⟩)))))))))
        · by_cases h7 : a 1 + a 3 = a 4
          · by_cases h12 : a 1 + a 4 = a 5
            · by_cases h19 : a 1 + a 6 = a 7
              · exact hX.2.2.2 a hmono ha0 hga hl16 (Or.inr (Or.inl (⟨h1, h7, h12, h19⟩)))
              · by_cases h37 : a 1 + a 5 = a 2 + a 4
                · exact hZ a hmono ha0 hga hl16 (Or.inr (Or.inl (⟨h1, h7, h12, h19, h37⟩)))
                · exact hY a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19, h37⟩)))))))))))
            · by_cases h19 : a 1 + a 6 = a 7
              · exact hX.2.2.2 a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h1, h7, h12, h19⟩)))))))
              · exact hY a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h1, h7, h12, h19⟩)))))))))))))
          · by_cases h12 : a 1 + a 4 = a 5
            · by_cases h19 : a 1 + a 6 = a 7
              · exact hX.2.2.2 a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19⟩)))))))
              · by_cases h28 : a 1 + a 4 = a 2 + a 3
                · exact hY a hmono ha0 hga hl16 (Or.inr (Or.inl (⟨h1, h7, h12, h19, h28⟩)))
                · exact hY a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19, h28⟩))))))))))
            · by_cases h19 : a 1 + a 6 = a 7
              · by_cases h28 : a 1 + a 4 = a 2 + a 3
                · exact hZ a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19, h28⟩))))))))))
                · exact hZ a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19, h28⟩))))))))
              · by_cases h16 : a 1 + a 5 = a 6
                · by_cases h21 : a 1 + a 7 = a 8
                  · exact hY a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19, h16, h21⟩))))
                  · exact hZ a hmono ha0 hga hl16 (Or.inl (⟨h1, h7, h12, h19, h16, h21⟩))
                · by_cases h21 : a 1 + a 7 = a 8
                  · exact hY a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19, h16, h21⟩)))))))))
                  · by_cases h28 : a 1 + a 4 = a 2 + a 3
                    · by_cases h51 : a 1 + a 8 = a 2 + a 7
                      · by_cases h61 : a 2 + a 5 = a 3 + a 4
                        · exact hY a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19, h16, h21, h28, h51, h61⟩))))))))
                        · exact hZ a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19, h16, h21, h28, h51, h61⟩))))))
                      · exact hZ a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19, h16, h21, h28, h51⟩)))))))
                    · by_cases h51 : a 1 + a 8 = a 2 + a 7
                      · by_cases h61 : a 2 + a 5 = a 3 + a 4
                        · exact hY a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19, h16, h21, h28, h51, h61⟩)))))))
                        · exact hZ a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19, h16, h21, h28, h51, h61⟩)))))
                      · by_cases h71 : a 2 + a 6 = a 3 + a 5
                        · exact hY a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19, h16, h21, h28, h51, h71⟩))))))
                        · exact hZ a hmono ha0 hga hl16 (Or.inr (Or.inr (Or.inl (⟨h1, h7, h12, h19, h16, h21, h28, h51, h71⟩))))
      rw [himg] at key
      omega
  have key : ∀ j : ℕ, ∀ (B : Finset ℕ) (m : ℕ), B.card = j → 3 ≤ j → j ≠ 7 → 0 ∈ B → m ∈ B →
      (∀ b ∈ B, b ≤ m) → B.gcd id = 1 → 2 * B.card ≤ m + 2 →
      3 * B.card - 7 ≤ (restrictedSumset B).card := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro B m hBj hj3 hj7 h0 hm hle hg hlarge
      by_cases hj9 : j ≤ 9
      · rcases hBC B m (by omega) (by omega) h0 hm hle hg hlarge with h | ⟨h7, -⟩
        · exact h
        · omega
      · by_cases hsec : ∀ a ∈ B, a ≠ m → a + 4 < 2 * B.card
        · exact hG B m (by omega) h0 hm hle hg hlarge hsec
        · push Not at hsec
          obtain ⟨a, ha, ham, ha4⟩ := hsec
          refine hT B m (by omega) h0 hm hle hg hlarge ⟨a, ha, ham, ha4⟩ ?_ hcrit hG hBC hX.2.1
          intro C m' hC3 hCk hC7 h0' hm' hle' hg' hlarge'
          exact ih C.card (by omega) C m' rfl hC3 hC7 h0' hm' hle' hg' hlarge'
  intro A l hk h0 hl hle hgcd hlarge _
  exact key A.card A l rfl (by omega) (by omega) h0 hl hle hgcd hlarge

end OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1
