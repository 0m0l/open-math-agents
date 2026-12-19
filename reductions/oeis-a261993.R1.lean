import OMAStatements.S_oeis_a261993
import Mathlib

-- Reduction oeis-a261993.R1 of A261993: Number of distinct fractional parts of the numbers 1/(prime(j)-1)+...+1/(prime(k)-1) with 1 <= j <= k <= n, where the fractional p
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The representatives are `(1, 1)` and all intervals contained in `[2, n]`,
apart from `(5, 5)`, `(18, 18)` and `(6, 18)`.  The discarded intervals have
respectively the same fractional sums as `(2, 6)`, `(2, 5)` and `(2, 17)`.
Every `(1, k)` with `2 ≤ k` represents the same value as `(2, k)`, since the
first summand is one.  Thus the first hypothesis gives surjectivity onto the
representatives, the second is the sharp non-collision assertion, and the
third is an elementary triangular-number count.
-/

namespace OMA.R_oeis_a261993_R1

/-- Every interval sum has a representative among `(1, 1)` and the intervals
in `[2, n]` other than the three exceptional duplicates. -/
def H1 : Prop :=
  ∀ n : ℕ, 18 < n → ∀ p : ℕ × ℕ,
    p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1 ≤ p.2) →
    ∃ q : ℕ × ℕ,
      q ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p =>
        p = (1, 1) ∨
          (2 ≤ p.1 ∧ p.1 ≤ p.2 ∧
            p ≠ (5, 5) ∧ p ≠ (18, 18) ∧ p ≠ (6, 18))) ∧
      Int.fract (∑ i ∈ Finset.Icc q.1 q.2,
        (1 : ℚ) / ((OMA.S_oeis_a261993.prime i : ℚ) - 1)) =
        Int.fract (∑ i ∈ Finset.Icc p.1 p.2,
          (1 : ℚ) / ((OMA.S_oeis_a261993.prime i : ℚ) - 1))

/-- Distinct representatives have distinct fractional interval sums. -/
def H2 : Prop :=
  ∀ n : ℕ, 18 < n → ∀ p q : ℕ × ℕ,
    p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p =>
      p = (1, 1) ∨
        (2 ≤ p.1 ∧ p.1 ≤ p.2 ∧
          p ≠ (5, 5) ∧ p ≠ (18, 18) ∧ p ≠ (6, 18))) →
    q ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p =>
      p = (1, 1) ∨
        (2 ≤ p.1 ∧ p.1 ≤ p.2 ∧
          p ≠ (5, 5) ∧ p ≠ (18, 18) ∧ p ≠ (6, 18))) →
    Int.fract (∑ i ∈ Finset.Icc p.1 p.2,
      (1 : ℚ) / ((OMA.S_oeis_a261993.prime i : ℚ) - 1)) =
      Int.fract (∑ i ∈ Finset.Icc q.1 q.2,
        (1 : ℚ) / ((OMA.S_oeis_a261993.prime i : ℚ) - 1)) →
    p = q

/-- The number of representatives is the claimed triangular-number formula. -/
def H3 : Prop :=
  ∀ n : ℕ, 18 < n →
    ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p =>
      p = (1, 1) ∨
        (2 ≤ p.1 ∧ p.1 ≤ p.2 ∧
          p ≠ (5, 5) ∧ p ≠ (18, 18) ∧ p ≠ (6, 18)))).card =
      n * (n - 1) / 2 - 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a261993.main := by
  intro h1 h2 h3 n hn
  unfold OMA.S_oeis_a261993.a
  let s : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1 ≤ p.2)
  let t : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p =>
      p = (1, 1) ∨
        (2 ≤ p.1 ∧ p.1 ≤ p.2 ∧
          p ≠ (5, 5) ∧ p ≠ (18, 18) ∧ p ≠ (6, 18)))
  let f : ℕ × ℕ → ℚ := fun p =>
    Int.fract (∑ i ∈ Finset.Icc p.1 p.2,
      (1 : ℚ) / ((OMA.S_oeis_a261993.prime i : ℚ) - 1))
  change (s.image f).card = n * (n - 1) / 2 - 2
  have ht_sub : t ⊆ s := by
    intro p hp
    simp only [t, s, Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨hp.1, ?_⟩
    rcases hp.2 with hp11 | hp
    · rw [hp11]
    · exact hp.2.1
  have hst : s.image f = t.image f := by
    ext y
    constructor
    · intro hy
      simp only [Finset.mem_image] at hy ⊢
      obtain ⟨p, hp, rfl⟩ := hy
      obtain ⟨q, hq, hqeq⟩ := h1 n hn p hp
      exact ⟨q, hq, hqeq⟩
    · intro hy
      simp only [Finset.mem_image] at hy ⊢
      obtain ⟨q, hq, rfl⟩ := hy
      exact ⟨q, ht_sub hq, rfl⟩
  calc
    (s.image f).card = (t.image f).card := congrArg Finset.card hst
    _ = t.card := Finset.card_image_iff.mpr (by
      intro p hp q hq hpq
      exact h2 n hn p q hp hq hpq)
    _ = n * (n - 1) / 2 - 2 := h3 n hn

end OMA.R_oeis_a261993_R1
