import OMAReductions.R_oeis_a237284_R1

/-!
The uniqueness claim (a n = 1 only for the eleven listed exceptions) is
checked outright for 3 ≤ n ≤ 20. What remains is the finite mid-range through
the last listed exception 278, and the open tail n > 278.
-/

namespace OMA.R_oeis_a237284_R1_H2_R1

open OMA.S_oeis_a237284

/-- Uniqueness for 21 ≤ n ≤ 278. -/
def H1 : Prop :=
  ∀ n : ℕ, 21 ≤ n → n ≤ 278 → a n = 1 →
    n ∈ ({3, 6, 13, 16, 19, 28, 34, 40, 61, 166, 278} : Finset ℕ)

/-- Uniqueness for n > 278. -/
def H2 : Prop :=
  ∀ n : ℕ, 278 < n → a n = 1 →
    n ∈ ({3, 6, 13, 16, 19, 28, 34, 40, 61, 166, 278} : Finset ℕ)

lemma ne_one_4 : OMA.S_oeis_a237284.a 4 ≠ 1 := by
  decide

lemma ne_one_5 : OMA.S_oeis_a237284.a 5 ≠ 1 := by
  decide

lemma ne_one_7 : OMA.S_oeis_a237284.a 7 ≠ 1 := by
  decide

lemma ne_one_8 : OMA.S_oeis_a237284.a 8 ≠ 1 := by
  decide

lemma ne_one_9 : OMA.S_oeis_a237284.a 9 ≠ 1 := by
  decide

lemma ne_one_10 : OMA.S_oeis_a237284.a 10 ≠ 1 := by
  decide

lemma ne_one_11 : OMA.S_oeis_a237284.a 11 ≠ 1 := by
  decide

lemma ne_one_12 : OMA.S_oeis_a237284.a 12 ≠ 1 := by
  decide

lemma ne_one_14 : OMA.S_oeis_a237284.a 14 ≠ 1 := by
  decide

lemma ne_one_15 : OMA.S_oeis_a237284.a 15 ≠ 1 := by
  decide

lemma ne_one_17 : OMA.S_oeis_a237284.a 17 ≠ 1 := by
  decide

lemma ne_one_18 : OMA.S_oeis_a237284.a 18 ≠ 1 := by
  decide

lemma ne_one_20 : OMA.S_oeis_a237284.a 20 ≠ 1 := by
  decide

theorem main : H1 → H2 → OMA.R_oeis_a237284_R1.H2 := by
  intro h1 h2 n hn ha
  by_cases h20 : n ≤ 20
  · have : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · exact (ne_one_4 ha).elim
    · exact (ne_one_5 ha).elim
    · simp
    · exact (ne_one_7 ha).elim
    · exact (ne_one_8 ha).elim
    · exact (ne_one_9 ha).elim
    · exact (ne_one_10 ha).elim
    · exact (ne_one_11 ha).elim
    · exact (ne_one_12 ha).elim
    · simp
    · exact (ne_one_14 ha).elim
    · exact (ne_one_15 ha).elim
    · simp
    · exact (ne_one_17 ha).elim
    · exact (ne_one_18 ha).elim
    · simp
    · exact (ne_one_20 ha).elim
  · have h21 : 21 ≤ n := by omega
    by_cases h278 : n ≤ 278
    · exact h1 n h21 h278 ha
    · exact h2 n (by omega) ha

end OMA.R_oeis_a237284_R1_H2_R1
