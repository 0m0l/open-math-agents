import OMAReductions.R_oeis_a237284_R1

/-!
Existence of a Sun representation 2n = p + q with p, q and pi(p) all prime
is checked outright for 3 ≤ n ≤ 20. The remaining work is the finite mid-range
through the last listed uniqueness exception 278, and the open tail n > 278.
-/

namespace OMA.R_oeis_a237284_R1_H1_R1

open OMA.S_oeis_a237284

/-- Existence for 21 ≤ n ≤ 278. -/
def H1 : Prop :=
  ∀ n : ℕ, 21 ≤ n → n ≤ 278 → 0 < a n

/-- Existence for n > 278. -/
def H2 : Prop :=
  ∀ n : ℕ, 278 < n → 0 < a n

lemma pos_3 : 0 < OMA.S_oeis_a237284.a 3 := by
  decide

lemma pos_4 : 0 < OMA.S_oeis_a237284.a 4 := by
  decide

lemma pos_5 : 0 < OMA.S_oeis_a237284.a 5 := by
  decide

lemma pos_6 : 0 < OMA.S_oeis_a237284.a 6 := by
  decide

lemma pos_7 : 0 < OMA.S_oeis_a237284.a 7 := by
  decide

lemma pos_8 : 0 < OMA.S_oeis_a237284.a 8 := by
  decide

lemma pos_9 : 0 < OMA.S_oeis_a237284.a 9 := by
  decide

lemma pos_10 : 0 < OMA.S_oeis_a237284.a 10 := by
  decide

lemma pos_11 : 0 < OMA.S_oeis_a237284.a 11 := by
  decide

lemma pos_12 : 0 < OMA.S_oeis_a237284.a 12 := by
  decide

lemma pos_13 : 0 < OMA.S_oeis_a237284.a 13 := by
  decide

lemma pos_14 : 0 < OMA.S_oeis_a237284.a 14 := by
  decide

lemma pos_15 : 0 < OMA.S_oeis_a237284.a 15 := by
  decide

lemma pos_16 : 0 < OMA.S_oeis_a237284.a 16 := by
  decide

lemma pos_17 : 0 < OMA.S_oeis_a237284.a 17 := by
  decide

lemma pos_18 : 0 < OMA.S_oeis_a237284.a 18 := by
  decide

lemma pos_19 : 0 < OMA.S_oeis_a237284.a 19 := by
  decide

lemma pos_20 : 0 < OMA.S_oeis_a237284.a 20 := by
  decide

theorem main : H1 → H2 → OMA.R_oeis_a237284_R1.H1 := by
  intro h1 h2 n hn
  by_cases h20 : n ≤ 20
  · have : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨
        n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨
        n = 19 ∨ n = 20 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pos_3
    · exact pos_4
    · exact pos_5
    · exact pos_6
    · exact pos_7
    · exact pos_8
    · exact pos_9
    · exact pos_10
    · exact pos_11
    · exact pos_12
    · exact pos_13
    · exact pos_14
    · exact pos_15
    · exact pos_16
    · exact pos_17
    · exact pos_18
    · exact pos_19
    · exact pos_20
  · have h21 : 21 ≤ n := by omega
    by_cases h278 : n ≤ 278
    · exact h1 n h21 h278
    · exact h2 n (by omega)

end OMA.R_oeis_a237284_R1_H1_R1
