import OMAReductions.R_oeis_a228430_R1

/-!
The two representation statements of A228430 are checked outright for
1 ≤ n ≤ 16, by ruling out n = 1 and n = 6 in the quartic problem and by
exhibiting explicit summands for every other value. The remaining finite
work is split at 150 into a lower mid-range and an upper mid-range, both
still inside the parent bound n ≤ 300.
-/

namespace OMA.R_oeis_a228430_R1_H1_R1

/-- The two representation claims for 17 ≤ n ≤ 150. -/
def H1 : Prop :=
  (∀ n : ℕ, 17 ≤ n → n ≤ 150 →
    ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ↔
      n ≠ 1 ∧ n ≠ 6)) ∧
  ∀ n : ℕ, 17 ≤ n → n ≤ 150 → n ∉ ({1, 3, 14, 25} : Finset ℕ) →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime

/-- The two representation claims for 151 ≤ n ≤ 300. -/
def H2 : Prop :=
  (∀ n : ℕ, 151 ≤ n → n ≤ 300 →
    ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ↔
      n ≠ 1 ∧ n ≠ 6)) ∧
  ∀ n : ℕ, 151 ≤ n → n ≤ 300 → n ∉ ({1, 3, 14, 25} : Finset ℕ) →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime

lemma quartic_1 :
    ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1 ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ↔
      (1 : ℕ) ≠ 1 ∧ (1 : ℕ) ≠ 6) := by
  constructor
  · intro h
    obtain ⟨x, y, hx, hy, hs, _⟩ := h
    omega
  · intro h
    exact (h.1 rfl).elim

lemma quartic_2 :
    ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ↔
      (2 : ℕ) ≠ 1 ∧ (2 : ℕ) ≠ 6) := by
  constructor
  · intro; decide
  · intro
    exact ⟨1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_3 :
    ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 3 ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ↔
      (3 : ℕ) ≠ 1 ∧ (3 : ℕ) ≠ 6) := by
  constructor
  · intro; decide
  · intro
    exact ⟨2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_4 :
    ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4 ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ↔
      (4 : ℕ) ≠ 1 ∧ (4 : ℕ) ≠ 6) := by
  constructor
  · intro; decide
  · intro
    exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_5 :
    ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5 ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ↔
      (5 : ℕ) ≠ 1 ∧ (5 : ℕ) ≠ 6) := by
  constructor
  · intro; decide
  · intro
    exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_6 :
    ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 6 ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ↔
      (6 : ℕ) ≠ 1 ∧ (6 : ℕ) ≠ 6) := by
  constructor
  · intro h
    obtain ⟨x, y, hx, hy, hs, hp⟩ := h
    have hxle : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
    rcases hxle with rfl | rfl | rfl | rfl | rfl
    · have hy5 : y = 5 := by omega
      subst hy5
      norm_num at hp
    · have hy4 : y = 4 := by omega
      subst hy4
      norm_num at hp
    · have hy3 : y = 3 := by omega
      subst hy3
      norm_num at hp
    · have hy2 : y = 2 := by omega
      subst hy2
      norm_num at hp
    · have hy1 : y = 1 := by omega
      subst hy1
      norm_num at hp
  · intro h
    exact (h.2 rfl).elim

lemma quartic_7 :
    ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 7 ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ↔
      (7 : ℕ) ≠ 1 ∧ (7 : ℕ) ≠ 6) := by
  constructor
  · intro; decide
  · intro
    exact ⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_8 :
    ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 8 ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ↔
      (8 : ℕ) ≠ 1 ∧ (8 : ℕ) ≠ 6) := by
  constructor
  · intro; decide
  · intro
    exact ⟨1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_9 :
    ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 9 ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ↔
      (9 : ℕ) ≠ 1 ∧ (9 : ℕ) ≠ 6) := by
  constructor
  · intro; decide
  · intro
    exact ⟨1, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_10 :
    ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 10 ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ↔
      (10 : ℕ) ≠ 1 ∧ (10 : ℕ) ≠ 6) := by
  constructor
  · intro; decide
  · intro
    exact ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_11 :
    ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 11 ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ↔
      (11 : ℕ) ≠ 1 ∧ (11 : ℕ) ≠ 6) := by
  constructor
  · intro; decide
  · intro
    exact ⟨2, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_12 :
    ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 12 ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ↔
      (12 : ℕ) ≠ 1 ∧ (12 : ℕ) ≠ 6) := by
  constructor
  · intro; decide
  · intro
    exact ⟨1, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_13 :
    ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 13 ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ↔
      (13 : ℕ) ≠ 1 ∧ (13 : ℕ) ≠ 6) := by
  constructor
  · intro; decide
  · intro
    exact ⟨1, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_14 :
    ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 14 ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ↔
      (14 : ℕ) ≠ 1 ∧ (14 : ℕ) ≠ 6) := by
  constructor
  · intro; decide
  · intro
    exact ⟨4, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_15 :
    ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 15 ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ↔
      (15 : ℕ) ≠ 1 ∧ (15 : ℕ) ≠ 6) := by
  constructor
  · intro; decide
  · intro
    exact ⟨2, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_16 :
    ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 16 ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ↔
      (16 : ℕ) ≠ 1 ∧ (16 : ℕ) ≠ 6) := by
  constructor
  · intro; decide
  · intro
    exact ⟨5, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_2 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_4 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_5 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_6 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 6 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_7 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 7 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_8 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 8 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_9 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 9 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨1, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_10 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 10 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_11 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 11 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨2, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_12 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 12 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨1, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_13 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 13 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨1, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_15 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 15 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨7, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_16 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 16 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨2, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a228430_R1.H1 := by
  intro h1 h2
  constructor
  · intro n hn hn300
    by_cases h16 : n ≤ 16
    · have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact quartic_1
      · exact quartic_2
      · exact quartic_3
      · exact quartic_4
      · exact quartic_5
      · exact quartic_6
      · exact quartic_7
      · exact quartic_8
      · exact quartic_9
      · exact quartic_10
      · exact quartic_11
      · exact quartic_12
      · exact quartic_13
      · exact quartic_14
      · exact quartic_15
      · exact quartic_16
    · have h17 : 17 ≤ n := by omega
      by_cases h150 : n ≤ 150
      · exact h1.1 n h17 h150
      · have h151 : 151 ≤ n := by omega
        exact h2.1 n h151 hn300
  · intro n hn hn300 hnin
    by_cases h16 : n ≤ 16
    · have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp at hnin
      · exact cubic_2
      · simp at hnin
      · exact cubic_4
      · exact cubic_5
      · exact cubic_6
      · exact cubic_7
      · exact cubic_8
      · exact cubic_9
      · exact cubic_10
      · exact cubic_11
      · exact cubic_12
      · exact cubic_13
      · simp at hnin
      · exact cubic_15
      · exact cubic_16
    · have h17 : 17 ≤ n := by omega
      by_cases h150 : n ≤ 150
      · exact h1.2 n h17 h150 hnin
      · have h151 : 151 ≤ n := by omega
        exact h2.2 n h151 hn300 hnin

end OMA.R_oeis_a228430_R1_H1_R1
