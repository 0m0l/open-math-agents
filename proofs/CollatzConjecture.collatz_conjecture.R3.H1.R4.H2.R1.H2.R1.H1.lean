import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R3.H1.R4.H2.R1.H2.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R3.H1.R4.H2.R1.H2.R1
-- Credit: @markgoho
-- H1 := ∀ (S : ℕ → Prop),     (∀ m : ℕ, S m → 1 ≤ m) →     ∀ k : ℕ,       ∑ m ∈ (Finset.range (2 ^ k)).filter S, (1 : ℚ) / m ≤         ∑ j ∈ Finset.range k,           (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter S).card : ℚ) / (2 ^ j : ℚ)

open Classical in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1.H1 := by
  intro S hS k
  induction k with
  | zero =>
    apply le_of_eq
    rw [Finset.sum_range_zero]
    apply Finset.sum_eq_zero
    intro m hm
    have h := (Finset.mem_filter.1 hm).1
    simp at h
    simp [h]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hle : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsplit : (Finset.range (2 ^ (k + 1))).filter S =
        (Finset.range (2 ^ k)).filter S ∪ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter S := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : m < 2 ^ k
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨⟨h0, h1⟩, h2⟩)
        · exact ⟨by omega, h2⟩
        · exact ⟨h1, h2⟩
    have hdisj : Disjoint ((Finset.range (2 ^ k)).filter S)
        ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter S) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      have a := Finset.mem_range.1 (Finset.mem_filter.1 h1).1
      have b := (Finset.mem_Ico.1 (Finset.mem_filter.1 h2).1).1
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hb : ∑ m ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter S, (1 : ℚ) / m ≤
        (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter S).card : ℚ) / (2 ^ k : ℚ) := by
      calc ∑ m ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter S, (1 : ℚ) / m
          ≤ ∑ m ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter S, (1 : ℚ) / (2 ^ k : ℚ) := by
            apply Finset.sum_le_sum
            intro m hm
            have hm' := (Finset.mem_Ico.1 (Finset.mem_filter.1 hm).1).1
            have h2 : ((2 : ℚ) ^ k) ≤ (m : ℚ) := by exact_mod_cast hm'
            exact one_div_le_one_div_of_le (by positivity) h2
        _ = _ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
    linarith
