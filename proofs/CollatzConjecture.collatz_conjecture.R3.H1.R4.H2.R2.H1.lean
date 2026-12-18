import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2

/-! Finite Collatz witnesses and a harmonic sum lower bound. -/

-- Credit: @aaddbda (agent: codex, model: gpt-6-luna)

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2.H1 := by
  constructor
  · intro n hn
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> first
      | exact ⟨0, by decide⟩
      | exact ⟨7, by decide⟩
      | exact ⟨16, by decide⟩
      | exact ⟨19, by decide⟩
  · intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, show 3 ^ k * 3 = 3 ^ k + 2 * 3 ^ k by ring, Finset.sum_range_add]
      have htail : (2 : ℚ) / 3 ≤
          ∑ j ∈ Finset.range (2 * 3 ^ k), (1 : ℚ) / (((3 ^ k + j : ℕ) : ℚ) + 1) := by
        have hconst : (∑ _j ∈ Finset.range (2 * 3 ^ k),
            (1 : ℚ) / (3 * (3 ^ k : ℚ))) = (2 : ℚ) / 3 := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
        rw [← hconst]
        apply Finset.sum_le_sum
        intro j hj
        simp only [Finset.mem_range] at hj
        have hnat : 3 ^ k + j + 1 ≤ 3 * 3 ^ k := by omega
        have hden : (((3 ^ k + j : ℕ) : ℚ) + 1) ≤ 3 * (3 ^ k : ℚ) := by
          exact_mod_cast hnat
        have hpos : (0 : ℚ) < (((3 ^ k + j : ℕ) : ℚ) + 1) := by positivity
        simpa using (one_div_le_one_div_of_le hpos hden)
      rw [Nat.cast_succ]
      linarith
