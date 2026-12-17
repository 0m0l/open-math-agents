import OMAStatements.S_oeis_a101481

/-!
# OEIS A101481: column 0 of the triangle T (row n = row n-1 of T^(n-1) followed by 1) equals the conjectured nested sums

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. P: the leading block of every power is unchanged by extension (column 0 suffices).
Q: (triangle d ^ r)(last d, 0) = nested d r, by induction on d and r, expanding one factor of the
power with Fin.sum_univ_castSucc. R: a (n+1) = nested n n. The four formulas then follow by decide.
-/

open OMA.S_oeis_a101481 Matrix Finset Fin

theorem OMA.solution : type_of% @OMA.S_oeis_a101481.main := by
  have P (n r : ℕ) (i : Fin (n + 1)) : (triangle (n + 1) ^ r) i.castSucc 0 = (triangle n ^ r) i 0 := by
    induction r generalizing i with
    | zero => simp [one_apply]
    | succ r ih =>
      rw [pow_succ', mul_apply, sum_univ_castSucc]
      simp [↓ih, triangle, is_le, pow_succ', mul_apply]
  have Q (d r : ℕ) : (triangle d ^ r) (last d) 0 = nested d r := by
    induction d generalizing r with
    | zero => simp [show triangle 0 = 1 by decide, nested]
    | succ d ih =>
      induction r with
      | zero => simp [nested]
      | succ r ihr =>
        rw [pow_succ', mul_apply, sum_univ_castSucc]
        simp [↓P, ↓ihr, triangle, is_le, nested, sum_range_succ, ← mul_apply, ← pow_add, ih, add_comm]
  have R (n) : a (n + 1) = nested n n := by
    simp [a, triangle, Q]
  exact ⟨by rintro (_|n) h <;> simp_all, by simp only [R]; decide⟩
