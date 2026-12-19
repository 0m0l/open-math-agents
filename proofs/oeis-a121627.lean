import OMAStatements.S_oeis_a121627

/- Gary W. Adamson's conjectures, OEIS A121627. Hieronymus Fischer gave the
coordinate recurrence and a closed form in 2011. Statement #23625, first
Lean proof #24890, later proof #63755.
The four lines through the origin suffice: each nonzero real coordinate
divides both coordinates, and that divisibility persists at every later index. -/

open OMA.S_oeis_a121627

private noncomputable abbrev b (n : ℕ) : ℤ := (k n).im

private theorem stepReal (n : ℕ) : a (n+1) = (n+1 : ℤ) * (a n - b n) := by
  change _ * (k n).re + -1 * _ * (k n).im = _
  unfold a b
  ring

private theorem stepImag (n : ℕ) : b (n+1) = (n+1 : ℤ) * (a n + b n) := by
  change _ * (k n).im + _ * (k n).re = _
  unfold a b
  ring

private theorem directions (n : ℕ) :
    a n = 0 ∨ b n = 0 ∨ b n = a n ∨ b n = -a n := by
  induction n with
  | zero => exact Or.inr (Or.inl rfl)
  | succ n ih =>
    rw [stepReal, stepImag]
    rcases ih with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (by rw [h]; ring)))
    · exact Or.inr (Or.inr (Or.inl (by rw [h]; ring)))
    · exact Or.inl (by rw [h]; ring)
    · exact Or.inr (Or.inl (by rw [h]; ring))

theorem OMA.solution : type_of% @OMA.S_oeis_a121627.main := by
  intro n m _ hnm hn _ _
  have both (j : ℕ) (hj : n ≤ j) : a n ∣ a j ∧ a n ∣ b j := by
    induction j, hj using Nat.le_induction with
    | base =>
      refine ⟨dvd_refl _, ?_⟩
      rcases directions n with h | h | h | h <;> simp_all
    | succ j _ ih =>
      rw [stepReal, stepImag]
      exact ⟨dvd_mul_of_dvd_right (dvd_sub ih.1 ih.2) _,
        dvd_mul_of_dvd_right (dvd_add ih.1 ih.2) _⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  obtain ⟨hr, hi⟩ := both j (by omega)
  obtain ⟨q, hq⟩ := dvd_sub hr hi
  have he : a (j+1) = a n * ((j+1 : ℤ) * q) := by rw [stepReal, hq]; ring
  rw [he, Int.mul_ediv_cancel_left _ hn, Nat.cast_succ]
  exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
