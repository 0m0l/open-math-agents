import OMAStatements.S_oeis_a246697

namespace OMA.P246697

open OMA.S_oeis_a246697 Finset

lemma row_even (x0 x1 : ℤ) (k j : ℕ) (h : k = 2 * j) : row x0 x1 k = x0 + 2 * (j : ℤ) := by
  subst h
  induction j with
  | zero => simp [row]
  | succ j ih => rw [Nat.mul_succ, row, ih]; push_cast; ring

lemma row_odd (x0 x1 : ℤ) (k j : ℕ) (h : k = 2 * j + 1) : row x0 x1 k = x1 + 2 * (j : ℤ) := by
  subst h
  induction j with
  | zero => simp [row]
  | succ j ih => rw [Nat.mul_succ, row, ih]; push_cast; ring

lemma base : t 2 = row 5 4 := by
  rw [t]
  congr 1

lemma odd_from_even (m : ℕ) (X0 X1 : ℤ) (h : t (2 * m + 2) = row X0 X1) :
    t (2 * m + 3) = row (X1 + 2 * (m : ℤ) + 2) (X0 + 2 * (m : ℤ) + 4) := by
  rw [t, if_pos (by omega), if_pos (by omega), h,
    row_odd X0 X1 (2 * m + 1) m (by omega), row_even X0 X1 (2 * m + 2) (m + 1) (by omega)]
  congr 1; push_cast; ring

lemma even_from_odd (m : ℕ) (X0 X1 : ℤ) (h : t (2 * m + 3) = row X0 X1) :
    t (2 * m + 4) = row (X1 + 2 * (m : ℤ) + 4) (X0 + 2 * (m : ℤ) + 4) := by
  rw [t, if_neg (by omega), if_neg (by omega), h,
    row_odd X0 X1 (2 * m + 3) (m + 1) (by omega), row_even X0 X1 (2 * m + 2) (m + 1) (by omega)]
  congr 1 <;> push_cast <;> ring

lemma rows_even (m : ℕ) :
    t (2 * m + 2) = row (2 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 5) (2 * (m : ℤ) ^ 2 + 4 * (m : ℤ) + 4) := by
  induction m with
  | zero =>
    show t 2 = _
    rw [base]
    congr 1
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = 2 * m + 4 by ring, even_from_odd m _ _ (odd_from_even m _ _ ih)]
    congr 1 <;> push_cast <;> ring

lemma rows_odd (m : ℕ) :
    t (2 * m + 3) = row (2 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 6) (2 * (m : ℤ) ^ 2 + 8 * (m : ℤ) + 9) := by
  rw [odd_from_even m _ _ (rows_even m)]
  congr 1 <;> ring

lemma sum_row (x0 x1 : ℤ) (j : ℕ) :
    ∑ k ∈ range (2 * j), row x0 x1 k = (j : ℤ) * (x0 + x1) + 2 * (j : ℤ) * ((j : ℤ) - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, row_even x0 x1 (2 * j) j rfl,
      row_odd x0 x1 (2 * j + 1) j rfl]
    push_cast
    ring

lemma a_even (m : ℕ) :
    a (2 * m + 2) = 4 * ((m : ℤ) + 1) ^ 3 + 6 * ((m : ℤ) + 1) ^ 2 + 5 * ((m : ℤ) + 1) + 1 := by
  unfold a
  rw [rows_even m, show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring, sum_range_succ, sum_row, row_even _ _ (2 * (m + 1)) (m + 1) rfl]
  push_cast
  ring

lemma a_odd (m : ℕ) :
    a (2 * m + 3) = ((m : ℤ) + 2) * (4 * ((m : ℤ) + 1) ^ 2 + 8 * ((m : ℤ) + 1) + 5) := by
  unfold a
  rw [rows_odd m, show 2 * m + 3 + 1 = 2 * (m + 2) by ring, sum_row]
  push_cast
  ring

lemma closed (n : ℕ) :
    4 * a n = 2 * (n : ℤ) ^ 3 + 6 * (n : ℤ) ^ 2 + 9 * (n : ℤ) + 4 + (n : ℤ) * (-1) ^ n := by
  rcases Nat.even_or_odd' n with ⟨_ | m, rfl | rfl⟩ <;> try decide
  · rw [show 2 * (m + 1) = 2 * m + 2 by ring, a_even]; simp [pow_succ, pow_mul]; ring
  · rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, a_odd]; simp [pow_succ, pow_mul]; ring

end OMA.P246697

open OMA.S_oeis_a246697 OMA.P246697 in
theorem OMA.solution : type_of% @OMA.S_oeis_a246697.main := by
  refine ⟨closed, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have := closed m
  have := closed (m + 1)
  have := closed (m + 2)
  have := closed (m + 3)
  have := closed (m + 4)
  have := closed (m + 5)
  have := closed (m + 6)
  simp only [Nat.reduceSubDiff, Nat.add_sub_cancel, pow_succ] at *
  push_cast at *
  linarith
