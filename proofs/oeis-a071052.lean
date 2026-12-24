import OMAStatements.S_oeis_a071052

/-!
# A071052: Number of 0's in n-th row of triangle in A071036 (Rule 150)

Source: https://oeis.org/A071052
Credit: @ddanila
Statement formalization: @seanm27lol.

Row 2n is row n with an OFF cell between adjacent cells (induction on n, unfolding two steps
and normalizing the integer offsets with simp); then count even and odd positions by induction.
-/

open OMA.S_oeis_a071052 Finset

lemma D : ∀ n i, cell (2*n) (2*i) = cell n i ∧ cell (2*n) (2*i+1) = false
  | 0, i => by simp [cell]; omega
  | n+1, i => by
    have := D n (i-2)
    have := D n (i-1)
    simp [Nat.mul_succ, cell, sub_eq_add_neg, Int.mul_add, add_assoc] at *
    simp [*, D n i]

theorem OMA.solution : type_of% @OMA.S_oeis_a071052.main := by
  intro n
  unfold zeroCount
  generalize h : cell (2*n) = f
  generalize 2*n=m
  subst f
  induction m with
  | zero => simp [← (D n 0).1]
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih]
    simp [sum_range_succ, Int.mul_add, D, ← (D n (m+1)).1]
    omega
