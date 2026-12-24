import OMAReductions.R_oeis_a361461_R1

-- Credit: @qwe75983

/-!
# Doubling steps of A135504 give the value one in A135506
-/

open OMA.S_oeis_a361461

theorem OMA.solution : OMA.R_oeis_a361461_R1.H1 := by
  rintro k ⟨hk, hdouble⟩
  have pos (n : ℕ) : 0 < x n := by
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ n ih =>
      cases n with
      | zero => exact Nat.zero_lt_one
      | succ n => rw [x]; exact Nat.add_pos_left ih _
  refine ⟨hk, ?_⟩
  rw [b, hdouble, Nat.mul_div_cancel 2 (pos k)]
  exact Nat.not_prime_one
