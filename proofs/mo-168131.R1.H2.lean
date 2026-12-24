import OMAReductions.R_mo_168131_R1

open Finset

private theorem stepC (j k : ℕ) :
    ((j+1).choose k : ℝ) * ((j+1+k).choose k : ℝ) * (j+1-(k : ℝ)) =
    (j.choose k : ℝ) * ((j+k).choose k : ℝ) * (j+1+(k : ℝ)) := by
  by_cases h : k ≤ j+1
  · have a := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq j k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at a
    push_cast at a
    have b := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq (j+k) k)
    rw [show j+k+1-k = j+1 by omega,show j+k+1 = j+1+k by omega] at b
    push_cast at b
    linear_combination - ((j+1+k).choose k : ℝ) * a - (j.choose k : ℝ) * b
  simp [Nat.choose_eq_zero_of_lt (show j+1 < k by omega),Nat.choose_eq_zero_of_lt (show j < k by omega)]

theorem OMA.solution : OMA.R_mo_168131_R1.H2 := by
  unfold OMA.R_mo_168131_R1.H2
  intro c u S n j l hj _
  have aux (i k : ℕ) : u n (i+1) l k * (i+1-(k : ℝ)) =
      -u n i l k * (i+1+(k : ℝ)) := by
    have e : c (i+1) k * (i+1-(k : ℝ)) = c i k * (i+1+(k : ℝ)) := stepC i k
    unfold u
    rw [show n+(i+1)+l+k = n+i+l+k+1 by omega,pow_succ]
    linear_combination (norm := ring) (-(-1 : ℝ)^(n+i+l+k) * c l k / c n k) * e
  induction j with
  | zero =>
    simp only [sum_range_zero, zero_add, Nat.cast_zero, add_zero]
    unfold S
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    cases k with
    | zero =>
      simp only [Nat.cast_zero,add_zero]
      field_simp
    | succ k => simp [u,c]
  | succ j ih =>
    rw [sum_range_succ,eq_sub_of_add_eq (ih (by omega))]
    unfold S
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    push_cast
    have hn : (n : ℝ)+1+k ≠ 0 := by positivity
    field_simp
    linear_combination aux j k
