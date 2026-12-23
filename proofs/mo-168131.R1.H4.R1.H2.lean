import OMAReductions.R_mo_168131_R1_H4_R1

open Finset Polynomial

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

theorem OMA.solution : OMA.R_mo_168131_R1_H4_R1.H2 := by
  unfold OMA.R_mo_168131_R1_H4_R1.H2
  intro c n j k hkj hjn
  have pos (m : ℕ) (hm : k ≤ m) : 0 < c m k := by
    unfold c
    exact mul_pos (by exact_mod_cast Nat.choose_pos hm)
      (by exact_mod_cast Nat.choose_pos (show k ≤ m+k by omega))
  induction n, hjn using Nat.le_induction with
  | base => simp [div_self (pos j hkj).ne']
  | succ n hj ih =>
    rw [prod_Ico_succ_top hj,ih]
    have p := pos n (by omega)
    have q := pos (n+1) (by omega)
    have e : c (n+1) k * (n+1-(k : ℝ)) = c n k * (n+1+(k : ℝ)) := stepC n k
    field_simp
    linear_combination c j k * e
