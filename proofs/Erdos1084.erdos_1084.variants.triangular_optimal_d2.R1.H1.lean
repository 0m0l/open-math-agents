import OMAReductions.R_Erdos1084_erdos_1084_variants_triangular_optimal_d2_R1

open Finset

lemma abs_sum (n : ℕ) : ∑ y ∈ Icc (-(n:ℤ)) n, |y| = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show Icc (-((k+1 : ℕ):ℤ)) (k+1 : ℕ) = insert (-(k+1:ℤ)) (insert (k+1:ℤ) (Icc (-(k:ℤ)) k)) by ext; simp; omega,
      sum_insert (by simp; omega), sum_insert (by simp), ih, abs_of_nonpos (by omega), abs_of_nonneg (by omega)]
    push_cast; ring

theorem OMA.solution : OMA.R_Erdos1084_erdos_1084_variants_triangular_optimal_d2_R1.H1 := by
  intro n I P
  have : P.card = ∑ y ∈ I, (I.filter (· + y ∈ I)).card := by simp only [P, card_filter]; rw [sum_product_right]
  zify at this ⊢
  rw [this, sum_congr rfl fun y hy => show ((I.filter (· + y ∈ I)).card : ℤ) = 2*n+1-|y| by
    rw [show I.filter _ = Icc (max (-n:ℤ) (-n-y)) (min (n:ℤ) (n-y)) by ext; simp [I]; omega, Int.card_Icc]
    simp [I] at hy; rcases abs_cases y <;> omega, sum_sub_distrib, abs_sum]
  simp [I]
  rw [max_eq_left (by omega)]
  ring
