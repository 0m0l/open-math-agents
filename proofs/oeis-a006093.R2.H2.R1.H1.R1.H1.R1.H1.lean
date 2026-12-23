import OMAReductions.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1

-- Step oeis-a006093.R2.H2.R1.H1.R1.H1.R1.H1
-- Credit: @SubLebOw
-- With p_1..p_4 = 3, 5, 7, 11: the sums for t = 3, 4 are 13/144 and 61/576, both below 1/9;
-- for t ≥ 5 the sum is at least 65/576 > 1/9.

open Finset OMA.S_oeis_a006093

theorem OMA.solution : OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro t ht
  have p1 : Nat.nth Nat.Prime 1 = 3 := by
    have h : Nat.count Nat.Prime 3 = 1 := by decide
    rw [← h]; exact Nat.nth_count (by norm_num)
  have p2 : Nat.nth Nat.Prime 2 = 5 := by
    have h : Nat.count Nat.Prime 5 = 2 := by decide
    rw [← h]; exact Nat.nth_count (by norm_num)
  have p3 : Nat.nth Nat.Prime 3 = 7 := by
    have h : Nat.count Nat.Prime 7 = 3 := by decide
    rw [← h]; exact Nat.nth_count (by norm_num)
  have p4 : Nat.nth Nat.Prime 4 = 11 := by
    have h : Nat.count Nat.Prime 11 = 4 := by decide
    rw [← h]; exact Nat.nth_count (by norm_num)
  unfold intervalSum
  have hpos : ∀ k : ℕ, 0 ≤ (1 : ℚ) / ((Nat.nth Nat.Prime (k - 1) : ℚ) + ((1 : ℤ) : ℚ)) ^ 2 :=
    fun k => by positivity
  rcases (by omega : t = 3 ∨ t = 4 ∨ 5 ≤ t) with rfl | rfl | h5
  · rw [show Finset.Icc 2 3 = {2, 3} by decide]
    simp [p1, p2]
    norm_num
  · rw [show Finset.Icc 2 4 = {2, 3, 4} by decide]
    simp [p1, p2, p3]
    norm_num
  · have hsub : Finset.Icc 2 5 ⊆ Finset.Icc 2 t := Finset.Icc_subset_Icc le_rfl h5
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hpos k)
    have h25 : ∑ k ∈ Finset.Icc 2 5,
        (1 : ℚ) / ((Nat.nth Nat.Prime (k - 1) : ℚ) + ((1 : ℤ) : ℚ)) ^ 2 = 65 / 576 := by
      rw [show Finset.Icc 2 5 = {2, 3, 4, 5} by decide]
      simp [p1, p2, p3, p4]
      norm_num
    intro heq
    linarith
