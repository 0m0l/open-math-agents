import OMAReductions.R_mo_168131_R1

open Finset

theorem OMA.solution : OMA.R_mo_168131_R1.H1 := by
  intro n a ha mass pref
  let P := fun j : ℕ => ∑ i ∈ range j, (2*(i : ℝ)+1) * a i
  let f := fun j => 2 * P j - (P j)^2
  have point (j : ℕ) (hj : j ∈ range (n+1)) :
      (2*(n : ℝ)+1) * ((2*(j : ℝ)+1) * (a j)^2) ≤ f (j+1) - f j := by
    have le := Nat.le_of_lt_succ (mem_range.mp hj)
    have h : P j + (n+(j : ℝ)+1) * a j ≤ 1 := pref j le
    have e : P (j+1) = P j + (2*(j : ℝ)+1)*a j := sum_range_succ _ _
    unfold f
    rw [e]
    have hn := ha j le
    have v := mul_le_mul_of_nonneg_right h
      (show 0 ≤ 2 * (2*(j : ℝ)+1)*a j by positivity)
    linarith only [v]
  rw [le_div_iff₀ (by positivity), mul_comm, mul_sum]
  apply le_trans (sum_le_sum point)
  rw [sum_range_sub]
  have z : P 0 = 0 := by simp [P]
  have t : P (n+1) = 1 := mass
  norm_num [f,z,t]
