import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-! Add the deficit-weighted inequalities and use the square of the difference of the deficits. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x y m t r A B s e ht hm hxy htotal ha hb
  have hx : 0 < x := by
    by_contra! h
    have hzero : x = 0 := by omega
    rw [hzero] at ha
    simp only [zero_mul, add_zero, mul_zero] at ha
    exact (not_le_of_gt (show 0 < t*m^2 by positivity)) ha
  have hy : 0 < y := by
    by_contra! h
    have hzero : y = 0 := by omega
    rw [hzero] at hb
    simp only [zero_mul, add_zero, mul_zero] at hb
    exact (not_le_of_gt (show 0 < t*m^2 by positivity)) hb
  have hxm : x ≤ m := by omega
  have hym : y ≤ m := by omega
  zify [hxm, hym] at ht hm hx hy hxy htotal ha hb ⊢
  have hweightedA := mul_le_mul_of_nonneg_right ha (le_of_lt hy)
  have hweightedB := mul_le_mul_of_nonneg_right hb (le_of_lt hx)
  have hslack := mul_nonneg (show 0 ≤ (x : ℤ)*y*r by positivity)
    (show 0 ≤ (m : ℤ)-(x+y) by linarith only [hxy])
  have hbalance := congrArg (fun z : ℤ => (m : ℤ)*x*y*z) htotal
  have hsharp : (t : ℤ)*m*(x+y)+x*y*s ≤ x*y*e := by
    apply le_of_mul_le_mul_left _ hm
    nlinarith only [hweightedA, hweightedB, hslack, hbalance]
  refine ⟨?_, hsharp⟩
  have hprod : (0 : ℤ) < (x : ℤ)*y := mul_pos hx hy
  have htm : 0 ≤ (t : ℤ)*m*(x+y) := by positivity
  have hse : (s : ℤ) ≤ e := by
    apply le_of_mul_le_mul_left _ hprod
    linarith only [hsharp, htm]
  have hvariance := mul_nonneg (sq_nonneg ((x : ℤ)-y)) (sub_nonneg.mpr hse)
  have hmass := mul_le_mul_of_nonneg_left hxy (show 0 ≤ (t : ℤ)*(x+y) by positivity)
  have hsquare : (0 : ℤ) < ((x : ℤ)+y)^2 := by positivity
  apply le_of_mul_le_mul_left _ hsquare
  nlinarith only [hvariance, hmass, hsharp]
