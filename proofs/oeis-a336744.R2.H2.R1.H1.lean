import OMAReductions.R_oeis_a336744_R2_H2_R1
import Mathlib

-- Credit: @pankajarm. A conic parametrizes pairs of digit vectors with the required two transitions.
theorem OMA.solution : OMA.R_oeis_a336744_R2_H2_R1.H1 := by
  intro r t h ht he
  have hsmall (hr : r ≤ 2) : 2*t+2 ≤ h := by
    by_cases h1 : t = 1
    · subst t
      interval_cases r <;> norm_num at he <;> omega
    have h2 : 2 ≤ t := by omega
    interval_cases r <;> nlinarith
  have hu : 2*r+t ≤ h+1 := by
    by_cases hr : r ≤ 2
    · have := hsmall hr
      omega
    have hr : 3 ≤ r := by omega
    zify at hr ht he ⊢
    apply le_of_mul_le_mul_left _ (by omega : (0 : ℤ) < 2*r+1)
    linarith only [he, hr, ht, sq_nonneg ((r : ℤ)-t-2), sq_nonneg ((t : ℤ)-1)]
  have hy : r+2*t ≤ h := by
    by_cases hr : r ≤ 2
    · have := hsmall hr
      omega
    have hr : 3 ≤ r := by omega
    zify at hr he ⊢
    apply le_of_mul_le_mul_left _ (by omega : (0 : ℤ) < 2*r+1)
    linarith only [he, hr, sq_nonneg ((r : ℤ)-2*t-1), sq_nonneg ((r : ℤ)-3),
      sq_nonneg ((t : ℤ)-3)]
  have hzero : r = 0 → 2*t+2 ≤ h := fun _ => hsmall (by omega)
  refine ⟨h+1-(2*r+t)+2*t, h-(r+2*t), h+1-(2*r+t), h-(r+2*t)+4*t,
    by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
  all_goals
    zify [hu, hy] at he ⊢
    linear_combination -he
