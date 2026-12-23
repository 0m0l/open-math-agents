import OMAReductions.R_oeis_a386885_R1_H2_R1

-- Credit: @GearoidDC
-- Uniform descent on the residue classes in OEIS A386885, R1.H2.R1.H1.
open OMA.S_oeis_a386885
namespace Descent386

-- At t = 0 and -1 check strict descent. The slope bound extends
-- these inequalities to the two integer half-lines.
private def check (r : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0, _, _ => false
  | k+1, a, b =>
    if -8192 ≤ a ∧ a ≤ 8192 ∧ -r < b ∧ b < r ∧ r-8192 < b-a ∧ b-a < 8192-r then true
    else if a % 2 = 0 then
      if b % 2 = 0 then check r k (-(a/2)) (-(b/2))
      else check r k (3*a) (3*b+1)
    else false

private theorem sound (r t : ℤ) (k : ℕ) (a b : ℤ) (h : check r k a b = true) :
    ∃ j : ℕ, (step^[j] (a*t+b)).natAbs < (8192*t+r).natAbs := by
  induction k generalizing a b with
  | zero => simp [check] at h
  | succ k ih =>
    rw [check] at h
    split at h
    · rename_i hc
      obtain ⟨ha,ha',hb,hb',hc,hc'⟩ := hc
      refine ⟨0, ?_⟩
      rw [Function.iterate_zero_apply]
      by_cases ht : 0 ≤ t
      · have h₁ := mul_le_mul_of_nonneg_right ha ht
        have h₂ := mul_le_mul_of_nonneg_right ha' ht
        omega
      · have ht' : t+1 ≤ 0 := by omega
        have h₁ := mul_le_mul_of_nonpos_right ha ht'
        have h₂ := mul_le_mul_of_nonpos_right ha' ht'
        rw [mul_add a, mul_one] at h₁ h₂
        omega
    split at h
    · rename_i ha
      have he : a*t = 2*((a/2)*t) := by
        rw [← mul_assoc, show 2*(a/2) = a by omega]
      split at h
      · rename_i hb
        obtain ⟨j,hj⟩ := ih _ _ h
        refine ⟨j+1, ?_⟩
        have hs : step (a*t+b) = -(a/2)*t + -(b/2) := by
          rw [step, if_pos (by omega), neg_mul]
          omega
        rw [Function.iterate_succ_apply, hs]
        exact hj
      · rename_i hb
        obtain ⟨j,hj⟩ := ih _ _ h
        refine ⟨j+1, ?_⟩
        have hs : step (a*t+b) = (3*a)*t + (3*b+1) := by
          rw [step, if_neg (by omega)]
          ring
        rw [Function.iterate_succ_apply, hs]
        exact hj
    · contradiction

end Descent386

open Descent386 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a386885_R1_H2_R1.H1 := by
  intro x _ hx
  have table : ∀ r ∈ ([43, 75, 107, 171, 203, 235, 299, 363, 395, 427, 459, 491, 587, 619, 683, 715, 747, 811, 875, 907, 939, 971, 1003, 1067, 1131, 1163, 1195, 1227, 1259, 1291, 1387, 1451, 1483, 1515, 1579, 1611, 1643, 1707, 1739, 1771, 1867, 1899, 1931, 1963, 1995, 2027, 2091, 2123, 2155, 2187, 2219, 2251, 2283, 2347, 2411, 2475, 2507, 2539, 2603, 2635, 2667, 2699, 2731, 2763, 2795, 2923, 2955, 2987, 3019, 3051, 3115, 3179, 3243, 3275, 3307, 3339, 3435, 3467, 3499, 3531, 3563, 3659, 3691, 3755, 3787, 3819, 3947, 3979, 4011, 4043, 4075, 4139, 4171, 4203, 4235, 4267, 4299, 4331, 4395, 4459, 4491, 4523, 4555, 4587, 4651, 4683, 4715, 4779, 4811, 4843, 4939, 4971, 5003, 5035, 5067, 5099, 5163, 5227, 5291, 5323, 5355, 5483, 5547, 5579, 5611, 5707, 5739, 5803, 5835, 5867, 5963, 5995, 6027, 6059, 6091, 6123, 6187, 6251, 6283, 6315, 6347, 6379, 6411, 6475, 6507, 6539, 6571, 6603, 6635, 6699, 6731, 6763, 6827, 6859, 6891, 7019, 7051, 7083, 7115, 7147, 7179, 7211, 7243, 7275, 7339, 7371, 7403, 7435, 7467, 7531, 7595, 7627, 7659, 7755, 7787, 7851, 7883, 7915, 7947, 8011, 8043, 8075, 8107, 8139, 8171] : List ℤ), check r 22 8192 r = true := by decide +kernel
  obtain ⟨j,hj⟩ := sound (x % 8192) (x / 8192) 22 8192 _ (table _ hx)
  rw [show 8192 * (x / 8192) + x % 8192 = x by omega] at hj
  exact ⟨j,hj⟩
