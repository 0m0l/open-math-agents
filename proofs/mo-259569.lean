import OMAStatements.S_mo_259569
import Mathlib

open Real Filter Topology

theorem OMA.mo259569_term (n : ℕ) :
    (2 : ℝ) ^ (n + 1) * sin (π / 2 ^ (n + 1)) * (1 - cos (π / 2 ^ (n + 1)))
      = 2 ^ (n + 1) * sin (π / 2 ^ (n + 1)) - 2 ^ n * sin (π / 2 ^ n) := by
  have h : π / 2 ^ n = 2 * (π / 2 ^ (n + 1)) := by
    rw [pow_succ]; field_simp
  rw [h, sin_two_mul, pow_succ]; ring

theorem OMA.mo259569_partial (N : ℕ) :
    ∑ n ∈ Finset.range N, (2 : ℝ) ^ (n + 1) * sin (π / 2 ^ (n + 1)) *
      (1 - cos (π / 2 ^ (n + 1))) = 2 ^ N * sin (π / 2 ^ N) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, OMA.mo259569_term]; ring

theorem OMA.solution : type_of% @OMA.S_mo_259569.main := by
  show HasSum (fun n : ℕ => (2 : ℝ) ^ (n + 1) * sin (π / 2 ^ (n + 1)) *
      (1 - cos (π / 2 ^ (n + 1)))) π
  have hnn : ∀ n : ℕ, 0 ≤ (2 : ℝ) ^ (n + 1) * sin (π / 2 ^ (n + 1)) *
      (1 - cos (π / 2 ^ (n + 1))) := by
    intro n
    have h2 : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have h1 : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
    apply mul_nonneg (mul_nonneg h2.le _) (by linarith [cos_le_one (π / 2 ^ (n + 1))])
    apply sin_nonneg_of_nonneg_of_le_pi (by positivity)
    rw [div_le_iff₀ h2]; nlinarith [pi_pos]
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  simp_rw [OMA.mo259569_partial]
  have hx : Tendsto (fun N : ℕ => π / 2 ^ N) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) < 1)).const_mul π
    simp only [mul_zero] at this
    refine this.congr (fun N => ?_)
    rw [one_div_pow]; field_simp
  have hs : Tendsto (fun N : ℕ => π * sinc (π / 2 ^ N)) atTop (𝓝 π) := by
    have := ((continuous_sinc.tendsto 0).comp hx).const_mul π
    simpa [sinc_zero] using this
  refine hs.congr (fun N => ?_)
  have hne : π / 2 ^ N ≠ 0 := by positivity
  rw [sinc_of_ne_zero hne]
  field_simp
