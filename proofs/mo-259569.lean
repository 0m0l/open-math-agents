import OMAStatements.S_mo_259569
import Mathlib

open Real
open Real Filter Topology

private lemma mo_term (n : ℕ) :
    (2 : ℝ) ^ (n + 1) * sin (π / 2 ^ (n + 1)) * (1 - cos (π / 2 ^ (n + 1))) =
    (2 : ℝ) ^ (n + 1) * sin (π / 2 ^ (n + 1)) - (2 : ℝ) ^ n * sin (π / 2 ^ n) := by
  have h : π / 2 ^ n = 2 * (π / 2 ^ (n+1)) := by rw [pow_succ]; ring
  rw [h, sin_two_mul, pow_succ]
  ring

private lemma mo_partial (N : ℕ) :
    ∑ n ∈ Finset.range N, ((2 : ℝ) ^ (n + 1) * sin (π / 2 ^ (n + 1)) * (1 - cos (π / 2 ^ (n + 1)))) = (2 : ℝ) ^ N * sin (π / 2 ^ N) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, mo_term]; ring

theorem OMA.solution : type_of% @OMA.S_mo_259569.main := by
  apply (hasSum_iff_tendsto_nat_of_nonneg _ _).2
  · simp_rw [mo_partial]
    have h : Tendsto (fun N : ℕ => π / (2:ℝ)^N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have h' := (continuous_sinc.tendsto 0).comp h
    have H := h'.const_mul π
    simpa only [Function.comp_apply, sinc_zero, mul_one] using (H.congr (f₂ := fun N : ℕ => (2:ℝ)^N * sin (π / 2^N)) (fun N => by dsimp; rw [sinc_of_ne_zero (by positivity)]; field_simp <;> ring))
  · intro n
    apply mul_nonneg _ (sub_nonneg.mpr (cos_le_one _))
    apply mul_nonneg (by positivity) (sin_nonneg_of_nonneg_of_le_pi (by positivity) _)
    exact div_le_self pi_pos.le (one_le_pow₀ (by norm_num))
