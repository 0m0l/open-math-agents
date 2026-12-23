import OMAStatements.S_mo_148548
import Mathlib

open scoped NNReal ENNReal

open OMA.S_mo_148548 in
theorem OMA.solution : type_of% @OMA.S_mo_148548.main := by
  intro d scale a _ hsc _ ha
  have hrad : 1 ≤ (FormalMultilinearSeries.ofScalars ℂ (lagged d scale a)).radius := by
    refine ENNReal.le_of_forall_nnreal_lt (fun r hr => ?_)
    set s := NNReal.sqrt r with hs_def
    have hr1 : r < 1 := by exact_mod_cast hr
    have hs1 : s < 1 := by
      rw [hs_def]
      simpa using NNReal.sqrt_lt_sqrt.mpr hr1
    have hsr : (s:ENNReal) < (FormalMultilinearSeries.ofScalars ℂ a).radius :=
      lt_of_lt_of_le (by exact_mod_cast hs1) ha
    obtain ⟨C, hCpos, hC⟩ := (FormalMultilinearSeries.ofScalars ℂ a).norm_mul_pow_le_of_lt_radius hsr
    simp only [FormalMultilinearSeries.ofScalars_norm] at hC
    have hC0 : 0 ≤ C := hCpos.le
    have hs2 : (r:ℝ) = (s:ℝ)^2 := by
      rw [hs_def]; exact_mod_cast (NNReal.sq_sqrt r).symm
    have hs0 : (0:ℝ) ≤ s := s.2
    have hs1' : (s:ℝ) ≤ 1 := by exact_mod_cast hs1.le
    refine FormalMultilinearSeries.le_radius_of_bound _ (scale^d * C^2) (fun n => ?_)
    rw [FormalMultilinearSeries.ofScalars_norm]
    unfold lagged
    split_ifs with h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + d := ⟨n - d, by omega⟩
      rw [Nat.add_sub_cancel]
      simp only [norm_mul, norm_pow, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hsc]
      rw [hs2]
      calc scale ^ d * ‖a (m + d)‖ * ‖a m‖ * ((s:ℝ) ^ 2) ^ (m + d)
          = scale^d * ((‖a (m+d)‖ * (s:ℝ)^(m+d)) * (‖a m‖ * (s:ℝ)^m) * (s:ℝ)^d) := by ring
        _ ≤ scale^d * (C * C * 1) := by
          gcongr
          · exact hC (m+d)
          · exact hC m
          · exact pow_le_one₀ hs0 hs1'
        _ = scale^d * C^2 := by ring
    · simp only [norm_zero, zero_mul]
      positivity
  refine ⟨hrad, ?_⟩
  have h1 := (FormalMultilinearSeries.ofScalars ℂ (lagged d scale a)).hasFPowerSeriesOnBall
    (lt_of_lt_of_le zero_lt_one hrad)
  exact h1.analyticOnNhd.mono (Metric.eball_subset_eball hrad)
