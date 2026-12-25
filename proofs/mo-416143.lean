import OMAStatements.S_mo_416143
import Mathlib

open OMA.S_mo_416143

theorem OMA.solution : type_of% @OMA.S_mo_416143.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Beltrami Jacobian and quasiconformal dilatation distortion
    intro fz fzb μ hbel hμ
    dsimp only
    have hμ0 : 0 ≤ ‖μ‖ := norm_nonneg μ
    have h1m : 0 < 1 - ‖μ‖ := by linarith
    have hnorm : ‖fzb‖ = ‖μ‖ * ‖fz‖ := by rw [hbel, norm_mul]
    have hKge : 1 ≤ qcDil ‖μ‖ := by
      unfold qcDil; rw [le_div_iff₀ h1m]; linarith
    have hJ : ‖fz‖ ^ 2 - ‖fzb‖ ^ 2 = (1 - ‖μ‖ ^ 2) * ‖fz‖ ^ 2 := by rw [hnorm]; ring
    have h1m2 : 0 < 1 - ‖μ‖ ^ 2 := by nlinarith
    have hJnn : 0 ≤ ‖fz‖ ^ 2 - ‖fzb‖ ^ 2 := by rw [hJ]; positivity
    have hJpos : fz ≠ 0 → 0 < ‖fz‖ ^ 2 - ‖fzb‖ ^ 2 := fun hne => by
      rw [hJ]; exact mul_pos h1m2 (sq_pos_of_pos (norm_pos_iff.mpr hne))
    have hdist : (‖fz‖ + ‖fzb‖) ^ 2 = qcDil ‖μ‖ * (‖fz‖ ^ 2 - ‖fzb‖ ^ 2) := by
      rw [hJ, hnorm]; unfold qcDil; field_simp [h1m.ne']; ring
    have hhs : ‖fz‖ ^ 2 + ‖fzb‖ ^ 2 ≤ qcDil ‖μ‖ * (‖fz‖ ^ 2 - ‖fzb‖ ^ 2) := by
      rw [← hdist]; nlinarith [norm_nonneg fz, norm_nonneg fzb]
    exact ⟨hKge, hJ, hJnn, hJpos, hdist, hhs⟩
  · -- (2) Concentric ring-annulus modulus integral, additivity, monotonicity
    intro r ρ R hr hrρ hρR
    have hR : 0 < R := lt_trans hr (lt_trans hrρ hρR)
    have hρ : 0 < ρ := lt_trans hr hrρ
    have hpos : 0 < annMod r R := by
      unfold annMod
      apply div_pos _ (by positivity)
      exact Real.log_pos (by rw [one_lt_div hr]; linarith)
    have hint : (∫ t in r..R, (1 / t)) / (2 * Real.pi) = annMod r R := by
      have hderiv : ∀ t ∈ Set.uIcc r R, HasDerivAt Real.log (1 / t) t := by
        intro t ht
        rw [Set.uIcc_of_le (lt_trans hrρ hρR).le] at ht
        have htpos : 0 < t := lt_of_lt_of_le hr ht.1
        simpa [one_div] using Real.hasDerivAt_log htpos.ne'
      have hcont : ContinuousOn (fun t : ℝ => 1 / t) (Set.uIcc r R) := by
        rw [Set.uIcc_of_le (lt_trans hrρ hρR).le]
        exact continuousOn_const.div continuousOn_id fun t ht => (lt_of_lt_of_le hr ht.1).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      unfold annMod; rw [Real.log_div hR.ne' hr.ne']
    have hadd : annMod r ρ + annMod ρ R = annMod r R := by
      unfold annMod
      rw [← add_div, ← Real.log_mul (div_pos hρ hr).ne' (div_pos hR hρ).ne']
      congr 2; field_simp [hr.ne', hρ.ne']
    have hmono : annMod r ρ < annMod r R := by
      have hpos2 : 0 < annMod ρ R := by
        unfold annMod
        exact div_pos (Real.log_pos (by rw [one_lt_div hρ]; exact hρR)) (by positivity)
      linarith
    exact ⟨hpos, hint, hadd, hmono⟩
  · -- (3) Divergence mod(B_1 \ B_r) → +∞ as r → 0⁺
    have hinv : Filter.Tendsto (fun r : ℝ => (1 : ℝ) / r) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    have hlog : Filter.Tendsto (fun r : ℝ => Real.log (1 / r)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      Real.tendsto_log_atTop.comp hinv
    have hpos : 0 < (2 * Real.pi)⁻¹ := by positivity
    simpa [annMod, div_eq_mul_inv] using hlog.atTop_mul_const hpos
  · -- (4) Piecewise Beltrami uniform ellipticity and dilatation bound
    intro μp μm kp km z hkp hkm hp hm
    dsimp only
    have hmax_lt : max kp km < 1 := max_lt hkp hkm
    have hle : ‖if ‖z‖ < 1 then μp z else μm z‖ ≤ max kp km := by
      by_cases hz : ‖z‖ < 1
      · rw [if_pos hz]; exact le_trans (hp z hz) (le_max_left _ _)
      · rw [if_neg hz]; exact le_trans (hm z (not_lt.mp hz)) (le_max_right _ _)
    have hdil : 0 ≤ ‖if ‖z‖ < 1 then μp z else μm z‖ →
        qcDil ‖if ‖z‖ < 1 then μp z else μm z‖ ≤ qcDil (max kp km) := fun h0 => by
      unfold qcDil
      have h1 : 0 < 1 - max kp km := by linarith
      have h2 : 0 < 1 - ‖if ‖z‖ < 1 then μp z else μm z‖ := by linarith
      rw [div_le_div_iff₀ h2 h1]
      linarith
    exact ⟨hle, hmax_lt, hdil⟩
