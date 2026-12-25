import OMAStatements.S_mo_287909
import Mathlib

open OMA.S_mo_287909

theorem OMA.solution : type_of% @OMA.S_mo_287909.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Hyperbolic SL(2, ℤ) dilatation roots and positivity of log λ
    intro t ht
    dsimp only
    have hdisc : 0 < t ^ 2 - 4 := by nlinarith
    have hsq : (Real.sqrt (t ^ 2 - 4)) ^ 2 = t ^ 2 - 4 := Real.sq_sqrt hdisc.le
    have hsq_pos : 0 < Real.sqrt (t ^ 2 - 4) := Real.sqrt_pos.mpr hdisc
    have hsq_lt : Real.sqrt (t ^ 2 - 4) < t :=
      calc Real.sqrt (t ^ 2 - 4) < Real.sqrt (t ^ 2) := Real.sqrt_lt_sqrt hdisc.le (by linarith)
        _ = t := Real.sqrt_sq (by linarith)
    have hlam_gt : 1 < hypDil t := by unfold hypDil; linarith
    have hmu_pos : 0 < (t - Real.sqrt (t ^ 2 - 4)) / 2 := by linarith
    have hprod : hypDil t * ((t - Real.sqrt (t ^ 2 - 4)) / 2) = 1 := by
      unfold hypDil; nlinarith
    have hmu_lt : (t - Real.sqrt (t ^ 2 - 4)) / 2 < 1 := by nlinarith
    have hsum : hypDil t + (t - Real.sqrt (t ^ 2 - 4)) / 2 = t := by unfold hypDil; ring
    have hquad1 : (hypDil t) ^ 2 - t * hypDil t + 1 = 0 := by unfold hypDil; nlinarith
    have hquad2 : ((t - Real.sqrt (t ^ 2 - 4)) / 2) ^ 2 - t * ((t - Real.sqrt (t ^ 2 - 4)) / 2) + 1 = 0 := by
      nlinarith
    have hlog : 0 < Real.log (hypDil t) := Real.log_pos hlam_gt
    exact ⟨hlam_gt, hmu_pos, hmu_lt, hprod, hsum, hquad1, hquad2, hlog⟩
  · -- (2) Asymptotic topological entropy lim (1/k) log(c₁ λ^k + c₂ λ^{-k}) = log λ
    intro t c₁ c₂ ht hc₁
    set lam := hypDil t
    have hdisc : 0 < t ^ 2 - 4 := by nlinarith
    have hsq_pos : 0 < Real.sqrt (t ^ 2 - 4) := Real.sqrt_pos.mpr hdisc
    have hlam_gt : 1 < lam := by dsimp only [lam, hypDil]; linarith
    have hlam_pos : 0 < lam := by linarith
    have hratio_lt : lam⁻¹ ^ 2 < 1 := by
      have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam_gt
      have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr hlam_pos
      nlinarith
    have hratio_tend : Filter.Tendsto (fun k : ℕ => c₂ / c₁ * (lam⁻¹ ^ 2) ^ k)
        Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun k : ℕ => (lam⁻¹ ^ 2) ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt
      simpa using hpow.const_mul (c₂ / c₁)
    have hfac_tend : Filter.Tendsto (fun k : ℕ => Real.log (c₁ * (1 + c₂ / c₁ * (lam⁻¹ ^ 2) ^ k)))
        Filter.atTop (nhds (Real.log c₁)) := by
      have h1 : Filter.Tendsto (fun k : ℕ => c₁ * (1 + c₂ / c₁ * (lam⁻¹ ^ 2) ^ k))
          Filter.atTop (nhds (c₁ * (1 + 0))) := (hratio_tend.const_add 1).const_mul c₁
      rw [add_zero, mul_one] at h1
      exact (Real.continuousAt_log hc₁.ne').tendsto.comp h1
    have hdiv_tend : Filter.Tendsto (fun k : ℕ => Real.log (c₁ * (1 + c₂ / c₁ * (lam⁻¹ ^ 2) ^ k)) / (k : ℝ))
        Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun k : ℕ => ((k : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hm := hfac_tend.mul hinv
      rw [mul_zero] at hm
      exact hm.congr fun k => by simp only [div_eq_mul_inv]
    have hlim : Filter.Tendsto (fun k : ℕ => Real.log lam + Real.log (c₁ * (1 + c₂ / c₁ * (lam⁻¹ ^ 2) ^ k)) / (k : ℝ))
        Filter.atTop (nhds (Real.log lam)) := by
      simpa using hdiv_tend.const_add (Real.log lam)
    refine hlim.congr' ?_
    have hev_pos : ∀ᶠ k : ℕ in Filter.atTop, 0 < c₁ * (1 + c₂ / c₁ * (lam⁻¹ ^ 2) ^ k) :=
      ((hratio_tend.const_add 1).const_mul c₁).eventually (lt_mem_nhds (by linarith))
    filter_upwards [hev_pos, Filter.eventually_ge_atTop 1] with k hk hk1
    have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hfact : c₁ * lam ^ k + c₂ * lam⁻¹ ^ k =
        lam ^ k * (c₁ * (1 + c₂ / c₁ * (lam⁻¹ ^ 2) ^ k)) := by
      have hmul : lam ^ k * lam⁻¹ ^ k = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hlam_pos.ne', one_pow]
      have hsqp : (lam⁻¹ ^ 2) ^ k = lam⁻¹ ^ k * lam⁻¹ ^ k := by
        rw [← mul_pow, sq]
      rw [hsqp]
      calc c₁ * lam ^ k + c₂ * lam⁻¹ ^ k
          = c₁ * lam ^ k + c₂ * (lam ^ k * lam⁻¹ ^ k) * lam⁻¹ ^ k := by rw [hmul, mul_one]
        _ = lam ^ k * (c₁ * (1 + c₂ / c₁ * (lam⁻¹ ^ k * lam⁻¹ ^ k))) := by
            field_simp [hc₁.ne']
    rw [hfact, Real.log_mul (pow_pos hlam_pos k).ne' hk.ne', Real.log_pow]
    field_simp [hkne]
  · -- (3) Arnold's cat map
    have hdet : catMap.det = 1 := by rw [Matrix.det_fin_two]; unfold catMap; norm_num
    have htr : catMap.trace = 3 := by
      unfold catMap Matrix.trace Matrix.diag; rw [Fin.sum_univ_two]; norm_num
    have hdil : hypDil (catMap.trace : ℝ) = ((1 + Real.sqrt 5) / 2) ^ 2 := by
      rw [htr]; unfold hypDil
      have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have h9 : ((3 : ℝ) ^ 2 - 4) = 5 := by norm_num
      push_cast; rw [h9]; nlinarith
    have hlog : Real.log (hypDil (catMap.trace : ℝ)) = 2 * Real.log ((1 + Real.sqrt 5) / 2) := by
      rw [hdil, Real.log_pow]; norm_num
    exact ⟨hdet, htr, hdil, hlog⟩
  · -- (4) Punctured-surface hyperbolic classification 2 - 2g - n < 0
    intro g n
    refine ⟨by omega, fun h => ?_⟩
    have hr : (2 : ℝ) - 2 * (g : ℝ) - (n : ℝ) < 0 := by exact_mod_cast h
    nlinarith [Real.pi_pos]
  · -- (5) Power-scaling of log λ
    intro t k ht hk
    have hdisc : 0 < t ^ 2 - 4 := by nlinarith
    have hsq_pos : 0 < Real.sqrt (t ^ 2 - 4) := Real.sqrt_pos.mpr hdisc
    have hlam_gt : 1 < hypDil t := by unfold hypDil; linarith
    have hlog_pos : 0 < Real.log (hypDil t) := Real.log_pos hlam_gt
    have heq : Real.log ((hypDil t) ^ k) = (k : ℝ) * Real.log (hypDil t) := Real.log_pow _ _
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact ⟨heq, by rw [heq]; nlinarith⟩
