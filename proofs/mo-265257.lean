import OMAStatements.S_mo_265257
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265257.main := by
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k1 k2
    refine ⟨by ring, by nlinarith [sq_nonneg (k1-k2)], ?_⟩
    constructor
    · intro h
      have : (k1-k2)^2 = 0 := by nlinarith
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      linarith
    · rintro rfl; ring
  · intro α _ μ H H0 lam hl
    have hl0 : lam ≠ 0 := hl.ne'
    constructor
    · rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul,
        ← MeasureTheory.integral_const_mul]
      congr 1; funext x; field_simp
    · rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul,
        ← MeasureTheory.integral_const_mul]
      congr 1; funext x; field_simp
  · intro H0 R hR E
    have key : ∀ r : ℝ, 0 < r → E r = 4 * Real.pi * (1 - H0 * r) ^ 2 := by
      intro r hr
      have := hr.ne'
      simp only [E]; field_simp
    refine ⟨key R hR, ?_, ?_, ?_⟩
    · intro h; rw [key R hR, h]; ring
    · intro h
      rw [key R hR]
      refine ⟨by positivity, ?_⟩
      constructor
      · intro h2
        have h3 : (1 - H0 * R)^2 = 0 := by
          rcases mul_eq_zero.1 h2 with h4 | h4
          · exact absurd h4 (by positivity)
          · exact h4
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
        rw [eq_div_iff h.ne']; linarith
      · intro h2
        rw [h2]; field_simp; ring
    · intro h
      constructor
      · rw [key R hR]
        have : 1 < 1 - H0 * R := by nlinarith
        have : 1 < (1 - H0*R)^2 := by nlinarith
        nlinarith
      · intro a ha b hb hab
        rw [key a ha, key b hb]
        have ha' : (0:ℝ) < a := ha
        have h1 : 0 < 1 - H0 * a := by nlinarith
        have h2 : 1 - H0 * a < 1 - H0 * b := by nlinarith
        have : (1 - H0*a)^2 < (1 - H0*b)^2 := by nlinarith
        exact mul_lt_mul_of_pos_left this (by positivity)
  · intro H0 r L hr hL Ecyl
    have key : ∀ s : ℝ, 0 < s → Ecyl s = Real.pi * L / (2 * s) * (1 - 2 * H0 * s) ^ 2 := by
      intro s hs
      have := hs.ne'
      simp only [Ecyl]; field_simp
    refine ⟨key r hr, ?_, ?_⟩
    · intro h
      rw [key _ (by positivity)]
      have : 1 - 2 * H0 * (1 / (2 * H0)) = 0 := by field_simp; ring
      rw [this]; ring
    · have h1 : Filter.Tendsto (fun s : ℝ => Real.pi * L / 2 * (1 - 2 * H0 * s) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi * L / 2)) := by
        have hc : Continuous (fun s : ℝ => Real.pi * L / 2 * (1 - 2 * H0 * s) ^ 2) := by fun_prop
        have := hc.tendsto 0
        simp at this
        exact this.mono_left nhdsWithin_le_nhds
      have h2 := Filter.Tendsto.pos_mul_atTop (by positivity : 0 < Real.pi * L / 2) h1 (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : (0:ℝ) < s := hs
      have := hs'.ne'
      rw [key s hs']; field_simp
  · intro H0 R hR Esph r2
    have hc : (0:ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have hc3 : ((2 : ℝ) ^ (1 / 3 : ℝ))^3 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hc1 : 1 < (2 : ℝ) ^ (1 / 3 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
    have hc2 : (2 : ℝ) ^ (1 / 3 : ℝ) < 2 := by nlinarith [sq_nonneg ((2 : ℝ) ^ (1 / 3 : ℝ) - 2)]
    have hr2 : r2 = R / (2 : ℝ) ^ (1 / 3 : ℝ) := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s1 s2 h1 h2
      have := h1.ne'
      have := h2.ne'
      refine ⟨by field_simp; ring, by linarith⟩
    · rw [hr2, div_pow, hc3]; ring
    · rw [hr2]
      generalize hg : (2 : ℝ) ^ (1 / 3 : ℝ) = c at *
      have e : 4 * Real.pi * (R/c) ^ 2 + 4 * Real.pi * (R/c) ^ 2 = 4 * Real.pi * R^2 * (2 / c^2) := by ring
      rw [e]
      have : 1 < 2 / c^2 := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith
      have hp : 0 < 4 * Real.pi * R^2 := by positivity
      nlinarith
    · intro h
      have := hR.ne'
      have := hc.ne'
      constructor
      · have : 1 / r2 - H0 = 0 := by rw [h, hr2, one_div_div]; ring
        simp only [Esph, this]; ring
      · have : 1 / R - H0 ≠ 0 := by
          rw [h, div_sub_div_same]
          exact div_ne_zero (by linarith) hR.ne'
        simp only [Esph]
        have : 0 < (1/R - H0)^2 := by positivity
        positivity
  · intro α _ μ k1 k2 h1 h2 h3
    rw [← h3]
    exact MeasureTheory.integral_mono h2 h1 (fun x => by simp only; nlinarith [sq_nonneg (k1 x - k2 x)])
