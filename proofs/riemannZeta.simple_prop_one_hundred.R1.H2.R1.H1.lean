import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1

open ZetaZeros Filter Asymptotics

theorem OMA.solution :
    OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1.H1 := by
  intro hcore
  let o : ℝ → ℝ := fun T =>
    if N riemannZeta T (2 * T) = 0 then 0
    else max 0 (1 - (Nd riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ))
  refine ⟨o, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨k0, hk0⟩ := exists_nat_gt (1 / c)
    set k : ℕ := max k0 1
    have hk1 : 1 ≤ k := le_max_right _ _
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    obtain ⟨T₀, hT₀⟩ := hcore k hk1
    refine eventually_atTop.mpr ⟨T₀, fun T hT => ?_⟩
    simp only [Pi.one_apply, Real.norm_eq_abs, abs_one, mul_one]
    dsimp only [o]
    split_ifs with hN0
    · rw [abs_zero]
      exact hc.le
    · have hN_pos : (0 : ℝ) < (N riemannZeta T (2 * T) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hN0
      have hR : (k : ℝ) * (N riemannZeta T (2 * T) : ℝ) ≤
          ((k : ℝ) + 1) * (Nd riemannZeta T (2 * T) : ℝ) := by
        exact_mod_cast hT₀ T hT
      have hdiv := div_le_div_of_nonneg_right hR (mul_pos hk1_pos hN_pos).le
      have hL : (k : ℝ) * (N riemannZeta T (2 * T) : ℝ) / (((k : ℝ) + 1) * (N riemannZeta T (2 * T) : ℝ)) =
          1 - 1 / ((k : ℝ) + 1) := by
        field_simp [hk1_pos.ne', hN_pos.ne']
        ring
      have hRHS : ((k : ℝ) + 1) * (Nd riemannZeta T (2 * T) : ℝ) /
          (((k : ℝ) + 1) * (N riemannZeta T (2 * T) : ℝ)) =
          (Nd riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ) := by
        field_simp [hk1_pos.ne', hN_pos.ne']
      have hle1 : 1 - (Nd riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
        linarith
      have hlt : 1 / ((k : ℝ) + 1) < c := by
        rw [div_lt_iff₀ hk1_pos]
        have hk0' : 1 / c < (k : ℝ) := lt_of_lt_of_le hk0 (by exact_mod_cast le_max_left k0 1)
        have := (div_lt_iff₀ hc).mp hk0'
        linarith
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le hc.le (le_trans hle1 hlt.le)
  · intro T _
    dsimp only [o]
    split_ifs with hN0
    · rw [hN0, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
    · have hN_pos : (0 : ℝ) < (N riemannZeta T (2 * T) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hN0
      have h1 : 1 - max 0 (1 - (Nd riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) ≤
          (Nd riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ) := by
        have := le_max_right (0 : ℝ) (1 - (Nd riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ))
        linarith
      have hmul := mul_le_mul_of_nonneg_right h1 hN_pos.le
      rwa [div_mul_cancel₀ _ hN_pos.ne'] at hmul
