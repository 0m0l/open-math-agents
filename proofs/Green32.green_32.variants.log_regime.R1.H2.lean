import OMAReductions.R_Green32_green_32_variants_log_regime_R1

-- Step Green32.green_32.variants.log_regime.R1.H2: omega is within a factor 1/2 of 10 log p eventually, log p eventually exceeds 21, and log p is eventually at most p/16.

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Green32_green_32_variants_log_regime_R1.H2 := by
  intro ω hω
  have h1 := hω.isLittleO.bound (show (0 : ℝ) < 1 / 2 by norm_num)
  have h2 := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).bound
    (show (0 : ℝ) < 1 / 16 by norm_num)
  have h3 : ∀ᶠ p : ℕ in atTop, (21 : ℝ) < Real.log p :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 21
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with p a b c d
  simp only [Pi.sub_apply, Real.norm_eq_abs, Function.comp_apply, id] at a b
  have hl : 0 < Real.log p := by linarith
  have hp : (0 : ℝ) < p := by exact_mod_cast d
  rw [abs_of_pos (by positivity : (0 : ℝ) < 10 * Real.log p)] at a
  rw [abs_of_pos hl, abs_of_pos hp] at b
  rw [abs_le] at a
  constructor <;> nlinarith
