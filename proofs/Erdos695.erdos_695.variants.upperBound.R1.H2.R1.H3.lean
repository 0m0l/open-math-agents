import OMAReductions.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Absorb a fixed factor in an n log n bound into a vanishing exponent correction. -/

-- Step Erdos695.erdos_695.variants.upperBound.R1.H2.R1.H3
-- Credit: @DTitovAI

open Filter Real Asymptotics
open scoped Topology

theorem OMA.solution : OMA.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1.H3 := by
  intro D hD
  let u (n : ℕ) : ℝ := log ((n : ℝ) + 1)
  let o (n : ℕ) : ℝ := if n = 0 then -1 else log (2 * D) / log (u n)
  have hshift : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
  have huTop : Tendsto u atTop atTop := tendsto_log_atTop.comp hshift
  have hlogTop : Tendsto (fun n => log (u n)) atTop atTop := tendsto_log_atTop.comp huTop
  have hquot : Tendsto (fun n => log (2 * D) / log (u n)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using hlogTop.inv_tendsto_atTop.const_mul (log (2 * D))
  have ho : Tendsto o atTop (𝓝 0) := by
    apply hquot.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [o, hn.ne']
  refine ⟨o, ?_, ?_⟩
  · apply (isLittleO_iff_tendsto' (by simp)).mpr
    simpa only [Pi.one_apply, div_one] using ho
  · intro q hq0 hq hbound n
    change q n ≤ exp (((n : ℝ) + 1) * u n ^ (1 + o n))
    by_cases hn : n = 0
    · subst n
      simpa [u, o, hq0] using exp_one_gt_two.le
    · have hnNat : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hnReal : (1 : ℝ) ≤ n := by exact_mod_cast hnNat
      have hun : 0 < u n := log_pos (by linarith)
      have hune : u n ≠ 1 := by
        by_cases h1 : n = 1
        · subst n
          have hlt : u 1 < 1 := by
            norm_num [u] <;> linarith only [log_two_lt_d9]
          exact hlt.ne
        · have h3 : (3 : ℝ) ≤ (n : ℝ) + 1 := by
            exact_mod_cast (show 3 ≤ n + 1 by omega)
          have hlog3 : 1 < log 3 := by linarith only [log_three_gt_d9]
          exact (hlog3.trans_le (log_le_log (by norm_num) h3)).ne'
      have hden : log (u n) ≠ 0 := fun hz => hune (eq_one_of_pos_of_log_eq_zero hun hz)
      have hpow : u n ^ o n = 2 * D := by
        rw [rpow_def_of_pos hun, show o n = log (2 * D) / log (u n) by simp [o, hn],
          mul_comm (log (u n)), div_mul_cancel₀ _ hden, exp_log (by positivity)]
      have hdouble : log ((n : ℝ) + 2) ≤ 2 * u n := by
        have hlog_sq : log (((n : ℝ) + 1) ^ 2) = 2 * u n := by norm_num [u, log_pow]
        rw [← hlog_sq]
        apply log_le_log (by positivity)
        nlinarith [sq_nonneg ((n : ℝ) - 1)]
      have hlogq : log (q n) ≤ ((n : ℝ) + 1) * u n ^ (1 + o n) := by
        calc
          log (q n) ≤ D * ((n : ℝ) + 1) * log ((n : ℝ) + 2) := hbound n
          _ ≤ D * ((n : ℝ) + 1) * (2 * u n) :=
            mul_le_mul_of_nonneg_left hdouble (by positivity)
          _ = ((n : ℝ) + 1) * u n ^ (1 + o n) := by
            rw [rpow_add hun, rpow_one, hpow]
            ring
      calc
        q n = exp (log (q n)) := (exp_log (hq n)).symm
        _ ≤ exp (((n : ℝ) + 1) * u n ^ (1 + o n)) := exp_le_exp.mpr hlogq
