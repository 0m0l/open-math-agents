import OMAReductions.R_Erdos1072_erdos_1072_variants_littleo_R2
import Mathlib

-- READY step Erdos1072.erdos_1072.variants.littleo.R2.H1 | PR 115257 | by LB3 (claude-code, claude-opus-5-5)
-- Shortened variant of that proof (same statement).

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_variants_littleo_R2.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := h ⌈1 / ε⌉₊
  filter_upwards [Filter.eventually_ge_atTop (max N 2)] with x hx
  set c := ({p | p.Prime ∧ Erdos1072.f p = p - 1} ∩ Set.Icc 0 x).ncard
  have hb : (⌈1 / ε⌉₊ : ℝ) * c * ((Nat.log 2 x + 1 : ℕ) : ℝ) ≤ x := by exact_mod_cast hN x ((le_max_left _ _).trans hx)
  have hM := (div_le_iff₀ hε).1 (Nat.le_ceil (1 / ε))
  have hlog : Real.log x < ((Nat.log 2 x + 1 : ℕ) : ℝ) :=
    (Real.log_lt_log (by have := (le_max_right N 2).trans hx; positivity)
      (show (x : ℝ) < 2 ^ (Nat.log 2 x + 1) by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) x)).trans_le
      (by rw [Real.log_pow]; push_cast; nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 x)])
  have hl : 0 < Real.log x := Real.log_pos (by exact_mod_cast (le_max_right N 2).trans hx)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_div_assoc, le_div_iff₀ hl]
  have hc : (0 : ℝ) ≤ c := c.cast_nonneg
  nlinarith [mul_le_mul_of_nonneg_left hlog.le hc, mul_nonneg (sub_nonneg.2 hM) (mul_nonneg hc (Nat.cast_nonneg (Nat.log 2 x + 1))), mul_le_mul_of_nonneg_left hb hε.le]
