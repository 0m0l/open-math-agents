import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R2
import Mathlib
open Real

open Filter ComplexityTheory

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R2.H1 := by
  rintro ⟨C, hC, adj, hpoly, hev⟩
  refine ⟨(C : ℝ), by exact_mod_cast hC, adj, hpoly, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
  set L : ℕ := Nat.log 3 n with hL
  have hpowL : 3 ^ L ≤ n := Nat.pow_log_le_self 3 (by omega)
  have hLlog : (L : ℝ) * log 3 ≤ log n := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast hpowL)
  have hlog3 : 1 < log 3 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    have := exp_one_lt_d9; linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hLn : (L : ℝ) ≤ log n := by nlinarith
  have hsize : L ^ C ≤ ⌈(log n) ^ (C : ℝ)⌉₊ := by
    have h1 : ((L ^ C : ℕ) : ℝ) ≤ (log n) ^ (C : ℝ) := by
      rw [rpow_natCast]; push_cast
      exact pow_le_pow_left₀ hL0 hLn C
    exact_mod_cast h1.trans (Nat.le_ceil _)
  exact ⟨hn.1.mono hsize, hn.2.mono hsize⟩
