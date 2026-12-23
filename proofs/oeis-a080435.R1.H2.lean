import OMAReductions.R_oeis_a080435_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open Filter Real
open scoped Topology

theorem OMA.solution : OMA.R_oeis_a080435_R1.H2 := by
  classical
  have hc : 0 < Real.log 2 / 4 := by positivity
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).bound hc
  have hn : ∀ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) ≤ (Real.log 2 / 4) * (n : ℝ) ^ (1 / 6 : ℝ) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h,
      eventually_ge_atTop (1 : ℕ)] with n hn hn1
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn1)),
      abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) _)] using hn
  have hnum : ∀ᶠ n : ℕ in atTop, Real.log ((n : ℝ) + 1) ≤ (n : ℝ) * Real.log 2 / 2 := by
    have h' := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound
      (by positivity : 0 < Real.log 2 / 8)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h',
      eventually_ge_atTop (8 : ℕ)] with n hn hn2
    have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn2
    have hl : Real.log (n : ℝ) ≤ (Real.log 2 / 8) * (n : ℝ) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ (n : ℝ))),
        abs_of_nonneg (by positivity : 0 ≤ (n : ℝ))] using hn
    have hl2 : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) * 2) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by positivity : (n : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)] at hl2
    have : 0 ≤ Real.log 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hn' this
    nlinarith
  apply eventually_atTop.1
  filter_upwards [hn, hnum, eventually_ge_atTop (2 : ℕ)] with n hlog hnum hn2
  rw [← Nat.primesLE_eq_filter_Icc_two, Nat.primesLE_card_eq_primeCounting]
  have hp := Chebyshev.pi_ge n
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hpos : 0 < Real.log (n : ℝ) := Real.log_pos hn'
  have hπ : (n : ℝ) * Real.log 2 / 2 ≤ (Nat.primeCounting n : ℝ) * Real.log n := by
    have hh := (div_le_iff₀ hpos).1 hp
    linarith
  have hle : (n : ℝ) ≤ (Nat.primeCounting n : ℝ) * ((n : ℝ) ^ (1 / 6 : ℝ)) := by
    have hp0 : 0 ≤ (Nat.primeCounting n : ℝ) := by positivity
    have h2 : 0 < Real.log 2 := by positivity
    have hh := mul_le_mul_of_nonneg_left hlog hp0
    apply (mul_le_mul_iff_right₀ hc).1
    calc
      (Real.log 2 / 4) * (n : ℝ) ≤ (n : ℝ) * Real.log 2 / 2 := by
        nlinarith [mul_nonneg (by positivity : 0 ≤ (n : ℝ)) (by positivity : 0 ≤ Real.log 2)]
      _ ≤ (Nat.primeCounting n : ℝ) * Real.log n := hπ
      _ ≤ (Nat.primeCounting n : ℝ) * ((Real.log 2 / 4) * (n : ℝ) ^ (1 / 6 : ℝ)) := hh
      _ = _ := by ring
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ)) hle 6
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (n : ℝ))] at hh
  norm_num at hh
  have hnpos : 0 < (n : ℝ) := by positivity
  have hf : (n : ℝ) ^ 5 ≤ (Nat.primeCounting n : ℝ) ^ 6 := by
    apply (mul_le_mul_iff_left₀ hnpos).1
    calc
      (n : ℝ) ^ 5 * n = (n : ℝ) ^ 6 := by ring
      _ ≤ (Nat.primeCounting n : ℝ) ^ 6 * n := hh
  exact_mod_cast hf
