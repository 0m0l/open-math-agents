import OMAReductions.R_mo_509986_R1
import Mathlib

/-! Chebyshev's elementary lower bound `π n ≥ (n log 2 - log (n + 1)) / log n`
(`Chebyshev.pi_ge`) at `n = 2k`, together with `log k < (Nat.log 2 k + 1) log 2`,
gives `k ≤ (Nat.log 2 k + 1) π (2k)` for every `k ≥ 16`. -/

theorem OMA.solution : OMA.R_mo_509986_R1.H1 := by
  refine ⟨16, fun k hk => ?_⟩
  have hk' : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have ha1 := Real.log_two_gt_d9
  have ha2 := Real.log_two_lt_d9
  have hlt : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  -- x = log k is below (L + 1) log 2
  have hx : Real.log k < ((Nat.log 2 k : ℝ) + 1) * Real.log 2 := by
    have h1 : (k : ℝ) < (2 : ℝ) ^ (Nat.log 2 k + 1) := by exact_mod_cast hlt
    have h2 := Real.log_lt_log hkpos h1
    rw [Real.log_pow] at h2
    push_cast at h2
    exact h2
  -- x ≥ 4 log 2
  have hx4 : 4 * Real.log 2 ≤ Real.log k := by
    have h1 := Real.log_le_log (by norm_num) hk'
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast
      ring
    linarith
  -- x ≤ k / 4 - 1 + 2 log 2
  have hxup : Real.log k ≤ (k : ℝ) / 4 - 1 + 2 * Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) / 4 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    linarith
  -- log (2k) = log 2 + log k
  have h2k : Real.log (2 * (k : ℝ)) = Real.log 2 + Real.log k :=
    Real.log_mul (by norm_num) (by positivity)
  -- y = log (2k + 1) ≤ 2 log 2 + log k
  have hy : Real.log (2 * (k : ℝ) + 1) ≤ 2 * Real.log 2 + Real.log k := by
    have h1 := Real.log_le_log (by positivity) (show 2 * (k : ℝ) + 1 ≤ 4 * k by linarith)
    have h2 : Real.log (4 * (k : ℝ)) = 2 * Real.log 2 + Real.log k := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    linarith
  have hge := Chebyshev.pi_ge (2 * k)
  push_cast at hge
  rw [h2k] at hge
  set a := Real.log 2 with ha
  set x := Real.log k with hxdef
  set y := Real.log (2 * (k : ℝ) + 1) with hydef
  set P : ℝ := (Nat.primeCounting (2 * k) : ℝ) with hP
  set L : ℝ := (Nat.log 2 k : ℝ) with hLdef
  have hax : 0 < a + x := by linarith
  have hP1 : 2 * (k : ℝ) * a - y ≤ P * (a + x) := by
    rw [div_le_iff₀ hax] at hge
    linarith
  have hnum : 0 ≤ 2 * (k : ℝ) * a - y := by nlinarith
  have hPpos : 0 ≤ P * (a + x) := le_trans hnum hP1
  have hka : 2 * x ≤ (k : ℝ) * a := by nlinarith
  have hkey : (k : ℝ) * a * (a + x) ≤ x * (2 * (k : ℝ) * a - y) := by nlinarith
  have hLa : x ≤ (L + 1) * a := hx.le
  have hprod : x * (2 * (k : ℝ) * a - y) ≤ ((L + 1) * a) * (P * (a + x)) :=
    mul_le_mul hLa hP1 hnum (by nlinarith)
  have hfin : (k : ℝ) * (a * (a + x)) ≤ ((L + 1) * P) * (a * (a + x)) := by
    nlinarith
  have hpos : 0 < a * (a + x) := by positivity
  have hreal : (k : ℝ) ≤ (L + 1) * P := le_of_mul_le_mul_right hfin hpos
  have : ((k : ℕ) : ℝ) ≤ (((Nat.log 2 k + 1) * Nat.primeCounting (2 * k) : ℕ) : ℝ) := by
    push_cast
    exact hreal
  exact_mod_cast this
