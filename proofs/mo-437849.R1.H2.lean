import OMAReductions.R_mo_437849_R1
import Mathlib

-- Step mo-437849.R1.H2: take k the floor of the cube root of x and m the ceiling of x.

lemma oma437849_log3 : (12 : ℝ) / 11 < Real.log 3 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h1 : Real.exp 12 < (3 : ℝ) ^ 11 := by
    have : Real.exp 12 = (Real.exp 1) ^ 12 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (Real.exp 1) ^ 12 < (2.7182818286 : ℝ) ^ 12 :=
          pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      _ < 3 ^ 11 := by norm_num
  have h2 : (12 : ℝ) < 11 * Real.log 3 := by
    have e1 : Real.log ((3 : ℝ) ^ 11) = 11 * Real.log 3 := by
      rw [Real.log_pow]; norm_num
    rw [← e1]
    have := Real.log_lt_log (Real.exp_pos 12) h1
    rwa [Real.log_exp] at this
  linarith

theorem OMA.solution : OMA.R_mo_437849_R1.H2 := by
  intro K
  rw [Filter.eventually_atTop]
  refine ⟨max ((K : ℝ) ^ 3) (Real.exp 10), fun x hx => ?_⟩
  have hxK : (K : ℝ) ^ 3 ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 10 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 10) hxe
  have hy : 10 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 10) hxe
    rwa [Real.log_exp] at this
  set c := x ^ ((1 : ℝ) / 3) with hcdef
  have hc0 : 0 ≤ c := Real.rpow_nonneg hxpos.le _
  have hc3 : c ^ 3 = x := by
    rw [hcdef, ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
  set k := ⌊c⌋₊ with hk
  set m := ⌈x⌉₊ with hm
  have hkc : (k : ℝ) ≤ c := Nat.floor_le hc0
  have hck : c < (k : ℝ) + 1 := Nat.lt_floor_add_one c
  have hKc : (K : ℝ) ≤ c := by
    by_contra h
    push_neg at h
    have := pow_lt_pow_left₀ h hc0 (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  have hxm : x ≤ (m : ℝ) := Nat.le_ceil x
  have hmx : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one hxpos.le
  have hm0 : 0 < m := Nat.ceil_pos.mpr hxpos
  refine ⟨k, m, Nat.le_floor hKc, ?_, ?_, hm0, hxm, ?_, hkc, hck.le⟩
  · have : (k : ℝ) ^ 3 ≤ (m : ℝ) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg k) hkc 3
      linarith
    exact_mod_cast this
  · apply Nat.ceil_le.mpr
    have := pow_lt_pow_left₀ hck hc0 (by norm_num : (3 : ℕ) ≠ 0)
    push_cast
    linarith
  · set L := Nat.log 3 m with hL
    have hpow : 3 ^ L ≤ m := Nat.pow_log_le_self 3 (by omega)
    have hpowR : (3 : ℝ) ^ L ≤ (m : ℝ) := by exact_mod_cast hpow
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
    have hlogm : (L : ℝ) * Real.log 3 ≤ Real.log m := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpowR
    have hm2x : (m : ℝ) ≤ 2 * x := by
      have : (1 : ℝ) ≤ x := le_trans (by linarith [Real.add_one_le_exp 10]) hxe
      linarith
    have hlog2x : Real.log m ≤ Real.log 2 + Real.log x := by
      rw [← Real.log_mul (by norm_num) hxpos.ne']
      exact Real.log_le_log hmpos hm2x
    have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hl3 := oma437849_log3
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hLb : (L : ℝ) * (12 / 11) ≤ 0.6931471808 + Real.log x := by
      nlinarith
    have : (L : ℝ) ^ 2 + 1 ≤ (Real.log x) ^ 2 := by
      nlinarith
    linarith
