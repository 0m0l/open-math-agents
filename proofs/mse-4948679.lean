import OMAStatements.S_mse_4948679

/-!
Source: https://math.stackexchange.com/questions/4948679
Previous Lean proof:
https://github.com/lefttosolve2/open-math-agents/blob/f96af06f28f54162e908429948d0663e4311a846/proofs/mse-4948679.lean
The interval oscillation estimate gives the constant 3.
-/

namespace OMA.Mse4948679

open MeasureTheory Set

private lemma interval_abs_le {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable (fun x => (g x)^2) volume 0 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |∫ x in a..b, g x| ≤ Real.sqrt (∫ x in (0 : ℝ)..1, (g x)^2) := by
  by_cases hi : IntervalIntegrable g volume a b
  · let I : ℝ := ∫ x in a..b, g x
    have hsq : IntervalIntegrable (fun x => (g x)^2) volume a b := hg.mono_set (by
      simpa only [uIcc_of_le hab, uIcc_of_le zero_le_one] using Icc_subset_Icc ha hb)
    have henergy := intervalIntegral.integral_mono_interval ha hab hb
      (Filter.Eventually.of_forall fun x => sq_nonneg (g x)) hg
    have hy := intervalIntegral.integral_mono_on hab (hi.const_mul (2 * I))
      (hsq.add (intervalIntegrable_const (c := I^2))) (fun x _ => by
        change (2 * I) * g x ≤ (g x)^2 + I^2
        nlinarith only [sq_nonneg (g x - I)])
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hsq intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hy
    change (2 * I) * I ≤ (∫ x in a..b, (g x)^2) + (b - a) * I^2 at hy
    have hlen := mul_le_mul_of_nonneg_right (by linarith : b - a ≤ 1) (sq_nonneg I)
    change |I| ≤ _
    rw [← Real.sqrt_sq_eq_abs I]
    exact Real.sqrt_le_sqrt (by nlinarith only [hy, henergy, hlen])
  · rw [intervalIntegral.integral_undef hi, abs_zero]
    exact Real.sqrt_nonneg _

private lemma normalized_gap {f : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hf : (∫ x in (0 : ℝ)..1, (f x)^2) = 1)
    (osc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ D)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |(|f x|) - 1| ≤ D := by
  have hfi := intervalIntegral.intervalIntegrable_of_integral_ne_zero (by simp [hf] :
    (∫ y in (0 : ℝ)..1, (f y)^2) ≠ 0)
  let l := max 0 (|f x| - D)
  let r := |f x| + D
  have hl : 0 ≤ l := le_max_left _ _
  have hr : 0 ≤ r := add_nonneg (abs_nonneg _) hD
  have hb (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : l^2 ≤ (f y)^2 ∧ (f y)^2 ≤ r^2 := by
    have hd := abs_le.mp ((abs_abs_sub_abs_le_abs_sub (f x) (f y)).trans (osc x hx y hy))
    have hlo : l ≤ |f y| := max_le (abs_nonneg _) (by linarith [hd.2])
    have hhi : |f y| ≤ r := by dsimp [r]; linarith [hd.1]
    simpa only [sq_abs] using And.intro (pow_le_pow_left₀ hl hlo 2)
      (pow_le_pow_left₀ (abs_nonneg _) hhi 2)
  have hlow := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hfi
    (fun y hy => (hb y hy).1)
  have hhigh := intervalIntegral.integral_mono_on zero_le_one hfi intervalIntegrable_const
    (fun y hy => (hb y hy).2)
  simp only [hf, intervalIntegral.integral_const, sub_zero, one_smul] at hlow hhigh
  have h₁ := (le_max_right 0 (|f x| - D)).trans ((sq_le_sq₀ hl zero_le_one).mp (by simpa using hlow))
  have h₂ : 1 ≤ r := (sq_le_sq₀ zero_le_one hr).mp (by simpa using hhigh)
  dsimp [r] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma entropy_bound {x E : ℝ} (hE : 0 ≤ E) (hd : (|x| - 1)^2 ≤ E) :
    x^2 * Real.log (x^2) ≤ (1 + E) * x^2 + (2 * E - 1) := by
  rw [← sq_abs x]
  let u := |x|
  have hu : 0 ≤ u := abs_nonneg _
  have hlog : u^2 * Real.log (u^2) ≤ 2 * u^2 * (u - 1) := by
    rcases eq_or_lt_of_le hu with h | h
    · simp [← h]
    · simp only [Real.log_pow, Nat.cast_ofNat]
      nlinarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) (sq_nonneg u)]
  calc
    u^2 * Real.log (u^2) ≤ 2 * u^2 * (u - 1) := hlog
    _ = u^2 - 1 + (u - 1)^2 * (2 * u + 1) := by ring
    _ ≤ u^2 - 1 + E * (u^2 + 2) :=
      add_le_add_left (mul_le_mul hd (by nlinarith only [sq_nonneg (u - 1)]) (by positivity) hE) _
    _ = (1 + E) * u^2 + (2 * E - 1) := by ring

private theorem interval_log_sobolev (f g : ℝ → ℝ)
    (hg : IntervalIntegrable (fun x => (g x)^2) volume 0 1)
    (hp : ∀ x ∈ Icc (0 : ℝ) 1, f x - f 0 = ∫ t in (0 : ℝ)..x, g t)
    (hf : (∫ x in (0 : ℝ)..1, (f x)^2) = 1) :
    (∫ x in (0 : ℝ)..1, (f x)^2 * Real.log ((f x)^2)) ≤
      3 * (∫ x in (0 : ℝ)..1, (g x)^2) := by
  let E := ∫ x in (0 : ℝ)..1, (g x)^2
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg zero_le_one (fun x _ => sq_nonneg (g x))
  have hosc_le (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
      (hyx : y ≤ x) : |f x - f y| ≤ Real.sqrt E := by
    rw [← sub_sub_sub_cancel_right (f x) (f y) (f 0), hp x hx, hp y hy]
    by_cases hxi : IntervalIntegrable g volume 0 x
    · have hyi : IntervalIntegrable g volume 0 y := hxi.mono_set (by
        simpa only [uIcc_of_le hy.1, uIcc_of_le hx.1] using Icc_subset_Icc le_rfl hyx)
      rw [intervalIntegral.integral_interval_sub_left hxi hyi]
      exact interval_abs_le hg hy.1 hyx hx.2
    · rw [intervalIntegral.integral_undef hxi, zero_sub, abs_neg]
      exact interval_abs_le hg le_rfl hy.1 hy.2
  have hosc (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      |f x - f y| ≤ Real.sqrt E := by
    rcases le_total y x with h | h
    · exact hosc_le x y hx hy h
    · rw [abs_sub_comm]; exact hosc_le y x hy hx h
  by_cases hi : IntervalIntegrable (fun x => (f x)^2 * Real.log ((f x)^2)) volume 0 1
  · have hfi := intervalIntegral.intervalIntegrable_of_integral_ne_zero (by simp [hf] :
      (∫ x in (0 : ℝ)..1, (f x)^2) ≠ 0)
    have hscaled := hfi.const_mul (1 + E)
    calc
      _ ≤ ∫ x in (0 : ℝ)..1, (1 + E) * (f x)^2 + (2 * E - 1) := by
        refine intervalIntegral.integral_mono_on zero_le_one hi (hscaled.add intervalIntegrable_const) (fun x hx => ?_)
        refine entropy_bound hE ?_
        have h := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg E)).2
          (normalized_gap (Real.sqrt_nonneg E) hf hosc hx)
        simpa only [sq_abs, Real.sq_sqrt hE] using h
      _ = _ := by
        rw [intervalIntegral.integral_add hscaled intervalIntegrable_const,
          intervalIntegral.integral_const_mul, hf, intervalIntegral.integral_const]
        change (1 + E) * 1 + ((1 : ℝ) - 0) • (2 * E - 1) = 3 * E
        simp only [sub_zero, one_smul, mul_one]
        ring
  · rw [intervalIntegral.integral_undef hi]
    exact mul_nonneg (by norm_num) hE

end OMA.Mse4948679

theorem OMA.solution : type_of% @OMA.S_mse_4948679.main :=
  ⟨3, by norm_num, OMA.Mse4948679.interval_log_sobolev⟩
