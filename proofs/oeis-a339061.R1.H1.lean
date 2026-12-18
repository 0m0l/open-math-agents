import OMAReductions.R_oeis_a339061_R1
import Mathlib

/-!
The Gamma derivative at one and integration by parts at cutoff 256 give an explicit
approximation to the Euler–Mascheroni constant. Taylor bounds for the exponential then give
rational enclosures of `e` and `exp (-γ)`.

Multiplying by the enclosure of `e` advances the enclosure of `y n = 2 * exp (n - γ)`.
For each `n` from 2 through 200 the resulting interval gives
`m ^ 2 + 1 ≤ (y n) ^ 2 < (m + 1) ^ 2` for an integer `m`.
-/

open Real Set MeasureTheory Filter Finset
open scoped Topology Interval

namespace A339061

private theorem gamma_integral :
    eulerMascheroniConstant = -(∫ t in Ioi (0 : ℝ), log t * exp (-t)) := by
  have hd : HasDerivAt Complex.GammaIntegral
      (∫ t in Ioi (0 : ℝ), ((log t * exp (-t) : ℝ) : ℂ)) 1 := by
    simpa only [sub_self, Complex.cpow_zero, one_mul, Complex.ofReal_mul] using
      (Complex.hasDerivAt_GammaIntegral (s := 1) (by simp))
  have hg : HasDerivAt Complex.Gamma
      (∫ t in Ioi (0 : ℝ), ((log t * exp (-t) : ℝ) : ℂ)) 1 := by
    refine hd.congr_of_eventuallyEq ?_
    have hopen : IsOpen {s : ℂ | 0 < s.re} :=
      Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
    filter_upwards [hopen.mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp)] with s hs
      using Complex.Gamma_eq_integral hs
  have he := Complex.hasDerivAt_Gamma_one.unique hg
  rw [integral_complex_ofReal] at he
  exact neg_eq_iff_eq_neg.mp (by exact_mod_cast he)

private theorem exp_taylor {x : ℝ} {n : ℕ} (h : |x| / (n + 1) ≤ 1 / 2) :
    |exp x - ∑ i ∈ range n, x ^ i / (i.factorial : ℝ)| ≤ |x| ^ n / n.factorial * 2 := by
  have hc : ‖(x : ℂ)‖ / (n.succ : ℝ) ≤ 1 / 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, Nat.cast_succ] using h
  simpa only [← Complex.ofReal_exp, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] using Complex.exp_bound' hc

private theorem intervalIntegrable_exp_diff_div (T : ℝ) (hT : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ => (1 - exp (-t)) / t) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 T) :=
    continuous_const.integrableOn_Ioc
  have hm : Measurable (fun t : ℝ => (1 - exp (-t)) / t) := by fun_prop
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : 0 < t := ht.1
  rw [Real.norm_eq_abs, abs_of_nonneg (by
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht0.le))) ht0.le)]
  exact (div_le_iff₀ ht0).2 (by linarith [Real.add_one_le_exp (-t)])

private theorem exp_log_integral (T : ℝ) (hT : 0 < T)
    (hi : IntervalIntegrable (fun t : ℝ => log t * exp (-t)) volume 0 T) :
    (∫ t in (0 : ℝ)..T, log t * exp (-t)) +
      (∫ t in (0 : ℝ)..T, (1 - exp (-t)) / t) = (1 - exp (-T)) * log T := by
  rw [← intervalIntegral.integral_add hi (intervalIntegrable_exp_diff_div T hT.le)]
  rw [← sub_zero ((1 - exp (-T)) * log T)]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (f := fun t => (1 - exp (-t)) * log t) hT
  · intro t ht
    have d := (((hasDerivAt_neg t).exp).const_sub 1).mul (Real.hasDerivAt_log ht.1.ne')
    apply d.congr_deriv
    simp [div_eq_mul_inv, mul_comm]
  · exact hi.add (intervalIntegrable_exp_diff_div T hT.le)
  · have hq : Tendsto (fun t : ℝ => (1 - exp (-t)) / t) (𝓝[>] 0) (𝓝 1) := by
      simpa [div_eq_inv_mul, smul_eq_mul] using
        (((hasDerivAt_neg (0 : ℝ)).exp).const_sub 1).tendsto_slope_zero_right
    have hl : Tendsto (fun t : ℝ => log t * t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have hh := hq.mul hl
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    field_simp
  · exact ((continuousAt_const.sub (continuousAt_id.neg.rexp)).mul
      (Real.continuousAt_log hT.ne')).continuousWithinAt

private theorem log_exp_le (t : ℝ) (ht : 128 ≤ t) :
    log t * exp (-t) ≤ exp (-(7 / 8) * t) := by
  have ht0 : 0 < t := by linarith
  have he : t ≤ exp (t / 8) := (show t ≤ 1 + t / 8 + (t / 8) ^ 2 / 2 by
    nlinarith [mul_nonneg (by linarith : 0 ≤ t - 128) ht0.le]).trans
      (Real.quadratic_le_exp_of_nonneg (by positivity))
  calc
    log t * exp (-t) ≤ exp (t / 8) * exp (-t) :=
      mul_le_mul_of_nonneg_right
        ((Real.log_le_sub_one_of_pos ht0).trans (sub_le_self _ zero_le_one) |>.trans he)
        (exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem gamma_cutoff :
    |eulerMascheroniConstant - ((∫ t in (0 : ℝ)..256, (1 - exp (-t)) / t) - log 256)| ≤
      3 * exp (-224) := by
  let f : ℝ → ℝ := fun t => log t * exp (-t)
  have hc : (0 : ℝ) ≤ 256 := by norm_num
  have h₀ : IntervalIntegrable f volume 0 256 :=
    intervalIntegral.intervalIntegrable_log'.mul_continuousOn (by fun_prop)
  have hg := integrableOn_exp_mul_Ioi (a := -(7 / 8)) (by norm_num) 256
  have hpos : ∀ t ∈ Ioi (256 : ℝ), 0 ≤ f t := by
    intro t ht
    exact mul_nonneg (Real.log_nonneg (by linarith [ht.out])) (exp_pos _).le
  have hle : ∀ t ∈ Ioi (256 : ℝ), f t ≤ exp (-(7 / 8) * t) :=
    fun t ht => log_exp_le t (by linarith [ht.out])
  have ht : IntegrableOn f (Ioi 256) := by
    refine hg.mono' (by exact (by fun_prop : Measurable f).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa [Real.norm_eq_abs, abs_of_nonneg (hpos t ht)] using hle t ht
  have hsplit : (∫ t in Ioi (0 : ℝ), f t) =
      (∫ t in (0 : ℝ)..256, f t) + ∫ t in Ioi (256 : ℝ), f t := by
    rw [intervalIntegral.integral_of_le hc, ← setIntegral_union]
    · rw [Ioc_union_Ioi_eq_Ioi hc]
    · exact Ioc_disjoint_Ioi le_rfl
    · exact measurableSet_Ioi
    · exact h₀.1
    · exact ht
  have htail0 : 0 ≤ ∫ t in Ioi (256 : ℝ), f t :=
    setIntegral_nonneg measurableSet_Ioi hpos
  have htail := setIntegral_mono_on ht hg measurableSet_Ioi hle
  rw [integral_exp_mul_Ioi (by norm_num : -(7 / 8 : ℝ) < 0)] at htail
  norm_num at htail
  have hb := log_exp_le 256 (by norm_num)
  norm_num at hb
  have hb0 : 0 ≤ log (256 : ℝ) * exp (-256) :=
    mul_nonneg (Real.log_nonneg (by norm_num)) (exp_pos _).le
  have hparts := exp_log_integral 256 (by norm_num) h₀
  change (∫ t in (0 : ℝ)..256, f t) + _ = _ at hparts
  rw [gamma_integral]
  change |-(∫ t in Ioi (0 : ℝ), f t) - _| ≤ _
  rw [hsplit, abs_le]
  constructor <;> linarith [exp_pos (-224 : ℝ)]

private theorem integral_exp_series {T : ℝ} (hT : 0 < T) (N : ℕ)
    (hN : T / ((N : ℝ) + 2) ≤ 1 / 2) :
    |(∫ t in (0 : ℝ)..T, (1 - exp (-t)) / t) -
      ∑ i ∈ range N, (-1 : ℝ) ^ i * T ^ (i + 1) / ((i + 1).factorial * (i + 1))| ≤
      T ^ (N + 1) / (N + 1).factorial * 2 := by
  let P (t : ℝ) := ∑ i ∈ range N, (-t) ^ i / ((i + 1).factorial : ℝ)
  have hterm (i : ℕ) : IntervalIntegrable
      (fun t : ℝ => (-t) ^ i / ((i + 1).factorial : ℝ)) volume 0 T :=
    (by fun_prop : Continuous (fun t : ℝ => (-t) ^ i / ((i + 1).factorial : ℝ))).intervalIntegrable ..
  have hP : IntervalIntegrable P volume 0 T := by
    have hfun : P = ∑ i ∈ range N, fun t : ℝ => (-t) ^ i / ((i + 1).factorial : ℝ) := by
      funext t
      simp only [P, Finset.sum_apply]
    rw [hfun]
    exact IntervalIntegrable.sum (range N) (fun i _ => hterm i)
  have hval : (∫ t in (0 : ℝ)..T, P t) =
      ∑ i ∈ range N, (-1 : ℝ) ^ i * T ^ (i + 1) / ((i + 1).factorial * (i + 1)) := by
    rw [show (∫ t in (0 : ℝ)..T, P t) = _ from intervalIntegral.integral_finsetSum
      (fun i _ => hterm i)]
    apply sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_div]
    have hp (t : ℝ) : (-t) ^ i = (-1) ^ i * t ^ i := by rw [← mul_pow, neg_one_mul]
    rw [intervalIntegral.integral_congr (fun t _ => hp t)]
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero i), sub_zero,
      ← div_div]
    ring
  have hpt : ∀ t ∈ Ι (0 : ℝ) T, ‖(1 - exp (-t)) / t - P t‖ ≤
      T ^ N / (N + 1).factorial * 2 := by
    intro t ht
    rw [uIoc_of_le hT.le] at ht
    have ht0 : 0 < t := ht.1
    have hb := exp_taylor (x := -t) (n := N + 1) (by
      push_cast
      rw [abs_neg, abs_of_pos ht0, add_assoc]
      exact (div_le_div_of_nonneg_right ht.2 (by positivity)).trans (by simpa only [one_add_one_eq_two] using hN))
    rw [sum_range_succ'] at hb
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hb
    have hsum : (∑ i ∈ range N, (-t) ^ (i + 1) / ((i + 1).factorial : ℝ)) = -t * P t := by
      dsimp only [P]
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [pow_succ]
      ring
    rw [hsum] at hb
    have hfactor : exp (-t) - (-t * P t + 1) = -t * ((1 - exp (-t)) / t - P t) := by
      field_simp
      ring
    rw [hfactor, abs_mul, abs_neg, abs_of_pos ht0] at hb
    rw [Real.norm_eq_abs]
    apply (mul_le_mul_iff_right₀ ht0).mp
    calc
      t * |(1 - exp (-t)) / t - P t| ≤ t ^ (N + 1) / (N + 1).factorial * 2 := hb
      _ = t * (t ^ N / (N + 1).factorial * 2) := by rw [pow_succ]; ring
      _ ≤ _ := by
        gcongr
        exact ht.2
  rw [← hval, ← intervalIntegral.integral_sub (intervalIntegrable_exp_diff_div T hT.le) hP]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hb
  convert hb using 1
  rw [pow_succ]
  ring

/-- Sum the individual terms rounded down to integer multiples of the reciprocal scale. -/
private def floorSum (scale : ℤ) (p q : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => floorSum scale p q n + scale * p n / q n

private theorem floorSum_bounds (scale : ℤ) (p q : ℕ → ℤ) (hq : ∀ i, 0 < q i) (n : ℕ) :
    (floorSum scale p q n : ℝ) ≤ (scale : ℝ) * ∑ i ∈ range n, (p i : ℝ) / (q i : ℝ) ∧
    (scale : ℝ) * (∑ i ∈ range n, (p i : ℝ) / (q i : ℝ)) ≤
      (floorSum scale p q n : ℝ) + n := by
  induction n with
  | zero => simp [floorSum]
  | succ n ih =>
    have hqR : (0 : ℝ) < q n := by exact_mod_cast hq n
    have hl : (↑(scale * p n / q n) : ℝ) ≤ (scale : ℝ) * ((p n : ℝ) / (q n : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hqR]
      exact_mod_cast Int.ediv_mul_le (scale * p n) (hq n).ne'
    have hu : (scale : ℝ) * ((p n : ℝ) / (q n : ℝ)) < (↑(scale * p n / q n) : ℝ) + 1 := by
      rw [← mul_div_assoc, div_lt_iff₀ hqR]
      exact_mod_cast Int.lt_ediv_add_one_mul_self (scale * p n) (hq n)
    rw [floorSum, sum_range_succ, mul_add, Int.cast_add, Nat.cast_succ]
    constructor <;> linarith [ih.1, ih.2]

/-- The scale used for rounding individual Taylor terms. -/
private def workScale : ℤ := 10 ^ 110

private def integralNumerator (i : ℕ) : ℤ := (-1) ^ i * 256 ^ (i + 1)

private def integralDenominator (i : ℕ) : ℤ := ((i + 1).factorial : ℤ) * (i + 1)

private def logDenominator (i : ℕ) : ℤ := 3 ^ (2 * i + 1) * (2 * i + 1)

private def gammaApprox : ℤ :=
  floorSum workScale integralNumerator integralDenominator 899 -
    16 * floorSum workScale (fun _ => 1) logDenominator 110

/-- The common denominator of the final rational enclosures. -/
private def scale : ℕ := 10 ^ 95

private def gammaLower : ℕ :=
  57721566490153286060651209008240243104215933593992359880576723488486772677766467093694706329174

private def expOneLower : ℕ :=
  271828182845904523536028747135266249775724709369995957496696762772407663035354759457138217852516

private def expNegGammaLower : ℕ :=
  56145948356688516982414321479088078676571038692515316815415907604508796707428563713287115893421

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem gammaApprox_check :
    (gammaLower : ℤ) * 10 ^ 15 + 2 * 10 ^ 14 ≤ gammaApprox ∧
    gammaApprox + 2 * 10 ^ 14 ≤ ((gammaLower : ℤ) + 1) * 10 ^ 15 := by
  decide +kernel


private theorem workScale_pos : (0 : ℝ) < workScale := by norm_num [workScale]

private theorem scale_pos : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]

private theorem scaleError {a b ε : ℝ} (h : |a - b| ≤ ε) :
    |(workScale : ℝ) * a - (workScale : ℝ) * b| ≤ (workScale : ℝ) * ε := by
  rw [← mul_sub, abs_mul, abs_of_pos workScale_pos]
  exact mul_le_mul_of_nonneg_left h workScale_pos.le

private theorem cutoff_bound : 3 * exp (-224) ≤ 1 / (10 : ℝ) ^ 96 := by
  have he : (27 / 10 : ℝ) ≤ exp 1 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 10) he 224
  rw [← Real.exp_nat_mul, mul_one, Nat.cast_ofNat] at hp
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  simpa only [one_mul] using (by norm_num : (3 : ℝ) * 10 ^ 96 ≤ (27 / 10) ^ 224).trans hp

private theorem integral_tail_bound :
    (256 : ℝ) ^ 900 / ((Nat.factorial 900) : ℝ) * 2 ≤ 1 / (10 : ℝ) ^ 102 := by
  have h : (2 * 256 ^ 900 * 10 ^ 102 : ℕ) ≤ (Nat.factorial 900) := by decide +kernel
  have hr : (2 : ℝ) * 256 ^ 900 * 10 ^ 102 ≤ ((Nat.factorial 900) : ℝ) := by exact_mod_cast h
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_comm (256 ^ 900 : ℝ) 2, one_mul]
  exact hr

private theorem gammaApprox_error :
    |(workScale : ℝ) * Real.eulerMascheroniConstant - (gammaApprox : ℝ)| ≤ 2 * 10 ^ 14 := by
  have hlog := Real.sum_range_sub_log_div_le (x := 1/3) (by norm_num) 110
  rw [show ((1 + 1/3) / (1 - 1/3) : ℝ) = 2 by norm_num] at hlog
  simp only [div_pow, one_pow, div_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hlog
  have hlogSmall : (1 / ((3 : ℝ) ^ 221 * (1 - 1 / (3 : ℝ) ^ 2))) ≤ 1 / (10 : ℝ) ^ 104 := by
    norm_num
  have hl := abs_le.mp (scaleError (hlog.trans hlogSmall))
  have hi := abs_le.mp (scaleError ((integral_exp_series (T := 256) (by norm_num) 899
    (by norm_num)).trans integral_tail_bound))
  have hc := abs_le.mp (scaleError (gamma_cutoff.trans cutoff_bound))
  rw [show log (256 : ℝ) = 8 * log 2 by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num] at hc
  have hsi := floorSum_bounds workScale integralNumerator integralDenominator
    (fun i => by unfold integralDenominator; positivity) 899
  have hsl := floorSum_bounds workScale (fun _ => 1) logDenominator
    (fun i => by unfold logDenominator; positivity) 110
  simp only [integralNumerator, integralDenominator, logDenominator, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at hsi hsl
  rw [abs_le, gammaApprox, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  norm_num [workScale, mul_sub] at hc hi hl hsi hsl ⊢
  constructor <;> linarith only [hc.1, hc.2, hi.1, hi.2, hl.1, hl.2, hsi.1, hsi.2, hsl.1, hsl.2]

private theorem gamma_bounds :
    (gammaLower : ℝ) / scale ≤ Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant ≤ ((gammaLower : ℝ) + 1) / scale := by
  have hl : (gammaLower : ℝ) * 10 ^ 15 + 2 * 10 ^ 14 ≤ (gammaApprox : ℝ) := by
    exact_mod_cast gammaApprox_check.1
  have hu : (gammaApprox : ℝ) + 2 * 10 ^ 14 ≤ ((gammaLower : ℝ) + 1) * 10 ^ 15 := by
    exact_mod_cast gammaApprox_check.2
  have h := abs_le.mp gammaApprox_error
  rw [div_le_iff₀ scale_pos, le_div_iff₀ scale_pos]
  norm_num [scale, workScale] at h hl hu ⊢
  constructor <;> linarith only [h.1, h.2, hl, hu]

private def expApprox (p q : ℤ) : ℤ :=
  floorSum workScale (fun i => p ^ i) (fun i => q ^ i * (i.factorial : ℤ)) 80

private theorem expApprox_bounds (p q : ℤ) (hq : 0 < q)
    (hx : |(p : ℝ) / (q : ℝ)| ≤ 1) :
    (expApprox p q : ℝ) - 1 ≤ (workScale : ℝ) * exp ((p : ℝ) / (q : ℝ)) ∧
    (workScale : ℝ) * exp ((p : ℝ) / (q : ℝ)) ≤ (expApprox p q : ℝ) + 81 := by
  have ht := exp_taylor (n := 80) (x := (p : ℝ) / (q : ℝ)) (by
    exact (div_le_div_of_nonneg_right hx (by positivity)).trans (by norm_num))
  have hb : (1 : ℝ) ^ 80 / ((Nat.factorial 80) : ℝ) * 2 ≤ 1 / (workScale : ℝ) := by
    norm_num [Nat.factorial, workScale]
  have ht' := ht.trans ((by gcongr : |(p : ℝ) / (q : ℝ)|^80 / ((Nat.factorial 80) : ℝ) * 2 ≤
    (1 : ℝ) ^ 80 / ((Nat.factorial 80) : ℝ) * 2).trans hb)
  have he := abs_le.mp (scaleError ht')
  rw [mul_div_cancel₀ _ workScale_pos.ne'] at he
  simp only [div_pow, div_div] at he
  have hs := floorSum_bounds workScale (fun i => p ^ i) (fun i => q ^ i * (i.factorial : ℤ))
    (fun i => by positivity) 80
  simp only [Int.cast_pow, Int.cast_mul, Int.cast_natCast] at hs
  change (expApprox p q : ℝ) ≤ _ ∧ _ ≤ (expApprox p q : ℝ) + _ at hs
  constructor <;> linarith only [hs.1, hs.2, he.1, he.2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem expOne_check :
    (expOneLower : ℤ) * 10 ^ 15 ≤ expApprox 1 1 - 1 ∧
    expApprox 1 1 + 81 ≤ ((expOneLower : ℤ) + 1) * 10 ^ 15 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem expNegGamma_check :
    (expNegGammaLower : ℤ) * 10 ^ 15 ≤ expApprox (-((gammaLower : ℤ) + 1)) scale - 1 ∧
    expApprox (-(gammaLower : ℤ)) scale + 81 ≤ ((expNegGammaLower : ℤ) + 1) * 10 ^ 15 := by
  decide +kernel

private theorem expOne_bounds :
    (expOneLower : ℝ) ≤ (scale : ℝ) * exp 1 ∧
    (scale : ℝ) * exp 1 ≤ (expOneLower : ℝ) + 1 := by
  have he := expApprox_bounds 1 1 (by norm_num) (by norm_num)
  norm_num only [Int.cast_one, div_one] at he
  have hl : (expOneLower : ℝ) * 10 ^ 15 ≤ (expApprox 1 1 : ℝ) - 1 := by
    exact_mod_cast expOne_check.1
  have hu : (expApprox 1 1 : ℝ) + 81 ≤ ((expOneLower : ℝ) + 1) * 10 ^ 15 := by
    exact_mod_cast expOne_check.2
  norm_num [workScale, scale] at he hl hu ⊢
  constructor <;> linarith only [he.1, he.2, hl, hu]

private theorem expNegGamma_bounds :
    (expNegGammaLower : ℝ) ≤ (scale : ℝ) * exp (-Real.eulerMascheroniConstant) ∧
    (scale : ℝ) * exp (-Real.eulerMascheroniConstant) ≤ (expNegGammaLower : ℝ) + 1 := by
  let pLo : ℤ := -((gammaLower : ℤ) + 1)
  let pHi : ℤ := -(gammaLower : ℤ)
  have hscale : (0 : ℤ) < (scale : ℤ) := by norm_num [scale]
  have hlo := (expApprox_bounds pLo scale hscale
    (by norm_num [pLo, scale, gammaLower])).1
  have hhi := (expApprox_bounds pHi scale hscale
    (by norm_num [pHi, scale, gammaLower])).2
  have hl : (expNegGammaLower : ℝ) * 10 ^ 15 ≤ (expApprox pLo scale : ℝ) - 1 := by
    exact_mod_cast expNegGamma_check.1
  have hu : (expApprox pHi scale : ℝ) + 81 ≤ ((expNegGammaLower : ℝ) + 1) * 10 ^ 15 := by
    exact_mod_cast expNegGamma_check.2
  have hLoCast : (pLo : ℝ) / ((scale : ℤ) : ℝ) = -(((gammaLower : ℝ) + 1) / scale) := by
    simp only [pLo, Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast, neg_div]
  have hHiCast : (pHi : ℝ) / ((scale : ℤ) : ℝ) = -((gammaLower : ℝ) / scale) := by
    simp only [pHi, Int.cast_neg, Int.cast_natCast, neg_div]
  rw [hLoCast] at hlo
  rw [hHiCast] at hhi
  have hle := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg gamma_bounds.2)) workScale_pos.le
  have hge := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg gamma_bounds.1)) workScale_pos.le
  have hl' := hl.trans (hlo.trans hle)
  have hu' := hge.trans (hhi.trans hu)
  norm_num [workScale, scale] at hl' hu' ⊢
  constructor <;> linarith only [hl', hu']

private noncomputable def twiceExp (n : ℕ) : ℝ :=
  2 * exp ((n : ℝ) - Real.eulerMascheroniConstant)

private theorem twiceExp_nonneg (n : ℕ) : 0 ≤ twiceExp n := by
  unfold twiceExp
  positivity

private theorem twiceExp_succ (n : ℕ) : twiceExp (n + 1) = twiceExp n * exp 1 := by
  unfold twiceExp
  rw [Nat.cast_succ, show (n : ℝ) + 1 - Real.eulerMascheroniConstant =
    ((n : ℝ) - Real.eulerMascheroniConstant) + 1 by ring, Real.exp_add, mul_assoc]

private def lowerStep (a : ℕ) : ℕ := a * expOneLower / scale
private def upperStep (b : ℕ) : ℕ := b * (expOneLower + 1) / scale + 1

/-- Multiply an interval by the enclosure of `e`, rounding its endpoints outwards. -/
private theorem step_bounds (n a b : ℕ)
    (h : (a : ℝ) ≤ (scale : ℝ) * twiceExp n ∧ (scale : ℝ) * twiceExp n ≤ (b : ℝ)) :
    (lowerStep a : ℝ) ≤ (scale : ℝ) * twiceExp (n + 1) ∧
      (scale : ℝ) * twiceExp (n + 1) ≤ (upperStep b : ℝ) := by
  have hlo : (lowerStep a : ℝ) * (scale : ℝ) ≤ (a : ℝ) * (expOneLower : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (a * expOneLower) scale
  have hhi : (b : ℝ) * ((expOneLower : ℝ) + 1) ≤ (upperStep b : ℝ) * (scale : ℝ) := by
    have hs : 0 < scale := by exact_mod_cast scale_pos
    have hnat := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self (b * (expOneLower + 1) / scale))
    exact_mod_cast hnat.le
  rw [twiceExp_succ]
  constructor
  · apply (mul_le_mul_iff_left₀ scale_pos).mp
    calc
      (lowerStep a : ℝ) * (scale : ℝ) ≤ (a : ℝ) * (expOneLower : ℝ) := hlo
      _ ≤ ((scale : ℝ) * twiceExp n) * ((scale : ℝ) * exp 1) :=
        mul_le_mul h.1 expOne_bounds.1 (by positivity)
          (mul_nonneg scale_pos.le (twiceExp_nonneg n))
      _ = _ := by ring
  · apply (mul_le_mul_iff_left₀ scale_pos).mp
    calc
      (scale : ℝ) * (twiceExp n * exp 1) * (scale : ℝ) =
          ((scale : ℝ) * twiceExp n) * ((scale : ℝ) * exp 1) := by ring
      _ ≤ (b : ℝ) * ((expOneLower : ℝ) + 1) :=
        mul_le_mul h.2 expOne_bounds.2 (by positivity) (by positivity)
      _ ≤ (upperStep b : ℝ) * (scale : ℝ) := hhi

private def lowerZero : ℕ := 2 * expNegGammaLower
private def upperZero : ℕ := 2 * (expNegGammaLower + 1)

private theorem zero_bounds :
    (lowerZero : ℝ) ≤ (scale : ℝ) * twiceExp 0 ∧
      (scale : ℝ) * twiceExp 0 ≤ (upperZero : ℝ) := by
  simp only [twiceExp, lowerZero, upperZero, Nat.cast_zero, zero_sub, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [expNegGamma_bounds.1, expNegGamma_bounds.2]

/-- The squared interval is above (m ^ 2 + 1) and below ((m + 1) ^ 2). -/
private def separates (a b : ℕ) : Bool :=
  let m := a / scale
  decide ((m ^ 2 + 1) * scale ^ 2 ≤ a ^ 2 ∧ b < (m + 1) * scale)

private theorem separates_sound (y : ℝ) (hy : 0 ≤ y) {a b : ℕ}
    (h : (a : ℝ) ≤ (scale : ℝ) * y ∧ (scale : ℝ) * y ≤ (b : ℝ))
    (ht : separates a b = true) (k : ℕ) : ⌊y ^ 2⌋₊ ≠ k ^ 2 := by
  let m := a / scale
  have ht' : (m ^ 2 + 1) * scale ^ 2 ≤ a ^ 2 ∧ b < (m + 1) * scale := of_decide_eq_true ht
  have hL : ((m : ℝ) ^ 2 + 1) * (scale : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by exact_mod_cast ht'.1
  have hU : (b : ℝ) < ((m : ℝ) + 1) * (scale : ℝ) := by exact_mod_cast ht'.2
  have hlo := hL.trans (pow_le_pow_left₀ (by positivity : 0 ≤ (a : ℝ)) h.1 2)
  rw [mul_pow, mul_comm ((scale : ℝ) ^ 2)] at hlo
  have hfloorLo : m ^ 2 + 1 ≤ ⌊y ^ 2⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact (mul_le_mul_iff_left₀ (pow_pos scale_pos 2)).mp hlo
  have hylt : y < (m : ℝ) + 1 := by
    apply (mul_lt_mul_iff_right₀ scale_pos).mp
    rw [mul_comm (scale : ℝ) ((m : ℝ) + 1)]
    exact h.2.trans_lt hU
  have hfloorHi : ⌊y ^ 2⌋₊ < (m + 1) ^ 2 := by
    apply (Nat.floor_lt (sq_nonneg y)).2
    push_cast
    exact pow_lt_pow_left₀ hylt hy (by decide)
  intro he
  rw [he] at hfloorLo hfloorHi
  by_cases hk : k ≤ m
  · have := Nat.pow_le_pow_left hk 2
    omega
  · have hk' : m + 1 ≤ k := by omega
    exact (not_lt_of_ge (Nat.pow_le_pow_left hk' 2)) hfloorHi

private def checkRange (a b : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 => separates a b && checkRange (lowerStep a) (upperStep b) count

private theorem checkRange_sound (count n a b : ℕ) (hc : checkRange a b count = true)
    (h : (a : ℝ) ≤ (scale : ℝ) * twiceExp n ∧ (scale : ℝ) * twiceExp n ≤ (b : ℝ))
    (i : ℕ) (hi : i < count) (k : ℕ) : ⌊(twiceExp (n + i)) ^ 2⌋₊ ≠ k ^ 2 := by
  induction count generalizing n a b i with
  | zero => omega
  | succ count ih =>
    have hchecks : separates a b = true ∧ checkRange (lowerStep a) (upperStep b) count = true := by
      simpa [checkRange] using hc
    cases i with
    | zero =>
      simpa only [Nat.add_zero] using separates_sound _ (twiceExp_nonneg n) h hchecks.1 k
    | succ i =>
      simpa only [Nat.add_succ, Nat.succ_add] using
        ih (n + 1) (lowerStep a) (upperStep b) hchecks.2 (step_bounds n a b h)
          i (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem range_check :
    checkRange (lowerStep (lowerStep lowerZero)) (upperStep (upperStep upperZero)) 199 = true := by
  decide +kernel

/-- For levels 2 through 200 the floor of the squared exponential is between consecutive squares. -/
private theorem no_square (n : ℕ) (hn : 2 ≤ n) (hN : n ≤ 200) (k : ℕ) :
    ⌊(twiceExp n) ^ 2⌋₊ ≠ k ^ 2 := by
  have hb := step_bounds 1 _ _ (step_bounds 0 _ _ zero_bounds)
  have hc := checkRange_sound 199 2 _ _ range_check hb (n - 2) (by omega) k
  rwa [show 2 + (n - 2) = n by omega] at hc

end A339061

theorem OMA.solution : OMA.R_oeis_a339061_R1.H1 := by
  intro n hn hN k hit
  exfalso
  apply A339061.no_square n hn hN (2 * k + 1)
  rwa [show (A339061.twiceExp n) ^ 2 = 4 * exp ((n : ℝ) - eulerMascheroniConstant) ^ 2 by
    unfold A339061.twiceExp
    ring]
