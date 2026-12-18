import OMAStatements.S_mo_123571
import Mathlib

-- Problem: mo-123571
-- Credit: @apullin
-- The zeta series under study is from https://mathoverflow.net/q/123571.
-- Compare its radial values at a and 2a using a resonant integer cutoff.

open Complex Set Filter MeasureTheory
open scoped Topology BigOperators
namespace PartitionBoundary
noncomputable section

def atHeight (a t : ℝ) : ℂ := (a : ℂ) + (t : ℂ) * I

def decay (s : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-s * (Real.log x : ℂ))

def phase (t u : ℝ) : ℂ :=
  Complex.exp ((-(t * u) : ℝ) * I)

def logFactor (s : ℂ) (x : ℝ) : ℂ :=
  -Complex.log (1 - decay s x)

@[simp] theorem atHeight_re (a t : ℝ) : (atHeight a t).re = a := by
  simp [atHeight, mul_re]
@[simp] theorem atHeight_im (a t : ℝ) : (atHeight a t).im = t := by
  simp [atHeight, mul_im]

theorem decay_norm (s : ℂ) (x : ℝ) : ‖decay s x‖ = Real.exp (-s.re * Real.log x) := by
  rw [decay, Complex.norm_exp]
  congr 1
  simp [mul_re]

theorem phase_norm (t u : ℝ) : ‖phase t u‖ = 1 :=
  norm_exp_ofReal_mul_I _

theorem phase_add (t u v : ℝ) : phase t (u + v) = phase t u * phase t v := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem phase_nat_mul (t u : ℝ) (j : ℕ) : phase t ((j : ℝ) * u) = phase t u ^ j := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem decay_height (a t x : ℝ) :
    decay (atHeight a t) x = (Real.exp (-a * Real.log x) : ℂ) * phase t (Real.log x) := by
  unfold decay atHeight phase
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem decay_nat_mul (s : ℂ) (x : ℝ) (j : ℕ) : decay ((j : ℂ) * s) x = decay s x ^ j := by
  unfold decay
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem atHeight_dist (a b t u : ℝ) :
    dist (atHeight a t) (atHeight b u) = ‖atHeight (a - b) (t - u)‖ := by
  rw [dist_eq_norm]; congr 1
  unfold atHeight
  push_cast
  ring

theorem decay_norm_lt {s : ℂ} {x : ℝ} (hs : 0 < s.re) (hx : 1 < x) :
    ‖decay s x‖ < 1 := by
  rw [decay_norm, ← Real.exp_zero, Real.exp_lt_exp]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (Real.log_pos hx)

theorem decay_hasSum {s : ℂ} {x : ℝ} (hs : 0 < s.re) (hx : 1 < x) :
    HasSum (fun k : ℕ ↦ decay ((k + 1 : ℂ) * s) x / (k + 1 : ℂ)) (logFactor s x) := by
  have h := Complex.hasSum_taylorSeries_neg_log (decay_norm_lt hs hx)
  rw [← hasSum_nat_add_iff' 1] at h
  have hh (k : ℕ) : decay ((k + 1 : ℂ) * s) x = decay s x ^ (k+1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using decay_nat_mul s x (k+1)
  simp only [hh]
  simpa only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, div_zero, sub_zero,
    Nat.cast_add, Nat.cast_one, logFactor] using h

theorem norm_sub_radial_sq (q : ℝ) {v : ℂ} (hv : ‖v‖ = 1) :
    ‖1 - (q : ℂ) * v‖ ^ 2 = 1 + q ^ 2 - 2 * q * v.re := by
  have h := Complex.sq_norm v
  rw [hv, one_pow, Complex.normSq_apply] at h
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, sub_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
    mul_zero, sub_zero, add_zero]
  linear_combination -q^2 * h

theorem logFactor_diff (a t x : ℝ) (ha : 0 < a) (hx : 1 < x) :
    -(a * Real.log x) / 2 ≤ (logFactor (atHeight a t) x).re -
      (logFactor (atHeight (2*a) t) x).re := by
  let q := Real.exp (-a * Real.log x)
  let v := phase t (Real.log x)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by simpa [q, decay_norm] using decay_norm_lt (s := atHeight a t) (by simpa) hx
  have hv : ‖v‖ = 1 := phase_norm _ _
  have he : Real.exp (-(2*a) * Real.log x) = q^2 := by
    dsimp [q]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  let w (r : ℝ) := ‖1 - (r : ℂ) * v‖
  have hw (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) : 0 < w r := by
    apply norm_pos_iff.mpr
    intro h
    have := congrArg norm (sub_eq_zero.mp h)
    simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, hv] at this
    linarith
  have hw1 := hw q hq0.le hq1
  have hw2 := hw (q^2) (by positivity) (by nlinarith)
  have hcomp : q * w q ^ 2 ≤ w (q^2) ^ 2 := by
    dsimp [w]
    rw [norm_sub_radial_sq _ hv, norm_sub_radial_sq _ hv]
    have hq3 : q^3 ≤ 1 := pow_le_one₀ hq0.le hq1.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1.le) (sub_nonneg.mpr hq3)]
  have hl := Real.log_le_log (by positivity) hcomp
  rw [Real.log_mul hq0.ne' (pow_ne_zero _ hw1.ne'), Real.log_pow, Real.log_pow,
    show Real.log q = -a * Real.log x from Real.log_exp _] at hl
  simp only [logFactor, decay_height, he, neg_re, Complex.log_re]
  change _ ≤ -(Real.log (w q)) - -(Real.log (w (q^2)))
  push_cast at *
  linarith

theorem logFactor_diff_resonant (a t x : ℝ) (ha : 0 < a) (hx : 1 < x)
    (h : phase t (Real.log x) = 1) :
    (logFactor (atHeight a t) x).re - (logFactor (atHeight (2*a) t) x).re =
      Real.log (1 + Real.exp (-a * Real.log x)) := by
  let q := Real.exp (-a * Real.log x)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by simpa [q, decay_norm] using decay_norm_lt (s := atHeight a t) (by simpa) hx
  have he : Real.exp (-(2*a) * Real.log x) = q^2 := by
    dsimp [q]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [logFactor, decay_height, h, mul_one, he, neg_re, Complex.log_re]
  norm_cast
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hq1),
    abs_of_pos (show 0 < 1 - q^2 by nlinarith),
    show 1 - q^2 = (1 - q) * (1 + q) by ring,
    Real.log_mul (by linarith) (by positivity)]
  ring

open intervalIntegral
open Asymptotics
open scoped Interval

def quadWeight (x : ℝ) : ℝ := Int.fract x * (1 - Int.fract x) / 2

def dDecay (w : ℂ) (x : ℝ) : ℂ := -w * decay w x / (x : ℂ)

def ddDecay (w : ℂ) (x : ℝ) : ℂ := w * (w + 1) * decay w x / (x : ℂ)^2

def eulerIntegrand (w : ℂ) (x : ℝ) : ℂ := (quadWeight x : ℂ) * ddDecay w x

theorem quadWeight_nonneg (x : ℝ) : 0 ≤ quadWeight x := by
  unfold quadWeight
  have := Int.fract_nonneg x
  have := Int.fract_lt_one x
  positivity

theorem quadWeight_le (x : ℝ) : quadWeight x ≤ 1 := by
  unfold quadWeight
  have := Int.fract_nonneg x
  have := Int.fract_lt_one x
  nlinarith [sq_nonneg (Int.fract x)]

theorem quadWeight_measurable : Measurable quadWeight := by
  unfold quadWeight
  fun_prop

theorem hasDerivAt_decay (w : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (decay w) (dDecay w x) x := by
  have hlog := (Real.hasDerivAt_log hx.ne').ofReal_comp
  have hh := (hlog.const_mul (-w)).cexp
  convert hh using 1
  · rfl
  · simp only [dDecay, decay, ofReal_inv, div_eq_mul_inv]
    ring

theorem hasDerivAt_dDecay (w : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (dDecay w) (ddDecay w x) x := by
  have h := ((hasDerivAt_decay w hx).const_mul (-w)).div
    (Complex.ofRealCLM.hasDerivAt (x := x)) (Complex.ofReal_ne_zero.mpr hx.ne')
  have hx' := Complex.ofReal_ne_zero.mpr hx.ne'
  change HasDerivAt (dDecay w)
    ((-w * dDecay w x * (x : ℂ) - -w * decay w x * 1) / (x : ℂ)^2) x at h
  have he : ddDecay w x = (-w * dDecay w x * (x : ℂ) - -w * decay w x * 1) / (x : ℂ)^2 := by
    unfold ddDecay dDecay
    field_simp [hx'] <;> ring
  rwa [he]


theorem decay_eq_cpow (w : ℂ) {x : ℝ} (hx : 0 < x) :
    decay w x = (x : ℂ) ^ (-w) := by
  rw [decay, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, mul_comm]

theorem decay_div_sq_cpow (w : ℂ) {x : ℝ} (hx : 0 < x) :
    decay w x / (x : ℂ)^2 = (x : ℂ) ^ (-w - 2) := by
  rw [decay_eq_cpow w hx, ← Complex.cpow_natCast, Nat.cast_ofNat, ← Complex.cpow_sub _ _
    (Complex.ofReal_ne_zero.mpr hx.ne')]

theorem decay_int_Ioi {w : ℂ} (hw : 1 < w.re) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (decay w) (Ioi a) ∧
      (∫ x in Ioi a, decay w x) = (a : ℂ) * decay w a / (w - 1) := by
  have h : (-w).re < -1 := by simpa using hw
  have he (x : ℝ) (hx : x ∈ Ioi a) := decay_eq_cpow w (ha.trans hx)
  constructor
  · exact (integrableOn_Ioi_cpow_of_lt h ha).congr_fun (fun x hx => (he x hx).symm) measurableSet_Ioi
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_Ioi_cpow_of_lt h ha,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne'), Complex.cpow_one, ← decay_eq_cpow w ha]
  rw [show -w + 1 = -(w - 1) by ring, div_neg, neg_div, neg_neg, mul_comm]

theorem quadWeight_eq (n : ℕ) {x : ℝ} (hx : x ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    quadWeight x = (x - n) * ((n : ℝ) + 1 - x) / 2 := by
  rcases eq_or_lt_of_le hx.2 with he | hl
  · rw [he, ← Nat.cast_add_one]
    simp [quadWeight]
  · have hf : ⌊x⌋ = (n : ℤ) := Int.floor_eq_iff.mpr (by exact_mod_cast And.intro hx.1 hl)
    unfold quadWeight Int.fract
    rw [hf, Int.cast_natCast]
    ring

theorem cell_euler (w : ℂ) (n : ℕ) (hn : 0 < n) :
    (∫ x in (n : ℝ)..(n+1 : ℝ), eulerIntegrand w x) +
      (∫ x in (n : ℝ)..(n+1 : ℝ), decay w x) =
      (decay w (n+1) + decay w n) / 2 := by
  let Q (x : ℝ) : ℂ := (((x - n) * ((n : ℝ) + 1 - x) / 2 : ℝ) : ℂ)
  let P (x : ℝ) : ℂ := (((x - n - 1/2 : ℝ)) : ℂ)
  have hle : (n : ℝ) ≤ n+1 := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd (x : ℝ) (hx : x ∈ uIcc (n : ℝ) (n+1)) :
      HasDerivAt (fun y ↦ Q y * dDecay w y + P y * decay w y)
        (Q x * ddDecay w x + decay w x) x := by
    rw [uIcc_of_le hle] at hx
    have hxp := hn'.trans_le hx.1
    have hQ : HasDerivAt Q (-P x) x := by
      have h1 := (hasDerivAt_id x).sub_const (n : ℝ)
      have h2 := (hasDerivAt_id x).const_sub ((n : ℝ) + 1)
      convert ((h1.mul h2).div_const 2).ofReal_comp using 1
      · rfl
      · simp only [P, id_eq, ofReal_div, ofReal_sub, ofReal_add, ofReal_one, ofReal_neg,
          ofReal_mul, ofReal_ofNat]
        ring
    have hP : HasDerivAt P 1 x := by
      simpa [P] using (((hasDerivAt_id x).sub_const (n : ℝ)).sub_const (1/2)).ofReal_comp
    convert (hQ.mul (hasDerivAt_dDecay w hxp)).add
      (hP.mul (hasDerivAt_decay w hxp)) using 1 <;> first | rfl | ring
  have hc (f : ℝ → ℂ) (h : DifferentiableOn ℝ f (Ioi 0)) :
      ContinuousOn f (uIcc (n : ℝ) (n+1)) := by
    apply h.continuousOn.mono
    rw [uIcc_of_le hle]
    exact fun _ hx => hn'.trans_le hx.1
  have hdec : ContinuousOn (decay w) (uIcc (n : ℝ) (n+1)) :=
    hc _ (fun _ hx => (hasDerivAt_decay w hx).differentiableAt.differentiableWithinAt)
  have hdd : ContinuousOn (ddDecay w) (uIcc (n : ℝ) (n+1)) := by
    unfold ddDecay
    apply ((continuousOn_const.mul hdec).div (Complex.continuous_ofReal.pow 2).continuousOn)
    rw [uIcc_of_le hle]
    exact fun _ hx => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hn'.trans_le hx.1).ne')
  have hprod : ContinuousOn (fun x ↦ Q x * ddDecay w x) (uIcc (n : ℝ) (n+1)) :=
    (show Continuous Q by unfold Q; fun_prop).continuousOn.mul hdd
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hprod.add hdec).intervalIntegrable
  rw [intervalIntegral.integral_add hprod.intervalIntegrable hdec.intervalIntegrable] at h
  rw [show (∫ x in (n : ℝ)..(n+1 : ℝ), eulerIntegrand w x) =
      ∫ x in (n : ℝ)..(n+1 : ℝ), Q x * ddDecay w x by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hle]
    exact fun x hx => by rw [eulerIntegrand, quadWeight_eq n hx] ]
  convert h using 1
  unfold Q P
  push_cast
  ring

theorem ddDecay_measurable (w : ℂ) : Measurable (ddDecay w) := by
  have hl := Complex.continuous_ofReal.measurable.comp Real.measurable_log
  have hd := Complex.continuous_exp.measurable.comp (measurable_const.mul hl : Measurable (fun x => -w * (Real.log x : ℂ)))
  exact (measurable_const.mul hd).div (Complex.continuous_ofReal.measurable.pow_const 2)

theorem eulerIntegrand_measurable (w : ℂ) : Measurable (eulerIntegrand w) :=
  (Complex.continuous_ofReal.measurable.comp quadWeight_measurable).mul (ddDecay_measurable w)

theorem eulerIntegrand_integrable {w : ℂ} (hw : 0 < w.re) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (eulerIntegrand w) (Ioi a) := by
  have I := (integrableOn_Ioi_cpow_of_lt (a := -w - 2)
    (by simp; linarith) ha).const_mul (w * (w + 1))
  refine I.mono (eulerIntegrand_measurable w).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [eulerIntegrand, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (quadWeight_nonneg _)]
  have hv : ddDecay w x = w * (w+1) * (x : ℂ) ^ (-w-2) := by
    rw [ddDecay, mul_div_assoc, decay_div_sq_cpow w (ha.trans hx)]
  rw [hv]
  exact mul_le_of_le_one_left (norm_nonneg _) (quadWeight_le _)

theorem finite_euler {w : ℂ} (hw : 1 < w.re) {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) :
    (∫ x in (N : ℝ)..(M : ℝ), eulerIntegrand w x) +
      (∫ x in (N : ℝ)..(M : ℝ), decay w x) =
      (∑ n ∈ Finset.Ico N M, decay w n) + (decay w M - decay w N) / 2 := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h1 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable (decay w) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        ((decay_int_Ioi hw ha).1.mono_set Ioc_subset_Ioi_self)
    have h2 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable (eulerIntegrand w) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        ((eulerIntegrand_integrable (zero_lt_one.trans hw) ha).mono_set Ioc_subset_Ioi_self)
    have hn0 : 0 < n := hN.trans_le hn
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
    have hNnr : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hns : (n : ℝ) ≤ n + 1 := by linarith
    rw [Nat.cast_add_one, ← intervalIntegral.integral_add_adjacent_intervals (h2 hNr hNnr) (h2 hnr hns),
      ← intervalIntegral.integral_add_adjacent_intervals (h1 hNr hNnr) (h1 hnr hns)]
    rw [Finset.sum_Ico_succ_top hn]
    push_cast
    linear_combination ih + cell_euler w n hn0

open intervalIntegral
open scoped Interval

def poleKernel (q v : ℝ) : ℝ :=
  1 / ‖1 - (q : ℂ) * Complex.exp ((v : ℂ) * I)‖^2

theorem one_sub_unit_mul_norm_ge {q : ℝ} (hq : 0 ≤ q) {z : ℂ} (hz : ‖z‖ = 1) :
    1 - q ≤ ‖1 - (q : ℂ) * z‖ := by
  simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq, hz]
    using norm_sub_norm_le (1 : ℂ) ((q : ℂ) * z)

theorem poleKernel_continuous {q : ℝ} (hq : 0 ≤ q) (hql : q < 1) :
    Continuous (poleKernel q) := by
  unfold poleKernel
  apply continuous_const.div (by fun_prop)
  intro x
  exact pow_ne_zero _ ((sub_pos.mpr hql).trans_le
    (one_sub_unit_mul_norm_ge hq (norm_exp_ofReal_mul_I x))).ne'

theorem poleKernel_bound {q : ℝ} (hq : 0 ≤ q) (hql : q < 1) (v : ℝ) :
    poleKernel q v ≤ 1 / (1-q)^2 := by
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (by linarith) (one_sub_unit_mul_norm_ge hq (norm_exp_ofReal_mul_I v)) _

theorem unit_radial_norm {v : ℂ} (hv : ‖v‖ = 1) (q : ℝ) :
    ‖v - (q : ℂ)‖ = ‖1 - (q : ℂ) * v‖ := by
  have h := Complex.sq_norm v
  rw [hv, one_pow, Complex.normSq_apply] at h
  have he : ‖v - (q : ℂ)‖ ^ 2 = ‖1 - (q : ℂ) * v‖ ^ 2 := by
    rw [norm_sub_radial_sq q hv, Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    linear_combination -h
  nlinarith [norm_nonneg (v - (q : ℂ)), norm_nonneg (1 - (q : ℂ) * v)]

theorem poleKernel_periodic (q : ℝ) : Function.Periodic (poleKernel q) (2 * Real.pi) := by
  intro v
  unfold poleKernel
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem poleKernel_period_integral {q : ℝ} (hq : 0 ≤ q) (hql : q < 1) :
    (∫ v in 0..2 * Real.pi, poleKernel q v) = 2 * Real.pi / (1-q^2) := by
  have hb : (q : ℂ) ∈ Metric.ball 0 1 := by
    simpa [Metric.mem_ball, norm_real, Real.norm_eq_abs, abs_of_nonneg hq] using hql
  have hc : DiffContOnCl ℂ (fun _ : ℂ ↦ (1 : ℂ)) (Metric.ball 0 1) :=
    (differentiableOn_const (1 : ℂ) : DifferentiableOn ℂ (fun _ : ℂ ↦ (1 : ℂ)) _).diffContOnCl
  have hh := hc.circleAverage_poissonKernel_smul hb
  rw [Real.circleAverage_def] at hh
  change (2*Real.pi)⁻¹ • (∫ v in 0..2*Real.pi,
    poissonKernel 0 (q : ℂ) (circleMap 0 1 v) • (1 : ℂ)) = 1 at hh
  have he (v : ℝ) : poissonKernel 0 (q : ℂ) (circleMap 0 1 v) • (1 : ℂ) =
      (((1-q^2) * poleKernel q v : ℝ) : ℂ) := by
    simp only [Complex.real_smul, mul_one, Complex.ofReal_inj, poissonKernel_def, sub_zero,
      norm_circleMap_zero, abs_one, one_pow, norm_real, Real.norm_eq_abs, sq_abs]
    rw [unit_radial_norm (by simp : ‖circleMap 0 1 v‖ = 1)]
    simp [circleMap_zero, poleKernel, div_eq_mul_inv]
  rw [intervalIntegral.integral_congr (fun v _ => he v)] at hh
  have hi : IntervalIntegrable (fun v : ℝ ↦ (((1-q^2) * poleKernel q v : ℝ) : ℂ))
      volume 0 (2*Real.pi) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul (poleKernel_continuous hq hql))).intervalIntegrable _ _
  have hhr := congrArg Complex.re hh
  rw [Complex.smul_re] at hhr
  change (2 * Real.pi)⁻¹ • Complex.reCLM (∫ v in 0..2*Real.pi, _) = _ at hhr
  rw [← Complex.reCLM.intervalIntegral_comp_comm hi] at hhr
  simp only [Complex.reCLM_apply, Complex.ofReal_re, Complex.one_re, intervalIntegral.integral_const_mul, smul_eq_mul] at hhr
  have hp := Real.two_pi_pos.ne'
  have hq2 : 0 < 1-q^2 := by nlinarith
  apply (eq_div_iff hq2.ne').mpr
  apply (inv_mul_eq_iff_eq_mul₀ hp).mp at hhr
  linarith

theorem poleKernel_period_integral_scaled {q a : ℝ} (hq : 0 ≤ q) (hql : q < 1)
    (ha : a ≠ 0) (L : ℝ) :
    (∫ u in L..L+2*Real.pi/|a|, poleKernel q (a*u)) =
      (2*Real.pi/|a|) / (1-q^2) := by
  have hp := poleKernel_periodic q
  have hsub := intervalIntegral.mul_integral_comp_mul_left (a := L) (b := L+2*Real.pi/|a|)
    (c := a) (f := poleKernel q)
  rcases lt_or_gt_of_ne ha with han | hap
  · have h0 : a * (L + 2*Real.pi/|a|) = a*L + -(2*Real.pi) := by
      rw [abs_of_neg han]
      field_simp <;> ring
    rw [h0, hp.neg.intervalIntegral_add_eq (a*L) (2*Real.pi), add_neg_cancel,
      intervalIntegral.integral_symm 0 (2*Real.pi), poleKernel_period_integral hq hql] at hsub
    rw [abs_of_neg han] at hsub ⊢
    apply (mul_left_cancel₀ ha)
    rw [hsub]
    field_simp
  · have h0 : a * (L + 2*Real.pi/|a|) = a*L + 2*Real.pi := by
      rw [abs_of_pos hap]
      field_simp
    rw [h0, hp.intervalIntegral_add_eq (a*L) 0, zero_add, poleKernel_period_integral hq hql] at hsub
    rw [abs_of_pos hap] at hsub ⊢
    apply (mul_left_cancel₀ ha)
    rw [hsub]
    field_simp

theorem integral_Ioi_translate (f : ℝ → ℝ) (L T : ℝ) :
    (∫ u in Ioi (L+T), f u) = ∫ u in Ioi L, f (u+T) := by
  have he : (fun u : ℝ ↦ u+T) '' Ioi L = Ioi (L+T) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      apply mem_Ioi.mpr
      dsimp
      linarith [mem_Ioi.mp hu]
    · intro hy
      exact ⟨y-T, mem_Ioi.mpr (lt_sub_iff_add_lt.mpr (mem_Ioi.mp hy)), sub_add_cancel _ _⟩
  rw [← he]
  convert integral_image_eq_integral_abs_deriv_smul (s := Ioi L)
    (f := fun u : ℝ ↦ u+T) (f' := fun _ ↦ (1:ℝ)) measurableSet_Ioi
    (fun x _ => ((hasDerivAt_id x).add_const T).hasDerivWithinAt)
    (fun x _ y _ h => add_right_cancel h) f using 1
  simp

theorem poleKernel_tail_integrable {q : ℝ} (hq : 0 ≤ q) (hql : q < 1)
    (a L : ℝ) : IntegrableOn (fun u ↦ Real.exp (-u) * poleKernel q (a*u)) (Ioi L) := by
  apply ((integrableOn_exp_neg_Ioi L).mul_const (1/(1-q)^2)).mono'
    ((Real.continuous_exp.comp continuous_neg).mul
      ((poleKernel_continuous hq hql).comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  exact ae_of_all _ (fun u => by
    have hnon : 0 ≤ Real.exp (-u) * poleKernel q (a*u) := by
      unfold poleKernel
      exact mul_nonneg (Real.exp_pos _).le (div_nonneg zero_le_one (sq_nonneg _))
    change ‖Real.exp (-u) * poleKernel q (a*u)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg hnon]
    exact mul_le_mul_of_nonneg_left (poleKernel_bound hq hql _) (Real.exp_pos _).le)

theorem poleKernel_tail_bound {q a : ℝ} (hq : 0 ≤ q) (hql : q < 1)
    (ha : a ≠ 0) (L : ℝ) :
    (∫ u in Ioi L, Real.exp (-u) * poleKernel q (a*u)) ≤
      Real.exp (-L) * (2*Real.pi/|a|) / ((1 - Real.exp (-(2*Real.pi/|a|))) * (1-q^2)) := by
  let T := 2*Real.pi/|a|
  let f := fun u : ℝ ↦ Real.exp (-u) * poleKernel q (a*u)
  have hT : 0 < T := div_pos Real.two_pi_pos (abs_pos.mpr ha)
  have hp : Function.Periodic (fun u ↦ poleKernel q (a*u)) T := by
    have hp := poleKernel_periodic q
    rcases lt_or_gt_of_ne ha with hn | hp'
    · have h : T = a⁻¹ * -(2*Real.pi) := by
        dsimp [T]
        rw [abs_of_neg hn]
        ring
      rw [h]
      exact hp.neg.const_mul a
    · have h : T = a⁻¹ * (2*Real.pi) := by
        dsimp [T]
        rw [abs_of_pos hp']
        ring
      rw [h]
      exact hp.const_mul a
  have hi : ∀ u, IntegrableOn f (Ioi u) := poleKernel_tail_integrable hq hql a
  have hshift : (∫ u in Ioi (L+T), f u) = Real.exp (-T) * ∫ u in Ioi L, f u := by
    rw [integral_Ioi_translate, ← MeasureTheory.integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    change Real.exp (-(u+T)) * poleKernel q (a*(u+T)) =
      Real.exp (-T) * (Real.exp (-u) * poleKernel q (a*u))
    rw [show poleKernel q (a*(u+T)) = poleKernel q (a*u) from hp u, neg_add, Real.exp_add]
    ring
  have he := integral_interval_add_Ioi (hi L) (hi (L+T))
  rw [hshift] at he
  have hc : Continuous (fun u ↦ poleKernel q (a*u)) :=
    (poleKernel_continuous hq hql).comp (continuous_const.mul continuous_id)
  have hm : (∫ u in L..L+T, f u) ≤ Real.exp (-L) * (T / (1-q^2)) := by
    rw [← poleKernel_period_integral_scaled hq hql ha L, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith)
      ((Real.continuous_exp.comp continuous_neg).mul hc |>.intervalIntegrable _ _)
      ((continuous_const.mul hc).intervalIntegrable _ _)
    intro u hu
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hu.1))
      (by unfold poleKernel; exact div_nonneg zero_le_one (sq_nonneg _))
  have hpos : 0 < 1 - Real.exp (-T) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT))
  change (∫ u in Ioi L, f u) ≤ Real.exp (-L) * T / ((1-Real.exp (-T)) * (1-q^2))
  rw [mul_comm (1-Real.exp (-T)) (1-q^2), ← div_div, mul_div_assoc]
  apply (le_div_iff₀ hpos).mpr
  nlinarith

def tailIntegrand (s : ℂ) (x : ℝ) : ℂ :=
  (quadWeight x : ℂ) / (x : ℂ)^2 *
    (s^2 * decay s x / (1-decay s x)^2 + s * decay s x / (1-decay s x))

def tailIntegral (N : ℝ) (s : ℂ) : ℂ :=
  ∫ x in Ioi N, tailIntegrand s x

def eulerTerm (s : ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  eulerIntegrand ((k+1 : ℂ)*s) x / (k+1 : ℂ)

theorem decay_nat_succ_mul (s : ℂ) (x : ℝ) (k : ℕ) :
    decay ((k+1 : ℂ)*s) x = decay s x ^ (k+1) := by
  simpa using decay_nat_mul s x (k+1)

theorem eulerTerm_eq (s : ℂ) (k : ℕ) (x : ℝ) :
    eulerTerm s k x =
      (quadWeight x : ℂ) / (x : ℂ)^2 *
        (s^2 * ((k+1 : ℂ) * decay s x^(k+1)) + s * decay s x^(k+1)) := by
  have hk : (k+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [eulerTerm, eulerIntegrand, ddDecay, decay_nat_succ_mul]
  field_simp [hk] <;> ring

theorem eulerTerm_hasSum {s : ℂ} {x : ℝ} (hs : 0 < s.re) (hx : 1 < x) :
    HasSum (fun k : ℕ => eulerTerm s k x) (tailIntegrand s x) := by
  let z := decay s x
  have hz : ‖z‖ < 1 := decay_norm_lt hs hx
  have h1 : HasSum (fun k : ℕ => z^(k+1)) (z/(1-z)) := by
    simpa only [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hz).mul_left z
  have h2 : HasSum (fun k : ℕ => (k+1 : ℂ) * z^(k+1)) (z/(1-z)^2) := by
    have hh : HasSum (fun n : ℕ => (n : ℂ) * z^n) (z/(1-z)^2) :=
      hasSum_coe_mul_geometric_of_norm_lt_one hz
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ => (n : ℂ) * z^n) 1).mpr hh
    simpa only [Nat.cast_add, Nat.cast_one, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
      zero_mul, sub_zero] using h
  simp only [eulerTerm_eq, tailIntegrand]
  simpa only [mul_div_assoc, z] using ((h2.mul_left (s^2)).add (h1.mul_left s)).mul_left
    ((quadWeight x : ℂ)/(x : ℂ)^2)

theorem inv_sq_integrable {N : ℝ} (hN : 0 < N) :
    IntegrableOn (fun x : ℝ => 1/x^2) (Ioi N) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hN).congr_fun ?_ measurableSet_Ioi
  intro x hx
  change x ^ (-(2:ℝ)) = 1/x^2
  rw [Real.rpow_neg (hN.trans hx).le, Real.rpow_two, one_div]

theorem norm_decay_le_at_cut {s : ℂ} (hs : 0 < s.re) {N x : ℝ} (hx : N ≤ x) (hN : 0 < N) :
    ‖decay s x‖ ≤ ‖decay s N‖ := by
  rw [decay_norm, decay_norm]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.log_le_log hN hx) (by linarith))

theorem norm_eulerTerm_le {s : ℂ} {N x : ℝ} (hs : 0 < s.re) (hN : 0 < N) (hx : N ≤ x)
    (k : ℕ) :
    ‖eulerTerm s k x‖ ≤ (‖s‖^2 * (k+1 : ℝ) + ‖s‖) * ‖decay s N‖^(k+1) * (1/x^2) := by
  have hx0 := hN.trans_le hx
  rw [eulerTerm_eq, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (quadWeight_nonneg _), Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  have hh : ‖s ^ 2 * ((k + 1 : ℂ) * decay s x ^ (k+1)) + s * decay s x ^ (k+1)‖ ≤
      (‖s‖^2 * (k+1 : ℝ) + ‖s‖) * ‖decay s N‖^(k+1) := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_pow]
    have hkn : ‖(k+1 : ℂ)‖ = (k+1 : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (k+1)
    rw [hkn]
    have hz := pow_le_pow_left₀ (norm_nonneg _) (norm_decay_le_at_cut hs hx hN) (k+1)
    calc
      _ ≤ ‖s‖^2 * ((k+1 : ℝ) * ‖decay s N‖^(k+1)) + ‖s‖ * ‖decay s N‖^(k+1) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ (1/x^2) * ((‖s‖^2 * (k+1 : ℝ) + ‖s‖) * ‖decay s N‖^(k+1)) := by
      exact mul_le_mul (div_le_div_of_nonneg_right (quadWeight_le _) (sq_nonneg _))
        hh (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem eulerTerm_integrable {s : ℂ} {N : ℝ} (hs : 0 < s.re) (hN : 0 < N) (k : ℕ) :
    IntegrableOn (eulerTerm s k) (Ioi N) := by
  unfold eulerTerm
  apply Integrable.div_const
  apply eulerIntegrand_integrable _ hN
  have h : 0 < (k + 1 : ℝ) := by positivity
  simpa [mul_re, add_mul] using mul_pos h hs

theorem summable_eulerTerm_normIntegral {s : ℂ} {N : ℝ} (hs : 0 < s.re) (hN : 1 < N) :
    Summable (fun k : ℕ => ∫ x in Ioi N, ‖eulerTerm s k x‖) := by
  let q := ‖decay s N‖
  have hq : ‖q‖ < 1 := by
    simpa [q, Real.norm_eq_abs] using decay_norm_lt hs hN
  have h1 := (hasSum_geometric_of_norm_lt_one hq).summable
  have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one hq).summable
  have hsum : Summable (fun k : ℕ => (‖s‖^2 * (k+1 : ℝ) + ‖s‖) * q^(k+1)) := by
    have h0 : Summable (fun k : ℕ => (‖s‖^2 * (k : ℝ) + ‖s‖) * q^k) := by
      simpa only [mul_add, add_mul, mul_assoc] using (h2.mul_left (‖s‖^2)).add (h1.mul_left ‖s‖)
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun k : ℕ => (‖s‖^2*(k : ℝ)+‖s‖)*q^k) 1).mpr h0
  have hN' := zero_lt_one.trans hN
  apply (hsum.mul_right (∫ x in Ioi N, (1/x^2 : ℝ))).of_nonneg_of_le
  · intro k
    exact integral_nonneg (fun _ => norm_nonneg _)
  · intro k
    rw [← MeasureTheory.integral_const_mul]
    apply integral_mono_ae (eulerTerm_integrable hs hN' k).norm
      ((inv_sq_integrable hN').const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_eulerTerm_le hs hN' (mem_Ioi.mp hx).le k

theorem eulerTerm_sum_integral {s : ℂ} {N : ℝ} (hs : 0 < s.re) (hN : 1 < N) :
    Summable (fun k : ℕ => ∫ x in Ioi N, eulerTerm s k x) ∧
      (∑' k : ℕ, ∫ x in Ioi N, eulerTerm s k x) = tailIntegral N s := by
  have hsum := summable_eulerTerm_normIntegral hs hN
  constructor
  · exact hsum.of_norm_bounded (fun _ => norm_integral_le_integral_norm _)
  rw [integral_tsum_of_summable_integral_norm
    (eulerTerm_integrable hs (zero_lt_one.trans hN)) hsum]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  exact (eulerTerm_hasSum hs (hN.trans hx)).tsum_eq

theorem denominator_freeze {r q : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ 1)
    {v : ℂ} (hv : ‖v‖ = 1) : ‖1-(q : ℂ)*v‖ ≤ 2*‖1-(r : ℂ)*v‖ := by
  calc
    ‖1-(q : ℂ)*v‖ = ‖(1-(r : ℂ)*v) - ((q-r : ℝ) : ℂ)*v‖ := by push_cast; ring_nf
    _ ≤ ‖1-(r : ℂ)*v‖ + ‖((q-r : ℝ) : ℂ)*v‖ := norm_sub_le _ _
    _ = ‖1-(r : ℂ)*v‖ + (q-r) := by
      rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hrq)]
    _ ≤ 2*‖1-(r : ℂ)*v‖ := by linarith [one_sub_unit_mul_norm_ge hr hv]

def majorant (q t x : ℝ) : ℝ := (1/x^2) * poleKernel q (-t*Real.log x)

theorem majorant_integral {q : ℝ} (hq : 0 ≤ q) (hql : q < 1) (t : ℝ) {N : ℝ}
    (hN : 0 < N) :
    IntegrableOn (majorant q t) (Ioi N) ∧
      (∫ x in Ioi N, majorant q t x) = ∫ u in Ioi (Real.log N), Real.exp (-u) * poleKernel q (-t*u) := by
  have hfun : (fun u ↦ Real.exp u • majorant q t (Real.exp u)) =
      (fun u ↦ Real.exp (-u) * poleKernel q (-t*u)) := by
    funext u
    unfold majorant
    rw [Real.log_exp, Real.exp_neg, smul_eq_mul]
    field_simp [Real.exp_ne_zero] <;> ring
  constructor
  · rw [← Real.exp_log hN, ← integrableOn_comp_exp_Ioi, hfun]
    exact poleKernel_tail_integrable hq hql (-t) (Real.log N)
  have h := integral_comp_exp_Ioi (majorant q t) (Real.log N)
  rw [Real.exp_log hN, hfun] at h
  exact h.symm

theorem tailIntegrand_measurable (s : ℂ) : Measurable (tailIntegrand s) := by
  have hl := Complex.continuous_ofReal.measurable.comp Real.measurable_log
  have hd : Measurable (decay s) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul hl)
  have hv := (measurable_const : Measurable (fun _ : ℝ => (1 : ℂ))).sub hd
  exact ((Complex.continuous_ofReal.measurable.comp quadWeight_measurable).div
    (Complex.continuous_ofReal.measurable.pow_const 2)).mul
    (((measurable_const.mul hd).div (hv.pow_const 2)).add ((measurable_const.mul hd).div hv))

theorem tailIntegrand_norm_le {a t N x : ℝ} (ha : 0 < a) (hN : 1 < N) (hx : N ≤ x) :
    ‖tailIntegrand (atHeight a t) x‖ ≤
      (4*(‖atHeight a t‖^2+2*‖atHeight a t‖))*majorant (Real.exp (-a*Real.log N)) t x := by
  let s := atHeight a t
  let z := decay s x
  let q := Real.exp (-a*Real.log N)
  let b := ‖1-z‖
  let c := ‖1-(q : ℂ)*phase t (Real.log x)‖
  have hs : 0 < s.re := by simpa [s]
  have hq : q < 1 := by simpa [q, decay_norm, s] using decay_norm_lt hs hN
  have hz : ‖z‖ < 1 := decay_norm_lt hs (hN.trans_le hx)
  have hx0 : 0 < x := (zero_lt_one.trans hN).trans_le hx
  have hb : 0 < b := norm_pos_iff.mpr (fun h => (ne_of_lt hz) (by simp [← sub_eq_zero.mp h]))
  have hb2 : b ≤ 2 := (norm_sub_le _ _).trans (by simp; linarith)
  have hl : c ≤ 2*b := by
    have hqz := norm_decay_le_at_cut hs hx (zero_lt_one.trans hN)
    rw [decay_norm, decay_norm, atHeight_re] at hqz
    simpa only [b, z, s, decay_height, c] using denominator_freeze (Real.exp_pos _).le
      hqz hq.le (phase_norm t (Real.log x))
  have hc : 0 < c := (sub_pos.mpr hq).trans_le (one_sub_unit_mul_norm_ge (Real.exp_pos _).le (phase_norm _ _))
  have hd : ‖s^2 * z/(1-z)^2 + s*z/(1-z)‖ ≤ (‖s‖^2+2*‖s‖)/b^2 := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_div, norm_mul, norm_pow]
    change ‖s‖^2 * ‖z‖/b^2 + ‖s‖ * ‖z‖/b ≤ (‖s‖^2+2*‖s‖)/b^2
    rw [← sub_nonneg]
    field_simp [hb.ne']
    have h1 := mul_le_mul_of_nonneg_left hz.le (sq_nonneg ‖s‖)
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul hz.le hb2 hb.le zero_le_one : ‖z‖ * b ≤ 1*2) (norm_nonneg s)
    nlinarith
  have hu : (‖s‖^2+2*‖s‖)/b^2 ≤ 4*(‖s‖^2+2*‖s‖)/c^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hsq := pow_le_pow_left₀ hc.le hl 2
    nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ ‖s‖^2+2*‖s‖ by positivity)]
  change ‖(quadWeight x : ℂ) / (x : ℂ)^2 * (s^2*z/(1-z)^2 + s*z/(1-z))‖ ≤ _
  rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (quadWeight_nonneg _), Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  calc
    _ ≤ (1/x^2) * (4*(‖s‖^2+2*‖s‖)/c^2) := by
      exact mul_le_mul (div_le_div_of_nonneg_right (quadWeight_le _) (sq_nonneg _))
        (hd.trans hu) (norm_nonneg _) (by positivity)
    _ = _ := by
      change _ = (4*(‖s‖^2+2*‖s‖))*majorant q t x
      unfold majorant poleKernel c phase
      rw [show -(t*Real.log x) = -t*Real.log x by ring]
      ring

theorem tail_bound {a t N : ℝ} (ha : 0 < a) (ht : t ≠ 0) (hN : 1 < N) :
    ‖tailIntegral N (atHeight a t)‖ ≤
      4*(‖atHeight a t‖^2+2*‖atHeight a t‖) *
        ((1/N)*(2*Real.pi/|t|) / ((1-Real.exp (-(2*Real.pi/|t|))) *
          (1-(Real.exp (-a*Real.log N))^2))) := by
  let s := atHeight a t
  let q := Real.exp (-a*Real.log N)
  let C := 4*(‖s‖^2+2*‖s‖)
  have hq : q < 1 := by
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (Real.log_pos hN)
  have hN' := zero_lt_one.trans hN
  have hi := majorant_integral (Real.exp_pos _).le hq t hN'
  have hIC := hi.1.const_mul C
  have hav : ∀ᵐ x ∂volume.restrict (Ioi N), ‖tailIntegrand s x‖ ≤ C * majorant q t x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact tailIntegrand_norm_le ha hN (mem_Ioi.mp hx).le
  have htail := hIC.mono' (tailIntegrand_measurable s).aestronglyMeasurable hav
  calc
    _ ≤ ∫ x in Ioi N, ‖tailIntegrand s x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioi N, C * majorant q t x := integral_mono_ae htail.norm hIC hav
    _ = C * (∫ x in Ioi N, majorant q t x) := MeasureTheory.integral_const_mul _ _
    _ ≤ _ := by
      rw [hi.2]
      apply mul_le_mul_of_nonneg_left _ (by dsimp [C]; positivity)
      simpa only [abs_neg, Real.exp_neg, Real.exp_log hN', one_div] using
        poleKernel_tail_bound (Real.exp_pos _).le hq (neg_ne_zero.mpr ht) (Real.log N)

def zetaPrefix (N : ℕ) (w : ℂ) : ℂ :=
  ∑ n ∈ Finset.Ico 1 N, decay w (n : ℝ)

def zetaBulk (N : ℝ) (w : ℂ) : ℂ :=
  (N : ℂ) * decay w N / (w-1)

def zetaEuler (N : ℕ) (w : ℂ) : ℂ :=
  zetaPrefix N w + decay w N / 2 + zetaBulk N w +
    ∫ x in Ioi (N : ℝ), eulerIntegrand w x

theorem tendsto_decay_zero {w : ℂ} (hw : 0 < w.re) : Tendsto (decay w) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [decay_norm]
  apply Real.tendsto_exp_atBot.comp
  exact Real.tendsto_log_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hw)

theorem zetaPrefix_tendsto {w : ℂ} (hw : 1 < w.re) :
    Tendsto (fun N : ℕ => zetaPrefix N w) atTop (𝓝 (riemannZeta w)) := by
  have hs : HasSum (fun n : ℕ => 1 / (n : ℂ)^w) (riemannZeta w) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hw]
    exact (Complex.summable_one_div_nat_cpow.mpr hw).hasSum
  apply hs.tendsto_sum_nat.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  unfold zetaPrefix
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (a := 0) (b := N) (by omega : 0 < N)]
  simp only [Nat.cast_zero, Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hw), div_zero, zero_add]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (show 0 < n from Nat.zero_lt_of_lt (Finset.mem_Ico.mp hn).1)
  rw [decay_eq_cpow w hn0, Complex.cpow_neg, one_div]
  norm_cast

theorem zetaEuler_re_gt_one (N : ℕ) (hN : 0 < N) {w : ℂ} (hw : 1 < w.re) :
    riemannZeta w = zetaEuler N w := by
  have hw0 : 0 < w.re := lt_trans zero_lt_one hw
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hcast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have e := intervalIntegral_tendsto_integral_Ioi (N : ℝ) (eulerIntegrand_integrable hw0 hNr) hcast
  have d := intervalIntegral_tendsto_integral_Ioi (N : ℝ) (decay_int_Ioi hw hNr).1 hcast
  have p := zetaPrefix_tendsto hw
  have dp := (tendsto_decay_zero hw0).comp hcast
  have ev : ∀ᶠ m : ℕ in atTop, zetaPrefix m w =
    zetaPrefix N w + (∫ x in (N : ℝ)..(m : ℝ), eulerIntegrand w x) +
      (∫ x in (N : ℝ)..(m : ℝ), decay w x) - (decay w m - decay w N) / 2 := by
    filter_upwards [eventually_ge_atTop N] with m hm
    have hh := finite_euler hw hN hm
    have hsum : (∑ n ∈ Finset.Ico N m, decay w (n : ℝ)) + zetaPrefix N w = zetaPrefix m w := by
      unfold zetaPrefix
      rw [Finset.sum_Ico_eq_sub _ hm, Finset.sum_Ico_eq_sub _ (show 1 ≤ m by omega),
        Finset.sum_Ico_eq_sub _ (show 1 ≤ N by omega)]
      ring
    linear_combination -hsum - hh
  have hv := ((tendsto_const_nhds (x := zetaPrefix N w)).add e |>.add d).sub
    ((dp.sub (tendsto_const_nhds (x := decay w (N : ℝ)))).div_const (2 : ℂ))
  have hh := tendsto_nhds_unique p (hv.congr' (ev.mono fun _ h => h.symm))
  rw [hh, zetaEuler, zetaBulk, (decay_int_Ioi hw hNr).2]
  ring

def cutWeight (N : ℝ) : ℝ → ℂ :=
  (Ioi N).indicator (fun x ↦ (quadWeight x : ℂ))

theorem cutWeight_measurable (N : ℝ) : Measurable (cutWeight N) :=
  (Complex.continuous_ofReal.measurable.comp quadWeight_measurable).indicator measurableSet_Ioi

theorem cutWeight_norm_le (N x : ℝ) : ‖cutWeight N x‖ ≤ 1 := by
  unfold cutWeight
  by_cases h : x ∈ Ioi N
  · rw [Set.indicator_of_mem h, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (quadWeight_nonneg _)]
    exact quadWeight_le _
  · rw [Set.indicator_of_notMem h, norm_zero]
    norm_num

theorem euler_mellin {N : ℝ} (hN : 0 < N) (w : ℂ) :
    (∫ x in Ioi N, eulerIntegrand w x) =
      (w * (w+1)) * mellin (cutWeight N) (-w-1) := by
  rw [mellin]
  simp only [cutWeight, smul_eq_mul]
  simp_rw [← Set.indicator_mul_right (Ioi N) (fun t : ℝ => (t : ℂ) ^ (-w-1-1))
    (fun t : ℝ => (quadWeight t : ℂ))]
  rw [MeasureTheory.integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Ioi_subset_Ioi hN.le), ← MeasureTheory.integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change eulerIntegrand w x = w * (w + 1) * ((x : ℂ) ^ (-w-1-1) * (quadWeight x : ℂ))
  have h1 : -w - 1 - 1 = -w-2 := by ring
  rw [h1, ← decay_div_sq_cpow w (hN.trans hx)]
  simp only [eulerIntegrand, ddDecay]
  ring

theorem euler_mellin_diff {N : ℝ} (hN : 0 < N) {z : ℂ} (hz : z.re < 0) :
    DifferentiableAt ℂ (mellin (cutWeight N)) z := by
  apply mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := z.re-1)
  · apply ((locallyIntegrable_const (μ := volume) (1 : ℝ)).locallyIntegrableOn (Ioi (0 : ℝ))).mono
      (cutWeight_measurable N).aestronglyMeasurable
    exact ae_of_all _ (fun x => by simpa using cutWeight_norm_le N x)
  · refine Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall (fun x => ?_)⟩
    simpa using cutWeight_norm_le N x
  · exact hz
  · refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [(eventually_lt_nhds hN).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with x hx
    simp [cutWeight, not_lt_of_ge hx.le]
  · linarith

theorem zetaEuler_diff (N : ℕ) (hN : 0 < N) {w : ℂ} (hw : 0 < w.re) (hw1 : w ≠ 1) :
    DifferentiableAt ℂ (zetaEuler N) w := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hd (x : ℝ) : Differentiable ℂ (fun w ↦ decay w x) := by
    unfold decay
    fun_prop
  have T : DifferentiableAt ℂ (mellin (cutWeight (N : ℝ))) (-w-1) :=
    euler_mellin_diff hNr (by simp; linarith)
  have E : zetaEuler N = fun z => zetaPrefix N z + decay z (N : ℝ) / 2 +
      zetaBulk (N : ℝ) z + z * (z+1) * mellin (cutWeight (N : ℝ)) (-z-1) := by
    funext z
    unfold zetaEuler
    rw [euler_mellin hNr]
  rw [E]
  apply DifferentiableAt.add
  · unfold zetaPrefix zetaBulk
    fun_prop (disch := exact sub_ne_zero.mpr hw1)
  · have hcomp : DifferentiableAt ℂ (fun z ↦ mellin (cutWeight (N : ℝ)) (-z-1)) w :=
      DifferentiableAt.comp (g := mellin (cutWeight (N : ℝ))) (f := fun z : ℂ ↦ -z-1) w T (by fun_prop)
    exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ w * (w+1)) w).mul hcomp

theorem zeta_euler (N : ℕ) (hN : 0 < N) {w : ℂ} (hr : 0 < w.re) (hi : w.im ≠ 0) :
    riemannZeta w = zetaEuler N w := by
  let D := {z : ℂ | 0 < z.re ∧ 0 < w.im * z.im}
  have hd : IsOpen D :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))
  have hc : Convex ℝ D := (convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap |>.inter
    ((convex_Ioi (0 : ℝ)).linear_preimage (w.im • Complex.imCLM).toLinearMap)
  have hn (z : ℂ) (hz : z ∈ D) : z ≠ 1 := by
    have h := hz.2
    intro e
    simpa [e] using h
  have ha : AnalyticOnNhd ℂ riemannZeta D :=
    analyticOn_riemannZeta.mono (fun z hz => by simpa using hn z hz)
  have hb : AnalyticOnNhd ℂ (zetaEuler N) D := DifferentiableOn.analyticOnNhd
    (fun z hz => (zetaEuler_diff N hN hz.1 (hn z hz)).differentiableWithinAt) hd
  have he : 1 < (w+2).re := by simp; linarith
  have hsq : 0 < w.im * w.im := mul_self_pos.mpr hi
  have hwD : w ∈ D := ⟨hr, hsq⟩
  have hw2 : w + 2 ∈ D := ⟨zero_lt_one.trans he, by simpa using hsq⟩
  apply ha.eqOn_of_preconnected_of_eventuallyEq hb hc.isPreconnected hw2 _ hwD
  filter_upwards [(Complex.continuous_re.continuousAt (x := w+2)).eventually (Ioi_mem_nhds he)] with z hz
  exact zetaEuler_re_gt_one N hN hz

def bulkDen (s : ℂ) (k : ℕ) : ℂ := (k+1 : ℂ) * s - 1

def bulkTerm (N : ℝ) (s : ℂ) (k : ℕ) : ℂ :=
  zetaBulk N ((k+1 : ℂ) * s) / (k+1 : ℂ)

def bulkSeries (N : ℝ) (s : ℂ) : ℂ := ∑' k : ℕ, bulkTerm N s k

theorem bulkDen_im (s : ℂ) (k : ℕ) : (bulkDen s k).im = (k+1 : ℝ)*s.im := by
  simp [bulkDen, mul_im, add_mul]

theorem bulkDen_re (s : ℂ) (k : ℕ) : (bulkDen s k).re = (k+1 : ℝ)*s.re - 1 := by
  simp [bulkDen, mul_re, add_mul]

theorem bulkDen_ne {s : ℂ} (hs : s.im ≠ 0) (k : ℕ) : bulkDen s k ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  rw [bulkDen_im, Complex.zero_im] at he
  rcases mul_eq_zero.mp he with hk | h
  · exact (ne_of_gt (show 0 < (k+1 : ℝ) by positivity)) hk
  · exact hs h

theorem bulkDen_norm_ge (s : ℂ) (k : ℕ) :
    (k+1 : ℝ)*|s.im| ≤ ‖bulkDen s k‖ := by
  have h := Complex.abs_im_le_norm (bulkDen s k)
  simpa only [bulkDen_im, abs_mul, abs_of_pos (show (0:ℝ) < k+1 by positivity)] using h

theorem summable_bulkTerm {N : ℝ} {s : ℂ} (hN : 1 < N) (hs : 0 < s.re) (ht : s.im ≠ 0) :
    Summable (bulkTerm N s) := by
  let q := ‖decay s N‖
  have hq : ‖q‖ < 1 := by simpa [q, Real.norm_eq_abs] using decay_norm_lt hs hN
  have hf : Summable (fun k : ℕ => q^(k+1)) :=
    (summable_nat_add_iff (f := fun k : ℕ => q^k) 1).mpr (summable_geometric_of_norm_lt_one hq)
  apply (hf.mul_left (N/|s.im|)).of_norm_bounded
  intro k
  have hk : ‖(k+1 : ℂ)‖ = (k+1 : ℝ) := by simpa using Complex.norm_natCast (k+1)
  have hk1 : 1 ≤ (k+1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht' := abs_pos.mpr ht
  have hD := bulkDen_norm_ge s k
  unfold bulkTerm zetaBulk
  change ‖(N : ℂ) * decay ((k+1 : ℂ)*s) N / bulkDen s k / (k+1 : ℂ)‖ ≤ _
  rw [norm_div, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans hN), decay_nat_succ_mul, norm_pow, hk]
  calc
    _ ≤ N*q^(k+1)/‖bulkDen s k‖ := div_le_self (by positivity) hk1
    _ ≤ N*q^(k+1)/|s.im| := by
      apply div_le_div_of_nonneg_left (by positivity) ht'
      calc
        _ = 1*|s.im| := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hk1 ht'.le).trans hD
    _ = _ := by ring

theorem exp_neg_sub_le (u : ℝ) : 1-Real.exp (-u) ≤ u := by
  linarith [Real.add_one_le_exp (-u)]

theorem exp_neg_mul_add_one_le (u : ℝ) :
    Real.exp (-u) * (u+1) ≤ 1 := by
  rw [Real.exp_neg, mul_comm, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).mpr (Real.add_one_le_exp u)

theorem re_inv_exp_bound {z : ℂ} (hzr : 0 ≤ z.re+1) (hzi : z.im ≠ 0) :
    Real.exp (-(z.re+1)) * |(z⁻¹).re| ≤ 1/z.im^2 := by
  have hm : z.im^2 ≤ normSq z := by
    rw [normSq_apply]
    nlinarith [sq_nonneg z.re]
  have hp : 0 < z.im^2 := sq_pos_of_ne_zero hzi
  have hd : 0 < normSq z := hp.trans_le hm
  have hr : |z.re| ≤ z.re+1+1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Complex.inv_re, abs_div, abs_of_pos hd, ← mul_div_assoc]
  calc
    _ ≤ 1/normSq z := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le).trans (exp_neg_mul_add_one_le _)) hd.le
    _ ≤ _ := one_div_le_one_div_of_le hp hm

theorem bulkDen_inv_diff_norm {a t : ℝ} (ha : 0 < a) (ht : t ≠ 0) (k : ℕ) :
    ‖(bulkDen (atHeight a t) k)⁻¹ - (bulkDen (atHeight (2*a) t) k)⁻¹‖ ≤
      ((k+1 : ℝ)*a) / (((k+1 : ℝ)*t)^2) := by
  let A := bulkDen (atHeight a t) k
  let B := bulkDen (atHeight (2*a) t) k
  have hA : A ≠ 0 := bulkDen_ne (by simpa : (atHeight a t).im ≠ 0) _
  have hB : B ≠ 0 := bulkDen_ne (by simpa : (atHeight (2*a) t).im ≠ 0) _
  have he : A⁻¹ - B⁻¹ = (B-A)/(A*B) := by field_simp [hA, hB]
  have hb : B-A = (((k+1 : ℝ)*a : ℝ) : ℂ) := by
    dsimp [A,B,bulkDen,atHeight]
    push_cast
    ring
  have h := show (0:ℝ) < (k+1 : ℝ)*a by positivity
  have hkt : (k+1 : ℝ)*t ≠ 0 := mul_ne_zero (by positivity) ht
  have hnA : |(k+1 : ℝ)*t| ≤ ‖A‖ := by
    simpa only [abs_mul, abs_of_pos (show (0:ℝ)<k+1 by positivity), atHeight_im] using
      bulkDen_norm_ge (atHeight a t) k
  have hnB : |(k+1 : ℝ)*t| ≤ ‖B‖ := by
    simpa only [abs_mul, abs_of_pos (show (0:ℝ)<k+1 by positivity), atHeight_im] using
      bulkDen_norm_ge (atHeight (2*a) t) k
  change ‖A⁻¹-B⁻¹‖ ≤ _
  rw [he, hb, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
  apply div_le_div_of_nonneg_left h.le (sq_pos_of_ne_zero hkt)
  rw [← sq_abs ((k+1 : ℝ)*t), pow_two]
  exact mul_le_mul hnA hnB (abs_nonneg _) (norm_nonneg _)

theorem bulkTerm_re_at_resonance (N a t : ℝ) (k : ℕ)
    (h : phase t (Real.log N) = 1) :
    (bulkTerm N (atHeight a t) k).re =
      (N / (k+1 : ℝ)) * (Real.exp (-((k+1 : ℝ)*a*Real.log N)) *
        ((bulkDen (atHeight a t) k)⁻¹).re) := by
  have hd : decay ((k+1 : ℂ) * atHeight a t) N =
      (Real.exp (-((k+1 : ℝ)*a*Real.log N)) : ℂ) := by
    rw [decay_nat_succ_mul, decay_height, h, mul_one, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  unfold bulkTerm zetaBulk
  change (((N:ℂ)*decay ((k+1 : ℂ)*atHeight a t) N /
    bulkDen (atHeight a t) k)/(k+1 : ℂ)).re = _
  rw [hd]
  have h1 : ((N : ℂ) * (Real.exp (-((k+1 : ℝ)*a*Real.log N)) : ℂ) /
    bulkDen (atHeight a t) k)/(k+1 : ℂ) =
    (((N/(k+1 : ℝ))*Real.exp (-((k+1 : ℝ)*a*Real.log N)) : ℝ) : ℂ) *
      (bulkDen (atHeight a t) k)⁻¹ := by push_cast; ring
  rw [h1]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem bulkTerm_diff_bound {N a t : ℝ} (hN : 1 < N) (hL : 1 ≤ Real.log N) (ha : 0 < a)
    (hscale : N*a*Real.log N = 1) (ht : t ≠ 0) (h : phase t (Real.log N) = 1) (k : ℕ) :
    |(bulkTerm N (atHeight a t) k).re - (bulkTerm N (atHeight (2*a) t) k).re| ≤
      2 / ((k+1 : ℝ)*t)^2 := by
  let b : ℝ := k+1
  let L := Real.log N
  let v := b*a*L
  let A := bulkDen (atHeight a t) k
  let B := bulkDen (atHeight (2*a) t) k
  let q := Real.exp (-v)
  have hb : 0 < b := by positivity
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hv : 0 < v := by dsimp [v]; positivity
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv.le)
  have he : Real.exp (-(b*(2*a)*L)) = q^2 := by
    dsimp [q,v]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hr (y : ℝ) : (bulkDen (atHeight y t) k).re = b*y-1 := by
    rw [bulkDen_re, atHeight_re]
  have hi (y : ℝ) : (bulkDen (atHeight y t) k).im = b*t := by
    rw [bulkDen_im, atHeight_im]
  have hbt : b*t ≠ 0 := mul_ne_zero hb.ne' ht
  have hp : 0 < (b*t)^2 := sq_pos_of_ne_zero hbt
  have hweight : q * |(A⁻¹).re| ≤ 1/(b*t)^2 := by
    have hpr : 0 ≤ A.re+1 := by rw [hr]; nlinarith [mul_nonneg hb.le ha.le]
    have hpi : A.im ≠ 0 := by rw [hi]; exact hbt
    have hh := re_inv_exp_bound hpr hpi
    rw [hr, hi, sub_add_cancel] at hh
    have ht0 : -(b*a*L) ≤ -(b*a) := by nlinarith [mul_nonneg (mul_nonneg hb.le ha.le) (sub_nonneg.mpr hL)]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht0) (abs_nonneg _)).trans hh
  have hchange : |(A⁻¹).re - (B⁻¹).re| ≤ b*a/(b*t)^2 := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (bulkDen_inv_diff_norm ha ht k)
  have hqdiff : |q-q^2| * |(A⁻¹).re| ≤ v * (1/(b*t)^2) := by
    rw [abs_of_nonneg (by nlinarith [mul_nonneg hq0.le (sub_nonneg.mpr hq1)]),
      show q-q^2 = (1-q)*q by ring, mul_assoc]
    exact mul_le_mul (exp_neg_sub_le v) hweight (mul_nonneg hq0.le (abs_nonneg _)) hv.le
  have hqchange : |q^2| * |(A⁻¹).re-(B⁻¹).re| ≤ b*a/(b*t)^2 := by
    rw [abs_of_nonneg (sq_nonneg q)]
    calc
      _ ≤ q^2 * (b*a/(b*t)^2) := mul_le_mul_of_nonneg_left hchange (sq_nonneg q)
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (by nlinarith [mul_nonneg hq0.le (sub_nonneg.mpr hq1)])
  rw [bulkTerm_re_at_resonance N a t k h, bulkTerm_re_at_resonance N (2*a) t k h]
  change |(N/b)*(q*(A⁻¹).re) - (N/b)*(Real.exp (-(b*(2*a)*L))*(B⁻¹).re)| ≤ 2/(b*t)^2
  rw [he, ← mul_sub, abs_mul, abs_of_pos (div_pos hN0 hb)]
  have hid : q*(A⁻¹).re - q^2*(B⁻¹).re =
      (q-q^2)*(A⁻¹).re + q^2*((A⁻¹).re-(B⁻¹).re) := by ring
  rw [hid]
  calc
    _ ≤ (N/b)*(v*(1/(b*t)^2) + b*a/(b*t)^2) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hN0.le hb.le)
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; exact add_le_add hqdiff hqchange)
    _ = (N*a*L + N*a)/(b*t)^2 := by dsimp [v]; field_simp [hb.ne', ht] <;> ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hp.le
      have hNa : N*a ≤ 1 := by
        nlinarith [mul_nonneg (mul_nonneg hN0.le ha.le) (sub_nonneg.mpr hL)]
      linarith

def bulkBound (t : ℝ) : ℝ := (2/t^2) * ∑' k : ℕ, (1/(k+1 : ℝ)^2)

theorem bulkSeries_diff_bound {N a t : ℝ} (hN : 1 < N) (hL : 1 ≤ Real.log N) (ha : 0 < a)
    (hscale : N*a*Real.log N = 1) (ht : t ≠ 0) (h : phase t (Real.log N) = 1) :
    |(bulkSeries N (atHeight a t)).re - (bulkSeries N (atHeight (2*a) t)).re| ≤ bulkBound t := by
  have h1 := summable_bulkTerm hN (s := atHeight a t) (by simpa) (by simpa)
  have h2 := summable_bulkTerm hN (s := atHeight (2*a) t) (by simpa [ha]) (by simpa)
  have hf : Summable (fun k : ℕ => (1/(k+1 : ℝ)^2)) := by
    have hs : Summable (fun k : ℕ => (1/(k : ℝ)^2)) :=
      Real.summable_one_div_nat_pow.mpr (by omega : 1 < (2:ℕ))
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun k : ℕ => (1/(k : ℝ)^2)) 1).mpr hs
  let f := fun k : ℕ => (bulkTerm N (atHeight a t) k).re - (bulkTerm N (atHeight (2*a) t) k).re
  have he : (bulkSeries N (atHeight a t)).re - (bulkSeries N (atHeight (2*a) t)).re = ∑' k : ℕ, f k := by
    unfold bulkSeries
    change Complex.reCLM (∑' k, bulkTerm N (atHeight a t) k) -
      Complex.reCLM (∑' k, bulkTerm N (atHeight (2*a) t) k) = _
    rw [Complex.reCLM.map_tsum h1, Complex.reCLM.map_tsum h2,
      ← (Complex.reCLM.summable h1).tsum_sub (Complex.reCLM.summable h2)]
    rfl
  have hdom : ∀ k : ℕ, ‖f k‖ ≤ (2/t^2)*(1/(k+1 : ℝ)^2) := by
    intro k
    rw [Real.norm_eq_abs]
    calc
      _ ≤ 2 / ((k+1 : ℝ)*t)^2 := bulkTerm_diff_bound hN hL ha hscale ht h k
      _ = _ := by simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]; ring
  have hsum := hf.mul_left (2/t^2)
  have hnf : Summable (fun k => ‖f k‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  rw [he, ← Real.norm_eq_abs, bulkBound, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hnf).trans (hnf.tsum_le_tsum hdom hsum)

def factorPrefix (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Ico 2 N, logFactor s (n : ℝ)

def partitionSum (s : ℂ) : ℂ :=
  ∑' k : ℕ, (riemannZeta ((k+1 : ℂ)*s)-1)/(k+1 : ℂ)

theorem partition_euler {s : ℂ} (hs : 0 < s.re) (ht : s.im ≠ 0) {N : ℕ} (hN : 1 < N) :
    partitionSum s = factorPrefix N s + logFactor s (N : ℝ)/2 +
      bulkSeries (N : ℝ) s + tailIntegral (N : ℝ) s := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have h1 : HasSum (fun k : ℕ => ∑ n ∈ Finset.Ico 2 N,
      decay ((k+1 : ℂ)*s) (n : ℝ)/(k+1 : ℂ)) (factorPrefix N s) := by
    apply hasSum_sum
    intro n hn
    apply decay_hasSum hs
    exact_mod_cast (show 1 < n from (Finset.mem_Ico.mp hn).1)
  have h2 := (decay_hasSum hs hN').div_const 2
  have h3 := (summable_bulkTerm hN' hs ht).hasSum
  have hi := eulerTerm_sum_integral hs hN'
  have h4 : HasSum (fun k : ℕ => ∫ x in Ioi (N : ℝ), eulerTerm s k x)
      (tailIntegral (N : ℝ) s) := hi.2 ▸ hi.1.hasSum
  unfold partitionSum
  apply HasSum.tsum_eq
  refine (((h1.add h2).add h3).add h4).congr_fun ?_
  intro k
  have hr : 0 < (((k+1 : ℂ)*s).re) := by
    simpa [mul_re, add_mul] using mul_pos (show (0:ℝ)<k+1 by positivity) hs
  have him : ((k+1 : ℂ)*s).im ≠ 0 := by
    simpa [mul_im, add_mul] using mul_ne_zero (show (k+1 : ℝ) ≠ 0 by positivity) ht
  have e := zeta_euler N (by omega) hr him
  rw [e]
  unfold zetaEuler zetaPrefix bulkTerm eulerTerm
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < N)]
  have hone : decay ((k+1 : ℂ)*s) 1 = 1 := by simp [decay]
  simp only [Nat.cast_one, hone]
  rw [MeasureTheory.integral_div, ← Finset.sum_div]
  ring

def cutScale (N : ℝ) : ℝ := 1/(N*Real.log N)

theorem cutScale_pos {N : ℝ} (hN : 1 < N) : 0 < cutScale N :=
  div_pos zero_lt_one (mul_pos (zero_lt_one.trans hN) (Real.log_pos hN))

theorem cutScale_inv {N : ℝ} (hN : 1 < N) : cutScale N * Real.log N = 1/N := by
  unfold cutScale
  field_simp [(zero_lt_one.trans hN).ne', (Real.log_pos hN).ne']

theorem cutScale_identity {N : ℝ} (hN : 1 < N) : N*cutScale N*Real.log N = 1 := by
  rw [mul_assoc, cutScale_inv hN, mul_one_div_cancel (zero_lt_one.trans hN).ne']

theorem atHeight_norm_le (a t : ℝ) : ‖atHeight a t‖ ≤ |a| + |t| := by
  simpa [atHeight, norm_mul, Complex.norm_real, Real.norm_eq_abs] using
    norm_add_le (a : ℂ) ((t : ℂ)*I)

def periodLen (t : ℝ) : ℝ := 2*Real.pi/|t|

def tailConst (t : ℝ) : ℝ :=
  8*((2+|t|)^2+2*(2+|t|)) * (periodLen t / (1-Real.exp (-periodLen t)))

theorem tail_bound_uniform {N t c : ℝ} (hN : 1 < N) (hL : 1 ≤ Real.log N)
    (ht : t ≠ 0) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) :
    ‖tailIntegral N (atHeight (c*cutScale N) t)‖ ≤ tailConst t := by
  let a := c*cutScale N
  let T := periodLen t
  let q := Real.exp (-a*Real.log N)
  let U := 2+|t|
  have hN0 : 0 < N := zero_lt_one.trans hN
  have ha : 0 < a := mul_pos (zero_lt_one.trans_le hc1) (cutScale_pos hN)
  have hnorm : ‖atHeight a t‖ ≤ U := by
    have hsc : cutScale N ≤ 1 := by
      unfold cutScale
      apply (div_le_one (by positivity : 0 < N*Real.log N)).mpr
      exact (one_le_mul_of_one_le_of_one_le hN.le hL)
    have h2 : a ≤ 2 := by
      exact ((mul_le_mul_of_nonneg_left hsc (zero_le_one.trans hc1)).trans (by simpa using hc2))
    exact (atHeight_norm_le _ _).trans (by rw [abs_of_pos ha]; dsimp [U]; linarith)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by have := Real.log_pos hN; exact mul_neg_of_neg_of_pos (neg_neg_of_pos ha) this)
  have hT : 0 < T := div_pos Real.two_pi_pos (abs_pos.mpr ht)
  have hP : 0 < 1-Real.exp (-T) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT))
  have hqpos : 0 < 1-q^2 := by nlinarith
  have hqle : (1/N)/(1-q^2) ≤ 2 := by
    have he : a * Real.log N = c*(1/N) := by dsimp [a]; rw [mul_assoc, cutScale_inv hN]
    have hq' : q ≤ Real.exp (-(1/N)) := by
      dsimp [q]
      rw [neg_mul, he]
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_right hc1 (by positivity : 0 ≤ 1/N)]
    have hh : q*(1/N+1) ≤ 1 := (mul_le_mul_of_nonneg_right hq' (by positivity)).trans
      (exp_neg_mul_add_one_le (1/N))
    have hh' := mul_le_mul_of_nonneg_left hh hN0.le
    have hq2 : q^2 ≤ q := by nlinarith [mul_nonneg hq0.le (sub_nonneg.mpr hq1.le)]
    field_simp [hN0.ne'] at hh'
    have hk : 1 ≤ (N+1)*(1-q) := by nlinarith
    have hl : 1 ≤ (2*N)*(1-q) := hk.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    apply (div_le_iff₀ hqpos).mpr
    apply (div_le_iff₀ hN0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hq2 hN0.le]
  have h := tail_bound ha ht hN
  change ‖tailIntegral N (atHeight a t)‖ ≤ tailConst t
  refine h.trans ?_
  change 4*(‖atHeight a t‖^2+2*‖atHeight a t‖)*((1/N)*T/((1-Real.exp (-T))*(1-q^2))) ≤ _
  have he : (1/N)*T/((1-Real.exp (-T))*(1-q^2)) =
      ((1/N)/(1-q^2))*(T/(1-Real.exp (-T))) := by field_simp
  rw [he]
  change _ ≤ 8*(U^2+2*U)*(T/(1-Real.exp (-T)))
  calc
    _ ≤ 4*(U^2+2*U)*(2*(T/(1-Real.exp (-T)))) := by gcongr
    _ = _ := by ring

theorem pow_resonance {b : ℕ} {t : ℝ} (h : phase t (Real.log (b : ℝ)) = 1) (j : ℕ) :
    phase t (Real.log ((b^j : ℕ) : ℝ)) = 1 := by
  rw [Nat.cast_pow, Real.log_pow, phase_nat_mul, h, one_pow]

def factorDiff (a t : ℝ) (n : ℕ) : ℝ :=
  (logFactor (atHeight a t) (n : ℝ)).re - (logFactor (atHeight (2*a) t) (n : ℝ)).re

theorem prefix_growth {b : ℕ} (hb : 1 < b) {t : ℝ}
    (ht : phase t (Real.log (b : ℝ)) = 1) (j : ℕ) :
    let N := b^(j+1)
    let a := cutScale (N : ℝ)
    (j : ℝ)*Real.log (3/2) - 1/2 ≤
      (factorPrefix N (atHeight a t)).re - (factorPrefix N (atHeight (2*a) t)).re := by
  intro N a
  have hbpow : StrictMono (fun i : ℕ => b^i) := pow_right_strictMono₀ hb
  have hN : 1 < N := by simpa [N] using hbpow (show 0 < j+1 by omega)
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have ha := cutScale_pos hNr
  have hN0 := zero_lt_one.trans hNr
  let P := Finset.Ico 2 N
  let Q := (Finset.range j).image (fun i => b^(i+1))
  let f := fun n => factorDiff a t n + 1/(2*(N : ℝ))
  have hlog (n : ℕ) (hn : n ∈ P) : a * Real.log (n : ℝ) ≤ 1/(N : ℝ) := by
    have hn1 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from Nat.zero_lt_of_lt (Finset.mem_Ico.mp hn).1)
    have hnn : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Ico.mp hn).2.le
    rw [← cutScale_inv hNr]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn1 hnn) ha.le
  have hsub : Q ⊆ P := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k,hk,rfl⟩
    have h1 : b^1 ≤ b^(k+1) := hbpow.monotone (by omega)
    have h2 : b^(k+1) < N := hbpow (Nat.succ_lt_succ (Finset.mem_range.mp hk))
    apply Finset.mem_Ico.mpr
    simp only [pow_one] at h1
    omega
  have hnon (n : ℕ) (hn : n ∈ P) : 0 ≤ f n := by
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from (Finset.mem_Ico.mp hn).1)
    have hg := logFactor_diff a t (n : ℝ) ha hn1
    have hh := hlog n hn
    change 0 ≤ factorDiff a t n + 1/(2*(N : ℝ))
    unfold factorDiff
    linarith [show (1/(2*(N : ℝ))) = (1/(N : ℝ))/2 by ring]
  have hq : ∀ n ∈ Q, Real.log (3/2) ≤ f n := by
    intro n hn
    have hnP := hsub hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from (Finset.mem_Ico.mp hnP).1)
    have hres : phase t (Real.log (n : ℝ)) = 1 := by
      rcases Finset.mem_image.mp hn with ⟨k,hk,rfl⟩
      exact pow_resonance ht _
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have ha2 := (hlog n hnP).trans (one_div_le_one_div_of_le (by norm_num) hN2)
    have hexp : (1/2 : ℝ) ≤ Real.exp (-a*Real.log (n : ℝ)) := by
      have hh := exp_neg_sub_le (a*Real.log (n : ℝ))
      rw [← neg_mul] at hh
      linarith
    have hlog := Real.log_le_log (by norm_num : (0:ℝ)<3/2)
      (show (3/2 : ℝ) ≤ 1 + Real.exp (-a*Real.log (n : ℝ)) by linarith)
    change _ ≤ factorDiff a t n + _
    unfold factorDiff
    rw [logFactor_diff_resonant a t _ ha hn1 hres]
    exact hlog.trans (le_add_of_nonneg_right (by positivity))
  have hQ : Q.card = j := by
    dsimp [Q]
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun i : ℕ => b^(i+1)) from
      hbpow.injective.comp Nat.succ_injective), Finset.card_range]
  have hcard : (P.card : ℝ) ≤ (N : ℝ) := by
    have h : P ⊆ Finset.range N := fun n hn => Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
    exact_mod_cast ((Finset.card_le_card h).trans_eq (Finset.card_range N))
  have hcs : (P.card : ℝ)*(1/(2*(N : ℝ))) ≤ 1/2 := by
    calc
      _ ≤ (N : ℝ)*(1/(2*(N : ℝ))) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by field_simp
  have hsum : (j : ℝ)*Real.log (3/2) ≤ ∑ n ∈ P, f n := by
    calc
      _ = ∑ _ ∈ Q, Real.log (3/2) := by simp [hQ]
      _ ≤ ∑ n ∈ Q, f n := Finset.sum_le_sum hq
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => hnon n hn)
  simp only [f, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, factorDiff, Finset.sum_sub_distrib] at hsum
  change _ ≤ (∑ n ∈ P, logFactor (atHeight a t) (n : ℝ)).re -
    (∑ n ∈ P, logFactor (atHeight (2*a) t) (n : ℝ)).re
  simp only [Complex.re_sum]
  linarith

theorem radial_growth {b : ℕ} {t : ℝ} (hb : 1 < b) (ht : t ≠ 0)
    (hr : phase t (Real.log (b : ℝ)) = 1) (j : ℕ)
    (hL : 1 ≤ Real.log ((b^(j+1) : ℕ) : ℝ)) :
    let N := b^(j+1)
    let a := cutScale (N : ℝ)
    (j : ℝ)*Real.log (3/2) - 1/2 - bulkBound t - 2*tailConst t ≤
      (partitionSum (atHeight a t)).re - (partitionSum (atHeight (2*a) t)).re := by
  intro N a
  have hN : 1 < N := by
    simpa [N] using (pow_right_strictMono₀ hb) (show 0 < j+1 by omega)
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have ha := cutScale_pos hNr
  have hp := prefix_growth hb hr j
  have hpow := pow_resonance hr (j+1)
  have he := logFactor_diff_resonant a t (N : ℝ) ha hNr hpow
  have he0 : 0 ≤ Real.log (1 + Real.exp (-a * Real.log (N : ℝ))) :=
    Real.log_nonneg (by linarith [Real.exp_pos (-a*Real.log (N : ℝ))])
  have hb1 := bulkSeries_diff_bound (N := (N : ℝ)) hNr hL ha (cutScale_identity hNr) ht hpow
  have hT1 : ‖tailIntegral (N : ℝ) (atHeight a t)‖ ≤ tailConst t := by
    simpa [a] using tail_bound_uniform hNr hL ht (c := 1) le_rfl (by norm_num)
  have hT2 : ‖tailIntegral (N : ℝ) (atHeight (2*a) t)‖ ≤ tailConst t :=
    tail_bound_uniform hNr hL ht (c := 2) (by norm_num) le_rfl
  have e1 := partition_euler (s := atHeight a t) (by simpa) (by simpa) hN
  have e2 := partition_euler (s := atHeight (2*a) t) (by simpa [ha]) (by simpa) hN
  have hrt1 := (Complex.abs_re_le_norm _).trans hT1
  have hrt2 := (Complex.abs_re_le_norm _).trans hT2
  change _ ≤ (partitionSum (atHeight a t)).re - (partitionSum (atHeight (2*a) t)).re
  rw [e1, e2]
  simp only [Complex.add_re, Complex.div_ofNat_re]
  linarith [neg_le_of_abs_le hb1, neg_le_of_abs_le hrt1, le_of_abs_le hrt2]

theorem resonance_near {z : ℂ} {r : ℝ} (hz : z.re = 0) (hr : 0 < r) (hrz : r < |z.im|) :
    ∃ b : ℕ, 1 < b ∧ ∃ t : ℝ, t ≠ 0 ∧ atHeight 0 t ∈ Metric.ball z r ∧
      phase t (Real.log (b : ℝ)) = 1 := by
  have hcast : Tendsto (fun b : ℕ => (b : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := (Real.tendsto_log_atTop.comp hcast).const_div_atTop (2*Real.pi)
  obtain ⟨b, hb, hbr⟩ := ((eventually_gt_atTop (1 : ℕ)).and (hl.eventually_lt_const hr)).exists
  have hL : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast hb)
  let d := 2*Real.pi / Real.log (b : ℝ)
  have hd : 0 < d := div_pos Real.two_pi_pos hL
  let m : ℤ := ⌊z.im/d⌋
  let t : ℝ := (m : ℝ)*d
  have hlow : t ≤ z.im := by
    exact (le_div_iff₀ hd).mp (Int.floor_le (z.im/d))
  have hhigh : z.im - t < d := by
    have h := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (z.im/d))
    change z.im < ((m : ℝ)+1)*d at h
    dsimp [t]
    linarith
  have hclose : |t-z.im| < r := by
    rw [abs_of_nonpos (sub_nonpos.mpr hlow)]
    exact (show -(t-z.im) < d by linarith).trans hbr
  have htn : t ≠ 0 := by
    intro e
    have hc := hclose
    rw [e, zero_sub, abs_neg] at hc
    exact (not_lt_of_ge hrz.le) hc
  have hz0 : z = atHeight 0 z.im := by apply Complex.ext <;> simp [hz]
  have hf : atHeight 0 t ∈ Metric.ball z r := by
    apply Metric.mem_ball.mpr
    calc
      dist (atHeight 0 t) z = dist (atHeight 0 t) (atHeight 0 z.im) :=
        congrArg (dist (atHeight 0 t)) hz0
      _ = |t-z.im| := by
        rw [atHeight_dist, sub_self]
        unfold atHeight
        rw [ofReal_zero, zero_add, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ < r := hclose
  refine ⟨b, hb, t, htn, hf, ?_⟩
  unfold phase
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨-m, ?_⟩
  have he : t * Real.log (b : ℝ) = (m : ℝ)*(2*Real.pi) := by
    dsimp [t,d]
    field_simp
  rw [he]
  push_cast
  ring

theorem no_continuous_partition {z : ℂ} {r : ℝ} (hz : z.re = 0) (hr : 0 < r) (hrz : r < |z.im|)
    {F : ℂ → ℂ} (hF : ∀ w ∈ Metric.ball z r, ContinuousAt F w)
    (hEq : ∀ w ∈ Metric.ball z r, 0 < w.re → F w = partitionSum w) : False := by
  obtain ⟨b, hb, t, ht, hball, hres⟩ := resonance_near hz hr hrz
  let N : ℕ → ℕ := fun j => b^(j+1)
  let a : ℕ → ℝ := fun j => cutScale (N j : ℝ)
  let w := atHeight 0 t
  have hb' : 1 < (b : ℝ) := by exact_mod_cast hb
  have hN : Tendsto (fun j => (N j : ℝ)) atTop atTop := by
    simpa only [N, Nat.cast_pow, Function.comp_def] using
      (tendsto_pow_atTop_atTop_of_one_lt hb').comp (tendsto_add_atTop_nat 1)
  have hlog := (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1
  have hpos (j : ℕ) : 1 < (N j : ℝ) := by
    have h := (pow_right_strictMono₀ hb') (show 0 < j+1 by omega)
    simpa [N] using h
  have hprod : Tendsto (fun j => (N j : ℝ)*Real.log (N j : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ hN
    filter_upwards [hlog] with j hj
    exact le_mul_of_one_le_right (zero_lt_one.trans (hpos j)).le hj
  have ha : Tendsto a atTop (𝓝 0) := hprod.const_div_atTop 1
  have hw (c : ℝ) : Tendsto (fun j => atHeight (c*a j) t) atTop (𝓝 w) := by
    have hc : Continuous (fun x : ℝ => atHeight (c*x) t) := by unfold atHeight; fun_prop
    simpa only [mul_zero, w, Function.comp_def] using (hc.continuousAt (x := (0 : ℝ))).tendsto.comp ha
  have hp (c : ℝ) (hc : 0 < c) :
      Tendsto (fun j => (partitionSum (atHeight (c*a j) t)).re) atTop (𝓝 (F w).re) := by
    have hh : ∀ᶠ j in atTop, atHeight (c*a j) t ∈ Metric.ball z r :=
      (hw c).eventually (Metric.isOpen_ball.mem_nhds hball)
    have htF := Complex.continuous_re.continuousAt.tendsto.comp ((hF w hball).tendsto.comp (hw c))
    apply htF.congr'
    filter_upwards [hh] with j hj
    have hzj : 0 < (atHeight (c*a j) t).re := by
      rw [atHeight_re]
      exact mul_pos hc (cutScale_pos (hpos j))
    exact congrArg Complex.re (hEq _ hj hzj)
  have hdif : Tendsto (fun j =>
      (partitionSum (atHeight (a j) t)).re - (partitionSum (atHeight (2*a j) t)).re) atTop (𝓝 0) := by
    simpa only [one_mul, sub_self] using (hp 1 zero_lt_one).sub (hp 2 (by norm_num))
  have hsmall := hdif.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  have hd : Tendsto (fun j : ℕ => (j : ℝ)*Real.log (3/2)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (Real.log_pos (by norm_num))
  have hbig := hd.eventually_ge_atTop (1 + 1/2 + bulkBound t + 2*tailConst t)
  obtain ⟨j, hjL, hjs, hjb⟩ := (hlog.and (hsmall.and hbig)).exists
  have hg := radial_growth hb ht hres j hjL
  change _ ≤ (partitionSum (atHeight (a j) t)).re - (partitionSum (atHeight (2*a j) t)).re at hg
  linarith

end
end PartitionBoundary

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123571.main) := by
  rintro ⟨z, hz, _, r, hr, hrz, F, hF, hEq⟩
  exact PartitionBoundary.no_continuous_partition hz hr hrz
    (fun w hw => (hF w hw).continuousAt) hEq
