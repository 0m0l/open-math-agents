/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @ihor-sokoliuk (upstream commit e7f8eb2127313da35aab1ae0c2ff00eec0f8e400).
Proof from @MattGaiser (PR #187667, commit ac7c1bbc39698e13e4d71a1a34f1d2b401f46a4c).
Source: https://github.com/MattGaiser/open-math-agents/blob/ac7c1bbc39698e13e4d71a1a34f1d2b401f46a4c/proofs/arxiv-2407.02087.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_arxiv_2407_02087



open Set MeasureTheory Filter Metric Complex
open scoped Topology ComplexConjugate

namespace X1Strip

/- The exponential followed by a Cayley transform identifies the horizontal strip with the unit disk. -/
def strip : Set ℂ := {w | -2 < w.im ∧ w.im < 2}
def band : Set ℂ := {w | -2 ≤ w.im ∧ w.im ≤ 2}
def disc : Set ℂ := Metric.ball 0 1
noncomputable def scale : ℝ := Real.pi / 4
theorem scale_pos : 0 < scale := div_pos Real.pi_pos (by norm_num)
noncomputable def expo (w : ℂ) := Complex.exp ((scale:ℂ)*w)
noncomputable def Z (w : ℂ) := (expo w - 1) / (expo w + 1)
noncomputable def Zp (w : ℂ) := 2*(scale:ℂ)*expo w/(expo w+1)^2
noncomputable def right (z : ℂ) := (1+z)/(1-z)
noncomputable def W (z : ℂ) := Complex.log (right z)/(scale:ℂ)

theorem open_strip : IsOpen strip :=
  (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)

theorem band_of_strip {w : ℂ} (hw : w ∈ strip) : w ∈ band := ⟨hw.1.le,hw.2.le⟩

theorem expo_re_nonneg {w : ℂ} (hw : w ∈ band) : 0 ≤ (expo w).re := by
  rw [expo,Complex.exp_re]
  apply mul_nonneg (Real.exp_pos _).le
  apply Real.cos_nonneg_of_mem_Icc
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero]
  obtain ⟨ha,hb⟩ := hw
  constructor <;> dsimp [scale] <;> nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (show 0 ≤ w.im+2 by linarith), mul_nonneg Real.pi_pos.le (show 0 ≤ 2-w.im by linarith)]

theorem expo_re_pos {w : ℂ} (hw : w ∈ strip) : 0 < (expo w).re := by
  rw [expo,Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero]
  obtain ⟨ha,hb⟩ := hw
  constructor <;> dsimp [scale] <;> nlinarith [mul_pos Real.pi_pos (show 0 < w.im+2 by linarith), mul_pos Real.pi_pos (show 0 < 2-w.im by linarith)]

theorem eden_ne {w : ℂ} (hw : w ∈ band) : expo w+1 ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp at hh
  linarith [expo_re_nonneg hw]

theorem norm_diff_one (q : ℂ) : ‖q-1‖^2 = ‖q‖^2-2*q.re+1 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

theorem norm_plus_one (q : ℂ) : ‖q+1‖^2 = ‖q‖^2+2*q.re+1 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

theorem Z_band {w : ℂ} (hw : w ∈ band) : ‖Z w‖ ≤ 1 := by
  rw [Z,norm_div,div_le_one (norm_pos_iff.mpr (eden_ne hw))]
  nlinarith [norm_diff_one (expo w),norm_plus_one (expo w),expo_re_nonneg hw,
    norm_nonneg (expo w+1),norm_nonneg (expo w-1)]

theorem Z_strip {w : ℂ} (hw : w ∈ strip) : Z w ∈ disc := by
  rw [disc,Metric.mem_ball,dist_zero_right,Z,norm_div,div_lt_one (norm_pos_iff.mpr (eden_ne (band_of_strip hw)))]
  nlinarith [norm_diff_one (expo w),norm_plus_one (expo w),expo_re_pos hw,
    norm_nonneg (expo w+1),norm_nonneg (expo w-1)]

theorem disc_norm {z : ℂ} (hz : z ∈ disc) : ‖z‖ < 1 := by simpa [disc, Metric.mem_ball] using hz

theorem one_sub_ne {z : ℂ} (hz : z ∈ disc) : 1-z ≠ 0 := by
  intro h
  have he : z = 1 := (sub_eq_zero.mp h).symm
  simpa [he] using disc_norm hz

theorem right_re {z : ℂ} (hz : z ∈ disc) : 0 < (right z).re := by
  rw [right,Complex.div_re,← add_div]
  apply div_pos _ (Complex.normSq_pos.mpr (one_sub_ne hz))
  simp only [Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im,
    Complex.one_re,Complex.one_im,zero_add,zero_sub]
  nlinarith [disc_norm hz, norm_nonneg z, Complex.sq_norm_sub_sq_re z,
    mul_self_lt_mul_self (norm_nonneg z) (disc_norm hz)]

theorem W_disc {z : ℂ} (hz : z ∈ disc) : W z ∈ strip := by
  have A := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (right_re hz)))
  change -2 < (Complex.log (right z)/(scale:ℂ)).im ∧ (Complex.log (right z)/(scale:ℂ)).im < 2
  simp only [Complex.div_ofReal_im,Complex.log_im]
  constructor
  · rw [lt_div_iff₀ scale_pos]
    dsimp [scale]
    linarith [A.1]
  · rw [div_lt_iff₀ scale_pos]
    dsimp [scale]
    linarith [A.2]

theorem expo_W {z : ℂ} (hz : z ∈ disc) : expo (W z) = right z := by
  have h : right z ≠ 0 := fun he => by simpa [he] using right_re hz
  have hs : (scale:ℂ) ≠ 0 := by exact_mod_cast scale_pos.ne'
  rw [expo,W,show (scale:ℂ) * (Complex.log (right z)/(scale:ℂ)) = Complex.log (right z) by field_simp, Complex.exp_log h]

theorem right_Z {w : ℂ} (hw : w ∈ band) : right (Z w) = expo w := by
  rw [right,Z]
  have h := eden_ne hw
  have hh : 1-(expo w-1)/(expo w+1) ≠ 0 := by
    intro e
    have hq := (eq_div_iff h).mp (sub_eq_zero.mp e)
    have hh : (2:ℂ) = 0 := by linear_combination hq
    norm_num at hh
  field_simp
  ring

theorem Z_W {z : ℂ} (hz : z ∈ disc) : Z (W z) = z := by
  rw [Z,expo_W hz,right]
  have h := one_sub_ne hz
  have hh : (1+z)/(1-z)+1 ≠ 0 := by
    have k := eden_ne (band_of_strip (W_disc hz))
    rwa [expo_W hz] at k
  field_simp
  ring

theorem W_Z {w : ℂ} (hw : w ∈ strip) : W (Z w) = w := by
  rw [W,right_Z (band_of_strip hw),expo,Complex.log_exp]
  · have hs : (scale:ℂ) ≠ 0 := by exact_mod_cast scale_pos.ne'
    field_simp
  all_goals
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    obtain ⟨ha,hb⟩ := hw
    dsimp [scale]
    nlinarith [Real.pi_pos,mul_pos Real.pi_pos (show 0 < w.im+2 by linarith),
      mul_pos Real.pi_pos (show 0 < 2-w.im by linarith)]

theorem Z_inj : InjOn Z strip := fun x hx y hy he => by rw [← W_Z hx,he,W_Z hy]
theorem Z_image : Z '' strip = disc := by
  apply Set.Subset.antisymm
  · rintro _ ⟨w,hw,rfl⟩
    exact Z_strip hw
  · exact fun z hz => ⟨W z,W_disc hz,Z_W hz⟩

theorem Z_deriv {w : ℂ} (hw : w ∈ band) : HasDerivAt Z (Zp w) w := by
  have d : HasDerivAt expo ((scale:ℂ)*expo w) w := by
    unfold expo
    convert! (Complex.hasDerivAt_exp _).comp w ((hasDerivAt_id w).const_mul (scale:ℂ)) using 1 ; try simp ; ring
  convert! (d.sub_const 1).div (d.add_const 1) (eden_ne hw) using 1 ; try rfl
  unfold Zp
  ring

theorem Zp_ne {w : ℂ} (hw : w ∈ band) : Zp w ≠ 0 := by
  have hs : (scale:ℂ) ≠ 0 := by exact_mod_cast scale_pos.ne'
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs) (Complex.exp_ne_zero _))
    (pow_ne_zero _ (eden_ne hw))

theorem W_diff {z : ℂ} (hz : z ∈ disc) : DifferentiableAt ℂ W z := by
  have : right z ∈ Complex.slitPlane := Or.inl (right_re hz)
  have hr : DifferentiableAt ℂ right z := by
    unfold right
    fun_prop (disch := exact one_sub_ne hz)
  exact ((Complex.differentiableAt_log this).comp z hr).div_const _

theorem jac_Z {w : ℂ} (_hw : w ∈ band) :
    (((ContinuousLinearMap.toSpanSingleton ℂ (Zp w)).restrictScalars ℝ).det) = ‖Zp w‖^2 := by
  simp [ContinuousLinearMap.det,LinearMap.det_restrictScalars,Algebra.norm_complex_eq,Complex.normSq_eq_norm_sq]

theorem integral_disk_pull (g : ℂ → ℂ) :
    (∫ z in disc, g z) = ∫ w in strip, (‖Zp w‖^2:ℝ) • g (Z w) := by
  rw [← Z_image, integral_image_eq_integral_abs_det_fderiv_smul volume open_strip.measurableSet
    (fun w hw => ((Z_deriv (band_of_strip hw)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) Z_inj]
  apply setIntegral_congr_fun open_strip.measurableSet
  intro w hw
  dsimp only
  rw [show |((ContinuousLinearMap.toSpanSingleton ℂ (Zp w)).restrictScalars ℝ).det| =
    ‖Zp w‖^2 by rw [jac_Z (band_of_strip hw),abs_of_nonneg (sq_nonneg _)]]

end X1Strip


open Set MeasureTheory Filter Metric Complex
open scoped Topology Interval

namespace X1Strip

/- Rectangular contour translation for holomorphic functions with uniform horizontal decay. -/
noncomputable def xy (x y : ℝ) : ℂ := x+(y:ℂ)*Complex.I
@[simp] theorem xy_re (x y : ℝ) : (xy x y).re = x := by simp [xy]
@[simp] theorem xy_im (x y : ℝ) : (xy x y).im = y := by simp [xy]

noncomputable def decay (x : ℝ) := (1+x^2)⁻¹
theorem decay_nonneg (x : ℝ) : 0 ≤ decay x := by unfold decay; positivity
theorem decay_int : Integrable decay := integrable_inv_one_add_sq
theorem decay_zero : Tendsto decay atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))

theorem horizontal_shift (F : ℂ → ℂ) (K : ℝ)
    (hd : ∀ w : ℂ, w.im ∈ Icc (-2:ℝ) 2 → DifferentiableAt ℂ F w)
    (hb : ∀ x y, y ∈ Icc (-2:ℝ) 2 → ‖F (xy x y)‖ ≤ K*decay x)
    {y : ℝ} (hy : y ∈ Icc (-2:ℝ) 2) :
    (∫ x : ℝ, F (xy x y)) = ∫ x : ℝ, F (xy x (-2)) := by
  have hh {b : ℝ} (h : b ∈ Icc (-2:ℝ) 2) : Integrable (fun x : ℝ => F (xy x b)) := by
    have hc : Continuous (fun x : ℝ => F (xy x b)) := continuous_iff_continuousAt.mpr (fun x => by
      apply (hd _ (by simpa using h)).continuousAt.comp
      unfold xy
      fun_prop)
    apply (decay_int.const_mul K).mono' hc.aestronglyMeasurable
    exact .of_forall fun x => hb x b h
  let H (b N : ℝ) := ∫ x in -N..N, F (xy x b)
  let V (N : ℝ) := ∫ t in (-2:ℝ)..y, F (xy N t)
  have hv (N : ℝ) : ‖V N‖ ≤ K*decay N*|y-(-2)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht' : t ∈ Ioc (-2:ℝ) y := by simpa [uIoc_of_le hy.1] using ht
    exact hb N t ⟨ht'.1.le,ht'.2.trans hy.2⟩
  have hvlim : Tendsto V atTop (𝓝 0) := by
    apply squeeze_zero_norm hv
    simpa using (decay_zero.const_mul K).mul_const |y-(-2)|
  have hvn : Tendsto (fun N : ℝ => V (-N)) atTop (𝓝 0) := by
    have H (N : ℝ) : ‖V (-N)‖ ≤ K*decay N*|y-(-2)| := by simpa [decay] using hv (-N)
    apply squeeze_zero_norm H
    simpa using (decay_zero.const_mul K).mul_const |y-(-2)|
  have hlim (b : ℝ) (h : b ∈ Icc (-2:ℝ) 2) :
      Tendsto (H b) atTop (𝓝 (∫ x : ℝ, F (xy x b))) :=
    intervalIntegral_tendsto_integral (hh h) tendsto_neg_atTop_atBot tendsto_id
  have rect (N : ℝ) : H (-2) N-H y N+Complex.I • V N-Complex.I • V (-N) = 0 := by
    have q := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      (xy (-N) (-2)) (xy N y) (fun w hw => (hd w (by
        have hh := hw.2
        simp only [xy_im,uIcc_of_le hy.1] at hh
        exact ⟨hh.1,hh.2.trans hy.2⟩)).differentiableWithinAt)
    simp only [xy_re,xy_im] at q
    simpa only [H,V,xy] using! q
  have A := ((((hlim (-2) (by norm_num)).sub (hlim y hy)).add
    (hvlim.const_smul Complex.I)).sub (hvn.const_smul Complex.I))
  have B := tendsto_nhds_unique A (show Tendsto
      (fun N : ℝ => H (-2) N-H y N+Complex.I • V N-Complex.I • V (-N)) atTop (𝓝 0) by
    simpa only [rect] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℂ)) atTop (𝓝 0)))
  exact (sub_eq_zero.mp (by simpa only [smul_zero,add_zero,sub_zero] using B)).symm

end X1Strip


open Set MeasureTheory Filter Metric
open scoped Topology Interval

namespace X1Strip

/- Differentiation under a compact parameter integral and the real exponential moments. -/
theorem diff_compact_integral {K E : Type*} [RCLike K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace K E] [CompleteSpace E]
    (a b : ℝ) (hab : a ≤ b) (F D : K → ℝ → E)
    (hF : Continuous fun z : K × ℝ => F z.1 z.2)
    (hD : Continuous fun z : K × ℝ => D z.1 z.2)
    (hd : ∀ z t, HasDerivAt (fun x => F x t) (D z t) z) (z : K) :
    HasDerivAt (fun x => ∫ t in a..b, F x t) (∫ t in a..b, D z t) z := by
  simp only [intervalIntegral.integral_of_le hab]
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod (isCompact_Icc (a:=a) (b:=b))).exists_bound_of_continuousOn hD.continuousOn
  have cf (x : K) : Continuous (F x) := hF.comp (continuous_const.prodMk continuous_id)
  have cd (x : K) : Continuous (D x) := hD.comp (continuous_const.prodMk continuous_id)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc a b)) (F := F) (F' := D)
    (bound := fun _ => C) (closedBall_mem_nhds z zero_lt_one)
    (.of_forall fun x => (cf x).aestronglyMeasurable)
    ((cf z).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (cd z).aestronglyMeasurable _ (integrableOn_const measure_Ioc_lt_top.ne) _).2
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    exact fun x hx => hC (x,t) ⟨hx, Ioc_subset_Icc_self ht⟩
  · exact .of_forall fun t x _ => hd x t

noncomputable def mom (n : ℕ) (p : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..4, y^n * Real.exp (-2*p*y)

theorem mom_deriv (n : ℕ) (p : ℝ) :
    HasDerivAt (mom n) (-2 * mom (n+1) p) p := by
  let F := fun p y : ℝ => y^n * Real.exp (-2*p*y)
  let D := fun p y : ℝ => -2 * (y^(n+1) * Real.exp (-2*p*y))
  have H := diff_compact_integral (K:=ℝ) (E:=ℝ) 0 4 (by norm_num) F D
    (by dsimp [F]; fun_prop) (by dsimp [D]; fun_prop) (fun p y => by
      dsimp [F,D]
      have h := ((hasDerivAt_id p).const_mul (-2:ℝ)).mul_const y
      convert! (h.exp).const_mul (y^n) using 1 ; try simp [pow_succ] ; ring) p
  change HasDerivAt (fun x => ∫ t in (0:ℝ)..4, t^n * Real.exp (-2*x*t)) _ p
  simpa [mom,F,D,intervalIntegral.integral_const_mul] using! H

theorem cont_mom (n : ℕ) : Continuous (mom n) :=
  continuous_iff_continuousAt.mpr fun p => (mom_deriv n p).continuousAt

theorem mom_pos (p : ℝ) : 0 < mom 0 p := by
  unfold mom
  simp only [pow_zero, one_mul]
  apply intervalIntegral.integral_pos
  · norm_num
  · fun_prop
  · intro x hx
    exact (Real.exp_pos _).le
  · exact ⟨0,by norm_num,Real.exp_pos _⟩

noncomputable def height (p : ℝ) := mom 1 p / mom 0 p
noncomputable def ratio (j p : ℝ) := mom 0 p / mom 0 (p-j)

theorem height_deriv (p : ℝ) : HasDerivAt height
    ((-2*mom 2 p * mom 0 p - mom 1 p * (-2*mom 1 p)) / (mom 0 p)^2) p := by
  exact (mom_deriv 1 p).div (mom_deriv 0 p) (mom_pos p).ne'

theorem ratio_deriv (j p : ℝ) : HasDerivAt (ratio j)
    ((-2*mom 1 p * mom 0 (p-j) - mom 0 p * (-2*mom 1 (p-j))) / (mom 0 (p-j))^2) p := by
  have h : HasDerivAt (fun x : ℝ => mom 0 (x-j)) (-2*mom 1 (p-j)) p := by
    simpa [Function.comp_def] using! (mom_deriv 0 (p-j)).comp p ((hasDerivAt_id p).sub_const j)
  exact (mom_deriv 0 p).div h (mom_pos _).ne'

theorem mom_zero_zero : mom 0 0 = 4 := by simp [mom]
theorem height_zero : height 0 = 2 := by
  norm_num [height,mom]

theorem mom_zero_nonzero (p : ℝ) (hp : p ≠ 0) :
    mom 0 p = (1-Real.exp (-8*p))/(2*p) := by
  unfold mom
  simp only [pow_zero,one_mul]
  have h : -2*p ≠ 0 := mul_ne_zero (by norm_num) hp
  have dd (y : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (-2*p*x)/(-2*p))
      (Real.exp (-2*p*y)) y := by
    convert! (((hasDerivAt_id y).const_mul (-2*p)).exp).div_const (-2*p) using 1 ; try simp ; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => dd y) (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [show -2*p*4 = -8*p by ring]
  simp only [mul_zero, Real.exp_zero]
  ring

theorem height_nonzero (p : ℝ) (hp : p ≠ 0) :
    height p = 1/(2*p) - 4/(Real.exp (8*p)-1) := by
  have e : Real.exp (8*p) ≠ 1 := by
    rw [ne_eq, Real.exp_eq_one_iff]
    exact mul_ne_zero (by norm_num) hp
  let c := -2*p
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) hp
  have dd (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (c*y)*(y/c-1/c^2))
      (x*Real.exp (c*x)) x := by
    have d := (((hasDerivAt_id x).const_mul c).exp).mul
      (((hasDerivAt_id x).div_const c).sub_const (1/c^2))
    convert! d using 1; try simp; field_simp; ring
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 4) (fun x _ => dd x) (by apply Continuous.intervalIntegrable; fun_prop)
  change mom 1 p / mom 0 p = _
  rw [mom_zero_nonzero p hp]
  unfold mom
  simp only [pow_one]
  change (∫ y in (0:ℝ)..4, y*Real.exp (c*y)) / _ = _
  rw [k]
  dsimp [c]
  rw [show -2*p*4 = -(8*p) by ring, show -8*p = -(8*p) by ring, Real.exp_neg]
  simp only [mul_zero, Real.exp_zero,zero_div,one_mul]
  field_simp [hp,Real.exp_ne_zero,e,sub_ne_zero.mpr e] ; ring

end X1Strip
namespace X1Strip

open Set MeasureTheory Filter
open scoped Topology Interval

/- Center the interval at zero. The sign at the two first nonconstant frequencies gives the strict separation. -/
noncomputable def mass (p : ℝ) := Real.exp (4*p)*mom 0 p
noncomputable def mean (p : ℝ) := height p-2
noncomputable def weight (j p : ℝ) := mass p/mass (p-j)
theorem mass_pos (p : ℝ) : 0 < mass p := mul_pos (Real.exp_pos _) (mom_pos _)
theorem mass0 : mass 0 = 4 := by simp [mass,mom_zero_zero]
theorem mean0 : mean 0 = 0 := by simp [mean,height_zero]

theorem mass_eval (p : ℝ) (hp : p ≠ 0) :
    mass p = (Real.exp (4*p)-(Real.exp (4*p))⁻¹)/(2*p) := by
  rw [mass,mom_zero_nonzero p hp,show -8*p = -(4*p+4*p) by ring,Real.exp_neg,Real.exp_add]
  field_simp [Real.exp_ne_zero,hp]

theorem mass_even (p : ℝ) : mass (-p) = mass p := by
  by_cases hp : p=0
  · simp [hp]
  · rw [mass_eval (-p) (neg_ne_zero.mpr hp),mass_eval p hp,show 4*(-p) = -(4*p) by ring,Real.exp_neg]
    simp
    ring

theorem mean_odd (p : ℝ) : mean (-p) = -mean p := by
  by_cases hp : p=0
  · simp [hp,mean0]
  · have e : Real.exp (8*p) ≠ 1 := by
      rw [ne_eq,Real.exp_eq_one_iff]
      exact mul_ne_zero (by norm_num) hp
    rw [mean,mean,height_nonzero (-p) (neg_ne_zero.mpr hp),height_nonzero p hp,
      show 8*(-p) = -(8*p) by ring,Real.exp_neg]
    have hn : 1-Real.exp (8*p) ≠ 0 := sub_ne_zero.mpr e.symm
    have hh : (Real.exp (8*p))⁻¹-1 ≠ 0 := by
      intro h
      have hh := sub_eq_zero.mp h
      exact e (inv_eq_one.mp hh)
    have hz := Real.exp_ne_zero (8*p)
    generalize Real.exp (8*p) = A at *
    rw [show A⁻¹-1 = -(A-1)/A by field_simp; ring,div_div_eq_mul_div]
    field_simp [hp,sub_ne_zero.mpr e] ; ring

theorem exp_four_bound : (50:ℝ) < Real.exp 4 := by
  have hh : (2.7:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have H := pow_lt_pow_left₀ hh (by norm_num : (0:ℝ) ≤ 2.7) (by norm_num : 4 ≠ 0)
  rw [show (4:ℝ) = (4:ℕ)*(1:ℝ) by norm_num, Real.exp_nat_mul]
  norm_num at H ⊢
  linarith

theorem mass_one_ratio : 6 < mass 1 / mass 0 := by
  rw [mass0,mass_eval 1 (by norm_num)]
  norm_num
  have h := exp_four_bound
  have hi : (Real.exp 4)⁻¹ < 1 := (inv_lt_one₀ (Real.exp_pos _)).mpr (by linarith)
  linarith

theorem neg_mean_one : 0 < -mean 1 ∧ -mean 1 < 2 := by
  rw [mean,height_nonzero 1 (by norm_num)]
  norm_num
  have h : 50 < Real.exp 8 := exp_four_bound.trans (Real.exp_lt_exp.mpr (by norm_num))
  have hh : 0 < 4/(Real.exp 8-1) := div_pos (by norm_num) (by linarith)
  have hh' : 4/(Real.exp 8-1) < 1/2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  constructor <;> linarith

theorem mean_two_ne : mean 2 ≠ 0 := by
  rw [mean,height_nonzero 2 (by norm_num)]
  norm_num
  have h : 1 < Real.exp 16 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hh : 0 < 4/(Real.exp 16-1) := by positivity
  linarith

noncomputable def ucoef : ℂ := 1/2-Complex.I/4
noncomputable def vcoef : ℂ := Complex.I/4
noncomputable def plusCoef (p : ℝ) : ℂ := ucoef + vcoef*(mass p/mass (p+1):ℝ)
noncomputable def minusCoef (p : ℝ) : ℂ := vcoef + ucoef*(mass p/mass (p-1):ℝ)
noncomputable def fplus : ℂ := -plusCoef 0/(mean 1:ℝ)
noncomputable def fminus : ℂ := -minusCoef 0/(mean (-1):ℝ)
noncomputable def eval₂ : ℂ := fplus * minusCoef 1 + fminus * plusCoef (-1) + Complex.I/2

theorem eval₂_nonreal : eval₂.im ≠ 0 := by
  let S := mass 1/mass 0
  let D := -mean 1
  have hS : 6 < S := mass_one_ratio
  have hD : 0 < D ∧ D < 2 := neg_mean_one
  have hi : S⁻¹ < 1 := (inv_lt_one₀ (by linarith : 0<S)).mpr (by linarith)
  have es : mass 0/mass 1 = S⁻¹ := by simp [S]
  have hh : mean 1 = -D := by simp [D]
  have H : eval₂ = ((ucoef^2-vcoef^2)*((S:ℂ)-(S:ℂ)⁻¹))/(D:ℂ) + Complex.I/2 := by
    unfold eval₂ fplus fminus plusCoef minusCoef
    simp only [zero_add,zero_sub,sub_self,neg_add_cancel,mass_even,mean_odd,es,
      hh,neg_neg,Complex.ofReal_neg,Complex.ofReal_inv]
    change - (ucoef + vcoef*(S:ℂ)⁻¹)/ (-(D:ℂ)) *(vcoef+ucoef*(S:ℂ)) +
      -(vcoef+ucoef*(S:ℂ)⁻¹)/(D:ℂ)*(ucoef+vcoef*(S:ℂ)) + _ = _
    ring
  rw [H]
  have hz : ucoef^2-vcoef^2 = (1:ℂ)/4-Complex.I/4 := by
    unfold ucoef vcoef
    ring_nf
  rw [hz,← Complex.ofReal_inv,← Complex.ofReal_sub]
  simp [Complex.mul_im,Complex.div_ofReal_im]
  intro hh
  have hd := hD.1.ne'
  field_simp [hd] at hh
  nlinarith [hD.1,hD.2]

end X1Strip
namespace X1Strip

open Set MeasureTheory Filter Complex
open scoped Topology

/- The finite Laurent ansatz cancels the projected terms in degrees zero, one, and two in the perturbation parameter. -/
abbrev Laurent := List (ℤ × ℂ)

noncomputable def evalL (f : Laurent) (A : ℤ → ℂ) := (f.map (fun a => a.2*A a.1)).sum
noncomputable def coeff2 : ℂ := -(fplus*plusCoef 1+vcoef)/(mean 2:ℝ)
noncomputable def coeffNeg2 : ℂ := -(fminus*minusCoef (-1)+vcoef*(mass 0/mass (-2):ℝ))/(mean (-2):ℝ)

noncomputable def L0 : Laurent := [(0,1)]
noncomputable def L1 : Laurent := [(1,fplus),(-1,fminus)]
noncomputable def L2 : Laurent := [(2,coeff2),(-2,coeffNeg2)]
noncomputable def fTerms (t : ℝ) : Laurent :=
  [(0,1),(1,t*fplus),(-1,t*fminus),(2,(t:ℂ)^2*coeff2),(-2,(t:ℂ)^2*coeffNeg2)]
noncomputable def bTerms (t : ℝ) : Laurent :=
  [(1,t*ucoef),(-1,t*vcoef),(2,(t:ℂ)^2*vcoef)]

noncomputable def evalT₀ (p : ℤ) (z : ℂ) := (mean p:ℂ)*z^p
noncomputable def evalU (p : ℤ) (z : ℂ) :=
  plusCoef p*z^(p+1) + minusCoef p*z^(p-1)
noncomputable def evalV (p : ℤ) (z : ℂ) :=
  (Complex.I/2-eval₂)*z^p + vcoef*z^(p+2) + vcoef*(weight 2 p:ℂ)*z^(p-2)

noncomputable def errPoly (t : ℝ) (z : ℂ) :=
  evalL L2 (fun p => evalU p z) + evalL L1 (fun p => evalV p z) +
    t*evalL L2 (fun p => evalV p z)

noncomputable def multi (t : ℝ) (z : ℂ) := evalL (fTerms t) (z^·)
noncomputable def barPoly (t : ℝ) (z : ℂ) := evalL (bTerms t) (fun p => star (z^p))
noncomputable def holPoly (t : ℝ) (z : ℂ) := evalL (bTerms t) (z^·)
noncomputable def qMode (b : Laurent) (p : ℤ) (z : ℂ) :=
  (mean p:ℂ)*z^p + evalL b (fun j => (weight j p:ℂ)*z^(p-j))
noncomputable def qPoly (t : ℝ) (z : ℂ) :=
  evalL (fTerms t) (fun p => qMode (bTerms t) p z)

theorem zrows (t : ℝ) (z : ℂ) (hz : z ≠ 0) (p : ℤ) :
    qMode (bTerms t) p z + (holPoly t z+(t:ℂ)^2*(Complex.I/2-eval₂))*z^p =
      evalT₀ p z + t*evalU p z + (t:ℂ)^2*evalV p z := by
  simp only [qMode,bTerms,holPoly,evalL,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,evalT₀,evalU,evalV,plusCoef,minusCoef,weight]
  push_cast
  simp only [sub_neg_eq_add]
  rw [show p-1 = p+(-1) by ring,show p-2 = p+(-2) by ring]
  simp only [zpow_add₀ hz,zpow_one,zpow_two,zpow_neg]
  ring

theorem cancel_first (z : ℂ) (hz : z ≠ 0) :
    evalL L1 (fun p => evalT₀ p z) + evalU 0 z = 0 := by
  have d : (mean 1:ℂ) ≠ 0 := by exact_mod_cast (show mean 1 ≠ 0 by linarith [neg_mean_one.1])
  have n : (mean (-1):ℂ) ≠ 0 := by rw [mean_odd]; exact_mod_cast (neg_mean_one.1.ne')
  norm_num [L1,evalL,evalT₀,evalU,fplus,fminus]
  field_simp [d,n,hz] ; ring

theorem cancel_second (z : ℂ) (hz : z ≠ 0) :
    evalL L2 (fun p => evalT₀ p z)+evalL L1 (fun p => evalU p z)+evalV 0 z = 0 := by
  have d : (mean 2:ℂ) ≠ 0 := by exact_mod_cast mean_two_ne
  have n : (mean (-2):ℂ) ≠ 0 := by rw [mean_odd]; exact_mod_cast (neg_ne_zero.mpr mean_two_ne)
  norm_num [L2,L1,evalL,evalT₀,evalU,evalV,coeff2,coeffNeg2,eval₂,weight]
  field_simp [d,n,hz] ; ring

theorem residual_identity (t : ℝ) (z : ℂ) (hz : z ≠ 0) :
    qPoly t z + (holPoly t z+(t:ℂ)^2*(Complex.I/2-eval₂))*multi t z =
      (t:ℂ)^3*errPoly t z := by
  have h (p : ℤ) := zrows t z hz p
  have h1 := cancel_first z hz
  have h2 := cancel_second z hz
  simp only [L1,L2,evalL,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h1 h2
  simp only [qPoly,multi,fTerms,errPoly,L1,L2,evalL,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero]
  have h0 : evalT₀ 0 z = 0 := by simp [evalT₀,mean0]
  linear_combination h 0 + (t:ℂ)*fplus*h 1 + (t:ℂ)*fminus*h (-1) +
    (t:ℂ)^2*coeff2*h 2 + (t:ℂ)^2*coeffNeg2*h (-2) + (t:ℂ)*h1 + (t:ℂ)^2*h2 + h0

end X1Strip


open Set Filter Metric Complex
open scoped Topology

namespace X1Strip

/- Compactness preserves the absence of common zeros after rescaling the imaginary part. -/
theorem compact_avoid {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {V : Type*} [TopologicalSpace V] [T1Space V] (F : ℝ × X → V) (v : V)
    (hc : Continuous F) (h0 : ∀ x, F (0,x) ≠ v) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, F (t,x) ≠ v := by
  let D := F ⁻¹' {v}
  have hD : IsClosed D := isClosed_singleton.preimage hc
  have H := isClosedMap_fst_of_compactSpace D hD
  have hn : 0 ∈ (Prod.fst '' D)ᶜ := by
    rintro ⟨⟨t,x⟩,hv,he⟩
    change t = 0 at he
    subst t
    exact h0 x hv
  filter_upwards [H.isOpen_compl.mem_nhds hn] with t ht x hx
  exact ht ⟨(t,x),hx,rfl⟩

theorem perturbation_gap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (y a b c : X → ℝ) (f e : ℝ × X → ℂ) (lam : ℂ)
    (hy : Continuous y) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hf : Continuous f) (he : Continuous e) (hf0 : ∀ x, f (0,x) = 1)
    (hbc : ∀ x, y x = 0 → c x = b x*a x) (hn : lam.im ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, f (t,x) ≠ 0 ∧
      ((y x:ℂ)+t*((a x:ℂ)+Complex.I*(y x*b x))+
        (t:ℂ)^2*(Complex.I*c x-lam)) * f (t,x) - (t:ℂ)^3*e (t,x) ≠ 0 := by
  let K := fun p => Complex.normSq (f p)
  let U := fun p => e p * star (f p)
  let R := fun p : ℝ × X => (y p.2+p.1*a p.2-p.1^2*lam.re)*K p-p.1^3*(U p).re
  let H := fun p : ℝ × X =>
    (c p.2-lam.im-b p.2*a p.2+p.1*b p.2*lam.re)*K p
      -p.1*(U p).im+p.1^2*b p.2*(U p).re
  have contK : Continuous K := Complex.continuous_normSq.comp hf
  have contU : Continuous U := he.mul hf.star
  have contR : Continuous R := by dsimp only [R]; fun_prop
  have contH : Continuous H := by dsimp only [H]; fun_prop
  have hpair := compact_avoid (fun p => (R p,H p)) (0,0) (contR.prodMk contH) (fun x h => by
    have hr := congrArg Prod.fst h
    have hh := congrArg Prod.snd h
    simp [R,K,hf0] at hr
    simp [H,K,hf0,hbc x hr] at hh
    exact hn (by linarith))
  have hF := compact_avoid f 0 hf (fun x => by rw [hf0 x]; norm_num)
  filter_upwards [hpair.filter_mono nhdsWithin_le_nhds,hF.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hp hft htp
  intro x
  refine ⟨hft x,?_⟩
  intro hh
  have hnz : t ≠ 0 := ne_of_gt htp
  have hm := congrArg (fun z : ℂ => z*star (f (t,x))) hh
  simp only [sub_mul,mul_assoc,
    zero_mul] at hm
  change ((y x:ℂ)+t*((a x:ℂ)+Complex.I*(y x*b x))+
      (t:ℂ)^2*(Complex.I*c x-lam)) * (f (t,x)*star (f (t,x))) -
      (t:ℂ)^3*U (t,x) = 0 at hm
  rw [Complex.star_def,Complex.mul_conj] at hm
  change _ * (K (t,x):ℂ) - _ = 0 at hm
  have hr := congrArg Complex.re hm
  have hi := congrArg Complex.im hm
  simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.I_re,Complex.I_im, ← Complex.ofReal_pow] at hr hi
  apply hp x
  apply Prod.ext
  · dsimp [R]
    linarith
  · dsimp [H]
    apply (mul_left_cancel₀ (pow_ne_zero 2 hnz) : ∀ {a b : ℝ}, t^2*a = t^2*b → a=b)
    linear_combination hi - t*b x*hr

end X1Strip
namespace X1Strip

open Set MeasureTheory Filter Complex
open scoped Topology Interval ComplexConjugate

/- The cylinder of heights and unit phases makes the periodic separation uniform on the infinite strip. -/
abbrev Phase := Icc (-2:ℝ) 2 × Circle
noncomputable def phaseY (q : Phase) : ℝ := q.1
noncomputable def zeta (q : Phase) : ℂ := (Real.exp (-phaseY q):ℂ)*(q.2:ℂ)
noncomputable def phaseB (q : Phase) : ℝ := dslope Real.sinh 0 (phaseY q)*(q.2:ℂ).re
noncomputable def phaseC (q : Phase) : ℝ := (1+(zeta q^2).re)/2
theorem zeta_ne (q : Phase) : zeta q ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) q.2.coe_ne_zero

theorem cont_y : Continuous phaseY := continuous_subtype_val.comp continuous_fst
theorem cont_zeta : Continuous zeta := by
  unfold zeta
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp cont_y.neg)).mul
    (continuous_subtype_val.comp continuous_snd)
theorem cont_b : Continuous phaseB := by
  have hs : Continuous (dslope Real.sinh 0) := continuousOn_univ.mp
    ((continuousOn_dslope univ_mem).mpr ⟨Real.continuous_sinh.continuousOn,Real.differentiableAt_sinh⟩)
  exact (hs.comp cont_y).mul (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd))
theorem cont_c : Continuous phaseC :=
  (continuous_const.add (Complex.continuous_re.comp (cont_zeta.pow 2))).div_const 2

theorem phaseB_spec (q : Phase) :
    phaseY q*phaseB q = ((zeta q)⁻¹.re-(zeta q).re)/2 := by
  have ds : phaseY q*dslope Real.sinh 0 (phaseY q) = Real.sinh (phaseY q) := by
    simpa using sub_smul_dslope_of_zero (f:=Real.sinh) (a:=0) Real.sinh_zero (phaseY q)
  unfold phaseB
  rw [← mul_assoc,ds]
  have hq : (q.2:ℂ)⁻¹ = conj (q.2:ℂ) := q.2.coe_inv_eq_conj
  simp [zeta,mul_inv_rev,hq,Complex.mul_re,← Complex.ofReal_inv,Real.exp_neg,Real.sinh_eq]
  rw [show (Complex.exp (phaseY q:ℂ)).re = Real.exp (phaseY q) by rw [← Complex.ofReal_exp]; rfl]
  ring

theorem phaseC_zero (q : Phase) (hy : phaseY q=0) :
    phaseC q = phaseB q*(zeta q).re := by
  have h := Circle.normSq_coe q.2
  rw [Complex.normSq_apply] at h
  simp [phaseB,phaseC,zeta,hy,Real.deriv_sinh,pow_two,Complex.mul_re]
  nlinarith

theorem phase_identity (t : ℝ) (q : Phase) :
    barPoly t (zeta q)+holPoly t (zeta q)+(t:ℂ)^2*(I/2-eval₂) =
      t*((zeta q).re+I*(phaseY q*phaseB q))+(t:ℂ)^2*(I*phaseC q-eval₂) := by
  simp only [barPoly,holPoly,bTerms,evalL,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,zpow_one,zpow_two,zpow_neg_one,Complex.star_def]
  rw [← Complex.ofReal_mul,phaseB_spec q]
  unfold ucoef vcoef phaseC
  push_cast
  have h1 := Complex.add_conj (zeta q)
  have h2 := Complex.add_conj ((zeta q)⁻¹)
  have h3 := Complex.add_conj (zeta q^2)
  push_cast at h1 h2 h3
  simp only [← sq] at *
  linear_combination (t:ℂ)*(1/2-I/4)*h1 + (t:ℂ)*(I/4)*h2 + (t:ℂ)^2*(I/4)*h3

theorem cont_evalL {X : Type*} [TopologicalSpace X] (a : Laurent) (g : ℤ → X → ℂ)
    (hg : ∀ j, Continuous (g j)) : Continuous fun x => evalL a (fun j => g j x) := by
  induction a with
  | nil => simpa [evalL] using (continuous_const (X:=X) (y:=(0:ℂ)))
  | cons v a ih =>
    simp only [evalL,List.map_cons,List.sum_cons] at ih ⊢
    exact (continuous_const.mul (hg v.1)).add ih

theorem cont_zpow (p : ℤ) : Continuous fun q => zeta q^p := cont_zeta.zpow₀ p (fun q => Or.inl (zeta_ne q))

theorem cont_multi : Continuous fun q : ℝ × Phase => multi q.1 (zeta q.2) := by
  simp only [multi,fTerms,evalL,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have Z (p : ℤ) := (cont_zpow p).comp (continuous_snd (X:=ℝ))
  have T := Complex.continuous_ofReal.comp (continuous_fst (Y:=Phase))
  exact (continuous_const.mul (Z 0)).add (((T.mul continuous_const).mul (Z 1)).add
    (((T.mul continuous_const).mul (Z (-1))).add ((((T.pow 2).mul continuous_const).mul (Z 2)).add
    (((T.pow 2).mul continuous_const).mul (Z (-2))))))

theorem cont_err : Continuous fun q : ℝ × Phase => errPoly q.1 (zeta q.2) := by
  have hu (p : ℤ) : Continuous fun q : ℝ × Phase => evalU p (zeta q.2) :=
    (continuous_const.mul ((cont_zpow _).comp continuous_snd)).add
      (continuous_const.mul ((cont_zpow _).comp continuous_snd))
  have hv (p : ℤ) : Continuous fun q : ℝ × Phase => evalV p (zeta q.2) :=
    ((continuous_const.mul ((cont_zpow _).comp continuous_snd)).add
      (continuous_const.mul ((cont_zpow _).comp continuous_snd))).add
      (continuous_const.mul ((cont_zpow _).comp continuous_snd))
  exact ((cont_evalL L2 _ hu).add (cont_evalL L1 _ hv)).add
    ((Complex.continuous_ofReal.comp continuous_fst).mul (cont_evalL L2 _ hv))

noncomputable def phaseNum (t : ℝ) (q : Phase) : ℂ :=
  ((phaseY q:ℂ)+barPoly t (zeta q))*multi t (zeta q)-qPoly t (zeta q)
theorem phase_gap : ∃ t : ℝ, 0 < t ∧ ∀ q : Phase,
    multi t (zeta q) ≠ 0 ∧ phaseNum t q ≠ 0 := by
  have H := perturbation_gap phaseY (fun q => (zeta q).re) phaseB phaseC
    (fun q => multi q.1 (zeta q.2)) (fun q => errPoly q.1 (zeta q.2)) eval₂
    cont_y (Complex.continuous_re.comp cont_zeta) cont_b cont_c cont_multi cont_err
    (by intro q; simp [multi,fTerms,evalL]) phaseC_zero eval₂_nonreal
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,Ht⟩ := (hh.and H).exists
  refine ⟨t,ht,fun q => ⟨(Ht q).1,?_⟩⟩
  have hid := residual_identity t (zeta q) (zeta_ne q)
  apply ne_of_eq_of_ne _ (Ht q).2
  unfold phaseNum
  linear_combination -hid + multi t (zeta q) * phase_identity t q

end X1Strip
namespace X1Strip

open Set MeasureTheory Filter Complex
open scoped Topology Interval ComplexConjugate

/- Horizontal contour translation gives the two projection formulas tested against any decaying holomorphic function. -/
noncomputable def mode (p : ℝ) (w : ℂ) : ℂ := Complex.exp ((p:ℂ)*I*w)
theorem mode_add (p q : ℝ) (w : ℂ) : mode (p+q) w = mode p w*mode q w := by
  simp [mode,add_mul,Complex.exp_add]
theorem mode_ne (p : ℝ) (w : ℂ) : mode p w ≠ 0 := Complex.exp_ne_zero _
theorem mode_int (p : ℤ) (w : ℂ) : mode p w = mode 1 w^p := by
  rw [mode,mode,← Complex.exp_int_mul]
  push_cast
  congr 1
  ring
theorem mode_norm (p : ℝ) (w : ℂ) :
    ‖mode p w‖ = Real.exp (-p*w.im) := by simp [mode,Complex.norm_exp,Complex.mul_re]
theorem mode_bound (p : ℝ) {w : ℂ} (hw : w ∈ band) :
    ‖mode p w‖ ≤ Real.exp (2*|p|) := by
  rw [mode_norm,Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (abs_le.mpr hw) (abs_nonneg p)
  calc
    -p*w.im ≤ |(-p)*w.im| := le_abs_self _
    _ ≤ _ := by simpa [abs_mul,mul_comm] using h

theorem mode_one_phase (w : ℂ) (hw : w ∈ band) :
    mode 1 w = zeta (⟨w.im,hw⟩,Circle.exp w.re) := by
  simp only [mode,zeta,phaseY,Complex.ofReal_one,one_mul,Circle.coe_exp,Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

theorem mass_integral (p : ℝ) :
    (∫ y in (-2:ℝ)..2, Real.exp (-2*p*y)) = mass p := by
  have h := intervalIntegral.integral_comp_sub_right (fun y : ℝ => Real.exp (-2*p*y))
    (a:=0) (b:=4) 2
  rw [show (0:ℝ)-2 = -2 by norm_num,show (4:ℝ)-2 = 2 by norm_num] at h
  rw [← h,mass,mom]
  simp only [pow_zero,one_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

theorem mean_integral (p : ℝ) :
    (∫ y in (-2:ℝ)..2, y*Real.exp (-2*p*y)) = mean p * mass p := by
  have h := intervalIntegral.integral_comp_sub_right (fun y : ℝ => y*Real.exp (-2*p*y))
    (a:=0) (b:=4) 2
  rw [show (0:ℝ)-2 = -2 by norm_num,show (4:ℝ)-2 = 2 by norm_num] at h
  rw [← h]
  have e (t : ℝ) : (t-2)*Real.exp (-2*p*(t-2)) =
      Real.exp (4*p) * (t*Real.exp (-2*p*t)-2*Real.exp (-2*p*t)) := by
    rw [show -2*p*(t-2) = 4*p+(-2*p*t) by ring,Real.exp_add]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul]
  · have H0 : (∫ y in (0:ℝ)..4, Real.exp (-2*p*y)) = mom 0 p := by simp only [mom,pow_zero,one_mul]
    have H1 : (∫ y in (0:ℝ)..4, y*Real.exp (-2*p*y)) = mom 1 p := by simp only [mom,pow_one]
    rw [H1,H0,mean,height,mass]
    field_simp [(mom_pos p).ne']
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem plane_chart (v : ℝ × ℝ) :
    Complex.measurableEquivRealProd.symm v = xy v.1 v.2 := by
  apply Complex.ext <;> simp only [xy_re,xy_im] <;> rfl
theorem preimage_strip : Complex.measurableEquivRealProd.symm ⁻¹' strip =
    (univ : Set ℝ) ×ˢ Ioo (-2:ℝ) 2 := by
  ext v
  simp [strip]

theorem decay_strip : IntegrableOn (fun w : ℂ => decay w.re) strip := by
  rw [← (Complex.volume_preserving_equiv_real_prod.symm _).integrableOn_comp_preimage
    (MeasurableEquiv.measurableEmbedding _),preimage_strip]
  simp only [Function.comp_def,plane_chart,xy_re,IntegrableOn,Measure.volume_eq_prod,
    ← Measure.prod_restrict,Measure.restrict_univ]
  exact decay_int.comp_fst _

theorem integrable_strip_bound {E : Type*} [NormedAddCommGroup E] {F : ℂ → E}
    (hc : ContinuousOn F strip) (K : ℝ) (hb : ∀ w ∈ strip, ‖F w‖ ≤ K*decay w.re) :
    IntegrableOn F strip := by
  apply (decay_strip.const_mul K).mono' (hc.aestronglyMeasurable open_strip.measurableSet)
  filter_upwards [ae_restrict_mem (μ:=volume) open_strip.measurableSet] with w hw using hb w hw

theorem strip_slice {F : ℂ → ℂ} (hF : IntegrableOn F strip) :
    (∫ w in strip, F w) = ∫ y in (-2:ℝ)..2, ∫ x : ℝ, F (xy x y) := by
  have H := (Complex.volume_preserving_equiv_real_prod.symm _).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) F strip
  rw [← (Complex.volume_preserving_equiv_real_prod.symm _).integrableOn_comp_preimage
    (MeasurableEquiv.measurableEmbedding _),preimage_strip] at hF
  rw [preimage_strip] at H
  rw [← H,intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2),integral_Ioc_eq_integral_Ioo]
  simp only [Function.comp_def,plane_chart,Measure.volume_eq_prod] at hF ⊢
  rw [← setIntegral_prod_swap]
  simpa [Function.comp_def] using! (setIntegral_prod _ hF.swap)

noncomputable def pair (g A : ℂ → ℂ) : ℂ := ∫ w in strip, A w * star (g w)

structure Test (g : ℂ → ℂ) : Prop where
  diff : ∀ w ∈ band, DifferentiableAt ℂ g w
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ band, ‖g w‖ ≤ K*decay w.re

theorem Test.cont {g : ℂ → ℂ} (h : Test g) : ContinuousOn g strip :=
  fun w hw => (h.diff w (band_of_strip hw)).continuousAt.continuousWithinAt

noncomputable def row (q : ℝ) (g : ℂ → ℂ) : ℂ :=
  star (∫ x : ℝ, mode (-q) (xy x (-2))*g (xy x (-2)))

theorem row_eq (q : ℝ) {g : ℂ → ℂ} (hg : Test g) {y : ℝ} (hy : y ∈ Icc (-2:ℝ) 2) :
    (∫ x : ℝ, star (mode (-q) (xy x y)*g (xy x y))) = row q g := by
  obtain ⟨K,hK,hgK⟩ := hg.bound
  simp only [Complex.star_def,row,integral_conj]
  apply congrArg
  apply horizontal_shift (fun w => mode (-q) w*g w) (Real.exp (2*|(-q)|)*K)
  · intro w hw
    exact (by unfold mode; fun_prop : DifferentiableAt ℂ (mode (-q)) w).mul (hg.diff w hw)
  · intro x y hy
    have hw : xy x y ∈ band := by simpa [band] using hy
    rw [norm_mul,mul_assoc]
    have H := mul_le_mul (mode_bound (-q) hw) (hgK _ hw) (norm_nonneg _) (Real.exp_pos _).le
    simpa only [xy_re] using H
  · exact hy

theorem fundamental_row (p j : ℝ) (w : ℂ) :
    star (mode j w)*mode p w =
      (Real.exp (-2*p*w.im):ℂ)*star (mode (-(p-j)) w) := by
  simp only [mode,Complex.star_def,← Complex.exp_conj,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem fiber_pair (p j : ℝ) (a : ℝ → ℝ) (ca : Continuous a)
    {g : ℂ → ℂ} (hg : Test g) :
    pair g (fun w => (a w.im:ℂ)*star (mode j w)*mode p w) =
    (↑(∫ y in (-2:ℝ)..2, a y*Real.exp (-2*p*y)):ℂ)*row (p-j) g := by
  have hb := (isCompact_Icc (a:=(-2:ℝ)) (b:=2)).exists_bound_of_continuousOn ca.continuousOn
  obtain ⟨A,hA⟩ := hb
  obtain ⟨K,hK,hgK⟩ := hg.bound
  unfold pair
  rw [strip_slice]
  · rw [← intervalIntegral.integral_ofReal,← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' : y ∈ Icc (-2:ℝ) 2 := by simpa [uIcc_of_le (by norm_num : (-2:ℝ) ≤ 2)] using hy
    dsimp only
    rw [← row_eq (p-j) hg hy',← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [xy_im,Complex.ofReal_mul,star_mul']
    have H := fundamental_row p j (xy x y)
    rw [xy_im] at H
    linear_combination (a y:ℂ)*star (g (xy x y))*H
  · have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by norm_num))
    refine integrable_strip_bound ?_ (A*Real.exp (2*|j|)*Real.exp (2*|p|)*K) ?_
    · apply ContinuousOn.mul _ hg.cont.star
      exact ((((Complex.continuous_ofReal.comp (ca.comp Complex.continuous_im)).mul
        (by unfold mode; fun_prop)).mul (by unfold mode; fun_prop))).continuousOn
    · intro w hw
      have h := band_of_strip hw
      simp only [norm_mul,norm_star,Complex.norm_real]
      calc
        _ ≤ A * Real.exp (2*|j|) * Real.exp (2*|p|) * (K*decay w.re) :=
          mul_le_mul (mul_le_mul (mul_le_mul (hA _ h) (mode_bound j h) (norm_nonneg _) hA0)
            (mode_bound p h) (norm_nonneg _) (by positivity)) (hgK _ h) (norm_nonneg _) (by positivity)
        _ = _ := by ring

theorem pure_pair (p : ℝ) {g : ℂ → ℂ} (hg : Test g) :
    pair g (mode p) = (mass p:ℂ)*row p g := by
  have m0 (w : ℂ) : mode 0 w = 1 := by simp [mode]
  simpa only [m0,star_one,Complex.ofReal_one,one_mul,sub_zero,mass_integral] using fiber_pair p 0 (fun _ => 1) continuous_const hg

theorem height_pair (p : ℝ) {g : ℂ → ℂ} (hg : Test g) :
    pair g (fun w => (w.im:ℂ)*mode p w) = (mean p:ℂ)*pair g (mode p) := by
  rw [pure_pair p hg]
  have H := fiber_pair p 0 id continuous_id hg
  have m0 (w : ℂ) : mode 0 w = 1 := by simp [mode]
  simp only [id_eq,m0,star_one,mul_one,sub_zero] at H
  rw [mean_integral,Complex.ofReal_mul,mul_assoc] at H
  exact H

theorem anti_pair (p j : ℝ) {g : ℂ → ℂ} (hg : Test g) :
    pair g (fun w => star (mode j w)*mode p w) = (weight j p:ℂ)*pair g (mode (p-j)) := by
  rw [pure_pair _ hg]
  have H := fiber_pair p j (fun _ => 1) continuous_const hg
  simp only [Complex.ofReal_one,one_mul,mass_integral] at H
  rw [H,weight]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (mass_pos (p-j)).ne']

end X1Strip


open Set MeasureTheory Filter Metric Complex
open scoped Topology Interval

namespace X1Strip

/- The holomorphic window has no zeros and integration by parts controls perturbations relative to its size. -/
noncomputable def packet (z : ℂ) (m : ℝ → ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, Complex.exp (-z*(t:ℂ))*m t

noncomputable def window (z : ℂ) : ℂ := packet z (fun _ => 1)

theorem window_formula {z : ℂ} (hz : 0 < z.re) : window z = (1-Complex.exp (-z))/z := by
  have hn : z ≠ 0 := fun he => (ne_of_gt hz) (congrArg Complex.re he)
  simp only [window,packet,mul_one,integral_exp_mul_complex (neg_ne_zero.mpr hn),Complex.ofReal_zero,Complex.ofReal_one,mul_one,mul_zero,Complex.exp_zero]
  ring

theorem window_lower {z : ℂ} (hz : 1/2 ≤ z.re) :
    1-Real.exp (-1/2) ≤ ‖z‖ * ‖window z‖ := by
  have hp : 0 < z.re := by linarith
  have hn : z ≠ 0 := fun he => (ne_of_gt hp) (congrArg Complex.re he)
  rw [window_formula hp,norm_div,show ‖z‖*(‖1-Complex.exp (-z)‖/‖z‖) = ‖1-Complex.exp (-z)‖ by field_simp]
  have h : ‖Complex.exp (-z)‖ ≤ Real.exp (-1/2) := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_exp]
    linarith
  have H := norm_sub_norm_le (1:ℂ) (Complex.exp (-z))
  simpa using (show ‖(1:ℂ)‖ - Real.exp (-1/2) ≤ _ by linarith)

theorem window_ne {z : ℂ} (hz : 1/2 ≤ z.re) : window z ≠ 0 := by
  intro h
  have H := window_lower hz
  rw [h,norm_zero,mul_zero] at H
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)/2 < 0)]

theorem packet_ibp (z : ℂ) (m d : ℝ → ℂ) (hd : ∀ t, HasDerivAt m (d t) t) (hc : Continuous d) :
    z * packet z m = m 0 - Complex.exp (-z)*m 1 + packet z d := by
  let e := fun t : ℝ => Complex.exp (-z*(t:ℂ))
  have de (t : ℝ) : HasDerivAt e ((-z)*e t) t := by
    dsimp [e]
    simpa [mul_comm] using! ((Complex.hasDerivAt_exp (-z*t)).comp (t:ℂ)
      ((hasDerivAt_id (t:ℂ)).const_mul (-z))).comp_ofReal
  have ce : Continuous e := continuous_iff_continuousAt.mpr fun t => (de t).continuousAt
  have cm : Continuous m := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=(0:ℝ)) (b:=1)
    (fun t _ => hd t) (fun t _ => de t) (hc.intervalIntegrable 0 1)
    ((continuous_const.mul ce).intervalIntegrable 0 1)
  have heq : (fun x => m x * (-z * e x)) = fun x => -z * (e x*m x) := by
    funext x
    ring
  rw [heq, intervalIntegral.integral_const_mul] at H
  simp only [mul_comm (d _) (e _)] at H
  dsimp [e] at H
  simp only [mul_one,mul_zero,Complex.exp_zero] at H
  unfold packet
  linear_combination -H

theorem exp_weight_le {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (-z*(t:ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp,Real.exp_le_one_iff]
  simpa using (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) ht)

theorem packet_bound {z : ℂ} (hz : 0 ≤ z.re) {m : ℝ → ℂ} {B : ℝ}
    (hm : ∀ t ∈ Icc (0:ℝ) 1, ‖m t‖ ≤ B) : ‖packet z m‖ ≤ B := by
  unfold packet
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (f:=fun t : ℝ => Complex.exp (-z*(t:ℂ))*m t) (C:=B) (fun t ht => by
      have hh : t ∈ Ioc (0:ℝ) 1 := by simpa [uIoc_of_le zero_le_one] using ht
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (exp_weight_le hz hh.1.le) (norm_nonneg _)).trans
        (by simpa using hm t ⟨hh.1.le,hh.2⟩))
  simpa using H

theorem packet_relative_error {z : ℂ} (hz : 1/2 ≤ z.re) (m d : ℝ → ℂ)
    (hd : ∀ t, HasDerivAt m (d t) t) (hc : Continuous d) (hm : m 0 = 0)
    (B : ℝ) (hb : ‖m 1‖ ≤ B) (hB : ∀ t ∈ Icc (0:ℝ) 1, ‖d t‖ ≤ B) :
    ‖packet z m‖ ≤ (2*B/(1-Real.exp (-1/2)))*‖window z‖ := by
  have pos : 0 < 1-Real.exp (-1/2) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)/2 < 0)]
  have nr : 0 < ‖z‖ := norm_pos_iff.mpr (fun he => by subst z; norm_num at hz)
  have hz0 : 0 ≤ z.re := by linarith
  have hp : ‖z‖*‖packet z m‖ ≤ 2*B := by
    rw [← norm_mul,packet_ibp z m d hd hc,hm,zero_sub]
    apply (norm_add_le _ _).trans
    rw [norm_neg,norm_mul]
    have h0 : ‖Complex.exp (-z)‖ ≤ 1 := by
      simpa using exp_weight_le hz0 (t:=1) zero_le_one
    nlinarith [packet_bound hz0 hB,mul_le_mul_of_nonneg_right h0 (norm_nonneg (m 1))]
  have H := window_lower hz
  calc
    ‖packet z m‖ ≤ (2*B) / ‖z‖ := (le_div_iff₀ nr).mpr (by linarith)
    _ ≤ (2*B/(1-Real.exp (-1/2)))*‖window z‖ := by
      rw [div_le_iff₀ nr, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ pos]
      have := mul_le_mul_of_nonneg_left H (show 0 ≤ 2*B by linarith [norm_nonneg (m 1)])
      linarith

end X1Strip
namespace X1Strip

open Set MeasureTheory Filter Complex
open scoped Topology Interval ComplexConjugate

/- A continuously differentiable coefficient varies uniformly little in a window of narrow frequency width. -/
def SmoothR (k : ℝ → ℝ) : Prop :=
  ∃ d : ℝ → ℝ, Continuous d ∧ ∀ x, HasDerivAt k (d x) x

theorem SmoothR.cont {k : ℝ → ℝ} (h : SmoothR k) : Continuous k := by
  obtain ⟨d,hd,h⟩ := h
  exact continuous_iff_continuousAt.mpr fun x => (h x).continuousAt

theorem smooth_mass : SmoothR mass := by
  let d := fun p : ℝ => (4*Real.exp (4*p))*mom 0 p + Real.exp (4*p)*(-2*mom 1 p)
  refine ⟨d,?_,?_⟩
  · have h0 := cont_mom 0
    have h1 := cont_mom 1
    dsimp only [d]
    fun_prop
  · intro x
    have de := (((hasDerivAt_id x).const_mul (4:ℝ)).exp).mul (mom_deriv 0 x)
    change HasDerivAt (fun p : ℝ => Real.exp (4*p)*mom 0 p) (d x) x
    convert! de using 1 ; try rfl
    dsimp [d]
    ring

theorem smooth_mean : SmoothR mean := by
  refine ⟨_,?_,fun x => (height_deriv x).sub_const 2⟩
  have h0 := cont_mom 0
  have h1 := cont_mom 1
  have h2 := cont_mom 2
  fun_prop (disch := intro p; exact pow_ne_zero 2 (mom_pos p).ne')

theorem smooth_weight (j : ℝ) : SmoothR (weight j) := by
  obtain ⟨d,hd,hm⟩ := smooth_mass
  let dm := fun p : ℝ =>
    (d p*mass (p-j)-mass p*d (p-j))/(mass (p-j))^2
  have cm := smooth_mass.cont
  refine ⟨dm,?_,?_⟩
  · dsimp only [dm]
    fun_prop (disch := intro x; exact pow_ne_zero 2 (mass_pos _).ne')
  · intro p
    have D : HasDerivAt (fun x : ℝ => mass (x-j)) (d (p-j)) p := by
      simpa [Function.comp_def] using! (hm (p-j)).comp p ((hasDerivAt_id p).sub_const j)
    exact (hm p).div D (mass_pos _).ne'

theorem packet_diff (m : ℝ → ℂ) (cm : Continuous m) :
    Differentiable ℂ (fun z => packet z m) := by
  intro z
  let F := fun (z : ℂ) (v : ℝ) => Complex.exp (-z*(v:ℂ))*m v
  let D := fun (z : ℂ) (v : ℝ) => ((-(v:ℂ))*Complex.exp (-z*(v:ℂ)))*m v
  apply (diff_compact_integral (K:=ℂ) (E:=ℂ) 0 1 zero_le_one F D
    (by dsimp [F]; fun_prop) (by dsimp [D]; fun_prop) _ z).differentiableAt
  intro a v
  have h := ((Complex.hasDerivAt_exp _).comp a (((hasDerivAt_id a).neg).mul_const (v:ℂ))).mul_const (m v)
  simpa [D,F,Function.comp_def,mul_comm,mul_left_comm] using! h

theorem packet_approx {k : ℝ → ℝ} (hk : SmoothR k) (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc (0:ℝ) 1, ∀ z : ℂ, 1/2 ≤ z.re →
      ‖packet z (fun v => (k (p+h*v):ℂ)) - (k p:ℂ)*window z‖ ≤ C*h*‖window z‖ := by
  obtain ⟨d,cd,hd⟩ := hk
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=p) (b:=p+1)).exists_bound_of_continuousOn cd.continuousOn
  have bpos : 0 ≤ B := (norm_nonneg (d p)).trans (hB p ⟨le_rfl,by linarith⟩)
  have dpos : 0 < 1-Real.exp (-1/2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨2*B/(1-Real.exp (-1/2)),by positivity,?_⟩
  intro h hh z hz
  let m := fun v : ℝ => ((k (p+h*v):ℝ):ℂ)-(k p:ℂ)
  let D := fun v : ℝ => ((d (p+h*v)*h:ℝ):ℂ)
  have md (v : ℝ) : HasDerivAt m (D v) v := by
    have h1 := (hd (p+h*v)).comp v (((hasDerivAt_id v).const_mul h).const_add p)
    simpa [Function.comp_def,D,m] using! (h1.ofReal_comp.sub_const (k p:ℂ))
  have cd' : Continuous D := by dsimp [D]; fun_prop
  have m0 : m 0 = 0 := by simp [m]
  have bd (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : ‖D v‖ ≤ B*h := by
    simp only [D,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hh.1]
    apply mul_le_mul_of_nonneg_right _ hh.1
    exact hB _ ⟨by nlinarith [mul_nonneg hh.1 hv.1],by nlinarith [mul_le_mul hh.2 hv.2 hv.1 zero_le_one]⟩
  have bm : ‖m 1‖ ≤ B*h := by
    simpa [m0] using norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun v _ => (md v).hasDerivWithinAt) (fun v hv => bd v (Ico_subset_Icc_self hv))
  have est := packet_relative_error hz m D md cd' m0 (B*h) bm bd
  have he : packet z m = packet z (fun v => (k (p+h*v):ℂ)) - (k p:ℂ)*window z := by
    unfold packet window
    dsimp [m,packet]
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub,intervalIntegral.integral_mul_const]
    · simp [mul_comm]
    · apply Continuous.intervalIntegrable
      have ck := continuous_iff_continuousAt.mpr (fun v => (hd v).continuousAt)
      fun_prop
    · apply Continuous.intervalIntegrable
      fun_prop
  rw [← he]
  convert est using 1 ; ring

noncomputable def zw (h : ℝ) (w : ℂ) := 1-I*(h:ℂ)*w
theorem zw_re (h : ℝ) (w : ℂ) : (zw h w).re = 1+h*w.im := by
  simp [zw,Complex.mul_re,Complex.mul_im]
theorem zw_im (h : ℝ) (w : ℂ) : (zw h w).im = -h*w.re := by
  simp [zw,Complex.mul_re,Complex.mul_im]
theorem zw_half {h : ℝ} (hp : 0 ≤ h) (hh : h ≤ 1/4) {w : ℂ}
    (hw : -2 ≤ w.im) : 1/2 ≤ (zw h w).re := by
  rw [zw_re]
  nlinarith [mul_nonneg hp (show 0 ≤ w.im+2 by linarith)]

theorem window_sq_bound {h : ℝ} (hh : 0 < h) (hhi : h ≤ 1/4) {w : ℂ} (hw : -2 ≤ w.im) :
    ‖window (zw h w)‖^2 ≤ (4/h^2)*(1+w.re^2)⁻¹ := by
  let z := zw h w
  have hr : 1/2 ≤ z.re := zw_half hh.le hhi hw
  have hz : 0 < z.re := by linarith
  have nn : ‖1-Complex.exp (-z)‖ ≤ 2 := by
    have h := norm_sub_le (1:ℂ) (Complex.exp (-z))
    have he : ‖Complex.exp (-z)‖ ≤ 1 := by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr (by simpa using hz.le)
    simpa using (show ‖(1:ℂ)-Complex.exp (-z)‖ ≤ 2 by simpa using (by linarith [norm_one (α:=ℂ)] : ‖(1:ℂ)-Complex.exp (-z)‖ ≤ 2))
  have loc : h^2*(1+w.re^2) ≤ ‖z‖^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,show z.im = -h*w.re from zw_im h w]
    nlinarith [mul_self_le_mul_self hh.le (by linarith : h ≤ z.re)]
  rw [window_formula hz,norm_div,div_pow]
  have nz : 0 < ‖z‖^2 := by nlinarith [mul_pos (sq_pos_of_pos hh) (show 0 < 1+w.re^2 by positivity)]
  have pos : 0 < 1+w.re^2 := by positivity
  rw [div_le_iff₀ nz,← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ pos]
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hh)]
  have h1 := mul_self_le_mul_self (norm_nonneg _) nn
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 pos.le) (sq_nonneg h)]

end X1Strip
namespace X1Strip

open Set MeasureTheory Filter Complex
open scoped Topology Interval ComplexConjugate

/- The bounds in this section justify the applications of Fubini over a compact frequency interval and the infinite strip. -/
structure Family (A : ℝ → ℂ → ℂ) : Prop where
  cont : Continuous (Function.uncurry A)
  bounds : ∃ K : ℝ, 0 ≤ K ∧ ∀ v ∈ Icc (0:ℝ) 1, ∀ w ∈ band, ‖A v w‖ ≤ K

theorem Family.scalar {a : ℝ → ℂ} (hc : Continuous a) : Family (fun v _ => a v) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨hc.comp continuous_fst, C,(norm_nonneg _).trans (hC 0 (by norm_num)),fun v hv w hw => hC v hv⟩

theorem Family.const (a : ℂ) : Family (fun _ _ => a) := Family.scalar continuous_const

theorem Family.y : Family (fun _ w => (w.im:ℂ)) :=
  ⟨Complex.continuous_ofReal.comp (Complex.continuous_im.comp continuous_snd),
    2,by norm_num,fun v hv w hw => by simpa using abs_le.mpr hw⟩

theorem Family.mode {a : ℝ → ℝ} (hc : Continuous a) : Family (fun v => mode (a v)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨?_,Real.exp (2*C),(Real.exp_pos _).le,?_⟩
  · change Continuous (fun q : ℝ × ℂ => Complex.exp ((a q.1:ℂ)*I*q.2))
    fun_prop
  · intro v hv w hw
    exact (mode_bound (a v) hw).trans (Real.exp_le_exp.mpr (by linarith [hC v hv,Real.norm_eq_abs (a v)]))

theorem Family.add {A B : ℝ → ℂ → ℂ} (h : Family A) (k : Family B) :
    Family fun v w => A v w+B v w := by
  obtain ⟨C,hC,bC⟩ := h.bounds
  obtain ⟨D,hD,bD⟩ := k.bounds
  exact ⟨h.cont.add k.cont,C+D,add_nonneg hC hD,fun v hv w hw =>
    (norm_add_le _ _).trans (add_le_add (bC v hv w hw) (bD v hv w hw))⟩

theorem Family.sub {A B : ℝ → ℂ → ℂ} (h : Family A) (k : Family B) :
    Family fun v w => A v w-B v w := by
  obtain ⟨C,hC,bC⟩ := h.bounds
  obtain ⟨D,hD,bD⟩ := k.bounds
  exact ⟨h.cont.sub k.cont,C+D,add_nonneg hC hD,fun v hv w hw =>
    (norm_sub_le _ _).trans (add_le_add (bC v hv w hw) (bD v hv w hw))⟩

theorem Family.mul {A B : ℝ → ℂ → ℂ} (h : Family A) (k : Family B) :
    Family fun v w => A v w*B v w := by
  obtain ⟨C,hC,bC⟩ := h.bounds
  obtain ⟨D,hD,bD⟩ := k.bounds
  refine ⟨h.cont.mul k.cont,C*D,mul_nonneg hC hD,fun v hv w hw => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (bC v hv w hw) (bD v hv w hw) (norm_nonneg _) hC

theorem Family.starred {A : ℝ → ℂ → ℂ} (h : Family A) : Family fun v w => star (A v w) := by
  obtain ⟨C,hC,bC⟩ := h.bounds
  exact ⟨h.cont.star,C,hC,fun v hv w hw => by simpa using bC v hv w hw⟩

theorem Family.eval (L : Laurent) {A : ℤ → ℝ → ℂ → ℂ} (hA : ∀ j, Family (A j)) :
    Family fun v w => evalL L (fun j => A j v w) := by
  induction L with
  | nil => simpa [evalL] using Family.const 0
  | cons a L ih =>
    simpa only [evalL,List.map_cons,List.sum_cons] using ((Family.const a.2).mul (hA a.1)).add ih

theorem Family.fix {A : ℝ → ℂ → ℂ} (h : Family A) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    Family (fun _ w => A v w) := by
  obtain ⟨K,hK,bK⟩ := h.bounds
  exact ⟨h.cont.comp (continuous_const.prodMk continuous_snd),K,hK,fun _ _ => bK v hv⟩

theorem Family.int {A : ℝ → ℂ → ℂ} (hA : Family A) {g : ℂ → ℂ} (hg : Test g)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    IntegrableOn (fun w => A v w*star (g w)) strip := by
  obtain ⟨C,hC,bC⟩ := hA.bounds
  obtain ⟨D,hD,bD⟩ := hg.bound
  apply integrable_strip_bound (((hA.cont.comp (continuous_const.prodMk continuous_id)).continuousOn).mul
    hg.cont.star) (C*D)
  intro w hw
  change ‖A v w*star (g w)‖ ≤ C*D*decay w.re
  rw [norm_mul,norm_star,mul_assoc]
  exact mul_le_mul (bC v hv w (band_of_strip hw)) (bD _ (band_of_strip hw)) (norm_nonneg _) hC

theorem pair_add {A B : ℂ → ℂ} {g : ℂ → ℂ} (hA : IntegrableOn (fun w => A w*star (g w)) strip)
    (hB : IntegrableOn (fun w => B w*star (g w)) strip) :
    pair g (fun w => A w+B w) = pair g A+pair g B := by
  simp only [pair,add_mul,integral_add hA hB]
theorem pair_sub {A B : ℂ → ℂ} {g : ℂ → ℂ} (hA : IntegrableOn (fun w => A w*star (g w)) strip)
    (hB : IntegrableOn (fun w => B w*star (g w)) strip) :
    pair g (fun w => A w-B w) = pair g A-pair g B := by
  simp only [pair,sub_mul,integral_sub hA hB]
theorem pair_cmul (c : ℂ) (A g : ℂ → ℂ) :
    pair g (fun w => c*A w) = c*pair g A := by simp only [pair,mul_assoc,integral_const_mul]

theorem pair_eval (L : Laurent) {A : ℤ → ℂ → ℂ} {g : ℂ → ℂ}
    (hA : ∀ j, Family fun _ w => A j w) (hg : Test g) :
    pair g (fun w => evalL L (fun j => A j w)) = evalL L (fun j => pair g (A j)) := by
  induction L with
  | nil => simp [evalL,pair]
  | cons a L ih =>
    change pair g (fun w => a.2*A a.1 w+evalL L (fun j => A j w)) = a.2*pair g (A a.1)+_
    rw [pair_add (((Family.const a.2).mul (hA a.1)).int hg (v:=0) (by norm_num))
      ((Family.eval L hA).int hg (v:=0) (by norm_num)),pair_cmul,ih]
    rfl

theorem pair_integral {A : ℝ → ℂ → ℂ} {g : ℂ → ℂ} (hA : Family A) (hg : Test g) :
    pair g (fun w => ∫ v in (0:ℝ)..1, A v w) = ∫ v in (0:ℝ)..1, pair g (A v) := by
  simp only [pair,intervalIntegral.integral_of_le zero_le_one,← integral_mul_const]
  apply Eq.symm
  apply integral_integral_swap
  obtain ⟨C,hC,bC⟩ := hA.bounds
  obtain ⟨D,hD,bD⟩ := hg.bound
  have hdec := (decay_strip.const_mul (C*D)).comp_snd (volume.restrict (Ioc (0:ℝ) 1))
  apply hdec.mono'
  · rw [Measure.prod_restrict]
    apply ContinuousOn.aestronglyMeasurable _ (measurableSet_Ioc.prod open_strip.measurableSet)
    exact hA.cont.continuousOn.mul ((hg.cont.comp continuous_snd.continuousOn fun _ m => m.2).star)
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (μ:=volume.prod volume) (measurableSet_Ioc.prod open_strip.measurableSet)] with q hq
    change ‖A q.1 q.2*star (g q.2)‖ ≤ C*D*decay q.2.re
    rw [norm_mul,norm_star,mul_assoc]
    exact mul_le_mul (bC _ (Ioc_subset_Icc_self hq.1) _ (band_of_strip hq.2))
      (bD _ (band_of_strip hq.2)) (norm_nonneg _) hC

theorem ev_mul_right (L : Laurent) (A : ℤ → ℂ) (b : ℂ) :
    evalL L A*b = evalL L (fun k => A k*b) := by
  induction L with
  | nil => simp [evalL]
  | cons a L ih => simpa only [evalL,List.map_cons,List.sum_cons,add_mul,mul_assoc] using congrArg (a.2*(A a.1*b)+·) ih
theorem ev_mul_left (L : Laurent) (A : ℤ → ℂ) (b : ℂ) :
    b*evalL L A = evalL L (fun k => b*A k) := by
  simpa only [mul_comm b] using ev_mul_right L A b

noncomputable def bpoly (b : Laurent) (w : ℂ) := evalL b (fun j => star (mode j w))
noncomputable def fpoly (f : Laurent) (w : ℂ) := evalL f (fun p => mode p w)
noncomputable def qshift (b : Laurent) (p : ℝ) (w : ℂ) :=
  (mean p:ℂ)*mode p w + evalL b (fun j => (weight j p:ℂ)*mode (p-j) w)
noncomputable def qsum (b f : Laurent) (s : ℝ) (w : ℂ) :=
  evalL f (fun p => qshift b (p+s) w)
theorem fam_bpoly (b : Laurent) : Family fun _ w => bpoly b w :=
  Family.eval b (fun j => (Family.mode (a:=fun _ => (j:ℝ)) continuous_const).starred)
theorem fam_fpoly (f : Laurent) : Family fun _ w => fpoly f w :=
  Family.eval f (fun p => Family.mode (a:=fun _ => (p:ℝ)) continuous_const)
theorem fam_qshift (b : Laurent) {a : ℝ → ℝ} (ha : Continuous a) :
    Family fun v w => qshift b (a v) w :=
  ((Family.scalar (Complex.continuous_ofReal.comp (smooth_mean.cont.comp ha))).mul (Family.mode ha)).add
    (Family.eval b fun j => (Family.scalar (Complex.continuous_ofReal.comp ((smooth_weight j).cont.comp ha))).mul
      (Family.mode (ha.sub continuous_const)))
theorem fam_qsum (b f : Laurent) {a : ℝ → ℝ} (ha : Continuous a) :
    Family fun v w => qsum b f (a v) w :=
  Family.eval f fun _p => fam_qshift b (continuous_const.add ha)

theorem qshift_pair {g : ℂ → ℂ} (hg : Test g) (b : Laurent) (p : ℝ) :
    pair g (fun w => ((w.im:ℂ)+bpoly b w)*mode p w) = pair g (qshift b p) := by
  let M := Family.mode (a:=fun _ => p) continuous_const
  have fam (j : ℤ) := (Family.mode (a:=fun _ => (j:ℝ)) continuous_const).starred.mul M
  have fam' (j : ℤ) := (Family.const (weight j p:ℂ)).mul (Family.mode (a:=fun _ => p-j) continuous_const)
  change pair g (fun w => ((w.im:ℂ)+bpoly b w)*mode p w) = pair g (fun w => qshift b p w)
  simp only [add_mul,bpoly,ev_mul_right,qshift]
  rw [pair_add ((Family.y.mul M).int hg (v:=0) (by norm_num)) ((Family.eval b fam).int hg (v:=0) (by norm_num)),
      pair_add (((Family.const _).mul M).int hg (v:=0) (by norm_num)) ((Family.eval b fam').int hg (v:=0) (by norm_num)),
      pair_cmul,height_pair p hg,pair_eval b fam hg,pair_eval b fam' hg]
  simp_rw [anti_pair _ _ hg,pair_cmul]

theorem qsum_pair {g : ℂ → ℂ} (hg : Test g) (b f : Laurent) (s : ℝ) :
    pair g (fun w => ((w.im:ℂ)+bpoly b w)*(fpoly f w*mode s w)) = pair g (qsum b f s) := by
  have hm (p : ℤ) := Family.mode (a:=fun _ => (p:ℝ)+s) continuous_const
  have hf (p : ℤ) := (Family.y.add (fam_bpoly b)).mul (hm p)
  have hq (p : ℤ) := fam_qshift b (a:=fun _ => (p:ℝ)+s) continuous_const
  change pair g (fun w => ((w.im:ℂ)+bpoly b w)*(fpoly f w*mode s w)) = pair g (fun w => qsum b f s w)
  simp only [fpoly,ev_mul_right,← mode_add,ev_mul_left,qsum]
  rw [pair_eval f hf hg,pair_eval f hq hg]
  simp_rw [qshift_pair hg]

end X1Strip
namespace X1Strip

open Set MeasureTheory Filter Complex
open scoped Topology Interval ComplexConjugate

/- Superpose the finite Fourier coefficients and form the exact null pairing. -/
noncomputable def wm (h : ℝ) (k : ℝ → ℝ) (p r : ℝ) (w : ℂ) :=
  mode r w*packet (zw h w) (fun v => (k (p+h*v):ℂ))
noncomputable def wq (h : ℝ) (b : Laurent) (p : ℝ) (w : ℂ) :=
  wm h mean p p w + evalL b (fun j => wm h (weight j) p (p-j) w)
noncomputable def wsum (h : ℝ) (b f : Laurent) (w : ℂ) :=
  evalL f (fun p => wq h b p w)

def Approx (F : ℝ → ℂ → ℂ) (A : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc (0:ℝ) (1/4), ∀ w ∈ band,
    ‖F h w - A w*window (zw h w)‖ ≤ C*h*‖window (zw h w)‖

theorem Approx.wm {k : ℝ → ℝ} (hk : SmoothR k) (p r : ℝ) :
    Approx (fun h => wm h k p r) (fun w => (k p:ℂ)*mode r w) := by
  obtain ⟨C,hC,HC⟩ := packet_approx hk p
  refine ⟨Real.exp (2*|r|)*C,mul_nonneg (Real.exp_pos _).le hC,?_⟩
  intro h hh w hw
  have H := HC h ⟨hh.1,by linarith [hh.2]⟩ (zw h w) (zw_half hh.1 hh.2 hw.1)
  dsimp [X1Strip.wm]
  rw [show mode r w * packet (zw h w) (fun v => (k (p+h*v):ℂ)) -
    (k p:ℂ)*mode r w*window (zw h w) =
    mode r w*(packet (zw h w) (fun v => (k (p+h*v):ℂ))-(k p:ℂ)*window (zw h w)) by ring,norm_mul]
  calc
    _ ≤ Real.exp (2*|r|)*(C*h*‖window (zw h w)‖) :=
      mul_le_mul (mode_bound r hw) H (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

theorem Approx.add {F G : ℝ → ℂ → ℂ} {A B : ℂ → ℂ} (hF : Approx F A) (hG : Approx G B) :
    Approx (fun h w => F h w+G h w) (fun w => A w+B w) := by
  obtain ⟨C,hC,HC⟩ := hF
  obtain ⟨D,hD,HD⟩ := hG
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro h hh w hw
  rw [show F h w+G h w-(A w+B w)*window (zw h w) =
    (F h w-A w*window (zw h w))+(G h w-B w*window (zw h w)) by ring]
  exact (norm_add_le _ _).trans (by linarith [HC h hh w hw,HD h hh w hw])

theorem Approx.cmul {F : ℝ → ℂ → ℂ} {A : ℂ → ℂ} (hF : Approx F A) (c : ℂ) :
    Approx (fun h w => c*F h w) (fun w => c*A w) := by
  obtain ⟨C,hC,H⟩ := hF
  refine ⟨‖c‖*C,mul_nonneg (norm_nonneg _) hC,?_⟩
  intro h hh w hw
  rw [mul_assoc,← mul_sub,norm_mul]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (H h hh w hw) (norm_nonneg c)

theorem Approx.eval (L : Laurent) {F : ℤ → ℝ → ℂ → ℂ} {A : ℤ → ℂ → ℂ}
    (h : ∀ j, Approx (F j) (A j)) :
    Approx (fun v w => evalL L (fun j => F j v w)) (fun w => evalL L (fun j => A j w)) := by
  induction L with
  | nil => refine ⟨0,le_rfl,?_⟩; simp [evalL]
  | cons a L ih =>
    simpa only [evalL,List.map_cons,List.sum_cons] using ((h a.1).cmul a.2).add ih

theorem approx_sum (b f : Laurent) :
    Approx (fun h => wsum h b f) (qsum b f 0) := by
  apply Approx.eval f
  intro p
  simp only [add_zero]
  exact (Approx.wm smooth_mean p p).add (Approx.eval b fun j => Approx.wm (smooth_weight j) p (p-j))

theorem wmode_diff (h : ℝ) {k : ℝ → ℝ} (hk : Continuous k) (p r : ℝ) :
    Differentiable ℂ (wm h k p r) := by
  have cv : Continuous fun v : ℝ => (k (p+h*v):ℂ) := by fun_prop
  exact (by unfold mode; fun_prop : Differentiable ℂ (mode r)).mul
    ((packet_diff _ cv).comp (by unfold zw; fun_prop))

theorem diff_eval (L : Laurent) {A : ℤ → ℂ → ℂ} (hA : ∀ j, Differentiable ℂ (A j)) :
    Differentiable ℂ (fun w => evalL L (fun j => A j w)) := by
  induction L with
  | nil =>
    change Differentiable ℂ (fun _ : ℂ => (0 : ℂ))
    exact differentiable_const _
  | cons a L ih =>
    simpa only [evalL,List.map_cons,List.sum_cons] using! ((hA a.1).const_mul a.2).add ih

theorem wsum_diff (h : ℝ) (b f : Laurent) : Differentiable ℂ (wsum h b f) :=
  diff_eval f fun p => (wmode_diff h smooth_mean.cont p p).add
    (diff_eval b fun j => wmode_diff h (smooth_weight j).cont p (p-j))

theorem fpoly_diff (f : Laurent) : Differentiable ℂ (fpoly f) :=
  diff_eval f fun p => by unfold mode; fun_prop
noncomputable def bhol (b : Laurent) (w : ℂ) := evalL (b.map fun a => (a.1,star a.2)) (fun j => mode j w)
theorem bhol_diff (b : Laurent) : Differentiable ℂ (bhol b) := fpoly_diff _
theorem bhol_star (b : Laurent) (w : ℂ) : star (bhol b w) = bpoly b w := by
  induction b with
  | nil => simp [bhol,bpoly,evalL]
  | cons a b ih =>
    simp only [bhol,bpoly,evalL,List.map_cons,List.sum_cons,star_add,star_mul',star_star] at ih ⊢
    rw [ih,mul_comm]

theorem zw_exp (h v : ℝ) (w : ℂ) :
    Complex.exp (-zw h w*(v:ℂ)) = (Real.exp (-v):ℂ)*mode (h*v) w := by
  rw [Complex.ofReal_exp,mode,← Complex.exp_add]
  congr 1
  unfold zw
  push_cast
  ring

theorem wm_int (h : ℝ) (k : ℝ → ℝ) (p r : ℝ) (w : ℂ) :
    wm h k p r w = ∫ v in (0:ℝ)..1, (Real.exp (-v):ℂ)*((k (p+h*v):ℂ)*mode (r+h*v) w) := by
  unfold wm packet
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  simp only [zw_exp,mode_add]
  ring

theorem integral_evalL (L : Laurent) {A : ℤ → ℝ → ℂ} (hA : ∀ j, Continuous (A j)) :
    (∫ v in (0:ℝ)..1, evalL L (fun j => A j v)) = evalL L (fun j => ∫ v in (0:ℝ)..1, A j v) := by
  induction L with
  | nil => simp [evalL]
  | cons a L ih =>
    change (∫ v in (0:ℝ)..1, a.2*A a.1 v+evalL L (fun j => A j v)) = a.2*(∫ v in (0:ℝ)..1, A a.1 v)+_
    have hc : IntervalIntegrable (fun v => a.2*A a.1 v) volume 0 1 :=
      ((continuous_const (y:=a.2)).mul (hA a.1)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hc ((cont_evalL L A hA).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul,ih]
    rfl

theorem wsum_int (h : ℝ) (b f : Laurent) (w : ℂ) :
    wsum h b f w = ∫ v in (0:ℝ)..1, (Real.exp (-v):ℂ)*qsum b f (h*v) w := by
  have cv (p : ℝ) := (fam_qshift b (a:=fun v => p+h*v) (by fun_prop)).cont.comp
    (continuous_id.prodMk (continuous_const (y:=w)))
  have cx (p r : ℝ) (k : ℝ → ℝ) (ck : Continuous k) :
      Continuous (fun v : ℝ => (Real.exp (-v):ℂ)*((k (p+h*v):ℂ)*mode (r+h*v) w)) := by
    unfold mode
    fun_prop
  simp only [qsum,ev_mul_left]
  have c0 (p : ℤ) : Continuous (fun v : ℝ => (Real.exp (-v):ℂ)*qshift b (p+h*v) w) :=
    (by fun_prop : Continuous fun v : ℝ => (Real.exp (-v):ℂ)).mul (cv p)
  rw [integral_evalL f c0]
  unfold wsum
  congr 1
  funext p
  simp only [qshift,mul_add,ev_mul_left]
  have he (j : ℤ) (v : ℝ) : (p:ℝ)+h*v-j = (p-j)+h*v := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_add,integral_evalL b (fun j => cx p (p-j) (weight j) (smooth_weight j).cont)]
  · simp only [wq,wm_int]
  · exact (cx p p mean smooth_mean.cont).intervalIntegrable _ _
  · exact (cont_evalL b _ (fun j => cx p (p-j) (weight j) (smooth_weight j).cont)).intervalIntegrable _ _

theorem exact_pair (h : ℝ) (b f : Laurent) {g : ℂ → ℂ} (hg : Test g) :
    pair g (fun w => ((w.im:ℂ)+bpoly b w)*(fpoly f w*window (zw h w))-wsum h b f w) = 0 := by
  let A := fun (v : ℝ) (w : ℂ) => ((w.im:ℂ)+bpoly b w)*(fpoly f w*mode (h*v) w)
  let Q := fun (v : ℝ) (w : ℂ) => qsum b f (h*v) w
  let e := fun v : ℝ => (Real.exp (-v):ℂ)
  have eC : Continuous e := by unfold e; fun_prop
  have hA : Family A := (Family.y.add (fam_bpoly b)).mul ((fam_fpoly f).mul (Family.mode (by fun_prop)))
  have hQ : Family Q := fam_qsum b f (by fun_prop)
  have eq (w : ℂ) :
      ((w.im:ℂ)+bpoly b w)*(fpoly f w*window (zw h w))-wsum h b f w =
        ∫ v in (0:ℝ)..1, e v*(A v w-Q v w) := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub,wsum_int]
    · congr 1
      unfold window packet
      simp only [mul_one,zw_exp,← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v hv
      dsimp [e,A]
      ring
    · exact (eC.mul (hA.cont.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
    · exact (eC.mul (hQ.cont.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
  simp_rw [eq]
  rw [pair_integral ((Family.scalar eC).mul (hA.sub hQ)) hg]
  rw [← intervalIntegral.integral_zero (a:=(0:ℝ)) (b:=1) (E:=ℂ)]
  apply intervalIntegral.integral_congr
  intro v hv
  dsimp only
  have vmem : v ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hv
  rw [pair_cmul,pair_sub (hA.int hg vmem) (hQ.int hg vmem),qsum_pair hg]
  simp [Q]

end X1Strip
namespace X1Strip

open Set MeasureTheory Filter Complex
open scoped Topology ComplexConjugate

/- Transfer the uniform gap to the localized symbol and bound the conformally transformed disk kernels. -/
theorem qpoly_phase (b f : Laurent) (w : ℂ) :
    qsum b f 0 w = evalL f (fun p => qMode b p (mode 1 w)) := by
  unfold qsum qMode qshift
  simp only [add_zero,mode_int,← Int.cast_sub,mode_int]

theorem cont_phase_q (t : ℝ) : Continuous fun q : Phase => qPoly t (zeta q) :=
  cont_evalL (fTerms t) _ fun p => (continuous_const.mul (cont_zpow p)).add
    (cont_evalL (bTerms t) _ fun j => continuous_const.mul (cont_zpow (p-j)))
theorem cont_phase_b (t : ℝ) : Continuous fun q : Phase => barPoly t (zeta q) :=
  cont_evalL (bTerms t) _ fun p => (cont_zpow p).star

theorem compact_bounds {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {F : X → ℂ} (hc : Continuous F) (hn : ∀ x, F x ≠ 0) :
    ∃ δ M : ℝ, 0 < δ ∧ ∀ x, δ ≤ ‖F x‖ ∧ ‖F x‖ ≤ M := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α:=X)) hc.norm.continuousOn
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨‖F x‖,M,norm_pos_iff.mpr (hn x),fun y => ⟨hx (mem_univ y),hM y (mem_univ y)⟩⟩

noncomputable def Fwin (f : Laurent) (h : ℝ) (w : ℂ) := fpoly f w*window (zw h w)
noncomputable def symb (b f : Laurent) (h : ℝ) (w : ℂ) :=
  (w.im:ℂ)+bpoly b w - wsum h b f w/Fwin f h w

noncomputable def periodic (t : ℝ) (q : Phase) :=
  (phaseY q:ℂ)+barPoly t (zeta q)-qPoly t (zeta q)/multi t (zeta q)

theorem cont_multi_fixed (t : ℝ) : Continuous fun q : Phase => multi t (zeta q) :=
  cont_evalL (fTerms t) (fun j q => zeta q^j) cont_zpow

theorem cont_periodic (t : ℝ) (hf : ∀ q, multi t (zeta q) ≠ 0) : Continuous (periodic t) := by
  have cf := cont_multi_fixed t
  exact ((Complex.continuous_ofReal.comp cont_y).add (cont_phase_b t)).sub ((cont_phase_q t).div cf hf)

theorem sub_div_ne {a b c : ℂ} (hc : c ≠ 0) (hn : a*c-b ≠ 0) : a-b/c ≠ 0 :=
  fun he => hn (sub_eq_zero.mpr ((eq_div_iff hc).mp (sub_eq_zero.mp he)))

theorem phase_extrema :
    ∃ t a d M : ℝ, 0 < a ∧ 0 < d ∧ ∀ q : Phase,
      a ≤ ‖multi t (zeta q)‖ ∧ d ≤ ‖periodic t q‖ ∧ ‖periodic t q‖ ≤ M := by
  obtain ⟨t,_,H⟩ := phase_gap
  let : Nonempty Phase := ⟨(⟨0,by norm_num⟩,1)⟩
  have Fc := cont_multi_fixed t
  have Fn (q : Phase) : multi t (zeta q) ≠ 0 := (H q).1
  have Pn (q : Phase) : periodic t q ≠ 0 := by
    change (↑(phaseY q)+barPoly t (zeta q))-qPoly t (zeta q)/multi t (zeta q) ≠ 0
    apply sub_div_ne (Fn q)
    exact (H q).2
  obtain ⟨a,_,ha,hF⟩ := compact_bounds (F:=fun q : Phase => multi t (zeta q)) Fc Fn
  obtain ⟨d,M,hd,hP⟩ := compact_bounds (F:=periodic t) (cont_periodic t Fn) Pn
  exact ⟨t,a,d,M,ha,hd,fun q => ⟨(hF q).1,hP q⟩⟩

theorem fpoly_mode (L : Laurent) (w : ℂ) :
    fpoly L w = evalL L (fun p => mode 1 w^p) := by
  unfold fpoly
  exact congrArg (evalL L) (funext fun p => mode_int p w)

theorem bpoly_mode (L : Laurent) (w : ℂ) :
    bpoly L w = evalL L (fun p => star (mode 1 w^p)) := by
  unfold bpoly
  exact congrArg (evalL L) (funext fun p => congrArg star (mode_int p w))

theorem periodic_gap : ∃ (b f : Laurent) (a d M : ℝ), 0 < a ∧ 0 < d ∧ ∀ w ∈ band,
    a ≤ ‖fpoly f w‖ ∧ d ≤ ‖(w.im:ℂ)+bpoly b w-qsum b f 0 w/fpoly f w‖ ∧
    ‖(w.im:ℂ)+bpoly b w-qsum b f 0 w/fpoly f w‖ ≤ M := by
  obtain ⟨t,a,d,M,ha,hd,H⟩ := phase_extrema
  refine ⟨bTerms t,fTerms t,a,d,M,ha,hd,?_⟩
  intro w hw
  let q : Phase := (⟨w.im,hw⟩,Circle.exp w.re)
  have he : mode 1 w = zeta q := mode_one_phase w hw
  have hx := H q
  rw [fpoly_mode,bpoly_mode,qpoly_phase,he]
  exact hx

theorem stable_symbol :
    ∃ (b f : Laurent) (h δ M : ℝ), 0 < h ∧ h ≤ 1/4 ∧ 0 < δ ∧
      ∀ w ∈ band, fpoly f w ≠ 0 ∧ δ ≤ ‖symb b f h w‖ ∧ ‖symb b f h w‖ ≤ M := by
  obtain ⟨b,f,a,d,M,ha,hd,H⟩ := periodic_gap
  obtain ⟨C,hC,hA⟩ := approx_sum b f
  let h := min (1/4:ℝ) (d*a/(2*(C+1)))
  have hp : 0 < h := lt_min (by norm_num) (by positivity)
  have hi : h ≤ 1/4 := min_le_left _ _
  have hs : C*h ≤ d*a/2 := by
    have h2 : h*(2*(C+1)) ≤ d*a :=
      (le_div_iff₀ (by positivity)).mp (min_le_right (1/4:ℝ) _)
    linarith only [h2,hp]
  refine ⟨b,f,h,d/2,M+d/2,hp,hi,by positivity,?_⟩
  intro w hw
  obtain ⟨lo,ld,up⟩ := H w hw
  let P := (w.im:ℂ)+bpoly b w-qsum b f 0 w/fpoly f w
  have fin : fpoly f w ≠ 0 := norm_pos_iff.mp (ha.trans_le lo)
  have win : window (zw h w) ≠ 0 := window_ne (zw_half hp.le hi hw.1)
  have dif : symb b f h w-P =
      -(wsum h b f w - qsum b f 0 w*window (zw h w))/(fpoly f w*window (zw h w)) := by
    dsimp only [P,symb,Fwin]
    field_simp [fin,win]
    ; ring
  have small : ‖symb b f h w-P‖ ≤ d/2 := by
    rw [dif,norm_div,norm_neg,norm_mul, div_le_iff₀ (mul_pos (norm_pos_iff.mpr fin) (norm_pos_iff.mpr win))]
    apply (hA h ⟨hp.le,hi⟩ w hw).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    linarith only [hs,mul_le_mul_of_nonneg_left lo hd.le]
  have lower := norm_sub_norm_le P (symb b f h w)
  rw [norm_sub_rev P (symb b f h w)] at lower
  have upper := norm_sub_norm_le (symb b f h w) P
  change d ≤ ‖P‖ at ld
  change ‖P‖ ≤ M at up
  exact ⟨fin,by linarith only [lower,small,ld],by linarith only [upper,small,up]⟩

theorem Fwin_diff (f : Laurent) (h : ℝ) : Differentiable ℂ (Fwin f h) :=
  (fpoly_diff f).mul ((packet_diff _ continuous_const).comp (by unfold zw; fun_prop))

theorem Zp_diff {w : ℂ} (hw : w ∈ band) : DifferentiableAt ℂ Zp w := by
  unfold Zp
  have e : Differentiable ℂ expo := by unfold expo; fun_prop
  fun_prop (disch := exact pow_ne_zero _ (eden_ne hw))

theorem expo_norm (w : ℂ) : ‖expo w‖ = Real.exp (scale*w.re) := by
  simp [expo,Complex.norm_exp,Complex.mul_re]

theorem Zp_exp_bound (w : ℂ) (hw : w ∈ band) :
    ‖Zp w‖ ≤ (2*scale)*Real.exp (-scale*|w.re|) := by
  have hE := expo_re_nonneg hw
  have D := norm_plus_one (expo w)
  have dpos := sq_pos_of_pos (norm_pos_iff.mpr (eden_ne hw))
  have epos : 0 < ‖expo w‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have sp := scale_pos
  rw [Zp,norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp,
    show ‖(2:ℂ)‖ = 2 by norm_num,div_le_iff₀ dpos]
  by_cases hx : 0 ≤ w.re
  · rw [abs_of_nonneg hx,neg_mul,Real.exp_neg,← expo_norm]
    have hh : ‖expo w‖^2 ≤ ‖expo w+1‖^2 := by linarith
    calc
      2*scale*‖expo w‖ = (2*scale*‖expo w‖⁻¹)*‖expo w‖^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
  · rw [abs_of_neg (lt_of_not_ge hx),neg_mul_neg,← expo_norm]
    have hh : 1 ≤ ‖expo w+1‖^2 := by nlinarith [sq_nonneg ‖expo w‖]
    simpa using mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*scale*‖expo w‖ by positivity)

theorem exp_to_decay (x : ℝ) :
    Real.exp (-scale*|x|) ≤ (1+2/scale^2)*decay x := by
  have sp := scale_pos
  have n : 0 ≤ scale*|x| := mul_nonneg sp.le (abs_nonneg _)
  have q := Real.quadratic_le_exp_of_nonneg n
  have z : 1 ≤ Real.exp (scale*|x|) := Real.one_le_exp n
  have h : x^2 ≤ (2/scale^2)*Real.exp (scale*|x|) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos sp)]
    nlinarith [sq_abs x]
  rw [neg_mul,Real.exp_neg,decay,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith only [h,z]

noncomputable def kernel (z : ℂ) (w : ℂ) := Zp w/(1-star z*Z w)^2
theorem kernel_den {z w : ℂ} (_hz : z ∈ disc) (hw : w ∈ band) :
    1-‖z‖ ≤ ‖1-star z*Z w‖ := by
  have h := norm_sub_norm_le (1:ℂ) (star z*Z w)
  rw [norm_one,norm_mul,norm_star] at h
  linarith [mul_le_mul_of_nonneg_left (Z_band hw) (norm_nonneg z)]
theorem kernel_ne {z w : ℂ} (hz : z ∈ disc) (hw : w ∈ band) : 1-star z*Z w ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr (disc_norm hz)).trans_le (kernel_den hz hw))

theorem kernel_test {z : ℂ} (hz : z ∈ disc) : Test (kernel z) := by
  have sp := scale_pos
  have hzp := sub_pos.mpr (disc_norm hz)
  refine ⟨fun w hw => ?_, (2*scale*(1+2/scale^2))/(1-‖z‖)^2,by positivity,?_⟩
  · unfold kernel
    exact (Zp_diff hw).div (((differentiableAt_const (c:=(1:ℂ))).sub
      ((Z_deriv hw).differentiableAt.const_mul (star z))).pow 2) (pow_ne_zero _ (kernel_ne hz hw))
  · intro w hw
    rw [kernel,norm_div,norm_pow]
    apply (div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hzp)
      (by nlinarith [kernel_den hz hw, norm_nonneg (1-star z*Z w),
        mul_self_le_mul_self hzp.le (kernel_den hz hw)])).trans
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have bound := mul_le_mul_of_nonneg_left (exp_to_decay w.re) (show 0 ≤ 2*scale by positivity)
    exact (Zp_exp_bound w hw).trans (by simpa only [mul_assoc] using bound)

theorem symb_Fwin {b f : Laurent} {h : ℝ} (hp : 0 < h) (hi : h ≤ 1/4)
    (hf : ∀ w ∈ band, fpoly f w ≠ 0) {w : ℂ} (hw : w ∈ band) :
    symb b f h w*Fwin f h w = ((w.im:ℂ)+bpoly b w)*(fpoly f w*window (zw h w))-wsum h b f w := by
  have nz : Fwin f h w ≠ 0 := mul_ne_zero (hf w hw) (window_ne (zw_half hp.le hi hw.1))
  rw [symb,sub_mul,div_mul_cancel₀ _ nz]
  rfl

end X1Strip
namespace X1Strip

open Set MeasureTheory Filter Complex InnerProductSpace OMA.S_arxiv_2407_02087
open scoped Topology ComplexConjugate

/- Pull back the symbol and null vector to the disk and contradict uniqueness at the zero right-hand side. -/
theorem symb_harm (b f : Laurent) (h : ℝ) (hp : 0 < h) (hi : h ≤ 1/4)
    (hf : ∀ w ∈ band, fpoly f w ≠ 0) :
    HarmonicOnNhd (fun z => symb b f h (W z)) disc := by
  have Wd : DifferentiableOn ℂ W disc := fun z hz => (W_diff hz).differentiableWithinAt
  have Wa : AnalyticOnNhd ℂ W disc := Wd.analyticOnNhd isOpen_ball
  have gD : DifferentiableOn ℂ (fun z => wsum h b f (W z)/Fwin f h (W z)) disc := by
    intro z hz
    have hw := band_of_strip (W_disc hz)
    have nz : Fwin f h (W z) ≠ 0 := mul_ne_zero (hf _ hw) (window_ne (zw_half hp.le hi hw.1))
    exact (((wsum_diff h b f (W z)).comp z (W_diff hz)).div
      ((Fwin_diff f h (W z)).comp z (W_diff hz)) nz).differentiableWithinAt
  intro z hz
  have gA := (gD.analyticOnNhd isOpen_ball z hz).harmonicAt
  have bA := ((bhol_diff b).analyticAt (W z)).comp (Wa z hz)
  have yA := ((Wa z hz).harmonicAt.comp_CLM Complex.imCLM).comp_CLM Complex.ofRealCLM
  have H := (yA.add (bA.harmonicAt.comp_CLM Complex.conjCLE.toContinuousLinearMap)).sub gA
  have hh : (fun z => symb b f h (W z)) =
      (Complex.ofRealCLM ∘ (Complex.imCLM ∘ W) +
      (Complex.conjCLE.toContinuousLinearMap ∘ (bhol b ∘ W))) -
        (fun z => wsum h b f (W z)/Fwin f h (W z)) := by
    funext z
    change _ = (↑(W z).im + star (bhol b (W z)))-_
    rw [bhol_star]
    rfl
  rw [hh]
  exact H

noncomputable def diskFun (f : Laurent) (h : ℝ) : ℂ → ℂ :=
  disc.indicator (fun z => Fwin f h (W z)/Zp (W z))

theorem diskfun_on (f : Laurent) (h : ℝ) {z : ℂ} (hz : z ∈ disc) :
    diskFun f h z = Fwin f h (W z)/Zp (W z) := indicator_of_mem hz _
theorem diskfun_diff (f : Laurent) (h : ℝ) : DifferentiableOn ℂ (diskFun f h) disc := by
  apply DifferentiableOn.congr _ (fun z hz => diskfun_on f h hz)
  intro z hz
  have hw := band_of_strip (W_disc hz)
  exact (((Fwin_diff f h (W z)).comp z (W_diff hz)).div
    ((Zp_diff hw).comp z (W_diff hz)) (Zp_ne hw)).differentiableWithinAt

theorem Fwin_sq (f : Laurent) {h : ℝ} (hp : 0 < h) (hi : h ≤ 1/4) :
    IntegrableOn (fun w => ‖Fwin f h w‖^2) strip := by
  obtain ⟨B,hB,HB⟩ := (fam_fpoly f).bounds
  refine integrable_strip_bound ((Fwin_diff f h).continuous.norm.pow 2).continuousOn
    (B^2*(4/h^2)) ?_
  intro w hw
  have wb := band_of_strip hw
  have hh := HB 0 (by norm_num) w wb
  have hq := window_sq_bound hp hi wb.1
  have h2 : ‖fpoly f w‖^2 ≤ B^2 := by nlinarith [mul_self_le_mul_self (norm_nonneg _) hh]
  rw [Real.norm_of_nonneg (sq_nonneg _),Fwin,norm_mul,mul_pow,mul_assoc]
  exact mul_le_mul h2 hq (sq_nonneg _) (sq_nonneg B)

theorem diskFun_lp (f : Laurent) {h : ℝ} (hp : 0 < h) (hi : h ≤ 1/4) :
    MemLp (diskFun f h) 2 (volume.restrict disc) := by
  apply (memLp_two_iff_integrable_sq_norm
    ((diskfun_diff f h).continuousOn.aestronglyMeasurable isOpen_ball.measurableSet)).mpr
  change IntegrableOn _ disc
  rw [← Z_image,integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume open_strip.measurableSet
    (fun w hw => ((Z_deriv (band_of_strip hw)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) Z_inj]
  apply (Fwin_sq f hp hi).congr_fun _ open_strip.measurableSet
  intro w hw
  have hz := Z_strip hw
  have wb := band_of_strip hw
  dsimp only
  rw [jac_Z wb,abs_of_nonneg (sq_nonneg _),diskfun_on f h hz,W_Z hw,norm_div,smul_eq_mul,div_pow]
  field_simp [norm_ne_zero_iff.mpr (Zp_ne wb)]

noncomputable def member (f : Laurent) {h : ℝ} (hp : 0 < h) (hi : h ≤ 1/4) : Bergman :=
  ⟨diskFun f h,diskfun_diff f h,diskFun_lp f hp hi,fun _z hz => indicator_of_notMem hz _⟩
noncomputable def emptyMember : Bergman :=
  ⟨fun _ => 0,differentiableOn_const 0,MemLp.zero,fun _ _ => rfl⟩

theorem star_jac (z : ℂ) : (↑(‖z‖^2):ℂ) = z*star z := by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem disk_null (b f : Laurent) {h : ℝ} (hp : 0 < h) (hi : h ≤ 1/4)
    (hf : ∀ w ∈ band, fpoly f w ≠ 0) {z : ℂ} (hz : z ∈ disc) :
    toeplitzValue (fun z => symb b f h (W z)) (member f hp hi) z = 0 := by
  unfold toeplitzValue
  change (∫ v in disc, symb b f h (W v)*diskFun f h v/(1-z*star v)^2)/(Real.pi:ℂ) = 0
  rw [integral_disk_pull]
  apply div_eq_zero_iff.mpr
  left
  rw [← exact_pair h b f (kernel_test hz)]
  unfold pair
  apply setIntegral_congr_fun open_strip.measurableSet
  intro w hw
  dsimp only
  have wb := band_of_strip hw
  rw [diskfun_on f h (Z_strip hw),W_Z hw,← symb_Fwin hp hi hf wb]
  simp only [kernel,star_div₀,star_pow,star_sub,star_one,star_mul',star_star,Complex.real_smul]
  rw [star_jac]
  have nz := Zp_ne wb
  have den : 1-z*star (Z w) ≠ 0 := by
    have k := star_ne_zero.mpr (kernel_ne hz wb)
    simpa [star_mul',mul_comm] using k
  field_simp

theorem complete :
    ¬ (∀ φ : ℂ → ℂ, HarmonicOnNhd φ disk →
      (∃ M : ℝ, ∀ z ∈ disk, ‖φ z‖ ≤ M) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ disk, δ ≤ ‖φ z‖) →
      ∀ g : Bergman, ∃! f : Bergman, ∀ z ∈ disk, toeplitzValue φ f z = g.val z) := by
  intro H
  obtain ⟨b,f,h,δ,M,hp,hi,hd,hB⟩ := stable_symbol
  have fn (w : ℂ) (hw : w ∈ band) := (hB w hw).1
  let φ := fun z => symb b f h (W z)
  have A := H φ (symb_harm b f h hp hi fn)
    ⟨M,fun z hz => (hB (W z) (band_of_strip (W_disc hz))).2.2⟩
    ⟨δ,hd,fun z hz => (hB (W z) (band_of_strip (W_disc hz))).2.1⟩ emptyMember
  have z1 : ∀ z ∈ disk, toeplitzValue φ emptyMember z = emptyMember.val z := by
    intro z hz
    simp [emptyMember,toeplitzValue]
  have z2 : ∀ z ∈ disk, toeplitzValue φ (member f hp hi) z = emptyMember.val z :=
    fun z hz => disk_null b f hp hi fn hz
  have e := A.unique z2 z1
  have hz : (0:ℂ) ∈ disc := by simp [disc]
  have hw := band_of_strip (W_disc hz)
  have he := congrArg (fun a : Bergman => a.val 0) e
  change diskFun f h 0 = 0 at he
  rw [diskfun_on f h hz] at he
  exact div_ne_zero (mul_ne_zero (fn _ hw) (window_ne (zw_half hp.le hi hw.1))) (Zp_ne hw) he

end X1Strip

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2407_02087.main) := by
  exact X1Strip.complete
