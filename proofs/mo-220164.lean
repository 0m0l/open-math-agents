import OMAStatements.S_mo_220164
import Mathlib

/-!
The primitive of the reciprocal elliptic square root on the unit disk has an expanding
chord estimate. Positivity of the real part of the ratio of square roots along a radius
shows that its inverse lifts radial segments inside the disk. Lifting segments to
interior endpoints that approach the complete elliptic integral and taking the limit
gives the path up to the turning point, where it can be reflected.
-/

open Complex Set Metric Filter MeasureTheory
open scoped Topology Interval

noncomputable section

namespace OMA.Mo220164

private def root (a : ℂ) : ℂ := a ^ (2⁻¹ : ℂ)
private def rad (k z : ℂ) : ℂ := root (1 - z ^ 2) * root (1 - k ^ 2 * z ^ 2)
private def acc (k z : ℂ) : ℂ := -(1 + k ^ 2) * z + 2 * k ^ 2 * z ^ 3
private def disk : Set ℂ := ball 0 1
private def closedDisk : Set ℂ := closedBall 0 1

private lemma mem_disk (z : ℂ) : z ∈ disk ↔ ‖z‖ < 1 := by simp [disk, Metric.mem_ball]
private lemma mem_closedDisk (z : ℂ) : z ∈ closedDisk ↔ ‖z‖ ≤ 1 := by
  simp [closedDisk, Metric.mem_closedBall]

private lemma root_sq (a : ℂ) : root a ^ 2 = a := by
  by_cases ha : a = 0
  · subst a
    simp [root]
  rw [root, pow_two, ← Complex.cpow_add _ _ ha]
  norm_num

private lemma root_re_nonneg (a : ℂ) : 0 ≤ (root a).re := by
  rw [root, Complex.cpow_inv_two_re]
  positivity

private lemma sector_of_sq {a : ℂ} (ha : 0 ≤ a.re) (h : 0 < (a ^ 2).re) :
    |a.im| < a.re := by
  rw [pow_two, Complex.mul_re] at h
  by_contra! hle
  have := mul_self_le_mul_self ha hle
  rw [abs_mul_abs_self] at this
  linarith

private lemma root_sector {a : ℂ} (h : 0 < a.re) : |(root a).im| < (root a).re :=
  sector_of_sq (root_re_nonneg a) (by rwa [root_sq])

private lemma mul_re_pos_of_sector {a b : ℂ} (ha : |a.im| < a.re) (hb : |b.im| < b.re) :
    0 < (a * b).re := by
  rw [Complex.mul_re]
  have h : |a.im| * |b.im| < a.re * b.re :=
    (mul_le_mul_of_nonneg_right ha.le (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hb ((abs_nonneg _).trans_lt ha))
  rw [← abs_mul] at h
  linarith [le_abs_self (a.im * b.im)]

private lemma inv_sector {a : ℂ} (ha : |a.im| < a.re) : |a⁻¹.im| < a⁻¹.re := by
  have h : a ≠ 0 := by
    intro he
    simp [he] at ha
  rw [Complex.inv_im, Complex.inv_re, abs_div, abs_neg, abs_of_nonneg (Complex.normSq_nonneg _)]
  exact div_lt_div_of_pos_right ha (Complex.normSq_pos.mpr h)

private lemma re_one_sub_pos {a : ℂ} (ha : ‖a‖ < 1) : 0 < (1 - a).re := by
  simp only [Complex.sub_re, Complex.one_re]
  linarith [Complex.re_le_norm a]

private lemma norm_sq_lt {z : ℂ} (hz : z ∈ disk) : ‖z ^ 2‖ < 1 := by
  rw [mem_disk] at hz
  rw [norm_pow]
  nlinarith [norm_nonneg z]

private lemma norm_mul_sq_lt {k z : ℂ} (hk : ‖k‖ ≤ 1) (hz : z ∈ disk) :
    ‖k ^ 2 * z ^ 2‖ < 1 := by
  rw [← mul_pow]
  apply norm_sq_lt
  rw [mem_disk, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg z) hk).trans_lt ((mem_disk z).mp hz)

private lemma rad_re_pos {k z : ℂ} (hk : ‖k‖ ≤ 1) (hz : z ∈ disk) :
    0 < (rad k z).re :=
  mul_re_pos_of_sector (root_sector (re_one_sub_pos (norm_sq_lt hz)))
    (root_sector (re_one_sub_pos (norm_mul_sq_lt hk hz)))

private lemma rad_ne_zero {k z : ℂ} (hk : ‖k‖ ≤ 1) (hz : z ∈ disk) : rad k z ≠ 0 :=
  fun h => by simpa [h] using rad_re_pos hk hz

private lemma rad_sq (k z : ℂ) :
    rad k z ^ 2 = (1 - z ^ 2) * (1 - k ^ 2 * z ^ 2) := by
  simp [rad, mul_pow, root_sq]

private lemma rad_zero (k : ℂ) : rad k 0 = 1 := by simp [rad, root]
private lemma rad_one (k : ℂ) : rad k 1 = 0 := by simp [rad, root]
private lemma rad_neg (k z : ℂ) : rad k (-z) = rad k z := by simp [rad]

private lemma continuousAt_root {a : ℂ} (h : 0 ≤ a.re) : ContinuousAt root a :=
  Complex.continuousAt_cpow_const_of_re_pos (Or.inl h) (by norm_num)

private lemma continuousOn_rad {k : ℂ} (hk : ‖k‖ ≤ 1) : ContinuousOn (rad k) closedDisk := by
  intro z hz
  have hz' := (mem_closedDisk z).mp hz
  have hkz : ‖k * z‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hk).trans hz'
  have aux {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 ≤ (1 - w ^ 2).re := by
    have := Complex.re_le_norm (w ^ 2)
    rw [norm_pow] at this
    simp only [Complex.sub_re, Complex.one_re]
    nlinarith [norm_nonneg w]
  apply ContinuousAt.continuousWithinAt
  have h₁ : ContinuousAt (fun w : ℂ => 1 - w ^ 2) z := by fun_prop
  have h₂ : ContinuousAt (fun w : ℂ => 1 - k ^ 2 * w ^ 2) z := by fun_prop
  have c₁ := continuousAt_root (aux hz')
  have c₂ : ContinuousAt root (1 - k ^ 2 * z ^ 2) := by
    apply continuousAt_root
    simpa only [mul_pow] using aux hkz
  exact (c₁.comp_of_eq h₁ rfl).mul (c₂.comp_of_eq h₂ rfl)

private lemma deriv_rad {k z : ℂ} (hk : ‖k‖ ≤ 1) (hz : z ∈ disk) :
    HasDerivAt (rad k) (acc k z / rad k z) z := by
  have h₁ : DifferentiableAt ℂ (fun w : ℂ => 1 - w ^ 2) z := by fun_prop
  have h₂ : DifferentiableAt ℂ (fun w : ℂ => 1 - k ^ 2 * w ^ 2) z := by fun_prop
  have hrad : DifferentiableAt ℂ (rad k) z :=
    (h₁.cpow_const (Or.inl (re_one_sub_pos (norm_sq_lt hz)))).mul
      (h₂.cpow_const (Or.inl (re_one_sub_pos (norm_mul_sq_lt hk hz))))
  have hpoly : HasDerivAt (fun w : ℂ => (1 - w ^ 2) * (1 - k ^ 2 * w ^ 2))
      (2 * acc k z) z := by
    have h := ((hasDerivAt_id z).pow 2).const_sub 1
    have h' := (((hasDerivAt_id z).pow 2).const_mul (k ^ 2)).const_sub 1
    convert h.mul h' using 1
    all_goals try rfl
    norm_num [id, acc]
    ring
  have he := (hrad.hasDerivAt.pow 2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w => (rad_sq k w).symm)
  have hd := he.unique hpoly
  apply hrad.hasDerivAt.congr_deriv
  apply (eq_div_iff (rad_ne_zero hk hz)).mpr
  norm_num at hd
  linear_combination hd / 2

private lemma inv_sub_re_gt_half {a : ℂ} (ha : ‖a‖ < 1) :
    (1 / 2 : ℝ) < (1 - a)⁻¹.re := by
  have h := re_one_sub_pos ha
  have hne : 1 - a ≠ 0 := by
    intro he
    simp [he] at h
  rw [Complex.inv_re, lt_div_iff₀ (Complex.normSq_pos.mpr hne)]
  have hs : Complex.normSq a < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg a]
  rw [Complex.normSq_apply] at hs ⊢
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linarith

/-- Each reciprocal square root has a square with real part greater than one half.
The real part of their product is bounded below by the geometric mean of those two real parts. -/
private lemma inv_rad_re_ge_half {k z : ℂ} (hk : ‖k‖ ≤ 1) (hz : z ∈ disk) :
    (1 / 2 : ℝ) ≤ (rad k z)⁻¹.re := by
  set a := (root (1 - z ^ 2))⁻¹
  set b := (root (1 - k ^ 2 * z ^ 2))⁻¹
  have ha := inv_sector (root_sector (re_one_sub_pos (norm_sq_lt hz)))
  have hb := inv_sector (root_sector (re_one_sub_pos (norm_mul_sq_lt hk hz)))
  change |a.im| < a.re at ha
  change |b.im| < b.re at hb
  have ha' : (1 / 2 : ℝ) < (a ^ 2).re := by
    dsimp only [a]
    rw [inv_pow, root_sq]
    exact inv_sub_re_gt_half (norm_sq_lt hz)
  have hb' : (1 / 2 : ℝ) < (b ^ 2).re := by
    dsimp only [b]
    rw [inv_pow, root_sq]
    exact inv_sub_re_gt_half (norm_mul_sq_lt hk hz)
  have hp := mul_re_pos_of_sector ha hb
  have hmul : (1 / 2 : ℝ) * (1 / 2) < (a ^ 2).re * (b ^ 2).re :=
    (mul_lt_mul_of_pos_right ha' (by norm_num)).trans_le
      (mul_le_mul_of_nonneg_left hb'.le ((by norm_num : (0 : ℝ) < 1 / 2).trans ha').le)
  have hs : ((a ^ 2).re * (b ^ 2).re) ≤ (a * b).re ^ 2 := by
    simp only [pow_two, Complex.mul_re]
    nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]
  rw [rad, mul_inv_rev, mul_comm]
  change (1 / 2 : ℝ) ≤ (a * b).re
  nlinarith

private lemma re_ratio_pos {a : ℂ} (ha : ‖a‖ < 1) {q : ℝ} (hq : q ∈ Icc 0 1) :
    0 < ((1 - a) / (1 - (q : ℂ) * a)).re := by
  have hn : ‖(q : ℂ) * a‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq.2).trans_lt ha
  have hb : 1 - (q : ℂ) * a ≠ 0 := by
    intro he
    have := re_one_sub_pos hn
    simp [he] at this
  have hpos : 0 < (1 - ‖a‖) * (1 - q * ‖a‖) := by
    apply mul_pos (sub_pos.mpr ha)
    exact sub_pos.mpr ((mul_le_of_le_one_left (norm_nonneg _) hq.2).trans_lt ha)
  have hc : 0 ≤ (1 + q) * (‖a‖ - a.re) :=
    mul_nonneg (by linarith [hq.1]) (sub_nonneg.mpr (Complex.re_le_norm a))
  have hs : ‖a‖ ^ 2 = a.re * a.re + a.im * a.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hs' := congrArg (q * ·) hs
  rw [Complex.div_re, ← add_div, lt_div_iff₀ (Complex.normSq_pos.mpr hb)]
  simp only [zero_mul, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  nlinarith only [hpos, hc, hs']

private lemma root_ratio_sector {a : ℂ} (ha : ‖a‖ < 1) {q : ℝ} (hq : q ∈ Icc 0 1) :
    |(root (1 - a) / root (1 - (q : ℂ) * a)).im| <
      (root (1 - a) / root (1 - (q : ℂ) * a)).re := by
  have hn : ‖(q : ℂ) * a‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq.2).trans_lt ha
  apply sector_of_sq
  · rw [div_eq_mul_inv]
    exact (mul_re_pos_of_sector (root_sector (re_one_sub_pos ha))
      (inv_sector (root_sector (re_one_sub_pos hn)))).le
  · rw [div_pow, root_sq, root_sq]
    exact re_ratio_pos ha hq

private lemma smul_mem_disk {z : ℂ} (hz : z ∈ disk) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (t : ℂ) * z ∈ disk := by
  rw [mem_disk, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt ((mem_disk z).mp hz)

private lemma rad_ratio_re_pos {k z : ℂ} (hk : ‖k‖ ≤ 1) (hz : z ∈ disk)
    {t : ℝ} (ht : t ∈ Icc 0 1) : 0 < (rad k z / rad k ((t : ℂ) * z)).re := by
  have ht' : t ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]⟩
  have h₁ := root_ratio_sector (norm_sq_lt hz) ht'
  have h₂ := root_ratio_sector (norm_mul_sq_lt hk hz) ht'
  have h := mul_re_pos_of_sector h₁ h₂
  have e₁ : ((t : ℂ) * z) ^ 2 = ((t ^ 2 : ℝ) : ℂ) * z ^ 2 := by
    push_cast
    ring
  have e₂ : k ^ 2 * ((t : ℂ) * z) ^ 2 = ((t ^ 2 : ℝ) : ℂ) * (k ^ 2 * z ^ 2) := by
    push_cast
    ring
  rw [rad, rad, mul_div_mul_comm, e₂, e₁]
  exact h

private def chord (a b : ℂ) (t : ℝ) : ℂ := (t : ℂ) * (b - a) + a

private lemma chord_mem_disk {a b : ℂ} (ha : a ∈ disk) (hb : b ∈ disk)
    {t : ℝ} (ht : t ∈ Icc 0 1) : chord a b t ∈ disk := by
  have h := (convex_ball (0 : ℂ) (1 : ℝ)).segment_subset ha hb (lineMap_mem_segment ℝ a b ht)
  simpa only [disk, chord, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul]
    using h

private lemma primitive_exists {k : ℂ} (hk : ‖k‖ ≤ 1) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ ∀ z ∈ disk, HasDerivAt F (rad k z)⁻¹ z := by
  have hd : DifferentiableOn ℂ (fun z => (rad k z)⁻¹) (ball 0 1) := by
    intro z hz
    exact ((deriv_rad hk hz).inv (rad_ne_zero hk hz)).differentiableAt.differentiableWithinAt
  exact hd.isExactOn_ball.with_val_at 0 0

private lemma chord_integrand_continuous {k : ℂ} (hk : ‖k‖ ≤ 1) {a b : ℂ}
    (ha : a ∈ disk) (hb : b ∈ disk) :
    ContinuousOn (fun t => (rad k (chord a b t))⁻¹) (Icc (0 : ℝ) 1) := by
  intro t ht
  have hz := chord_mem_disk ha hb ht
  have hd := ((deriv_rad hk hz).inv (rad_ne_zero hk hz)).continuousAt
  have hc : ContinuousAt (chord a b) t := by unfold chord; fun_prop
  exact (hd.comp_of_eq hc rfl).continuousWithinAt

private lemma chord_formula {k : ℂ} (hk : ‖k‖ ≤ 1)
    {F : ℂ → ℂ} (hF : ∀ z ∈ disk, HasDerivAt F (rad k z)⁻¹ z)
    {a b : ℂ} (ha : a ∈ disk) (hb : b ∈ disk) :
    F b - F a = (b - a) * (∫ t in (0 : ℝ)..1, (rad k (chord a b t))⁻¹) := by
  have hc := chord_integrand_continuous hk ha hb
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t => F (chord a b t)) ((b - a) * (rad k (chord a b t))⁻¹) t := by
    have h := (((hasDerivAt_id (t : ℂ)).mul_const (b - a)).add_const a)
    simpa [chord, id, mul_comm] using ((hF _ (chord_mem_disk ha hb ht)).comp (t : ℂ) h).comp_ofReal
  have hint : IntervalIntegrable (fun t => (b - a) * (rad k (chord a b t))⁻¹)
      volume (0 : ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul hc
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by simpa only [uIcc_of_le zero_le_one] using hder) hint
  simpa [intervalIntegral.integral_const_mul, chord] using h.symm

private lemma primitive_expands {k : ℂ} (hk : ‖k‖ ≤ 1)
    {F : ℂ → ℂ} (hF : ∀ z ∈ disk, HasDerivAt F (rad k z)⁻¹ z)
    {a b : ℂ} (ha : a ∈ disk) (hb : b ∈ disk) :
    ‖b - a‖ ≤ 2 * ‖F b - F a‖ := by
  let g : ℝ → ℂ := fun t => (rad k (chord a b t))⁻¹
  have hc : ContinuousOn g (Icc (0 : ℝ) 1) := chord_integrand_continuous hk ha hb
  have hgi : IntervalIntegrable g volume (0 : ℝ) 1 :=
    hc.intervalIntegrable_of_Icc zero_le_one
  have hgr : ContinuousOn (fun t => (g t).re) (Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn hc
  have hle : (1 / 2 : ℝ) ≤ (∫ t in (0 : ℝ)..1, g t).re := by
    change (1 / 2 : ℝ) ≤ RCLike.re (∫ t in (0 : ℝ)..1, g t)
    rw [← intervalIntegral.intervalIntegral_re hgi]
    have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (continuous_const.intervalIntegrable (0 : ℝ) 1 : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) volume 0 1)
      (hgr.intervalIntegrable_of_Icc zero_le_one)
      (fun t ht => inv_rad_re_ge_half hk (chord_mem_disk ha hb ht))
    simpa using h
  have hnorm := hle.trans (Complex.re_le_norm (∫ t in (0 : ℝ)..1, g t))
  rw [chord_formula hk hF ha hb]
  change ‖b - a‖ ≤ 2 * ‖(b - a) * (∫ t in (0 : ℝ)..1, g t)‖
  rw [norm_mul]
  nlinarith [mul_nonneg (norm_nonneg (b - a)) (sub_nonneg.mpr hnorm)]

private lemma primitive_inj {k : ℂ} (hk : ‖k‖ ≤ 1)
    {F : ℂ → ℂ} (hF : ∀ z ∈ disk, HasDerivAt F (rad k z)⁻¹ z) : InjOn F disk := by
  intro a ha b hb hab
  have h := primitive_expands hk hF ha hb
  rw [hab, sub_self, norm_zero, mul_zero] at h
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h)).symm

private lemma zero_mem_disk : (0 : ℂ) ∈ disk := by norm_num [mem_disk]

private lemma primitive_zero_chord {k : ℂ} (hk : ‖k‖ ≤ 1)
    {F : ℂ → ℂ} (hF0 : F 0 = 0) (hF : ∀ z ∈ disk, HasDerivAt F (rad k z)⁻¹ z)
    {z : ℂ} (hz : z ∈ disk) :
    F z = z * (∫ t in (0 : ℝ)..1, (rad k ((t : ℂ) * z))⁻¹) := by
  simpa [hF0, chord] using chord_formula hk hF zero_mem_disk hz

private lemma primitive_odd {k : ℂ} (hk : ‖k‖ ≤ 1)
    {F : ℂ → ℂ} (hF0 : F 0 = 0) (hF : ∀ z ∈ disk, HasDerivAt F (rad k z)⁻¹ z)
    {z : ℂ} (hz : z ∈ disk) : F (-z) = -F z := by
  have hn : -z ∈ disk := by simpa [mem_disk] using hz
  rw [primitive_zero_chord hk hF0 hF hz, primitive_zero_chord hk hF0 hF hn]
  simp [rad_neg]

private lemma radial_integral_pos {k z : ℂ} (hk : ‖k‖ ≤ 1) (hz : z ∈ disk) :
    0 < (∫ t in (0 : ℝ)..1, rad k z / rad k ((t : ℂ) * z)).re := by
  let g : ℝ → ℂ := fun t => rad k z / rad k ((t : ℂ) * z)
  have hc : ContinuousOn g (Icc (0 : ℝ) 1) := by
    intro t ht
    have ht' : ContinuousAt (fun u : ℝ => (u : ℂ) * z) t := by fun_prop
    have h : ContinuousAt (fun u : ℝ => rad k ((u : ℂ) * z)) t :=
      ((deriv_rad hk (smul_mem_disk hz ht)).continuousAt.comp_of_eq ht' rfl)
    exact (continuousAt_const.div h (rad_ne_zero hk (smul_mem_disk hz ht))).continuousWithinAt
  change 0 < RCLike.re (∫ t in (0 : ℝ)..1, g t)
  rw [← intervalIntegral.intervalIntegral_re (hc.intervalIntegrable_of_Icc zero_le_one)]
  exact intervalIntegral.integral_pos zero_lt_one (Complex.continuous_re.comp_continuousOn hc)
    (fun t ht => (rad_ratio_re_pos hk hz ⟨ht.1.le, ht.2⟩).le)
    ⟨0, left_mem_Icc.mpr zero_le_one, rad_ratio_re_pos hk hz (left_mem_Icc.mpr zero_le_one)⟩

private def lift (F : ℂ → ℂ) (y : ℂ) (x : ℝ) : ℂ :=
  Function.invFunOn F disk ((x : ℂ) * y)

private lemma lift_at_image {k : ℂ} (hk : ‖k‖ ≤ 1) {F : ℂ → ℂ}
    (hF : ∀ z ∈ disk, HasDerivAt F (rad k z)⁻¹ z)
    {z y : ℂ} (hz : z ∈ disk) {x : ℝ} (h : F z = (x : ℂ) * y) :
    lift F y x = z := by
  rw [lift, ← h]
  exact (primitive_inj hk hF).leftInvOn_invFunOn hz

private lemma strict_primitive {k : ℂ} {F : ℂ → ℂ}
    (hF : ∀ z ∈ disk, HasDerivAt F (rad k z)⁻¹ z) {z : ℂ} (hz : z ∈ disk) :
    HasStrictDerivAt F (rad k z)⁻¹ z := by
  have h : DifferentiableOn ℂ F disk := fun w hw => (hF w hw).differentiableAt.differentiableWithinAt
  have h' : AnalyticAt ℂ F z := h.analyticOnNhd isOpen_ball z hz
  rw [← (hF z hz).deriv]
  exact h'.hasStrictDerivAt

private lemma lift_deriv {k : ℂ} (hk : ‖k‖ ≤ 1) {F : ℂ → ℂ}
    (hF : ∀ z ∈ disk, HasDerivAt F (rad k z)⁻¹ z)
    {z y : ℂ} (hz : z ∈ disk) {x : ℝ} (h : F z = (x : ℂ) * y) :
    HasDerivAt (lift F y) (y * rad k z) x := by
  have hlocal : ∀ᶠ w in 𝓝 z, Function.invFunOn F disk (F w) = w :=
    (isOpen_ball.eventually_mem hz).mono fun _ hw => (primitive_inj hk hF).leftInvOn_invFunOn hw
  have hinv := (strict_primitive hF hz).to_local_left_inverse (inv_ne_zero (rad_ne_zero hk hz)) hlocal
  rw [inv_inv, h] at hinv
  have hmul := (hasDerivAt_id (x : ℂ)).mul_const y
  have hh : HasDerivAt (lift F y) (rad k z * (1 * y)) x :=
    (hinv.hasDerivAt.comp (x : ℂ) hmul).comp_ofReal
  rw [one_mul, mul_comm] at hh
  exact hh

private lemma lift_eventually_image {k : ℂ} (hk : ‖k‖ ≤ 1) {F : ℂ → ℂ}
    (hF : ∀ z ∈ disk, HasDerivAt F (rad k z)⁻¹ z)
    {z y : ℂ} (hz : z ∈ disk) {x : ℝ} (h : F z = (x : ℂ) * y) :
    ∀ᶠ t in 𝓝 x, lift F y t ∈ disk ∧ F (lift F y t) = (t : ℂ) * y := by
  have he : ∀ᶠ w in 𝓝 (F z), w ∈ F '' disk := by
    rw [← (strict_primitive hF hz).map_nhds_eq (inv_ne_zero (rad_ne_zero hk hz))]
    exact (isOpen_ball.eventually_mem hz).mono fun v hv => mem_image_of_mem F hv
  rw [h] at he
  have hc : ContinuousAt (fun t : ℝ => (t : ℂ) * y) x := by fun_prop
  exact (hc.tendsto.eventually he).mono fun t ht => Function.invFunOn_pos ht

private lemma hasDerivAt_normSq {f : ℝ → ℂ} {x : ℝ} {d : ℂ} (h : HasDerivAt f d x) :
    HasDerivAt (fun t => Complex.normSq (f t))
      (2 * ((f x).re * d.re + (f x).im * d.im)) x := by
  have hr : HasDerivAt (fun t => (f t).re) d.re x := by
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  have hi : HasDerivAt (fun t => (f t).im) d.im x := by
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
  have h' := (hr.fun_mul hr).add (hi.fun_mul hi)
  have he : d.re * (f x).re + (f x).re * d.re +
      (d.im * (f x).im + (f x).im * d.im) =
      2 * ((f x).re * d.re + (f x).im * d.im) := by ring
  exact h'.congr_deriv he

/-- Along an inverse radial segment, the squared modulus is strictly increasing
at positive parameters when the segment has nonzero length. -/
private lemma lift_normSq_deriv_pos {k : ℂ} (hk : ‖k‖ ≤ 1) {F : ℂ → ℂ}
    (hF0 : F 0 = 0) (hF : ∀ z ∈ disk, HasDerivAt F (rad k z)⁻¹ z)
    {z y : ℂ} (hz : z ∈ disk) (hy : y ≠ 0) {x : ℝ} (hx : 0 < x)
    (h : F z = (x : ℂ) * y) :
    0 < deriv (fun t => Complex.normSq (lift F y t)) x := by
  have hne : z ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') hy) (h.symm.trans hF0)
  let J := ∫ t in (0 : ℝ)..1, rad k z / rad k ((t : ℂ) * z)
  have hJ : 0 < J.re := radial_integral_pos hk hz
  have he : (x : ℂ) * (y * rad k z) = z * J := by
    rw [← mul_assoc, ← h, primitive_zero_chord hk hF0 hF hz]
    simp [J, div_eq_mul_inv, intervalIntegral.integral_const_mul]
    ring
  let c := y * rad k z
  change (x : ℂ) * c = z * J at he
  have her : x * c.re = z.re * J.re - z.im * J.im := by
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using congrArg Complex.re he
  have hei : x * c.im = z.re * J.im + z.im * J.re := by
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      using congrArg Complex.im he
  rw [(hasDerivAt_normSq (lift_deriv hk hF hz h)).deriv, lift_at_image hk hF hz h]
  change 0 < 2 * (z.re * c.re + z.im * c.im)
  have hprod :
      x * (z.re * c.re + z.im * c.im) = Complex.normSq z * J.re := by
    rw [Complex.normSq_apply]
    linear_combination z.re * her + z.im * hei
  have hp := mul_pos (Complex.normSq_pos.mpr hne) hJ
  contrapose! hp
  rw [← hprod]
  exact mul_nonpos_of_nonneg_of_nonpos hx.le (by linarith)

/-- The inverse image of a radial segment ending at the image of a point in the disk
stays within that point's radius. -/
private lemma radial_lifts {k : ℂ} (hk : ‖k‖ ≤ 1) {F : ℂ → ℂ}
    (hF0 : F 0 = 0) (hF : ∀ z ∈ disk, HasDerivAt F (rad k z)⁻¹ z)
    {b : ℂ} (hb : b ∈ disk) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∃ z ∈ disk, F z = (x : ℂ) * F b := by
  by_cases hx0 : x = 0
  · exact ⟨0, zero_mem_disk, by simp [hx0, hF0]⟩
  by_cases hy : F b = 0
  · exact ⟨0, zero_mem_disk, by simp [hy, hF0]⟩
  let B := closedBall (0 : ℂ) ‖b‖
  have hB : B ⊆ disk := by
    intro w hw
    rw [mem_disk]
    exact (by simpa [B, Metric.mem_closedBall] using hw : ‖w‖ ≤ ‖b‖).trans_lt ((mem_disk b).mp hb)
  have hFc : ContinuousOn F B := fun z hz => (hF z (hB hz)).continuousAt.continuousWithinAt
  have hBc : IsClosed (F '' B) := ((isCompact_closedBall _ _).image_of_continuousOn hFc).isClosed
  let T := Icc x 1 ∩ (fun t : ℝ => (t : ℂ) * F b) ⁻¹' (F '' B)
  have hT : IsCompact T := isCompact_Icc.inter_right (hBc.preimage (by fun_prop))
  have hone : (1 : ℝ) ∈ T := by
    exact ⟨⟨hx.2, le_rfl⟩, ⟨b, by simp [B, Metric.mem_closedBall], by simp⟩⟩
  obtain ⟨a, ha, hmin⟩ := hT.exists_isMinOn ⟨1, hone⟩ continuous_id.continuousOn
  obtain ⟨ha', z, hz, he⟩ := ha
  have hz' := hB hz
  have e : a = x := by
    by_contra hne
    have hxa : x < a := lt_of_le_of_ne ha'.1 (Ne.symm (show a ≠ x from hne))
    have hapos : 0 < a := hx.1.trans_lt hxa
    let f : ℝ → ℝ := fun t => Complex.normSq (lift F (F b) t)
    have hd := hasDerivAt_normSq (lift_deriv hk hF hz' he)
    have hd' : 0 < deriv f a := lift_normSq_deriv_pos hk hF0 hF hz' hy hapos he
    have hp : ∀ᶠ t in 𝓝[<] a, 0 < slope f a t :=
      ((hasDerivAt_iff_tendsto_slope_left_right.mp (show HasDerivAt f (deriv f a) a from
        hd.deriv ▸ hd)).1).eventually (eventually_gt_nhds hd')
    have him := (lift_eventually_image hk hF hz' he).filter_mono
      (nhdsWithin_le_nhds : 𝓝[<] a ≤ 𝓝 a)
    have hnear : ∀ᶠ t in 𝓝[<] a, t ∈ Ioo x a := Ioo_mem_nhdsLT hxa
    have hex := hnear.and (hp.and him)
    obtain ⟨t, ht, hsl, _, hFt⟩ := hex.exists
    have hlt : f t < f a := (slope_pos_iff_gt ht.2).mp hsl
    have hnorm : ‖lift F (F b) t‖ < ‖z‖ := by
      dsimp only [f] at hlt
      rw [lift_at_image hk hF hz' he, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hlt
      nlinarith [norm_nonneg (lift F (F b) t), norm_nonneg z]
    have htT : t ∈ T := ⟨⟨ht.1.le, ht.2.le.trans ha'.2⟩,
      ⟨lift F (F b) t, by
        simp only [B, Metric.mem_closedBall, dist_zero_right]
        exact hnorm.le.trans (by simpa [B, Metric.mem_closedBall] using hz), hFt⟩⟩
    exact (not_le_of_gt ht.2) (hmin htT)
  exact ⟨z, hz', by simpa [e] using he⟩

private lemma symmetric_radial_lifts {k : ℂ} (hk : ‖k‖ ≤ 1) {F : ℂ → ℂ}
    (hF0 : F 0 = 0) (hF : ∀ z ∈ disk, HasDerivAt F (rad k z)⁻¹ z)
    {b : ℂ} (hb : b ∈ disk) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    ∃ z ∈ disk, F z = (x : ℂ) * F b := by
  rcases le_total 0 x with h | h
  · exact radial_lifts hk hF0 hF hb ⟨h, hx.2⟩
  · obtain ⟨z, hz, he⟩ := radial_lifts hk hF0 hF hb
      (x := -x) ⟨neg_nonneg.mpr h, by linarith [hx.1]⟩
    refine ⟨-z, by simpa [mem_disk] using hz, ?_⟩
    rw [primitive_odd hk hF0 hF hz, he]
    simp

private lemma re_lt_one {a : ℂ} (ha : ‖a‖ ≤ 1) (hne : a ≠ 1) : a.re < 1 := by
  have hre := (Complex.re_le_norm a).trans ha
  by_contra! h
  have he : a.re = 1 := le_antisymm hre h
  have hs : Complex.normSq a ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg a]
  rw [Complex.normSq_apply, he] at hs
  have hi : a.im = 0 := by nlinarith [sq_nonneg a.im]
  exact hne (Complex.ext (by simpa using he) (by simpa using hi))

private lemma real_second_re_pos {k : ℂ} (hk : ‖k‖ ≤ 1) (hk₁ : k ≠ 1) (hk₂ : k ≠ -1)
    {t : ℝ} (ht : t ∈ Icc 0 1) : 0 < (1 - k ^ 2 * (t : ℂ) ^ 2).re := by
  have hkn : ‖k ^ 2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg k]
  have hne : k ^ 2 ≠ 1 := by
    intro he
    have hh : (k - 1) * (k + 1) = 0 := by linear_combination he
    rcases mul_eq_zero.mp hh with h | h
    · exact hk₁ (sub_eq_zero.mp h)
    · exact hk₂ (eq_neg_of_add_eq_zero_left h)
  have hre := re_lt_one hkn hne
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have he : (1 - k ^ 2 * (t : ℂ) ^ 2).re = 1 - (k ^ 2).re * t ^ 2 := by
    rw [← Complex.ofReal_pow]
    rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  rw [he]
  by_cases hn : 0 ≤ (k ^ 2).re
  · have hh := mul_le_of_le_one_right hn ht2
    linarith
  · have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) (sq_nonneg t)
    linarith

private lemma root_ofReal {a : ℝ} (ha : 0 ≤ a) : root (a : ℂ) = (Real.sqrt a : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha]
  simp [root, one_div]

private lemma real_g_integrable {k : ℂ} (hk : ‖k‖ ≤ 1) (hk₁ : k ≠ 1) (hk₂ : k ≠ -1) :
    IntervalIntegrable (fun t : ℝ => (rad k (t : ℂ))⁻¹) volume 0 1 := by
  have hreal : IntervalIntegrable (fun t : ℝ => (Real.sqrt (1 - t ^ 2))⁻¹) volume 0 1 := by
    have h : IntervalIntegrable (fun t : ℝ => (Real.sqrt (1 - t ^ 2))⁻¹) volume (-1) 1 := by
      simpa only [Real.sqrt_inv] using Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv
    apply h.mono_set
    rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Icc_subset_Icc_left (by norm_num)
  have hcomplex : IntervalIntegrable (fun t : ℝ => ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ)⁻¹)
      volume 0 1 := by
    constructor
    · have h := Complex.ofRealCLM.integrable_comp hreal.1
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_inv] at h
      exact h
    · have h := Complex.ofRealCLM.integrable_comp hreal.2
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_inv] at h
      exact h
  have hc : ContinuousOn (fun t : ℝ => (root (1 - k ^ 2 * (t : ℂ) ^ 2))⁻¹) [[(0 : ℝ), 1]] := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have hp := real_second_re_pos hk hk₁ hk₂ ht
    have h₁ : ContinuousAt (fun t : ℝ => 1 - k ^ 2 * (t : ℂ) ^ 2) t := by fun_prop
    have h₂ : ContinuousAt (fun t : ℝ => root (1 - k ^ 2 * (t : ℂ) ^ 2)) t :=
      (continuousAt_root hp.le).comp_of_eq h₁ rfl
    have hne : root (1 - k ^ 2 * (t : ℂ) ^ 2) ≠ 0 := by
      intro he
      simpa [he] using (abs_nonneg _).trans_lt (root_sector hp)
    exact (h₂.inv₀ hne).continuousWithinAt
  refine (hcomplex.mul_continuousOn hc).congr ?_
  rw [uIoc_of_le zero_le_one]
  intro t ht
  have ht2 : 0 ≤ 1 - t ^ 2 := by
    nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)]
  have he : 1 - (t : ℂ) ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  change _ = (rad k (t : ℂ))⁻¹
  rw [rad, he, root_ofReal ht2, mul_inv_rev, mul_comm]

private lemma ellK_eq_integral {k : ℂ} (hk : ‖k‖ ≤ 1) :
    OMA.S_mo_220164.ellK k = ∫ t in (0 : ℝ)..1, (rad k (t : ℂ))⁻¹ := by
  unfold OMA.S_mo_220164.ellK
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  by_cases he : t = 1
  · subst t
    simp [rad_one]
  · have ht' : (t : ℂ) ∈ disk := by
      rw [mem_disk, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact lt_of_le_of_ne ht.2 he
    have hs := Complex.sq_cpow_two_inv (rad_re_pos hk ht')
    rw [rad_sq] at hs
    have hs' : Complex.cpow ((1 - (t : ℂ) ^ 2) * (1 - k ^ 2 * (t : ℂ) ^ 2)) (1 / 2) =
        rad k (t : ℂ) := by
      rw [one_div]
      exact hs
    change 1 / Complex.cpow _ (1 / 2) = _
    rw [hs', one_div]

private lemma primitive_tendsto_ellK {k : ℂ} (hk : ‖k‖ ≤ 1) (hk₁ : k ≠ 1) (hk₂ : k ≠ -1)
    {F : ℂ → ℂ} (hF0 : F 0 = 0) (hF : ∀ z ∈ disk, HasDerivAt F (rad k z)⁻¹ z) :
    Tendsto (fun r : ℝ => F (r : ℂ)) (𝓝[<] 1) (𝓝 (OMA.S_mo_220164.ellK k)) := by
  let g : ℝ → ℂ := fun t => (rad k (t : ℂ))⁻¹
  have hg : IntervalIntegrable g volume (0 : ℝ) 1 := real_g_integrable hk hk₁ hk₂
  have hc : ContinuousWithinAt (fun r : ℝ => ∫ t in (0 : ℝ)..r, g t) (Icc 0 1) 1 :=
    intervalIntegral.continuousWithinAt_primitive (by simp) (by simpa using hg)
  have hle : (𝓝[<] (1 : ℝ)) ≤ 𝓝[Icc 0 1] 1 := by
    rw [nhdsWithin]
    exact le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))
  have ht := hc.tendsto.mono_left hle
  rw [ellK_eq_integral hk]
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hder (t : ℝ) (ht : t ∈ [[(0 : ℝ), r]]) : HasDerivAt (fun t : ℝ => F (t : ℂ)) (g t) t := by
    rw [uIcc_of_le hr.1.le] at ht
    refine (hF _ ?_).comp_ofReal
    rw [mem_disk, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans_lt hr.2
  have hi : IntervalIntegrable g volume (0 : ℝ) r := hg.mono_set (by
    rw [uIcc_of_le hr.1.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hr.2.le)
  simpa [hF0] using intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi

private def radius (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)

private lemma radius_mem (n : ℕ) : radius n ∈ Ico 0 1 := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact ⟨by unfold radius; linarith, by unfold radius; linarith⟩

private lemma radius_tendsto : Tendsto radius atTop (𝓝 (1 : ℝ)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h
  exact h

private lemma radius_tendsto_left : Tendsto radius atTop (𝓝[<] (1 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨radius_tendsto, Filter.Eventually.of_forall fun n => (radius_mem n).2⟩

private lemma radius_cast_mem (n : ℕ) : (radius n : ℂ) ∈ disk := by
  rw [mem_disk, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radius_mem n).1]
  exact (radius_mem n).2

private lemma lift_ode {k : ℂ} (hk : ‖k‖ ≤ 1) {F : ℂ → ℂ}
    (hF : ∀ z ∈ disk, HasDerivAt F (rad k z)⁻¹ z) {y : ℂ} {x : ℝ}
    (hz : lift F y x ∈ disk) (h : F (lift F y x) = (x : ℂ) * y) :
    HasDerivAt (fun t => y * rad k (lift F y t)) (y ^ 2 * acc k (lift F y x)) x := by
  have hd := lift_deriv hk hF hz h
  have hr := ((deriv_rad hk hz).scomp x hd).const_mul y
  apply hr.congr_deriv
  simp only [smul_eq_mul]
  have hne := rad_ne_zero hk hz
  field_simp

private lemma uniform_pair {K : ℂ} {A : ℕ → ℂ} {S : Set ℝ}
    {s : ℝ → ℂ} {w : ℕ → ℝ → ℂ} (hA : Tendsto A atTop (𝓝 K))
    (hw : TendstoUniformlyOn w s atTop S) :
    TendstoUniformlyOn (fun n x => (A n, w n x)) (fun x => (K, s x)) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at hw ⊢
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hA ε hε, hw ε hε] with n hn hn' x hx
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨by simpa only [dist_comm] using hn, hn' x hx⟩

private lemma uniform_continuous_pair_apply {K : ℂ} {A : ℕ → ℂ} {S : Set ℝ}
    {s : ℝ → ℂ} {w : ℕ → ℝ → ℂ} (hA : Tendsto A atTop (𝓝 K))
    (hw : TendstoUniformlyOn w s atTop S)
    (hwd : ∀ n x, x ∈ S → w n x ∈ closedDisk) (hsd : MapsTo s S closedDisk)
    {G : ℂ × ℂ → ℂ} (hG : ContinuousOn G ((closedBall K 1) ×ˢ closedDisk)) :
    TendstoUniformlyOn (fun n x => G (A n, w n x)) (fun x => G (K, s x)) atTop S := by
  have hcompact : IsCompact ((closedBall K 1) ×ˢ closedDisk) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  apply UniformContinuousOn.comp_tendstoUniformlyOn_eventually _ _
    (hcompact.uniformContinuousOn_of_continuous hG) (uniform_pair hA hw)
  · filter_upwards [hA.eventually (Metric.closedBall_mem_nhds K zero_lt_one)] with n hn x hx
    exact ⟨hn, hwd n x hx⟩
  · intro x hx
    exact ⟨by simp, hsd hx⟩

/-- The inverse lifts converge with both derivatives as the real endpoints tend to one. -/
private lemma half_path {k : ℂ} (hk : ‖k‖ ≤ 1) (hk₁ : k ≠ 1) (hk₂ : k ≠ -1) :
    ∃ s v : ℝ → ℂ,
      s 0 = 0 ∧ v 0 = OMA.S_mo_220164.ellK k ∧ s 1 = 1 ∧ v 1 = 0 ∧
      MapsTo s (Icc (-1) 1) closedDisk ∧
      ContinuousOn s (Icc (-1) 1) ∧ ContinuousOn v (Icc (-1) 1) ∧
      ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt s (v x) x ∧
        HasDerivAt v (OMA.S_mo_220164.ellK k ^ 2 * acc k (s x)) x := by
  obtain ⟨F, hF0, hF⟩ := primitive_exists hk
  let K := OMA.S_mo_220164.ellK k
  let A : ℕ → ℂ := fun n => F (radius n : ℂ)
  have hA : Tendsto A atTop (𝓝 K) :=
    (primitive_tendsto_ellK hk hk₁ hk₂ hF0 hF).comp radius_tendsto_left
  let w : ℕ → ℝ → ℂ := fun n => lift F (A n)
  let v : ℕ → ℝ → ℂ := fun n x => A n * rad k (w n x)
  let a : ℕ → ℝ → ℂ := fun n x => A n ^ 2 * acc k (w n x)
  let S := Icc (-1 : ℝ) 1
  have him (n : ℕ) (x : ℝ) (hx : x ∈ S) :
      w n x ∈ disk ∧ F (w n x) = (x : ℂ) * A n :=
    Function.invFunOn_pos (symmetric_radial_lifts hk hF0 hF (radius_cast_mem n) hx)
  have hd (n : ℕ) (x : ℝ) (hx : x ∈ S) :
      HasDerivAt (w n) (v n x) x ∧ HasDerivAt (v n) (a n x) x :=
    ⟨lift_deriv hk hF (him n x hx).1 (him n x hx).2,
      lift_ode hk hF (him n x hx).1 (him n x hx).2⟩
  have hwd (n : ℕ) (x : ℝ) (hx : x ∈ S) : w n x ∈ closedDisk :=
    (mem_closedDisk _).mpr ((mem_disk _).mp (him n x hx).1).le
  have hdist (m n : ℕ) (x : ℝ) (hx : x ∈ S) : dist (w m x) (w n x) ≤ 2 * dist (A m) (A n) := by
    have hex := primitive_expands hk hF (him n x hx).1 (him m x hx).1
    rw [(him n x hx).2, (him m x hx).2, ← mul_sub, norm_mul] at hex
    have hnorm : ‖(x : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact hx
    simp only [dist_eq_norm]
    exact hex.trans (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hnorm) (norm_nonneg (A m - A n))])
  have huc : UniformCauchySeqOn w atTop S := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hA.cauchySeq (ε / 2) (half_pos hε)
    exact ⟨N, fun m hm n hn x hx => (hdist m n x hx).trans_lt (by linarith [hN m hm n hn])⟩
  have hs_exists (x : ℝ) (hx : x ∈ S) : ∃ z, Tendsto (fun n => w n x) atTop (𝓝 z) :=
    cauchySeq_tendsto_of_complete (huc.cauchySeq hx)
  let s : ℝ → ℂ := fun x => if hx : x ∈ S then (hs_exists x hx).choose else 0
  have hst (x : ℝ) (hx : x ∈ S) : Tendsto (fun n => w n x) atTop (𝓝 (s x)) := by
    have e : s x = (hs_exists x hx).choose := by simp [s, hx]
    rw [e]
    exact (hs_exists x hx).choose_spec
  have hsu : TendstoUniformlyOn w s atTop S := huc.tendstoUniformlyOn_of_tendsto hst
  have hsd : MapsTo s S closedDisk := by
    intro x hx
    exact isClosed_closedBall.mem_of_tendsto (hst x hx) (.of_forall fun n => hwd n x hx)
  let V : ℝ → ℂ := fun x => K * rad k (s x)
  let B : ℝ → ℂ := fun x => K ^ 2 * acc k (s x)
  have hradC : ContinuousOn (fun p : ℂ × ℂ => rad k p.2) (closedBall K 1 ×ˢ closedDisk) :=
    (continuousOn_rad hk).comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hvC : ContinuousOn (fun p : ℂ × ℂ => p.1 * rad k p.2) (closedBall K 1 ×ˢ closedDisk) :=
    continuous_fst.continuousOn.mul hradC
  have haC : ContinuousOn (fun p : ℂ × ℂ => p.1 ^ 2 * acc k p.2) (closedBall K 1 ×ˢ closedDisk) := by
    unfold acc
    fun_prop
  have hvu : TendstoUniformlyOn v V atTop S := uniform_continuous_pair_apply hA hsu hwd hsd hvC
  have hau : TendstoUniformlyOn a B atTop S := uniform_continuous_pair_apply hA hsu hwd hsd haC
  have hsC : ContinuousOn s S :=
    hsu.continuousOn (.of_forall fun n x hx => (hd n x hx).1.continuousAt.continuousWithinAt)
  have hVC : ContinuousOn V S :=
    hvu.continuousOn (.of_forall fun n x hx => (hd n x hx).2.continuousAt.continuousWithinAt)
  have hs0 : s 0 = 0 := by
    have hw0 (n : ℕ) : w n 0 = 0 := lift_at_image hk hF zero_mem_disk (by simp [hF0])
    exact tendsto_nhds_unique (hst 0 (by norm_num [S]))
      (by simp only [hw0]; exact tendsto_const_nhds)
  have hs1 : s 1 = 1 := by
    have hw1 (n : ℕ) : w n 1 = (radius n : ℂ) :=
      lift_at_image hk hF (radius_cast_mem n) (by simp [A])
    have ht : Tendsto (fun n => (radius n : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.comp radius_tendsto
    rw [Complex.ofReal_one] at ht
    exact tendsto_nhds_unique (hst 1 (by norm_num [S])) (by simpa only [hw1] using ht)
  refine ⟨s, V, hs0, by simp [V, hs0, rad_zero, K], hs1, by simp [V, hs1, rad_one],
    hsd, hsC, hVC, ?_⟩
  intro x hx
  exact ⟨hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hvu.mono Ioo_subset_Icc_self)
      (.of_forall fun n t ht => (hd n t (Ioo_subset_Icc_self ht)).1)
      (fun t ht => hst t (Ioo_subset_Icc_self ht)) hx,
    hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hau.mono Ioo_subset_Icc_self)
      (.of_forall fun n t ht => (hd n t (Ioo_subset_Icc_self ht)).2)
      (fun _ ht => hvu.tendsto_at (Ioo_subset_Icc_self ht)) hx⟩

private lemma deriv_at_midpoint_left {f d : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hd : ContinuousOn d (Icc (-1) 1))
    (h : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (d x) x) :
    HasDerivWithinAt f (d 1) (Iic 1) 1 := by
  have hmem : (1 : ℝ) ∈ Icc (-1) 1 := by norm_num
  have hnear : Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  apply hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun x hx => (h x hx).differentiableAt.differentiableWithinAt)
    ((hf 1 hmem).mono Ioo_subset_Icc_self) hnear
  have hle : (𝓝[<] (1 : ℝ)) ≤ 𝓝[Icc (-1) 1] 1 := by
    rw [nhdsWithin]
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset hnear Ioo_subset_Icc_self))
  apply ((hd 1 hmem).tendsto.mono_left hle).congr'
  filter_upwards [hnear] with x hx using (h x hx).deriv.symm

private lemma reflect_midpoint_deriv {f : ℝ → ℂ} {d c : ℂ}
    (hf : HasDerivWithinAt f d (Iic 1) 1) (hval : c * f 1 = f 1) (hder : -(c * d) = d) :
    HasDerivAt (fun x : ℝ => if x ≤ 1 then f x else c * f (2 - x)) d 1 := by
  let g : ℝ → ℂ := fun x => if x ≤ 1 then f x else c * f (2 - x)
  have hl : HasDerivWithinAt g d (Iic 1) 1 :=
    hf.congr (fun _ hx => if_pos hx) (if_pos le_rfl)
  have hmap : MapsTo (fun x : ℝ => 2 - x) (Ici 1) (Iic 1) :=
    fun x hx => show 2 - x ≤ 1 by linarith [show 1 ≤ x from hx]
  have hinner : HasDerivAt (fun x : ℝ => 2 - x) (-1) 1 :=
    (hasDerivAt_id (1 : ℝ)).const_sub 2
  have h₂ := (hf.const_mul c).scomp_of_eq 1 hinner.hasDerivWithinAt hmap (by norm_num)
  have hr : HasDerivWithinAt (fun x : ℝ => c * f (2 - x)) d (Ici 1) 1 := by
    simp only [neg_smul, one_smul, hder] at h₂
    exact h₂
  have hr' : HasDerivWithinAt g d (Ici 1) 1 := by
    apply hr.congr
    · intro x hx
      rcases eq_or_lt_of_le (show 1 ≤ x from hx) with e | e
      · subst x
        simpa [g, show (2 : ℝ) - 1 = 1 by norm_num] using hval.symm
      · exact if_neg (not_le_of_gt e)
    · simpa [g, show (2 : ℝ) - 1 = 1 by norm_num] using hval.symm
  have hh := hl.union hr'
  rw [Iic_union_Ici] at hh
  exact hh.hasDerivAt univ_mem

private lemma full_path {k : ℂ} (hk : ‖k‖ ≤ 1) (hk₁ : k ≠ 1) (hk₂ : k ≠ -1) :
    ∃ s v : ℝ → ℂ, OMA.S_mo_220164.IsSnPath k s v ∧
      ∀ x ∈ Ioo (0 : ℝ) 2, ‖s x‖ ≤ ‖s 1‖ := by
  obtain ⟨s, v, hs0, hv0, hs1, hv1, hnorm, hsC, hvC, hv⟩ := half_path hk hk₁ hk₂
  let K := OMA.S_mo_220164.ellK k
  let W : ℝ → ℂ := fun x => if x ≤ 1 then s x else s (2 - x)
  let V : ℝ → ℂ := fun x => if x ≤ 1 then v x else -v (2 - x)
  have hW1 : W 1 = 1 := by simp [W, hs1]
  have hV1 : V 1 = 0 := by simp [V, hv1]
  refine ⟨W, V, ⟨by simp [W, hs0], by simp [V, hv0], ?_⟩, ?_⟩
  · intro x hx
    change HasDerivAt W (V x) x ∧ HasDerivAt V (K ^ 2 * acc k (W x)) x
    rcases lt_trichotomy x 1 with h | rfl | h
    · have h₀ : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], h⟩
      have hnear : ∀ᶠ t : ℝ in 𝓝 x, t < 1 := Iio_mem_nhds h
      have hW : W =ᶠ[𝓝 x] s := hnear.mono fun _ ht => if_pos ht.le
      have hV : V =ᶠ[𝓝 x] v := hnear.mono fun _ ht => if_pos ht.le
      have hw : HasDerivAt W (v x) x := (hv x h₀).1.congr_of_eventuallyEq hW
      have hv' : HasDerivAt V (K ^ 2 * acc k (s x)) x := (hv x h₀).2.congr_of_eventuallyEq hV
      simpa only [W, V, if_pos h.le] using And.intro hw hv'
    · have hdₛ := deriv_at_midpoint_left hsC hvC (fun x hx => (hv x hx).1)
      have hacc : ContinuousOn (fun x => K ^ 2 * acc k (s x)) (Icc (-1) 1) := by
        have hc : Continuous (fun z => K ^ 2 * acc k z) := by unfold acc; fun_prop
        exact hc.comp_continuousOn hsC
      have hdᵥ := deriv_at_midpoint_left hvC hacc (fun x hx => (hv x hx).2)
      have hw : HasDerivAt W (v 1) 1 := by
        have hd := reflect_midpoint_deriv (c := 1) hdₛ (by simp) (by simp [hv1])
        simp only [one_mul] at hd
        exact hd
      have hv' : HasDerivAt V (K ^ 2 * acc k (s 1)) 1 := by
        have hd := reflect_midpoint_deriv (c := -1) hdᵥ (by simp [hv1]) (by simp)
        simp only [neg_one_mul] at hd
        exact hd
      exact ⟨by simpa only [hV1, hv1] using hw, by simpa only [hW1, hs1] using hv'⟩
    · have h₀ : 2 - x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith⟩
      have hin : HasDerivAt (fun t : ℝ => 2 - t) (-1) x := (hasDerivAt_id x).const_sub 2
      have hnear : ∀ᶠ t : ℝ in 𝓝 x, 1 < t := Ioi_mem_nhds h
      have hW : W =ᶠ[𝓝 x] fun t => s (2 - t) :=
        hnear.mono fun _ ht => if_neg (not_le_of_gt ht)
      have hV : V =ᶠ[𝓝 x] fun t => -v (2 - t) :=
        hnear.mono fun _ ht => if_neg (not_le_of_gt ht)
      have hw : HasDerivAt W (-v (2 - x)) x := by
        have hd := (hv _ h₀).1.scomp x hin
        simp only [neg_smul, one_smul] at hd
        exact hd.congr_of_eventuallyEq hW
      have hv' : HasDerivAt V (K ^ 2 * acc k (s (2 - x))) x := by
        have hd := ((hv _ h₀).2.scomp x hin).neg
        simp only [neg_smul, one_smul, neg_neg] at hd
        exact hd.congr_of_eventuallyEq hV
      simpa only [W, V, if_neg (not_le_of_gt h)] using And.intro hw hv'
  · intro x hx
    rw [hW1, norm_one]
    by_cases h : x ≤ 1
    · rw [show W x = s x from if_pos h]
      exact (mem_closedDisk _).mp (hnorm ⟨by linarith [hx.1], h⟩)
    · have hb : 2 - x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith⟩
      simpa only [W, if_neg h] using (mem_closedDisk _).mp (hnorm hb)

end OMA.Mo220164

theorem OMA.solution : type_of% @OMA.S_mo_220164.main := by
  intro k hk hk₁ hk₂
  exact OMA.Mo220164.full_path hk hk₁ hk₂
