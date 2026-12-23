import OMAStatements.S_mo_84406
import Mathlib

/-!
# mo-84406: no minimizer of the functional vanishes at pi/2

If y were a minimizer with y(pi/2) = 0, multiplicative variations y * exp(l * psi) keep the
endpoint value and give a weak Euler-Lagrange identity. It yields
R + L y y^prime / N = 0 with R(t) the tail integral of L N. At the first zero a0 of y the quantity
log y + L sin * arcsin(R / (L y)) has bounded derivative, so log y stays bounded below near a0,
a contradiction.
-/

namespace OMA.Dp84406

open MeasureTheory Set Real Filter Topology

noncomputable def LL (x : ℝ) : ℝ := Real.log (Real.sin x / (1 - Real.cos x)) + Real.pi / 2

lemma cos_lt_one' {x : ℝ} (h0 : 0 < x) (h1 : x < π) : cos x < 1 := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) h1.le h0
  simpa using this

lemma ratio_eq {x : ℝ} (h0 : 0 < x) (h1 : x < π) :
    sin x / (1 - cos x) = (1 + cos x) / sin x := by
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 h1
  have hc := cos_lt_one' h0 h1
  rw [div_eq_div_iff (by linarith) hs.ne']
  nlinarith [sin_sq_add_cos_sq x]

lemma LL_ge {x : ℝ} (h0 : 0 < x) (h1 : x ≤ π / 2) : π / 2 ≤ LL x := by
  have hpi := Real.pi_pos
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc0 : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have hs1 : sin x ≤ 1 := sin_le_one x
  unfold LL
  rw [ratio_eq h0 (by linarith)]
  have : 1 ≤ (1 + cos x) / sin x := by rw [le_div_iff₀ hs]; linarith
  have := Real.log_nonneg this
  linarith

lemma LL_pos {x : ℝ} (h0 : 0 < x) (h1 : x ≤ π / 2) : 0 < LL x := by
  have := LL_ge h0 h1; linarith [Real.pi_pos]

lemma hasDerivAt_LL {x : ℝ} (h0 : 0 < x) (h1 : x < π) :
    HasDerivAt LL (-1 / sin x) x := by
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 h1
  have hc := cos_lt_one' h0 h1
  have hne : (1 - cos x) ≠ 0 := by linarith
  have hd := ((hasDerivAt_sin x).div ((hasDerivAt_cos x).const_sub 1) hne).log
    (div_pos hs (by linarith)).ne'
  have h2 := hd.add_const (π / 2)
  refine h2.congr_deriv ?_
  have h3 : (1 - cos x) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  simp only [Pi.div_apply]
  field_simp
  nlinarith [sin_sq_add_cos_sq x]

lemma continuousOn_LL : ContinuousOn LL (Ioo 0 π) :=
  fun x hx => (hasDerivAt_LL hx.1 hx.2).continuousAt.continuousWithinAt

lemma intervalIntegrable_LL : IntervalIntegrable LL volume 0 (π / 2) := by
  have hpi := Real.pi_pos
  have h1 : IntervalIntegrable (fun x => Real.log (1 + cos x) - (Real.log ∘ sin) x + π / 2)
      volume 0 (π / 2) := by
    refine (IntervalIntegrable.sub ?_ intervalIntegrable_log_sin).add intervalIntegrable_const
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.log (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    have : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩
    linarith
  refine h1.congr_uIoo ?_
  intro x hx
  rw [uIoo_of_le (by linarith)] at hx
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
  have hc0 : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hx.2.le⟩
  simp only [LL, Function.comp]
  rw [ratio_eq hx.1 (by linarith [hx.2]), Real.log_div (by linarith) hs.ne']

end OMA.Dp84406

namespace OMA.Dp84406

open MeasureTheory Set Real Filter Topology

noncomputable def clamp (x : ℝ) : ℝ := max 0 (min x (π / 2))

lemma clamp_mem (x : ℝ) : clamp x ∈ Icc 0 (π / 2) := by
  have := Real.pi_pos
  refine ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

lemma clamp_eq {x : ℝ} (hx : x ∈ Icc 0 (π / 2)) : clamp x = x := by
  unfold clamp; rw [min_eq_left hx.2, max_eq_right hx.1]

lemma continuous_clamp : Continuous clamp := by unfold clamp; fun_prop

noncomputable def Yc (y : ℝ → ℝ) (x : ℝ) : ℝ := y (clamp x)
noncomputable def Dc (y : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin y (Icc 0 (π / 2)) (clamp x)
noncomputable def NN (y : ℝ → ℝ) (x : ℝ) : ℝ := Real.sqrt (Yc y x ^ 2 + Dc y x ^ 2)

section
variable {y : ℝ → ℝ} (hy : ContDiffOn ℝ 1 y (Icc 0 (π / 2)))
include hy

lemma continuous_Yc : Continuous (Yc y) :=
  hy.continuousOn.comp_continuous continuous_clamp clamp_mem

lemma continuous_Dc : Continuous (Dc y) :=
  (hy.continuousOn_derivWithin (uniqueDiffOn_Icc Real.pi_div_two_pos) le_rfl).comp_continuous
    continuous_clamp clamp_mem

lemma continuous_NN : Continuous (NN y) := by
  have := continuous_Yc hy; have := continuous_Dc hy
  unfold NN; fun_prop

lemma hasDerivAt_y {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) : HasDerivAt y (Dc y x) x := by
  have hm : Icc 0 (π / 2) ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have h1 := ((hy.differentiableOn one_ne_zero) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
  unfold Dc; rw [clamp_eq (Ioo_subset_Icc_self hx)]
  exact h1.hasDerivAt hm

lemma hasDerivAt_Yc {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) : HasDerivAt (Yc y) (Dc y x) x := by
  have hm : Icc 0 (π / 2) ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  refine (hasDerivAt_y hy hx).congr_of_eventuallyEq ?_
  filter_upwards [hm] with u hu
  simp [Yc, clamp_eq hu]

lemma deriv_y {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) : deriv y x = Dc y x :=
  (hasDerivAt_y hy hx).deriv

/-- The functional of an admissible function vanishing at the right end. -/
lemma functional_eq (h0 : y 0 = 1) (h1 : y (π / 2) = 0) :
    OMA.S_mo_84406.functional y = ∫ x in (0 : ℝ)..(π / 2), LL x * NN y x := by
  have hpi := Real.pi_pos
  have hle : (0 : ℝ) ≤ π / 2 := by linarith
  have hIoo : uIoo (0 : ℝ) (π / 2) = Ioo 0 (π / 2) := uIoo_of_le hle
  have hA : IntervalIntegrable (fun x => LL x * NN y x) volume 0 (π / 2) :=
    intervalIntegrable_LL.mul_continuousOn (continuous_NN hy).continuousOn
  have hB : IntervalIntegrable (fun x => (π / 2) * deriv y x) volume 0 (π / 2) := by
    have hc : Continuous (fun x => (π / 2) * Dc y x) := by have := continuous_Dc hy; fun_prop
    refine (hc.intervalIntegrable 0 (π / 2)).congr_uIoo ?_
    intro x hx; rw [hIoo] at hx; simp [deriv_y hy hx]
  have hD : IntervalIntegrable (deriv y) volume 0 (π / 2) := by
    refine ((continuous_Dc hy).intervalIntegrable 0 (π / 2)).congr_uIoo ?_
    intro x hx; rw [hIoo] at hx; simp [deriv_y hy hx]
  have hF : ∫ x in (0 : ℝ)..(π / 2), deriv y x = y (π / 2) - y 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hy.continuousOn
      (fun x hx => by rw [deriv_y hy hx]; exact hasDerivAt_y hy hx) hD
  unfold OMA.S_mo_84406.functional
  rw [intervalIntegral.integral_congr_uIoo (g := fun x => (LL x * NN y x + (π / 2) * deriv y x) + 1)]
  · rw [intervalIntegral.integral_add (hA.add hB) intervalIntegrable_const,
      intervalIntegral.integral_add hA hB, intervalIntegral.integral_const_mul, hF, h0, h1]
    simp
  · intro x hx
    rw [hIoo] at hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hc : clamp x = x := clamp_eq (Ioo_subset_Icc_self hx)
    simp only [hx0, if_false, NN, Yc, hc, deriv_y hy hx, LL]
    ring

end

end OMA.Dp84406

namespace OMA.Dp84406

open MeasureTheory Set Real Filter Topology

lemma hasDerivAt_aux (c s Y D p l : ℝ) :
    HasDerivAt (fun l => c * (Real.exp (l * s) * Real.sqrt (Y ^ 2 + (D + l * p * Y) ^ 2)))
      (c * (s * Real.exp (l * s) * Real.sqrt (Y ^ 2 + (D + l * p * Y) ^ 2) +
        Real.exp (l * s) * (p * Y) *
          ((D + l * p * Y) / Real.sqrt (Y ^ 2 + (D + l * p * Y) ^ 2)))) l := by
  have he : HasDerivAt (fun l => Real.exp (l * s)) (Real.exp (l * s) * s) l := by
    have := ((hasDerivAt_id l).mul_const s).exp
    simpa using this
  by_cases hY : Y = 0
  · subst hY
    have key := (he.mul_const (Real.sqrt (D ^ 2))).const_mul c
    have hf : (fun l => c * (Real.exp (l * s) * Real.sqrt ((0:ℝ) ^ 2 + (D + l * p * 0) ^ 2))) =
        fun l => c * (Real.exp (l * s) * Real.sqrt (D ^ 2)) := by funext l; simp
    rw [hf]; refine key.congr_deriv ?_; simp only [zero_pow two_ne_zero, mul_zero, add_zero, zero_add, zero_mul]; ring
  · have hq : HasDerivAt (fun l => Y ^ 2 + (D + l * p * Y) ^ 2)
        (2 * (D + l * p * Y) * (p * Y)) l := by
      have h1 : HasDerivAt (fun l => D + l * p * Y) (p * Y) l := by
        have := (((hasDerivAt_id l).mul_const p).mul_const Y).const_add D
        simpa [mul_assoc] using this
      have := (h1.pow 2).const_add (Y ^ 2)
      refine this.congr_deriv ?_
      simp
    have hpos : 0 < Y ^ 2 + (D + l * p * Y) ^ 2 := by positivity
    have hs := hq.sqrt hpos.ne'
    have key := (he.mul hs).const_mul c
    refine key.congr_deriv ?_
    have hsq : 0 < Real.sqrt (Y ^ 2 + (D + l * p * Y) ^ 2) := Real.sqrt_pos.2 hpos
    field_simp

lemma bound_aux {c s Y D p l S P Ym Dm : ℝ} (hc : 0 ≤ c) (hs : |s| ≤ S) (hp : |p| ≤ P)
    (hY : |Y| ≤ Ym) (hD : |D| ≤ Dm) (hl : |l| ≤ 1) :
    ‖c * (s * Real.exp (l * s) * Real.sqrt (Y ^ 2 + (D + l * p * Y) ^ 2) +
        Real.exp (l * s) * (p * Y) *
          ((D + l * p * Y) / Real.sqrt (Y ^ 2 + (D + l * p * Y) ^ 2)))‖ ≤
      c * (Real.exp S * (S * (Ym + (Dm + P * Ym)) + P * Ym)) := by
  set b := D + l * p * Y with hb
  set q := Y ^ 2 + b ^ 2 with hq
  have hS : 0 ≤ S := (abs_nonneg _).trans hs
  have hP : 0 ≤ P := (abs_nonneg _).trans hp
  have hYm : 0 ≤ Ym := (abs_nonneg _).trans hY
  have hls : l * s ≤ S := by
    calc l * s ≤ |l * s| := le_abs_self _
      _ = |l| * |s| := abs_mul _ _
      _ ≤ 1 * S := by gcongr
      _ = S := one_mul S
  have e_le : Real.exp (l * s) ≤ Real.exp S := Real.exp_le_exp.2 hls
  have e_pos : 0 < Real.exp (l * s) := Real.exp_pos _
  have hbabs : |b| ≤ Dm + P * Ym := by
    calc |b| ≤ |D| + |l * p * Y| := abs_add_le _ _
      _ = |D| + |l| * |p| * |Y| := by rw [abs_mul, abs_mul]
      _ ≤ Dm + 1 * P * Ym := by gcongr
      _ = Dm + P * Ym := by ring
  have hsq : Real.sqrt q ≤ Ym + (Dm + P * Ym) := by
    have h1 : Real.sqrt q ≤ |Y| + |b| := by
      rw [Real.sqrt_le_left]
      · have := abs_nonneg Y; have := abs_nonneg b
        nlinarith [sq_abs Y, sq_abs b, mul_nonneg (abs_nonneg Y) (abs_nonneg b)]
      · positivity
    linarith
  have hr : |b / Real.sqrt q| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply div_le_one_of_le₀ _ (Real.sqrt_nonneg _)
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg Y])
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left _ hc
  calc |s * Real.exp (l * s) * Real.sqrt q + Real.exp (l * s) * (p * Y) * (b / Real.sqrt q)|
      ≤ |s * Real.exp (l * s) * Real.sqrt q| + |Real.exp (l * s) * (p * Y) * (b / Real.sqrt q)| :=
        abs_add_le _ _
    _ = |s| * Real.exp (l * s) * Real.sqrt q +
          Real.exp (l * s) * (|p| * |Y|) * |b / Real.sqrt q| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos e_pos,
          abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ S * Real.exp S * (Ym + (Dm + P * Ym)) + Real.exp S * (P * Ym) * 1 := by
        gcongr
    _ = Real.exp S * (S * (Ym + (Dm + P * Ym)) + P * Ym) := by ring

end OMA.Dp84406

namespace OMA.Dp84406

open MeasureTheory Set Real Filter Topology

noncomputable def Fv (y ψ : ℝ → ℝ) (l x : ℝ) : ℝ :=
  LL x * (Real.exp (l * ψ x) *
    Real.sqrt (Yc y x ^ 2 + (Dc y x + l * deriv ψ x * Yc y x) ^ 2))

noncomputable def Fd (y ψ : ℝ → ℝ) (l x : ℝ) : ℝ :=
  LL x * (ψ x * Real.exp (l * ψ x) *
      Real.sqrt (Yc y x ^ 2 + (Dc y x + l * deriv ψ x * Yc y x) ^ 2) +
    Real.exp (l * ψ x) * (deriv ψ x * Yc y x) *
      ((Dc y x + l * deriv ψ x * Yc y x) /
        Real.sqrt (Yc y x ^ 2 + (Dc y x + l * deriv ψ x * Yc y x) ^ 2)))

lemma exists_bound_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 (π / 2))) :
    ∃ C, ∀ x ∈ Icc 0 (π / 2), |f x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc).exists_bound_of_continuousOn hf
  exact ⟨C, fun x hx => by simpa [Real.norm_eq_abs] using hC x hx⟩

theorem weak_EL {y : ℝ → ℝ} (hy : ContDiffOn ℝ 1 y (Icc 0 (π / 2))) (h0 : y 0 = 1)
    (h1 : y (π / 2) = 0) (hmin : IsMinOn OMA.S_mo_84406.functional OMA.S_mo_84406.admissible y)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψ0 : ψ 0 = 0) :
    ∫ x in (0 : ℝ)..(π / 2),
      LL x * (ψ x * NN y x + deriv ψ x * Yc y x * (Dc y x / NN y x)) = 0 := by
  have hpi := Real.pi_pos
  have hle : (0 : ℝ) ≤ π / 2 := by linarith
  have hIoo : uIoo (0 : ℝ) (π / 2) = Ioo 0 (π / 2) := uIoo_of_le hle
  have hIoc : uIoc (0 : ℝ) (π / 2) = Ioc 0 (π / 2) := uIoc_of_le hle
  have hψc : Continuous ψ := hψ.continuous
  have hψ'c : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  have hYc := continuous_Yc hy
  have hDc := continuous_Dc hy
  -- the varied functions
  set z : ℝ → ℝ → ℝ := fun l x => y x * Real.exp (l * ψ x) with hz
  have hzC : ∀ l, ContDiffOn ℝ 1 (z l) (Icc 0 (π / 2)) := by
    intro l
    have : ContDiff ℝ 1 (fun x => Real.exp (l * ψ x)) :=
      (contDiff_const.mul hψ).exp
    exact hy.mul this.contDiffOn
  have hzA : ∀ l, z l ∈ OMA.S_mo_84406.admissible := by
    intro l; refine ⟨hzC l, ?_⟩; simp [hz, h0, hψ0]
  have hz1 : ∀ l, z l (π / 2) = 0 := by intro l; simp [hz, h1]
  have hz0 : ∀ l, z l 0 = 1 := by intro l; simp [hz, h0, hψ0]
  -- the functional along the variation
  have hG : ∀ l, OMA.S_mo_84406.functional (z l) = ∫ x in (0 : ℝ)..(π / 2), Fv y ψ l x := by
    intro l
    rw [functional_eq (hzC l) (hz0 l) (hz1 l)]
    apply intervalIntegral.integral_congr_uIoo
    intro x hx
    rw [hIoo] at hx
    have hxI : x ∈ Icc 0 (π / 2) := Ioo_subset_Icc_self hx
    have hd1 : HasDerivAt (z l) (Dc (z l) x) x := hasDerivAt_y (hzC l) hx
    have hd2 : HasDerivAt (z l)
        (Dc y x * Real.exp (l * ψ x) + y x * (Real.exp (l * ψ x) * (l * deriv ψ x))) x := by
      have he : HasDerivAt (fun x => Real.exp (l * ψ x)) (Real.exp (l * ψ x) * (l * deriv ψ x)) x :=
        (((hψ.differentiable one_ne_zero) x).hasDerivAt.const_mul l).exp
      exact (hasDerivAt_y hy hx).mul he
    have hD : Dc (z l) x = (Dc y x + l * deriv ψ x * Yc y x) * Real.exp (l * ψ x) := by
      rw [hd1.unique hd2]; simp only [Yc, clamp_eq hxI]; ring
    have hY : Yc (z l) x = Yc y x * Real.exp (l * ψ x) := by
      simp only [Yc, clamp_eq hxI, hz]
    simp only [Fv, NN, hD, hY]
    congr 1
    have he : 0 < Real.exp (l * ψ x) := Real.exp_pos _
    rw [show (Yc y x * Real.exp (l * ψ x)) ^ 2 +
        ((Dc y x + l * deriv ψ x * Yc y x) * Real.exp (l * ψ x)) ^ 2 =
        Real.exp (l * ψ x) ^ 2 * (Yc y x ^ 2 + (Dc y x + l * deriv ψ x * Yc y x) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq he.le]
  have hG0 : OMA.S_mo_84406.functional y = ∫ x in (0 : ℝ)..(π / 2), Fv y ψ 0 x := by
    have : z 0 = y := by funext x; simp [hz]
    rw [← hG 0, this]
  -- local minimum
  have hmin' : IsLocalMin (fun l => ∫ x in (0 : ℝ)..(π / 2), Fv y ψ l x) 0 := by
    refine Filter.Eventually.of_forall (fun l => ?_)
    simp only
    rw [← hG0, ← hG l]
    exact (isMinOn_iff.mp hmin) _ (hzA l)
  -- bounds
  obtain ⟨Ym, hYm⟩ := exists_bound_Icc hy.continuousOn
  obtain ⟨Dm, hDm⟩ := exists_bound_Icc
    (hy.continuousOn_derivWithin (uniqueDiffOn_Icc Real.pi_div_two_pos) le_rfl)
  obtain ⟨S, hS⟩ := exists_bound_Icc hψc.continuousOn
  obtain ⟨P, hP⟩ := exists_bound_Icc hψ'c.continuousOn
  set K := Real.exp S * (S * (Ym + (Dm + P * Ym)) + P * Ym) with hK
  have hFvint : ∀ l, IntervalIntegrable (Fv y ψ l) volume 0 (π / 2) := by
    intro l
    have : Continuous (fun x => Real.exp (l * ψ x) *
        Real.sqrt (Yc y x ^ 2 + (Dc y x + l * deriv ψ x * Yc y x) ^ 2)) := by fun_prop
    exact intervalIntegrable_LL.mul_continuousOn this.continuousOn
  have hLLm : Measurable LL := by unfold LL; fun_prop
  have hFdm : AEStronglyMeasurable (Fd y ψ 0) (volume.restrict (uIoc 0 (π / 2))) := by
    have : Measurable (Fd y ψ 0) := by
      have := hYc.measurable; have := hDc.measurable; have := hψc.measurable
      have := hψ'c.measurable
      unfold Fd; fun_prop
    exact this.aestronglyMeasurable
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun l x => Fv y ψ l x) (F' := fun l x => Fd y ψ l x) (x₀ := 0) (a := 0) (b := π / 2)
    (μ := volume) (s := Metric.ball 0 1) (bound := fun x => LL x * K) (Metric.ball_mem_nhds 0 one_pos)
    (Filter.Eventually.of_forall (fun l => (intervalIntegrable_iff.mp (hFvint l)).aestronglyMeasurable))
    (hFvint 0) hFdm ?_ (intervalIntegrable_LL.mul_const K) ?_
  · have h0' := hmin'.hasDerivAt_eq_zero hderiv.2
    refine Eq.trans ?_ h0'
    apply intervalIntegral.integral_congr
    intro x _
    simp only [Fd, NN, zero_mul, Real.exp_zero, add_zero, mul_one, one_mul]
  · refine Filter.Eventually.of_forall (fun x hx l hl => ?_)
    rw [hIoc] at hx
    have hxI : x ∈ Icc 0 (π / 2) := Ioc_subset_Icc_self hx
    have hc := clamp_mem x
    have hl' : |l| ≤ 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hl; exact hl.le
    exact bound_aux (LL_pos hx.1 hx.2).le (hS x hxI) (hP x hxI) (hYm _ hc) (hDm _ hc) hl'
  · refine Filter.Eventually.of_forall (fun x _ l _ => ?_)
    exact hasDerivAt_aux (LL x) (ψ x) (Yc y x) (Dc y x) (deriv ψ x) l

end OMA.Dp84406

namespace OMA.Dp84406

open MeasureTheory Set Real Filter Topology

noncomputable def RR (y : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in x..(π / 2), LL t * NN y t
noncomputable def QQ (y : ℝ → ℝ) (t : ℝ) : ℝ := Yc y t * (Dc y t / NN y t)
noncomputable def HH (y : ℝ → ℝ) (t : ℝ) : ℝ := RR y t + LL t * QQ y t

lemma abs_div_sqrt_le (Y D : ℝ) : |D / Real.sqrt (Y ^ 2 + D ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_one_of_le₀ _ (Real.sqrt_nonneg _)
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg Y])

lemma abs_QQ_le (y : ℝ → ℝ) (t : ℝ) : |QQ y t| ≤ |Yc y t| := by
  unfold QQ NN
  rw [abs_mul]
  have := abs_div_sqrt_le (Yc y t) (Dc y t)
  have := abs_nonneg (Yc y t)
  nlinarith

lemma uIcc_sub {x : ℝ} (hx : x ∈ Ioo 0 π) : uIcc x (π / 2) ⊆ Ioo 0 π := by
  intro t ht
  rw [mem_uIcc] at ht
  have := Real.pi_pos
  rcases ht with h | h
  · exact ⟨by linarith [hx.1, h.1], by linarith [h.2]⟩
  · exact ⟨by linarith [h.1], by linarith [hx.2, h.2]⟩

section
variable {y : ℝ → ℝ} (hy : ContDiffOn ℝ 1 y (Icc 0 (π / 2)))
include hy

lemma continuousOn_f : ContinuousOn (fun t => LL t * NN y t) (Ioo 0 π) :=
  continuousOn_LL.mul (continuous_NN hy).continuousOn

lemma hasDerivAt_RR {x : ℝ} (hx : x ∈ Ioo 0 π) :
    HasDerivAt (RR y) (-(LL x * NN y x)) x := by
  have hf := continuousOn_f hy
  have hint : IntervalIntegrable (fun t => LL t * NN y t) volume x (π / 2) :=
    (hf.mono (uIcc_sub hx)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_left hint
    (hf.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hf.continuousAt (Ioo_mem_nhds hx.1 hx.2))

lemma continuousAt_QQ (x : ℝ) : ContinuousAt (QQ y) x := by
  have hY := continuous_Yc hy
  have hD := continuous_Dc hy
  have hN := continuous_NN hy
  by_cases h : NN y x = 0
  · have hY0 : Yc y x = 0 := by
      have : Yc y x ^ 2 + Dc y x ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp h
      nlinarith [sq_nonneg (Yc y x), sq_nonneg (Dc y x)]
    have hQ0 : QQ y x = 0 := by simp [QQ, hY0]
    rw [ContinuousAt, hQ0]
    have ht : Tendsto (Yc y) (𝓝 x) (𝓝 0) := by
      have := hY.tendsto x; rwa [hY0] at this
    exact squeeze_zero_norm (a := fun t => |Yc y t|) (fun t => by rw [Real.norm_eq_abs]; exact abs_QQ_le y t) (by
      have := ht.abs; simpa using this)
  · unfold QQ
    exact hY.continuousAt.mul (hD.continuousAt.div hN.continuousAt h)

lemma continuousAt_HH {x : ℝ} (hx : x ∈ Ioo 0 π) : ContinuousAt (HH y) x :=
  (hasDerivAt_RR hy hx).continuousAt.add
    ((hasDerivAt_LL hx.1 hx.2).continuousAt.mul (continuousAt_QQ hy x))

theorem HH_zero (h0 : y 0 = 1) (h1 : y (π / 2) = 0)
    (hmin : IsMinOn OMA.S_mo_84406.functional OMA.S_mo_84406.admissible y) :
    ∀ x ∈ Ioo 0 (π / 2), HH y x = 0 := by
  intro x0 hx0
  by_contra hne
  have hpi := Real.pi_pos
  set δ := x0 / 2 with hδ
  have hδ0 : 0 < δ := by linarith [hx0.1]
  have hδ1 : δ < π / 2 := by linarith [hx0.2]
  have hδx : δ < x0 := by linarith [hx0.1]
  set cl : ℝ → ℝ := fun t => max δ (min t (π / 2)) with hcl
  have hclc : Continuous cl := by rw [hcl]; fun_prop
  have hclm : ∀ t, cl t ∈ Icc δ (π / 2) := fun t =>
    ⟨le_max_left _ _, max_le hδ1.le (min_le_right _ _)⟩
  have hcl_eq : ∀ t ∈ Icc δ (π / 2), cl t = t := by
    intro t ht; simp only [hcl]; rw [min_eq_left ht.2, max_eq_right ht.1]
  have hIccsub : Icc δ (π / 2) ⊆ Ioo 0 π := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hHc : ContinuousOn (HH y) (Icc δ (π / 2)) := fun t ht =>
    (continuousAt_HH hy (hIccsub ht)).continuousWithinAt
  set g : ℝ → ℝ := fun t => HH y (cl t) * max 0 (t - δ) with hg
  have hgc : Continuous g := by
    have : Continuous (fun t => HH y (cl t)) := hHc.comp_continuous hclc hclm
    rw [hg]; fun_prop
  have hg0 : ∀ t ≤ δ, g t = 0 := by
    intro t ht; simp only [hg]; rw [max_eq_left (by linarith)]; ring
  set ψ : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, g u with hψ
  have hψd : ∀ t, HasDerivAt ψ (g t) t := fun t =>
    (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hderψ : deriv ψ = g := funext fun t => (hψd t).deriv
  have hψC : ContDiff ℝ 1 ψ := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun t => (hψd t).differentiableAt, by rw [hderψ]; exact hgc⟩
  have hψ0 : ∀ t ∈ Icc 0 δ, ψ t = 0 := by
    intro t ht
    simp only [hψ]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro u hu
      rw [uIcc_of_le ht.1] at hu
      exact hg0 u (hu.2.trans ht.2)
  have hEL := weak_EL hy h0 h1 hmin hψC (hψ0 0 ⟨le_rfl, hδ0.le⟩)
  rw [hderψ] at hEL
  -- split the integral at δ
  set F : ℝ → ℝ := fun x => LL x * (ψ x * NN y x + g x * Yc y x * (Dc y x / NN y x)) with hF
  have hFeq : ∀ x, F x = ψ x * (LL x * NN y x) + g x * (LL x * QQ y x) := by
    intro x; simp only [hF, QQ]; ring
  have hF0 : IntervalIntegrable F volume 0 δ := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
    intro x hx
    rw [uIoc_of_le hδ0.le] at hx
    simp only [hF]
    rw [hψ0 x ⟨hx.1.le, hx.2⟩, hg0 x hx.2]; ring
  have hfc : ContinuousOn (fun t => LL t * NN y t) (Icc δ (π / 2)) :=
    (continuousOn_f hy).mono hIccsub
  have hQc : ContinuousOn (fun t => LL t * QQ y t) (Icc δ (π / 2)) := fun t ht =>
    ((hasDerivAt_LL (hIccsub ht).1 (hIccsub ht).2).continuousAt.mul
      (continuousAt_QQ hy t)).continuousWithinAt
  have hψc : Continuous ψ := hψC.continuous
  have hA : IntervalIntegrable (fun x => ψ x * (LL x * NN y x)) volume δ (π / 2) :=
    (hψc.continuousOn.mul hfc).intervalIntegrable_of_Icc hδ1.le
  have hB : IntervalIntegrable (fun x => g x * (LL x * QQ y x)) volume δ (π / 2) :=
    (hgc.continuousOn.mul hQc).intervalIntegrable_of_Icc hδ1.le
  have hF1 : IntervalIntegrable F volume δ (π / 2) := by
    have := hA.add hB
    refine this.congr ?_
    intro x _; simp only [hFeq]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hF0 hF1
  have hI0 : ∫ x in (0 : ℝ)..δ, F x = 0 := by
    rw [intervalIntegral.integral_congr_uIoo (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      rw [uIoo_of_le hδ0.le] at hx
      simp only [hF]
      rw [hψ0 x ⟨hx.1.le, hx.2.le⟩, hg0 x hx.2.le]; ring
  -- integration by parts on [δ, π/2]
  have hIBP : ∫ x in δ..(π / 2), ψ x * (LL x * NN y x) =
      ψ (π / 2) * (-RR y (π / 2)) - ψ δ * (-RR y δ) - ∫ x in δ..(π / 2), g x * (-RR y x) := by
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := ψ) (v := fun x => -RR y x)
      (u' := g) (v' := fun x => LL x * NN y x) ?_ ?_ ?_ ?_
    · intro x _; exact hψd x
    · intro x hx
      rw [uIcc_of_le hδ1.le] at hx
      have := (hasDerivAt_RR hy (hIccsub hx)).neg
      rw [neg_neg] at this
      exact this
    · exact hgc.intervalIntegrable _ _
    · exact hfc.intervalIntegrable_of_Icc hδ1.le
  have hR0 : RR y (π / 2) = 0 := by simp [RR]
  rw [hR0, hψ0 δ ⟨hδ0.le, le_rfl⟩] at hIBP
  have hmain : ∫ x in δ..(π / 2), g x * HH y x = 0 := by
    have e1 : ∫ x in (0 : ℝ)..(π / 2), F x = 0 := hEL
    rw [← hsplit, hI0, zero_add] at e1
    rw [intervalIntegral.integral_congr (g := fun x => ψ x * (LL x * NN y x) +
      g x * (LL x * QQ y x)) (fun x _ => hFeq x)] at e1
    rw [intervalIntegral.integral_add hA hB, hIBP] at e1
    have hC : IntervalIntegrable (fun x => g x * RR y x) volume δ (π / 2) := by
      have : ContinuousOn (RR y) (Icc δ (π / 2)) := fun t ht =>
        (hasDerivAt_RR hy (hIccsub ht)).continuousAt.continuousWithinAt
      exact (hgc.continuousOn.mul this).intervalIntegrable_of_Icc hδ1.le
    have : ∫ x in δ..(π / 2), g x * HH y x =
        (∫ x in δ..(π / 2), g x * RR y x) + ∫ x in δ..(π / 2), g x * (LL x * QQ y x) := by
      rw [← intervalIntegral.integral_add hC hB]
      apply intervalIntegral.integral_congr
      intro x _; simp only [HH]; ring
    rw [this]
    have h2 : ∫ x in δ..(π / 2), g x * (-RR y x) = -∫ x in δ..(π / 2), g x * RR y x := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro x _; ring
    rw [h2] at e1
    linarith
  -- the integrand is a nonnegative continuous function, positive at x0
  have hpos : 0 < ∫ x in δ..(π / 2), g x * HH y x := by
    apply intervalIntegral.integral_pos hδ1
    · exact hgc.continuousOn.mul hHc
    · intro x hx
      have hxI : x ∈ Icc δ (π / 2) := Ioc_subset_Icc_self hx
      simp only [hg, hcl_eq x hxI]
      have : 0 ≤ max 0 (x - δ) := le_max_left _ _
      nlinarith [sq_nonneg (HH y x)]
    · refine ⟨x0, ⟨hδx.le, hx0.2.le⟩, ?_⟩
      simp only [hg, hcl_eq x0 ⟨hδx.le, hx0.2.le⟩]
      rw [max_eq_right (by linarith)]
      have : 0 < HH y x0 ^ 2 := by positivity
      nlinarith
  linarith

end

end OMA.Dp84406

namespace OMA.Dp84406

open MeasureTheory Set Real Filter Topology

lemma s_eq {Y D N L R : ℝ} (hY : 0 < Y) (hN : 0 < N) (hL : 0 < L)
    (hR : R + L * (Y * (D / N)) = 0) : R / (L * Y) = -(D / N) := by
  field_simp
  field_simp at hR
  linarith

lemma sqrt_one_sub {Y D N : ℝ} (hY : 0 < Y) (hN : 0 < N) (hN2 : N ^ 2 = Y ^ 2 + D ^ 2) :
    Real.sqrt (1 - (-(D / N)) ^ 2) = Y / N := by
  have : 1 - (-(D / N)) ^ 2 = (Y / N) ^ 2 := by
    field_simp
    linarith
  rw [this, Real.sqrt_sq (by positivity)]

lemma alg {Y D N L R sn : ℝ} (hY : 0 < Y) (hN : 0 < N) (hL : 0 < L) (hsn : 0 < sn)
    (hN2 : N ^ 2 = Y ^ 2 + D ^ 2) (hR : R + L * (Y * (D / N)) = 0) :
    D / Y + L * sn * (1 / Real.sqrt (1 - (R / (L * Y)) ^ 2) *
      ((-(L * N) * (L * Y) - R * (-1 / sn * Y + L * D)) / (L * Y) ^ 2)) = -(L * sn) := by
  rw [s_eq hY hN hL hR, sqrt_one_sub hY hN hN2]
  have hR' : R = -(L * Y * D / N) := by
    have : L * (Y * (D / N)) = L * Y * D / N := by ring
    linarith
  rw [hR']
  field_simp
  linear_combination (-(L * sn)) * hN2

end OMA.Dp84406

namespace OMA.Dp84406

open MeasureTheory Set Real Filter Topology

theorem no_min {y : ℝ → ℝ} (hy : ContDiffOn ℝ 1 y (Icc 0 (π / 2))) (h0 : y 0 = 1)
    (h1 : y (π / 2) = 0)
    (hmin : IsMinOn OMA.S_mo_84406.functional OMA.S_mo_84406.admissible y) : False := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hH := HH_zero hy h0 h1 hmin
  have hyc := hy.continuousOn
  -- the first zero of y
  set S := Icc 0 (π / 2) ∩ y ⁻¹' {0} with hS
  have hSc : IsClosed S := hyc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hSne : S.Nonempty := ⟨π / 2, ⟨⟨by linarith, le_rfl⟩, by simp [h1]⟩⟩
  have hSb : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  set a0 := sInf S with ha0
  have ha0S : a0 ∈ S := hSc.csInf_mem hSne hSb
  have ha0I : a0 ∈ Icc 0 (π / 2) := ha0S.1
  have hya0 : y a0 = 0 := ha0S.2
  have ha0pos : 0 < a0 := by
    rcases ha0I.1.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hya0; rw [h0] at hya0; norm_num at hya0
  have hne0 : ∀ x ∈ Icc 0 (π / 2), x < a0 → y x ≠ 0 := by
    intro x hx hxa hyx
    have : a0 ≤ x := csInf_le hSb ⟨hx, hyx⟩
    linarith
  have hpos : ∀ x, 0 ≤ x → x < a0 → 0 < y x := by
    intro x hx0 hxa
    have hxI : x ∈ Icc 0 (π / 2) := ⟨hx0, by linarith [ha0I.2]⟩
    by_contra hneg
    push Not at hneg
    have hsub : Icc 0 x ⊆ Icc 0 (π / 2) := Icc_subset_Icc le_rfl hxI.2
    have hivt := intermediate_value_Icc' hx0 (hyc.mono hsub)
    have : (0 : ℝ) ∈ Icc (y x) (y 0) := ⟨hneg, by rw [h0]; norm_num⟩
    obtain ⟨c, hc, hyc0⟩ := hivt this
    exact hne0 c (hsub hc) (by linarith [hc.2]) hyc0
  -- facts on (0, a0)
  have hIoo : ∀ x ∈ Ioo 0 a0, x ∈ Ioo 0 (π / 2) := fun x hx =>
    ⟨hx.1, by linarith [hx.2, ha0I.2]⟩
  have hYeq : ∀ x ∈ Ioo 0 a0, Yc y x = y x := fun x hx => by
    simp [Yc, clamp_eq (Ioo_subset_Icc_self (hIoo x hx))]
  have hYpos : ∀ x ∈ Ioo 0 a0, 0 < Yc y x := fun x hx => by
    rw [hYeq x hx]; exact hpos x hx.1.le hx.2
  have hNpos : ∀ x ∈ Ioo 0 a0, 0 < NN y x := fun x hx => by
    have := hYpos x hx
    exact Real.sqrt_pos.2 (by positivity)
  have hN2 : ∀ x, NN y x ^ 2 = Yc y x ^ 2 + Dc y x ^ 2 := fun x =>
    Real.sq_sqrt (by positivity)
  -- bounds on [θ1, π/2]
  set θ1 := a0 / 2 with hθ1
  have hθ1pos : 0 < θ1 := by linarith
  have hθ1a : θ1 < a0 := by linarith
  have hsub1 : Icc θ1 (π / 2) ⊆ Ioo 0 π := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmc : ContinuousOn (fun t => LL t * Real.sin t) (Icc θ1 (π / 2)) :=
    (continuousOn_LL.mono hsub1).mul continuous_sin.continuousOn
  have hm'c : ContinuousOn (fun t => -1 / Real.sin t * Real.sin t + LL t * Real.cos t)
      (Icc θ1 (π / 2)) := by
    apply ContinuousOn.add
    · apply ContinuousOn.mul _ continuous_sin.continuousOn
      apply ContinuousOn.div continuousOn_const continuous_sin.continuousOn
      intro t ht
      exact (sin_pos_of_pos_of_lt_pi (hsub1 ht).1 (hsub1 ht).2).ne'
    · exact (continuousOn_LL.mono hsub1).mul continuous_cos.continuousOn
  obtain ⟨Bm, hBm⟩ := (isCompact_Icc).exists_bound_of_continuousOn hmc
  obtain ⟨Bd, hBd⟩ := (isCompact_Icc).exists_bound_of_continuousOn hm'c
  have hBm0 : 0 ≤ Bm := (norm_nonneg _).trans (hBm (π / 2) ⟨by linarith [ha0I.2], le_rfl⟩)
  have hBd0 : 0 ≤ Bd := (norm_nonneg _).trans (hBd (π / 2) ⟨by linarith [ha0I.2], le_rfl⟩)
  set C := Bd * 2 + Bm with hC
  set Φ : ℝ → ℝ := fun t => Real.log (Yc y t) +
    (LL t * Real.sin t) * Real.arcsin (RR y t / (LL t * Yc y t)) + C * t with hΦ
  -- derivative of Φ
  have hΦd : ∀ x ∈ Ioo θ1 a0, ∃ d, HasDerivAt Φ d x ∧ 0 ≤ d := by
    intro x hx
    have hx0 : x ∈ Ioo 0 a0 := ⟨by linarith [hx.1], hx.2⟩
    have hxp : x ∈ Ioo 0 (π / 2) := hIoo x hx0
    have hxπ : x ∈ Ioo 0 π := ⟨hxp.1, by linarith [hxp.2]⟩
    have hxI : x ∈ Icc θ1 (π / 2) := ⟨hx.1.le, hxp.2.le⟩
    have hY := hYpos x hx0
    have hN := hNpos x hx0
    have hL : 0 < LL x := LL_pos hxp.1 hxp.2.le
    have hsn : 0 < Real.sin x := sin_pos_of_pos_of_lt_pi hxπ.1 hxπ.2
    have hHx := hH x hxp
    simp only [HH, QQ] at hHx
    have hs := s_eq hY hN hL hHx
    have hDN : |Dc y x / NN y x| < 1 := by
      rw [abs_div, abs_of_pos hN, div_lt_one hN]
      unfold NN
      rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
      nlinarith
    have hs1 : RR y x / (LL x * Yc y x) ≠ -1 := by
      rw [hs]; intro h; have := abs_lt.mp hDN; linarith
    have hs2 : RR y x / (LL x * Yc y x) ≠ 1 := by
      rw [hs]; intro h; have := abs_lt.mp hDN; linarith
    have hYd : HasDerivAt (Yc y) (Dc y x) x := hasDerivAt_Yc hy hxp
    have hRd := hasDerivAt_RR hy hxπ
    have hLd := hasDerivAt_LL hxπ.1 hxπ.2
    have hsd := hRd.div (hLd.mul hYd) (mul_pos hL hY).ne'
    have hαd := (Real.hasDerivAt_arcsin hs1 hs2).comp x hsd
    have hmd := hLd.mul (hasDerivAt_sin x)
    have hlog := hYd.log hY.ne'
    have hall := (hlog.add (hmd.mul hαd)).add ((hasDerivAt_id x).const_mul C)
    refine ⟨_, hall, ?_⟩
    have key := alg hY hN hL hsn (hN2 x) hHx
    have hα : |Real.arcsin (RR y x / (LL x * Yc y x))| ≤ 2 := by
      rw [abs_le]
      constructor
      · linarith [Real.neg_pi_div_two_le_arcsin (RR y x / (LL x * Yc y x))]
      · linarith [Real.arcsin_le_pi_div_two (RR y x / (LL x * Yc y x))]
    have hm1 := hBm x hxI
    have hm2 := hBd x hxI
    rw [Real.norm_eq_abs] at hm1 hm2
    set α := Real.arcsin (RR y x / (LL x * Yc y x))
    set m' := -1 / Real.sin x * Real.sin x + LL x * Real.cos x
    have hprod : -(Bd * 2) ≤ m' * α := by
      have : |m' * α| ≤ Bd * 2 := by
        rw [abs_mul]; exact mul_le_mul hm2 hα (abs_nonneg _) hBd0
      linarith [neg_abs_le (m' * α)]
    have hm3 : LL x * Real.sin x ≤ Bm := (le_abs_self _).trans hm1
    have : Dc y x / Yc y x + (m' * α + LL x * Real.sin x *
        (1 / Real.sqrt (1 - (RR y x / (LL x * Yc y x)) ^ 2) *
          ((-(LL x * NN y x) * (LL x * Yc y x) -
            RR y x * (-1 / Real.sin x * Yc y x + LL x * Dc y x)) / (LL x * Yc y x) ^ 2))) +
        C * 1 = m' * α - LL x * Real.sin x + C := by
      linear_combination key
    simp only [Pi.mul_apply, Pi.div_apply, Function.comp_apply]
    rw [this]
    linarith
  -- monotonicity on (θ1, a0)
  have hmono : MonotoneOn Φ (Ioo θ1 a0) := by
    choose! d hd hd0 using hΦd
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Ioo θ1 a0)
    · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx ⊢
      exact (hd x hx).hasDerivWithinAt
    · intro x hx; rw [interior_Ioo] at hx; exact hd0 x hx
  set p := (θ1 + a0) / 2 with hp
  have hpI : p ∈ Ioo θ1 a0 := ⟨by linarith, by linarith⟩
  set K := Φ p - Bm * 2 - |C| * 2 with hK
  -- y is small near a0
  obtain ⟨δ, hδ, hδy⟩ := Metric.continuousWithinAt_iff.mp (hyc a0 ha0I) (Real.exp K)
    (Real.exp_pos K)
  set x := max p (a0 - δ / 2) with hx
  have hxp : p ≤ x := le_max_left _ _
  have hxa : x < a0 := max_lt hpI.2 (by linarith)
  have hxD : x ∈ Ioo θ1 a0 := ⟨by linarith [hpI.1], hxa⟩
  have hx0 : x ∈ Ioo 0 a0 := ⟨by linarith [hxD.1], hxa⟩
  have hxI : x ∈ Icc 0 (π / 2) := Ioo_subset_Icc_self (hIoo x hx0)
  have hdist : dist x a0 < δ := by
    rw [Real.dist_eq, abs_lt]; constructor
    · have : a0 - δ / 2 ≤ x := le_max_right _ _
      linarith
    · linarith
  have hsmall := hδy hxI hdist
  rw [Real.dist_eq, hya0, sub_zero] at hsmall
  have hyx := hpos x hx0.1.le hxa
  rw [abs_of_pos hyx] at hsmall
  have hlogx : Real.log (y x) < K := by
    rw [Real.log_lt_iff_lt_exp hyx]; exact hsmall
  have hΦle := hmono hpI hxD hxp
  -- bound the other terms of Φ x
  have hxI1 : x ∈ Icc θ1 (π / 2) := ⟨hxD.1.le, (hIoo x hx0).2.le⟩
  have hm1 := hBm x hxI1
  rw [Real.norm_eq_abs] at hm1
  have hα : |Real.arcsin (RR y x / (LL x * Yc y x))| ≤ 2 := by
    rw [abs_le]
    constructor
    · linarith [Real.neg_pi_div_two_le_arcsin (RR y x / (LL x * Yc y x))]
    · linarith [Real.arcsin_le_pi_div_two (RR y x / (LL x * Yc y x))]
  have hprod : LL x * Real.sin x * Real.arcsin (RR y x / (LL x * Yc y x)) ≤ Bm * 2 := by
    have : |LL x * Real.sin x * Real.arcsin (RR y x / (LL x * Yc y x))| ≤ Bm * 2 := by
      rw [abs_mul]; exact mul_le_mul hm1 hα (abs_nonneg _) hBm0
    exact (le_abs_self _).trans this
  have hCx : C * x ≤ |C| * 2 := by
    have : |C * x| ≤ |C| * 2 := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_of_pos (by linarith [hx0.1])]
      linarith [(hIoo x hx0).2]
    exact (le_abs_self _).trans this
  simp only [hΦ] at hΦle
  rw [← hYeq x hx0] at hlogx
  linarith

end OMA.Dp84406


theorem OMA.solution : type_of% @OMA.S_mo_84406.main := by
  rintro ⟨y, ⟨hy, h0⟩, h1, hmin⟩
  exact OMA.Dp84406.no_min hy h0 h1 hmin
