import OMAStatements.S_mo_352378
import Mathlib

/-!
# A monopole identity without geodesic rigidity

Source: https://mathoverflow.net/questions/352378
Credit: @Cameron-Lyons

In three dimensions the metric a(I + b x xᵀ), a = 1 + b |x|², has conductivity
a I − b x xᵀ. Its radial flux is Euclidean. Testing the harmonic equation
against a truncated Newtonian potential therefore equates the means at radii
1 and d. Send d to zero. Independently, any path to the positive endpoint
of a diameter must detour or cross a region of strictly increased length.
The opposite endpoint retains distance one.
-/

namespace OMA.S_mo_352378

open Filter Set Function MeasureTheory Metric
open scoped Topology BigOperators Real NNReal ENNReal ContDiff InnerProductSpace

noncomputable section

/-! ## Determinant, positive definiteness and radial flux -/

@[simp] lemma axis_norm : ‖axis‖ = 1 := by simp [axis]
@[simp] lemma sph_norm (w : S) : ‖(w:V)‖ = 1 := by simp

lemma gram_det (b : V → ℝ) (x : V) : (gram b x).det = (factor b x)^4 := by
  have he : factor b x = 1 + b x * (x 0^2 + x 1^2 + x 2^2) := by
    rw [factor,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  rw [show (factor b x)^4 = (factor b x)^3 * (1 + b x * (x 0^2 + x 1^2 + x 2^2)) by
    rw [← he,pow_succ]]
  simp [Matrix.det_fin_three,gram,metric,
    EuclideanSpace.inner_single_right,PiLp.single_apply]
  ring

lemma metric_conduct (b : V → ℝ) (x v w : V) :
    metric b x v (conduct b x w) = Real.sqrt (gram b x).det * ⟪v,w⟫_ℝ := by
  have e : Real.sqrt (gram b x).det = (factor b x)^2 := by
    rw [gram_det,show (4 : ℕ) = 2*2 by decide,pow_mul,Real.sqrt_sq (sq_nonneg _)]
  rw [e]
  simp only [metric,conduct,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm v x,factor]
  ring

lemma radial_conduct (b : V → ℝ) (x v : V) :
    ⟪x,conduct b x v⟫_ℝ = ⟪x,v⟫_ℝ := by
  simp only [conduct,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,factor]
  ring

lemma metric_ge {b : V → ℝ} (hb : ∀ x, 0 ≤ b x) (x v : V) :
    factor b x * ‖v‖^2 ≤ metric b x v v := by
  have hx := hb x
  have ha : 0 ≤ factor b x := by unfold factor; positivity
  rw [metric,real_inner_self_eq_norm_sq]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [mul_assoc,← sq]
  exact le_add_of_nonneg_right (by positivity)

lemma metric_pos {b : V → ℝ} (hb : ∀ x, 0 ≤ b x) (x v : V) (hv : v ≠ 0) :
    0 < metric b x v v := by
  have hx := hb x
  have hm := norm_pos_iff.mpr hv
  refine lt_of_lt_of_le ?_ (metric_ge hb x v)
  unfold factor
  positivity

/-! ## Truncated Newtonian potential as a Lipschitz test -/

def probe (d : ℝ) (x : V) : ℝ := 1 - (max d ‖x‖)⁻¹

lemma probe_lip {d : ℝ} (hd : 0 < d) : ∃ K : ℝ≥0, LipschitzWith K (probe d) := by
  refine ⟨⟨(d*d)⁻¹,by positivity⟩,lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_⟩
  have hx : 0 < max d ‖x‖ := lt_of_lt_of_le hd (le_max_left _ _)
  have hy : 0 < max d ‖y‖ := lt_of_lt_of_le hd (le_max_left _ _)
  have hl : |max d ‖y‖ - max d ‖x‖| ≤ dist x y := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul,dist_comm y x] using
      ((lipschitzWith_one_norm (E := V)).const_max d).dist_le_mul y x
  change dist (probe d x) (probe d y) ≤ (d*d)⁻¹ * dist x y
  simp only [probe,Real.dist_eq,sub_sub_sub_cancel_left,
    inv_sub_inv hy.ne' hx.ne',abs_div,abs_of_pos (mul_pos hy hx),abs_sub_comm (max d ‖x‖)]
  rw [div_eq_mul_inv,mul_comm (d*d)⁻¹]
  exact mul_le_mul hl (inv_anti₀ (by positivity)
    (mul_le_mul (le_max_left _ _) (le_max_left _ _) hd.le hy.le)) (by positivity) dist_nonneg

lemma probe_zero {d : ℝ} (hd : d ≤ 1) (w : S) : probe d w = 0 := by
  simp [probe,max_eq_right hd]

lemma probe_inside {d : ℝ} {x : V} (hx : ‖x‖ < d) (v : V) :
    fderiv ℝ (probe d) x v = 0 := by
  have he : probe d =ᶠ[𝓝 x] (fun _ => 1-d⁻¹) := by
    filter_upwards [(continuous_norm.tendsto x).eventually (gt_mem_nhds hx)] with y hy
    exact congrArg (fun r : ℝ => 1-r⁻¹) (max_eq_left (le_of_lt hy))
  rw [he.fderiv_eq]
  simp

lemma probe_outside {d : ℝ} {x : V} (hd : 0 < d) (hx : d < ‖x‖) (v : V) :
    fderiv ℝ (probe d) x v = ⟪x,v⟫_ℝ / ‖x‖^3 := by
  have hp := hd.trans hx
  have he : probe d =ᶠ[𝓝 x] (fun y => 1-‖y‖⁻¹) := by
    filter_upwards [(continuous_norm.tendsto x).eventually (lt_mem_nhds hx)] with y hy
    exact congrArg (fun r : ℝ => 1-r⁻¹) (max_eq_right (le_of_lt hy))
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hn
  have ht := ((hasDerivAt_inv hp.ne').comp_hasFDerivAt x hn).const_sub 1
  rw [he.fderiv_eq]
  simp only [comp_def] at ht
  rw [ht.fderiv]
  simp
  field_simp

/-! ## Cancellation of the polar Jacobian and integration on rays -/

def energy (b u : V → ℝ) (d : ℝ) (w : S) (r : ℝ) : ℝ :=
  let x := r • (w:V)
  r^2 * fderiv ℝ (probe d) x (conduct b x (gradient u x))

def along (u : V → ℝ) (w : S) (r : ℝ) := fderiv ℝ u (r • (w:V)) (w:V)

lemma ray_norm (w : S) {r : ℝ} (hr : 0 ≤ r) : ‖r • (w:V)‖ = r := by
  simp [norm_smul,abs_of_nonneg hr]

lemma energy_eq (b u : V → ℝ) {d : ℝ} (hd : 0 < d) (w : S) {r : ℝ} (hr : d < r) :
    energy b u d w r = along u w r := by
  have hp := hd.trans hr
  have hn := ray_norm w hp.le
  unfold energy along
  dsimp only
  rw [probe_outside hd (hr.trans_eq hn.symm),radial_conduct,hn,
    real_inner_smul_left,real_inner_comm (gradient u _),inner_gradient_left]
  field_simp

lemma energy_integral (b u : V → ℝ) {d : ℝ} (hd : 0 < d) (hd' : d < 1) (w : S) :
    (∫ r in (0:ℝ)..1, energy b u d w r) = ∫ r in d..1, along u w r := by
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le hd'.le,
    ← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  have ha : ∀ᵐ r : ℝ, r ≠ d := by simp [ae_iff]
  filter_upwards [ha] with r hr
  by_cases h : r ∈ Ioc d 1
  · rw [indicator_of_mem h,indicator_of_mem (show r ∈ Ioc (0:ℝ) 1 from
      ⟨hd.trans h.1,h.2⟩),energy_eq b u hd w h.1]
  rw [indicator_of_notMem h]
  by_cases h' : r ∈ Ioc (0:ℝ) 1
  · have ht : r < d := lt_of_le_of_ne (not_lt.mp fun k => h ⟨k,h'.2⟩) hr
    rw [indicator_of_mem h']
    unfold energy
    dsimp only
    rw [probe_inside ((ray_norm w h'.1.le).trans_lt ht),mul_zero]
  exact indicator_of_notMem h' _

lemma radial_ftc {u : V → ℝ} (hu : ∀ x : V, ‖x‖ ≤ 1 → ContDiffAt ℝ 1 u x)
    {d : ℝ} (hd : 0 < d) (hd' : d < 1) (w : S) :
    (∫ r in d..1, along u w r) = u w - u (d • (w:V)) := by
  have hc (r : ℝ) (hr : r ∈ uIcc d 1) : ContDiffAt ℝ 1 u (r • (w:V)) := by
    rw [uIcc_of_le hd'.le] at hr
    exact hu _ ((ray_norm w (hd.le.trans hr.1)).trans_le hr.2)
  have hder (r : ℝ) (hr : r ∈ uIcc d 1) :
      HasDerivAt (fun t => u (t • (w:V))) (along u w r) r := by
    have hh : HasDerivAt (fun t : ℝ => t • (w:V)) (w:V) r := by
      simpa using (hasDerivAt_id' r).smul_const (w:V)
    exact ((hc r hr).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r hh
  have hcont : ContinuousOn (along u w) (uIcc d 1) := by
    intro r hr
    exact (((hc r hr).continuousAt_fderiv one_ne_zero).comp (f := fun t : ℝ => t • (w:V))
      (by fun_prop)).clm_apply continuousAt_const |>.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable)]
  simp

/-! ## Boundary means and the limit at the origin -/

instance finite_area : IsFiniteMeasure area := by unfold area; infer_instance

lemma area_pos : 0 < area.real univ := by
  rw [area,Measure.toSphere_real_apply_univ]
  exact mul_pos (by simp [V]) (ENNReal.toReal_pos
    (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne)

lemma mean {b u : V → ℝ} (hu : harmonic b u) :
    (∫ w : S, u w ∂area) = area.real univ * u 0 := by
  let Y : ℝ → S → V := fun d w => (max 0 (min d 1)) • (w:V)
  let F : ℝ → S → ℝ := fun d w => u w - u (Y d w)
  have hw : Continuous (fun w : S => u w) := continuous_iff_continuousAt.mpr fun w =>
    (hu.1 w (sph_norm w).le).continuousAt.comp continuousAt_subtype_val
  have hc : Continuous (uncurry F) := by
    have hY : Continuous (uncurry Y) := by unfold Y uncurry; fun_prop
    refine (hw.comp continuous_snd).sub (continuous_iff_continuousAt.mpr fun p => ?_)
    have h : ‖uncurry Y p‖ ≤ 1 := by
      unfold uncurry Y
      rw [ray_norm _ (le_max_left _ _)]
      exact max_le zero_le_one (min_le_right _ _)
    exact (hu.1 _ h).continuousAt.comp hY.continuousAt
  have hi : Continuous (fun d => ∫ w : S, F d w ∂area) := by
    simpa only [setIntegral_univ] using
      continuous_parametric_integral_of_continuous (μ := area) hc isCompact_univ
  have he : (∫ w : S, F 0 w ∂area) = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq (hi.continuousAt.continuousWithinAt
      (s := Ioi (0:ℝ))) tendsto_const_nhds
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with d hd
    have h := hu.2 (probe d) (probe_lip hd.1) (probe_zero hd.2.le)
    change (∫ w : S, (∫ r in (0 : ℝ)..1, energy b u d w r) ∂area) = 0 at h
    simp_rw [energy_integral b u hd.1 hd.2,radial_ftc hu.1 hd.1 hd.2] at h
    simpa only [F,Y,min_eq_left hd.2.le,max_eq_right hd.1.le] using h
  simp only [F,Y,min_eq_left zero_le_one,max_self,zero_smul] at he
  rw [integral_sub (hw.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const _),integral_const,smul_eq_mul] at he
  exact sub_eq_zero.mp he

/-! ## A localized smooth change of metric -/

def center : V := (1/2:ℝ) • axis

lemma center_norm : ‖center‖ = 1/2 := by
  simp [center,norm_smul]

def hill : ContDiffBump center := ⟨1/8,1/4,by norm_num,by norm_num⟩

def bump (a : ℝ) (x : V) : ℝ := a * hill x

lemma bump_smooth (a : ℝ) : ContDiff ℝ ∞ (bump a) :=
  contDiff_const.mul hill.contDiff

lemma bump_range {a : ℝ} (ha : 0 < a) (x : V) :
    0 ≤ bump a x ∧ bump a x ≤ a :=
  ⟨mul_nonneg ha.le hill.nonneg,mul_le_of_le_one_right ha.le hill.le_one⟩

lemma bump_support (a : ℝ) (x : V) (hx : ‖x‖ ≤ 1/4 ∨ 3/4 ≤ ‖x‖) : bump a x = 0 := by
  have hd : 1/4 ≤ dist x center := by
    rcases hx with hx|hx
    · rw [dist_comm,dist_eq_norm_sub]
      exact le_trans (by linarith [center_norm]) (norm_sub_norm_le center x)
    · rw [dist_eq_norm_sub]
      exact le_trans (by linarith [center_norm]) (norm_sub_norm_le x center)
  rw [bump,hill.zero_of_le_dist hd,mul_zero]

lemma bump_left (a : ℝ) (t : ℝ) (ht : 0 ≤ t) : bump a (t • -axis) = 0 := by
  have he : t • -axis - center = (-(t+1/2)) • axis := by unfold center; module
  have hd : 1/4 ≤ dist (t • -axis) center := by
    rw [dist_eq_norm_sub,he,norm_smul,axis_norm,mul_one,Real.norm_eq_abs,abs_neg,
      abs_of_nonneg (by positivity)]
    linarith
  rw [bump,hill.zero_of_le_dist hd,mul_zero]

def rate (a : ℝ) := Real.sqrt (1+a/16)

lemma rate_gt {a : ℝ} (ha : 0 < a) : 1 < rate a := by
  unfold rate; exact Real.lt_sqrt_of_sq_lt (by linarith)

lemma slow_inside {a : ℝ} (ha : 0 < a) {x : V} (hx : dist x center ≤ 1/8) (v : V) :
    rate a * ‖v‖ ≤ Real.sqrt (metric (bump a) x v v) := by
  have hn : 1/4 ≤ ‖x‖ := by
    have ht := dist_triangle center x 0
    rw [dist_zero_right,dist_zero_right,dist_comm center x,center_norm] at ht
    linarith
  have hb : bump a x = a := by
    rw [bump,hill.one_of_mem_closedBall (mem_closedBall.mpr hx),mul_one]
  have hfac : 1 + a/16 ≤ factor (bump a) x := by
    rw [factor,hb]
    nlinarith [mul_le_mul_of_nonneg_left (show 1/16 ≤ ‖x‖^2 by nlinarith) ha.le]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,rate,Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_right hfac (sq_nonneg _)).trans
    (metric_ge (fun y => (bump_range ha y).1) x v)

/-! ## Comparison with Euclidean chord length -/

section

def speed (a : ℝ) (γ : ℝ → V) (t : ℝ) : ℝ :=
  Real.sqrt (metric (bump a) (γ t) (deriv γ t) (deriv γ t))

def segment (a : ℝ) (γ : ℝ → V) (s t : ℝ) := ∫ r in s..t, speed a γ r

variable {a : ℝ} {γ : ℝ → V}

lemma speed_cont (a : ℝ) (hc : ContDiff ℝ 1 γ) : Continuous (speed a γ) := by
  have hg := hc.continuous
  have hd := hc.continuous_deriv le_rfl
  have hb := (bump_smooth a).continuous
  unfold speed metric factor
  fun_prop

lemma join (a : ℝ) (hc : ContDiff ℝ 1 γ) (s t u : ℝ) :
    segment a γ s t + segment a γ t u = segment a γ s u :=
  intervalIntegral.integral_add_adjacent_intervals
    ((speed_cont a hc).intervalIntegrable _ _) ((speed_cont a hc).intervalIntegrable _ _)

lemma length_comparison (a : ℝ) (hc : ContDiff ℝ 1 γ) {s t k : ℝ} (hst : s ≤ t)
    (hk : 0 ≤ k) (hl : ∀ u ∈ Icc s t, k * ‖deriv γ u‖ ≤ speed a γ u) :
    k * dist (γ t) (γ s) ≤ segment a γ s t := by
  have hd := hc.continuous_deriv le_rfl
  have he : (∫ u in s..t, deriv γ u) = γ t - γ s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => (hc.differentiable one_ne_zero u).hasDerivAt) (hd.intervalIntegrable _ _)
  rw [dist_eq_norm_sub,← he]
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hst)
    hk).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hst
    ((continuous_const.mul hd.norm).intervalIntegrable _ _)
    ((speed_cont a hc).intervalIntegrable _ _) hl

lemma length_lower (ha : 0 < a) (hc : ContDiff ℝ 1 γ) {s t : ℝ} (hst : s ≤ t) :
    dist (γ t) (γ s) ≤ segment a γ s t := by
  rw [← one_mul (dist _ _)]
  apply length_comparison a hc hst zero_le_one
  intro u _
  rw [one_mul]
  apply Real.le_sqrt_of_sq_le
  have hb : ∀ x, 0 ≤ bump a x := fun x => (bump_range ha x).1
  have hf : 1 ≤ factor (bump a) (γ u) := le_add_of_nonneg_right
    (mul_nonneg (hb _) (sq_nonneg _))
  exact (le_mul_of_one_le_left (sq_nonneg _) hf).trans (metric_ge hb _ _)

lemma distance_lower {z : V} (ha : 0 < a) :
    ‖z‖ ≤ fromPole (bump a) z := by
  refine le_csInf ⟨_,(fun t : ℝ => t • z),by fun_prop,zero_smul _ _,one_smul _ _,rfl⟩ ?_
  rintro _ ⟨γ,hc,h₀,h₁,rfl⟩
  have h := length_lower ha hc zero_le_one
  rw [h₀,h₁,dist_zero_right] at h
  exact h

end

/-! ## The untouched radius and the detour estimate -/

lemma distance_left {a : ℝ} (ha : 0 < a) : fromPole (bump a) (-axis) = 1 := by
  refine le_antisymm ?_ (by simpa using distance_lower (z := -axis) ha)
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨γ,hc,h0,h1,rfl⟩
    exact dist_nonneg.trans (length_lower ha hc zero_le_one)
  refine ⟨fun t : ℝ => t • -axis,by fun_prop,zero_smul _ _,one_smul _ _,?_⟩
  change segment a _ 0 1 = 1
  unfold segment
  calc
    _ = ∫ _ in (0:ℝ)..1, (1:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have he : deriv (fun t : ℝ => t • -axis) t = -axis := by
        simpa using ((hasDerivAt_id' t).smul_const (-axis)).deriv
      simp only [speed,he,metric,factor,bump_left a t ht.1]
      simp
    _ = _ := by simp

lemma midpoint_time {γ : ℝ → V} (hc : Continuous γ) (h0 : γ 0 = 0) (h1 : γ 1 = axis) :
    ∃ t ∈ Icc (0:ℝ) 1, ‖γ t‖ = dist (γ t) axis := by
  let f := fun t => ‖γ t‖ - dist (γ t) axis
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
    (show (0:ℝ) ∈ Icc (f 0) (f 1) by simp [f,h0,h1])
  exact ⟨t,ht,sub_eq_zero.mp he⟩

lemma detour {x : V} (hx : ‖x‖ = dist x axis) (hd : 1/16 ≤ dist x center) :
    1 + 1/256 ≤ ‖x‖ + dist x axis := by
  have hp := parallelogram_law_with_norm ℝ (x-center) center
  rw [sub_add_cancel,show x-center-center = x-axis by unfold center; module,
    center_norm,← dist_eq_norm_sub,← dist_eq_norm_sub,← hx] at hp
  rw [← hx]
  nlinarith [norm_nonneg x]

/-! ## Any path avoiding the detour crosses a definite thickness -/

section

variable {γ : ℝ → V} {a t : ℝ}

lemma last_cross (hc : Continuous γ) (h0 : γ 0 = 0) (ht : 0 ≤ t)
    (hx : dist (γ t) center < 1/16) :
    ∃ s ∈ Icc 0 t, 1/16 ≤ dist (γ t) (γ s) ∧
      ∀ u ∈ Icc s t, dist (γ u) center ≤ 1/8 := by
  let f := fun r => dist (γ r) center
  have hf : Continuous f := hc.dist continuous_const
  let K := Icc 0 t ∩ {u | f u = 1/8}
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_eq hf continuous_const)
  have ht' : f t < 1/16 := hx
  have hN : K.Nonempty := by
    have hz : f 0 = 1/2 := by simp [f,h0,center_norm]
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht hf.continuousOn
      (show 1/8 ∈ Icc (f t) (f 0) from ⟨by linarith,by linarith⟩)
    exact ⟨s,hs,he⟩
  obtain ⟨s,⟨hs,he⟩,hm⟩ := hK.exists_isMaxOn hN continuous_id.continuousOn
  change f s = 1/8 at he
  refine ⟨s,hs,?_,?_⟩
  · have hi := dist_triangle (γ s) (γ t) center
    rw [dist_comm (γ s) (γ t)] at hi
    change dist (γ s) center = 1/8 at he
    linarith
  · intro u hu
    change f u ≤ 1/8
    by_contra! hn
    obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc' hu.2 hf.continuousOn
      (show 1/8 ∈ Icc (f t) (f u) from ⟨by linarith,hn.le⟩)
    have hvs : v ≤ s := hm (show v ∈ K from ⟨⟨hs.1.trans (hu.1.trans hv.1),hv.2⟩,hv'⟩)
    have hus := le_antisymm (hv.1.trans hvs) hu.1
    rw [hus,he] at hn
    exact lt_irrefl _ hn

lemma slow_cross (ha : 0 < a) (hc : ContDiff ℝ 1 γ) (h0 : γ 0 = 0) (ht : 0 ≤ t)
    (hx : dist (γ t) center < 1/16) :
    ‖γ t‖ + (rate a-1)/16 ≤ segment a γ 0 t := by
  obtain ⟨s,hs,hd,hall⟩ := last_cross hc.continuous h0 ht hx
  have hr := rate_gt ha
  have H := length_comparison a hc hs.2 (zero_le_one.trans hr.le)
    (fun r h => slow_inside ha (hall r h) (deriv γ r))
  have K := length_lower ha hc hs.1
  rw [h0,dist_zero_right] at K
  have T := dist_triangle (γ t) (γ s) 0
  rw [dist_zero_right,dist_zero_right] at T
  rw [← join a hc 0 s t]
  nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr hd)]

end

/-! ## Strict separation survives the infimum over paths -/

lemma distance_right {a : ℝ} (ha : 0 < a) : 1 < fromPole (bump a) axis := by
  let δ := min (1/256) ((rate a-1)/16)
  have hp : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr (rate_gt ha)) (by norm_num))
  apply lt_of_lt_of_le (show 1 < 1+δ by linarith)
  refine le_csInf ⟨_,(fun t : ℝ => t • axis),by fun_prop,zero_smul _ _,one_smul _ _,rfl⟩ ?_
  rintro _ ⟨γ,hc,h0,h1,rfl⟩
  obtain ⟨t,ht,he⟩ := midpoint_time hc.continuous h0 h1
  have hR := length_lower ha hc ht.2
  rw [h1,dist_comm] at hR
  change 1+δ ≤ segment a γ 0 1
  rw [← join a hc 0 t 1]
  rcases lt_or_ge (dist (γ t) center) (1/16) with hd|hd
  · have hL := slow_cross ha hc h0 ht.1 hd
    have hT := dist_triangle axis (γ t) 0
    rw [dist_comm axis (γ t),dist_zero_right,dist_zero_right,axis_norm] at hT
    linarith [show δ ≤ (rate a-1)/16 from min_le_right _ _]
  · have hL := length_lower ha hc ht.1
    rw [h0,dist_zero_right] at hL
    linarith [detour he hd,show δ ≤ 1/256 from min_le_left _ _]

end

end OMA.S_mo_352378

open OMA.S_mo_352378

theorem OMA.solution : type_of% @OMA.S_mo_352378.main := by
  intro ε hε
  exact ⟨bump ε,bump_smooth ε,bump_range hε,bump_support ε,
    metric_pos (fun x => (bump_range hε x).1),metric_conduct _,
    axis_norm,distance_left hε,distance_right hε,area_pos,fun _ hu => mean hu,
    fun _ hG y hy => mean (hG y hy)⟩
