import OMAStatements.S_mo_371679

open Set Real Filter Function MeasureTheory
open scoped Topology ContDiff Manifold Interval

namespace OMA.S_mo_371679

section

/- The time window is supported in the central half. Any admissible curve
is then in the middle belt, where the angular radius is at least 1/16. -/
abbrev band : Set ℝ := Icc (1/4) (3/4)
abbrev middle : Set ℝ := Icc (1/8) (7/8)
abbrev whole : Set ℝ := Icc 0 1

theorem band_sub : band ⊆ whole := Icc_subset_Icc (by norm_num) (by norm_num)

theorem half_mem : (1/2:ℝ) ∈ band := ⟨by norm_num,by norm_num⟩

theorem window_off {t : ℝ} (h : t ∉ band) : window t = 0 := by
  apply window.zero_of_le_dist
  rw [Real.dist_eq]
  change 1/4 ≤ |t-1/2|
  contrapose! h
  rw [abs_lt] at h
  exact ⟨by linarith,by linarith⟩

theorem window_on {t : ℝ} (hl : 3/8 ≤ t) (hr : t ≤ 5/8) : window t = 1 := by
  apply window.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq]
  change |t-1/2| ≤ 1/8
  rw [abs_le]
  constructor <;> linarith

theorem belt_on {r : ℝ} (h : r ∈ middle) : belt r = 1 := by
  apply belt.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq]
  change |r-1/2| ≤ 3/8
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]

theorem R_cont : Continuous R := by unfold R; fun_prop

theorem R_nonneg {r : ℝ} (h : r ∈ whole) : 0 ≤ R r :=
  div_nonneg (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le h.1)
    (mul_le_of_le_one_right pi_pos.le h.2)) pi_pos.le

theorem R_pos {r : ℝ} (h : r ∈ Ioo (0:ℝ) 1) : 0 < R r :=
  div_pos (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h.1)
    (mul_lt_of_lt_one_right pi_pos h.2)) pi_pos

theorem R_middle {r : ℝ} (hr : r ∈ middle) : 1/16 ≤ R r := by
  have hlo {s : ℝ} (hs : 1/8 ≤ s) (ht : s ≤ 1/2) : 1/16 ≤ R s := by
    have hp := mul_le_sin (x := π*s) (by have := pi_pos; nlinarith)
      (by nlinarith [pi_pos])
    rw [← mul_assoc,div_mul_cancel₀ _ pi_pos.ne'] at hp
    exact (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
  obtain h|h := le_total r (1/2)
  · exact hlo hr.1 h
  · have he : R (1-r) = R r := by simp [R,mul_sub,sin_pi_sub]
    rw [← he]
    exact hlo (by linarith [hr.2]) (by linarith)

end

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {h : E → ℝ} {δ : ℝ} {q : Spatial E}

theorem lapse_le {t c : ℝ} (hc : 0 ≤ c)
    (hh : t ∈ band → h (dir q t) ≤ c) : lapse h q t ≤ 1+c := by
  unfold lapse
  by_cases ht : t ∈ band
  · have hw : 0 ≤ window t * belt (rad q t) := mul_nonneg window.nonneg belt.nonneg
    have hk : window t * belt (rad q t) ≤ 1 :=
      mul_le_one₀ window.le_one belt.nonneg belt.le_one
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hh ht) hw).trans
      (mul_le_of_le_one_left hc hk))
  · simpa [window_off ht] using hc

theorem Admissible.causal (hq : Admissible h δ q) : q ∈ Causal h := by
  obtain ⟨hd,ha,hb,hc,hs⟩ := hq
  refine ⟨le_rfl,ha,hb,hc,?_⟩
  intro s t h₀ hst h₁ b L hbn hL
  obtain ⟨hl,hbound⟩ := hs s t h₀ hst h₁ b L hbn hL
  refine ⟨hd.trans hl, hbound.trans ?_⟩
  exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hst))
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hd _) (sub_nonneg.mpr hst)) _

theorem chrono_sub (h : E → ℝ) : Chronological h ⊆ Causal h := by
  rintro q ⟨_,_,hq⟩
  exact hq.causal

theorem Admissible.rad_bound (hq : Admissible h δ q) {s t L : ℝ}
    (h₀ : 0 ≤ s) (hst : s ≤ t) (h₁ : t ≤ 1)
    (hu : ∀ u ∈ Icc s t, lapse h q u ≤ L) :
    rad q t - rad q s ≤ (L-δ)*(t-s) := by
  obtain ⟨hl,hb⟩ := hq.2.2.2.2 s t h₀ hst h₁ 0 L le_rfl
    (fun u h => ⟨R_nonneg (hq.2.2.2.1 _ ⟨h₀.trans h.1,h.2.trans h₁⟩).1,hu u h⟩)
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,add_zero] at hb
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hb
    (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hst)))

theorem rad_middle (hh : Small h) (hq : q ∈ Causal h) {t : ℝ} (ht : t ∈ band) :
    rad q t ∈ middle := by
  have hL (x : ℝ) : lapse h q x ≤ 1+(1/16) :=
    lapse_le (by norm_num) fun _ => (abs_le.mp (hh.2 _)).2
  have hs := band_sub ht
  have h₀ := Admissible.rad_bound hq le_rfl hs.1 hs.2 (fun x _ => hL x)
  have h₁ := Admissible.rad_bound hq hs.1 hs.2 le_rfl (fun x _ => hL x)
  change Admissible h 0 q at hq
  constructor <;> linarith [ht.1,ht.2,hq.2.1,hq.2.2.1]

end

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {h : E → ℝ} {δ : ℝ} {q : Spatial E}

theorem radius_pos (hh : Small h) (hq : q ∈ Causal h) {t : ℝ} (ht : t ∈ band) :
    0 < R (rad q t) := lt_of_lt_of_le (by norm_num) (R_middle (rad_middle hh hq ht))

theorem dir_unit (hh : Small h) (hq : q ∈ Causal h) {t : ℝ} (ht : t ∈ band) :
    ‖dir q t‖ = 1 := by
  have hp := radius_pos hh hq ht
  change Admissible h 0 q at hq
  rw [dir,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hp,
    (hq.2.2.2.1 _ (band_sub ht)).2, inv_mul_cancel₀ hp.ne']

theorem dir_continuous (hh : Small h) (hq : q ∈ Causal h) : ContinuousOn (dir q) band := by
  have hr : Continuous (rad q) := (q.continuous.comp continuous_projIcc).fst
  have hv : Continuous (row q) := (q.continuous.comp continuous_projIcc).snd
  exact ((R_cont.comp hr).continuousOn.inv₀
    (fun _ ht => (radius_pos hh hq ht).ne')).smul hv.continuousOn

theorem mid_continuous (hh : Small h) : ContinuousOn mid (Causal h) := by
  have he : Continuous (fun q : Spatial E => q (projIcc 0 1 zero_le_one (1/2))) :=
    continuous_eval_const _
  exact ((R_cont.comp he.fst).continuousOn.inv₀
    (fun _ hq => (radius_pos hh hq half_mem).ne')).smul he.snd.continuousOn

theorem lapse_on (hh : Small h) (hq : q ∈ Causal h) {t : ℝ} (ht : t ∈ band) :
    lapse h q t = 1 + window t * h (dir q t) := by
  rw [lapse,belt_on (rad_middle hh hq ht),mul_one]

def QuadraticControl (h : E → ℝ) :=
  ∀ v w : E, ‖v‖ = 1 → ‖w‖ = 1 → h w ≤ 0 → h v ≤ ‖v-w‖^2/4096

theorem max_deviation (hh : Small h) (hq : q ∈ Causal h) :
    ∃ t ∈ band, ∀ u ∈ band, ‖dir q u - mid q‖^2 ≤ ‖dir q t - mid q‖^2 := by
  have hd : ContinuousOn (fun t => ‖dir q t - mid q‖^2) band :=
    ((dir_continuous hh hq).sub continuousOn_const).norm.pow 2
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_,half_mem⟩ hd
  exact ⟨t,ht,fun _ h => hm h⟩

end

section

/- Assume the lapse is everywhere at most 1+e. Since the curve must
travel one radial unit, at most e of the radial budget on any subinterval
can be lost to angular motion. The cone test converts this into a
quadratic bound for every change of direction in the time window. -/
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {h : E → ℝ} {δ : ℝ} {q : Spatial E}

theorem outside_budget (hq : q ∈ Causal h) {s t e : ℝ} (h₀ : 0 ≤ s)
    (h₁ : t ≤ 1) (hst : s ≤ t) (hl : ∀ x : ℝ, lapse h q x ≤ 1+e) :
    (1+e)*(t-s) - (rad q t - rad q s) ≤ e := by
  have h₀' := Admissible.rad_bound hq le_rfl h₀ (hst.trans h₁) (fun x _ => hl x)
  have h₁' := Admissible.rad_bound hq (h₀.trans hst) h₁ le_rfl (fun x _ => hl x)
  change Admissible h 0 q at hq
  linarith [hq.2.1,hq.2.2.1]

theorem angle_budget (hh : Small h) (hq : q ∈ Causal h) {s t e : ℝ}
    (hs : s ∈ band) (ht : t ∈ band) (hst : s ≤ t)
    (he : 0 ≤ e) (hb : e ≤ 1) (hl : ∀ x : ℝ, lapse h q x ≤ 1+e) :
    ‖dir q t - dir q s‖^2 ≤ 1024*e := by
  have h₀ := (band_sub hs).1
  have h₁ := (band_sub ht).2
  have hout := outside_budget hq h₀ h₁ hst hl
  have hQ : Admissible h 0 q := hq
  have hc := (hQ.2.2.2.2 s t h₀ hst h₁ (1/16) (1+e) (by norm_num)
    (fun u hu => ⟨R_middle (rad_middle hh hq ⟨hs.1.trans hu.1,hu.2.trans ht.2⟩),hl u⟩)).2
  rw [sub_zero] at hc
  let d := (1+e)*(t-s)
  have hd : 0 ≤ d := mul_nonneg (by linarith) (sub_nonneg.mpr hst)
  have hd₂ : d ≤ 2 := (mul_le_of_le_one_right (by linarith : 0 ≤ 1+e)
    (show t-s ≤ 1 by linarith)).trans (by linarith)
  change d - (rad q t - rad q s) ≤ e at hout
  change _ ≤ d^2 at hc
  have hm : d*(d - (rad q t - rad q s)) ≤ 2*e :=
    (mul_le_mul_of_nonneg_left hout hd).trans (mul_le_mul_of_nonneg_right hd₂ he)
  linarith [sq_nonneg (d - (rad q t - rad q s))]

end

section

/- If h is nonpositive at the middle direction then its positive gain
anywhere in the window is at most M/4096, with M the greatest squared
angular displacement from that direction. The previous estimate forces
M ≤ M/4. Thus the direction is fixed during the window and the remaining
radial budget detects both strict and weak signs. -/
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {h : E → ℝ} {δ : ℝ} {q : Spatial E}

theorem rigidity (hh : Small h) (hc : QuadraticControl h)
    (hq : q ∈ Causal h) (hm : h (mid q) ≤ 0) :
    (∀ t ∈ band, dir q t = mid q) ∧ (∀ x : ℝ, lapse h q x ≤ 1) := by
  obtain ⟨t,ht,hmax⟩ := max_deviation hh hq
  let M := ‖dir q t - mid q‖^2
  have h₀ : 0 ≤ M/4096 := by unfold M; positivity
  have hn : ‖mid q‖ = 1 := dir_unit hh hq half_mem
  have h₁ : M/4096 ≤ 1 := by
    have hb : ‖dir q t - mid q‖ ≤ 2 := (norm_sub_le _ _).trans
      (by rw [dir_unit hh hq ht,hn]; norm_num)
    unfold M
    nlinarith [norm_nonneg (dir q t - mid q)]
  have hl (x : ℝ) : lapse h q x ≤ 1 + M/4096 :=
    lapse_le h₀ (fun hx => (hc _ _ (dir_unit hh hq hx) hn hm).trans
      (div_le_div_of_nonneg_right (hmax x hx) (by norm_num)))
  have h₂ : M ≤ 1024 * (M/4096) := by
    rcases le_total (1/2) t with h|h
    · exact angle_budget hh hq half_mem ht h h₀ h₁ hl
    · have ha := angle_budget hh hq ht half_mem h h₀ h₁ hl
      rw [norm_sub_rev] at ha
      exact ha
  have he : M ≤ 0 := by linarith
  refine ⟨?_,fun x => (hl x).trans (by linarith)⟩
  intro u hu
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [(hmax u hu).trans he]

theorem causal_sign (hh : Small h) (hc : QuadraticControl h) (hq : q ∈ Causal h) :
    0 ≤ h (mid q) := by
  by_contra! hm
  obtain ⟨hr,hl⟩ := rigidity hh hc hq hm.le
  have h₀ := outside_budget (s := 3/8) (t := 5/8) (e := 0) hq
    (by norm_num) (by norm_num) (by norm_num) (fun x => by simpa using hl x)
  have h₁ := Admissible.rad_bound (s := 3/8) (t := 5/8) (L := 1+h (mid q)) hq
    (by norm_num) (by norm_num) (by norm_num) (fun u hu => by
      have hu' : u ∈ band := ⟨by linarith [hu.1],by linarith [hu.2]⟩
      rw [lapse_on hh hq hu',hr u hu',window_on hu.1 hu.2,one_mul])
  linarith

theorem chrono_sign (hh : Small h) (hc : QuadraticControl h) (hq : q ∈ Chronological h) :
    0 < h (mid q) := by
  by_contra! hm
  have hl := (rigidity hh hc (chrono_sub h hq) hm).2
  obtain ⟨δ,hd,hq⟩ := hq
  have hs := hq.rad_bound le_rfl zero_le_one le_rfl (fun t _ => hl t)
  linarith [hq.2.1,hq.2.2.1]

end

section

/- Choose a smooth clock on each meridian. Subtract the time average of
the lapse gain from its instantaneous speed so that endpoints stay
fixed. This realizes the same strict or weak signs by actual sections. -/
noncomputable def pulse (t : ℝ) := ∫ x in (0:ℝ)..t, window x
noncomputable def step (a t : ℝ) := t + a * (pulse t - pulse 1 * t)
noncomputable def speed (a t : ℝ) := 1 + a * (window t - pulse 1)

theorem pulse_pos : 0 < pulse 1 := by
  refine intervalIntegral.integral_pos zero_lt_one window.continuous.continuousOn
    (fun _ _ => window.nonneg) ⟨1/2, band_sub half_mem,?_⟩
  rw [window_on (by norm_num) (by norm_num)]
  norm_num

theorem pulse_le : pulse 1 ≤ 1 := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1)
    zero_le_one (window.continuous.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) (fun _ _ => window.le_one)
  simpa [pulse] using h

theorem pulse_deriv (t : ℝ) : HasDerivAt pulse (window t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (window.continuous.intervalIntegrable 0 t) (window.continuous.stronglyMeasurableAtFilter _ _)
    window.continuous.continuousAt

theorem pulse_cont : Continuous pulse :=
  continuous_iff_continuousAt.mpr fun t => (pulse_deriv t).continuousAt

theorem step_deriv (a t : ℝ) : HasDerivAt (step a) (speed a t) t := by
  unfold step
  simpa [speed, Pi.add_def] using! (hasDerivAt_id' t).add
    (((pulse_deriv t).sub ((hasDerivAt_id' t).const_mul (pulse 1))).const_mul a)

theorem step_zero (a : ℝ) : step a 0 = 0 := by simp [step,pulse]
theorem step_one (a : ℝ) : step a 1 = 1 := by simp [step]

theorem speed_range {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/16)) (t : ℝ) :
    speed a t ∈ Icc (15/16) (17/16) := by
  unfold speed
  have hs : window t - pulse 1 ∈ Icc (-1:ℝ) 1 :=
    ⟨by linarith [window.nonneg (x := t), pulse_le],
     by linarith [window.le_one (x := t),pulse_pos]⟩
  constructor <;> nlinarith [ha.1,ha.2,hs.1,hs.2]

theorem step_mvt (a : ℝ) {s t : ℝ} (hst : s < t) :
    ∃ u ∈ Ioo s t, step a t - step a s = speed a u * (t-s) := by
  have hc : Continuous (step a) :=
    continuous_iff_continuousAt.mpr fun r => (step_deriv a r).continuousAt
  obtain ⟨u,hu,h⟩ := exists_hasDerivAt_eq_slope _ _ hst hc.continuousOn
    (fun x _ => step_deriv a x)
  exact ⟨u,hu,((eq_div_iff (sub_pos.mpr hst).ne').mp h).symm⟩

end

section

theorem step_inc {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/16)) : StrictMono (step a) := by
  intro s t hst
  obtain ⟨u,_,hu⟩ := step_mvt a hst
  apply sub_pos.mp
  rw [hu]
  exact mul_pos (lt_of_lt_of_le (by norm_num) (speed_range ha u).1) (sub_pos.mpr hst)

theorem step_range {a t : ℝ} (ha : a ∈ Icc (0:ℝ) (1/16)) (ht : t ∈ whole) :
    step a t ∈ whole :=
  ⟨(step_zero a).ge.trans ((step_inc ha).monotone ht.1),
    ((step_inc ha).monotone ht.2).trans (step_one a).le⟩

theorem step_interior {a t : ℝ} (ha : a ∈ Icc (0:ℝ) (1/16)) (ht : t ∈ Ioo (0:ℝ) 1) :
    step a t ∈ Ioo (0:ℝ) 1 :=
  ⟨(step_zero a).ge.trans_lt (step_inc ha ht.1),
    (step_inc ha ht.2).trans_le (step_one a).le⟩

theorem step_middle {a t : ℝ} (ha : a ∈ Icc (0:ℝ) (1/16)) (ht : t ∈ band) :
    step a t ∈ middle := by
  obtain ⟨u,_,hu⟩ := step_mvt a (show 0 < t by linarith [ht.1])
  obtain ⟨v,_,hv⟩ := step_mvt a (show t < 1 by linarith [ht.2])
  rw [step_zero,sub_zero,sub_zero] at hu
  rw [step_one] at hv
  constructor <;> nlinarith [ht.1,ht.2,(speed_range ha u).1,(speed_range ha v).1]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {h : E → ℝ} {δ : ℝ} {q : Spatial E}

noncomputable def meridian (h : E → ℝ) (z : E) : Spatial E where
  toFun t := (step (h z) t,R (step (h z) t) • z)
  continuous_toFun := by
    have hc : Continuous (step (h z)) :=
      continuous_iff_continuousAt.mpr fun t => (step_deriv _ t).continuousAt
    exact (hc.comp continuous_subtype_val).prodMk
      ((R_cont.comp (hc.comp continuous_subtype_val)).smul continuous_const)

theorem meridian_cont (hh : Small h) : Continuous (meridian h) := by
  have hs : Continuous (fun x : E × Clock => step (h x.1) x.2) := by
    have hc := hh.1.continuous
    have hp := pulse_cont
    unfold step
    fun_prop
  let q : C(E × Clock,ℝ × E) :=
    ⟨_,hs.prodMk ((R_cont.comp hs).smul continuous_fst)⟩
  exact q.curry.continuous

theorem meridian_rad (h : E → ℝ) (z : E) {t : ℝ} (ht : t ∈ whole) :
    rad (meridian h z) t = step (h z) t := by rw [rad,projIcc_of_mem _ ht]; rfl

theorem meridian_row (h : E → ℝ) (z : E) {t : ℝ} (ht : t ∈ whole) :
    row (meridian h z) t = R (step (h z) t) • z := by rw [row,projIcc_of_mem _ ht]; rfl

end

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {h : E → ℝ} {δ : ℝ} {q : Spatial E}

theorem meridian_dir (h : E → ℝ) (z : E) {t : ℝ} (ht : t ∈ whole)
    (hr : 0 < R (rad (meridian h z) t)) : dir (meridian h z) t = z := by
  rw [meridian_rad h z ht] at hr
  rw [dir,meridian_rad h z ht,meridian_row h z ht,inv_smul_smul₀ hr.ne']

theorem meridian_band {z : E} (ha : h z ∈ Icc (0:ℝ) (1/16))
    {t : ℝ} (ht : t ∈ band) : dir (meridian h z) t = z := by
  apply meridian_dir h z (band_sub ht)
  rw [meridian_rad h z (band_sub ht)]
  exact lt_of_lt_of_le (by norm_num) (R_middle (step_middle ha ht))

theorem meridian_lapse {z : E} (ha : h z ∈ Icc (0:ℝ) (1/16)) (t : ℝ) :
    lapse h (meridian h z) t = speed (h z) t + h z * pulse 1 := by
  unfold lapse speed
  by_cases ht : t ∈ band
  · rw [meridian_band ha ht,meridian_rad _ _ (band_sub ht),belt_on (step_middle ha ht)]
    ring
  · rw [window_off ht]
    ring

theorem meridian_admissible {z : E} (hz : ‖z‖ = 1)
    (ha : h z ∈ Icc (0:ℝ) (1/16)) : Admissible h (h z*pulse 1) (meridian h z) := by
  refine ⟨mul_nonneg ha.1 pulse_pos.le,?_,?_,?_,?_⟩
  · rw [meridian_rad _ _ (left_mem_Icc.mpr zero_le_one),step_zero]
  · rw [meridian_rad _ _ (right_mem_Icc.mpr zero_le_one),step_one]
  · intro t ht
    rw [meridian_rad _ _ ht,meridian_row _ _ ht,norm_smul,hz,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (R_nonneg (step_range ha ht))]
    exact ⟨step_range ha ht,rfl⟩
  intro s t h₀ hst h₁ b L hb hL
  have hs : s ∈ whole := ⟨h₀,hst.trans h₁⟩
  have ht : t ∈ whole := ⟨h₀.trans hst,h₁⟩
  have hₛ := hL s (left_mem_Icc.mpr hst)
  have hₜ := hL t (right_mem_Icc.mpr hst)
  have hδ (x : ℝ) (hx : x ∈ Icc s t) : speed (h z) x ≤ L - h z*pulse 1 := by
    rw [le_sub_iff_add_le,← meridian_lapse ha]
    exact (hL x hx).2
  have hmargin : h z*pulse 1 ≤ L := by
    linarith [(speed_range ha s).1,hδ s (left_mem_Icc.mpr hst)]
  have hzero : b^2 * ‖dir (meridian h z) t - dir (meridian h z) s‖^2 = 0 := by
    rcases hb.eq_or_lt with he|hp
    · rw [← he]; norm_num
    · rw [meridian_dir h z ht (hp.trans_le hₜ.1),meridian_dir h z hs (hp.trans_le hₛ.1)]
      simp
  refine ⟨hmargin,?_⟩
  rw [hzero,add_zero,meridian_rad _ _ hs,meridian_rad _ _ ht]
  rcases hst.eq_or_lt with he|hlt
  · simp [he]
  · apply pow_le_pow_left₀ (sub_nonneg.mpr ((step_inc ha).monotone hst))
    obtain ⟨u,hu,he⟩ := step_mvt (h z) hlt
    rw [he]
    exact mul_le_mul_of_nonneg_right (hδ _ (Ioo_subset_Icc_self hu)) (sub_nonneg.mpr hst)

end

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {h : E → ℝ} {δ : ℝ} {q : Spatial E}

def SignData (U K : Set E) (h : E → ℝ) :=
  ∀ z : E, ‖z‖ = 1 → (0 < h z ↔ z ∈ U) ∧ (0 ≤ h z ↔ z ∈ K)

theorem realization {U K : Set E} (hh : Small h) (hc : QuadraticControl h)
    (hs : SignData U K h) : Realizes U K h := by
  refine ⟨hh,chrono_sub h,mid_continuous hh,?_,?_,meridian h,meridian_cont hh,?_⟩
  · intro q hq
    have hn : ‖mid q‖ = 1 := dir_unit hh hq half_mem
    exact ⟨hn,(hs _ hn).2.mp (causal_sign hh hc hq)⟩
  · intro q hq
    have hn : ‖mid q‖ = 1 := dir_unit hh (chrono_sub _ hq) half_mem
    exact (hs _ hn).1.mp (chrono_sign hh hc hq)
  · intro z hz hk
    have ha : h z ∈ Icc (0:ℝ) (1/16) :=
      ⟨(hs z hz).2.mpr hk,(abs_le.mp (hh.2 z)).2⟩
    have hp := meridian_admissible hz ha
    exact ⟨hp.causal,meridian_band ha half_mem,
      fun hu => ⟨_,mul_pos ((hs z hz).1.mpr hu) pulse_pos,hp⟩⟩

theorem scaled_realization {U K : Set E} (hh : Small h) (hc : QuadraticControl h)
    (hs : SignData U K h) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) :
    Realizes U K (fun z => a * h z) := by
  apply realization
  · refine ⟨contDiff_const.mul hh.1,?_⟩
    intro z
    rw [abs_mul,abs_of_pos ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans (hh.2 _)
  · intro v w hv hw hm
    have hw' : h w ≤ 0 := nonpos_of_mul_nonpos_right hm ha.1
    exact (mul_le_mul_of_nonneg_left (hc v w hv hw hw') ha.1.le).trans
      (mul_le_of_le_one_left (by positivity) ha.2)
  · intro z hz
    simpa [mul_pos_iff_of_pos_left ha.1,mul_nonneg_iff_of_pos_left ha.1] using hs z hz

variable [FiniteDimensional ℝ E]

theorem smooth_support {U : Set E} (hU : IsOpen U) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (∀ z, f z ∈ Icc (0:ℝ) 1) ∧ support f = U := by
  obtain ⟨f,hf,hb,hs,_⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ,E) (n := ⊤) hU isClosed_empty (empty_subset _)
  exact ⟨f,contMDiff_iff_contDiff.mp hf,fun z => hb ⟨z,rfl⟩,hs⟩

end

section

/- Use squared smooth defining functions for U and the complement of K.
A small constant depending on the Lipschitz bound of the first function
on the sphere gives the quadratic control. -/
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {h : E → ℝ} {δ : ℝ} {q : Spatial E}

noncomputable def amplitude (p n : E → ℝ) (k : ℝ) (z : E) :=
  ((p z)^2 - (n z)^2) / (4096*(1+k^2))

theorem denom_pos (k : ℝ) : 0 < 4096*(1+k^2) := by positivity

theorem amplitude_small {p n : E → ℝ} (hp : ContDiff ℝ ∞ p) (hn : ContDiff ℝ ∞ n)
    (hpb : ∀ z, p z ∈ Icc (0:ℝ) 1) (hnb : ∀ z, n z ∈ Icc (0:ℝ) 1) (k : ℝ) :
    Small (amplitude p n k) := by
  refine ⟨((hp.pow 2).sub (hn.pow 2)).div_const _,?_⟩
  intro z
  rw [amplitude,abs_div,abs_of_pos (denom_pos k),div_le_iff₀ (denom_pos k),abs_le]
  constructor <;> nlinarith [(hpb z).1,(hpb z).2,(hnb z).1,(hnb z).2,sq_nonneg k,
    sq_nonneg (p z),sq_nonneg (n z)]

omit [InnerProductSpace ℝ E] in
theorem amplitude_sign {U K : Set E} {p n : E → ℝ} (hp : support p = U) (hn : support n = Kᶜ)
    (hUK : ∀ z ∈ U, ‖z‖ = 1 → z ∈ K) (k : ℝ) : SignData U K (amplitude p n k) := by
  intro z hz
  have h₁ : p z ≠ 0 ↔ z ∈ U := by rw [← hp,mem_support]
  have h₂ : n z ≠ 0 ↔ z ∉ K := by rw [← mem_compl_iff,← hn,mem_support]
  by_cases h : z ∈ U
  · have hk := hUK z h hz
    have hzero : n z = 0 := not_not.mp (fun he => h₂.mp he hk)
    have hpos : 0 < amplitude p n k z := by
      rw [amplitude,hzero]
      exact div_pos (by simpa using sq_pos_of_ne_zero (h₁.mpr h)) (denom_pos k)
    exact ⟨iff_of_true hpos h, iff_of_true hpos.le hk⟩
  · have hzero : p z = 0 := not_not.mp (h ∘ h₁.mp)
    by_cases hk : z ∈ K
    · have hn₀ : n z = 0 := not_not.mp (fun he => h₂.mp he hk)
      simp [amplitude,hzero,hn₀,h,hk]
    · have hneg : amplitude p n k z < 0 := by
        rw [amplitude,hzero]
        exact div_neg_of_neg_of_pos (by simpa using sq_pos_of_ne_zero (h₂.mpr hk))
          (denom_pos k)
      exact ⟨iff_of_false hneg.not_gt h,iff_of_false hneg.not_ge hk⟩

end

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {h : E → ℝ} {δ : ℝ} {q : Spatial E}

omit [InnerProductSpace ℝ E] in
theorem amplitude_control {U K : Set E} {p n : E → ℝ} {k : NNReal}
    (hp : support p = U) (hs : SignData U K (amplitude p n k))
    (hl : LipschitzOnWith k p (Metric.sphere 0 1)) :
    QuadraticControl (amplitude p n k) := by
  intro v w hv hw hneg
  have h₀ : p w = 0 := by
    apply not_not.mp
    intro h
    have hu : w ∈ U := hp ▸ (mem_support.mpr h)
    exact hneg.not_gt ((hs w hw).1.mpr hu)
  have h₁ := hl.dist_le_mul v (by simpa [Metric.mem_sphere] using hv)
    w (by simpa [Metric.mem_sphere] using hw)
  rw [h₀,dist_zero_right,Real.norm_eq_abs,dist_eq_norm] at h₁
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs, mul_pow] at h₂
  rw [amplitude,div_le_iff₀ (denom_pos _)]
  nlinarith [sq_nonneg (n v),sq_nonneg ‖v-w‖]

theorem realize_pair [FiniteDimensional ℝ E] (U K : Set E) (hU : IsOpen U) (hK : IsClosed K)
    (hUK : ∀ z ∈ U, ‖z‖ = 1 → z ∈ K) :
    ∃ f : E → ℝ, ∀ a ∈ Ioc (0:ℝ) 1, Realizes U K (fun z => a * f z) := by
  obtain ⟨p,hp,hpb,hps⟩ := smooth_support hU
  obtain ⟨n,hn,hnb,hns⟩ := smooth_support hK.isOpen_compl
  obtain ⟨k,hk⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_sphere (0:E) 1) (hp.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).locallyLipschitz.locallyLipschitzOn
  have hs := amplitude_sign hps hns hUK k
  exact ⟨amplitude p n k, fun _ ha => scaled_realization (amplitude_small hp hn hpb hnb k)
    (amplitude_control hps hs hk) hs ha⟩

end

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {h : E → ℝ} {δ : ℝ} {q : Spatial E}

theorem isolated {e : E} (he : ‖e‖ = 1)
    (hs : Realizes (Metric.ball e (1/2)) (Metric.closedBall e (1/2) ∪ {-e}) h) :
    MissesComponent h := by
  obtain ⟨_,_,hm,hk,hu,send,_,hsec⟩ := hs
  have h₀ : e ∈ Metric.ball e (1/2) := Metric.mem_ball_self (by norm_num)
  obtain ⟨_,_,hp⟩ := hsec _ he (.inl (Metric.ball_subset_closedBall h₀))
  obtain ⟨hq,hq',_⟩ := hsec (-e) (by simpa) (.inr rfl)
  refine ⟨⟨_,hp h₀⟩,send (-e),hq,?_⟩
  intro p hp hj
  have hd : dist (-e) e = 2 := by
    rw [dist_comm,dist_eq_norm,sub_neg_eq_add,← two_smul ℝ e,norm_smul,he]
    norm_num
  have hc := (hm.comp_continuous hj.somePath.continuous hj.somePath_mem).dist
    (continuous_const (y := e))
  have h₁ : dist (mid p) e < 1/2 := hu p hp
  obtain ⟨t,ht⟩ := intermediate_value_univ 1 0 hc (show 1 ∈ Icc _ _ from
    ⟨by simp only [comp_apply,Path.target]; linarith,
     by simp only [comp_apply,Path.source,hq',hd]; norm_num⟩)
  change dist (mid (hj.somePath t)) e = 1 at ht
  rcases (hk _ (hj.somePath_mem t)).2 with ht'|ht'
  · rw [Metric.mem_closedBall,ht] at ht'
    norm_num at ht'
  · change mid (hj.somePath t) = -e at ht'
    rw [ht',hd] at ht
    norm_num at ht

theorem misses (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] :
    ∃ f : E → ℝ, ∀ a ∈ Ioc (0:ℝ) 1,
      Small (fun z => a * f z) ∧ MissesComponent (fun z => a * f z) := by
  obtain ⟨e,he⟩ := (NormedSpace.sphere_nonempty (x := (0:E))).mpr zero_le_one
  rw [Metric.mem_sphere,dist_zero_right] at he
  obtain ⟨f,hf⟩ := realize_pair (Metric.ball e (1/2)) (Metric.closedBall e (1/2) ∪ {-e})
    Metric.isOpen_ball (Metric.isClosed_closedBall.union isClosed_singleton)
    (fun _ h _ => .inl (Metric.ball_subset_closedBall h))
  exact ⟨f, fun a ha => ⟨(hf a ha).1, isolated he (hf a ha)⟩⟩

end

section

/- The split maps on fundamental groups are induced by the actual
retractions. Cast loop endpoints along the left inverse identity. -/
theorem group_retract {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (i : C(A,B)) (r : C(B,A)) (he : LeftInverse r i) (z : A) :
    LeftInverse (FundamentalGroup.mapOfEq r (he z)) (FundamentalGroup.map i z) := by
  intro p
  rw [FundamentalGroup.mapOfEq_apply,FundamentalGroup.map_apply]
  change (((p.toPath.map i).map r).cast _ _) = p.toPath
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective p.toPath
  rw [← hγ]
  exact congrArg Path.Homotopic.Quotient.mk
    (show ((γ.map i.continuous).map r.continuous).cast (he z).symm (he z).symm = γ by
      ext t
      exact he (γ t))

theorem split_of_retract {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {i : X → Y} {r : Y → X}
    (hi : Continuous i) (hr : ContinuousOn r B) (hs : MapsTo i A B)
    (ht : MapsTo r B A) (he : ∀ x ∈ A, r (i x) = x) : SplitPiOne A B := by
  let j : C(A,B) := ⟨fun x => ⟨i x,hs x.2⟩,(hi.comp continuous_subtype_val).subtype_mk _⟩
  let k : C(B,A) := ⟨fun y => ⟨r y,ht y.2⟩,hr.domRestrict.subtype_mk _⟩
  have h : LeftInverse k j := fun x => Subtype.ext (he x x.2)
  intro x
  exact ⟨j x,_,_,group_retract j k h x⟩

end

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {h : E → ℝ} {δ : ℝ} {q : Spatial E}

theorem Realizes.groups {U K : Set E} (hs : Realizes U K h)
    (hUK : ∀ z ∈ U, ‖z‖ = 1 → z ∈ K) :
    SplitPiOne (Directions U) (Chronological h) ∧ SplitPiOne (Directions K) (Causal h) := by
  obtain ⟨_,hsub,hm,hk,hu,send,hsend,hs⟩ := hs
  constructor
  · apply split_of_retract hsend (hm.mono hsub)
    · intro z hz
      exact (hs z hz.2 (hUK z hz.1 hz.2)).2.2 hz.1
    · intro q hq
      exact ⟨hu q hq,(hk q (hsub hq)).1⟩
    · intro z hz
      exact (hs z hz.2 (hUK z hz.1 hz.2)).2.1
  · apply split_of_retract hsend hm
    · intro z hz
      exact (hs z hz.2 hz.1).1
    · intro q hq
      exact ⟨(hk q hq).2,(hk q hq).1⟩
    · intro z hz
      exact (hs z hz.2 hz.1).2.1

end

end OMA.S_mo_371679

open OMA.S_mo_371679

theorem OMA.solution : type_of% @OMA.S_mo_371679.main := by
  intro E _ _ _ _
  refine ⟨?_,misses E⟩
  intro U K hU hK hUK
  obtain ⟨f,hf⟩ := realize_pair U K hU hK hUK
  exact ⟨f,fun a ha => ⟨hf a ha,(hf a ha).groups hUK⟩⟩
