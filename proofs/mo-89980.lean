import OMAStatements.S_mo_89980
import Mathlib

/-!
# A family of long smooth convex rods in four dimensions

Source: https://mathoverflow.net/questions/89980
Credit: @Cameron-Lyons

Use a fixed smooth convex cap function flat on the negative half-line.
Separate the caps by a cylindrical section. Relative to the constant
curvature of that section, the integrated squared error in the given
revolution coordinates is independent of its length. Dilation to unit
volume multiplies that error by the scale factor. Simultaneously every
slab of any prescribed width has arbitrarily small volume in the body.
-/

namespace OMA.S_mo_89980

open Filter Set Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff Real Pointwise

noncomputable section

/-! ## A convex cap flat to all orders -/

def primitive (x : ℝ) := ∫ t in (0:ℝ)..x, expNegInvGlue t

lemma primitive_deriv (x : ℝ) : HasDerivAt primitive (expNegInvGlue x) x := by
  have hc := (show ContDiff ℝ ∞ expNegInvGlue from expNegInvGlue.contDiff).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma primitive_smooth : ContDiff ℝ ∞ primitive := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (primitive_deriv x).differentiableAt,?_⟩
  rw [show deriv primitive = expNegInvGlue from funext fun x => (primitive_deriv x).deriv]
  exact expNegInvGlue.contDiff

lemma primitive_pos : 0 < primitive 1 :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((show ContDiff ℝ ∞ expNegInvGlue from expNegInvGlue.contDiff).continuous.intervalIntegrable _ _)
    (fun _ ht => expNegInvGlue.pos_of_pos ht.1) zero_lt_one

def cap (x : ℝ) := primitive x / primitive 1

lemma cap_smooth : ContDiff ℝ ∞ cap := primitive_smooth.div_const _

lemma cap_deriv (x : ℝ) : HasDerivAt cap (expNegInvGlue x / primitive 1) x :=
  (primitive_deriv x).div_const _

lemma cap_zero {x : ℝ} (hx : x ≤ 0) : cap x = 0 := by
  have he : primitive x = ∫ _ in (0:ℝ)..x, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge hx]
    exact fun _ ht => expNegInvGlue.zero_of_nonpos ht.2
  simp [cap,he]

lemma cap_one : cap 1 = 1 := div_self primitive_pos.ne'

lemma cap_deriv_mono : Monotone (deriv cap) := by
  intro x y hxy
  rw [(cap_deriv x).deriv,(cap_deriv y).deriv]
  exact div_le_div_of_nonneg_right (expNegInvGlue.monotone hxy) primitive_pos.le

lemma cap_convex : ConvexOn ℝ univ cap :=
  cap_deriv_mono.convexOn_univ_of_deriv (fun x => (cap_deriv x).differentiableAt)

lemma cap_mono : Monotone cap := monotone_of_deriv_nonneg
  (fun x => (cap_deriv x).differentiableAt) (fun x => by
    rw [(cap_deriv x).deriv]
    exact div_nonneg (expNegInvGlue.nonneg _) primitive_pos.le)

lemma cap_nonneg (x : ℝ) : 0 ≤ cap x := by
  rcases le_total x 0 with hx|hx
  · exact (cap_zero hx).ge
  · exact (cap_zero le_rfl).symm.trans_le (cap_mono hx)

lemma cap_strict : StrictMonoOn cap (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) cap_smooth.continuous.continuousOn
  rw [interior_Ici]
  intro x hx
  rw [(cap_deriv x).deriv]
  exact div_pos (expNegInvGlue.pos_of_pos hx) primitive_pos

lemma cap_lt {x : ℝ} (h : x < 1) : cap x < 1 := by
  rcases le_total x 0 with hx|hx
  · rw [cap_zero hx]; exact zero_lt_one
  · exact (cap_strict hx (mem_Ici.mpr zero_le_one) h).trans_eq cap_one

lemma cap_gt {x : ℝ} (h : 1 < x) : 1 < cap x :=
  cap_one.symm.trans_lt (cap_strict (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (zero_le_one.trans h.le)) h)

/-! ## Smooth defining functions with regular poles -/

section

variable {x L : ℝ}

def profile (L z : ℝ) := 1 - (cap (z-L) + cap (-z-L))

lemma profile_value (hL : 0 ≤ L) (z : ℝ) : profile L z = 1 - cap (|z|-L) := by
  unfold profile
  rcases le_total 0 z with hz|hz
  · rw [abs_of_nonneg hz,cap_zero (show -z-L ≤ 0 by linarith),add_zero]
  · rw [abs_of_nonpos hz,cap_zero (show z-L ≤ 0 by linarith),zero_add]

lemma profile_smooth (L : ℝ) : ContDiff ℝ ∞ (profile L) := by
  unfold profile
  have hc := cap_smooth
  fun_prop

lemma cap_deriv_zero (hx : x ≤ 0) : deriv cap x = 0 := by
  rw [(cap_deriv x).deriv,expNegInvGlue.zero_of_nonpos hx,zero_div]

lemma cap_second_zero (hx : x ≤ 0) : deriv (deriv cap) x = 0 := by
  have hmin : IsLocalMin (deriv cap) x := by
    apply Eventually.of_forall
    intro y
    rw [cap_deriv_zero hx,(cap_deriv y).deriv]
    exact div_nonneg (expNegInvGlue.nonneg _) primitive_pos.le
  exact hmin.deriv_eq_zero

lemma profile_first (L z : ℝ) :
    deriv (profile L) z = deriv cap (-z-L) - deriv cap (z-L) := by
  have h₁ := (cap_deriv (z-L)).comp z ((hasDerivAt_id' z).sub_const L)
  have h₂ := (cap_deriv (-z-L)).comp z ((hasDerivAt_id' z).neg.sub_const L)
  rw [show deriv (profile L) z = _ from ((h₁.add h₂).const_sub 1).deriv,
    (cap_deriv _).deriv,(cap_deriv _).deriv]
  ring

lemma profile_second (L z : ℝ) :
    deriv (deriv (profile L)) z = -deriv (deriv cap) (-z-L) - deriv (deriv cap) (z-L) := by
  have hc := (contDiff_infty_iff_deriv.mp
    (contDiff_infty_iff_deriv.mp cap_smooth).2).1
  have h₁ := (hc (z-L)).hasDerivAt.comp z ((hasDerivAt_id' z).sub_const L)
  have h₂ := (hc (-z-L)).hasDerivAt.comp z ((hasDerivAt_id' z).neg.sub_const L)
  rw [funext (profile_first L)]
  exact (h₂.sub h₁).deriv.trans (by ring)

lemma profile_ok (hL : 0 ≤ L) : smoothProfile (profile L) (L+1) := by
  refine ⟨by linarith,profile_smooth L,?_,?_,?_⟩
  · intro z
    rw [profile_value hL,sub_pos]
    constructor
    · intro h
      by_contra! hn
      exact h.not_ge (cap_one.symm.trans_le (cap_mono (by linarith : 1 ≤ |z|-L)))
    · exact fun h => cap_lt (by linarith)
  · intro z
    rw [profile_value hL,sub_eq_zero]
    constructor
    · intro h
      rcases lt_trichotomy (|z|-L) 1 with hl|he|hg
      · exact (cap_lt hl).ne h.symm |>.elim
      · linarith
      · exact (cap_gt hg).ne h |>.elim
    · intro h
      rw [show |z|-L = 1 by linarith,cap_one]
  · intro z hz
    have hp : 0 < deriv cap 1 := by
      rw [(cap_deriv _).deriv]; exact div_pos (expNegInvGlue.pos_of_pos zero_lt_one) primitive_pos
    rw [profile_first]
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h] at hz
      rw [cap_deriv_zero (by linarith : -z-L ≤ 0),show z-L=1 by linarith]
      linarith
    · rw [abs_of_nonpos h] at hz
      rw [cap_deriv_zero (by linarith : z-L ≤ 0),show -z-L=1 by linarith]
      linarith

end

/-! ## Compact convex bodies of revolution -/

section

variable {L : ℝ}

abbrev Cross := EuclideanSpace ℝ (Fin 3)

lemma transverse {p : Space} (hp : p ∈ solid (profile L)) : ‖p.2‖ ≤ 1 := by
  have h : ‖p.2‖^2 ≤ 1 - (cap (p.1-L) + cap (-p.1-L)) := hp
  nlinarith [cap_nonneg (p.1-L),cap_nonneg (-p.1-L)]

lemma solid_compact (hL : 0 ≤ L) : IsCompact (solid (profile L)) := by
  have hc : IsClosed (solid (profile L)) :=
    isClosed_le (by fun_prop : Continuous (fun z : Space => ‖z.2‖^2))
      ((profile_smooth L).continuous.comp continuous_fst)
  apply ((show IsCompact (Icc (-(L+1)) (L+1)) from isCompact_Icc).prod
    (isCompact_closedBall (0:Cross) 1)).of_isClosed_subset hc
  intro p hp
  refine ⟨abs_le.mp ?_,by simpa [mem_closedBall] using transverse hp⟩
  by_contra! hn
  change ‖p.2‖^2 ≤ profile L p.1 at hp
  rw [profile_value hL] at hp
  linarith [sq_nonneg ‖p.2‖,cap_gt (by linarith : 1 < |p.1|-L)]

lemma norm_sq_convex (x y : Cross) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b = 1) :
    ‖a • x + b • y‖^2 ≤ a * ‖x‖^2 + b * ‖y‖^2 := by
  have ht := norm_add_le (a • x) (b • y)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb] at ht
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  exact (convexOn_pow (𝕜:=ℝ) 2).2 (mem_Ici.mpr (norm_nonneg x))
    (mem_Ici.mpr (norm_nonneg y)) ha hb hs

lemma solid_convex (L : ℝ) : Convex ℝ (solid (profile L)) := by
  intro x hx y hy a b ha hb hab
  have hu (u v : ℝ) : cap (a*u+b*v-L) ≤ a*cap (u-L) + b*cap (v-L) := by
    rw [show a*u+b*v-L = a*(u-L)+b*(v-L) by linear_combination L * hab]
    exact cap_convex.2 (mem_univ _) (mem_univ _) ha hb hab
  change ‖a • x.2 + b • y.2‖^2 ≤ profile L (a*x.1+b*y.1)
  apply (norm_sq_convex _ _ ha hb hab).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans
  unfold profile
  rw [show -(a*x.1+b*y.1) = a*(-x.1)+b*(-y.1) by ring]
  linarith [hu x.1 y.1,hu (-x.1) (-y.1)]

lemma plateau (hL : 0 ≤ L) {z : ℝ} (hz : |z| ≤ L) : profile L z = 1 := by
  rw [profile_value hL,cap_zero (sub_nonpos.mpr hz),sub_zero]

lemma cylinder_subset (hL : 0 ≤ L) :
    Icc (-L) L ×ˢ closedBall (0:Cross) 1 ⊆ solid (profile L) := by
  intro p hp
  change ‖p.2‖^2 ≤ profile L p.1
  rw [plateau hL (abs_le.mpr hp.1)]
  exact pow_le_one₀ (norm_nonneg _) (by simpa [mem_closedBall] using hp.2)

end

/-! ## Volume under dilation and a bound uniform in the center -/

section

variable {L s R : ℝ}

def baseVol := volume.real (closedBall (0:Cross) 1)

lemma base_pos : 0 < baseVol := ENNReal.toReal_pos
  (measure_closedBall_pos volume _ zero_lt_one).ne' (measure_closedBall_lt_top.ne)

lemma ball_volume (hs : 0 ≤ s) :
    volume.real (closedBall (0:Cross) s) = s^3 * baseVol := by
  unfold baseVol
  rw [measureReal_def,measureReal_def,Measure.addHaar_closedBall _ _ hs,
    Measure.addHaar_closedBall _ _ zero_le_one,one_pow,ENNReal.ofReal_one,one_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp [Cross]

lemma prod_vol (S : Set ℝ) (T : Set Cross) :
    volume.real (S ×ˢ T) = volume.real S * volume.real T :=
  measureReal_prod_prod S T

lemma rod_vol (hL : 0 ≤ L) :
    2*L * baseVol ≤ volume.real (solid (profile L)) := by
  have hm := measureReal_mono (μ:=volume) (cylinder_subset hL)
    (solid_compact hL).measure_lt_top.ne
  rw [prod_vol,Real.volume_real_Icc,max_eq_left (by linarith : 0 ≤ L - -L),
    show L - -L = 2*L by ring] at hm
  exact hm

lemma dilate_vol (hs : 0 ≤ s) (D : Set Space) :
    volume.real (s • D) = s^4 * volume.real D := by
  let _ : (volume : Measure Space).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Cross)
  rw [measureReal_def,Measure.addHaar_smul_of_nonneg volume hs,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),measureReal_def]
  norm_num [Space,Module.finrank_prod]

lemma slab_bound (L : ℝ) (hs : 0 < s) (hR : 0 < R) (c : ℝ) :
    volume.real (s • solid (profile L) ∩ {p | |p.1 - c| ≤ R})
      ≤ 2*R * (s^3 * baseVol) := by
  have hh : s • solid (profile L) ∩ {p | |p.1 - c| ≤ R} ⊆
      Icc (c-R) (c+R) ×ˢ closedBall (0:Cross) s := by
    intro p hp
    obtain ⟨hx,hy⟩ := hp
    have he := abs_le.mp (show |p.1-c| ≤ R from hy)
    refine ⟨⟨by linarith [he.1],by linarith [he.2]⟩,?_⟩
    obtain ⟨q,hq,rfl⟩ := mem_smul_set.mp hx
    rw [mem_closedBall,dist_zero_right,Prod.smul_snd,norm_smul,Real.norm_of_nonneg hs.le]
    exact mul_le_of_le_one_right hs.le (transverse hq)
  have ht := measureReal_mono (μ:=volume) hh
    (isCompact_Icc.prod (isCompact_closedBall _ _)).measure_lt_top.ne
  rw [prod_vol,ball_volume hs.le,Real.volume_real_Icc,
    show c+R-(c-R)=2*R by ring,max_eq_left (by positivity : 0 ≤ 2*R)] at ht
  exact ht

end

/-! ## The surface mean minimizes the weighted squared error -/

section

variable {Q : ℝ → ℝ} {a z : ℝ}

lemma density_nonneg (Q : ℝ → ℝ) (z : ℝ) : 0 ≤ density Q z := by
  unfold density W
  positivity

lemma smoothProfile.w_pos (h : smoothProfile Q a) (hz : z ∈ Icc (-a) a) :
    0 < W Q z := by
  apply Real.sqrt_pos.mpr
  rcases (abs_le.mpr hz).lt_or_eq with hl|he
  · have hp := (h.2.2.1 z).mpr hl
    positivity
  · rw [(h.2.2.2.1 z).mpr he,mul_zero,zero_add]
    exact sq_pos_of_ne_zero (h.2.2.2.2 z he)

lemma smoothProfile.density_cont (h : smoothProfile Q a) : Continuous (density Q) := by
  have hq := h.2.1.continuous
  have hq' := (contDiff_infty_iff_deriv.mp h.2.1).2.continuous
  unfold density W
  fun_prop

lemma smoothProfile.curvature_cont (h : smoothProfile Q a) :
    ContinuousOn (curvature Q) (Icc (-a) a) := by
  have hq := h.2.1.continuous
  have hq' := (contDiff_infty_iff_deriv.mp h.2.1).2
  have hq₁ := hq'.continuous
  have hq₂ := (contDiff_infty_iff_deriv.mp hq').2.continuous
  have hw : Continuous (W Q) := by unfold W; fun_prop
  unfold curvature
  apply ContinuousOn.add
  · exact continuousOn_const.div hw.continuousOn (fun _ hz => (h.w_pos hz).ne')
  · exact ContinuousOn.div (by fun_prop) (hw.pow _).continuousOn
      (fun _ hz => pow_ne_zero _ (h.w_pos hz).ne')

lemma smoothProfile.area_pos (h : smoothProfile Q a) :
    0 < ∫ z in (-a)..a, density Q z := by
  have ha := h.1
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (h.density_cont.intervalIntegrable _ _)
  · intro z hz
    have hq := (h.2.2.1 z).mpr (abs_lt.mpr hz)
    have hw := h.w_pos (Ioo_subset_Icc_self hz)
    unfold density
    positivity
  · linarith

def error (Q : ℝ → ℝ) (z : ℝ) := (curvature Q z - 2)^2 * density Q z

lemma smoothProfile.error_cont (h : smoothProfile Q a) :
    ContinuousOn (error Q) (Icc (-a) a) :=
  ((h.curvature_cont.sub continuousOn_const).pow 2).mul h.density_cont.continuousOn

lemma compare_mean (h : smoothProfile Q a) :
    (∫ z in (-a)..a, (curvature Q z - mean Q a)^2 * density Q z)
      ≤ ∫ z in (-a)..a, error Q z := by
  let m := mean Q a
  let A := ∫ z in (-a)..a, density Q z
  have ha : 0 < A := h.area_pos
  have hb : m * A = ∫ z in (-a)..a, curvature Q z * density Q z :=
    div_mul_cancel₀ _ ha.ne'
  have he : -a ≤ a := by linarith [h.1]
  have h₁ : IntervalIntegrable (fun z => curvature Q z * density Q z) volume (-a) a :=
    (h.curvature_cont.mul h.density_cont.continuousOn).intervalIntegrable_of_Icc (μ:=volume) he
  have h₂ := h.density_cont.intervalIntegrable (-a) a (μ:=volume)
  have h₃ := (h.error_cont.intervalIntegrable_of_Icc (μ:=volume) he)
  have eq (z : ℝ) : (curvature Q z - mean Q a)^2 * density Q z =
      error Q z + (4-2*m) * (curvature Q z * density Q z) + (m^2-4) * density Q z := by
    unfold error m
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_add (h₃.add (h₁.const_mul _)) (h₂.const_mul _),
    intervalIntegral.integral_add h₃ (h₁.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,← hb]
  change _ + _ + (m^2-4) * A ≤ _
  nlinarith [mul_nonneg (sq_nonneg (m-2)) ha.le]

end

/-! ## Only the two ends contribute, independently of the length -/

section

variable {L z : ℝ}

lemma error_eq {P Q : ℝ → ℝ} {z w : ℝ}
    (h₁ : P z = Q w) (h₂ : (deriv P z)^2 = (deriv Q w)^2)
    (h₃ : deriv (deriv P) z = deriv (deriv Q) w) : error P z = error Q w := by
  simp only [error,curvature,density,W,h₁,h₂,h₃]

lemma error_even (L z : ℝ) : error (profile L) (-z) = error (profile L) z := by
  apply error_eq
  · simp [profile,add_comm]
  · simp only [profile_first,neg_neg]
    ring
  · simp only [profile_second,neg_neg]
    ring

lemma flat_error (hL : 0 ≤ L) (hz : |z| ≤ L) : error (profile L) z = 0 := by
  have h₁ : z-L ≤ 0 := by linarith [(abs_le.mp hz).2]
  have h₂ : -z-L ≤ 0 := by linarith [(abs_le.mp hz).1]
  have he : Real.sqrt 4 = 2 := by norm_num
  norm_num [error,curvature,W,plateau hL hz,profile_first,profile_second,
    cap_deriv_zero h₁,cap_deriv_zero h₂,cap_second_zero h₁,cap_second_zero h₂,he]

lemma right_error (hL : 0 ≤ L) (hz : L ≤ z) :
    error (profile L) z = error (profile 0) (z-L) := by
  have h₁ : -z-L ≤ 0 := by linarith
  have h₂ : -(z-L) ≤ 0 := by linarith
  apply error_eq
  · simp only [profile,sub_zero,cap_zero h₁,cap_zero h₂]
  · simp only [profile_first,sub_zero,cap_deriv_zero h₁,cap_deriv_zero h₂]
  · simp only [profile_second,sub_zero,cap_second_zero h₁,cap_second_zero h₂]

def endCost := ∫ t in (0:ℝ)..1, error (profile 0) t

lemma cost_identity (hL : 0 ≤ L) :
    ∫ t in (-(L+1))..(L+1), error (profile L) t = 2 * endCost := by
  let g := error (profile L)
  have hi {u v : ℝ} (h₁ : -(L+1) ≤ u) (h₂ : u ≤ v) (h₃ : v ≤ L+1) :
      IntervalIntegrable g volume u v :=
    (((profile_ok hL).error_cont.mono (Icc_subset_Icc h₁ h₃)).intervalIntegrable_of_Icc h₂)
  have h₁ : (∫ t in (0:ℝ)..L, g t) = 0 := by
    calc
      _ = ∫ _ in (0:ℝ)..L, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hL]
        exact fun x hx => flat_error hL ((abs_of_nonneg hx.1).trans_le hx.2)
      _ = 0 := by simp
  have h₂ : (∫ t in L..(L+1), g t) = endCost := by
    calc
      _ = ∫ t in L..(L+1), error (profile 0) (t-L) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by linarith : L ≤ L+1)]
        exact fun t ht => right_error hL ht.1
      _ = endCost := by
        rw [intervalIntegral.integral_comp_sub_right,sub_self,show L+1-L=1 by ring]
        rfl
  have h₃ : (∫ t in (0:ℝ)..(L+1), g t) = endCost := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi (by linarith) hL (by linarith)) (hi (by linarith) (by linarith) le_rfl),h₁,h₂,zero_add]
  have h₄ : (∫ t in (-(L+1))..0, g t) = endCost := by
    calc
      _ = ∫ t in (-(L+1))..0, g (-t) := intervalIntegral.integral_congr
        (fun t _ => (error_even L t).symm)
      _ = endCost := by rw [intervalIntegral.integral_comp_neg,neg_zero,neg_neg,h₃]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi (u:=-(L+1)) (v:=0) le_rfl (by linarith) (by linarith))
    (hi (by linarith) (by linarith) le_rfl),h₄,h₃,two_mul]

end

/-! ## Normalization and loss of concentration -/

lemma normalize {δ : ℝ} (hδ : 0 < δ) :
    ∃ L s : ℝ, 0 < L ∧ 0 < s ∧ s ≤ δ ∧ volume.real (s • solid (profile L)) = 1 := by
  let L := 1 / (2 * baseVol * δ^4)
  have hb := base_pos
  have hL : 0 < L := by unfold L; positivity
  let v := volume.real (solid (profile L))
  have hl : 2 * L * baseVol ≤ v := rod_vol hL.le
  have hv : 0 < v := lt_of_lt_of_le (by positivity) hl
  let s := Real.sqrt (Real.sqrt v⁻¹)
  have hs : 0 < s := by unfold s; positivity
  have hq : s^4 = v⁻¹ := by
    unfold s
    rw [show (4:ℕ)=2*2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (inv_nonneg.mpr hv.le)]
  have hs' : s ≤ δ := by
    apply (pow_le_pow_iff_left₀ hs.le hδ.le (n:=4) (by decide)).mp
    rw [hq,inv_eq_one_div,div_le_iff₀ hv]
    calc
      1 = δ^4 * (2*L*baseVol) := by unfold L; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  refine ⟨L,s,hL,hs,hs',?_⟩
  rw [dilate_vol hs.le,hq]
  exact inv_mul_cancel₀ hv.ne'

lemma small_scale {R ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ s : ℝ, 0 < s → s ≤ δ → s * (2*endCost) < ε ∧ 2*R*(s^3*baseVol) < ε := by
  have ht (f : ℝ → ℝ) (hf : Continuous f) (hz : f 0 = 0) :
      ∀ᶠ x in 𝓝[>] (0:ℝ), f x < ε :=
    (hf.continuousWithinAt (x:=0) (s:=Ioi 0)) (Iio_mem_nhds (hz.trans_lt hε))
  have ha := ht (fun s => s*(2*endCost)) (by fun_prop) (by simp)
  have hb := ht (fun s => 2*R*(s^3*baseVol)) (by fun_prop) (by simp)
  obtain ⟨b,hb',hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ha.and hb)
  obtain ⟨δ,hd,he⟩ := exists_between (show 0 < b from hb')
  exact ⟨δ,hd,fun _ hs hs' => hh ⟨hs,hs'.trans_lt he⟩⟩

lemma rod_simple {L : ℝ} (hL : 0 ≤ L) (s : ℝ) :
    SimplyConnectedSpace (s • solid (profile L) : Set Space) := by
  have h₀ : (0:Space) ∈ solid (profile L) := cylinder_subset hL
    ⟨⟨neg_nonpos.mpr hL,hL⟩,mem_closedBall_self zero_le_one⟩
  have hn : (s • solid (profile L)).Nonempty := ⟨_,mem_smul_set.mpr ⟨0,h₀,rfl⟩⟩
  have hc := ((solid_convex L).smul s).contractibleSpace hn
  exact SimplyConnectedSpace.ofContractible _

end

end OMA.S_mo_89980

open OMA.S_mo_89980

theorem OMA.solution : type_of% @OMA.S_mo_89980.main := by
  intro R ε hR hε
  obtain ⟨δ,hδ,hh⟩ := small_scale (R:=R) hε
  obtain ⟨L,s,hL,hs,hs',hvol⟩ := normalize hδ
  obtain ⟨he,hb⟩ := hh s hs hs'
  have hp := profile_ok hL.le
  refine ⟨profile L,L+1,s,hp,hs,(solid_compact hL.le).smul s,
    (solid_convex L).smul s,rod_simple hL.le s,hvol,?_,?_⟩
  · rw [← cost_identity hL.le] at he
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (compare_mean hp) hs.le) he
  · exact fun c => (slab_bound L hs hR c).trans_lt hb
