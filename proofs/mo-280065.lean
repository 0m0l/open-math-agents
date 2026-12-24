import OMAStatements.S_mo_280065
import Mathlib

/-!
# Inversion fails to preserve the Lehto condition

Source: https://mathoverflow.net/questions/280065
Credit: @Cameron-Lyons

The update asks for control of the inverse Lehto integral. There is a
local obstruction even with exponential moments of a power strictly
greater than one in the forward direction. Both distortions can have all
finite power moments on compact sets. The obstruction is therefore not
explained by the classical failure of a David map to have a David inverse
(for background see S. Zakeri, David maps and Hausdorff dimension,
Ann. Acad. Sci. Fenn. Math. 29 (2004), 121–138, p.123).

Use t = −log |z|. Inside the disk, the two maps change the logarithmic
radius by the mutually inverse functions
  s = P(t) = (1+pt)^(1/p) − 1,      t = Q(s) = ((1+s)^p−1)/p.
Both fix every ray. The radial to tangential stretch ratio of f is P'(t)
and that of g is Q'(s). At a nonzero point, putting d = P'(t), the
Beltrami coefficient is ((d−1)/(d+1)) z/conj z. The inverse coefficient
has the opposite sign at the corresponding point. The real derivative
and local integrability are checked below, including the seam at |z|=1.

Consequently Kf = (1+pt)^((p−1)/p) and Kg = (1+s)^(p−1). The ordinary
one-dimensional power integral gives the whole classification at zero.
At every other center both distortions are locally bounded. Take any p>2
for a counterexample, with p arbitrarily close to 2 giving forward
exponential powers arbitrarily close to 2. The last comparison lemma
explains the sharp square threshold for the inverse radial integral.
-/

namespace OMA.S_mo_280065

open Filter Set Function MeasureTheory Metric
open scoped Topology BigOperators Real ComplexConjugate

noncomputable section

/-! ## Powers of logarithmic radius -/

section

def logPow (c q t : ℝ) := (1+c*max 0 t) ^ q
def radialK (c q : ℝ) (z : ℂ) := logPow c q (tlog z)

variable {p c q t : ℝ} {z : ℂ}

lemma tlog_cont (hz : z ≠ 0) : ContinuousAt tlog z :=
  (continuousAt_id.norm.log (norm_ne_zero_iff.mpr hz)).neg

lemma tlog_at_zero : Tendsto tlog (𝓝[≠] 0) atTop :=
  tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)

lemma logPow_pos (hc : 0 < c) (q t : ℝ) : 0 < logPow c q t := by
  unfold logPow
  positivity

lemma logPow_one (hc : 0 < c) (hq : 0 < q) (t : ℝ) : 1 ≤ logPow c q t :=
  Real.one_le_rpow (le_add_of_nonneg_right (mul_nonneg hc.le (le_max_left _ _))) hq.le

lemma logPow_cont (hc : 0 < c) (q : ℝ) : Continuous (logPow c q) := by
  unfold logPow
  exact Continuous.rpow_const (by fun_prop) (by intro t; left; positivity)

lemma logPow_meas (hc : 0 < c) (q : ℝ) : Measurable (radialK c q) :=
  (logPow_cont hc q).measurable.comp ((measurable_norm.log).neg)

lemma logPow_limit (hc : 0 < c) (hq : 0 < q) : Tendsto (logPow c q) atTop atTop := by
  have ht : Tendsto (fun t : ℝ => max 0 t) atTop atTop :=
    tendsto_atTop_mono (fun t => le_max_right 0 t) tendsto_id
  exact (tendsto_rpow_atTop hq).comp (tendsto_atTop_mono
    (fun t => le_add_of_nonneg_left zero_le_one) (ht.const_mul_atTop hc))

lemma radial_limit (hc : 0 < c) (hq : 0 < q) :
    Tendsto (radialK c q) (𝓝[≠] 0) atTop :=
  (logPow_limit hc hq).comp tlog_at_zero

lemma Kf_eq (p : ℝ) : Kf p = radialK p ((p-1)/p) := rfl

lemma Kg_eq (p : ℝ) : Kg p = radialK 1 (p-1) := by
  funext z
  simp only [Kg,radialK,logPow,one_mul]

lemma tq (hp : 1 < p) : 0 < (p-1)/p := div_pos (sub_pos.mpr hp) (by linarith)

end

/-! ## A locally integrable majorant in the plane -/

section

variable {c q : ℝ} {z : ℂ}

lemma ae_nz : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by
  rw [ae_iff]
  simp

lemma locInv : LocallyIntegrable (fun z : ℂ => ‖z‖⁻¹) volume := by
  refine locallyIntegrable_of_norm_le_rpow (α := 1) (C := 1) ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · filter_upwards with z
    simp [Real.rpow_neg (norm_nonneg z)]
  · exact (measurable_norm.inv).aestronglyMeasurable

lemma exp_tlog (hz : z ≠ 0) : Real.exp (tlog z) = ‖z‖⁻¹ := by
  rw [tlog,Real.exp_neg,Real.exp_log (norm_pos_iff.mpr hz)]

lemma exp_floor_le (hz : z ≠ 0) :
    Real.exp (max 0 (tlog z)) ≤ 1 + ‖z‖⁻¹ := by
  rcases le_total (tlog z) 0 with ht|ht
  · rw [max_eq_left ht,Real.exp_zero]
    exact le_add_of_nonneg_right (by positivity)
  · rw [max_eq_right ht,exp_tlog hz]
    exact le_add_of_nonneg_left zero_le_one

lemma locFloor : LocallyIntegrable (fun z : ℂ => Real.exp (max 0 (tlog z))) volume := by
  apply (locallyIntegrable_const (c := (1:ℝ)) |>.add locInv).mono
  · exact (measurable_const.max (measurable_norm.log.neg)).exp.aestronglyMeasurable
  · filter_upwards [ae_nz] with z hz
    simpa only [Pi.add_apply,Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1+‖z‖⁻¹)] using exp_floor_le hz

end

/-! ## Stretched exponential moments -/

section

variable {c q : ℝ}

lemma rpow_exp_bd (hq : 0 < q) :
    ∃ A > 0, ∀ x : ℝ, 0 ≤ x → x ^ q ≤ A + Real.exp x := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((isLittleO_rpow_exp_atTop q).bound zero_lt_one)
  let D := max T 1
  have hd : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨D^q,Real.rpow_pos_of_pos hd _,fun x hx => ?_⟩
  rcases le_total x D with hl|hl
  · exact (Real.rpow_le_rpow hx hl hq.le).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · have hv := hT x ((le_max_left _ 1).trans hl)
    rw [one_mul,Real.norm_of_nonneg (Real.exp_pos x).le,
      Real.norm_of_nonneg (Real.rpow_nonneg hx q)] at hv
    exact hv.trans (le_add_of_nonneg_left (Real.rpow_pos_of_pos hd _).le)

lemma locK (hc : 0 < c) (hq : 0 < q) : LocallyIntegrable (radialK c q) volume := by
  obtain ⟨A,hA,ha⟩ := rpow_exp_bd hq
  have hl := locFloor.smul (Real.exp c⁻¹)
  have hr := ((locallyIntegrable_const A).add hl).smul (c ^ q)
  refine hr.mono (logPow_meas hc q).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,radialK,Real.norm_of_nonneg (logPow_pos hc q _).le]
  apply le_trans _ (le_abs_self _)
  unfold logPow
  have he : 1+c*max 0 (tlog z) = c*(c⁻¹+max 0 (tlog z)) := by rw [mul_add,mul_inv_cancel₀ hc.ne']
  rw [he,Real.mul_rpow hc.le (by positivity),← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (ha _ (by positivity)) (by positivity)

lemma locMoment (hc : 0 < c) (hq : 0 < q) : expMoment (radialK c q) q⁻¹ := by
  refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
  have he (z : ℂ) : Real.exp (c⁻¹ * (radialK c q z) ^ q⁻¹) =
      Real.exp c⁻¹ * Real.exp (max 0 (tlog z)) := by
    rw [radialK,logPow,Real.rpow_rpow_inv (by positivity) hq.ne',mul_add,mul_one,
      inv_mul_cancel_left₀ hc.ne',Real.exp_add]
  simp_rw [he]
  exact locFloor.smul (Real.exp c⁻¹)

end

/-! ## Circular averages at and away from the center -/

section

variable {c q : ℝ} {z : ℂ}

def rim (z : ℂ) (t θ : ℝ) := z + (Real.exp (-t) : ℂ) * Complex.exp (θ * Complex.I)

lemma rim_norm (t θ : ℝ) : dist (rim z t θ) z = Real.exp (-t) := by
  simp [rim,dist_eq_norm,Complex.norm_exp]

lemma rim_zero (t θ : ℝ) : tlog (rim 0 t θ) = t := by
  have hr := rim_norm (z := 0) t θ
  rw [dist_zero_right] at hr
  rw [tlog,hr,Real.log_exp,neg_neg]

lemma angular_zero (c q : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    angular (radialK c q) 0 t = 2*π*(1+c*t)^q := by
  change (∫ θ in Icc 0 (2*π), radialK c q (rim 0 t θ)) = _
  simp only [radialK,logPow, rim_zero,max_eq_right ht]
  rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left (by positivity),smul_eq_mul]

lemma angular_near (hc : 0 < c) (hq : 0 < q) (hz : z ≠ 0) :
    ∃ B > 0, ∀ᶠ t in atTop, 0 < angular (radialK c q) z t ∧ angular (radialK c q) z t ≤ B := by
  have hcont (w : ℂ) (hw : w ≠ 0) : ContinuousAt (radialK c q) w :=
    (logPow_cont hc q).continuousAt.comp (tlog_cont hw)
  let D := radialK c q z + 1
  have hd : 0 < D := add_pos (logPow_pos hc q _) zero_lt_one
  have hv : ∀ᶠ w in 𝓝 z, w ≠ 0 ∧ radialK c q w < D :=
    (eventually_ne_nhds hz).and ((hcont z hz).eventually (gt_mem_nhds (lt_add_one _)))
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff_ball.mp hv
  refine ⟨2*π*D, by positivity, ?_⟩
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hδ)] with t ht
  have hθ (θ : ℝ) : rim z t θ ≠ 0 ∧ radialK c q (rim z t θ) < D := by
    apply hball
    rw [mem_ball,rim_norm]
    exact ht
  have hi : IntegrableOn (fun θ => radialK c q (rim z t θ)) (Icc (0:ℝ) (2*π)) volume := by
    apply Continuous.integrableOn_Icc
    rw [continuous_iff_continuousAt]
    intro θ
    exact (hcont _ (hθ θ).1).comp (by unfold rim; fun_prop :
      ContinuousAt (rim z t) θ)
  have hconst (d : ℝ) : (∫ _ in Icc (0:ℝ) (2*π), d) = 2*π*d := by
    rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left (by positivity),smul_eq_mul]
  constructor
  · apply lt_of_lt_of_le _ (setIntegral_mono_on (f := fun _ => (1:ℝ))
      (integrableOn_const isCompact_Icc.measure_lt_top.ne) hi measurableSet_Icc
      (fun _ _ => logPow_one hc hq _))
    rw [hconst]; positivity
  · rw [← hconst D]
    exact setIntegral_mono_on hi (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      measurableSet_Icc (fun θ _ => (hθ θ).2.le)

end

/-! ## Exact threshold for the circular integral -/

section

variable {c q : ℝ} {z : ℂ} {K : ℂ → ℝ}

lemma lehto_lower {B : ℝ} (hq : q ≤ 1)
    (hb : ∀ᶠ t in atTop, 0 < angular K z t ∧ angular K z t ≤ B * t^q) :
    lehtoAt K z := by
  intro A _ hi
  obtain ⟨T,hT⟩ := eventually_atTop.1 hb
  let R := max 1 (max A T)
  have hr : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have ht : Integrable (fun t => (angular K z t)⁻¹) (volume.restrict (Ioi R)) :=
    hi.mono_set (Ioi_subset_Ioi ((le_max_left A T).trans (le_max_right _ _)))
  suffices hs : IntegrableOn (fun t : ℝ => t^(-q)) (Ioi R) volume by
    have ha := (integrableOn_Ioi_rpow_iff hr).mp hs
    linarith
  apply (ht.const_mul B).mono' (by exact (measurable_id.pow_const _).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  have hrt : R < t := ht'
  have hpt := hr.trans hrt
  obtain ⟨hpos,hu⟩ := hT t ((le_max_right A T).trans ((le_max_right 1 _).trans hrt.le))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hpt.le _),Real.rpow_neg hpt.le,← div_eq_mul_inv]
  exact (le_div_iff₀ hpos).2 (by rw [inv_mul_le_iff₀ (Real.rpow_pos_of_pos hpt _)]; exact hu.trans_eq (mul_comm _ _))

lemma lehto_other (hc : 0 < c) (hq : 0 < q) (hz : z ≠ 0) : lehtoAt (radialK c q) z := by
  obtain ⟨B,_,hB⟩ := angular_near hc hq hz
  apply lehto_lower (q := 0) (B := B) zero_le_one
  simpa only [Real.rpow_zero,mul_one] using hB

lemma lehto_zero (hc : 1 ≤ c) (hq : 0 < q) :
    lehtoAt (radialK c q) 0 ↔ q ≤ 1 := by
  have hc' : 0 < c := zero_lt_one.trans_le hc
  constructor
  · intro he
    by_contra! h
    apply he 1 zero_le_one
    have hi := (integrableOn_Ioi_rpow_iff (s := -q) zero_lt_one).mpr (by linarith)
    have hi' : Integrable (fun t : ℝ => t ^ (-q)) (volume.restrict (Ioi 1)) := hi
    apply (IntegrableOn.congr_fun _ (g := fun t : ℝ => (angular (radialK c q) 0 t)⁻¹)
      (f := fun t => (2*π*(1+c*t)^q)⁻¹) ?_ measurableSet_Ioi)
    · apply (hi'.const_mul ((2*π)⁻¹)).mono' (by
        apply Measurable.aestronglyMeasurable; fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hpt : 0 < t := zero_lt_one.trans ht
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ (2*π*(1+c*t)^q)⁻¹),
        mul_inv,Real.rpow_neg hpt.le]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (Real.rpow_le_rpow hpt.le (by nlinarith) hq.le)
    · intro t ht
      dsimp only
      rw [angular_zero c q (zero_lt_one.trans ht).le]
  · intro h
    apply lehto_lower (B := 2*π*(1+c)^q) h
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have hp : 0 < t := zero_lt_one.trans_le ht
    rw [angular_zero c q hp.le,mul_assoc (2*π) ((1+c)^q),← Real.mul_rpow (by positivity) hp.le]
    exact ⟨by positivity, mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by nlinarith) hq.le) (by positivity)⟩

end

/-! ## Inverse stretches and composition of distortion -/

section

variable {p t : ℝ} {z : ℂ} {P Q : ℝ → ℝ}

lemma forward_pos (hp : 1 < p) (ht : 0 < t) : 0 < forward p t := by
  have hp' : 0 < p := by linarith
  rw [forward,if_neg (not_le.mpr ht)]
  exact sub_pos.mpr (Real.one_lt_rpow (lt_add_of_pos_right _ (mul_pos hp' ht)) (inv_pos.mpr hp'))

lemma backward_pos (hp : 1 < p) (ht : 0 < t) : 0 < backward p t := by
  have hp' : 0 < p := by linarith
  rw [backward,if_neg (not_le.mpr ht)]
  exact div_pos (sub_pos.mpr (Real.one_lt_rpow (lt_add_of_pos_right _ ht) hp')) hp'

lemma forward_inv (hp : 1 < p) : LeftInverse (backward p) (forward p) := by
  intro t
  have hp' : 0 < p := by linarith
  by_cases ht : t ≤ 0
  · simp [forward,backward,ht]
  rw [backward,if_neg (not_le.mpr (forward_pos hp (not_le.mp ht))),forward,if_neg ht,
    add_sub_cancel,Real.rpow_inv_rpow (by have := not_le.mp ht; positivity) hp'.ne',
    add_sub_cancel_left,mul_div_cancel_left₀ _ hp'.ne']

lemma backward_inv (hp : 1 < p) : LeftInverse (forward p) (backward p) := by
  intro t
  have hp' : 0 < p := by linarith
  by_cases ht : t ≤ 0
  · simp [forward,backward,ht]
  rw [forward,if_neg (not_le.mpr (backward_pos hp (not_le.mp ht))),backward,if_neg ht,
    mul_div_cancel₀ _ hp'.ne',add_sub_cancel,Real.rpow_rpow_inv (by have := not_le.mp ht; positivity)
      hp'.ne',add_sub_cancel_left]

lemma norm_stretch (P : ℝ → ℝ) (hz : z ≠ 0) :
    ‖stretch P z‖ = Real.exp (-P (tlog z)) := by
  rw [stretch,norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,sub_eq_add_neg,Real.exp_add,
    exp_tlog hz,mul_right_comm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz),one_mul]

lemma tlog_stretch (hP : P 0 = 0) (z : ℂ) : tlog (stretch P z) = P (tlog z) := by
  by_cases hz : z = 0
  · simp [hz,stretch,tlog,hP]
  rw [tlog,norm_stretch P hz,Real.log_exp,neg_neg]

lemma stretch_inv (hp : P 0 = 0) (hi : LeftInverse Q P) :
    LeftInverse (stretch Q) (stretch P) := by
  intro z
  rw [stretch,tlog_stretch hp,hi _,stretch,← mul_assoc,← Complex.ofReal_mul,
    ← Real.exp_add,add_comm,sub_add_sub_cancel,sub_self,Real.exp_zero,Complex.ofReal_one,one_mul]

lemma KG_comp (hp : 1 < p) (z : ℂ) :
    Kg p z = Kf p (stretch (backward p) z) := by
  have hp' : 0 < p := by linarith
  rw [Kf,tlog_stretch (show backward p 0 = 0 by simp [backward]), Kg]
  rcases le_or_gt (tlog z) 0 with ht|ht
  · simp [backward,ht]
  rw [max_eq_right ht.le,max_eq_right (backward_pos hp ht).le,backward,if_neg (not_le.mpr ht),
    mul_div_cancel₀ _ hp'.ne',add_sub_cancel,← Real.rpow_mul (by positivity),
    mul_div_cancel₀ _ hp'.ne']

end

/-! ## Derivative formulas across the unit circle -/

section

variable {p : ℝ}

lemma join_deriv {P F a : ℝ → ℝ} (hl : ∀ t, t ≤ 0 → P t = t)
    (ha : ∀ t, t ≤ 0 → a t = 1) (hr : ∀ t, 0 ≤ t → P t = F t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt F (a t) t) (t : ℝ) : HasDerivAt P (a t) t := by
  rcases lt_trichotomy t 0 with ht|ht|ht
  · rw [ha t ht.le]
    exact (hasDerivAt_id' t).congr_of_eventuallyEq
      (eventually_lt_nhds ht |>.mono fun t h => hl t h.le)
  · subst t
    have hlu : HasDerivWithinAt P (a 0) (Iic 0) 0 := by
      rw [ha 0 le_rfl]
      exact (hasDerivAt_id' (0:ℝ)).hasDerivWithinAt.congr hl (hl 0 le_rfl)
    have hru : HasDerivWithinAt P (a 0) (Ici 0) 0 :=
      (hd 0 le_rfl).hasDerivWithinAt.congr hr (hr 0 le_rfl)
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using hlu.union hru
  · exact (hd t ht.le).congr_of_eventuallyEq
      (eventually_gt_nhds ht |>.mono fun t h => hr t h.le)

lemma forward_has (hp : 1 < p) (t : ℝ) :
    HasDerivAt (forward p) ((logPow p ((p-1)/p) t)⁻¹) t := by
  have hp' : 0 < p := by linarith
  refine join_deriv (a := fun t => (logPow p ((p-1)/p) t)⁻¹)
    (F := fun s => (1+p*s) ^ p⁻¹ - 1)
    (fun s hs => if_pos hs) ?_ ?_ ?_ t
  · intro s hs; simp only [logPow,max_eq_left hs,mul_zero,add_zero,Real.one_rpow,inv_one]
  · intro s hs
    rcases hs.eq_or_lt with rfl|hl
    · simp
    · exact if_neg (not_le.mpr hl)
  · intro s hs
    have hd := (((hasDerivAt_id' s).const_mul p).const_add 1).rpow_const (p := p⁻¹)
      (Or.inl (by dsimp; positivity))
    rw [logPow,max_eq_right hs,← Real.rpow_neg (by positivity),
      show -((p-1)/p) = p⁻¹-1 by field_simp; ring]
    simpa only [mul_one,mul_inv_cancel₀ hp'.ne',one_mul] using hd.sub_const 1

lemma backward_has (hp : 1 < p) (t : ℝ) :
    HasDerivAt (backward p) (logPow 1 (p-1) t) t := by
  have hp' : 0 < p := by linarith
  refine join_deriv (a := logPow 1 (p-1)) (F := fun s => ((1+s)^p-1)/p)
    (fun s hs => if_pos hs) ?_ ?_ ?_ t
  · intro s hs; simp only [logPow,max_eq_left hs,mul_zero,add_zero,Real.one_rpow]
  · intro s hs
    rcases hs.eq_or_lt with rfl|hl
    · simp
    · exact if_neg (not_le.mpr hl)
  · intro s hs
    have hd := ((hasDerivAt_id' s).const_add 1).rpow_const (p := p) (Or.inr hp.le)
    simpa only [logPow,max_eq_right hs,one_mul,mul_div_cancel_left₀ _ hp'.ne'] using
      (hd.sub_const 1).div_const p

end

/-! ## The real differential in complex notation -/

section

def logSlope (z : ℂ) : ℂ →L[ℝ] ℝ := (-(‖z‖^2)⁻¹) • innerSL ℝ z

variable {z : ℂ} {P : ℝ → ℝ} {d : ℝ}

lemma tlog_has (hz : z ≠ 0) : HasFDerivAt tlog (logSlope z) z := by
  have hd := (((hasFDerivAt_id (𝕜 := ℝ) z).norm_sq.log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).const_mul (-1/2))
  convert! hd using 1
  · funext w
    dsimp [tlog]
    rw [Real.log_pow]; push_cast; ring
  · ext w
    simp only [logSlope, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, id_eq, smul_eq_mul,two_smul,add_apply]
    ring

lemma logSlope_val (hz : z ≠ 0) (w : ℂ) :
    (logSlope z w : ℂ) = -(w/z + conj w / conj z)/2 := by
  simp only [logSlope,smul_apply,smul_eq_mul,innerSL_apply_apply,
    real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  change ((-(‖z‖^2)⁻¹ * (w * conj z).re : ℝ) : ℂ) = _
  rw [← Complex.normSq_eq_norm_sq,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_inv,
    ← Complex.mul_conj,Complex.re_eq_add_conj,map_mul,starRingEnd_self_apply]
  have hcz : conj z ≠ 0 := (map_ne_zero _).mpr hz
  field_simp

def scaleAt (P : ℝ → ℝ) (z : ℂ) := Real.exp (tlog z - P (tlog z))

def first (P a : ℝ → ℝ) (z : ℂ) : ℂ := ↑(scaleAt P z * ((1 + a (tlog z))/2))

def dil (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  (((a (tlog z)-1)/(1+a (tlog z)) : ℝ) : ℂ) * (z/conj z)

lemma stretch_deriv (hz : z ≠ 0) (hd : HasDerivAt P d (tlog z)) :
    DifferentiableAt ℝ (stretch P) z ∧
    ∀ w, fderiv ℝ (stretch P) z w = (scaleAt P z : ℂ) * w +
      ↑(scaleAt P z * (1-d) * logSlope z w) * z := by
  have hb := ((((hasDerivAt_id' _).sub hd).exp.comp_hasFDerivAt z (tlog_has hz)).smul
    (hasFDerivAt_id (𝕜 := ℝ) z))
  have he : stretch P = ((fun t => Real.exp (t - P t)) ∘ tlog) • (id : ℂ → ℂ) := by
    funext w
    change _ = (scaleAt P w) • w
    exact Complex.real_smul.symm
  rw [he]
  refine ⟨hb.differentiableAt,?_⟩
  intro w
  erw [hb.fderiv]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,Complex.real_smul,
    id_eq,comp_apply,Pi.sub_apply,smul_eq_mul,scaleAt]

end

/-! ## Wirtinger derivatives and the coefficient -/

section

variable {z : ℂ} {P a : ℝ → ℝ} {D : ℝ}

lemma first_ne (ha : 0 < a (tlog z)) : first P a z ≠ 0 := by
  unfold first scaleAt
  exact Complex.ofReal_ne_zero.mpr (by positivity)

lemma first_norm (ha : 0 < a (tlog z)) :
    ‖first P a z‖ = scaleAt P z * ((1+a (tlog z))/2) :=
  Complex.norm_of_nonneg (by unfold scaleAt; positivity)

lemma beltrami_deriv (hz : z ≠ 0) (hd : HasDerivAt P (a (tlog z)) (tlog z))
    (ha : 0 < a (tlog z)) (w : ℂ) :
    fderiv ℝ (stretch P) z w = first P a z * w + first P a z * dil a z * conj w := by
  rw [(stretch_deriv hz hd).2 w, first, dil]
  push_cast
  rw [logSlope_val hz]
  have hcz : conj z ≠ 0 := (map_ne_zero _).mpr hz
  have hn : 1 + (a (tlog z) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : 1 + a (tlog z) ≠ 0)
  field_simp
  ring

lemma dil_norm (hz : z ≠ 0) (hD : 1 ≤ D)
    (hd : a (tlog z) = D ∨ a (tlog z) = D⁻¹) : ‖dil a z‖ = (D-1)/(1+D) := by
  have hpos : 0 < D := zero_lt_one.trans_le hD
  rw [dil,norm_mul,norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr hz),
    mul_one,Complex.norm_real,Real.norm_eq_abs,abs_div]
  rcases hd with ha|ha
  · rw [ha,abs_of_nonneg (sub_nonneg.mpr hD),abs_of_pos (by positivity : 0 < 1+D)]
  · rw [ha,abs_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ hD)),
      abs_of_pos (by positivity : 0 < 1+D⁻¹)]
    field_simp
    ring

lemma dil_lt (hD : 1 ≤ D) : (D-1)/(1+D) < 1 := by
  rw [div_lt_iff₀ (by linarith : 0 < 1+D)]; linarith

lemma dil_rec (hD : 1 ≤ D) : D = (1 + (D-1)/(1+D)) / (1 - (D-1)/(1+D)) := by
  rw [eq_div_iff (sub_pos.mpr (dil_lt hD)).ne']
  have hn : 1+D ≠ 0 := by linarith
  field_simp
  ring

lemma dil_lim {K : ℂ → ℝ} (hK : Tendsto K (𝓝[≠] 0) atTop)
    (hne : ∀ z, z ≠ 0 → ‖dil a z‖ = (K z-1)/(1+K z)) :
    Tendsto (fun z => ‖dil a z‖) (𝓝[≠] 0) (𝓝 1) := by
  have hi := (tendsto_atTop_mono (fun z => le_add_of_nonneg_left zero_le_one) hK).inv_tendsto_atTop
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub (hi.const_mul 2)
  rw [mul_zero, sub_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, hK.eventually (eventually_gt_atTop 0)] with z hz hk
  rw [hne z hz,Pi.inv_apply]
  field_simp
  ring

end

/-! ## Continuity and measurability -/

section

variable {P a : ℝ → ℝ} {z : ℂ}

lemma stretch_cont (hP : Continuous P) (hp : Tendsto P atTop atTop) :
    Continuous (stretch P) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    rw [continuousAt_iff_punctured_nhds,show stretch P 0 = 0 by simp [stretch],
      tendsto_zero_iff_norm_tendsto_zero]
    apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hp.comp tlog_at_zero)).congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (norm_stretch P hw).symm
  · exact (Complex.continuous_ofReal.continuousAt.comp ((tlog_cont hz).sub
      (hP.continuousAt.comp (tlog_cont hz))).rexp).mul continuousAt_id

lemma stretch_fix (hi : ∀ t, t ≤ 0 → P t = t) (hz : 1 ≤ ‖z‖) : stretch P z = z := by
  rw [stretch,hi (tlog z) (neg_nonpos.mpr (Real.log_nonneg hz)),sub_self,Real.exp_zero,
    Complex.ofReal_one,one_mul]

lemma first_cont (hP : Continuous P) (ha : Continuous a) :
    ContinuousOn (first P a) {0}ᶜ := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have ht := tlog_cont (z := z) hz
  have hp := hP.continuousAt.comp ht
  have hb := ha.continuousAt.comp ht
  exact Complex.continuous_ofReal.continuousAt.comp
    (((ht.sub hp).rexp).mul ((continuousAt_const.add hb).div_const _))

lemma dil_cont (ha : Continuous a) (hp : ∀ t, 0 < a t) : ContinuousOn (dil a) {0}ᶜ := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have ht := tlog_cont (z := z) hz
  have hb := ha.continuousAt.comp ht
  have hcz : conj z ≠ 0 := (map_ne_zero _).mpr hz
  have hn : 1+a (tlog z) ≠ 0 := (add_pos zero_lt_one (hp _)).ne'
  exact (Complex.continuous_ofReal.continuousAt.comp
    ((hb.sub continuousAt_const).div (continuousAt_const.add hb) hn)).mul
    (continuousAt_id.div (by fun_prop : ContinuousAt (conj : ℂ → ℂ) z) hcz)

lemma first_meas (hP : Continuous P) (ha : Continuous a) :
    Measurable (first P a) := by
  have ht : Measurable tlog := measurable_norm.log.neg
  exact Complex.continuous_ofReal.measurable.comp
    ((ht.sub (hP.measurable.comp ht)).exp.mul ((measurable_const.add
      (ha.measurable.comp ht)).div_const _))

lemma dil_meas (ha : Continuous a) : Measurable (dil a) := by
  have ht : Measurable tlog := measurable_norm.log.neg
  have hb := ha.measurable.comp ht
  exact (Complex.continuous_ofReal.measurable.comp
    ((hb.sub measurable_const).div (measurable_const.add hb))).mul
    (measurable_id.div (by fun_prop : Measurable (conj : ℂ → ℂ)))

end

/-! ## Both directions are actual degenerate solutions -/

section

variable {P a : ℝ → ℝ} {K : ℂ → ℝ}

lemma solves (hP : ∀ t, t ≤ 0 → P t = t) (hs : Surjective P)
    (hd : ∀ t, HasDerivAt P (a t) t) (ha : Continuous a) (hp : ∀ t, 0 < a t)
    (hl : LocallyIntegrable K volume) (h1 : ∀ z, 1 ≤ K z)
    (ht : Tendsto K (𝓝[≠] 0) atTop)
    (he : ∀ z, a (tlog z) = K z ∧ tlog z ≤ P (tlog z) ∨ a (tlog z) = (K z)⁻¹) :
    solutionWith (stretch P) K := by
  have hc : Continuous P := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have hm : StrictMono P := strictMono_of_deriv_pos (fun t => by rw [(hd t).deriv]; exact hp t)
  have hlim := hm.monotone.tendsto_atTop_atTop (fun b =>
    (hs b).imp (fun x h => h.ge))
  have hnorm (z : ℂ) (hz : z ≠ 0) : ‖dil a z‖ = (K z-1)/(1+K z) :=
    dil_norm hz (h1 z) ((he z).imp_left And.left)
  have hlt (z : ℂ) (hz : z ≠ 0) : ‖dil a z‖ < 1 := (hnorm z hz).trans_lt (dil_lt (h1 z))
  have hw : LocallyIntegrable (first P a) volume := by
    refine (locFloor.add hl).mono (first_meas hc ha).aestronglyMeasurable ?_
    filter_upwards with z
    rw [first_norm (hp _), Pi.add_apply,Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    have h0 : 0 < K z := zero_lt_one.trans_le (h1 z)
    rcases he z with ⟨h,hb⟩|h
    · have hv : scaleAt P z ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr hb)
      rw [h]
      exact (mul_le_of_le_one_left (by positivity) hv).trans
        ((show (1+K z)/2 ≤ K z by linarith [h1 z]).trans (le_add_of_nonneg_left
          (Real.exp_pos _).le))
    · have hv : scaleAt P z ≤ Real.exp (max 0 (tlog z)) := by
        apply Real.exp_le_exp.mpr
        rcases le_total (tlog z) 0 with hu|hu
        · rw [hP _ hu,sub_self]; exact le_max_left _ _
        · have hi : 0 ≤ P (tlog z) := (hP 0 le_rfl).symm.le.trans (hm.monotone hu)
          exact (sub_le_self _ hi).trans (le_max_right _ _)
      rw [h]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le
        (by linarith [inv_le_one_of_one_le₀ (h1 z)])).trans (hv.trans (le_add_of_nonneg_right h0.le))
  refine ⟨stretch_cont hc hlim,fun _ hz => stretch_fix hP hz,first P a,dil a,hw,?_,
    first_cont hc ha,dil_cont ha hp,dil_lim ht hnorm,?_⟩
  · refine hw.mono ((first_meas hc ha).mul (dil_meas ha)).aestronglyMeasurable ?_
    filter_upwards [ae_nz] with z hz
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hlt z hz).le
  · intro z hz
    refine ⟨first_ne (hp _),hlt z hz,?_,(stretch_deriv hz (hd _)).1,beltrami_deriv hz (hd _) (hp _)⟩
    rw [hnorm z hz]
    exact dil_rec (h1 z)

end

/-! ## Specialization to the power family -/

section

variable {p : ℝ}

lemma forward_solves (hp : 1 < p) : solutionWith (stretch (forward p)) (Kf p) := by
  have hc : 0 < p := by linarith
  rw [Kf_eq]
  refine solves (a := fun t => (logPow p ((p-1)/p) t)⁻¹)
    (fun t ht => if_pos ht) (backward_inv hp).surjective (forward_has hp)
    ((logPow_cont hc _).inv₀ (fun t => (logPow_pos hc _ t).ne'))
    (fun t => inv_pos.mpr (logPow_pos hc _ t)) (locK hc (tq hp))
    (fun z => logPow_one hc (tq hp) _) (radial_limit hc (tq hp)) (fun z => Or.inr rfl)

lemma backward_ge (hp : 1 < p) (t : ℝ) : t ≤ backward p t := by
  by_cases ht : t ≤ 0
  · simp [backward,ht]
  have ht' : 0 < t := not_le.mp ht
  rw [backward,if_neg ht, le_div_iff₀ (by linarith : 0 < p)]
  linarith [one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ t) hp.le]

lemma backward_solves (hp : 1 < p) : solutionWith (stretch (backward p)) (Kg p) := by
  have hq := sub_pos.mpr hp
  rw [Kg_eq]
  exact solves (fun t ht => if_pos ht) (forward_inv hp).surjective (backward_has hp)
    (logPow_cont zero_lt_one _) (logPow_pos zero_lt_one _) (locK zero_lt_one hq)
    (fun z => logPow_one zero_lt_one hq _) (radial_limit zero_lt_one hq)
    (fun z => Or.inl ⟨rfl,backward_ge hp _⟩)

lemma full_lehto {c q : ℝ} (hc : 1 ≤ c) (hq : 0 < q) :
    lehto (radialK c q) ↔ q ≤ 1 := by
  have hc' := zero_lt_one.trans_le hc
  refine ⟨fun h => (lehto_zero hc hq).mp (h.2 0),fun h => ⟨locK hc' hq,?_⟩⟩
  intro z
  by_cases hz : z = 0
  · subst z
    exact (lehto_zero hc hq).mpr h
  · exact lehto_other hc' hq hz

end

/-! ## A general sufficient condition in logarithmic coordinates -/

/-- For a radial map whose logarithmic radius changes from t to P(t), put
a = P' and K = max(a,1/a). The inverse Lehto integral at the center is,
after substituting s = P(t), the integral of a/K up to a constant.
The forward exponential square moment includes the polar factor exp(−2t).
This comparison proves the endpoint in these coordinates. -/
lemma square_suffices (K a : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hh : ∀ t > 1, 0 < K t ∧ 1 ≤ a t * K t)
    (he : IntegrableOn (fun t => Real.exp (c * K t ^ 2 - 2*t)) (Ioi 1)) :
    ¬ IntegrableOn (fun t => a t / K t) (Ioi 1) := by
  intro hi
  have hi' : Integrable (fun t => a t / K t) (volume.restrict (Ioi 1)) := hi
  have hd := he.add (hi'.const_mul (2/c))
  suffices hs : IntegrableOn (fun t : ℝ => t ^ (-(1:ℝ))) (Ioi 1) by
    exact lt_irrefl _ ((integrableOn_Ioi_rpow_iff zero_lt_one).mp hs)
  apply Integrable.mono' hd (measurable_id.pow_const _).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 1 < t := ht
  have ht0 : 0 < t := by linarith
  obtain ⟨hk,ha⟩ := hh t ht'
  have hap : 0 < a t := pos_of_mul_pos_left (zero_lt_one.trans_le ha) hk.le
  rw [id_eq,Real.rpow_neg ht0.le,Real.rpow_one,Real.norm_of_nonneg (by positivity : 0 ≤ t⁻¹)]
  change t⁻¹ ≤ Real.exp (c*K t^2-2*t) + 2/c * (a t / K t)
  rcases le_total (2*t) (c*K t^2) with h|h
  · exact (inv_le_one_of_one_le₀ ht'.le).trans ((Real.one_le_exp_iff.mpr
      (sub_nonneg.mpr h)).trans (le_add_of_nonneg_right (by positivity)))
  · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
    have ht1 := h.trans (le_mul_of_one_le_right (show 0 ≤ 2*t by positivity) ha)
    field_simp
    exact (mul_le_mul_iff_left₀ hk).mp (by nlinarith)

end

end OMA.S_mo_280065

open OMA.S_mo_280065

theorem OMA.solution : type_of% @OMA.S_mo_280065.main := by
  intro p hp
  have hc : 0 < p := by linarith
  have hq := sub_pos.mpr hp
  refine ⟨stretch_inv (by simp [forward]) (forward_inv hp),
    stretch_inv (by simp [backward]) (backward_inv hp),forward_solves hp,backward_solves hp,
    KG_comp hp,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Kf_eq]
    simpa only [inv_div] using locMoment hc (tq hp)
  · rw [Kg_eq,one_div]
    exact locMoment zero_lt_one hq
  · rw [Kf_eq,full_lehto hp.le (tq hp),div_le_iff₀ hc]
    linarith
  · rw [Kg_eq]
    exact locK zero_lt_one hq
  · rw [Kg_eq]
    exact fun _ hz => lehto_other zero_lt_one hq hz
  · rw [Kg_eq,lehto_zero le_rfl hq]
    constructor <;> intro <;> linarith
  · rw [Kg_eq,full_lehto le_rfl hq]
    constructor <;> intro <;> linarith
