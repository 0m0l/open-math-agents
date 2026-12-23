import OMAStatements.S_mo_433746

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {h g : ℝ → ℝ}

lemma outside (hh : Continuous h) (hd : IsFormDomain h) :
    ∀ x ∉ interval, h x = 0 := by
  intro x hx
  have he : EqOn h (fun _ => 0) intervalᶜ := by
    refine Measure.eqOn_of_ae_eq (μ := volume) ?_ hh.continuousOn continuous_const.continuousOn ?_
    · exact (ae_restrict_iff' measurableSet_Ioo.compl).2 hd.2.1
    · simp [interval, interior_compl, closure_compl, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1),
        interior_Icc]
  exact he hx

lemma supported (hh : Continuous h) (hd : IsFormDomain h) : HasCompactSupport h := by
  refine HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (show Function.support h ⊆ Icc (-1) 1 from ?_)
  intro x hx
  exact Ioo_subset_Icc_self (by_contra fun hn => hx (outside hh hd x hn))

lemma formBound (hh : Continuous h) (hd : IsFormDomain h) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |h x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hh.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ interval
  · exact (Real.norm_eq_abs _ ▸ hM x (Ioo_subset_Icc_self hx) : |h x| ≤ M).trans
      (le_max_left _ _)
  · rw [outside hh hd x hx, abs_zero]
    exact le_max_right _ _

lemma wholePair (g : ℝ → ℝ) (hd : IsFormDomain h) :
    (∫ x in interval, h x * g x) = ∫ x, h x * g x := by
  rw [← integral_indicator (show MeasurableSet interval from measurableSet_Ioo)]
  apply integral_congr_ae
  filter_upwards [hd.2.1] with x hx
  by_cases hxi : x ∈ interval
  · exact indicator_of_mem hxi _
  · simp [hxi, hx hxi]

lemma formL1 (hd : IsFormDomain h) : Integrable h := by
  have hi : IntegrableOn h interval := by
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict interval) :=
      ⟨by simp [interval, Real.volume_Ioo]⟩
    exact (hd.1.restrict interval).integrable (by norm_num)
  refine (hi.integrable_indicator measurableSet_Ioo).congr ?_
  filter_upwards [hd.2.1] with x hx
  by_cases hxi : x ∈ interval
  · exact indicator_of_mem hxi _
  · simp [hxi, hx hxi]

def slopePair (h : ℝ → ℝ) (z : ℝ × ℝ) : ℝ := (h z.1 - h z.2) / (z.1 - z.2)

lemma slopeLp (hd : IsFormDomain h) : MemLp (slopePair h) 2 volume := by
  have hm : AEStronglyMeasurable (slopePair h) volume := by
    have ha := hd.1.aestronglyMeasurable
    exact (ha.comp_fst.sub ha.comp_snd).div₀
      (continuous_fst.sub continuous_snd).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  simpa only [slopePair, div_pow] using hd.2.2

lemma cross (hd : IsFormDomain h) (gd : IsFormDomain g) :
    Integrable fun z : ℝ × ℝ =>
      (h z.1 - h z.2) * (g z.1 - g z.2) / (z.1 - z.2)^2 := by
  have hi : Integrable fun z => slopePair h z * slopePair g z :=
    (slopeLp hd).integrable_mul (slopeLp gd)
  simpa only [slopePair, div_mul_div_comm, ← sq] using hi

lemma energy_pair (h g : ℝ → ℝ) :
    energy h g = (∫ z, slopePair h z * slopePair g z) / (2 * Real.pi) := by
  simp only [energy, slopePair, div_mul_div_comm, ← sq]

lemma energy_symm (h g : ℝ → ℝ) : energy h g = energy g h := by
  rw [energy_pair, energy_pair]
  simp_rw [mul_comm (slopePair h _)]

lemma weak_orthogonal {l m : ℝ} (hh : IsWeakEigenfunction h l)
    (hg : IsWeakEigenfunction g m) (hne : l ≠ m) :
    (∫ x in interval, h x * g x) = 0 := by
  have e := energy_symm h g
  rw [hh.2 g hg.1, hg.2 h hh.1] at e
  simp_rw [mul_comm (g _)] at e
  exact (mul_eq_zero.mp (show (l - m) * (∫ x in interval, h x * g x) = 0 by
    rw [sub_mul, e, sub_self])).resolve_left (sub_ne_zero.mpr hne)

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Metric
variable {h : ℝ → ℝ} {K : Set ℝ}

lemma remainder {x t C : ℝ} (hs : ContDiffOn ℝ 2 h interval)
    (hi : closedBall x |t| ⊆ interval)
    (hb : ∀ y ∈ closedBall x |t|, ‖deriv (deriv h) y‖ ≤ C) :
    |h (x + t) - h x - deriv h x * t| ≤ C * t ^ 2 := by
  have ho : IsOpen interval := isOpen_Ioo
  have hd : ContDiffOn ℝ 1 (deriv h) interval := hs.deriv_of_isOpen ho (by norm_num)
  have dif (y : ℝ) (hy : y ∈ closedBall x |t|) : DifferentiableAt ℝ (deriv h) y :=
    (hd.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds (hi hy))
  have hx := mem_closedBall_self (x := x) (abs_nonneg t)
  have ht : x + t ∈ closedBall x |t| := by simp [mem_closedBall]
  have hc := convex_closedBall x |t|
  have hm (y : ℝ) (hy : y ∈ closedBall x |t|) :
      ‖deriv h y - deriv h x‖ ≤ C * |t| := by
    refine (hc.norm_image_sub_le_of_norm_deriv_le dif hb hx hy).trans ?_
    have hn := (norm_nonneg _).trans (hb x hx)
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact mem_closedBall.mp hy) hn
  let f := fun y => h y - deriv h x * y
  have hf (y : ℝ) (hy : y ∈ closedBall x |t|) :
      HasDerivWithinAt f (deriv h y - deriv h x) (closedBall x |t|) y := by
    have d := (hs.differentiableOn (by norm_num)).differentiableAt (ho.mem_nhds (hi hy))
    simpa only [f, mul_one] using!
      (d.hasDerivAt.sub ((hasDerivAt_id' y).const_mul (deriv h x))).hasDerivWithinAt
        (s := closedBall x |t|)
  have est := hc.norm_image_sub_le_of_norm_hasDerivWithin_le hf hm hx ht
  rw [Real.norm_eq_abs, add_sub_cancel_left, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at est
  convert est using 2
  unfold f
  ring

def delta (h : ℝ → ℝ) (x t : ℝ) := (h x - h (x + t)) + (h x - h (x + -t))

lemma delta_est (hs : ContDiffOn ℝ 2 h interval) (hk : IsCompact K) (ki : K ⊆ interval) :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ x ∈ K, ∀ t : ℝ, |t| ≤ d →
      |delta h x t| ≤ C * t ^ 2 := by
  have ho : IsOpen interval := isOpen_Ioo
  obtain ⟨d, hd, hsub⟩ := hk.exists_cthickening_subset_open ho ki
  have h1 : ContDiffOn ℝ 1 (deriv h) interval := hs.deriv_of_isOpen ho (by norm_num)
  have h2 := h1.continuousOn_deriv_of_isOpen ho le_rfl
  obtain ⟨B, hB⟩ := (hk.cthickening (r := d)).exists_bound_of_continuousOn (h2.mono hsub)
  refine ⟨d, 2 * max B 0, hd, by positivity, fun x hx t ht => ?_⟩
  have hi : closedBall x |t| ⊆ cthickening d K := fun y hy =>
    mem_cthickening_of_dist_le _ x _ _ hx ((mem_closedBall.mp hy).trans ht)
  have hb (y : ℝ) (hy : y ∈ closedBall x |t|) :=
    (hB y (hi hy)).trans (le_max_left B 0)
  have hp := remainder hs (hi.trans hsub) hb
  have hn := remainder (x := x) (t := -t) (C := max B 0) hs
    (by rw [abs_neg]; exact hi.trans hsub) (by rw [abs_neg]; exact hb)
  rw [neg_sq] at hn
  rw [abs_le] at hp hn ⊢
  unfold delta
  constructor <;> linarith

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def cut (e t : ℝ) : ℝ := if e < |t| then (t ^ 2)⁻¹ else 0

lemma cut_meas (e : ℝ) : Measurable (cut e) := by
  unfold cut
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id.abs)
    (measurable_id.pow_const _).inv measurable_const

lemma cut_neg (e t : ℝ) : cut e (-t) = cut e t := by simp [cut]

lemma cut_pos (e t : ℝ) : 0 ≤ cut e t := by
  unfold cut
  split <;> positivity

lemma cut_int {e : ℝ} (he : 0 < e) : Integrable (cut e) := by
  refine (integrable_inv_one_add_sq.const_mul (1 + (e ^ 2)⁻¹)).mono'
    (cut_meas e).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (cut_pos e t)]
  unfold cut
  split
  next h =>
    have hsq : e ^ 2 ≤ t ^ 2 := by simpa using pow_le_pow_left₀ he.le h.le 2
    have ht : 0 < t ^ 2 := lt_of_lt_of_le (by positivity : 0 < e ^ 2) hsq
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + t ^ 2), mul_add,
      mul_one, inv_mul_cancel₀ ht.ne', add_comm]
    exact add_le_add_right (inv_anti₀ (by positivity) hsq) _
  next => positivity

def chopped (h : ℝ → ℝ) (e x y : ℝ) := (h x - h y) * cut e (y - x)

lemma trunc_eq (h : ℝ → ℝ) (x e : ℝ) :
    truncatedOperator h x e = (∫ y, chopped h e x y) / Real.pi := by
  unfold truncatedOperator
  rw [← integral_indicator (show MeasurableSet {y : ℝ | e < |x - y|} from
    measurableSet_lt measurable_const (measurable_const.sub measurable_id).abs)]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  unfold chopped
  rw [← neg_sub x y, cut_neg]
  simp only [cut, indicator, mem_ofPred_eq]
  split <;> simp [div_eq_mul_inv]

variable {h g : ℝ → ℝ} {e : ℝ}

lemma chopped_bound {M : ℝ} (hb : ∀ x, |h x| ≤ M) (e x y : ℝ) :
    |chopped h e x y| ≤ (M + M) * cut e (y - x) := by
  rw [chopped, abs_mul, abs_of_nonneg (cut_pos _ _)]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hb x) (hb y))) (cut_pos _ _)

lemma half_int (hc : Continuous h) (hd : IsFormDomain h) (gi : Integrable g)
    (he : 0 < e) : Integrable fun z : ℝ × ℝ => chopped h e z.1 z.2 * g z.1 := by
  obtain ⟨M, _, hb⟩ := formBound hc hd
  have hi := (measurePreserving_prod_sub (volume : Measure ℝ) volume).integrable_comp_of_integrable
    ((gi.abs.mul_prod (cut_int he)).const_mul (M + M))
  have hm : Measurable fun z : ℝ × ℝ => chopped h e z.1 z.2 :=
    ((hc.measurable.comp measurable_fst).sub (hc.measurable.comp measurable_snd)).mul
      ((cut_meas e).comp (measurable_snd.sub measurable_fst))
  refine hi.mono' (hm.aestronglyMeasurable.mul gi.aestronglyMeasurable.comp_fst)
    (Eventually.of_forall fun z => ?_)
  change ‖chopped h e z.1 z.2 * g z.1‖ ≤ (M + M) * (|g z.1| * cut e (z.2 - z.1))
  rw [Real.norm_eq_abs, abs_mul, mul_comm |g z.1|, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (chopped_bound hb _ _ _) (abs_nonneg _)

def paired (h g : ℝ → ℝ) (e : ℝ) (z : ℝ × ℝ) :=
  chopped h e z.1 z.2 * (g z.1 - g z.2)

lemma trunc_pair (hc : Continuous h) (hd : IsFormDomain h) (gi : Integrable g)
    (he : 0 < e) :
    (∫ z, paired h g e z) / (2 * Real.pi) = ∫ x, truncatedOperator h x e * g x := by
  let f : ℝ × ℝ → ℝ := fun z => chopped h e z.1 z.2 * g z.1
  have hi : Integrable f (volume.prod volume) := half_int hc hd gi he
  have eq : paired h g e = f + f ∘ Prod.swap := by
    ext z
    simp only [paired, Pi.add_apply, Function.comp_apply, f, Prod.fst_swap, Prod.snd_swap,
      chopped]
    rw [← neg_sub z.2 z.1, cut_neg]
    ring
  rw [eq]
  change (∫ z, f z + (f ∘ Prod.swap) z ∂volume.prod volume) / _ = _
  rw [integral_add hi hi.swap]
  change ((∫ z, f z ∂volume.prod volume) + ∫ z, f z.swap ∂volume.prod volume) / _ = _
  rw [integral_prod_swap f, integral_prod _ hi]
  simp only [f, integral_mul_const, trunc_eq, div_mul_eq_mul_div, integral_div]
  ring

lemma trunc_pair_limit (hc : Continuous h) (hd : IsFormDomain h) (gd : IsFormDomain g) :
    Tendsto (fun e => ∫ x, truncatedOperator h x e * g x) (𝓝[>] 0) (𝓝 (energy h g)) := by
  let F := fun z : ℝ × ℝ => (h z.1 - h z.2) * (g z.1 - g z.2) / (z.1 - z.2)^2
  have hi : Integrable F := cross hd gd
  have eq (e : ℝ) (z : ℝ × ℝ) :
      paired h g e z = if e < |z.2 - z.1| then F z else 0 := by
    unfold paired chopped cut F
    rw [sub_sq_comm z.1 z.2]
    split <;> ring
  have lim : Tendsto (fun e => ∫ z, paired h g e z) (𝓝[>] 0) (𝓝 (∫ z, F z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖F z‖)
    · refine Eventually.of_forall fun e => ?_
      have hs : MeasurableSet {z : ℝ × ℝ | e < |z.2 - z.1|} :=
        measurableSet_lt measurable_const (measurable_snd.sub measurable_fst).abs
      rw [show paired h g e = {z : ℝ × ℝ | e < |z.2 - z.1|}.indicator F from funext (eq e)]
      exact hi.aestronglyMeasurable.indicator hs
    · exact Eventually.of_forall fun e => Eventually.of_forall fun z => by
        rw [eq]
        split <;> simp
    · exact hi.norm
    · filter_upwards with z
      apply tendsto_const_nhds.congr'
      by_cases hn : z.2 - z.1 = 0
      · filter_upwards with e
        simp [eq, F, sub_eq_zero.mp hn]
      · filter_upwards [(eventually_lt_nhds (abs_pos.mpr hn)).filter_mono nhdsWithin_le_nhds] with e he
        rw [eq, if_pos he]
  apply (lim.div_const (2 * Real.pi)).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact trunc_pair hc hd (formL1 gd) he

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {h : ℝ → ℝ} {K : Set ℝ}

def symKernel (h : ℝ → ℝ) (x t : ℝ) := delta h x t * (t ^ 2)⁻¹

def principal (h : ℝ → ℝ) (x : ℝ) := (∫ t, symKernel h x t) / (2 * Real.pi)

lemma kernel_meas (hc : Continuous h) (x : ℝ) : Measurable (symKernel h x) := by
  unfold symKernel delta
  fun_prop

lemma kernel_bound (hc : Continuous h) (hs : ContDiffOn ℝ 2 h interval) (hd : IsFormDomain h)
    (hk : IsCompact K) (ki : K ⊆ interval) :
    ∃ b : ℝ → ℝ, Integrable b ∧ ∀ x ∈ K, ∀ t, ‖symKernel h x t‖ ≤ b t := by
  obtain ⟨M, hM, hb⟩ := formBound hc hd
  obtain ⟨d, C, hd', hC, hδ⟩ := delta_est hs hk ki
  have hi : IntegrableOn (fun _ : ℝ => C) (Icc (-d) d) :=
    integrableOn_const (by simp)
  refine ⟨_, (hi.integrable_indicator measurableSet_Icc).add ((cut_int hd').const_mul (4*M)),
    fun x hx t => ?_⟩
  rw [Pi.add_apply, Real.norm_eq_abs, symKernel, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t))]
  by_cases ht : |t| ≤ d
  · rw [indicator_of_mem (show t ∈ Icc (-d) d from abs_le.mp ht)]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (cut_pos _ _))
    by_cases hz : t = 0
    · simpa [hz] using hC
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < t ^ 2)]
    exact hδ x hx t ht
  · rw [indicator_of_notMem (show t ∉ Icc (-d) d from fun h => ht (abs_le.mpr h)),
      zero_add, cut, if_pos (lt_of_not_ge ht)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold delta
    refine (abs_add_le _ _).trans ?_
    linarith [abs_sub (h x) (h (x + t)), abs_sub (h x) (h (x + -t)),
      hb x, hb (x + t), hb (x + -t)]

lemma sym_trunc (hc : Continuous h) (hd : IsFormDomain h) (x : ℝ) {e : ℝ} (he : 0 < e) :
    truncatedOperator h x e =
      (∫ t, if e < |t| then symKernel h x t else 0) / (2 * Real.pi) := by
  let f := fun t => (h x - h (x + t)) * cut e t
  obtain ⟨M, _, hb⟩ := formBound hc hd
  have hf : Integrable f := by
    refine ((cut_int he).const_mul (M + M)).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact ((measurable_const.sub (hc.measurable.comp (measurable_const.add
        measurable_id))).mul (cut_meas e)).aestronglyMeasurable
    · simpa only [Real.norm_eq_abs, f, chopped, add_sub_cancel_left] using
        chopped_bound hb e x (x + t)
  have eq (t : ℝ) : (if e < |t| then symKernel h x t else 0) = f t + f (-t) := by
    simp only [symKernel, delta, f, cut, abs_neg, neg_sq]
    split <;> ring
  rw [trunc_eq, ← integral_add_left_eq_self (chopped h e x) x]
  simp_rw [eq]
  rw [integral_add hf hf.comp_neg, integral_neg_eq_self]
  simp only [f, chopped, add_sub_cancel_left]
  ring

lemma pv_limit (hc : Continuous h) (hs : ContDiffOn ℝ 2 h interval) (hd : IsFormDomain h)
    {x : ℝ} (hx : x ∈ interval) :
    Tendsto (truncatedOperator h x) (𝓝[>] 0) (𝓝 (principal h x)) := by
  obtain ⟨b, hi, hb⟩ := kernel_bound hc hs hd isCompact_singleton (singleton_subset_iff.mpr hx)
  let F := fun e t : ℝ => if e < |t| then symKernel h x t else 0
  have ht : Tendsto (fun e => ∫ t, F e t) (𝓝[>] 0) (𝓝 (∫ t, symKernel h x t)) := by
    apply tendsto_integral_filter_of_dominated_convergence b _ _ hi
    · filter_upwards with t
      apply tendsto_const_nhds.congr'
      by_cases hz : t = 0
      · filter_upwards with e
        simp [hz, F, symKernel]
      · filter_upwards [(eventually_lt_nhds (abs_pos.mpr hz)).filter_mono
          nhdsWithin_le_nhds] with e he
        simp [F, he]
    · exact Eventually.of_forall fun e => (Measurable.ite
        (measurableSet_lt measurable_const measurable_id.abs) (kernel_meas hc x)
          measurable_const).aestronglyMeasurable
    · refine Eventually.of_forall fun e => Eventually.of_forall fun t => ?_
      apply le_trans _ (hb x rfl t)
      unfold F
      split <;> simp
  apply (ht.div_const (2 * Real.pi)).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (sym_trunc hc hd x he).symm

lemma pv_cont (hc : Continuous h) (hs : ContDiffOn ℝ 2 h interval) (hd : IsFormDomain h) :
    ContinuousOn (principal h) interval := by
  intro x hx
  obtain ⟨d, hd', hi⟩ := Metric.isOpen_iff.mp (show IsOpen interval from isOpen_Ioo) x hx
  have hk := isCompact_closedBall x (d / 2)
  obtain ⟨b, hb, hB⟩ := kernel_bound hc hs hd hk
    ((Metric.closedBall_subset_ball (by linarith : d / 2 < d)).trans hi)
  apply ContinuousAt.continuousWithinAt
  unfold principal
  apply ContinuousAt.div_const
  apply tendsto_integral_filter_of_dominated_convergence b
  · exact Eventually.of_forall fun y => (kernel_meas hc y).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds x (half_pos hd')] with y hy
    exact Eventually.of_forall (hB y hy)
  · exact hb
  · filter_upwards with t
    exact (show Continuous fun y => symKernel h y t by unfold symKernel delta; fun_prop).tendsto x

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {h g : ℝ → ℝ} {K : Set ℝ}

lemma trunc_meas (hc : Continuous h) (e : ℝ) :
    AEStronglyMeasurable (fun x => truncatedOperator h x e) volume := by
  have hm : Measurable fun z : ℝ × ℝ => chopped h e z.1 z.2 :=
    ((hc.measurable.comp measurable_fst).sub (hc.measurable.comp measurable_snd)).mul
      ((cut_meas e).comp (measurable_snd.sub measurable_fst))
  simp_rw [trunc_eq]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable.div₀
    aestronglyMeasurable_const

lemma uniform_trunc (hc : Continuous h) (hs : ContDiffOn ℝ 2 h interval) (hd : IsFormDomain h)
    (hk : IsCompact K) (ki : K ⊆ interval) :
    ∃ A : ℝ, ∀ e : ℝ, 0 < e → ∀ x ∈ K, |truncatedOperator h x e| ≤ A := by
  obtain ⟨b, hi, hb⟩ := kernel_bound hc hs hd hk ki
  refine ⟨(∫ t, b t) / (2 * Real.pi), fun e he x hx => ?_⟩
  rw [sym_trunc hc hd x he, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hi
  filter_upwards with t
  apply le_trans _ (hb x hx t)
  split <;> simp

lemma test_identity (hc : Continuous h) (hs : ContDiffOn ℝ 2 h interval)
    (hd : IsFormDomain h) (gd : IsFormDomain g) (hk : IsCompact K) (ki : K ⊆ interval)
    (gz : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ K → g x = 0) :
    energy h g = ∫ x, principal h x * g x := by
  obtain ⟨A, hA⟩ := uniform_trunc hc hs hd hk ki
  apply tendsto_nhds_unique (trunc_pair_limit hc hd gd)
  apply tendsto_integral_filter_of_dominated_convergence (fun x => A * |g x|)
  · exact Eventually.of_forall fun e => (trunc_meas hc e).mul gd.1.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with e he
    filter_upwards [gz] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hx' : x ∈ K
    · exact mul_le_mul_of_nonneg_right (hA e he x hx') (abs_nonneg _)
    · simp [hx hx']
  · exact (formL1 gd).abs.const_mul _
  · filter_upwards [gz] with x hx
    by_cases hx' : x ∈ K
    · exact (pv_limit hc hs hd (ki hx')).mul_const _
    · simp [hx hx']

lemma test_equation {l : ℝ} (hc : Continuous h) (hs : ContDiffOn ℝ 2 h interval)
    (hd : IsFormDomain h) (hp : ∀ x ∈ interval,
      Tendsto (truncatedOperator h x) (𝓝[>] 0) (𝓝 (l * h x)))
    (gd : IsFormDomain g) (hk : IsCompact K) (ki : K ⊆ interval)
    (gz : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ K → g x = 0) :
    energy h g = l * ∫ x, h x * g x := by
  rw [test_identity hc hs hd gd hk ki gz, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [gz] with x hx
  by_cases hx' : x ∈ K
  · rw [tendsto_nhds_unique (pv_limit hc hs hd (ki hx')) (hp x (ki hx')), mul_assoc]
  · simp [hx hx']

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open scoped ContDiff
variable {h g : ℝ → ℝ}

lemma smooth_form (gh : ContDiff ℝ ∞ g) (gc : HasCompactSupport g)
    (gs : tsupport g ⊆ interval) : IsFormDomain g := by
  have gz (x : ℝ) (hx : x ∉ interval) : g x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hy => hx (gs hy))
  refine ⟨gh.continuous.memLp_of_hasCompactSupport gc, Eventually.of_forall gz, ?_⟩
  obtain ⟨L, hl⟩ := gh.lipschitzWith_of_hasCompactSupport gc (by simp)
  obtain ⟨M, hm⟩ := gc.exists_bound_of_continuous gh.continuous
  let B : ℝ := (L : ℝ)^2 + (M + M)^2
  let k := fun t : ℝ => B * (1 + t ^ 2)⁻¹
  have hi : Integrable k := integrable_inv_one_add_sq.const_mul _
  have hk (t : ℝ) : 0 ≤ k t := by unfold k B; positivity
  have hb (x y : ℝ) : (g x - g y)^2 / (x - y)^2 ≤ k (y - x) := by
    by_cases hxy : x - y = 0
    · rw [hxy, zero_pow (by decide : 2 ≠ 0), div_zero]
      exact hk _
    have h1 := hl.dist_le_mul x y
    simp only [Real.dist_eq] at h1
    have h2 := (norm_sub_le (g x) (g y)).trans (add_le_add (hm x) (hm y))
    rw [Real.norm_eq_abs] at h2
    have e1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have e2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [mul_pow, sq_abs, sq_abs] at e1
    rw [sq_abs] at e2
    unfold k B
    rw [← div_eq_mul_inv, sub_sq_comm y x, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right e2 (sq_nonneg (x - y))]
  let a := interval.indicator (fun _ => (1 : ℝ))
  have ai : Integrable a := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
    exact integrableOn_const (by simp [Real.volume_Ioo])
  let F := fun z : ℝ × ℝ => a z.1 * k (z.2 - z.1)
  have fi : Integrable F (volume.prod volume) :=
    (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable (ai.mul_prod hi)
  have fn (z : ℝ × ℝ) : 0 ≤ F z :=
    mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (hk _)
  refine (fi.add fi.swap).mono' ?_ (Eventually.of_forall fun z => ?_)
  · have := gh.continuous
    apply Measurable.aestronglyMeasurable
    fun_prop
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply, Function.comp_apply]
    by_cases h1 : z.1 ∈ interval
    · apply le_add_of_le_of_nonneg _ (fn _)
      simpa only [F, a, indicator_of_mem h1, one_mul] using hb z.1 z.2
    by_cases h2 : z.2 ∈ interval
    · apply le_add_of_nonneg_of_le (fn _) _
      rw [sub_sq_comm (g z.1), sub_sq_comm z.1]
      simpa only [F, a, Prod.fst_swap, Prod.snd_swap, indicator_of_mem h2, one_mul]
        using hb z.2 z.1
    · simpa only [gz _ h1, gz _ h2, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
        using add_nonneg (fn z) (fn z.swap)

lemma weak_to_pv {l : ℝ} (hc : Continuous h) (hs : ContDiffOn ℝ 2 h interval)
    (hw : IsWeakEigenfunction h l) :
    ∀ x ∈ interval, Tendsto (truncatedOperator h x) (𝓝[>] 0) (𝓝 (l * h x)) := by
  let f := fun x => principal h x - l * h x
  have ho : IsOpen interval := isOpen_Ioo
  have hp := pv_cont hc hs hw.1
  have hf : ContinuousOn f interval := hp.sub (continuous_const.mul hc).continuousOn
  have ha : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ interval → f x = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.locallyIntegrableOn ho.measurableSet)
    intro g gh gc gs
    have gd := smooth_form gh gc gs
    have gz : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ tsupport g → g x = 0 :=
      Eventually.of_forall fun _ hx => image_eq_zero_of_notMem_tsupport hx
    have eq := hw.2 g gd
    rw [test_identity hc hs hw.1 gd gc gs gz, wholePair g hw.1] at eq
    have hi : Integrable (fun x => principal h x * g x) := by
      have hi' := ((hp.mono gs).mul gh.continuous.continuousOn).integrableOn_compact
        (μ := volume) gc
      refine (hi'.integrable_indicator gc.measurableSet).congr ?_
      filter_upwards [gz] with x hx
      by_cases hx' : x ∈ tsupport g
      · exact indicator_of_mem hx' _
      · simp [hx', hx hx']
    have hj : Integrable (fun x => h x * g x) := hw.1.1.integrable_mul gd.1
    simp only [f, smul_eq_mul, mul_comm (g _), sub_mul, mul_assoc]
    rw [integral_sub hi (hj.const_mul _), integral_const_mul, eq, sub_self]
  have he : EqOn f (fun _ => 0) interval :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' ho.measurableSet).mpr ha) ho hf
      continuous_const.continuousOn
  intro x hx
  rw [← sub_eq_zero.mp (he hx : principal h x - l * h x = 0)]
  exact pv_limit hc hs hw.1 hx

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def zoom (r : ℝ) (h : ℝ → ℝ) (x : ℝ) := h (r * x)

lemma scale_slope (h : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (z : ℝ × ℝ) :
    slopePair (zoom r h) z = r * slopePair h (r • z) := by
  change (h (r * z.1) - h (r * z.2)) / (z.1 - z.2) =
    r * ((h (r * z.1) - h (r * z.2)) / (r * z.1 - r * z.2))
  rw [← mul_sub, ← mul_div_assoc, mul_div_mul_left _ _ hr.ne']

lemma scale_energy (h g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ z, slopePair (zoom r h) z * slopePair (zoom r g) z) =
    ∫ z, slopePair h z * slopePair g z := by
  let f := fun z => slopePair h z * slopePair g z
  have e (z : ℝ × ℝ) :
      slopePair (zoom r h) z * slopePair (zoom r g) z = r ^ 2 * f (r • z) := by
    rw [scale_slope h hr, scale_slope g hr]
    unfold f
    ring
  simp_rw [e]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume f r (hR := hr.le)]
  have dim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [dim, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

variable {h g : ℝ → ℝ}

lemma scale_integrable (hd : IsFormDomain h) {r : ℝ} (hr : 0 < r) :
    Integrable fun z => slopePair (zoom r h) z ^ 2 := by
  have hi := ((slopeLp hd).integrable_sq.comp_smul hr.ne').const_mul (r ^ 2)
  simp_rw [scale_slope h hr, mul_pow]
  exact hi

lemma shrink_zero (gd : IsFormDomain g) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Icc (-r) r → zoom r⁻¹ g x = 0 := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hr.ne')).ae gd.2.1]
    with x hx
  intro hxi
  apply hx
  intro hi
  apply hxi
  change -1 < r⁻¹ * x ∧ r⁻¹ * x < 1 at hi
  rw [lt_inv_mul_iff₀ hr, inv_mul_lt_iff₀ hr] at hi
  simpa [mem_Icc] using And.intro hi.1.le hi.2.le

lemma shrink_domain (gd : IsFormDomain g) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    IsFormDomain (zoom r⁻¹ g) := by
  have hi := gd.1.integrable_sq.comp_mul_left' (inv_ne_zero hr.ne')
  have hm := ((formL1 gd).comp_mul_left' (inv_ne_zero hr.ne')).aestronglyMeasurable
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hi, ?_, ?_⟩
  · filter_upwards [shrink_zero gd hr] with x hx
    exact fun hn => hx fun hx' => hn ⟨lt_of_lt_of_le (neg_lt_neg hr1) hx'.1,
      lt_of_le_of_lt hx'.2 hr1⟩
  · simpa only [slopePair, div_pow] using scale_integrable gd (inv_pos.mpr hr)

lemma scale_identity {r l : ℝ} (hr : 0 < r)
    (he : energy h (zoom r⁻¹ g) = l * ∫ x, h x * zoom r⁻¹ g x) :
    energy (zoom r h) g = l * (r * ∫ x, zoom r h x * g x) := by
  have hz : zoom r (zoom r⁻¹ g) = g := by
    ext x
    simp [zoom, inv_mul_cancel_left₀ hr.ne']
  have e := scale_energy h (zoom r⁻¹ g) hr
  rw [hz] at e
  rw [energy_pair, e, ← energy_pair, he]
  have hi := Measure.integral_comp_inv_smul_of_nonneg volume (fun x => zoom r h x * g x) hr.le
  simpa only [zoom, smul_eq_mul, mul_inv_cancel_left₀ hr.ne', Module.finrank_self, pow_one]
    using congrArg (l * ·) hi

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

lemma pairing_limit {a : ℝ → ℝ × ℝ → ℝ} {b : ℝ × ℝ → ℝ}
    (ha : ∀ᶠ r in 𝓝 (1 : ℝ), MemLp (a r) 2 volume)
    (hb : MemLp b 2 volume)
    (hs : ∀ᶠ r in 𝓝 (1 : ℝ), (∫ z, a r z ^ 2) = ∫ z, a 1 z ^ 2)
    (hc : ∀ z, ContinuousAt (fun r => a r z) 1) :
    Tendsto (fun r => ∫ z, a r z * b z) (𝓝 1) (𝓝 (∫ z, a 1 z * b z)) := by
  let D := fun r z => a r z ^ 2 + b z ^ 2
  let F := fun r z => a r z * b z
  let U := fun r z => min (2 * D 1 z) (D r z + D 1 z - |F r z - F 1 z|)
  have di (r) (h : MemLp (a r) 2 volume) : Integrable (D r) :=
    h.integrable_sq.add hb.integrable_sq
  have fi (r) (h : MemLp (a r) 2 volume) : Integrable (F r) := h.integrable_mul hb
  have h1 := ha.self_of_nhds
  have bd : Integrable (fun z => 2 * D 1 z) := (di 1 h1).const_mul _
  have ub (r z) : ‖U r z‖ ≤ 2 * D 1 z := by
    have hp : 0 ≤ U r z := by
      unfold U D F
      apply le_min (by positivity)
      rw [sub_nonneg, abs_le]
      constructor <;> nlinarith [sq_nonneg (a r z + b z), sq_nonneg (a r z - b z),
        sq_nonneg (a 1 z + b z), sq_nonneg (a 1 z - b z)]
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    exact min_le_left _ _
  have ui (r) (h : MemLp (a r) 2 volume) : Integrable (U r) := by
    apply bd.mono' _ (Eventually.of_forall (ub r))
    have hm := ((di r h).add (di 1 h1)).sub (((fi r h).sub (fi 1 h1)).abs)
    exact (bd.aemeasurable.min hm.aemeasurable).aestronglyMeasurable
  have hu : Tendsto (fun r => ∫ z, U r z) (𝓝 1) (𝓝 (∫ z, 2 * D 1 z)) := by
    apply tendsto_integral_filter_of_dominated_convergence _ _ _ bd
    · filter_upwards with z
      have c : ContinuousAt (fun r => U r z) 1 := by
        unfold U D F
        have := hc z
        fun_prop
      simpa only [U, sub_self, abs_zero, sub_zero, ← two_mul, min_self] using c.tendsto
    · exact ha.mono fun r h => (ui r h).aestronglyMeasurable
    · exact Eventually.of_forall fun r => Eventually.of_forall (ub r)
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  have hh := tendsto_const_nhds.sub hu (a := ∫ z, 2 * D 1 z)
  rw [sub_self] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [ha, hs] with r hr he
  have de : (∫ z, D r z) = ∫ z, D 1 z := by
    unfold D
    rw [integral_add hr.integrable_sq hb.integrable_sq, he,
      integral_add h1.integrable_sq hb.integrable_sq]
  have le : (∫ z, U r z) ≤ ∫ z, D r z + D 1 z - |F r z - F 1 z| :=
    integral_mono (ui r hr)
      (((di r hr).add (di 1 h1)).sub ((fi r hr).sub (fi 1 h1)).abs) fun z => min_le_right _ _
  have iD : Integrable fun z => D r z + D 1 z := (di r hr).add (di 1 h1)
  have iF : Integrable fun z => |F r z - F 1 z| := ((fi r hr).sub (fi 1 h1)).abs
  rw [integral_sub iD iF,
    integral_add (di r hr) (di 1 h1), de] at le
  change ‖(∫ z, F r z) - ∫ z, F 1 z‖ ≤ _
  rw [← integral_sub (fi r hr) (fi 1 h1), integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  linarith

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {h g : ℝ → ℝ} {l : ℝ}

lemma energy_zoom (hc : Continuous h) (hd : IsFormDomain h) (gd : IsFormDomain g) :
    Tendsto (fun r => energy (zoom r h) g) (𝓝 1) (𝓝 (energy h g)) := by
  let a := fun r => slopePair (zoom r h)
  have he : a 1 = slopePair h := by
    have ez : zoom 1 h = h := by ext x; simp [zoom]
    simp [a, ez]
  have ha : ∀ᶠ r in 𝓝 (1 : ℝ), MemLp (a r) 2 volume := by
    filter_upwards [eventually_gt_nhds zero_lt_one] with r hr
    have hm : Measurable (a r) := by unfold a slopePair zoom; fun_prop
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (scale_integrable hd hr)
  have hs : ∀ᶠ r in 𝓝 (1 : ℝ), (∫ z, a r z ^ 2) = ∫ z, a 1 z ^ 2 := by
    filter_upwards [eventually_gt_nhds zero_lt_one] with r hr
    rw [he]
    simp only [sq]
    exact scale_energy h h hr
  have ca (z) : ContinuousAt (fun r => a r z) 1 := by
    unfold a slopePair zoom
    exact Continuous.continuousAt (Continuous.div_const (by fun_prop) _)
  have ht := pairing_limit ha (slopeLp gd) hs ca
  rw [he] at ht
  simp_rw [energy_pair]
  exact ht.div_const _

lemma pairing_zoom (hc : Continuous h) (hd : IsFormDomain h) (gd : IsFormDomain g) :
    Tendsto (fun r => ∫ x, zoom r h x * g x) (𝓝 1) (𝓝 (∫ x, h x * g x)) := by
  obtain ⟨M, _, hb⟩ := formBound hc hd
  apply tendsto_integral_filter_of_dominated_convergence (fun x => M * |g x|)
  · refine Eventually.of_forall fun r => AEStronglyMeasurable.mul ?_ gd.1.aestronglyMeasurable
    exact (show Continuous (zoom r h) by unfold zoom; fun_prop).aestronglyMeasurable
  · refine Eventually.of_forall fun r => Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
  · exact (formL1 gd).abs.const_mul _
  · filter_upwards with x
    simpa only [one_mul, zoom] using
      ((show Continuous (fun r : ℝ => h (r * x)) by fun_prop).tendsto 1).mul_const (g x)

lemma pv_to_weak (hc : Continuous h) (hs : ContDiffOn ℝ 2 h interval)
    (hd : IsFormDomain h) (hp : ∀ x ∈ interval,
      Tendsto (truncatedOperator h x) (𝓝[>] 0) (𝓝 (l * h x))) :
    IsWeakEigenfunction h l := by
  refine ⟨hd, fun g gd => ?_⟩
  rw [wholePair g hd]
  have lhs := (energy_zoom hc hd gd).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have rhs := (tendsto_id.mul (pairing_zoom hc hd gd)).const_mul l
  rw [one_mul] at rhs
  apply tendsto_nhds_unique lhs
  apply (rhs.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds] with r hr1 hr
  have hi : Icc (-r) r ⊆ interval := fun _ hx =>
    ⟨lt_of_lt_of_le (neg_lt_neg hr1) hx.1, lt_of_le_of_lt hx.2 hr1⟩
  exact (scale_identity hr (test_equation hc hs hd hp (shrink_domain gd hr hr1)
    isCompact_Icc hi (shrink_zero gd hr))).symm

theorem weak_iff_pointwise (h : ℝ → ℝ) (l : ℝ) (hc : Continuous h)
    (hs : ContDiffOn ℝ 2 h interval) (hd : IsFormDomain h) :
    IsWeakEigenfunction h l ↔ ∀ x ∈ interval,
      Tendsto (truncatedOperator h x) (𝓝[>] 0) (𝓝 (l * h x)) :=
  ⟨weak_to_pv hc hs, pv_to_weak hc hs hd⟩

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {h g : ℝ → ℝ} {l : ℝ}

lemma energy_pos (hc : Continuous h) (hn : h ≠ 0) (hd : IsFormDomain h) : 0 < energy h h := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  change h x ≠ 0 at hx
  have hw : h 1 = 0 := outside hc hd 1 (by simp [interval])
  let U := {z : ℝ × ℝ | h z.1 ≠ h z.2}
  have ho : IsOpen U := isOpen_ne_fun (hc.comp continuous_fst) (hc.comp continuous_snd)
  have hu : U.Nonempty := ⟨(x, 1), show h x ≠ h 1 by rwa [hw]⟩
  rw [energy_pair]
  apply div_pos _ (by positivity)
  simp_rw [← sq]
  apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) (slopeLp hd).integrable_sq).mpr
  refine (ho.measure_pos volume hu).trans_le (measure_mono ?_)
  intro z hz
  change h z.1 ≠ h z.2 at hz
  have hxy : z.1 ≠ z.2 := fun he => hz (congrArg h he)
  exact pow_ne_zero 2 (div_ne_zero (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hxy))

lemma weak_pos (hc : Continuous h) (hn : h ≠ 0) (hw : IsWeakEigenfunction h l) : 0 < l := by
  have hp := energy_pos hc hn hw.1
  rw [hw.2 h hw.1] at hp
  exact pos_of_mul_pos_left hp (integral_nonneg fun x => mul_self_nonneg (h x))

lemma odd_orthogonal (hd : IsFormDomain h) (he : ∀ x, h (-x) = h x)
    (go : ∀ x, g (-x) = -g x) :
    (∫ x in interval, h x * g x) = 0 := by
  rw [wholePair _ hd]
  have e := integral_neg_eq_self (fun x => h x * g x) volume
  simp only [he, go, mul_neg, integral_neg] at e
  linarith

lemma weak_difference (hh : IsWeakEigenfunction h l) (hg : IsWeakEigenfunction g l)
    (c : ℝ) : IsWeakEigenfunction (fun x => h x - c * g x) l := by
  have he (z : ℝ × ℝ) : slopePair (fun x => h x - c * g x) z =
      slopePair h z - c * slopePair g z := by
    unfold slopePair
    ring
  have hd : IsFormDomain (fun x => h x - c * g x) := by
    refine ⟨hh.1.1.sub (hg.1.1.const_mul c), ?_, ?_⟩
    · filter_upwards [hh.1.2.1, hg.1.2.1] with x hx gx
      intro hn
      simp [hx hn, gx hn]
    · have hm : MemLp (slopePair (fun x => h x - c * g x)) 2 volume := by
        rw [funext he]
        exact (slopeLp hh.1).sub ((slopeLp hg.1).const_mul c)
      simpa only [slopePair, div_pow] using hm.integrable_sq
  refine ⟨hd, fun k hk => ?_⟩
  have hh' := hh.2 k hk
  have hg' := hg.2 k hk
  rw [wholePair k hh.1, energy_pair] at hh'
  rw [wholePair k hg.1, energy_pair] at hg'
  rw [wholePair k hd, energy_pair]
  have i1 : Integrable (fun z => slopePair h z * slopePair k z) :=
    (slopeLp hh.1).integrable_mul (slopeLp hk)
  have i2 : Integrable (fun z => slopePair g z * slopePair k z) :=
    (slopeLp hg.1).integrable_mul (slopeLp hk)
  have i3 : Integrable (fun x => h x * k x) := hh.1.1.integrable_mul hk.1
  have i4 : Integrable (fun x => g x * k x) := hg.1.1.integrable_mul hk.1
  simp_rw [he, sub_mul, mul_assoc]
  rw [integral_sub i1 (i2.const_mul c), integral_sub i3 (i4.const_mul c),
    integral_const_mul, integral_const_mul, sub_div, mul_div_assoc, hh', hg']
  ring

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {v : ℕ → ℝ} {u : ℕ → ℝ → ℝ}

def Modes (v : ℕ → ℝ) (u : ℕ → ℝ → ℝ) : Prop :=
  ∀ j, Continuous (u j) ∧ ContDiffOn ℝ 2 (u j) interval ∧
    (∀ x, u j (-x) = if j % 2 = 0 then u j x else -u j x) ∧
    IsWeakEigenfunction (u j) (v j) ∧ (∫ x in interval, u j x * u j x) = 1

def SeparatesEven (u : ℕ → ℝ → ℝ) : Prop :=
  ∀ (h : ℝ → ℝ) (l : ℝ), Continuous h → (∀ x, h (-x) = h x) →
    h ≠ 0 → IsWeakEigenfunction h l → ∃ j, (∫ x in interval, h x * u j x) ≠ 0

lemma modes_ortho (hm : Modes v u) (hv : StrictMono v) (j k : ℕ) :
    (∫ x in interval, u j x * u k x) = if j = k then 1 else 0 := by
  split
  next h => subst k; exact (hm j).2.2.2.2
  next h => exact weak_orthogonal (hm j).2.2.2.1 (hm k).2.2.2.1 (hv.injective.ne h)

lemma modes_pos (hm : Modes v u) (j : ℕ) : 0 < v j := by
  refine weak_pos (hm j).1 ?_ (hm j).2.2.2.1
  intro he
  have ht := (hm j).2.2.2.2
  simp [he] at ht

lemma difference_orthogonal {h g : ℝ → ℝ} (hd : IsFormDomain h) (gd : IsFormDomain g)
    (hg : (∫ x in interval, g x * g x) = 1) (c : ℝ)
    (hc : (∫ x in interval, h x * g x) = c) :
    (∫ x in interval, (h x - c * g x) * g x) = 0 := by
  have i : IntegrableOn (fun x => h x * g x) interval :=
    (hd.1.integrable_mul gd.1).integrableOn
  have k : IntegrableOn (fun x => g x * g x) interval :=
    (gd.1.integrable_mul gd.1).integrableOn
  simp_rw [sub_mul, mul_assoc]
  rw [integral_sub i (k.const_mul _), integral_const_mul, hc, hg, mul_one, sub_self]

lemma classify (hm : Modes v u) (hv : StrictMono v) (hs : SeparatesEven u)
    (h : ℝ → ℝ) (l : ℝ) (hc : Continuous h) (he : ∀ x, h (-x) = h x)
    (hn : h ≠ 0) (hw : IsWeakEigenfunction h l) :
    ∃ (j : ℕ) (c : ℝ), j % 2 = 0 ∧ l = v j ∧ c ≠ 0 ∧ ∀ x, h x = c * u j x := by
  obtain ⟨j, hj⟩ := hs h l hc he hn hw
  obtain ⟨hjc, _, hjp, hjw, hjn⟩ := hm j
  have hje : j % 2 = 0 := by
    by_contra hodd
    exact hj (odd_orthogonal hw.1 he fun x => by rw [hjp x, if_neg hodd])
  have hl : l = v j := by
    by_contra hne
    exact hj (weak_orthogonal hw hjw hne)
  subst l
  let c := ∫ x in interval, h x * u j x
  let d := fun x => h x - c * u j x
  have hd : d = 0 := by
    by_contra hne
    have dc : Continuous d := hc.sub (continuous_const.mul hjc)
    have de (x) : d (-x) = d x := by simp only [d, he x, hjp x, if_pos hje]
    have dw : IsWeakEigenfunction d (v j) := weak_difference hw hjw c
    obtain ⟨k, hk⟩ := hs d (v j) dc de hne dw
    have hkj : j = k := by
      by_contra hk'
      exact hk (weak_orthogonal dw (hm k).2.2.2.1 (hv.injective.ne hk'))
    subst k
    exact hk (difference_orthogonal hw.1 hjw.1 hjn c rfl)
  exact ⟨j, c, hje, rfl, hj, fun x => sub_eq_zero.mp (congrFun hd x)⟩

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def center (j : ℕ) := ((j : ℝ) + 1) * Real.pi / 2 - Real.pi / 8

def Windows (v : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, (j : ℝ) * Real.pi / 2 ≤ v j ∧ v j < ((j : ℝ) + 1) * Real.pi / 2

def Nearby (v : ℕ → ℝ) : Prop :=
  ∃ A : ℝ, ∀ᶠ j : ℕ in atTop, ∃ k : ℕ, |v k - center j| ≤ A / ((j : ℝ) + 1)

variable {v : ℕ → ℝ}

lemma windows_lt (hw : Windows v) {j k : ℕ} (h : j < k) :
    v j < ((j : ℝ) + 1) * Real.pi / 2 ∧ ((j : ℝ) + 1) * Real.pi / 2 ≤ v k := by
  have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
  exact ⟨(hw j).2, le_trans (by gcongr) (hw k).1⟩

lemma windows_mono (hw : Windows v) : StrictMono v :=
  fun _ _ h => (windows_lt hw h).1.trans_le (windows_lt hw h).2

lemma unique_near (hw : Windows v) {j k : ℕ} (he : |v k - center j| < Real.pi / 8) :
    k = j := by
  rw [abs_lt, center] at he
  rcases lt_trichotomy k j with h | h | h
  · have h' : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    have hb : v k < (j : ℝ) * Real.pi / 2 := lt_of_lt_of_le (hw k).2 (by gcongr)
    linarith [Real.pi_pos]
  · exact h
  · linarith [(windows_lt hw h).2]

lemma near_eventual (hw : Windows v) (hn : Nearby v) :
    ∃ A : ℝ, ∀ᶠ j : ℕ in atTop, |v j - center j| ≤ A / ((j : ℝ) + 1) := by
  obtain ⟨A, hA⟩ := hn
  have ht : Tendsto (fun j : ℕ => A / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine ⟨A, ?_⟩
  filter_upwards [hA, ht.eventually (gt_mem_nhds (by positivity : 0 < Real.pi / 8))]
    with j hj hsmall
  obtain ⟨k, hk⟩ := hj
  rw [unique_near hw (hk.trans_lt hsmall)] at hk
  exact hk

lemma all_indices (hw : Windows v) (hn : Nearby v) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, |v j - center j| ≤ C / ((j : ℝ) + 1) := by
  obtain ⟨A, hA⟩ := near_eventual hw hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 hA
  let f (j : ℕ) := |v j - center j| * ((j : ℝ) + 1)
  obtain ⟨B, hb⟩ := ((finite_Iio N).image f).bddAbove
  refine ⟨max 1 (max A B), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun j => ?_⟩
  rw [le_div_iff₀ (by positivity : 0 < (j : ℝ) + 1)]
  apply le_trans _ (le_max_right _ _)
  rcases lt_or_ge j N with hj | hj
  · exact le_trans (hb (mem_image_of_mem f hj)) (le_max_right _ _)
  · exact le_trans ((le_div_iff₀ (by positivity : 0 < (j : ℝ) + 1)).mp (hN j hj))
      (le_max_left _ _)

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

theorem of_resolution {v : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hm : Modes v u) (hs : SeparatesEven u) (hw : Windows v) (hn : Nearby v) :
    type_of% @OMA.S_mo_433746.main := by
  obtain ⟨C, hC, herr⟩ := all_indices hw hn
  have hv := windows_mono hw
  refine ⟨weak_iff_pointwise, v, u, C, hC, hv, modes_pos hm, herr, ?_,
    modes_ortho hm hv, classify hm hv hs⟩
  intro j
  obtain ⟨hc, hd, hp, he, _⟩ := hm j
  exact ⟨hc, hd, outside hc he.1, hp, he, weak_to_pv hc hd he⟩

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def row (h : ℝ → ℝ) (x : ℝ) := ∫ y, slopePair h (x,y) ^ 2

def seminormSq (h : ℝ → ℝ) := ∫ z, slopePair h z ^ 2

variable {h g : ℝ → ℝ}

lemma row_pos (h : ℝ → ℝ) (x : ℝ) : 0 ≤ row h x := integral_nonneg fun _ => sq_nonneg _

lemma row_int (hd : IsFormDomain h) : Integrable (row h) :=
  Integrable.integral_prod_left (μ := volume) (ν := volume) (slopeLp hd).integrable_sq

lemma row_total (hd : IsFormDomain h) : (∫ x, row h x) = seminormSq h :=
  (integral_prod (μ := volume) (ν := volume) _ (slopeLp hd).integrable_sq).symm

lemma good_rows (hd : IsFormDomain h) :
    ∀ᵐ x ∂(volume : Measure ℝ), Integrable fun y => slopePair h (x,y) ^ 2 :=
  Integrable.prod_right_ae (μ := volume) (ν := volume) (slopeLp hd).integrable_sq

lemma slope_est (h : ℝ → ℝ) (x y D : ℝ) (hxy : |x - y| ≤ D) :
    (h x - h y) ^ 2 ≤ D ^ 2 * slopePair h (x,y) ^ 2 := by
  by_cases e : x = y
  · subst y
    simp [slopePair]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hxy 2
  rw [sq_abs] at hsq
  apply le_trans _ (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
  change _ ≤ (x - y)^2 * ((h x - h y) / (x - y))^2
  rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr e))]

lemma coercive (hd : IsFormDomain h) :
    (∫ x, h x ^ 2) ≤ 16 * seminormSq h := by
  rw [← row_total hd, ← integral_const_mul]
  apply integral_mono_ae hd.1.integrable_sq ((row_int hd).const_mul _)
  filter_upwards [hd.2.1, good_rows hd] with x hx hi
  by_cases hxi : x ∈ interval
  · have hlow := hxi.1
    have k := hxi.2
    have hu := setIntegral_le_integral (s := Icc (2 : ℝ) 3) hi
      (Eventually.of_forall fun _ => sq_nonneg _)
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 16))
    rw [← integral_const_mul]
    have eq : (∫ _ : ℝ in Icc 2 3, (h x) ^ 2) = (h x) ^ 2 := by
      rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
      norm_num
    rw [← eq]
    refine integral_mono_ae ?_ ?_ ?_
    · exact integrableOn_const (by simp)
    · exact (hi.const_mul _).integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hd.2.1] with y hy hz
    have hh := hz (by intro h'; linarith [hy.1, h'.2])
    have he := slope_est h x y 4 (abs_le.mpr (by constructor <;> linarith [hy.1, hy.2]))
    rw [hh, sub_zero] at he
    norm_num at he
    exact he
  · rw [hx hxi]
    exact le_trans (by norm_num : (0 : ℝ)^2 ≤ 0) (mul_nonneg (by norm_num) (row_pos _ _))

lemma domain_sub (hd : IsFormDomain h) (gd : IsFormDomain g) : IsFormDomain (h - g) := by
  refine ⟨hd.1.sub gd.1, ?_, ?_⟩
  · filter_upwards [hd.2.1, gd.2.1] with x hx gx
    intro hn
    simp [hx hn, gx hn]
  · have he : slopePair (h - g) = slopePair h - slopePair g := by
      ext z
      simp only [slopePair, Pi.sub_apply]
      ring
    have hi : MemLp (slopePair (h - g)) 2 volume := he.symm ▸ (slopeLp hd).sub (slopeLp gd)
    simpa only [slopePair, div_pow] using hi.integrable_sq

lemma seminorm_sub (hd : IsFormDomain h) (gd : IsFormDomain g) :
    seminormSq (h - g) ≤ 2 * (seminormSq h + seminormSq g) := by
  unfold seminormSq
  rw [← integral_add (slopeLp hd).integrable_sq (slopeLp gd).integrable_sq, ← integral_const_mul]
  apply integral_mono (slopeLp (domain_sub hd gd)).integrable_sq
    (((slopeLp hd).integrable_sq.add (slopeLp gd).integrable_sq).const_mul _)
  intro z
  have he : slopePair (h - g) z = slopePair h z - slopePair g z := by
    simp only [slopePair, Pi.sub_apply]
    ring
  change slopePair (h - g) z ^ 2 ≤ 2 * (slopePair h z ^ 2 + slopePair g z ^ 2)
  rw [he]
  nlinarith [sq_nonneg (slopePair h z + slopePair g z)]

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def cell (r c : ℝ) := Icc (c - r) (c + r)
def mass (h : ℝ → ℝ) (r c : ℝ) := ∫ y in cell r c, h y

variable {h : ℝ → ℝ} {r x c : ℝ}

lemma cell_volume (hr : 0 < r) (c : ℝ) :
    (volume : Measure ℝ).real (cell r c) = 2 * r := by
  rw [cell, Real.volume_real_Icc, max_eq_left (by linarith)]
  ring

lemma mass_bound (hd : IsFormDomain h) (hr : 0 < r) (c : ℝ) :
    |mass h r c| ≤ 2 * r + 16 * seminormSq h := by
  have hi : IntegrableOn (fun _ => (1 : ℝ)) (cell r c) := integrableOn_const (by simp [cell])
  have hu : (∫ y in cell r c, h y ^ 2) ≤ 16 * seminormSq h :=
    (setIntegral_le_integral hd.1.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)).trans
      (coercive hd)
  unfold mass
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have le : (∫ y in cell r c, ‖h y‖) ≤ ∫ y in cell r c, 1 + h y ^ 2 := by
    refine integral_mono (formL1 hd).norm.integrableOn (hi.add hd.1.integrable_sq.integrableOn) ?_
    intro y
    change ‖h y‖ ≤ 1 + h y ^ 2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (h y - 1), sq_nonneg (h y + 1)]
  rw [integral_add hi hd.1.integrable_sq.integrableOn, setIntegral_const, cell_volume hr,
    smul_eq_mul, mul_one] at le
  exact le.trans (add_le_add_right hu _)

lemma cell_estimate (hd : IsFormDomain h) (hr : 0 < r)
    (hi : Integrable fun y => slopePair h (x,y) ^ 2)
    (hx : x ∈ Metric.ball c r) (hm : |mass h r c| ≤ r ^ 2) :
    h x ^ 2 ≤ 4 * r * row h x + r ^ 2 := by
  have h1 : IntegrableOn (fun _ => h x ^ 2) (cell r c) := integrableOn_const (by simp [cell])
  have h2 : IntegrableOn (fun y => 2 * h x * h y) (cell r c) :=
    ((formL1 hd).const_mul _).integrableOn
  have he : (∫ y in cell r c, h x ^ 2 - 2 * h x * h y) ≤ (2*r)^2 * row h x := by
    have hu := setIntegral_le_integral (s := cell r c) hi (Eventually.of_forall fun _ => sq_nonneg _)
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
    rw [← integral_const_mul]
    refine integral_mono_ae ?_ ?_ ?_
    · exact h1.sub h2
    · exact (hi.const_mul _).integrableOn
    filter_upwards [ae_restrict_mem (show MeasurableSet (cell r c) from measurableSet_Icc)]
      with y hy
    have hy' : c - r ≤ y ∧ y ≤ c + r := hy
    have hx' := abs_lt.mp (show |x - c| < r by simpa [Metric.mem_ball, Real.dist_eq] using hx)
    have hb := slope_est h x y (2*r) (abs_le.mpr (by constructor <;> linarith))
    nlinarith [sq_nonneg (h y)]
  rw [integral_sub h1 h2, setIntegral_const, cell_volume hr, smul_eq_mul, integral_const_mul] at he
  have hm' := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at hm'
  change 2 * r * (h x ^ 2) - 2 * h x * mass h r c ≤ _ at he
  have ha := mul_le_mul_of_nonneg_left he hr.le
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  nlinarith only [ha, hm', sq_nonneg (r * h x - mass h r c)]

lemma cell_control (hd : IsFormDomain h) (hr : 0 < r)
    (hm : ∀ x ∈ interval, ∃ c, x ∈ Metric.ball c r ∧ |mass h r c| ≤ r ^ 2) :
    (∫ x, h x ^ 2) ≤ 4 * r * seminormSq h + 2 * r ^ 2 := by
  have hi : IntegrableOn (fun _ => r ^ 2) interval := integrableOn_const (by simp [interval])
  have h1 : Integrable (fun x => 4 * r * row h x) := (row_int hd).const_mul _
  have h2 : Integrable (interval.indicator fun _ => r ^ 2) :=
    hi.integrable_indicator measurableSet_Ioo
  have ht : (∫ x, 4 * r * row h x + interval.indicator (fun _ => r ^ 2) x) =
      4 * r * seminormSq h + 2 * r ^ 2 := by
    rw [integral_add h1 h2, integral_const_mul, row_total hd, integral_indicator
      (show MeasurableSet interval from measurableSet_Ioo), setIntegral_const, smul_eq_mul]
    norm_num [interval, Real.volume_real_Ioo]
  rw [← ht]
  refine integral_mono_ae hd.1.integrable_sq (h1.add h2) ?_
  filter_upwards [good_rows hd, hd.2.1] with x hx hz
  by_cases hx' : x ∈ interval
  · obtain ⟨c, hc, hc'⟩ := hm x hx'
    rw [indicator_of_mem hx']
    exact cell_estimate hd hr hx hc hc'
  · rw [indicator_of_notMem hx', hz hx']
    have := row_pos h x
    simp only [add_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

lemma finite_cells (n : ℕ) :
    ∃ t : Finset ℝ, ∀ x ∈ interval, ∃ c ∈ t, x ∈ Metric.ball c (radius n) := by
  obtain ⟨t, _, ht⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).elim_nhds_subcover
    (fun x => Metric.ball x (radius n)) (fun x _ => Metric.ball_mem_nhds _ (radius_pos _))
  refine ⟨t, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := mem_iUnion.mp (ht (Ioo_subset_Icc_self hx))
  obtain ⟨hct, hcx⟩ := mem_iUnion.mp hc
  exact ⟨c, hct, hcx⟩

def net (n : ℕ) := (finite_cells n).choose

lemma net_covers (n : ℕ) (x : ℝ) (hx : x ∈ interval) :
    ∃ c : ↥(net n), x ∈ Metric.ball (c : ℝ) (radius n) := by
  obtain ⟨c, hc, hy⟩ := (finite_cells n).choose_spec x hx
  exact ⟨⟨c,hc⟩,hy⟩

variable {u : ℕ → ℝ → ℝ} {M : ℝ}

lemma mass_subseq (hd : ∀ i, IsFormDomain (u i)) (hb : ∀ i, seminormSq (u i) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, ∀ c : ↥(net n),
      CauchySeq (fun i => mass (u (φ i)) (radius n) c) := by
  let I := Σ n : ℕ, ↥(net n)
  let f := fun i (z : I) => mass (u i) (radius z.1) z.2
  let B := fun z : I => 2 * radius z.1 + 16 * M
  have hk : IsCompact (univ.pi fun z : I => Icc (-B z) (B z)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hf (i) : f i ∈ univ.pi fun z : I => Icc (-B z) (B z) := by
    intro z _
    apply abs_le.mp
    exact (mass_bound (hd i) (radius_pos z.1) z.2).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (hb i) (by norm_num)) _)
  obtain ⟨a, _, φ, hφ, ht⟩ := hk.tendsto_subseq hf
  refine ⟨φ, hφ, fun n c => ?_⟩
  exact (tendsto_pi_nhds.mp ht ⟨n,c⟩).cauchySeq

lemma cell_cauchy (hd : ∀ i, IsFormDomain (u i))
    (n : ℕ) (hc : ∀ c : ↥(net n), CauchySeq (fun i => mass (u i) (radius n) c)) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ x ∈ interval, ∃ c,
      x ∈ Metric.ball c (radius n) ∧ |mass (u i - u j) (radius n) c| ≤ radius n ^ 2 := by
  have he : ∀ᶠ N : ℕ in atTop, ∀ c : ↥(net n), ∀ i ≥ N, ∀ j ≥ N,
      dist (mass (u i) (radius n) c) (mass (u j) (radius n) c) < radius n ^ 2 := by
    apply eventually_all.mpr
    intro c
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hc c) _ (sq_pos_of_pos (radius_pos n))
    filter_upwards [eventually_ge_atTop N] with m hm
    exact fun i hi j hj => hN i (hm.trans hi) j (hm.trans hj)
  obtain ⟨N,hN⟩ := he.exists
  refine ⟨N, fun i hi j hj x hx => ?_⟩
  obtain ⟨c, hxc⟩ := net_covers n x hx
  refine ⟨c, hxc, ?_⟩
  have ht := (hN c i hi j hj).le
  rw [Real.dist_eq] at ht
  unfold mass
  simp only [Pi.sub_apply]
  rw [integral_sub (formL1 (hd i)).integrableOn (formL1 (hd j)).integrableOn]
  exact ht

theorem compact_form (hd : ∀ i, IsFormDomain (u i)) (hb : ∀ i, seminormSq (u i) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ i ≥ N, ∀ j ≥ N, (∫ x, (u (φ i) x - u (φ j) x)^2) < ε := by
  obtain ⟨φ, hφ, hc⟩ := mass_subseq hd hb
  refine ⟨φ, hφ, fun ε hε => ?_⟩
  have ht : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Tendsto (fun n => 4 * radius n * (2 * (M + M)) + 2 * radius n ^ 2)
      atTop (𝓝 0) := by
    simpa using ((ht.const_mul 4).mul_const (2 * (M + M))).add ((ht.pow 2).const_mul 2)
  obtain ⟨n, hn⟩ := (ht'.eventually (gt_mem_nhds hε)).exists
  obtain ⟨N, hN⟩ := cell_cauchy (fun i => hd (φ i)) n (hc n)
  refine ⟨N, fun i hi j hj => ?_⟩
  have hd' := domain_sub (hd (φ i)) (hd (φ j))
  have hb' := (seminorm_sub (hd (φ i)) (hd (φ j))).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hb _) (hb _)) (by norm_num))
  apply lt_of_le_of_lt (cell_control hd' (radius_pos n) (hN i hi j hj))
  exact lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left hb'
    (mul_nonneg (by norm_num) (radius_pos n).le)) _) hn

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

abbrev BaseSpace := Lp ℝ 2 (volume : Measure ℝ)
abbrev PairSpace := Lp ℝ 2 (volume : Measure (ℝ × ℝ))

def Realizes (s : PairSpace) (f : BaseSpace) : Prop :=
  (∀ᵐ x ∂(volume : Measure ℝ), x ∉ interval → f x = 0) ∧
  s =ᵐ[volume] slopePair f

variable {s t : PairSpace} {f g : BaseSpace}

lemma ae_slope {h k : ℝ → ℝ} (he : h =ᵐ[volume] k) :
    slopePair h =ᵐ[volume] slopePair k := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae he] with z hx hy
  simp only [slopePair, hx, hy]

lemma Realizes.domain (hf : Realizes s f) : IsFormDomain f := by
  refine ⟨Lp.memLp f, hf.1, ?_⟩
  have hm := MemLp.ae_eq hf.2 (Lp.memLp s)
  simpa only [slopePair, div_pow] using hm.integrable_sq

lemma Realizes.zero : Realizes 0 0 := by
  constructor
  · filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
    exact fun _ => hx
  · refine (Lp.coeFn_zero _ _ _).trans (EventuallyEq.trans ?_
      (ae_slope (Lp.coeFn_zero ℝ 2 (volume : Measure ℝ))).symm)
    filter_upwards with z
    simp [slopePair]

lemma Realizes.add (hf : Realizes s f) (hg : Realizes t g) : Realizes (s + t) (f + g) := by
  constructor
  · filter_upwards [hf.1, hg.1, Lp.coeFn_add f g] with x hx hy he
    intro hn
    simp only [he, Pi.add_apply, hx hn, hy hn, add_zero]
  · refine (Lp.coeFn_add s t).trans (EventuallyEq.trans ?_ (ae_slope (Lp.coeFn_add f g)).symm)
    filter_upwards [hf.2, hg.2] with z hx hy
    simp only [Pi.add_apply, hx, hy, slopePair]
    ring

lemma Realizes.smul (hf : Realizes s f) (c : ℝ) : Realizes (c • s) (c • f) := by
  constructor
  · filter_upwards [hf.1, Lp.coeFn_smul c f] with x hx he
    intro hn
    simp only [he, Pi.smul_apply, hx hn, smul_zero]
  · refine (Lp.coeFn_smul c s).trans (EventuallyEq.trans ?_ (ae_slope (Lp.coeFn_smul c f)).symm)
    filter_upwards [hf.2] with z hx
    simp only [Pi.smul_apply, smul_eq_mul, hx, slopePair]
    ring

lemma lp_square {X : Type} [MeasurableSpace X] {μ : Measure X} (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, sq]

lemma Realizes.norm_sq (hf : Realizes s f) : ‖s‖ ^ 2 = seminormSq f := by
  rw [lp_square]
  exact integral_congr_ae (hf.2.mono fun _ hx => congrArg (· ^ 2) hx)

lemma Realizes.bound (hf : Realizes s f) : ‖f‖ ≤ 4 * ‖s‖ := by
  have hb := coercive hf.domain
  rw [← hf.norm_sq, ← lp_square f] at hb
  nlinarith [norm_nonneg s, norm_nonneg f]

lemma Realizes.unique (hf : Realizes s f) (hg : Realizes s g) : f = g := by
  have hh := (hf.add (hg.smul (-1))).bound
  simp only [neg_one_smul, ← sub_eq_add_neg, sub_self, norm_zero, mul_zero] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

def graph : Submodule ℝ PairSpace where
  carrier := {s | ∃ f : BaseSpace, Realizes s f}
  zero_mem' := ⟨0, Realizes.zero⟩
  add_mem' := by
    rintro _ _ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f + g, Realizes.add hf hg⟩
  smul_mem' := by
    rintro c _ ⟨f, hf⟩
    exact ⟨c • f, Realizes.smul hf c⟩

def recover (s : graph) : BaseSpace := Classical.choose s.property

lemma recover_spec (s : graph) : Realizes s.val (recover s) := Classical.choose_spec s.property

def inclusion : graph →L[ℝ] BaseSpace :=
  LinearMap.mkContinuous
    ({ toFun := recover
       map_add' := fun x y => (recover_spec (x + y)).unique ((recover_spec x).add (recover_spec y))
       map_smul' := fun c x => (recover_spec (c • x)).unique ((recover_spec x).smul c) } :
      graph →ₗ[ℝ] BaseSpace) 4 (fun x => (recover_spec x).bound)

lemma inclusion_spec (x : graph) : Realizes x.val (inclusion x) := recover_spec x

lemma inclusion_inj : Function.Injective inclusion := by
  intro x y h
  have he := (inclusion_spec x).2
  rw [h] at he
  exact Subtype.ext (Lp.ext (he.trans (inclusion_spec y).2.symm))

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

lemma closed_relation {s : ℕ → PairSpace} {f : ℕ → BaseSpace} {x : PairSpace} {y : BaseSpace}
    (he : ∀ n, Realizes (s n) (f n)) (hs : Tendsto s atTop (𝓝 x)) (hf : Tendsto f atTop (𝓝 y)) :
    Realizes x y := by
  obtain ⟨φ, hφ, hy⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hx⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hs.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  constructor
  · have hz := ae_all_iff.mpr fun i => (he i).1
    filter_upwards [hy, hz] with a ha hb
    intro hn
    exact tendsto_nhds_unique ha (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => (hb (φ i) hn).symm))
  · have hz := ae_all_iff.mpr fun i => (he i).2
    filter_upwards [hx, hz, Measure.quasiMeasurePreserving_fst.ae hy,
      Measure.quasiMeasurePreserving_snd.ae hy] with z h1 h2 h3 h4
    apply tendsto_nhds_unique h1
    apply (((h3.sub h4).div_const (z.1 - z.2)).comp hψ.tendsto_atTop).congr'
    exact Eventually.of_forall fun i => (h2 (φ (ψ i))).symm

lemma graph_closed : IsClosed (graph : Set PairSpace) := by
  apply IsSeqClosed.isClosed
  intro u x hu hx
  let v : ℕ → graph := fun i => ⟨u i, hu i⟩
  have hv : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    exact (Metric.cauchySeq_iff (u := u)).mp hx.cauchySeq
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (inclusion.uniformContinuous.comp_cauchySeq hv)
  exact ⟨y, closed_relation (fun i => inclusion_spec (v i)) hx hy⟩

instance graph_complete : CompleteSpace graph := IsClosed.completeSpace_coe (hs := graph_closed)

lemma dist_formula (f g : BaseSpace) :
    dist f g ^ 2 = ∫ x, (f x - g x)^2 := by
  rw [dist_eq_norm, lp_square]
  exact integral_congr_ae ((Lp.coeFn_sub f g).mono fun _ hx => congrArg (· ^ 2) hx)

lemma inclusion_subseq (u : ℕ → graph) (hu : ∀ i, u i ∈ Metric.closedBall 0 1) :
    ∃ a : BaseSpace, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun i => inclusion (u (φ i))) atTop (𝓝 a) := by
  have hb (i) : seminormSq (inclusion (u i)) ≤ 1 := by
    rw [← (inclusion_spec (u i)).norm_sq]
    have hh : ‖(u i).val‖ ≤ 1 := by
      change ‖u i‖ ≤ 1
      simpa only [Metric.mem_closedBall, dist_zero_right] using hu i
    exact pow_le_one₀ (norm_nonneg _) hh
  obtain ⟨φ, hφ, hc⟩ := compact_form (fun i => (inclusion_spec (u i)).domain) hb
  have hseq : CauchySeq (fun i => inclusion (u (φ i))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc _ (sq_pos_of_pos hε)
    refine ⟨N, fun i hi j hj => ?_⟩
    have h := hN i hi j hj
    rw [← dist_formula] at h
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hseq
  exact ⟨a, φ, hφ, ha⟩

lemma inclusion_compact : IsCompactOperator inclusion := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall inclusion.toLinearMap zero_lt_one).mpr
  apply isCompact_iff_isSeqCompact.mpr
  intro u hu
  have h (i : ℕ) : ∃ x : graph, x ∈ Metric.closedBall 0 1 ∧ dist (inclusion x) (u i) < radius i := by
    obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp (hu i) _ (radius_pos i)
    exact ⟨x, hx, by rw [dist_comm]; exact hd⟩
  choose v hv hvu using h
  obtain ⟨a, φ, hφ, ht⟩ := inclusion_subseq v hv
  have hr : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : Tendsto (u ∘ φ) atTop (𝓝 a) := ht.congr_dist
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hr.comp hφ.tendsto_atTop)
      (fun _ => dist_nonneg) (fun i => (hvu (φ i)).le))
  exact ⟨a, isClosed_closure.mem_of_tendsto ha (Eventually.of_forall fun i => hu (φ i)), φ, hφ, ha⟩

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open ContinuousLinearMap
open scoped InnerProductSpace

def inverseForm : graph →L[ℝ] graph :=
  (2 * Real.pi) • ((adjoint inclusion).comp inclusion)

lemma inverse_compact : IsCompactOperator inverseForm :=
  (inclusion_compact.clm_comp (adjoint inclusion)).smul (2 * Real.pi)

lemma scalar_inner (a : ℝ) (x y : graph) :
    inner ℝ (a • x) y = a * inner ℝ x y :=
  real_inner_smul_left x y a

lemma inverse_inner (x y : graph) :
    inner ℝ (inverseForm x) y = 2 * Real.pi * inner ℝ (inclusion x) (inclusion y) := by
  change inner ℝ ((2 * Real.pi) • adjoint inclusion (inclusion x)) y = _
  rw [scalar_inner, adjoint_inner_left]

lemma inverse_symmetric : inverseForm.toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (inverseForm x) y = inner ℝ x (inverseForm y)
  erw [real_inner_comm (inverseForm y) x, inverse_inner, inverse_inner,
    real_inner_comm (inclusion x) (inclusion y)]

lemma inverse_selfAdjoint : IsSelfAdjoint inverseForm :=
  isSelfAdjoint_iff_isSymmetric.mpr inverse_symmetric

lemma inverse_positive {x : graph} (hx : x ≠ 0) : 0 < inner ℝ (inverseForm x) x := by
  rw [inverse_inner]
  have hn : inclusion x ≠ 0 := fun he => hx (inclusion_inj (he.trans (map_zero inclusion).symm))
  exact mul_pos (by positivity) (real_inner_self_pos.mpr hn)

lemma total_eigenspaces :
    (⨆ μ : ℝ, Module.End.eigenspace inverseForm.toLinearMap μ)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot inverse_compact inverse_symmetric

lemma finite_modes (μ : ℝ) (hμ : μ ≠ 0) :
    FiniteDimensional ℝ (Module.End.eigenspace inverseForm.toLinearMap μ) :=
  ContinuousLinearMap.finite_dimensional_eigenspace inverse_compact μ hμ

variable {h g : ℝ → ℝ} {x y : graph}

def liftForm (hd : IsFormDomain h) : graph :=
  ⟨(slopeLp hd).toLp _, hd.1.toLp h,
    by
      filter_upwards [hd.1.coeFn_toLp, hd.2.1] with a ha hb
      exact fun hn => ha.trans (hb hn),
    (slopeLp hd).coeFn_toLp.trans (ae_slope hd.1.coeFn_toLp).symm⟩

lemma lift_spec (hd : IsFormDomain h) : inclusion (liftForm hd) =ᵐ[volume] h := by
  have he : inclusion (liftForm hd) = hd.1.toLp h := by
    refine (inclusion_spec (liftForm hd)).unique ⟨?_, ?_⟩
    · filter_upwards [hd.1.coeFn_toLp, hd.2.1] with a ha hb
      exact fun hn => ha.trans (hb hn)
    · exact (slopeLp hd).coeFn_toLp.trans (ae_slope hd.1.coeFn_toLp).symm
  rw [he]
  exact hd.1.coeFn_toLp

lemma graph_energy (hx : inclusion x =ᵐ[volume] h) (hy : inclusion y =ᵐ[volume] g) :
    energy h g = inner ℝ x y / (2 * Real.pi) := by
  rw [energy_pair, graph.coe_inner, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [(inclusion_spec x).2.trans (ae_slope hx),
    (inclusion_spec y).2.trans (ae_slope hy)] with z h1 h2
  rw [Real.inner_apply, h1, h2]

lemma graph_pair (hd : IsFormDomain h)
    (hx : inclusion x =ᵐ[volume] h) (hy : inclusion y =ᵐ[volume] g) :
    (∫ a in interval, h a * g a) = inner ℝ (inclusion x) (inclusion y) := by
  rw [wholePair _ hd, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx, hy] with a h1 h2
  rw [Real.inner_apply, h1, h2]

lemma weak_operator (hd : IsFormDomain h) (hx : inclusion x =ᵐ[volume] h) (l : ℝ) :
    IsWeakEigenfunction h l ↔ x = l • inverseForm x := by
  constructor
  · intro hw
    apply ext_inner_right ℝ
    intro y
    have he := hw.2 _ (inclusion_spec y).domain
    rw [graph_energy hx (EventuallyEq.rfl (f := ⇑(inclusion y))),
      graph_pair hd hx (EventuallyEq.rfl (f := ⇑(inclusion y))),
      div_eq_iff (by positivity : 2 * Real.pi ≠ 0)] at he
    rw [he, scalar_inner, inverse_inner]
    ring
  · refine fun he => ⟨hd, fun g gd => ?_⟩
    rw [graph_energy hx (lift_spec gd), graph_pair hd hx (lift_spec gd),
      div_eq_iff (by positivity : 2 * Real.pi ≠ 0)]
    have he' : inner ℝ x (liftForm gd) = l * inner ℝ (inverseForm x) (liftForm gd) :=
      (congrArg (fun t => inner ℝ t (liftForm gd)) he).trans (scalar_inner _ _ _)
    rw [he', inverse_inner]
    ring

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open scoped InnerProductSpace ContDiff

lemma detects (x : graph) (hx : x ≠ 0) :
    ∃ μ : ℝ, ∃ y : graph, inverseForm y = μ • y ∧ inner ℝ y x ≠ 0 := by
  by_contra! he
  apply hx
  apply (Submodule.mem_bot ℝ).mp
  rw [← total_eigenspaces, ← Submodule.iInf_orthogonal]
  refine (Submodule.mem_iInf _).mpr fun μ => ?_
  rw [Submodule.mem_orthogonal]
  exact fun y hy => he μ y (Module.End.mem_eigenspace_iff.mp hy)

lemma spectral_pos {μ : ℝ} {y : graph} (hy : y ≠ 0) (he : inverseForm y = μ • y) : 0 < μ := by
  have hh := inverse_positive hy
  rw [he, scalar_inner] at hh
  exact pos_of_mul_pos_left hh (real_inner_self_pos.mpr hy).le

lemma spectral_weak {μ : ℝ} {y : graph} (hy : y ≠ 0) (he : inverseForm y = μ • y) :
    IsWeakEigenfunction (inclusion y) μ⁻¹ := by
  rw [weak_operator (inclusion_spec y).domain
    (EventuallyEq.rfl (f := ⇑(inclusion y))), he, inv_smul_smul₀ (spectral_pos hy he).ne']

lemma lift_nonzero {h : ℝ → ℝ} (hc : Continuous h) (hn : h ≠ 0) (hd : IsFormDomain h) :
    liftForm hd ≠ 0 := by
  intro hz
  have hh := (lift_spec hd).symm
  rw [hz, map_zero] at hh
  exact hn (Measure.eq_of_ae_eq (hh.trans (Lp.coeFn_zero ℝ 2 volume)) hc continuous_const)

theorem weak_spectral_detection {h : ℝ → ℝ} (hc : Continuous h)
    (hn : h ≠ 0) (hd : IsFormDomain h) :
    ∃ l : ℝ, 0 < l ∧ ∃ g : ℝ → ℝ, IsWeakEigenfunction g l ∧
      (∫ x in interval, h x * g x) ≠ 0 := by
  obtain ⟨μ, y, he, hh⟩ := detects _ (lift_nonzero hc hn hd)
  have hy : y ≠ 0 := fun hy => hh (by rw [hy, inner_zero_left])
  have hp := spectral_pos hy he
  refine ⟨μ⁻¹, inv_pos.mpr hp, inclusion y, spectral_weak hy he, ?_⟩
  rw [graph_pair hd (lift_spec hd) (EventuallyEq.rfl (f := ⇑(inclusion y)))]
  intro hz
  have hu := inverse_inner y (liftForm hd)
  rw [he, scalar_inner, real_inner_comm (inclusion (liftForm hd)), hz, mul_zero] at hu
  exact hh ((mul_eq_zero.mp hu).resolve_left hp.ne')

theorem exists_weak_mode :
    ∃ l : ℝ, 0 < l ∧ ∃ g : ℝ → ℝ, IsWeakEigenfunction g l ∧ g ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  have bs : tsupport ⇑b ⊆ interval := by
    rw [b.tsupport_eq]
    intro x hx
    have h : |x| ≤ 1/2 := by simpa [b, Metric.mem_closedBall] using hx
    exact abs_lt.mp (lt_of_le_of_lt h (by norm_num))
  have bd := smooth_form b.contDiff b.hasCompactSupport bs
  have bn : ⇑b ≠ (0 : ℝ → ℝ) := by
    intro h
    have he : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    rw [h] at he
    exact zero_ne_one he
  obtain ⟨l, hl, g, hg, hn⟩ := weak_spectral_detection (show ContDiff ℝ ∞ ⇑b from b.contDiff).continuous bn bd
  exact ⟨l, hl, g, hg, fun hz => hn (by simp [hz])⟩

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open scoped ContDiff
variable {h g : ℝ → ℝ} {l s : ℝ}

def reflect (h : ℝ → ℝ) (x : ℝ) := h (-x)

lemma reflect_domain (hd : IsFormDomain h) : IsFormDomain (reflect h) := by
  refine ⟨hd.1.comp_measurePreserving (Measure.measurePreserving_neg volume), ?_, ?_⟩
  · filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hd.2.1]
      with x hx
    intro hn
    apply hx
    intro h'
    exact hn ⟨by linarith [h'.2], by linarith [h'.1]⟩
  · have hi := hd.2.2.comp_neg
    simpa only [Prod.fst_neg, Prod.snd_neg, neg_sub_neg, sub_sq_comm _ _, reflect] using hi

lemma reflect_energy (h g : ℝ → ℝ) : energy (reflect h) g = energy h (reflect g) := by
  unfold energy
  rw [← integral_neg_eq_self (fun z : ℝ × ℝ =>
    (reflect h z.1 - reflect h z.2) * (g z.1 - g z.2) / (z.1 - z.2) ^ 2)]
  simp only [Prod.fst_neg, Prod.snd_neg, reflect, neg_neg, neg_sub_neg]
  simp_rw [sub_sq_comm]

lemma reflect_weak (hw : IsWeakEigenfunction h l) : IsWeakEigenfunction (reflect h) l := by
  refine ⟨reflect_domain hw.1, fun g gd => ?_⟩
  rw [reflect_energy, hw.2 _ (reflect_domain gd), wholePair _ hw.1,
    wholePair _ (reflect_domain hw.1), ← integral_neg_eq_self (fun x => h x * reflect g x)]
  simp only [reflect, neg_neg]

def symmPart (s : ℝ) (g : ℝ → ℝ) (x : ℝ) := g x - (-s) * reflect g x

lemma part_parity (hs : s ^ 2 = 1) (g : ℝ → ℝ) (x : ℝ) :
    symmPart s g (-x) = s * symmPart s g x := by
  simp only [symmPart, reflect, neg_neg]
  linear_combination -g (-x) * hs

lemma part_pair (hs : s ^ 2 = 1) (hd : IsFormDomain h) (gd : IsFormDomain g)
    (hp : ∀ x, h (-x) = s * h x) :
    (∫ x in interval, h x * symmPart s g x) = 2 * ∫ x in interval, h x * g x := by
  rw [wholePair _ hd, wholePair _ hd]
  have hi : Integrable (fun x => h x * g x) := hd.1.integrable_mul gd.1
  have hj : Integrable (fun x => h x * reflect g x) := hd.1.integrable_mul (reflect_domain gd).1
  have he : (∫ x, h x * reflect g x) = s * ∫ x, h x * g x := by
    rw [← integral_neg_eq_self (fun x => h x * reflect g x)]
    simp only [reflect, hp, neg_neg, mul_assoc, integral_const_mul]
  have eq (x : ℝ) : h x * symmPart s g x = h x * g x - -s * (h x * reflect g x) := by
    unfold symmPart
    ring
  simp_rw [eq]
  rw [integral_sub hi (hj.const_mul _), integral_const_mul, he]
  linear_combination (∫ x, h x * g x) * hs

lemma parity_test (s : ℝ) (hs : s ^ 2 = 1) :
    ∃ h : ℝ → ℝ, Continuous h ∧ h ≠ 0 ∧ IsFormDomain h ∧ ∀ x, h (-x) = s * h x := by
  let b : ContDiffBump (1/2 : ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  have bs : tsupport ⇑b ⊆ interval := by
    rw [b.tsupport_eq]
    intro x hx
    have he : |x - 1/2| ≤ 1/4 := by simpa only [Metric.mem_closedBall, Real.dist_eq] using hx
    rw [abs_le] at he
    constructor <;> linarith
  have bd := smooth_form b.contDiff b.hasCompactSupport bs
  have hc : Continuous ⇑b := (show ContDiff ℝ ∞ ⇑b from b.contDiff).continuous
  have hd : IsFormDomain (fun x => -s * reflect b x) := by
    have hi := reflect_domain bd
    refine ⟨hi.1.const_mul _, ?_, ?_⟩
    · filter_upwards [hi.2.1] with x hx
      exact fun hn => by rw [hx hn, mul_zero]
    · simp_rw [← mul_sub, mul_pow, mul_div_assoc]
      exact hi.2.2.const_mul _
  refine ⟨symmPart s b, hc.sub (continuous_const.mul (hc.comp continuous_neg)), ?_,
    domain_sub bd hd, part_parity hs _⟩
  intro he
  have h1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have h2 : b (-(1/2)) = 0 := b.zero_of_le_dist (by norm_num [Real.dist_eq, b])
  have hv := congrFun he (1/2)
  simp only [symmPart, reflect, h1, h2, mul_zero, sub_zero, Pi.zero_apply] at hv
  exact one_ne_zero hv

theorem parity_mode (s : ℝ) (hs : s ^ 2 = 1) :
    ∃ l : ℝ, 0 < l ∧ ∃ g : ℝ → ℝ, IsWeakEigenfunction g l ∧
      (∀ x, g (-x) = s * g x) ∧ ¬g =ᵐ[volume] 0 := by
  obtain ⟨h,hc,hn,hd,hp⟩ := parity_test s hs
  obtain ⟨l,hl,g,hg,hne⟩ := weak_spectral_detection hc hn hd
  refine ⟨l, hl, symmPart s g, weak_difference hg (reflect_weak hg) (-s),
    part_parity hs _, ?_⟩
  intro hz
  have he : (∫ x in interval, h x * symmPart s g x) = 0 := by
    rw [wholePair _ hd]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hz] with x hx
    rw [hx, Pi.zero_apply, mul_zero]
  rw [part_pair hs hd hg.1 hp] at he
  exact hne (by linarith)

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {s : ℝ} {x y : graph} {f g : ℝ → ℝ}

def HasSign (s : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ᵐ a ∂(volume : Measure ℝ), f (-a) = s * f a

lemma HasSign.transfer (hf : HasSign s f) (he : f =ᵐ[volume] g) : HasSign s g := by
  filter_upwards [hf, he, (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae he]
    with a h1 h2 h3
  rw [← h3, ← h2, h1]

def sector (s : ℝ) : Submodule ℝ graph where
  carrier := {x | HasSign s (inclusion x)}
  zero_mem' := by
    rw [mem_ofPred, map_zero]
    exact HasSign.transfer (f := 0) (by simp [HasSign]) (Lp.coeFn_zero _ _ _).symm
  add_mem' := by
    intro x y hx hy
    rw [mem_ofPred, map_add]
    apply HasSign.transfer _ (Lp.coeFn_add _ _).symm
    filter_upwards [show HasSign s (inclusion x) from hx, show HasSign s (inclusion y) from hy]
      with a ha hb
    simp only [Pi.add_apply, ha, hb, mul_add]
  smul_mem' := by
    intro c x hx
    rw [mem_ofPred, map_smul]
    apply HasSign.transfer _ (Lp.coeFn_smul _ _).symm
    filter_upwards [show HasSign s (inclusion x) from hx] with a ha
    simp only [Pi.smul_apply, smul_eq_mul, ha]
    ring

lemma sector_lift (hd : IsFormDomain f) (hp : ∀ a, f (-a) = s * f a) :
    liftForm hd ∈ sector s :=
  HasSign.transfer (ae_of_all _ hp) (lift_spec hd).symm

lemma sign_inner (hx : x ∈ sector s) (hy : y ∈ sector (-s)) (hs : s ^ 2 = 1) :
    inner ℝ (inclusion x) (inclusion y) = 0 := by
  let p := fun a => inclusion x a * inclusion y a
  have he : (fun a => p (-a)) =ᵐ[volume] fun a => -p a := by
    filter_upwards [show HasSign s (inclusion x) from hx,
      show HasSign (-s) (inclusion y) from hy] with a ha hb
    dsimp only [p]
    rw [ha, hb]
    linear_combination -(inclusion x a * inclusion y a) * hs
  have hh := integral_congr_ae he
  rw [integral_neg_eq_self, integral_neg] at hh
  rw [L2.inner_def]
  simp only [Real.inner_apply]
  change (∫ a, p a) = 0
  linarith

lemma sector_detects (hs : s ^ 2 = 1) (hx : x ∈ sector s) (hn : x ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ y ∈ sector s, inverseForm y = μ • y ∧
      inner ℝ (inclusion x) (inclusion y) ≠ 0 := by
  obtain ⟨μ, z, he, hz⟩ := detects x hn
  have zn : z ≠ 0 := fun e => hz (by rw [e, inner_zero_left])
  have hμ := spectral_pos zn he
  have hw := spectral_weak zn he
  have hd : IsWeakEigenfunction (symmPart s (inclusion z)) μ⁻¹ :=
    weak_difference hw (reflect_weak hw) (-s)
  let y := liftForm hd.1
  have hy : inverseForm y = μ • y := by
    have ho := (weak_operator hd.1 (lift_spec hd.1) _).mp hd
    change y = μ⁻¹ • inverseForm y at ho
    exact ((congrArg (μ • ·) ho).trans (smul_inv_smul₀ hμ.ne' _)).symm
  refine ⟨μ, hμ, y, sector_lift _ (part_parity hs _), hy, ?_⟩
  have hsign : HasSign s (inclusion x) := hx
  have hr : (∫ a, inclusion x a * reflect (inclusion z) a) =
      s * ∫ a, inclusion x a * inclusion z a := by
    rw [← integral_neg_eq_self (fun a => inclusion x a * reflect (inclusion z) a),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hsign] with a ha
    simp only [reflect, neg_neg, ha, mul_assoc]
  have e1 := (inclusion_spec x).domain
  have i : Integrable (fun a => inclusion x a * inclusion z a) := e1.1.integrable_mul hw.1.1
  have k : Integrable (fun a => inclusion x a * reflect (inclusion z) a) :=
    e1.1.integrable_mul (reflect_domain hw.1).1
  have eq : inner ℝ (inclusion x) (inclusion y) = 2 * inner ℝ (inclusion x) (inclusion z) := by
    rw [← graph_pair e1 EventuallyEq.rfl (lift_spec hd.1),
      ← graph_pair e1 EventuallyEq.rfl (EventuallyEq.rfl (f := ⇑(inclusion z))),
      wholePair _ e1, wholePair _ e1]
    have hmul (a : ℝ) : inclusion x a * symmPart s (inclusion z) a =
        inclusion x a * inclusion z a - -s * (inclusion x a * reflect (inclusion z) a) := by
      unfold symmPart
      ring
    simp_rw [hmul]
    rw [integral_sub i (k.const_mul _), integral_const_mul, hr]
    linear_combination (∫ a, inclusion x a * inclusion z a) * hs
  intro h
  have hu := inverse_inner z x
  rw [he, scalar_inner, real_inner_comm (inclusion x)] at hu
  apply hz
  exact (mul_eq_zero.mp (show μ * inner ℝ z x = 0 by
    rw [hu, show inner ℝ (inclusion x) (inclusion z) = 0 by linarith, mul_zero])).resolve_left hμ.ne'

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open scoped ContDiff

lemma signed_bump {s r : ℝ} (hs : s ^ 2 = 1) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ x : sector s, inclusion x.val ≠ 0 ∧
      ∀ᵐ a ∂(volume : Measure ℝ), inclusion x.val a ≠ 0 → r/4 < |a| ∧ |a| < r := by
  let b : ContDiffBump (r/2) := ⟨r/8, r/4, by positivity, by linarith⟩
  have bs : tsupport ⇑b ⊆ interval := by
    rw [b.tsupport_eq]
    intro a ha
    have he : |a - r/2| ≤ r/4 := by simpa only [Metric.mem_closedBall, Real.dist_eq] using ha
    rw [abs_le] at he
    constructor <;> linarith
  have bd := smooth_form b.contDiff b.hasCompactSupport bs
  have hc : Continuous ⇑b := (show ContDiff ℝ ∞ ⇑b from b.contDiff).continuous
  have hd : IsFormDomain (fun a => -s * reflect b a) := by
    have hi := reflect_domain bd
    refine ⟨hi.1.const_mul _, ?_, ?_⟩
    · filter_upwards [hi.2.1] with a ha
      exact fun hn => by rw [ha hn, mul_zero]
    · simp_rw [← mul_sub, mul_pow, mul_div_assoc]
      exact hi.2.2.const_mul _
  have dh : IsFormDomain (symmPart s b) := domain_sub bd hd
  have hn : symmPart s b ≠ 0 := by
    intro he
    have h1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    have h2 : b (-(r/2)) = 0 := b.zero_of_le_dist (by
      rw [Real.dist_eq]
      exact le_trans (show b.rOut ≤ -(-(r/2) - r/2) by dsimp [b]; linarith) (neg_le_abs _))
    have hv := congrFun he (r/2)
    simp only [symmPart, reflect, h1, h2, mul_zero, sub_zero, Pi.zero_apply] at hv
    exact one_ne_zero hv
  refine ⟨⟨liftForm dh, sector_lift _ (part_parity hs _)⟩, ?_, ?_⟩
  · intro he
    apply lift_nonzero (hc.sub (continuous_const.mul (hc.comp continuous_neg))) hn dh
    exact inclusion_inj (he.trans (map_zero inclusion).symm)
  · have supp (a) (ha : b a ≠ 0) : r/4 < |a| ∧ |a| < r := by
      have hb : |a - r/2| < r/4 := by
        rw [← Real.dist_eq]
        exact lt_of_not_ge fun h => ha (b.zero_of_le_dist h)
      rw [abs_lt] at hb
      rw [abs_of_pos (by linarith : 0 < a)]
      constructor <;> linarith
    filter_upwards [lift_spec dh] with a ha
    rw [ha]
    intro h
    by_cases e : b a = 0
    · have e' : b (-a) ≠ 0 := fun h' => h (by simp [symmPart, reflect, e, h'])
      simpa only [abs_neg] using supp (-a) e'
    exact supp a e

theorem sector_infinite {s : ℝ} (hs : s ^ 2 = 1) :
    ¬FiniteDimensional ℝ (sector s) := by
  let r (n : ℕ) := (1/4 : ℝ)^n
  choose x hx hp using fun n => signed_bump hs (show 0 < r n by unfold r; positivity)
    (show r n ≤ 1 by exact pow_le_one₀ (by norm_num) (by norm_num))
  have orth (i j : ℕ) (h : i < j) :
      inner ℝ (inclusion (x i).val) (inclusion (x j).val) = 0 := by
    have hr : r j ≤ r i / 4 := by
      have he : r j ≤ r (i+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
      simpa only [r, pow_succ, div_eq_mul_inv, one_mul] using he
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hp i, hp j] with a hi hj
    rw [Real.inner_apply, mul_eq_zero]
    by_contra! hn
    linarith [(hi hn.1).1, (hj hn.2).2]
  let J := inclusion.toLinearMap.comp (sector s).subtype
  have hli : LinearIndependent ℝ (J ∘ x) := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero hx
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact orth i j h
    · rw [real_inner_comm]
      exact orth j i h
  intro hfin
  have := (LinearIndependent.of_comp J hli).finite
  exact _root_.not_finite ℕ

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746


lemma finite_large {ι : Type} (b : ι → graph) (μ : ι → ℝ)
    (ho : Orthonormal ℝ b) (he : ∀ i, inverseForm (b i) = μ i • b i)
    {r : ℝ} (hr : 0 < r) : {i | r ≤ μ i}.Finite := by
  obtain ⟨K, hk, hsub⟩ := inverse_compact.image_closedBall_subset_compact 1
  obtain ⟨t, _, ht, hcov⟩ := hk.finite_cover_balls (show 0 < r/2 by positivity)
  have cover (i : ι) : ∃ a ∈ t, dist (inverseForm (b i)) a < r/2 := by
    have hi : b i ∈ Metric.closedBall (0 : graph) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, ho.1 i]
    have hh := hcov (hsub (mem_image_of_mem _ hi))
    obtain ⟨a, ha⟩ := mem_iUnion.mp hh
    obtain ⟨hat, hdist⟩ := mem_iUnion.mp ha
    exact ⟨a, hat, hdist⟩
  choose a ha hd using cover
  apply ht.of_injOn (f := a) (fun i _ => ha i)
  intro i hi j _ hij
  by_contra hne
  have hdist : dist (inverseForm (b i)) (inverseForm (b j)) < r := by
    apply lt_of_le_of_lt (dist_triangle _ (a j) _)
    rw [← hij, dist_comm (a i), hij]
    have hj := hd i
    rw [hij] at hj
    linarith [hd j]
  rw [dist_eq_norm] at hdist
  have hb := real_inner_le_norm (inverseForm (b i) - inverseForm (b j)) (b i)
  rw [inner_sub_left, he i, he j, scalar_inner, scalar_inner, ho.inner_eq_zero (Ne.symm hne),
    real_inner_self_eq_norm_sq, ho.1 i, one_pow, mul_one, mul_zero, sub_zero, mul_one] at hb
  rw [he i, he j] at hdist
  exact (not_lt_of_ge (show r ≤ μ i from hi)) (hb.trans_lt hdist)

lemma enumerate_key {ι : Type} [Infinite ι] {β : Type} [LinearOrder β]
    (key : ι → β) (hinj : Function.Injective key)
    (hfin : ∀ i, {j | key j ≤ key i}.Finite) :
    ∃ e : ℕ ≃ ι, Monotone (key ∘ e) := by
  let rank (i : ι) := {j | key j ≤ key i}.ncard
  have lt (i j : ι) (h : key i < key j) : rank i < rank j := by
    apply ncard_lt_ncard _ (hfin j)
    refine ⟨fun k hk => le_trans hk h.le, fun hsub => ?_⟩
    exact h.not_ge (hsub (show j ∈ {k | key k ≤ key j} from le_rfl))
  have inj : Function.Injective rank := by
    intro i j h
    apply hinj
    rcases lt_trichotomy (key i) (key j) with h' | h' | h'
    · exact False.elim ((lt i j h').ne h)
    · exact h'
    · exact False.elim ((lt j i h').ne h.symm)
  let g := Equiv.ofInjective rank inj
  have : Infinite (range rank) := Infinite.of_injective g g.injective
  let p := Nat.Subtype.orderIsoOfNat (range rank)
  let e := p.toEquiv.trans g.symm
  have he (n : ℕ) : rank (e n) = (p n).val :=
    congrArg Subtype.val (g.apply_symm_apply (p n))
  refine ⟨e, fun i j hij => le_of_not_gt fun h => ?_⟩
  have hh := lt (e j) (e i) h
  rw [he, he] at hh
  exact (not_lt_of_ge (show (p i).val ≤ (p j).val from p.monotone hij)) hh

lemma order_modes {ι : Type} [Infinite ι] (b : ι → graph) (μ : ι → ℝ)
    (number : ι → ℕ) (hinj : ∀ i j, μ i = μ j → number i = number j → i = j)
    (ho : Orthonormal ℝ b) (he : ∀ i, inverseForm (b i) = μ i • b i) :
    ∃ e : ℕ ≃ ι, Antitone (μ ∘ e) := by
  let key (i : ι) := toLex (-μ i, number i)
  have inj : Function.Injective key := by
    intro i j h
    simp only [key, toLex_inj, Prod.mk.injEq, neg_inj] at h
    exact hinj i j h.1 h.2
  have rev (i j : ι) (h : key i ≤ key j) : μ j ≤ μ i := by
    rcases Prod.Lex.le_iff.mp h with h' | h'
    · exact neg_le_neg_iff.mp h'.le
    · exact neg_le_neg_iff.mp h'.1.le
  have hf (i : ι) : {j | key j ≤ key i}.Finite :=
    (finite_large b μ ho he (spectral_pos (ho.ne_zero i) (he i))).subset fun j hj => rev j i hj
  obtain ⟨e, h⟩ := enumerate_key key inj hf
  exact ⟨e, fun _ _ hij => rev _ _ (h hij)⟩

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {s : ℝ}

def fiber (s : ℝ) (μ : {r : ℝ // 0 < r}) : Submodule ℝ graph :=
  sector s ⊓ Module.End.eigenspace inverseForm.toLinearMap μ.val

instance finite_fiber (s : ℝ) (μ : {r : ℝ // 0 < r}) :
    FiniteDimensional ℝ (fiber s μ) := by
  have := finite_modes μ.val μ.property.ne'
  exact Submodule.finiteDimensional_of_le (show fiber s μ ≤
    Module.End.eigenspace inverseForm.toLinearMap μ.val from inf_le_right)

abbrev ModeIndex (s : ℝ) :=
  Σ μ : {r : ℝ // 0 < r}, Fin (Module.finrank ℝ (fiber s μ))

def raw (i : ModeIndex s) : graph := (stdOrthonormalBasis ℝ (fiber s i.1) i.2).val

lemma raw_mem (i : ModeIndex s) : raw i ∈ sector s ∧ inverseForm (raw i) = i.1.val • raw i :=
  ⟨(stdOrthonormalBasis ℝ (fiber s i.1) i.2).property.1,
    Module.End.mem_eigenspace_iff.mp (stdOrthonormalBasis ℝ (fiber s i.1) i.2).property.2⟩

lemma raw_orthonormal (s : ℝ) : Orthonormal ℝ (raw (s := s)) := by
  refine ⟨fun i => (stdOrthonormalBasis ℝ (fiber s i.1)).orthonormal.1 i.2, ?_⟩
  rintro ⟨μ, i⟩ ⟨ν, j⟩ h
  by_cases e : μ = ν
  · subst ν
    exact (stdOrthonormalBasis ℝ (fiber s μ)).orthonormal.inner_eq_zero
      (show i ≠ j from fun hij => h (by rw [hij]))
  let a := raw (s := s) ⟨μ, i⟩
  let b := raw (s := s) ⟨ν, j⟩
  have he : inner ℝ (inverseForm a) b = inner ℝ a (inverseForm b) := inverse_symmetric a b
  have ha : inverseForm a = μ.val • a := (raw_mem (s := s) ⟨μ, i⟩).2
  have hb : inverseForm b = ν.val • b := (raw_mem (s := s) ⟨ν, j⟩).2
  rw [ha, hb, scalar_inner, show inner ℝ a (ν.val • b) = ν.val * inner ℝ a b from
    real_inner_smul_right a b ν.val] at he
  exact (mul_eq_zero.mp (show (μ.val - ν.val) * inner ℝ a b = 0 by
    rw [sub_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr fun h => e (Subtype.ext h))

lemma raw_total (hs : s ^ 2 = 1) {x : graph} (hx : x ∈ sector s)
    (h : ∀ i : ModeIndex s, inner ℝ (inclusion x) (inclusion (raw i)) = 0) : x = 0 := by
  by_contra hn
  obtain ⟨μ, hμ, y, hy, he, hh⟩ := sector_detects hs hx hn
  let p : {r : ℝ // 0 < r} := ⟨μ, hμ⟩
  let z : fiber s p := ⟨y, hy, Module.End.mem_eigenspace_iff.mpr he⟩
  let b := stdOrthonormalBasis ℝ (fiber s p)
  let J := inclusion.toLinearMap.comp (fiber s p).subtype
  apply hh
  change inner ℝ (inclusion x) (J z) = 0
  rw [← b.sum_repr z, map_sum, inner_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, real_inner_smul_right]
  exact mul_eq_zero_of_right _ (h ⟨p, i⟩)

lemma infinite_modes (hs : s ^ 2 = 1) : Infinite (ModeIndex s) := by
  refine ⟨fun hfin => sector_infinite hs ?_⟩
  let P : sector s →ₗ[ℝ] (ModeIndex s → ℝ) :=
    { toFun := fun x i => inner ℝ (inclusion x.val) (inclusion (raw i))
      map_add' := by intros; ext; simp [inner_add_left]
      map_smul' := by intros; ext; simp [real_inner_smul_left] }
  apply FiniteDimensional.of_injective P
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  exact fun x hx => Subtype.ext (raw_total hs x.property fun i => congrFun hx i)

def Ordered (s : ℝ) (μ : ℕ → ℝ) (b : ℕ → graph) : Prop :=
  Antitone μ ∧ Orthonormal ℝ b ∧
  (∀ i, b i ∈ sector s ∧ inverseForm (b i) = μ i • b i) ∧
  ∀ x ∈ sector s, (∀ i, inner ℝ (inclusion x) (inclusion (b i)) = 0) → x = 0

theorem ordered_basis (hs : s ^ 2 = 1) : ∃ μ b, Ordered s μ b := by
  have := infinite_modes hs
  let μ := fun i : ModeIndex s => i.1.val
  have hi (i j : ModeIndex s) (h : μ i = μ j) (e : i.2.val = j.2.val) : i = j := by
    obtain ⟨a,i⟩ := i
    obtain ⟨b,j⟩ := j
    have hab : a = b := Subtype.ext h
    subst b
    exact congrArg (Sigma.mk a) (Fin.ext e)
  obtain ⟨e, he⟩ := order_modes raw μ (fun i => i.2.val) hi (raw_orthonormal s)
    (fun i => (raw_mem i).2)
  refine ⟨μ ∘ e, raw ∘ e, he, (raw_orthonormal s).comp e e.injective,
    fun i => raw_mem (e i), fun x hx h => raw_total hs hx ?_⟩
  intro i
  obtain ⟨n, rfl⟩ := e.surjective i
  exact h n

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {s : ℝ} {μ : ℕ → ℝ} {b : ℕ → graph}

lemma inclusion_ne {x : graph} (hx : x ≠ 0) : inclusion x ≠ 0 :=
  fun e => hx (inclusion_inj (e.trans (map_zero inclusion).symm))

def normalizeMode (x : graph) := ‖inclusion x‖⁻¹ • x

lemma normalize_norm {x : graph} (hx : x ≠ 0) : ‖inclusion (normalizeMode x)‖ = 1 := by
  rw [normalizeMode, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (inclusion_ne hx))]

lemma Ordered.pos (h : Ordered s μ b) (n : ℕ) : 0 < μ n :=
  spectral_pos (h.2.1.ne_zero n) (h.2.2.1 n).2

def Family (s : ℝ) (v : ℕ → ℝ) (x : ℕ → graph) : Prop :=
  Monotone v ∧ (∀ n, 0 < v n) ∧ Orthonormal ℝ (inclusion ∘ x) ∧
    (∀ n, x n ∈ sector s ∧ inverseForm (x n) = (v n)⁻¹ • x n) ∧
    ∀ z ∈ sector s, (∀ n, inner ℝ (inclusion z) (inclusion (x n)) = 0) → z = 0

theorem family_exists (hs : s ^ 2 = 1) : ∃ v x, Family s v x := by
  obtain ⟨μ, b, hb⟩ := ordered_basis hs
  have hn := hb.2.1.ne_zero
  refine ⟨fun i => (μ i)⁻¹, normalizeMode ∘ b,
    fun i j hij => (inv_le_inv₀ (hb.pos i) (hb.pos j)).mpr (hb.1 hij),
    fun i => inv_pos.mpr (hb.pos i), ⟨fun i => normalize_norm (hn i), ?_⟩, ?_, ?_⟩
  · intro i j hij
    have hi := inverse_inner (b i) (b j)
    rw [(hb.2.2.1 i).2, scalar_inner, hb.2.1.inner_eq_zero hij, mul_zero] at hi
    have he := (mul_eq_zero.mp hi.symm).resolve_left (by positivity : 2 * Real.pi ≠ 0)
    simp only [Function.comp_apply, normalizeMode, map_smul, real_inner_smul_left,
      real_inner_smul_right, he, mul_zero]
  · intro i
    refine ⟨(sector s).smul_mem _ (hb.2.2.1 i).1, ?_⟩
    simp only [Function.comp_apply, normalizeMode, map_smul, (hb.2.2.1 i).2, inv_inv]
    rw [smul_comm]
  · intro z hz h
    apply hb.2.2.2 z hz
    intro i
    have hi := h i
    rw [Function.comp_apply, normalizeMode, map_smul, real_inner_smul_right] at hi
    exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (inclusion_ne (hn i))))

def signAt (j : ℕ) : ℝ := if j % 2 = 0 then 1 else -1

def weave {α : Type} (a b : ℕ → α) (j : ℕ) : α :=
  if j % 2 = 0 then a (j/2) else b (j/2)

lemma weave_even {α : Type} (a b : ℕ → α) (i : ℕ) : weave a b (2*i) = a i := by
  simp [weave]

lemma weave_odd {α : Type} (a b : ℕ → α) (i : ℕ) : weave a b (2*i+1) = b i := by
  unfold weave
  rw [if_neg (by omega), show (2*i+1)/2 = i by omega]

variable {v w : ℕ → ℝ} {x y : ℕ → graph} {u : ℕ → ℝ → ℝ}

def Reps (x : ℕ → graph) (u : ℕ → ℝ → ℝ) : Prop :=
  ∀ j, inclusion (x j) =ᵐ[volume] u j

theorem separates_reps (hx : Family 1 v x) (hr : Reps (weave x y) u) :
    SeparatesEven u := by
  intro f l hc he hn hw
  by_contra! h
  apply lift_nonzero hc hn hw.1
  apply hx.2.2.2.2 _ (sector_lift _ (fun a => by rw [he, one_mul]))
  intro i
  have hi := h (2*i)
  rw [graph_pair hw.1 (lift_spec hw.1) (hr _), weave_even] at hi
  exact hi

lemma weave_spec (hx : Family 1 v x) (hy : Family (-1) w y) (j : ℕ) :
    weave x y j ∈ sector (signAt j) ∧
    inverseForm (weave x y j) = (weave v w j)⁻¹ • weave x y j ∧
    ‖inclusion (weave x y j)‖ = 1 := by
  unfold weave signAt
  split
  · exact ⟨(hx.2.2.2.1 _).1, (hx.2.2.2.1 _).2, hx.2.2.1.1 _⟩
  · exact ⟨(hy.2.2.2.1 _).1, (hy.2.2.2.1 _).2, hy.2.2.1.1 _⟩

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {v w : ℕ → ℝ} {x y : ℕ → graph} {u : ℕ → ℝ → ℝ}

lemma form_ae {f g : ℝ → ℝ} (hf : IsFormDomain f) (h : f =ᵐ[volume] g) :
    IsFormDomain g := by
  refine ⟨hf.1.ae_eq h, ?_, ?_⟩
  · filter_upwards [hf.2.1, h] with a ha he
    exact fun hn => he.symm.trans (ha hn)
  · have hi := ((slopeLp hf).ae_eq (ae_slope h)).integrable_sq
    simpa only [slopePair, div_pow] using hi

lemma weak_ae {f g : ℝ → ℝ} {l : ℝ} (hf : IsWeakEigenfunction f l) (h : f =ᵐ[volume] g) :
    IsWeakEigenfunction g l := by
  rw [weak_operator (form_ae hf.1 h) ((lift_spec hf.1).trans h)]
  exact (weak_operator hf.1 (lift_spec hf.1) _).mp hf

def SmoothModes : Prop :=
  ∀ f : ℝ → ℝ, ∀ l : ℝ, 0 < l → IsWeakEigenfunction f l →
    ∃ g : ℝ → ℝ, f =ᵐ[volume] g ∧ Continuous g ∧ ContDiffOn ℝ 2 g interval

lemma sign_continuous {f : ℝ → ℝ} {s : ℝ} (hc : Continuous f) (hp : HasSign s f) :
    ∀ a, f (-a) = s * f a :=
  congrFun (Measure.eq_of_ae_eq (show (fun a => f (-a)) =ᵐ[volume] fun a => s * f a from hp)
    (hc.comp continuous_neg) (continuous_const.mul hc))

lemma weave_pos (hx : Family 1 v x) (hy : Family (-1) w y) (j : ℕ) : 0 < weave v w j := by
  unfold weave
  split
  · exact hx.2.1 _
  · exact hy.2.1 _

lemma weave_weak (hx : Family 1 v x) (hy : Family (-1) w y) (j : ℕ) :
    IsWeakEigenfunction (inclusion (weave x y j)) (weave v w j) := by
  have h := (weave_spec hx hy j).2.1
  rw [weak_operator (inclusion_spec _).domain (EventuallyEq.rfl (f := ⇑(inclusion (weave x y j)))),
    h, smul_inv_smul₀ (weave_pos hx hy j).ne']

theorem reps_modes (hx : Family 1 v x) (hy : Family (-1) w y)
    (hr : Reps (weave x y) u) (hc : ∀ j, Continuous (u j))
    (hd : ∀ j, ContDiffOn ℝ 2 (u j) interval) : Modes (weave v w) u := by
  intro j
  obtain ⟨hp, _, hn⟩ := weave_spec hx hy j
  have hw := weak_ae (weave_weak hx hy j) (hr j)
  refine ⟨hc j, hd j, fun a => ?_, hw, ?_⟩
  · have he := sign_continuous (hc j) (HasSign.transfer (s := signAt j) hp (hr j)) a
    rw [he, signAt]
    split <;> simp
  · rw [graph_pair hw.1 (hr j) (hr j), real_inner_self_eq_norm_sq, hn, one_pow]

theorem modes_of_smooth (hx : Family 1 v x) (hy : Family (-1) w y) (hs : SmoothModes) :
    ∃ u, Modes (weave v w) u ∧ SeparatesEven u := by
  choose u hr hc hd using fun j => hs _ _ (weave_pos hx hy j) (weave_weak hx hy j)
  exact ⟨u, reps_modes hx hy hr hc hd, separates_reps hx hr⟩

theorem weak_even_basis :
    ∃ (v w : ℕ → ℝ) (x y : ℕ → graph), Family 1 v x ∧ Family (-1) w y ∧
      SeparatesEven (fun j => inclusion (weave x y j)) ∧
      ∀ j, IsWeakEigenfunction (inclusion (weave x y j)) (weave v w j) := by
  obtain ⟨v, x, hx⟩ := family_exists (s := 1) (by norm_num)
  obtain ⟨w, y, hy⟩ := family_exists (s := -1) (by norm_num)
  exact ⟨v, w, x, y, hx, hy, separates_reps hx (y := y) (fun _ => EventuallyEq.rfl),
    weave_weak hx hy⟩

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {s : ℝ} {v : ℕ → ℝ} {x : ℕ → graph} {z : graph}

instance sector_complete (s : ℝ) : CompleteSpace (sector s) := by
  refine IsClosed.completeSpace_coe (hs := ?_)
  apply IsSeqClosed.isClosed
  intro u a hu ha
  obtain ⟨φ, _, ht⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((inclusion.continuous.tendsto _).comp ha)).exists_seq_tendsto_ae
  have h := ae_all_iff.mpr (fun i => show HasSign s (inclusion (u i)) from hu i)
  change HasSign s (inclusion a)
  filter_upwards [ht, (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae ht, h]
    with t h1 h2 h3
  apply tendsto_nhds_unique h2
  exact (h1.const_mul s).congr' (Eventually.of_forall fun i => (h3 (φ i)).symm)

def coeff (x z : graph) := inner ℝ (inclusion x) (inclusion z)

lemma Family.graph_inner (h : Family s v x) (n : ℕ) (z : graph) :
    inner ℝ (x n) z = (2 * Real.pi * v n) * coeff (x n) z := by
  have e := inverse_inner (x n) z
  rw [(h.2.2.2.1 n).2, scalar_inner, inv_mul_eq_iff_eq_mul₀ (h.2.1 n).ne'] at e
  rw [e, coeff]
  ring

lemma Family.norm (h : Family s v x) (n : ℕ) : ‖x n‖ ^ 2 = 2 * Real.pi * v n := by
  have hn : ‖inclusion (x n)‖ = 1 := h.2.2.1.1 n
  rw [← real_inner_self_eq_norm_sq, h.graph_inner, coeff, real_inner_self_eq_norm_sq, hn,
    one_pow, mul_one]

lemma Family.coeff_eq (h : Family s v x) (n m : ℕ) :
    coeff (x n) (x m) = if n = m then 1 else 0 :=
  orthonormal_iff_ite.mp h.2.2.1 n m

lemma orthogonal_expansion {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {b : ℕ → E} (ho : Orthonormal ℝ b)
    (ht : ∀ a, (∀ i, inner ℝ (b i) a = 0) → a = 0) (u : E) :
    HasSum (fun i => inner ℝ (b i) u • b i) u := by
  have he : (Submodule.span ℝ (range b))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    exact (Submodule.mem_bot ℝ).mpr (ht a fun i => (Submodule.mem_orthogonal _ _).mp ha
      (b i) (Submodule.subset_span (mem_range_self i)))
  let B := HilbertBasis.mkOfOrthogonalEqBot ho he
  have e : ⇑B = b := HilbertBasis.coe_mkOfOrthogonalEqBot ho he
  simpa only [HilbertBasis.repr_apply_apply, e] using B.hasSum_repr u

lemma Family.expansion (h : Family s v x) (hz : z ∈ sector s) :
    HasSum (fun n => coeff (x n) z • x n) z := by
  let b : ℕ → sector s := fun n => ⟨‖x n‖⁻¹ • x n, (sector s).smul_mem _ (h.2.2.2.1 n).1⟩
  have hn (n) : ‖x n‖ ≠ 0 := by
    have hp : 0 < ‖x n‖ ^ 2 := by rw [h.norm]; exact mul_pos (by positivity) (h.2.1 n)
    exact fun e => by simp [e] at hp
  have hb (n) : (b n).val = ‖x n‖⁻¹ • x n := rfl
  have ho : Orthonormal ℝ b := by
    constructor
    · intro n
      change ‖(b n).val‖ = 1
      rw [hb, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (hn n)]
    · intro i j hij
      rw [Submodule.coe_inner, hb, hb, scalar_inner, h.graph_inner, coeff, map_smul,
        real_inner_smul_right]
      have he : coeff (x i) (x j) = 0 := by rw [h.coeff_eq, if_neg hij]
      unfold coeff at he
      rw [he, mul_zero, mul_zero, mul_zero]
  have ht (a : sector s) (ha : ∀ i, inner ℝ (b i) a = 0) : a = 0 := by
    apply Subtype.ext
    apply h.2.2.2.2 a.val a.property
    intro i
    have hi := ha i
    rw [Submodule.coe_inner, hb, scalar_inner, h.graph_inner, coeff, real_inner_comm (inclusion a.val)]
      at hi
    have hp := h.2.1 i
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left
      (inv_ne_zero (hn i)))).resolve_left (by positivity)
  let u : sector s := ⟨z, hz⟩
  have he := (@orthogonal_expansion (sector s) _ (sector s).innerProductSpace
    (sector_complete s) b ho ht u).mapL (sector s).subtypeL
  change HasSum (fun i => (inner ℝ (b i) u • b i).val) z at he
  refine he.congr_fun fun i => ?_
  rw [Submodule.coe_smul_of_tower,
    Submodule.coe_inner, hb, scalar_inner, h.graph_inner, smul_smul, ← h.norm]
  change _ = (‖x i‖⁻¹ * (‖x i‖ ^ 2 * coeff (x i) z) * ‖x i‖⁻¹) • x i
  congr 1
  field_simp [hn i]
  rw [mul_div_cancel_right₀ _ (hn i)]

lemma Family.mass (h : Family s v x) (hz : z ∈ sector s) :
    HasSum (fun n => coeff (x n) z ^ 2) (‖inclusion z‖ ^ 2) := by
  have he := ((h.expansion hz).mapL inclusion).mapL (innerSL ℝ (inclusion z))
  simp only [innerSL_apply_apply, map_smul, smul_eq_mul, real_inner_self_eq_norm_sq] at he
  refine he.congr_fun fun i => ?_
  rw [sq, coeff, real_inner_comm (inclusion (x i))]

lemma Family.energy_sum (h : Family s v x) (hz : z ∈ sector s) :
    HasSum (fun n => v n * coeff (x n) z ^ 2) (‖z‖ ^ 2 / (2 * Real.pi)) := by
  have he := ((h.expansion hz).mapL (innerSL ℝ z)).div_const (2 * Real.pi)
  simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq] at he
  refine he.congr_fun fun i => ?_
  rw [real_inner_comm, scalar_inner, h.graph_inner]
  field_simp

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {s : ℝ} {v : ℕ → ℝ} {x : ℕ → graph} {n : ℕ} {a : ℝ}

def formValue (z : graph) := ‖z‖ ^ 2 / (2 * Real.pi)

def UpperTest (s : ℝ) (n : ℕ) (a : ℝ) : Prop :=
  ∃ T : (Fin (n+1) → ℝ) →ₗ[ℝ] graph,
    ∀ c, c ≠ 0 → T c ∈ sector s ∧ formValue (T c) < a * ‖inclusion (T c)‖ ^ 2

def LowerTest (s : ℝ) (n : ℕ) (a : ℝ) : Prop :=
  ∃ L : graph →ₗ[ℝ] (Fin n → ℝ),
    ∀ z ∈ sector s, L z = 0 → a * ‖inclusion z‖ ^ 2 ≤ formValue z

lemma kernel_vector (T : (Fin (n+1) → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    ∃ c, c ≠ 0 ∧ T c = 0 := by
  have hk : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp only [Module.finrank_pi, Fintype.card_fin, Nat.lt_succ_self])
  obtain ⟨c, hc, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨c, hn, hc⟩

def analyze (x : ℕ → graph) (n : ℕ) : graph →ₗ[ℝ] (Fin n → ℝ) where
  toFun z i := coeff (x i) z
  map_add' := by intros; ext; simp [coeff, inner_add_right]
  map_smul' := by intros; ext; simp [coeff, real_inner_smul_right]

def synthesize (x : ℕ → graph) (n : ℕ) : (Fin (n+1) → ℝ) →ₗ[ℝ] graph where
  toFun c := ∑ i : Fin (n+1), c i • x i
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum, smul_smul]

lemma Family.synth_coeff (h : Family s v x) (c : Fin (n+1) → ℝ) (k : ℕ) :
    coeff (x k) (synthesize x n c) = ∑ i : Fin (n+1), if k = i.val then c i else 0 := by
  change coeff _ (∑ i : Fin (n+1), c i • x i) = _
  rw [coeff, map_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, real_inner_smul_right, ← coeff, h.coeff_eq]
  split <;> simp

lemma Family.upper (h : Family s v x) (ht : UpperTest s n a) : v n < a := by
  obtain ⟨T, hT⟩ := ht
  obtain ⟨c, hc, he⟩ := kernel_vector ((analyze x n).comp T)
  obtain ⟨hz, hr⟩ := hT c hc
  have hl : v n * ‖inclusion (T c)‖ ^ 2 ≤ formValue (T c) := by
    refine hasSum_le (fun i => ?_) ((h.mass hz).mul_left (v n)) (h.energy_sum hz)
    rcases lt_or_ge i n with hi | hi
    · have e : coeff (x i) (T c) = 0 := congrFun he ⟨i, hi⟩
      simp [e]
    · exact mul_le_mul_of_nonneg_right (h.1 hi) (sq_nonneg _)
  exact lt_of_mul_lt_mul_right (hl.trans_lt hr) (sq_nonneg _)

lemma Family.lower (h : Family s v x) (ht : LowerTest s n a) : a ≤ v n := by
  obtain ⟨L, hL⟩ := ht
  obtain ⟨c, hc, he⟩ := kernel_vector (L.comp (synthesize x n))
  let z := synthesize x n c
  have hz : z ∈ sector s :=
    (sector s).sum_mem fun i _ => (sector s).smul_mem (c i) (h.2.2.2.1 i).1
  have hn : inclusion z ≠ 0 := by
    intro hz'
    apply hc
    funext i
    have h0 : coeff (x i) z = 0 := by rw [coeff, hz', inner_zero_right]
    rw [show z = synthesize x n c from rfl, h.synth_coeff] at h0
    simpa only [Pi.zero_apply, Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, if_true] using h0
  have hu : formValue z ≤ v n * ‖inclusion z‖ ^ 2 := by
    refine hasSum_le (fun i => ?_) (h.energy_sum hz) ((h.mass hz).mul_left (v n))
    rcases le_or_gt i n with hi | hi
    · exact mul_le_mul_of_nonneg_right (h.1 hi) (sq_nonneg _)
    · have e : coeff (x i) z = 0 := by
        rw [show z = synthesize x n c from rfl, h.synth_coeff]
        exact Finset.sum_eq_zero fun k _ => if_neg (by omega)
      simp [e]
  exact le_of_mul_le_mul_right ((hL z hz he).trans hu) (sq_pos_of_pos (norm_pos_iff.mpr hn))

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {s a d : ℝ} {v : ℕ → ℝ} {x : ℕ → graph}

/-- A nonzero trial vector with a weak residual represented in L². -/
def Quasimode (s a d : ℝ) : Prop :=
  ∃ z ∈ sector s, z ≠ 0 ∧ ∃ r : BaseSpace, ‖r‖ ≤ d * ‖inclusion z‖ ∧
    ∀ t : graph, inner ℝ t z / (2 * Real.pi) - a * coeff t z = inner ℝ (inclusion t) r

lemma Family.residual_coord (h : Family s v x) {z : graph} {r : BaseSpace}
    (he : ∀ t : graph, inner ℝ t z / (2 * Real.pi) - a * coeff t z =
      inner ℝ (inclusion t) r) (i : ℕ) :
    ‖inner ℝ (inclusion (x i)) r‖ ^ 2 = |v i - a| ^ 2 * coeff (x i) z ^ 2 := by
  rw [← he, h.graph_inner, Real.norm_eq_abs, sq_abs, sq_abs, ← mul_pow]
  congr 1
  field_simp

lemma Family.distance (h : Family s v x) (hq : Quasimode s a d) :
    ∃ i, |v i - a| ≤ d := by
  obtain ⟨z, hz, hn, r, hr, he⟩ := hq
  have hp : 0 < ‖inclusion z‖ := norm_pos_iff.mpr (inclusion_ne hn)
  have hd : 0 ≤ d := nonneg_of_mul_nonneg_left ((norm_nonneg r).trans hr) hp
  obtain ⟨j, hj⟩ : ∃ i, coeff (x i) z ≠ 0 := by
    by_contra! hall
    apply hn
    apply h.2.2.2.2 _ hz
    intro i
    rw [real_inner_comm]
    exact hall i
  by_contra! hall
  let f (i : ℕ) := ‖inner ℝ (inclusion (x i)) r‖ ^ 2
  have hsum : Summable f := h.2.2.1.inner_products_summable r
  have hu : ∑' i, f i ≤ ‖r‖ ^ 2 := h.2.2.1.tsum_inner_products_le r
  have hl : d ^ 2 * ‖inclusion z‖ ^ 2 < ∑' i, f i := by
    refine hasSum_lt (i := j) (fun i => ?_) ?_ ((h.mass hz).mul_left (d ^ 2)) hsum.hasSum
    · unfold f
      rw [h.residual_coord he]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd (hall i).le 2) (sq_nonneg _)
    · unfold f
      rw [h.residual_coord he]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hall j) hd (by decide)) (sq_pos_of_ne_zero hj)
  rw [← mul_pow] at hl
  exact (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg r) hr 2)) (hl.trans_le hu)

def BoundaryTrials : Prop :=
  ∃ A : ℝ, ∀ᶠ j : ℕ in atTop, Quasimode (signAt j) (center j) (A / ((j : ℝ) + 1))

lemma nearby_of_trials {w : ℕ → ℝ} {y : ℕ → graph}
    (hx : Family 1 v x) (hy : Family (-1) w y) (ht : BoundaryTrials) :
    Nearby (weave v w) := by
  obtain ⟨A, hA⟩ := ht
  refine ⟨A, ?_⟩
  filter_upwards [hA] with j hj
  unfold signAt at hj
  split at hj
  · obtain ⟨i, hi⟩ := hx.distance hj
    exact ⟨2*i, by rwa [weave_even]⟩
  · obtain ⟨i, hi⟩ := hy.distance hj
    exact ⟨2*i+1, by rwa [weave_odd]⟩

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

def StripTests : Prop :=
  ∀ n : ℕ,
    LowerTest 1 n (n * π) ∧ UpperTest 1 n (((n : ℝ) + 1/2) * π) ∧
    LowerTest (-1) n (((n : ℝ) + 1/2) * π) ∧ UpperTest (-1) n (((n : ℝ) + 1) * π)

variable {v w : ℕ → ℝ} {x y : ℕ → graph}

theorem windows_of_strip (hx : Family 1 v x) (hy : Family (-1) w y) (ht : StripTests) :
    Windows (weave v w) := by
  intro j
  let n := j/2
  obtain ⟨hl, hu, hl', hu'⟩ := ht n
  rcases show j = 2*n ∨ j = 2*n+1 by unfold n; omega with hj | hj
  · rw [hj, weave_even]
    push_cast
    constructor
    · convert hx.lower hl using 1
      ring
    · convert hx.upper hu using 1
      ring
  · rw [hj, weave_odd]
    push_cast
    constructor
    · convert hy.lower hl' using 1
      ring
    · convert hy.upper hu' using 1
      ring

lemma weave_ortho_even_odd (hx : Family 1 v x) (hy : Family (-1) w y)
    (i j : ℕ) : coeff (x i) (y j) = 0 :=
  sign_inner (hx.2.2.2.1 i).1 (hy.2.2.2.1 j).1 (by norm_num)

lemma weave_coeff (hx : Family 1 v x) (hy : Family (-1) w y)
    (i j : ℕ) : coeff (weave x y i) (weave x y j) = if i = j then 1 else 0 := by
  unfold weave
  split
  · split
    · rw [hx.coeff_eq]
      split <;> split <;> first | rfl | omega
    · rw [weave_ortho_even_odd hx hy, if_neg (by omega)]
  · split
    · rw [coeff, real_inner_comm, ← coeff, weave_ortho_even_odd hx hy, if_neg (by omega)]
    · rw [hy.coeff_eq]
      split <;> split <;> first | rfl | omega

theorem weave_orthonormal (hx : Family 1 v x) (hy : Family (-1) w y)
    {u : ℕ → ℝ → ℝ} (hr : Reps (weave x y) u) (i j : ℕ) :
    (∫ t in interval, u i t * u j t) = if i = j then 1 else 0 := by
  have hd := form_ae (weave_weak hx hy i).1 (hr i)
  rw [graph_pair hd (hr i) (hr j)]
  exact weave_coeff hx hy i j

theorem weak_resolution :
    ∃ (v w : ℕ → ℝ) (x y : ℕ → graph), Family 1 v x ∧ Family (-1) w y ∧
      ∀ u, Reps (weave x y) u → SeparatesEven u ∧
        (∀ j, IsWeakEigenfunction (u j) (weave v w j)) ∧
        ∀ i j, (∫ t in interval, u i t * u j t) = if i = j then 1 else 0 := by
  obtain ⟨v, w, x, y, hx, hy, _, _⟩ := weak_even_basis
  exact ⟨v, w, x, y, hx, hy, fun _ hr =>
    ⟨separates_reps hx hr, fun j => weak_ae (weave_weak hx hy j) (hr j),
    weave_orthonormal hx hy hr⟩⟩

theorem of_analytic_estimates (hs : SmoothModes) (ht : StripTests) (hq : BoundaryTrials) :
    type_of% @OMA.S_mo_433746.main := by
  obtain ⟨v, w, x, y, hx, hy, _⟩ := weak_resolution
  obtain ⟨u, hm, he⟩ := modes_of_smooth hx hy hs
  exact of_resolution hm he (windows_of_strip hx hy ht) (nearby_of_trials hx hy hq)

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

def greenKernel (x y : ℝ) : ℝ :=
  (1 / π) * log ((1 - x * y + √((1-x^2) * (1-y^2))) / |x-y|)

open scoped Classical in
def greenOp (f : ℝ → ℝ) (x : ℝ) :=
  if x ∈ interval then ∫ y in interval, greenKernel x y * f y else 0

lemma green_symm (x y : ℝ) : greenKernel x y = greenKernel y x := by
  rw [greenKernel, greenKernel, mul_comm x y, mul_comm (1 - x^2), abs_sub_comm]

def chord (r a : ℝ) := ‖1 - (r : ℂ) * Complex.exp (a * Complex.I)‖

lemma chord_sq (a : ℝ) : chord 1 a ^ 2 = 2 * (1 - cos a) := by
  rw [chord, Complex.ofReal_one, one_mul, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [sin_sq_add_cos_sq a]

lemma chord_prod (a b : ℝ) :
    chord 1 (a+b) * chord 1 (a-b) = 2 * |cos a - cos b| := by
  have h : (chord 1 (a+b) * chord 1 (a-b)) ^ 2 = (2 * |cos a - cos b|) ^ 2 := by
    rw [mul_pow, chord_sq, chord_sq, mul_pow, sq_abs, cos_add, cos_sub]
    linear_combination -4 * sin b ^ 2 * sin_sq_add_cos_sq a +
      4 * (cos a ^ 2 - 1) * sin_sq_add_cos_sq b
  exact (sq_eq_sq₀ (by unfold chord; positivity) (by positivity)).mp h

lemma chord_ne {a b : ℝ} (h : cos a ≠ cos b) :
    chord 1 (a+b) ≠ 0 ∧ chord 1 (a-b) ≠ 0 :=
  mul_ne_zero_iff.mp ((chord_prod a b).symm ▸
    mul_ne_zero two_ne_zero (abs_ne_zero.mpr (sub_ne_zero.mpr h)))

def greenAbel (r a b : ℝ) := (log (chord r (a+b)) - log (chord r (a-b))) / π

lemma green_angles {a b : ℝ} (ha : a ∈ Icc 0 π) (hb : b ∈ Icc 0 π)
    (h : cos a ≠ cos b) : greenKernel (cos a) (cos b) = greenAbel 1 a b := by
  obtain ⟨hp, hm⟩ := chord_ne h
  have hr : √((1 - cos a ^ 2) * (1 - cos b ^ 2)) = sin a * sin b := by
    rw [← sin_sq, ← sin_sq, ← mul_pow, sqrt_sq (mul_nonneg (sin_nonneg_of_mem_Icc ha)
      (sin_nonneg_of_mem_Icc hb))]
  have he : 1 - cos a * cos b + sin a * sin b = chord 1 (a+b)^2 / 2 := by
    rw [chord_sq, cos_add]
    ring
  have hd : |cos a - cos b| = chord 1 (a+b) * chord 1 (a-b) / 2 := by
    rw [chord_prod]; ring
  rw [greenKernel, hr, he, hd, show chord 1 (a+b)^2 / 2 / (chord 1 (a+b) * chord 1 (a-b) / 2) =
    chord 1 (a+b) / chord 1 (a-b) by field_simp, log_div hp hm, greenAbel]
  ring

lemma green_limit {a b : ℝ} (ha : a ∈ Icc 0 π) (hb : b ∈ Icc 0 π)
    (h : cos a ≠ cos b) :
    Tendsto (fun r => greenAbel r a b) (𝓝[<] 1) (𝓝 (greenKernel (cos a) (cos b))) := by
  rw [green_angles ha hb h]
  obtain ⟨hp, hm⟩ := chord_ne h
  have hc (t : ℝ) : Continuous (fun r => chord r t) := by unfold chord; fun_prop
  have he : ContinuousAt (fun r => greenAbel r a b) 1 :=
    (((hc _).continuousAt.log hp).sub ((hc _).continuousAt.log hm)).div_const π
  exact he.continuousWithinAt

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

lemma radial_cos {r : ℝ} (hr : |r| < 1) (t : ℝ) :
    HasSum (fun n : ℕ => r^n * cos (n*t) / n) (-log (chord r t)) := by
  let z : ℂ := r * Complex.exp (t * Complex.I)
  have hz : ‖z‖ < 1 := by
    rw [show z = _ from rfl, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real, Real.norm_eq_abs, mul_one]
    exact hr
  have hs := (Complex.hasSum_taylorSeries_neg_log hz).mapL Complex.reCLM
  simp only [Complex.reCLM_apply, Complex.neg_re, Complex.log_re] at hs
  refine hs.congr_fun fun n => ?_
  unfold z
  rw [Complex.div_natCast_re, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← mul_assoc, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma angular_term (r a b : ℝ) (n : ℕ) :
    (r^n * cos (n * (a-b)) / n - r^n * cos (n * (a+b)) / n) / π =
      (2/π) * r^n * sin (n*a) * sin (n*b) / n := by
  rw [mul_sub, mul_add, cos_sub, cos_add]
  ring

lemma green_series {r : ℝ} (hr : |r| < 1) (a b : ℝ) :
    HasSum (fun n : ℕ => (2/π) * r^n * sin (n*a) * sin (n*b) / n) (greenAbel r a b) := by
  have h := ((radial_cos hr (a-b)).sub (radial_cos hr (a+b))).div_const π
  rw [neg_sub_neg] at h
  exact h.congr_fun fun n => (angular_term r a b n).symm

lemma green_abel_sum {a b : ℝ} (ha : a ∈ Icc 0 π) (hb : b ∈ Icc 0 π)
    (h : cos a ≠ cos b) :
    Tendsto (fun r : ℝ => ∑' n : ℕ, (2/π) * r^n * sin (n*a) * sin (n*b) / n)
      (𝓝[<] 1) (𝓝 (greenKernel (cos a) (cos b))) := by
  refine (green_limit ha hb h).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by norm_num : (-1 : ℝ) < 1))] with r hr hl
  exact (green_series (abs_lt.mpr ⟨hl, hr⟩) a b).tsum_eq.symm

lemma green_angle_nonneg {a b : ℝ} (ha : a ∈ Icc 0 π) (hb : b ∈ Icc 0 π)
    (h : cos a ≠ cos b) : 0 ≤ greenKernel (cos a) (cos b) := by
  have hle : chord 1 (a-b) ≤ chord 1 (a+b) := by
    apply le_of_sq_le_sq _ (show 0 ≤ chord 1 (a+b) from norm_nonneg _)
    rw [chord_sq, chord_sq, cos_add, cos_sub]
    linarith [mul_nonneg (sin_nonneg_of_mem_Icc ha) (sin_nonneg_of_mem_Icc hb)]
  have hp : 0 < chord 1 (a-b) := lt_of_le_of_ne (norm_nonneg _) (chord_ne h).2.symm
  rw [green_angles ha hb h, greenAbel]
  exact div_nonneg (sub_nonneg.mpr (log_le_log hp hle)) pi_pos.le

lemma green_nonneg {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval) :
    0 ≤ greenKernel x y := by
  by_cases e : x = y
  · simp [e, greenKernel]
  have ha := cos_arccos hx.1.le hx.2.le
  have hb := cos_arccos hy.1.le hy.2.le
  have h := green_angle_nonneg (a := arccos x) (b := arccos y)
    ⟨arccos_nonneg _, arccos_le_pi _⟩ ⟨arccos_nonneg _, arccos_le_pi _⟩
    (by rwa [ha, hb])
  rwa [ha, hb] at h

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

lemma cosine_integral (n : ℤ) :
    (∫ b in Ioc 0 π, cos (n*b)) = if n = 0 then π else 0 := by
  rw [← intervalIntegral.integral_of_le pi_pos.le]
  split
  next h => simp [h]
  next h =>
    rw [intervalIntegral.integral_comp_mul_left cos (by exact_mod_cast h : (n : ℝ) ≠ 0),
      integral_cos, sin_int_mul_pi, mul_zero, sin_zero, sub_zero, smul_zero]

lemma sine_orthogonal (n k : ℕ) (hk : 0 < k) :
    (∫ b in Ioc 0 π, sin (n*b) * sin (k*b)) = if n = k then π/2 else 0 := by
  have he (b : ℝ) : sin (n*b) * sin (k*b) =
      (cos (((n : ℤ) - k : ℤ) * b) - cos (((n : ℤ) + k : ℤ) * b)) / 2 := by
    push_cast
    rw [sub_mul, add_mul, cos_sub, cos_add]
    ring
  have hi (m : ℤ) : IntegrableOn (fun b : ℝ => cos (m*b)) (Ioc 0 π) :=
    (by fun_prop : Continuous (fun b : ℝ => cos (m*b))).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  simp_rw [he]
  rw [integral_div, integral_sub (hi _) (hi _), cosine_integral, cosine_integral,
    if_neg (show (n : ℤ) + k ≠ 0 by omega), sub_zero]
  simp only [sub_eq_zero, Nat.cast_inj]
  split <;> simp

lemma sine_bound (a b : ℝ) (n k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ‖(2/π) * r^n * sin (n*a) * sin (n*b) / n * sin (k*b)‖ ≤ 2/π * r^n := by
  by_cases h : n = 0
  · subst n
    simp
    positivity
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul, abs_of_nonneg
    (show 0 ≤ 2/π * r^n by positivity), abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc
    _ ≤ 2/π * r^n * 1 * 1 / 1 * 1 := by
      gcongr <;> apply abs_sin_le_one
    _ = _ := by ring

theorem abel_moment (a : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (k : ℕ) (hk : 0 < k) :
    (∫ b in Ioc 0 π, greenAbel r a b * sin (k*b)) = r^k * sin (k*a) / k := by
  let F := fun (n : ℕ) (b : ℝ) => (2/π) * r^n * sin (n*a) * sin (n*b) / n * sin (k*b)
  let B := fun (n : ℕ) (_ : ℝ) => 2/π * r^n
  have ha : |r| < 1 := by rwa [abs_of_nonneg hr]
  have hs : HasSum (fun n => ∫ b in Ioc 0 π, F n b)
      (∫ b in Ioc 0 π, greenAbel r a b * sin (k*b)) := by
    apply hasSum_integral_of_dominated_convergence B
    · exact fun n => (by unfold F; fun_prop : Continuous (F n)).aestronglyMeasurable
    · exact fun n => ae_of_all _ fun b => sine_bound a b n k hr
    · exact ae_of_all _ fun _ => (summable_geometric_of_lt_one hr hr').mul_left _
    · exact integrable_const (μ := volume.restrict (Ioc 0 π)) (∑' n : ℕ, 2/π * r^n)
    · exact ae_of_all _ fun b => (green_series ha a b).mul_right _
  have term (n : ℕ) : (∫ b in Ioc 0 π, F n b) =
      if n = k then r^k * sin (k*a) / k else 0 := by
    have eq (b : ℝ) : F n b =
        ((2/π) * r^n * sin (n*a) / n) * (sin (n*b) * sin (k*b)) := by
      unfold F
      ring
    simp_rw [eq]
    rw [integral_const_mul, sine_orthogonal n k hk]
    split
    next hn => subst n; field_simp
    next => ring
  simp_rw [term] at hs
  simpa using hs.tsum_eq.symm

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

lemma chord_radial (r t : ℝ) : chord r t ^ 2 = (1-r)^2 + r * chord 1 t ^ 2 := by
  rw [chord_sq, chord, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination r^2 * sin_sq_add_cos_sq t

lemma integrable_log_chord {f : ℝ → ℝ} (hf : ∀ t, AnalyticAt ℝ f t) :
    IntegrableOn (fun b => log (chord 1 (f b))) (Ioc 0 π) := by
  have he : AnalyticOnNhd ℝ (fun b => 2 * (1 - cos (f b))) (uIcc 0 π) :=
    fun b _ => analyticAt_const.mul (analyticAt_const.sub (analyticAt_cos.comp (hf b)))
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).mp
    he.meromorphicOn.intervalIntegrable_log
  have eq (b : ℝ) : log (chord 1 (f b)) = log (2 * (1 - cos (f b))) / 2 := by
    rw [← chord_sq, log_pow]
    push_cast
    ring
  simp_rw [eq]
  exact hi.div_const _

lemma integrable_green_abel (a : ℝ) :
    IntegrableOn (fun b => greenAbel 1 a b) (Ioc 0 π) :=
  ((integrable_log_chord (f := fun t => a+t) (fun _ => analyticAt_const.add analyticAt_id)).sub
    (integrable_log_chord (f := fun t => a-t)
      (fun _ => analyticAt_const.sub analyticAt_id))).div_const _

lemma compare_radial {p q r : ℝ} (hr : 0 < r) (hq : 0 < chord 1 q)
    (hle : chord 1 q ≤ chord 1 p) :
    0 ≤ log (chord r p) - log (chord r q) ∧
    log (chord r p) - log (chord r q) ≤ log (chord 1 p) - log (chord 1 q) := by
  have hp := hq.trans_le hle
  have hsq := pow_le_pow_left₀ hq.le hle 2
  have hq' : 0 < chord r q := by
    have he : 0 < chord r q ^ 2 := by rw [chord_radial]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (fun e => by rw [← e] at he; norm_num at he)
  have hle' : chord r q ≤ chord r p := by
    apply le_of_sq_le_sq _ (show 0 ≤ chord r p from norm_nonneg _)
    rw [chord_radial r q, chord_radial r p]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hsq hr.le) _
  have hp' := hq'.trans_le hle'
  refine ⟨sub_nonneg.mpr (log_le_log hq' hle'), ?_⟩
  rw [← log_div hp'.ne' hq'.ne', ← log_div hp.ne' hq.ne']
  apply log_le_log (div_pos hp' hq')
  rw [div_le_div_iff₀ hq' hq]
  apply le_of_sq_le_sq _ (mul_nonneg hp.le hq'.le)
  rw [mul_pow, mul_pow, chord_radial r, chord_radial r]
  linear_combination (1-r)^2 * hsq

lemma green_domination {a b r : ℝ} (ha : a ∈ Icc 0 π) (hb : b ∈ Icc 0 π)
    (h : cos a ≠ cos b) (hr : 0 < r) :
    0 ≤ greenAbel r a b ∧ greenAbel r a b ≤ greenAbel 1 a b := by
  have hle : chord 1 (a-b) ≤ chord 1 (a+b) := by
    apply le_of_sq_le_sq _ (show 0 ≤ chord 1 (a+b) from norm_nonneg _)
    rw [chord_sq, chord_sq, cos_add, cos_sub]
    linarith [mul_nonneg (sin_nonneg_of_mem_Icc ha) (sin_nonneg_of_mem_Icc hb)]
  have hp : 0 < chord 1 (a-b) := lt_of_le_of_ne (norm_nonneg _) (chord_ne h).2.symm
  obtain ⟨hl, hu⟩ := compare_radial hr hp hle
  exact ⟨div_nonneg hl pi_pos.le, div_le_div_of_nonneg_right hu pi_pos.le⟩

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

lemma angle_ae (a : ℝ) :
    ∀ᵐ b ∂volume.restrict (Ioc 0 π), b ∈ Ioo 0 π ∧ b ≠ a := by
  have he (x : ℝ) : ∀ᵐ b ∂volume.restrict (Ioc 0 π), b ≠ x := by
    apply ae_restrict_of_ae
    simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, he π, he a] with b hb hp ha
  exact ⟨⟨hb.1, lt_of_le_of_ne hb.2 hp⟩, ha⟩

theorem green_moment {a : ℝ} (ha : a ∈ Icc 0 π) (k : ℕ) (hk : 0 < k) :
    (∫ b in Ioc 0 π, greenKernel (cos a) (cos b) * sin (k*b)) = sin (k*a) / k := by
  let F (r b : ℝ) := greenAbel r a b * sin (k*b)
  have ht : Tendsto (fun r => ∫ b in Ioc 0 π, F r b) (𝓝[<] 1) (𝓝 (sin (k*a) / k)) := by
    have hc : Continuous (fun r : ℝ => r^k * sin (k*a) / k) := by fun_prop
    have he := hc.continuousWithinAt (x := 1) (s := Iio 1)
    simp only [ContinuousWithinAt, one_pow, one_mul] at he
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds zero_lt_one)] with r hr hl
    exact (abel_moment a hl.le hr k hk).symm
  apply tendsto_nhds_unique _ ht
  apply tendsto_integral_filter_of_dominated_convergence (fun b => greenAbel 1 a b)
  · refine Eventually.of_forall fun r => Measurable.aestronglyMeasurable ?_
    unfold F greenAbel chord
    fun_prop
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with r hr
    filter_upwards [angle_ae a] with b hb
    have hm := Ioo_subset_Icc_self hb.1
    have hne := strictAntiOn_cos.injOn.ne ha hm (Ne.symm hb.2)
    obtain ⟨hp, hu⟩ := green_domination ha hm hne hr
    unfold F
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact (mul_le_of_le_one_right hp (abs_sin_le_one _)).trans hu
  · exact integrable_green_abel a
  · filter_upwards [angle_ae a] with b hb
    have hm := Ioo_subset_Icc_self hb.1
    have hne := strictAntiOn_cos.injOn.ne ha hm (Ne.symm hb.2)
    exact (green_limit ha hm hne).mul_const _

lemma integral_cosine_subst (g : ℝ → ℝ) :
    (∫ y in interval, g y) = ∫ b in Ioc 0 π, g (cos b) * sin b := by
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := 0) (b := π) (f := cos) (f' := fun t => -sin t) (g := g)
    continuous_cos.continuousOn (fun t _ => hasDerivAt_cos t)
    (fun t ht => by
      rw [min_eq_left pi_pos.le, max_eq_right pi_pos.le] at ht
      exact neg_nonpos.mpr (sin_nonneg_of_mem_Icc (Ioo_subset_Icc_self ht)))
  rw [cos_zero, cos_pi, intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_symm,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at he
  simp only [Function.comp_apply, mul_neg, integral_neg, neg_inj] at he
  rw [interval, setIntegral_congr_set Ioo_ae_eq_Ioc, he]

def sineWave (k : ℕ) (x : ℝ) := sin (k * arccos x)
def sineSource (k : ℕ) (x : ℝ) := sineWave k x / sin (arccos x)

theorem green_sine_source (k : ℕ) (hk : 0 < k) {x : ℝ} (hx : x ∈ interval) :
    greenOp (sineSource k) x = sineWave k x / k := by
  rw [greenOp, if_pos hx, integral_cosine_subst, sineWave,
    ← green_moment (a := arccos x) ⟨arccos_nonneg _, arccos_le_pi _⟩ k hk,
    cos_arccos hx.1.le hx.2.le]
  apply integral_congr_ae
  filter_upwards [angle_ae 0] with b hb
  have hp := sin_pos_of_pos_of_lt_pi hb.1.1 hb.1.2
  rw [sineSource, sineWave, arccos_cos hb.1.1.le hb.1.2.le, mul_assoc,
    div_mul_cancel₀ _ hp.ne']

theorem green_mass {x : ℝ} (hx : x ∈ interval) :
    (∫ y in interval, greenKernel x y) = √(1 - x^2) := by
  have he := green_sine_source 1 (by decide) hx
  rw [greenOp, if_pos hx] at he
  simp only [sineWave, Nat.cast_one, one_mul, div_one, sin_arccos] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [ae_restrict_mem (show MeasurableSet interval from measurableSet_Ioo)] with y hy
  have hp := sin_pos_of_pos_of_lt_pi (arccos_pos.mpr hy.2) (arccos_lt_pi.mpr hy.1)
  rw [sineSource, sineWave, Nat.cast_one, one_mul, div_self hp.ne', mul_one]

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

def cap (x : ℝ) := √(1 - x^2)

def shifted (x z : ℝ) :=
  let p := cap x * cap (x-z)
  (1 / π) * log ((√(z^2 + p^2) + p) / |z|)

lemma cap_nonneg (x : ℝ) : 0 ≤ cap x := sqrt_nonneg _

lemma cap_out {x : ℝ} (h : x ∉ interval) : cap x = 0 := by
  apply sqrt_eq_zero_of_nonpos
  change ¬(-1 < x ∧ x < 1) at h
  push Not at h
  rcases le_or_gt x (-1) with he | he
  · nlinarith
  · nlinarith [h he]

lemma shifted_zero (x z : ℝ) (h : cap x * cap (x-z) = 0) : shifted x z = 0 := by
  by_cases hz : z = 0
  · simp [shifted, hz]
  simp [shifted, h, sqrt_sq_eq_abs, abs_ne_zero.mpr hz]

lemma shifted_out (x z : ℝ) (h : x ∉ interval ∨ x-z ∉ interval) : shifted x z = 0 := by
  apply shifted_zero
  rcases h with h | h
  · rw [cap_out h, zero_mul]
  · rw [cap_out h, mul_zero]

lemma shifted_eq {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval) :
    shifted x (x-y) = greenKernel x y := by
  have hx' : 0 ≤ 1-x^2 := by nlinarith [hx.1, hx.2]
  have hy' : 0 ≤ 1-y^2 := by nlinarith [hy.1, hy.2]
  have hp : 0 ≤ 1-x*y := by nlinarith [sq_nonneg (x-y)]
  have he : (x-y)^2 + (cap x * cap y)^2 = (1-x*y)^2 := by
    rw [mul_pow, cap, cap, sq_sqrt hx', sq_sqrt hy']
    ring
  unfold shifted
  dsimp only
  rw [sub_sub_cancel, he, sqrt_sq hp, greenKernel, sqrt_mul hx']
  rfl

lemma shifted_continuous (z : ℝ) : Continuous (fun x => shifted x z) := by
  by_cases hz : z = 0
  · simp [hz, shifted, continuous_const]
  unfold shifted
  dsimp only
  apply continuous_const.mul
  apply Continuous.log
  · unfold cap
    fun_prop
  intro x
  have hp := mul_nonneg (cap_nonneg x) (cap_nonneg (x-z))
  positivity

lemma shifted_log_bound {x z : ℝ} (hx : x ∈ interval) (hy : x-z ∈ interval) (hz : z ≠ 0) :
    0 ≤ π * shifted x z ∧ π * shifted x z ≤ log (4 / |z|) := by
  let p := cap x * cap (x-z)
  have hp : 0 ≤ p := mul_nonneg (cap_nonneg x) (cap_nonneg _)
  have hc (t : ℝ) : cap t ≤ 1 := by
    rw [cap, sqrt_le_iff]
    exact ⟨zero_le_one, by nlinarith [sq_nonneg t]⟩
  have hp' : p ≤ 1 := mul_le_one₀ (hc _) (cap_nonneg _) (hc _)
  have h1 : |z| ≤ √(z^2 + p^2) := by
    rw [← sqrt_sq_eq_abs z]
    exact sqrt_le_sqrt (by nlinarith)
  have h2 : √(z^2 + p^2) ≤ 3 := by
    rw [sqrt_le_iff]
    have hl : -2 < z := by linarith [hx.1, hy.2]
    have hu : z < 2 := by linarith [hx.2, hy.1]
    exact ⟨by norm_num, by nlinarith⟩
  change 0 ≤ π * (1 / π * log ((√(z^2 + p^2) + p) / |z|)) ∧
    π * (1 / π * log ((√(z^2 + p^2) + p) / |z|)) ≤ _
  rw [← mul_assoc, mul_one_div_cancel pi_ne_zero, one_mul]
  have h3 : 1 ≤ (√(z^2 + p^2) + p) / |z| :=
    (one_le_div (abs_pos.mpr hz)).mpr (by linarith)
  exact ⟨log_nonneg h3, log_le_log (by linarith)
    (div_le_div_of_nonneg_right (by linarith) (abs_nonneg _))⟩

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

def rootMajorant (z : ℝ) := (Icc (0 : ℝ) 2).indicator (fun t => 32 / √t) z

lemma root_majorant_integrable : Integrable rootMajorant := by
  have hi : IntervalIntegrable (fun z : ℝ => z ^ (-(1/2) : ℝ)) volume 0 2 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  change Integrable ((Icc (0 : ℝ) 2).indicator (fun t => 32 / √t))
  rw [integrable_indicator_iff measurableSet_Icc]
  apply ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 2)).mp
    hi).const_mul (32 : ℝ) |>.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  rw [rpow_neg hz.1, sqrt_eq_rpow, div_eq_mul_inv (32 : ℝ)]

lemma root_nonneg (z : ℝ) : 0 ≤ rootMajorant z := by
  unfold rootMajorant
  exact indicator_nonneg (fun _ _ => by positivity) _

lemma log_sq_estimate {t : ℝ} (ht : 0 < t) (hl : 0 ≤ log t) : log t ^ 2 ≤ 16 * √t := by
  have he := log_le_sub_one_of_pos (show 0 < √(√t) by positivity)
  rw [log_sqrt (sqrt_nonneg _), log_sqrt ht.le] at he
  have hb := pow_le_pow_left₀ hl (show log t ≤ 4 * √(√t) by linarith) 2
  rw [mul_pow, sq_sqrt (sqrt_nonneg _)] at hb
  linarith

def majorant (z : ℝ) := rootMajorant z + rootMajorant (-z)

lemma majorant_integrable : Integrable majorant :=
  root_majorant_integrable.add root_majorant_integrable.comp_neg

lemma shifted_bound (x z : ℝ) : shifted x z ^ 2 ≤ majorant z := by
  have h0 : 0 ≤ majorant z := add_nonneg (root_nonneg _) (root_nonneg _)
  by_cases h : x ∉ interval ∨ x-z ∉ interval
  · rw [shifted_out _ _ h, zero_pow (by decide : 2 ≠ 0)]
    exact h0
  push Not at h
  by_cases hz : z = 0
  · subst z
    simpa [shifted] using h0
  have hm : |z| ≤ 2 := abs_le.mpr ⟨by linarith [h.1.1, h.2.2], by linarith [h.1.2, h.2.1]⟩
  obtain ⟨hl, hu⟩ := shifted_log_bound h.1 h.2 hz
  have hp := nonneg_of_mul_nonneg_right hl pi_pos
  have he := log_sq_estimate (show 0 < 4/|z| by positivity) (hl.trans hu)
  rw [sqrt_div (by norm_num), show √(4 : ℝ) = 2 by norm_num] at he
  calc
    _ ≤ log (4/|z|) ^ 2 := pow_le_pow_left₀ hp
      (le_trans (le_mul_of_one_le_left hp (by linarith [pi_gt_three])) hu) 2
    _ ≤ 16 * (2 / √|z|) := he
    _ = rootMajorant |z| := by
      rw [rootMajorant, indicator_of_mem (show |z| ∈ Icc (0 : ℝ) 2 from ⟨abs_nonneg _, hm⟩)]
      ring
    _ ≤ majorant z := by
      unfold majorant
      rcases le_total 0 z with e | e
      · rw [abs_of_nonneg e]
        exact le_add_of_nonneg_right (root_nonneg _)
      · rw [abs_of_nonpos e]
        exact le_add_of_nonneg_left (root_nonneg _)

lemma shifted_measurable (x : ℝ) : Measurable (shifted x) := by
  unfold shifted cap
  fun_prop

lemma shifted_mem (x : ℝ) : MemLp (shifted x) 2 volume := by
  rw [memLp_two_iff_integrable_sq (shifted_measurable x).aestronglyMeasurable]
  apply majorant_integrable.mono' ((shifted_measurable x).pow_const 2).aestronglyMeasurable
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact shifted_bound x z

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

def kernelRow (x : ℝ) : BaseSpace := (shifted_mem x).toLp _

lemma kernel_dist (x y : ℝ) : dist (kernelRow x) (kernelRow y) ^ 2 =
    ∫ z, (shifted x z - shifted y z)^2 := by
  rw [dist_formula]
  apply integral_congr_ae
  filter_upwards [(shifted_mem x).coeFn_toLp, (shifted_mem y).coeFn_toLp] with z hz hz'
  unfold kernelRow
  rw [hz, hz']

lemma kernelRow_continuous : Continuous kernelRow := by
  rw [continuous_iff_continuousAt]
  intro x
  have ht : Tendsto (fun y => dist (kernelRow y) (kernelRow x) ^ 2) (𝓝 x) (𝓝 0) := by
    simp_rw [kernel_dist]
    have he : (∫ z : ℝ, (shifted x z - shifted x z)^2) = 0 := by simp
    rw [← he]
    apply tendsto_integral_filter_of_dominated_convergence (fun z => 4 * majorant z)
    · exact Eventually.of_forall fun y =>
        (((shifted_measurable y).sub (shifted_measurable x)).pow_const 2).aestronglyMeasurable
    · refine Eventually.of_forall fun y => ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [shifted_bound y z, shifted_bound x z, sq_nonneg (shifted y z + shifted x z)]
    · exact majorant_integrable.const_mul _
    · exact ae_of_all _ fun z => ((shifted_continuous z).continuousAt.tendsto.sub
        tendsto_const_nhds).pow 2
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Function.comp_def, sqrt_zero, sqrt_sq_eq_abs, abs_of_nonneg dist_nonneg]
    using (continuous_sqrt.tendsto 0).comp ht

def translateFlip (x : ℝ) : C(ℝ, ℝ) := ⟨fun z => x-z, by fun_prop⟩

def reflectedLp (f : BaseSpace) (x : ℝ) : BaseSpace :=
  Lp.compMeasurePreserving (translateFlip x) (Measure.measurePreserving_sub_left volume x) f

lemma reflectedLp_continuous (f : BaseSpace) : Continuous (reflectedLp f) := by
  let g : C(ℝ × ℝ, ℝ) := ⟨fun z => z.1-z.2, by fun_prop⟩
  have hg : Continuous translateFlip := g.curry.continuous
  exact (continuous_const (y := f)).compMeasurePreservingLp hg
    (fun x => Measure.measurePreserving_sub_left volume x) (by norm_num)

lemma green_shift (f : ℝ → ℝ) (x : ℝ) :
    greenOp f x = ∫ z, shifted x z * f (x-z) := by
  rw [← integral_sub_left_eq_self (fun z => shifted x z * f (x-z)) volume x]
  simp_rw [sub_sub_cancel]
  rw [greenOp]
  split
  next hx =>
    rw [← integral_indicator (show MeasurableSet interval from measurableSet_Ioo)]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    dsimp only
    by_cases hy : y ∈ interval
    · rw [indicator_of_mem hy, shifted_eq hx hy]
    · rw [indicator_of_notMem hy, shifted_out x _ (.inr (by rwa [sub_sub_cancel])), zero_mul]
  next hx => simp [shifted_out x _ (.inl hx)]

lemma green_pair {f : ℝ → ℝ} (hf : MemLp f 2 volume) (x : ℝ) :
    greenOp f x = inner ℝ (kernelRow x) (reflectedLp (hf.toLp f) x) := by
  rw [green_shift, L2.inner_def]
  apply integral_congr_ae
  have hm := Measure.measurePreserving_sub_left volume x
  filter_upwards [(shifted_mem x).coeFn_toLp, Lp.coeFn_compMeasurePreserving (hf.toLp f) hm,
    hm.quasiMeasurePreserving.ae hf.coeFn_toLp] with z hz h1 h2
  rw [Real.inner_apply, kernelRow, hz]
  exact congrArg (shifted x z * ·) (h1.trans h2).symm

theorem green_continuous {f : ℝ → ℝ} (hf : MemLp f 2 volume) : Continuous (greenOp f) := by
  rw [funext (green_pair hf)]
  exact kernelRow_continuous.inner (reflectedLp_continuous _)

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {f g : ℝ → ℝ} {l : ℝ}

def GreenIdentity : Prop :=
  ∀ f : ℝ → ℝ, IsFormDomain f → IsFormDomain (greenOp f) ∧
    ∀ g : ℝ → ℝ, IsFormDomain g → energy (greenOp f) g = ∫ t in interval, f t * g t

def GreenInterior : Prop :=
  ∀ f : ℝ → ℝ, ∀ l : ℝ, 0 < l → Continuous f → IsFormDomain f →
    (∀ x, f x = l * greenOp f x) → ContDiffOn ℝ 2 f interval

lemma green_congr (he : f =ᵐ[volume] g) : greenOp f = greenOp g := by
  funext x
  rw [greenOp, greenOp]
  split
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with y hy
    rw [hy]
  · rfl

lemma green_inverse_iff :
    GreenIdentity ↔ ∀ x : graph, inclusion (inverseForm x) =ᵐ[volume] greenOp (inclusion x) := by
  constructor
  · intro h x
    have hd := (inclusion_spec x).domain
    obtain ⟨hg, he⟩ := h _ hd
    have eq : inverseForm x = liftForm hg := by
      apply ext_inner_right ℝ
      intro y
      have ht := he _ (inclusion_spec y).domain
      rw [graph_energy (lift_spec hg) (EventuallyEq.rfl (f := ⇑(inclusion y))),
        graph_pair hd (EventuallyEq.rfl (f := ⇑(inclusion x)))
          (EventuallyEq.rfl (f := ⇑(inclusion y))),
        div_eq_iff (by positivity : 2 * Real.pi ≠ 0)] at ht
      rw [inverse_inner, ht, mul_comm]
    rw [eq]
    exact lift_spec hg
  · intro h f hf
    have he : inclusion (inverseForm (liftForm hf)) =ᵐ[volume] greenOp f := by
      rw [← green_congr (lift_spec hf)]
      exact h _
    refine ⟨form_ae (inclusion_spec _).domain he, fun g hg => ?_⟩
    rw [graph_energy he (lift_spec hg), inverse_inner,
      graph_pair hf (lift_spec hf) (lift_spec hg), mul_div_cancel_left₀ _ (by positivity)]

theorem weak_green (h : GreenIdentity) (hf : IsWeakEigenfunction f l) :
    f =ᵐ[volume] fun x => l * greenOp f x := by
  let z := liftForm hf.1
  have he : inclusion z =ᵐ[volume] f := lift_spec hf.1
  have ho : z = l • inverseForm z := (weak_operator hf.1 he l).mp hf
  have hi := green_inverse_iff.mp h z
  rw [green_congr he] at hi
  apply he.symm.trans
  rw [ho, map_smul]
  apply (Lp.coeFn_smul _ _).trans
  filter_upwards [hi] with x hx
  rw [Pi.smul_apply, smul_eq_mul, hx]

theorem smooth_of_green (h : GreenIdentity) (hi : GreenInterior) : SmoothModes := by
  intro f l hl hf
  let g := fun x => l * greenOp f x
  have hc : Continuous g := continuous_const.mul (green_continuous hf.1.1)
  have he : f =ᵐ[volume] g := weak_green h hf
  refine ⟨g, he, hc, hi _ _ hl hc (form_ae hf.1 he) ?_⟩
  intro x
  rw [← green_congr he]

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

def logPrimitive (x : ℝ) := ∫ u in (0 : ℝ)..x, -log u * (1 + u^2)⁻¹

def phaseIntegral (t : ℝ) := log (1 + t^2) / 4 + logPrimitive (min t t⁻¹) / π

def boundaryDensity (t : ℝ) := t / (1 + t^2) * exp (-phaseIntegral t) / (√2 * π)

def correction (s : ℝ) := ∫ t in Ioi (0 : ℝ), boundaryDensity t * exp (-s*t)

def halfWave (s : ℝ) := if 0 < s then sin (s + π/8) - correction s else 0

lemma logPrimitive_continuous : Continuous logPrimitive := by
  apply intervalIntegral.continuous_primitive
  intro a b
  apply (intervalIntegral.intervalIntegrable_log' (a := a) (b := b)).neg.mul_continuousOn
  exact (show Continuous (fun u : ℝ => (1 + u^2)⁻¹) by fun_prop (disch := intro x; positivity)).continuousOn

lemma density_measurable : Measurable boundaryDensity := by
  have hm := logPrimitive_continuous.measurable
  unfold boundaryDensity phaseIntegral
  fun_prop

lemma phase_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ phaseIntegral t := by
  have hm : 0 ≤ min t t⁻¹ := le_min ht.le (by positivity)
  have hle : min t t⁻¹ ≤ 1 := by
    rcases le_total t 1 with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (inv_le_one_of_one_le₀ h)
  have hp : 0 ≤ logPrimitive (min t t⁻¹) :=
    intervalIntegral.integral_nonneg hm fun u hu =>
      mul_nonneg (neg_nonneg.mpr (log_nonpos hu.1 (hu.2.trans hle))) (by positivity)
  exact add_nonneg (div_nonneg (log_nonneg (by nlinarith [sq_nonneg t])) (by norm_num))
    (div_nonneg hp pi_pos.le)

lemma density_bound {t : ℝ} (ht : 0 < t) : 0 < boundaryDensity t ∧ boundaryDensity t ≤ 1 := by
  unfold boundaryDensity
  refine ⟨by positivity, ?_⟩
  have he : exp (-phaseIntegral t) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (phase_nonneg ht))
  have hd : t / (1 + t^2) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (t-1)])
  have hp : 1 ≤ √(2 : ℝ) := by norm_num
  apply (div_le_iff₀ (by positivity : 0 < √2 * π)).mpr
  rw [one_mul]
  exact (mul_le_one₀ hd (exp_pos _).le he).trans
    (one_le_mul_of_one_le_of_one_le hp (by linarith [pi_gt_three]))

lemma correction_integrable {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t => boundaryDensity t * exp (-s*t)) (Ioi 0) := by
  apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mono'
  · exact (density_measurable.mul (by fun_prop)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  obtain ⟨hl, hu⟩ := density_bound ht
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos hl (exp_pos _))]
  exact mul_le_of_le_one_left (exp_pos _).le hu

lemma correction_decay {s : ℝ} (hs : 0 < s) :
    0 ≤ correction s ∧ correction s ≤ 1/s := by
  constructor
  · exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (density_bound ht).1.le (exp_pos _).le
  · have h := neg_lt_zero.mpr hs
    have he := integral_exp_mul_Ioi h 0
    rw [mul_zero, exp_zero, neg_div_neg_eq] at he
    rw [← he, correction]
    apply integral_mono_ae (correction_integrable hs) (integrableOn_exp_mul_Ioi h 0)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_le_of_le_one_left (exp_pos _).le (density_bound ht).2

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

def blend (x : ℝ) := (1 + smoothTransition (-3*x) - smoothTransition (3*x)) / 2

def trial (j : ℕ) (x : ℝ) := blend x * halfWave (center j * (1+x)) +
  signAt j * blend (-x) * halfWave (center j * (1-x))

def carrierWave (j : ℕ) (x : ℝ) := sin (center j * (1+x) + π/8)

lemma blend_bounds (x : ℝ) : 0 ≤ blend x ∧ blend x ≤ 1 := by
  unfold blend
  constructor <;> linarith [smoothTransition.nonneg (-3*x), smoothTransition.le_one (-3*x),
    smoothTransition.nonneg (3*x), smoothTransition.le_one (3*x)]

lemma blend_sum (x : ℝ) : blend x + blend (-x) = 1 := by
  unfold blend
  rw [neg_mul, mul_neg, neg_mul, mul_neg, neg_neg]
  ring

lemma blend_zero {x : ℝ} (h : 1/3 ≤ x) : blend x = 0 := by
  rw [blend, smoothTransition.zero_of_nonpos (by linarith : -3*x ≤ 0),
    smoothTransition.one_of_one_le (by linarith : 1 ≤ 3*x)]
  norm_num

lemma sign_sq (j : ℕ) : signAt j ^ 2 = 1 := by unfold signAt; split <;> norm_num

lemma center_lower (j : ℕ) : (j : ℝ) + 1 ≤ center j := by
  unfold center
  nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) j]

lemma center_pos (j : ℕ) : 0 < center j := lt_of_lt_of_le (by positivity) (center_lower j)

lemma trial_sign (j : ℕ) (x : ℝ) : trial j (-x) = signAt j * trial j x := by
  simp only [trial, neg_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  linear_combination -(blend (-x) * halfWave (center j * (1-x))) * sign_sq j

lemma trial_out (j : ℕ) (x : ℝ) (hx : x ∉ interval) : trial j x = 0 := by
  change ¬(-1 < x ∧ x < 1) at hx
  push Not at hx
  have hp := center_pos j
  rcases le_or_gt x (-1) with h | h
  · have h1 : center j * (1+x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)
    simp [trial, halfWave, if_neg h1.not_gt, blend_zero (by linarith : 1/3 ≤ -x)]
  · have h1 : center j * (1-x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith [hx h])
    simp [trial, halfWave, if_neg h1.not_gt, blend_zero (by linarith [hx h] : 1/3 ≤ x)]

lemma carrier_match (j : ℕ) (x : ℝ) :
    sin (center j * (1-x) + π/8) = signAt j * carrierWave j x := by
  have he : center j * (1-x) + π/8 =
      ((j+1 : ℕ) : ℝ) * π - (center j * (1+x) + π/8) := by
    unfold center
    push_cast
    ring
  have hs : (-1 : ℝ)^j = signAt j := by
    unfold signAt
    split
    next h => exact (Nat.even_iff.mpr h).neg_one_pow
    next h => exact (Nat.odd_iff.mpr (by omega : j % 2 = 1)).neg_one_pow
  rw [he, sin_sub, sin_nat_mul_pi, cos_nat_mul_pi, pow_succ, hs, carrierWave]
  ring

lemma trial_error (j : ℕ) {x : ℝ} (hx : x ∈ interval) :
    carrierWave j x - trial j x = blend x * correction (center j * (1+x)) +
      signAt j * blend (-x) * correction (center j * (1-x)) := by
  have hp := center_pos j
  rw [trial, halfWave, halfWave,
    if_pos (mul_pos hp (by linarith [hx.1] : 0 < 1+x)),
    if_pos (mul_pos hp (by linarith [hx.2] : 0 < 1-x)), carrier_match, ← carrierWave]
  linear_combination -carrierWave j x * blend_sum x -
    blend (-x) * carrierWave j x * sign_sq j

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

def middle := Ioc (-(1/2) : ℝ) (1/2)

lemma large_center {j : ℕ} (hj : 16 ≤ j) : 16 ≤ center j := by
  have he : (16 : ℝ) ≤ j := by exact_mod_cast hj
  linarith [center_lower j]

lemma trial_middle {j : ℕ} (hj : 16 ≤ j) {x : ℝ} (hx : x ∈ middle) :
    |carrierWave j x - trial j x| ≤ 1/8 := by
  have hp := large_center hj
  have he (t : ℝ) (ht : 1/2 ≤ t) : |correction (center j * t)| ≤ 1/8 := by
    have h : (8 : ℝ) ≤ center j * t := by nlinarith
    obtain ⟨hl, hu⟩ := correction_decay (by linarith : 0 < center j * t)
    rw [abs_of_nonneg hl]
    exact hu.trans (by gcongr)
  have h1 := he (1+x) (by linarith [hx.1])
  have h2 := he (1-x) (by linarith [hx.2])
  have hs : |signAt j| = 1 := by unfold signAt; split <;> norm_num
  rw [trial_error j (show x ∈ interval from ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (blend_bounds x).1,
    abs_of_nonneg (blend_bounds (-x)).1]
  exact (add_le_add (mul_le_mul_of_nonneg_left h1 (blend_bounds _).1)
    (mul_le_mul_of_nonneg_left h2 (blend_bounds _).1)).trans
      (by rw [← add_mul, blend_sum, one_mul])

lemma carrier_mass {j : ℕ} (hj : 16 ≤ j) :
    (3 : ℝ)/8 ≤ ∫ x in middle, carrierWave j x ^ 2 := by
  let a := center j + π/8
  have he (x : ℝ) : carrierWave j x ^ 2 = sin (center j * x + a) ^ 2 := by
    unfold carrierWave a
    ring_nf
  simp_rw [he]
  rw [middle, ← intervalIntegral.integral_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2),
    intervalIntegral.integral_comp_mul_add (fun t => sin t ^ 2) (center_pos j).ne' a,
    integral_sin_sq, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ (center_pos j)]
  have h (t : ℝ) : |sin t * cos t| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_sin_le_one _) (abs_nonneg _) (abs_cos_le_one _)
  linarith [large_center hj, (abs_le.mp (h (center j * -(1/2) + a))).1,
    (abs_le.mp (h (center j * (1/2) + a))).2]

lemma trial_mass {j : ℕ} (hj : 16 ≤ j) (hd : IsFormDomain (trial j)) :
    1/4 ≤ ‖inclusion (liftForm hd)‖ := by
  have hi : Integrable (fun x => trial j x ^ 2) := hd.1.integrable_sq
  have hc : IntegrableOn (fun x => carrierWave j x ^ 2) middle :=
    (show Continuous (fun x => carrierWave j x ^ 2) by
      unfold carrierWave; fun_prop).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hk : IntegrableOn (fun _ => (1/32 : ℝ)) middle := by
    unfold middle
    exact integrable_const _
  have h := setIntegral_mono_on hc ((hi.integrableOn.const_mul (2 : ℝ)).add hk)
    measurableSet_Ioc (fun x hx => by
      have he := trial_middle hj hx
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (carrierWave j x - 2 * trial j x),
        pow_le_pow_left₀ (abs_nonneg _) he 2, sq_abs (carrierWave j x - trial j x)])
  simp only [Pi.add_apply] at h
  rw [integral_add (hi.integrableOn.const_mul _) hk, integral_const_mul, setIntegral_const,
    middle, volume_real_Ioc, smul_eq_mul] at h
  norm_num at h
  have ht : ‖inclusion (liftForm hd)‖ ^ 2 = ∫ x, trial j x ^ 2 := by
    rw [lp_square]
    exact integral_congr_ae ((lift_spec hd).mono fun _ hx => congrArg (· ^ 2) hx)
  have hu := setIntegral_le_integral (s := middle) hi (ae_of_all _ fun _ => sq_nonneg _)
  have hl := (carrier_mass hj).trans h
  unfold middle at hu
  nlinarith [norm_nonneg (inclusion (liftForm hd))]

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746


/-- The forcing term in the weak defect equation need only be controlled on the interval. -/
def TrialDefect (j : ℕ) (B : ℝ) : Prop :=
  IsFormDomain (trial j) ∧ ∃ r : ℝ → ℝ, MemLp r 2 volume ∧
    (∫ t, r t ^ 2) ≤ (B / center j)^2 ∧
    ∀ g : ℝ → ℝ, IsFormDomain g →
      energy (trial j) g - center j * (∫ t in interval, trial j t * g t) =
        ∫ t in interval, r t * g t

lemma trial_quasimode {j : ℕ} (hj : 16 ≤ j) {B : ℝ} (hb : 0 ≤ B)
    (hd : TrialDefect j B) : Quasimode (signAt j) (center j) (4 * B / ((j : ℝ) + 1)) := by
  obtain ⟨ht, r, hr, hi, he⟩ := hd
  let z := liftForm ht
  have hz : 1/4 ≤ ‖inclusion z‖ := trial_mass hj ht
  refine ⟨z, sector_lift _ (trial_sign j), ?_, hr.toLp r, ?_, ?_⟩
  · intro e
    rw [e, map_zero, norm_zero] at hz
    norm_num at hz
  · have hn : ‖hr.toLp r‖ ^ 2 = ∫ t, r t ^ 2 := by
      rw [lp_square]
      exact integral_congr_ae (hr.coeFn_toLp.mono fun _ hx => congrArg (· ^ 2) hx)
    have hp := center_pos j
    calc
      _ ≤ B / center j := le_of_sq_le_sq (hn.trans_le hi) (by positivity)
      _ ≤ B / ((j : ℝ) + 1) := by gcongr; exact center_lower j
      _ = 4 * B / ((j : ℝ) + 1) * (1/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)
  · intro y
    have hy := (inclusion_spec y).domain
    have e := he _ hy
    rw [graph_energy (lift_spec ht) (EventuallyEq.rfl (f := ⇑(inclusion y))),
      graph_pair ht (lift_spec ht) (EventuallyEq.rfl (f := ⇑(inclusion y)))] at e
    have er : (∫ t in interval, r t * inclusion y t) =
        inner ℝ (inclusion y) (hr.toLp r) := by
      simp_rw [mul_comm (r _) (inclusion y _)]
      rw [wholePair _ hy, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hr.coeFn_toLp] with t ht'
      rw [Real.inner_apply, ht']
    rw [real_inner_comm z y, coeff, real_inner_comm (inclusion z) (inclusion y)]
    exact e.trans er

def ResidualBound : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j : ℕ in atTop, TrialDefect j B

lemma boundary_of_defect (h : ResidualBound) : BoundaryTrials := by
  obtain ⟨B, hb, he⟩ := h
  refine ⟨4*B, ?_⟩
  filter_upwards [he, eventually_ge_atTop 16] with j hj hn
  exact trial_quasimode hn hb hj

theorem of_green_strip_defect (hg : GreenIdentity) (hi : GreenInterior)
    (ht : StripTests) (hd : ResidualBound) : type_of% @OMA.S_mo_433746.main :=
  of_analytic_estimates (smooth_of_green hg hi) ht (boundary_of_defect hd)

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Polynomial Polynomial.Chebyshev Real

def cheb (k : ℕ) (x : ℝ) := (U ℝ (k : ℤ)).eval x

lemma cheb_continuous (k : ℕ) : Continuous (cheb k) :=
  (U ℝ (k : ℤ)).continuous

lemma cheb_source (k : ℕ) {x : ℝ} (hx : x ∈ interval) :
    cheb k x = sineSource (k+1) x := by
  have he := U_real_cos (arccos x) k
  rw [cos_arccos hx.1.le hx.2.le] at he
  have hp := sin_pos_of_pos_of_lt_pi (arccos_pos.mpr hx.2) (arccos_lt_pi.mpr hx.1)
  rw [sineSource, eq_div_iff hp.ne', cheb, he, sineWave]
  push_cast
  rfl

lemma cheb_step (k : ℕ) (x : ℝ) :
    x * cheb (k+1) x = (cheb (k+2) x + cheb k x) / 2 := by
  simp only [cheb, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, U_add_two, eval_sub,
    eval_mul, eval_ofNat, eval_X]
  ring

variable {f : ℝ → ℝ}

lemma interval_mul (hf : IntegrableOn f interval) {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun x => f x * g x) interval :=
  hf.mul_continuousOn_of_subset hg.continuousOn measurableSet_Ioo isCompact_Icc
    Ioo_subset_Icc_self

lemma cheb_moments (hf : IntegrableOn f interval)
    (h : ∀ k, (∫ x in interval, f x * cheb k x) = 0) (n k : ℕ) :
    (∫ x in interval, f x * (x^n * cheb k x)) = 0 := by
  induction n generalizing k with
  | zero => simpa using h k
  | succ n ih =>
    have hi (i : ℕ) : IntegrableOn (fun x => f x * (x^n * cheb i x)) interval :=
      interval_mul hf ((continuous_id.pow n).mul (cheb_continuous _))
    cases k with
    | zero =>
      have e (x : ℝ) : f x * (x^(n+1) * cheb 0 x) = f x * (x^n * cheb 1 x) / 2 := by
        simp [cheb, U_one, U_zero]
        ring
      simp_rw [e]
      rw [integral_div, ih, zero_div]
    | succ k =>
      have e (x : ℝ) : f x * (x^(n+1) * cheb (k+1) x) =
          (f x * (x^n * cheb (k+2) x) + f x * (x^n * cheb k x)) / 2 := by
        rw [pow_succ, mul_assoc (x^n), cheb_step]
        ring
      simp_rw [e]
      rw [integral_div, integral_add (hi _) (hi _), ih, ih, add_zero, zero_div]

lemma cheb_polynomial (hf : IntegrableOn f interval)
    (h : ∀ k, (∫ x in interval, f x * cheb k x) = 0) (p : Polynomial ℝ) :
    (∫ x in interval, f x * p.eval x) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [eval_add, mul_add]
    rw [integral_add (interval_mul hf p.continuous) (interval_mul hf q.continuous), hp, hq,
      add_zero]
  | monomial n a =>
    have he : (∫ x in interval, f x * x^n) = 0 := by
      simpa [cheb, U_zero] using cheb_moments hf h n 0
    simp_rw [eval_monomial, mul_left_comm (f _) a]
    rw [integral_const_mul, he, mul_zero]

theorem cheb_dense (hf : IntegrableOn f interval)
    (h : ∀ k, (∫ x in interval, f x * cheb k x) = 0) :
    ∀ᵐ x ∂volume.restrict interval, f x = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg _
  let C := ∫ x in interval, |f x|
  have hc : 0 ≤ C := integral_nonneg (fun _ => abs_nonneg _)
  apply abs_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _)
  let δ := ε / (C+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g
    hg.continuous.continuousOn δ hd
  have hi := interval_mul hf (p.continuous.sub hg.continuous)
  have hb : |∫ x in interval, f x * (p.eval x - g x)| ≤ C * δ := by
    apply (abs_integral_le_integral_abs).trans
    rw [show C * δ = ∫ x in interval, |f x| * δ by rw [integral_mul_const]]
    apply setIntegral_mono_on hi.abs (hf.abs.mul_const δ) measurableSet_Ioo
    intro x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hp x (Ioo_subset_Icc_self hx)).le (abs_nonneg _)
  simp_rw [mul_sub] at hb
  rw [integral_sub (interval_mul hf p.continuous) (interval_mul hf hg.continuous),
    cheb_polynomial hf h, zero_sub, abs_neg] at hb
  simp_rw [smul_eq_mul, mul_comm (g _) (f _)]
  rw [zero_add]
  exact hb.trans (by unfold δ; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith)

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real
variable {f g : ℝ → ℝ}

lemma green_row_integrable {x : ℝ} (hx : x ∈ interval) :
    IntegrableOn (greenKernel x) interval := by
  by_contra h
  have hp : 0 < 1-x^2 := by nlinarith [hx.1, hx.2]
  exact (sqrt_pos.mpr hp).ne' ((green_mass hx).symm.trans (integral_undef h))

lemma green_integrable_pair (hf : IntegrableOn f interval) :
    Integrable (fun z : ℝ × ℝ => greenKernel z.1 z.2 * f z.1)
      ((volume.restrict interval).prod (volume.restrict interval)) := by
  have hm : Measurable (fun z : ℝ × ℝ => greenKernel z.1 z.2) := by
    unfold greenKernel
    fun_prop
  apply (integrable_prod_iff (hm.aestronglyMeasurable.mul
    (hf.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))).mpr
  constructor
  · filter_upwards [ae_restrict_mem (show MeasurableSet interval from measurableSet_Ioo)] with x hx
    exact (green_row_integrable hx).mul_const (f x)
  · have hi := interval_mul hf.abs (g := cap) (by unfold cap; fun_prop)
    apply hi.congr
    filter_upwards [ae_restrict_mem (show MeasurableSet interval from measurableSet_Ioo)] with x hx
    change |f x| * cap x = ∫ y in interval, ‖greenKernel x y * f x‖
    rw [cap, ← green_mass hx, mul_comm, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet interval from measurableSet_Ioo)] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (green_nonneg hx hy)]

lemma green_dual (hf : IntegrableOn f interval) (hg : Continuous g) :
    (∫ y in interval, greenOp f y * g y) = ∫ x in interval, f x * greenOp g x := by
  let μ := volume.restrict interval
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  have hb : ∀ᵐ z ∂μ.prod μ, ‖g z.2‖ ≤ C := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (show ∀ᵐ y ∂μ, y ∈ interval from ae_restrict_mem measurableSet_Ioo)] with z hz
    exact hC _ (Ioo_subset_Icc_self hz)
  let F := fun x y => g y * (greenKernel x y * f x)
  have hi : Integrable (Function.uncurry F) (μ.prod μ) :=
    (green_integrable_pair hf).bdd_mul (hg.comp continuous_snd).aestronglyMeasurable hb
  refine Eq.trans ?_ ((integral_integral_swap hi).symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet interval from measurableSet_Ioo)] with y hy
    rw [greenOp, if_pos hy, mul_comm, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only [F]; rw [green_symm y x])
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet interval from measurableSet_Ioo)] with x hx
    rw [greenOp, if_pos hx, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by unfold F; ring)

lemma green_cheb (k : ℕ) {x : ℝ} (hx : x ∈ interval) :
    greenOp (cheb k) x = sineWave (k+1) x / ((k+1 : ℕ) : ℝ) := by
  rw [← green_sine_source (k+1) (Nat.succ_pos k) hx, greenOp, greenOp, if_pos hx, if_pos hx]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet interval from measurableSet_Ioo)] with y hy
  rw [cheb_source k hy]

lemma green_cheb_pair (hf : IntegrableOn f interval) (k : ℕ) :
    (∫ y in interval, greenOp f y * cheb k y) =
      (∫ x in interval, f x * sineWave (k+1) x) / ((k+1 : ℕ) : ℝ) := by
  rw [green_dual hf (cheb_continuous _), ← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet interval from measurableSet_Ioo)] with x hx
  rw [green_cheb k hx, mul_div_assoc]

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746


def WaveTests : Prop :=
  ∀ k : ℕ, IsFormDomain (sineWave (k+1)) ∧ ∀ g : ℝ → ℝ, IsFormDomain g →
    energy (sineWave (k+1)) g = ((k+1 : ℕ) : ℝ) * ∫ t in interval, g t * cheb k t

lemma inverse_energy (x : graph) {g : ℝ → ℝ} (hg : IsFormDomain g) :
    energy g (inclusion (inverseForm x)) = ∫ t in interval, inclusion x t * g t := by
  rw [graph_energy (lift_spec hg) (EventuallyEq.rfl (f := ⇑(inclusion (inverseForm x)))),
    graph_pair (inclusion_spec x).domain (EventuallyEq.rfl (f := ⇑(inclusion x))) (lift_spec hg),
    real_inner_comm (inverseForm x), inverse_inner, mul_div_cancel_left₀ _ (by positivity)]

lemma inverse_moments (h : WaveTests) (x : graph) (k : ℕ) :
    (∫ t in interval, inclusion (inverseForm x) t * cheb k t) =
      ∫ t in interval, greenOp (inclusion x) t * cheb k t := by
  obtain ⟨hd, he⟩ := h k
  have hu := he _ (inclusion_spec (inverseForm x)).domain
  rw [inverse_energy x hd] at hu
  rw [green_cheb_pair (formL1 (inclusion_spec x).domain).integrableOn, hu,
    mul_div_cancel_left₀ _ (by positivity)]

theorem green_identity_of_waves (h : WaveTests) : GreenIdentity := by
  rw [green_inverse_iff]
  intro x
  let f := inclusion (inverseForm x)
  let g := greenOp (inclusion x)
  have hf : IntegrableOn f interval := (formL1 (inclusion_spec _).domain).integrableOn
  have hg : IntegrableOn g interval :=
    (green_continuous (inclusion_spec x).domain.1).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hi : ∀ᵐ t ∂volume.restrict interval, f t - g t = 0 := by
    apply cheb_dense (f := fun t => f t - g t) (hf.sub hg)
    intro k
    simp_rw [sub_mul]
    rw [integral_sub (interval_mul hf (cheb_continuous _))
      (interval_mul hg (cheb_continuous _)), sub_eq_zero]
    exact inverse_moments h x k
  rw [ae_restrict_iff' (show MeasurableSet interval from measurableSet_Ioo)] at hi
  filter_upwards [hi, (inclusion_spec (inverseForm x)).1] with t ht he
  by_cases hmem : t ∈ interval
  · exact sub_eq_zero.mp (ht hmem)
  rw [he hmem, greenOp, if_neg hmem]

lemma green_sine_wave (k : ℕ) (x : ℝ) :
    ((k+1 : ℕ) : ℝ) * greenOp (cheb k) x = sineWave (k+1) x := by
  by_cases hx : x ∈ interval
  · rw [green_cheb k hx, mul_div_cancel₀ _ (by positivity)]
  rw [greenOp, if_neg hx, mul_zero, sineWave]
  change ¬(-1 < x ∧ x < 1) at hx
  push Not at hx
  rcases le_or_gt x (-1) with hl | hl
  · rw [Real.arccos_of_le_neg_one hl, Real.sin_nat_mul_pi]
  rw [Real.arccos_of_one_le (hx hl), mul_zero, Real.sin_zero]

lemma wave_continuous (k : ℕ) : Continuous (sineWave k) := by
  unfold sineWave
  fun_prop

lemma wave_out (k : ℕ) {x : ℝ} (hx : x ∉ interval) : sineWave (k+1) x = 0 := by
  rw [← green_sine_wave, greenOp, if_neg hx, mul_zero]

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {f g h : ℝ → ℝ}

lemma forced_zoom (hf : Continuous f) (gd : IsFormDomain g) :
    Tendsto (fun r => ∫ x, zoom r f x * g x) (𝓝[<] 1) (𝓝 (∫ x, f x * g x)) := by
  obtain ⟨M, hb⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun x => M * |g x|)
  · exact Eventually.of_forall fun r =>
      (show Continuous (zoom r f) by unfold zoom; fun_prop).aestronglyMeasurable.mul
        gd.1.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds zero_lt_one)] with r hr hr'
    filter_upwards [gd.2.1] with x hx
    by_cases he : x ∈ interval
    · have hi : r * x ∈ Icc (-1 : ℝ) 1 := by
        have h1 : r < 1 := hr
        have h2 : 0 < r := hr'
        constructor <;> nlinarith [he.1, he.2]
      rw [norm_mul, Real.norm_eq_abs (g x)]
      exact mul_le_mul_of_nonneg_right (hb _ hi) (abs_nonneg _)
    · simp [hx he]
  · exact (formL1 gd).abs.const_mul _
  · filter_upwards with x
    have ht := (show Continuous (fun r : ℝ => f (r*x)) by fun_prop).continuousWithinAt
      (x := 1) (s := Iio 1)
    simpa only [one_mul, zoom] using ht.tendsto.mul_const (g x)

lemma forced_scale {r : ℝ} (hr : 0 < r)
    (he : energy h (zoom r⁻¹ g) = ∫ x, f x * zoom r⁻¹ g x) :
    energy (zoom r h) g = r * ∫ x, zoom r f x * g x := by
  have hz : zoom r (zoom r⁻¹ g) = g := by
    ext x
    simp [zoom, inv_mul_cancel_left₀ hr.ne']
  have e := scale_energy h (zoom r⁻¹ g) hr
  rw [hz] at e
  rw [energy_pair, e, ← energy_pair, he]
  have hi := Measure.integral_comp_inv_smul_of_nonneg volume (fun x => zoom r f x * g x) hr.le
  simpa only [zoom, smul_eq_mul, mul_inv_cancel_left₀ hr.ne', Module.finrank_self, pow_one]
    using hi

theorem pv_forcing (hc : Continuous h) (hs : ContDiffOn ℝ 2 h interval)
    (hd : IsFormDomain h) (hf : Continuous f)
    (hp : ∀ x ∈ interval, Tendsto (truncatedOperator h x) (𝓝[>] 0) (𝓝 (f x)))
    (gd : IsFormDomain g) : energy h g = ∫ x in interval, g x * f x := by
  rw [wholePair f gd]
  simp_rw [mul_comm (g _) (f _)]
  have lhs := (energy_zoom hc hd gd).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have rhs := (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Iio 1))).mul
    (forced_zoom hf gd)
  rw [one_mul] at rhs
  apply tendsto_nhds_unique lhs
  apply rhs.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds zero_lt_one)] with r hr1 hr
  have hi : Icc (-r) r ⊆ interval := fun _ hx =>
    ⟨lt_of_lt_of_le (neg_lt_neg hr1) hx.1, lt_of_le_of_lt hx.2 hr1⟩
  apply Eq.symm
  apply forced_scale hr
  have gz := shrink_zero gd hr
  rw [test_identity hc hs hd (shrink_domain gd hr hr1) isCompact_Icc hi gz]
  apply integral_congr_ae
  filter_upwards [gz] with x hx
  by_cases hx' : x ∈ Icc (-r) r
  · rw [tendsto_nhds_unique (pv_limit hc hs hd (hi hx')) (hp x (hi hx'))]
  · simp [hx hx']

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

def edgeWeight (x : ℝ) :=
  majorant (1-x) + majorant (1+x) + 2 * (1+x^2)⁻¹

lemma weight_integrable : Integrable edgeWeight :=
  ((majorant_integrable.comp_sub_left 1).add (majorant_integrable.comp_add_left 1)).add
    (integrable_inv_one_add_sq.const_mul _)

lemma majorant_nonneg (x : ℝ) : 0 ≤ majorant x := add_nonneg (root_nonneg _) (root_nonneg _)

lemma weight_floor (x : ℝ) : 2 * (1+x^2)⁻¹ ≤ edgeWeight x :=
  le_add_of_nonneg_left (add_nonneg (majorant_nonneg _) (majorant_nonneg _))

lemma weight_nonneg (x : ℝ) : 0 ≤ edgeWeight x :=
  le_trans (by positivity) (weight_floor _)

lemma majorant_lower {t : ℝ} (h : |t| ≤ 2) (ht : t ≠ 0) : 1 ≤ √|t| * majorant t := by
  have e : rootMajorant |t| ≤ majorant t := by
    unfold majorant
    rcases le_total 0 t with he | he
    · rw [abs_of_nonneg he]; exact le_add_of_nonneg_right (root_nonneg _)
    · rw [abs_of_nonpos he]; exact le_add_of_nonneg_left (root_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left e (sqrt_nonneg _))
  rw [rootMajorant, indicator_of_mem (show |t| ∈ Icc (0 : ℝ) 2 from ⟨abs_nonneg _, h⟩),
    mul_div_cancel₀ _ (by positivity)]
  norm_num

lemma weight_edge {x : ℝ} (h : |x| ≤ 2) (hn : |x| ≠ 1) :
    1 ≤ √(abs (1 - |x|)) * edgeWeight x := by
  have hh : abs (1 - |x|) ≤ 2 := abs_le.mpr ⟨by linarith, by linarith [abs_nonneg x]⟩
  apply le_trans (majorant_lower hh (sub_ne_zero.mpr (Ne.symm hn)))
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  unfold edgeWeight
  apply le_add_of_le_of_nonneg _ (by positivity)
  rcases le_total 0 x with he | he
  · rw [abs_of_nonneg he]; exact le_add_of_nonneg_right (majorant_nonneg _)
  · rw [abs_of_nonpos he, sub_neg_eq_add]; exact le_add_of_nonneg_left (majorant_nonneg _)

lemma interval_abs {x : ℝ} (hx : x ∈ interval) : |x| < 1 := abs_lt.mpr hx

lemma weight_cap {x : ℝ} (hx : x ∈ interval) : 1 ≤ cap x * edgeWeight x := by
  have ha := interval_abs hx
  apply le_trans (weight_edge (by linarith : |x| ≤ 2) ha.ne)
  apply mul_le_mul_of_nonneg_right _ (weight_nonneg _)
  rw [abs_of_nonneg (sub_nonneg.mpr ha.le), cap]
  apply sqrt_le_sqrt
  nlinarith [sq_abs x, abs_nonneg x]

lemma weight_one {x : ℝ} (hx : x ∈ interval) : 1 ≤ edgeWeight x := by
  apply le_trans _ (weight_floor x)
  rw [← div_eq_mul_inv, one_le_div (by positivity)]
  nlinarith [hx.1, hx.2]

lemma weight_apart {x y : ℝ} (hx : x ∈ interval) (hy : 1 < |y|) (hy' : |y| ≤ 2) :
    1 ≤ |x-y| * (edgeWeight x * edgeWeight y) := by
  have ha := interval_abs hx
  have he := one_le_mul_of_one_le_of_one_le
    (weight_edge (by linarith : |x| ≤ 2) ha.ne) (weight_edge hy' hy.ne')
  rw [mul_mul_mul_comm] at he
  apply le_trans he
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (weight_nonneg _) (weight_nonneg _))
  have hd : |y| - |x| ≤ |x-y| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
  rw [← sqrt_mul (abs_nonneg _), sqrt_le_iff, abs_of_nonneg (sub_nonneg.mpr ha.le),
    abs_of_nonpos (sub_nonpos.mpr hy.le)]
  exact ⟨abs_nonneg _, by nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ |y|-|x|) hd 2]⟩

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

lemma cap_square {x : ℝ} (hx : x ∈ interval) : cap x ^ 2 = 1-x^2 :=
  sq_sqrt (by nlinarith [hx.1, hx.2])

lemma cap_pair {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval) :
    (cap x - cap y)^2 ≤ (x-y)^2 * (edgeWeight x * edgeWeight y) := by
  have he : (cap x - cap y) * (cap x + cap y) = (y-x) * (x+y) := by
    nlinarith [cap_square hx, cap_square hy]
  have hh : (cap x - cap y)^2 * (cap x + cap y)^2 ≤ (x-y)^2 * 4 := by
    rw [← mul_pow, he, mul_pow, sub_sq_comm y]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have h1 : -2 ≤ x+y := by linarith [hx.1, hy.1]
    have h2 : x+y ≤ 2 := by linarith [hx.2, hy.2]
    nlinarith
  have hk : (cap x - cap y)^2 * (cap x * cap y) ≤ (x-y)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left
      (show 4 * (cap x * cap y) ≤ (cap x + cap y)^2 by nlinarith [sq_nonneg (cap x-cap y)])
      (sq_nonneg (cap x-cap y))]
  have hw := one_le_mul_of_one_le_of_one_le (weight_cap hx) (weight_cap hy)
  rw [mul_mul_mul_comm] at hw
  exact (le_mul_of_one_le_right (sq_nonneg _) hw).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk (mul_nonneg (weight_nonneg _) (weight_nonneg _)))

lemma cap_exterior {x y : ℝ} (hx : x ∈ interval) (hy : 1 < |y|) :
    cap x ^ 2 ≤ 4 * (x-y)^2 * (edgeWeight x * edgeWeight y) := by
  have hd : |y| - |x| ≤ |x-y| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
  have ha := interval_abs hx
  rw [cap_square hx]
  rcases le_or_gt |y| 2 with he | he
  · have hh := weight_apart hx hy he
    have h1 : 1-x^2 ≤ 2 * |x-y| := by nlinarith [sq_abs x, sq_nonneg (1-|x|)]
    have ht := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4 * |x-y| by positivity)
    rw [mul_one, ← mul_assoc, mul_assoc 4, ← sq, sq_abs] at ht
    linarith [abs_nonneg (x-y)]
  · have h1 : 1 + y^2 ≤ 8 * (x-y)^2 := by
      have hh : |y| ≤ 2 * |x-y| := by linarith
      have ht := pow_le_pow_left₀ (abs_nonneg _) hh 2
      rw [mul_pow, sq_abs, sq_abs] at ht
      nlinarith [sq_abs y]
    have h2 : 1 ≤ 4 * (x-y)^2 * (2 * (1+y^2)⁻¹) := by
      rw [← mul_assoc, ← div_eq_mul_inv, one_le_div (by positivity)]
      linarith
    exact le_trans (show 1-x^2 ≤ 1 by nlinarith [sq_nonneg x]) (h2.trans
      (mul_le_mul_of_nonneg_left ((weight_floor y).trans
        (le_mul_of_one_le_left (weight_nonneg _) (weight_one hx))) (by positivity)))

lemma ae_off_edges : ∀ᵐ x ∂(volume : Measure ℝ), |x| ≠ 1 := by
  have he (x : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ x := by simp [ae_iff]
  filter_upwards [he 1, he (-1)] with t ht ht'
  rcases le_total 0 t with h | h
  · rwa [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  exact fun e => ht' (by linarith)

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

lemma cap_mul_inside {p : ℝ → ℝ} {M L x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval)
    (hm : |p x| ≤ M) (hl : |p x - p y| ≤ L * |x-y|) :
    (cap x * p x - cap y * p y)^2 ≤ (4*M^2 + 2*L^2) * ((x-y)^2 *
      (edgeWeight x * edgeWeight y)) := by
  let D := (x-y)^2 * (edgeWeight x * edgeWeight y)
  have hp : 0 ≤ D := mul_nonneg (sq_nonneg _)
    (mul_nonneg (weight_nonneg _) (weight_nonneg _))
  have h1 : ((cap x-cap y)*p x)^2 ≤ D*M^2 := by
    rw [mul_pow]
    have he := pow_le_pow_left₀ (abs_nonneg _) hm 2
    rw [sq_abs] at he
    exact mul_le_mul (cap_pair hx hy) he (sq_nonneg _) hp
  have h2 : (cap y * (p x - p y))^2 ≤ D*L^2 := by
    rw [mul_pow]
    have he := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs, mul_pow, sq_abs, mul_comm] at he
    have hd : (x-y)^2 ≤ D := le_mul_of_one_le_right (sq_nonneg _)
      (one_le_mul_of_one_le_of_one_le (weight_one hx) (weight_one hy))
    exact (mul_le_of_le_one_left (sq_nonneg _) (by
      rw [cap_square hy]; nlinarith [sq_nonneg y])).trans
      (he.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _)))
  change _ ≤ _ * D
  have he (a b : ℝ) : (a+b)^2 ≤ 2*a^2 + 2*b^2 := by nlinarith [sq_nonneg (a-b)]
  rw [show cap x * p x - cap y * p y = (cap x - cap y)*p x + cap y*(p x - p y) by ring]
  exact (he _ _).trans (by linarith [mul_nonneg hp (sq_nonneg M)])

lemma cap_mul_bound {p : ℝ → ℝ} {M L : ℝ}
    (hm : ∀ x ∈ interval, |p x| ≤ M)
    (hl : ∀ x ∈ interval, ∀ y ∈ interval, |p x - p y| ≤ L * |x-y|)
    {x y : ℝ} (hx : x ∈ interval) (hn : |y| ≠ 1) :
    (cap x * p x - cap y * p y)^2 ≤ (4*M^2 + 2*L^2) * ((x-y)^2 *
      (edgeWeight x * edgeWeight y)) := by
  by_cases hy : y ∈ interval
  · exact cap_mul_inside hx hy (hm x hx) (hl x hx y hy)
  have he : 1 < |y| := lt_of_le_of_ne (le_of_not_gt fun h => hy (abs_lt.mp h)) (Ne.symm hn)
  rw [cap_out hy, zero_mul, sub_zero, mul_pow]
  have hp := pow_le_pow_left₀ (abs_nonneg _) (hm x hx) 2
  rw [sq_abs] at hp
  have h1 := cap_exterior hx he
  have h2 := mul_le_mul h1 hp (sq_nonneg _) ((sq_nonneg _).trans h1)
  exact h2.trans (by
    linarith [mul_nonneg (sq_nonneg L) (mul_nonneg (sq_nonneg (x-y))
      (mul_nonneg (weight_nonneg x) (weight_nonneg y)))])

theorem cap_mul_domain {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) :
    IsFormDomain (fun x => cap x * p x) := by
  let g := fun x => cap x * p x
  have hc : Continuous g := (show Continuous cap by unfold cap; fun_prop).mul hp.continuous
  have hz (x) (hx : x ∉ interval) : g x = 0 := by simp [g, cap_out hx]
  have hs : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (show Function.support g ⊆ Icc (-1) 1 from fun x hx =>
      Ioo_subset_Icc_self (by_contra fun hn => hx (hz _ hn)))
  obtain ⟨M, hm⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hp.continuous.continuousOn
  obtain ⟨L, hl⟩ := hp.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-1) 1) isCompact_Icc
  have hb {x y : ℝ} := cap_mul_bound (x := x) (y := y) (p := p) (M := M) (L := L)
    (fun x hx => by simpa only [Real.norm_eq_abs] using hm x (Ioo_subset_Icc_self hx))
    (fun x hx y hy => by
      simpa only [Real.dist_eq] using hl.dist_le_mul x (Ioo_subset_Icc_self hx) y
        (Ioo_subset_Icc_self hy))
  refine ⟨hc.memLp_of_hasCompactSupport hs, ae_of_all _ hz, ?_⟩
  let B := 4*M^2 + 2*(L : ℝ)^2
  apply ((weight_integrable.mul_prod weight_integrable).const_mul B).mono'
  · apply Measurable.aestronglyMeasurable
    unfold cap
    have := hp.continuous
    fun_prop
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_off_edges,
    Measure.quasiMeasurePreserving_snd.ae ae_off_edges] with z h1 h2
  change ‖(g z.1 - g z.2)^2 / (z.1-z.2)^2‖ ≤ B * (edgeWeight z.1 * edgeWeight z.2)
  have hn : 0 ≤ B * (edgeWeight z.1 * edgeWeight z.2) :=
    mul_nonneg (by unfold B; positivity) (mul_nonneg (weight_nonneg _) (weight_nonneg _))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases he : z.1 - z.2 = 0
  · simp only [he, zero_pow (by decide : 2 ≠ 0), div_zero]
    exact hn
  rw [div_le_iff₀ (sq_pos_of_ne_zero he), mul_assoc, mul_comm _ ((z.1-z.2)^2)]
  by_cases hx : z.1 ∈ interval
  · exact hb hx h2
  by_cases hy : z.2 ∈ interval
  · rw [sub_sq_comm (g _), sub_sq_comm z.1, mul_comm (edgeWeight z.1)]
    exact hb hy h1
  rw [hz _ hx, hz _ hy, sub_zero, zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (by unfold B; positivity) (mul_nonneg (sq_nonneg _)
    (mul_nonneg (weight_nonneg _) (weight_nonneg _)))

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

lemma wave_factor (k : ℕ) (x : ℝ) :
    sineWave (k+1) x = cap x * cheb k x := by
  by_cases hx : x ∈ interval
  · have hp := sin_pos_of_pos_of_lt_pi (arccos_pos.mpr hx.2) (arccos_lt_pi.mpr hx.1)
    rw [cheb_source k hx, sineSource, cap, ← sin_arccos, mul_div_cancel₀ _ hp.ne']
  rw [wave_out k hx, cap_out hx, zero_mul]

lemma wave_domain (k : ℕ) : IsFormDomain (sineWave (k+1)) := by
  rw [funext (wave_factor k)]
  apply cap_mul_domain
  simpa only [Polynomial.coe_aeval_eq_eval] using!
    (Polynomial.Chebyshev.U ℝ (k : ℤ)).contDiff_aeval (𝕜 := ℝ) 1

lemma wave_smooth (k : ℕ) : ContDiffOn ℝ 2 (sineWave k) interval := by
  have hc : ContDiffOn ℝ 2 arccos interval :=
    fun _ hx => (contDiffAt_arccos hx.1.ne' hx.2.ne).contDiffWithinAt
  exact contDiff_sin.comp_contDiffOn (contDiffOn_const.mul hc)

def WavePV : Prop :=
  ∀ k : ℕ, ∀ x ∈ interval,
    Tendsto (truncatedOperator (sineWave (k+1)) x) (𝓝[>] 0)
      (𝓝 (((k+1 : ℕ) : ℝ) * cheb k x))

theorem wave_tests_of_pv (h : WavePV) : WaveTests := by
  intro k
  refine ⟨wave_domain k, fun g gd => ?_⟩
  have he := pv_forcing (wave_continuous _) (wave_smooth _) (wave_domain k)
    (continuous_const.mul (cheb_continuous k)) (h k) gd
  rw [he, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun t => mul_left_comm _ _ _)

theorem green_of_wave_pv (h : WavePV) : GreenIdentity :=
  green_identity_of_waves (wave_tests_of_pv h)

theorem continuous_mode_of_wave_pv (h : WavePV) {f : ℝ → ℝ} {l : ℝ}
    (hf : IsWeakEigenfunction f l) :
    ∃ g : ℝ → ℝ, Continuous g ∧ f =ᵐ[volume] g ∧ IsWeakEigenfunction g l ∧
      (∀ x ∉ interval, g x = 0) ∧ (∀ x, g x = l * greenOp g x) := by
  let g := fun x => l * greenOp f x
  have hc : Continuous g := continuous_const.mul (green_continuous hf.1.1)
  have he : f =ᵐ[volume] g := weak_green (green_of_wave_pv h) hf
  have hw := weak_ae hf he
  refine ⟨g, hc, he, hw, outside hc hw.1, fun x => ?_⟩
  rw [← green_congr he]

theorem pass_two (hp : WavePV) (hi : GreenInterior) (ht : StripTests)
    (hd : ResidualBound) : type_of% @OMA.S_mo_433746.main :=
  of_green_strip_defect (green_of_wave_pv hp) hi ht hd

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

lemma wave_recur (n : ℕ) (x : ℝ) :
    sineWave (n+2) x = 2*x*sineWave (n+1) x - sineWave n x := by
  by_cases hx : x ∈ interval
  · let a := arccos x
    have he : cos a = x := cos_arccos hx.1.le hx.2.le
    have h1 : sin ((n+2 : ℝ)*a) = sin (((n+1 : ℝ)*a)+a) := by congr 1; ring
    have h2 : sin (n*a) = sin (((n+1 : ℝ)*a)-a) := by congr 1; ring
    unfold sineWave
    push_cast
    change sin ((n+2 : ℝ)*a) = 2*x*sin ((n+1 : ℝ)*a) - sin (n*a)
    rw [h1, h2, sin_add, sin_sub, he]
    ring
  rw [wave_out (n+1) hx, wave_out n hx]
  cases n with
  | zero => simp [sineWave]
  | succ n => rw [wave_out n hx]; ring

lemma source_recurs (n : ℕ) {x : ℝ} (hx : x ∈ interval) :
    sineSource (n+2) x = 2*x*sineSource (n+1) x - sineSource n x ∧
    sineSource (n+2) x - sineSource n x = 2*cos ((n+1 : ℝ)*arccos x) := by
  constructor
  · rw [sineSource, wave_recur, sineSource, sineSource]
    ring
  · have hp := sin_pos_of_pos_of_lt_pi (arccos_pos.mpr hx.2) (arccos_lt_pi.mpr hx.1)
    rw [sineSource, sineSource, ← sub_div, div_eq_iff hp.ne', sineWave, sineWave]
    push_cast
    let a := arccos x
    change sin ((n+2 : ℝ)*a) - sin (n*a) = 2*cos ((n+1 : ℝ)*a) * sin a
    rw [show (n+2 : ℝ)*a = (n+1 : ℝ)*a+a by ring,
      show (n : ℝ)*a = (n+1 : ℝ)*a-a by ring, sin_add, sin_sub]
    ring

lemma cosine_recur (n : ℕ) {x : ℝ} (hx : x ∈ interval) :
    cos ((n+2 : ℝ)*arccos x) = 2*x*cos ((n+1 : ℝ)*arccos x) - cos (n*arccos x) := by
  let a := arccos x
  have he : cos a = x := cos_arccos hx.1.le hx.2.le
  change cos ((n+2 : ℝ)*a) = 2*x*cos ((n+1 : ℝ)*a) - cos (n*a)
  rw [show (n+2 : ℝ)*a = (n+1 : ℝ)*a+a by ring,
    show (n : ℝ)*a = (n+1 : ℝ)*a-a by ring, cos_add, cos_sub, he]
  ring

lemma wave_integral (n : ℕ) :
    (∫ x, sineWave (n+1) x) = if n = 0 then π/2 else 0 := by
  have he : (∫ x in interval, sineWave (n+1) x) = ∫ x, sineWave (n+1) x := by
    rw [← integral_indicator (show MeasurableSet interval from measurableSet_Ioo)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ interval
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx, wave_out n hx]
  rw [← he, integral_cosine_subst]
  have hs := sine_orthogonal (n+1) 1 (by decide)
  simp only [Nat.cast_one, one_mul, Nat.add_eq_right] at hs
  refine Eq.trans (integral_congr_ae ?_) hs
  filter_upwards [angle_ae 0] with b hb
  rw [sineWave, arccos_cos hb.1.1.le hb.1.2.le]

lemma all_wave_out (n : ℕ) {x : ℝ} (hx : x ∉ interval) : sineWave n x = 0 := by
  cases n with
  | zero => simp [sineWave]
  | succ n => exact wave_out n hx

lemma wave_integrable (n : ℕ) : Integrable (sineWave n) := by
  apply (wave_continuous n).integrable_of_hasCompactSupport
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (show Function.support (sineWave n) ⊆ Icc (-1) 1 from fun x hx =>
      Ioo_subset_Icc_self (by_contra fun hn => hx (all_wave_out n hn)))

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

def hTerm (n : ℕ) (x e y : ℝ) := (x-y) * sineWave n y * cut e (y-x)
def mTerm (n : ℕ) (x e y : ℝ) := (x-y)^2 * sineWave n y * cut e (y-x)
def hilbertWave (n : ℕ) (x e : ℝ) := (∫ y, hTerm n x e y) / π
def massCut (n : ℕ) (x e : ℝ) := (∫ y, mTerm n x e y) / π

lemma mTerm_eq (n : ℕ) (x e y : ℝ) (he : 0 < e) :
    mTerm n x e y = if e < |y-x| then sineWave n y else 0 := by
  unfold mTerm cut
  split
  next h =>
    have hn := sub_ne_zero.mp (abs_pos.mp (he.trans h))
    rw [sub_sq_comm, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hn)),
      one_mul]
  next => rw [mul_zero]

lemma mTerm_limit (n : ℕ) (x : ℝ) :
    Tendsto (massCut (n+1) x) (𝓝[>] 0) (𝓝 (if n = 0 then 1/2 else 0)) := by
  have ht : Tendsto (fun e => ∫ y, mTerm (n+1) x e y) (𝓝[>] 0)
      (𝓝 (∫ y, sineWave (n+1) y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖sineWave (n+1) y‖)
    · refine Eventually.of_forall fun e => Measurable.aestronglyMeasurable ?_
      exact (((measurable_const.sub measurable_id).pow_const 2).mul
        (wave_continuous _).measurable).mul ((cut_meas e).comp (measurable_id.sub measurable_const))
    · filter_upwards [self_mem_nhdsWithin] with e he
      refine ae_of_all _ fun y => ?_
      rw [mTerm_eq _ _ _ _ he]
      split <;> simp
    · exact (wave_integrable _).norm
    · filter_upwards [show ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x by simp [ae_iff]] with y hy
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds
        (abs_pos.mpr (sub_ne_zero.mpr hy))).filter_mono nhdsWithin_le_nhds] with e he h
      rw [mTerm_eq _ _ _ _ he, if_pos h]
  have hs := ht.div_const π
  rw [wave_integral, show (if n = 0 then π/2 else 0) / π = (if n = 0 then 1/2 else 0) by
    split <;> field_simp; ring] at hs
  exact hs

variable {e : ℝ}

lemma wave_chopped_int (n : ℕ) (x : ℝ) (he : 0 < e) :
    Integrable (chopped (sineWave n) e x) := by
  apply (((cut_int he).comp_sub_right x).const_mul (1+1 : ℝ)).mono'
  · exact ((measurable_const.sub (wave_continuous _).measurable).mul
      ((cut_meas e).comp (measurable_id.sub measurable_const))).aestronglyMeasurable
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs]
    exact chopped_bound (fun t => abs_sin_le_one _) e x y

lemma hTerm_int (n : ℕ) (x : ℝ) (he : 0 < e) : Integrable (hTerm n x e) := by
  apply (((cut_int he).comp_sub_right x).const_mul (|x|+1)).mono'
  · exact (((measurable_const.sub measurable_id).mul (wave_continuous _).measurable).mul
      ((cut_meas e).comp (measurable_id.sub measurable_const))).aestronglyMeasurable
  apply ae_of_all
  intro y
  rw [hTerm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (cut_pos e _)]
  apply mul_le_mul_of_nonneg_right _ (cut_pos _ _)
  by_cases hy : y ∈ interval
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
      ((abs_sub _ _).trans (add_le_add_right (abs_lt.mpr hy).le _))
  rw [all_wave_out n hy, mul_zero, abs_zero]
  positivity

lemma trunc_recur (n : ℕ) (x : ℝ) (he : 0 < e) :
    truncatedOperator (sineWave (n+2)) x e =
      2*x*truncatedOperator (sineWave (n+1)) x e + 2*hilbertWave (n+1) x e -
        truncatedOperator (sineWave n) x e := by
  have eq (y : ℝ) : chopped (sineWave (n+2)) e x y =
      2*x*chopped (sineWave (n+1)) e x y + 2*hTerm (n+1) x e y -
        chopped (sineWave n) e x y := by
    unfold chopped hTerm
    rw [wave_recur, wave_recur n y]
    ring
  simp_rw [trunc_eq, eq]
  have hi : Integrable (fun y => 2*x*chopped (sineWave (n+1)) e x y + 2*hTerm (n+1) x e y) :=
    ((wave_chopped_int (n+1) x he).const_mul (2*x)).add
      ((hTerm_int (n+1) x he).const_mul 2)
  rw [integral_sub hi (wave_chopped_int _ _ he),
    integral_add ((wave_chopped_int _ _ he).const_mul _) ((hTerm_int _ _ he).const_mul _),
    integral_const_mul, integral_const_mul, hilbertWave]
  ring

lemma hilbert_recur (n : ℕ) (x : ℝ) (he : 0 < e) :
    hilbertWave (n+2) x e = 2*x*hilbertWave (n+1) x e - 2*massCut (n+1) x e -
      hilbertWave n x e := by
  have hi : Integrable (mTerm (n+1) x e) := by
    simp_rw [funext (fun y => mTerm_eq (n+1) x e y he)]
    exact (wave_integrable _).indicator
      (measurableSet_lt measurable_const (measurable_id.sub measurable_const).abs)
  have eq (y : ℝ) : hTerm (n+2) x e y =
      2*x*hTerm (n+1) x e y - 2*mTerm (n+1) x e y - hTerm n x e y := by
    unfold hTerm mTerm
    rw [wave_recur]
    ring
  unfold hilbertWave massCut
  simp_rw [eq]
  have hj : Integrable (fun y => 2*x*hTerm (n+1) x e y - 2*mTerm (n+1) x e y) :=
    ((hTerm_int (n+1) x he).const_mul (2*x)).sub (hi.const_mul 2)
  rw [integral_sub hj (hTerm_int _ _ he),
    integral_sub ((hTerm_int _ _ he).const_mul _) (hi.const_mul _), integral_const_mul,
    integral_const_mul]
  ring

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

def CapLimits : Prop :=
  ∀ x ∈ interval, Tendsto (truncatedOperator cap x) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (hilbertWave 1 x) (𝓝[>] 0) (𝓝 x)

def conjugateWave (n : ℕ) (x : ℝ) := if n = 0 then 0 else cos (n * arccos x)

lemma conjugate_step (n : ℕ) {x : ℝ} (hx : x ∈ interval) :
    2*x*conjugateWave (n+1) x - 2*(if n = 0 then 1/2 else 0) - conjugateWave n x =
      conjugateWave (n+2) x := by
  have he := cosine_recur n hx
  by_cases hn : n = 0
  · subst n
    norm_num [conjugateWave] at he ⊢
    linarith
  simp only [conjugateWave, Nat.succ_ne_zero,
    if_false, if_neg hn, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, mul_zero, sub_zero]
  exact he.symm

lemma wave_step (n : ℕ) {x : ℝ} (hx : x ∈ interval) :
    2*x*((n+1 : ℝ)*sineSource (n+1) x) + 2*conjugateWave (n+1) x -
      n*sineSource n x = (n+2 : ℝ)*sineSource (n+2) x := by
  obtain ⟨h1,h2⟩ := source_recurs n hx
  rw [conjugateWave, if_neg (Nat.succ_ne_zero _), Nat.cast_add, Nat.cast_one]
  linear_combination -(n+1 : ℝ)*h1 - h2

lemma cap_induction (h : CapLimits) {x : ℝ} (hx : x ∈ interval) (n : ℕ) :
    Tendsto (truncatedOperator (sineWave n) x) (𝓝[>] 0) (𝓝 (n*sineSource n x)) ∧
    Tendsto (hilbertWave n x) (𝓝[>] 0) (𝓝 (conjugateWave n x)) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    constructor
    · apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun e => by simp [truncatedOperator, sineWave]
    · apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun e => by simp [hilbertWave, hTerm, sineWave, conjugateWave]
  | one =>
    have he : sineWave 1 = cap := by ext; simp [sineWave, cap, sin_arccos]
    have hp := sin_pos_of_pos_of_lt_pi (arccos_pos.mpr hx.2) (arccos_lt_pi.mpr hx.1)
    have hs : sineSource 1 x = 1 := by simp [sineSource, sineWave, hp.ne']
    rw [he, hs, conjugateWave, if_neg one_ne_zero, Nat.cast_one, one_mul, one_mul,
      cos_arccos hx.1.le hx.2.le]
    exact h x hx
  | more n h0 h1 =>
    constructor
    · have ht := (((h1.1.const_mul (2*x)).add (h1.2.const_mul 2)).sub h0.1)
      push_cast at ht ⊢
      rw [wave_step n hx] at ht
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin] with e he
      exact (trunc_recur n x he).symm
    · have ht := (((h1.2.const_mul (2*x)).sub ((mTerm_limit n x).const_mul 2)).sub h0.2)
      rw [conjugate_step n hx] at ht
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin] with e he
      exact (hilbert_recur n x he).symm

theorem waves_of_cap (h : CapLimits) : WavePV := by
  intro k x hx
  rw [cheb_source k hx]
  exact (cap_induction h hx (k+1)).1

theorem pass_two_cap (h : CapLimits) (hi : GreenInterior) (ht : StripTests)
    (hd : ResidualBound) : type_of% @OMA.S_mo_433746.main :=
  pass_two (waves_of_cap h) hi ht hd

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

lemma tail_deriv (a x : ℝ) {y : ℝ} (hn : x ≠ y) :
    HasDerivAt (fun t => a / (x-t)) (a / (x-y)^2) y := by
  convert! (hasDerivAt_const y a).div ((hasDerivAt_id' y).const_sub x)
    (sub_ne_zero.mpr hn) using 1
  ring

lemma tail_integral {x : ℝ} (hx : x ∈ interval) {f : ℝ → ℝ} (hf : Integrable f)
    (a : ℝ) (ht : ∀ y, y < -1 ∨ 1 < y → f y = a / (x-y)^2) :
    (∫ y, f y) = (∫ y in (-1 : ℝ)..1, f y) + (a / (x-(-1)) - a / (x-1)) := by
  let g (y : ℝ) := a / (x-y)
  have hl : (∫ y in Iic (-1 : ℝ), f y) = g (-1) - 0 := by
    apply integral_Iic_of_hasDerivAt_of_tendsto
    · exact (tail_deriv a x hx.1.ne').continuousAt.continuousWithinAt
    · intro t h
      rw [ht t (.inl h)]
      exact tail_deriv _ _ ((show t < -1 from h).trans hx.1).ne'
    · exact hf.integrableOn
    · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ x tendsto_neg_atBot_atTop)
  have hr : (∫ y in Ioi (1 : ℝ), f y) = 0 - g 1 := by
    apply integral_Ioi_of_hasDerivAt_of_tendsto
    · exact (tail_deriv a x hx.2.ne).continuousAt.continuousWithinAt
    · intro t h
      rw [ht t (.inr h)]
      exact tail_deriv _ _ (hx.2.trans h).ne
    · exact hf.integrableOn
    · exact tendsto_const_nhds.div_atBot (tendsto_atBot_add_const_left _ x tendsto_neg_atTop_atBot)
  have hd : Disjoint (Iic (-1 : ℝ)) (Ioi 1) :=
    disjoint_left.mpr fun _ ht hu => (show (-1 : ℝ) ≤ 1 by norm_num).not_gt (lt_of_lt_of_le hu ht)
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← integral_add_compl (s := Ioc (-1) 1) measurableSet_Ioc hf, compl_Ioc,
    setIntegral_union hd measurableSet_Ioi hf.integrableOn hf.integrableOn, hl, hr]
  unfold g
  ring

lemma split_integral {x e a : ℝ} (hx : x ∈ interval) (he : 0 < e)
    (hl : -1 < x-e) (hr : x+e < 1) {f P : ℝ → ℝ} (hf : Integrable f)
    (ht : ∀ y, y < -1 ∨ 1 < y → f y = a / (x-y)^2)
    (hz : ∀ y, |x-y| ≤ e → f y = 0)
    (hc : ∀ y ∈ Icc (-1 : ℝ) 1, x ≠ y → ContinuousAt P y)
    (hd : ∀ y ∈ interval, e < |x-y| → HasDerivAt P (f y) y) :
    (∫ y, f y) = (P (x-e) - P (x+e)) +
      (P 1 - P (-1) + a / (x-(-1)) - a / (x-1)) := by
  have h1 : (∫ y in (-1 : ℝ)..x-e, f y) = P (x-e) - P (-1) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.le ?_ ?_ hf.intervalIntegrable
    · exact fun y hy => (hc y ⟨hy.1, by linarith [hy.2]⟩ (by linarith [hy.2])).continuousWithinAt
    · exact fun y hy => hd y ⟨hy.1, by linarith [hy.2]⟩
        (lt_of_lt_of_le (by linarith [hy.2] : e < x-y) (le_abs_self _))
  have h2 : (∫ y in x+e..(1 : ℝ), f y) = P 1 - P (x+e) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le ?_ ?_ hf.intervalIntegrable
    · exact fun y hy => (hc y ⟨by linarith [hy.1], hy.2⟩ (by linarith [hy.1])).continuousWithinAt
    · exact fun y hy => hd y ⟨by linarith [hy.1], hy.2⟩
        (lt_of_lt_of_le (by linarith [hy.1] : e < -(x-y)) (neg_le_abs _))
  have h0 : (∫ y in x-e..x+e, f y) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith : x-e ≤ x+e)]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hz y (abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  rw [tail_integral hx hf a ht, ← intervalIntegral.integral_add_adjacent_intervals (b := x+e)
    hf.intervalIntegrable hf.intervalIntegrable, ← intervalIntegral.integral_add_adjacent_intervals
    (b := x-e) hf.intervalIntegrable hf.intervalIntegrable, h1, h0, h2]
  ring

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real

def logPart (x y : ℝ) := log (1 - x*y + cap x * cap y) - log (x-y)

def capPrimitive (x y : ℝ) :=
  (cap x - cap y) / (x-y) - (x / cap x) * logPart x y - arccos y

def hilbertPrimitive (x y : ℝ) := cap x * logPart x y - x * arccos y - cap y

variable {x y : ℝ}

lemma cap_pos (hx : x ∈ interval) : 0 < cap x :=
  sqrt_pos.mpr (by nlinarith [hx.1,hx.2])

lemma cap_derivative (hy : y ∈ interval) : HasDerivAt cap (-y / cap y) y := by
  have hd : HasDerivAt (fun t : ℝ => 1-t^2) (-(2*y)) y := by
    simpa using ((hasDerivAt_id' y).pow 2).const_sub 1
  convert! hd.sqrt (show 1-y^2 ≠ 0 from (show 0 < 1-y^2 by nlinarith [hy.1,hy.2]).ne') using 1
  unfold cap
  ring

lemma logPart_pos (hx : x ∈ interval) (hy : y ∈ Icc (-1) 1) :
    0 < 1 - x*y + cap x * cap y := by
  have h1 : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  have h2 : 0 ≤ 1-y^2 := by nlinarith [hy.1,hy.2]
  nlinarith [sq_nonneg (x-y), mul_nonneg (cap_nonneg x) (cap_nonneg y)]

lemma logPart_derivative (hx : x ∈ interval) (hy : y ∈ interval) (hn : x ≠ y) :
    HasDerivAt (logPart x) (cap x / (cap y * (x-y))) y := by
  have hp := logPart_pos hx (Ioo_subset_Icc_self hy)
  have hz := sub_ne_zero.mpr hn
  have hd : HasDerivAt (fun t => 1-x*t+cap x*cap t) (-x+cap x*(-y/cap y)) y := by
    simpa using! (((hasDerivAt_id' y).const_mul x).const_sub 1).add
      ((cap_derivative hy).const_mul (cap x))
  have hc := cap_pos hy
  convert! (hd.log hp.ne').sub (((hasDerivAt_id' y).const_sub x).log hz) using 1
  field_simp
  linear_combination cap y * cap_square hx - cap x * cap_square hy

lemma cap_primitive_deriv (hx : x ∈ interval) (hy : y ∈ interval) (hn : x ≠ y) :
    HasDerivAt (capPrimitive x) ((cap x - cap y) / (x-y)^2) y := by
  have hn' := sub_ne_zero.mpr hn
  have hp := cap_pos hx
  have hq := cap_pos hy
  have ha : HasDerivAt arccos (-(1 / cap y)) y := hasDerivAt_arccos hy.1.ne' hy.2.ne
  have hd := ((cap_derivative hy).const_sub (cap x)).div ((hasDerivAt_id' y).const_sub x) hn'
  convert! (hd.sub ((logPart_derivative hx hy hn).const_mul (x / cap x))).sub ha using 1
  field_simp
  ring

lemma hilbert_primitive_deriv (hx : x ∈ interval) (hy : y ∈ interval) (hn : x ≠ y) :
    HasDerivAt (hilbertPrimitive x) (cap y / (x-y)) y := by
  have ha : HasDerivAt arccos (-(1 / cap y)) y := hasDerivAt_arccos hy.1.ne' hy.2.ne
  have hn' := sub_ne_zero.mpr hn
  have hq := cap_pos hy
  convert! (((logPart_derivative hx hy hn).const_mul (cap x)).sub
    (ha.const_mul x)).sub (cap_derivative hy) using 1
  field_simp
  linear_combination cap_square hy - cap_square hx

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real
variable {x y : ℝ}

lemma cap_cont : Continuous cap := by unfold cap; fun_prop

lemma logPart_cont (hx : x ∈ interval) (hy : y ∈ Icc (-1) 1) (hn : x ≠ y) :
    ContinuousAt (logPart x) y := by
  have h1 : Continuous (fun t => 1-x*t + cap x * cap t) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).add (continuous_const.mul cap_cont)
  exact (h1.continuousAt.log (logPart_pos hx hy).ne').sub
    ((continuous_const.sub continuous_id).continuousAt.log (sub_ne_zero.mpr hn))

lemma cap_cont_at (hx : x ∈ interval) (hy : y ∈ Icc (-1) 1) (hn : x ≠ y) :
    ContinuousAt (capPrimitive x) y := by
  have hr : ContinuousAt (fun t => (cap x - cap t)/(x-t)) y :=
    (continuous_const.sub cap_cont).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt (sub_ne_zero.mpr hn)
  exact (hr.sub (continuousAt_const.mul (logPart_cont hx hy hn))).sub continuous_arccos.continuousAt

lemma hilbert_cont_at (hx : x ∈ interval) (hy : y ∈ Icc (-1) 1) (hn : x ≠ y) :
    ContinuousAt (hilbertPrimitive x) y :=
  ((continuousAt_const.mul (logPart_cont hx hy hn)).sub
    (continuous_const.mul continuous_arccos).continuousAt).sub cap_cont.continuousAt

lemma cap_endpoints (x : ℝ) :
    capPrimitive x 1 - capPrimitive x (-1) + cap x / (x-(-1)) - cap x / (x-1) = π ∧
    hilbertPrimitive x 1 - hilbertPrimitive x (-1) = x * π := by
  have hm : cap (-1) = 0 := cap_out (by simp [interval])
  have hp : cap 1 = 0 := cap_out (by simp [interval])
  have hl : logPart x 1 = 0 := by
    rw [logPart, hp, mul_zero, add_zero, mul_one, ← neg_sub 1 x, log_neg_eq_log, sub_self]
  have hr : logPart x (-1) = 0 := by simp [logPart, hm, add_comm]
  simp only [capPrimitive, hilbertPrimitive, hl, hr, hm, hp, arccos_neg_one, arccos_one]
  constructor <;> ring

lemma cap_ratio (hx : x ∈ interval) (hy : y ∈ interval) (hn : x ≠ y) :
    (cap x-cap y)/(x-y) = -(x+y)/(cap x+cap y) := by
  rw [div_eq_div_iff (sub_ne_zero.mpr hn) (add_pos (cap_pos hx) (cap_pos hy)).ne']
  nlinarith [cap_square hx, cap_square hy]

lemma both_sides (hx : x ∈ interval) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ -1 < x-e ∧ x+e < 1 := by
  have ht : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds
    (by linarith [hx.1] : 0 < x+1)), ht.eventually (gt_mem_nhds
    (by linarith [hx.2] : 0 < 1-x))] with e he h1 h2
  exact ⟨he, by linarith, by linarith⟩

lemma jump_cont {f : ℝ → ℝ} (h : ContinuousAt f x) :
    Tendsto (fun e => f (x-e) - f (x+e)) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun e => f (x-e) - f (x+e)) 0 := by
    have h1 : ContinuousAt f (x-0) := by simpa using h
    have h2 : ContinuousAt f (x+0) := by simpa using h
    exact (h1.comp (continuous_const.sub continuous_id).continuousAt).sub
      (h2.comp (continuous_const.add continuous_id).continuousAt)
  simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) hc.tendsto

lemma log_jump (hx : x ∈ interval) :
    Tendsto (fun e => logPart x (x-e) - logPart x (x+e)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun t => 1-x*t + cap x * cap t) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).add (continuous_const.mul cap_cont)
  apply (jump_cont (hc.continuousAt.log (logPart_pos hx (Ioo_subset_Icc_self hx)).ne')).congr'
  filter_upwards with e
  rw [logPart, logPart, sub_sub_cancel, sub_add_cancel_left, log_neg_eq_log]
  ring

lemma cap_jump (hx : x ∈ interval) :
    Tendsto (fun e => capPrimitive x (x-e) - capPrimitive x (x+e)) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun y => -(x+y)/(cap x+cap y)) x :=
    (continuous_const.add continuous_id).neg.continuousAt.div
      (continuous_const.add cap_cont).continuousAt (add_pos (cap_pos hx) (cap_pos hx)).ne'
  have ht := ((jump_cont hc).sub ((log_jump hx).const_mul (x / cap x))).sub
    (jump_cont (x := x) continuous_arccos.continuousAt)
  rw [mul_zero, sub_zero, sub_zero] at ht
  apply ht.congr'
  filter_upwards [both_sides hx] with e he
  obtain ⟨hp, hl, hr⟩ := he
  rw [capPrimitive, capPrimitive, cap_ratio hx ⟨hl, by linarith⟩ (by linarith),
    cap_ratio hx ⟨by linarith, hr⟩ (by linarith)]
  ring

lemma hilbert_jump (hx : x ∈ interval) :
    Tendsto (fun e => hilbertPrimitive x (x-e) - hilbertPrimitive x (x+e)) (𝓝[>] 0) (𝓝 0) := by
  have ht := (((log_jump hx).const_mul (cap x)).sub
    ((jump_cont (x := x) continuous_arccos.continuousAt).const_mul x)).sub
      (jump_cont (x := x) cap_cont.continuousAt)
  rw [mul_zero, mul_zero, sub_zero, sub_zero] at ht
  exact ht.congr' (Eventually.of_forall fun e => by unfold hilbertPrimitive; ring)

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Real
variable {x e : ℝ}

lemma first_wave : sineWave 1 = cap := by
  ext
  simp [sineWave, cap, sin_arccos]

lemma tail_cut (hl : -1 < x-e) (hr : x+e < 1)
    {y : ℝ} (hy : y < -1 ∨ 1 < y) :
    cap y = 0 ∧ cut e (y-x) = ((x-y)^2)⁻¹ := by
  have hn : y ∉ interval := by
    intro hi
    rcases hy with h | h
    · linarith [hi.1]
    · linarith [hi.2]
  have he : e < |y-x| := by
    rcases hy with h | h
    · linarith [neg_le_abs (y-x)]
    · linarith [le_abs_self (y-x)]
  rw [cap_out hn, cut, if_pos he, sub_sq_comm]
  exact ⟨rfl, rfl⟩

lemma cap_trunc_formula (hx : x ∈ interval) (he : 0 < e) (hl : -1 < x-e) (hr : x+e < 1) :
    truncatedOperator cap x e = (capPrimitive x (x-e) - capPrimitive x (x+e) + π) / π := by
  have hi := wave_chopped_int 1 x he
  rw [first_wave] at hi
  rw [trunc_eq]
  congr 1
  rw [← (cap_endpoints x).1]
  apply split_integral hx he hl hr hi
  · intro y hy
    obtain ⟨h1, h2⟩ := tail_cut hl hr hy
    rw [chopped, h1, h2, sub_zero, div_eq_mul_inv]
  · intro y hy
    rw [chopped, cut, abs_sub_comm y, if_neg hy.not_gt, mul_zero]
  · exact fun _ hy hn => cap_cont_at hx hy hn
  · intro y hy h
    rw [chopped, cut, abs_sub_comm y, if_pos h, sub_sq_comm y, ← div_eq_mul_inv]
    exact cap_primitive_deriv hx hy (sub_ne_zero.mp (abs_pos.mp (he.trans h)))

lemma hilbert_trunc_formula (hx : x ∈ interval) (he : 0 < e) (hl : -1 < x-e)
    (hr : x+e < 1) : hilbertWave 1 x e =
      (hilbertPrimitive x (x-e) - hilbertPrimitive x (x+e) + x*π) / π := by
  have hi := hTerm_int 1 x he
  rw [hilbertWave]
  congr 1
  have hend : x*π = hilbertPrimitive x 1 - hilbertPrimitive x (-1) +
      0 / (x-(-1)) - 0 / (x-1) := by rw [(cap_endpoints x).2]; ring
  rw [hend]
  apply split_integral hx he hl hr hi
  · intro y hy
    rw [hTerm, first_wave, (tail_cut hl hr hy).1, mul_zero, zero_mul, zero_div]
  · intro y hy
    rw [hTerm, cut, abs_sub_comm y, if_neg hy.not_gt, mul_zero]
  · exact fun _ hy hn => hilbert_cont_at hx hy hn
  · intro y hy h
    have hn := abs_pos.mp (he.trans h)
    rw [hTerm, first_wave, cut, abs_sub_comm y, if_pos h, sub_sq_comm y,
      show (x-y)*cap y*((x-y)^2)⁻¹ = cap y/(x-y) by field_simp]
    exact hilbert_primitive_deriv hx hy (sub_ne_zero.mp hn)

theorem cap_limits : CapLimits := by
  intro x hx
  constructor
  · have ht := ((cap_jump hx).add_const π).div_const π
    rw [zero_add, div_self pi_ne_zero] at ht
    apply ht.congr'
    filter_upwards [both_sides hx] with e he
    exact (cap_trunc_formula hx he.1 he.2.1 he.2.2).symm
  · have ht := ((hilbert_jump hx).add_const (x*π)).div_const π
    rw [zero_add, mul_div_cancel_right₀ _ pi_ne_zero] at ht
    apply ht.congr'
    filter_upwards [both_sides hx] with e he
    exact (hilbert_trunc_formula hx he.1 he.2.1 he.2.2).symm

theorem explicit_inverse : GreenIdentity := green_of_wave_pv (waves_of_cap cap_limits)

theorem inverse_integral (z : graph) :
    inclusion (inverseForm z) =ᵐ[volume] greenOp (inclusion z) :=
  green_inverse_iff.mp explicit_inverse z

theorem continuous_representative {f : ℝ → ℝ} {l : ℝ} (hf : IsWeakEigenfunction f l) :
    ∃ g : ℝ → ℝ, Continuous g ∧ f =ᵐ[volume] g ∧ IsWeakEigenfunction g l ∧
      (∀ t ∉ interval, g t = 0) ∧ (∀ t, g t = l * greenOp g t) :=
  continuous_mode_of_wave_pv (waves_of_cap cap_limits) hf

theorem of_three_estimates (hi : GreenInterior) (ht : StripTests)
    (hd : ResidualBound) : type_of% @OMA.S_mo_433746.main :=
  pass_two_cap cap_limits hi ht hd

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

lemma laplace_first {r : ℝ} (hr : 0 < r) :
    (∫ s in Ioi (0 : ℝ), s * exp (-(r*s))) = 1 / r^2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0 : ℝ) < 2 by norm_num) hr
  have hg := Real.Gamma_nat_eq_factorial 1
  norm_num at hg
  norm_num [hg, div_pow, Real.rpow_two] at h
  simpa only [one_div] using h

def layer (h : ℝ → ℝ) (z : ℝ × ℝ) (s : ℝ) :=
  s * exp (-(|z.1-z.2| *s)) * (h z.1-h z.2)^2

lemma layer_row (h : ℝ → ℝ) (z : ℝ × ℝ) :
    IntegrableOn (layer h z) (Ioi 0) ∧
    (∫ s in Ioi 0, layer h z s) = (h z.1-h z.2)^2 / (z.1-z.2)^2 := by
  by_cases hz : z.1 = z.2
  · unfold layer
    simp [hz]
  have hp := abs_pos.mpr (sub_ne_zero.mpr hz)
  have hi : IntegrableOn (fun s => s * exp (-(|z.1-z.2| *s))) (Ioi 0) :=
    .of_integral_ne_zero (by rw [laplace_first hp]; positivity)
  refine ⟨hi.mul_const _, ?_⟩
  unfold layer
  rw [integral_mul_const, laplace_first hp, sq_abs]
  ring

lemma layer_integrable {h : ℝ → ℝ} (hd : IsFormDomain h) :
    Integrable (Function.uncurry (layer h))
      ((volume : Measure (ℝ × ℝ)).prod (volume.restrict (Ioi 0))) := by
  have hm : AEStronglyMeasurable (Function.uncurry (layer h))
      ((volume : Measure (ℝ × ℝ)).prod (volume.restrict (Ioi 0))) := by
    have ha := hd.1.aestronglyMeasurable
    have hb : AEStronglyMeasurable (fun z : ℝ × ℝ => (h z.1-h z.2)^2) volume := by
      simp only [sq]
      exact (ha.comp_fst.sub ha.comp_snd).mul (ha.comp_fst.sub ha.comp_snd)
    exact (by fun_prop : Continuous (fun z : (ℝ × ℝ) × ℝ =>
      z.2 * exp (-(|z.1.1-z.1.2| *z.2)))).aestronglyMeasurable.mul
        (hb.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ (fun z => (layer_row h z).1), ?_⟩
  refine hd.2.2.congr (ae_of_all _ fun z => ?_)
  dsimp only [Function.uncurry]
  rw [← (layer_row h z).2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change layer h z s = ‖layer h z s‖
  rw [Real.norm_eq_abs, abs_of_nonneg]
  have : 0 < s := hs
  unfold layer
  positivity

def layerForm (h : ℝ → ℝ) (s : ℝ) := (∫ z, layer h z s) / 4

theorem energy_layers {h : ℝ → ℝ} (hd : IsFormDomain h) :
    IntegrableOn (layerForm h) (Ioi 0) ∧
    energy h h = (2/π) * ∫ s in Ioi 0, layerForm h s := by
  have hi := layer_integrable hd
  refine ⟨hi.integral_prod_right.div_const _, ?_⟩
  unfold layerForm energy
  rw [integral_div, ← integral_integral_swap hi]
  simp_rw [fun z => (layer_row h z).2, ← sq]
  ring

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def fraction (a s : ℝ) := a^2 / (s^2+a^2)

lemma fraction_mass {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fraction a) (Ioi 0) ∧ (∫ s in Ioi 0, fraction a s) = a * (π/2) := by
  rcases ha.eq_or_lt with ha | ha
  · subst a
    unfold fraction
    simp
  have he (s : ℝ) : fraction a s = (1 + (s * a⁻¹)^2)⁻¹ := by
    rw [fraction, mul_pow, inv_pow, ← div_eq_mul_inv, one_add_div (by positivity : a^2 ≠ 0),
      inv_div, add_comm]
  have h : (∫ s in Ioi 0, fraction a s) = a * (π/2) := by
    simp_rw [he]
    rw [integral_comp_mul_right_Ioi (fun x => (1+x^2)⁻¹) 0 (inv_pos.mpr ha),
      zero_mul, integral_Ioi_inv_one_add_sq, arctan_zero, sub_zero, inv_inv, smul_eq_mul]
  exact ⟨.of_integral_ne_zero (by rw [h]; positivity), h⟩

variable {h : ℝ → ℝ} {a : ℝ}

lemma layer_lower (hd : IsFormDomain h) (ha : 0 ≤ a)
    (hl : ∀ s, 0 < s → fraction a s * (∫ x in interval, h x ^ 2) ≤ layerForm h s) :
    a * (∫ x in interval, h x ^ 2) ≤ energy h h := by
  obtain ⟨hi, he⟩ := energy_layers hd
  obtain ⟨hj, hf⟩ := fraction_mass ha
  have hb := setIntegral_mono_on (hj.mul_const _) hi measurableSet_Ioi hl
  rw [he]
  rw [integral_mul_const, hf] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2/π))
  exact le_of_eq (by field_simp)

lemma layer_upper (hd : IsFormDomain h) (ha : 0 ≤ a)
    (hl : ∀ s, 0 < s → layerForm h s < fraction a s * (∫ x in interval, h x ^ 2)) :
    energy h h < a * (∫ x in interval, h x ^ 2) := by
  obtain ⟨hi, he⟩ := energy_layers hd
  obtain ⟨hj, hf⟩ := fraction_mass ha
  let F := fun s => fraction a s * (∫ x in interval, h x ^ 2)
  have hF : IntegrableOn F (Ioi 0) := hj.mul_const _
  have hb : (∫ s in Ioi 0, layerForm h s) < ∫ s in Ioi 0, F s := by
    rw [← sub_pos, ← integral_sub hF hi, integral_pos_iff_support_of_nonneg_ae]
    · have hs : Ioi 0 ⊆ Function.support (fun s => F s - layerForm h s) :=
        fun s hs => (sub_pos.mpr (hl s hs)).ne'
      exact lt_of_lt_of_le (by simp [Measure.restrict_apply, Real.volume_Ioi] :
        0 < volume.restrict (Ioi (0 : ℝ)) (Ioi 0)) (measure_mono hs)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact sub_nonneg.mpr (hl s hs).le
    · exact hF.sub hi
  rw [he]
  unfold F at hb
  rw [integral_mul_const, hf] at hb
  refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left hb (by positivity : 0 < 2/π)) ?_
  field_simp

end HalfInterval
end

open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def damp (s t : ℝ) := exp (-(|t| *s))

lemma damp_mass {s : ℝ} (hs : 0 < s) : (∫ t, damp s t) = 2/s := by
  have he := integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  rw [mul_zero, exp_zero, neg_div_neg_eq] at he
  have e (t : ℝ) : damp s t = exp (-s * |t|) := by
    rw [damp, neg_mul, mul_comm s]
  simp_rw [e]
  rw [integral_comp_abs (f := fun x => exp (-s*x)), he]
  ring

variable {s : ℝ} {h : ℝ → ℝ}

lemma damp_diagonal (hs : 0 < s) (hd : IsFormDomain h) :
    Integrable (fun z : ℝ × ℝ => h z.1 ^ 2 * damp s (z.2-z.1)) ∧
    (∫ z : ℝ × ℝ, h z.1 ^ 2 * damp s (z.2-z.1)) = (∫ x, h x ^ 2) * (2/s) := by
  have hi : Integrable (damp s) := .of_integral_ne_zero (by rw [damp_mass hs]; positivity)
  have hm := measurePreserving_prod_sub (volume : Measure ℝ) volume
  have hh := hm.integrable_comp_of_integrable (hd.1.integrable_sq.mul_prod hi)
  refine ⟨hh, ?_⟩
  change (∫ z : ℝ × ℝ, h z.1 ^ 2 * damp s (z.2-z.1) ∂volume.prod volume) = _
  rw [integral_prod _ (show Integrable (fun z : ℝ × ℝ => h z.1 ^ 2 * damp s (z.2-z.1))
    (volume.prod volume) from hh)]
  dsimp only
  simp_rw [integral_const_mul, integral_sub_right_eq_self, damp_mass hs, integral_mul_const]

lemma damp_cross (hs : 0 < s) (hd : IsFormDomain h) :
    Integrable fun z : ℝ × ℝ => h z.1 * (damp s (z.2-z.1) * h z.2) := by
  refine ((formL1 hd).abs.mul_prod (formL1 hd).abs).mono' ?_ (ae_of_all _ fun z => ?_)
  · have ha := hd.1.aestronglyMeasurable
    exact ha.comp_fst.mul ((by unfold damp; fun_prop :
      Measurable fun z : ℝ × ℝ => damp s (z.2-z.1)).aestronglyMeasurable.mul ha.comp_snd)
  · rw [Real.norm_eq_abs, abs_mul, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply mul_le_of_le_one_left (abs_nonneg _)
    rw [damp, abs_of_pos (exp_pos _), exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)

def dampOp (s : ℝ) (h : ℝ → ℝ) (x : ℝ) := ∫ y in interval, damp s (y-x) * h y

theorem layer_eq (hs : 0 < s) (hd : IsFormDomain h) :
    layerForm h s = (∫ x in interval, h x ^ 2) -
      s/2 * ∫ x in interval, h x * dampOp s h x := by
  let F := fun z : ℝ × ℝ => h z.1 ^ 2 * damp s (z.2-z.1)
  let G := fun z : ℝ × ℝ => h z.1 * (damp s (z.2-z.1) * h z.2)
  have hf : Integrable F (volume.prod volume) := (damp_diagonal hs hd).1
  have hg : Integrable G (volume.prod volume) := damp_cross hs hd
  have he (z : ℝ × ℝ) : layer h z s = s * ((F z + F z.swap) - 2 * G z) := by
    simp only [F, G, Prod.fst_swap, Prod.snd_swap, layer, damp, abs_sub_comm z.2 z.1]
    ring
  have hG : (∫ z, G z ∂volume.prod volume) = ∫ x in interval, h x * dampOp s h x := by
    rw [integral_prod _ hg, wholePair _ hd]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [G, dampOp]
    rw [integral_const_mul]
    simp_rw [mul_comm (damp s _), wholePair (fun y => damp s (y-x)) hd]
  have hF : (∫ z, F z ∂volume.prod volume) = (∫ x, h x ^ 2) * (2/s) :=
    (damp_diagonal hs hd).2
  have he' : (∫ x in interval, h x ^ 2) = ∫ x, h x ^ 2 := by
    simp_rw [sq, wholePair h hd]
  unfold layerForm
  simp_rw [he]
  change (∫ z, s * ((F z + F z.swap) - 2 * G z) ∂volume.prod volume) / 4 = _
  have hu : Integrable (fun z => F z + F z.swap) (volume.prod volume) := hf.add hf.swap
  have hv : Integrable (fun z => F z.swap) (volume.prod volume) := hf.swap
  rw [integral_const_mul, integral_sub hu (hg.const_mul 2), integral_add hf hv,
    integral_prod_swap F, integral_const_mul, hG, hF, he']
  field_simp
  ring

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def stripAngle (x : ℝ) := π/2*x + π/2
def stripFreq (n : ℕ) := n * (π/2)
def wallSin (n : ℕ) (x : ℝ) := sin (n * stripAngle x)
def wallCos (n : ℕ) (x : ℝ) := cos (n * stripAngle x)

lemma strip_subst (F : ℝ → ℝ) :
    (∫ x in interval, F (stripAngle x)) = (π/2)⁻¹ * ∫ b in Ioc 0 π, F b := by
  rw [interval, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le pi_pos.le]
  unfold stripAngle
  rw [intervalIntegral.integral_comp_mul_add F (by positivity : π/2 ≠ 0),
    show π/2*(-1)+π/2 = 0 by ring, show π/2*1+π/2 = π by ring, smul_eq_mul]

lemma wallSin_inner (i j : ℕ) (hj : 0 < j) :
    (∫ x in interval, wallSin i x * wallSin j x) = if i = j then 1 else 0 := by
  unfold wallSin
  rw [strip_subst (fun b => sin (i*b) * sin (j*b)), sine_orthogonal i j hj]
  split <;> simp [pi_ne_zero]

lemma wallCos_inner (i j : ℕ) :
    (∫ x in interval, wallCos i x * wallCos j x) =
      if i = j then (if j = 0 then 2 else 1) else 0 := by
  have he (b : ℝ) : cos (i*b) * cos (j*b) =
      (cos (((i : ℤ) - j : ℤ)*b) + cos (((i : ℤ) + j : ℤ)*b)) / 2 := by
    push_cast
    rw [sub_mul, add_mul, cos_sub, cos_add]
    ring
  have hi (m : ℤ) : IntegrableOn (fun b : ℝ => cos (m*b)) (Ioc 0 π) :=
    (by fun_prop : Continuous (fun b : ℝ => cos (m*b))).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  unfold wallCos
  rw [strip_subst (fun b => cos (i*b) * cos (j*b))]
  simp_rw [he]
  rw [integral_div, integral_add (hi _) (hi _), cosine_integral, cosine_integral]
  split_ifs <;> first | omega | (field_simp; ring)

lemma wallSin_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (wallSin n) (stripFreq n * wallCos n x) x := by
  convert! ((((hasDerivAt_id' x).const_mul (π/2)).add_const (π/2)).const_mul (n : ℝ)).sin using 1
  unfold stripFreq wallCos stripAngle
  ring

lemma wallCos_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (wallCos n) (-stripFreq n * wallSin n x) x := by
  convert! ((((hasDerivAt_id' x).const_mul (π/2)).add_const (π/2)).const_mul (n : ℝ)).cos using 1
  unfold stripFreq wallSin stripAngle
  ring

lemma wall_values (n : ℕ) : wallSin n (-1) = 0 ∧ wallSin n 1 = 0 ∧
    wallCos n (-1) = 1 ∧ wallCos n 1 = (-1:ℝ)^n := by
  simp [wallSin, wallCos, stripAngle, show π/2+π/2 = π by ring, sin_nat_mul_pi, cos_nat_mul_pi]

lemma wall_parity (n : ℕ) (x : ℝ) :
    wallCos n (-x) = (-1:ℝ)^n * wallCos n x ∧
    wallSin n (-x) = -(-1:ℝ)^n * wallSin n x := by
  have he : stripAngle (-x) = π-stripAngle x := by unfold stripAngle; ring
  simp [wallCos, wallSin, he, mul_sub, sin_sub, cos_sub, sin_nat_mul_pi, cos_nat_mul_pi]

end HalfInterval
end

open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open Polynomial

def wallVar (x : ℝ) := cos (stripAngle x)

lemma wallVar_inv {x : ℝ} (hx : x ∈ interval) : 2 * arccos (wallVar x) / π - 1 = x := by
  have ha : 0 ≤ stripAngle x := by unfold stripAngle; nlinarith [pi_pos, hx.1]
  have hb : stripAngle x ≤ π := by unfold stripAngle; nlinarith [pi_pos, hx.2]
  rw [wallVar, arccos_cos ha hb, stripAngle]
  field_simp
  ring

variable {h : ℝ → ℝ}

lemma wall_powers (hi : IntegrableOn h interval)
    (hz : ∀ n, (∫ x in interval, h x * wallCos n x) = 0) (m k : ℕ) :
    (∫ x in interval, h x * (wallVar x ^ m * wallCos k x)) = 0 := by
  induction m generalizing k with
  | zero => simpa using hz k
  | succ m ih =>
    let j := if k = 0 then 1 else k-1
    have hj (t : ℝ) : cos (j*t) = cos (k*t-t) := by
      cases k <;> simp [j, add_mul]
    have he (x : ℝ) : h x * (wallVar x ^ (m+1) * wallCos k x) =
        (h x * (wallVar x^m * wallCos (k+1) x) + h x * (wallVar x^m * wallCos j x))/2 := by
      rw [pow_succ]
      unfold wallCos wallVar
      rw [hj, Nat.cast_add, Nat.cast_one, add_mul, one_mul, cos_add, cos_sub]
      ring
    have hi' (i : ℕ) : IntegrableOn (fun x => h x * (wallVar x^m * wallCos i x)) interval :=
      interval_mul hi (by unfold wallVar wallCos stripAngle; fun_prop)
    simp_rw [he]
    rw [integral_div, integral_add (hi' _) (hi' _), ih, ih, add_zero, zero_div]

lemma wall_poly (hi : IntegrableOn h interval)
    (hz : ∀ n, (∫ x in interval, h x * wallCos n x) = 0) (P : Polynomial ℝ) :
    (∫ x in interval, h x * P.eval (wallVar x)) = 0 := by
  have hc : Continuous wallVar := by unfold wallVar stripAngle; fun_prop
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [eval_add, mul_add]
    have hj (r : Polynomial ℝ) : IntegrableOn (fun x => h x * r.eval (wallVar x)) interval :=
      interval_mul hi (r.continuous.comp hc)
    rw [integral_add (hj p) (hj q), hp, hq, add_zero]
  | monomial n a =>
    have he : (∫ x in interval, h x * wallVar x^n) = 0 := by
      simpa [wallCos] using wall_powers hi hz n 0
    simp_rw [eval_monomial, mul_left_comm (h _) a]
    rw [integral_const_mul, he, mul_zero]

theorem wall_dense (hi : IntegrableOn h interval)
    (hz : ∀ n, (∫ x in interval, h x * wallCos n x) = 0) :
    ∀ᵐ x ∂volume.restrict interval, h x = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrable
  intro g hg _
  let C := ∫ x in interval, |h x|
  have hc : 0 ≤ C := integral_nonneg (fun _ => abs_nonneg _)
  apply abs_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _)
  let δ := ε / (C+1)
  have hd : 0 < δ := by unfold δ; positivity
  let F := fun t => g (2 * arccos t / π - 1)
  have hF : Continuous F := hg.continuous.comp (by fun_prop)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 F hF.continuousOn δ hd
  have hv : Continuous wallVar := by unfold wallVar stripAngle; fun_prop
  have hP : Continuous (fun x => p.eval (wallVar x)) := p.continuous.comp hv
  have hb : |∫ x in interval, h x * (p.eval (wallVar x) - g x)| ≤ C * δ := by
    apply abs_integral_le_integral_abs.trans
    rw [show C * δ = ∫ x in interval, |h x| * δ by rw [integral_mul_const]]
    apply setIntegral_mono_on (interval_mul hi (hP.sub hg.continuous)).abs
      (hi.abs.mul_const δ) measurableSet_Ioo
    intro x hx
    have he := hp (wallVar x) ⟨neg_one_le_cos _, cos_le_one _⟩
    unfold F at he
    rw [wallVar_inv hx] at he
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left he.le (abs_nonneg _)
  simp_rw [mul_sub] at hb
  rw [integral_sub (interval_mul hi hP) (interval_mul hi hg.continuous),
    wall_poly hi hz, zero_sub, abs_neg] at hb
  simp_rw [smul_eq_mul, mul_comm (g _) (h _)]
  rw [zero_add]
  exact hb.trans (by unfold δ; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith)

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def edgeProfile (s p x : ℝ) := exp (s*(x-1)) + p * exp (s*(-1-x))

def jet (f g : ℝ → ℝ) (a s x y : ℝ) :=
  exp (s*(y-x)) * (s*f y-g y) / (s^2+a^2)

variable {f g : ℝ → ℝ} {a s p x : ℝ}

lemma jet_deriv (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (-(a^2)*f t) t) (hs : s ≠ 0) (x t : ℝ) :
    HasDerivAt (jet f g a s x) (exp (s*(t-x)) * f t) t := by
  have he := (((hasDerivAt_id' t).sub_const x).const_mul s).exp
  have hh := (he.mul (((hf t).const_mul s).sub (hg t))).div_const (s^2+a^2)
  convert! hh using 1
  simp only [Pi.sub_apply]
  have : 0 < s^2+a^2 := by positivity
  field_simp
  ring

lemma jet_formula (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (-(a^2)*f t) t) (hs : 0 < s)
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    dampOp s f x = (jet f g a s x x - jet f g a s x (-1)) +
      (jet f g a (-s) x 1 - jet f g a (-s) x x) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hi : Continuous (fun y => damp s (y-x) * f y) := by unfold damp; fun_prop
  rw [dampOp, interval, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (b := x)
      (hi.intervalIntegrable _ _) (hi.intervalIntegrable _ _)]
  congr 1
  · refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := jet f g a s x) ?_ (hi.intervalIntegrable _ _)
    intro t ht
    rw [uIcc_of_le hx.1] at ht
    rw [damp, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_mul, neg_neg, mul_comm _ s]
    exact jet_deriv hf hg hs.ne' x t
  · refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := jet f g a (-s) x) ?_ (hi.intervalIntegrable _ _)
    intro t ht
    rw [uIcc_of_le hx.2] at ht
    rw [damp, abs_of_nonneg (sub_nonneg.mpr ht.1), mul_comm _ s, ← neg_mul]
    exact jet_deriv hf hg (neg_ne_zero.mpr hs.ne') x t

theorem damp_mode (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (-(a^2)*f t) t)
    (hp : f (-1) = p * f 1) (hq : g (-1) = -p * g 1) (hs : 0 < s)
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    dampOp s f x = (2*s / (s^2+a^2)) * f x -
      ((s*f 1 + g 1) / (s^2+a^2)) * edgeProfile s p x := by
  rw [jet_formula hf hg hs hx]
  simp only [jet, sub_self, mul_zero, exp_zero, neg_sq, hp, hq, edgeProfile,
    show -s*(1-x) = s*(x-1) by ring]
  ring

lemma damp_edge (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (-(a^2)*f t) t)
    (hp : f (-1) = p * f 1) (hq : g (-1) = -p * g 1) (hs : 0 < s) :
    dampOp s f 1 = ((1-p*exp (s*(-2)))*s*f 1 -
      (1+p*exp (s*(-2)))*g 1) / (s^2+a^2) := by
  rw [damp_mode hf hg hp hq hs (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by constructor <;> norm_num)]
  simp only [edgeProfile, sub_self, mul_zero, exp_zero, show (-1:ℝ)-1 = -2 by norm_num]
  ring

end HalfInterval
end


open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def edgeDen (s p : ℝ) := 1 + p * exp (s*(-2))

lemma edgeDen_pos {s p : ℝ} (hs : 0 < s) (hp : p^2 = 1) : 0 < edgeDen s p := by
  have he := exp_lt_one_iff.mpr (show s*(-2) < 0 by linarith)
  unfold edgeDen
  rcases sq_eq_one_iff.mp hp with rfl | rfl <;> linarith [exp_pos (s*(-2))]

lemma edge_pair {f : ℝ → ℝ} {s p : ℝ} (hf : IntegrableOn f interval)
    (hp : p^2 = 1) (he : HasSign p f) :
    (∫ x in interval, f x * edgeProfile s p x) = 2 * dampOp s f 1 := by
  let H := fun x => f x * exp (s*(x-1))
  have hi : IntegrableOn H interval := interval_mul hf (by fun_prop)
  have hj : IntegrableOn (fun x => f x * exp (s*(-1-x))) interval :=
    interval_mul hf (by fun_prop)
  have e : (∫ x in interval, f x * exp (s*(-1-x))) = p * ∫ x in interval, H x := by
    have hh : (∫ x in interval, H (-x)) = ∫ x in interval, H x := by
      rw [interval, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
        ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
        intervalIntegral.integral_comp_neg, neg_neg]
    rw [← hh, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (show ∀ᵐ x ∂volume, f (-x) = p*f x from he)] with x hx
    unfold H
    rw [hx, show -x-1 = -1-x by ring]
    linear_combination -(f x * exp (s*(-1-x))) * hp
  have h : dampOp s f 1 = ∫ x in interval, H x := by
    unfold dampOp H
    apply setIntegral_congr_fun (show MeasurableSet interval from measurableSet_Ioo)
    intro x hx
    change damp s (x-1) * f x = f x * exp (s*(x-1))
    rw [damp, abs_of_nonpos (sub_nonpos.mpr hx.2.le), neg_mul, neg_neg, mul_comm _ s,
      mul_comm]
  have ha (x : ℝ) : f x * edgeProfile s p x = H x + p * (f x * exp (s*(-1-x))) := by
    unfold H edgeProfile
    ring
  simp_rw [ha]
  rw [integral_add hi (hj.const_mul _), integral_const_mul, e, h]
  linear_combination (∫ x in interval, H x) * hp

variable {f g : ℝ → ℝ} {a s p x : ℝ}

lemma damp_dirichlet (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (-(a^2)*f t) t)
    (hp : f (-1) = p * f 1) (hq : g (-1) = -p * g 1) (hz : f 1 = 0)
    (hs : 0 < s) (he : p^2 = 1) (hx : x ∈ interval) :
    dampOp s f x = (2*s / (s^2+a^2)) * f x +
      (dampOp s f 1 / edgeDen s p) * edgeProfile s p x := by
  have hd := edgeDen_pos hs he
  rw [damp_mode hf hg hp hq hs (Ioo_subset_Icc_self hx), damp_edge hf hg hp hq hs, hz]
  unfold edgeDen at *
  generalize 1+p*exp (s*(-2)) = d at hd ⊢
  field_simp
  ring

lemma damp_neumann (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (-(a^2)*f t) t)
    (hp : f (-1) = p * f 1) (hq : g (-1) = -p * g 1) (hz : g 1 = 0)
    (hs : 0 < s) (he : p^2 = 1) (hx : x ∈ interval) :
    dampOp s f x = (2*s / (s^2+a^2)) * f x -
      (dampOp s f 1 / edgeDen s (-p)) * edgeProfile s p x := by
  have hd := edgeDen_pos (p := -p) hs (by simpa using he)
  rw [damp_mode hf hg hp hq hs (Ioo_subset_Icc_self hx), damp_edge hf hg hp hq hs, hz]
  simp only [edgeDen, neg_mul, ← sub_eq_add_neg] at hd ⊢
  generalize 1-p*exp (s*(-2)) = d at hd ⊢
  field_simp
  ring

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

abbrev WallSpace := Lp ℝ 2 (volume.restrict interval)

lemma wall_lp {f : ℝ → ℝ} (hf : Continuous f) : MemLp f 2 (volume.restrict interval) := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  exact (hf.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma wallCos_cont (i : ℕ) : Continuous (wallCos i) := by
  unfold wallCos stripAngle
  fun_prop

def wallVec (i : ℕ) : WallSpace := (wall_lp (wallCos_cont i)).toLp _

lemma wallVec_spec (i : ℕ) : wallVec i =ᵐ[volume.restrict interval] wallCos i :=
  (wall_lp (wallCos_cont i)).coeFn_toLp

lemma wallVec_inner (i : ℕ) (x : WallSpace) :
    inner ℝ (wallVec i) x = ∫ t in interval, x t * wallCos i t := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [wallVec_spec i] with t ht
  rw [Real.inner_apply, ht, mul_comm]

lemma wallVec_pair (i j : ℕ) : inner ℝ (wallVec i) (wallVec j) =
    if i = j then (if j = 0 then 2 else 1) else 0 := by
  rw [wallVec_inner, ← wallCos_inner i j]
  apply integral_congr_ae
  filter_upwards [wallVec_spec j] with t ht
  rw [ht, mul_comm]

lemma wallVec_norm (i : ℕ) : ‖wallVec i‖ ≠ 0 := by
  have h := wallVec_pair i i
  rw [real_inner_self_eq_norm_sq, if_pos rfl] at h
  intro e
  rw [e] at h
  split at h <;> norm_num at h

lemma wallVec_total (x : WallSpace) (hz : ∀ i, inner ℝ (wallVec i) x = 0) : x = 0 := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict interval) :=
    ⟨by simp [interval, Real.volume_Ioo]⟩
  apply Lp.ext
  apply EventuallyEq.trans _ (Lp.coeFn_zero _ _ _).symm
  apply wall_dense ((Lp.memLp x).integrable (by norm_num))
  intro n
  rw [← wallVec_inner, hz]

lemma wallVec_nonpos (x y : WallSpace)
    (h : ∀ i, inner ℝ (wallVec i) x * inner ℝ (wallVec i) y ≤ 0) : inner ℝ y x ≤ 0 := by
  let b := fun i => ‖wallVec i‖⁻¹ • wallVec i
  have ho : Orthonormal ℝ b := by
    constructor
    · intro i
      rw [show b i = ‖wallVec i‖⁻¹ • wallVec i from rfl, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (wallVec_norm i)]
    · intro i j hij
      unfold b
      rw [real_inner_smul_left, real_inner_smul_right, wallVec_pair, if_neg hij, mul_zero, mul_zero]
  have ht (a : WallSpace) (ha : ∀ i, inner ℝ (b i) a = 0) : a = 0 := by
    apply wallVec_total
    intro i
    have he := ha i
    unfold b at he
    rw [real_inner_smul_left] at he
    exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero (wallVec_norm i))
  have hs := (orthogonal_expansion ho ht x).mapL (innerSL ℝ y)
  simp only [innerSL_apply_apply, real_inner_smul_right] at hs
  refine hasSum_le (fun i => ?_) hs hasSum_zero
  rw [real_inner_comm (b i), show b i = ‖wallVec i‖⁻¹ • wallVec i from rfl,
    real_inner_smul_left, real_inner_smul_left, mul_mul_mul_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (h i)

theorem wall_nonpos {f g : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict interval))
    (hg : MemLp g 2 (volume.restrict interval))
    (h : ∀ i, (∫ t in interval, f t * wallCos i t) * (∫ t in interval, g t * wallCos i t) ≤ 0) :
    (∫ t in interval, f t * g t) ≤ 0 := by
  have hp (u : ℝ → ℝ) (hu : MemLp u 2 (volume.restrict interval)) (i : ℕ) :
      inner ℝ (wallVec i) (hu.toLp u) = ∫ t in interval, u t * wallCos i t := by
    rw [wallVec_inner]
    exact integral_congr_ae (hu.coeFn_toLp.mono fun _ ht => congrArg (· * _) ht)
  have hh := wallVec_nonpos (hf.toLp f) (hg.toLp g) (fun i => by rw [hp, hp]; exact h i)
  rw [L2.inner_def] at hh
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hh
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t ht ht'
  rw [Real.inner_apply, ht, ht', mul_comm]

end HalfInterval
end

open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {s : ℝ} {h f : ℝ → ℝ}

lemma damp_continuous (hs : 0 < s) (hi : IntegrableOn h interval) :
    Continuous (dampOp s h) := by
  rw [continuous_iff_continuousAt]
  intro x
  unfold ContinuousAt dampOp
  apply tendsto_integral_filter_of_dominated_convergence (fun y => |h y|)
  · exact Eventually.of_forall fun t =>
      (by unfold damp; fun_prop : Continuous fun y => damp s (y-t)).aestronglyMeasurable.mul hi.1
  · refine Eventually.of_forall fun t => ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, damp, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  · exact hi.abs
  · exact ae_of_all _ fun y =>
      (by unfold damp; fun_prop : Continuous fun t => damp s (y-t) * h y).tendsto x

lemma damp_dual (hs : 0 < s) (hi : IntegrableOn h interval) (hf : IntegrableOn f interval) :
    (∫ x in interval, dampOp s h x * f x) = ∫ y in interval, h y * dampOp s f y := by
  let μ := (volume : Measure ℝ).restrict interval
  let K := fun x y => damp s (y-x) * h y * f x
  have hk : Integrable (Function.uncurry K) (μ.prod μ) := by
    refine (hf.abs.mul_prod hi.abs).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact ((by unfold damp; fun_prop : Continuous fun z : ℝ × ℝ =>
        damp s (z.2-z.1)).aestronglyMeasurable.mul
          (hi.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mul
            (hf.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    · dsimp only [K, Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm _ |f z.1|, damp, abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
        (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (abs_nonneg _)
  refine Eq.trans ?_ ((integral_integral_swap hk).trans ?_)
  · simp only [K, dampOp, μ, integral_mul_const]
  · apply integral_congr_ae
    filter_upwards with y
    rw [dampOp, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold K damp
    rw [abs_sub_comm]
    ring

lemma wallCos_second (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x => -stripFreq k * wallSin k x) (-(stripFreq k^2)*wallCos k t) t := by
  convert! (wallSin_deriv k t).const_mul (-stripFreq k) using 1
  ring

lemma wallSin_second (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x => stripFreq k * wallCos k x) (-(stripFreq k^2)*wallSin k t) t := by
  convert! (wallCos_deriv k t).const_mul (stripFreq k) using 1
  ring

lemma wallCos_damp {p : ℝ} (hp : p^2 = 1) (hs : 0 < s) {k : ℕ}
    (hk : (-1:ℝ)^k = p) {x : ℝ} (hx : x ∈ interval) :
    dampOp s (wallCos k) x = (2*s / (s^2+stripFreq k^2)) * wallCos k x -
      (dampOp s (wallCos k) 1 / edgeDen s (-p)) * edgeProfile s p x := by
  obtain ⟨h1,h2,_,_⟩ := wall_values k
  refine damp_neumann (wallCos_deriv k) (wallCos_second k) ?_ ?_ ?_ hs hp hx
  · rw [← hk]; exact (wall_parity k 1).1
  · simp only [h1, h2, mul_zero]
  · rw [h2, mul_zero]

lemma wallSin_damp {p : ℝ} (hp : p^2 = 1) (hs : 0 < s) {k : ℕ}
    (hk : -(-1:ℝ)^k = p) {x : ℝ} (hx : x ∈ interval) :
    dampOp s (wallSin k) x = (2*s / (s^2+stripFreq k^2)) * wallSin k x +
      (dampOp s (wallSin k) 1 / edgeDen s p) * edgeProfile s p x := by
  obtain ⟨_,h2,_,_⟩ := wall_values k
  refine damp_dirichlet (wallSin_deriv k) (wallSin_second k) ?_ ?_ h2 hs hp hx
  · rw [← hk]; exact (wall_parity k 1).2
  · rw [(wall_parity k 1).1, ← hk]; ring

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

lemma density_linear {t : ℝ} (ht : 0 < t) : boundaryDensity t ≤ t := by
  have he : exp (-phaseIntegral t) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (phase_nonneg ht))
  have hd : t / (1 + t^2) ≤ t := div_le_self ht.le (by nlinarith [sq_nonneg t])
  have hp : 1 ≤ √(2 : ℝ) := by norm_num
  have hπ := one_le_mul_of_one_le_of_one_le hp (by linarith [pi_gt_three] : 1 ≤ π)
  exact (div_le_self (by positivity : 0 ≤ t / (1 + t^2) * exp (-phaseIntegral t)) hπ).trans
    ((mul_le_of_le_one_right (by positivity) he).trans hd)

theorem correction_quadratic {s : ℝ} (hs : 0 < s) : correction s ≤ 1 / s^2 := by
  have hi : IntegrableOn (fun t => t * exp (-(s*t))) (Ioi 0) :=
    .of_integral_ne_zero (by rw [laplace_first hs]; positivity)
  rw [← laplace_first hs, correction]
  apply integral_mono_ae (correction_integrable hs) hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [neg_mul]
  exact mul_le_mul_of_nonneg_right (density_linear ht) (exp_pos _).le

lemma laplace_moment {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (∫ t in Ioi (0:ℝ), t^n * exp (-(s*t))) = n.factorial / s^(n+1) := by
  have he := integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ) < n+1 by positivity) hs
  rw [Gamma_nat_eq_factorial, ← Nat.cast_succ, rpow_natCast, div_pow, one_pow] at he
  simp only [Nat.cast_succ, add_sub_cancel_right, rpow_natCast] at he
  rw [he, Nat.succ_eq_add_one]
  ring

lemma correction_moment {s : ℝ} (hs : 0 < s) (n : ℕ) :
    IntegrableOn (fun t => t^n * (boundaryDensity t * exp (-s*t))) (Ioi 0) ∧
    (∫ t in Ioi 0, t^n * (boundaryDensity t * exp (-s*t))) ≤
      (n+1).factorial / s^(n+2) := by
  let f := fun t => t^n * (boundaryDensity t * exp (-s*t))
  let g := fun t => t^(n+1) * exp (-(s*t))
  have hi : IntegrableOn g (Ioi 0) := .of_integral_ne_zero (by
    unfold g
    rw [laplace_moment hs]
    positivity)
  have hb : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖f t‖ ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := ht
    have hd := (density_bound hp).1
    unfold f g
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), neg_mul, ← mul_assoc, pow_succ]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (density_linear hp) (by positivity)) (exp_pos _).le
  have hf : IntegrableOn f (Ioi 0) := hi.mono' (by
    have hm := density_measurable
    unfold f
    fun_prop) hb
  refine ⟨hf, ?_⟩
  rw [← laplace_moment hs (n+1)]
  exact integral_mono_ae hf hi (hb.mono fun _ h => (Real.le_norm_self _).trans h)

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {s p : ℝ} {h : ℝ → ℝ}

def boundKernel (s a : ℝ) := 2*s / (s^2+a^2)

def corrected (s p : ℝ) (h : ℝ → ℝ) (x : ℝ) :=
  dampOp s h x + (dampOp s h 1 / edgeDen s (-p)) * edgeProfile s p x

lemma edge_cont (s p : ℝ) : Continuous (edgeProfile s p) := by
  unfold edgeProfile
  fun_prop

lemma corrected_cont (hs : 0 < s) (hi : IntegrableOn h interval) (p : ℝ) :
    Continuous (corrected s p h) :=
  (damp_continuous hs hi).add (continuous_const.mul (edge_cont _ _))

lemma wrongParity (hd : IsFormDomain h) (hp : p^2 = 1) (he : HasSign p h) {k : ℕ}
    (hk : (-1:ℝ)^k ≠ p) : (∫ t in interval, h t * wallCos k t) = 0 := by
  have hn : (-1:ℝ)^k = -p := by
    have hq : ((-1:ℝ)^k)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rcases sq_eq_one_iff.mp hp with hp | hp <;>
      rcases sq_eq_one_iff.mp hq with hq | hq <;> grind
  let F := fun t => h t * wallCos k t
  have hv : (fun t => F (-t)) =ᵐ[volume] fun t => -F t := by
    filter_upwards [he] with t ht
    unfold F
    rw [ht, (wall_parity k t).1, hn]
    linear_combination -(h t * wallCos k t) * hp
  have hv' := integral_congr_ae hv
  rw [integral_neg_eq_self, integral_neg] at hv'
  rw [wholePair _ hd]
  change (∫ t, F t) = 0
  linarith

lemma corrected_moment (hs : 0 < s) (hi : IntegrableOn h interval)
    (hp : p^2 = 1) (he : HasSign p h) {k : ℕ} (hk : (-1:ℝ)^k = p) :
    (∫ x in interval, corrected s p h x * wallCos k x) =
      boundKernel s (stripFreq k) * ∫ x in interval, h x * wallCos k x := by
  have hc := wallCos_cont k
  have hi' : IntegrableOn (wallCos k) interval :=
    hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hf : HasSign p (wallCos k) := ae_of_all _ fun x => by rw [← hk]; exact (wall_parity k x).1
  let A := dampOp s h 1 / edgeDen s (-p)
  let B := dampOp s (wallCos k) 1 / edgeDen s (-p)
  let d := boundKernel s (stripFreq k)
  have hv : (∫ y in interval, h y * dampOp s (wallCos k) y) =
      d * (∫ y in interval, h y * wallCos k y) - B * (2 * dampOp s h 1) := by
    rw [← edge_pair hi hp he, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((interval_mul hi hc).const_mul d) ((interval_mul hi (edge_cont s p)).const_mul B)]
    apply setIntegral_congr_fun (show MeasurableSet interval from measurableSet_Ioo)
    intro y hy
    dsimp only
    rw [wallCos_damp hp hs hk hy]
    unfold d B boundKernel
    ring
  have h1 : IntegrableOn (fun x => dampOp s h x * wallCos k x) interval := (wall_lp (damp_continuous hs hi)).integrable_mul (wall_lp hc)
  have h2 : IntegrableOn (fun x => wallCos k x * edgeProfile s p x) interval := (wall_lp hc).integrable_mul (wall_lp (edge_cont s p))
  have e (x : ℝ) : corrected s p h x * wallCos k x =
      dampOp s h x * wallCos k x + A * (wallCos k x * edgeProfile s p x) := by
    unfold A corrected
    ring
  simp_rw [e]
  rw [integral_add h1 (h2.const_mul A), integral_const_mul, edge_pair hi' hp hf,
    damp_dual hs hi hi', hv]
  unfold A B d
  ring

lemma damp_le_corrected (hs : 0 < s) (hi : IntegrableOn h interval)
    (hp : p^2 = 1) (he : HasSign p h) :
    (∫ x in interval, h x * dampOp s h x) ≤ ∫ x in interval, h x * corrected s p h x := by
  let A := dampOp s h 1 / edgeDen s (-p)
  have e (x : ℝ) : h x * corrected s p h x =
      h x * dampOp s h x + A * (h x * edgeProfile s p x) := by
    unfold A corrected
    ring
  simp_rw [e]
  rw [integral_add (interval_mul hi (damp_continuous hs hi))
    ((interval_mul hi (edge_cont s p)).const_mul A), integral_const_mul, edge_pair hi hp he]
  apply le_add_of_nonneg_right
  have hd := edgeDen_pos (p := -p) hs (by simpa using hp)
  rw [show A * (2*dampOp s h 1) = 2*(dampOp s h 1)^2 / edgeDen s (-p) by unfold A; ring]
  positivity

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {s a p : ℝ} {h : ℝ → ℝ}

lemma boundKernel_anti (hs : 0 < s) {b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    boundKernel s b ≤ boundKernel s a := by
  unfold boundKernel
  gcongr

lemma kernel_lower (hs : 0 < s) (ha : 0 ≤ a)
    (hd : IsFormDomain h) (hp : p^2 = 1) (he : HasSign p h)
    (hz : ∀ k, (-1:ℝ)^k = p → stripFreq k < a → (∫ t in interval, h t * wallCos k t) = 0) :
    (∫ t in interval, h t * dampOp s h t) ≤ boundKernel s a * ∫ t in interval, h t ^ 2 := by
  have hi := (formL1 hd).integrableOn (s := interval)
  let d := boundKernel s a
  let g := fun t => corrected s p h t - d * h t
  have hc := corrected_cont hs hi p
  have hf := hd.1.restrict interval
  have hg : MemLp g 2 (volume.restrict interval) := (wall_lp hc).sub (hf.const_mul d)
  have hh : (∫ t in interval, h t * g t) ≤ 0 := by
    refine wall_nonpos hf hg (fun k => ?_)
    by_cases hk : (-1:ℝ)^k = p
    · rcases lt_or_ge (stripFreq k) a with hka | hka
      · rw [hz k hk hka, zero_mul]
      have ht : IntegrableOn (fun t => corrected s p h t * wallCos k t) interval :=
        (wall_lp hc).integrable_mul (wall_lp (wallCos_cont k))
      unfold g
      simp_rw [sub_mul, mul_assoc d]
      rw [integral_sub ht ((interval_mul hi (wallCos_cont k)).const_mul d),
        integral_const_mul, corrected_moment hs hi hp he hk, ← sub_mul, mul_left_comm, ← sq]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (boundKernel_anti hs ha hka))
        (sq_nonneg _)
    · rw [wrongParity hd hp he hk, zero_mul]
  have eq (t : ℝ) : h t * g t = h t * corrected s p h t - d * h t ^ 2 := by
    unfold g
    ring
  simp_rw [eq] at hh
  rw [integral_sub (interval_mul hi hc) (hf.integrable_sq.const_mul d),
    integral_const_mul, sub_nonpos] at hh
  exact (damp_le_corrected hs hi hp he).trans hh

lemma fraction_kernel (hs : 0 < s) (a : ℝ) :
    fraction a s = 1 - s/2 * boundKernel s a := by
  unfold fraction boundKernel
  have : 0 < s^2+a^2 := by positivity
  field_simp
  ring

theorem lower_energy (ha : 0 ≤ a) (hd : IsFormDomain h) (hp : p^2 = 1) (he : HasSign p h)
    (hz : ∀ k, (-1:ℝ)^k = p → stripFreq k < a → (∫ t in interval, h t * wallCos k t) = 0) :
    a * (∫ t in interval, h t ^ 2) ≤ energy h h := by
  apply layer_lower hd ha
  intro s hs
  rw [layer_eq hs hd, fraction_kernel hs, sub_mul, one_mul, mul_assoc]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (kernel_lower hs ha hd hp he hz)
    (by positivity)) _

def wallFunctional (k : ℕ) : graph →ₗ[ℝ] ℝ where
  toFun z := ∫ t in interval, inclusion z t * wallCos k t
  map_add' := by
    intro x y
    rw [map_add, ← integral_add (interval_mul (formL1 (inclusion_spec x).domain).integrableOn
      (wallCos_cont k)) (interval_mul (formL1 (inclusion_spec y).domain).integrableOn
      (wallCos_cont k))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (inclusion x) (inclusion y))] with t ht
    rw [ht, Pi.add_apply, add_mul]
  map_smul' := by
    intro c x
    rw [map_smul, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (inclusion x))] with t ht
    rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]

end HalfInterval
end

open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

lemma same_parity (n r : ℕ) : (-1:ℝ)^(2*n+r) = (-1:ℝ)^r := by
  rw [pow_add, pow_mul]
  norm_num

lemma stripFreq_mono : StrictMono stripFreq := by
  intro i j h
  unfold stripFreq
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) (by positivity)

lemma strip_norm {z : graph} {h : ℝ → ℝ} (hd : IsFormDomain h) (he : inclusion z =ᵐ[volume] h) :
    (∫ x in interval, h x ^ 2) = ‖inclusion z‖ ^ 2 := by
  simp_rw [sq (h _), graph_pair hd he he, real_inner_self_eq_norm_sq]

lemma strip_value {z : graph} {h : ℝ → ℝ} (he : inclusion z =ᵐ[volume] h) :
    energy h h = formValue z := by
  rw [graph_energy he he, real_inner_self_eq_norm_sq, formValue]

theorem strip_lower (n r : ℕ) (hr : r ≤ 1) :
    LowerTest ((-1:ℝ)^r) n (stripFreq (2*n+r)) := by
  let L : graph →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i : Fin n => wallFunctional (2*i.val+r)
  refine ⟨L, fun z hz hL => ?_⟩
  have hd := (inclusion_spec z).domain
  have hp : ((-1:ℝ)^r)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have he := EventuallyEq.rfl (f := ⇑(inclusion z)) (l := ae volume)
  rw [← strip_norm hd he, ← strip_value he]
  refine lower_energy (by unfold stripFreq; positivity) hd hp hz ?_
  intro k hk ha
  have hb := stripFreq_mono.lt_iff_lt.mp ha
  have hc : k = 2*(k/2)+r := by
    have hv := same_parity (k/2) (k%2)
    rw [show 2*(k/2)+k%2 = k by omega, hk] at hv
    have : k%2 = 0 ∨ k%2 = 1 := by omega
    rcases this with h | h <;> interval_cases r <;> first | omega | norm_num [h] at hv
  have hm : k/2 < n := by omega
  have hu : (∫ t in interval, inclusion z t * wallCos (2*(k/2)+r) t) = 0 :=
    congrFun hL ⟨k/2, hm⟩
  rwa [← hc] at hu

end HalfInterval
end
end

section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

open scoped ContDiff
variable {h g : ℝ → ℝ}

lemma lipschitz_form {L : NNReal} (hl : LipschitzWith L g)
    (gz : ∀ x ∉ interval, g x = 0) : IsFormDomain g := by
  have gc : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (show Function.support g ⊆ Icc (-1) 1 from fun x hx =>
      Ioo_subset_Icc_self (by_contra fun hn => hx (gz _ hn)))
  refine ⟨hl.continuous.memLp_of_hasCompactSupport gc, Eventually.of_forall gz, ?_⟩
  obtain ⟨M, hm⟩ := gc.exists_bound_of_continuous hl.continuous
  let B : ℝ := (L : ℝ)^2 + (M + M)^2
  let k := fun t : ℝ => B * (1 + t ^ 2)⁻¹
  have hi : Integrable k := integrable_inv_one_add_sq.const_mul _
  have hk (t : ℝ) : 0 ≤ k t := by unfold k B; positivity
  have hb (x y : ℝ) : (g x - g y)^2 / (x - y)^2 ≤ k (y - x) := by
    by_cases hxy : x - y = 0
    · rw [hxy, zero_pow (by decide : 2 ≠ 0), div_zero]
      exact hk _
    have h1 := hl.dist_le_mul x y
    simp only [Real.dist_eq] at h1
    have h2 := (norm_sub_le (g x) (g y)).trans (add_le_add (hm x) (hm y))
    rw [Real.norm_eq_abs] at h2
    have e1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have e2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [mul_pow, sq_abs, sq_abs] at e1
    rw [sq_abs] at e2
    unfold k B
    rw [← div_eq_mul_inv, sub_sq_comm y x, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right e2 (sq_nonneg (x - y))]
  let a := interval.indicator (fun _ => (1 : ℝ))
  have ai : Integrable a := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
    exact integrableOn_const (by simp [Real.volume_Ioo])
  let F := fun z : ℝ × ℝ => a z.1 * k (z.2 - z.1)
  have fi : Integrable F (volume.prod volume) :=
    (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable (ai.mul_prod hi)
  have fn (z : ℝ × ℝ) : 0 ≤ F z :=
    mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (hk _)
  refine (fi.add fi.swap).mono' ?_ (Eventually.of_forall fun z => ?_)
  · have := hl.continuous
    apply Measurable.aestronglyMeasurable
    fun_prop
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply, Function.comp_apply]
    by_cases h1 : z.1 ∈ interval
    · apply le_add_of_le_of_nonneg _ (fn _)
      simpa only [F, a, indicator_of_mem h1, one_mul] using hb z.1 z.2
    by_cases h2 : z.2 ∈ interval
    · apply le_add_of_nonneg_of_le (fn _) _
      rw [sub_sq_comm (g z.1), sub_sq_comm z.1]
      simpa only [F, a, Prod.fst_swap, Prod.snd_swap, indicator_of_mem h2, one_mul]
        using hb z.2 z.1
    · simpa only [gz _ h1, gz _ h2, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
        using add_nonneg (fn z) (fn z.swap)

def clampWall (x : ℝ) := max (-1) (min x 1)

lemma clamp_mem (x : ℝ) : clampWall x ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

def wallTest (k : ℕ) (x : ℝ) := wallSin k (clampWall x)

lemma wall_inside (k : ℕ) {x : ℝ} (hx : x ∈ interval) : wallTest k x = wallSin k x := by
  rw [wallTest, clampWall, min_eq_left hx.2.le, max_eq_right hx.1.le]

lemma wall_out (k : ℕ) {x : ℝ} (hx : x ∉ interval) : wallTest k x = 0 := by
  unfold wallTest clampWall
  rcases le_or_gt x (-1) with h|h
  · rw [max_eq_left ((min_le_left _ _).trans h)]
    exact (wall_values k).1
  · rw [min_eq_right (le_of_not_gt (fun hv => hx ⟨h,hv⟩)), max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
    exact (wall_values k).2.1

lemma wall_domain (k : ℕ) : IsFormDomain (wallTest k) := by
  have hc : ContDiff ℝ 1 (wallSin k) := by unfold wallSin stripAngle; fun_prop
  obtain ⟨L,hL⟩ := hc.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-1) 1) isCompact_Icc
  have hm : LipschitzWith 1 clampWall := (LipschitzWith.id.min_const 1).const_max (-1)
  apply lipschitz_form (L := L) _ (fun _ hx => wall_out k hx)
  intro x y
  exact (hL (clamp_mem x) (clamp_mem y)).trans
    (mul_le_mul_right (by simpa using hm x y) _)

def wallGraph (k : ℕ) := liftForm (wall_domain k)

lemma wallSector (k : ℕ) : wallGraph k ∈ sector (-(-1:ℝ)^k) := by
  refine sector_lift _ (fun x => ?_)
  by_cases hx : x ∈ interval
  · have hn : -x ∈ interval := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [wall_inside k hx, wall_inside k hn]
    exact (wall_parity k x).2
  have hn : -x ∉ interval := fun hh => hx ⟨by linarith [hh.2], by linarith [hh.1]⟩
  rw [wall_out k hx, wall_out k hn, mul_zero]

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {n : ℕ}

def dirIndex (r i : ℕ) := 2*i+r+1

def dirGraph (r : ℕ) (i : ℕ) := wallGraph (dirIndex r i)

lemma dirParity (r i : ℕ) : -(-1:ℝ)^dirIndex r i = (-1:ℝ)^r := by
  rw [dirIndex, pow_succ, same_parity]
  ring

lemma dirSector (r : ℕ) (c : Fin (n+1) → ℝ) :
    synthesize (dirGraph r) n c ∈ sector ((-1:ℝ)^r) := by
  apply (sector _).sum_mem
  intro i _
  apply (sector _).smul_mem
  have hh := wallSector (dirIndex r i.val)
  rw [dirParity] at hh
  exact hh

def dirComb (r : ℕ) (c : Fin (n+1) → ℝ) (x : ℝ) :=
  ∑ i, c i * wallTest (dirIndex r i.val) x

lemma dirComb_spec (r : ℕ) (c : Fin (n+1) → ℝ) :
    inclusion (synthesize (dirGraph r) n c) =ᵐ[volume] dirComb r c := by
  change ⇑(inclusion (∑ i, c i • dirGraph r i.val)) =ᵐ[volume] _
  rw [map_sum]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have hh (i : Fin (n+1)) : ⇑(inclusion (c i • dirGraph r i.val)) =ᵐ[volume]
      fun x => c i * wallTest (dirIndex r i.val) x := by
    rw [map_smul]
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [lift_spec (wall_domain (dirIndex r i.val))] with x hx
    exact congrArg (c i * ·) hx
  filter_upwards [ae_all_iff.mpr hh] with x hx
  exact Finset.sum_congr rfl (fun i _ => hx i)

lemma wallSin_cont (k : ℕ) : Continuous (wallSin k) := by
  unfold wallSin stripAngle
  fun_prop

lemma dirComb_pair (r : ℕ) (c : Fin (n+1) → ℝ) {g : ℝ → ℝ} (hg : IntegrableOn g interval) :
    (∫ x in interval, dirComb r c x * g x) =
      ∑ i, c i * ∫ x in interval, g x * wallSin (dirIndex r i.val) x := by
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  · apply setIntegral_congr_fun (show MeasurableSet interval from measurableSet_Ioo)
    intro x hx
    dsimp only [dirComb]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [wall_inside _ hx]
    ring
  · exact fun i _ => (interval_mul hg (wallSin_cont _)).const_mul _

lemma dirComb_coeff (r : ℕ) (c : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    (∫ x in interval, dirComb r c x * wallSin (dirIndex r i.val) x) = c i := by
  have hi : IntegrableOn (wallSin (dirIndex r i.val)) interval :=
    (wallSin_cont _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [dirComb_pair r c hi]
  · have he (j : Fin (n+1)) : dirIndex r i.val = dirIndex r j.val ↔ i = j := by
      unfold dirIndex
      omega
    simp_rw [fun j : Fin (n+1) => wallSin_inner (dirIndex r i.val) (dirIndex r j.val)
      (Nat.succ_pos _), he]
    simp

lemma dirComb_norm (r : ℕ) (c : Fin (n+1) → ℝ) (hd : IsFormDomain (dirComb r c)) :
    (∫ x in interval, dirComb r c x ^ 2) = ∑ i, c i ^ 2 := by
  simp_rw [sq, dirComb_pair r c (formL1 hd).integrableOn, dirComb_coeff]

end HalfInterval
end

open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {n : ℕ} {s p : ℝ}

lemma dirMoment_ne (hs : 0 < s) {k : ℕ} (hk : 0 < k) :
    dampOp s (wallSin k) 1 ≠ 0 := by
  let q := -(-1:ℝ)^k
  have hp : q^2 = 1 := by
    unfold q
    rw [neg_sq, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have hq : stripFreq k * wallCos k (-1) = -q * (stripFreq k * wallCos k 1) := by
    rw [(wall_parity k 1).1]
    unfold q
    ring
  have hd := edgeDen_pos hs hp
  rw [damp_edge (wallSin_deriv k) (wallSin_second k) (show wallSin k (-1) = q * wallSin k 1
    from (wall_parity k 1).2) hq hs, (wall_values k).2.1, mul_zero, zero_sub]
  have ha : 0 < stripFreq k := by unfold stripFreq; positivity
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hd.ne' (mul_ne_zero ha.ne'
    (by rw [(wall_values k).2.2.2]; positivity)))) (by positivity)

lemma wallSin_integrable (k : ℕ) : IntegrableOn (wallSin k) interval :=
  (wallSin_cont k).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma dirMoment (r : ℕ) (c : Fin (n+1) → ℝ) (s : ℝ) :
    dampOp s (dirComb r c) 1 = ∑ i, c i * dampOp s (wallSin (dirIndex r i.val)) 1 := by
  have hi : IntegrableOn (fun x => damp s (x-1)) interval :=
    (by unfold damp; fun_prop : Continuous (fun x => damp s (x-1))).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  unfold dampOp
  simpa only [mul_comm (dirComb r c _) (damp s _)] using dirComb_pair r c hi

lemma dirMoment_pair (hs : 0 < s) (hp : p^2 = 1)
    {h : ℝ → ℝ} (hi : IntegrableOn h interval) (he : HasSign p h)
    {k : ℕ} (hk : -(-1:ℝ)^k = p) :
    (∫ x in interval, dampOp s h x * wallSin k x) =
      boundKernel s (stripFreq k) * (∫ x in interval, h x * wallSin k x) +
      dampOp s (wallSin k) 1 * (2 * dampOp s h 1 / edgeDen s p) := by
  rw [damp_dual hs hi (wallSin_integrable k)]
  let d := boundKernel s (stripFreq k)
  let B := dampOp s (wallSin k) 1 / edgeDen s p
  have hq : (∫ y in interval, h y * dampOp s (wallSin k) y) =
      d * (∫ y in interval, h y * wallSin k y) + B * (∫ y in interval, h y * edgeProfile s p y) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((interval_mul hi (wallSin_cont k)).const_mul d)
        ((interval_mul hi (edge_cont s p)).const_mul B)]
    apply setIntegral_congr_fun (show MeasurableSet interval from measurableSet_Ioo)
    intro x hx
    dsimp only
    rw [wallSin_damp hp hs hk hx]
    unfold d B boundKernel
    ring
  rw [hq, edge_pair hi hp he]
  unfold B d
  ring

lemma dir_damp (hs : 0 < s) (r : ℕ) (c : Fin (n+1) → ℝ)
    (hd : IsFormDomain (dirComb r c)) (he : HasSign ((-1:ℝ)^r) (dirComb r c)) :
    (∫ x in interval, dirComb r c x * dampOp s (dirComb r c) x) =
      (∑ i : Fin (n+1), boundKernel s (stripFreq (dirIndex r i.val)) * c i ^ 2) +
      2 * (dampOp s (dirComb r c) 1)^2 / edgeDen s ((-1:ℝ)^r) := by
  have hp : ((-1:ℝ)^r)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hi := (formL1 hd).integrableOn (s := interval)
  have hc := damp_continuous hs hi
  have hj : IntegrableOn (dampOp s (dirComb r c)) interval :=
    hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [dirComb_pair r c hj]
  simp_rw [fun i : Fin (n+1) => dirMoment_pair hs hp hi he (dirParity r i.val),
    dirComb_coeff, mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← dirMoment]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · ring

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {n : ℕ} {s : ℝ}

lemma dirFreq_mono (r : ℕ) : StrictMono fun i => stripFreq (dirIndex r i) := by
  intro i j hij
  apply stripFreq_mono
  unfold dirIndex
  omega

lemma dirKernel_lt (hs : 0 < s) (r : ℕ) {i : ℕ} (hi : i < n) :
    boundKernel s (stripFreq (dirIndex r n)) < boundKernel s (stripFreq (dirIndex r i)) := by
  have he : stripFreq (dirIndex r i) < stripFreq (dirIndex r n) := dirFreq_mono r hi
  have hp : 0 ≤ stripFreq (dirIndex r i) := by unfold stripFreq; positivity
  unfold boundKernel
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (add_lt_add_right (pow_lt_pow_left₀ he hp (by norm_num : 2 ≠ 0)) _)

lemma dir_damp_strict (hs : 0 < s) (r : ℕ) (c : Fin (n+1) → ℝ) (hn : c ≠ 0)
    (hd : IsFormDomain (dirComb r c)) (he : HasSign ((-1:ℝ)^r) (dirComb r c)) :
    boundKernel s (stripFreq (dirIndex r n)) * (∫ x in interval, dirComb r c x ^ 2) <
      ∫ x in interval, dirComb r c x * dampOp s (dirComb r c) x := by
  have hp : ((-1:ℝ)^r)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hb := edgeDen_pos hs hp
  rw [dir_damp hs r c hd he, dirComb_norm r c hd, Finset.mul_sum]
  have hle (i : Fin (n+1)) (_ : i ∈ Finset.univ) :
      boundKernel s (stripFreq (dirIndex r n)) * c i ^ 2 ≤
      boundKernel s (stripFreq (dirIndex r i.val)) * c i ^ 2 :=
    mul_le_mul_of_nonneg_right (boundKernel_anti hs (by unfold stripFreq; positivity)
      ((dirFreq_mono r).monotone (by omega : i.val ≤ n))) (sq_nonneg _)
  by_cases hx : ∃ i : Fin (n+1), i.val < n ∧ c i ≠ 0
  · obtain ⟨i,hi,hc⟩ := hx
    exact lt_add_of_lt_of_nonneg (Finset.sum_lt_sum hle ⟨i, Finset.mem_univ _,
      mul_lt_mul_of_pos_right (dirKernel_lt hs r hi) (sq_pos_of_ne_zero hc)⟩) (by positivity)
  have hz (i : Fin (n+1)) (hi : i ≠ Fin.last n) : c i = 0 :=
    by_contra fun hc => hx ⟨i, by simp [Fin.ext_iff] at hi; omega, hc⟩
  have hc : c (Fin.last n) ≠ 0 := by
    intro hv
    apply hn
    funext i
    by_cases hi : i = Fin.last n
    · rwa [hi, Pi.zero_apply]
    exact hz i hi
  have hne : dampOp s (dirComb r c) 1 ≠ 0 := by
    rw [dirMoment, Finset.sum_eq_single (Fin.last n)]
    · exact mul_ne_zero hc (dirMoment_ne hs (Nat.succ_pos _))
    · intro i _ hi
      rw [hz i hi, zero_mul]
    · simp
  exact lt_add_of_le_of_pos (Finset.sum_le_sum hle) (by positivity)

theorem strip_upper (n r : ℕ) : UpperTest ((-1:ℝ)^r) n (stripFreq (dirIndex r n)) := by
  refine ⟨synthesize (dirGraph r) n, fun c hc => ⟨dirSector r c, ?_⟩⟩
  have he := dirComb_spec r c
  have hd := form_ae (inclusion_spec _).domain he
  have hp : HasSign ((-1:ℝ)^r) (dirComb r c) := HasSign.transfer (dirSector r c) he
  rw [← strip_norm hd he, ← strip_value he]
  apply layer_upper hd (by unfold stripFreq; positivity)
  intro s hs
  rw [layer_eq hs hd, fraction_kernel hs, sub_mul, one_mul, mul_assoc]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (dir_damp_strict hs r c hc hd hp)
    (by positivity)) _

theorem strip_tests : StripTests := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert strip_lower n 0 (by decide) using 1 <;> simp [stripFreq]; ring
  · convert strip_upper n 0 using 1 <;> simp [stripFreq, dirIndex]; ring
  · convert strip_lower n 1 (by decide) using 1 <;> simp [stripFreq]; ring
  · convert strip_upper n 1 using 1 <;> simp [stripFreq, dirIndex]; ring

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def freq (n : ℕ) : ℝ := n+1
def sn (n : ℕ) (t : ℝ) := sin (freq n * t)
def cs (n : ℕ) (t : ℝ) := cos (freq n * t)

lemma freq_pos (n : ℕ) : 0 < freq n := by unfold freq; positivity

lemma sn_cont (i : ℕ) : Continuous (sn i) := by unfold sn; fun_prop
lemma cs_cont (i : ℕ) : Continuous (cs i) := by unfold cs; fun_prop

def AngOrtho (V : ℕ → ℝ → ℝ) : Prop :=
  (∀ i, Continuous (V i)) ∧ ∀ i j,
    (∫ x in Ioc 0 π, V i x * V j x) = if i = j then π/2 else 0

lemma sn_ortho : AngOrtho sn := by
  refine ⟨sn_cont, fun i j => ?_⟩
  simpa [sn, freq] using sine_orthogonal (i+1) (j+1) (Nat.succ_pos _)

lemma cs_ortho : AngOrtho cs := by
  refine ⟨cs_cont, fun i j => ?_⟩
  have he := wallCos_inner (i+1) (j+1)
  unfold wallCos at he
  rw [strip_subst (fun b => cos (((i+1:ℕ):ℝ)*b) * cos (((j+1:ℕ):ℝ)*b)),
    inv_mul_eq_iff_eq_mul₀ (by positivity : π/2 ≠ 0)] at he
  simpa [cs, freq, mul_ite] using he

def angPair (f g : ℝ → ℝ) := ∫ t in Ioc 0 π, f t * g t
def angNorm (f : ℝ → ℝ) := angPair f f
def angCoef (V : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (i : ℕ) := angPair f (V i) / (π/2)
def angSum (V : ℕ → ℝ → ℝ) (c : ℕ → ℝ) (J : Finset ℕ) (t : ℝ) := ∑ i ∈ J, c i * V i t

variable {V : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {c : ℕ → ℝ}

lemma ang_int (hf : Continuous f) : IntegrableOn f (Ioc 0 π) :=
  hf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma angSum_cont (hv : AngOrtho V) (c : ℕ → ℝ) (J : Finset ℕ) : Continuous (angSum V c J) :=
  continuous_finsetSum J fun i _ => continuous_const.mul (hv.1 i)

lemma angSum_pair (hv : AngOrtho V) (c : ℕ → ℝ) (J : Finset ℕ) (hf : Continuous f) :
    angPair (angSum V c J) f = ∑ i ∈ J, c i * angPair f (V i) := by
  unfold angPair angSum
  simp_rw [Finset.sum_mul, ← integral_const_mul]
  have hi (i) : IntegrableOn (fun t => f t*V i t) (Ioc 0 π) := ang_int (hf.mul (hv.1 i))
  rw [← integral_finsetSum J (fun i _ => (hi i).const_mul (c i))]
  apply integral_congr_ae
  filter_upwards with x
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma angSum_norm (hv : AngOrtho V) (c : ℕ → ℝ) (J : Finset ℕ) :
    angNorm (angSum V c J) = (∑ i ∈ J, c i ^ 2) * (π/2) := by
  rw [angNorm, angSum_pair hv c J (angSum_cont hv _ _), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [angSum_pair hv _ _ (hv.1 _)]
  simp [angPair, hv.2, hi, sq, mul_assoc]

lemma angNorm_nonneg (f : ℝ → ℝ) : 0 ≤ angNorm f :=
  integral_nonneg fun _ => mul_self_nonneg _

lemma ang_bessel (hv : AngOrtho V) (hf : Continuous f) (J : Finset ℕ) :
    (∑ i ∈ J, angCoef V f i ^ 2) * (π/2) ≤ angNorm f := by
  let P := angSum V (angCoef V f) J
  have hc := angSum_cont hv (angCoef V f) J
  have he : angPair P f = angNorm P := by
    rw [angSum_norm hv, angSum_pair hv _ _ hf, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold angCoef
    field_simp
  have hm : angNorm (fun t => f t - P t) = angNorm f - 2 * angPair P f + angNorm P := by
    have e (t : ℝ) : (f t-P t)*(f t-P t) = f t*f t - 2*(P t*f t) + P t*P t := by ring
    unfold angNorm angPair
    simp_rw [e]
    have hi : IntegrableOn (fun x => f x*f x) (Ioc 0 π) := ang_int (hf.mul hf)
    have hj : IntegrableOn (fun t => P t*f t) (Ioc 0 π) := ang_int (hc.mul hf)
    have hk : IntegrableOn (fun t => P t*P t) (Ioc 0 π) := ang_int (hc.mul hc)
    have hl : IntegrableOn (fun x => f x*f x - 2*(P x*f x)) (Ioc 0 π) := hi.sub (hj.const_mul 2)
    rw [integral_add hl hk, integral_sub hi (hj.const_mul 2),
      integral_const_mul]
  rw [← angSum_norm hv]
  change angNorm P ≤ angNorm f
  linarith [angNorm_nonneg (fun t => f t-P t)]

lemma ang_summable (hv : AngOrtho V) (hf : Continuous f) :
    Summable (fun i => angCoef V f i ^ 2) :=
  summable_of_sum_le (c := angNorm f / (π/2)) (fun i => sq_nonneg _)
    fun J => (le_div_iff₀ (by positivity : 0 < π/2)).mpr (ang_bessel hv hf J)

lemma angSum_bound (hv : AngOrtho V) (hs : Summable (fun i => c i ^ 2)) (J : Finset ℕ) :
    angNorm (angSum V c J) ≤ (∑' i, c i ^ 2) * (π/2) := by
  rw [angSum_norm hv]
  exact mul_le_mul_of_nonneg_right (hs.sum_le_tsum J (fun i _ => sq_nonneg _)) (by positivity)

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def angSeries (c : ℕ → ℝ) (t : ℝ) := ∑' i, c i * sn i t
def upFreq (c : ℕ → ℝ) (i : ℕ) := freq i * c i
def symLift (f : ℝ → ℝ) (t : ℝ) := f (cos t)
def sinProd (g : ℝ → ℝ) (t : ℝ) := g t * sin t

variable {c : ℕ → ℝ} {f : ℝ → ℝ}

lemma up_summable (hs : Summable (fun i => upFreq c i ^ 2)) : Summable (fun i => |c i|) := by
  have hi : Summable (fun i => (freq i ^ 2)⁻¹) := by
    simpa [freq] using (summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
  apply Summable.of_nonneg_of_le (fun i => abs_nonneg _) _ (hs.add hi)
  intro i
  have hp := freq_pos i
  have he : (freq i * |c i|) * (freq i)⁻¹ = |c i| := by field_simp
  have hq : (freq i * |c i|)^2 = upFreq c i ^ 2 := by rw [upFreq, mul_pow, mul_pow, sq_abs]
  rw [← inv_pow, ← hq]
  nlinarith [sq_nonneg (freq i * |c i| - (freq i)⁻¹), abs_nonneg (c i)]

lemma sn_bound (a : ℝ) (i : ℕ) (t : ℝ) : ‖a * sn i t‖ ≤ |a| := by
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

lemma angSeries_cont (hs : Summable (fun i => |c i|)) : Continuous (angSeries c) :=
  continuous_tsum (fun i => continuous_const.mul (sn_cont i)) hs (fun i t => sn_bound _ i t)

lemma angSeries_sum (hs : Summable (fun i => |c i|)) (t : ℝ) :
    HasSum (fun i => c i * sn i t) (angSeries c t) :=
  (hs.of_norm_bounded (fun i => sn_bound _ i t)).hasSum

lemma angSeries_coef (hs : Summable (fun i => |c i|)) (k : ℕ) :
    angPair (angSeries c) (sn k) = c k * (π/2) := by
  let F := fun (i : ℕ) t => c i * sn i t * sn k t
  have hx : HasSum (fun i => ∫ t in Ioc 0 π, F i t) (angPair (angSeries c) (sn k)) := by
    apply hasSum_integral_of_dominated_convergence (fun i _ => |c i|)
    · exact fun i => ((continuous_const.mul (sn_cont i)).mul (sn_cont k)).aestronglyMeasurable
    · exact fun i => ae_of_all _ fun t => by
        unfold F
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (by
          rw [Real.norm_eq_abs]; exact abs_sin_le_one _)).trans (sn_bound _ _ _)
    · exact ae_of_all _ fun _ => hs
    · exact integrable_const (μ := volume.restrict (Ioc 0 π)) (∑' i, |c i|)
    · exact ae_of_all _ fun t => (angSeries_sum hs t).mul_right _
  have he (i : ℕ) : (∫ t in Ioc 0 π, F i t) = if i = k then c k * (π/2) else 0 := by
    unfold F
    simp_rw [mul_assoc, integral_const_mul, sn_ortho.2]
    split
    next hh => rw [hh]
    next => rw [mul_zero]
  simp_rw [he] at hx
  simpa using hx.tsum_eq.symm

lemma cos_inside {b : ℝ} (hb : b ∈ Ioo 0 π) : cos b ∈ interval := by
  have ha := Ioo_subset_Icc_self hb
  have h1 := strictAntiOn_cos ha (right_mem_Icc.mpr pi_pos.le) hb.2
  have h2 := strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) ha hb.1
  rw [cos_pi] at h1
  rw [cos_zero] at h2
  exact ⟨h1,h2⟩

lemma angle_cheb (f : ℝ → ℝ) (k : ℕ) :
    (∫ y in interval, f y * cheb k y) = angPair (symLift f) (sn k) := by
  rw [integral_cosine_subst]
  apply integral_congr_ae
  filter_upwards [angle_ae 0] with b hb
  have hc := cos_inside hb.1
  have hp := sin_pos_of_pos_of_lt_pi hb.1.1 hb.1.2
  rw [cheb_source k hc, sineSource, sineWave, arccos_cos hb.1.1.le hb.1.2.le, mul_assoc,
    div_mul_cancel₀ _ hp.ne', symLift, sn, freq, Nat.cast_succ]

lemma angle_gain {l : ℝ} (hd : IsFormDomain f) (h : ∀ x, f x = l * greenOp f x) (k : ℕ) :
    upFreq (angCoef sn (symLift f)) k = l * angCoef sn (sinProd (symLift f)) k := by
  have he : angPair (symLift f) (sn k) = l * angPair (sinProd (symLift f)) (sn k) / freq k := by
    rw [← angle_cheb]
    have he (t : ℝ) : f t * cheb k t = l * (greenOp f t * cheb k t) := by
      rw [h t, mul_assoc]
    simp_rw [he]
    rw [integral_const_mul, green_cheb_pair (formL1 hd).integrableOn, integral_cosine_subst,
      Nat.cast_succ, ← mul_div_assoc]
    congr 2
    apply integral_congr_ae
    filter_upwards [angle_ae 0] with b hb
    rw [sineWave, arccos_cos hb.1.1.le hb.1.2.le, Nat.cast_succ, sinProd, symLift, sn, freq]
    ring
  rw [upFreq, angCoef, he, angCoef]
  have := freq_pos k
  field_simp

lemma series_rep (hf : Continuous f)
    (hs : Summable (fun i => |angCoef sn (symLift f) i|)) :
    EqOn f (fun x => angSeries (angCoef sn (symLift f)) (arccos x)) interval := by
  let c := angCoef sn (symLift f)
  let F := fun x => angSeries c (arccos x)
  have hc : Continuous F := (angSeries_cont hs).comp continuous_arccos
  have hi (g : ℝ → ℝ) (hg : Continuous g) : IntegrableOn g interval :=
    hg.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hm (k : ℕ) : (∫ x in interval, (f x - F x) * cheb k x) = 0 := by
    simp_rw [sub_mul]
    rw [integral_sub (interval_mul (hi f hf) (cheb_continuous k))
      (interval_mul (hi F hc) (cheb_continuous k)), angle_cheb, angle_cheb, sub_eq_zero]
    have he : angPair (symLift F) (sn k) = angPair (angSeries c) (sn k) := by
      apply integral_congr_ae
      filter_upwards [angle_ae 0] with x hx
      unfold symLift F
      rw [arccos_cos hx.1.1.le hx.1.2.le]
    rw [he, angSeries_coef hs]
    exact (div_mul_cancel₀ _ (by positivity : π/2 ≠ 0)).symm
  have hz := cheb_dense (hi _ (hf.sub hc)) hm
  refine Measure.eqOn_of_ae_eq (μ := volume) ?_ hf.continuousOn hc.continuousOn ?_
  · exact hz.mono fun _ hh => sub_eq_zero.mp hh
  · rw [interval, isOpen_Ioo.interior_eq]
    exact subset_closure

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

lemma sn_deriv (i : ℕ) (t : ℝ) : HasDerivAt (sn i) (freq i * cs i t) t := by
  convert! ((hasDerivAt_id' t).const_mul (freq i)).sin using 1
  unfold cs
  ring

lemma cs_deriv (i : ℕ) (t : ℝ) : HasDerivAt (cs i) (-freq i * sn i t) t := by
  convert! ((hasDerivAt_id' t).const_mul (freq i)).cos using 1
  unfold sn
  ring

lemma parts_sn {f g : ℝ → ℝ} (hg : Continuous g) (hd : ∀ t, HasDerivAt f (g t) t)
    (h0 : f 0 = 0) (hπ : f π = 0) (i : ℕ) :
    upFreq (angCoef sn f) i = angCoef cs g i := by
  have hv : Continuous (fun t => -freq i * sn i t) := continuous_const.mul (sn_cont _)
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := π) (u' := g) (v' := fun t => -freq i * sn i t)
    (fun t _ => hd t) (fun t _ => cs_deriv i t)
    (hg.intervalIntegrable _ _) (hv.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_of_le pi_pos.le,
    hπ, h0] at he
  simp_rw [mul_left_comm (f _) (-freq i), integral_const_mul] at he
  unfold upFreq angCoef angPair
  rw [← mul_div_assoc]
  exact congrArg (· / (π/2)) (by linarith)

lemma parts_cs {f g : ℝ → ℝ} (hg : Continuous g) (hd : ∀ t, HasDerivAt f (g t) t) (i : ℕ) :
    upFreq (angCoef cs f) i = -angCoef sn g i := by
  have hv : Continuous (fun t => freq i * cs i t) := continuous_const.mul (cs_cont _)
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := π) (u' := g) (v' := fun t => freq i * cs i t)
    (fun t _ => hd t) (fun t _ => sn_deriv i t)
    (hg.intervalIntegrable _ _) (hv.intervalIntegrable _ _)
  have hp : sn i π = 0 := by simpa [sn, freq] using sin_nat_mul_pi (i+1)
  rw [intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_of_le pi_pos.le,
    hp, show sn i 0 = 0 by simp [sn]] at he
  simp_rw [mul_left_comm (f _) (freq i), integral_const_mul] at he
  unfold upFreq angCoef angPair
  rw [← mul_div_assoc, ← neg_div]
  exact congrArg (· / (π/2)) (by linarith)

def firstProd (f g : ℝ → ℝ) (t : ℝ) := g t * sin t + f t * cos t
def secondProd (f g h : ℝ → ℝ) (t : ℝ) :=
  -(h t * sin t) + 2 * (g t * cos t) - f t * sin t

lemma firstProd_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (firstProd f g) := by unfold firstProd; fun_prop

lemma secondProd_cont {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (secondProd f g h) := by unfold secondProd; fun_prop

lemma angSum_sn_deriv (c : ℕ → ℝ) (J : Finset ℕ) (t : ℝ) :
    HasDerivAt (angSum sn c J) (angSum cs (upFreq c) J t) t := by
  unfold angSum
  apply HasDerivAt.fun_sum
  intro i _
  convert! (sn_deriv i t).const_mul (c i) using 1
  unfold upFreq
  ring

lemma angSum_cs_deriv (c : ℕ → ℝ) (J : Finset ℕ) (t : ℝ) :
    HasDerivAt (angSum cs c J) (-angSum sn (upFreq c) J t) t := by
  unfold angSum
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  convert! (cs_deriv i t).const_mul (c i) using 1
  unfold upFreq
  ring

lemma prod_deriv (c : ℕ → ℝ) (J : Finset ℕ) (t : ℝ) :
    HasDerivAt (sinProd (angSum sn c J))
      (firstProd (angSum sn c J) (angSum cs (upFreq c) J) t) t :=
  (angSum_sn_deriv c J t).mul (hasDerivAt_sin t)

lemma prod_second (c : ℕ → ℝ) (J : Finset ℕ) (t : ℝ) :
    HasDerivAt (firstProd (angSum sn c J) (angSum cs (upFreq c) J))
      (secondProd (angSum sn c J) (angSum cs (upFreq c) J)
        (angSum sn (upFreq (upFreq c)) J) t) t := by
  convert! ((angSum_cs_deriv (upFreq c) J t).mul (hasDerivAt_sin t)).add
    ((angSum_sn_deriv c J t).mul (hasDerivAt_cos t)) using 1
  simp only [secondProd]
  ring

lemma prod_coeff (c : ℕ → ℝ) (J : Finset ℕ) (i : ℕ) :
    upFreq (angCoef sn (sinProd (angSum sn c J))) i =
      angCoef cs (firstProd (angSum sn c J) (angSum cs (upFreq c) J)) i := by
  apply parts_sn (firstProd_cont (angSum_cont sn_ortho _ _) (angSum_cont cs_ortho _ _))
    (prod_deriv c J)
  · simp [sinProd]
  · simp [sinProd]

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

lemma angNorm_bound {f g h F : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hF : Continuous F)
    (hb : ∀ t, F t ^ 2 ≤ 4 * (f t ^ 2 + 2 * g t ^ 2 + h t ^ 2)) :
    angNorm F ≤ 4 * (angNorm f + 2 * angNorm g + angNorm h) := by
  have hi (u : ℝ → ℝ) (hu : Continuous u) :
      IntegrableOn (fun x => u x * u x) (Ioc 0 π) := ang_int (hu.mul hu)
  have hj : IntegrableOn (fun x => f x*f x + 2*(g x*g x)) (Ioc 0 π) :=
    (hi _ hf).add ((hi _ hg).const_mul 2)
  unfold angNorm angPair
  rw [← integral_const_mul, ← integral_add (hi _ hf) ((hi _ hg).const_mul 2),
    ← integral_add hj (hi _ hh), ← integral_const_mul]
  apply integral_mono (hi _ hF) ((hj.add (hi _ hh)).const_mul 4)
  intro t
  simpa only [sq, Pi.add_apply] using hb t

lemma angNorm_first {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    angNorm (firstProd f g) ≤ 4 * (angNorm f + 2 * angNorm g + angNorm f) := by
  apply angNorm_bound hf hg hf (firstProd_cont hf hg)
  intro t
  have aux (u v : ℝ) : (u+v)^2 ≤ 2*(u^2+v^2) := by nlinarith [sq_nonneg (u-v)]
  refine (aux (g t * sin t) (f t * cos t)).trans ?_
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_one t) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_cos_le_one t) 2
  rw [sq_abs, one_pow] at h1 h2
  rw [mul_pow, mul_pow]
  nlinarith [mul_le_of_le_one_right (sq_nonneg (g t)) h1,
    mul_le_of_le_one_right (sq_nonneg (f t)) h2]

lemma angNorm_second {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    angNorm (secondProd f g h) ≤ 4 * (angNorm f + 2 * angNorm g + angNorm h) := by
  apply angNorm_bound hf hg hh (secondProd_cont hf hg hh)
  intro t
  have aux (u v w : ℝ) : (-w+2*v-u)^2 ≤ 4*(u^2+2*v^2+w^2) := by
    nlinarith [sq_nonneg (u-w), sq_nonneg (u+v), sq_nonneg (w+v)]
  refine (aux (f t * sin t) (g t * cos t) (h t * sin t)).trans ?_
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_one t) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_cos_le_one t) 2
  rw [sq_abs, one_pow] at h1 h2
  simp only [mul_pow]
  gcongr <;> apply mul_le_of_le_one_right (sq_nonneg _) <;> assumption

def angMass (c : ℕ → ℝ) := (∑' i, c i ^ 2) * (π/2)

variable {c : ℕ → ℝ}

lemma first_bound (h0 : Summable (fun i => c i ^ 2))
    (h1 : Summable (fun i => upFreq c i ^ 2)) (J K : Finset ℕ) :
    (∑ i ∈ K, upFreq (angCoef sn (sinProd (angSum sn c J))) i ^ 2) * (π/2) ≤
      4 * (angMass c + 2 * angMass (upFreq c) + angMass c) := by
  simp_rw [prod_coeff]
  have hf := angSum_cont sn_ortho c J
  have hg := angSum_cont cs_ortho (upFreq c) J
  refine ((ang_bessel cs_ortho (firstProd_cont hf hg) K).trans (angNorm_first hf hg)).trans ?_
  gcongr
  · exact angSum_bound sn_ortho h0 J
  · exact angSum_bound cs_ortho h1 J
  · exact angSum_bound sn_ortho h0 J

lemma second_bound (h0 : Summable (fun i => c i ^ 2))
    (h1 : Summable (fun i => upFreq c i ^ 2))
    (h2 : Summable (fun i => upFreq (upFreq c) i ^ 2)) (J K : Finset ℕ) :
    (∑ i ∈ K, upFreq (upFreq (angCoef sn (sinProd (angSum sn c J)))) i ^ 2) * (π/2) ≤
      4 * (angMass c + 2 * angMass (upFreq c) + angMass (upFreq (upFreq c))) := by
  have hf := angSum_cont sn_ortho c J
  have hg := angSum_cont cs_ortho (upFreq c) J
  have hh := angSum_cont sn_ortho (upFreq (upFreq c)) J
  have hc := secondProd_cont hf hg hh
  rw [show upFreq (angCoef sn (sinProd (angSum sn c J))) = _ from funext (prod_coeff c J)]
  simp_rw [parts_cs hc (prod_second c J), neg_sq]
  refine ((ang_bessel sn_ortho hc K).trans (angNorm_second hf hg hh)).trans ?_
  gcongr
  · exact angSum_bound sn_ortho h0 J
  · exact angSum_bound cs_ortho h1 J
  · exact angSum_bound sn_ortho h2 J

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {c : ℕ → ℝ} {f : ℝ → ℝ}

lemma angProd_limit (hs : Summable (fun i => |c i|)) (he : EqOn f
    (fun x => angSeries c (arccos x)) interval) (k : ℕ) :
    Tendsto (fun J => angCoef sn (sinProd (angSum sn c J)) k) atTop
      (𝓝 (angCoef sn (sinProd (symLift f)) k)) := by
  let T := ∑' i, |c i|
  unfold angCoef angPair
  apply Tendsto.div_const
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => T)
  · refine Eventually.of_forall fun J => Continuous.aestronglyMeasurable ?_
    exact ((angSum_cont sn_ortho c J).mul continuous_sin).mul (sn_cont _)
  · refine Eventually.of_forall fun J => ae_of_all _ fun t => ?_
    rw [sinProd, norm_mul, norm_mul]
    have hb : ‖angSum sn c J t‖ ≤ T := by
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => sn_bound (c i) i t).trans
        (hs.sum_le_tsum J fun i _ => abs_nonneg _))
    have hh (b : ℝ) : ‖sin b‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact abs_sin_le_one _
    exact (mul_le_of_le_one_right (by positivity) (hh _)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hh _)).trans hb)
  · exact integrable_const (μ := volume.restrict (Ioc 0 π)) T
  · filter_upwards [angle_ae 0] with t ht
    unfold sinProd symLift
    rw [he (cos_inside ht.1)]
    dsimp only
    rw [arccos_cos ht.1.1.le ht.1.2.le]
    have ht' : Tendsto (fun J : Finset ℕ => angSum sn c J t) atTop (𝓝 (angSeries c t)) :=
      angSeries_sum hs t
    exact (ht'.mul_const _).mul_const _

lemma angTransfer {b : ℕ → ℝ} {B : ℝ} {P : Finset ℕ → ℕ → ℝ}
    (hp : ∀ i, Tendsto (fun J => P J i) atTop (𝓝 (b i)))
    (hb : ∀ J K : Finset ℕ, (∑ i ∈ K, P J i ^ 2) * (π/2) ≤ B) :
    Summable fun i => b i ^ 2 := by
  refine summable_of_sum_le (c := B / (π/2)) (fun i => sq_nonneg _) (fun K => ?_)
  rw [le_div_iff₀ (by positivity : 0 < π/2)]
  have ht := tendsto_finsetSum K (fun i _ => (hp i).pow 2)
  exact le_of_tendsto (ht.mul_const (π/2)) (Eventually.of_forall fun J => hb J K)

lemma angGainSq {l : ℝ}
    {P : ℕ → ℝ} (hp : Summable (fun i => P i ^ 2)) {b : ℕ → ℝ}
    (he : ∀ i, b i = l * P i) : Summable (fun i => b i ^ 2) := by
  simp_rw [he, mul_pow]
  exact hp.mul_left (l^2)

def angleSeq (f : ℝ → ℝ) := angCoef sn (symLift f)

lemma angGain1 {l : ℝ} (hf : Continuous f) (hd : IsFormDomain f) (h : ∀ x, f x = l * greenOp f x) :
    Summable (fun i => upFreq (angleSeq f) i ^ 2) := by
  have hc : Continuous (sinProd (symLift f)) := (hf.comp continuous_cos).mul continuous_sin
  exact angGainSq (l := l) (ang_summable sn_ortho hc) (angle_gain hd h)

lemma angGain2 {l : ℝ} (hf : Continuous f) (hd : IsFormDomain f) (h : ∀ x, f x = l * greenOp f x) :
    Summable (fun i => upFreq (upFreq (angleSeq f)) i ^ 2) := by
  have h0 := ang_summable sn_ortho (show Continuous (symLift f) from hf.comp continuous_cos)
  have h1 := angGain1 hf hd h
  have hs := up_summable h1
  have ht := angProd_limit hs (series_rep hf hs)
  have hv := angTransfer (fun i => (ht i).const_mul (freq i)) (first_bound h0 h1)
  apply angGainSq (l := l) hv
  intro i
  change freq i * upFreq (angCoef sn (symLift f)) i = _
  rw [angle_gain hd h]
  ring

lemma angGain3 {l : ℝ} (hf : Continuous f) (hd : IsFormDomain f) (h : ∀ x, f x = l * greenOp f x) :
    Summable (fun i => upFreq (upFreq (upFreq (angleSeq f))) i ^ 2) := by
  have h0 := ang_summable sn_ortho (show Continuous (symLift f) from hf.comp continuous_cos)
  have h1 := angGain1 hf hd h
  have h2 := angGain2 hf hd h
  have hs := up_summable h1
  have ht := angProd_limit hs (series_rep hf hs)
  have hv := angTransfer (fun i => ((ht i).const_mul (freq i)).const_mul (freq i))
    (second_bound h0 h1 h2)
  apply angGainSq (l := l) hv
  intro i
  change freq i * (freq i * upFreq (angCoef sn (symLift f)) i) = _
  rw [angle_gain hd h]
  ring

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def cosSeries (c : ℕ → ℝ) (t : ℝ) := ∑' i, c i * cs i t

lemma cs_bound (a : ℝ) (i : ℕ) (t : ℝ) : ‖a * cs i t‖ ≤ |a| := by
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

variable {c : ℕ → ℝ}

lemma series_first (hs : Summable (fun i => |c i|)) (ht : Summable (fun i => |upFreq c i|))
    (x : ℝ) : HasDerivAt (angSeries c) (cosSeries (upFreq c) x) x := by
  have hd (i : ℕ) (t : ℝ) : HasDerivAt (fun y => c i * sn i y) (upFreq c i * cs i t) t := by
    convert! (sn_deriv i t).const_mul (c i) using 1
    unfold upFreq
    ring
  exact hasDerivAt_tsum ht hd (fun i t => cs_bound _ i t) (angSeries_sum hs 0).summable x

lemma series_second (hs : Summable (fun i => |c i|)) (ht : Summable (fun i => |upFreq c i|))
    (x : ℝ) : HasDerivAt (cosSeries c) (-angSeries (upFreq c) x) x := by
  have hd (i : ℕ) (t : ℝ) : HasDerivAt (fun y => c i * cs i y) (-(upFreq c i * sn i t)) t := by
    convert! (cs_deriv i t).const_mul (c i) using 1
    unfold upFreq
    ring
  have hi : Summable (fun i => c i * cs i 0) := hs.of_norm_bounded fun i => cs_bound _ i _
  unfold angSeries
  rw [← tsum_neg]
  exact hasDerivAt_tsum ht hd (fun i t => by rw [norm_neg]; exact sn_bound _ i t) hi x

theorem series_smooth (h0 : Summable (fun i => |c i|))
    (h1 : Summable (fun i => |upFreq c i|)) (h2 : Summable (fun i => |upFreq (upFreq c) i|)) :
    ContDiff ℝ 2 (angSeries c) := by
  have hd := series_first h0 h1
  have he := series_second h1 h2
  rw [show (2 : WithTop ENat) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
  rw [show deriv (angSeries c) = cosSeries (upFreq c) from funext fun x => (hd x).deriv,
    contDiff_one_iff_deriv]
  refine ⟨fun x => (he x).differentiableAt, ?_⟩
  rw [show deriv (cosSeries (upFreq c)) = fun x => -angSeries (upFreq (upFreq c)) x from
    funext fun x => (he x).deriv]
  exact (angSeries_cont h2).neg

theorem green_interior : GreenInterior := by
  intro f l _ hf hd h
  have h0 := up_summable (angGain1 hf hd h)
  have h1 := up_summable (angGain2 hf hd h)
  have h2 := up_summable (angGain3 hf hd h)
  have hs := series_smooth h0 h1 h2
  refine ContDiffOn.congr ?_ (series_rep hf h0)
  intro x hx
  exact (hs.contDiffAt.comp x (contDiffAt_arccos hx.1.ne' hx.2.ne)).contDiffWithinAt

theorem of_residual (hd : ResidualBound) : type_of% @OMA.S_mo_433746.main :=
  of_three_estimates green_interior strip_tests hd

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def lapMom (n : ℕ) (s : ℝ) := ∫ t in Ioi 0, t^n * (boundaryDensity t * exp (-s*t))

lemma lap_zero : lapMom 0 = correction := by
  ext s
  simp [lapMom, correction]

lemma lap_deriv (n : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (lapMom n) (-lapMom (n+1) s) s := by
  let F := fun (x t : ℝ) => t^n * (boundaryDensity t * exp (-x*t))
  let G := fun (x t : ℝ) => -(t^(n+1) * (boundaryDensity t * exp (-x*t)))
  have h : 0 < s/2 := by positivity
  have hi : IntegrableOn (F s) (Ioi 0) := (correction_moment hs n).1
  have hm := density_measurable
  have hb := (correction_moment h (n+1)).1
  have hv : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ x ∈ Ioi (s/2),
      ‖G x t‖ ≤ t^(n+1) * (boundaryDensity t * exp (-(s/2)*t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro x hx
    have ht' : 0 < t := ht
    have hp := (density_bound ht').1
    have hx' : s/2 < x := hx
    unfold G
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
    gcongr
  have hd : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ x ∈ Ioi (s/2),
      HasDerivAt (fun u => F u t) (G x t) x := by
    refine ae_of_all _ fun t x _ => ?_
    convert! (((((hasDerivAt_id' x).neg).mul_const t).exp).const_mul
      (boundaryDensity t)).const_mul (t^n) using 1
    simp only [G, Pi.neg_apply]
    ring
  have he := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioi_mem_nhds (by linarith : s/2 < s)) (F := F) (F' := G)
    (Eventually.of_forall fun x => by unfold F; fun_prop) hi (by unfold G; fun_prop) hv hb hd).2
  unfold G at he
  rw [integral_neg] at he
  exact he

lemma lap_smooth (n k : ℕ) : ContDiffOn ℝ k (lapMom n) (Ioi 0) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (lap_deriv _ hx).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (lap_deriv n hx).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · simp
    · exact (ih (n+1)).neg.congr fun x hx => (lap_deriv n hx).deriv

lemma correction_smooth : ContDiffOn ℝ 2 correction (Ioi 0) := by
  simpa [lap_zero] using lap_smooth 0 2

lemma halfWave_smooth : ContDiffOn ℝ 2 halfWave (Ioi 0) := by
  apply ContDiffOn.congr ((show ContDiff ℝ 2 (fun x => sin (x+π/8)) by fun_prop).contDiffOn.sub
    correction_smooth)
  intro x hx
  rw [halfWave, if_pos (show 0 < x from hx)]

lemma blend_smooth : ContDiff ℝ 2 blend := by
  have hh : ContDiff ℝ 2 smoothTransition := smoothTransition.contDiff
  unfold blend
  fun_prop

lemma trial_smooth (j : ℕ) : ContDiffOn ℝ 2 (trial j) interval := by
  have hl : ContDiffOn ℝ 2 (fun x => halfWave (center j*(1+x))) interval :=
    halfWave_smooth.comp (by fun_prop) (fun _ hx =>
      mul_pos (center_pos j) (by linarith [hx.1]))
  have hr : ContDiffOn ℝ 2 (fun x => halfWave (center j*(1-x))) interval :=
    halfWave_smooth.comp (by fun_prop) (fun _ hx =>
      mul_pos (center_pos j) (by linarith [hx.2]))
  exact (blend_smooth.contDiffOn.mul hl).add ((contDiffOn_const.mul
    (blend_smooth.comp (contDiff_id.neg)).contDiffOn).mul hr)

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

lemma phase_lower {t : ℝ} (ht : 0 < t) : log t * (1/2) ≤ phaseIntegral t := by
  have hm : 0 ≤ min t t⁻¹ := le_min ht.le (by positivity)
  have hle : min t t⁻¹ ≤ 1 := by
    rcases le_total t 1 with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (inv_le_one_of_one_le₀ h)
  have hp : 0 ≤ logPrimitive (min t t⁻¹) :=
    intervalIntegral.integral_nonneg hm fun u hu =>
      mul_nonneg (neg_nonneg.mpr (log_nonpos hu.1 (hu.2.trans hle))) (by positivity)
  apply le_add_of_le_of_nonneg _ (div_nonneg hp pi_pos.le)
  have h := Real.log_le_log (show 0 < t^2 by positivity) (show t^2 ≤ 1+t^2 by linarith)
  rw [log_pow] at h
  push_cast at h
  linarith

lemma density_root {t : ℝ} (ht : 0 < t) : t * boundaryDensity t ≤ t^(-(1/2 : ℝ)) := by
  have he : exp (-phaseIntegral t) ≤ t^(-(1/2 : ℝ)) := by
    rw [rpow_def_of_pos ht, exp_le_exp, mul_neg]
    exact neg_le_neg (phase_lower ht)
  have hπ := one_le_mul_of_one_le_of_one_le (by norm_num : 1 ≤ √(2:ℝ))
    (by linarith [pi_gt_three] : 1 ≤ π)
  unfold boundaryDensity
  rw [← mul_div_assoc, ← mul_assoc, ← mul_div_assoc, ← sq]
  apply le_trans (div_le_self (by positivity) hπ)
  exact (mul_le_of_le_one_left (exp_pos _).le (by
    rw [div_le_one (by positivity)]; linarith)).trans he

lemma density_tail {t : ℝ} (ht : 0 < t) : boundaryDensity t ≤ t^(-3/2 : ℝ) := by
  apply le_of_mul_le_mul_left _ ht
  rw [show (-3/2:ℝ) = -(1/2:ℝ) - 1 by norm_num, rpow_sub_one ht.ne', mul_div_cancel₀ _ ht.ne']
  exact density_root ht

lemma density_integrable : IntegrableOn boundaryDensity (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1)]
  apply IntegrableOn.union
  · apply (integrable_const (μ := volume.restrict (Ioc (0:ℝ) 1)) (1:ℝ)).mono'
      density_measurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (density_bound ht.1).1]
    exact (density_bound ht.1).2
  · apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) zero_lt_one).mono'
      density_measurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_of_pos (density_bound hp).1]
    exact density_tail hp

lemma correction_cont : ContinuousOn correction (Ici 0) := by
  intro x _
  unfold ContinuousWithinAt correction
  apply tendsto_integral_filter_of_dominated_convergence boundaryDensity
  · exact Eventually.of_forall fun _ => (density_measurable.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp := (density_bound ht).1
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right hp.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (le_of_lt ht)))
  · exact density_integrable
  · exact ae_of_all _ fun t =>
      (by fun_prop : Continuous fun s => boundaryDensity t * exp (-s*t)).continuousWithinAt

lemma lap_root {s : ℝ} (hs : 0 < s) : |lapMom 1 s| ≤ √(1/s) * Gamma (1/2) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ) < 1/2 by norm_num) hs
  rw [show (1/2:ℝ)-1 = -(1/2:ℝ) by norm_num, ← sqrt_eq_rpow] at h
  have hi : IntegrableOn (fun t => t^(-(1/2:ℝ)) * exp (-(s*t))) (Ioi 0) :=
    .of_integral_ne_zero (by rw [h]; positivity)
  rw [← h, lapMom]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (correction_moment hs 1).1.abs hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp := (density_bound ht).1
  have ht' : 0 < t := ht
  rw [abs_of_pos (by positivity), pow_one, ← mul_assoc, neg_mul]
  exact mul_le_mul_of_nonneg_right (density_root ht) (exp_pos _).le

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def TraceMatch : Prop := correction 0 = sin (π/8)

lemma half_cont (ht : TraceMatch) : Continuous halfWave := by
  have hc : Continuous (fun t => correction (max t 0)) :=
    correction_cont.comp_continuous (by fun_prop) (fun t => le_max_right t 0)
  have hh : Continuous (fun t : ℝ =>
      if t ≤ 0 then 0 else sin (t+π/8) - correction (max t 0)) := by
    apply Continuous.if_le continuous_const ((by fun_prop : Continuous fun t => sin (t+π/8)).sub hc)
      continuous_id continuous_const
    intro t he
    change t = 0 at he
    unfold TraceMatch at ht
    simp [he, ht]
  refine hh.congr (fun t => ?_)
  by_cases h : 0 < t
  · simp [halfWave, h, h.not_ge, max_eq_left h.le]
  · simp [halfWave, h, not_lt.mp h]

lemma trial_cont (ht : TraceMatch) (j : ℕ) : Continuous (trial j) := by
  have hc := half_cont ht
  have hb := blend_smooth.continuous
  unfold trial
  fun_prop

lemma correction_bound {t : ℝ} (ht : 0 ≤ t) : |correction t| ≤ correction 0 := by
  have hb : ∀ᵐ u ∂volume.restrict (Ioi 0), ‖boundaryDensity u * exp (-t*u)‖ ≤ boundaryDensity u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hp := (density_bound hu).1
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right hp.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (le_of_lt hu)))
  have hm := density_measurable
  unfold correction
  simp only [neg_zero, zero_mul, exp_zero, mul_one]
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le density_integrable hb

lemma correction_root_aux {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    |correction (b^2) - correction (a^2)| ≤ (2*Gamma (1/2)) * |b-a| := by
  let F := fun x : ℝ => correction (x^2)
  let G := fun x : ℝ => -lapMom 1 (x^2) * (2*x)
  have hc : Continuous F := correction_cont.comp_continuous (by fun_prop) (fun x => sq_nonneg x)
  have hd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt F (G x) x := by
    have he := lap_deriv 0 (sq_pos_of_pos (ha.trans_lt hx.1))
    rw [lap_zero] at he
    have hu : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
      simpa using! (hasDerivAt_id' x).pow 2
    exact HasDerivAt.comp (h := fun y : ℝ => y^2) x he hu
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope F G hab hc.continuousOn hd
  have hp := ha.trans_lt hx.1
  have hh : |G x| ≤ 2 * Gamma (1/2) := by
    unfold G
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2*x)]
    refine (mul_le_mul_of_nonneg_right (lap_root (sq_pos_of_pos hp))
      (by positivity : 0 ≤ 2*x)).trans ?_
    rw [sqrt_div zero_le_one, sqrt_one, sqrt_sq hp.le]
    exact le_of_eq (by field_simp)
  rw [he, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hab.ne'))] at hh
  exact hh

lemma correction_root {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |correction s - correction t| ≤ (2*Gamma (1/2)) * |√s-√t| := by
  rcases lt_trichotomy (√s) (√t) with h | h | h
  · have hh := correction_root_aux (sqrt_nonneg _) h
    rwa [sq_sqrt ht, sq_sqrt hs, abs_sub_comm (correction t), abs_sub_comm (√t)] at hh
  · have he : s = t := by rw [← sq_sqrt hs, h, sq_sqrt ht]
    simp [he]
  · have hh := correction_root_aux (sqrt_nonneg _) h
    rwa [sq_sqrt hs, sq_sqrt ht] at hh

end HalfInterval
end

open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

lemma half_nonneg_arg (ht : TraceMatch) {s : ℝ} (hs : 0 ≤ s) :
    halfWave s = sin (s+π/8) - correction s := by
  rcases hs.eq_or_lt with he | he
  · unfold TraceMatch at ht
    simp [← he, halfWave, ht]
  · rw [halfWave, if_pos he]

lemma half_bound (ht : TraceMatch) {s : ℝ} (hs : 0 ≤ s) : |halfWave s| ≤ 2 := by
  rw [half_nonneg_arg ht hs]
  apply (abs_sub _ _).trans
  have hi := correction_bound hs
  unfold TraceMatch at ht
  rw [ht] at hi
  linarith [sin_le_one (π/8), abs_sin_le_one (s+π/8)]

lemma half_move (ht : TraceMatch) {s t : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ t) :
    |halfWave s - halfWave t| ≤ |s-t| + 2*Gamma (1/2)*|√s-√t| := by
  rw [half_nonneg_arg ht hs, half_nonneg_arg ht hu, sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  apply add_le_add _ (correction_root hs hu)
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, add_sub_add_right_eq_sub] using
    Real.lipschitzWith_sin.dist_le_mul (s+π/8) (t+π/8)

def gapDist (x y : ℝ) := |x-y| / √(1-|x|)

lemma gap_nonneg (x y : ℝ) : 0 ≤ gapDist x y := by unfold gapDist; positivity

lemma gap_dom {x : ℝ} (hx : x ∈ interval) (y : ℝ) : |x-y| ≤ gapDist x y := by
  have hp := sub_pos.mpr (interval_abs hx)
  rw [gapDist, le_div_iff₀ (by positivity)]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [sqrt_le_iff]
  exact ⟨zero_le_one, by linarith [abs_nonneg x]⟩

lemma gap_root {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ Icc (-1:ℝ) 1) :
    |√(1+x)-√(1+y)| ≤ gapDist x y := by
  have hp := sub_pos.mpr (interval_abs hx)
  have hx' : 0 ≤ 1+x := by linarith [hx.1]
  have hy' : 0 ≤ 1+y := by linarith [hy.1]
  rw [gapDist, le_div_iff₀ (by positivity)]
  have he : √(1-|x|) ≤ √(1+x) + √(1+y) :=
    le_add_of_le_of_nonneg (sqrt_le_sqrt (by linarith [neg_le_abs x])) (sqrt_nonneg _)
  apply (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans
  rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg (1+x)) (sqrt_nonneg (1+y))),
    ← abs_mul, mul_comm, ← sq_sub_sq, sq_sqrt hx', sq_sqrt hy', add_sub_add_left_eq_sub]

lemma wing_move (ht : TraceMatch) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ interval, ∀ y ∈ Icc (-1:ℝ) 1,
      |blend x * halfWave (a*(1+x)) - blend y * halfWave (a*(1+y))| ≤ C * gapDist x y := by
  have hb : ContDiff ℝ 1 blend := blend_smooth.of_le (by norm_num)
  obtain ⟨L,hL⟩ := hb.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-1) 1) isCompact_Icc
  refine ⟨a + 2*Gamma (1/2)*√a + L*2, by positivity, ?_⟩
  intro x hx y hy
  have hp := mul_nonneg ha.le (by linarith [hx.1] : 0 ≤ 1+x)
  have hq := mul_nonneg ha.le (by linarith [hy.1] : 0 ≤ 1+y)
  have hm := half_move ht hp hq
  rw [← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_of_pos ha, sqrt_mul ha.le,
    sqrt_mul ha.le, ← mul_sub, abs_mul, abs_of_nonneg (sqrt_nonneg _)] at hm
  have hl : |blend x - blend y| ≤ L * gapDist x y := by
    have he := hL.dist_le_mul x (Ioo_subset_Icc_self hx) y hy
    rw [Real.dist_eq, Real.dist_eq] at he
    exact he.trans (mul_le_mul_of_nonneg_left (gap_dom hx y) (by positivity))
  rw [show blend x * halfWave (a*(1+x)) - blend y * halfWave (a*(1+y)) =
    blend x * (halfWave (a*(1+x))-halfWave (a*(1+y))) +
      (blend x-blend y) * halfWave (a*(1+y)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (blend_bounds x).1]
  refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (blend_bounds x).2).trans hm)
    (mul_le_mul hl (half_bound ht hq) (abs_nonneg _) (mul_nonneg (by positivity) (gap_nonneg x y)))).trans ?_
  rw [add_mul, add_mul, mul_assoc (2*Gamma (1/2)), mul_right_comm (L:ℝ)]
  gcongr
  · exact gap_dom hx y
  · exact gap_root hx hy

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

lemma trial_move (ht : TraceMatch) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ interval, ∀ y ∈ Icc (-1:ℝ) 1,
      |trial j x - trial j y| ≤ C * gapDist x y := by
  obtain ⟨C,hc,hb⟩ := wing_move ht _ (center_pos j)
  refine ⟨C+C, by positivity, ?_⟩
  intro x hx y hy
  have hv := hb (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  rw [show gapDist (-x) (-y) = gapDist x y by
    rw [gapDist, gapDist, abs_neg, neg_sub_neg, abs_sub_comm], ← sub_eq_add_neg,
    ← sub_eq_add_neg] at hv
  have he : |signAt j| = 1 := by rcases sq_eq_one_iff.mp (sign_sq j) with h|h <;> simp [h]
  unfold trial
  rw [add_sub_add_comm, mul_assoc (signAt j), mul_assoc (signAt j), ← mul_sub, add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, he, one_mul]
  exact add_le_add (hb x hx y hy) hv

variable {f : ℝ → ℝ} {C : ℝ}

def GapBound (f : ℝ → ℝ) (C : ℝ) :=
  ∀ x ∈ interval, ∀ y ∈ Icc (-1:ℝ) 1, |f x - f y| ≤ C * gapDist x y

lemma gap_weight (hc : 0 ≤ C) (hb : GapBound f C) {x y : ℝ} (hx : x ∈ interval)
    (hy : y ∈ interval) : |f x-f y| ≤ C * |x-y| * edgeWeight x := by
  have hp := interval_abs hx
  have he := weight_edge (by linarith : |x| ≤ 2) hp.ne
  rw [abs_of_nonneg (sub_nonneg.mpr hp.le)] at he
  refine (hb x hx y (Ioo_subset_Icc_self hy)).trans ?_
  rw [gapDist, ← mul_div_assoc, div_le_iff₀ (sqrt_pos.mpr (sub_pos.mpr hp)),
    mul_assoc, mul_assoc, mul_comm (edgeWeight x)]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (abs_nonneg _) he) hc

lemma gap_endpoint (hc : 0 ≤ C) (hb : GapBound f C) (hz : ∀ y ∉ interval, f y = 0)
    {x : ℝ} (hx : x ∈ interval) : |f x| ≤ C * cap x := by
  have hi := interval_abs hx
  obtain ⟨y,hy,hn,he⟩ : ∃ y ∈ Icc (-1:ℝ) 1, y ∉ interval ∧ |x-y| = 1-|x| := by
    rcases le_total x 0 with h|h
    · refine ⟨-1, by norm_num, by simp [interval], ?_⟩
      rw [abs_of_nonpos h, abs_of_nonneg (by linarith [hx.1] : 0 ≤ x- -1)]
      ring
    · refine ⟨1, by norm_num, by simp [interval], ?_⟩
      rw [abs_of_nonneg h, abs_of_nonpos (by linarith [hx.2] : x-1 ≤ 0)]
      ring
  have hh := hb x hx y hy
  rw [hz y hn, sub_zero, gapDist, he] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ hc
  have hp := sub_pos.mpr hi
  have he' : (1-|x|) / √(1-|x|) = √(1-|x|) := by
    rw [div_eq_iff (by positivity), ← sq, sq_sqrt hp.le]
  rw [he', cap]
  apply sqrt_le_sqrt
  nlinarith [sq_abs x, abs_nonneg x]

lemma gap_slope (hc : 0 ≤ C) (hb : GapBound f C) (hz : ∀ y ∉ interval, f y = 0)
    {x y : ℝ} (hx : x ∈ interval) (hy : |y| ≠ 1) :
    (f x-f y)^2 ≤ (4*C^2) * ((x-y)^2 * (edgeWeight x * edgeWeight y)) := by
  by_cases hi : y ∈ interval
  · have h1 := gap_weight hc hb hx hi
    have h2 := gap_weight hc hb hi hx
    rw [abs_sub_comm (f y), abs_sub_comm y] at h2
    have hh := mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    rw [← sq, sq_abs, mul_mul_mul_comm, ← sq, mul_pow, sq_abs] at hh
    apply hh.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C])
      (mul_nonneg (sq_nonneg _) (mul_nonneg (weight_nonneg _) (weight_nonneg _)))
  have hl : 1 < |y| := lt_of_le_of_ne (le_of_not_gt fun h => hi (abs_lt.mp h)) hy.symm
  have he := pow_le_pow_left₀ (abs_nonneg _) (gap_endpoint hc hb hz hx) 2
  rw [sq_abs, mul_pow] at he
  rw [hz y hi, sub_zero]
  refine he.trans ((mul_le_mul_of_nonneg_left (cap_exterior hx hl) (sq_nonneg C)).trans ?_)
  exact le_of_eq (by ring)

theorem gap_domain (hf : Continuous f) (hc : 0 ≤ C) (hb : GapBound f C)
    (hz : ∀ y ∉ interval, f y = 0) : IsFormDomain f := by
  have hs : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (show Function.support f ⊆ Icc (-1) 1 from fun x hx =>
      Ioo_subset_Icc_self (by_contra fun hn => hx (hz _ hn)))
  refine ⟨hf.memLp_of_hasCompactSupport hs, ae_of_all _ hz, ?_⟩
  apply ((weight_integrable.mul_prod weight_integrable).const_mul (4*C^2)).mono'
  · exact (by fun_prop : Measurable fun z : ℝ × ℝ => (f z.1-f z.2)^2 /
      (z.1-z.2)^2).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_off_edges,
    Measure.quasiMeasurePreserving_snd.ae ae_off_edges] with z h1 h2
  change ‖(f z.1 - f z.2)^2 / (z.1-z.2)^2‖ ≤ 4*C^2 * (edgeWeight z.1 * edgeWeight z.2)
  have hn : 0 ≤ 4*C^2 * (edgeWeight z.1 * edgeWeight z.2) :=
    mul_nonneg (by positivity) (mul_nonneg (weight_nonneg _) (weight_nonneg _))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases he : z.1 - z.2 = 0
  · rw [he, zero_pow (by decide : 2 ≠ 0), div_zero]
    exact hn
  rw [div_le_iff₀ (sq_pos_of_ne_zero he), mul_assoc, mul_comm _ ((z.1-z.2)^2)]
  by_cases hx : z.1 ∈ interval
  · exact gap_slope hc hb hz hx h2
  by_cases hy : z.2 ∈ interval
  · rw [sub_sq_comm (f _), sub_sq_comm z.1, mul_comm (edgeWeight z.1)]
    exact gap_slope hc hb hz hy h1
  rw [hz _ hx, hz _ hy, sub_zero, zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _)
    (mul_nonneg (weight_nonneg _) (weight_nonneg _)))

theorem trial_domain (ht : TraceMatch) (j : ℕ) : IsFormDomain (trial j) := by
  obtain ⟨C,hc,hb⟩ := trial_move ht j
  exact gap_domain (trial_cont ht j) hc hb (trial_out j)

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

variable {f h g : ℝ → ℝ}

lemma bounded_zoom (hf : Measurable f) (hc : ContinuousOn f interval)
    {M : ℝ} (hm : ∀ x ∈ interval, |f x| ≤ M) (gd : IsFormDomain g) :
    Tendsto (fun r => ∫ x, zoom r f x * g x) (𝓝[<] 1) (𝓝 (∫ x, f x * g x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => M * |g x|)
  · exact Eventually.of_forall fun r =>
      (show Measurable (zoom r f) by unfold zoom; fun_prop).aestronglyMeasurable.mul
        gd.1.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds zero_lt_one)] with r hr hr'
    filter_upwards [gd.2.1] with x hx
    by_cases he : x ∈ interval
    · have hi : r * x ∈ interval := by
        have h1 : r < 1 := hr
        have h2 : 0 < r := hr'
        constructor <;> nlinarith [he.1, he.2]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hm _ hi) (abs_nonneg _)
    · simp [hx he]
  · exact (formL1 gd).abs.const_mul _
  · filter_upwards [gd.2.1] with x hx
    by_cases he : x ∈ interval
    · have ht : Tendsto (fun r : ℝ => r*x) (𝓝[<] 1) (𝓝 x) := by
        simpa using! (continuous_id.mul continuous_const : Continuous (fun r : ℝ => r*x)).continuousWithinAt
          (x := 1) (s := Iio 1) |>.tendsto
      exact (((hc x he).continuousAt (isOpen_Ioo.mem_nhds he)).tendsto.comp ht).mul_const _
    · simp [hx he]

lemma bounded_forcing (hc : Continuous h) (hs : ContDiffOn ℝ 2 h interval)
    (hd : IsFormDomain h) (hf : Measurable f) (hi : ContinuousOn f interval)
    {M : ℝ} (hm : ∀ x ∈ interval, |f x| ≤ M)
    (hp : EqOn (principal h) f interval)
    (gd : IsFormDomain g) : energy h g = ∫ x in interval, f x * g x := by
  simp_rw [mul_comm (f _) (g _), wholePair f gd, mul_comm (g _) (f _)]
  have lhs := (energy_zoom hc hd gd).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have rhs := (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Iio 1))).mul
    (bounded_zoom hf hi hm gd)
  rw [one_mul] at rhs
  apply tendsto_nhds_unique lhs
  apply rhs.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds zero_lt_one)] with r hr1 hr
  have ki : Icc (-r) r ⊆ interval := fun _ hx =>
    ⟨lt_of_lt_of_le (neg_lt_neg hr1) hx.1, lt_of_le_of_lt hx.2 hr1⟩
  apply Eq.symm
  apply forced_scale hr
  have gz := shrink_zero gd hr
  rw [test_identity hc hs hd (shrink_domain gd hr hr1) isCompact_Icc ki gz]
  apply integral_congr_ae
  filter_upwards [gz] with x hx
  by_cases hx' : x ∈ Icc (-r) r
  · rw [hp (ki hx')]
  · simp [hx hx']

lemma bounded_error {M l : ℝ} (hc : Continuous h) (hs : ContDiffOn ℝ 2 h interval)
    (hd : IsFormDomain h) (hm : ∀ x ∈ interval, |principal h x - l * h x| ≤ M) :
    ∃ r : ℝ → ℝ, MemLp r 2 volume ∧ (∫ t, r t ^ 2) ≤ 2*M^2 ∧
    ∀ g : ℝ → ℝ, IsFormDomain g →
      energy h g - l * (∫ t in interval, h t * g t) = ∫ t in interval, r t * g t := by
  let r := interval.indicator (fun x => principal h x - l * h x)
  have hi := (pv_cont hc hs hd).sub ((continuous_const (y := l)).mul hc).continuousOn
  have hr : Measurable r := by
    classical
    exact hi.measurable_piecewise continuousOn_const measurableSet_Ioo
  have he : EqOn r (fun x => principal h x - l*h x) interval := fun x hx => indicator_of_mem hx _
  let P := interval.indicator (fun _ => M^2)
  have hP : Integrable P := (integrableOn_const (by simp [interval, Real.volume_Ioo] :
    volume interval ≠ ⊤)).integrable_indicator measurableSet_Ioo
  have hb (x : ℝ) : ‖r x ^ 2‖ ≤ P x := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ interval
    · rw [he hx, show P x = M^2 from indicator_of_mem hx _]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hm x hx) 2
    · simp [P,r,hx]
  have hr' := hP.mono' (show AEStronglyMeasurable (fun t => r t ^ 2) volume by fun_prop)
    (ae_of_all _ hb)
  refine ⟨r, (memLp_two_iff_integrable_sq hr.aestronglyMeasurable).mpr hr', ?_, ?_⟩
  · apply (integral_mono hr' hP (fun x => (Real.le_norm_self _).trans (hb x))).trans
    unfold P
    rw [integral_indicator (show MeasurableSet interval from measurableSet_Ioo), setIntegral_const]
    norm_num [Measure.real, interval, Real.volume_Ioo, smul_eq_mul]
  · intro g gd
    obtain ⟨C,_,hC⟩ := formBound hc hd
    have hb' (x : ℝ) (hx : x ∈ interval) : |r x + l*h x| ≤ M + |l| * C := by
      rw [he hx]
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      exact add_le_add (hm x hx) (mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _))
    have he' : EqOn (principal h) (fun x => r x + l*h x) interval :=
      fun x hx => by simp only [he hx, sub_add_cancel]
    rw [bounded_forcing hc hs hd (hr.add (measurable_const.mul hc.measurable))
      ((pv_cont hc hs hd).congr he'.symm) hb' he' gd]
    simp only [Pi.add_apply, Pi.mul_apply, add_mul, mul_assoc l]
    have h1 : IntegrableOn (fun t => r t * g t) interval :=
      (((memLp_two_iff_integrable_sq hr.aestronglyMeasurable).mpr hr').integrable_mul gd.1).integrableOn
    have h2 : IntegrableOn (fun t => h t * g t) interval := (hd.1.integrable_mul gd.1).integrableOn
    rw [integral_add h1 (h2.const_mul l), integral_const_mul, add_sub_cancel_right]

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def HalfEquation : Prop := ∀ x : ℝ, 0 < x →
  Tendsto (truncatedOperator halfWave x) (𝓝[>] 0) (𝓝 (halfWave x))

def wing (j : ℕ) (x : ℝ) := halfWave (center j * (1+x))
def loss (j : ℕ) (x : ℝ) := carrierWave j x - wing j x
def commTerm (j : ℕ) (x e y : ℝ) :=
  (blend y - blend x) * loss j y * cut e (y-x)
def commError (j : ℕ) (x e : ℝ) := ∫ y, commTerm j x e y

lemma cut_scale {a : ℝ} (ha : 0 < a) (t e : ℝ) :
    cut (a*e) (a*t) = cut e t / a^2 := by
  simp only [cut, abs_mul, abs_of_pos ha, mul_lt_mul_iff_right₀ ha]
  split
  · rw [mul_pow, mul_inv_rev, div_eq_mul_inv]
  · rw [zero_div]

lemma wing_scale (j : ℕ) (x e : ℝ) :
    truncatedOperator (wing j) x e =
      center j * truncatedOperator halfWave (center j * (1+x)) (center j * e) := by
  let a := center j
  let F := chopped halfWave (a*e) (a*(1+x))
  have hp := center_pos j
  have he (y : ℝ) : F (a*(1+y)) = chopped (wing j) e x y / a^2 := by
    unfold F chopped
    rw [← mul_sub, add_sub_add_left_eq_sub, cut_scale hp, ← mul_div_assoc]
    rfl
  have hh : (∫ y, F (a*(1+y))) = a⁻¹ * (∫ y, F y) := by
    rw [integral_add_left_eq_self (fun y => F (a*y)) 1, Measure.integral_comp_mul_left,
      abs_of_pos (inv_pos.mpr hp), smul_eq_mul]
  simp_rw [he, integral_div] at hh
  rw [trunc_eq, trunc_eq]
  change (∫ y, chopped (wing j) e x y) / π = a * ((∫ y, F y) / π)
  have ha : 0 < a := hp
  field_simp at hh ⊢
  linarith

lemma wing_pv (h : HalfEquation) (j : ℕ) {x : ℝ} (hx : x ∈ interval) :
    Tendsto (truncatedOperator (wing j) x) (𝓝[>] 0) (𝓝 (center j * wing j x)) := by
  have hp := center_pos j
  have ht : Tendsto (fun e => center j * e) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using! ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
        (s := Ioi 0))).const_mul (center j))
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact mul_pos hp he
  have hl := h _ (mul_pos hp (by linarith [hx.1] : 0 < 1+x))
  exact ((hl.comp ht).const_mul _).congr' (Eventually.of_forall fun e => (wing_scale j x e).symm)

lemma half_abs (ht : TraceMatch) (s : ℝ) : |halfWave s| ≤ 2 := by
  rcases le_or_gt 0 s with hs | hs
  · exact half_bound ht hs
  · simp [halfWave, hs.not_gt]

lemma cut_factor {e : ℝ} (he : 0 < e) (x : ℝ) {f : ℝ → ℝ} (hm : Measurable f)
    {M : ℝ} (hb : ∀ y, |f y| ≤ M) : Integrable fun y => f y * cut e (y-x) := by
  apply ((cut_int he).comp_sub_right x |>.const_mul M).mono'
  · exact (hm.mul ((cut_meas e).comp (measurable_id.sub measurable_const))).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cut_pos _ _)]
  exact mul_le_mul_of_nonneg_right (hb y) (cut_pos _ _)

lemma wing_integrable (ht : TraceMatch) (j : ℕ) (x : ℝ) {e : ℝ} (he : 0 < e) :
    Integrable (chopped (wing j) e x) := by
  have hc := half_cont ht
  have hm : Continuous (wing j) := by unfold wing; fun_prop
  exact cut_factor he x (measurable_const.sub hm.measurable) (M := 2+2)
    (fun y => (abs_sub _ _).trans (add_le_add (half_abs ht _) (half_abs ht _)))

lemma blend_diff (x y : ℝ) : |blend x - blend y| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [(blend_bounds x).1,(blend_bounds x).2,(blend_bounds y).1,(blend_bounds y).2]

lemma comm_integrable (ht : TraceMatch) (j : ℕ) (x : ℝ) {e : ℝ} (he : 0 < e) :
    Integrable (commTerm j x e) := by
  have hc := half_cont ht
  have hm := blend_smooth.continuous
  have hh : Continuous (fun y => (blend y-blend x)*loss j y) := by
    unfold loss carrierWave wing
    fun_prop
  apply cut_factor he x hh.measurable (M := 1+2)
  intro y
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (blend_diff _ _)).trans ?_
  exact (abs_sub _ _).trans (add_le_add (abs_sin_le_one _) (half_abs ht _))

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

lemma loss_diff (j : ℕ) (y : ℝ) :
    loss j y - signAt j * loss j (-y) = signAt j * wing j (-y) - wing j y := by
  have he : carrierWave j (-y) = signAt j * carrierWave j y := by
    rw [carrierWave, ← sub_eq_add_neg, carrier_match]
  unfold loss
  rw [he]
  linear_combination -carrierWave j y * sign_sq j

lemma trial_chop (j : ℕ) (x e y : ℝ) :
    chopped (trial j) e x y =
      blend x * chopped (wing j) e x y +
      signAt j * blend (-x) * chopped (wing j) e (-x) (-y) +
      (commTerm j x e y + signAt j * commTerm j (-x) e (-y)) := by
  have hv (t : ℝ) : trial j t = blend t * wing j t + signAt j * blend (-t) * wing j (-t) := by
    rw [trial, wing, wing, ← sub_eq_add_neg]
  have ha (t : ℝ) : blend (-t) = 1 - blend t := by linarith [blend_sum t]
  simp only [chopped, hv, commTerm, ha, show -y- -x = -(y-x) by ring, cut_neg]
  linear_combination -(blend y - blend x) * cut e (y-x) * loss_diff j y

lemma trial_truncation (ht : TraceMatch) (j : ℕ) (x : ℝ) {e : ℝ} (he : 0 < e) :
    truncatedOperator (trial j) x e =
      blend x * truncatedOperator (wing j) x e +
      signAt j * blend (-x) * truncatedOperator (wing j) (-x) e +
      (commError j x e + signAt j * commError j (-x) e) / π := by
  have h1 := (wing_integrable ht j x he).const_mul (blend x)
  have h2 : Integrable (fun y => signAt j * blend (-x) * chopped (wing j) e (-x) (-y)) :=
    (wing_integrable ht j (-x) he).comp_neg.const_mul _
  have h3 := comm_integrable ht j x he
  have h4 : Integrable (fun y => signAt j * commTerm j (-x) e (-y)) :=
    (comm_integrable ht j (-x) he).comp_neg.const_mul _
  simp_rw [trunc_eq, trial_chop]
  have ha : Integrable (fun y => blend x * chopped (wing j) e x y +
      signAt j * blend (-x) * chopped (wing j) e (-x) (-y)) := h1.add h2
  have hb : Integrable (fun y => commTerm j x e y + signAt j * commTerm j (-x) e (-y)) :=
    h3.add h4
  rw [integral_add ha hb, integral_add h1 h2, integral_add h3 h4]
  simp only [integral_const_mul, integral_neg_eq_self, commError]
  ring

def CommutatorBound : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∀ x ∈ interval,
  ∀ᶠ e in 𝓝[>] (0:ℝ), |commError j x e| ≤ C / center j

lemma principal_trial (ht : TraceMatch) (hh : HalfEquation) (j : ℕ)
    {x : ℝ} (hx : x ∈ interval) :
    Tendsto (fun e => (commError j x e + signAt j * commError j (-x) e)/π)
      (𝓝[>] 0) (𝓝 (principal (trial j) x - center j * trial j x)) := by
  have hp := pv_limit (trial_cont ht j) (trial_smooth j) (trial_domain ht j) hx
  have hn : -x ∈ interval := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hl := ((wing_pv hh j hx).const_mul (blend x)).add
    ((wing_pv hh j hn).const_mul (signAt j * blend (-x)))
  have he : blend x * (center j * wing j x) + signAt j * blend (-x) * (center j * wing j (-x))
      = center j * trial j x := by
    rw [wing, wing, ← sub_eq_add_neg, trial]
    ring
  rw [he] at hl
  refine (hp.sub hl).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he'
  rw [trial_truncation ht j x he']
  ring

theorem residual_of_comm (ht : TraceMatch) (hh : HalfEquation) (hb : CommutatorBound) :
    ResidualBound := by
  obtain ⟨C,hc,hb⟩ := hb
  refine ⟨4*C, by positivity, Eventually.of_forall fun j => ⟨trial_domain ht j, ?_⟩⟩
  have hp := center_pos j
  have hm (x : ℝ) (hx : x ∈ interval) :
      |principal (trial j) x - center j * trial j x| ≤ 2*C / center j := by
    apply le_of_tendsto (principal_trial ht hh j hx).abs
    have hn : -x ∈ interval := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    filter_upwards [hb j x hx, hb j (-x) hn] with e h1 h2
    rw [abs_div, abs_of_pos pi_pos]
    apply (div_le_self (abs_nonneg _) (by linarith [pi_gt_three] : 1 ≤ π)).trans
    apply (abs_add_le _ _).trans
    have he : |signAt j| = 1 := by rcases sq_eq_one_iff.mp (sign_sq j) with h|h <;> simp [h]
    rw [abs_mul, he, one_mul]
    convert add_le_add h1 h2 using 1
    ring
  obtain ⟨r,hr,hi,he⟩ := bounded_error (trial_cont ht j) (trial_smooth j) (trial_domain ht j) hm
  exact ⟨r,hr,hi.trans (by field_simp; nlinarith [sq_nonneg C]),he⟩

theorem of_half_comm (ht : TraceMatch) (hh : HalfEquation) (hb : CommutatorBound) :
    type_of% @OMA.S_mo_433746.main :=
  of_residual (residual_of_comm ht hh hb)

end HalfInterval
end
end

section
open MeasureTheory Filter Set Complex
open scoped Topology
noncomputable section
namespace HalfInterval

def sky := {z : ℂ | 0 ≤ z.im}
def SplitHol (F : ℂ → ℂ) := ContinuousOn F sky ∧
  ∀ z : ℂ, 0 < z.im → z.re ≠ 0 → DifferentiableAt ℂ F z

variable {F : ℂ → ℂ}

lemma sky_rect (h : SplitHol F) {a b r : ℝ} (hab : a ≤ b)
    (hr : 0 ≤ r) (hs : b ≤ 0 ∨ 0 ≤ a) :
    (∫ t : ℝ in a..b, F t) =
      (∫ t : ℝ in a..b, F (t + r*I)) -
      I * (∫ t : ℝ in 0..r, F (b + t*I)) +
      I * (∫ t : ℝ in 0..r, F (a + t*I)) := by
  have hh := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    F ⟨a,0⟩ ⟨b,r⟩
  simp only [uIcc_of_le hab, uIcc_of_le hr, min_eq_left hab, max_eq_right hab,
    min_eq_left hr, max_eq_right hr, ofReal_zero, zero_mul, add_zero, smul_eq_mul] at hh
  have he := hh (h.1.mono fun _ hz => hz.2.1)
    (fun z hz => (h.2 z hz.2.1 (by
      rcases hs with hs|hs
      · exact (hz.1.2.trans_le hs).ne
      · exact (hs.trans_lt hz.1.1).ne')).differentiableWithinAt)
  linear_combination he

lemma sky_square (h : SplitHol F) {r C : ℝ} (hr : 0 < r)
    (hb : ∀ z ∈ sky, r ≤ ‖z‖ → ‖F z‖ ≤ C / r^2) :
    ‖∫ t : ℝ in -r..r, F t‖ ≤ (4*C) / r := by
  have hc : Continuous (fun t : ℝ => F t) :=
    h.1.comp_continuous continuous_ofReal (fun t => by simp [sky])
  have he (a b : ℝ) (ha : a ≤ b) :
      ‖∫ t : ℝ in a..b, F (t+r*I)‖ ≤ C / r^2 * (b-a) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr ha)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    apply hb
    · simpa [sky] using hr.le
    · simpa [abs_of_pos hr] using abs_im_le_norm (t+r*I)
  have hv (a : ℝ) (ha : |a| = r) :
      ‖I * (∫ t : ℝ in 0..r, F (a+t*I))‖ ≤ C / r^2 * r := by
    rw [norm_mul, norm_I, one_mul]
    have hn : ∀ t ∈ uIoc 0 r, ‖F (a+t*I)‖ ≤ C / r^2 := by
      intro t ht
      rw [uIoc_of_le hr.le] at ht
      apply hb
      · simpa [sky] using ht.1.le
      · simpa [ha] using abs_re_le_norm (a+t*I)
    simpa [abs_of_pos hr] using intervalIntegral.norm_integral_le_of_norm_le_const hn
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-r) 0)
    (hc.intervalIntegrable 0 r), sky_rect h (neg_nonpos.mpr hr.le) hr.le (.inl le_rfl),
    sky_rect h hr.le hr.le (.inr le_rfl)]
  rw [show ∀ A B D E G : ℂ, A-B+D+(E-G+B) = A+D+(E-G) by intros; ring]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (he _ _ (neg_nonpos.mpr hr.le))
      (hv (-r) (by rw [abs_neg, abs_of_pos hr]))))
    ((norm_sub_le _ _).trans (add_le_add (he _ _ hr.le) (hv _ (abs_of_pos hr))))).trans ?_)
  exact le_of_eq (by field_simp; ring)

lemma sky_zero (h : SplitHol F) {C : ℝ}
    (hb : ∀ᶠ r in atTop, ∀ z ∈ sky, r ≤ ‖z‖ → ‖F z‖ ≤ C / r^2) :
    (∫ t : ℝ, F t) = 0 := by
  by_cases hi : Integrable (fun t : ℝ => F t)
  · apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_tendsto_of_tendsto
      (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id).norm
      (tendsto_const_nhds.div_atTop tendsto_id (a := 4*C))
    filter_upwards [hb, eventually_gt_atTop 0] with r hh hr
    exact sky_square h hr hh
  exact integral_undef hi

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

lemma blend_one {y : ℝ} (hy : y ≤ -1/3) : blend y = 1 := by
  have he := blend_sum y
  rwa [blend_zero (by linarith : 1/3 ≤ -y), add_zero] at he

lemma finite_oscillation {a b : ℝ} (hab : a ≤ b) {F G u v : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt F (u t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt G (v t) t)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    {M : ℝ} (hb : ∀ t, |F t| ≤ M) (hp : ∀ t ∈ Icc a b, 0 ≤ v t)
    (ha : 0 ≤ G a) (hc : 0 ≤ G b) :
    |∫ t in a..b, G t * u t| ≤ 2 * M * G b := by
  have hf' : ContinuousOn F (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable u volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hu)
  have hj : IntervalIntegrable v volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hv)
  have hk : IntervalIntegrable (fun t => v t * F t) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hv.mul hf')
  rw [← uIcc_of_le hab] at hf hg
  have hl : |∫ t in a..b, v t * F t| ≤ (G b - G a) * M := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hg hj, ← intervalIntegral.integral_mul_const]
    apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
    apply intervalIntegral.integral_mono_on hab hk.abs (hj.mul_const M)
    intro t ht
    rw [abs_mul, abs_of_nonneg (hp _ ht)]
    exact mul_le_mul_of_nonneg_left (hb _) (hp _ ht)
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hg hf hj hi]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) hl).trans ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc]
  nlinarith [mul_le_mul_of_nonneg_left (hb a) ha, mul_le_mul_of_nonneg_left (hb b) hc]

lemma finite_carrier (j : ℕ) {x a : ℝ} (hx : -1/3 < x) (ha : a ≤ -1) :
    |∫ y in a..(-1 : ℝ), (x-y)⁻¹ ^ 2 * carrierWave j y| ≤ 8 / center j := by
  let F := fun y => -cos (center j * (1+y) + π/8) / center j
  have hp := center_pos j
  have hd (y : ℝ) (_ : y ∈ Icc a (-1)) : HasDerivAt F (carrierWave j y) y := by
    convert! (((((hasDerivAt_id' y).const_add 1).const_mul (center j)).add_const
      (π/8)).cos.neg.div_const (center j)) using 1
    unfold carrierWave
    field_simp
  have he (y : ℝ) (hy : y ∈ Icc a (-1)) : 0 < x-y := by linarith [hy.2]
  have hg (y : ℝ) (hy : y ∈ Icc a (-1)) :
      HasDerivAt (fun t => (x-t)⁻¹ ^ 2) (2 * (x-y)⁻¹ ^ 3) y := by
    convert! ((((hasDerivAt_id' y).const_sub x).inv (he y hy).ne').pow 2) using 1
    simp only [Pi.inv_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [(he y hy).ne']
  have hc : ContinuousOn (fun y => 2 * (x-y)⁻¹ ^ 3) (Icc a (-1)) := by
    exact continuousOn_const.mul (((continuousOn_const.sub continuousOn_id).inv₀
      (fun y hy => (he y hy).ne')).pow 3)
  have hb (y : ℝ) : |F y| ≤ 1/center j := by
    unfold F
    rw [abs_div, abs_neg, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (abs_cos_le_one _) hp.le
  apply (finite_oscillation ha hd hg
    (by unfold carrierWave; fun_prop) hc hb (fun y hy => by have := he y hy; positivity)
    (sq_nonneg _) (sq_nonneg _)).trans
  have hl : (x- -1)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ (by linarith : 0 < x- -1)).mpr (by linarith)
  have hh := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith : 0 ≤ x- -1)) hl 2
  convert mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * (1/center j)) using 1
  ring

lemma comm_oscillation (ht : TraceMatch) (j : ℕ) (x : ℝ) {e : ℝ}
    (he : 0 < e) (he' : e < 1/3) :
    |∫ y in Iic (-1), commTerm j x e y| ≤ 8 / center j := by
  have hi := (comm_integrable ht j x he).integrableOn (s := Iic (-1))
  apply le_of_tendsto (intervalIntegral_tendsto_integral_Iic _ hi tendsto_id).abs
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with a ha
  change |∫ y in a..(-1:ℝ), commTerm j x e y| ≤ _
  have hp := center_pos j
  rcases le_or_gt x (-1/3) with hx | hx
  · have hz : (∫ y in a..(-1:ℝ), commTerm j x e y) = ∫ _ in a..(-1:ℝ), (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le ha] at hy
      simp [commTerm, blend_one hx, blend_one (by linarith [hy.2] : y ≤ -1/3)]
    rw [hz, intervalIntegral.integral_zero, abs_zero]
    positivity
  have hv : (∫ y in a..(-1:ℝ), commTerm j x e y) =
      ∫ y in a..(-1:ℝ), (1-blend x) * ((x-y)⁻¹ ^ 2 * carrierWave j y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le ha] at hy
    have he'' : e < |y-x| := by rw [abs_of_neg (by linarith [hy.2] : y-x < 0)]; linarith [hy.2]
    have hn : center j * (1+y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith [hy.2])
    rw [commTerm, blend_one (by linarith [hy.2] : y ≤ -1/3), loss, wing, halfWave, if_neg hn.not_gt,
      sub_zero, cut, if_pos he'', sub_sq_comm, ← inv_pow]
    ring
  rw [hv, intervalIntegral.integral_const_mul, abs_mul]
  apply le_trans _ (finite_carrier j hx ha)
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr (by
    constructor <;> linarith [(blend_bounds x).1, (blend_bounds x).2]))

end HalfInterval
end
end

section
open MeasureTheory Filter Set Complex
open scoped Topology
noncomputable section
namespace HalfInterval

def east := {z : ℂ | 0 < z.re}

def cancelPole (F : ℂ → ℂ) (x z : ℂ) :=
  dslope (dslope F x) x z + deriv F x / (z-x+I)

variable {F : ℂ → ℂ} {x : ℝ} {M : ℝ}

lemma upper_ne {z : ℂ} (hz : z ∈ sky) (x : ℝ) : z-x+I ≠ 0 := by
  have hp : 0 ≤ z.im := hz
  intro h
  have he := congrArg im h
  simp at he
  linarith

lemma upper_hol (h : SplitHol F) (hd : DifferentiableOn ℂ F east)
    (hx : 0 < x) : SplitHol (cancelPole F x) := by
  have hn : east ∈ 𝓝 (x:ℂ) := (isOpen_lt continuous_const continuous_re).mem_nhds hx
  have hd' := (differentiableOn_dslope hn).mpr ((differentiableOn_dslope hn).mpr hd)
  have hc : ContinuousOn (dslope (dslope F x) x) sky := by
    intro z hz
    by_cases he : z = (x:ℂ)
    · subst z
      exact (hd'.continuousOn.continuousAt hn).continuousWithinAt
    have hn' := sub_ne_zero.mpr he
    have hh : ContinuousWithinAt (fun w : ℂ =>
        ((F w - F x) / (w-x) - deriv F x) / (w-x)) sky z :=
      ((((h.1 z hz).sub continuousWithinAt_const).div
        (by fun_prop) hn').sub continuousWithinAt_const).div (by fun_prop) hn'
    have eq (w : ℂ) (hw : w ≠ x) : dslope (dslope F x) x w =
        ((F w - F x) / (w-x) - deriv F x) / (w-x) := by
      rw [dslope_of_ne _ hw, slope_def_field, dslope_of_ne _ hw, slope_def_field, dslope_same]
    exact hh.congr_of_eventuallyEq ((eventually_ne_nhds he).mono eq |>.filter_mono
      nhdsWithin_le_nhds) (eq z he)
  refine ⟨hc.add (continuousOn_const.div (by fun_prop) (fun _ hz => upper_ne hz x)), ?_⟩
  intro z hz he
  have hn' : z ≠ (x:ℂ) := by
    intro he
    subst z
    simp at hz
  have hh := h.2 z hz he
  have hu' := upper_ne (z := z) hz.le x
  apply DifferentiableAt.congr_of_eventuallyEq (f := fun w =>
    ((F w - F x) / (w-x) - deriv F x) / (w-x) + deriv F x / (w-x+I))
  · fun_prop (disch := first | exact hu' | exact sub_ne_zero.mpr hn')
  filter_upwards [eventually_ne_nhds hn'] with w hw
  rw [cancelPole, dslope_of_ne _ hw, slope_def_field, dslope_of_ne _ hw,
    slope_def_field, dslope_same]

lemma upper_formula {z : ℂ} (hz : z ∈ sky) (hn : z ≠ (x:ℂ)) :
    cancelPole F x z = (F z - F x) / (z-x)^2 -
      deriv F x * I / ((z-x)*(z-x+I)) := by
  rw [cancelPole, dslope_of_ne _ hn, slope_def_field, dslope_of_ne _ hn,
    slope_def_field, dslope_same]
  field_simp [upper_ne hz x, sub_ne_zero.mpr hn]
  ring

lemma upper_bound (hb : ∀ z ∈ sky, ‖F z‖ ≤ M) {z : ℂ} (hz : z ∈ sky)
    (hn : z ≠ (x:ℂ)) :
    ‖cancelPole F x z‖ ≤ (M+M+‖deriv F x‖) / ‖z-x‖^2 := by
  have hl : ‖z-x‖ ≤ ‖z-x+I‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp [Complex.sq_norm, normSq_apply]
    linarith [show 0 ≤ z.im from hz]
  rw [upper_formula hz hn, add_div]
  apply (norm_sub_le _ _).trans
  rw [norm_div, norm_pow, norm_div, norm_mul, norm_I, mul_one, norm_mul]
  apply add_le_add
  · exact div_le_div_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add (hb _ hz) (hb _ (by simp [sky])))) (sq_nonneg _)
  apply div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))
  rw [sq]
  exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)

lemma upper_zero (h : SplitHol F) (hd : DifferentiableOn ℂ F east)
    (hx : 0 < x) (hb : ∀ z ∈ sky, ‖F z‖ ≤ M) :
    (∫ t : ℝ, cancelPole F x t) = 0 := by
  have hm := (norm_nonneg _).trans (hb 0 (by simp [sky]))
  apply sky_zero (upper_hol h hd hx) (C := 4*(M+M+‖deriv F x‖))
  filter_upwards [eventually_gt_atTop (2*x)] with r hr
  intro z hz hl
  have hp : 0 < r := by linarith
  have he := norm_sub_norm_le z (x:ℂ)
  rw [norm_real, Real.norm_eq_abs, abs_of_pos hx] at he
  have hh : r/2 ≤ ‖z-x‖ := by linarith
  have hn := sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hh))
  refine (upper_bound hb hz hn).trans ?_
  rw [show 4*(M+M+‖deriv F x‖)/r^2 = (M+M+‖deriv F x‖)/(r/2)^2 by ring]
  gcongr

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

lemma lap_one_bound {s : ℝ} (hs : 0 < s) : |lapMom 1 s| ≤ 1/s^2 := by
  have hi : IntegrableOn (fun t => t * exp (-(s*t))) (Ioi 0) :=
    .of_integral_ne_zero (by rw [laplace_first hs]; positivity)
  rw [lapMom, ← laplace_first hs]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (correction_moment hs 1).1.abs hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp := (density_bound ht).1
  have ht' : 0 < t := ht
  rw [abs_of_pos (by positivity), pow_one, neg_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (exp_pos _).le (density_bound ht).2) ht'.le

lemma loss_inside (j : ℕ) {y : ℝ} (hy : -1 < y) :
    loss j y = correction (center j * (1+y)) := by
  have he : 0 < center j * (1+y) := mul_pos (center_pos j) (by linarith)
  rw [loss, carrierWave, wing, halfWave, if_pos he]
  ring

lemma loss_central (j : ℕ) {x : ℝ} (hx : -(2/3) ≤ x) :
    |loss j x| ≤ 3 / center j := by
  have hp := center_pos j
  have hh : center j / 3 ≤ center j * (1+x) := by nlinarith
  rw [loss_inside j (by linarith : -1 < x)]
  have he := correction_decay (lt_of_lt_of_le (by positivity : 0 < center j/3) hh)
  rw [abs_of_nonneg he.1]
  apply he.2.trans
  rw [div_le_div_iff₀ (by linarith) hp]
  linarith

lemma loss_lipschitz (j : ℕ) {x y : ℝ} (hx : -(2/3) ≤ x) (hy : -(2/3) ≤ y) :
    |loss j x-loss j y| ≤ (9/center j)*|x-y| := by
  let a := center j
  have ha : 0 < a := center_pos j
  let F := fun t => correction (a*(1+t))
  let G := fun t => -lapMom 1 (a*(1+t)) * a
  have hd (t : ℝ) (ht : t ∈ Ici (-(2/3))) : HasDerivAt F (G t) t := by
    have ht' : -(2/3) ≤ t := ht
    have h := lap_deriv 0 (mul_pos ha (by linarith : 0 < 1+t))
    rw [lap_zero] at h
    have he : HasDerivAt (fun u => a*(1+u)) a t := by
      simpa using! ((hasDerivAt_id' t).const_add 1).const_mul a
    exact HasDerivAt.comp (h := fun u => a*(1+u)) t h he
  have hb (t : ℝ) (ht : t ∈ Ici (-(2/3))) : ‖G t‖ ≤ 9/a := by
    have ht' : -(2/3) ≤ t := ht
    have hu : a/3 ≤ a*(1+t) := by nlinarith
    have hv : 0 < a*(1+t) := by linarith
    unfold G
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos ha]
    apply (mul_le_mul_of_nonneg_right (lap_one_bound hv) ha.le).trans
    calc
      _ ≤ 1 / (a/3)^2 * a := by gcongr
      _ = _ := by field_simp; norm_num
  have he := (convex_Ici (-(2/3):ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) hb hy hx
  rw [loss_inside j (by linarith : -1 < x), loss_inside j (by linarith : -1 < y)]
  simpa only [Real.norm_eq_abs] using he

def smallTerm (j : ℕ) (x e : ℝ) := (Ioi (-1:ℝ)).indicator (commTerm j x e)

lemma smallTerm_eq (j : ℕ) (x e : ℝ) {y : ℝ} (hy : -1 < y) :
    smallTerm j x e y = (blend y - blend x) * loss j y * cut e (y-x) :=
  indicator_of_mem hy _

lemma loss_majorized (ht : TraceMatch) {s : ℝ} (hs : 0 < s) :
    |correction s| ≤ 2 * (1+s^2)⁻¹ := by
  have ha := correction_bound hs.le
  unfold TraceMatch at ht
  have hb : |correction s| ≤ 1 := ha.trans (ht.le.trans (sin_le_one _))
  have hc : |correction s| * s^2 ≤ 1 := by
    rw [abs_of_nonneg (correction_decay hs).1]
    exact (le_div_iff₀ (by positivity)).mp (correction_quadratic hs)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

lemma blend_lipschitz : ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc (-1:ℝ) 1,
    ∀ y ∈ Icc (-1:ℝ) 1, |blend x - blend y| ≤ L * |x-y| := by
  have hh : ContDiff ℝ 1 blend := blend_smooth.of_le (by norm_num)
  obtain ⟨L,hL⟩ := hh.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-1) 1) isCompact_Icc
  refine ⟨L, by positivity, fun x hx y hy => ?_⟩
  simpa only [Real.dist_eq] using hL.dist_le_mul x hx y hy

lemma comm_cross {L x t : ℝ} (j : ℕ)
    (hl : |blend (x+t) - blend x| ≤ L * |t|)
    (hx : -(2/3) ≤ x) (hy : -(2/3) ≤ x+t) :
    |(blend (x+t) - blend x) * (loss j (x+t)-loss j x)| ≤
      (9*L/center j)*t^2 := by
  have hm := loss_lipschitz j hy hx
  rw [add_sub_cancel_left] at hm
  rw [abs_mul]
  refine (mul_le_mul hl hm (abs_nonneg _) ((abs_nonneg _).trans hl)).trans ?_
  rw [mul_mul_mul_comm, ← sq, sq_abs]
  exact le_of_eq (by ring)

def commNumerator (j : ℕ) (x t : ℝ) :=
  (blend (x+t)-blend x) * loss j (x+t) + (blend (x+ -t)-blend x) * loss j (x+ -t)

lemma comm_local_bound :
    ∃ d K : ℝ, 0 < d ∧ 0 ≤ K ∧ ∀ j x e t, |t| ≤ d →
      |smallTerm j x e (x+t) + smallTerm j x e (x+ -t)| ≤ K / center j := by
  have hi : Icc (-(1/2):ℝ) (1/2) ⊆ interval :=
    fun _ hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨d,D,hd,hD,hb⟩ := delta_est blend_smooth.contDiffOn isCompact_Icc hi
  obtain ⟨L,hL,hl⟩ := blend_lipschitz
  let K := 18*L+3*D
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨min d (1/6), K, by positivity, hk, ?_⟩
  intro j x e t ht
  have ht' := abs_le.mp (le_min_iff.mp ht).2
  have ha := center_pos j
  have hp : 0 ≤ K / center j := by positivity
  by_cases hc : x ∈ Icc (-(1/2):ℝ) (1/2)
  · have hx := hc.1
    have hx' := hc.2
    have h1 : -(2/3) ≤ x+t := by linarith
    have h2 : -(2/3) ≤ x+ -t := by linarith
    have hn (u : ℝ) (hu : |u| ≤ 1/6) :
        |blend (x+u) - blend x| ≤ L * |u| := by
      have hu' := abs_le.mp hu
      simpa only [add_sub_cancel_left] using
        hl (x+u) ⟨by linarith, by linarith⟩ x ⟨by linarith, by linarith⟩
    have h3 := comm_cross j (hn t (le_min_iff.mp ht).2) (by linarith) h1
    have h4 := comm_cross j (hn (-t) (by rw [abs_neg]; exact (le_min_iff.mp ht).2))
      (by linarith) h2
    rw [neg_sq] at h4
    have h5 := mul_le_mul (hb x hc t (le_min_iff.mp ht).1)
      (loss_central j (by linarith : -(2/3) ≤ x)) (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h5
    have hm : |commNumerator j x t| ≤ (K / center j)*t^2 := by
      rw [abs_le] at h3 h4 h5 ⊢
      unfold commNumerator K
      unfold delta at h5
      simp only [div_eq_mul_inv] at h3 h4 h5 ⊢
      constructor <;> linarith only [h3,h4,h5]
    rw [smallTerm_eq j x e (by linarith : -1 < x+t),
      smallTerm_eq j x e (by linarith : -1 < x+ -t), add_sub_cancel_left,
      add_sub_cancel_left, cut_neg, ← add_mul, ← commNumerator, abs_mul, abs_of_nonneg (cut_pos _ _)]
    refine (mul_le_mul_of_nonneg_right hm (cut_pos e t)).trans ?_
    unfold cut
    split
    · by_cases hz : t = 0
      · simpa [hz] using hp
      · rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    · rw [mul_zero]
      exact hp
  · have hz (y : ℝ) (hy : |y-x| ≤ 1/6) : smallTerm j x e y = 0 := by
      have hy' := abs_le.mp hy
      have he : blend y = blend x := by
        rcases lt_or_ge x (-(1/2)) with h|h
        · rw [blend_one (by linarith : y ≤ -1/3), blend_one (by linarith : x ≤ -1/3)]
        · have hm : 1/2 < x := lt_of_not_ge (fun hv => hc ⟨h,hv⟩)
          rw [blend_zero (by linarith : 1/3 ≤ y), blend_zero (by linarith : 1/3 ≤ x)]
      simp [smallTerm, indicator, commTerm, he]
    have hu := (le_min_iff.mp ht).2
    rw [hz (x+t) (by simpa using hu), hz (x+ -t) (by simpa using hu), add_zero, abs_zero]
    exact hp

end HalfInterval
end
end

section
open MeasureTheory Filter Set Complex
open scoped Topology
noncomputable section
namespace HalfInterval

variable {F : ℂ → ℂ} {x t M : ℝ}

def polePair (F : ℂ → ℂ) (x t : ℝ) := (cancelPole F x ↑(x+t)).re

lemma pole_int (h : SplitHol F) (hd : DifferentiableOn ℂ F east)
    (hx : 0 < x) (hb : ∀ z ∈ sky, ‖F z‖ ≤ M) :
    Integrable (fun t : ℝ => cancelPole F x t) := by
  let g := fun t : ℝ => cancelPole F x t
  have hc : Continuous g :=
    (upper_hol h hd hx).1.comp_continuous continuous_ofReal (fun t => by simp [sky])
  have hi : IntegrableOn g (Icc (x-1) (x+1)) := hc.integrableOn_Icc (a := x-1) (b := x+1)
  have ht : IntegrableOn g (Icc (x-1) (x+1))ᶜ := by
    apply (((cut_int zero_lt_one).comp_sub_right x).const_mul
      (M+M+‖deriv F x‖)).integrableOn.mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
    have hl : 1 < |t-x| := lt_of_not_ge fun he =>
      ht (by have hh := abs_le.mp he; constructor <;> linarith)
    have hn : (t:ℂ) ≠ x := by exact_mod_cast (show t ≠ x by rintro rfl; norm_num at hl)
    have he := upper_bound hb (z := t) (by simp [sky]) hn
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, sq_abs, div_eq_mul_inv] at he
    simpa only [g, cut, if_pos hl] using he
  rw [← integrableOn_univ, ← union_compl_self (Icc (x-1) (x+1))]
  exact hi.union ht

lemma pair_zero (h : SplitHol F) (hd : DifferentiableOn ℂ F east)
    (hx : 0 < x) (hb : ∀ z ∈ sky, ‖F z‖ ≤ M) :
    Integrable (polePair F x) ∧ (∫ t, polePair F x t) = 0 := by
  have hi := pole_int h hd hx hb
  refine ⟨(reCLM.integrable_comp hi).comp_add_left x, ?_⟩
  unfold polePair
  rw [integral_add_left_eq_self (fun t : ℝ => (cancelPole F x t).re) x]
  simpa only [RCLike.re_eq_complex_re, upper_zero h hd hx hb, zero_re] using integral_re hi

lemma pair_eval (ht : t ≠ 0) :
    polePair F x t = ((F ↑(x+t)).re - (F x).re) / t^2 -
      (-(deriv F x).im * t + (deriv F x).re) / (1+t^2) / t := by
  have hn : (↑(x+t):ℂ) ≠ x := by exact_mod_cast (show x+t ≠ x by simpa)
  rw [polePair, upper_formula (by simp [sky]) hn, ofReal_add, add_sub_cancel_left,
    mul_comm (t:ℂ), ← div_div, ← ofReal_pow, sub_re, div_ofReal_re, sub_re,
    div_ofReal_re, div_re]
  simp [normSq_apply]
  ring

lemma pair_sym (he : ∀ s : ℝ, (F s).re = halfWave s) (ht : t ≠ 0) :
    symKernel halfWave x t = 2 * (deriv F x).im * (1+t^2)⁻¹ -
      (polePair F x t + polePair F x (-t)) := by
  rw [pair_eval ht, pair_eval (neg_ne_zero.mpr ht), he, he, he, symKernel, delta]
  field_simp
  ring

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def cauchyRoof (a b t : ℝ) := (1 + (a*(b+t))^2)⁻¹

lemma roof_int {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable (cauchyRoof a b) ∧ (∫ t, cauchyRoof a b t) = π / a := by
  have hi := (integrable_inv_one_add_sq.comp_mul_left' ha.ne').comp_add_left b
  refine ⟨hi, ?_⟩
  unfold cauchyRoof
  rw [integral_add_left_eq_self (fun x => (1+(a*x)^2)⁻¹) b,
    Measure.integral_comp_mul_left (fun x => (1+x^2)⁻¹), integral_univ_inv_one_add_sq,
    abs_of_pos (inv_pos.mpr ha), smul_eq_mul]
  ring

lemma small_far (ht : TraceMatch) (j : ℕ) (x e t : ℝ) {d : ℝ} (hd : 0 < d)
    (hp : d < |t|) :
    |smallTerm j x e (x+t)| ≤ (2/d^2)*cauchyRoof (center j) (1+x) t := by
  by_cases hy : -1 < x+t
  · have ha := mul_pos (center_pos j) (show 0 < 1+(x+t) by linarith)
    have he : cut e t ≤ (d^2)⁻¹ := by
      unfold cut
      split
      · apply inv_anti₀ (by positivity)
        simpa only [sq_abs] using pow_le_pow_left₀ hd.le hp.le 2
      · positivity
    rw [smallTerm_eq j x e hy, loss_inside j hy, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (cut_pos _ _), abs_mul]
    refine (mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (blend_diff _ _)).trans
      (loss_majorized ht ha)) he (cut_pos _ _) (by positivity)).trans ?_
    rw [cauchyRoof, add_assoc]
    exact le_of_eq (by ring)
  · rw [smallTerm, indicator_of_notMem (show x+t ∉ Ioi (-1:ℝ) from hy), abs_zero]
    unfold cauchyRoof
    positivity

lemma small_comm (ht : TraceMatch) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j x e, 0 < e → |∫ y, smallTerm j x e y| ≤ M / center j := by
  obtain ⟨d,K,hd,hk,hb⟩ := comm_local_bound
  let A := K*(1+d^2)
  let B := 2/d^2
  have ha : 0 ≤ A := by unfold A; positivity
  have hg : 0 ≤ B := by unfold B; positivity
  refine ⟨(A+2*B)*π/2, by positivity, ?_⟩
  intro j x e he
  have hp := center_pos j
  let H := fun t => smallTerm j x e (x+t)
  let R := cauchyRoof (center j) (1+x)
  let S := fun t : ℝ => A / center j * (1+t^2)⁻¹
  have hi : Integrable (smallTerm j x e) := (comm_integrable ht j x he).indicator measurableSet_Ioi
  have hh : Integrable H := hi.comp_add_left x
  have hr : Integrable R := (roof_int hp _).1
  have hs : Integrable S := integrable_inv_one_add_sq.const_mul _
  have hu : Integrable (fun t => R t + R (-t)) := hr.add hr.comp_neg
  have hv : Integrable (fun t => S t + B * (R t + R (-t))) := hs.add (hu.const_mul B)
  have hl : |∫ t, H t + H (-t)| ≤ ∫ t, S t + B * (R t + R (-t)) := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hv
    filter_upwards with t
    rw [Real.norm_eq_abs]
    rcases le_or_gt |t| d with h|h
    · refine (hb j x e t h).trans (le_add_of_le_of_nonneg ?_ ?_)
      · unfold S A
        have h1 := pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [sq_abs] at h1
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), div_mul_eq_mul_div]
        gcongr
      · unfold R cauchyRoof
        positivity
    · apply le_add_of_nonneg_of_le (by unfold S; positivity)
      rw [mul_add]
      exact (abs_add_le _ _).trans (add_le_add (small_far ht j x e t hd h)
        (small_far ht j x e (-t) hd (by rwa [abs_neg])))
  have hh' : Integrable (fun t => H (-t)) := hh.comp_neg
  have hr' : Integrable (fun t => R (-t)) := hr.comp_neg
  rw [integral_add hh hh', integral_neg_eq_self, ← two_mul, abs_mul, abs_of_pos two_pos,
    integral_add hs (hu.const_mul B), integral_const_mul B, integral_add hr hr',
    integral_neg_eq_self, show (∫ t, R t) = π / center j from (roof_int hp _).2] at hl
  unfold H S at hl
  rw [integral_add_left_eq_self, integral_const_mul, integral_univ_inv_one_add_sq] at hl
  rw [div_right_comm, le_div_iff₀ two_pos, mul_comm]
  exact hl.trans (le_of_eq (by ring))

theorem comm_bound (ht : TraceMatch) : CommutatorBound := by
  obtain ⟨M,hM,hm⟩ := small_comm ht
  refine ⟨8+M, by positivity, fun j x _ => ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/3)).filter_mono nhdsWithin_le_nhds] with e he he'
  have hi := comm_integrable ht j x he
  have h := hm j x e he
  rw [smallTerm, integral_indicator measurableSet_Ioi] at h
  rw [commError, ← integral_add_compl (s := Iic (-1)) measurableSet_Iic hi, compl_Iic, add_div]
  exact (abs_add_le _ _).trans (add_le_add (comm_oscillation ht j x he he') h)

theorem of_half (ht : TraceMatch) (hh : HalfEquation) : type_of% @OMA.S_mo_433746.main :=
  of_half_comm ht hh (comm_bound ht)

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def blow (a t : ℝ) := halfWave (a*(1+t))
def blowD (a t : ℝ) := (cos (a*(1+t)+π/8) + lapMom 1 (a*(1+t))) * a
def blowDD (a t : ℝ) := (-sin (a*(1+t)+π/8) - lapMom 2 (a*(1+t))) * a^2

lemma lap_two_bound {s : ℝ} (hs : 0 < s) : |lapMom 2 s| ≤ 1/s^2 := by
  have hi : IntegrableOn (fun t => t * exp (-(s*t))) (Ioi 0) :=
    .of_integral_ne_zero (by rw [laplace_first hs]; positivity)
  rw [lapMom, ← laplace_first hs]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (correction_moment hs 2).1.abs hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp := (density_bound ht).1
  have ht' : 0 < t := ht
  have hb : t * boundaryDensity t ≤ 1 := by
    rcases le_total t 1 with h|h
    · exact mul_le_one₀ h hp.le (density_bound ht').2
    exact (density_root ht').trans (rpow_le_one_of_one_le_of_nonpos h (by norm_num))
  rw [abs_of_pos (by positivity), neg_mul, ← mul_assoc, sq, mul_assoc _ t]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ht'.le hb) (exp_pos _).le

variable {a t : ℝ}

lemma blow_smooth (ha : 0 < a) : ContDiffOn ℝ 2 (blow a) interval :=
  halfWave_smooth.comp (f := fun x => a*(1+x)) (by fun_prop)
    (fun _ hx => mul_pos ha (by linarith [hx.1]))

lemma blow_deriv (ha : 0 < a) (ht : t ∈ interval) :
    HasDerivAt (blow a) (blowD a t) t := by
  have h : HasDerivAt (fun u => a*(1+u)) a t := by
    simpa using! ((hasDerivAt_id' t).const_add 1).const_mul a
  have hp := lap_deriv 0 (mul_pos ha (by linarith [ht.1] : 0 < 1+t))
  rw [lap_zero] at hp
  have he := (h.add_const (π/8)).sin.sub (HasDerivAt.comp (h := fun u => a*(1+u)) t hp h)
  have he' : HasDerivAt (fun u => sin (a*(1+u)+π/8) - correction (a*(1+u))) (blowD a t) t := by
    convert! he using 1
    unfold blowD
    ring
  apply he'.congr_of_eventuallyEq
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    rw [blow, halfWave, if_pos (mul_pos ha (by linarith [hu.1] : 0 < 1+u))]

lemma blow_second (ha : 0 < a) (ht : t ∈ interval) :
    deriv (deriv (blow a)) t = blowDD a t := by
  have h : HasDerivAt (fun u => a*(1+u)) a t := by
    simpa using! ((hasDerivAt_id' t).const_add 1).const_mul a
  have hp := lap_deriv 1 (mul_pos ha (by linarith [ht.1] : 0 < 1+t))
  have he := ((h.add_const (π/8)).cos.add
    (HasDerivAt.comp (h := fun u => a*(1+u)) t hp h)).mul_const a
  have hh : HasDerivAt (blowD a) (blowDD a t) t := by
    convert! he using 1
    unfold blowDD
    ring
  apply HasDerivAt.deriv
  apply hh.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  exact (blow_deriv ha hu).deriv

lemma blow_bound (ha : 0 < a) (ha' : a ≤ 1) (ht : |t| ≤ 1/2) :
    ‖deriv (deriv (blow a)) t‖ ≤ 5 := by
  have hh := abs_le.mp ht
  have hp : 0 < a*(1+t) := mul_pos ha (by linarith)
  rw [blow_second ha (show t ∈ interval by constructor <;> linarith), Real.norm_eq_abs,
    blowDD, abs_mul, abs_of_nonneg (sq_nonneg a)]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (sq_nonneg a)).trans ?_
  rw [abs_neg, add_mul]
  have hr : 1 / (a*(1+t))^2 * a^2 ≤ 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
    nlinarith [pow_le_pow_left₀ (show 0 ≤ a/2 by positivity)
      (show a/2 ≤ a*(1+t) by nlinarith) 2]
  exact (add_le_add (mul_le_one₀ (abs_sin_le_one _) (sq_nonneg _) (pow_le_one₀ ha.le ha'))
    ((mul_le_mul_of_nonneg_right (lap_two_bound hp) (sq_nonneg _)).trans hr)).trans (by norm_num)

lemma blow_delta (ha : 0 < a) (ha' : a ≤ 1) (ht : |t| ≤ 1/2) :
    |delta (blow a) 0 t| ≤ 10 * t^2 := by
  have hm (y) (hy : y ∈ Metric.closedBall (0:ℝ) |t|) : |y| ≤ 1/2 := by
    simpa using (Metric.mem_closedBall.mp hy).trans ht
  have hi : Metric.closedBall (0:ℝ) |t| ⊆ interval :=
    fun y hy => abs_lt.mp ((hm y hy).trans_lt (by norm_num))
  have hb (y) (hy : y ∈ Metric.closedBall (0:ℝ) |t|) := blow_bound ha ha' (hm y hy)
  have hp := remainder (blow_smooth ha) hi hb
  have hn := remainder (x := 0) (t := -t) (C := 5) (blow_smooth ha)
    (by rw [abs_neg]; exact hi) (by rw [abs_neg]; exact hb)
  rw [neg_sq] at hn
  rw [abs_le] at hp hn ⊢
  unfold delta
  constructor <;> linarith

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def waveMax := 1 + |correction 0|

lemma waveMax_pos : 0 < waveMax := by unfold waveMax; positivity

lemma waveMax_bound (s : ℝ) : |halfWave s| ≤ waveMax := by
  rw [halfWave]
  split
  next h =>
    exact (abs_sub _ _).trans (add_le_add (abs_sin_le_one _) ((correction_bound h.le).trans
      (le_abs_self _)))
  next => rw [abs_zero]; exact waveMax_pos.le

lemma half_measurable : Measurable halfWave := by
  have hc : ContinuousOn (fun x => sin (x+π/8)-correction x) (Ioi 0) :=
    (by fun_prop : Continuous (fun x => sin (x+π/8))).continuousOn.sub
      (correction_cont.mono Ioi_subset_Ici_self)
  exact hc.measurable_piecewise continuousOn_const measurableSet_Ioi

lemma blow_scale {a : ℝ} (ha : 0 < a) (e : ℝ) :
    truncatedOperator (blow a) 0 e = a * truncatedOperator halfWave a (a*e) := by
  let F := chopped halfWave (a*e) a
  have he (y : ℝ) : F (a*(1+y)) = chopped (blow a) e 0 y / a^2 := by
    unfold F chopped blow
    rw [show a*(1+y)-a = a*y by ring, cut_scale ha, ← mul_div_assoc, sub_zero, add_zero, mul_one]
  have hh : (∫ y, F (a*(1+y))) = a⁻¹ * (∫ y, F y) := by
    rw [integral_add_left_eq_self (fun y => F (a*y)) 1, Measure.integral_comp_mul_left,
      abs_of_pos (inv_pos.mpr ha), smul_eq_mul]
  simp_rw [he, integral_div] at hh
  rw [trunc_eq, trunc_eq]
  change (∫ y, chopped (blow a) e 0 y) / π = a * ((∫ y, F y) / π)
  field_simp at hh ⊢
  linarith

lemma blow_meas (a : ℝ) : Measurable (blow a) := half_measurable.comp (by fun_prop :
    Measurable (fun t => a*(1+t)))

lemma blow_trunc (a : ℝ) {e : ℝ} (he : 0 < e) :
    truncatedOperator (blow a) 0 e =
      (∫ t, if e < |t| then symKernel (blow a) 0 t else 0) / (2*π) := by
  let F := chopped (blow a) e 0
  have hi : Integrable F := cut_factor he 0 (measurable_const.sub (blow_meas a))
    (M := waveMax + waveMax) (fun y => (abs_sub _ _).trans
      (add_le_add (waveMax_bound _) (waveMax_bound _)))
  have he (t : ℝ) : (if e < |t| then symKernel (blow a) 0 t else 0) = F t + F (-t) := by
    simp only [F, chopped, sub_zero, abs_neg, neg_sq, symKernel, delta, zero_add, cut]
    split <;> ring
  rw [trunc_eq]
  simp_rw [he]
  have hi' : Integrable (fun t => F (-t)) := hi.comp_neg
  rw [integral_add hi hi', integral_neg_eq_self]
  unfold F
  ring

def blowRoof (t : ℝ) := (Icc (-(1/2):ℝ) (1/2)).indicator (fun _ => (10:ℝ)) t +
  4*waveMax * cut (1/2) t

lemma blowRoof_int : Integrable blowRoof := by
  have hi : IntegrableOn (fun _ : ℝ => (10:ℝ)) (Icc (-(1/2):ℝ) (1/2)) :=
    integrableOn_const (by simp)
  exact (hi.integrable_indicator measurableSet_Icc).add
    ((cut_int (by norm_num : (0:ℝ)<1/2)).const_mul _)

lemma blowRoof_bound {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (t : ℝ) :
    ‖symKernel (blow a) 0 t‖ ≤ blowRoof t := by
  rw [blowRoof, Real.norm_eq_abs, symKernel, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t^2)⁻¹)]
  by_cases ht : |t| ≤ 1/2
  · rw [indicator_of_mem (show t ∈ Icc (-(1/2):ℝ) (1/2) from abs_le.mp ht)]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (mul_nonneg (by norm_num) waveMax_pos.le) (cut_pos _ _))
    by_cases hz : t = 0
    · simp [hz]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact blow_delta ha ha' ht
  · rw [indicator_of_notMem (show t ∉ Icc (-(1/2):ℝ) (1/2) from fun h => ht (abs_le.mpr h)), zero_add, cut, if_pos (lt_of_not_ge ht)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold delta
    refine (abs_add_le _ _).trans ?_
    have hh (x : ℝ) : |blow a 0-blow a x| ≤ waveMax + waveMax :=
      (abs_sub _ _).trans (add_le_add (waveMax_bound _) (waveMax_bound _))
    linarith [hh (0+t),hh (0+ -t)]

lemma blow_pv (h : HalfEquation) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    principal (blow a) 0 = a * halfWave a := by
  have ht : Tendsto (fun e => a * e) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using! ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
        (s := Ioi 0))).const_mul a)
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact mul_pos ha he
  have he : Tendsto (truncatedOperator (blow a) 0) (𝓝[>] 0) (𝓝 (a * halfWave a)) :=
    (((h a ha).comp ht).const_mul a).congr' (Eventually.of_forall fun e => (blow_scale ha e).symm)
  let F := fun (e t : ℝ) => if e < |t| then symKernel (blow a) 0 t else 0
  have hl : Tendsto (fun e => ∫ t, F e t) (𝓝[>] 0) (𝓝 (∫ t, symKernel (blow a) 0 t)) := by
    apply tendsto_integral_filter_of_dominated_convergence blowRoof _ _ blowRoof_int
    · filter_upwards with t
      apply tendsto_const_nhds.congr'
      by_cases hz : t = 0
      · filter_upwards with e
        simp [hz, F, symKernel]
      filter_upwards [(eventually_lt_nhds (abs_pos.mpr hz)).filter_mono nhdsWithin_le_nhds] with e he'
      simp [F, he']
    · have hm := blow_meas a
      refine Eventually.of_forall fun e => Measurable.aestronglyMeasurable ?_
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id.abs)
        (by unfold symKernel delta; fun_prop) measurable_const
    · refine Eventually.of_forall fun e => ae_of_all _ fun t => ?_
      apply le_trans _ (blowRoof_bound ha ha' t)
      unfold F
      split <;> simp
  refine tendsto_nhds_unique ?_ he
  apply (hl.div_const (2*π)).congr'
  filter_upwards [self_mem_nhdsWithin] with e he'
  exact (blow_trunc a he').symm

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

def jump := sin (π/8) - correction 0
def jumpStep (t : ℝ) : ℝ := if -1 < t then 1 else 0

lemma jump_positive : 0 < ∫ t, symKernel jumpStep 0 t := by
  have hb (t : ℝ) : 0 ≤ delta jumpStep 0 t ∧ delta jumpStep 0 t ≤ 2 := by
    simp only [delta, jumpStep]
    split_ifs <;> constructor <;> linarith
  have hn (t : ℝ) : 0 ≤ symKernel jumpStep 0 t :=
    mul_nonneg (hb _).1 (by positivity)
  have hi : Integrable (symKernel jumpStep 0) := by
    apply ((cut_int (by norm_num : (0:ℝ)<1/2)).const_mul 2).mono'
    · have hm : Measurable jumpStep :=
        Measurable.ite (measurableSet_lt measurable_const measurable_id)
          measurable_const measurable_const
      apply Measurable.aestronglyMeasurable
      unfold symKernel delta
      fun_prop
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (hn _), symKernel, cut]
    split
    · exact mul_le_mul_of_nonneg_right (hb _).2 (by positivity)
    next h =>
      have hh := abs_le.mp (le_of_not_gt h)
      have he : delta jumpStep 0 t = 0 := by
        simp [delta, jumpStep, show -1 < t by linarith, show -1 < -t by linarith]
      rw [he, zero_mul, mul_zero]
  rw [integral_pos_iff_support_of_nonneg hn hi]
  have hs : Ioi (1:ℝ) ⊆ Function.support (symKernel jumpStep 0) := by
    intro t ht
    have hp : 1 < t := ht
    have he : delta jumpStep 0 t = 1 := by
      simp [delta, jumpStep, show -1 < t by linarith, show ¬ -1 < -t by linarith]
    change symKernel jumpStep 0 t ≠ 0
    have : 0 < t := by linarith
    rw [symKernel, he]
    positivity
  exact lt_of_lt_of_le (by simp [Real.volume_Ioi] : 0 < volume (Ioi (1:ℝ))) (measure_mono hs)

lemma blow_limit (t : ℝ) :
    Tendsto (fun a => blow a t) (𝓝[>] 0) (𝓝 (jump * jumpStep t)) := by
  by_cases ht : -1 < t
  · have hh : Tendsto (fun a : ℝ => a*(1+t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using! ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
        (s := Ioi 0))).mul_const (1+t))
    have hi : Tendsto (fun a : ℝ => a*(1+t)) (𝓝[>] 0) (𝓝[≥] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hh, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact mul_nonneg (le_of_lt (show 0 < a from ha)) (by linarith : 0 ≤ 1+t)
    have hv := (correction_cont 0 (show (0:ℝ) ∈ Ici 0 from by simp)).tendsto.comp hi
    have he := (Real.continuous_sin.continuousAt.tendsto.comp (hh.add_const (π/8))).sub hv
    rw [zero_add] at he
    rw [jumpStep, if_pos ht, mul_one]
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (if_pos (mul_pos (show 0 < a from ha) (show 0 < 1+t by linarith)) :
      halfWave (a*(1+t)) = _).symm
  · rw [jumpStep, if_neg ht, mul_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hl : a*(1+t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (show 0 < a from ha)) (by linarith)
    simp [blow, halfWave, hl.not_gt]

lemma trace_of_half (h : HalfEquation) : TraceMatch := by
  have ht : Tendsto (fun a => ∫ t, symKernel (blow a) 0 t) (𝓝[>] 0)
      (𝓝 (∫ t, jump * symKernel jumpStep 0 t)) := by
    apply tendsto_integral_filter_of_dominated_convergence blowRoof
    · refine Eventually.of_forall fun a => Measurable.aestronglyMeasurable ?_
      have hm := blow_meas a
      unfold symKernel delta
      fun_prop
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with a ha ha'
      exact ae_of_all _ (blowRoof_bound (show 0 < a from ha) (le_of_lt ha'))
    · exact blowRoof_int
    · filter_upwards with t
      have hv := (((blow_limit 0).sub (blow_limit (0+t))).add
        ((blow_limit 0).sub (blow_limit (0+ -t)))).mul_const (t^2)⁻¹
      unfold symKernel delta
      convert! hv using 2
      ring
  rw [integral_const_mul] at ht
  have hp : Tendsto (fun a : ℝ => principal (blow a) 0) (𝓝[>] 0) (𝓝 0) := by
    have hv := (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
      (s := Ioi 0))).mul (blow_limit 0)
    rw [zero_mul] at hv
    refine hv.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with a ha ha'
    simp only [blow, add_zero, mul_one, id_eq, blow_pv h (show 0 < a from ha) (le_of_lt ha')]
  have hz := tendsto_nhds_unique (ht.div_const (2*π)) hp
  have he := (mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (by positivity))).resolve_right
    jump_positive.ne'
  exact (sub_eq_zero.mp he).symm

theorem of_half_equation (h : HalfEquation) : type_of% @OMA.S_mo_433746.main :=
  of_half (trace_of_half h) h

end HalfInterval
end
end

section
open MeasureTheory Filter Set Complex
open scoped Topology
noncomputable section
namespace HalfInterval
open OMA.S_mo_433746

lemma half_trunc (x : ℝ) {e : ℝ} (he : 0 < e) :
    truncatedOperator halfWave x e =
      (∫ t, if e < |t| then symKernel halfWave x t else 0) / (2*Real.pi) := by
  let f := fun t => (halfWave x - halfWave (x+t)) * cut e t
  have hf : Integrable f := by
    apply ((cut_int he).const_mul (waveMax+waveMax)).mono'
    · exact ((measurable_const.sub (half_measurable.comp (measurable_const.add
        measurable_id))).mul (cut_meas e)).aestronglyMeasurable
    · filter_upwards with t
      unfold f; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cut_pos _ _)]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
        (add_le_add (waveMax_bound _) (waveMax_bound _))) (cut_pos _ _)
  have eq (t : ℝ) : (if e < |t| then symKernel halfWave x t else 0) = f t + f (-t) := by
    simp only [symKernel, delta, f, cut, abs_neg, neg_sq]
    split <;> ring
  rw [trunc_eq, ← integral_add_left_eq_self (chopped halfWave e x) x]
  simp_rw [eq]
  rw [integral_add hf hf.comp_neg, integral_neg_eq_self]
  simp only [f, chopped, add_sub_cancel_left]
  ring

theorem half_of_upper {F : ℂ → ℂ} (h : SplitHol F) (hd : DifferentiableOn ℂ F east)
    {M : ℝ} (hb : ∀ z ∈ sky, ‖F z‖ ≤ M) (he : ∀ s : ℝ, (F s).re = halfWave s)
    (hn : ∀ x : ℝ, 0 < x → (deriv F x).im = halfWave x) : HalfEquation := by
  intro x hx
  obtain ⟨hi,hz⟩ := pair_zero h hd hx hb
  let g := fun t : ℝ => 2 * (deriv F x).im * (1+t^2)⁻¹ - (polePair F x t + polePair F x (-t))
  have hr := integrable_inv_one_add_sq.const_mul (2 * (deriv F x).im)
  have hg : Integrable g := hr.sub (hi.add hi.comp_neg)
  have hi' : Integrable (fun t => polePair F x (-t)) := hi.comp_neg
  have he' : (∫ t, g t) / (2*Real.pi) = halfWave x := by
    unfold g
    have hi2 : Integrable (fun t => polePair F x t + polePair F x (-t)) := hi.add hi'
    rw [integral_sub hr hi2, integral_add hi hi', integral_neg_eq_self,
      hz, integral_const_mul, integral_univ_inv_one_add_sq, hn x hx]
    field_simp [Real.pi_ne_zero]
    ring
  let G := fun e => {t : ℝ | e < |t|}.indicator g
  have hl : Tendsto (fun e => ∫ t, G e t) (𝓝[>] 0) (𝓝 (∫ t, g t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖g t‖)
    · exact Eventually.of_forall fun e => hg.aestronglyMeasurable.indicator
        (measurableSet_lt measurable_const measurable_id.abs)
    · exact Eventually.of_forall fun e => ae_of_all _ fun t => norm_indicator_le_norm_self _ _
    · exact hg.norm
    · filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff]] with t ht
      apply tendsto_const_nhds.congr'
      filter_upwards [(eventually_lt_nhds (abs_pos.mpr ht)).filter_mono nhdsWithin_le_nhds] with e he
      exact (indicator_of_mem (show t ∈ {t : ℝ | e < |t|} from he) g).symm
  rw [← he']
  refine (hl.div_const _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he'
  rw [half_trunc x he']
  congr 1
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff]] with t ht
  simp [G, indicator, pair_sym he ht, g]

end HalfInterval
end
end

section
open MeasureTheory Filter Set Complex
open scoped Topology Real
noncomputable section
namespace HalfInterval

def band := {z : ℂ | z.im ∈ Ioo (-π) π}

lemma open_band : IsOpen band := isOpen_Ioo.preimage continuous_im

lemma band_zero : (0 : ℂ) ∈ band := ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩

lemma band_row {f : ℂ → ℂ} (h : ContinuousOn f band)
    {y : ℝ} (hy : y ∈ Ioo (-π) π) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => f (t+y*I)) volume a b := by
  apply Continuous.intervalIntegrable
  exact h.comp_continuous (by fun_prop) (by intro x; simpa [band])

lemma band_col {f : ℂ → ℂ} (h : ContinuousOn f band) (x : ℝ)
    {a b : ℝ} (ha : a ∈ Ioo (-π) π) (hb : b ∈ Ioo (-π) π) :
    IntervalIntegrable (fun t : ℝ => f (x+t*I)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply h.comp (by fun_prop)
  intro y hy
  simpa [band] using ordConnected_Ioo.uIcc_subset ha hb hy

lemma band_wedge {f : ℂ → ℂ} (h : DifferentiableOn ℂ f band)
    {z w : ℂ} (hz : z ∈ band) (hw : w ∈ band) :
    wedgeIntegral 0 w f - wedgeIntegral 0 z f = wedgeIntegral z w f := by
  have he := integral_boundary_rect_eq_zero_of_differentiableOn f
    (⟨z.re,0⟩ : ℂ) (⟨w.re,z.im⟩ : ℂ) (h.mono fun y hy =>
      ordConnected_Ioo.uIcc_subset (show (0:ℂ) ∈ band from band_zero) hz hy.2)
  have hr := band_row h.continuousOn (show (0:ℂ) ∈ band from band_zero) 0
  have hc {b : ℝ} (hb : b ∈ Ioo (-π) π) := band_col h.continuousOn w.re (show (0:ℂ) ∈ band from band_zero) hb
  unfold wedgeIntegral
  rw [zero_re, add_sub_add_comm, ← smul_sub, intervalIntegral.integral_interval_sub_left (hr w.re) (hr z.re)]
  have hu := intervalIntegral.integral_interval_sub_left (hc hw) (hc hz)
  simp only [smul_eq_mul,zero_im] at he hu ⊢
  rw [← hu]
  linear_combination he

lemma band_primitive {f : ℂ → ℂ} (h : DifferentiableOn ℂ f band)
    {z : ℂ} (hz : z ∈ band) :
    HasDerivAt (fun w => wedgeIntegral 0 w f) (f z) z := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp open_band z hz
  have hv := h.mono hb
  have hd := hv.isConservativeOn.hasDerivAt_wedgeIntegral hv.continuousOn
    (Metric.mem_ball_self hr)
  apply (hd.add_const (wedgeIntegral 0 z f)).congr_of_eventuallyEq
  filter_upwards [open_band.mem_nhds hz] with w hw
  exact sub_eq_iff_eq_add.mp (band_wedge h hz hw)

def spine (z : ℂ) := (dslope sinh 0 z)⁻¹

lemma spine_eval {z : ℂ} (hz : z ≠ 0) : spine z = z / sinh z := by
  rw [spine, dslope_of_ne _ hz, slope_def_field, sinh_zero, sub_zero, sub_zero, inv_div]

lemma band_sinh {z : ℂ} (hz : z ∈ band) (hn : z ≠ 0) : sinh z ≠ 0 := by
  intro he
  obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp (show sin (z*I) = 0 by rw [sin_mul_I, he, zero_mul])
  have hh := congrArg re hk
  simp at hh
  have h0 : -1 < (k:ℝ) ∧ (k:ℝ) < 1 := by
    constructor
    · apply (mul_lt_mul_iff_left₀ Real.pi_pos).mp
      linarith [hz.2]
    · apply (mul_lt_mul_iff_left₀ Real.pi_pos).mp
      linarith [hz.1]
  have hi : -1 < k ∧ k < 1 := by exact_mod_cast h0
  have : k = 0 := by omega
  simp [this, hn] at hk

lemma spine_hol : DifferentiableOn ℂ spine band := by
  apply ((differentiableOn_dslope (open_band.mem_nhds band_zero)).mpr
    differentiable_sinh.differentiableOn).inv
  intro z hz
  by_cases hn : z = 0
  · simp [hn, dslope_same, Complex.deriv_sinh]
  rw [dslope_of_ne _ hn, slope_def_field, sinh_zero, sub_zero, sub_zero]
  exact div_ne_zero (band_sinh hz hn) hn

def core (z : ℂ) := wedgeIntegral 0 z spine

lemma core_deriv {z : ℂ} (hz : z ∈ band) : HasDerivAt core (spine z) z :=
  band_primitive spine_hol hz

end HalfInterval
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology ComplexConjugate
noncomputable section
namespace HalfInterval

lemma logP_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt logPrimitive (-log t * (1+t^2)⁻¹) t := by
  apply intervalIntegral.integral_hasDerivAt_right
  · apply (intervalIntegral.intervalIntegrable_log' (a := 0) (b := t)).neg.mul_continuousOn
    exact (show Continuous (fun u : ℝ => (1+u^2)⁻¹) by fun_prop (disch := intro x; positivity)).continuousOn
  · exact (show Measurable (fun u : ℝ => -log u * (1+u^2)⁻¹) by fun_prop).stronglyMeasurable.stronglyMeasurableAtFilter
  · fun_prop (disch := positivity)

lemma logP_flip {t : ℝ} (ht : 0 < t) : logPrimitive t⁻¹ = logPrimitive t := by
  have hh (x : ℝ) (hx : 0 < x) : HasDerivAt (fun u : ℝ => logPrimitive u⁻¹)
      (-log x * (1+x^2)⁻¹) x := by
    convert! (logP_deriv (inv_pos.mpr hx)).comp x (hasDerivAt_inv hx.ne') using 1
    rw [log_inv]
    field_simp
    ring
  apply isOpen_Ioi.eqOn_of_deriv_eq (f := fun u : ℝ => logPrimitive u⁻¹) (g := logPrimitive)
    isPreconnected_Ioi (fun x hx => (hh x hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (logP_deriv hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hh x hx).deriv.trans (logP_deriv hx).deriv.symm)
    (show (1:ℝ) ∈ Ioi 0 from (zero_lt_one : (0:ℝ) < 1)) (by simp) ht

lemma phase_simple {t : ℝ} (ht : 0 < t) :
    phaseIntegral t = log (1+t^2) / 4 + logPrimitive t / π := by
  rw [phaseIntegral]
  rcases min_choice t t⁻¹ with he|he <;> rw [he]
  rw [logP_flip ht]

def ridge (q : ℝ) : ℂ := q + (π:ℂ)/2*Complex.I

lemma ridge_band (q : ℝ) : ridge q ∈ band := by
  simp [ridge,band]
  constructor <;> linarith [pi_pos]

lemma ridge_exp (q : ℝ) : Complex.exp (ridge q) = exp q * Complex.I := by
  rw [ridge, Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.ofReal_exp]

def ledge (q : ℝ) : ℂ :=
  ↑(π * arctan (exp q)) + ↑(2 * logPrimitive (exp q)) * Complex.I

lemma ridge_spine (q : ℝ) :
    spine (ridge q) = ↑(π * (1/(1+exp q ^ 2) * exp q) : ℝ) +
      ↑((2:ℝ) * (-log (exp q) * (1+exp q ^ 2)⁻¹ * exp q)) * Complex.I := by
  have hn : ridge q ≠ 0 := by
    intro h
    have he := congrArg Complex.im h
    simp [ridge] at he
  rw [spine_eval hn, Complex.sinh, Complex.exp_neg, ridge_exp, log_exp, ridge]
  push_cast
  have hp : (1:ℂ) + ↑(exp q)^2 ≠ 0 := by exact_mod_cast (by positivity : (1:ℝ)+exp q^2 ≠ 0)
  have ht : (exp q:ℂ) ≠ 0 := by exact_mod_cast (exp_pos q).ne'
  rw [mul_inv_rev, Complex.inv_I, show ∀ a : ℂ, a*Complex.I - -Complex.I*a⁻¹ =
      (1+a^2)*Complex.I/a from fun a => by
        by_cases ha : a = 0
        · simp [ha]
        field_simp
        ring]
  field_simp
  ring_nf
  simp [Complex.I_sq]

lemma ledge_deriv (q : ℝ) : HasDerivAt ledge (spine (ridge q)) q := by
  rw [ridge_spine]
  exact (((hasDerivAt_exp q).arctan.const_mul π).ofReal_comp).add
    ((((logP_deriv (exp_pos q)).comp q (hasDerivAt_exp q)).const_mul 2).ofReal_comp.mul_const _)

lemma core_top (q : ℝ) :
    core (ridge q) = ledge q + (core (ridge 0) - ledge 0) := by
  have ha := band_wedge spine_hol (ridge_band 0) (ridge_band q)
  simp [ridge, Complex.wedgeIntegral] at ha
  have hi : IntervalIntegrable (fun t => spine (ridge t)) volume 0 q :=
    Continuous.intervalIntegrable
      (spine_hol.continuousOn.comp_continuous (by unfold ridge; fun_prop) ridge_band) _ _
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => ledge_deriv x) hi
  unfold core ridge Complex.wedgeIntegral
  unfold ridge at ht
  simp
  linear_combination ha + ht

end HalfInterval
end
end

section
open MeasureTheory Filter Set Complex
open scoped Topology Real ComplexConjugate
noncomputable section
namespace HalfInterval

lemma spine_real (x : ℝ) : (spine x).im = 0 := by
  by_cases hx : x = 0
  · simp [hx, spine, dslope_same, Complex.deriv_sinh]
  rw [spine_eval (by exact_mod_cast hx), ← ofReal_sinh, ← ofReal_div, ofReal_im]

lemma core_real (q : ℝ) : (core q).im = 0 := by
  have he (x : ℝ) : spine x = ↑(spine x).re := by apply Complex.ext <;> simp [spine_real]
  simp [core, wedgeIntegral]
  rw [intervalIntegral.integral_congr (g := fun t : ℝ => ↑(spine t).re)
    (fun t _ => he t), intervalIntegral.integral_ofReal, ofReal_im]

lemma spine_vertical (t : ℝ) : (spine (t*I)).im = 0 := by
  by_cases ht : t = 0
  · simp [ht, spine, dslope_same, Complex.deriv_sinh]
  rw [spine_eval (by simp [ht]), sinh_mul_I, mul_div_mul_right _ _ I_ne_zero,
    ← ofReal_sin, ← ofReal_div, ofReal_im]

lemma core_axis : (core (ridge 0)).re = 0 := by
  have he (t : ℝ) : spine (t*I) = ↑(spine (t*I)).re := by apply Complex.ext <;> simp [spine_vertical]
  simp [core,ridge,wedgeIntegral]
  rw [intervalIntegral.integral_congr (g := fun t : ℝ => ↑(spine (t*I)).re)
    (fun t _ => he t), intervalIntegral.integral_ofReal, ofReal_im]

lemma spine_size {q t : ℝ} (hq : 1 ≤ |q|) (ht : |t| ≤ π) :
    ‖spine (q+t*I)‖ ≤ (|q|+π) * (4 * Real.exp (-|q|)) := by
  have hn : (q:ℂ)+t*I ≠ 0 := by
    intro h
    have he := congrArg re h
    simp at he
    norm_num [he] at hq
  have ha : ‖(q:ℂ)+t*I‖ ≤ |q|+π := by
    apply (norm_add_le _ _).trans
    simpa using ht
  have hb : Real.exp |q| / 4 ≤ ‖sinh (q+t*I)‖ := by
    rw [sinh, norm_div, Complex.norm_ofNat]
    have h1 := norm_sub_norm_le (exp (q+t*I)) (exp (-(q+t*I)))
    have h2 := norm_sub_norm_le (exp (-(q+t*I))) (exp (q+t*I))
    rw [norm_sub_rev] at h2
    simp only [norm_exp, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, neg_re] at h1 h2
    have hm := Real.add_one_le_exp |q|
    have hl := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg q))
    rcases le_total 0 q with h|h
    · rw [abs_of_nonneg h] at hq hm hl ⊢
      linarith
    · rw [abs_of_nonpos h] at hq hm hl ⊢
      rw [neg_neg] at hl
      linarith
  rw [spine_eval hn, norm_div, Real.exp_neg, show (|q|+π) * (4 * (Real.exp |q|)⁻¹) = (|q|+π) / (Real.exp |q| / 4) by ring] 
  gcongr

def bandRoof (r : ℝ) := (r+π) * (4 * Real.exp (-r)) * π

lemma core_size {q t : ℝ} (hq : 1 ≤ |q|) (ht : |t| ≤ π/2) :
    |(core (q+t*I)).im| ≤ bandRoof |q| := by
  have he : core (q+t*I) = core q + I * ∫ y : ℝ in 0..t, spine (q+y*I) := by
    simp [core,wedgeIntegral]
  rw [he, add_im, core_real, zero_add, I_mul_im]
  apply (abs_re_le_norm _).trans
  have hb (y : ℝ) (hy : y ∈ uIoc 0 t) : ‖spine (q+y*I)‖ ≤ (|q|+π)*(4*Real.exp (-|q|)) := by
    apply spine_size hq
    apply abs_le.mpr
    exact ordConnected_Icc.uIcc_subset (show (0:ℝ) ∈ Icc (-π) π by
      constructor <;> linarith [Real.pi_pos]) (abs_le.mp (by linarith [Real.pi_pos] : |t| ≤ π))
      (uIoc_subset_uIcc hy)
  apply (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.pi_pos]) (by positivity)

lemma roof_vanish : Tendsto bandRoof atTop (𝓝 0) := by
  have he := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul π)
  unfold bandRoof
  simpa only [pow_one, pow_zero, one_mul, mul_zero, add_zero, zero_mul,
    mul_left_comm, mul_assoc, add_mul, mul_comm, mul_add] using (he.const_mul 4).mul_const π

end HalfInterval
end
end

section
open MeasureTheory Filter Set Complex
open scoped Topology Real ComplexConjugate
noncomputable section
namespace HalfInterval

lemma core_im_top (q : ℝ) : (core (ridge q)).im = 2 * logPrimitive (Real.exp q) := by
  have hv : Tendsto (fun r : ℝ => (core (ridge (-r))).im) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ roof_vanish
    filter_upwards [eventually_ge_atTop 1] with r hr
    have h := core_size (q := -r) (t := π/2) (by rw [abs_neg]; exact hr.trans (le_abs_self _))
      (le_of_eq (abs_of_pos (by positivity)))
    simpa [ridge, abs_of_pos (show 0 < r by linarith)] using h
  have hl : Tendsto (fun r : ℝ => 2 * logPrimitive (Real.exp (-r))) atTop (𝓝 0) := by
    have ht := logPrimitive_continuous.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    simpa [logPrimitive, Function.comp_def] using ht.const_mul 2
  have he : ∀ a : ℝ, (core (ridge a)).im = 2 * logPrimitive (Real.exp a) +
      (core (ridge 0) - ledge 0).im := by
    intro a
    rw [core_top a, add_im]
    simp [-ofReal_arctan,ledge]
  have hz := tendsto_nhds_unique hv ((hl.add_const (core (ridge 0)-ledge 0).im).congr'
    (Eventually.of_forall fun r => (he (-r)).symm))
  rw [zero_add] at hz
  rw [he, ← hz, add_zero]

lemma core_re_top (q : ℝ) : (core (ridge q)).re =
    π * Real.arctan (Real.exp q) - π * (π/4) := by
  rw [core_top q, add_re, sub_re, core_axis]
  simp [-ofReal_arctan,ledge, Real.arctan_one, sub_eq_add_neg]

def bandLog (z : ℂ) :=
  -log (1 + exp z) / 2 + I * core z / (↑(2*π : ℝ)) + (π:ℂ)/8*I

def factorE (z : ℂ) := exp (bandLog z)

lemma arg_ridge (q : ℝ) : arg (1+exp (ridge q)) = Real.arctan (Real.exp q) := by
  have h := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (by simp [ridge_exp] : 0 < (1+exp (ridge q)).re)))
  simpa [tan_arg,ridge_exp,-ofReal_exp] using (Real.arctan_tan h.1 h.2).symm

lemma log_ridge (q : ℝ) : (log (1+exp (ridge q))).re = Real.log (1+Real.exp q ^ 2)/2 := by
  rw [log_re, norm_def, Real.log_sqrt (normSq_nonneg _)]
  simp [-ofReal_exp,ridge_exp,normSq_apply,sq]

lemma factor_top (q : ℝ) : factorE (ridge q) = ↑(Real.exp (-phaseIntegral (Real.exp q))) := by
  rw [factorE, ofReal_exp]
  congr 1
  apply Complex.ext
  · simp only [bandLog, add_re, div_ofReal_re, neg_re, I_mul_re, mul_I_re,
      ofReal_re, ofReal_im, log_ridge, core_im_top, phase_simple (Real.exp_pos q),
      div_ofNat_re, div_ofNat_im]
    field_simp
    ring
  · simp only [bandLog, add_im, div_ofReal_im, neg_im, I_mul_im, mul_I_im,
      ofReal_im, ofReal_re, log_im, arg_ridge, core_re_top, div_ofNat_re, div_ofNat_im]
    field_simp
    ring

lemma core_zero : core 0 = 0 := by simp [core,wedgeIntegral]

lemma factor_center : factorE 0 = (↑(√2):ℂ)⁻¹ * exp ((π:ℂ)/8*I) := by
  have h : exp (-log (1+exp 0) / 2) = (↑(√2):ℂ)⁻¹ := by
    rw [exp_zero, one_add_one_eq_two, neg_div, exp_neg, ← ofReal_ofNat (n := 2),
      ← ofReal_log (by norm_num), ← ofReal_div,
      ← Real.log_sqrt (by norm_num), ← ofReal_exp, Real.exp_log (by positivity)]
  rw [factorE, bandLog, core_zero, mul_zero, zero_div, add_zero, exp_add, h]

end HalfInterval
end
end

section
open MeasureTheory Filter Set Complex
open scoped Topology Real ComplexConjugate
noncomputable section
namespace HalfInterval

lemma spine_conj (z : ℂ) : spine (conj z) = conj (spine z) := by
  by_cases hz : z = 0
  · simp [hz, spine, dslope_same, Complex.deriv_sinh]
  rw [spine_eval hz, spine_eval (by simpa), sinh_conj, map_div₀]

lemma core_conj (z : ℂ) : core (conj z) = conj (core z) := by
  have ha (t : ℝ) : conj (spine t) = spine t := by rw [← spine_conj, conj_ofReal]
  have hb (t : ℝ) : conj (spine (z.re+t*I)) = spine (z.re+ ↑(-t)*I) := by
    rw [← spine_conj, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I, mul_neg,
      ofReal_neg, neg_mul]
  have hi (a b : ℝ) (f : ℝ → ℂ) : conj (∫ x in a..b, f x) = ∫ x in a..b, conj (f x) := by
    simp only [intervalIntegral, integral_conj, map_sub]
  simp only [core,wedgeIntegral,zero_re,zero_im,conj_re,conj_im, ofReal_zero,zero_mul,add_zero,
    smul_eq_mul,map_add,map_mul,hi,ha,hb,conj_I]
  rw [intervalIntegral.integral_comp_neg (fun t : ℝ => spine (z.re+t*I)), neg_zero,
    intervalIntegral.integral_symm (-z.im) 0]
  ring

lemma factor_bottom (q : ℝ) :
    factorE (conj (ridge q)) * ↑(Real.exp (-phaseIntegral (Real.exp q))) =
      (1 - ↑(Real.exp q)*I)⁻¹ := by
  have he := congrArg (fun x : ℂ => conj x) (factor_top q)
  simp only [conj_ofReal] at he
  have hp := abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (by simp [ridge_exp] : 0 < (1+exp (ridge q)).re))
  have hn : arg (1+exp (ridge q)) ≠ π := by linarith [(abs_lt.mp hp).2, Real.pi_pos]
  have hn' : (1:ℂ) - ↑(Real.exp q)*I ≠ 0 := by
    intro h
    have := congrArg re h
    simp [-ofReal_exp] at this
  rw [← he, factorE, factorE, ← exp_conj, ← exp_add, bandLog, bandLog, core_conj,
    exp_conj, show 1 + conj (exp (ridge q)) = conj (1+exp (ridge q)) by simp,
    log_conj _ hn, map_add, map_add, map_div₀, map_neg, map_div₀, map_mul, map_mul,
    map_div₀, conj_I, conj_ofReal, conj_ofReal, map_ofNat, map_ofNat]
  rw [← exp_log hn', ← exp_neg]
  congr 1
  rw [← log_conj _ hn, map_add, map_one, ridge_exp, map_mul, conj_I, conj_ofReal, mul_neg,
    ← sub_eq_add_neg]
  ring

lemma factor_hol {z : ℂ} (hz : |z.im| ≤ π/2) : DifferentiableAt ℂ factorE z := by
  have hi : z ∈ band := by
    have hh := abs_le.mp hz
    constructor <;> linarith [Real.pi_pos]
  have hp : 1+exp z ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    rw [add_re,one_re,exp_re]
    have hh := abs_le.mp hz
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Real.exp_pos _).le
      (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hh.2))
  have hc := (core_deriv hi).differentiableAt
  unfold factorE bandLog
  fun_prop (disch := assumption)

end HalfInterval
end
end

section
open MeasureTheory Filter Set Complex
open scoped Topology Real ComplexConjugate
noncomputable section
namespace HalfInterval

def ray (z : ℂ) := exp z / (exp z - 1) * factorE z
def hook (z : ℂ) := exp z / (exp z - 1) * (2 / (1 + exp z))

lemma pos_band {z : ℂ} (hz : |z.im| ≤ π/2) : 0 ≤ (exp z).re := by
  rw [exp_re]
  exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc (abs_le.mp hz))

lemma band_large {z : ℂ} (hz : |z.im| ≤ π/2) :
    Real.exp (max z.re 0) ≤ ‖1 + exp z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [add_comm, Complex.sq_norm, normSq_add, normSq_one, map_one, mul_one, normSq_eq_norm_sq,
    norm_exp]
  rcases le_total z.re 0 with h|h
  · rw [max_eq_right h, Real.exp_zero]
    nlinarith [pos_band hz, sq_nonneg (Real.exp z.re)]
  rw [max_eq_left h]
  linarith [pos_band hz]

lemma ray_ratio {z : ℂ} (hz : 1 ≤ |z.re|) :
    ‖exp z / (exp z - 1)‖ ≤ 2 * Real.exp (min z.re 0) := by
  have hh : Real.exp (max z.re 0) / 2 ≤ ‖exp z - 1‖ := by
    have hv := Real.add_one_le_exp |z.re|
    rcases le_total z.re 0 with h|h
    · rw [max_eq_right h, Real.exp_zero, norm_sub_rev]
      rw [abs_of_nonpos h, Real.exp_neg] at hv
      have hp := (le_inv_comm₀ (by norm_num : (0:ℝ)<2) (Real.exp_pos z.re)).mp
        (show 2 ≤ (Real.exp z.re)⁻¹ by rw [abs_of_nonpos h] at hz; linarith)
      apply le_trans _ (norm_sub_norm_le 1 (exp z))
      rw [norm_exp, norm_one]
      linarith
    rw [abs_of_nonneg h] at hv hz
    apply le_trans _ (norm_sub_norm_le (exp z) 1)
    rw [max_eq_left h,norm_exp,norm_one]
    linarith
  rw [norm_div,norm_exp]
  apply (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hh).trans
  rw [div_le_iff₀ (by positivity), show ∀ a b : ℝ, 2 * a * (b/2) = a*b by intros; ring,
    ← Real.exp_add, min_add_max, add_zero]

lemma factor_bound {z : ℂ} (hz : |z.im| ≤ π/2) (hi : |(core z).im| ≤ 1) :
    ‖factorE z‖ ≤ Real.exp 1 * Real.exp (-(max z.re 0)/2) := by
  have hh := band_large hz
  have hl := Real.log_le_log (Real.exp_pos _) hh
  rw [Real.log_exp] at hl
  have hp : -(core z).im / (2*π) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(abs_le.mp hi).1, Real.pi_gt_three]
  rw [factorE, norm_exp, ← Real.exp_add, Real.exp_le_exp]
  simp only [bandLog, add_re, div_ofReal_re, neg_re, I_mul_re, mul_I_re,
      ofReal_im, log_re, div_ofNat_re, div_ofNat_im]
  linarith

lemma ray_bound : ∀ᶠ r in atTop, ∀ z : ℂ, |z.re| = r → |z.im| ≤ π/2 →
    ‖ray z‖ ≤ 2 * Real.exp 1 * Real.exp (-r/2) ∧ ‖hook z‖ ≤ 4 * Real.exp (-r/2) := by
  filter_upwards [eventually_ge_atTop 1, roof_vanish.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1))]
    with r hr hr'
  intro z he hz
  subst r
  have hi := core_size hr hz
  rw [re_add_im] at hi
  have hl : min z.re 0 + -(max z.re 0)/2 ≤ -|z.re|/2 := by
    rcases le_total 0 z.re with h|h
    · rw [min_eq_right h,max_eq_left h, abs_of_nonneg h,zero_add]
    rw [min_eq_left h,max_eq_right h,abs_of_nonpos h]
    linarith
  have hh : ‖(2:ℂ)/(1+exp z)‖ ≤ 2 * Real.exp (-(max z.re 0)/2) := by
    rw [norm_div, Complex.norm_ofNat]
    apply (div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) (band_large hz)).trans
    rw [div_eq_mul_inv, ← Real.exp_neg]
    gcongr
    linarith [le_max_right z.re 0]
  constructor
  · rw [ray, norm_mul]
    apply (mul_le_mul (ray_ratio hr) (factor_bound hz (hi.trans hr')) (norm_nonneg _) (by positivity)).trans
    rw [mul_mul_mul_comm, ← Real.exp_add]
    gcongr
  rw [hook, norm_mul]
  apply (mul_le_mul (ray_ratio hr) hh (norm_nonneg _) (by positivity)).trans
  rw [mul_mul_mul_comm, ← Real.exp_add, show (2:ℝ)*2=4 by norm_num]
  gcongr

end HalfInterval
end
end

section
open MeasureTheory Filter Set Complex
open scoped Topology Real ComplexConjugate
noncomputable section
namespace HalfInterval

def sheet := {z : ℂ | |z.im| ≤ π/2}
def shade (y : ℝ) (z : ℂ) := exp (-y * exp z)
def massPole (y : ℝ) := factorE 0 * shade y 0
def balance (y : ℝ) (z : ℂ) := factorE z * shade y z - 2 / (1+exp z) * massPole y
def smoothRay (y : ℝ) (z : ℂ) := exp z / dslope exp 0 z * dslope (balance y) 0 z

lemma sheet_mem : sheet ∈ 𝓝 (0:ℂ) :=
  (continuous_im.abs.continuousAt).preimage_mem_nhds
    (ge_mem_nhds (by simp [Real.pi_pos] : |(0:ℂ).im| < π/2))

lemma sheet_ne {z : ℂ} (hz : z ∈ sheet) : 1 + exp z ≠ 0 :=
  norm_pos_iff.mp ((Real.exp_pos _).trans_le (band_large hz))

lemma sheet_ne_one {z : ℂ} (hz : z ∈ sheet) (hn : z ≠ 0) : exp z - 1 ≠ 0 := by
  intro he
  have h := abs_le.mp (show |z.im| ≤ π/2 from hz)
  exact hn (exp_inj_of_neg_pi_lt_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    band_zero.1 band_zero.2.le ((sub_eq_zero.mp he).trans exp_zero.symm))

lemma smooth_hol (y : ℝ) : DifferentiableOn ℂ (smoothRay y) sheet := by
  have hd : DifferentiableOn ℂ (balance y) sheet := by
    intro z hz
    have hf := factor_hol (z := z) hz
    have hn := sheet_ne hz
    unfold balance shade
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := assumption)
  apply DifferentiableOn.mul _ ((differentiableOn_dslope sheet_mem).mpr hd)
  apply differentiable_exp.differentiableOn.div
    ((differentiableOn_dslope sheet_mem).mpr differentiable_exp.differentiableOn)
  intro z hz
  by_cases hn : z = 0
  · simp [hn,dslope_same,Complex.deriv_exp]
  rw [dslope_of_ne _ hn, slope_def_field, exp_zero, sub_zero]
  exact div_ne_zero (sheet_ne_one hz hn) hn

lemma smooth_eq (y : ℝ) {z : ℂ} (hz : z ∈ sheet) (hn : z ≠ 0) :
    smoothRay y z = ray z * shade y z - hook z * massPole y := by
  have hb : balance y 0 = 0 := by simp [balance,massPole,one_add_one_eq_two]
  rw [smoothRay, dslope_of_ne _ hn, dslope_of_ne _ hn, slope_def_field, slope_def_field,
    exp_zero, hb, sub_zero, sub_zero, balance, ray, hook]
  field_simp [sheet_ne_one hz hn, sheet_ne hz]

lemma shade_le {y : ℝ} (hy : 0 ≤ y) {z : ℂ} (hz : z ∈ sheet) : ‖shade y z‖ ≤ 1 := by
  rw [shade,norm_exp,Real.exp_le_one_iff,neg_mul,neg_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact neg_nonpos.mpr (mul_nonneg hy (pos_band hz))

lemma smooth_tail {y : ℝ} (hy : 0 ≤ y) :
    ∀ᶠ r in atTop, ∀ z : ℂ, |z.re| = r → z ∈ sheet →
      ‖smoothRay y z‖ ≤ (2*Real.exp 1 + 4*‖massPole y‖) * Real.exp (-r/2) := by
  filter_upwards [ray_bound, eventually_gt_atTop 0] with r hr hp
  intro z he hz
  have hn : z ≠ 0 := by intro h; simp [h] at he; linarith
  rw [smooth_eq y hz hn,add_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul, mul_right_comm 4]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (shade_le hy hz)).trans (hr z he hz).1)
    (mul_le_mul_of_nonneg_right (hr z he hz).2 (norm_nonneg _))

end HalfInterval
end
end

section
open MeasureTheory Filter Set Complex
open scoped Topology Real ComplexConjugate
noncomputable section
namespace HalfInterval

lemma band_int {f : ℝ → ℂ} {C : ℝ} (hc : Continuous f)
    (hb : ∀ᶠ r in atTop, ∀ q : ℝ, |q| = r → ‖f q‖ ≤ C * Real.exp (-r/2)) :
    Integrable f := by
  obtain ⟨r,hr⟩ := eventually_atTop.1 hb
  let a := max r 0
  have ha : 0 ≤ a := le_max_right _ _
  have h1 : IntegrableOn f (Iic (-a)) := by
    apply ((integrableOn_exp_mul_Iic (by norm_num : (0:ℝ)<1/2) (-a)).const_mul C).mono'
      hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with q hq
    have hi : q ≤ -a := hq
    have he := hr (-q) (by linarith [show r ≤ a from le_max_left _ _]) q (abs_of_nonpos (by linarith))
    rwa [neg_neg, show q/2 = 1/2*q by ring] at he
  have h2 : IntegrableOn f (Ioi a) := by
    apply ((integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)/2<0) a).const_mul C).mono'
      hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    have hi : a < q := hq
    have he := hr q ((le_max_left _ _).trans hi.le) q (abs_of_nonneg (ha.trans hi.le))
    rwa [show -q/2 = -1/2*q by ring] at he
  rw [← integrableOn_univ]
  apply ((h1.union (hc.integrableOn_Icc (a := -a) (b := a))).union h2).mono_set
  intro q _
  simp only [mem_union,mem_Iic,mem_Icc,mem_Ioi]
  grind

lemma rim_mem (q : ℝ) : ridge q ∈ sheet ∧ conj (ridge q) ∈ sheet := by
  simp [ridge,sheet,map_ofNat,abs_of_pos (by positivity : (0:ℝ)<π/2)]

lemma rim_ne (q : ℝ) : ridge q ≠ 0 ∧ conj (ridge q) ≠ 0 := by
  have h : ridge q ≠ 0 := by intro he; have := congrArg im he; simp [ridge] at this
  simp [h]

lemma rim_int {f : ℝ → ℂ} (hc : Continuous f)
    (hm : ∀ q, f q ∈ sheet) (hn : ∀ q, f q ≠ 0) (he : ∀ q, (f q).re = q) :
    Integrable (fun q => ray (f q)) ∧ Integrable (fun q => hook (f q)) := by
  have ha : Continuous (fun q => exp (f q) / (exp (f q)-1)) := by
    fun_prop (disch := intro q; exact sheet_ne_one (hm q) (hn q))
  constructor
  · apply band_int (C := 2 * Real.exp 1)
    · exact ha.mul (continuous_iff_continuousAt.mpr fun q =>
        (factor_hol (z := f q) (hm q)).continuousAt.comp hc.continuousAt)
    filter_upwards [ray_bound] with r hr
    exact fun q h => (hr _ (by rw [he,h]) (hm q)).1
  apply band_int (C := 4)
  · apply ha.mul
    fun_prop (disch := intro q; exact sheet_ne (hm q))
  filter_upwards [ray_bound] with r hr
  exact fun q h => (hr _ (by rw [he,h]) (hm q)).2

def trough (q : ℝ) := conj (ridge q)

lemma upper_line : Integrable (fun q => ray (ridge q)) ∧ Integrable (fun q => hook (ridge q)) :=
  rim_int (by unfold ridge; fun_prop) (fun q => (rim_mem q).1) (fun q => (rim_ne q).1)
    (fun q => by simp [ridge])

lemma lower_line : Integrable (fun q => ray (trough q)) ∧ Integrable (fun q => hook (trough q)) :=
  rim_int (by unfold trough ridge; fun_prop) (fun q => (rim_mem q).2) (fun q => (rim_ne q).2)
    (fun q => by simp [trough,ridge,map_ofNat])

lemma smooth_int {y : ℝ} (hy : 0 ≤ y) {f : ℝ → ℂ} (hc : Continuous f)
    (hm : ∀ q, f q ∈ sheet) (he : ∀ q, (f q).re = q) :
    Integrable (fun q => smoothRay y (f q)) := by
  apply band_int ((smooth_hol y).continuousOn.comp_continuous hc hm)
    (C := 2*Real.exp 1 + 4*‖massPole y‖)
  filter_upwards [smooth_tail hy] with r hr
  exact fun q h => hr _ (by rw [he,h]) (hm q)

end HalfInterval
end
end

section
open MeasureTheory Filter Set Complex
open scoped Topology Real ComplexConjugate
noncomputable section
namespace HalfInterval

def post (y r : ℝ) := ∫ t : ℝ in -(π/2)..π/2, smoothRay y (r+t*I)

lemma post_zero {y : ℝ} (hy : 0 ≤ y) {f : ℝ → ℝ} (hf : ∀ᶠ r in atTop, |f r| = r) :
    Tendsto (fun r => post y (f r)) atTop (𝓝 0) := by
  let C := 2*Real.exp 1 + 4*‖massPole y‖
  have hl : Tendsto (fun r => C * Real.exp (-r/2) * π) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))
    simpa [Function.comp_def,neg_div] using (he.const_mul C).mul_const π
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hl
  filter_upwards [smooth_tail hy,hf] with r hr he
  have hb (t : ℝ) (ht : t ∈ uIoc (-(π/2)) (π/2)) :
      ‖smoothRay y (f r+t*I)‖ ≤ C * Real.exp (-r/2) := by
    apply hr
    · simpa
    rw [uIoc_of_le (by linarith [Real.pi_pos] : -(π/2) ≤ π/2)] at ht
    simpa [sheet] using abs_le.mpr (And.intro ht.1.le ht.2)
  simpa [post, show π/2 - -(π/2) = π by ring, abs_of_pos Real.pi_pos] using
    intervalIntegral.norm_integral_le_of_norm_le_const hb

lemma shift_rect (y r : ℝ) :
    (∫ t : ℝ in -r..r, smoothRay y (trough t)) -
    (∫ t : ℝ in -r..r, smoothRay y (ridge t)) +
      I * post y r - I * post y (-r) = 0 := by
  have he := integral_boundary_rect_eq_zero_of_differentiableOn (smoothRay y)
    ⟨-r,-(π/2)⟩ ⟨r,π/2⟩ ((smooth_hol y).mono (by
      intro z hz
      have hh : z.im ∈ uIcc (-(π/2)) (π/2) := hz.2
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hh
      exact abs_le.mpr hh))
  simpa [post,trough,ridge,map_ofNat] using he

lemma shift_line {y : ℝ} (hy : 0 ≤ y) :
    (∫ t, smoothRay y (trough t)) = ∫ t, smoothRay y (ridge t) := by
  have hu := smooth_int hy (f := ridge) (by unfold ridge; fun_prop)
    (fun q => (rim_mem q).1) (by intro q; simp [ridge])
  have hl := smooth_int hy (f := trough) (by unfold trough ridge; fun_prop)
    (fun q => (rim_mem q).2) (by intro q; simp [trough,ridge,map_ofNat])
  have ht := (intervalIntegral_tendsto_integral hl tendsto_neg_atTop_atBot tendsto_id).sub
    (intervalIntegral_tendsto_integral hu tendsto_neg_atTop_atBot tendsto_id)
  have ha := post_zero hy (f := id) ((eventually_ge_atTop 0).mono fun _ h => abs_of_nonneg h)
  have hb := post_zero hy (f := Neg.neg) ((eventually_ge_atTop 0).mono fun _ h =>
    (abs_neg _).trans (abs_of_nonneg h))
  have hh := (ht.add (ha.const_mul I)).sub (hb.const_mul I)
  have hz := tendsto_nhds_unique (hh.congr' (Eventually.of_forall (shift_rect y))) tendsto_const_nhds
  simpa [sub_eq_zero] using hz

end HalfInterval
end
end

section
open MeasureTheory Filter Set Complex
open scoped Topology Real
noncomputable section
namespace HalfInterval

def pulse (a : ℝ → ℂ) (z : ℂ) (q : ℝ) :=
  a q * exp (-z * ↑(Real.exp q))
def beam (a : ℝ → ℂ) (z : ℂ) := ∫ q, pulse a z q
def pulseD (a : ℝ → ℂ) (z : ℂ) (q : ℝ) :=
  pulse a z q * -↑(Real.exp q)

variable {a : ℝ → ℂ} {z : ℂ}

lemma pulse_size (a : ℝ → ℂ) (z : ℂ) (q : ℝ) :
    ‖pulse a z q‖ = ‖a q‖ * Real.exp (-(z.re * Real.exp q)) := by
  rw [pulse,norm_mul,norm_exp,neg_mul,neg_re,re_mul_ofReal]

lemma pulse_bound (a : ℝ → ℂ) (hz : 0 ≤ z.re) (q : ℝ) :
    ‖pulse a z q‖ ≤ ‖a q‖ := by
  rw [pulse_size]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity)))

lemma pulse_meas (ha : Integrable a) (z : ℂ) :
    AEStronglyMeasurable (pulse a z) volume :=
  ha.aestronglyMeasurable.mul (show Continuous (fun q : ℝ => exp (-z * ↑(Real.exp q))) by
    fun_prop).aestronglyMeasurable

lemma pulse_int (ha : Integrable a) (hz : 0 ≤ z.re) : Integrable (pulse a z) :=
  ha.norm.mono' (pulse_meas ha _) (ae_of_all _ (pulse_bound _ hz))

lemma beam_size (ha : Integrable a) (hz : 0 ≤ z.re) :
    ‖beam a z‖ ≤ ∫ q, ‖a q‖ :=
  norm_integral_le_of_norm_le ha.norm (ae_of_all _ (pulse_bound _ hz))

lemma beam_cont (ha : Integrable a) : ContinuousOn (beam a) {z | 0 ≤ z.re} :=
  continuousOn_of_dominated (F := pulse a) (fun z _ => pulse_meas ha z)
    (fun _ hz => ae_of_all _ (pulse_bound _ hz)) ha.norm (ae_of_all _ fun q => by unfold pulse; fun_prop)

lemma pulse_deriv (ha : Integrable a) (hz : 0 < z.re) :
    Integrable (pulseD a z) ∧ HasDerivAt (beam a) (∫ q, pulseD a z q) z := by
  let b := z.re/2
  have hb : 0 < b := by unfold b; positivity
  have hn : {w : ℂ | b < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (show b < z.re by unfold b; linarith)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le hn (F := pulse a) (F' := pulseD a)
    (Eventually.of_forall (pulse_meas ha)) (pulse_int ha hz.le) ?_ ?_ (ha.norm.div_const b) ?_
  · exact (pulse_meas ha _).mul (show Continuous (fun q : ℝ => -↑(Real.exp q) : ℝ → ℂ) by
      fun_prop).aestronglyMeasurable
  · filter_upwards with q
    intro w hw
    have hw' : b < w.re := hw
    rw [pulseD, norm_mul, norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      pulse_size,Real.exp_neg, mul_assoc]
    have hh : b * Real.exp q ≤ Real.exp (w.re * Real.exp q) := by
      nlinarith [Real.add_one_le_exp (w.re * Real.exp q), Real.exp_pos q]
    rw [div_eq_mul_one_div (‖a q‖) b]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) hb]
    linarith
  · filter_upwards with q
    intro w _
    convert! ((((hasDerivAt_id' w).neg.mul_const (↑(Real.exp q):ℂ)).cexp).const_mul
      (a q)) using 1
    simp [pulseD,pulse,mul_assoc]

end HalfInterval
end
end

section
open MeasureTheory Filter Set Complex
open scoped Topology Real ComplexConjugate
noncomputable section
namespace HalfInterval

lemma exp_measure (g : ℝ → ℝ) :
    (∫ q, Real.exp q * g (Real.exp q)) = ∫ t in Ioi (0:ℝ), g t := by
  have hh := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun q _ => (Real.hasDerivAt_exp q).hasDerivWithinAt) Real.exp_injective.injOn g
  simpa [Real.range_exp,abs_of_pos (Real.exp_pos _),smul_eq_mul] using hh.symm

lemma hook_top (q : ℝ) :
    hook (ridge q) = ↑(Real.exp q * (1+Real.exp q^2)⁻¹ : ℝ) * (-2*I) := by
  rw [hook, ridge_exp]
  simp only [ofReal_mul, ofReal_inv, ofReal_add, ofReal_one, ofReal_pow]
  have hn := sheet_ne (rim_mem q).1
  have hh := sheet_ne_one (rim_mem q).1 (rim_ne q).1
  rw [ridge_exp] at hn hh
  have hp : (1:ℂ) + ↑(Real.exp q)^2 ≠ 0 := by exact_mod_cast (by positivity : (1:ℝ)+Real.exp q^2 ≠ 0)
  field_simp
  ring_nf
  simp [I_sq]

lemma hook_upper : (∫ q, hook (ridge q)) = -(π:ℂ)*I := by
  simp_rw [hook_top, integral_mul_const]
  rw [integral_complex_ofReal]
  rw [exp_measure (fun t => (1+t^2)⁻¹), integral_Ioi_inv_one_add_sq, Real.arctan_zero]
  push_cast
  ring

lemma hook_lower : (∫ q, hook (trough q)) = (π:ℂ)*I := by
  have he (q : ℝ) : hook (trough q) = conj (hook (ridge q)) := by
    simp [trough,hook,exp_conj,map_ofNat]
  simp_rw [he,integral_conj,hook_upper]
  simp

lemma rim_split {y : ℝ} (hy : 0 ≤ y) {f : ℝ → ℂ}
    (hm : ∀ q, f q ∈ sheet) (hn : ∀ q, f q ≠ 0)
    (hi : Integrable (fun q => ray (f q)) ∧ Integrable (fun q => hook (f q)))
    (hc : Continuous f) :
    (∫ q, smoothRay y (f q)) = (∫ q, ray (f q) * shade y (f q)) -
      (∫ q, hook (f q)) * massPole y := by
  have hv : Integrable (fun q => ray (f q) * shade y (f q)) := by
    apply hi.1.norm.mono'
    · exact hi.1.aestronglyMeasurable.mul (show Continuous (fun q => shade y (f q)) by
        unfold shade; fun_prop).aestronglyMeasurable
    filter_upwards with q
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (shade_le hy (hm q))
  simp_rw [fun q => smooth_eq y (hm q) (hn q)]
  rw [integral_sub hv (hi.2.mul_const _),integral_mul_const]

lemma residue_line {y : ℝ} (hy : 0 ≤ y) :
    (∫ q, ray (trough q) * shade y (trough q)) =
    (∫ q, ray (ridge q) * shade y (ridge q)) + 2 * π * I * massPole y := by
  have hh := shift_line hy
  rw [rim_split hy (f := trough) (fun q => (rim_mem q).2) (fun q => (rim_ne q).2)
      lower_line (by unfold trough ridge; fun_prop),
    rim_split hy (f := ridge) (fun q => (rim_mem q).1) (fun q => (rim_ne q).1)
      upper_line (by unfold ridge; fun_prop), hook_lower, hook_upper] at hh
  linear_combination hh

end HalfInterval
end
end

section
open MeasureTheory Filter Set Complex
open scoped Topology Real ComplexConjugate
noncomputable section
namespace HalfInterval

def sun (q : ℝ) := ray (ridge q)
def moon (q : ℝ) := ray (trough q)
def ratio := (√2 * π)⁻¹

lemma sun_int : Integrable sun := upper_line.1
lemma moon_int : Integrable moon := lower_line.1

lemma sun_real (q : ℝ) : ratio * (sun q).re = Real.exp q * boundaryDensity (Real.exp q) := by
  rw [sun,ray,ridge_exp,factor_top,re_mul_ofReal,div_re]
  simp only [mul_I_re,mul_I_im,ofReal_re,ofReal_im,sub_re,sub_im,one_re,one_im,normSq_apply]
  unfold boundaryDensity ratio
  ring

lemma sun_imag (q : ℝ) : (sun q).im * -Real.exp q = (sun q).re := by
  rw [sun,ray,ridge_exp,factor_top,re_mul_ofReal,im_mul_ofReal,div_re,div_im]
  simp only [mul_I_re,mul_I_im,ofReal_re,ofReal_im,sub_re,sub_im,one_re,one_im]
  ring

lemma moon_real (q : ℝ) : (moon q).re = 0 := by
  have he : exp (trough q) = -(↑(Real.exp q)*I) := by
    rw [trough,exp_conj,ridge_exp,map_mul,conj_ofReal,conj_I,mul_neg]
  have hv : (moon q) * ↑(Real.exp (-phaseIntegral (Real.exp q))) =
      ↑(Real.exp q / (1 + Real.exp q ^ 2) : ℝ) * I := by
    have hn := sheet_ne_one (rim_mem q).2 (rim_ne q).2
    change exp (trough q) - 1 ≠ 0 at hn
    rw [he] at hn
    rw [moon,ray,he,mul_assoc,trough,factor_bottom]
    have hp : (1:ℂ) + ↑(Real.exp q)^2 ≠ 0 := by exact_mod_cast (by positivity : (1:ℝ)+Real.exp q^2 ≠ 0)
    have hm : (1:ℂ) - ↑(Real.exp q)*I ≠ 0 := by
      intro h
      have := congrArg re h
      simp [-ofReal_exp] at this
    simp only [ofReal_div,ofReal_add,ofReal_one,ofReal_pow]
    field_simp
    ring_nf
    simp [I_sq,sub_eq_add_neg]
  have hh := congrArg re hv
  rw [re_mul_ofReal,mul_I_re,ofReal_im,neg_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_right (Real.exp_pos _).ne'

lemma pulse_real (a : ℝ → ℂ) (x q : ℝ) :
    pulse a x q = a q * ↑(Real.exp (-x*Real.exp q)) := by
  simp [pulse]

lemma beam_sun {x : ℝ} (hx : 0 ≤ x) :
    ratio * (beam sun x).re = correction x := by
  have hi := integral_re (pulse_int sun_int (z := x) hx)
  rw [RCLike.re_eq_complex_re] at hi
  rw [beam, ← hi, ← integral_const_mul, correction, ← exp_measure]
  apply integral_congr_ae
  filter_upwards with q
  rw [pulse_real, re_mul_ofReal, ← mul_assoc, sun_real, mul_assoc]

lemma beam_moon {x : ℝ} (hx : 0 ≤ x) : (beam moon x).re = 0 := by
  have hi := integral_re (pulse_int moon_int (z := x) hx)
  rw [RCLike.re_eq_complex_re] at hi
  rw [beam, ← hi]
  simp_rw [pulse_real,re_mul_ofReal,moon_real,zero_mul,integral_zero]

lemma beam_slope {x : ℝ} (hx : 0 < x) :
    (deriv (beam sun) x).im = (beam sun x).re := by
  obtain ⟨hi,hd⟩ := pulse_deriv sun_int (z := x) hx
  have hr := integral_re (pulse_int sun_int (z := x) hx.le)
  have hm := integral_im hi
  rw [RCLike.re_eq_complex_re] at hr
  rw [RCLike.im_eq_complex_im] at hm
  rw [hd.deriv, ← hm, beam, ← hr]
  apply integral_congr_ae
  filter_upwards with q
  rw [pulseD,pulse_real,mul_neg,neg_im,im_mul_ofReal,im_mul_ofReal,re_mul_ofReal,← sun_imag]
  ring

end HalfInterval
end
end

section
open MeasureTheory Filter Set Complex
open scoped Topology Real ComplexConjugate
noncomputable section
namespace HalfInterval

def osc (z : ℂ) := exp ((z+↑(π/8 : ℝ))*I)
def dawn (z : ℂ) := -I * osc z - ↑ratio * beam sun z
def dusk (z : ℂ) := -(↑ratio * beam moon (-z))
def horizon (z : ℂ) := if 0 < z.re then dawn z else dusk z

lemma pulse_axis (y q : ℝ) :
    pulse sun (y*I) q = ray (ridge q) * shade y (ridge q) ∧
    pulse moon (-(y*I)) q = ray (trough q) * shade y (trough q) := by
  have ht : exp (trough q) = -(↑(Real.exp q)*I) := by
    rw [trough,exp_conj,ridge_exp,map_mul,conj_ofReal,conj_I,mul_neg]
  simp only [pulse,sun,moon,shade,ht,ridge_exp,neg_neg,neg_mul,mul_neg]
  constructor <;> congr 2 <;> ring

lemma pole_osc (y : ℝ) : ↑ratio * (2*π*I*massPole y) = I * osc (y*I) := by
  have hh : (↑(√2):ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp : (↑(√2):ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2:ℝ) ≠ 0)
  have hn : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [massPole,factor_center,shade,exp_zero,mul_one,osc, add_mul, mul_assoc (y:ℂ), I_mul_I,
    mul_neg_one,add_comm (-(y:ℂ)), ofReal_div, ofReal_ofNat,exp_add,ratio,ofReal_inv,ofReal_mul]
  field_simp
  rw [hh]

lemma horizons_equal (y : ℝ) (hy : 0 ≤ y) : dawn (y*I) = dusk (y*I) := by
  have hh : beam moon (-(y*I)) = beam sun (y*I) + 2*π*I*massPole y := by
    unfold beam
    simp_rw [fun q => (pulse_axis y q).1, fun q => (pulse_axis y q).2]
    exact residue_line hy
  rw [dawn,dusk,hh,mul_add,pole_osc]
  ring

lemma horizon_pos {z : ℂ} (hz : 0 < z.re) : horizon z = dawn z := if_pos hz
lemma horizon_neg {z : ℂ} (hz : z.re ≤ 0) : horizon z = dusk z := if_neg hz.not_gt

lemma horizon_cont : ContinuousOn horizon sky := by
  have hr : ContinuousOn horizon (sky ∩ {z : ℂ | 0 ≤ z.re}) := by
    have hc : ContinuousOn dawn {z : ℂ | 0 ≤ z.re} := by
      unfold dawn osc
      exact (by fun_prop : ContinuousOn (fun z : ℂ => -I * exp ((z+↑(π/8 : ℝ))*I)) _).sub
        (continuousOn_const.mul (beam_cont sun_int))
    apply (hc.mono inter_subset_right).congr
    intro z hz
    rcases lt_or_eq_of_le (show 0 ≤ z.re from hz.2) with h|h
    · exact horizon_pos h
    rw [horizon_neg h.ge]
    have he := horizons_equal z.im hz.1
    rw [show ↑z.im * I = z by simpa [← h] using re_add_im z] at he
    exact he.symm
  have hl : ContinuousOn horizon (sky ∩ {z : ℂ | z.re ≤ 0}) := by
    have hc : ContinuousOn (fun z : ℂ => beam moon (-z)) {z | z.re ≤ 0} :=
      (beam_cont moon_int).comp (f := fun z : ℂ => -z) (by fun_prop) (fun z hz =>
        show 0 ≤ (-z).re from neg_nonneg.mpr hz)
    have he : ContinuousOn dusk {z : ℂ | z.re ≤ 0} := (continuousOn_const.mul hc).neg
    exact (he.mono inter_subset_right).congr (fun _ hz => horizon_neg hz.2)
  have hs : IsClosed sky := isClosed_le continuous_const continuous_im
  refine (hr.union_of_isClosed hl (hs.inter (isClosed_le continuous_const continuous_re))
    (hs.inter (isClosed_le continuous_re continuous_const))).mono ?_
  intro z hz
  exact (le_total 0 z.re).imp (fun h => ⟨hz,h⟩) (fun h => ⟨hz,h⟩)

lemma osc_deriv (z : ℂ) : HasDerivAt osc (osc z * I) z := by
  simpa only [osc,one_mul] using! (((hasDerivAt_id' z).add_const ↑(π/8 : ℝ)).mul_const I).cexp

lemma horizon_deriv {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt horizon (osc z - ↑ratio * deriv (beam sun) z) z := by
  have hb := (pulse_deriv sun_int hz).2
  have hd := ((osc_deriv z).const_mul (-I)).sub (hb.const_mul ↑ratio)
  rw [← hb.deriv, show -I*(osc z*I) = osc z by
    rw [neg_mul,mul_left_comm,I_mul_I,mul_neg_one,neg_neg]] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with w hw
  exact horizon_pos hw

lemma horizon_split : SplitHol horizon := by
  refine ⟨horizon_cont, fun z _ hz => ?_⟩
  rcases hz.lt_or_gt with h|h
  · have hb := (pulse_deriv moon_int (z := -z) (by simpa)).2.differentiableAt
    have hd : DifferentiableAt ℂ dusk z :=
      ((hb.comp z (differentiableAt_id.neg)).const_mul (↑ratio:ℂ)).neg
    apply hd.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds h] with w hw
    exact horizon_neg (le_of_lt hw)
  exact (horizon_deriv h).differentiableAt

end HalfInterval
end
end

section
open MeasureTheory Filter Set Complex
open scoped Topology Real
noncomputable section
namespace HalfInterval

lemma horizon_bound : ∃ M : ℝ, ∀ z ∈ sky, ‖horizon z‖ ≤ M := by
  let A := ‖(ratio:ℂ)‖ * (∫ q, ‖sun q‖)
  let B := ‖(ratio:ℂ)‖ * (∫ q, ‖moon q‖)
  refine ⟨max (1+A) B, fun z hz => ?_⟩
  rcases lt_or_ge 0 z.re with h|h
  · rw [horizon_pos h,dawn]
    apply le_max_of_le_left
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_neg,norm_I,one_mul,norm_mul,osc,norm_exp,mul_I_re,add_im,ofReal_im,add_zero]
    exact add_le_add (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))
      (mul_le_mul_of_nonneg_left (beam_size sun_int h.le) (norm_nonneg _))
  rw [horizon_neg h,dusk,norm_neg,norm_mul]
  apply le_max_of_le_right
  exact mul_le_mul_of_nonneg_left (beam_size moon_int (z := -z) (neg_nonneg.mpr h)) (norm_nonneg _)

lemma osc_im (x : ℝ) : (osc x).im = Real.sin (x+π/8) := by
  rw [osc, ← ofReal_add,exp_ofReal_mul_I_im]

lemma horizon_trace (x : ℝ) : (horizon x).re = halfWave x := by
  rw [halfWave]
  split
  next h =>
    rw [horizon_pos (z := x) h,dawn,sub_re,neg_mul,neg_re,I_mul_re,neg_neg,
      re_ofReal_mul,beam_sun h.le,osc_im]
  next h =>
    rw [horizon_neg (z := x) (le_of_not_gt h),dusk,neg_re,re_ofReal_mul,← ofReal_neg,
      beam_moon (neg_nonneg.mpr (le_of_not_gt h)),mul_zero,neg_zero]

lemma horizon_normal (x : ℝ) (hx : 0 < x) : (deriv horizon x).im = halfWave x := by
  rw [(horizon_deriv (z := x) hx).deriv,sub_im,im_ofReal_mul,beam_slope hx,
    beam_sun hx.le,osc_im,halfWave,if_pos hx]

theorem half_equation : HalfEquation := by
  obtain ⟨M,hm⟩ := horizon_bound
  exact half_of_upper horizon_split (fun z hz =>
    (horizon_deriv (z := z) hz).differentiableAt.differentiableWithinAt)
    hm horizon_trace horizon_normal

theorem residual_bound : ResidualBound :=
  residual_of_comm (trace_of_half half_equation) half_equation
    (comm_bound (trace_of_half half_equation))

end HalfInterval
end
end

theorem OMA.solution : type_of% @OMA.S_mo_433746.main :=
  HalfInterval.of_three_estimates HalfInterval.green_interior HalfInterval.strip_tests
    HalfInterval.residual_bound
