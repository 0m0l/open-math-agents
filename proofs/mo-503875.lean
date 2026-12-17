import OMAStatements.S_mo_503875
open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace OMA.S_mo_503875
private instance : IsFiniteMeasure unitVol := by
  unfold unitVol
  infer_instance

private lemma width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

private lemma length_formula (n : ℕ) (t : ℝ) :
    lengthAt n t = max (min (t + width n) 1 - max (t - width n) 0) 0 := by
  rw [lengthAt, unitVol, measureReal_restrict_apply Metric.isClosed_closedBall.measurableSet,
    Real.closedBall_eq_Icc, Icc_inter_Icc, Real.volume_real_Icc]

private lemma measurable_length (n : ℕ) : Measurable (lengthAt n) := by
  simp_rw [funext (length_formula n)]
  fun_prop

private lemma length_le (n : ℕ) (t : ℝ) : lengthAt n t ≤ 2 * width n := by
  rw [length_formula, max_le_iff]
  constructor
  · linarith [min_le_left (t + width n) 1, le_max_left (t - width n) 0]
  · positivity [width_pos n]

private lemma length_pos (n : ℕ) : ∀ᵐ t ∂unitVol, 0 < lengthAt n t := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Icc 0 1) measurableSet_Icc]
    with t ht
  rw [length_formula]
  apply lt_max_of_lt_left
  rw [sub_pos, max_lt_iff, lt_min_iff, lt_min_iff]
  constructor <;> constructor <;> linarith [ht.1, ht.2, width_pos n]

private def window (n : ℕ) : Set (ℝ × ℝ) := {s | dist s.2 s.1 ≤ width n}

private lemma window_meas (n : ℕ) : MeasurableSet (window n) :=
  measurableSet_le (by fun_prop) measurable_const

private lemma window_slice (n : ℕ) (h : ℝ → ℝ) (x : ℝ) :
    (fun t => (window n).indicator (fun z => h z.2) (x,t)) =
       (Metric.closedBall x (width n)).indicator h := by
  ext t
  rfl

private lemma box_int (n : ℕ) {h : ℝ → ℝ} (hh : Integrable h unitVol) :
    Integrable (box n h) unitVol := by
  have H := ((hh.comp_snd unitVol).indicator (window_meas n)).integral_prod_left
  simp only [window_slice, integral_indicator Metric.isClosed_closedBall.measurableSet] at H
  exact H.const_mul _

private lemma integral_box (n : ℕ) {h : ℝ → ℝ} (hh : Integrable h unitVol) :
    ∫ x, box n h x ∂unitVol =
      (2 * width n)⁻¹ * ∫ t, lengthAt n t * h t ∂unitVol := by
  let F := (window n).indicator (fun z => h z.2)
  have hf : Integrable F (unitVol.prod unitVol) := (hh.comp_snd _).indicator (window_meas n)
  have hx (x : ℝ) : (∫ t, F (x,t) ∂unitVol) = ∫ t in Metric.closedBall x (width n), h t ∂unitVol := by
    simpa only [F, window_slice] using integral_indicator (μ := unitVol) (f := h)
      (Metric.isClosed_closedBall (x := x) (ε := width n)).measurableSet
  have ht (t : ℝ) : (∫ x, F (x,t) ∂unitVol) = lengthAt n t * h t := by
    have e : (fun x => F (x,t)) = (Metric.closedBall t (width n)).indicator (fun _ => h t) := by
      ext x
      simp [F, window, Set.indicator, Metric.mem_closedBall, dist_comm t x]
    rw [e, integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const]
    rfl
  simp only [box, integral_const_mul, ← hx, ← ht]
  congr 1
  exact integral_integral_swap (f := fun x t => F (x,t)) hf

private lemma abs_box (n : ℕ) (h : ℝ → ℝ) (x : ℝ) :
    |box n h x| ≤ box n (fun t => |h t|) x := by
  have hc : 0 ≤ (2 * width n)⁻¹ := by positivity [width_pos n]
  simp only [box, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hc

private lemma box_mass_le (n : ℕ) {h : ℝ → ℝ} (hh : Integrable h unitVol) :
    ∫ x, box n (fun t => |h t|) x ∂unitVol ≤ cost h := by
  have ha : Integrable (fun t => |h t|) unitVol := hh.abs
  have hb : Integrable (fun t => 2 * width n * |h t|) unitVol := ha.const_mul _
  have hdom (t : ℝ) : ‖lengthAt n t * |h t|‖ ≤ 2 * width n * |h t| := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (show 0 ≤ lengthAt n t from measureReal_nonneg) (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_right (length_le _ _) (abs_nonneg _)
  have hi := hb.mono' ((measurable_length n).aestronglyMeasurable.mul ha.aestronglyMeasurable)
    (ae_of_all _ hdom)
  rw [integral_box _ ha, ← div_eq_inv_mul, div_le_iff₀ (by linarith [width_pos n])]
  calc
    _ ≤ ∫ t, 2 * width n * |h t| ∂unitVol := integral_mono hi hb (fun t => by
      exact mul_le_mul_of_nonneg_right (length_le _ _) (abs_nonneg _))
    _ = _ := by rw [integral_const_mul, cost, mul_comm]

private lemma box_ae {h : ℝ → ℝ} (hh : Integrable h unitVol) :
    ∀ᵐ x ∂unitVol, Tendsto (fun n => box n h x) atTop (𝓝 (h x)) := by
  let e := (Icc (0:ℝ) 1).indicator h
  have he : Integrable e := (show IntegrableOn h (Icc 0 1) volume from hh).integrable_indicator measurableSet_Icc
  have hd : Tendsto width atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall width_pos⟩
  filter_upwards [ae_restrict_of_ae (s := Icc (0:ℝ) 1)
    (IsUnifLocDoublingMeasure.ae_tendsto_average volume he.locallyIntegrable 1),
    ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Icc 0 1) measurableSet_Icc] with x hx hmem
  have lim := hx (fun _ : ℕ => x) width hd (Eventually.of_forall (fun n => by
    simpa using (width_pos n).le))
  have eq (n : ℕ) : (⨍ t in Metric.closedBall x (width n), e t) = box n h x := by
    simp only [e, setAverage_eq, Real.volume_real_closedBall (width_pos n).le, smul_eq_mul,
      setIntegral_indicator measurableSet_Icc, box, unitVol,
      Measure.restrict_restrict Metric.isClosed_closedBall.measurableSet]
  simpa only [eq, e, indicator_of_mem hmem] using lim

private lemma box_strong {h : ℝ → ℝ} (hh : Integrable h unitVol) :
    Tendsto (fun n => cost (fun x => h x - box n h x)) atTop (𝓝 0) := by
  let b := fun x => 2 * |h x|
  let D := fun n x => |h x - box n h x|
  let G := fun n x => min (b x) (box n (fun t => |h t|) x + |h x| - D n x)
  have hb : Integrable b unitVol := hh.abs.const_mul 2
  have hbval (x) : 0 ≤ b x := by dsimp [b]; positivity
  have hi (n) : Integrable (D n) unitVol := (hh.sub (box_int n hh)).abs
  have ha (n) := box_int n hh.abs
  have hG (n) : AEStronglyMeasurable (G n) unitVol :=
    (hb.aemeasurable.min (((ha n).add hh.abs).sub (hi n)).aemeasurable).aestronglyMeasurable
  have hdom (n x) : ‖G n x‖ ≤ b x := by
    have hD : D n x ≤ |h x| + box n (fun t => |h t|) x :=
      (abs_sub _ _).trans (add_le_add_right (abs_box n h x) _)
    have G0 : 0 ≤ G n x := le_min (hbval _) (by linarith)
    exact (abs_of_nonneg G0).le.trans (min_le_left _ _)
  have hlim : ∀ᵐ x ∂unitVol, Tendsto (fun n => G n x) atTop (𝓝 (b x)) := by
    filter_upwards [box_ae hh, box_ae hh.abs] with x hr ha'
    have tend := (tendsto_const_nhds (x := b x)).min ((ha'.add_const |h x|).sub (((tendsto_const_nhds (x := h x)).sub hr).abs))
    simpa [G, b, D, two_mul] using (tend :
      Tendsto (fun n => min (b x) (box n (fun t => |h t|) x + |h x| - |h x - box n h x|))
        atTop (𝓝 (min (b x) (|h x| + |h x| - |h x - h x|))))
  have conv := tendsto_integral_of_dominated_convergence b hG hb
    (fun n => ae_of_all _ (hdom n)) hlim
  have hbound (n) : (∫ x, D n x ∂unitVol) ≤ (∫ x, b x ∂unitVol) - ∫ x, G n x ∂unitVol := by
    have gi := hb.mono' (hG n) (ae_of_all _ (hdom n))
    have ineq := integral_mono ((hi n).add gi) ((ha n).add hh.abs) (fun x => show
      D n x + G n x ≤ box n (fun t => |h t|) x + |h x| by
      linarith [min_le_right (b x) (box n (fun t => |h t|) x + |h x| - D n x)])
    simp only [Pi.add_apply] at ineq
    rw [integral_add (hi n) gi, integral_add (ha n) hh.abs] at ineq
    have hl := box_mass_le n hh
    simp only [b, integral_const_mul, cost] at hl ⊢
    linarith
  exact squeeze_zero (fun n => integral_nonneg (fun x => abs_nonneg _)) hbound
    (by simpa only [sub_self] using (tendsto_const_nhds (x := ∫ x, b x ∂unitVol)).sub conv)
private lemma cost_nonneg (h : ℝ → ℝ) : 0 ≤ cost h := integral_nonneg (fun _ => abs_nonneg _)

private lemma first_works {q : ℝ} (hq : 0 < q) (lo : ℕ) {h : ℝ → ℝ} (hh : Integrable h unitVol) :
    lo ≤ firstScale q lo h ∧ cost (fun x => h x - box (firstScale q lo h) h x) ≤ q * cost h := by
  apply Nat.sInf_mem (s := {n : ℕ | lo ≤ n ∧ cost (fun x => h x - box n h x) ≤ q * cost h})
  by_cases hzero : cost h = 0
  · have hz : ∀ᵐ x ∂unitVol, h x = 0 := by
      have he := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun x => abs_nonneg (h x))) hh.abs).mp hzero
      filter_upwards [he] with x hx
      exact abs_eq_zero.mp hx
    have hbox (n x) : box n h x = 0 := by
      simp only [box]
      rw [integral_congr_ae (ae_restrict_of_ae hz)]
      simp
    exact ⟨lo, le_rfl, by simp [hbox, hzero]⟩
  · have pos := mul_pos hq (lt_of_le_of_ne (cost_nonneg h) (Ne.symm hzero))
    have ev := (tendsto_order.mp (box_strong hh)).2 _ pos
    obtain ⟨n, h₁, h₂⟩ := (ev.and (eventually_ge_atTop lo)).exists
    exact ⟨n, h₂, h₁.le⟩

private lemma residual_succ (q : ℝ) (F : ℝ → ℝ) (j : ℕ) :
    residual q F (j + 1) = fun x => residual q F j x - box (scale q F j) (residual q F j) x := rfl

private lemma residual_int {F : ℝ → ℝ} (hF : Integrable F unitVol) (q : ℝ) :
    ∀ j, Integrable (residual q F j) unitVol := by
  intro j
  induction j with
  | zero => exact hF
  | succ j ih => exact ih.sub (box_int _ ih)

private lemma scale_mono {F : ℝ → ℝ} (hF : Integrable F unitVol) {q : ℝ} (hq : 0 < q) :
    StrictMono (scale q F) := by
  apply strictMono_nat_of_lt_succ
  intro j
  exact (first_works hq _ (residual_int hF q (j + 1))).1

private lemma residual_bound {F : ℝ → ℝ} (hF : Integrable F unitVol) {q : ℝ} (hq : 0 < q) :
    ∀ j, cost (residual q F j) ≤ q^j * cost F := by
  intro j
  induction j with
  | zero => simp [residual, iteration]
  | succ j ih =>
    calc
      _ ≤ q * cost (residual q F j) := (first_works hq _ (residual_int hF q j)).2
      _ ≤ q * (q^j * cost F) := mul_le_mul_of_nonneg_left ih hq.le
      _ = _ := by ring

private lemma ae_sum_cost {U : ℕ → ℝ → ℝ} (hI : ∀ j, Integrable (U j) unitVol)
    (hs : Summable (fun j => cost (U j))) : ∀ᵐ x ∂unitVol, Summable (fun j => |U j x|) := by
  have hm (j) : AEMeasurable (fun x => ‖U j x‖ₑ) unitVol := (hI j).aestronglyMeasurable.enorm
  have hfin : ∫⁻ x, (∑' j, ‖U j x‖ₑ) ∂unitVol ≠ ⊤ := by
    rw [lintegral_tsum hm]
    have he (j) : ∫⁻ x, ‖U j x‖ₑ ∂unitVol = ENNReal.ofReal (cost (U j)) := by
      rw [cost, ofReal_integral_eq_lintegral_ofReal (hI j).abs (ae_of_all _ (fun x => abs_nonneg _))]
      simp only [← ofReal_norm, Real.norm_eq_abs]
    simp_rw [he]
    exact hs.tsum_ofReal_lt_top.ne
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hfin] with x hx
  apply (hasFiniteIntegral_count_iff (f := fun j => U j x)).mp
  exact hasFiniteIntegral_count_iff_enorm.mpr hx
private lemma width_le_one (n : ℕ) : width n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

private lemma length_lower (n : ℕ) : ∀ᵐ t ∂unitVol, width n ≤ lengthAt n t := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Icc 0 1) measurableSet_Icc]
    with t ht
  rw [length_formula]
  apply le_trans _ (le_max_left _ _)
  apply le_sub_iff_add_le.mpr
  rw [le_min_iff]
  constructor
  · rw [add_comm t, add_le_add_iff_left]
    exact max_le (by linarith [width_pos n]) ht.1
  · rcases le_total (t - width n) 0 with h | h
    · simpa [max_eq_right h] using width_le_one n
    · rw [max_eq_left h]; linarith [ht.2]

private lemma int_div_length (n : ℕ) {h : ℝ → ℝ} (hh : Integrable h unitVol) :
    Integrable (fun t => h t / lengthAt n t) unitVol := by
  apply (hh.abs.div_const (width n)).mono'
    (hh.aemeasurable.div (measurable_length n).aemeasurable).aestronglyMeasurable
  filter_upwards [length_lower n, length_pos n] with t hle hpos
  simp only [Pi.div_apply, Real.norm_eq_abs, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (width_pos n) hle

private lemma spread_eq (n : ℕ) (h : ℝ → ℝ) (x : ℝ) : spread n h x =
    (2 * width n) * box n (fun t => h t / lengthAt n t) x := by
  simp [spread, box, ← mul_assoc, (width_pos n).ne']

private lemma spread_int (n : ℕ) {h : ℝ → ℝ} (hh : Integrable h unitVol) :
    Integrable (spread n h) unitVol := by
  simpa only [funext (spread_eq n h)] using (box_int n (int_div_length n hh)).const_mul (2 * width n)

private lemma spread_mass (n : ℕ) {h : ℝ → ℝ} (hh : Integrable h unitVol) :
    ∫ x, spread n h x ∂unitVol = ∫ t, h t ∂unitVol := by
  simp only [funext (spread_eq n h), integral_const_mul, integral_box n (int_div_length n hh),
    ← mul_assoc, mul_inv_cancel₀ (show 2 * width n ≠ 0 by positivity [width_pos n]), one_mul]
  apply integral_congr_ae
  filter_upwards [length_pos n] with t ht
  field_simp [ht.ne']

private lemma abs_spread (n : ℕ) (h : ℝ → ℝ) (x : ℝ) :
    |spread n h x| ≤ spread n (fun t => |h t|) x := by
  apply abs_integral_le_integral_abs.trans
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (length_pos n)] with t ht
  simp [abs_div, abs_of_pos ht]

private lemma spread_cost (n : ℕ) {h : ℝ → ℝ} (hh : Integrable h unitVol) :
    cost (spread n h) ≤ cost h := by
  calc
    _ ≤ ∫ x, spread n (fun t => |h t|) x ∂unitVol :=
      integral_mono (spread_int n hh).abs (spread_int n hh.abs) (abs_spread n h)
    _ = _ := spread_mass n hh.abs

private lemma spread_nonneg (n : ℕ) {h : ℝ → ℝ} (hh : ∀ᵐ t ∂unitVol, 0 ≤ h t) (x : ℝ) :
    0 ≤ spread n h x := integral_nonneg_of_ae (by
  filter_upwards [ae_restrict_of_ae hh, ae_restrict_of_ae (length_pos n)] with t ht hp
  exact div_nonneg ht hp.le)

set_option maxHeartbeats 1200000 in
private lemma marginal_pos {ρ : ℕ → ℝ → ℝ} (hr : ∀ n, Integrable (ρ n) unitVol)
    (hp : ∀ n, ∀ᵐ t ∂unitVol, 0 < ρ n t) (hs : Summable (fun n => cost (ρ n))) :
    ∀ᵐ x ∂unitVol, 0 < marginal ρ x := by
  have habs : Summable (fun n => cost (spread n (ρ n))) :=
    Summable.of_nonneg_of_le (fun _ => cost_nonneg _) (fun n => spread_cost n (hr n)) hs
  filter_upwards [ae_sum_cost (fun n => spread_int n (hr n)) habs,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Icc 0 1) measurableSet_Icc] with x hx hxI
  have hn (n) := spread_nonneg n ((hp n).mono (fun _ h => h.le)) x
  have hz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : t ∈ Metric.closedBall x (width 0) := by
    simp only [Metric.mem_closedBall, Real.dist_eq, width, pow_zero, abs_le]
    constructor <;> linarith [ht.1, ht.2, hxI.1, hxI.2]
  have hmass : unitVol (Icc 0 1) ≠ 0 := by simp [unitVol, Real.volume_Icc]
  have hne : ∫ t, ρ 0 t / lengthAt 0 t ∂unitVol ≠ 0 := by
    intro hz'
    have ha : ∀ᵐ t ∂unitVol, 0 < ρ 0 t / lengthAt 0 t :=
      (hp 0).and (length_pos 0) |>.mono fun _ ⟨a,b⟩ => div_pos a b
    have he := (integral_eq_zero_iff_of_nonneg_ae (ha.mono (fun _ h => h.le))
      (int_div_length 0 (hr 0))).mp hz'
    have he' := ha.and he
    have : NeZero unitVol := ⟨by intro h; simp [h] at hmass⟩
    obtain ⟨t, ht, heq⟩ := he'.exists
    exact ht.ne' heq
  have he : spread 0 (ρ 0) x = ∫ t, ρ 0 t / lengthAt 0 t ∂unitVol := by
    unfold spread
    rw [Measure.restrict_eq_self_of_ae_mem]
    exact (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono hz
  have hstrict : 0 < spread 0 (ρ 0) x := lt_of_le_of_ne (hn 0) (Ne.symm (he.trans_ne hne))
  have hsum : Summable (fun n => spread n (ρ n) x) := hx.of_norm
  exact hstrict.trans_le (hsum.le_tsum 0 (fun n _ => hn n))
set_option maxHeartbeats 1200000 in
private lemma selected_series {F : ℝ → ℝ} (hF : Integrable F unitVol) {q : ℝ} (hq : 0 < q)
    (hq1 : q < 1) : ∀ᵐ x ∂unitVol,
      HasSum (fun j => box (scale q F j) (residual q F j) x) (F x) := by
  have geom := (summable_geometric_of_lt_one hq.le hq1).mul_right (cost F)
  have hs := Summable.of_nonneg_of_le (fun j => cost_nonneg (residual q F j))
    (residual_bound hF hq) geom
  have htel (x : ℝ) (k : ℕ) : ∑ j ∈ Finset.range k, box (scale q F j) (residual q F j) x =
      F x - residual q F k x := by
    induction k with
    | zero => simp [residual, iteration]
    | succ k ih => rw [Finset.sum_range_succ, ih, residual_succ]; ring
  filter_upwards [ae_sum_cost (residual_int hF q) hs] with x hx
  have hr : Summable (fun j => residual q F j x) := hx.of_norm
  have hbox (j) : box (scale q F j) (residual q F j) x =
      residual q F j x - residual q F (j + 1) x := by rw [residual_succ]; ring
  have hs' : Summable (fun j => box (scale q F j) (residual q F j) x) := by
    simp only [hbox]
    exact hr.sub ((summable_nat_add_iff 1).mpr hr)
  apply hs'.hasSum_iff_tendsto_nat.mpr
  simp only [htel]
  simpa using (tendsto_const_nhds (x := F x)).sub hr.tendsto_atTop_zero

private noncomputable def coefficient (n : ℕ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  h t * lengthAt n t / (2 * width n)

private lemma coefficient_bound (n : ℕ) (h : ℝ → ℝ) (t : ℝ) :
    |coefficient n h t| ≤ |h t| := by
  have hpos : 0 < 2 * width n := by positivity [width_pos n]
  simp only [coefficient, abs_div, abs_mul, abs_of_pos hpos,
    abs_of_nonneg (show 0 ≤ lengthAt n t from measureReal_nonneg), div_le_iff₀ hpos]
  exact mul_le_mul_of_nonneg_left (length_le n t) (abs_nonneg _)

private lemma coefficient_int (n : ℕ) {h : ℝ → ℝ} (hh : Integrable h unitVol) :
    Integrable (coefficient n h) unitVol :=
  hh.abs.mono' ((hh.aemeasurable.mul (measurable_length n).aemeasurable).div_const _).aestronglyMeasurable
    (ae_of_all _ (coefficient_bound n h))

private lemma spread_coefficient (n : ℕ) (h : ℝ → ℝ) (x : ℝ) :
    spread n (coefficient n h) x = box n h x := by
  rw [spread, box, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (length_pos n)] with t ht
  dsimp [coefficient]
  field_simp [ht.ne', (width_pos n).ne']

private lemma lift_selected {F : ℝ → ℝ} (hF : Integrable F unitVol) {q : ℝ} (hq : 0 < q)
    {ρ : ℕ → ℝ → ℝ} (hp : ∀ n, ∀ᵐ t ∂unitVol, 0 < ρ n t) (j : ℕ) :
    (fun t => lift q F ρ (scale q F j) t * ρ (scale q F j) t) =ᵐ[unitVol]
      coefficient (scale q F j) (residual q F j) := by
  rw [lift, (scale_mono hF hq).injective.extend_apply]
  filter_upwards [hp (scale q F j)] with t ht
  unfold coefficient
  field_simp [ht.ne', (width_pos _).ne']

private lemma lift_unused {F : ℝ → ℝ} {q : ℝ} {ρ : ℕ → ℝ → ℝ} (n : ℕ)
    (hn : n ∉ range (scale q F)) : lift q F ρ n = 0 := by
  rw [lift, Function.extend_apply' _ _ _ hn]
  rfl

private lemma spread_congr (n : ℕ) {h g : ℝ → ℝ} (hh : h =ᵐ[unitVol] g) (x : ℝ) :
    spread n h x = spread n g x := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hh] with t ht
  rw [ht]

set_option maxHeartbeats 1200000 in
private lemma synthesis {F : ℝ → ℝ} (hF : Integrable F unitVol) {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) {ρ : ℕ → ℝ → ℝ} (hp : ∀ n, ∀ᵐ t ∂unitVol, 0 < ρ n t) :
    let H := fun n t => lift q F ρ n t * ρ n t
    (∀ n, Integrable (H n) unitVol) ∧ Summable (fun n => cost (H n)) ∧
    (∑' n, cost (H n)) ≤ cost F / (1-q) ∧
    ∀ᵐ x ∂unitVol, HasSum (fun n => spread n (H n) x) (F x) := by
  let H := fun n t => lift q F ρ n t * ρ n t
  let S := scale q F
  have hs := (scale_mono hF hq).injective
  have hz (n : ℕ) (hn : n ∉ range S) : H n = 0 := by ext t; simp [H, lift_unused n hn]
  have he (j) : H (S j) =ᵐ[unitVol] coefficient (S j) (residual q F j) := lift_selected hF hq hp j
  have hi (n) : Integrable (H n) unitVol := by
    by_cases hn : n ∈ range S
    · obtain ⟨j,rfl⟩ := hn
      exact (coefficient_int _ (residual_int hF q j)).congr (he j).symm
    · simp [hz n hn]
  have hb (j) : cost (H (S j)) ≤ q^j * cost F := by
    apply le_trans _ (residual_bound hF hq j)
    apply integral_mono_ae (hi _).abs (residual_int hF q j).abs
    filter_upwards [he j] with t ht
    simpa only [ht] using coefficient_bound (S j) (residual q F j) t
  have hg := (summable_geometric_of_lt_one hq.le hq1).mul_right (cost F)
  have hj := Summable.of_nonneg_of_le (fun j => cost_nonneg (H (S j))) hb hg
  have allsum := (hs.hasSum_iff (f := fun n => cost (H n))
    (fun n hn => by simp [hz n hn, cost])).mp hj.hasSum
  refine ⟨hi, allsum.summable, ?_, ?_⟩
  · rw [allsum.tsum_eq]
    apply (hj.tsum_le_tsum hb hg).trans_eq
    rw [tsum_mul_right, tsum_geometric_of_lt_one hq.le hq1, div_eq_inv_mul]
  · filter_upwards [selected_series hF hq hq1] with x hx
    apply (hs.hasSum_iff (f := fun n => spread n (H n) x)
      (fun n hn => by simp [hz n hn, spread])).mp
    convert hx using 1
    ext j
    exact (spread_congr _ (he j) x).trans (spread_coefficient _ _ _)
private lemma integrable_abs_series {U : ℕ → ℝ → ℝ} (hI : ∀ n, Integrable (U n) unitVol)
    (hs : Summable (fun n => cost (U n))) :
    Integrable (fun x => ∑' n, |U n x|) unitVol := by
  refine ⟨(AEMeasurable.tsum (fun n => (hI n).abs.aemeasurable)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x => tsum_nonneg (fun n => abs_nonneg (U n x))))]
  have eq : (fun x => ENNReal.ofReal (∑' n, |U n x|)) =ᵐ[unitVol]
      fun x => ∑' n, ENNReal.ofReal |U n x| := by
    filter_upwards [ae_sum_cost hI hs] with x hx
    exact ENNReal.ofReal_tsum_of_nonneg (fun i => abs_nonneg (U i x)) hx
  rw [lintegral_congr_ae eq, lintegral_tsum (fun n => (hI n).abs.aemeasurable.ennreal_ofReal)]
  simp_rw [← ofReal_integral_eq_lintegral_ofReal ((hI _).abs) (ae_of_all _ (fun x => abs_nonneg _))]
  exact hs.tsum_ofReal_lt_top


private lemma norm_series_eq {U : ℕ → ℝ → ℝ} (hi : ∀ n, Integrable (U n) unitVol)
    (hs : Summable (fun n => cost (U n))) :
    (∑' n, cost (U n)) = ∫ x, ∑' n, |U n x| ∂unitVol := by
  have hs' : Summable (fun n => ∫ x, ‖|U n x|‖ ∂unitVol) := by
    simpa only [cost, Real.norm_eq_abs, abs_abs] using hs
  exact integral_tsum_of_summable_integral_norm (F := fun n x => |U n x|)
    (fun n => (hi n).abs) hs'

private lemma norm_series_bound {U : ℕ → ℝ → ℝ} {F : ℝ → ℝ} (hF : Integrable F unitVol)
    (hi : ∀ n, Integrable (U n) unitVol) (hs : Summable (fun n => cost (U n)))
    (he : ∀ᵐ x ∂unitVol, HasSum (fun n => U n x) (F x)) :
    cost F ≤ ∑' n, cost (U n) := by
  rw [norm_series_eq hi hs]
  apply integral_mono_ae hF.abs (integrable_abs_series hi hs)
  filter_upwards [he, ae_sum_cost hi hs] with x hx ha
  change |F x| ≤ ∑' n, |U n x|
  calc
    |F x| = |∑' n, U n x| := congrArg abs hx.tsum_eq.symm
    _ ≤ _ := norm_tsum_le_tsum_norm (f := fun n => U n x) ha

private lemma lower_cost {A : ℕ → ℝ → ℝ} {F : ℝ → ℝ} (hF : Integrable F unitVol)
    (hi : ∀ n, Integrable (A n) unitVol) (hs : Summable (fun n => cost (A n)))
    (he : ∀ᵐ x ∂unitVol, HasSum (fun n => spread n (A n) x) (F x)) :
    cost F ≤ ∑' n, cost (A n) := by
  let U := fun n => spread n (A n)
  have hu (n) : Integrable (U n) unitVol := spread_int n (hi n)
  have hb (n) : cost (U n) ≤ cost (A n) := spread_cost n (hi n)
  have hsu := Summable.of_nonneg_of_le (fun n => cost_nonneg (U n)) hb hs
  exact (norm_series_bound (U := U) hF hu hsu he).trans (hsu.tsum_le_tsum hb hs)
private lemma density_of_law {ρ : ℕ → ℝ → ℝ} (hρ : SourceLaw ρ) :
    Integrable (marginal ρ) unitVol ∧ (∫ x, marginal ρ x ∂unitVol) = 1 ∧
      ∀ᵐ x ∂unitVol, 0 < marginal ρ x := by
  obtain ⟨hr,hp,hs⟩ := hρ
  have hcost (n) : cost (ρ n) = ∫ t, ρ n t ∂unitVol :=
    integral_congr_ae ((hp n).mono (fun _ h => abs_of_pos h))
  have hsum : Summable (fun n => cost (ρ n)) := by simpa only [hcost] using hs.summable
  have hU (n) := spread_int n (hr n)
  have hb := Summable.of_nonneg_of_le (fun n => cost_nonneg (spread n (ρ n)))
    (fun n => spread_cost n (hr n)) hsum
  have he (n x) : |spread n (ρ n) x| = spread n (ρ n) x :=
    abs_of_nonneg (spread_nonneg n ((hp n).mono (fun _ h => h.le)) x)
  refine ⟨?_, ?_, marginal_pos hr hp hsum⟩
  · change Integrable (fun x => ∑' n, spread n (ρ n) x) unitVol
    simpa only [he] using integrable_abs_series hU hb
  · have hh := hasSum_integral_of_summable_integral_norm hU hb
    simp only [spread_mass _ (hr _)] at hh
    exact hh.unique hs

end OMA.S_mo_503875
open OMA.S_mo_503875

theorem OMA.solution : type_of% @OMA.S_mo_503875.main := by
  intro ρ hρ f hf q hq hq1
  obtain ⟨hd, hmass, hpos⟩ := density_of_law hρ
  obtain ⟨hi, hs, hb, he⟩ := synthesis hf hq hq1 hρ.2.1
  refine ⟨⟨hd, hmass, hpos⟩, scale_mono hf hq, residual_bound hf hq, ⟨hi, hs, he⟩, hb, ?_, ?_⟩
  · filter_upwards [he, hpos] with x hx hmx
    rw [hx.tsum_eq, mul_div_cancel_right₀ _ hmx.ne']
  · intro g hg
    exact lower_cost hf hg.1 hg.2.1 hg.2.2
