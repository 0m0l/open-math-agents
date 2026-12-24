import OMAReductions.R_mo_359854_R1_H2_R1

/-!
# A one-sided bounded mean suffices for the converse approximate identity

Credit: @Cameron-Lyons
MathOverflow 359854 by nickkatz2018, https://mathoverflow.net/questions/359854
One-sided criterion in @damred's reduction, following @bigdegenenergy's
formulation of the convergence assumption. We use @damred's centered
bound for the L² limit.

Average the inverse scale over (0,1/N). At a Lebesgue point of a
nonnegative function of bounded centered mean, the averages over segments
from that point are bounded at all lengths and converge to the value at
length zero. Tonelli and dominated convergence therefore identify this
scale average against any positive integrable kernel.

Apply this to the positive part of σ f + m. Fatou on a subsequence gives
σ g + m ≤ max (σ f + m) 0. Taking natural m arbitrarily large gives one
inequality. The other sign now has its mean bounded by the L² limit.
-/

namespace AveragedScales

open MeasureTheory Filter Set
open scoped Topology ENNReal


noncomputable def seg (u : ℝ → ℝ) (x a : ℝ) : ℝ :=
  ∫ s in Ioc (0:ℝ) 1, u (x + a*s)

def Growth (u : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → (∫ t in Icc (-R) R, u t) ≤ C * R

lemma seg_formula (u : ℝ → ℝ) (x : ℝ) {a : ℝ} (ha : a ≠ 0) :
    seg u x a = a⁻¹ * ∫ t in x..x+a, u t := by
  rw [seg, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_add_mul u ha]
  simp [smul_eq_mul]

lemma seg_integrable {u : ℝ → ℝ} (hu : LocallyIntegrable u volume) (x a : ℝ) :
    IntegrableOn (fun s => u (x+a*s)) (Ioc (0:ℝ) 1) := by
  by_cases h : a = 0
  · simp [h]
  have it : IntervalIntegrable u volume x (x+a) :=
    intervalIntegrable_iff.mpr ((hu.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have jt : IntervalIntegrable (fun t => u (x+t)) volume 0 a := by
    simpa using it.comp_add_left x
  simpa [h] using (jt.comp_mul_left (c:=a)).1

lemma seg_limit {u : ℝ → ℝ} {x : ℝ}
    (h : HasDerivAt (fun y => ∫ t in x..y, u t) (u x) x) :
    Tendsto (seg u x) (𝓝 0) (𝓝 (u x)) := by
  rw [← nhdsNE_sup_pure, tendsto_sup]
  constructor
  · apply (hasDerivAt_iff_tendsto_slope_zero.mp h).congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [seg_formula u x (show a ≠ 0 from ha)]
    simp [smul_eq_mul]
  · have he : seg u x 0 = u x := by simp [seg, Real.volume_real_Ioc]
    exact he ▸ tendsto_pure_nhds (seg u x) 0

lemma seg_bounded {u : ℝ → ℝ} {x : ℝ} (hu : LocallyIntegrable u volume)
    (hn : ∀ t, 0 ≤ u t) (hg : Growth u)
    (hx : Tendsto (seg u x) (𝓝 0) (𝓝 (u x))) :
    ∃ B : ℝ, ∀ a, seg u x a ≤ B := by
  obtain ⟨C, hC⟩ := hg
  obtain ⟨δ, hd, near⟩ := Metric.mem_nhds_iff.mp (hx.eventually (gt_mem_nhds
    (show u x < u x + 1 by linarith)))
  refine ⟨max (u x + 1) (|C| * (1 + (1 + |x|)/δ)), ?_⟩
  intro a
  rcases lt_or_ge |a| δ with ha | ha
  · exact le_max_of_le_left (le_of_lt (near (show a ∈ Metric.ball (0:ℝ) δ by
      simpa [Metric.mem_ball, Real.dist_eq] using ha)))
  apply le_max_of_le_right
  have ap : 0 < |a| := hd.trans_le ha
  let R := 1 + |x| + |a|
  have hr : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg x]
  have sub : uIoc x (x+a) ⊆ Icc (-R) R := by
    intro t ht
    rw [uIoc, mem_Ioc, min_lt_iff, le_max_iff] at ht
    rw [mem_Icc]
    dsimp [R]
    have h1 := le_abs_self x
    have h2 := neg_le_abs x
    have h3 := le_abs_self a
    have h4 := neg_le_abs a
    rcases ht with ⟨h | h, k | k⟩ <;> constructor <;> linarith
  have b : |∫ t in x..x+a, u t| ≤ |C| * R := by
    have h := intervalIntegral.norm_integral_le_integral_norm_uIoc
      (f:=u) (μ:=volume) (a:=x) (b:=x+a)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)] at h
    exact h.trans ((setIntegral_mono_set (hu.integrableOn_isCompact isCompact_Icc)
      (Eventually.of_forall hn) (Eventually.of_forall sub)).trans
      ((hC R hr).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))))
  rw [seg_formula u x (abs_pos.mp ap)]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_inv, inv_mul_eq_div]
  calc
    _ ≤ |C| * R / |a| := div_le_div_of_nonneg_right b ap.le
    _ = |C| * (1 + (1 + |x|)/|a|) := by dsimp [R]; field_simp; ring
    _ ≤ _ := by gcongr

noncomputable abbrev band : Measure ℝ :=
  volume.restrict (Ioc 0 1)

lemma full_band : band univ = 1 := by
  simp [band, Real.volume_Ioc]

noncomputable def N (n : ℕ) : ℝ := n + 1

lemma N_pos (n : ℕ) : 0 < N n := by unfold N; positivity

lemma N_grows : Tendsto N atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

noncomputable def avg (K u : ℝ → ℝ) (x : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ s, ∫⁻ v, ENNReal.ofReal (K v) *
    ENNReal.ofReal (u (x + (-v / N n)*s)) ∂volume ∂band

variable {K f g u : ℝ → ℝ}

lemma swap (km : Measurable K) (um : Measurable u) (ul : LocallyIntegrable u volume)
    (un : ∀ x, 0 ≤ u x) (x : ℝ) (n : ℕ) :
    avg K u x n =
      ∫⁻ v, ENNReal.ofReal (K v) * ENNReal.ofReal (seg u x (-v / N n)) := by
  unfold avg
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro v
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, seg,
      ofReal_integral_eq_lintegral_ofReal (seg_integrable ul x _)
        (Eventually.of_forall fun _ => un _)]
  · apply Measurable.aemeasurable
    fun_prop

/-- The positive scale average converges at almost every point. -/
lemma averaged (km : Measurable K) (ki : Integrable K) (kn : ∀ t, 0 ≤ K t)
    (norm : (∫ t, K t) = 1) (um : Measurable u) (ul : LocallyIntegrable u volume)
    (un : ∀ t, 0 ≤ u t) (ug : Growth u) :
    ∀ᵐ x, Tendsto (avg K u x) atTop (𝓝 (ENNReal.ofReal (u x))) := by
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral ul] with x hx
  have lim := seg_limit (hx x)
  obtain ⟨B, hb⟩ := seg_bounded ul un ug lim
  have k1 : (∫⁻ v, ENNReal.ofReal (K v)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal ki (Eventually.of_forall kn), norm,
      ENNReal.ofReal_one]
  have sm : Measurable (seg u x) := by
    have h : Measurable (fun p : ℝ × ℝ => u (x + p.1 * p.2)) := by fun_prop
    exact (h.stronglyMeasurable.integral_prod_right' (ν:=band)).measurable
  let F := fun (n : ℕ) (v : ℝ) =>
    ENNReal.ofReal (K v) * ENNReal.ofReal (seg u x (-v / N n))
  let H := fun b (v : ℝ) => ENNReal.ofReal (K v) * ENNReal.ofReal b
  have total (b : ℝ) : (∫⁻ v, H b v) = ENNReal.ofReal b := by
    unfold H
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, k1, one_mul]
  have good : Tendsto (fun n => ∫⁻ v, F n v) atTop (𝓝 (∫⁻ v, H (u x) v)) := by
    apply tendsto_lintegral_of_dominated_convergence (H B)
    · intro n
      dsimp only [F]
      fun_prop
    · intro n
      exact Eventually.of_forall fun v => mul_le_mul_right (ENNReal.ofReal_le_ofReal (hb _)) _
    · rw [total]
      exact ENNReal.ofReal_ne_top
    · apply Eventually.of_forall
      intro v
      have hz : Tendsto (fun n => -v / N n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop N_grows
      exact ENNReal.Tendsto.const_mul
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (lim.comp hz))
        (Or.inr ENNReal.ofReal_ne_top)
  rw [total] at good
  exact good.congr fun n => (swap km um ul un x n).symm

noncomputable def T (K f : ℝ → ℝ) (l x : ℝ) : ℝ :=
  ∫ t, l * K (l*(x-t)) * f t

noncomputable def sample (K f : ℝ → ℝ) (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  T K f (N n / z.2) z.1

lemma meas_sample (km : Measurable K) (fm : Measurable f) (n : ℕ) :
    Measurable (sample K f n) := by
  have h : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      (N n / z.1.2) * K ((N n / z.1.2) * (z.1.1-z.2)) * f z.2) := by fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

/-- The L² hypothesis yields a common subsequence for almost every (x,s). -/
lemma select_scales (km : Measurable K) (fm : Measurable f) (gm : MemLp g 2 volume)
    (strong : Tendsto (fun l => ∫⁻ x, ENNReal.ofReal ((T K f l x - g x)^2))
      atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x, ∀ᵐ s ∂band,
      Tendsto (fun i => sample K f (ns i) (x,s)) atTop (𝓝 (g x)) := by
  let μ := (volume : Measure ℝ).prod band
  let err := fun n (z : ℝ × ℝ) => ENNReal.ofReal ((sample K f n z - g z.1)^2)
  have em (n : ℕ) : AEMeasurable (err n) μ := by
    have m : AEMeasurable (fun z : ℝ × ℝ => g z.1) μ :=
      gm.aestronglyMeasurable.comp_fst.aemeasurable
    exact (((meas_sample km fm n).aemeasurable.sub m).pow_const 2).ennreal_ofReal
  have lim : Tendsto (fun n => ∫⁻ z, err n z ∂μ) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε he
    obtain ⟨M, hm⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.mp strong ε he)
    filter_upwards [N_grows.eventually (eventually_ge_atTop M)] with n hn
    rw [lintegral_prod_symm _ (em n)]
    have H : (∫⁻ s, ∫⁻ x, err n (x,s) ∂volume ∂band) ≤ ∫⁻ _s, ε ∂band := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with s hs
      exact hm (N n / s) (hn.trans (le_div_self (N_pos n).le hs.1 hs.2))
    simpa only [lintegral_const, full_band, mul_one] using H
  have conv : TendstoInMeasure μ (sample K f) atTop (fun z => g z.1) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε he
    have ep : ENNReal.ofReal (ε^2) ≠ 0 := by positivity
    have b := ENNReal.Tendsto.div_const lim (Or.inr ep)
    rw [ENNReal.zero_div] at b
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b
      (fun _ => bot_le) ?_
    intro n
    refine (measure_mono ?_).trans (meas_ge_le_lintegral_div (em n) ep ENNReal.ofReal_ne_top)
    intro z hz
    change ε ≤ ‖sample K f n z - g z.1‖ at hz
    rw [Real.norm_eq_abs] at hz
    apply ENNReal.ofReal_le_ofReal
    exact (pow_le_pow_left₀ he.le hz 2).trans_eq (sq_abs _)
  obtain ⟨ns, inc, ae⟩ := conv.exists_seq_tendsto_ae
  exact ⟨ns, inc, Measure.ae_ae_of_ae_prod ae⟩

/-- The same convolution written in the coordinates of the fixed kernel. -/
lemma change_variables {l x : ℝ} (hl : 0 < l)
    (fi : Integrable (fun t => l * K (l*(x-t)) * f t)) :
    Integrable (fun v => K v * f (x - v/l)) ∧
      T K f l x = ∫ v, K v * f (x - v/l) := by
  let F := fun v : ℝ => K v * f (x-v/l)
  let H := fun t : ℝ => l * K (l*(x-t)) * f t
  have eq : (fun t => H (x-t)) = (fun t => l * F (l*t)) := by
    ext t
    simp only [H, F, sub_sub_cancel, mul_div_cancel_left₀ _ hl.ne', mul_assoc]
  constructor
  · apply (integrable_comp_mul_left_iff F hl.ne').mp
    have hi : Integrable (fun t => H (x-t)) := fi.comp_sub_left x
    rw [eq] at hi
    simpa only [← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul] using hi.const_mul l⁻¹
  · change (∫ t, H t) = ∫ v, F v
    rw [← integral_sub_left_eq_self H volume x, eq, integral_const_mul,
      Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hl), smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]

noncomputable def up (f : ℝ → ℝ) (σ m : ℝ) (t : ℝ) : ℝ := max (σ * f t + m) 0

lemma bound_sample (kn : ∀ t, 0 ≤ K t) (ki : Integrable K) (norm : (∫ t, K t) = 1)
    (fi : ∀ l : ℝ, 0 < l → ∀ x, Integrable (fun t => l * K (l*(x-t)) * f t))
    (x σ m : ℝ) (n : ℕ) :
    (∫⁻ s, ENNReal.ofReal (σ * sample K f n (x,s) + m) ∂band) ≤
    avg K (up f σ m) x n := by
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with s hs
  let l := N n / s
  have hl : 0 < l := div_pos (N_pos n) hs.1
  obtain ⟨it, eq⟩ := change_variables hl (fi l hl x)
  let H := fun v => σ * (K v * f (x-v/l)) + K v * m
  have ih : Integrable H := (it.const_mul σ).add (ki.mul_const m)
  have mass : σ * sample K f n (x,s) + m = ∫ v, H v := by
    change σ * T K f l x + m = _
    unfold H
    rw [integral_add (it.const_mul σ) (ki.mul_const m), integral_const_mul, integral_mul_const,
      norm, one_mul, eq]
  rw [mass]
  refine (ENNReal.ofReal_le_ofReal (integral_mono ih ih.pos_part (fun _ => le_max_left _ _))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal ih.pos_part (Eventually.of_forall fun _ => le_max_right _ _)]
  apply lintegral_mono
  intro v
  have shift : x-v/l = x+(-v/N n)*s := by
    dsimp only [l]
    rw [div_div_eq_mul_div]
    ring
  have he : max (H v) 0 = K v * up f σ m (x+(-v/N n)*s) := by
    dsimp only [H, up]
    rw [shift, mul_max_of_nonneg _ _ (kn v), mul_zero]
    congr 1
    ring
  dsimp only
  rw [he, ENNReal.ofReal_mul (kn v)]

lemma fatou (km : Measurable K) (fm : Measurable f) (kn : ∀ t, 0 ≤ K t)
    (ki : Integrable K) (norm : (∫ t, K t) = 1)
    (fi : ∀ l : ℝ, 0 < l → ∀ x, Integrable (fun t => l * K (l*(x-t)) * f t))
    (x y σ m : ℝ) {ns : ℕ → ℕ} (inc : StrictMono ns)
    (conv : ∀ᵐ s ∂band, Tendsto (fun i => sample K f (ns i) (x,s)) atTop (𝓝 y))
    (lim : Tendsto (avg K (up f σ m) x) atTop (𝓝 (ENNReal.ofReal (up f σ m x)))) :
    σ * y + m ≤ up f σ m x := by
  let F := fun (i : ℕ) (s : ℝ) => ENNReal.ofReal (σ * sample K f (ns i) (x,s) + m)
  have hm (i : ℕ) : Measurable (F i) := by
    have hs := meas_sample km fm (ns i)
    dsimp only [F]
    fun_prop
  have eq : (fun s => liminf (fun i => F i s) atTop) =ᵐ[band]
      (fun _ => ENNReal.ofReal (σ * y + m)) := by
    filter_upwards [conv] with s hs
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hs.const_mul σ).add_const m)).liminf_eq
  have b : (∫⁻ s, liminf (fun i => F i s) atTop ∂band) ≤
      liminf (fun i => avg K (up f σ m) x (ns i)) atTop := by
    apply (lintegral_liminf_le hm).trans
    exact liminf_le_liminf (Eventually.of_forall fun i =>
      bound_sample kn ki norm fi x σ m (ns i))
  rw [lintegral_congr_ae eq, lintegral_const, full_band, mul_one] at b
  exact (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ up f σ m x from le_max_right _ _)).mp
    (b.trans_eq (lim.comp inc.tendsto_atTop).liminf_eq)

lemma up_local (fl : LocallyIntegrable f volume) (σ m : ℝ) :
    LocallyIntegrable (up f σ m) volume := by
  apply locallyIntegrable_iff.mpr
  intro S hs
  exact (((fl.integrableOn_isCompact hs).const_mul σ).add
    ((locallyIntegrable_const m).integrableOn_isCompact hs)).pos_part

lemma up_growth (fl : LocallyIntegrable f volume) {σ : ℝ}
    (hg : Growth (fun x => max (σ * f x) 0)) (m : ℕ) : Growth (up f σ m) := by
  obtain ⟨C, hc⟩ := hg
  refine ⟨C + 2*m, ?_⟩
  intro R hr
  have iu := (up_local fl σ m).integrableOn_isCompact (isCompact_Icc (a:=-R) (b:=R))
  have ip : IntegrableOn (fun t => max (σ * f t) 0) (Icc (-R) R) :=
    ((fl.integrableOn_isCompact isCompact_Icc).const_mul σ).pos_part
  have im : IntegrableOn (fun _ => (m:ℝ)) (Icc (-R) R) :=
    integrableOn_const measure_Icc_lt_top.ne
  calc
    _ ≤ ∫ t in Icc (-R) R, max (σ * f t) 0 + (m:ℝ) := by
      apply integral_mono iu (ip.add im)
      intro t
      change max (σ * f t + (m:ℝ)) 0 ≤ max (σ * f t) 0 + (m:ℝ)
      exact max_le (add_le_add_left (le_max_left _ _) _)
        (add_nonneg (le_max_right _ _) (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [integral_add ip im, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (show -R ≤ R by linarith)]
      linarith [hc R hr]

lemma first_bound (km : Measurable K) (fm : Measurable f) (kn : ∀ t, 0 ≤ K t)
    (ki : Integrable K) (norm : (∫ t, K t) = 1) (fl : LocallyIntegrable f volume)
    (fi : ∀ l : ℝ, 0 < l → ∀ x, Integrable (fun t => l * K (l*(x-t)) * f t))
    {ns : ℕ → ℕ} (inc : StrictMono ns)
    (conv : ∀ᵐ x, ∀ᵐ s ∂band, Tendsto (fun i => sample K f (ns i) (x,s)) atTop (𝓝 (g x)))
    (σ : ℝ) (hg : Growth (fun x => max (σ * f x) 0)) :
    ∀ᵐ x, σ * g x ≤ σ * f x := by
  have all (m : ℕ) : ∀ᵐ x,
      Tendsto (avg K (up f σ m) x) atTop (𝓝 (ENNReal.ofReal (up f σ m x))) := by
    apply averaged km ki kn norm _ (up_local fl σ m) (fun t => le_max_right _ _)
      (up_growth fl hg m)
    unfold up
    fun_prop
  filter_upwards [conv, ae_all_iff.mpr all] with x hx ax
  obtain ⟨m, hm⟩ := exists_nat_ge (-(σ * f x))
  have h := fatou km fm kn ki norm fi x (g x) σ m inc hx (ax m)
  rw [up, max_eq_left (by linarith : 0 ≤ σ * f x + (m:ℝ))] at h
  linarith

lemma opposite (gm : MemLp g 2 volume) (fl : LocallyIntegrable f volume)
    {σ : ℝ} (hs : σ = 1 ∨ σ = -1) (h : ∀ᵐ x, σ * g x ≤ σ * f x) :
    Growth (fun x => max (-σ * f x) 0) := by
  obtain ⟨C, _, hg⟩ := OMA.R_mo_359854_R1_H2_R1.centeredL2 g gm
  refine ⟨C, ?_⟩
  intro R hr
  have ip : IntegrableOn (fun t => max (-σ * f t) 0) (Icc (-R) R) :=
    ((fl.integrableOn_isCompact isCompact_Icc).const_mul (-σ)).pos_part
  apply le_trans _ (hg R hr).2
  apply integral_mono_ae ip (hg R hr).1
  filter_upwards [ae_restrict_of_ae h] with t ht
  apply max_le _ (abs_nonneg _)
  rcases hs with rfl | rfl <;> linarith [neg_le_abs (g t), le_abs_self (g t)]

end AveragedScales

open AveragedScales in
theorem OMA.solution : OMA.R_mo_359854_R1_H2_R1.H1 := by
  intro K f g km kp ki norm fm fl fi gm strong signed
  obtain ⟨σ, hs, hg⟩ := signed
  obtain ⟨ns, inc, conv⟩ := select_scales km fm gm strong
  have bound := first_bound km fm (fun t => (kp t).le) ki norm fl fi inc conv
  have one := bound σ hg
  have two := bound (-σ) (opposite gm fl hs one)
  filter_upwards [one, two] with x h k
  rcases hs with rfl | rfl <;> linarith
