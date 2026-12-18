import OMAStatements.S_mo_449939
import Mathlib
open OMA.S_mo_449939
open MeasureTheory Set Metric
open scoped ENNReal NNReal
namespace OMA449
variable {Y : Type*} [MetricSpace Y]
lemma iso_smul (g : Iso Y) : Isometry (fun x : Y => g • x) := g.property

lemma sub_smul (Γ : Subgroup (Iso Y)) (g : Γ) :
    Isometry (fun x : Y => g • x) := iso_smul g.val

def qmk (Γ : Subgroup (Iso Y)) : Y → OrbitSpace Γ := Quotient.mk _

lemma cq (Γ : Subgroup (Iso Y)) : Continuous (qmk Γ : Y → _) :=
  continuous_quot_mk

lemma qsmul (Γ : Subgroup (Iso Y)) (g : Γ) (x : Y) :
    qmk Γ (g • x) = qmk Γ x :=
  Quotient.sound ⟨g, rfl⟩

lemma open_q_image (Γ : Subgroup (Iso Y)) {U : Set Y} (hU : IsOpen U) :
    IsOpen (qmk Γ '' U) := by
  change IsOpen (qmk Γ ⁻¹' (qmk Γ '' U))
  have eq : qmk Γ ⁻¹' (qmk Γ '' U) = ⋃ g : Γ, (fun x : Y => g • x) ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨y, hy, he⟩
      obtain ⟨g, hg⟩ := Quotient.exact he
      exact ⟨g, (show g • x = y from hg).symm ▸ hy⟩
    · rintro ⟨g, hg⟩
      exact ⟨g • x, hg, qsmul Γ g x⟩
  rw [eq]
  exact isOpen_iUnion (fun g => hU.preimage (sub_smul Γ g).continuous)

lemma core (Γ : Subgroup (Iso Y)) (h : CompactSpace (OrbitSpace Γ)) (o : Y) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Y, ∃ g : Γ, dist (g • x) o < R := by
  classical
  let U : ℕ → Set (OrbitSpace Γ) := fun n => qmk Γ '' ball o (n : ℝ)
  have hc : (univ : Set (OrbitSpace Γ)) ⊆ ⋃ n, U n := by
    intro q _
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x o)
    exact mem_iUnion.mpr ⟨n, x, hn, rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun n => open_q_image Γ isOpen_ball) hc
  refine ⟨(s.sup id : ℕ) + 1, by positivity, fun x => ?_⟩
  obtain ⟨n, hn, y, hy, he⟩ := mem_iUnion₂.mp (hs (mem_univ (qmk Γ x)))
  obtain ⟨g, hg⟩ := Quotient.exact he
  refine ⟨g, ?_⟩
  rw [show g • x = y from hg]
  have hns : n ≤ s.sup id := Finset.le_sup (f := id) hn
  exact lt_trans hy (by exact_mod_cast Nat.lt_succ_of_le hns)

lemma count_group [ProperSpace Y] (Γ : Subgroup (Iso Y))
    [ProperlyDiscontinuousSMul Γ Y] (o : Y) : Countable Γ := by
  let S : ℕ → Set Γ := fun n => {g | ((fun x : Y => g • x) '' {o} ∩ closedBall o n).Nonempty}
  have hS (n : ℕ) : (S n).Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image isCompact_singleton (isCompact_closedBall _ _)
  have he : (⋃ n, S n) = univ := by
    apply eq_univ_of_forall
    intro g
    obtain ⟨n, hn⟩ := exists_nat_gt (dist (g • o) o)
    exact mem_iUnion.mpr ⟨n, g • o, ⟨⟨o, rfl, rfl⟩, le_of_lt hn⟩⟩
  exact countable_univ_iff.mp (he ▸ countable_iUnion (fun n => (hS n).countable))

noncomputable def bump (o : Y) (R : ℝ) (x : Y) : ℝ≥0 := (R - dist x o).toNNReal

lemma bump_cont (o : Y) (R : ℝ) : Continuous (bump o R) :=
  by unfold bump; fun_prop

lemma bump_zero (o : Y) (R : ℝ) {x : Y} (hx : x ∉ closedBall o R) :
    bump o R x = 0 := by
  exact Real.toNNReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_ge hx))

lemma cutoff [ProperSpace Y] (Γ : Subgroup (Iso Y)) [ProperlyDiscontinuousSMul Γ Y]
    [CompactSpace (OrbitSpace Γ)] (o : Y) :
    ∃ w : CompactlySupportedContinuousMap Y ℝ≥0,
      ∀ x : Y, (∑' g : Γ, (w (g • x) : ℝ≥0∞)) = 1 := by
  classical
  obtain ⟨R, hR, hcore⟩ := core Γ inferInstance o
  let b := bump o R
  let D : Y → ℝ≥0 := fun x => ∑' g : Γ, b (g • x)
  have loc (x : Y) : ∃ s : Finset Γ, ∀ y ∈ closedBall x 1, ∀ g ∉ s, b (g • y) = 0 := by
    have h := ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (Γ := Γ) (isCompact_closedBall x 1) (isCompact_closedBall o R)
    refine ⟨h.toFinset, fun y hy g hg => bump_zero o R ?_⟩
    intro hh
    exact hg (h.mem_toFinset.mpr ⟨g • y, ⟨y, hy, rfl⟩, hh⟩)
  have hd : Continuous D := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨s, hs⟩ := loc x
    have he : D =ᶠ[nhds x] (fun y => ∑ g ∈ s, b (g • y)) := by
      filter_upwards [closedBall_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with y hy
      exact tsum_eq_sum (hs y hy)
    exact (continuousAt_congr he).mpr
      (continuous_finset_sum s (fun g _ => (bump_cont o R).comp (sub_smul Γ g).continuous)).continuousAt
  have hp (x : Y) : D x ≠ 0 := by
    obtain ⟨g, hg⟩ := hcore x
    obtain ⟨s, hs⟩ := loc x
    have hx : x ∈ closedBall x 1 := by simp
    have hbg : 0 < b (g • x) := Real.toNNReal_pos.mpr (sub_pos.mpr hg)
    have hgs : g ∈ s := by
      by_contra hn
      exact hbg.ne' (hs x hx g hn)
    rw [show D x = ∑ i ∈ s, b (i • x) from tsum_eq_sum (hs x hx)]
    exact (lt_of_lt_of_le hbg (Finset.single_le_sum (f := fun i : Γ => b (i • x)) (fun i _ => zero_le) hgs)).ne'
  let w : CompactlySupportedContinuousMap Y ℝ≥0 :=
    ⟨⟨fun x => b x / D x, (bump_cont o R).div hd hp⟩,
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall o R) (by
        intro x hx
        by_contra hn
        exact hx (show bump o R x / D x = 0 by rw [bump_zero o R hn, zero_div]))⟩
  refine ⟨w, fun x => ?_⟩
  have hi (g : Γ) : D (g • x) = D x := by
    simp only [D, ← mul_smul]
    exact (Equiv.mulRight g).tsum_eq (fun i : Γ => b (i • x))
  obtain ⟨s, hs⟩ := loc x
  have hx : x ∈ closedBall x 1 := by simp
  change (∑' g : Γ, ((b (g • x) / D (g • x) : ℝ≥0) : ℝ≥0∞)) = 1
  simp only [hi, div_eq_mul_inv, ENNReal.coe_mul]
  rw [ENNReal.tsum_mul_right]
  have hb : (∑' g : Γ, (b (g • x) : ℝ≥0∞)) = (D x : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := s) (fun g hg => by simp [hs x hx g hg])]
    have he : D x = ∑ g ∈ s, b (g • x) := tsum_eq_sum (hs x hx)
    rw [he]
    simp
  rw [hb, ← ENNReal.coe_mul, mul_inv_cancel₀ (hp x), ENNReal.coe_one]

lemma transport [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [SFinite μ] (Γ : Subgroup (Iso Y)) [Countable Γ]
    (hm : ∀ g : Iso Y, MeasurePreserving (fun x : Y => g • x) μ μ)
    (w : Y → ℝ≥0∞) (hw : Measurable w)
    (hs : ∀ x : Y, (∑' g : Γ, w (g • x)) = 1)
    (k : Y → Y → ℝ≥0∞) (hk : Measurable (Function.uncurry k))
    (hi : ∀ (g : Γ) (x y : Y), k (g • x) (g • y) = k x y) :
    (∫⁻ x, w x * (∫⁻ y, k x y ∂μ) ∂μ) =
      ∫⁻ y, w y * (∫⁻ x, k x y ∂μ) ∂μ := by
  have mx (x : Y) : Measurable (k x) :=
    hk.comp (measurable_const.prodMk measurable_id)
  have my (y : Y) : Measurable (fun x => k x y) :=
    hk.comp (measurable_id.prodMk measurable_const)
  have mg (g : Γ) : Measurable (fun x : Y => g • x) := (hm g.val).measurable
  have change_y (g : Γ) (x : Y) :
      (∫⁻ y, w (g • y) * k x y ∂μ) = ∫⁻ y, w y * k (g • x) y ∂μ := by
    have h := (hm g.val).lintegral_comp (hw.mul (mx (g • x)))
    change (∫⁻ y, w (g • y) * k (g • x) (g • y) ∂μ) = (∫⁻ y, w y * k (g • x) y ∂μ) at h
    simpa only [hi] using h
  calc
    _ = ∫⁻ x, ∫⁻ y, ∑' g : Γ, (w x * w y * k (g • x) y) ∂μ ∂μ := by
      apply lintegral_congr
      intro x
      rw [← lintegral_const_mul _ (mx x)]
      calc
        _ = ∫⁻ y, ∑' g : Γ, w x * (w (g • y) * k x y) ∂μ := by
          apply lintegral_congr
          intro y
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hs, one_mul]
        _ = _ := by
          rw [lintegral_tsum (f := fun g : Γ => fun y => w x * (w (g • y) * k x y)) (fun g : Γ => ((hw.comp (mg g)).mul (mx x)).const_mul (w x) |>.aemeasurable),
              lintegral_tsum (f := fun g : Γ => fun y => w x * w y * k (g • x) y) (fun g : Γ => (hw.const_mul _ |>.mul (mx (g • x))).aemeasurable)]
          apply tsum_congr
          intro g
          simp only [mul_assoc]
          rw [lintegral_const_mul (f := fun y => w (g • y) * k x y) _ ((hw.comp (mg g)).mul (mx x)),
            lintegral_const_mul (f := fun y => w y * k (g • x) y) _ (hw.mul (mx (g • x))), change_y]
    _ = ∫⁻ y, ∫⁻ x, ∑' g : Γ, (w x * w y * k (g • x) y) ∂μ ∂μ := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      apply Measurable.tsum
      intro g
      exact ((hw.comp measurable_fst).mul (hw.comp measurable_snd)).mul
        (hk.comp (((mg g).comp measurable_fst).prodMk measurable_snd))
    _ = _ := by
      apply lintegral_congr
      intro y
      rw [← lintegral_const_mul _ (my y)]
      calc
        _ = ∑' g : Γ, ∫⁻ x, w x * w y * k (g • x) y ∂μ :=
          lintegral_tsum (fun g => ((hw.mul measurable_const).mul ((my y).comp (mg g))).aemeasurable)
        _ = ∑' g : Γ, ∫⁻ x, w (g⁻¹ • x) * w y * k x y ∂μ := by
          apply tsum_congr
          intro g
          have hmeas : Measurable (fun x => w (g⁻¹ • x) * w y * k x y) :=
            (((hw.comp (mg g⁻¹)).mul measurable_const).mul (my y))
          have h := (hm g.val).lintegral_comp hmeas
          change (∫⁻ x, w (g⁻¹ • (g • x)) * w y * k (g • x) y ∂μ) = (∫⁻ x, w (g⁻¹ • x) * w y * k x y ∂μ) at h
          simpa only [inv_smul_smul] using h
        _ = ∑' g : Γ, ∫⁻ x, w (g • x) * w y * k x y ∂μ :=
          (Equiv.inv Γ).tsum_eq (fun g => ∫⁻ x, w (g • x) * w y * k x y ∂μ)
        _ = _ := by
          rw [← lintegral_tsum (f := fun g : Γ => fun x => w (g • x) * w y * k x y) (fun g : Γ => (((hw.comp (mg g)).mul measurable_const).mul (my y)).aemeasurable)]
          apply lintegral_congr
          intro x
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, hs, one_mul]

lemma cont_desc {E : Type*} [TopologicalSpace E] (Γ : Subgroup (Iso Y))
    {f : Y → E} (hf : Continuous f) (hi : ∀ (g : Γ) (y : Y), f (g • y) = f y) :
    Continuous (descend Γ f hi) :=
  (isQuotientMap_quot_mk.continuous_iff).mpr hf

lemma wc_meas [MeasurableSpace Y] [BorelSpace Y]
    (w : CompactlySupportedContinuousMap Y ℝ≥0) :
    Measurable (fun x => (w x : ℝ≥0∞)) :=
  ENNReal.continuous_coe.measurable.comp w.continuous.measurable

lemma wc_finite [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (w : CompactlySupportedContinuousMap Y ℝ≥0) :
    (∫⁻ x, (w x : ℝ≥0∞) ∂μ) < ∞ := by
  have h : Integrable (fun x => (w x : ℝ)) μ :=
    (NNReal.continuous_coe.comp w.continuous).integrable_of_hasCompactSupport
      (by
        have he : Function.support (fun x => (w x : ℝ)) = Function.support w := by
          ext x; simp [Function.mem_support]
        exact HasCompactSupport.of_support_subset_isCompact w.hasCompactSupport
          (he ▸ subset_closure))
  have hh := h.hasFiniteIntegral
  rw [HasFiniteIntegral] at hh
  convert hh using 2
  ext x
  simp [Real.enorm_eq_ofReal_abs, abs_of_nonneg (w x).coe_nonneg]

lemma weighted [MeasurableSpace Y] (Γ : Subgroup (Iso Y))
    (μ : Measure Y) (ν : Measure (OrbitSpace Γ)) (hv : IsQuotientMeasure Γ μ ν)
    (w : CompactlySupportedContinuousMap Y ℝ≥0)
    (hs : ∀ x : Y, (∑' g : Γ, (w (g • x) : ℝ≥0∞)) = 1)
    (f : C(Y, ℝ≥0)) (hi : ∀ (g : Γ) (x : Y), f (g • x) = f x) :
    (∫⁻ q, ((descend Γ (⇑f) hi q : ℝ≥0) : ℝ≥0∞) ∂ν) =
      ∫⁻ x, (w x : ℝ≥0∞) * (f x : ℝ≥0∞) ∂μ := by
  let v : CompactlySupportedContinuousMap Y ℝ≥0 :=
    ⟨⟨fun x => w x * f x, w.continuous.mul f.continuous⟩,
      w.hasCompactSupport.mul_right⟩
  have hp (q : OrbitSpace Γ) : periodize Γ v q = ((descend Γ (⇑f) hi q : ℝ≥0) : ℝ≥0∞) := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    change (∑' g : Γ, ((w (g • x) * f (g • x) : ℝ≥0) : ℝ≥0∞)) = (f x : ℝ≥0∞)
    simp only [hi, ENNReal.coe_mul, ENNReal.tsum_mul_right, hs, one_mul]
  simpa only [hp, show ∀ x, (v x : ℝ≥0∞) = (w x : ℝ≥0∞) * (f x : ℝ≥0∞) from fun x => ENNReal.coe_mul _ _] using hv v

lemma mass [MeasurableSpace Y] (Γ : Subgroup (Iso Y))
    (μ : Measure Y) (ν : Measure (OrbitSpace Γ)) (hv : IsQuotientMeasure Γ μ ν)
    (w : CompactlySupportedContinuousMap Y ℝ≥0)
    (hs : ∀ x : Y, (∑' g : Γ, (w (g • x) : ℝ≥0∞)) = 1) :
    ν univ = ∫⁻ x, (w x : ℝ≥0∞) ∂μ := by
  have hp (q : OrbitSpace Γ) : periodize Γ w q = 1 := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact hs x
  simpa only [hp, lintegral_one] using hv w

lemma null_cut [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) (Γ : Subgroup (Iso Y)) [Countable Γ]
    (hm : ∀ g : Iso Y, MeasurePreserving (fun x : Y => g • x) μ μ)
    (w : Y → ℝ≥0∞) (hw : Measurable w)
    (hs : ∀ x : Y, (∑' g : Γ, w (g • x)) = 1)
    (S : Set Y) (hS : MeasurableSet S)
    (hSi : ∀ (g : Γ) (x : Y), g • x ∈ S ↔ x ∈ S) :
    (μ.withDensity w) S = 0 ↔ μ S = 0 := by
  rw [withDensity_apply _ hS]
  constructor
  · intro hn
    rw [← lintegral_indicator_one hS]
    calc
      _ = ∫⁻ x, ∑' g : Γ, (S.indicator w) (g • x) ∂μ := by
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ S
        · simp only [indicator_of_mem hx, Pi.one_apply]
          simpa only [indicator_of_mem ((hSi _ x).mpr hx)] using (hs x).symm
        · simp [hx, fun g : Γ => (hSi g x).not.mpr hx]
      _ = 0 := by
        rw [lintegral_tsum (f := fun g : Γ => fun x => S.indicator w (g • x))
          (fun g => ((hw.indicator hS).comp (hm g.val).measurable).aemeasurable)]
        have hz (g : Γ) : (∫⁻ x, S.indicator w (g • x) ∂μ) = 0 := by
          calc
            _ = ∫⁻ x, S.indicator w x ∂μ := (hm g.val).lintegral_comp (hw.indicator hS)
            _ = 0 := by rw [lintegral_indicator hS, hn]
        simp [hz]
  · intro hn
    rw [Measure.restrict_eq_zero.mpr hn, lintegral_zero_measure]

lemma ae_eq_of_ineq {Z : Type*} [MeasurableSpace Z] {m : Measure Z}
    {f g : Z → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hle : f ≤ᵐ[m] g) (ht : (∫⁻ x, g x ∂m) ≠ ∞)
    (hi : (∫⁻ x, g x ∂m) ≤ ∫⁻ x, f x ∂m) : f =ᵐ[m] g := by
  have e : (∫⁻ x, f x + (g x - f x) ∂m) = ∫⁻ x, g x ∂m := by
    apply lintegral_congr_ae
    filter_upwards [hle] with x hx
    exact add_tsub_cancel_of_le hx
  rw [lintegral_add_left hf] at e
  have he : (∫⁻ x, g x - f x ∂m) = 0 := by
    have hh := le_antisymm hi (lintegral_mono_ae hle)
    rw [← hh] at e
    exact (ENNReal.add_right_inj ht).mp (e.trans (add_zero _).symm)
  filter_upwards [hle, (lintegral_eq_zero_iff (hg.sub hf)).mp he] with x hx hh
  exact le_antisymm hx (tsub_eq_zero_iff_le.mp hh)

lemma push_int {Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Y) {w : Y → ℝ≥0∞} {q : Y → Z} {f : Z → ℝ≥0∞}
    (hw : Measurable w) (hq : Measurable q) (hf : Measurable f) :
    (∫⁻ z, f z ∂Measure.map q (μ.withDensity w)) =
      ∫⁻ x, w x * f (q x) ∂μ := by
  rw [lintegral_map hf hq]
  exact lintegral_withDensity_eq_lintegral_mul μ hw (hf.comp hq)

noncomputable def kernel (S T : Set Y) (L : ℝ) (x y : Y) : ℝ≥0∞ :=
  ((S ×ˢ T) ∩ {p : Y × Y | dist p.1 p.2 < L}).indicator 1 (x, y)

lemma kernel_meas [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {S T : Set Y} (hS : MeasurableSet S) (hT : MeasurableSet T) (L : ℝ) :
    Measurable (Function.uncurry (kernel S T L)) :=
  measurable_const.indicator ((hS.prod hT).inter
    (measurableSet_lt (continuous_fst.dist continuous_snd).measurable measurable_const))

lemma kernel_sym (S T : Set Y) (L : ℝ) (x y : Y) :
    kernel S T L x y = kernel T S L y x := by
  classical
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ T <;>
    simp [kernel, indicator, hx, hy, dist_comm x y]

lemma kernel_row [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y)
    (S : Set Y) {T : Set Y} (hT : MeasurableSet T) (L : ℝ) (x : Y) :
    (∫⁻ y, kernel S T L x y ∂μ) =
      S.indicator (fun z => μ (T ∩ ball z L)) x := by
  classical
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, ← lintegral_indicator_one (hT.inter measurableSet_ball)]
    apply lintegral_congr
    intro y
    simp [kernel, indicator, hx, dist_comm x y, mem_ball]
  · simp [kernel, indicator, hx]

lemma ball_eq [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y)
    (hm : ∀ g : Iso Y, MeasurePreserving (fun x : Y => g • x) μ μ)
    {T : Set Y} (hT : MeasurableSet T)
    (hTi : ∀ (g : Iso Y) (x : Y), g • x ∈ T ↔ x ∈ T)
    (L : ℝ) (g : Iso Y) (x : Y) :
    μ (T ∩ ball (g • x) L) = μ (T ∩ ball x L) := by
  rw [← (hm g).measure_preimage (hT.inter measurableSet_ball).nullMeasurableSet]
  congr 1
  ext y
  simp [mem_ball, hTi, (iso_smul g).dist_eq]

lemma some_ball [MeasurableSpace Y] (μ : Measure Y) (o : Y) {T : Set Y}
    (hT : μ T ≠ 0) : ∃ n : ℕ, μ (T ∩ ball o n) ≠ 0 := by
  by_contra! h
  have he : T = ⋃ n : ℕ, T ∩ ball o n := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_ball]
    exact ⟨fun hx => let ⟨n, hn⟩ := exists_nat_gt (dist x o); ⟨n, hx, hn⟩,
      fun ⟨n, hx, _⟩ => hx⟩
  exact hT (he.symm ▸ measure_iUnion_null h)

lemma top_invariant (g : Iso Y) (x : Y) :
    qmk (⊤ : Subgroup (Iso Y)) (g • x) = qmk (⊤ : Subgroup (Iso Y)) x :=
  qsmul ⊤ ⟨g, trivial⟩ x

lemma q_meas [MeasurableSpace Y] :
    @Measurable Y (OrbitSpace (⊤ : Subgroup (Iso Y)))
      inferInstance (MeasurableSpace.map (qmk ⊤) inferInstance) (qmk ⊤) :=
  fun _ hs => hs

lemma top_desc_meas [MeasurableSpace Y] {E : Type*} [MeasurableSpace E]
    {f : Y → E} (hf : Measurable f)
    (hi : ∀ (g : (⊤ : Subgroup (Iso Y))) (x : Y), f (g • x) = f x) :
    @Measurable (OrbitSpace (⊤ : Subgroup (Iso Y))) E
      (MeasurableSpace.map (qmk ⊤) inferInstance) inferInstance (descend ⊤ f hi) :=
  fun _ hs => hf hs

lemma mul_le_int {Z : Type*} [MeasurableSpace Z] {m : Measure Z}
    {f : Z → ℝ≥0∞} (hf : Measurable f) (C : ℝ≥0∞) (hb : ∀ z, f z ≤ C)
    (hC : C < ∞) [IsFiniteMeasure m] : (∫⁻ z, f z ∂m) < ∞ :=
  lt_of_le_of_lt (lintegral_mono hb) (by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hC (measure_lt_top m univ))

set_option maxHeartbeats 1000000 in
lemma proportional [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] [SFinite μ]
    (o : Y) (Γ₁ Γ₂ : Subgroup (Iso Y)) [CompactSpace (OrbitSpace Γ₁)]
    [Countable Γ₁] [Countable Γ₂]
    (hm : ∀ g : Iso Y, MeasurePreserving (fun x : Y => g • x) μ μ)
    (w₁ w₂ : Y → ℝ≥0∞) (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hs₁ : ∀ x : Y, (∑' g : Γ₁, w₁ (g • x)) = 1)
    (hs₂ : ∀ x : Y, (∑' g : Γ₂, w₂ (g • x)) = 1)
    (ht₁ : (∫⁻ x, w₁ x ∂μ) < ∞) (ht₂ : (∫⁻ x, w₂ x ∂μ) < ∞)
    (hp₂ : (∫⁻ x, w₂ x ∂μ) ≠ 0)
    (f : Y → ℝ≥0∞) (hf : Measurable f) (hfi : ∀ (g : Iso Y) x, f (g • x) = f x) :
    (∫⁻ x, w₁ x * f x ∂μ) =
      ((∫⁻ x, w₁ x ∂μ) / (∫⁻ x, w₂ x ∂μ)) * (∫⁻ x, w₂ x * f x ∂μ) := by
  classical
  let Z := OrbitSpace (⊤ : Subgroup (Iso Y))
  let q : Y → Z := qmk ⊤
  letI : MeasurableSpace Z := MeasurableSpace.map q inferInstance
  have hq : Measurable q := q_meas
  let ρ₁ : Measure Z := Measure.map q (μ.withDensity w₁)
  let ρ₂ : Measure Z := Measure.map q (μ.withDensity w₂)
  have int₁ (a : Z → ℝ≥0∞) (ha : Measurable a) :
      (∫⁻ z, a z ∂ρ₁) = ∫⁻ x, w₁ x * a (q x) ∂μ := push_int μ hw₁ hq ha
  have int₂ (a : Z → ℝ≥0∞) (ha : Measurable a) :
      (∫⁻ z, a z ∂ρ₂) = ∫⁻ x, w₂ x * a (q x) ∂μ := push_int μ hw₂ hq ha
  have m₁ : ρ₁ univ = ∫⁻ x, w₁ x ∂μ := by simpa using int₁ (fun _ => 1) measurable_const
  have m₂ : ρ₂ univ = ∫⁻ x, w₂ x ∂μ := by simpa using int₂ (fun _ => 1) measurable_const
  letI : IsFiniteMeasure ρ₁ := ⟨m₁ ▸ ht₁⟩
  letI : IsFiniteMeasure ρ₂ := ⟨m₂ ▸ ht₂⟩
  have null₁ (S : Set Z) (hS : MeasurableSet S) : ρ₁ S = 0 ↔ μ (q ⁻¹' S) = 0 := by
    rw [show ρ₁ S = (μ.withDensity w₁) (q ⁻¹' S) from Measure.map_apply hq hS]
    exact null_cut μ Γ₁ hm w₁ hw₁ hs₁ _ (hq hS) (fun g x => by
      change qmk ⊤ (g.val • x) ∈ S ↔ qmk ⊤ x ∈ S
      rw [top_invariant g.val x])
  have null₂ (S : Set Z) (hS : MeasurableSet S) : ρ₂ S = 0 ↔ μ (q ⁻¹' S) = 0 := by
    rw [show ρ₂ S = (μ.withDensity w₂) (q ⁻¹' S) from Measure.map_apply hq hS]
    exact null_cut μ Γ₂ hm w₂ hw₂ hs₂ _ (hq hS) (fun g x => by
      change qmk ⊤ (g.val • x) ∈ S ↔ qmk ⊤ x ∈ S
      rw [top_invariant g.val x])
  have hac : ρ₁ ≪ ρ₂ := by
    apply Measure.AbsolutelyContinuous.mk
    intro S hS hzero
    exact (null₁ S hS).mpr ((null₂ S hS).mp hzero)
  let r := ρ₁.rnDeriv ρ₂
  have hr : Measurable r := Measure.measurable_rnDeriv _ _
  have hom (a : Z → ℝ≥0∞) (ha : Measurable a) :
      (∫⁻ z, a z ∂ρ₁) = ∫⁻ z, r z * a z ∂ρ₂ := by
    have hh := lintegral_withDensity_eq_lintegral_mul ρ₂ hr ha
    rw [show ρ₂.withDensity r = ρ₁ from Measure.withDensity_rnDeriv_eq _ _ hac] at hh
    exact hh
  let t := ρ₁ univ / ρ₂ univ
  have ht : t ≠ ∞ := ENNReal.div_ne_top (m₁ ▸ ht₁.ne) (m₂ ▸ hp₂)
  have mean : (∫⁻ z, r z ∂ρ₂) = ρ₁ univ := by
    simpa using (hom (fun _ => 1) measurable_const).symm
  have maint : (∫⁻ _ : Z, t ∂ρ₂) = ρ₁ univ := by
    rw [lintegral_const]
    exact ENNReal.div_mul_cancel (m₂ ▸ hp₂) (m₂ ▸ ht₂.ne)
  let P : Set Z := {z | t < r z}
  have hP : MeasurableSet P := measurableSet_lt measurable_const hr
  have sep : ρ₂ P = 0 ∨ ρ₂ Pᶜ = 0 := by
    by_contra! h
    let S : Set Y := q ⁻¹' P
    let T : Set Y := q ⁻¹' Pᶜ
    have hS : MeasurableSet S := hq hP
    have hT : MeasurableSet T := hq hP.compl
    have hTi (g : Iso Y) (x : Y) : g • x ∈ T ↔ x ∈ T := by
      simp only [T, mem_preimage, q, top_invariant]
    have hSi (g : Iso Y) (x : Y) : g • x ∈ S ↔ x ∈ S := by
      simp only [S, mem_preimage, q, top_invariant]
    have hTpos : μ T ≠ 0 := fun hn => h.2 ((null₂ _ hP.compl).mpr hn)
    obtain ⟨n, hn⟩ := some_ball μ o hTpos
    obtain ⟨R, hR, hcore⟩ := core Γ₁ inferInstance o
    let L : ℝ := n + R
    let k := kernel S T L
    have hk : Measurable (Function.uncurry k) := kernel_meas hS hT L
    have kinv (g : Iso Y) (x y : Y) : k (g • x) (g • y) = k x y := by
      simp only [k, kernel, indicator, mem_inter_iff, mem_prod, mem_setOf_eq,
        hSi, hTi, (iso_smul g).dist_eq, Pi.one_apply]
    let a : Y → ℝ≥0∞ := fun x => ∫⁻ y, k x y ∂μ
    let b : Y → ℝ≥0∞ := fun y => ∫⁻ x, k x y ∂μ
    have a_eq (x : Y) : a x = S.indicator (fun z => μ (T ∩ ball z L)) x :=
      kernel_row μ S hT L x
    have b_eq (y : Y) : b y = T.indicator (fun z => μ (S ∩ ball z L)) y := by
      simp only [b, k, kernel_sym S T L]
      exact kernel_row μ T hS L y
    have ai (g : (⊤ : Subgroup (Iso Y))) (x : Y) : a (g • x) = a x := by
      rw [a_eq, a_eq]
      change S.indicator (fun z => μ (T ∩ ball z L)) (g.val • x) = _
      simp only [indicator, hSi g.val, ball_eq μ hm hT hTi L g.val]
    have bi (g : (⊤ : Subgroup (Iso Y))) (x : Y) : b (g • x) = b x := by
      rw [b_eq, b_eq]
      change T.indicator (fun z => μ (S ∩ ball z L)) (g.val • x) = _
      simp only [indicator, hTi g.val, ball_eq μ hm hS hSi L g.val]
    let A : Z → ℝ≥0∞ := descend ⊤ a ai
    let B : Z → ℝ≥0∞ := descend ⊤ b bi
    have hA : Measurable A := top_desc_meas hk.lintegral_prod_right ai
    have hB : Measurable B := top_desc_meas hk.lintegral_prod_left bi
    have b₁ : (∫⁻ z, A z ∂ρ₁) = ∫⁻ z, B z ∂ρ₁ := by
      rw [int₁ A hA, int₁ B hB]
      exact transport μ Γ₁ hm w₁ hw₁ hs₁ k hk (fun g => kinv g.val)
    have b₂ : (∫⁻ z, A z ∂ρ₂) = ∫⁻ z, B z ∂ρ₂ := by
      rw [int₂ A hA, int₂ B hB]
      exact transport μ Γ₂ hm w₂ hw₂ hs₂ k hk (fun g => kinv g.val)
    let C := μ (closedBall o (L + R))
    have cfin : C < ∞ := (isCompact_closedBall _ _).measure_lt_top
    have Ab (z : Z) : A z ≤ C := by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep z
      obtain ⟨g, hg⟩ := hcore x
      change a x ≤ C
      rw [a_eq]
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, ← ball_eq μ hm hT hTi L g.val x]
        apply measure_mono
        intro y hy
        have hdist : dist y (g • x) < L := hy.2
        exact (dist_triangle y (g • x) o).trans (by linarith)
      · rw [indicator_of_notMem hx]
        exact zero_le
    have Ap (z : Z) (hz : z ∈ P) : 0 < A z := by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep z
      obtain ⟨g, hg⟩ := hcore x
      change a x > 0
      rw [a_eq, indicator_of_mem (show x ∈ S from hz), ← ball_eq μ hm hT hTi L g.val x]
      refine lt_of_lt_of_le (pos_iff_ne_zero.mpr hn) (measure_mono ?_)
      intro y hy
      refine ⟨hy.1, ?_⟩
      have hh : dist y o < (n : ℝ) := hy.2
      have hg' := dist_comm o (g • x)
      exact (dist_triangle y o (g • x)).trans_lt (by linarith)
    have Az (z : Z) (hz : z ∉ P) : A z = 0 := by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep z
      change a x = 0
      rw [a_eq, indicator_of_notMem (show x ∉ S from hz)]
    have Bz (z : Z) (hz : z ∈ P) : B z = 0 := by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep z
      change b x = 0
      rw [b_eq, indicator_of_notMem (show x ∉ T from not_not_intro hz)]
    have compare : (∫⁻ z, r z * A z ∂ρ₂) ≤ ∫⁻ z, t * A z ∂ρ₂ := by
      rw [← hom A hA, b₁, hom B hB, lintegral_const_mul _ hA, b₂, ← lintegral_const_mul _ hB]
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ P
      · simp [Bz z hz]
      · exact mul_le_mul_left (le_of_not_gt hz) _
    have cp (z : Z) : t * A z ≤ r z * A z := by
      by_cases hz : z ∈ P
      · exact mul_le_mul_left (le_of_lt hz) _
      · simp [Az z hz]
    have he := ae_eq_of_ineq (hA.const_mul t) (hr.mul hA) (Filter.Eventually.of_forall cp)
      (by
        change (∫⁻ z, r z * A z ∂ρ₂) ≠ ∞
        rw [← hom A hA]
        exact (mul_le_int hA C Ab cfin).ne) compare
    apply h.1
    have he' : ρ₂ {z | ¬ t * A z = r z * A z} = 0 := ae_iff.mp he
    refine measure_mono_null (fun z hz => ?_) he'
    change ¬ t * A z = r z * A z
    rw [mul_comm t, mul_comm (r z)]
    exact (ENNReal.mul_lt_mul_right (Ap z hz).ne' ((Ab z).trans_lt cfin).ne hz).ne
  have rc : r =ᵐ[ρ₂] (fun _ => t) := by
    rcases sep with h | h
    · have hle : r ≤ᵐ[ρ₂] (fun _ => t) := ae_iff.mpr (by simpa only [not_le] using h)
      exact ae_eq_of_ineq hr measurable_const hle (by rw [maint]; exact measure_ne_top _ _)
        (by rw [maint, mean])
    · have hle : (fun _ => t) ≤ᵐ[ρ₂] r := ae_iff.mpr
        (measure_mono_null (t := Pᶜ) (fun z hz hzP => hz (le_of_lt (show t < r z from hzP))) h)
      exact (ae_eq_of_ineq measurable_const hr hle (by rw [mean]; exact measure_ne_top _ _)
        (by rw [maint, mean])).symm
  let F : Z → ℝ≥0∞ := descend ⊤ f (fun g => hfi g.val)
  have hF : Measurable F := top_desc_meas hf _
  rw [← m₁, ← m₂]
  change (∫⁻ x, w₁ x * F (q x) ∂μ) = (t * ∫⁻ x, w₂ x * F (q x) ∂μ)
  rw [← int₁ F hF, ← int₂ F hF, hom F hF, ← lintegral_const_mul _ hF]
  exact lintegral_congr_ae (rc.mono (fun z hz => congrArg (· * F z) hz))

lemma pos_mass [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) (hμ : μ ≠ 0) (Γ : Subgroup (Iso Y)) [Countable Γ]
    (hm : ∀ g : Iso Y, MeasurePreserving (fun x : Y => g • x) μ μ)
    (w : CompactlySupportedContinuousMap Y ℝ≥0)
    (hs : ∀ x : Y, (∑' g : Γ, (w (g • x) : ℝ≥0∞)) = 1) :
    (∫⁻ x, (w x : ℝ≥0∞) ∂μ) ≠ 0 := by
  have hh := null_cut μ Γ hm _ (wc_meas w) hs univ MeasurableSet.univ (fun _ _ => by simp)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hh
  exact fun h => Measure.measure_univ_ne_zero.mpr hμ (hh.mp h)

lemma weighted_real [MeasurableSpace Y] (Γ : Subgroup (Iso Y))
    (μ : Measure Y) (ν : Measure (OrbitSpace Γ)) (hv : IsQuotientMeasure Γ μ ν)
    (w : CompactlySupportedContinuousMap Y ℝ≥0)
    (hs : ∀ x : Y, (∑' g : Γ, (w (g • x) : ℝ≥0∞)) = 1)
    (f : Y → ℝ) (hf : Continuous f) (hi : ∀ (g : Γ) (x : Y), f (g • x) = f x) :
    (∫⁻ q, ENNReal.ofReal (descend Γ f hi q) ∂ν) =
      ∫⁻ x, (w x : ℝ≥0∞) * ENNReal.ofReal (f x) ∂μ := by
  let v : C(Y, ℝ≥0) := ⟨fun x => (f x).toNNReal, by fun_prop⟩
  have hvi (g : Γ) (x : Y) : v (g • x) = v x := congrArg Real.toNNReal (hi g x)
  have he (q : OrbitSpace Γ) :
      ENNReal.ofReal (descend Γ f hi q) = ((descend Γ (⇑v) hvi q : ℝ≥0) : ℝ≥0∞) := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rfl
  rw [show (∫⁻ q, ENNReal.ofReal (descend Γ f hi q) ∂ν) =
    ∫⁻ q, ((descend Γ (⇑v) hvi q : ℝ≥0) : ℝ≥0∞) ∂ν from lintegral_congr he]
  exact weighted Γ μ ν hv w hs v hvi

lemma descend_integrable [MeasurableSpace Y] [BorelSpace Y] (Γ : Subgroup (Iso Y)) [CompactSpace (OrbitSpace Γ)]
    (ν : Measure (OrbitSpace Γ)) [IsFiniteMeasure ν] (f : Y → ℝ)
    (hf : Continuous f) (hi : ∀ (g : Γ) (x : Y), f (g • x) = f x) :
    Integrable (descend Γ f hi) ν := by
  letI : OpensMeasurableSpace (OrbitSpace Γ) := ⟨by
    apply MeasurableSpace.generateFrom_le
    intro s hs
    change MeasurableSet (qmk Γ ⁻¹' s)
    exact (IsOpen.preimage (cq Γ) hs).measurableSet⟩
  exact (cont_desc Γ hf hi).integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))

set_option maxHeartbeats 1000000 in
lemma independence : Independence False := by
  classical
  intro Y _ _ _ _ μ _ hμ hm φ hφ Γ₁ Γ₂ hΓ₁ hΓ₂ _ _ ν₁ ν₂ hv₁ hv₂
  have hY : Nonempty Y := by
    by_contra! h
    letI : IsEmpty Y := h
    exact hμ (Subsingleton.elim _ _)
  let o : Y := Classical.choice hY
  letI : ProperlyDiscontinuousSMul Γ₁ Y := hΓ₁.1
  letI : ProperlyDiscontinuousSMul Γ₂ Y := hΓ₂.1
  letI : CompactSpace (OrbitSpace Γ₁) := hΓ₁.2
  letI : CompactSpace (OrbitSpace Γ₂) := hΓ₂.2
  letI : Countable Γ₁ := count_group Γ₁ o
  letI : Countable Γ₂ := count_group Γ₂ o
  obtain ⟨w₁, hs₁⟩ := cutoff Γ₁ o
  obtain ⟨w₂, hs₂⟩ := cutoff Γ₂ o
  have hmass₁ := mass Γ₁ μ ν₁ hv₁ w₁ hs₁
  have hmass₂ := mass Γ₂ μ ν₂ hv₂ w₂ hs₂
  have f₁ := wc_finite μ w₁
  have f₂ := wc_finite μ w₂
  have p₁ := pos_mass μ hμ Γ₁ hm w₁ hs₁
  have p₂ := pos_mass μ hμ Γ₂ hm w₂ hs₂
  letI : IsFiniteMeasure ν₁ := ⟨hmass₁ ▸ f₁⟩
  letI : IsFiniteMeasure ν₂ := ⟨hmass₂ ▸ f₂⟩
  have corr (ψ : Y → ℝ) (hc : Continuous ψ) (hi : ∀ (g : Iso Y) x, ψ (g • x) = ψ x) :
      (∫⁻ q, ENNReal.ofReal (descend Γ₁ ψ (fun g => hi g.val) q) ∂ν₁) =
        (ν₁ univ / ν₂ univ) * (∫⁻ q, ENNReal.ofReal (descend Γ₂ ψ (fun g => hi g.val) q) ∂ν₂) := by
    rw [weighted_real Γ₁ μ ν₁ hv₁ w₁ hs₁ ψ hc, weighted_real Γ₂ μ ν₂ hv₂ w₂ hs₂ ψ hc,
      hmass₁, hmass₂]
    exact proportional μ o Γ₁ Γ₂ hm _ _ (wc_meas w₁) (wc_meas w₂) hs₁ hs₂ f₁ f₂ p₂
      _ (ENNReal.continuous_ofReal.measurable.comp hc.measurable)
      (fun g x => congrArg ENNReal.ofReal (hi g x))
  have cp := corr (⇑φ) φ.continuous hφ
  have cn := corr (fun x => -φ x) φ.continuous.neg (fun g x => congrArg Neg.neg (hφ g x))
  have neg_desc (Γ : Subgroup (Iso Y)) (q : OrbitSpace Γ) :
      descend Γ (fun x => -φ x) (fun g x => congrArg Neg.neg (hφ g.val x)) q =
        -descend Γ (⇑φ) (fun g => hφ g.val) q := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rfl
  simp only [neg_desc] at cn
  unfold OMA.S_mo_449939.average
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    (descend_integrable Γ₁ ν₁ _ φ.continuous (fun g => hφ g.val)),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    (descend_integrable Γ₂ ν₂ _ φ.continuous (fun g => hφ g.val))]
  rw [cp, cn, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_div, ← mul_sub, ← mul_assoc]
  have h₁ : (ν₁ univ).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hmass₁ ▸ p₁) (measure_ne_top _ _)).ne'
  simp [div_eq_mul_inv, ← mul_assoc, h₁]

end OMA449

theorem OMA.solution : type_of% @OMA.S_mo_449939.main := by
  exact ⟨OMA449.independence, fun h => (h OMA449.independence).elim⟩
