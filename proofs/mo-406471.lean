import OMAStatements.S_mo_406471

-- Crux: For every separable metric space X with its Borel measurable space,
-- every probability measure μ on X, every A : Set X and every s : ℝ≥0,
-- if for every x ∈ A and every δ > 0 there is an r with 0 < r < δ and
-- (ENNReal.ofReal r) ^ (s : ℝ) ≤ μ (Metric.ball x r), then
-- μH[s] A ≤ (8 : ℝ≥0∞) ^ (s : ℝ).

open Filter MeasureTheory MeasureTheory.Measure Set Metric TopologicalSpace
open scoped ENNReal NNReal Topology

namespace OMA

private theorem hausdorff_le_of_fine_balls
    {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : Set X) (s : ℝ≥0)
    (h : ∀ x ∈ A, ∀ δ > (0 : ℝ), ∃ r ∈ Ioo 0 δ,
      (ENNReal.ofReal r) ^ (s : ℝ) ≤ μ (ball x r)) :
    μH[s] A ≤ (8 : ℝ≥0∞) ^ (s : ℝ) := by
  classical
  let δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hδ (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  choose r hr hmass using fun (k : ℕ) (x : A) => h x x.property (δ k) (hδ k)
  choose u _hu hdis hcover using fun k =>
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball
      (univ : Set A) Subtype.val (r k) (δ k) (fun x _ => (hr k x).2.le) 4 (by norm_num)
  let B (k : ℕ) (i : u k) := ball (i.val : X) (r k i)
  let C (k : ℕ) (i : u k) := ball (i.val : X) (4 * r k i)
  letI (k : ℕ) : Countable (u k) :=
    ((hdis k).countable_of_isOpen (fun _ _ => isOpen_ball)
      (fun x _ => ⟨x.val, mem_ball_self (hr k x).1⟩)).to_subtype
  have hdiam (k : ℕ) (i : u k) : ediam (C k i) ≤ 8 * ENNReal.ofReal (r k i) := by
    calc
      ediam (C k i) ≤ 2 * ENNReal.ofReal (4 * r k i) := by
        dsimp [C]
        rw [← Metric.eball_ofReal]
        exact Metric.ediam_eball_le
      _ = 8 * ENNReal.ofReal (r k i) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num [← mul_assoc]
  have ht : Tendsto (fun k => 8 * ENNReal.ofReal (δ k)) atTop (𝓝 0) := by
    have htδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ENNReal.Tendsto.const_mul (a := 8) (ENNReal.tendsto_ofReal htδ) (Or.inr ENNReal.ofNat_ne_top)
  have hH := hausdorffMeasure_le_liminf_tsum (s : ℝ) A _ ht C
    (Eventually.of_forall fun k i =>
      (hdiam k i).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hr k i).2.le) _))
    (Eventually.of_forall fun k x hx => by
      obtain ⟨i, hi, hsub⟩ := hcover k ⟨x, hx⟩ (mem_univ _)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hsub (mem_ball_self (hr k ⟨x, hx⟩).1)⟩)
  refine hH.trans (liminf_le_of_le (by isBoundedDefault) fun a ha => ?_)
  obtain ⟨k, hk⟩ := ha.exists
  refine hk.trans ?_
  have hsum : (∑' i, μ (B k i)) ≤ 1 := by
    rw [← measure_iUnion ((hdis k).subtype _ _) (fun _ => isOpen_ball.measurableSet)]
    exact (measure_mono (subset_univ _)).trans_eq (measure_univ)
  calc
    (∑' i, ediam (C k i) ^ (s : ℝ)) ≤
        ∑' i, (8 : ℝ≥0∞) ^ (s : ℝ) * μ (B k i) := by
      refine ENNReal.tsum_le_tsum fun i => ?_
      calc
        ediam (C k i) ^ (s : ℝ) ≤ (8 * ENNReal.ofReal (r k i)) ^ (s : ℝ) :=
          ENNReal.rpow_le_rpow (hdiam k i) s.coe_nonneg
        _ = (8 : ℝ≥0∞) ^ (s : ℝ) * (ENNReal.ofReal (r k i)) ^ (s : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ s.coe_nonneg
        _ ≤ (8 : ℝ≥0∞) ^ (s : ℝ) * μ (B k i) := mul_le_mul_right (hmass k i) _
    _ = (8 : ℝ≥0∞) ^ (s : ℝ) * ∑' i, μ (B k i) := ENNReal.tsum_mul_left
    _ ≤ (8 : ℝ≥0∞) ^ (s : ℝ) := by simpa only [mul_one] using
      (mul_le_mul_right hsum ((8 : ℝ≥0∞) ^ (s : ℝ)))


private theorem le_dimH_of_uniform_balls
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (A : Set X) (s : ℝ≥0) (hA : 0 < μ A)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x ∈ A, ∀ r ∈ Ioo 0 δ, μ (ball x r) ≤ (ENNReal.ofReal r) ^ (s : ℝ)) :
    (s : ℝ≥0∞) ≤ dimH A := by
  have hdom : OuterMeasure.restrict A μ.toOuterMeasure ≤
      (μH[s] : Measure X).toOuterMeasure := by
    rw [MeasureTheory.Measure.hausdorffMeasure, Measure.mkMetric_toOuterMeasure]
    refine OuterMeasure.le_mkMetric _ _ (ENNReal.ofReal (δ / 2)) (by positivity) ?_
    intro T hT
    rw [OuterMeasure.restrict_apply, Measure.coe_toOuterMeasure]
    rcases (T ∩ A).eq_empty_or_nonempty with he | ⟨x, hxT, hxA⟩
    · simp [he]
    have hfin : ediam T ≠ ⊤ := (hT.trans_lt ENNReal.ofReal_lt_top).ne
    let d := (ediam T).toReal
    have hd : ENNReal.ofReal d = ediam T := ENNReal.ofReal_toReal hfin
    have hdδ : d < δ := by
      have hdle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hT
      rw [ENNReal.toReal_ofReal (by positivity)] at hdle
      dsimp [d]
      linarith
    have ht : Tendsto (fun r : ℝ => (ENNReal.ofReal r) ^ (s : ℝ))
        (𝓝[>] d) (𝓝 (ediam T ^ (s : ℝ))) := by
      rw [← hd]
      have hid : Tendsto (fun r : ℝ => r) (𝓝[>] d) (𝓝 d) := nhdsWithin_le_nhds
      exact (ENNReal.tendsto_ofReal hid).ennrpow_const _
    apply ge_of_tendsto ht
    filter_upwards [(nhdsGT_basis d).mem_of_mem hdδ] with r hr
    have hrd : ediam T < ENNReal.ofReal r :=
      hd ▸ (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hr.1
    have hsub : T ∩ A ⊆ ball x r := fun y hy =>
      edist_lt_ofReal.mp ((edist_le_ediam_of_mem hy.1 hxT).trans_lt hrd)
    exact (measure_mono hsub).trans (h x hxA r ⟨ENNReal.toReal_nonneg.trans_lt hr.1, hr.2⟩)
  apply le_dimH_of_hausdorffMeasure_ne_zero
  have hh := hdom A
  rw [OuterMeasure.restrict_apply, inter_self, Measure.coe_toOuterMeasure,
    Measure.coe_toOuterMeasure] at hh
  exact (hA.trans_le hh).ne'


private theorem quotient_lt_iff {m : ℝ≥0∞} (hm : m ≠ ⊤) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) {s : ℝ≥0} (hs : 0 < s) :
    (if m = 0 then ⊤ else ENNReal.ofReal (Real.log m.toReal / Real.log r)) < (s : ℝ≥0∞) ↔
      (ENNReal.ofReal r) ^ (s : ℝ) < m := by
  by_cases hm0 : m = 0
  · simp [hm0]
  have hmpos : 0 < m.toReal := ENNReal.toReal_pos hm0 hm
  have hspos : 0 < (s : ℝ) := by exact_mod_cast hs
  rw [if_neg hm0, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hspos,
    div_lt_iff_of_neg (Real.log_neg hr hr1), ← Real.log_rpow hr,
    Real.log_lt_log_iff (Real.rpow_pos_of_pos hr _) hmpos,
    ENNReal.ofReal_rpow_of_pos hr]
  exact (ENNReal.ofReal_lt_ofReal_iff hmpos).symm.trans (by rw [ENNReal.ofReal_toReal hm])

end OMA

open OMA OMA.S_mo_406471 in
theorem OMA.solution : type_of% @OMA.S_mo_406471.main := by
  classical
  intro n μ hμ
  let X := EuclideanSpace ℝ (Fin n)
  let D := ⨅ (E : Set X) (_ : 0 < μ E), dimH E
  change essInf (lowerLocalDimension μ) μ = D
  apply le_antisymm
  · refine le_iInf₂ fun E hE => ?_
    by_contra! hlt
    obtain ⟨t, ht₁, ht₂⟩ := exists_between hlt
    lift t to ℝ≥0 using ht₂.ne_top
    have ht : 0 < t := by
      exact ENNReal.coe_pos.mp (bot_le.trans_lt ht₁)
    let δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
    have hδ (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
    have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    let A (k : ℕ) : Set X := {x ∈ E | ∀ r ∈ Ioo 0 (δ k),
      μ (ball x r) ≤ (ENNReal.ofReal r) ^ (t : ℝ)}
    have hAE : ∀ᵐ x ∂μ, x ∈ E → x ∈ ⋃ k, A k := by
      filter_upwards [ae_lt_of_lt_essInf ht₂] with x hx hxE
      unfold lowerLocalDimension at hx
      obtain ⟨ε, hε, hsmall⟩ :=
        (nhdsGT_basis (0 : ℝ)).eventually_iff.mp (eventually_lt_of_lt_liminf hx)
      obtain ⟨k, hk⟩ := (hδlim.eventually (gt_mem_nhds (lt_min hε zero_lt_one))).exists
      refine mem_iUnion.2 ⟨k, hxE, fun r hr => ?_⟩
      have hmin : r < min ε 1 := hr.2.trans hk
      have hlog := hsmall ⟨hr.1, hmin.trans_le (min_le_left _ _)⟩
      exact le_of_not_gt fun hmass => hlog.not_gt
        ((quotient_lt_iff (measure_ne_top μ _) hr.1
          (hmin.trans_le (min_le_right _ _)) ht).2 hmass)
    have hpos : 0 < μ (⋃ k, A k) :=
      hE.trans_le (measure_mono_ae hAE)
    obtain ⟨k, hk⟩ : ∃ k, 0 < μ (A k) := by
      by_contra! hn
      exact hpos.ne' (measure_iUnion_null_iff.2 fun k => le_antisymm (hn k) bot_le)
    exact ht₁.not_ge ((le_dimH_of_uniform_balls μ (A k) t hk (hδ k) fun _ hx => hx.2).trans
      (dimH_mono fun _ hx => hx.1))
  · by_contra! hlt
    obtain ⟨t, ht₁, ht₂⟩ := exists_between hlt
    lift t to ℝ≥0 using ht₂.ne_top
    have ht : 0 < t := by
      exact ENNReal.coe_pos.mp (bot_le.trans_lt ht₁)
    let A : Set X := {x | lowerLocalDimension μ x < (t : ℝ≥0∞)}
    have hA : 0 < μ A := by
      by_contra! hzero
      have hAE : ∀ᵐ x ∂μ, (t : ℝ≥0∞) ≤ lowerLocalDimension μ x := by
        rw [ae_iff]
        simpa only [not_le] using le_antisymm hzero bot_le
      exact ht₁.not_ge (le_essInf_of_ae_le _ hAE)
    have hbound := hausdorff_le_of_fine_balls μ A t (fun x hx δ hδ => by
      change lowerLocalDimension μ x < (t : ℝ≥0∞) at hx
      unfold lowerLocalDimension at hx
      have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hx
      obtain ⟨r, hlog, hr⟩ :=
        (hfreq.and_eventually ((nhdsGT_basis (0 : ℝ)).mem_of_mem (lt_min hδ zero_lt_one))).exists
      exact ⟨r, ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩,
        ((quotient_lt_iff (measure_ne_top μ _) hr.1
          (hr.2.trans_le (min_le_right _ _)) ht).1 hlog).le⟩)
    have hdim : dimH A ≤ (t : ℝ≥0∞) :=
      dimH_le_of_hausdorffMeasure_ne_top (hbound.trans_lt
        (ENNReal.rpow_lt_top_of_nonneg t.coe_nonneg ENNReal.ofNat_ne_top)).ne
    exact ht₂.not_ge ((iInf₂_le (f := fun (E : Set X) (_ : 0 < μ E) => dimH E) A hA).trans hdim)

