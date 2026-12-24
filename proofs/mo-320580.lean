import OMAStatements.S_mo_320580
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_320580

open MeasureTheory Filter
open scoped NNReal Topology ProbabilityTheory ENNReal

noncomputable def Fc : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) where
  seq t := if 1 ≤ t then ⊤ else ⊥
  mono' i j hij := by
    simp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hij) h2
    · exact bot_le
    · exact le_rfl
  le' i := by
    show (if 1 ≤ i then ⊤ else ⊥) ≤ _
    split_ifs
    · intro s _; exact MeasurableSet.of_discrete
    · exact bot_le

noncomputable def μ0 : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure μ0 := ⟨by
  simp [μ0]; rw [ENNReal.inv_two_add_inv_two]⟩

lemma Fc_ge {t : ℝ≥0} (h : 1 ≤ t) : Fc t = ⊤ := if_pos h
lemma Fc_lt {t : ℝ≥0} (h : ¬ 1 ≤ t) : Fc t = ⊥ := if_neg h

def g (ω : Bool) : ℝ := if ω then 3 else -3
noncomputable def Mp (t : ℝ≥0) (ω : Bool) : ℝ := if 1 ≤ t then g ω else 0
noncomputable def Lp (t : ℝ≥0) (ω : Bool) : ℝ := if 1 < t then g ω else 0
noncomputable def Ap (t : ℝ≥0) (_ : Bool) : ℝ := if 1 ≤ t then 3 else 0

lemma int_g : ∫ ω, g ω ∂μ0 = 0 := by
  simp only [μ0]
  rw [integral_add_measure (Integrable.of_finite.smul_measure (by simp))
    (Integrable.of_finite.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [g]

lemma mart_M : Martingale Mp Fc μ0 := by
  refine ⟨fun t => ?_, fun i j hij => ?_⟩
  · by_cases h : 1 ≤ t
    · rw [Fc_ge h]; exact (measurable_of_finite (Mp t)).stronglyMeasurable
    · rw [Fc_lt h]
      have : Mp t = fun _ => 0 := by funext ω; simp [Mp, h]
      rw [this]; exact stronglyMeasurable_const
  · by_cases h : 1 ≤ i
    · rw [Fc_ge h]
      have hj : 1 ≤ j := h.trans hij
      have : Mp j = Mp i := by funext ω; simp [Mp, h, hj]
      rw [this]
      change μ0[Mp i | Bool.instMeasurableSpace] =ᵐ[μ0] Mp i
      rw [condExp_of_stronglyMeasurable (le_refl _)
        (measurable_of_finite (Mp i)).stronglyMeasurable Integrable.of_finite]
    · rw [Fc_lt h, condExp_bot]
      have hi : Mp i = fun _ => 0 := by funext ω; simp [Mp, h]
      rw [hi]
      refine Filter.Eventually.of_forall (fun ω => ?_)
      by_cases hj : 1 ≤ j
      · have : Mp j = g := by funext ω; simp [Mp, hj]
        simp only [this, int_g]
      · have : Mp j = fun _ => 0 := by funext ω; simp [Mp, hj]
        simp [this]

lemma lv_eq : largeVariation Mp Lp 1 = Ap := by
  funext t ω
  simp only [largeVariation]
  rw [tsum_eq_single 1]
  · by_cases h : 1 ≤ t
    · cases ω <;> norm_num [Mp, Lp, Ap, h, g]
    · simp [Ap, h]
  · intro s hs
    have : Mp s ω - Lp s ω = 0 := by
      simp only [Mp, Lp]
      rcases lt_trichotomy s 1 with h | h | h
      · simp [not_le.2 h, not_lt.2 h.le]
      · exact absurd h hs
      · simp [h.le, h]
    simp [this]

theorem solution_aux : ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool))
    (M L A : ℝ≥0 → Bool → ℝ),
    Martingale M F μ ∧
    (∀ t ω, Tendsto (fun s => M s ω) (𝓝[Set.Ici t] t) (𝓝 (M t ω))) ∧
    (∀ t ω, Tendsto (fun s => M s ω) (𝓝[Set.Iio t] t) (𝓝 (L t ω))) ∧
    IsStronglyPredictable F A ∧ (∀ ω, A 0 ω = 0 ∧ Monotone (fun t => A t ω)) ∧
    Martingale (largeVariation M L 1 - A) F μ ∧
    (∀ᵐ ω ∂μ,
      2 < |M 1 ω - (largeVariation M L 1 1 ω - A 1 ω) -
        (L 1 ω - (largeVariation M L 1 0 ω - A 0 ω))|) := by
  refine ⟨μ0, inferInstance, Fc, Mp, Lp, Ap, mart_M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ω
    by_cases h : 1 ≤ t
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [Mp, h, le_trans h hs]
    · apply tendsto_const_nhds.congr'
      have : Set.Iio (1:ℝ≥0) ∈ 𝓝[Set.Ici t] t :=
        nhdsWithin_le_nhds (Iio_mem_nhds (not_le.1 h))
      filter_upwards [this] with s hs
      simp [Mp, h, not_le.2 (show s < 1 from hs)]
  · intro t ω
    by_cases h : 1 < t
    · apply tendsto_const_nhds.congr'
      have : Set.Ioi (1:ℝ≥0) ∈ 𝓝[Set.Iio t] t :=
        nhdsWithin_le_nhds (Ioi_mem_nhds h)
      filter_upwards [this] with s hs
      simp [Mp, Lp, h, (show (1:ℝ≥0) < s from hs).le]
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      have : s < 1 := lt_of_lt_of_le hs (not_lt.1 h)
      simp [Mp, Lp, h, not_le.2 this]
  · unfold IsStronglyPredictable
    have hset : Set.Ici (1 : ℝ≥0) ×ˢ (Set.univ : Set Bool) =
        ⋂ n : ℕ, Set.Ioi (1 - 1 / ((n:ℝ≥0) + 2)) ×ˢ (Set.univ : Set Bool) := by
      ext ⟨t, ω⟩
      simp only [Set.mem_prod, Set.mem_Ici, Set.mem_univ, and_true, Set.mem_iInter, Set.mem_Ioi]
      constructor
      · intro h n
        refine lt_of_lt_of_le ?_ h
        apply tsub_lt_self one_pos
        positivity
      · intro h
        by_contra hlt
        rw [not_le] at hlt
        have hpos : (0:ℝ≥0) < 1 - t := tsub_pos_of_lt hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        have hn2 := h n
        have h2 : (1:ℝ≥0) / ((n:ℝ≥0) + 2) ≤ 1 / ((n:ℝ≥0) + 1) := by
          apply one_div_le_one_div_of_le (by positivity); simp
        have h3 : 1 - t ≤ 1 / ((n:ℝ≥0) + 2) := by
          have h4 : (1:ℝ≥0) ≤ t + 1 / ((n:ℝ≥0) + 2) := tsub_le_iff_right.1 hn2.le
          exact tsub_le_iff_left.2 h4
        exact absurd (lt_of_le_of_lt (h3.trans h2) hn) (lt_irrefl _)
    have : Function.uncurry Ap = (Set.Ici (1 : ℝ≥0) ×ˢ (Set.univ : Set Bool)).indicator
        (fun _ => (3:ℝ)) := by
      funext p; obtain ⟨t, ω⟩ := p
      simp [Ap, Set.indicator, Function.uncurry]
    rw [this]
    refine (stronglyMeasurable_const).indicator ?_
    rw [hset]
    exact MeasurableSet.iInter fun n => measurableSet_predictable_Ioi_prod MeasurableSet.univ
  · intro ω
    refine ⟨by simp [Ap], fun s t hst => ?_⟩
    simp only [Ap]
    split_ifs with h1 h2 <;> first | exact absurd (h1.trans hst) h2 | norm_num
  · rw [lv_eq, sub_self]; exact martingale_zero _ _ _
  · rw [lv_eq]
    refine Filter.Eventually.of_forall (fun ω => ?_)
    cases ω <;> norm_num [Mp, Lp, Ap, g]
end OMA.S_mo_320580

theorem OMA.solution : type_of% @OMA.S_mo_320580.main := OMA.S_mo_320580.solution_aux
