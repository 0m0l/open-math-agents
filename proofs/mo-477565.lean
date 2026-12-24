-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_477565
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi

namespace OMA.P_mo_477565

open MeasureTheory Set Filter Topology Metric
open scoped BigOperators ContDiff ENNReal NNReal Manifold Convolution Pointwise
open OMA.S_mo_477565

noncomputable section

/-! ### Section 1: Manifold chart reduction and smooth volume gluing -/

private lemma measurableSet_preimage_inter_open {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    {f : α → β} {U : Set α} (hU : IsOpen U) (hf : ContinuousOn f U)
    {A : Set β} (hA : MeasurableSet A) :
    MeasurableSet (f ⁻¹' A ∩ U) := by
  have hcont : Continuous (U.domRestrict f) := hf.domRestrict
  have hpre : MeasurableSet ((U.domRestrict f) ⁻¹' A) := hcont.measurable hA
  have himg := (MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image.mpr hpre
  convert himg using 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, exists_and_right,
    exists_eq_right]
  tauto

private lemma image_inter_source_eq {d : ℕ} {M : Type} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M (Space d)) (A : Set M) :
    e '' (A ∩ e.source) = e.symm ⁻¹' A ∩ e.target := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxA, hxs⟩, rfl⟩
    exact ⟨by simpa [e.left_inv hxs] using hxA, e.map_source hxs⟩
  · rintro ⟨hyA, hyt⟩
    exact ⟨e.symm y, ⟨hyA, e.map_target hyt⟩, e.right_inv hyt⟩

private lemma chart_measure_eq {d : ℕ} {M : Type} [TopologicalSpace M] [MeasurableSpace M]
    [BorelSpace M] [ChartedSpace (Space d) M] {μ : Measure M}
    (hμ : HasSmoothVolume (d := d) μ) (e : atlas (Space d) M) :
    ∃ w : Space d → ℝ,
      ContDiffOn ℝ ∞ w e.val.target ∧ (∀ y ∈ e.val.target, 0 < w y) ∧
      μ.restrict e.val.source =
        Measure.map e.val.symm
          ((volume.restrict e.val.target).withDensity (fun y => ENNReal.ofReal (w y))) := by
  obtain ⟨w, hw_diff, hw_pos, hw_meas⟩ := hμ e
  refine ⟨w, hw_diff, hw_pos, ?_⟩
  set ν := (volume.restrict e.val.target).withDensity (fun y => ENNReal.ofReal (w y))
  have hν_ac : ν ≪ volume.restrict e.val.target := withDensity_absolutelyContinuous _ _
  have hsymm_am : AEMeasurable e.val.symm ν :=
    (e.val.continuousOn_symm.aemeasurable e.val.open_target.measurableSet).mono_ac hν_ac
  ext A hA
  rw [Measure.restrict_apply hA, Measure.map_apply_of_aemeasurable hsymm_am hA]
  have hcompl : ν e.val.targetᶜ = 0 := hν_ac (by
    rw [Measure.restrict_apply e.val.open_target.measurableSet.compl, compl_inter_self, measure_empty])
  have hinter : ν (e.val.symm ⁻¹' A) = ν (e.val.symm ⁻¹' A ∩ e.val.target) := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc ν (e.val.symm ⁻¹' A)
        ≤ ν (e.val.symm ⁻¹' A ∩ e.val.target ∪ e.val.targetᶜ) :=
          measure_mono (fun y hy => by by_cases h : y ∈ e.val.target <;> simp [hy, h])
      _ ≤ ν (e.val.symm ⁻¹' A ∩ e.val.target) + ν e.val.targetᶜ := measure_union_le _ _
      _ = ν (e.val.symm ⁻¹' A ∩ e.val.target) := by rw [hcompl, add_zero]
  have hpre_meas : MeasurableSet (e.val.symm ⁻¹' A ∩ e.val.target) :=
    measurableSet_preimage_inter_open e.val.open_target e.val.continuousOn_symm hA
  rw [hinter, withDensity_apply _ hpre_meas,
    Measure.restrict_restrict hpre_meas,
    inter_assoc, inter_self, ← image_inter_source_eq]
  exact hw_meas (A ∩ e.val.source) (hA.inter e.val.open_source.measurableSet) inter_subset_right

private lemma compact_support_localize {d : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    (e : OpenPartialHomeomorph M (Space d)) {χ u : M → ℝ}
    (hχ : tsupport χ ⊆ e.source) :
    IsCompact (e '' tsupport χ) ∧
      Function.support (localize e χ u) ⊆ e '' tsupport χ ∧
      HasCompactSupport (localize e χ u) := by
  have hK : IsCompact (tsupport χ) := (isClosed_tsupport χ).isCompact
  have hEK : IsCompact (e '' tsupport χ) :=
    hK.image_of_continuousOn (e.continuousOn.mono hχ)
  have hsupp : Function.support (localize e χ u) ⊆ e '' tsupport χ := by
    intro y hy
    simp only [Function.mem_support, localize, indicator_apply_ne_zero] at hy
    obtain ⟨hyt, hne⟩ := hy
    have hχne : χ (e.symm y) ≠ 0 := left_ne_zero_of_mul hne
    exact ⟨e.symm y, subset_tsupport χ hχne, e.right_inv hyt⟩
  exact ⟨hEK, hsupp, HasCompactSupport.of_support_subset_isCompact hEK hsupp⟩

private lemma stronglyMeasurable_indicator_comp_chart {d : ℕ} {M : Type}
    [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (e : OpenPartialHomeomorph M (Space d)) {g : Space d → ℝ} (hg : StronglyMeasurable g) :
    StronglyMeasurable (e.source.indicator (g ∘ e)) := by
  refine Measurable.stronglyMeasurable ?_
  intro s hs
  have h1 : MeasurableSet (e ⁻¹' (g ⁻¹' s) ∩ e.source) :=
    measurableSet_preimage_inter_open e.open_source e.continuousOn (hg.measurable hs)
  by_cases h0 : (0 : ℝ) ∈ s
  · have heq : (e.source.indicator (g ∘ e)) ⁻¹' s = (e ⁻¹' (g ⁻¹' s) ∩ e.source) ∪ e.sourceᶜ := by
      ext x
      by_cases hx : x ∈ e.source <;> simp [hx, h0]
    rw [heq]
    exact h1.union e.open_source.measurableSet.compl
  · have heq : (e.source.indicator (g ∘ e)) ⁻¹' s = e ⁻¹' (g ⁻¹' s) ∩ e.source := by
      ext x
      by_cases hx : x ∈ e.source <;> simp [hx, h0]
    rw [heq]
    exact h1

private lemma ae_eq_indicator_of_localize {d : ℕ} {M : Type} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] [ChartedSpace (Space d) M] {μ : Measure M}
    (hμ : HasSmoothVolume (d := d) μ) (e : atlas (Space d) M) {χ u : M → ℝ}
    (hχ : tsupport χ ⊆ e.val.source) {g : Space d → ℝ}
    (hgv : g =ᵐ[volume] localize e.val χ u) :
    e.val.source.indicator (g ∘ e.val) =ᵐ[μ] (fun x => χ x * u x) := by
  obtain ⟨w, _, _, hmeas⟩ := chart_measure_eq hμ e
  set ν := (volume.restrict e.val.target).withDensity (fun y => ENNReal.ofReal (w y))
  have hν_ac : ν ≪ volume.restrict e.val.target := withDensity_absolutelyContinuous _ _
  have hsymm_am : AEMeasurable e.val.symm ν :=
    (e.val.continuousOn_symm.aemeasurable e.val.open_target.measurableSet).mono_ac hν_ac
  have hnull_y : volume {y ∈ e.val.target | g y ≠ localize e.val χ u y} = 0 :=
    measure_mono_null (fun y hy => hy.2) (ae_iff.mp hgv)
  obtain ⟨S, hS_sub, hS_meas, hS_zero⟩ := exists_measurable_superset_of_null hnull_y
  have hT_meas : MeasurableSet (e.val ⁻¹' S ∩ e.val.source) :=
    measurableSet_preimage_inter_open e.val.open_source e.val.continuousOn hS_meas
  set f : M → ℝ := e.val.source.indicator (g ∘ e.val)
  have hsub : {x : M | ¬ f x = χ x * u x} ⊆ e.val ⁻¹' S ∩ e.val.source := by
    intro x hx
    by_cases hxs : x ∈ e.val.source
    · refine ⟨?_, hxs⟩
      apply hS_sub
      refine ⟨e.val.map_source hxs, ?_⟩
      have hx' : g (e.val x) ≠ χ x * u x := by
        simpa [f, indicator_of_mem hxs] using hx
      simpa [localize, e.val.map_source hxs, e.val.left_inv hxs] using hx'
    · exfalso; apply hx
      have : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxs (hχ h))
      simp [f, hxs, this]
  change ∀ᵐ x ∂μ, f x = χ x * u x
  rw [ae_iff]
  refine measure_mono_null hsub ?_
  have h1 : μ (e.val ⁻¹' S ∩ e.val.source) =
      (μ.restrict e.val.source) (e.val ⁻¹' S ∩ e.val.source) := by
    rw [Measure.restrict_apply hT_meas, inter_assoc, inter_self]
  rw [h1, hmeas, Measure.map_apply_of_aemeasurable hsymm_am hT_meas]
  refine le_antisymm ?_ zero_le
  calc ν (e.val.symm ⁻¹' (e.val ⁻¹' S ∩ e.val.source))
      ≤ ν (S ∩ e.val.target ∪ e.val.targetᶜ) := by
        refine measure_mono (fun y hy => ?_)
        by_cases hyt : y ∈ e.val.target
        · left; exact ⟨by simpa [e.val.right_inv hyt] using hy.1, hyt⟩
        · right; exact hyt
    _ ≤ ν (S ∩ e.val.target) + ν e.val.targetᶜ := measure_union_le _ _
    _ = 0 := by
        have hSν : ν (S ∩ e.val.target) = 0 :=
          hν_ac (by
            rw [Measure.restrict_apply (hS_meas.inter e.val.open_target.measurableSet)]
            exact measure_mono_null (inter_subset_left.trans inter_subset_left) hS_zero)
        have hcν : ν e.val.targetᶜ = 0 :=
          hν_ac (by
            rw [Measure.restrict_apply e.val.open_target.measurableSet.compl, compl_inter_self, measure_empty])
        rw [hSν, hcν, add_zero]

private lemma memLp_of_localize {d : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [ChartedSpace (Space d) M] {μ : Measure M}
    (hμ : HasSmoothVolume (d := d) μ) (e : atlas (Space d) M) {χ u : M → ℝ}
    (hχ : tsupport χ ⊆ e.val.source) {q : ℝ} (hq : 0 < q)
    (hv : MemLp (localize e.val χ u) (ENNReal.ofReal q) volume) :
    MemLp (fun x => χ x * u x) (ENNReal.ofReal q) μ := by
  obtain ⟨w, hw_diff, _, hmeas⟩ := chart_measure_eq hμ e
  set ν := (volume.restrict e.val.target).withDensity (fun y => ENNReal.ofReal (w y))
  have hν_ac : ν ≪ volume.restrict e.val.target := withDensity_absolutelyContinuous _ _
  have hsymm_am : AEMeasurable e.val.symm ν :=
    (e.val.continuousOn_symm.aemeasurable e.val.open_target.measurableSet).mono_ac hν_ac
  obtain ⟨hEK, hsupp_v, _⟩ := compact_support_localize e.val hχ (u := u)
  have hEK_sub : e.val '' tsupport χ ⊆ e.val.target := by
    rintro y ⟨x, hx, rfl⟩
    exact e.val.map_source (hχ hx)
  obtain ⟨C, hC_bound⟩ := hEK.exists_bound_of_continuousOn (hw_diff.continuousOn.mono hEK_sub)
  set C' : ℝ := max C 0
  have hw_le : ∀ y ∈ e.val '' tsupport χ, w y ≤ C' := fun y hy =>
    le_trans (le_trans (le_abs_self _) (hC_bound y hy)) (le_max_left _ _)
  set f : M → ℝ := fun x => χ x * u x
  obtain ⟨g, hg_sm, hgv⟩ := hv.1
  set g' : M → ℝ := e.val.source.indicator (g ∘ e.val)
  have hg'_sm : StronglyMeasurable g' := stronglyMeasurable_indicator_comp_chart e.val hg_sm
  have hfg'_ae : f =ᵐ[μ] g' := (ae_eq_indicator_of_localize hμ e hχ hgv.symm).symm
  have hf_asm : AEStronglyMeasurable f μ := hg'_sm.aestronglyMeasurable.congr hfg'_ae.symm
  refine ⟨hf_asm, ?_⟩
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq0 hqtop, ENNReal.toReal_ofReal hq.le]
  have hlint_eq : ∫⁻ x, ‖f x‖ₑ ^ q ∂μ = ∫⁻ x, ‖g' x‖ₑ ^ q ∂μ :=
    lintegral_congr_ae (hfg'_ae.mono fun x hx => by dsimp only; rw [hx])
  rw [hlint_eq]
  have hlint_res : ∫⁻ x, ‖g' x‖ₑ ^ q ∂μ = ∫⁻ x in e.val.source, ‖g' x‖ₑ ^ q ∂μ := by
    rw [← lintegral_indicator e.val.open_source.measurableSet]
    congr 1; ext x
    by_cases hx : x ∈ e.val.source
    · simp [hx]
    · simp [hx, g', ENNReal.zero_rpow_of_pos hq]
  rw [hlint_res, hmeas]
  have hmeas_g'q : Measurable (fun x => ‖g' x‖ₑ ^ q) :=
    hg'_sm.enorm.pow_const q
  rw [lintegral_map' hmeas_g'q.aemeasurable hsymm_am]
  have hw_am : AEMeasurable (fun y => ENNReal.ofReal (w y)) (volume.restrict e.val.target) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hw_diff.continuousOn.aemeasurable e.val.open_target.measurableSet)
  have hg'comp_am : AEMeasurable (fun y => ‖g' (e.val.symm y)‖ₑ ^ q) (volume.restrict e.val.target) :=
    hmeas_g'q.comp_aemeasurable (e.val.continuousOn_symm.aemeasurable e.val.open_target.measurableSet)
  rw [lintegral_withDensity_eq_lintegral_mul₀ hw_am hg'comp_am]
  have hae_eq : (fun y => ((fun y => ENNReal.ofReal (w y)) * (fun y => ‖g' (e.val.symm y)‖ₑ ^ q)) y)
      =ᵐ[volume.restrict e.val.target]
      (fun y => ENNReal.ofReal (w y) * ‖localize e.val χ u y‖ₑ ^ q) := by
    filter_upwards [ae_restrict_mem e.val.open_target.measurableSet,
      ae_restrict_of_ae hgv] with y hyt hygv
    simp only [Pi.mul_apply, g', e.val.map_target hyt, indicator_of_mem, Function.comp_apply,
      e.val.right_inv hyt, hygv]
  rw [lintegral_congr_ae hae_eq]
  have hle : ∫⁻ y in e.val.target, ENNReal.ofReal (w y) * ‖localize e.val χ u y‖ₑ ^ q ∂volume ≤
      ENNReal.ofReal C' * ∫⁻ y, ‖localize e.val χ u y‖ₑ ^ q ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono fun y => ?_).trans (setLIntegral_le_lintegral _ _)
    by_cases hy : localize e.val χ u y = 0
    · simp [hy, ENNReal.zero_rpow_of_pos hq]
    · have hyK : y ∈ e.val '' tsupport χ := hsupp_v hy
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hw_le y hyK)) zero_le
  refine hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  have hv_lt := hv.2
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq0 hqtop, ENNReal.toReal_ofReal hq.le] at hv_lt
  exact hv_lt

private lemma continuous_rep_of_localize {d : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [ChartedSpace (Space d) M] {μ : Measure M}
    (hμ : HasSmoothVolume (d := d) μ) (e : atlas (Space d) M) {χ u : M → ℝ}
    (hχ : tsupport χ ⊆ e.val.source) {g : Space d → ℝ}
    (hg_cont : Continuous g) (hgv : g =ᵐ[volume] localize e.val χ u) :
    ∃ f : M → ℝ, Continuous f ∧ f =ᵐ[μ] (fun x => χ x * u x) := by
  obtain ⟨hEK, hsupp_v, _⟩ := compact_support_localize e.val hχ (u := u)
  have hg_zero : ∀ y ∉ e.val '' tsupport χ, g y = 0 := by
    intro y hy
    by_contra hne
    set U := (e.val '' tsupport χ)ᶜ ∩ {z | g z ≠ 0}
    have hU_open : IsOpen U := hEK.isClosed.isOpen_compl.inter (isOpen_ne_fun hg_cont continuous_const)
    have hU_ne : U.Nonempty := ⟨y, hy, hne⟩
    have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
    have hU_null : volume U = 0 := by
      refine measure_mono_null (fun z hz => ?_) (ae_iff.mp hgv)
      intro heq
      have hv0 : localize e.val χ u z = 0 := by
        by_contra hvne
        exact hz.1 (hsupp_v hvne)
      exact hz.2 (heq.trans hv0)
    exact hU_pos.ne' hU_null
  set f : M → ℝ := e.val.source.indicator (g ∘ e.val)
  refine ⟨f, ?_, ae_eq_indicator_of_localize hμ e hχ hgv⟩
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hxs : x ∈ e.val.source
  · have hfg : f =ᶠ[𝓝 x] (g ∘ e.val) := by
      filter_upwards [e.val.open_source.mem_nhds hxs] with z hz
      simp [f, hz]
    exact ((hg_cont.continuousAt).comp (e.val.continuousAt hxs)).congr hfg.symm
  · have hxk : x ∉ tsupport χ := fun hk => hxs (hχ hk)
    have hfg : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxk] with z hz
      by_cases hzs : z ∈ e.val.source
      · simp only [f, hzs, indicator_of_mem, Function.comp_apply]
        apply hg_zero
        rintro ⟨x', hx', hxeq⟩
        have : x' = z := e.val.injOn (hχ hx') hzs hxeq
        exact hz (this ▸ hx')
      · simp [f, hzs]
    exact continuousAt_const.congr hfg.symm

private lemma embedding_conclusion_of_localized {d : ℕ} {M : Type} [TopologicalSpace M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace (Space d) M]
    {μ : Measure M} (hμ : HasSmoothVolume (d := d) μ)
    {l : ℕ} (e : Fin l → atlas (Space d) M) (χ : Fin l → M → ℝ)
    (hχ_supp : ∀ i, tsupport (χ i) ⊆ (e i).val.source)
    (hχ_sum : ∀ x, ∑ i, χ i x = 1)
    {p s : ℝ} (hp : 0 < p) {u : M → ℝ}
    (hsub : s * p < (d : ℝ) → ∀ i,
      MemLp (localize (e i).val (χ i) u) (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - s * p))) volume)
    (hsup : (d : ℝ) < s * p → ∀ i,
      ∃ g : Space d → ℝ, Continuous g ∧ g =ᵐ[volume] localize (e i).val (χ i) u)
    (hd : 0 < d) :
    EmbeddingConclusion μ d p s u := by
  constructor
  · intro hlt
    have hq_pos : 0 < (d : ℝ) * p / ((d : ℝ) - s * p) :=
      div_pos (mul_pos (Nat.cast_pos.mpr hd) hp) (sub_pos.mpr hlt)
    have hpieces : ∀ i : Fin l,
        MemLp (fun x => χ i x * u x) (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - s * p))) μ :=
      fun i => memLp_of_localize hμ (e i) (hχ_supp i) hq_pos (hsub hlt i)
    have hsum : MemLp (fun x => ∑ i : Fin l, χ i x * u x)
        (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - s * p))) μ :=
      memLp_finsetSum Finset.univ (fun i _ => hpieces i)
    have heq : (fun x => ∑ i : Fin l, χ i x * u x) = u := by
      ext x; rw [← Finset.sum_mul, hχ_sum x, one_mul]
    rwa [heq] at hsum
  · intro hgt
    have hpieces : ∀ i : Fin l, ∃ f : M → ℝ, Continuous f ∧ f =ᵐ[μ] (fun x => χ i x * u x) := by
      intro i
      obtain ⟨g, hg_cont, hgv⟩ := hsup hgt i
      exact continuous_rep_of_localize hμ (e i) (hχ_supp i) hg_cont hgv
    choose f hf_cont hf_ae using hpieces
    refine ⟨fun x => ∑ i : Fin l, f i x, continuous_finsetSum _ (fun i _ => hf_cont i), ?_, ?_⟩
    · have hae : ∀ᵐ x ∂μ, ∀ i : Fin l, f i x = χ i x * u x := ae_all_iff.mpr hf_ae
      filter_upwards [hae] with x hx
      simp_rw [hx, ← Finset.sum_mul, hχ_sum x, one_mul]
    · have hv_cont : Continuous (fun x => ∑ i : Fin l, f i x) :=
        continuous_finsetSum _ (fun i _ => hf_cont i)
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv_cont.continuousOn
      exact memLp_top_of_bound hv_cont.aestronglyMeasurable C
        (Eventually.of_forall fun x => hC x (mem_univ x))

/-! ### Section 2: Gaussian integral, heat kernel bounds, and supercritical Bessel embedding -/

private def heatKernel (d : ℕ) (t : ℝ) (x : Space d) : ℝ :=
  (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t))

private lemma heatKernel_nonneg {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Space d) :
    0 ≤ heatKernel d t x := by
  unfold heatKernel
  positivity

private lemma integrable_exp_neg_mul_norm_sq {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Space d => Real.exp (-a * ‖x‖ ^ 2)) volume := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have heq : ((fun x : Space d => Real.exp (-a * ‖x‖ ^ 2)) ∘
      ⇑(MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.symm) =
      (fun y : Fin d → ℝ => ∏ i : Fin d, Real.exp (-a * (y i) ^ 2)) := by
    ext y
    simp only [Function.comp_apply, MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp]
    rw [← Real.exp_sum, ← Finset.mul_sum]
    congr 2
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  rw [heq]
  exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq ha)

private lemma integral_exp_neg_mul_norm_sq {d : ℕ} {a : ℝ} (ha : 0 < a) :
    ∫ x : Space d, Real.exp (-a * ‖x‖ ^ 2) = (Real.pi / a) ^ ((d : ℝ) / 2) := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [← hmp.integral_comp']
  have heq : (fun y : Fin d → ℝ =>
      Real.exp (-a * ‖(MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.symm y‖ ^ 2)) =
      (fun y : Fin d → ℝ => ∏ i : Fin d, Real.exp (-a * (y i) ^ 2)) := by
    ext y
    simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp]
    rw [← Real.exp_sum, ← Finset.mul_sum]
    congr 2
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  rw [heq]
  have hprod := integral_fintype_prod_volume_eq_prod (f := fun (_ : Fin d) (r : ℝ) => Real.exp (-a * r ^ 2))
  rw [hprod]
  simp_rw [integral_gaussian a, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg Real.pi_pos.le ha.le)]
  congr 1; ring

private lemma lintegral_heatKernel_rpow {d : ℕ} {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    ∫⁻ x : Space d, ENNReal.ofReal (heatKernel d t x) ^ r =
      ENNReal.ofReal ((4 * Real.pi * t) ^ (-(d : ℝ) * r / 2) *
        (4 * Real.pi * t / r) ^ ((d : ℝ) / 2)) := by
  have h1 : ∀ x : Space d, ENNReal.ofReal (heatKernel d t x) ^ r =
      ENNReal.ofReal ((4 * Real.pi * t) ^ (-(d : ℝ) * r / 2) *
        Real.exp (-(r / (4 * t)) * ‖x‖ ^ 2)) := by
    intro x
    rw [ENNReal.ofReal_rpow_of_nonneg (heatKernel_nonneg ht x) hr.le]
    congr 1
    unfold heatKernel
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      ← Real.rpow_mul (by positivity), ← Real.exp_mul]
    congr 2 <;> ring
  simp_rw [h1]
  have hint : Integrable (fun x : Space d =>
      (4 * Real.pi * t) ^ (-(d : ℝ) * r / 2) * Real.exp (-(r / (4 * t)) * ‖x‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_norm_sq (div_pos hr (by positivity))).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => by positivity)]
  rw [integral_const_mul, integral_exp_neg_mul_norm_sq (div_pos hr (by positivity))]
  congr 2
  field_simp

private def heatHolderConst (d : ℕ) (p : ℝ) : ℝ :=
  (Real.conjExponent p) ^ (-(d : ℝ) / (2 * Real.conjExponent p)) *
    (4 * Real.pi) ^ (-(d : ℝ) / (2 * p))

private lemma heatHolderConst_pos (d : ℕ) {p : ℝ} (hp : 1 < p) :
    0 < heatHolderConst d p := by
  unfold heatHolderConst
  have hq : 0 < Real.conjExponent p := (Real.HolderConjugate.conjExponent hp).symm.pos
  positivity

private lemma lintegral_heatKernel_mul_le {d : ℕ} {p t : ℝ} (hp : 1 < p) (ht : 0 < t)
    (x : Space d) {g : Space d → ℝ≥0∞} (hg : AEMeasurable g volume) :
    ∫⁻ y, ENNReal.ofReal (heatKernel d t (x - y)) * g y ≤
      ENNReal.ofReal (heatHolderConst d p * t ^ (-(d : ℝ) / (2 * p))) *
        (∫⁻ y, g y ^ p) ^ (1 / p) := by
  set q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq_pos : 0 < q := hpq.symm.pos
  have hp_pos : 0 < p := hpq.pos
  have hk_am : AEMeasurable (fun y => ENNReal.ofReal (heatKernel d t (x - y))) volume := by
    refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
    unfold heatKernel
    fun_prop
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq.symm hk_am hg
  refine hholder.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
  have htrans : ∫⁻ y, ENNReal.ofReal (heatKernel d t (x - y)) ^ q =
      ∫⁻ z, ENNReal.ofReal (heatKernel d t z) ^ q :=
    lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (heatKernel d t z) ^ q) x
  rw [htrans, lintegral_heatKernel_rpow ht hq_pos,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  have h4pi : 0 < 4 * Real.pi := by positivity
  have h4pit : 0 < 4 * Real.pi * t := by positivity
  have h1q : 1 - 1 / q = 1 / p := by
    have := hpq.inv_add_inv_eq_one
    linarith [one_div p, one_div q]
  calc ((4 * Real.pi * t) ^ (-(d : ℝ) * q / 2) * (4 * Real.pi * t / q) ^ ((d : ℝ) / 2)) ^ (1 / q)
      = ((4 * Real.pi * t) ^ (-(d : ℝ) * q / 2)) ^ (1 / q) *
          ((4 * Real.pi * t / q) ^ ((d : ℝ) / 2)) ^ (1 / q) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
          ((4 * Real.pi * t) ^ ((d : ℝ) / (2 * q)) * q ^ (-(d : ℝ) / (2 * q))) := by
        rw [← Real.rpow_mul h4pit.le, ← Real.rpow_mul (div_nonneg h4pit.le hq_pos.le),
          Real.div_rpow h4pit.le hq_pos.le]
        rw [show (4 * Real.pi * t) ^ ((d : ℝ) / 2 * (1 / q)) / q ^ ((d : ℝ) / 2 * (1 / q)) =
            (4 * Real.pi * t) ^ ((d : ℝ) / 2 * (1 / q)) * (q ^ ((d : ℝ) / 2 * (1 / q)))⁻¹ by ring,
          ← Real.rpow_neg hq_pos.le]
        congr 2
        · field_simp
        · congr 1; ring
        · congr 1; ring
    _ = q ^ (-(d : ℝ) / (2 * q)) *
          ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * (4 * Real.pi * t) ^ ((d : ℝ) / (2 * q))) := by
        ring
    _ = q ^ (-(d : ℝ) / (2 * q)) * (4 * Real.pi * t) ^ (-(d : ℝ) / (2 * p)) := by
        rw [← Real.rpow_add h4pit]
        congr 2
        have hcalc : -(d : ℝ) / 2 + (d : ℝ) / (2 * q) = -(d : ℝ) / 2 * (1 - 1 / q) := by ring
        rw [hcalc, h1q]; ring
    _ = heatHolderConst d p * t ^ (-(d : ℝ) / (2 * p)) := by
        rw [Real.mul_rpow h4pi.le ht.le]
        unfold heatHolderConst
        ring

private lemma continuous_heatKernel_conv {d : ℕ} {p t : ℝ} (hp : 1 < p) (ht : 0 < t)
    {g : Space d → ℝ} (hg : MemLp g (ENNReal.ofReal p) volume) :
    Continuous (fun x : Space d => ∫ y, heatKernel d t (x - y) * g y) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  set bound : Space d → ℝ := fun y =>
    (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (1 / (4 * t)) *
      Real.exp (-‖x₀ - y‖ ^ 2 / (8 * t)) * ‖g y‖
  have hbound_int : Integrable bound volume := by
    have hgauss_mem : MemLp (fun y : Space d => Real.exp (-‖x₀ - y‖ ^ 2 / (8 * t)))
        (ENNReal.ofReal q) volume := by
      refine ⟨(by fun_prop : Continuous _).aestronglyMeasurable, ?_⟩
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (ENNReal.ofReal_pos.mpr hq_pos).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq_pos.le]
      have h1 : ∀ y : Space d, ‖Real.exp (-‖x₀ - y‖ ^ 2 / (8 * t))‖ₑ ^ q =
          ENNReal.ofReal (Real.exp (-(q / (8 * t)) * ‖x₀ - y‖ ^ 2)) := by
        intro y
        rw [Real.enorm_eq_ofReal (Real.exp_pos _).le,
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq_pos.le, ← Real.exp_mul]
        congr 2; ring
      simp_rw [h1]
      rw [lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (Real.exp (-(q / (8 * t)) * ‖z‖ ^ 2))) x₀]
      have hint := integrable_exp_neg_mul_norm_sq (d := d) (a := q / (8 * t)) (by positivity)
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_lt_top
    have hprod : Integrable (fun y => Real.exp (-‖x₀ - y‖ ^ 2 / (8 * t)) * ‖g y‖) volume := by
      have : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal p) := by
        rw [ENNReal.holderConjugate_iff]
        have hqinv : (ENNReal.ofReal q)⁻¹ = ENNReal.ofReal q⁻¹ := ENNReal.ofReal_inv_of_pos hq_pos |>.symm
        have hpinv : (ENNReal.ofReal p)⁻¹ = ENNReal.ofReal p⁻¹ := ENNReal.ofReal_inv_of_pos hp_pos |>.symm
        rw [hqinv, hpinv, ← ENNReal.ofReal_add (inv_nonneg.mpr hq_pos.le) (inv_nonneg.mpr hp_pos.le),
          hpq.symm.inv_add_inv_eq_one, ENNReal.ofReal_one]
      exact hgauss_mem.integrable_mul hg.norm
    have heq : bound = fun y =>
        ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (1 / (4 * t))) *
          (Real.exp (-‖x₀ - y‖ ^ 2 / (8 * t)) * ‖g y‖) := by
      ext y; simp only [bound]; ring
    rw [heq]
    exact hprod.const_mul _
  refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · refine Eventually.of_forall fun x => ?_
    exact ((by unfold heatKernel; fun_prop : Continuous _).aestronglyMeasurable).mul hg.1
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg ht _)]
    simp only [bound, heatKernel, Real.norm_eq_abs]
    have hdist : ‖x₀ - y‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 := by
      have htri : ‖x₀ - y‖ ≤ ‖x - y‖ + 1 := by
        have h1 : ‖x₀ - x‖ < 1 := by simpa [dist_eq_norm, norm_sub_rev] using hx
        calc ‖x₀ - y‖ = ‖(x₀ - x) + (x - y)‖ := by congr 1; abel
          _ ≤ ‖x₀ - x‖ + ‖x - y‖ := norm_add_le _ _
          _ ≤ 1 + ‖x - y‖ := by linarith
          _ = ‖x - y‖ + 1 := add_comm _ _
      nlinarith [sq_nonneg (‖x - y‖ - 1), norm_nonneg (x₀ - y)]
    have hexp : Real.exp (-‖x - y‖ ^ 2 / (4 * t)) ≤
        Real.exp (1 / (4 * t)) * Real.exp (-‖x₀ - y‖ ^ 2 / (8 * t)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h8t : 0 < 8 * t := by positivity
      have h1 : 1 / (4 * t) + -‖x₀ - y‖ ^ 2 / (8 * t) = (2 - ‖x₀ - y‖ ^ 2) / (8 * t) := by ring
      have h2 : -‖x - y‖ ^ 2 / (4 * t) = (-2 * ‖x - y‖ ^ 2) / (8 * t) := by ring
      rw [h1, h2]
      exact div_le_div_of_nonneg_right (by linarith) h8t.le
    calc (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * t)) * |g y|
        ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
            (Real.exp (1 / (4 * t)) * Real.exp (-‖x₀ - y‖ ^ 2 / (8 * t))) * |g y| := by
          gcongr
      _ = (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (1 / (4 * t)) *
            Real.exp (-‖x₀ - y‖ ^ 2 / (8 * t)) * |g y| := by ring
  · refine Eventually.of_forall fun y => ?_
    unfold heatKernel
    fun_prop

private lemma bessel_supercritical {d : ℕ} {p s : ℝ} (hp : 1 < p)
    (hgt : (d : ℝ) < s * p) {v : Space d → ℝ} (hv : HasBesselOrder p s v) :
    ∃ w : Space d → ℝ, Continuous w ∧ w =ᵐ[volume] v := by
  obtain ⟨g, hg_mem, hvg⟩ := hv
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  set A : ℝ := (eLpNorm g (ENNReal.ofReal p) volume).toReal
  have hA_nn : 0 ≤ A := ENNReal.toReal_nonneg
  have hgnorm_eq : (∫⁻ y, ‖g y‖ₑ ^ p) ^ (1 / p) = eLpNorm g (ENNReal.ofReal p) volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp_pos.le]
  have hA_ofReal : ENNReal.ofReal A = (∫⁻ y, ‖g y‖ₑ ^ p) ^ (1 / p) := by
    rw [hgnorm_eq, ENNReal.ofReal_toReal hg_mem.2.ne]
  have hslice_bound : ∀ (x : Space d) (t : ℝ), 0 < t →
      ∫⁻ y, ‖heatKernel d t (x - y) * g y‖ₑ ≤
        ENNReal.ofReal (heatHolderConst d p * A * t ^ (-(d : ℝ) / (2 * p))) := by
    intro x t ht
    have h1 : ∀ y, ‖heatKernel d t (x - y) * g y‖ₑ =
        ENNReal.ofReal (heatKernel d t (x - y)) * ‖g y‖ₑ := fun y => by
      rw [enorm_mul, Real.enorm_eq_ofReal (heatKernel_nonneg ht _)]
    simp_rw [h1]
    refine (lintegral_heatKernel_mul_le hp ht x hg_mem.1.enorm).trans ?_
    rw [← hA_ofReal, ← ENNReal.ofReal_mul (by have := heatHolderConst_pos d hp; positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  have hexp_pos : 0 < (s - (d : ℝ) / p) / 2 := by
    have : (d : ℝ) / p < s := (div_lt_iff₀ hp_pos).mpr hgt
    linarith
  have hdom_int : IntegrableOn
      (fun t : ℝ => heatHolderConst d p * A * t ^ (s / 2 - (d : ℝ) / (2 * p) - 1) * Real.exp (-t))
      (Ioi 0) volume := by
    have hgamma : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((s - (d : ℝ) / p) / 2 - 1))
        (Ioi 0) volume := Real.GammaIntegral_convergent hexp_pos
    have hmul : IntegrableOn
        (fun t : ℝ => (heatHolderConst d p * A) * (Real.exp (-t) * t ^ ((s - (d : ℝ) / p) / 2 - 1)))
        (Ioi 0) volume := hgamma.const_mul (heatHolderConst d p * A)
    refine Integrable.congr hmul (Eventually.of_forall fun t => ?_)
    have heq : (s - (d : ℝ) / p) / 2 - 1 = s / 2 - (d : ℝ) / (2 * p) - 1 := by ring
    rw [heq]; ring
  set w : Space d → ℝ := fun x =>
    (1 / Real.Gamma (s / 2)) *
      ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-t) *
        ∫ y, heatKernel d t (x - y) * g y
  have hw_cont : Continuous w := by
    refine continuous_const.mul ?_
    refine continuous_of_dominated
      (bound := fun t => heatHolderConst d p * A * t ^ (s / 2 - (d : ℝ) / (2 * p) - 1) * Real.exp (-t))
      ?_ ?_ hdom_int ?_
    · intro x
      have hmeas_int : Measurable (fun t : ℝ => ∫ y, heatKernel d t (x - y) * g y) := by
        obtain ⟨g₀, hg₀_sm, hg₀_ae⟩ := hg_mem.1
        have h1 : ∀ t : ℝ, ∫ y, heatKernel d t (x - y) * g y = ∫ y, heatKernel d t (x - y) * g₀ y :=
          fun t => integral_congr_ae (hg₀_ae.mono fun y hy => by dsimp only; rw [hy])
        simp_rw [h1]
        have hk_sm : StronglyMeasurable (fun p : ℝ × Space d => heatKernel d p.1 (x - p.2) * g₀ p.2) :=
          ((by unfold heatKernel; fun_prop : Measurable _).stronglyMeasurable).mul
            (hg₀_sm.comp_measurable measurable_snd)
        exact hk_sm.integral_prod_right'.measurable
      exact ((by fun_prop : Measurable (fun t : ℝ => t ^ (s / 2 - 1) * Real.exp (-t))).mul hmeas_int).aestronglyMeasurable
    · intro x
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      have hint_norm : ‖∫ y, heatKernel d t (x - y) * g y‖ ≤
          heatHolderConst d p * A * t ^ (-(d : ℝ) / (2 * p)) := by
        have h1 : ‖∫ y, heatKernel d t (x - y) * g y‖ₑ ≤
            ∫⁻ y, ‖heatKernel d t (x - y) * g y‖ₑ := enorm_integral_le_lintegral_enorm _
        have h2 := h1.trans (hslice_bound x t ht_pos)
        rw [← ofReal_norm] at h2
        exact (ENNReal.ofReal_le_ofReal_iff (by have := heatHolderConst_pos d hp; positivity)).mp h2
      calc t ^ (s / 2 - 1) * Real.exp (-t) * |∫ y, heatKernel d t (x - y) * g y|
          ≤ t ^ (s / 2 - 1) * Real.exp (-t) * (heatHolderConst d p * A * t ^ (-(d : ℝ) / (2 * p))) := by
            gcongr; simpa [Real.norm_eq_abs] using hint_norm
        _ = heatHolderConst d p * A * (t ^ (s / 2 - 1) * t ^ (-(d : ℝ) / (2 * p))) * Real.exp (-t) := by
            ring
        _ = heatHolderConst d p * A * t ^ (s / 2 - (d : ℝ) / (2 * p) - 1) * Real.exp (-t) := by
            rw [← Real.rpow_add ht_pos]
            congr 3; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact continuous_const.mul (continuous_heatKernel_conv hp ht hg_mem)
  have hw_eq : ∀ x : Space d, w x = ∫ y, besselKernel s (x - y) * g y := by
    intro x
    set F : ℝ → Space d → ℝ := fun t y =>
      t ^ (s / 2 - 1) * Real.exp (-t) * heatKernel d t (x - y) * g y
    have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have hF_asm : AEStronglyMeasurable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
        have hm : Measurable (fun ty : ℝ × Space d =>
            ty.1 ^ (s / 2 - 1) * Real.exp (-ty.1) * heatKernel d ty.1 (x - ty.2)) := by
          unfold heatKernel; fun_prop
        exact hm.aestronglyMeasurable.mul hg_mem.1.comp_snd
      rw [integrable_prod_iff hF_asm]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hht : Integrable (fun y => heatKernel d t (x - y) * g y) volume := by
          refine ⟨((by unfold heatKernel; fun_prop : Continuous _).aestronglyMeasurable).mul hg_mem.1, ?_⟩
          exact (hslice_bound x t ht).trans_lt ENNReal.ofReal_lt_top
        have heq : (fun y => Function.uncurry F (t, y)) =
            fun y => (t ^ (s / 2 - 1) * Real.exp (-t)) * (heatKernel d t (x - y) * g y) := by
          ext y; simp only [Function.uncurry, F]; ring
        rw [heq]
        exact hht.const_mul _
      · refine hdom_int.mono' ?_ ?_
        · obtain ⟨g₀, hg₀_sm, hg₀_ae⟩ := hg_mem.1
          have h1 : ∀ t : ℝ, ∫ y, ‖Function.uncurry F (t, y)‖ =
              ∫ y, ‖t ^ (s / 2 - 1) * Real.exp (-t) * heatKernel d t (x - y) * g₀ y‖ :=
            fun t => integral_congr_ae (hg₀_ae.mono fun y hy => by simp only [Function.uncurry, F, hy])
          simp_rw [h1]
          have hsm : StronglyMeasurable (fun ty : ℝ × Space d =>
              ‖ty.1 ^ (s / 2 - 1) * Real.exp (-ty.1) * heatKernel d ty.1 (x - ty.2) * g₀ ty.2‖) :=
            (((by unfold heatKernel; fun_prop : Measurable _).stronglyMeasurable).mul
              (hg₀_sm.comp_measurable measurable_snd)).norm
          exact hsm.integral_prod_right'.aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht_pos : 0 < t := ht
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          have hnorm_eq : ∀ y, ‖Function.uncurry F (t, y)‖ =
              (t ^ (s / 2 - 1) * Real.exp (-t)) * ‖heatKernel d t (x - y) * g y‖ := fun y => by
            simp only [Function.uncurry, F, mul_assoc, norm_mul,
              Real.norm_of_nonneg (by positivity : 0 ≤ t ^ (s / 2 - 1)),
              Real.norm_of_nonneg (Real.exp_pos _).le]
          simp_rw [hnorm_eq, integral_const_mul]
          have hle_int : ∫ y, ‖heatKernel d t (x - y) * g y‖ ≤
              heatHolderConst d p * A * t ^ (-(d : ℝ) / (2 * p)) := by
            have hle_l := hslice_bound x t ht_pos
            have hhi : Integrable (fun y => ‖heatKernel d t (x - y) * g y‖) volume := by
              refine ⟨(((by unfold heatKernel; fun_prop : Continuous _).aestronglyMeasurable).mul hg_mem.1).norm, ?_⟩
              have heq_e : (∫⁻ y, ‖‖heatKernel d t (x - y) * g y‖‖ₑ) = ∫⁻ y, ‖heatKernel d t (x - y) * g y‖ₑ := by
                congr 1; ext y; exact enorm_norm _
              rw [HasFiniteIntegral, heq_e]
              exact hle_l.trans_lt ENNReal.ofReal_lt_top
            rw [← ENNReal.ofReal_le_ofReal_iff (by have := heatHolderConst_pos d hp; positivity),
              ofReal_integral_eq_lintegral_ofReal hhi (Eventually.of_forall fun _ => norm_nonneg _)]
            have heq_of : (∫⁻ y, ENNReal.ofReal ‖heatKernel d t (x - y) * g y‖) =
                ∫⁻ y, ‖heatKernel d t (x - y) * g y‖ₑ := by
              congr 1; ext y; exact ofReal_norm _
            rw [heq_of]
            exact hle_l
          calc t ^ (s / 2 - 1) * Real.exp (-t) * ∫ y, ‖heatKernel d t (x - y) * g y‖
              ≤ t ^ (s / 2 - 1) * Real.exp (-t) * (heatHolderConst d p * A * t ^ (-(d : ℝ) / (2 * p))) := by
                gcongr
            _ = heatHolderConst d p * A * (t ^ (s / 2 - 1) * t ^ (-(d : ℝ) / (2 * p))) * Real.exp (-t) := by
                ring
            _ = heatHolderConst d p * A * t ^ (s / 2 - (d : ℝ) / (2 * p) - 1) * Real.exp (-t) := by
                rw [← Real.rpow_add ht_pos]; congr 3; ring
    have hswap := integral_integral_swap hF_int
    calc w x
        = (1 / Real.Gamma (s / 2)) * ∫ t in Ioi (0 : ℝ), ∫ y, F t y := by
          simp only [w, F]
          congr 1; apply setIntegral_congr_fun measurableSet_Ioi
          intro t _
          dsimp only
          rw [← integral_const_mul]
          congr 1; ext y; ring
      _ = (1 / Real.Gamma (s / 2)) * ∫ y, ∫ t in Ioi (0 : ℝ), F t y := by rw [hswap]
      _ = ∫ y, (1 / Real.Gamma (s / 2)) * ∫ t in Ioi (0 : ℝ), F t y := by
          rw [← integral_const_mul]
      _ = ∫ y, besselKernel s (x - y) * g y := by
          congr 1; ext y
          have hpull : ∫ t in Ioi (0 : ℝ), F t y =
              (∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-t) * heatKernel d t (x - y)) * g y :=
            integral_mul_const _ _
          rw [hpull]
          simp only [besselKernel, heatKernel, mul_assoc]
  refine ⟨w, hw_cont, ?_⟩
  filter_upwards [hvg] with x hx
  rw [hx, hw_eq x]

/-! ### Section 3: Dyadic Hardy-Littlewood maximal function and subcritical Bessel embedding -/

private def dyadMax {d : ℕ} (g : Space d → ℝ≥0∞) (x : Space d) : ℝ≥0∞ :=
  ⨆ n : ℤ, (volume (ball x ((2 : ℝ) ^ n)))⁻¹ * ∫⁻ y in ball x ((2 : ℝ) ^ n), g y

private lemma measurable_lintegral_ball {d : ℕ} {g : Space d → ℝ≥0∞} (hg : Measurable g) (r : ℝ) :
    Measurable (fun x : Space d => ∫⁻ y in ball x r, g y) := by
  have heq : (fun x : Space d => ∫⁻ y in ball x r, g y) =
      fun x => ∫⁻ y, (ball (0 : Space d) r).indicator (fun _ => (1 : ℝ≥0∞)) (y - x) * g y := by
    ext x
    rw [← lintegral_indicator measurableSet_ball]
    congr 1; ext y
    by_cases hy : y ∈ ball x r
    · have hy' : y - x ∈ ball (0 : Space d) r := by simpa [mem_ball, dist_eq_norm] using hy
      simp [hy, hy']
    · have hy' : y - x ∉ ball (0 : Space d) r := by simpa [mem_ball, dist_eq_norm] using hy
      simp [hy, hy']
  rw [heq]
  have hprod : Measurable (fun p : Space d × Space d =>
      (ball (0 : Space d) r).indicator (fun _ => (1 : ℝ≥0∞)) (p.2 - p.1) * g p.2) :=
    ((measurable_const.indicator measurableSet_ball).comp (measurable_snd.sub measurable_fst)).mul
      (hg.comp measurable_snd)
  exact hprod.lintegral_prod_right'

private lemma measurable_dyadMax {d : ℕ} {g : Space d → ℝ≥0∞} (hg : Measurable g) :
    Measurable (dyadMax g) := by
  refine Measurable.iSup fun n => ?_
  rw [show (fun x => (volume (ball x ((2 : ℝ) ^ n)))⁻¹ * ∫⁻ y in ball x ((2 : ℝ) ^ n), g y) =
      fun x => (volume (ball (0 : Space d) ((2 : ℝ) ^ n)))⁻¹ * ∫⁻ y in ball x ((2 : ℝ) ^ n), g y
    from by ext x; rw [Measure.addHaar_ball_center]]
  exact measurable_const.mul (measurable_lintegral_ball hg _)

private lemma dyadMax_add_le {d : ℕ} {g₁ g₂ : Space d → ℝ≥0∞} (hg₁ : Measurable g₁)
    (x : Space d) :
    dyadMax (fun y => g₁ y + g₂ y) x ≤ dyadMax g₁ x + dyadMax g₂ x := by
  refine iSup_le fun n => ?_
  rw [lintegral_add_left hg₁, mul_add]
  exact add_le_add
    (le_iSup (fun m : ℤ => (volume (ball x ((2 : ℝ) ^ m)))⁻¹ * ∫⁻ y in ball x ((2 : ℝ) ^ m), g₁ y) n)
    (le_iSup (fun m : ℤ => (volume (ball x ((2 : ℝ) ^ m)))⁻¹ * ∫⁻ y in ball x ((2 : ℝ) ^ m), g₂ y) n)

private lemma dyadMax_const_le {d : ℕ} {g : Space d → ℝ≥0∞} {c : ℝ≥0∞} (hgc : ∀ y, g y ≤ c)
    (x : Space d) :
    dyadMax g x ≤ c := by
  refine iSup_le fun n => ?_
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos two_pos n
  have hvol_ne0 : volume (ball x ((2 : ℝ) ^ n)) ≠ 0 :=
    (isOpen_ball.measure_pos volume ⟨x, mem_ball_self hpos⟩).ne'
  have hvol_neTop : volume (ball x ((2 : ℝ) ^ n)) ≠ ⊤ := measure_ball_lt_top.ne
  calc (volume (ball x ((2 : ℝ) ^ n)))⁻¹ * ∫⁻ y in ball x ((2 : ℝ) ^ n), g y
      ≤ (volume (ball x ((2 : ℝ) ^ n)))⁻¹ * ∫⁻ _y in ball x ((2 : ℝ) ^ n), c := by
        gcongr; exact hgc _
    _ = (volume (ball x ((2 : ℝ) ^ n)))⁻¹ * (c * volume (ball x ((2 : ℝ) ^ n))) := by
        rw [setLIntegral_const]
    _ = c := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel hvol_ne0 hvol_neTop, mul_one]

private lemma weak_type_one_dyadMax {d : ℕ} (g : Space d → ℝ≥0∞)
    {t : ℝ} (ht : 0 < t) :
    volume {x : Space d | ENNReal.ofReal t < dyadMax g x} ≤
      ENNReal.ofReal ((5 : ℝ) ^ d) * (ENNReal.ofReal t)⁻¹ * ∫⁻ y, g y := by
  set E_N : ℕ → Set (Space d) := fun N =>
    {x : Space d | ∃ n : ℤ, |n| ≤ N ∧
      ENNReal.ofReal t < (volume (ball x ((2 : ℝ) ^ n)))⁻¹ * ∫⁻ y in ball x ((2 : ℝ) ^ n), g y}
  have hUnion : {x : Space d | ENNReal.ofReal t < dyadMax g x} = ⋃ N : ℕ, E_N N := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, E_N, dyadMax, lt_iSup_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n.natAbs, n, by simp, hn⟩
    · rintro ⟨_, n, _, hn⟩
      exact ⟨n, hn⟩
  have hMono : Monotone E_N := by
    intro N₁ N₂ hle x ⟨n, hn, hlt⟩
    exact ⟨n, hn.trans (by exact_mod_cast hle), hlt⟩
  rw [hUnion, hMono.measure_iUnion]
  refine iSup_le fun N => ?_
  have hchoice : ∀ x : Space d,
      ∃ r : ℝ, 0 < r ∧ r ≤ (2 : ℝ) ^ (N : ℤ) ∧
        (x ∈ E_N N → ENNReal.ofReal t * volume (ball x r) ≤ ∫⁻ y in ball x r, g y) := by
    intro x
    by_cases hx : x ∈ E_N N
    · obtain ⟨n, hn, hlt⟩ := hx
      refine ⟨(2 : ℝ) ^ n, zpow_pos two_pos n, ?_, fun _ => ?_⟩
      · exact zpow_le_zpow_right₀ one_le_two (le_trans (le_abs_self n) hn)
      · have hvol_ne0 : volume (ball x ((2 : ℝ) ^ n)) ≠ 0 :=
          (isOpen_ball.measure_pos volume ⟨x, mem_ball_self (zpow_pos two_pos n)⟩).ne'
        have hvol_neTop : volume (ball x ((2 : ℝ) ^ n)) ≠ ⊤ := measure_ball_lt_top.ne
        have hmul := mul_le_mul_of_nonneg_left hlt.le (zero_le (a := volume (ball x ((2 : ℝ) ^ n))))
        rw [← mul_assoc, ENNReal.mul_inv_cancel hvol_ne0 hvol_neTop, one_mul, mul_comm] at hmul
        exact hmul
    · exact ⟨1, one_pos, by exact_mod_cast (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := N)),
        fun h => absurd h hx⟩
  choose r hr_pos hr_le hr_ineq using hchoice
  obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball (E_N N) id r ((2 : ℝ) ^ (N : ℤ))
      (fun a _ => hr_le a) 5 (by norm_num)
  have hu_count : u.Countable :=
    hu_disj.countable_of_isOpen (fun _ _ => isOpen_ball) (fun a _ => ⟨a, mem_ball_self (hr_pos a)⟩)
  have : Countable u := hu_count.to_subtype
  have hEN_sub : E_N N ⊆ ⋃ b : u, ball b.1 (5 * r b.1) := by
    intro a ha
    obtain ⟨b, hbu, hsub⟩ := hu_cov a ha
    exact mem_iUnion.mpr ⟨⟨b, hbu⟩, hsub (mem_ball_self (hr_pos a))⟩
  have hfinrank : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
  have ht_ne0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have ht_neTop : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdisj_sub : Pairwise (Function.onFun Disjoint fun b : u => ball b.1 (r b.1)) := by
    intro b₁ b₂ hne
    exact hu_disj b₁.2 b₂.2 (Subtype.coe_ne_coe.mpr hne)
  calc volume (E_N N)
      ≤ volume (⋃ b : u, ball b.1 (5 * r b.1)) := measure_mono hEN_sub
    _ ≤ ∑' b : u, volume (ball b.1 (5 * r b.1)) := measure_iUnion_le _
    _ = ∑' b : u, ENNReal.ofReal ((5 : ℝ) ^ d) * volume (ball b.1 (r b.1)) := by
        congr 1; ext b
        rw [Measure.addHaar_ball_mul_of_pos volume b.1 (by norm_num : (0 : ℝ) < 5) (r b.1),
          hfinrank, Measure.addHaar_ball_center volume b.1 (r b.1)]
    _ = ENNReal.ofReal ((5 : ℝ) ^ d) * ∑' b : u, volume (ball b.1 (r b.1)) := by
        rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal ((5 : ℝ) ^ d) *
          ∑' b : u, (ENNReal.ofReal t)⁻¹ * ∫⁻ y in ball b.1 (r b.1), g y := by
        gcongr with b
        have h1 := hr_ineq b.1 (hu_sub b.2)
        have h2 := mul_le_mul_of_nonneg_left h1 (zero_le (a := (ENNReal.ofReal t)⁻¹))
        rwa [← mul_assoc, ENNReal.inv_mul_cancel ht_ne0 ht_neTop, one_mul] at h2
    _ = ENNReal.ofReal ((5 : ℝ) ^ d) * (ENNReal.ofReal t)⁻¹ *
          ∑' b : u, ∫⁻ y in ball b.1 (r b.1), g y := by
        rw [ENNReal.tsum_mul_left, mul_assoc]
    _ = ENNReal.ofReal ((5 : ℝ) ^ d) * (ENNReal.ofReal t)⁻¹ *
          ∫⁻ y in ⋃ b : u, ball b.1 (r b.1), g y := by
        congr 1
        rw [lintegral_iUnion (fun _ => measurableSet_ball) hdisj_sub]
    _ ≤ ENNReal.ofReal ((5 : ℝ) ^ d) * (ENNReal.ofReal t)⁻¹ * ∫⁻ y, g y :=
        mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le

private lemma lintegral_Ioo_rpow {α R : ℝ} (hα : -1 < α) (hR : 0 < R) :
    ∫⁻ t in Ioo (0 : ℝ) R, ENNReal.ofReal (t ^ α) = ENNReal.ofReal (R ^ (α + 1) / (α + 1)) := by
  have hint : IntervalIntegrable (fun t : ℝ => t ^ α) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' hα
  have hint_Ioc : IntegrableOn (fun t : ℝ => t ^ α) (Ioc 0 R) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp hint
  have hint_Ioo : IntegrableOn (fun t : ℝ => t ^ α) (Ioo 0 R) volume :=
    hint_Ioc.mono_set Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioo
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact Real.rpow_nonneg ht.1.le _)]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl hα), Real.zero_rpow (by linarith), sub_zero]

private lemma rpow_eq_layercake_ennreal {p : ℝ} (hp : 0 < p) (a : ℝ≥0∞) :
    a ^ p = ENNReal.ofReal p *
      ∫⁻ t in Ioi (0 : ℝ),
        Set.indicator {t : ℝ | ENNReal.ofReal t < a} (fun t => ENNReal.ofReal (t ^ (p - 1))) t := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [ENNReal.zero_rpow_of_pos hp]
  rcases eq_or_ne a ⊤ with rfl | hatop
  · rw [ENNReal.top_rpow_of_pos hp]
    symm
    have hset : {t : ℝ | ENNReal.ofReal t < ⊤} = univ := by
      ext t; simp [ENNReal.ofReal_lt_top]
    rw [hset]
    simp only [indicator_univ]
    have htop : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) = ⊤ := by
      rw [eq_top_iff]
      refine le_of_forall_lt fun c hc => ?_
      set R : ℝ := ((c.toReal + 1) * p) ^ (1 / p)
      have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
      have hle : ENNReal.ofReal (R ^ p / p) ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) := by
        have h1 := lintegral_Ioo_rpow (α := p - 1) (by linarith) hR_pos
        rw [sub_add_cancel] at h1
        rw [← h1]
        exact lintegral_mono_set (fun t ht => ht.1)
      have hRp : R ^ p / p = c.toReal + 1 := by
        dsimp [R]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one,
          mul_div_cancel_right₀ _ hp.ne']
      rw [hRp] at hle
      have hc_lt : c < ENNReal.ofReal (c.toReal + 1) := by
        set cr : ℝ := c.toReal
        have hc_nn : 0 ≤ cr := ENNReal.toReal_nonneg
        have hc_eq : c = ENNReal.ofReal cr := (ENNReal.ofReal_toReal hc.ne).symm
        rw [hc_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      exact hc_lt.trans_le hle
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne']
  · set r : ℝ := a.toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos ha0 hatop
    have ha_eq : a = ENNReal.ofReal r := (ENNReal.ofReal_toReal hatop).symm
    rw [ha_eq]
    have hinter : {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal r} ∩ Ioi 0 = Ioo 0 r := by
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr h2, h1⟩
    rw [lintegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
      Measure.restrict_restrict (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
      hinter, lintegral_Ioo_rpow (α := p - 1) (by linarith) hr_pos, sub_add_cancel,
      ← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne',
      ← ENNReal.ofReal_rpow_of_nonneg hr_pos.le hp.le]

private lemma lintegral_rpow_eq_layercake_ennreal {d : ℕ} {f : Space d → ℝ≥0∞}
    (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, f x ^ p =
      ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ), volume {x | ENNReal.ofReal t < f x} * ENNReal.ofReal (t ^ (p - 1)) := by
  simp_rw [rpow_eq_layercake_ennreal hp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hmeas : Measurable (fun xt : Space d × ℝ =>
      Set.indicator {t : ℝ | ENNReal.ofReal t < f xt.1} (fun t => ENNReal.ofReal (t ^ (p - 1))) xt.2) := by
    have hset : MeasurableSet {xt : Space d × ℝ | ENNReal.ofReal xt.2 < f xt.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hf.comp measurable_fst)
    have heq : (fun xt : Space d × ℝ =>
        Set.indicator {t : ℝ | ENNReal.ofReal t < f xt.1} (fun t => ENNReal.ofReal (t ^ (p - 1))) xt.2) =
        Set.indicator {xt : Space d × ℝ | ENNReal.ofReal xt.2 < f xt.1}
          (fun xt => ENNReal.ofReal (xt.2 ^ (p - 1))) := by
      ext ⟨x, t⟩; by_cases h : ENNReal.ofReal t < f x <;> simp [h]
    rw [heq]
    exact (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const (p - 1))).indicator hset
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  congr 1; ext t
  have hsetx : MeasurableSet {x : Space d | ENNReal.ofReal t < f x} :=
    measurableSet_lt measurable_const hf
  have heq : (fun x : Space d =>
      Set.indicator {t' : ℝ | ENNReal.ofReal t' < f x} (fun t' => ENNReal.ofReal (t' ^ (p - 1))) t) =
      Set.indicator {x : Space d | ENNReal.ofReal t < f x} (fun _ => ENNReal.ofReal (t ^ (p - 1))) := by
    ext x; by_cases h : ENNReal.ofReal t < f x <;> simp [h]
  rw [heq, lintegral_indicator hsetx, setLIntegral_const, mul_comm]

private lemma strong_type_dyadMax {d : ℕ} {p : ℝ} (hp : 1 < p) {g : Space d → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, (dyadMax g x) ^ p ≤
      ENNReal.ofReal (p / (p - 1) * 2 ^ p * (5 : ℝ) ^ d) * ∫⁻ y, g y ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  rw [lintegral_rpow_eq_layercake_ennreal (measurable_dyadMax hg) hp_pos]
  have htail : ∀ t : ℝ, 0 < t →
      volume {x : Space d | ENNReal.ofReal t < dyadMax g x} ≤
        ENNReal.ofReal ((5 : ℝ) ^ d) * (ENNReal.ofReal (t / 2))⁻¹ *
          ∫⁻ y, Set.indicator {y | ENNReal.ofReal (t / 2) < g y} g y := by
    intro t ht
    set g₁ : Space d → ℝ≥0∞ := Set.indicator {y | ENNReal.ofReal (t / 2) < g y} g
    set g₂ : Space d → ℝ≥0∞ := Set.indicator {y | ENNReal.ofReal (t / 2) < g y}ᶜ g
    have hg₁_meas : Measurable g₁ := hg.indicator (measurableSet_lt measurable_const hg)
    have hsplit : g = fun y => g₁ y + g₂ y := by
      ext y; by_cases hy : ENNReal.ofReal (t / 2) < g y <;> simp [g₁, g₂, hy]
    have hg₂_le : ∀ y, g₂ y ≤ ENNReal.ofReal (t / 2) := fun y => by
      by_cases hy : ENNReal.ofReal (t / 2) < g y
      · simp [g₂, hy]
      · simp [g₂, hy, not_lt.mp hy]
    have hsub : {x : Space d | ENNReal.ofReal t < dyadMax g x} ⊆
        {x : Space d | ENNReal.ofReal (t / 2) < dyadMax g₁ x} := by
      intro x hx
      have h1 : dyadMax g x ≤ dyadMax g₁ x + ENNReal.ofReal (t / 2) := by
        rw [hsplit]
        exact (dyadMax_add_le hg₁_meas x).trans (add_le_add le_rfl (dyadMax_const_le hg₂_le x))
      have h2 : ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) < dyadMax g₁ x + ENNReal.ofReal (t / 2) := by
        have ht2 : ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) = ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
        rw [ht2]
        exact hx.trans_le h1
      exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp h2
    exact (measure_mono hsub).trans (weak_type_one_dyadMax g₁ (half_pos ht))
  have hstep1 : ∫⁻ t in Ioi (0 : ℝ),
      volume {x | ENNReal.ofReal t < dyadMax g x} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (2 * (5 : ℝ) ^ d) *
        ∫⁻ t in Ioi (0 : ℝ),
          ∫⁻ y, Set.indicator {y | ENNReal.ofReal (t / 2) < g y} g y * ENNReal.ofReal (t ^ (p - 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun t ht => ?_)
    have ht_pos : 0 < t := ht
    calc volume {x | ENNReal.ofReal t < dyadMax g x} * ENNReal.ofReal (t ^ (p - 1))
        ≤ (ENNReal.ofReal ((5 : ℝ) ^ d) * (ENNReal.ofReal (t / 2))⁻¹ *
            ∫⁻ y, Set.indicator {y | ENNReal.ofReal (t / 2) < g y} g y) *
            ENNReal.ofReal (t ^ (p - 1)) := by
          gcongr; exact htail t ht_pos
      _ = ENNReal.ofReal (2 * (5 : ℝ) ^ d) *
            ((∫⁻ y, Set.indicator {y | ENNReal.ofReal (t / 2) < g y} g y) *
              ENNReal.ofReal (t ^ (p - 2))) := by
          have hinv : (ENNReal.ofReal (t / 2))⁻¹ * ENNReal.ofReal (t ^ (p - 1)) =
              ENNReal.ofReal 2 * ENNReal.ofReal (t ^ (p - 2)) := by
            rw [← ENNReal.ofReal_inv_of_pos (half_pos ht_pos), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by norm_num)]
            congr 1
            have ht_sub : t ^ (p - 1) * t⁻¹ = t ^ (p - 2) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; congr 1; ring
            calc (t / 2)⁻¹ * t ^ (p - 1) = 2 * (t ^ (p - 1) * t⁻¹) := by field_simp
              _ = 2 * t ^ (p - 2) := by rw [ht_sub]
          have h52 : ENNReal.ofReal ((5 : ℝ) ^ d) * ENNReal.ofReal 2 =
              ENNReal.ofReal (2 * (5 : ℝ) ^ d) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          calc ENNReal.ofReal ((5 : ℝ) ^ d) * (ENNReal.ofReal (t / 2))⁻¹ *
                (∫⁻ y, Set.indicator {y | ENNReal.ofReal (t / 2) < g y} g y) *
                ENNReal.ofReal (t ^ (p - 1))
              = ENNReal.ofReal ((5 : ℝ) ^ d) *
                  ((ENNReal.ofReal (t / 2))⁻¹ * ENNReal.ofReal (t ^ (p - 1))) *
                  (∫⁻ y, Set.indicator {y | ENNReal.ofReal (t / 2) < g y} g y) := by ring
            _ = ENNReal.ofReal ((5 : ℝ) ^ d) * (ENNReal.ofReal 2 * ENNReal.ofReal (t ^ (p - 2))) *
                  (∫⁻ y, Set.indicator {y | ENNReal.ofReal (t / 2) < g y} g y) := by rw [hinv]
            _ = (ENNReal.ofReal ((5 : ℝ) ^ d) * ENNReal.ofReal 2) *
                  ((∫⁻ y, Set.indicator {y | ENNReal.ofReal (t / 2) < g y} g y) *
                    ENNReal.ofReal (t ^ (p - 2))) := by ring
            _ = _ := by rw [h52]
      _ = ENNReal.ofReal (2 * (5 : ℝ) ^ d) *
            ∫⁻ y, Set.indicator {y | ENNReal.ofReal (t / 2) < g y} g y *
              ENNReal.ofReal (t ^ (p - 2)) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have hswap : ∫⁻ t in Ioi (0 : ℝ),
      ∫⁻ y, Set.indicator {y | ENNReal.ofReal (t / 2) < g y} g y * ENNReal.ofReal (t ^ (p - 2)) =
      ∫⁻ y, g y * ∫⁻ t in Ioi (0 : ℝ),
        Set.indicator {t : ℝ | ENNReal.ofReal (t / 2) < g y} (fun t => ENNReal.ofReal (t ^ (p - 2))) t := by
    have hmeas : Measurable (fun ty : ℝ × Space d =>
        Set.indicator {y | ENNReal.ofReal (ty.1 / 2) < g y} g ty.2 * ENNReal.ofReal (ty.1 ^ (p - 2))) := by
      have hset : MeasurableSet {ty : ℝ × Space d | ENNReal.ofReal (ty.1 / 2) < g ty.2} :=
        measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_fst.div_const 2)) (hg.comp measurable_snd)
      have heq : (fun ty : ℝ × Space d =>
          Set.indicator {y | ENNReal.ofReal (ty.1 / 2) < g y} g ty.2 * ENNReal.ofReal (ty.1 ^ (p - 2))) =
          Set.indicator {ty : ℝ × Space d | ENNReal.ofReal (ty.1 / 2) < g ty.2}
            (fun ty => g ty.2 * ENNReal.ofReal (ty.1 ^ (p - 2))) := by
        ext ⟨t, y⟩; by_cases h : ENNReal.ofReal (t / 2) < g y <;> simp [h]
      rw [heq]
      exact ((hg.comp measurable_snd).mul
        (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const (p - 2)))).indicator hset
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    congr 1; ext y
    rw [← lintegral_const_mul _ (by
      exact (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p - 2))).indicator
        (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_id.div_const 2)) measurable_const))]
    congr 1; ext t
    by_cases h : ENNReal.ofReal (t / 2) < g y <;> simp [h]
  have hinner : ∀ a : ℝ≥0∞,
      a * ∫⁻ t in Ioi (0 : ℝ),
          Set.indicator {t : ℝ | ENNReal.ofReal (t / 2) < a} (fun t => ENNReal.ofReal (t ^ (p - 2))) t =
        ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) * a ^ p := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [ENNReal.zero_rpow_of_pos hp_pos]
    rcases eq_or_ne a ⊤ with rfl | hatop
    · rw [ENNReal.top_rpow_of_pos hp_pos]
      have hset : {t : ℝ | ENNReal.ofReal (t / 2) < ⊤} = univ := by
        ext t; simp [ENNReal.ofReal_lt_top]
      rw [hset]
      simp only [indicator_univ]
      have hpos_int : 0 < ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) := by
        have h1 := lintegral_Ioo_rpow (α := p - 2) (by linarith) zero_lt_one
        have hle : ENNReal.ofReal (1 ^ (p - 2 + 1) / (p - 2 + 1)) ≤
            ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) := by
          rw [← h1]; exact lintegral_mono_set (fun t ht => ht.1)
        exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by rw [Real.one_rpow]; exact div_pos one_pos (by linarith))) hle
      rw [ENNReal.top_mul hpos_int.ne',
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (div_pos (by positivity) (by linarith))).ne']
    · set r : ℝ := a.toReal
      have hr_pos : 0 < r := ENNReal.toReal_pos ha0 hatop
      have ha_eq : a = ENNReal.ofReal r := (ENNReal.ofReal_toReal hatop).symm
      rw [ha_eq]
      have hset_meas : MeasurableSet {t : ℝ | ENNReal.ofReal (t / 2) < ENNReal.ofReal r} :=
        measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_id.div_const 2)) measurable_const
      have hinter : {t : ℝ | ENNReal.ofReal (t / 2) < ENNReal.ofReal r} ∩ Ioi 0 = Ioo 0 (2 * r) := by
        ext t
        simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
        constructor
        · rintro ⟨h1, h2⟩
          have := (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp h1
          exact ⟨h2, by linarith⟩
        · rintro ⟨h1, h2⟩
          exact ⟨(ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith), h1⟩
      rw [lintegral_indicator hset_meas, Measure.restrict_restrict hset_meas,
        hinter, lintegral_Ioo_rpow (α := p - 2) (by linarith) (by positivity)]
      rw [← ENNReal.ofReal_mul hr_pos.le, ENNReal.ofReal_rpow_of_nonneg hr_pos.le hp_pos.le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hsub : p - 2 + 1 = p - 1 := by ring
      rw [hsub, Real.mul_rpow (by norm_num) hr_pos.le]
      have hrp : r * r ^ (p - 1) = r ^ p := by
        have := Real.rpow_add hr_pos 1 (p - 1)
        rw [Real.rpow_one, add_sub_cancel] at this
        exact this.symm
      calc r * (2 ^ (p - 1) * r ^ (p - 1) / (p - 1))
          = 2 ^ (p - 1) / (p - 1) * (r * r ^ (p - 1)) := by ring
        _ = 2 ^ (p - 1) / (p - 1) * r ^ p := by rw [hrp]
  calc ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ), volume {x | ENNReal.ofReal t < dyadMax g x} * ENNReal.ofReal (t ^ (p - 1))
      ≤ ENNReal.ofReal p *
          (ENNReal.ofReal (2 * (5 : ℝ) ^ d) *
            ∫⁻ y, g y * ∫⁻ t in Ioi (0 : ℝ),
              Set.indicator {t : ℝ | ENNReal.ofReal (t / 2) < g y}
                (fun t => ENNReal.ofReal (t ^ (p - 2))) t) := by
        rw [← hswap]; gcongr
    _ = ENNReal.ofReal p *
          (ENNReal.ofReal (2 * (5 : ℝ) ^ d) *
            (ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) * ∫⁻ y, g y ^ p)) := by
        simp_rw [hinner]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (p / (p - 1) * 2 ^ p * (5 : ℝ) ^ d) * ∫⁻ y, g y ^ p := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hp_pos.le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have h2p : (2 : ℝ) * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p := by
          have := Real.rpow_add two_pos 1 (p - 1)
          rw [Real.rpow_one, add_sub_cancel] at this
          exact this.symm
        calc p * (2 * (5 : ℝ) ^ d) * (2 ^ (p - 1) / (p - 1))
            = p / (p - 1) * (2 * (2 : ℝ) ^ (p - 1)) * (5 : ℝ) ^ d := by ring
          _ = p / (p - 1) * (2 : ℝ) ^ p * (5 : ℝ) ^ d := by rw [h2p]

private lemma heatKernel_lconv_le_dyadMax {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 0 < t → ∀ (x : Space d) (g : Space d → ℝ≥0∞),
      ∫⁻ y, ENNReal.ofReal (heatKernel d t (x - y)) * g y ≤ ENNReal.ofReal C * dyadMax g x := by
  have hV_pos : 0 < volume (ball (0 : Space d) 1) := isOpen_ball.measure_pos volume ⟨0, mem_ball_self one_pos⟩
  have hV_lt : volume (ball (0 : Space d) 1) < ⊤ := measure_ball_lt_top
  set V : ℝ := (volume (ball (0 : Space d) 1)).toReal
  have hV_rpos : 0 < V := ENNReal.toReal_pos hV_pos.ne' hV_lt.ne
  have hV_eq : volume (ball (0 : Space d) 1) = ENNReal.ofReal V := (ENNReal.ofReal_toReal hV_lt.ne).symm
  set C : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) * V *
    ((2 : ℝ) ^ d + (Nat.factorial d : ℝ) * (16 : ℝ) ^ d * 2)
  refine ⟨C, by positivity, ?_⟩
  intro t ht x g
  set n₀ : ℤ := Int.ceil (Real.logb 2 (Real.sqrt t))
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hn₀_ge : Real.sqrt t ≤ (2 : ℝ) ^ n₀ := by
    have h1 : Real.logb 2 (Real.sqrt t) ≤ (n₀ : ℝ) := Int.le_ceil _
    have h2 : (2 : ℝ) ^ Real.logb 2 (Real.sqrt t) ≤ (2 : ℝ) ^ (n₀ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two h1
    rwa [Real.rpow_logb two_pos (by norm_num) hsqrt_pos, Real.rpow_intCast] at h2
  have hn₀_lt : (2 : ℝ) ^ n₀ < 2 * Real.sqrt t := by
    have h1 : (n₀ : ℝ) < Real.logb 2 (Real.sqrt t) + 1 := Int.ceil_lt_add_one _
    have h2 : (2 : ℝ) ^ (n₀ : ℝ) < (2 : ℝ) ^ (Real.logb 2 (Real.sqrt t) + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1
    rw [Real.rpow_intCast, Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hsqrt_pos,
      Real.rpow_one, mul_comm] at h2
    exact h2
  have hfinrank : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
  have hball_bound : ∀ m : ℤ,
      ∫⁻ y in ball x ((2 : ℝ) ^ m), g y ≤
        ENNReal.ofReal (((2 : ℝ) ^ m) ^ d * V) * dyadMax g x := by
    intro m
    have hm_pos : 0 < (2 : ℝ) ^ m := zpow_pos two_pos m
    have hvol : volume (ball x ((2 : ℝ) ^ m)) = ENNReal.ofReal (((2 : ℝ) ^ m) ^ d * V) := by
      rw [Measure.addHaar_ball_of_pos volume x hm_pos, hfinrank, hV_eq,
        ENNReal.ofReal_mul (by positivity)]
    have hvol_neTop : volume (ball x ((2 : ℝ) ^ m)) ≠ ⊤ := measure_ball_lt_top.ne
    have hle : (volume (ball x ((2 : ℝ) ^ m)))⁻¹ * ∫⁻ y in ball x ((2 : ℝ) ^ m), g y ≤ dyadMax g x :=
      le_iSup (fun k : ℤ => (volume (ball x ((2 : ℝ) ^ k)))⁻¹ * ∫⁻ y in ball x ((2 : ℝ) ^ k), g y) m
    have hmul := mul_le_mul_of_nonneg_left hle (zero_le (a := volume (ball x ((2 : ℝ) ^ m))))
    have hvol_ne0 : volume (ball x ((2 : ℝ) ^ m)) ≠ 0 :=
      (isOpen_ball.measure_pos volume ⟨x, mem_ball_self hm_pos⟩).ne'
    rw [← mul_assoc, ENNReal.mul_inv_cancel hvol_ne0 hvol_neTop, one_mul, hvol] at hmul
    exact hmul
  have hcov : (univ : Set (Space d)) ⊆
      ball x ((2 : ℝ) ^ n₀) ∪ ⋃ k : ℕ, (ball x ((2 : ℝ) ^ (n₀ + k + 1)) \ ball x ((2 : ℝ) ^ (n₀ + k))) := by
    intro y _
    by_cases hy : dist y x < (2 : ℝ) ^ n₀
    · exact Or.inl hy
    · right
      push Not at hy
      have hd_pos : 0 < dist y x := lt_of_lt_of_le (zpow_pos two_pos n₀) hy
      set k : ℕ := Int.toNat (Int.floor (Real.logb 2 (dist y x)) - n₀)
      have hlog_ge : (n₀ : ℝ) ≤ Real.logb 2 (dist y x) := by
        rw [← Real.rpow_le_rpow_left_iff one_lt_two, Real.rpow_intCast,
          Real.rpow_logb two_pos (by norm_num) hd_pos]
        exact hy
      have hfl_ge : n₀ ≤ Int.floor (Real.logb 2 (dist y x)) := Int.le_floor.mpr hlog_ge
      have hk_eq : n₀ + (k : ℤ) = Int.floor (Real.logb 2 (dist y x)) := by
        dsimp [k]
        omega
      refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
      · simp only [mem_ball]
        have hlt : Real.logb 2 (dist y x) < ((n₀ + (k : ℤ) + 1 : ℤ) : ℝ) := by
          push_cast; rw [show (n₀ : ℝ) + (k : ℝ) = ((n₀ + (k : ℤ) : ℤ) : ℝ) by push_cast; rfl, hk_eq]
          exact Int.lt_floor_add_one _
        have h2 := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt
        rwa [Real.rpow_logb two_pos (by norm_num) hd_pos, Real.rpow_intCast] at h2
      · simp only [mem_ball, not_lt]
        have hle : ((n₀ + (k : ℤ) : ℤ) : ℝ) ≤ Real.logb 2 (dist y x) := by
          rw [hk_eq]; exact Int.floor_le _
        have h2 := Real.rpow_le_rpow_of_exponent_le one_le_two hle
        rwa [Real.rpow_logb two_pos (by norm_num) hd_pos, Real.rpow_intCast] at h2
  have htd_eq : (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * (Real.sqrt t) ^ d = (4 * Real.pi) ^ (-(d : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) ht.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le, mul_assoc, ← Real.rpow_add ht]
    have hexp : -(d : ℝ) / 2 + 1 / 2 * (d : ℝ) = 0 := by ring
    rw [hexp, Real.rpow_zero, mul_one]
  have hterm0 : ∫⁻ y in ball x ((2 : ℝ) ^ n₀), ENNReal.ofReal (heatKernel d t (x - y)) * g y ≤
      ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2) * V * (2 : ℝ) ^ d) * dyadMax g x := by
    have hle1 : ∫⁻ y in ball x ((2 : ℝ) ^ n₀), ENNReal.ofReal (heatKernel d t (x - y)) * g y ≤
        ENNReal.ofReal ((4 * Real.pi * t) ^ (-(d : ℝ) / 2)) * ∫⁻ y in ball x ((2 : ℝ) ^ n₀), g y := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y => mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
      unfold heatKernel
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    refine hle1.trans ((mul_le_mul_of_nonneg_left (hball_bound n₀) zero_le).trans ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    have hpow : ((2 : ℝ) ^ n₀) ^ d ≤ (2 * Real.sqrt t) ^ d :=
      pow_le_pow_left₀ (by positivity) hn₀_lt.le d
    calc (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * (((2 : ℝ) ^ n₀) ^ d * V)
        ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * ((2 * Real.sqrt t) ^ d * V) := by gcongr
      _ = ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * (Real.sqrt t) ^ d) * V * (2 : ℝ) ^ d := by
          rw [mul_pow]; ring
      _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * V * (2 : ℝ) ^ d := by rw [htd_eq]
  have htermk : ∀ k : ℕ,
      ∫⁻ y in (ball x ((2 : ℝ) ^ (n₀ + k + 1)) \ ball x ((2 : ℝ) ^ (n₀ + k))),
        ENNReal.ofReal (heatKernel d t (x - y)) * g y ≤
      ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2) * V *
        ((Nat.factorial d : ℝ) * (16 : ℝ) ^ d * ((2 : ℝ) ^ (-(d : ℝ))) ^ k)) * dyadMax g x := by
    intro k
    have hexp_bound : ∀ y ∈ ball x ((2 : ℝ) ^ (n₀ + k + 1)) \ ball x ((2 : ℝ) ^ (n₀ + k)),
        heatKernel d t (x - y) ≤
          (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * ((Nat.factorial d : ℝ) * (4 : ℝ) ^ d * ((4 : ℝ) ^ k)⁻¹ ^ d) := by
      intro y hy
      have hy_ge : (2 : ℝ) ^ (n₀ + k) ≤ ‖x - y‖ := by
        have := hy.2
        simp only [mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at this
        exact this
      have hu_ge : (4 : ℝ) ^ k / 4 ≤ ‖x - y‖ ^ 2 / (4 * t) := by
        have h1 : (2 : ℝ) ^ k * Real.sqrt t ≤ ‖x - y‖ := by
          calc (2 : ℝ) ^ k * Real.sqrt t
              ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ n₀ := by gcongr
            _ = (2 : ℝ) ^ (n₀ + k) := by
                rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_comm]
            _ ≤ ‖x - y‖ := hy_ge
        have h2 : ((2 : ℝ) ^ k * Real.sqrt t) ^ 2 ≤ ‖x - y‖ ^ 2 := by gcongr
        rw [mul_pow, Real.sq_sqrt ht.le, ← pow_mul, mul_comm k 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at h2
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      have hexp_le : Real.exp (-‖x - y‖ ^ 2 / (4 * t)) ≤
          (Nat.factorial d : ℝ) * (4 : ℝ) ^ d * ((4 : ℝ) ^ k)⁻¹ ^ d := by
        have hu_pos : 0 < (4 : ℝ) ^ k / 4 := by positivity
        have hfact : ((4 : ℝ) ^ k / 4) ^ d / (Nat.factorial d : ℝ) ≤ Real.exp ((4 : ℝ) ^ k / 4) :=
          Real.pow_div_factorial_le_exp _ hu_pos.le d
        have hrec : Real.exp (-((4 : ℝ) ^ k / 4)) ≤ (Nat.factorial d : ℝ) / ((4 : ℝ) ^ k / 4) ^ d := by
          rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
          rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))] at hfact
          linarith
        have hle1 : Real.exp (-‖x - y‖ ^ 2 / (4 * t)) ≤ Real.exp (-((4 : ℝ) ^ k / 4)) := by
          apply Real.exp_le_exp.mpr
          rw [neg_div]; linarith
        refine hle1.trans (hrec.trans (le_of_eq ?_))
        rw [div_pow, div_div_eq_mul_div, div_eq_mul_inv, inv_pow]
      unfold heatKernel
      gcongr
    have hle1 : ∫⁻ y in (ball x ((2 : ℝ) ^ (n₀ + k + 1)) \ ball x ((2 : ℝ) ^ (n₀ + k))),
        ENNReal.ofReal (heatKernel d t (x - y)) * g y ≤
        ENNReal.ofReal ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
          ((Nat.factorial d : ℝ) * (4 : ℝ) ^ d * ((4 : ℝ) ^ k)⁻¹ ^ d)) *
        ∫⁻ y in ball x ((2 : ℝ) ^ (n₀ + k + 1)), g y := by
      refine (setLIntegral_mono_ae' (measurableSet_ball.diff measurableSet_ball)
        (Eventually.of_forall fun y hy => mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (hexp_bound y hy)) zero_le)).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_of_nonneg_left (lintegral_mono_set sdiff_subset) zero_le
    refine hle1.trans ((mul_le_mul_of_nonneg_left (hball_bound (n₀ + k + 1)) zero_le).trans ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    have hpow : ((2 : ℝ) ^ (n₀ + (k : ℤ) + 1)) ^ d ≤ ((2 : ℝ) ^ (k + 2) * Real.sqrt t) ^ d := by
      have h1 : (2 : ℝ) ^ (n₀ + (k : ℤ) + 1) ≤ (2 : ℝ) ^ (k + 2) * Real.sqrt t := by
        rw [zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_one, zpow_natCast]
        calc (2 : ℝ) ^ n₀ * (2 : ℝ) ^ k * 2
            ≤ (2 * Real.sqrt t) * (2 : ℝ) ^ k * 2 := by gcongr
          _ = (2 : ℝ) ^ (k + 2) * Real.sqrt t := by
              rw [pow_add]; ring
      gcongr
    have h42 : (4 : ℝ) ^ d * (((4 : ℝ) ^ k)⁻¹ ^ d * ((2 : ℝ) ^ (k + 2)) ^ d) =
        (16 : ℝ) ^ d * ((2 : ℝ) ^ (-(d : ℝ))) ^ k := by
      have hinner : (4 : ℝ) * (((4 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (k + 2)) = 16 * ((2 : ℝ) ^ k)⁻¹ := by
        have h4k : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
        rw [h4k, pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num]
        field_simp
        ring
      calc (4 : ℝ) ^ d * (((4 : ℝ) ^ k)⁻¹ ^ d * ((2 : ℝ) ^ (k + 2)) ^ d)
          = (4 * (((4 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (k + 2))) ^ d := by rw [← mul_pow, ← mul_pow]
        _ = (16 * ((2 : ℝ) ^ k)⁻¹) ^ d := by rw [hinner]
        _ = (16 : ℝ) ^ d * (((2 : ℝ) ^ k)⁻¹) ^ d := by rw [mul_pow]
        _ = (16 : ℝ) ^ d * ((2 : ℝ) ^ (-(d : ℝ))) ^ k := by
            rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow, inv_pow, ← pow_mul,
              ← pow_mul, mul_comm k d]
    calc (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
            ((Nat.factorial d : ℝ) * (4 : ℝ) ^ d * ((4 : ℝ) ^ k)⁻¹ ^ d) *
            (((2 : ℝ) ^ (n₀ + (k : ℤ) + 1)) ^ d * V)
        ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
            ((Nat.factorial d : ℝ) * (4 : ℝ) ^ d * ((4 : ℝ) ^ k)⁻¹ ^ d) *
            (((2 : ℝ) ^ (k + 2) * Real.sqrt t) ^ d * V) := by gcongr
      _ = ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * (Real.sqrt t) ^ d) * V *
            ((Nat.factorial d : ℝ) * ((4 : ℝ) ^ d * (((4 : ℝ) ^ k)⁻¹ ^ d * ((2 : ℝ) ^ (k + 2)) ^ d))) := by
          rw [mul_pow]; ring
      _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * V *
            ((Nat.factorial d : ℝ) * (16 : ℝ) ^ d * ((2 : ℝ) ^ (-(d : ℝ))) ^ k) := by
          rw [htd_eq, h42]; ring
  have hgeom : ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(d : ℝ))) ^ k) ≤ ENNReal.ofReal 2 := by
    have hr_le : (2 : ℝ) ^ (-(d : ℝ)) ≤ (1 / 2 : ℝ) := by
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div]
      exact inv_anti₀ two_pos (by
        have h1 : (1 : ℕ) ≤ d := hd
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ one_le_two h1)
    have hr_lt : (2 : ℝ) ^ (-(d : ℝ)) < 1 := lt_of_le_of_lt hr_le (by norm_num)
    have hsum : Summable (fun k : ℕ => ((2 : ℝ) ^ (-(d : ℝ))) ^ k) :=
      summable_geometric_of_lt_one (by positivity) hr_lt
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum,
      tsum_geometric_of_lt_one (by positivity) hr_lt]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  calc ∫⁻ y, ENNReal.ofReal (heatKernel d t (x - y)) * g y
      = ∫⁻ y in univ, ENNReal.ofReal (heatKernel d t (x - y)) * g y := by rw [Measure.restrict_univ]
    _ ≤ ∫⁻ y in ball x ((2 : ℝ) ^ n₀) ∪
          ⋃ k : ℕ, (ball x ((2 : ℝ) ^ (n₀ + k + 1)) \ ball x ((2 : ℝ) ^ (n₀ + k))),
          ENNReal.ofReal (heatKernel d t (x - y)) * g y := lintegral_mono_set hcov
    _ ≤ (∫⁻ y in ball x ((2 : ℝ) ^ n₀), ENNReal.ofReal (heatKernel d t (x - y)) * g y) +
          ∑' k : ℕ, ∫⁻ y in (ball x ((2 : ℝ) ^ (n₀ + k + 1)) \ ball x ((2 : ℝ) ^ (n₀ + k))),
            ENNReal.ofReal (heatKernel d t (x - y)) * g y := by
        exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_iUnion_le _ _))
    _ ≤ ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2) * V * (2 : ℝ) ^ d) * dyadMax g x +
          ∑' k : ℕ, ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2) * V *
            ((Nat.factorial d : ℝ) * (16 : ℝ) ^ d * ((2 : ℝ) ^ (-(d : ℝ))) ^ k)) * dyadMax g x := by
        gcongr with k
        exact htermk k
    _ ≤ ENNReal.ofReal C * dyadMax g x := by
        have hfactor : ∑' k : ℕ, ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2) * V *
              ((Nat.factorial d : ℝ) * (16 : ℝ) ^ d * ((2 : ℝ) ^ (-(d : ℝ))) ^ k)) * dyadMax g x =
            ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2) * V *
              ((Nat.factorial d : ℝ) * (16 : ℝ) ^ d)) *
              (∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(d : ℝ))) ^ k)) * dyadMax g x := by
          rw [ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
          congr 2; ext k
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        rw [hfactor]
        calc ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2) * V * (2 : ℝ) ^ d) * dyadMax g x +
              ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2) * V *
                ((Nat.factorial d : ℝ) * (16 : ℝ) ^ d)) *
                (∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(d : ℝ))) ^ k)) * dyadMax g x
            ≤ ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2) * V * (2 : ℝ) ^ d) * dyadMax g x +
              ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2) * V *
                ((Nat.factorial d : ℝ) * (16 : ℝ) ^ d)) *
                ENNReal.ofReal 2 * dyadMax g x := by gcongr
          _ = ENNReal.ofReal C * dyadMax g x := by
              rw [← add_mul, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 2; dsimp [C]; ring

private lemma ofReal_integral_le_lintegral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi hf_nn]
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

private lemma lintegral_Ioi_rpow_tail {α T : ℝ} (hα : α < -1) (hT : 0 < T) :
    ∫⁻ t in Ioi T, ENNReal.ofReal (t ^ α) = ENNReal.ofReal (-(T ^ (α + 1) / (α + 1))) := by
  have h1 : IntegrableOn (fun t : ℝ => t ^ α) (Ioi T) volume := integrableOn_Ioi_rpow_of_lt hα hT
  rw [← ofReal_integral_eq_lintegral_ofReal h1
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact Real.rpow_nonneg (hT.trans ht).le _)]
  rw [integral_Ioi_rpow_of_lt hα hT]
  congr 1; ring

private lemma bessel_subcritical {d : ℕ} (hd : 0 < d) {p s : ℝ} (hp : 1 < p) (hs : 0 < s)
    (hlt : s * p < (d : ℝ)) {v : Space d → ℝ} (hv : HasBesselOrder p s v) :
    MemLp v (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - s * p))) volume := by
  obtain ⟨g, hg_mem, hvg⟩ := hv
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set q : ℝ := (d : ℝ) * p / ((d : ℝ) - s * p)
  have hq_pos : 0 < q := div_pos (mul_pos hd_pos hp_pos) (sub_pos.mpr hlt)
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hbk_meas : Measurable (besselKernel (d := d) s) := by
    have hsm : StronglyMeasurable (fun xt : Space d × ℝ =>
        xt.2 ^ (s / 2 - 1) * Real.exp (-xt.2) *
          (4 * Real.pi * xt.2) ^ (-(d : ℝ) / 2) * Real.exp (-‖xt.1‖ ^ 2 / (4 * xt.2))) := by
      refine Measurable.stronglyMeasurable ?_
      fun_prop
    unfold besselKernel
    exact measurable_const.mul hsm.integral_prod_right'.measurable
  obtain ⟨g₀, hg₀_sm, hg₀_ae⟩ := hg_mem.1
  have hv_asm : AEStronglyMeasurable v volume := by
    have hconv_sm : StronglyMeasurable (fun x : Space d => ∫ y, besselKernel s (x - y) * g₀ y) := by
      have hprod : StronglyMeasurable (fun xy : Space d × Space d => besselKernel s (xy.1 - xy.2) * g₀ xy.2) :=
        ((hbk_meas.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable).mul
          (hg₀_sm.comp_measurable measurable_snd)
      exact hprod.integral_prod_right'
    refine hconv_sm.aestronglyMeasurable.congr ?_
    filter_upwards [hvg] with x hx
    rw [hx]
    exact integral_congr_ae (hg₀_ae.mono fun y hy => by dsimp only; rw [hy])
  refine ⟨hv_asm, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq_pos.le]
  set G : Space d → ℝ≥0∞ := fun y => ‖g₀ y‖ₑ
  have hG_meas : Measurable G := hg₀_sm.enorm
  set A : ℝ≥0∞ := (∫⁻ y, G y ^ p) ^ (1 / p)
  have hA_lt : A < ⊤ := by
    have h1 : ∫⁻ y, G y ^ p = ∫⁻ y, ‖g y‖ₑ ^ p :=
      lintegral_congr_ae (hg₀_ae.mono fun y hy => by dsimp [G]; rw [hy])
    have h2 := hg_mem.2
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp_pos.le] at h2
    rwa [← h1] at h2
  rcases eq_or_ne A 0 with hA0 | hA_ne0
  · have hg₀_zero : g₀ =ᵐ[volume] 0 := by
      have h1 : ∫⁻ y, G y ^ p = 0 := by
        by_contra hne
        have hpos : 0 < (∫⁻ y, G y ^ p) ^ (1 / p) :=
          ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne)
            (by
              have hlt' : (∫⁻ y, G y ^ p) ^ (1 / p) < ⊤ := hA_lt
              by_contra htop
              rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at hlt'
              exact lt_irrefl _ hlt')
        exact hpos.ne' hA0
      have h2 := (lintegral_eq_zero_iff (hG_meas.pow_const p)).mp h1
      filter_upwards [h2] with y hy
      have hGy : G y = 0 := by
        by_contra hne
        have : 0 < G y ^ p := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne) (by simp [G])
        exact this.ne' hy
      exact enorm_eq_zero.mp hGy
    have hv_zero : v =ᵐ[volume] 0 := by
      filter_upwards [hvg] with x hx
      rw [hx]
      have hzero_int : (fun y => besselKernel s (x - y) * g y) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
        filter_upwards [hg₀_ae, hg₀_zero] with y hy1 hy2
        have hy2' : g₀ y = 0 := hy2
        rw [hy1, hy2', mul_zero]
      rw [integral_congr_ae hzero_int, integral_zero]; rfl
    have h0 : ∫⁻ x, ‖v x‖ₑ ^ q = 0 := by
      calc ∫⁻ x, ‖v x‖ₑ ^ q = ∫⁻ _x, (0 : ℝ≥0∞) :=
            lintegral_congr_ae (hv_zero.mono fun x hx => by
              dsimp only; rw [hx]; simp [ENNReal.zero_rpow_of_pos hq_pos])
        _ = 0 := lintegral_zero
    rw [h0]; exact ENNReal.zero_lt_top
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := heatKernel_lconv_le_dyadMax (d := d) hd
  set C₂ : ℝ := heatHolderConst d p
  have hC₂_pos : 0 < C₂ := heatHolderConst_pos d hp
  set K₁ : ℝ := 2 * C₁ / s
  set K₂ : ℝ := 2 * C₂ / ((d : ℝ) / p - s)
  have hdp_sub : 0 < (d : ℝ) / p - s := by
    have : s < (d : ℝ) / p := (lt_div_iff₀ hp_pos).mpr hlt
    linarith
  have hK₁_pos : 0 < K₁ := div_pos (by positivity) hs
  have hK₂_pos : 0 < K₂ := div_pos (by positivity) hdp_sub
  set γ : ℝ := (1 / Real.Gamma (s / 2)) * (K₁ + K₂)
  have hγ_pos : 0 < γ :=
    mul_pos (div_pos one_pos (Real.Gamma_pos_of_pos (half_pos hs))) (add_pos hK₁_pos hK₂_pos)
  have hpq_rat : 1 - s * p / (d : ℝ) = p / q := by
    dsimp [q]; field_simp
  have h1mpq : 1 - p / q = s * p / (d : ℝ) := by linarith
  have h1mpq_nn : 0 ≤ 1 - p / q := by rw [h1mpq]; positivity
  have hpointwise : ∀ x : Space d,
      ‖∫ y, besselKernel s (x - y) * g y‖ₑ ≤
        ENNReal.ofReal γ * A ^ (1 - p / q) * (dyadMax G x) ^ (p / q) := by
    intro x
    have hstepA : ‖∫ y, besselKernel s (x - y) * g y‖ₑ ≤
        ENNReal.ofReal (1 / Real.Gamma (s / 2)) *
          ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (s / 2 - 1)) *
              ∫⁻ y, ENNReal.ofReal (heatKernel d t (x - y)) * G y := by
      calc ‖∫ y, besselKernel s (x - y) * g y‖ₑ
          ≤ ∫⁻ y, ‖besselKernel s (x - y) * g y‖ₑ := enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ y, ENNReal.ofReal (besselKernel s (x - y)) * G y := by
            refine lintegral_congr_ae (hg₀_ae.mono fun y hy => ?_)
            dsimp only [G]
            have hbk_nn : 0 ≤ besselKernel s (x - y) := by
              unfold besselKernel
              refine mul_nonneg (div_nonneg zero_le_one (Real.Gamma_pos_of_pos (half_pos hs)).le) ?_
              exact setIntegral_nonneg measurableSet_Ioi fun t ht => by
                have ht' : 0 < t := ht
                positivity
            rw [enorm_mul, Real.enorm_eq_ofReal hbk_nn, hy]
        _ ≤ ∫⁻ y, (ENNReal.ofReal (1 / Real.Gamma (s / 2)) *
              ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s / 2 - 1)) *
                ENNReal.ofReal (heatKernel d t (x - y))) * G y := by
            refine lintegral_mono fun y => mul_le_mul_of_nonneg_right ?_ zero_le
            unfold besselKernel
            rw [ENNReal.ofReal_mul (div_nonneg zero_le_one (Real.Gamma_pos_of_pos (half_pos hs)).le)]
            gcongr
            refine (ofReal_integral_le_lintegral_ofReal
              (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                  have ht' : 0 < t := ht; positivity)).trans ?_
            refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun t ht => ?_)
            have ht' : 0 < t := ht
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            unfold heatKernel
            have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            calc t ^ (s / 2 - 1) * Real.exp (-t) *
                  (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * t))
                = t ^ (s / 2 - 1) * ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
                    Real.exp (-‖x - y‖ ^ 2 / (4 * t))) * Real.exp (-t) := by ring
              _ ≤ t ^ (s / 2 - 1) * ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
                    Real.exp (-‖x - y‖ ^ 2 / (4 * t))) * 1 := by gcongr
              _ = _ := mul_one _
        _ = ENNReal.ofReal (1 / Real.Gamma (s / 2)) *
              ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s / 2 - 1)) *
                ∫⁻ y, ENNReal.ofReal (heatKernel d t (x - y)) * G y := by
            simp_rw [mul_assoc]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            have hmeas : Measurable (fun yt : Space d × ℝ =>
                ENNReal.ofReal (yt.2 ^ (s / 2 - 1)) * ENNReal.ofReal (heatKernel d yt.2 (x - yt.1)) * G yt.1) := by
              unfold heatKernel; fun_prop
            have h1 : ∀ y, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s / 2 - 1)) *
                ENNReal.ofReal (heatKernel d t (x - y))) * G y =
                ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s / 2 - 1)) *
                  ENNReal.ofReal (heatKernel d t (x - y)) * G y := fun y => by
              rw [← lintegral_mul_const' _ _ (by simp [G])]
            simp_rw [h1]
            rw [lintegral_lintegral_swap hmeas.aemeasurable]
            congr 1; ext t
            simp_rw [mul_assoc]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsplit_T : ∀ T : ℝ, 0 < T →
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (s / 2 - 1)) *
            ∫⁻ y, ENNReal.ofReal (heatKernel d t (x - y)) * G y ≤
        ENNReal.ofReal (K₁ * T ^ (s / 2)) * dyadMax G x +
        ENNReal.ofReal (K₂ * T ^ ((s - (d : ℝ) / p) / 2)) * A := by
      intro T hT
      have hunion : Ioi (0 : ℝ) ⊆ Ioo 0 T ∪ Ioi T ∪ {T} := fun t ht => by
        rcases lt_trichotomy t T with h | rfl | h
        · exact Or.inl (Or.inl ⟨ht, h⟩)
        · exact Or.inr rfl
        · exact Or.inl (Or.inr h)
      have hsplit : ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (s / 2 - 1)) * ∫⁻ y, ENNReal.ofReal (heatKernel d t (x - y)) * G y ≤
          (∫⁻ t in Ioo 0 T,
            ENNReal.ofReal (t ^ (s / 2 - 1)) * ∫⁻ y, ENNReal.ofReal (heatKernel d t (x - y)) * G y) +
          (∫⁻ t in Ioi T,
            ENNReal.ofReal (t ^ (s / 2 - 1)) * ∫⁻ y, ENNReal.ofReal (heatKernel d t (x - y)) * G y) := by
        calc _ ≤ ∫⁻ t in (Ioo 0 T ∪ Ioi T) ∪ {T}, _ := lintegral_mono_set hunion
          _ ≤ (∫⁻ t in Ioo 0 T ∪ Ioi T, _) + ∫⁻ t in {T}, _ := lintegral_union_le _ _ _
          _ ≤ ((∫⁻ t in Ioo 0 T, _) + ∫⁻ t in Ioi T, _) + 0 := by
              rw [setLIntegral_measure_zero {T} _ (by simp)]
              exact add_le_add (lintegral_union_le _ _ _) le_rfl
          _ = _ := add_zero _
      refine hsplit.trans (add_le_add ?_ ?_)
      · calc ∫⁻ t in Ioo 0 T,
              ENNReal.ofReal (t ^ (s / 2 - 1)) * ∫⁻ y, ENNReal.ofReal (heatKernel d t (x - y)) * G y
            ≤ ∫⁻ t in Ioo 0 T,
                ENNReal.ofReal (t ^ (s / 2 - 1)) * (ENNReal.ofReal C₁ * dyadMax G x) := by
              refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht => ?_)
              gcongr; exact hC₁ ht.1 x G
          _ = (∫⁻ t in Ioo 0 T, ENNReal.ofReal (t ^ (s / 2 - 1))) * (ENNReal.ofReal C₁ * dyadMax G x) := by
              rw [lintegral_mul_const _ (by fun_prop)]
          _ = ENNReal.ofReal (K₁ * T ^ (s / 2)) * dyadMax G x := by
              rw [lintegral_Ioo_rpow (α := s / 2 - 1) (by linarith) hT, sub_add_cancel,
                ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2; dsimp [K₁]; ring
      · calc ∫⁻ t in Ioi T,
              ENNReal.ofReal (t ^ (s / 2 - 1)) * ∫⁻ y, ENNReal.ofReal (heatKernel d t (x - y)) * G y
            ≤ ∫⁻ t in Ioi T,
                ENNReal.ofReal (t ^ (s / 2 - 1)) *
                  (ENNReal.ofReal (C₂ * t ^ (-(d : ℝ) / (2 * p))) * A) := by
              refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun t ht => ?_)
              gcongr; exact lintegral_heatKernel_mul_le hp (hT.trans ht) x hG_meas.aemeasurable
          _ = (∫⁻ t in Ioi T, ENNReal.ofReal (t ^ (s / 2 - (d : ℝ) / (2 * p) - 1))) *
                (ENNReal.ofReal C₂ * A) := by
              rw [← lintegral_mul_const _ (by fun_prop)]
              refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
              have ht_pos : 0 < t := hT.trans ht
              rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              calc t ^ (s / 2 - 1) * (C₂ * t ^ (-(d : ℝ) / (2 * p)))
                  = t ^ (s / 2 - 1) * t ^ (-(d : ℝ) / (2 * p)) * C₂ := by ring
                _ = t ^ (s / 2 - (d : ℝ) / (2 * p) - 1) * C₂ := by
                    rw [← Real.rpow_add ht_pos]; congr 2; ring
          _ = ENNReal.ofReal (K₂ * T ^ ((s - (d : ℝ) / p) / 2)) * A := by
              have hα : s / 2 - (d : ℝ) / (2 * p) - 1 < -1 := by
                have h1 : s / 2 - (d : ℝ) / (2 * p) = -(1 / 2) * ((d : ℝ) / p - s) := by ring
                linarith
              have hneg_nn : 0 ≤ -(T ^ (s / 2 - (d : ℝ) / (2 * p) - 1 + 1) /
                  (s / 2 - (d : ℝ) / (2 * p) - 1 + 1)) := by
                have hden : s / 2 - (d : ℝ) / (2 * p) - 1 + 1 < 0 := by
                  have h1 : s / 2 - (d : ℝ) / (2 * p) - 1 + 1 = -(1 / 2) * ((d : ℝ) / p - s) := by ring
                  linarith
                have hquot : T ^ (s / 2 - (d : ℝ) / (2 * p) - 1 + 1) /
                    (s / 2 - (d : ℝ) / (2 * p) - 1 + 1) ≤ 0 :=
                  div_nonpos_of_nonneg_of_nonpos (by positivity) hden.le
                linarith
              rw [lintegral_Ioi_rpow_tail hα hT, ← mul_assoc, ← ENNReal.ofReal_mul hneg_nn]
              congr 2
              have heq : s / 2 - (d : ℝ) / (2 * p) - 1 + 1 = (s - (d : ℝ) / p) / 2 := by ring
              rw [heq]; dsimp [K₂]
              rw [show s - (d : ℝ) / p = -((d : ℝ) / p - s) by ring]
              have hne1 : (d : ℝ) / p - s ≠ 0 := hdp_sub.ne'
              field_simp
    rcases eq_or_ne (dyadMax G x) 0 with hM0 | hM_ne0
    · refine hstepA.trans ?_
      have h0 : ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (s / 2 - 1)) * ∫⁻ y, ENNReal.ofReal (heatKernel d t (x - y)) * G y = 0 := by
        by_contra hne
        set I := ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (s / 2 - 1)) * ∫⁻ y, ENNReal.ofReal (heatKernel d t (x - y)) * G y
        have hI_pos : 0 < I := pos_iff_ne_zero.mpr hne
        set ε : ℝ≥0∞ := min I 1 / 2
        have hm_lt : min I 1 < ⊤ := (min_le_right I 1).trans_lt ENNReal.one_lt_top
        have hε_lt : ε < I := by
          have hm_pos : 0 < min I 1 := lt_min hI_pos zero_lt_one
          exact (ENNReal.half_lt_self hm_pos.ne' hm_lt.ne).trans_le (min_le_left _ _)
        have hε_pos : 0 < ε := ENNReal.half_pos (lt_min hI_pos zero_lt_one).ne'
        have hε_neTop : ε ≠ ⊤ := (ENNReal.div_lt_top hm_lt.ne two_ne_zero).ne
        set a₀ : ℝ := A.toReal
        have hAr_pos : 0 < a₀ := ENNReal.toReal_pos hA_ne0 hA_lt.ne
        set δ : ℝ := ε.toReal
        have hδ_pos : 0 < δ := ENNReal.toReal_pos hε_pos.ne' hε_neTop
        set T : ℝ := (δ / (K₂ * a₀)) ^ (2 / (s - (d : ℝ) / p))
        have hT_pos : 0 < T := Real.rpow_pos_of_pos (by positivity) _
        have hle_ε : I ≤ ε := by
          calc I ≤ ENNReal.ofReal (K₁ * T ^ (s / 2)) * dyadMax G x +
                    ENNReal.ofReal (K₂ * T ^ ((s - (d : ℝ) / p) / 2)) * A := hsplit_T T hT_pos
            _ = ENNReal.ofReal (K₂ * T ^ ((s - (d : ℝ) / p) / 2) * a₀) := by
                have hA_eq : A = ENNReal.ofReal a₀ := (ENNReal.ofReal_toReal hA_lt.ne).symm
                rw [hM0, mul_zero, zero_add, hA_eq, ← ENNReal.ofReal_mul (by positivity)]
            _ = ENNReal.ofReal δ := by
                congr 1
                have hKA_ne : K₂ * a₀ ≠ 0 := mul_ne_zero hK₂_pos.ne' hAr_pos.ne'
                have hTpow : T ^ ((s - (d : ℝ) / p) / 2) = δ / (K₂ * a₀) := by
                  dsimp [T]
                  have hexp1 : 2 / (s - (d : ℝ) / p) * ((s - (d : ℝ) / p) / 2) = 1 := by
                    have hne' : s - (d : ℝ) / p ≠ 0 := by linarith
                    rw [div_mul_div_comm, mul_comm 2, div_self (mul_ne_zero hne' two_ne_zero)]
                  rw [← Real.rpow_mul (by positivity), hexp1, Real.rpow_one]
                rw [hTpow]
                field_simp
            _ = ε := ENNReal.ofReal_toReal hε_neTop
        exact not_lt_of_ge hle_ε hε_lt
      rw [h0, mul_zero]; exact zero_le
    rcases eq_or_ne (dyadMax G x) ⊤ with hMtop | hM_neTop
    · rw [hMtop, ENNReal.top_rpow_of_pos (div_pos hp_pos hq_pos),
        ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr hγ_pos).ne'
          (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA_ne0) hA_lt.ne).ne')]
      exact le_top
    · set a : ℝ := A.toReal
      set m : ℝ := (dyadMax G x).toReal
      have ha_pos : 0 < a := ENNReal.toReal_pos hA_ne0 hA_lt.ne
      have hm_pos : 0 < m := ENNReal.toReal_pos hM_ne0 hM_neTop
      set T : ℝ := (a / m) ^ (2 * p / (d : ℝ))
      have hT_pos : 0 < T := Real.rpow_pos_of_pos (div_pos ha_pos hm_pos) _
      refine hstepA.trans ?_
      refine (mul_le_mul_of_nonneg_left (hsplit_T T hT_pos) zero_le).trans ?_
      rw [← ENNReal.ofReal_toReal hA_lt.ne, ← ENNReal.ofReal_toReal hM_neTop]
      change ENNReal.ofReal (1 / Real.Gamma (s / 2)) *
          (ENNReal.ofReal (K₁ * T ^ (s / 2)) * ENNReal.ofReal m +
            ENNReal.ofReal (K₂ * T ^ ((s - (d : ℝ) / p) / 2)) * ENNReal.ofReal a) ≤
        ENNReal.ofReal γ * (ENNReal.ofReal a) ^ (1 - p / q) * (ENNReal.ofReal m) ^ (p / q)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_nonneg ha_pos.le h1mpq_nn,
        ENNReal.ofReal_rpow_of_nonneg hm_pos.le (div_nonneg hp_pos.le hq_pos.le),
        ← ENNReal.ofReal_mul hγ_pos.le, ← ENNReal.ofReal_mul (by positivity)]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      have hT1 : T ^ (s / 2) * m = a ^ (1 - p / q) * m ^ (p / q) := by
        dsimp [T]
        have hm_sub : m / m ^ (s * p / (d : ℝ)) = m ^ (1 - s * p / (d : ℝ)) := by
          have := Real.rpow_sub hm_pos 1 (s * p / (d : ℝ))
          rw [Real.rpow_one] at this
          exact this.symm
        rw [← Real.rpow_mul (div_nonneg ha_pos.le hm_pos.le),
          show 2 * p / (d : ℝ) * (s / 2) = s * p / (d : ℝ) by ring,
          Real.div_rpow ha_pos.le hm_pos.le, div_mul_eq_mul_div, mul_div_assoc,
          hm_sub, hpq_rat, ← h1mpq]
      have hT2 : T ^ ((s - (d : ℝ) / p) / 2) * a = a ^ (1 - p / q) * m ^ (p / q) := by
        dsimp [T]
        have ha_add : a ^ (s * p / (d : ℝ) - 1) * a = a ^ (s * p / (d : ℝ)) := by
          have := Real.rpow_add ha_pos (s * p / (d : ℝ) - 1) 1
          rw [Real.rpow_one, sub_add_cancel] at this
          exact this.symm
        rw [← Real.rpow_mul (div_nonneg ha_pos.le hm_pos.le),
          show 2 * p / (d : ℝ) * ((s - (d : ℝ) / p) / 2) = s * p / (d : ℝ) - 1 by field_simp,
          Real.div_rpow ha_pos.le hm_pos.le, div_mul_eq_mul_div, ha_add,
          div_eq_mul_inv, ← Real.rpow_neg hm_pos.le,
          show -(s * p / (d : ℝ) - 1) = 1 - s * p / (d : ℝ) by ring,
          hpq_rat, ← h1mpq]
      dsimp [γ]
      calc 1 / Real.Gamma (s / 2) * (K₁ * T ^ (s / 2) * m + K₂ * T ^ ((s - (d : ℝ) / p) / 2) * a)
          = 1 / Real.Gamma (s / 2) * (K₁ * (T ^ (s / 2) * m) + K₂ * (T ^ ((s - (d : ℝ) / p) / 2) * a)) := by ring
        _ = 1 / Real.Gamma (s / 2) * (K₁ + K₂) * a ^ (1 - p / q) * m ^ (p / q) := by
            rw [hT1, hT2]; ring
  have hmain : ∫⁻ x, ‖v x‖ₑ ^ q ≤
      (ENNReal.ofReal γ * A ^ (1 - p / q)) ^ q * ∫⁻ x, (dyadMax G x) ^ p := by
    calc ∫⁻ x, ‖v x‖ₑ ^ q
        = ∫⁻ x, ‖∫ y, besselKernel s (x - y) * g y‖ₑ ^ q :=
          lintegral_congr_ae (hvg.mono fun x hx => by dsimp only; rw [hx])
      _ ≤ ∫⁻ x, (ENNReal.ofReal γ * A ^ (1 - p / q) * (dyadMax G x) ^ (p / q)) ^ q :=
          lintegral_mono fun x => ENNReal.rpow_le_rpow (hpointwise x) hq_pos.le
      _ = ∫⁻ x, (ENNReal.ofReal γ * A ^ (1 - p / q)) ^ q * (dyadMax G x) ^ p := by
          congr 1; ext x
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
          congr 1
          rw [← ENNReal.rpow_mul, div_mul_cancel₀ p hq_pos.ne']
      _ = (ENNReal.ofReal γ * A ^ (1 - p / q)) ^ q * ∫⁻ x, (dyadMax G x) ^ p :=
          lintegral_const_mul _ ((measurable_dyadMax hG_meas).pow_const p)
  refine hmain.trans_lt ?_
  have hM_lt : ∫⁻ x, (dyadMax G x) ^ p < ⊤ := by
    refine (strong_type_dyadMax hp hG_meas).trans_lt ?_
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hlt' : (∫⁻ y, G y ^ p) ^ (1 / p) < ⊤ := hA_lt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at hlt'
    exact lt_irrefl _ hlt'
  refine ENNReal.mul_lt_top ?_ hM_lt
  exact ENNReal.rpow_lt_top_of_nonneg hq_pos.le
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg h1mpq_nn hA_lt.ne)).ne

/-! ### Section 4: Integer-order Sobolev embeddings via mollification, GNS, Morrey, and FTC -/

private lemma nat_lt_infty (m : ℕ) : (m : WithTop ℕ∞) < (∞ : WithTop ℕ∞) :=
  WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)

private lemma nat_le_infty (m : ℕ) : (m : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
  (nat_lt_infty m).le

private lemma infty_add_nat_le_infty (m : ℕ) : (∞ : WithTop ℕ∞) + m ≤ (∞ : WithTop ℕ∞) := by
  change (((⊤ : ℕ∞) : WithTop ℕ∞) + ((m : ℕ∞) : WithTop ℕ∞)) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  rw [← WithTop.coe_add, WithTop.coe_le_coe]
  exact le_top

private lemma hasCompactSupport_iteratedFDeriv_apply {d : ℕ} {f : Space d → ℝ}
    (hcf : HasCompactSupport f) (j : ℕ) (m : Fin j → Space d) :
    HasCompactSupport (fun x => iteratedFDeriv ℝ j f x m) :=
  HasCompactSupport.of_support_subset_isCompact (hcf.iteratedFDeriv (𝕜 := ℝ) j).isCompact
    fun x hx => subset_tsupport _ (fun h0 => hx (by simp [h0]))

private lemma hasCompactSupport_fderiv_apply {d : ℕ} {f : Space d → ℝ}
    (hcf : HasCompactSupport f) (u : Space d) :
    HasCompactSupport (fun x => fderiv ℝ f x u) :=
  HasCompactSupport.of_support_subset_isCompact (hcf.fderiv ℝ).isCompact
    fun x hx => subset_tsupport _ (fun h0 => hx (by simp [h0]))

private def stdBump (d n : ℕ) : ContDiffBump (0 : Space d) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    linarith

private def mollify {d : ℕ} (n : ℕ) (f : Space d → ℝ) : Space d → ℝ :=
  f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (stdBump d n).normed volume

private lemma mollify_def {d : ℕ} (n : ℕ) (f : Space d → ℝ) (x : Space d) :
    mollify n f x = ∫ y, f y * (stdBump d n).normed volume (x - y) := by
  simp [mollify, convolution_def]

private lemma mollify_eq_swap {d : ℕ} (n : ℕ) (f : Space d → ℝ) (x : Space d) :
    mollify n f x = ∫ y, f (x - y) * (stdBump d n).normed volume y := by
  rw [mollify, convolution_eq_swap]
  rfl

private lemma mollify_eq_left {d : ℕ} (n : ℕ) (f : Space d → ℝ) (x : Space d) :
    mollify n f x = ((stdBump d n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x := by
  rw [mollify_eq_swap, convolution_def]
  congr 1; ext y; simp [mul_comm]

private lemma mollify_sub {d : ℕ} (n : ℕ) {f₁ f₂ : Space d → ℝ}
    (hf₁ : LocallyIntegrable f₁ volume) (hf₂ : LocallyIntegrable f₂ volume) :
    mollify n (f₁ - f₂) = mollify n f₁ - mollify n f₂ := by
  ext x
  simp only [Pi.sub_apply, mollify_def]
  have h1 : Integrable (fun y => f₁ y * (stdBump d n).normed volume (x - y)) volume :=
    ((stdBump d n).hasCompactSupport_normed.convolutionExists_right
      (ContinuousLinearMap.lsmul ℝ ℝ) hf₁ (stdBump d n).continuous_normed x)
  have h2 : Integrable (fun y => f₂ y * (stdBump d n).normed volume (x - y)) volume :=
    ((stdBump d n).hasCompactSupport_normed.convolutionExists_right
      (ContinuousLinearMap.lsmul ℝ ℝ) hf₂ (stdBump d n).continuous_normed x)
  simp_rw [sub_mul]
  exact integral_sub h1 h2

private lemma ae_tendsto_mollify {d : ℕ} {f : Space d → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume, Tendsto (fun n => mollify n f x) atTop (𝓝 (f x)) := by
  have hrOut : Tendsto (fun n : ℕ => (stdBump d n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : ∀ᶠ n : ℕ in atTop, (stdBump d n).rOut ≤ 2 * (stdBump d n).rIn :=
    Eventually.of_forall fun n => by
      dsimp [stdBump]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp; rfl
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hrOut hratio hf] with x hx
  simpa only [mollify_eq_left] using hx

private lemma eLpNorm_mollify_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (n : ℕ) {f : Space d → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (mollify n f) (ENNReal.ofReal p) volume ≤ eLpNorm f (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  set ρ : Space d → ℝ := (stdBump d n).normed volume
  have hρ_nn : ∀ y, 0 ≤ ρ y := (stdBump d n).nonneg_normed
  have hρ_int : ∫⁻ y, ENNReal.ofReal (ρ y) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (stdBump d n).integrable_normed
      (Eventually.of_forall hρ_nn), (stdBump d n).integral_normed, ENNReal.ofReal_one]
  obtain ⟨f₀, hf₀_sm, hf₀_ae⟩ := hf.1
  have hpt : ∀ x : Space d,
      ‖mollify n f x‖ₑ ^ p ≤ ∫⁻ y, ‖f₀ (x - y)‖ₑ ^ p * ENNReal.ofReal (ρ y) := by
    intro x
    have hstep1 : ‖mollify n f x‖ₑ ≤ ∫⁻ y, ‖f₀ (x - y)‖ₑ * ENNReal.ofReal (ρ y) := by
      rw [mollify_eq_swap]
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      have hae_sub : (fun y => f (x - y)) =ᵐ[volume] (fun y => f₀ (x - y)) := by
        have hmp : MeasurePreserving (fun y : Space d => x - y) volume volume :=
          Measure.measurePreserving_sub_left volume x
        exact hmp.quasiMeasurePreserving.ae_eq_comp hf₀_ae
      refine lintegral_congr_ae (hae_sub.mono fun y hy => ?_)
      dsimp only at hy ⊢
      rw [hy, enorm_mul, Real.enorm_eq_ofReal (hρ_nn y)]
    rcases hp.eq_or_lt with rfl | hp_gt
    · simpa using hstep1
    · set q := Real.conjExponent p
      have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp_gt
      have hq_pos : 0 < q := hpq.symm.pos
      have hsplit : ∀ y : Space d, ‖f₀ (x - y)‖ₑ * ENNReal.ofReal (ρ y) =
          (‖f₀ (x - y)‖ₑ * ENNReal.ofReal (ρ y) ^ (1 / p)) * ENNReal.ofReal (ρ y) ^ (1 / q) := by
        intro y
        have hsum : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
        rw [mul_assoc]
        congr 1
        rw [← ENNReal.rpow_add_of_nonneg (1 / p) (1 / q)
          (one_div_nonneg.mpr hp_pos.le) (one_div_nonneg.mpr hq_pos.le),
          hsum, ENNReal.rpow_one]
      have hholder : ∫⁻ y, ‖f₀ (x - y)‖ₑ * ENNReal.ofReal (ρ y) ≤
          (∫⁻ y, ‖f₀ (x - y)‖ₑ ^ p * ENNReal.ofReal (ρ y)) ^ (1 / p) := by
        simp_rw [hsplit]
        have hm1 : AEMeasurable (fun y => ‖f₀ (x - y)‖ₑ * ENNReal.ofReal (ρ y) ^ (1 / p)) volume :=
          ((hf₀_sm.comp_measurable (measurable_const.sub measurable_id)).enorm.mul
            ((ENNReal.measurable_ofReal.comp (stdBump d n).continuous_normed.measurable).pow_const _)).aemeasurable
        have hm2 : AEMeasurable (fun y => ENNReal.ofReal (ρ y) ^ (1 / q)) volume :=
          ((ENNReal.measurable_ofReal.comp (stdBump d n).continuous_normed.measurable).pow_const _).aemeasurable
        have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hm1 hm2
        have h1 : ∀ y, (‖f₀ (x - y)‖ₑ * ENNReal.ofReal (ρ y) ^ (1 / p)) ^ p =
            ‖f₀ (x - y)‖ₑ ^ p * ENNReal.ofReal (ρ y) := fun y => by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
        have h2 : ∀ y, (ENNReal.ofReal (ρ y) ^ (1 / q)) ^ q = ENNReal.ofReal (ρ y) := fun y => by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
        simp_rw [h1, h2, hρ_int, ENNReal.one_rpow, mul_one] at hh
        exact hh
      have hle := (ENNReal.rpow_le_rpow (hstep1.trans hholder) hp_pos.le)
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hle
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp_pos.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hmeas_prod : Measurable (fun xy : Space d × Space d =>
      ‖f₀ (xy.1 - xy.2)‖ₑ ^ p * ENNReal.ofReal (ρ xy.2)) :=
    ((hf₀_sm.comp_measurable (measurable_fst.sub measurable_snd)).enorm.pow_const p).mul
      ((ENNReal.measurable_ofReal.comp (stdBump d n).continuous_normed.measurable).comp measurable_snd)
  calc ∫⁻ x, ‖mollify n f x‖ₑ ^ p
      ≤ ∫⁻ x, ∫⁻ y, ‖f₀ (x - y)‖ₑ ^ p * ENNReal.ofReal (ρ y) := lintegral_mono hpt
    _ = ∫⁻ y, ∫⁻ x, ‖f₀ (x - y)‖ₑ ^ p * ENNReal.ofReal (ρ y) :=
        lintegral_lintegral_swap hmeas_prod.aemeasurable
    _ = ∫⁻ y, (∫⁻ x, ‖f₀ (x - y)‖ₑ ^ p) * ENNReal.ofReal (ρ y) := by
        congr 1; ext y; rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ y, (∫⁻ x, ‖f₀ x‖ₑ ^ p) * ENNReal.ofReal (ρ y) := by
        congr 1; ext y; rw [lintegral_sub_right_eq_self (fun z => ‖f₀ z‖ₑ ^ p) y]
    _ = (∫⁻ x, ‖f₀ x‖ₑ ^ p) * ∫⁻ y, ENNReal.ofReal (ρ y) :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (stdBump d n).continuous_normed.measurable)
    _ = ∫⁻ x, ‖f x‖ₑ ^ p := by
        rw [hρ_int, mul_one]
        exact lintegral_congr_ae (hf₀_ae.symm.mono fun x hx => by dsimp only; rw [hx])

private lemma tendsto_eLpNorm_mollify {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {f : Space d → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    Tendsto (fun n => eLpNorm (mollify n f - f) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  set δ : ℝ≥0∞ := min (ε / 3) 1
  have hδ_pos : 0 < δ := lt_min (ENNReal.div_pos hε.ne' (by norm_num)) zero_lt_one
  have hδ_lt : δ < ⊤ := (min_le_right _ _).trans_lt ENNReal.one_lt_top
  obtain ⟨h, hh_supp, hfh_le, hh_cont, hh_mem⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofReal_ne_top hδ_pos.ne'
  have hh_ucont : UniformContinuous h := hh_supp.uniformContinuous_of_continuous hh_cont
  set K : Set (Space d) := tsupport h + closedBall (0 : Space d) 1
  have hK_comp : IsCompact K := hh_supp.isCompact.add (isCompact_closedBall (0 : Space d) 1)
  have hK_lt : volume K < ⊤ := hK_comp.measure_lt_top
  set M : ℝ := (volume K).toReal + 1
  have hM_pos : 0 < M := by have : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg; linarith
  set c : ℝ := δ.toReal / M ^ (1 / p)
  have hδr_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ_pos.ne' hδ_lt.ne
  have hc_pos : 0 < c := div_pos hδr_pos (Real.rpow_pos_of_pos hM_pos _)
  rw [Metric.uniformContinuous_iff] at hh_ucont
  obtain ⟨η, hη_pos, hη⟩ := hh_ucont c hc_pos
  have hev : ∀ᶠ n : ℕ in atTop, (stdBump d n).rOut < η :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hη_pos))
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  have hsub_eq : mollify n f - f = mollify n (f - h) + (mollify n h - h) + (h - f) := by
    have hm : mollify n (f - h) = mollify n f - mollify n h :=
      mollify_sub n (hf.locallyIntegrable hp1) (hh_mem.locallyIntegrable hp1)
    rw [hm]; ext x; simp
  have hmh_cont : Continuous (mollify n h) :=
    ((stdBump d n).hasCompactSupport_normed.contDiff_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) (hh_mem.locallyIntegrable hp1)
      ((stdBump d n).contDiff_normed (n := ⊤))).continuous
  have hmfh_cont : Continuous (mollify n (f - h)) :=
    ((stdBump d n).hasCompactSupport_normed.contDiff_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) ((hf.sub hh_mem).locallyIntegrable hp1)
      ((stdBump d n).contDiff_normed (n := ⊤))).continuous
  have h1 : eLpNorm (mollify n (f - h)) (ENNReal.ofReal p) volume ≤ δ :=
    (eLpNorm_mollify_le hp n (hf.sub hh_mem)).trans hfh_le
  have h3 : eLpNorm (h - f) (ENNReal.ofReal p) volume ≤ δ := by
    rw [show h - f = -(f - h) by ext x; simp, eLpNorm_neg]
    exact hfh_le
  have h2 : eLpNorm (mollify n h - h) (ENNReal.ofReal p) volume ≤ δ := by
    have hdist_le : ∀ x : Space d, dist (mollify n h x) (h x) ≤ c := by
      intro x
      rw [mollify_eq_left]
      refine (stdBump d n).dist_normed_convolution_le hh_cont.aestronglyMeasurable fun y hy => ?_
      have hlt : dist y x < η := lt_trans hy (hN n hn)
      exact (hη hlt).le
    have hsupp_diff : ∀ x ∉ K, mollify n h x - h x = 0 := by
      intro x hxK
      have hx_noth : x ∉ tsupport h := fun hxh => hxK ⟨x, hxh, 0, mem_closedBall_self zero_le_one, add_zero x⟩
      have hhx : h x = 0 := image_eq_zero_of_notMem_tsupport hx_noth
      have hmhx : mollify n h x = 0 := by
        rw [mollify_eq_swap]
        have hzero : ∀ y, h (x - y) * (stdBump d n).normed volume y = 0 := by
          intro y
          by_cases hy : y ∈ ball (0 : Space d) (stdBump d n).rOut
          · have hy1 : y ∈ closedBall (0 : Space d) 1 := by
              rw [mem_closedBall_zero_iff]
              have hr1 : (stdBump d n).rOut ≤ 1 := by
                dsimp [stdBump]; exact div_le_one_of_le₀ (by linarith) (by positivity)
              exact le_trans (mem_ball_zero_iff.mp hy).le hr1
            have hxy : x - y ∉ tsupport h := fun hxy_in =>
              hxK ⟨x - y, hxy_in, y, hy1, sub_add_cancel x y⟩
            rw [image_eq_zero_of_notMem_tsupport hxy, zero_mul]
          · have hρ0 : (stdBump d n).normed volume y = 0 := by
              rw [← Function.notMem_support, (stdBump d n).support_normed_eq]
              exact hy
            rw [hρ0, mul_zero]
        simp_rw [hzero, integral_zero]
      rw [hmhx, hhx, sub_self]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp_pos.le]
    have hlint_le : ∫⁻ x, ‖mollify n h x - h x‖ₑ ^ p ≤ ENNReal.ofReal (c ^ p) * volume K := by
      calc ∫⁻ x, ‖mollify n h x - h x‖ₑ ^ p
          = ∫⁻ x in K, ‖mollify n h x - h x‖ₑ ^ p := by
            rw [← lintegral_indicator hK_comp.isClosed.measurableSet]
            congr 1; ext x
            by_cases hx : x ∈ K
            · simp [hx]
            · simp [hx, hsupp_diff x hx, ENNReal.zero_rpow_of_pos hp_pos]
        _ ≤ ∫⁻ _x in K, ENNReal.ofReal (c ^ p) := by
            refine setLIntegral_mono' hK_comp.isClosed.measurableSet fun x _ => ?_
            rw [← ENNReal.ofReal_rpow_of_nonneg hc_pos.le hp_pos.le]
            refine ENNReal.rpow_le_rpow ?_ hp_pos.le
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (by simpa [dist_eq_norm] using hdist_le x)
        _ = ENNReal.ofReal (c ^ p) * volume K := setLIntegral_const _ _
    calc (∫⁻ x, ‖mollify n h x - h x‖ₑ ^ p) ^ (1 / p)
        ≤ (ENNReal.ofReal (c ^ p) * volume K) ^ (1 / p) := ENNReal.rpow_le_rpow hlint_le (by positivity)
      _ ≤ (ENNReal.ofReal (c ^ p) * ENNReal.ofReal M) ^ (1 / p) := by
          gcongr
          rw [← ENNReal.ofReal_toReal hK_lt.ne]
          exact ENNReal.ofReal_le_ofReal (by dsimp [M]; linarith)
      _ = ENNReal.ofReal (c * M ^ (1 / p)) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            Real.mul_rpow (by positivity) hM_pos.le,
            ← Real.rpow_mul hc_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ = δ := by
          dsimp [c]
          rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hM_pos _).ne', ENNReal.ofReal_toReal hδ_lt.ne]
  have htri : eLpNorm (mollify n f - f) (ENNReal.ofReal p) volume ≤
      eLpNorm (mollify n (f - h)) (ENNReal.ofReal p) volume +
        eLpNorm (mollify n h - h) (ENNReal.ofReal p) volume +
        eLpNorm (h - f) (ENNReal.ofReal p) volume := by
    rw [hsub_eq]
    have ht1 := eLpNorm_add_le
      (hmfh_cont.aestronglyMeasurable.add (hmh_cont.sub hh_cont).aestronglyMeasurable)
      (hh_mem.1.sub hf.1) hp1
    have ht2 := eLpNorm_add_le (μ := (volume : Measure (Space d)))
      hmfh_cont.aestronglyMeasurable
      (hmh_cont.sub hh_cont).aestronglyMeasurable hp1
    exact ht1.trans (add_le_add ht2 le_rfl)
  calc eLpNorm (mollify n f - f) (ENNReal.ofReal p) volume
      ≤ δ + δ + δ := htri.trans (add_le_add (add_le_add h1 h2) h3)
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by gcongr <;> exact min_le_left _ _
    _ = ε := by
        rw [show ε / 3 + ε / 3 + ε / 3 = 3 * (ε / 3) by ring]
        exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

private lemma iteratedFDeriv_conv_right {d : ℕ} {f g : Space d → ℝ}
    (hf : LocallyIntegrable f volume) (hg : ContDiff ℝ ∞ g) (hcg : HasCompactSupport g)
    (j : ℕ) (x : Space d) (m : Fin j → Space d) :
    iteratedFDeriv ℝ j (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x m =
      ∫ y, f y * iteratedFDeriv ℝ j g (x - y) m := by
  induction j generalizing x with
  | zero =>
    simp [iteratedFDeriv_zero_apply, convolution_def]
  | succ j ih =>
    have hF_diff : ContDiff ℝ ∞ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
      hcg.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf hg
    have hF_da : DifferentiableAt ℝ (iteratedFDeriv ℝ j (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)) x :=
      (hF_diff.differentiable_iteratedFDeriv (m := j) (nat_lt_infty j)).differentiableAt
    rw [hF_da.iteratedFDeriv_succ_apply_left']
    set g' : Space d → ℝ := fun z => iteratedFDeriv ℝ j g z (Fin.tail m)
    have heq_fn : (fun z => iteratedFDeriv ℝ j (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) z (Fin.tail m)) =
        f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g' := by
      ext z
      rw [ih z (Fin.tail m), convolution_def]
      rfl
    have hg'_diff : ContDiff ℝ ∞ g' :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Space d) ℝ (Fin.tail m)).contDiff.comp
        (hg.iteratedFDeriv_right (i := j) (m := ∞) (infty_add_nat_le_infty j))
    have hg'_supp : HasCompactSupport g' :=
      hasCompactSupport_iteratedFDeriv_apply hcg j (Fin.tail m)
    rw [heq_fn]
    have hfderiv := (hg'_supp.hasFDerivAt_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) hf (hg'_diff.of_le (nat_le_infty 1)) x).fderiv
    rw [hfderiv, convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hf
      (hg'_supp.fderiv ℝ) (hg'_diff.continuous_fderiv (by simp)), convolution_def]
    congr 1; ext y
    have hg_da : DifferentiableAt ℝ (iteratedFDeriv ℝ j g) (x - y) :=
      (hg.differentiable_iteratedFDeriv (m := j) (nat_lt_infty j)).differentiableAt
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [hg_da.iteratedFDeriv_succ_apply_left']

private lemma iteratedFDeriv_comp_sub_left {d : ℕ} {g : Space d → ℝ}
    (hg : ContDiff ℝ ∞ g) (j : ℕ) (x y : Space d) (m : Fin j → Space d) :
    iteratedFDeriv ℝ j (fun z => g (x - z)) y m =
      (-1 : ℝ) ^ j * iteratedFDeriv ℝ j g (x - y) m := by
  induction j generalizing y with
  | zero =>
    simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    have hcomp_diff : ContDiff ℝ ∞ (fun z => g (x - z)) :=
      hg.comp (contDiff_const.sub contDiff_id)
    have hda : DifferentiableAt ℝ (iteratedFDeriv ℝ j (fun z => g (x - z))) y :=
      (hcomp_diff.differentiable_iteratedFDeriv (m := j) (nat_lt_infty j)).differentiableAt
    rw [hda.iteratedFDeriv_succ_apply_left']
    have heq_fn : (fun z => iteratedFDeriv ℝ j (fun w => g (x - w)) z (Fin.tail m)) =
        fun z => (-1 : ℝ) ^ j * iteratedFDeriv ℝ j g (x - z) (Fin.tail m) := by
      ext z; exact ih z (Fin.tail m)
    rw [heq_fn]
    set g' : Space d → ℝ := fun w => iteratedFDeriv ℝ j g w (Fin.tail m)
    have hg'_diff : ContDiff ℝ ∞ g' :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Space d) ℝ (Fin.tail m)).contDiff.comp
        (hg.iteratedFDeriv_right (i := j) (m := ∞) (infty_add_nat_le_infty j))
    have h1 : HasFDerivAt (fun z => g' (x - z))
        ((fderiv ℝ g' (x - y)).comp (-ContinuousLinearMap.id ℝ (Space d))) y := by
      have hsub : HasFDerivAt (fun z : Space d => x - z) (-ContinuousLinearMap.id ℝ (Space d)) y :=
        (hasFDerivAt_id y).const_sub x
      exact (hg'_diff.differentiable (by simp) (x - y)).hasFDerivAt.comp y hsub
    have h2 : HasFDerivAt (fun z => (-1 : ℝ) ^ j * g' (x - z))
        ((-1 : ℝ) ^ j • ((fderiv ℝ g' (x - y)).comp (-ContinuousLinearMap.id ℝ (Space d)))) y :=
      h1.const_mul ((-1 : ℝ) ^ j)
    rw [h2.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      neg_apply, ContinuousLinearMap.id_apply, map_neg, smul_eq_mul]
    have hg_da : DifferentiableAt ℝ (iteratedFDeriv ℝ j g) (x - y) :=
      (hg.differentiable_iteratedFDeriv (m := j) (nat_lt_infty j)).differentiableAt
    rw [hg_da.iteratedFDeriv_succ_apply_left']
    rw [pow_succ]; ring

private lemma iteratedFDeriv_mollify_eq_weak {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {v g : Space d → ℝ} (hv : MemLp v (ENNReal.ofReal p) volume)
    {j : ℕ} {a : Fin j → Fin d}
    (hweak : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, v x * iteratedFDeriv ℝ j φ x (fun i => EuclideanSpace.single (a i) 1)) =
        (-1 : ℝ) ^ j * ∫ x, g x * φ x)
    (n : ℕ) (x : Space d) :
    iteratedFDeriv ℝ j (mollify n v) x (fun i => EuclideanSpace.single (a i) 1) =
      mollify n g x := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  set ρ : Space d → ℝ := (stdBump d n).normed volume
  have hρ_diff : ContDiff ℝ ∞ ρ := (stdBump d n).contDiff_normed
  have hρ_supp : HasCompactSupport ρ := (stdBump d n).hasCompactSupport_normed
  rw [mollify, iteratedFDeriv_conv_right (hv.locallyIntegrable hp1) hρ_diff hρ_supp]
  set φ : Space d → ℝ := fun y => ρ (x - y)
  have hφ_diff : ContDiff ℝ ∞ φ := hρ_diff.comp (contDiff_const.sub contDiff_id)
  have hφ_supp : HasCompactSupport φ := hρ_supp.comp_homeomorph (Homeomorph.subLeft x)
  have hsign : ∀ y : Space d,
      iteratedFDeriv ℝ j ρ (x - y) (fun i => EuclideanSpace.single (a i) 1) =
        (-1 : ℝ) ^ j * iteratedFDeriv ℝ j φ y (fun i => EuclideanSpace.single (a i) 1) := by
    intro y
    rw [iteratedFDeriv_comp_sub_left hρ_diff j x y, ← mul_assoc, ← mul_pow,
      show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow, one_mul]
  have hpull : (∫ y, v y * iteratedFDeriv ℝ j ρ (x - y) (fun i => EuclideanSpace.single (a i) 1)) =
      (-1 : ℝ) ^ j * ∫ y, v y * iteratedFDeriv ℝ j φ y (fun i => EuclideanSpace.single (a i) 1) := by
    rw [← integral_const_mul]
    congr 1; ext y; rw [hsign y]; ring
  rw [hpull, hweak φ hφ_diff hφ_supp, ← mul_assoc, ← mul_pow,
    show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow, one_mul, mollify_def]

private lemma memLp_of_ae_zero_outside_compact {d : ℕ} {K : Set (Space d)} (hK : IsCompact K)
    {p q : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) {g : Space d → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) volume) (hsupp : ∀ᵐ x ∂volume, x ∉ K → g x = 0) :
    MemLp g (ENNReal.ofReal q) volume := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hgK : MemLp g (ENNReal.ofReal q) (volume.restrict K) :=
    (hg.restrict K).mono_exponent (ENNReal.ofReal_le_ofReal hqp)
  refine ⟨hg.1, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq_pos.le]
  have heq : ∫⁻ x, ‖g x‖ₑ ^ q = ∫⁻ x in K, ‖g x‖ₑ ^ q := by
    rw [← lintegral_indicator hK.isClosed.measurableSet]
    refine lintegral_congr_ae (hsupp.mono fun x hx => ?_)
    by_cases hxK : x ∈ K
    · simp [hxK]
    · simp [hxK, hx hxK, ENNReal.zero_rpow_of_pos hq_pos]
  rw [heq]
  have hlt := hgK.2
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq_pos.le] at hlt
  exact hlt

private lemma weak_deriv_memLp_of_le {d : ℕ} {p q : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    {v g : Space d → ℝ} (hcv : HasCompactSupport v)
    (hg : MemLp g (ENNReal.ofReal p) volume) {j : ℕ} {a : Fin j → Fin d}
    (hweak : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, v x * iteratedFDeriv ℝ j φ x (fun i => EuclideanSpace.single (a i) 1)) =
        (-1 : ℝ) ^ j * ∫ x, g x * φ x) :
    MemLp g (ENNReal.ofReal q) volume := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hq.trans hqp)
  refine memLp_of_ae_zero_outside_compact hcv.isCompact hq hqp hg ?_
  filter_upwards [ae_tendsto_mollify (hg.locallyIntegrable hp1)] with x hx hxK
  have hopen : IsOpen (tsupport v)ᶜ := (isClosed_tsupport v).isOpen_compl
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x hxK
  have hev : ∀ᶠ n : ℕ in atTop, (stdBump d n).rOut < r / 2 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hr_pos))
  have hzero_ev : ∀ᶠ n : ℕ in atTop, mollify n g x = 0 := by
    filter_upwards [hev] with n hn
    set ρ : Space d → ℝ := (stdBump d n).normed volume
    set φ : Space d → ℝ := fun y => ρ (x - y)
    have hφ_diff : ContDiff ℝ ∞ φ := (stdBump d n).contDiff_normed.comp (contDiff_const.sub contDiff_id)
    have hφ_supp : HasCompactSupport φ := (stdBump d n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
    have htsupp_φ : tsupport φ ⊆ ball x r := by
      intro y hy
      have h1 : x - y ∈ tsupport ρ := by
        have hcomp : tsupport (ρ ∘ fun z => x - z) = (fun z => x - z) ⁻¹' tsupport ρ :=
          tsupport_comp_eq_preimage ρ (Homeomorph.subLeft x)
        have hy' : y ∈ (fun z => x - z) ⁻¹' tsupport ρ := by rwa [← hcomp]
        exact hy'
      rw [(stdBump d n).tsupport_normed_eq, mem_closedBall_zero_iff] at h1
      rw [mem_ball, dist_eq_norm, norm_sub_rev]
      linarith
    have hprod_zero : ∀ y, v y * iteratedFDeriv ℝ j φ y (fun i => EuclideanSpace.single (a i) 1) = 0 := by
      intro y
      by_cases hy : y ∈ tsupport v
      · have hy_not : y ∉ tsupport φ := fun hyφ => (hr_sub (htsupp_φ hyφ)) hy
        have hy_not' : y ∉ tsupport (iteratedFDeriv ℝ j φ) := fun h => hy_not (tsupport_iteratedFDeriv_subset j h)
        rw [image_eq_zero_of_notMem_tsupport hy_not', zero_apply, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    have hweak0 := hweak φ hφ_diff hφ_supp
    simp_rw [hprod_zero, integral_zero] at hweak0
    have hne : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    have hint0 : ∫ y, g y * φ y = 0 := (mul_eq_zero.mp hweak0.symm).resolve_left hne
    simpa [mollify_def, φ, ρ] using hint0
  have htend0 : Tendsto (fun n => mollify n g x) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero_ev.mono fun n hn => hn.symm)
  exact tendsto_nhds_unique hx htend0

private lemma opNorm_fderiv_le_sum_partials {d : ℕ} (L : Space d →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ m : Fin d, ‖L (EuclideanSpace.single m 1)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound L (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun h => ?_
  have hexp : h = ∑ m : Fin d, h m • EuclideanSpace.single m (1 : ℝ) := by
    refine PiLp.ext fun i => ?_
    simp [EuclideanSpace.single, Pi.single_apply]
  calc ‖L h‖
      = ‖∑ m : Fin d, h m • L (EuclideanSpace.single m 1)‖ := by
        conv_lhs => rw [hexp]
        simp [map_sum, map_smul]
    _ ≤ ∑ m : Fin d, ‖h m • L (EuclideanSpace.single m 1)‖ := norm_sum_le _ _
    _ = ∑ m : Fin d, ‖h m‖ * ‖L (EuclideanSpace.single m 1)‖ := by
        congr 1; ext m; rw [norm_smul]
    _ ≤ ∑ m : Fin d, ‖h‖ * ‖L (EuclideanSpace.single m 1)‖ := by
        refine Finset.sum_le_sum fun m _ =>
          mul_le_mul_of_nonneg_right (PiLp.norm_apply_le h m) (norm_nonneg _)
    _ = (∑ m : Fin d, ‖L (EuclideanSpace.single m 1)‖) * ‖h‖ := by
        rw [← Finset.mul_sum, mul_comm]

private lemma eLpNorm_fderiv_le_sum_partials {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {f : Space d → ℝ} (hf : ContDiff ℝ 1 f) :
    eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) volume ≤
      ∑ m : Fin d, eLpNorm (fun x => fderiv ℝ f x (EuclideanSpace.single m 1)) (ENNReal.ofReal p) volume := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hle : eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) volume ≤
      eLpNorm (fun x => ∑ m : Fin d, ‖fderiv ℝ f x (EuclideanSpace.single m 1)‖)
        (ENNReal.ofReal p) volume := by
    refine eLpNorm_mono_enorm fun x => ?_
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (opNorm_fderiv_le_sum_partials (fderiv ℝ f x))
  refine hle.trans ?_
  have hsum := eLpNorm_sum_le (μ := (volume : Measure (Space d))) (s := (Finset.univ : Finset (Fin d)))
    (f := fun m x => ‖fderiv ℝ f x (EuclideanSpace.single m 1)‖)
    (fun m _ => (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm).aestronglyMeasurable)
    hp1
  rw [show (fun x => ∑ m : Fin d, ‖fderiv ℝ f x (EuclideanSpace.single m 1)‖) =
      ∑ m : Fin d, fun x => ‖fderiv ℝ f x (EuclideanSpace.single m 1)‖ by ext x; simp]
  refine hsum.trans (Finset.sum_le_sum fun m _ => le_of_eq ?_)
  exact eLpNorm_norm _

private lemma iterated_gns_smooth {d : ℕ} (hd : 0 < d) (r : ℕ) :
    ∀ {p : ℝ}, 1 ≤ p → (r : ℝ) * p < (d : ℝ) →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Space d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        eLpNorm f (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - (r : ℝ) * p))) volume ≤
          C * ∑ a : Fin r → Fin d,
            eLpNorm (fun x => iteratedFDeriv ℝ r f x (fun i => EuclideanSpace.single (a i) 1))
              (ENNReal.ofReal p) volume := by
  induction r with
  | zero =>
    intro p hp _
    refine ⟨1, ENNReal.one_ne_top, fun f _ _ => ?_⟩
    have hq : (d : ℝ) * p / ((d : ℝ) - (0 : ℕ) * p) = p := by
      have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
      simp [hd_ne]
    rw [hq, one_mul, Fintype.sum_unique]
    exact le_of_eq (eLpNorm_congr_ae (Eventually.of_forall fun x => by simp [iteratedFDeriv_zero_apply]))
  | succ r ih =>
    intro p hp hlt
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hp_lt_d : p < (d : ℝ) := by
      have h1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith
      have : p ≤ ((r + 1 : ℕ) : ℝ) * p := by push_cast; nlinarith
      exact lt_of_le_of_lt this hlt
    set p₁ : ℝ := (d : ℝ) * p / ((d : ℝ) - p)
    have hdp_pos : 0 < (d : ℝ) - p := sub_pos.mpr hp_lt_d
    have hp₁_ge : 1 ≤ p₁ := by
      dsimp [p₁]
      rw [le_div_iff₀ hdp_pos]
      nlinarith
    have hrp₁_lt : (r : ℝ) * p₁ < (d : ℝ) := by
      dsimp [p₁]
      rw [mul_div_assoc', div_lt_iff₀ hdp_pos]
      push_cast at hlt
      nlinarith
    obtain ⟨C_r, hCr_neTop, hCr⟩ := ih hp₁_ge hrp₁_lt
    set p₀ : ℝ≥0 := ⟨p, hp_pos.le⟩
    set p₁₀ : ℝ≥0 := ⟨p₁, (zero_lt_one.trans_le hp₁_ge).le⟩
    set C_gns : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Space d)) p₀
    refine ⟨C_r * (C_gns : ℝ≥0∞), ENNReal.mul_ne_top hCr_neTop ENNReal.coe_ne_top, ?_⟩
    intro f hf hcf
    have hexp_eq : (d : ℝ) * p₁ / ((d : ℝ) - (r : ℝ) * p₁) =
        (d : ℝ) * p / ((d : ℝ) - ((r + 1 : ℕ) : ℝ) * p) := by
      dsimp [p₁]
      push_cast
      have hden1 : (d : ℝ) - p ≠ 0 := hdp_pos.ne'
      have hden2 : (d : ℝ) - ((r : ℝ) + 1) * p ≠ 0 := by push_cast at hlt; linarith
      field_simp
      ring
    rw [← hexp_eq]
    refine (hCr f hf hcf).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le (a := C_r))
    have hstep_a : ∀ a : Fin r → Fin d,
        eLpNorm (fun x => iteratedFDeriv ℝ r f x (fun i => EuclideanSpace.single (a i) 1))
          (ENNReal.ofReal p₁) volume ≤
        (C_gns : ℝ≥0∞) * ∑ m : Fin d,
          eLpNorm (fun x => iteratedFDeriv ℝ (r + 1) f x
            (fun i => EuclideanSpace.single (Fin.cons (α := fun _ => Fin d) m a i) 1)) (ENNReal.ofReal p) volume := by
      intro a
      set u : Space d → ℝ := fun x => iteratedFDeriv ℝ r f x (fun i => EuclideanSpace.single (a i) 1)
      have hu_diff : ContDiff ℝ 1 u :=
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Space d) ℝ
          (fun i => EuclideanSpace.single (a i) 1)).contDiff.comp
          (hf.iteratedFDeriv_right (i := r) (m := ∞) (infty_add_nat_le_infty r))).of_le (nat_le_infty 1)
      have hu_supp : HasCompactSupport u :=
        hasCompactSupport_iteratedFDeriv_apply hcf r (fun i => EuclideanSpace.single (a i) 1)
      have hp₁_inv : (p₁₀ : ℝ)⁻¹ = (p₀ : ℝ)⁻¹ - (Module.finrank ℝ (Space d) : ℝ)⁻¹ := by
        rw [finrank_euclideanSpace_fin]
        change p₁⁻¹ = p⁻¹ - (d : ℝ)⁻¹
        dsimp [p₁]
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        have hp_ne : p ≠ 0 := hp_pos.ne'
        field_simp
      have hgns := eLpNorm_le_eLpNorm_fderiv_of_eq (F := ℝ) volume hu_diff hu_supp
        (p := p₀) (p' := p₁₀) (by exact_mod_cast hp) (by rw [finrank_euclideanSpace_fin]; exact hd) hp₁_inv
      have hp_coe : (p₀ : ℝ≥0∞) = ENNReal.ofReal p := (ENNReal.ofReal_eq_coe_nnreal hp_pos.le).symm
      have hp₁_coe : (p₁₀ : ℝ≥0∞) = ENNReal.ofReal p₁ := (ENNReal.ofReal_eq_coe_nnreal (zero_lt_one.trans_le hp₁_ge).le).symm
      rw [hp_coe, hp₁_coe] at hgns
      refine hgns.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
      refine (eLpNorm_fderiv_le_sum_partials hp hu_diff).trans (Finset.sum_le_sum fun m _ => le_of_eq ?_)
      refine eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)
      have hda : DifferentiableAt ℝ (iteratedFDeriv ℝ r f) x :=
        (hf.differentiable_iteratedFDeriv (m := r) (nat_lt_infty r)).differentiableAt
      have hcons : (fun i : Fin (r + 1) => EuclideanSpace.single (Fin.cons (α := fun _ => Fin d) m a i) (1 : ℝ)) =
          Fin.cons (EuclideanSpace.single m (1 : ℝ)) (fun i : Fin r => EuclideanSpace.single (a i) 1) := by
        funext i; refine Fin.cases ?_ ?_ i <;> simp
      dsimp only
      rw [hcons, hda.iteratedFDeriv_succ_apply_left']
      simp [u]
    calc ∑ a : Fin r → Fin d,
            eLpNorm (fun x => iteratedFDeriv ℝ r f x (fun i => EuclideanSpace.single (a i) 1))
              (ENNReal.ofReal p₁) volume
        ≤ ∑ a : Fin r → Fin d, (C_gns : ℝ≥0∞) * ∑ m : Fin d,
            eLpNorm (fun x => iteratedFDeriv ℝ (r + 1) f x
              (fun i => EuclideanSpace.single (Fin.cons (α := fun _ => Fin d) m a i) 1)) (ENNReal.ofReal p) volume :=
          Finset.sum_le_sum fun a _ => hstep_a a
      _ = (C_gns : ℝ≥0∞) * ∑ a : Fin r → Fin d, ∑ m : Fin d,
            eLpNorm (fun x => iteratedFDeriv ℝ (r + 1) f x
              (fun i => EuclideanSpace.single (Fin.cons (α := fun _ => Fin d) m a i) 1)) (ENNReal.ofReal p) volume := by
          rw [Finset.mul_sum]
      _ = (C_gns : ℝ≥0∞) * ∑ b : Fin (r + 1) → Fin d,
            eLpNorm (fun x => iteratedFDeriv ℝ (r + 1) f x
              (fun i => EuclideanSpace.single (b i) 1)) (ENNReal.ofReal p) volume := by
          congr 1
          rw [← Fintype.sum_prod_type']
          refine Fintype.sum_equiv
            { toFun := fun p => Fin.cons (α := fun _ => Fin d) p.2 p.1
              invFun := fun b => (Fin.tail b, b 0)
              left_inv := fun ⟨a, m⟩ => by simp
              right_inv := fun b => Fin.cons_self_tail b }
            _ _ (fun ⟨a, m⟩ => rfl)

private lemma lintegral_ball_comp_add_smul {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Space d)
    (H : Space d → ℝ≥0∞) :
    ∫⁻ y in ball (0 : Space d) 1, H (x + t • y) =
      ENNReal.ofReal ((t ^ d)⁻¹) * ∫⁻ z in ball x t, H z := by
  let e : Space d ≃ᵐ Space d := (Homeomorph.smul (Units.mk0 t ht.ne')).toMeasurableEquiv
  have he_app : ∀ y : Space d, e y = t • y := fun _ => rfl
  have h1 : ∀ y : Space d, (ball (0 : Space d) 1).indicator (fun y => H (x + t • y)) y =
      (ball (0 : Space d) t).indicator (fun z => H (x + z)) (e y) := by
    intro y
    rw [he_app]
    have hiff : y ∈ ball (0 : Space d) 1 ↔ t • y ∈ ball (0 : Space d) t := by
      simp only [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le]
      exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    by_cases hy : y ∈ ball (0 : Space d) 1
    · simp [hy, hiff.mp hy]
    · simp [hy, mt hiff.mpr hy]
  calc ∫⁻ y in ball (0 : Space d) 1, H (x + t • y)
      = ∫⁻ y, (ball (0 : Space d) 1).indicator (fun y => H (x + t • y)) y :=
        (lintegral_indicator measurableSet_ball _).symm
    _ = ∫⁻ y, (ball (0 : Space d) t).indicator (fun z => H (x + z)) (e y) := by
        congr 1; ext y; exact h1 y
    _ = ∫⁻ z, (ball (0 : Space d) t).indicator (fun z => H (x + z)) z ∂(volume.map e) :=
        (lintegral_map_equiv _ e).symm
    _ = ENNReal.ofReal |(t ^ d)⁻¹| * ∫⁻ z, (ball (0 : Space d) t).indicator (fun z => H (x + z)) z := by
        have hmap : Measure.map e volume = ENNReal.ofReal |(t ^ d)⁻¹| • volume := by
          have := Measure.map_addHaar_smul (volume : Measure (Space d)) ht.ne'
          rwa [finrank_euclideanSpace_fin] at this
        rw [hmap, lintegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal ((t ^ d)⁻¹) * ∫⁻ z in ball x t, H z := by
        rw [abs_of_nonneg (by positivity)]
        congr 1
        have htrans : ∫⁻ z, (ball (0 : Space d) t).indicator (fun z => H (x + z)) z =
            ∫⁻ z, (ball x t).indicator H (x + z) := by
          congr 1; ext z
          have hiff : z ∈ ball (0 : Space d) t ↔ x + z ∈ ball x t := by
            simp [mem_ball, dist_eq_norm]
          by_cases hz : z ∈ ball (0 : Space d) t
          · simp [hz, hiff.mp hz]
          · simp [hz, mt hiff.mpr hz]
        rw [htrans, lintegral_add_left_eq_self ((ball x t).indicator H) x,
          lintegral_indicator measurableSet_ball]

private lemma lintegral_set_le_holder {d : ℕ} {r : ℝ} (hr : 1 < r) {S : Set (Space d)}
    {H : Space d → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z in S, H z ≤ (volume S) ^ (1 - 1 / r) * (∫⁻ z, H z ^ r) ^ (1 / r) := by
  set q := Real.conjExponent r
  have hrq : r.HolderConjugate q := Real.HolderConjugate.conjExponent hr
  have h1r : 1 - 1 / r = 1 / q := by
    have := hrq.inv_add_inv_eq_one
    linarith [one_div r, one_div q]
  rw [h1r]
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hrq.symm
    (f := fun _ : Space d => (1 : ℝ≥0∞)) aemeasurable_const hH.aemeasurable
  have hl : ∫⁻ z in S, ((fun _ : Space d => (1 : ℝ≥0∞)) * H) z = ∫⁻ z in S, H z := by
    congr 1; ext z; simp
  rw [hl] at hh
  refine hh.trans ?_
  simp only [ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ, one_mul]
  gcongr
  exact Measure.restrict_le_self

private lemma morrey_linf_bound {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : (d : ℝ) < r) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Space d → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      ∀ x : Space d,
        ‖f x‖ₑ ≤ C * (eLpNorm f (ENNReal.ofReal r) volume +
          eLpNorm (fderiv ℝ f) (ENNReal.ofReal r) volume) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr1 : 1 < r := lt_of_le_of_lt hd1 hr
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  set V : ℝ≥0∞ := volume (ball (0 : Space d) 1)
  have hV_pos : 0 < V := isOpen_ball.measure_pos volume ⟨0, mem_ball_self one_pos⟩
  have hV_lt : V < ⊤ := measure_ball_lt_top
  set α : ℝ := 1 / (1 - (d : ℝ) / r)
  have hα_pos : 0 < α := by
    dsimp [α]
    have : (d : ℝ) / r < 1 := (div_lt_one hr_pos).mpr hr
    positivity
  set C : ℝ≥0∞ := V⁻¹ * V ^ (1 - 1 / r) * (1 + ENNReal.ofReal α)
  have hC_neTop : C ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hV_pos.ne')
      (ENNReal.rpow_lt_top_of_nonneg (by
        have : 1 / r ≤ 1 := div_le_one_of_le₀ hr1.le hr_pos.le
        linarith) hV_lt.ne).ne)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)
  refine ⟨C, hC_neTop, ?_⟩
  intro f hf _ x
  have hpt : ∀ y ∈ ball (0 : Space d) 1,
      ‖f x‖ₑ ≤ ‖f (x + y)‖ₑ + ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x + t • y)‖ₑ := by
    intro y hy
    have hy_le : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hy).le
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => f (x + s • y)) (fderiv ℝ f (x + t • y) y) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => x + s • y) y t := by
        simpa using ((hasDerivAt_id t).smul_const y).const_add x
      exact (hf.differentiable one_ne_zero (x + t • y)).hasFDerivAt.comp_hasDerivAt t h1
    have hcont_d : Continuous (fun t : ℝ => fderiv ℝ f (x + t • y) y) :=
      ((hf.continuous_fderiv one_ne_zero).comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_d.intervalIntegrable 0 1)
    have hfx_eq : f x = f (x + y) - ∫ t in (0 : ℝ)..1, fderiv ℝ f (x + t • y) y := by
      simp only [one_smul, zero_smul, add_zero] at hftc
      linarith
    have hle_r : ‖f x‖ₑ ≤ ‖f (x + y)‖ₑ + ‖∫ t in (0 : ℝ)..1, fderiv ℝ f (x + t • y) y‖ₑ := by
      rw [hfx_eq]; exact enorm_sub_le
    refine hle_r.trans (add_le_add le_rfl ?_)
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine setLIntegral_mono' measurableSet_Ioc fun t _ => ?_
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖fderiv ℝ f (x + t • y) y‖ ≤ ‖fderiv ℝ f (x + t • y)‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ f (x + t • y)‖ * 1 := mul_le_mul_of_nonneg_left hy_le (norm_nonneg _)
      _ = ‖fderiv ℝ f (x + t • y)‖ := mul_one _
  have hmeas_fd : Measurable (fun z : Space d => ‖fderiv ℝ f z‖ₑ) :=
    (hf.continuous_fderiv one_ne_zero).measurable.enorm
  have hmeas_f : Measurable (fun z : Space d => ‖f z‖ₑ) := hf.continuous.measurable.enorm
  have hint_y : V * ‖f x‖ₑ ≤
      (∫⁻ y in ball (0 : Space d) 1, ‖f (x + y)‖ₑ) +
        ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in ball (0 : Space d) 1, ‖fderiv ℝ f (x + t • y)‖ₑ := by
    have h1 : V * ‖f x‖ₑ = ∫⁻ _y in ball (0 : Space d) 1, ‖f x‖ₑ := by
      rw [setLIntegral_const, mul_comm]
    rw [h1]
    have h2 : ∫⁻ _y in ball (0 : Space d) 1, ‖f x‖ₑ ≤
        ∫⁻ y in ball (0 : Space d) 1,
          (‖f (x + y)‖ₑ + ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x + t • y)‖ₑ) :=
      setLIntegral_mono' measurableSet_ball hpt
    refine h2.trans ?_
    have hm1 : Measurable (fun y : Space d => ‖f (x + y)‖ₑ) :=
      hmeas_f.comp (measurable_const.add measurable_id)
    rw [lintegral_add_left hm1]
    refine add_le_add le_rfl (le_of_eq ?_)
    have hprod_m : Measurable (fun yt : Space d × ℝ => ‖fderiv ℝ f (x + yt.2 • yt.1)‖ₑ) :=
      hmeas_fd.comp (measurable_const.add (measurable_snd.smul measurable_fst))
    exact lintegral_lintegral_swap hprod_m.aemeasurable
  have hterm1 : ∫⁻ y in ball (0 : Space d) 1, ‖f (x + y)‖ₑ ≤
      V ^ (1 - 1 / r) * eLpNorm f (ENNReal.ofReal r) volume := by
    have hh := lintegral_set_le_holder hr1 (S := ball (0 : Space d) 1)
      (H := fun y => ‖f (x + y)‖ₑ) (hmeas_f.comp (measurable_const.add measurable_id))
    refine hh.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) zero_le)
    rw [lintegral_add_left_eq_self (fun z => ‖f z‖ₑ ^ r) x,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr_pos.le]
  have hterm2 : ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in ball (0 : Space d) 1, ‖fderiv ℝ f (x + t • y)‖ₑ ≤
      V ^ (1 - 1 / r) * ENNReal.ofReal α * eLpNorm (fderiv ℝ f) (ENNReal.ofReal r) volume := by
    have hslice : ∀ t ∈ Ioc (0 : ℝ) 1,
        ∫⁻ y in ball (0 : Space d) 1, ‖fderiv ℝ f (x + t • y)‖ₑ ≤
          ENNReal.ofReal (t ^ (-(d : ℝ) / r)) *
            (V ^ (1 - 1 / r) * eLpNorm (fderiv ℝ f) (ENNReal.ofReal r) volume) := by
      intro t ht
      have ht_pos : 0 < t := ht.1
      rw [lintegral_ball_comp_add_smul ht_pos x (fun z => ‖fderiv ℝ f z‖ₑ)]
      have hh := lintegral_set_le_holder hr1 (S := ball x t) hmeas_fd
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hr_pos.le]
      refine (mul_le_mul_of_nonneg_left hh zero_le).trans (le_of_eq ?_)
      have hvol : volume (ball x t) = ENNReal.ofReal (t ^ d) * V := by
        rw [Measure.addHaar_ball_of_pos volume x ht_pos, finrank_euclideanSpace_fin]
      have h1r_nn : 0 ≤ 1 - 1 / r := by
        have : 1 / r ≤ 1 := div_le_one_of_le₀ hr1.le hr_pos.le; linarith
      rw [hvol, ENNReal.mul_rpow_of_nonneg _ _ h1r_nn,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) h1r_nn]
      have hexp : ENNReal.ofReal ((t ^ d)⁻¹) * ENNReal.ofReal ((t ^ d) ^ (1 - 1 / r)) =
          ENNReal.ofReal (t ^ (-(d : ℝ) / r)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← Real.rpow_natCast t d, ← Real.rpow_neg ht_pos.le,
          ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]
        congr 1; ring
      calc ENNReal.ofReal ((t ^ d)⁻¹) *
            ((ENNReal.ofReal ((t ^ d) ^ (1 - 1 / r)) * V ^ (1 - 1 / r)) *
              (∫⁻ z, ‖fderiv ℝ f z‖ₑ ^ r) ^ (1 / r))
          = (ENNReal.ofReal ((t ^ d)⁻¹) * ENNReal.ofReal ((t ^ d) ^ (1 - 1 / r))) *
              (V ^ (1 - 1 / r) * (∫⁻ z, ‖fderiv ℝ f z‖ₑ ^ r) ^ (1 / r)) := by ring
        _ = _ := by rw [hexp]
    calc ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in ball (0 : Space d) 1, ‖fderiv ℝ f (x + t • y)‖ₑ
        ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(d : ℝ) / r)) *
            (V ^ (1 - 1 / r) * eLpNorm (fderiv ℝ f) (ENNReal.ofReal r) volume) :=
          setLIntegral_mono' measurableSet_Ioc hslice
      _ = (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(d : ℝ) / r))) *
            (V ^ (1 - 1 / r) * eLpNorm (fderiv ℝ f) (ENNReal.ofReal r) volume) :=
          lintegral_mul_const _ (by fun_prop)
      _ = ENNReal.ofReal α * (V ^ (1 - 1 / r) * eLpNorm (fderiv ℝ f) (ENNReal.ofReal r) volume) := by
          congr 1
          rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm,
            lintegral_Ioo_rpow (α := -(d : ℝ) / r) (by
              have : (d : ℝ) / r < 1 := (div_lt_one hr_pos).mpr hr
              rw [neg_div]; linarith) zero_lt_one,
            Real.one_rpow]
          congr 1; dsimp [α]; congr 1; ring
      _ = V ^ (1 - 1 / r) * ENNReal.ofReal α * eLpNorm (fderiv ℝ f) (ENNReal.ofReal r) volume := by
          ring
  have hcombined : V * ‖f x‖ₑ ≤
      V ^ (1 - 1 / r) * (1 + ENNReal.ofReal α) *
        (eLpNorm f (ENNReal.ofReal r) volume + eLpNorm (fderiv ℝ f) (ENNReal.ofReal r) volume) := by
    calc V * ‖f x‖ₑ
        ≤ V ^ (1 - 1 / r) * eLpNorm f (ENNReal.ofReal r) volume +
            V ^ (1 - 1 / r) * ENNReal.ofReal α * eLpNorm (fderiv ℝ f) (ENNReal.ofReal r) volume :=
          hint_y.trans (add_le_add hterm1 hterm2)
      _ ≤ V ^ (1 - 1 / r) * (1 + ENNReal.ofReal α) * eLpNorm f (ENNReal.ofReal r) volume +
            V ^ (1 - 1 / r) * (1 + ENNReal.ofReal α) * eLpNorm (fderiv ℝ f) (ENNReal.ofReal r) volume := by
          refine add_le_add ?_ ?_
          · have h1le : V ^ (1 - 1 / r) ≤ V ^ (1 - 1 / r) * (1 + ENNReal.ofReal α) := by
              conv_lhs => rw [← mul_one (V ^ (1 - 1 / r))]
              exact mul_le_mul_of_nonneg_left le_self_add zero_le
            exact mul_le_mul_of_nonneg_right h1le zero_le
          · gcongr; exact le_add_self
      _ = _ := (mul_add _ _ _).symm
  have hmul := mul_le_mul_of_nonneg_left hcombined (zero_le (a := V⁻¹))
  rw [← mul_assoc, ENNReal.inv_mul_cancel hV_pos.ne' hV_lt.ne, one_mul, ← mul_assoc, ← mul_assoc] at hmul
  exact hmul

private lemma iterated_ftc_linf_aux {d : ℕ} (m : ℕ) (hm : m ≤ d)
    {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) (y : Fin d → ℝ) :
    ‖f (WithLp.toLp 2 y)‖ₑ ≤
      (∫⋯∫⁻_(Finset.univ.filter (fun j : Fin d => d - m ≤ j.1)),
        (fun z : Fin d → ℝ =>
          ‖iteratedFDeriv ℝ m f (WithLp.toLp 2 z)
            (fun i : Fin m => EuclideanSpace.single ⟨d - m + i.1, by omega⟩ 1)‖ₑ)) y := by
  induction m with
  | zero =>
    have hempty : Finset.univ.filter (fun j : Fin d => d - 0 ≤ j.1) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, lmarginal_empty]
    simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    have hm' : m ≤ d := Nat.le_of_succ_le hm
    set s_m : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => d - m ≤ j.1)
    set j₀ : Fin d := ⟨d - (m + 1), by omega⟩
    have hj₀_not : j₀ ∉ s_m := by
      simp only [s_m, j₀, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hs_eq : Finset.univ.filter (fun j : Fin d => d - (m + 1) ≤ j.1) = insert j₀ s_m := by
      ext j
      simp only [s_m, j₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    refine (ih hm').trans ?_
    set g_m : Space d → ℝ := fun w =>
      iteratedFDeriv ℝ m f w (fun i : Fin m => EuclideanSpace.single ⟨d - m + i.1, by omega⟩ 1)
    have hgm_diff : ContDiff ℝ ∞ g_m :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Space d) ℝ
        (fun i : Fin m => EuclideanSpace.single ⟨d - m + i.1, by omega⟩ 1)).contDiff.comp
        (hf.iteratedFDeriv_right (i := m) (m := ∞) (infty_add_nat_le_infty m))
    have hgm_supp : HasCompactSupport g_m :=
      hasCompactSupport_iteratedFDeriv_apply hcf m
        (fun i : Fin m => EuclideanSpace.single ⟨d - m + i.1, by omega⟩ 1)
    have h1d : ∀ z : Fin d → ℝ,
        ‖g_m (WithLp.toLp 2 z)‖ₑ ≤
          ∫⁻ t : ℝ, ‖iteratedFDeriv ℝ (m + 1) f (WithLp.toLp 2 (Function.update z j₀ t))
            (fun i : Fin (m + 1) => EuclideanSpace.single ⟨d - (m + 1) + i.1, by omega⟩ 1)‖ₑ := by
      intro z
      set φ : ℝ → ℝ := fun t => g_m (WithLp.toLp 2 (Function.update z j₀ t))
      have hupd_eq : ∀ t : ℝ, WithLp.toLp 2 (Function.update z j₀ t) =
          WithLp.toLp 2 z + (t - z j₀) • EuclideanSpace.single j₀ (1 : ℝ) := by
        intro t; refine PiLp.ext fun i => ?_
        by_cases hi : i = j₀
        · subst hi; simp [EuclideanSpace.single]
        · simp [hi, EuclideanSpace.single]
      have hφ_diff : ContDiff ℝ 1 φ := by
        have : φ = fun t => g_m (WithLp.toLp 2 z + (t - z j₀) • EuclideanSpace.single j₀ (1 : ℝ)) := by
          ext t; simp [φ, hupd_eq]
        rw [this]
        exact (hgm_diff.of_le (nat_le_infty 1)).comp
          (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const))
      have hφ_supp : HasCompactSupport φ := by
        have hce : Topology.IsClosedEmbedding (fun t : ℝ => WithLp.toLp 2 (Function.update z j₀ t)) :=
          (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).symm.isClosedEmbedding.comp
            (isClosedEmbedding_update z j₀)
        exact hgm_supp.comp_isClosedEmbedding hce
      have hftc := hφ_supp.enorm_le_lintegral_Ici_deriv hφ_diff (z j₀)
      have hφ_at : φ (z j₀) = g_m (WithLp.toLp 2 z) := by simp [φ]
      rw [hφ_at] at hftc
      refine hftc.trans (setLIntegral_le_lintegral _ _ |>.trans (le_of_eq ?_))
      congr 1; ext t
      have hline : HasDerivAt (fun s : ℝ => WithLp.toLp 2 (Function.update z j₀ s))
          (EuclideanSpace.single j₀ (1 : ℝ)) t := by
        have heq : (fun s : ℝ => WithLp.toLp 2 (Function.update z j₀ s)) =
            fun s => WithLp.toLp 2 z + (s - z j₀) • EuclideanSpace.single j₀ (1 : ℝ) := funext hupd_eq
        rw [heq]
        simpa using (((hasDerivAt_id t).sub_const (z j₀)).smul_const (EuclideanSpace.single j₀ (1 : ℝ))).const_add
          (WithLp.toLp 2 z)
      have hderiv_φ : deriv φ t = fderiv ℝ g_m (WithLp.toLp 2 (Function.update z j₀ t))
          (EuclideanSpace.single j₀ (1 : ℝ)) :=
        ((hgm_diff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hline).deriv
      rw [hderiv_φ]
      have hda : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) (WithLp.toLp 2 (Function.update z j₀ t)) :=
        (hf.differentiable_iteratedFDeriv (m := m) (nat_lt_infty m)).differentiableAt
      have hcons : (fun i : Fin (m + 1) => EuclideanSpace.single (⟨d - (m + 1) + i.1, by omega⟩ : Fin d) (1 : ℝ)) =
          Fin.cons (EuclideanSpace.single j₀ (1 : ℝ))
            (fun i : Fin m => EuclideanSpace.single ⟨d - m + i.1, by omega⟩ 1) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [j₀]
        · intro k
          simp only [Fin.cons_succ]
          exact congrArg (fun idx => EuclideanSpace.single idx (1 : ℝ)) (Fin.ext (by dsimp; omega))
      rw [hcons, hda.iteratedFDeriv_succ_apply_left']
      simp [g_m]
    have hmeas_next : Measurable (fun z : Fin d → ℝ =>
        ‖iteratedFDeriv ℝ (m + 1) f (WithLp.toLp 2 z)
          (fun i : Fin (m + 1) => EuclideanSpace.single ⟨d - (m + 1) + i.1, by omega⟩ 1)‖ₑ) := by
      have hc : Continuous (fun z : Fin d → ℝ =>
          iteratedFDeriv ℝ (m + 1) f (WithLp.toLp 2 z)
            (fun i : Fin (m + 1) => EuclideanSpace.single ⟨d - (m + 1) + i.1, by omega⟩ 1)) :=
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) => Space d) ℝ
            (fun i : Fin (m + 1) => EuclideanSpace.single ⟨d - (m + 1) + i.1, by omega⟩ 1)).continuous.comp
          ((hf.continuous_iteratedFDeriv (m := m + 1) (nat_le_infty (m + 1))).comp
            (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))))
      exact hc.measurable.enorm
    rw [hs_eq, lmarginal_insert' _ hmeas_next hj₀_not]
    exact lmarginal_mono (fun z => h1d z) y

private lemma iterated_ftc_linf_bound {d : ℕ} {f : Space d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) (x : Space d) :
    ‖f x‖ₑ ≤ ∫⁻ y : Space d,
      ‖iteratedFDeriv ℝ d f y (fun i : Fin d => EuclideanSpace.single i 1)‖ₑ := by
  have haux := iterated_ftc_linf_aux d le_rfl hf hcf (WithLp.ofLp x)
  have huniv : Finset.univ.filter (fun j : Fin d => d - d ≤ j.1) = Finset.univ := by
    ext j; simp
  rw [huniv, lmarginal_univ] at haux
  have hvec : (fun i : Fin d => EuclideanSpace.single (⟨d - d + i.1, by omega⟩ : Fin d) (1 : ℝ)) =
      fun i : Fin d => EuclideanSpace.single i 1 := by
    funext i
    exact congrArg (fun idx => EuclideanSpace.single idx (1 : ℝ)) (Fin.ext (by dsimp; omega))
  rw [hvec] at haux
  refine haux.trans (le_of_eq ?_)
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have hmeas : Measurable (fun y : Space d =>
      ‖iteratedFDeriv ℝ d f y (fun i : Fin d => EuclideanSpace.single i 1)‖ₑ) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => Space d) ℝ _).continuous.comp
      (hf.continuous_iteratedFDeriv (m := d) (nat_le_infty d))).measurable.enorm
  exact hmp.lintegral_comp hmeas

private lemma continuous_ae_eq_of_uniform_cauchy {d : ℕ} {v : Space d → ℝ}
    {f : ℕ → Space d → ℝ} (hf_cont : ∀ n, Continuous (f n))
    (hae : ∀ᵐ x ∂volume, Tendsto (fun n => f n x) atTop (𝓝 (v x)))
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x : Space d,
      ‖f m x - f n x‖ ≤ ε) :
    ∃ w : Space d → ℝ, Continuous w ∧ w =ᵐ[volume] v := by
  have hpt_cauchy : ∀ x : Space d, CauchySeq (fun n => f n x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hN m hm n hn x) (half_lt_self hε)
  have hex : ∀ x : Space d, ∃ y : ℝ, Tendsto (fun n => f n x) atTop (𝓝 y) :=
    fun x => cauchySeq_tendsto_of_complete (hpt_cauchy x)
  choose w hw using hex
  have hunif : TendstoUniformly f w atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε)
    rw [eventually_atTop]
    refine ⟨N, fun m hm x => ?_⟩
    have hle : dist (w x) (f m x) ≤ ε / 2 := by
      have htend : Tendsto (fun n => dist (f n x) (f m x)) atTop (𝓝 (dist (w x) (f m x))) :=
        (hw x).dist tendsto_const_nhds
      refine le_of_tendsto htend ?_
      rw [eventually_atTop]
      exact ⟨N, fun n hn => by rw [dist_eq_norm]; exact hN n hn m hm x⟩
    exact lt_of_le_of_lt hle (half_lt_self hε)
  refine ⟨w, hunif.continuous (Eventually.of_forall hf_cont).frequently, ?_⟩
  filter_upwards [hae] with x hx
  exact tendsto_nhds_unique (hw x) hx

private lemma integer_subcritical {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 1 ≤ p) {k : ℕ}
    (hlt : (k : ℝ) * p < (d : ℝ)) {v : Space d → ℝ} (hcv : HasCompactSupport v)
    (hv : HasIntegerOrder p k v) :
    MemLp v (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - (k : ℝ) * p))) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have heq : (d : ℝ) * p / ((d : ℝ) - ((0 : ℕ) : ℝ) * p) = p := by
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      simp [hd_ne]
    rw [heq]
    exact hv.1
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  set q : ℝ := (d : ℝ) * p / ((d : ℝ) - (k : ℝ) * p)
  have hq_pos : 0 < q := div_pos (mul_pos hd_pos hp_pos) (sub_pos.mpr hlt)
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  obtain ⟨C, hC_neTop, hC⟩ := iterated_gns_smooth hd k hp hlt
  have hchoose : ∀ a : Fin k → Fin d, ∃ g : Space d → ℝ,
      MemLp g (ENNReal.ofReal p) volume ∧
      ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, v x * iteratedFDeriv ℝ k φ x (fun i => EuclideanSpace.single (a i) 1)) =
          (-1 : ℝ) ^ k * ∫ x, g x * φ x :=
    fun a => hv.2 k hk_pos le_rfl a
  choose g hg_mem hg_weak using hchoose
  set B : ℝ≥0∞ := C * ∑ a : Fin k → Fin d, eLpNorm (g a) (ENNReal.ofReal p) volume
  have hB_lt : B < ⊤ := by
    refine ENNReal.mul_lt_top hC_neTop.lt_top ?_
    exact ENNReal.sum_lt_top.mpr fun a _ => (hg_mem a).2
  have hvn_bound : ∀ n : ℕ, eLpNorm (mollify n v) (ENNReal.ofReal q) volume ≤ B := by
    intro n
    have hvn_diff : ContDiff ℝ ∞ (mollify n v) :=
      (stdBump d n).hasCompactSupport_normed.contDiff_convolution_right
        (ContinuousLinearMap.lsmul ℝ ℝ) (hv.1.locallyIntegrable hp1) (stdBump d n).contDiff_normed
    have hvn_supp : HasCompactSupport (mollify n v) :=
      hcv.convolution (ContinuousLinearMap.lsmul ℝ ℝ) (stdBump d n).hasCompactSupport_normed
    refine (hC (mollify n v) hvn_diff hvn_supp).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    refine Finset.sum_le_sum fun a _ => ?_
    have heq : (fun x => iteratedFDeriv ℝ k (mollify n v) x (fun i => EuclideanSpace.single (a i) 1)) =
        mollify n (g a) := funext fun x => iteratedFDeriv_mollify_eq_weak hp hv.1 (hg_weak a) n x
    rw [heq]
    exact eLpNorm_mollify_le hp n (hg_mem a)
  refine ⟨hv.1.1, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq_pos.le]
  have hliminf : ∀ᵐ x ∂volume, ‖v x‖ₑ ^ q ≤ liminf (fun n => ‖mollify n v x‖ₑ ^ q) atTop := by
    filter_upwards [ae_tendsto_mollify (hv.1.locallyIntegrable hp1)] with x hx
    have htend : Tendsto (fun n => ‖mollify n v x‖ₑ ^ q) atTop (𝓝 (‖v x‖ₑ ^ q)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp ((continuous_enorm.tendsto (v x)).comp hx)
    exact le_of_eq htend.liminf_eq.symm
  have hfatou : ∫⁻ x, ‖v x‖ₑ ^ q ≤ liminf (fun n => ∫⁻ x, ‖mollify n v x‖ₑ ^ q) atTop := by
    refine (lintegral_mono_ae hliminf).trans ?_
    refine lintegral_liminf_le fun n => ?_
    have hc : Continuous (mollify n v) :=
      ((stdBump d n).hasCompactSupport_normed.contDiff_convolution_right
        (ContinuousLinearMap.lsmul ℝ ℝ) (hv.1.locallyIntegrable hp1)
        ((stdBump d n).contDiff_normed (n := ⊤))).continuous
    exact hc.measurable.enorm.pow_const q
  have hlim_le : liminf (fun n => ∫⁻ x, ‖mollify n v x‖ₑ ^ q) atTop ≤ B ^ q := by
    refine liminf_le_of_le ⟨0, Eventually.of_forall fun _ => zero_le⟩ fun b hb => ?_
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    have h1 := hvn_bound n
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq_pos.le] at h1
    have h2 := ENNReal.rpow_le_rpow h1 hq_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at h2
  exact (hfatou.trans hlim_le).trans_lt (ENNReal.rpow_lt_top_of_nonneg hq_pos.le hB_lt.ne)

private lemma iteratedFDeriv_cast {d : ℕ} {h : Space d → ℝ} {m n : ℕ} (hmn : m = n)
    (y : Space d) (v : Fin m → Space d) :
    iteratedFDeriv ℝ m h y v = iteratedFDeriv ℝ n h y (fun i => v (Fin.cast hmn.symm i)) := by
  subst hmn; rfl

private lemma iteratedFDeriv_snoc_eq_fderiv {d : ℕ} {h : Space d → ℝ}
    (hh : ContDiff ℝ ∞ h) (m : ℕ) (v : Fin m → Space d) (u : Space d) (y : Space d) :
    iteratedFDeriv ℝ (m + 1) h y (Fin.snoc v u) =
      iteratedFDeriv ℝ m (fun z => fderiv ℝ h z u) y v := by
  induction m generalizing y with
  | zero =>
    have hsn : Fin.snoc v u = fun _ => u := funext fun i => by
      fin_cases i
      simpa using Fin.snoc_last (α := fun _ => Space d) u v
    rw [hsn, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply]
  | succ m ihm =>
    have hda1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) h) y :=
      (hh.differentiable_iteratedFDeriv (m := m + 1) (nat_lt_infty (m + 1))).differentiableAt
    have hd_f : ContDiff ℝ ∞ (fun z => fderiv ℝ h z u) :=
      (ContinuousLinearMap.apply ℝ ℝ u).contDiff.comp (hh.fderiv_right (by simp))
    have hda2 : DifferentiableAt ℝ (iteratedFDeriv ℝ m (fun z => fderiv ℝ h z u)) y :=
      (hd_f.differentiable_iteratedFDeriv (m := m) (nat_lt_infty m)).differentiableAt
    rw [hda1.iteratedFDeriv_succ_apply_left', hda2.iteratedFDeriv_succ_apply_left']
    have htail : Fin.tail (Fin.snoc (α := fun _ => Space d) v u) =
        Fin.snoc (α := fun _ => Space d) (Fin.tail v) u := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.tail, Fin.succ_last]
      · intro j
        simp only [Fin.tail, Fin.snoc_castSucc]
        rw [show j.castSucc.succ = j.succ.castSucc by rfl, Fin.snoc_castSucc]
    have hhead : Fin.snoc (α := fun _ => Space d) v u 0 = v 0 := by
      rw [show (0 : Fin (m + 1 + 1)) = (0 : Fin (m + 1)).castSucc by rfl, Fin.snoc_castSucc]
    rw [htail, hhead]
    congr 2; ext z; exact ihm (Fin.tail v) z

private lemma eLpNorm_fderiv_le_iterated_gns {d : ℕ} (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k)
    {q : ℝ} (hq : 1 ≤ q) (hkm1_lt : ((k - 1 : ℕ) : ℝ) * q < (d : ℝ))
    {C_g : ℝ≥0∞}
    (hCg : ∀ f : Space d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      eLpNorm f (ENNReal.ofReal ((d : ℝ) * q / ((d : ℝ) - ((k - 1 : ℕ) : ℝ) * q))) volume ≤
        C_g * ∑ a : Fin (k - 1) → Fin d,
          eLpNorm (fun x => iteratedFDeriv ℝ (k - 1) f x (fun i => EuclideanSpace.single (a i) 1))
            (ENNReal.ofReal q) volume)
    {h : Space d → ℝ} (hh_diff : ContDiff ℝ ∞ h) (hh_supp : HasCompactSupport h) :
    eLpNorm (fderiv ℝ h) (ENNReal.ofReal ((d : ℝ) * q / ((d : ℝ) - ((k - 1 : ℕ) : ℝ) * q))) volume ≤
      C_g * ∑ b : Fin k → Fin d,
        eLpNorm (fun y => iteratedFDeriv ℝ k h y (fun i => EuclideanSpace.single (b i) 1))
          (ENNReal.ofReal q) volume := by
  set r : ℝ := (d : ℝ) * q / ((d : ℝ) - ((k - 1 : ℕ) : ℝ) * q)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hr1 : 1 ≤ r := by
    dsimp [r]
    rw [le_div_iff₀ (sub_pos.mpr hkm1_lt)]
    have hq_pos : 0 < q := zero_lt_one.trans_le hq
    nlinarith
  refine (eLpNorm_fderiv_le_sum_partials hr1 (hh_diff.of_le (nat_le_infty 1))).trans ?_
  have hterm_j : ∀ j : Fin d,
      eLpNorm (fun y => fderiv ℝ h y (EuclideanSpace.single j 1)) (ENNReal.ofReal r) volume ≤
      C_g * ∑ a : Fin (k - 1) → Fin d,
        eLpNorm (fun y => iteratedFDeriv ℝ (k - 1) (fun z => fderiv ℝ h z (EuclideanSpace.single j 1)) y
          (fun i => EuclideanSpace.single (a i) 1)) (ENNReal.ofReal q) volume := by
    intro j
    have hhj_diff : ContDiff ℝ ∞ (fun z => fderiv ℝ h z (EuclideanSpace.single j 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.comp
        (hh_diff.fderiv_right (by simp))
    have hhj_supp : HasCompactSupport (fun z => fderiv ℝ h z (EuclideanSpace.single j 1)) :=
      hasCompactSupport_fderiv_apply hh_supp (EuclideanSpace.single j 1)
    exact hCg _ hhj_diff hhj_supp
  have hk_eq : (k - 1) + 1 = k := by omega
  have hident : ∀ (j : Fin d) (a : Fin (k - 1) → Fin d) (y : Space d),
      iteratedFDeriv ℝ (k - 1) (fun z => fderiv ℝ h z (EuclideanSpace.single j 1)) y
        (fun i => EuclideanSpace.single (a i) 1) =
      iteratedFDeriv ℝ k h y
        (fun i : Fin k => EuclideanSpace.single
          (Fin.snoc (α := fun _ => Fin d) a j (Fin.cast hk_eq.symm i)) 1) := by
    intro j a y
    have hsnoc : (fun i : Fin ((k - 1) + 1) =>
          EuclideanSpace.single (Fin.snoc (α := fun _ => Fin d) a j i) (1 : ℝ)) =
        Fin.snoc (fun i : Fin (k - 1) => EuclideanSpace.single (a i) 1) (EuclideanSpace.single j 1) := by
      funext i; refine Fin.lastCases ?_ ?_ i <;> simp
    have hsucc : iteratedFDeriv ℝ ((k - 1) + 1) h y
        (fun i : Fin ((k - 1) + 1) =>
          EuclideanSpace.single (Fin.snoc (α := fun _ => Fin d) a j i) 1) =
        iteratedFDeriv ℝ (k - 1) (fun z => fderiv ℝ h z (EuclideanSpace.single j 1)) y
          (fun i => EuclideanSpace.single (a i) 1) := by
      rw [hsnoc]
      exact iteratedFDeriv_snoc_eq_fderiv hh_diff (k - 1) _ _ y
    rw [← hsucc]
    exact iteratedFDeriv_cast hk_eq y _
  calc ∑ j : Fin d, eLpNorm (fun y => fderiv ℝ h y (EuclideanSpace.single j 1)) (ENNReal.ofReal r) volume
      ≤ ∑ j : Fin d, C_g * ∑ a : Fin (k - 1) → Fin d,
          eLpNorm (fun y => iteratedFDeriv ℝ k h y
            (fun i : Fin k => EuclideanSpace.single
              (Fin.snoc (α := fun _ => Fin d) a j (Fin.cast hk_eq.symm i)) 1))
            (ENNReal.ofReal q) volume := by
        refine Finset.sum_le_sum fun j _ => (hterm_j j).trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ => le_of_eq (eLpNorm_congr_ae (Eventually.of_forall fun y =>
            hident j a y))) zero_le)
    _ = C_g * ∑ b : Fin k → Fin d,
          eLpNorm (fun y => iteratedFDeriv ℝ k h y (fun i => EuclideanSpace.single (b i) 1))
            (ENNReal.ofReal q) volume := by
        rw [← Finset.mul_sum]
        congr 1
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv
          { toFun := fun p => fun i => Fin.snoc (α := fun _ => Fin d) p.2 p.1 (Fin.cast hk_eq.symm i)
            invFun := fun b =>
              (b (Fin.cast hk_eq (Fin.last (k - 1))),
                fun i => b (Fin.cast hk_eq i.castSucc))
            left_inv := fun ⟨j, a⟩ => Prod.ext (by simp) (funext fun i => by simp)
            right_inv := fun b => funext fun i => by
              set i' : Fin ((k - 1) + 1) := Fin.cast hk_eq.symm i
              have hi : i = Fin.cast hk_eq i' := by simp [i']
              rw [hi]
              refine Fin.lastCases ?_ ?_ i' <;> simp }
          _ _ (fun ⟨j, a⟩ => rfl)

private lemma eLpNorm_mollify_sub_mollify_le {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {g : Space d → ℝ} (hg : MemLp g (ENNReal.ofReal q) volume) (m n : ℕ) :
    eLpNorm (mollify m g - mollify n g) (ENNReal.ofReal q) volume ≤
      eLpNorm (mollify m g - g) (ENNReal.ofReal q) volume +
        eLpNorm (mollify n g - g) (ENNReal.ofReal q) volume := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hmc : ∀ i, Continuous (mollify i g) := fun i =>
    ((stdBump d i).hasCompactSupport_normed.contDiff_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) (hg.locallyIntegrable hq1)
      ((stdBump d i).contDiff_normed (n := ⊤))).continuous
  have heq : mollify m g - mollify n g = (mollify m g - g) + -(mollify n g - g) := by
    ext y; simp
  rw [heq]
  refine (eLpNorm_add_le ((hmc m).aestronglyMeasurable.sub hg.1)
    (((hmc n).aestronglyMeasurable.sub hg.1).neg) hq1).trans ?_
  rw [eLpNorm_neg]

private lemma integer_supercritical_ge_dim {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 1 ≤ p) {k : ℕ}
    (hdk : d ≤ k) {v : Space d → ℝ} (hcv : HasCompactSupport v) (hv : HasIntegerOrder p k v) :
    ∃ w : Space d → ℝ, Continuous w ∧ w =ᵐ[volume] v := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hvn_diff : ∀ n : ℕ, ContDiff ℝ ∞ (mollify n v) := fun n =>
    (stdBump d n).hasCompactSupport_normed.contDiff_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) (hv.1.locallyIntegrable hp1)
      ((stdBump d n).contDiff_normed (n := ⊤))
  have hvn_supp : ∀ n : ℕ, HasCompactSupport (mollify n v) := fun n =>
    hcv.convolution (ContinuousLinearMap.lsmul ℝ ℝ) (stdBump d n).hasCompactSupport_normed
  refine continuous_ae_eq_of_uniform_cauchy (fun n => (hvn_diff n).continuous)
    (ae_tendsto_mollify (hv.1.locallyIntegrable hp1)) ?_
  obtain ⟨g, hg_memp, hg_weak⟩ := hv.2 d hd hdk id
  have hg_mem1 : MemLp g (ENNReal.ofReal 1) volume :=
    weak_deriv_memLp_of_le le_rfl hp hcv hg_memp hg_weak
  have htend : Tendsto (fun n => eLpNorm (mollify n g - g) (ENNReal.ofReal 1) volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_mollify le_rfl hg_mem1
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero] at htend
  obtain ⟨N, hN⟩ := htend (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  refine ⟨N, fun m hm n hn x => ?_⟩
  have hdiff_diff : ContDiff ℝ ∞ (mollify m v - mollify n v) := (hvn_diff m).sub (hvn_diff n)
  have hdiff_supp : HasCompactSupport (mollify m v - mollify n v) := (hvn_supp m).sub (hvn_supp n)
  have hftc := iterated_ftc_linf_bound hdiff_diff hdiff_supp x
  have hderiv_sub : ∀ y : Space d,
      iteratedFDeriv ℝ d (mollify m v - mollify n v) y (fun i => EuclideanSpace.single i 1) =
        mollify m g y - mollify n g y := by
    intro y
    have hsub_fd : iteratedFDeriv ℝ d (mollify m v - mollify n v) y =
        iteratedFDeriv ℝ d (mollify m v) y - iteratedFDeriv ℝ d (mollify n v) y :=
      iteratedFDeriv_sub_apply ((hvn_diff m).contDiffAt.of_le (nat_le_infty d))
        ((hvn_diff n).contDiffAt.of_le (nat_le_infty d))
    have hwm := iteratedFDeriv_mollify_eq_weak hp hv.1 hg_weak m y
    have hwn := iteratedFDeriv_mollify_eq_weak hp hv.1 hg_weak n y
    simp only [id_eq] at hwm hwn
    rw [hsub_fd, sub_apply, hwm, hwn]
  simp_rw [hderiv_sub] at hftc
  have hle_e : ‖mollify m v x - mollify n v x‖ₑ ≤ ENNReal.ofReal ε := by
    have h1 : ∫⁻ y, ‖mollify m g y - mollify n g y‖ₑ =
        eLpNorm (mollify m g - mollify n g) (ENNReal.ofReal 1) volume := by
      rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm]; rfl
    have htri := eLpNorm_mollify_sub_mollify_le le_rfl hg_mem1 m n
    calc ‖mollify m v x - mollify n v x‖ₑ
        ≤ eLpNorm (mollify m g - mollify n g) (ENNReal.ofReal 1) volume := by rwa [← h1]
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          htri.trans (add_le_add (hN m hm) (hN n hn))
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  rw [← ofReal_norm] at hle_e
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp hle_e

private lemma integer_supercritical_lt_dim {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 1 ≤ p) {k : ℕ}
    (hk_pos : 1 ≤ k) (hkd : k < d) (hgt : (d : ℝ) < (k : ℝ) * p)
    {v : Space d → ℝ} (hcv : HasCompactSupport v) (hv : HasIntegerOrder p k v) :
    ∃ w : Space d → ℝ, Continuous w ∧ w =ᵐ[volume] v := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hvn_diff : ∀ n : ℕ, ContDiff ℝ ∞ (mollify n v) := fun n =>
    (stdBump d n).hasCompactSupport_normed.contDiff_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) (hv.1.locallyIntegrable hp1)
      ((stdBump d n).contDiff_normed (n := ⊤))
  have hvn_supp : ∀ n : ℕ, HasCompactSupport (mollify n v) := fun n =>
    hcv.convolution (ContinuousLinearMap.lsmul ℝ ℝ) (stdBump d n).hasCompactSupport_normed
  refine continuous_ae_eq_of_uniform_cauchy (fun n => (hvn_diff n).continuous)
    (ae_tendsto_mollify (hv.1.locallyIntegrable hp1)) ?_
  set q : ℝ := if k = 1 then p else ((d : ℝ) / (k : ℝ) + min p ((d : ℝ) / ((k - 1 : ℕ) : ℝ))) / 2
  have hk_rpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hq_ge1 : 1 ≤ q := by
    dsimp [q]
    split_ifs with hk1
    · exact hp
    · have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
      have h1 : (1 : ℝ) < (d : ℝ) / (k : ℝ) := (one_lt_div hk_rpos).mpr (by exact_mod_cast hkd)
      have h2 : (d : ℝ) / (k : ℝ) < p := (div_lt_iff₀ hk_rpos).mpr (by linarith)
      have h3 : (d : ℝ) / (k : ℝ) < (d : ℝ) / ((k - 1 : ℕ) : ℝ) :=
        div_lt_div_of_pos_left hd_pos hkm1_pos (by exact_mod_cast (show k - 1 < k by omega))
      have hmin : (d : ℝ) / (k : ℝ) < min p ((d : ℝ) / ((k - 1 : ℕ) : ℝ)) := lt_min h2 h3
      linarith
  have hq_le_p : q ≤ p := by
    dsimp [q]
    split_ifs with hk1
    · exact le_rfl
    · have h2 : (d : ℝ) / (k : ℝ) < p := (div_lt_iff₀ hk_rpos).mpr (by linarith)
      have hmin : min p ((d : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ p := min_le_left _ _
      linarith
  have hkm1_q_lt : ((k - 1 : ℕ) : ℝ) * q < (d : ℝ) := by
    by_cases hk1 : k = 1
    · subst hk1; simp [hd_pos]
    · have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
      have h3 : (d : ℝ) / (k : ℝ) < (d : ℝ) / ((k - 1 : ℕ) : ℝ) :=
        div_lt_div_of_pos_left hd_pos hkm1_pos (by exact_mod_cast (show k - 1 < k by omega))
      have hmin : min p ((d : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ (d : ℝ) / ((k - 1 : ℕ) : ℝ) := min_le_right _ _
      have hq_lt : q < (d : ℝ) / ((k - 1 : ℕ) : ℝ) := by dsimp [q]; rw [if_neg hk1]; linarith
      exact (lt_div_iff₀' hkm1_pos).mp hq_lt
  have hk_q_gt : (d : ℝ) < (k : ℝ) * q := by
    by_cases hk1 : k = 1
    · dsimp [q]; rw [if_pos hk1]; exact hgt
    · have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
      have h2 : (d : ℝ) / (k : ℝ) < p := (div_lt_iff₀ hk_rpos).mpr (by linarith)
      have h3 : (d : ℝ) / (k : ℝ) < (d : ℝ) / ((k - 1 : ℕ) : ℝ) :=
        div_lt_div_of_pos_left hd_pos hkm1_pos (by exact_mod_cast (show k - 1 < k by omega))
      have hmin : (d : ℝ) / (k : ℝ) < min p ((d : ℝ) / ((k - 1 : ℕ) : ℝ)) := lt_min h2 h3
      have hq_gt : (d : ℝ) / (k : ℝ) < q := by dsimp [q]; rw [if_neg hk1]; linarith
      exact (div_lt_iff₀' hk_rpos).mp hq_gt
  set r : ℝ := (d : ℝ) * q / ((d : ℝ) - ((k - 1 : ℕ) : ℝ) * q)
  have hr_gt_d : (d : ℝ) < r := by
    dsimp [r]
    rw [lt_div_iff₀ (sub_pos.mpr hkm1_q_lt)]
    have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk_pos, Nat.cast_one]
    rw [hkm1_cast]
    nlinarith
  obtain ⟨C_m, hCm_neTop, hCm⟩ := morrey_linf_bound hd hr_gt_d
  obtain ⟨C_g, hCg_neTop, hCg⟩ := iterated_gns_smooth hd (k - 1) hq_ge1 hkm1_q_lt
  have hv_memq : MemLp v (ENNReal.ofReal q) volume :=
    memLp_of_ae_zero_outside_compact hcv.isCompact hq_ge1 hq_le_p hv.1
      (Eventually.of_forall fun x hx => image_eq_zero_of_notMem_tsupport hx)
  have hex_km1 : ∀ a : Fin (k - 1) → Fin d, ∃ g : Space d → ℝ,
      MemLp g (ENNReal.ofReal q) volume ∧
      ∀ n x, iteratedFDeriv ℝ (k - 1) (mollify n v) x (fun i => EuclideanSpace.single (a i) 1) =
        mollify n g x := by
    intro a
    by_cases hk1 : k = 1
    · refine ⟨v, hv_memq, fun n x => ?_⟩
      subst hk1
      simp [iteratedFDeriv_zero_apply]
    · obtain ⟨g, hg_memp, hg_weak⟩ := hv.2 (k - 1) (by omega) (by omega) a
      exact ⟨g, weak_deriv_memLp_of_le hq_ge1 hq_le_p hcv hg_memp hg_weak,
        fun n x => iteratedFDeriv_mollify_eq_weak hp hv.1 hg_weak n x⟩
  choose g₁ hg₁_mem hg₁_eq using hex_km1
  have hex_k : ∀ a : Fin k → Fin d, ∃ g : Space d → ℝ,
      MemLp g (ENNReal.ofReal q) volume ∧
      ∀ n x, iteratedFDeriv ℝ k (mollify n v) x (fun i => EuclideanSpace.single (a i) 1) =
        mollify n g x := by
    intro a
    obtain ⟨g, hg_memp, hg_weak⟩ := hv.2 k hk_pos le_rfl a
    exact ⟨g, weak_deriv_memLp_of_le hq_ge1 hq_le_p hcv hg_memp hg_weak,
      fun n x => iteratedFDeriv_mollify_eq_weak hp hv.1 hg_weak n x⟩
  choose g₂ hg₂_mem hg₂_eq using hex_k
  have htend_sum : Tendsto (fun n =>
      (∑ a : Fin (k - 1) → Fin d, eLpNorm (mollify n (g₁ a) - g₁ a) (ENNReal.ofReal q) volume) +
      (∑ b : Fin k → Fin d, eLpNorm (mollify n (g₂ b) - g₂ b) (ENNReal.ofReal q) volume))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∑ a : Fin (k - 1) → Fin d,
        eLpNorm (mollify n (g₁ a) - g₁ a) (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ
        (fun a _ => tendsto_eLpNorm_mollify hq_ge1 (hg₁_mem a))
    have h2 : Tendsto (fun n => ∑ b : Fin k → Fin d,
        eLpNorm (mollify n (g₂ b) - g₂ b) (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ
        (fun b _ => tendsto_eLpNorm_mollify hq_ge1 (hg₂_mem b))
    simpa using h1.add h2
  set K_const : ℝ≥0∞ := C_m * C_g
  have hK_neTop : K_const ≠ ⊤ := ENNReal.mul_ne_top hCm_neTop hCg_neTop
  intro ε hε
  set δ : ℝ≥0∞ := ENNReal.ofReal ε / (2 * (K_const + 1))
  have hδ_pos : 0 < δ :=
    ENNReal.div_pos (ENNReal.ofReal_pos.mpr hε).ne'
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hK_neTop, ENNReal.one_ne_top⟩))
  rw [ENNReal.tendsto_atTop_zero] at htend_sum
  obtain ⟨N, hN⟩ := htend_sum δ hδ_pos
  refine ⟨N, fun m hm n hn x => ?_⟩
  set h : Space d → ℝ := mollify m v - mollify n v
  have hh_diff : ContDiff ℝ ∞ h := (hvn_diff m).sub (hvn_diff n)
  have hh_supp : HasCompactSupport h := (hvn_supp m).sub (hvn_supp n)
  have hmorrey := hCm h (hh_diff.of_le (nat_le_infty 1)) hh_supp x
  have hsum_h : eLpNorm h (ENNReal.ofReal r) volume ≤
      C_g * ∑ a : Fin (k - 1) → Fin d,
        (eLpNorm (mollify m (g₁ a) - g₁ a) (ENNReal.ofReal q) volume +
          eLpNorm (mollify n (g₁ a) - g₁ a) (ENNReal.ofReal q) volume) := by
    refine (hCg h hh_diff hh_supp).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) zero_le)
    have heq : (fun y => iteratedFDeriv ℝ (k - 1) h y (fun i => EuclideanSpace.single (a i) 1)) =
        mollify m (g₁ a) - mollify n (g₁ a) := by
      ext y
      have hsub_fd : iteratedFDeriv ℝ (k - 1) h y =
          iteratedFDeriv ℝ (k - 1) (mollify m v) y - iteratedFDeriv ℝ (k - 1) (mollify n v) y :=
        iteratedFDeriv_sub_apply ((hvn_diff m).contDiffAt.of_le (nat_le_infty (k - 1)))
          ((hvn_diff n).contDiffAt.of_le (nat_le_infty (k - 1)))
      rw [hsub_fd, sub_apply, hg₁_eq a m y, hg₁_eq a n y]; rfl
    rw [heq]
    exact eLpNorm_mollify_sub_mollify_le hq_ge1 (hg₁_mem a) m n
  have hgns_fd : eLpNorm (fderiv ℝ h) (ENNReal.ofReal r) volume ≤
      C_g * ∑ b : Fin k → Fin d,
        (eLpNorm (mollify m (g₂ b) - g₂ b) (ENNReal.ofReal q) volume +
          eLpNorm (mollify n (g₂ b) - g₂ b) (ENNReal.ofReal q) volume) := by
    refine (eLpNorm_fderiv_le_iterated_gns hd hk_pos hq_ge1 hkm1_q_lt hCg hh_diff hh_supp).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) zero_le)
    have heq : (fun y => iteratedFDeriv ℝ k h y (fun i => EuclideanSpace.single (b i) 1)) =
        mollify m (g₂ b) - mollify n (g₂ b) := by
      ext y
      have hsub_fd : iteratedFDeriv ℝ k h y =
          iteratedFDeriv ℝ k (mollify m v) y - iteratedFDeriv ℝ k (mollify n v) y :=
        iteratedFDeriv_sub_apply ((hvn_diff m).contDiffAt.of_le (nat_le_infty k))
          ((hvn_diff n).contDiffAt.of_le (nat_le_infty k))
      rw [hsub_fd, sub_apply, hg₂_eq b m y, hg₂_eq b n y]; rfl
    rw [heq]
    exact eLpNorm_mollify_sub_mollify_le hq_ge1 (hg₂_mem b) m n
  have hle_e : ‖mollify m v x - mollify n v x‖ₑ ≤ ENNReal.ofReal ε := by
    have htotal := hmorrey.trans (mul_le_mul_of_nonneg_left (add_le_add hsum_h hgns_fd) zero_le)
    rw [← mul_add, ← mul_assoc] at htotal
    simp_rw [Finset.sum_add_distrib] at htotal
    have hrearr :
        ((∑ a : Fin (k - 1) → Fin d, eLpNorm (mollify m (g₁ a) - g₁ a) (ENNReal.ofReal q) volume) +
          (∑ a : Fin (k - 1) → Fin d, eLpNorm (mollify n (g₁ a) - g₁ a) (ENNReal.ofReal q) volume)) +
        ((∑ b : Fin k → Fin d, eLpNorm (mollify m (g₂ b) - g₂ b) (ENNReal.ofReal q) volume) +
          (∑ b : Fin k → Fin d, eLpNorm (mollify n (g₂ b) - g₂ b) (ENNReal.ofReal q) volume)) =
        ((∑ a : Fin (k - 1) → Fin d, eLpNorm (mollify m (g₁ a) - g₁ a) (ENNReal.ofReal q) volume) +
          (∑ b : Fin k → Fin d, eLpNorm (mollify m (g₂ b) - g₂ b) (ENNReal.ofReal q) volume)) +
        ((∑ a : Fin (k - 1) → Fin d, eLpNorm (mollify n (g₁ a) - g₁ a) (ENNReal.ofReal q) volume) +
          (∑ b : Fin k → Fin d, eLpNorm (mollify n (g₂ b) - g₂ b) (ENNReal.ofReal q) volume)) := by
      ring
    rw [hrearr] at htotal
    have hbound2 : K_const * (δ + δ) ≤ ENNReal.ofReal ε := by
      rw [← two_mul]
      calc K_const * (2 * δ)
          ≤ (K_const + 1) * (2 * δ) := mul_le_mul_of_nonneg_right le_self_add zero_le
        _ = 2 * (K_const + 1) * δ := by ring
        _ = ENNReal.ofReal ε := by
            dsimp [δ]
            exact ENNReal.mul_div_cancel (mul_ne_zero (by norm_num) (by simp))
              (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hK_neTop, ENNReal.one_ne_top⟩))
    exact htotal.trans ((mul_le_mul_of_nonneg_left (add_le_add (hN m hm) (hN n hn)) zero_le).trans hbound2)
  rw [← ofReal_norm] at hle_e
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp hle_e

private lemma integer_supercritical {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 1 ≤ p) {k : ℕ}
    (hgt : (d : ℝ) < (k : ℝ) * p) {v : Space d → ℝ} (hcv : HasCompactSupport v)
    (hv : HasIntegerOrder p k v) :
    ∃ w : Space d → ℝ, Continuous w ∧ w =ᵐ[volume] v := by
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this; simp at hgt; linarith [show (0 : ℝ) < d from Nat.cast_pos.mpr hd]
  by_cases hdk : d ≤ k
  · exact integer_supercritical_ge_dim hd hp hdk hcv hv
  · exact integer_supercritical_lt_dim hd hp hk_pos (not_le.mp hdk) hgt hcv hv

end

end OMA.P_mo_477565

theorem OMA.solution : type_of% @OMA.S_mo_477565.main := by
  intro d hd M _ _ _ _ _ _ _ _ μ hμ l e χ hχ hχ_sum
  have hχ_supp : ∀ i, tsupport (χ i) ⊆ (e i).val.source := fun i => (hχ i).2.2
  constructor
  · intro p k u hp hint
    refine OMA.P_mo_477565.embedding_conclusion_of_localized hμ e χ hχ_supp hχ_sum
      (zero_lt_one.trans_le hp) ?_ ?_ hd
    · intro hlt i
      exact OMA.P_mo_477565.integer_subcritical hd hp hlt
        (OMA.P_mo_477565.compact_support_localize (e i).val (hχ_supp i)).2.2 (hint i)
    · intro hgt i
      exact OMA.P_mo_477565.integer_supercritical hd hp hgt
        (OMA.P_mo_477565.compact_support_localize (e i).val (hχ_supp i)).2.2 (hint i)
  · intro p s u hp hs hbess
    refine OMA.P_mo_477565.embedding_conclusion_of_localized hμ e χ hχ_supp hχ_sum
      (zero_lt_one.trans hp) ?_ ?_ hd
    · intro hlt i
      exact OMA.P_mo_477565.bessel_subcritical hd hp hs hlt (hbess i)
    · intro hgt i
      exact OMA.P_mo_477565.bessel_supercritical hp hgt (hbess i)
